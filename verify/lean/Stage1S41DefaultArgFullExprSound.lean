/-
  Wave 59 — CLAUDE_AUDIT S41: Default-Argument Expression Evaluation in Callee
  Module Scope with Earlier Parameters Bound
  (`verify/lean/Stage1S41DefaultArgFullExprSound.lean`).

  Formalizes Stage 1 S41 (`zed/selfhost/stage1_driver/lower_call_args.zed`,
  `zed/selfhost/stage1_driver/lower_call_defaults.zed`, and
  `zed/selfhost/stage1_driver/lower_compat.zed`):
  1. Multi-module program state separating caller module scope (`callerUnit`,
     `callerLocals`) from callee defining module scope (`calleeUnit`, `pe`).
     Identifiers and failure atoms are modeled as interned `Nat` IDs
     (`SymId`, `AtomId`), matching Stage 1's string interner and keeping the
     entire formalization 100% constructive (purely constructive).
  2. Full default-argument expression AST (`DefExpr`): literals, variable/const
     lookup, unary/binary ops (including checked division/modulo yielding
     `#divByZero`), `if/else`, `#else` failure recovery, arrays and bounds-
     checked indexing (yielding `#outOfBounds`), struct constructors with
     earlier-field default binding, field projection, nested calls in callee
     scope with recursive default filling, and applied lambdas.
  3. Ordered call-argument slot planning (`planCallSlots`) and declaration-order
     default filling (`fillCallArgs`):
     - Supplied arguments are evaluated once in caller scope before slot filling.
     - Omitted parameters switch scope to the callee's defining module
       (`units[fn.unitIdx]`) with parameter environment `pe` containing strictly
       earlier parameters `0 .. p-1` (both supplied and previously defaulted).
     - Parameter bindings in `pe` shadow callee module constants of the same name,
       while caller locals and caller module constants are completely isolated.
     - Static/runtime range checks (`int[lo..=hi]`) and unhandled failure checks
       (`#divByZero`, `#outOfBounds`, etc.) fail closed unless handled.
  4. Mechanized theorems proving:
     - Caller-scope isolation (`fillCallArgs_caller_scope_invariant`,
       `lookupUnit_cons_ne`).
     - Environment congruence on free variables (`envsAgreeOn_cons`,
       `evalDefExpr_env_congruence_var`).
     - Earlier-parameter visibility & shadowing of callee module constants
       (`fillSlotsLoop_earlier_param_shadows_const`).
     - Chained default propagation across declaration order
       (`fillSlotsLoop_chained_defaults_int`).
     - Arity/length preservation (`fillSlotsLoop_length`, `fillCallArgs_length`).
     - Fail-closed range soundness (`checkSlotValue_range_bounds`) and
       unhandled-failure soundness (`fillSlotsLoop_all_valid`,
       `checkSlotValue_rejects_unhandled_failure_int`,
       `evalDefExpr_else_catches_matching_atom`).
     - Struct constructor earlier-field binding soundness
       (`fillStructFields_earlier_field_visible`).
     - No-forward-reference isolation (`fillSlotsLoop_no_forward_ref`).
  5. Concrete executable counterexamples / refutations via `decide` separating
     S41 callee-scope evaluation from buggy caller-scope and empty-param-env
     evaluators, plus fail-closed `#divByZero`, `#outOfBounds`, `#else` recovery,
     `int[0..=10]` range checks, struct field defaults, nested callee calls,
     applied lambdas, and forward-reference rejection.
-/

namespace ZedVerify.Stage1S41DefaultArgFullExprSound

/-! ## 1. Core Stage 1 Identifiers, Types, Values, and Errors -/

abbrev SymId := Nat
abbrev AtomId := Nat

def atomDivByZero : AtomId := 1
def atomOutOfBounds : AtomId := 2

inductive S1Type where
  | tInt
  | tBool
  | tAny
  | tArray (elem : S1Type)
  | tStruct (structId : SymId)
  | tRange (lo hi : Int)
  | tResult (okTy : S1Type) (failAtoms : List AtomId)
  deriving DecidableEq

inductive PrimVal where
  | pvInt (z : Int)
  | pvBool (b : Bool)
  deriving DecidableEq

inductive Val where
  | vPrim (p : PrimVal)
  | vArray (elems : List PrimVal)
  | vStruct (structId : SymId) (fields : List (SymId × PrimVal))
  | vFail (atom : AtomId)
  deriving DecidableEq

abbrev Val.vInt (z : Int) : Val := .vPrim (.pvInt z)
abbrev Val.vBool (b : Bool) : Val := .vPrim (.pvBool b)

inductive EvalErr where
  | errUnboundVar (name : SymId)
  | errUnknownFn (name : SymId)
  | errUnknownStruct (name : SymId)
  | errUnknownField (structId fieldId : SymId)
  | errUnknownUnit (unitIdx : Nat)
  | errTypeMismatch
  | errRangeViolation (lo hi actual : Int)
  | errUnhandledFailure (atom : AtomId)
  | errMissingDefault (param : SymId)
  | errFuelExhausted
  | errArityMismatch
  | errDuplicateArg (label : SymId)
  | errUnknownLabel (label : SymId)
  | errPositionalAfterNamed
  deriving DecidableEq

inductive EvalRes (α : Type) where
  | ok (val : α)
  | err (e : EvalErr)
  deriving DecidableEq

/-! ## 2. Full Default-Argument Expression AST (`DefExpr` & `ArgList`) -/

inductive UnOp where
  | uNeg
  | uNot
  deriving DecidableEq

inductive BinOp where
  | bAdd
  | bSub
  | bMul
  | bDiv
  | bMod
  | bEq
  | bLt
  | bLe
  | bAnd
  | bOr
  deriving DecidableEq

mutual
  inductive DefExpr where
    | eInt (z : Int)
    | eBool (b : Bool)
    | eVar (name : SymId)
    | eUnary (op : UnOp) (arg : DefExpr)
    | eBinary (op : BinOp) (lhs rhs : DefExpr)
    | eIf (cond thenBr elseBr : DefExpr)
    | eElse (scrut : DefExpr) (atom : AtomId) (fallback : DefExpr)
    | eArrayEmpty
    | eArrayPush (arr elem : DefExpr)
    | eIndex (arr idx : DefExpr)
    | eField (recv : DefExpr) (fieldId : SymId)
    | eLambdaApply (param : SymId) (body arg : DefExpr)
    | eStructCtor (structId : SymId) (args : ArgList)
    | eCall (callee : SymId) (args : ArgList)
    deriving DecidableEq

  inductive ArgList where
    | nil
    | cons (label : Option SymId) (expr : DefExpr) (rest : ArgList)
    deriving DecidableEq
end

def argListLabels : ArgList → List (Option SymId)
  | .nil => []
  | .cons lbl _ rest => lbl :: argListLabels rest

/-! ## 3. Multi-Module Program Representation -/

abbrev Env := List (SymId × Val)

structure ParamDecl where
  name : SymId
  ty : S1Type
  defaultExpr : Option DefExpr
  deriving DecidableEq

structure FnDecl where
  name : SymId
  unitIdx : Nat
  params : List ParamDecl
  retTy : S1Type
  body : DefExpr
  deriving DecidableEq

structure StructFieldDecl where
  name : SymId
  ty : S1Type
  defaultExpr : Option DefExpr
  deriving DecidableEq

structure StructDecl where
  name : SymId
  fields : List StructFieldDecl
  deriving DecidableEq

structure ModuleScope where
  unitIdx : Nat
  consts : Env
  fns : List FnDecl
  structs : List StructDecl
  deriving DecidableEq

structure Program where
  units : List ModuleScope
  deriving DecidableEq

/-! ## 4. Environment, Module, Type, Range, and Failure Helpers -/

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (y == x) || memNat x ys

def lookupEnv (name : SymId) : Env → Option Val
  | [] => none
  | (k, v) :: rest => if k == name then some v else lookupEnv name rest

def lookupFieldPrim (name : SymId) : List (SymId × PrimVal) → Option PrimVal
  | [] => none
  | (k, v) :: rest => if k == name then some v else lookupFieldPrim name rest

def lookupFn (name : SymId) : List FnDecl → Option FnDecl
  | [] => none
  | f :: rest => if f.name == name then some f else lookupFn name rest

def lookupStruct (name : SymId) : List StructDecl → Option StructDecl
  | [] => none
  | s :: rest => if s.name == name then some s else lookupStruct name rest

def lookupUnit (idx : Nat) : List ModuleScope → Option ModuleScope
  | [] => none
  | u :: rest => if u.unitIdx == idx then some u else lookupUnit idx rest

def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGetOpt xs n

def lookupNameInScope (modScope : ModuleScope) (pe : Env) (name : SymId) : Option Val :=
  match lookupEnv name pe with
  | some v => some v
  | none => lookupEnv name modScope.consts

/-- Mirrors `def_check_param_range` in `lower_compat.zed`. -/
def checkParamRange (ty : S1Type) (v : Val) : EvalRes Val :=
  match ty, v with
  | .tRange lo hi, .vPrim (.pvInt z) =>
      if decide (lo ≤ z) && decide (z ≤ hi) then .ok (.vPrim (.pvInt z))
      else .err (.errRangeViolation lo hi z)
  | .tRange _ _, .vFail a => .ok (.vFail a)
  | .tRange _ _, _ => .err .errTypeMismatch
  | _, v => .ok v

/-- Mirrors `def_check_failure_handled` in `lower_compat.zed`. -/
def checkFailureHandled (ty : S1Type) (v : Val) : EvalRes Val :=
  match v with
  | .vFail a =>
      match ty with
      | .tResult _ atoms =>
          if memNat a atoms then .ok (.vFail a)
          else .err (.errUnhandledFailure a)
      | .tAny => .ok (.vFail a)
      | _ => .err (.errUnhandledFailure a)
  | _ => .ok v

/-- Combined S41 post-evaluation check for a parameter or struct field. -/
def checkSlotValue (ty : S1Type) (v : Val) : EvalRes Val :=
  match checkFailureHandled ty v with
  | .err e => .err e
  | .ok v1 => checkParamRange ty v1

/-! ## 5. Call-Argument Slot Planning (`planCallSlots`) -/

inductive SlotSource where
  | supplied (argIdx : Nat)
  | useDefault
  deriving DecidableEq

def findParamIdx (name : SymId) : List ParamDecl → Nat → Option Nat
  | [], _ => none
  | p :: rest, i => if p.name == name then some i else findParamIdx name rest (i + 1)

def lookupSlotBinding (slotIdx : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (s, a) :: rest => if s == slotIdx then some a else lookupSlotBinding slotIdx rest

def bindCallLabelsAux (params : List ParamDecl) :
    List (Option SymId) → Nat → Bool → List (Nat × Nat) → EvalRes (List (Nat × Nat))
  | [], _, _, acc => .ok acc
  | none :: rest, argIdx, seenNamed, acc =>
      if seenNamed then .err .errPositionalAfterNamed
      else if argIdx < params.length then
        match lookupSlotBinding argIdx acc with
        | some _ =>
            .err (.errDuplicateArg (match listGetOpt params argIdx with | some p => p.name | none => 0))
        | none => bindCallLabelsAux params rest (argIdx + 1) false ((argIdx, argIdx) :: acc)
      else .err .errArityMismatch
  | some lbl :: rest, argIdx, _, acc =>
      match findParamIdx lbl params 0 with
      | none => .err (.errUnknownLabel lbl)
      | some slotIdx =>
          match lookupSlotBinding slotIdx acc with
          | some _ => .err (.errDuplicateArg lbl)
          | none => bindCallLabelsAux params rest (argIdx + 1) true ((slotIdx, argIdx) :: acc)

def buildSlotPlanAux (bindings : List (Nat × Nat)) : List ParamDecl → Nat → EvalRes (List SlotSource)
  | [], _ => .ok []
  | p :: rest, idx =>
      let srcRes : EvalRes SlotSource :=
        match lookupSlotBinding idx bindings with
        | some argIdx => .ok (.supplied argIdx)
        | none =>
            match p.defaultExpr with
            | some _ => .ok .useDefault
            | none => .err (.errMissingDefault p.name)
      match srcRes with
      | .err e => .err e
      | .ok src =>
          match buildSlotPlanAux bindings rest (idx + 1) with
          | .err e => .err e
          | .ok tl => .ok (src :: tl)

def planCallSlots (params : List ParamDecl) (labels : List (Option SymId)) :
    EvalRes (List SlotSource) :=
  match bindCallLabelsAux params labels 0 false [] with
  | .err e => .err e
  | .ok bindings => buildSlotPlanAux bindings params 0

/-! ## 6. Operational Semantics of S41 Default-Arg Evaluation -/

def applyUnary (op : UnOp) (v : Val) : EvalRes Val :=
  match v with
  | .vFail a => .ok (.vFail a)
  | .vPrim (.pvInt z) =>
      match op with
      | .uNeg => .ok (.vInt (-z))
      | .uNot => .err .errTypeMismatch
  | .vPrim (.pvBool b) =>
      match op with
      | .uNot => .ok (.vBool (!b))
      | .uNeg => .err .errTypeMismatch
  | _ => .err .errTypeMismatch

def applyBinary (op : BinOp) (lv rv : Val) : EvalRes Val :=
  match lv with
  | .vFail a => .ok (.vFail a)
  | _ =>
      match rv with
      | .vFail a => .ok (.vFail a)
      | _ =>
          match op, lv, rv with
          | .bAdd, .vPrim (.pvInt x), .vPrim (.pvInt y) => .ok (.vInt (x + y))
          | .bSub, .vPrim (.pvInt x), .vPrim (.pvInt y) => .ok (.vInt (x - y))
          | .bMul, .vPrim (.pvInt x), .vPrim (.pvInt y) => .ok (.vInt (x * y))
          | .bDiv, .vPrim (.pvInt x), .vPrim (.pvInt y) =>
              if decide (y = 0) then .ok (.vFail atomDivByZero) else .ok (.vInt (x / y))
          | .bMod, .vPrim (.pvInt x), .vPrim (.pvInt y) =>
              if decide (y = 0) then .ok (.vFail atomDivByZero) else .ok (.vInt (x % y))
          | .bEq, .vPrim (.pvInt x), .vPrim (.pvInt y) => .ok (.vBool (decide (x = y)))
          | .bEq, .vPrim (.pvBool x), .vPrim (.pvBool y) => .ok (.vBool (x == y))
          | .bLt, .vPrim (.pvInt x), .vPrim (.pvInt y) => .ok (.vBool (decide (x < y)))
          | .bLe, .vPrim (.pvInt x), .vPrim (.pvInt y) => .ok (.vBool (decide (x ≤ y)))
          | .bAnd, .vPrim (.pvBool x), .vPrim (.pvBool y) => .ok (.vBool (x && y))
          | .bOr, .vPrim (.pvBool x), .vPrim (.pvBool y) => .ok (.vBool (x || y))
          | _, _, _ => .err .errTypeMismatch

def bindProvidedStructFields (sdecl : StructDecl) :
    List (Option SymId) → List Val → Nat → Env → Env
  | [], _, _, fe => fe
  | _, [], _, fe => fe
  | lbl :: lrest, v :: vrest, k, fe =>
      let fnameOpt : Option SymId :=
        match lbl with
        | some s => some s
        | none =>
            match listGetOpt sdecl.fields k with
            | some fd => some fd.name
            | none => none
      let fe' := match fnameOpt with | some fnm => (fnm, v) :: fe | none => fe
      bindProvidedStructFields sdecl lrest vrest (k + 1) fe'

def isFieldProvidedAux (sdecl : StructDecl) (fname : SymId) :
    List (Option SymId) → Nat → Bool
  | [], _ => false
  | lbl :: rest, k =>
      let hit : Bool :=
        match lbl with
        | some s => s == fname
        | none =>
            match listGetOpt sdecl.fields k with
            | some fd => fd.name == fname
            | none => false
      if hit then true else isFieldProvidedAux sdecl fname rest (k + 1)

def isFieldProvided (sdecl : StructDecl) (labels : List (Option SymId)) (fname : SymId) : Bool :=
  isFieldProvidedAux sdecl fname labels 0

def bindParams : List ParamDecl → List Val → Env
  | [], _ => []
  | _, [] => []
  | p :: ps, v :: vs => (p.name, v) :: bindParams ps vs

mutual

/-- Evaluates a `DefExpr` strictly in `modScope` with local parameter env `pe`. -/
def evalDefExpr (prog : Program) (modScope : ModuleScope) (pe : Env) :
    Nat → DefExpr → EvalRes Val
  | 0, _ => .err .errFuelExhausted
  | fuel + 1, e =>
      match e with
      | .eInt z => .ok (.vInt z)
      | .eBool b => .ok (.vBool b)
      | .eVar name =>
          match lookupNameInScope modScope pe name with
          | some v => .ok v
          | none => .err (.errUnboundVar name)
      | .eUnary op arg =>
          match evalDefExpr prog modScope pe fuel arg with
          | .err er => .err er
          | .ok v => applyUnary op v
      | .eBinary op lhs rhs =>
          match evalDefExpr prog modScope pe fuel lhs with
          | .err er => .err er
          | .ok lv =>
              match evalDefExpr prog modScope pe fuel rhs with
              | .err er => .err er
              | .ok rv => applyBinary op lv rv
      | .eIf cond thenBr elseBr =>
          match evalDefExpr prog modScope pe fuel cond with
          | .err er => .err er
          | .ok (.vFail a) => .ok (.vFail a)
          | .ok (.vPrim (.pvBool true)) => evalDefExpr prog modScope pe fuel thenBr
          | .ok (.vPrim (.pvBool false)) => evalDefExpr prog modScope pe fuel elseBr
          | .ok _ => .err .errTypeMismatch
      | .eElse scrut atom fallback =>
          match evalDefExpr prog modScope pe fuel scrut with
          | .err er => .err er
          | .ok (.vFail a) =>
              if a == atom then evalDefExpr prog modScope pe fuel fallback
              else .ok (.vFail a)
          | .ok v => .ok v
      | .eArrayEmpty => .ok (.vArray [])
      | .eArrayPush arr elem =>
          match evalDefExpr prog modScope pe fuel arr with
          | .err er => .err er
          | .ok (.vFail a) => .ok (.vFail a)
          | .ok (.vArray xs) =>
              match evalDefExpr prog modScope pe fuel elem with
              | .err er => .err er
              | .ok (.vFail a) => .ok (.vFail a)
              | .ok (.vPrim p) => .ok (.vArray (xs ++ [p]))
              | .ok _ => .err .errTypeMismatch
          | .ok _ => .err .errTypeMismatch
      | .eIndex arr idx =>
          match evalDefExpr prog modScope pe fuel arr with
          | .err er => .err er
          | .ok (.vFail a) => .ok (.vFail a)
          | .ok (.vArray xs) =>
              match evalDefExpr prog modScope pe fuel idx with
              | .err er => .err er
              | .ok (.vFail a) => .ok (.vFail a)
              | .ok (.vPrim (.pvInt i)) =>
                  if decide (0 ≤ i) then
                    match listGetOpt xs i.toNat with
                    | some p => .ok (.vPrim p)
                    | none => .ok (.vFail atomOutOfBounds)
                  else .ok (.vFail atomOutOfBounds)
              | .ok _ => .err .errTypeMismatch
          | .ok _ => .err .errTypeMismatch
      | .eField recv fname =>
          match evalDefExpr prog modScope pe fuel recv with
          | .err er => .err er
          | .ok (.vFail a) => .ok (.vFail a)
          | .ok (.vStruct sn fs) =>
              match lookupFieldPrim fname fs with
              | some p => .ok (.vPrim p)
              | none => .err (.errUnknownField sn fname)
          | .ok _ => .err .errTypeMismatch
      | .eLambdaApply param body arg =>
          match evalDefExpr prog modScope pe fuel arg with
          | .err er => .err er
          | .ok av => evalDefExpr prog modScope ((param, av) :: pe) fuel body
      | .eStructCtor sname args =>
          match lookupStruct sname modScope.structs with
          | none => .err (.errUnknownStruct sname)
          | some sdecl =>
              match evalArgList prog modScope pe fuel args with
              | .err er => .err er
              | .ok avs =>
                  let labels := argListLabels args
                  let initEnv := bindProvidedStructFields sdecl labels avs 0 pe
                  match fillStructFields prog modScope sdecl labels initEnv fuel sdecl.fields with
                  | .err er => .err er
                  | .ok fieldVals => .ok (.vStruct sdecl.name fieldVals)
      | .eCall callee args =>
          match lookupFn callee modScope.fns with
          | none => .err (.errUnknownFn callee)
          | some fdecl =>
              match evalArgList prog modScope pe fuel args with
              | .err er => .err er
              | .ok avs =>
                  let labels := argListLabels args
                  match fillCallArgs prog fdecl labels avs fuel with
                  | .err er => .err er
                  | .ok filled =>
                      match lookupUnit fdecl.unitIdx prog.units with
                      | none => .err (.errUnknownUnit fdecl.unitIdx)
                      | some calleeUnit =>
                          let bodyEnv := bindParams fdecl.params filled
                          evalDefExpr prog calleeUnit bodyEnv fuel fdecl.body

def evalArgList (prog : Program) (modScope : ModuleScope) (pe : Env) :
    Nat → ArgList → EvalRes (List Val)
  | _, .nil => .ok []
  | 0, .cons _ _ _ => .err .errFuelExhausted
  | fuel + 1, .cons _ ex rest =>
      match evalDefExpr prog modScope pe fuel ex with
      | .err er => .err er
      | .ok v =>
          match evalArgList prog modScope pe fuel rest with
          | .err er => .err er
          | .ok vs => .ok (v :: vs)

def fillStructFields (prog : Program) (modScope : ModuleScope) (sdecl : StructDecl)
    (labels : List (Option SymId)) (fe : Env) :
    Nat → List StructFieldDecl → EvalRes (List (SymId × PrimVal))
  | _, [] => .ok []
  | 0, _ :: _ => .err .errFuelExhausted
  | fuel + 1, fd :: rest =>
      if isFieldProvided sdecl labels fd.name then
        match lookupEnv fd.name fe with
        | none => .err (.errMissingDefault fd.name)
        | some v =>
            match checkSlotValue fd.ty v with
            | .err er => .err er
            | .ok (.vPrim p) =>
                match fillStructFields prog modScope sdecl labels ((fd.name, .vPrim p) :: fe) fuel rest with
                | .err er => .err er
                | .ok tl => .ok ((fd.name, p) :: tl)
            | .ok _ => .err .errTypeMismatch
      else
        match fd.defaultExpr with
        | none => .err (.errMissingDefault fd.name)
        | some de =>
            match evalDefExpr prog modScope fe fuel de with
            | .err er => .err er
            | .ok v =>
                match checkSlotValue fd.ty v with
                | .err er => .err er
                | .ok (.vPrim p) =>
                    match fillStructFields prog modScope sdecl labels ((fd.name, .vPrim p) :: fe) fuel rest with
                    | .err er => .err er
                    | .ok tl => .ok ((fd.name, p) :: tl)
                | .ok _ => .err .errTypeMismatch

/-- Fills parameter slots in declaration order using `calleeUnit` and accumulating
    earlier parameter bindings in `pe` (mirrors `fill_call_args_d` in `lower_call_args.zed`). -/
def fillSlotsLoop (prog : Program) (calleeUnit : ModuleScope) (supplied : List Val) :
    List ParamDecl → List SlotSource → Env → Nat → EvalRes (List Val)
  | [], [], _, _ => .ok []
  | _, _, _, 0 => .err .errFuelExhausted
  | p :: ps, .supplied argIdx :: ss, pe, fuel + 1 =>
      match listGetOpt supplied argIdx with
      | none => .err .errArityMismatch
      | some v =>
          match checkSlotValue p.ty v with
          | .err er => .err er
          | .ok v' =>
              let pe' := (p.name, v') :: pe
              match fillSlotsLoop prog calleeUnit supplied ps ss pe' fuel with
              | .err er => .err er
              | .ok tl => .ok (v' :: tl)
  | p :: ps, .useDefault :: ss, pe, fuel + 1 =>
      match p.defaultExpr with
      | none => .err (.errMissingDefault p.name)
      | some de =>
          match evalDefExpr prog calleeUnit pe fuel de with
          | .err er => .err er
          | .ok dv =>
              match checkSlotValue p.ty dv with
              | .err er => .err er
              | .ok dv' =>
                  let pe' := (p.name, dv') :: pe
                  match fillSlotsLoop prog calleeUnit supplied ps ss pe' fuel with
                  | .err er => .err er
                  | .ok tl => .ok (dv' :: tl)
  | _, _, _, _ => .err .errArityMismatch

/-- Top-level S41 call-argument filler: switches to callee's defining module
    `units[fdecl.unitIdx]` and fills omitted defaults with earlier params bound. -/
def fillCallArgs (prog : Program) (fdecl : FnDecl) (labels : List (Option SymId))
    (supplied : List Val) : Nat → EvalRes (List Val)
  | 0 => .err .errFuelExhausted
  | fuel + 1 =>
      match lookupUnit fdecl.unitIdx prog.units with
      | none => .err (.errUnknownUnit fdecl.unitIdx)
      | some calleeUnit =>
          match planCallSlots fdecl.params labels with
          | .err er => .err er
          | .ok plan => fillSlotsLoop prog calleeUnit supplied fdecl.params plan [] fuel

end

/-- Full call-site evaluation: evaluates supplied args in CALLER scope
    `(callerUnit, callerLocals)`, then fills omitted defaults in CALLEE scope
    `(units[fdecl.unitIdx], earlierParams)`. -/
def evalCallFromCaller (prog : Program) (callerUnit : ModuleScope) (callerLocals : Env)
    (fdecl : FnDecl) (args : ArgList) (fuel : Nat) : EvalRes (List Val) :=
  match evalArgList prog callerUnit callerLocals fuel args with
  | .err er => .err er
  | .ok supplied =>
      let labels := argListLabels args
      fillCallArgs prog fdecl labels supplied fuel

/-! ## 7. Buggy Reference Models (for Counterexample Refutations) -/

/-- Buggy model A: evaluates omitted defaults in CALLER module scope + caller locals. -/
def fillCallArgsCallerScopeBug (prog : Program) (callerUnit : ModuleScope) (callerLocals : Env)
    (fdecl : FnDecl) (labels : List (Option SymId)) (supplied : List Val) :
    Nat → EvalRes (List Val)
  | 0 => .err .errFuelExhausted
  | fuel + 1 =>
      match planCallSlots fdecl.params labels with
      | .err er => .err er
      | .ok plan => fillSlotsLoop prog callerUnit supplied fdecl.params plan callerLocals fuel

/-- Buggy model B: evaluates omitted defaults in callee module scope, but NEVER
    binds earlier parameters into `pe` (always uses empty `[]`). -/
def fillSlotsEmptyParamEnvBug (prog : Program) (calleeUnit : ModuleScope) (supplied : List Val) :
    List ParamDecl → List SlotSource → Nat → EvalRes (List Val)
  | [], [], _ => .ok []
  | _, _, 0 => .err .errFuelExhausted
  | p :: ps, .supplied argIdx :: ss, fuel + 1 =>
      match listGetOpt supplied argIdx with
      | none => .err .errArityMismatch
      | some v =>
          match checkSlotValue p.ty v with
          | .err er => .err er
          | .ok v' =>
              match fillSlotsEmptyParamEnvBug prog calleeUnit supplied ps ss fuel with
              | .err er => .err er
              | .ok tl => .ok (v' :: tl)
  | p :: ps, .useDefault :: ss, fuel + 1 =>
      match p.defaultExpr with
      | none => .err (.errMissingDefault p.name)
      | some de =>
          match evalDefExpr prog calleeUnit [] fuel de with
          | .err er => .err er
          | .ok dv =>
              match checkSlotValue p.ty dv with
              | .err er => .err er
              | .ok dv' =>
                  match fillSlotsEmptyParamEnvBug prog calleeUnit supplied ps ss fuel with
                  | .err er => .err er
                  | .ok tl => .ok (dv' :: tl)
  | _, _, _ => .err .errArityMismatch

def fillCallArgsEmptyParamEnvBug (prog : Program) (fdecl : FnDecl)
    (labels : List (Option SymId)) (supplied : List Val) : Nat → EvalRes (List Val)
  | 0 => .err .errFuelExhausted
  | fuel + 1 =>
      match lookupUnit fdecl.unitIdx prog.units with
      | none => .err (.errUnknownUnit fdecl.unitIdx)
      | some calleeUnit =>
          match planCallSlots fdecl.params labels with
          | .err er => .err er
          | .ok plan => fillSlotsEmptyParamEnvBug prog calleeUnit supplied fdecl.params plan fuel

/-! ## 8. Static Well-Scopedness & Value-Type Predicates -/

mutual
  def exprVarsIn (allowed : List SymId) : DefExpr → Bool
    | .eInt _ => true
    | .eBool _ => true
    | .eVar name => memNat name allowed
    | .eUnary _ arg => exprVarsIn allowed arg
    | .eBinary _ lhs rhs => exprVarsIn allowed lhs && exprVarsIn allowed rhs
    | .eIf c t e => exprVarsIn allowed c && exprVarsIn allowed t && exprVarsIn allowed e
    | .eElse s _ fb => exprVarsIn allowed s && exprVarsIn allowed fb
    | .eArrayEmpty => true
    | .eArrayPush a x => exprVarsIn allowed a && exprVarsIn allowed x
    | .eIndex a i => exprVarsIn allowed a && exprVarsIn allowed i
    | .eField r _ => exprVarsIn allowed r
    | .eLambdaApply p b a => exprVarsIn allowed a && exprVarsIn (p :: allowed) b
    | .eStructCtor _ args => argListVarsIn allowed args
    | .eCall _ args => argListVarsIn allowed args

  def argListVarsIn (allowed : List SymId) : ArgList → Bool
    | .nil => true
    | .cons _ ex rest => exprVarsIn allowed ex && argListVarsIn allowed rest
end

def allSlotValuesValid : List ParamDecl → List Val → Prop
  | [], [] => True
  | p :: ps, v :: vs => checkSlotValue p.ty v = .ok v ∧ allSlotValuesValid ps vs
  | _, _ => False

/-! ## 9. Core Soundness, Isolation, Preservation, and Congruence Theorems -/

private theorem nat_beq_self (n : Nat) : (n == n) = true := Nat.beq_refl n

/-- Helper: `lookupNameInScope` prefers `pe` over `modScope.consts`. -/
theorem lookupNameInScope_param_shadows_const (modScope : ModuleScope) (pe : Env)
    (name : SymId) (v : Val) (h : lookupEnv name pe = some v) :
    lookupNameInScope modScope pe name = some v := by
  unfold lookupNameInScope
  rw [h]

/-- Helper: `lookupNameInScope` falls back to `modScope.consts` when not in `pe`. -/
theorem lookupNameInScope_falls_back_to_const (modScope : ModuleScope) (pe : Env)
    (name : SymId) (h : lookupEnv name pe = none) :
    lookupNameInScope modScope pe name = lookupEnv name modScope.consts := by
  unfold lookupNameInScope
  rw [h]

/-- Helper: binding `(name, v)` at the head of `pe` immediately makes `name` resolve to `v`. -/
theorem lookupEnv_cons_eq (name : SymId) (v : Val) (pe : Env) :
    lookupEnv name ((name, v) :: pe) = some v := by
  simp only [lookupEnv, nat_beq_self, ↓reduceIte]

/-- Helper: binding a distinct variable `(k, v)` preserves lookup of `name`. -/
theorem lookupEnv_cons_ne (name k : SymId) (v : Val) (pe : Env) (hne : (k == name) = false) :
    lookupEnv name ((k, v) :: pe) = lookupEnv name pe := by
  simp [lookupEnv, hne]

/-- Helper: `checkParamRange` is idempotent on accepted values. -/
theorem checkParamRange_ok_eq (ty : S1Type) (v v' : Val)
    (h : checkParamRange ty v = .ok v') : v' = v := by
  cases ty with
  | tRange lo hi =>
      cases v with
      | vPrim p =>
          cases p with
          | pvInt z =>
              cases hc : (decide (lo ≤ z) && decide (z ≤ hi)) with
              | true => simp [checkParamRange, hc] at h; exact h.symm
              | false => simp [checkParamRange, hc] at h
          | pvBool b => simp [checkParamRange] at h
      | vArray xs => simp [checkParamRange] at h
      | vStruct sn fs => simp [checkParamRange] at h
      | vFail a => simp [checkParamRange] at h; exact h.symm
  | tInt => simp [checkParamRange] at h; exact h.symm
  | tBool => simp [checkParamRange] at h; exact h.symm
  | tAny => simp [checkParamRange] at h; exact h.symm
  | tArray e => simp [checkParamRange] at h; exact h.symm
  | tStruct n => simp [checkParamRange] at h; exact h.symm
  | tResult okTy atoms => simp [checkParamRange] at h; exact h.symm

/-- Helper: `checkFailureHandled` is idempotent on accepted values. -/
theorem checkFailureHandled_ok_eq (ty : S1Type) (v v' : Val)
    (h : checkFailureHandled ty v = .ok v') : v' = v := by
  cases v with
  | vPrim p => simp [checkFailureHandled] at h; exact h.symm
  | vArray xs => simp [checkFailureHandled] at h; exact h.symm
  | vStruct sn fs => simp [checkFailureHandled] at h; exact h.symm
  | vFail a =>
      cases ty with
      | tAny => simp [checkFailureHandled] at h; exact h.symm
      | tResult okTy atoms =>
          cases hm : memNat a atoms with
          | true => simp [checkFailureHandled, hm] at h; exact h.symm
          | false => simp [checkFailureHandled, hm] at h
      | tInt => simp [checkFailureHandled] at h
      | tBool => simp [checkFailureHandled] at h
      | tArray e => simp [checkFailureHandled] at h
      | tStruct n => simp [checkFailureHandled] at h
      | tRange lo hi => simp [checkFailureHandled] at h

/-- Helper: `checkSlotValue` preserves the value whenever it succeeds. -/
theorem checkSlotValue_ok_eq (ty : S1Type) (v v' : Val)
    (h : checkSlotValue ty v = .ok v') : v' = v := by
  unfold checkSlotValue at h
  cases hf : checkFailureHandled ty v with
  | err e => rw [hf] at h; cases h
  | ok v1 =>
      rw [hf] at h
      have h1 : v1 = v := checkFailureHandled_ok_eq ty v v1 hf
      have h2 : v' = v1 := checkParamRange_ok_eq ty v1 v' h
      rw [h2, h1]

/-- **Theorem 1 (Caller-Scope Isolation of Default Evaluation):**
    Once supplied arguments are evaluated, `fillCallArgs` depends solely on
    `prog`, `fdecl`, `labels`, `supplied`, and `fuel`. Varying `callerUnit` or
    `callerLocals` in `evalCallFromCaller` cannot alter the filled arguments as
    long as the caller-side supplied argument expressions evaluate to the same
    values. -/
theorem fillCallArgs_caller_scope_invariant
    (prog : Program) (callerUnit₁ callerUnit₂ : ModuleScope)
    (callerLocals₁ callerLocals₂ : Env) (fdecl : FnDecl)
    (args : ArgList) (supplied : List Val) (fuel : Nat)
    (h1 : evalArgList prog callerUnit₁ callerLocals₁ fuel args = .ok supplied)
    (h2 : evalArgList prog callerUnit₂ callerLocals₂ fuel args = .ok supplied) :
    evalCallFromCaller prog callerUnit₁ callerLocals₁ fdecl args fuel =
    evalCallFromCaller prog callerUnit₂ callerLocals₂ fdecl args fuel := by
  unfold evalCallFromCaller
  rw [h1, h2]

/-- **Theorem 2 (Callee-Unit Independence from Unrelated Modules):**
    Prepending or modifying another module in `prog.units` with a different
    `unitIdx` does not change `lookupUnit idx`. -/
theorem lookupUnit_cons_ne (idx : Nat) (u : ModuleScope) (rest : List ModuleScope)
    (hne : (u.unitIdx == idx) = false) :
    lookupUnit idx (u :: rest) = lookupUnit idx rest := by
  simp [lookupUnit, hne]

/-- **Theorem 3 (Arity / Length Preservation of `fillSlotsLoop`):**
    Whenever `fillSlotsLoop` succeeds with `.ok vals`, `vals.length = params.length`. -/
theorem fillSlotsLoop_length
    (prog : Program) (calleeUnit : ModuleScope) (supplied : List Val) :
    ∀ (params : List ParamDecl) (plan : List SlotSource) (pe : Env) (fuel : Nat) (vals : List Val),
      fillSlotsLoop prog calleeUnit supplied params plan pe fuel = .ok vals →
      vals.length = params.length
  | [], [], _, _, vals, h => by
      simp [fillSlotsLoop] at h
      cases h
      rfl
  | [], _ :: _, _, 0, _, h => by simp [fillSlotsLoop] at h
  | [], _ :: _, _, _ + 1, _, h => by simp [fillSlotsLoop] at h
  | _ :: _, [], _, 0, _, h => by simp [fillSlotsLoop] at h
  | _ :: _, [], _, _ + 1, _, h => by simp [fillSlotsLoop] at h
  | _ :: _, _ :: _, _, 0, _, h => by simp [fillSlotsLoop] at h
  | p :: ps, .supplied argIdx :: ss, pe, fuel + 1, vals, h => by
      simp [fillSlotsLoop] at h
      cases hg : listGetOpt supplied argIdx with
      | none => rw [hg] at h; cases h
      | some v =>
          rw [hg] at h; dsimp only at h
          cases hc : checkSlotValue p.ty v with
          | err e => rw [hc] at h; cases h
          | ok v' =>
              rw [hc] at h; dsimp only at h
              cases ht : fillSlotsLoop prog calleeUnit supplied ps ss ((p.name, v') :: pe) fuel with
              | err e => rw [ht] at h; cases h
              | ok tl =>
                  rw [ht] at h
                  cases h
                  have ih := fillSlotsLoop_length prog calleeUnit supplied ps ss ((p.name, v') :: pe) fuel tl ht
                  simp [ih]
  | p :: ps, .useDefault :: ss, pe, fuel + 1, vals, h => by
      simp [fillSlotsLoop] at h
      cases hd : p.defaultExpr with
      | none => rw [hd] at h; cases h
      | some de =>
          rw [hd] at h; dsimp only at h
          cases he : evalDefExpr prog calleeUnit pe fuel de with
          | err e => rw [he] at h; cases h
          | ok dv =>
              rw [he] at h; dsimp only at h
              cases hc : checkSlotValue p.ty dv with
              | err e => rw [hc] at h; cases h
              | ok dv' =>
                  rw [hc] at h; dsimp only at h
                  cases ht : fillSlotsLoop prog calleeUnit supplied ps ss ((p.name, dv') :: pe) fuel with
                  | err e => rw [ht] at h; cases h
                  | ok tl =>
                      rw [ht] at h
                      cases h
                      have ih := fillSlotsLoop_length prog calleeUnit supplied ps ss ((p.name, dv') :: pe) fuel tl ht
                      simp [ih]

/-- **Theorem 4 (Top-level Length Preservation of `fillCallArgs`):**
    Any successful `fillCallArgs` call returns exactly `fdecl.params.length` values. -/
theorem fillCallArgs_length
    (prog : Program) (fdecl : FnDecl) (labels : List (Option SymId))
    (supplied : List Val) (fuel : Nat) (vals : List Val)
    (h : fillCallArgs prog fdecl labels supplied fuel = .ok vals) :
    vals.length = fdecl.params.length := by
  cases fuel with
  | zero => simp [fillCallArgs] at h
  | succ f =>
      simp [fillCallArgs] at h
      cases hu : lookupUnit fdecl.unitIdx prog.units with
      | none => rw [hu] at h; cases h
      | some calleeUnit =>
          rw [hu] at h; dsimp only at h
          cases hp : planCallSlots fdecl.params labels with
          | err e => rw [hp] at h; cases h
          | ok plan =>
              rw [hp] at h
              exact fillSlotsLoop_length prog calleeUnit supplied fdecl.params plan [] f vals h

/-- **Theorem 5 (All Filled Slot Values Satisfy Range & Failure-Handling Checks):**
    Every value produced by `fillSlotsLoop` passes `checkSlotValue p.ty v = .ok v`. -/
theorem fillSlotsLoop_all_valid
    (prog : Program) (calleeUnit : ModuleScope) (supplied : List Val) :
    ∀ (params : List ParamDecl) (plan : List SlotSource) (pe : Env) (fuel : Nat) (vals : List Val),
      fillSlotsLoop prog calleeUnit supplied params plan pe fuel = .ok vals →
      allSlotValuesValid params vals
  | [], [], _, _, vals, h => by
      simp [fillSlotsLoop] at h
      cases h
      trivial
  | [], _ :: _, _, 0, _, h => by simp [fillSlotsLoop] at h
  | [], _ :: _, _, _ + 1, _, h => by simp [fillSlotsLoop] at h
  | _ :: _, [], _, 0, _, h => by simp [fillSlotsLoop] at h
  | _ :: _, [], _, _ + 1, _, h => by simp [fillSlotsLoop] at h
  | _ :: _, _ :: _, _, 0, _, h => by simp [fillSlotsLoop] at h
  | p :: ps, .supplied argIdx :: ss, pe, fuel + 1, vals, h => by
      simp [fillSlotsLoop] at h
      cases hg : listGetOpt supplied argIdx with
      | none => rw [hg] at h; cases h
      | some v =>
          rw [hg] at h; dsimp only at h
          cases hc : checkSlotValue p.ty v with
          | err e => rw [hc] at h; cases h
          | ok v' =>
              rw [hc] at h; dsimp only at h
              cases ht : fillSlotsLoop prog calleeUnit supplied ps ss ((p.name, v') :: pe) fuel with
              | err e => rw [ht] at h; cases h
              | ok tl =>
                  rw [ht] at h
                  cases h
                  have heq : v' = v := checkSlotValue_ok_eq p.ty v v' hc
                  constructor
                  · subst heq; exact hc
                  · exact fillSlotsLoop_all_valid prog calleeUnit supplied ps ss ((p.name, v') :: pe) fuel tl ht
  | p :: ps, .useDefault :: ss, pe, fuel + 1, vals, h => by
      simp [fillSlotsLoop] at h
      cases hd : p.defaultExpr with
      | none => rw [hd] at h; cases h
      | some de =>
          rw [hd] at h; dsimp only at h
          cases he : evalDefExpr prog calleeUnit pe fuel de with
          | err e => rw [he] at h; cases h
          | ok dv =>
              rw [he] at h; dsimp only at h
              cases hc : checkSlotValue p.ty dv with
              | err e => rw [hc] at h; cases h
              | ok dv' =>
                  rw [hc] at h; dsimp only at h
                  cases ht : fillSlotsLoop prog calleeUnit supplied ps ss ((p.name, dv') :: pe) fuel with
                  | err e => rw [ht] at h; cases h
                  | ok tl =>
                      rw [ht] at h
                      cases h
                      have heq : dv' = dv := checkSlotValue_ok_eq p.ty dv dv' hc
                      constructor
                      · subst heq; exact hc
                      · exact fillSlotsLoop_all_valid prog calleeUnit supplied ps ss ((p.name, dv') :: pe) fuel tl ht

/-- **Theorem 6 (Fail-Closed Range Soundness):**
    If a parameter has type `S1Type.tRange lo hi` and `checkSlotValue (.tRange lo hi) v = .ok v`,
    then `v` is an integer `.vInt z` satisfying `lo ≤ z ∧ z ≤ hi`. -/
theorem checkSlotValue_range_bounds (lo hi : Int) (v : Val)
    (h : checkSlotValue (.tRange lo hi) v = .ok v) :
    ∃ z : Int, v = .vInt z ∧ lo ≤ z ∧ z ≤ hi := by
  unfold checkSlotValue at h
  cases v with
  | vPrim p =>
      cases p with
      | pvInt z =>
          unfold checkFailureHandled checkParamRange at h
          dsimp only at h
          cases hlo : decide (lo ≤ z) with
          | false => rw [hlo] at h; cases h
          | true =>
              cases hhi : decide (z ≤ hi) with
              | false => rw [hlo, hhi] at h; cases h
              | true => exact ⟨z, rfl, of_decide_eq_true hlo, of_decide_eq_true hhi⟩
      | pvBool b => unfold checkFailureHandled checkParamRange at h; cases h
  | vArray xs => unfold checkFailureHandled checkParamRange at h; cases h
  | vStruct sn fs => unfold checkFailureHandled checkParamRange at h; cases h
  | vFail a => unfold checkFailureHandled at h; cases h

/-- **Theorem 7 (Fail-Closed Unhandled Failure Soundness):**
    If a non-`tResult`, non-`tAny` parameter receives a failure atom `.vFail a`,
    `checkSlotValue` unconditionally fails closed with `.err (.errUnhandledFailure a)`. -/
theorem checkSlotValue_rejects_unhandled_failure_int (a : AtomId) :
    checkSlotValue .tInt (.vFail a) = .err (.errUnhandledFailure a) := by
  rfl

theorem checkSlotValue_rejects_unhandled_failure_range (lo hi : Int) (a : AtomId) :
    checkSlotValue (.tRange lo hi) (.vFail a) = .err (.errUnhandledFailure a) := by
  rfl

/-- **Theorem 8 (Explicit `#else` Recovery Eliminates Failure Atom):**
    If a scrutinee evaluates to `.vFail atom`, `DefExpr.eElse scrut atom fallback`
    catches the failure and evaluates `fallback` in the exact same callee scope
    and parameter environment. -/
theorem evalDefExpr_else_catches_matching_atom
    (prog : Program) (modScope : ModuleScope) (pe : Env) (fuel : Nat)
    (scrut fallback : DefExpr) (atom : AtomId)
    (hs : evalDefExpr prog modScope pe fuel scrut = .ok (.vFail atom)) :
    evalDefExpr prog modScope pe (fuel + 1) (.eElse scrut atom fallback) =
    evalDefExpr prog modScope pe fuel fallback := by
  simp only [evalDefExpr, hs, nat_beq_self, ↓reduceIte]

/-- **Theorem 9 (Unmatched Failure Atom Propagates Through `#else`):**
    If a scrutinee evaluates to `.vFail other` with `(other == atom) = false`,
    `eElse` preserves `.vFail other` without running `fallback`. -/
theorem evalDefExpr_else_propagates_other_atom
    (prog : Program) (modScope : ModuleScope) (pe : Env) (fuel : Nat)
    (scrut fallback : DefExpr) (atom other : AtomId)
    (hs : evalDefExpr prog modScope pe fuel scrut = .ok (.vFail other))
    (hne : (other == atom) = false) :
    evalDefExpr prog modScope pe (fuel + 1) (.eElse scrut atom fallback) =
    .ok (.vFail other) := by
  simp only [evalDefExpr, hs, hne, Bool.false_eq_true, ↓reduceIte]

/-- **Theorem 10 (Earlier Parameter Shadows Callee Module Constant):**
    For a 2-parameter function `(p0, p1)` where `p1` defaults to `eVar p0.name`,
    calling with `p0` supplied as `v0` (passing `checkSlotValue`) evaluates `p1`
    to `v0` regardless of whether `calleeUnit.consts` also binds `p0.name` to a
    different constant! -/
theorem fillSlotsLoop_earlier_param_shadows_const
    (prog : Program) (calleeUnit : ModuleScope)
    (p0 p1 : ParamDecl) (v0 : Val) (fuel : Nat)
    (hdef : p1.defaultExpr = some (.eVar p0.name))
    (hc0 : checkSlotValue p0.ty v0 = .ok v0)
    (hc1 : checkSlotValue p1.ty v0 = .ok v0) :
    fillSlotsLoop prog calleeUnit [v0] [p0, p1] [.supplied 0, .useDefault] [] (fuel + 3) =
    .ok [v0, v0] := by
  simp only [fillSlotsLoop, listGetOpt, hc0, hdef, evalDefExpr, lookupNameInScope, lookupEnv,
    nat_beq_self, ↓reduceIte, hc1]

/-- **Theorem 11 (Chained Defaults Propagate Sequentially in Declaration Order):**
    For a 3-parameter function `(p0, p1, p2)` where `p0` is supplied as `vInt a`,
    `p1` defaults to `p0 + k1`, and `p2` defaults to `p0 + p1` (with distinct
    names `p0.name ≠ p1.name`), `fillSlotsLoop` evaluates `p1` to `a + k1` and
    `p2` to `a + (a + k1)`. -/
theorem fillSlotsLoop_chained_defaults_int
    (prog : Program) (calleeUnit : ModuleScope)
    (n0 n1 n2 : SymId) (a k1 : Int) (fuel : Nat)
    (hne : (n1 == n0) = false) :
    let p0 : ParamDecl := { name := n0, ty := .tInt, defaultExpr := none }
    let p1 : ParamDecl := { name := n1, ty := .tInt, defaultExpr := some (.eBinary .bAdd (.eVar n0) (.eInt k1)) }
    let p2 : ParamDecl := { name := n2, ty := .tInt, defaultExpr := some (.eBinary .bAdd (.eVar n0) (.eVar n1)) }
    fillSlotsLoop prog calleeUnit [.vInt a] [p0, p1, p2]
      [.supplied 0, .useDefault, .useDefault] [] (fuel + 5) =
    .ok [.vInt a, .vInt (a + k1), .vInt (a + (a + k1))] := by
  simp only [fillSlotsLoop, listGetOpt, checkSlotValue, checkFailureHandled, checkParamRange,
    evalDefExpr, lookupNameInScope, lookupEnv, nat_beq_self, hne, Bool.false_eq_true, ↓reduceIte,
    applyBinary]

/-- **Theorem 12 (Environment Congruence on Free Variables):**
    If two environments `pe₁` and `pe₂` agree on every variable in `allowed`,
    then binding `(p, v)` preserves agreement on `p :: allowed`, and evaluating
    any variable in `allowed` yields identical results. -/
def envsAgreeOn (allowed : List SymId) (pe₁ pe₂ : Env) : Prop :=
  ∀ x : SymId, memNat x allowed = true → lookupEnv x pe₁ = lookupEnv x pe₂

theorem envsAgreeOn_cons (allowed : List SymId) (pe₁ pe₂ : Env) (p : SymId) (v : Val)
    (h : envsAgreeOn allowed pe₁ pe₂) :
    envsAgreeOn (p :: allowed) ((p, v) :: pe₁) ((p, v) :: pe₂) := by
  intro x hx
  unfold memNat at hx
  cases hpx : (p == x) with
  | true => simp only [lookupEnv, hpx, ↓reduceIte]
  | false =>
      rw [hpx] at hx
      simp only [Bool.false_or] at hx
      simp only [lookupEnv, hpx, Bool.false_eq_true, ↓reduceIte]
      exact h x hx

theorem evalDefExpr_env_congruence_var
    (prog : Program) (modScope : ModuleScope) (allowed : List SymId) (pe₁ pe₂ : Env)
    (fuel : Nat) (name : SymId)
    (hagree : envsAgreeOn allowed pe₁ pe₂)
    (hin : exprVarsIn allowed (.eVar name) = true) :
    evalDefExpr prog modScope pe₁ (fuel + 1) (.eVar name) =
    evalDefExpr prog modScope pe₂ (fuel + 1) (.eVar name) := by
  have hmem : memNat name allowed = true := hin
  simp only [evalDefExpr, lookupNameInScope, hagree name hmem]

/-- **Theorem 13 (No Forward Reference to Later Parameters):**
    When evaluating slot `0` (with empty `pe = []`), a default expression
    `eVar laterName` cannot observe a later supplied parameter `laterName` — if
    `laterName` is not in `calleeUnit.consts`, evaluation fails closed with
    `errUnboundVar laterName`. -/
theorem fillSlotsLoop_no_forward_ref
    (prog : Program) (calleeUnit : ModuleScope)
    (p0 p1 : ParamDecl) (suppliedVal : Val) (fuel : Nat)
    (hdef : p0.defaultExpr = some (.eVar p1.name))
    (hconst : lookupEnv p1.name calleeUnit.consts = none) :
    fillSlotsLoop prog calleeUnit [suppliedVal] [p0, p1] [.useDefault, .supplied 0] [] (fuel + 2) =
    .err (.errUnboundVar p1.name) := by
  simp only [fillSlotsLoop, hdef, evalDefExpr, lookupNameInScope, lookupEnv, hconst]

/-- **Theorem 14 (Struct Constructor Earlier-Field Default Binding):**
    In a 2-field struct `S { f0 : int, f1 : int = f0 * scale }` where `f0` is
    provided as `v0` and `f1` is omitted, `fillStructFields` binds `f0 = v0`
    before evaluating `f1`'s default, yielding `[(f0, pvInt v0), (f1, pvInt (v0 * scale))]`. -/
theorem fillStructFields_earlier_field_visible
    (prog : Program) (modScope : ModuleScope) (sname n0 n1 : SymId)
    (v0 scale : Int) (pe : Env) (fuel : Nat)
    (hne : (n0 == n1) = false) :
    let f0 : StructFieldDecl := { name := n0, ty := .tInt, defaultExpr := none }
    let f1 : StructFieldDecl := { name := n1, ty := .tInt, defaultExpr := some (.eBinary .bMul (.eVar n0) (.eInt scale)) }
    let sdecl : StructDecl := { name := sname, fields := [f0, f1] }
    let labels : List (Option SymId) := [some n0]
    let initEnv : Env := bindProvidedStructFields sdecl labels [.vInt v0] 0 pe
    fillStructFields prog modScope sdecl labels initEnv (fuel + 4) [f0, f1] =
    .ok [(n0, .pvInt v0), (n1, .pvInt (v0 * scale))] := by
  simp only [bindProvidedStructFields, fillStructFields, isFieldProvided, isFieldProvidedAux,
    nat_beq_self, hne, Bool.false_eq_true, ↓reduceIte, lookupEnv, checkSlotValue,
    checkFailureHandled, checkParamRange, evalDefExpr, lookupNameInScope, applyBinary]

/-! ## 10. Concrete Executable Counterexamples & Refutations via `decide` -/

namespace Counterexamples

-- Interned symbol table for readable counterexamples
def symTAX    : SymId := 1
def symBASE   : SymId := 2
def symX      : SymId := 3
def symY      : SymId := 4
def symA      : SymId := 5
def symB      : SymId := 6
def symD      : SymId := 7
def symK      : SymId := 8
def symN      : SymId := 9
def symP      : SymId := 10
def symH      : SymId := 11
def symLam    : SymId := 12
def symZ      : SymId := 13
def symLater  : SymId := 14
def symPoint  : SymId := 20
def symHelper : SymId := 21
def symFn     : SymId := 22

/-- Callee module (`unitIdx = 1`): defines `TAX = 10`, `BASE = 7`, `x = 100`,
    struct `Point { x = 1, y = x * 10 }`, and helper function `helper(k = TAX) = k + 1`. -/
def calleeUnit : ModuleScope :=
  { unitIdx := 1
    consts := [(symTAX, .vInt 10), (symBASE, .vInt 7), (symX, .vInt 100)]
    fns :=
      [ { name := symHelper
          unitIdx := 1
          params :=
            [ { name := symK, ty := .tInt, defaultExpr := some (.eVar symTAX) } ]
          retTy := .tInt
          body := .eBinary .bAdd (.eVar symK) (.eInt 1) } ]
    structs :=
      [ { name := symPoint
          fields :=
            [ { name := symX, ty := .tInt, defaultExpr := some (.eInt 1) }
            , { name := symY, ty := .tInt, defaultExpr := some (.eBinary .bMul (.eVar symX) (.eInt 10)) } ] } ] }

/-- Caller module (`unitIdx = 0`): defines colliding `TAX = 99`, `BASE = 1000`, `x = 500`. -/
def callerUnit : ModuleScope :=
  { unitIdx := 0
    consts := [(symTAX, .vInt 99), (symBASE, .vInt 1000), (symX, .vInt 500)]
    fns := []
    structs := [] }

def callerLocals : Env :=
  [(symTAX, .vInt 777), (symBASE, .vInt 9999), (symA, .vInt 888)]

def testProg : Program :=
  { units := [callerUnit, calleeUnit] }

/-- `fn addTax(a: int, b: int = a + TAX)` in callee module `unitIdx = 1`. -/
def fnAddTax : FnDecl :=
  { name := symFn
    unitIdx := 1
    params :=
      [ { name := symA, ty := .tInt, defaultExpr := none }
      , { name := symB, ty := .tInt, defaultExpr := some (.eBinary .bAdd (.eVar symA) (.eVar symTAX)) } ]
    retTy := .tInt
    body := .eVar symB }

/-- **Refutation 1 (Caller-Scope Leak Bug vs S41 Callee-Scope Soundness):**
    Calling `addTax(5)` evaluates `b = a + TAX` in callee scope (`5 + 10 = 15`),
    NOT caller local `TAX = 777` (`5 + 777 = 782`)! -/
theorem refutation_caller_scope_leak :
    fillCallArgs testProg fnAddTax [none] [.vInt 5] 16 = .ok [.vInt 5, .vInt 15] ∧
    fillCallArgsCallerScopeBug testProg callerUnit callerLocals fnAddTax [none] [.vInt 5] 16 =
      .ok [.vInt 5, .vInt 782] ∧
    fillCallArgs testProg fnAddTax [none] [.vInt 5] 16 ≠
      fillCallArgsCallerScopeBug testProg callerUnit callerLocals fnAddTax [none] [.vInt 5] 16 := by
  decide

/-- **Refutation 2 (Caller Module Constant Isolation When Locals Are Empty):**
    Even with empty caller locals, the buggy caller-scope evaluator reads caller
    module `TAX = 99` (`5 + 99 = 104`), whereas S41 reads callee module `TAX = 10`. -/
theorem refutation_caller_module_const_leak :
    fillCallArgs testProg fnAddTax [none] [.vInt 5] 16 = .ok [.vInt 5, .vInt 15] ∧
    fillCallArgsCallerScopeBug testProg callerUnit [] fnAddTax [none] [.vInt 5] 16 =
      .ok [.vInt 5, .vInt 104] := by
  decide

/-- `fn shadowConst(x: int, y: int = x + 1)` where callee module also defines `const x = 100`. -/
def fnShadowConst : FnDecl :=
  { name := symFn
    unitIdx := 1
    params :=
      [ { name := symX, ty := .tInt, defaultExpr := none }
      , { name := symY, ty := .tInt, defaultExpr := some (.eBinary .bAdd (.eVar symX) (.eInt 1)) } ]
    retTy := .tInt
    body := .eVar symY }

/-- **Refutation 3 (Empty-Param-Env Bug vs Earlier-Parameter Shadowing):**
    Calling `shadowConst(3)` must bind `x = 3` so `y = 4`, whereas forgetting to
    bind earlier parameters falls through to callee constant `x = 100` (`y = 101`). -/
theorem refutation_empty_param_env_bug :
    fillCallArgs testProg fnShadowConst [none] [.vInt 3] 16 = .ok [.vInt 3, .vInt 4] ∧
    fillCallArgsEmptyParamEnvBug testProg fnShadowConst [none] [.vInt 3] 16 = .ok [.vInt 3, .vInt 101] ∧
    fillCallArgs testProg fnShadowConst [none] [.vInt 3] 16 ≠
      fillCallArgsEmptyParamEnvBug testProg fnShadowConst [none] [.vInt 3] 16 := by
  decide

/-- `fn chain(a: int = 2, b: int = a * 3, d: int = a + b)` in callee module `unitIdx = 1`. -/
def fnChain : FnDecl :=
  { name := symFn
    unitIdx := 1
    params :=
      [ { name := symA, ty := .tInt, defaultExpr := some (.eInt 2) }
      , { name := symB, ty := .tInt, defaultExpr := some (.eBinary .bMul (.eVar symA) (.eInt 3)) }
      , { name := symD, ty := .tInt, defaultExpr := some (.eBinary .bAdd (.eVar symA) (.eVar symB)) } ]
    retTy := .tInt
    body := .eVar symD }

/-- **Test 4 (Named-Argument Reordering + Chained Defaults):**
    - `chain(a: 5)` -> `[5, 15, 20]`
    - `chain(d: 99)` -> `[2, 6, 99]`
    - `chain()` -> `[2, 6, 8]` -/
theorem concrete_named_reorder_and_chained_defaults :
    fillCallArgs testProg fnChain [some symA] [.vInt 5] 16 = .ok [.vInt 5, .vInt 15, .vInt 20] ∧
    fillCallArgs testProg fnChain [some symD] [.vInt 99] 16 = .ok [.vInt 2, .vInt 6, .vInt 99] ∧
    fillCallArgs testProg fnChain [] [] 16 = .ok [.vInt 2, .vInt 6, .vInt 8] := by
  decide

/-- **Test 5 (Fail-Closed `#divByZero` & `#outOfBounds` vs `#else` Recovery):**
    Unhandled failure atoms in default expressions fail closed; wrapping in
    `eElse` recovers cleanly to a valid typed value. -/
def fnDivZeroUnhandled : FnDecl :=
  { name := symFn
    unitIdx := 1
    params :=
      [ { name := symK, ty := .tInt, defaultExpr := some (.eBinary .bDiv (.eInt 10) (.eInt 0)) } ]
    retTy := .tInt
    body := .eVar symK }

def fnDivZeroHandled : FnDecl :=
  { name := symFn
    unitIdx := 1
    params :=
      [ { name := symK, ty := .tInt
          defaultExpr := some (.eElse (.eBinary .bDiv (.eInt 10) (.eInt 0)) atomDivByZero (.eInt 42)) } ]
    retTy := .tInt
    body := .eVar symK }

def fnOobUnhandled : FnDecl :=
  { name := symFn
    unitIdx := 1
    params :=
      [ { name := symK, ty := .tInt
          defaultExpr := some (.eIndex (.eArrayPush (.eArrayPush .eArrayEmpty (.eInt 10)) (.eInt 20)) (.eInt 5)) } ]
    retTy := .tInt
    body := .eVar symK }

def fnOobHandled : FnDecl :=
  { name := symFn
    unitIdx := 1
    params :=
      [ { name := symK, ty := .tInt
          defaultExpr := some (.eElse (.eIndex (.eArrayPush (.eArrayPush .eArrayEmpty (.eInt 10)) (.eInt 20)) (.eInt 5)) atomOutOfBounds (.eInt 0)) } ]
    retTy := .tInt
    body := .eVar symK }

theorem concrete_failure_propagation_and_recovery :
    fillCallArgs testProg fnDivZeroUnhandled [] [] 16 = .err (.errUnhandledFailure atomDivByZero) ∧
    fillCallArgs testProg fnDivZeroHandled [] [] 16 = .ok [.vInt 42] ∧
    fillCallArgs testProg fnOobUnhandled [] [] 16 = .err (.errUnhandledFailure atomOutOfBounds) ∧
    fillCallArgs testProg fnOobHandled [] [] 16 = .ok [.vInt 0] := by
  decide

/-- **Test 6 (Fail-Closed `int[0..=10]` Range Check on Default Expressions):** -/
def fnRangeDefault : FnDecl :=
  { name := symFn
    unitIdx := 1
    params :=
      [ { name := symA, ty := .tInt, defaultExpr := none }
      , { name := symN, ty := .tRange 0 10, defaultExpr := some (.eBinary .bAdd (.eVar symA) (.eInt 8)) } ]
    retTy := .tInt
    body := .eVar symN }

theorem concrete_range_check_fail_closed :
    fillCallArgs testProg fnRangeDefault [none] [.vInt 2] 16 = .ok [.vInt 2, .vInt 10] ∧
    fillCallArgs testProg fnRangeDefault [none] [.vInt 5] 16 = .err (.errRangeViolation 0 10 13) := by
  decide

/-- **Test 7 (Struct Constructor Default + Nested Callee Helper Call + Applied Lambda):** -/
def fnRichDefaults : FnDecl :=
  { name := symFn
    unitIdx := 1
    params :=
      [ { name := symP, ty := .tStruct symPoint
          defaultExpr := some (.eStructCtor symPoint (.cons (some symX) (.eInt 4) .nil)) }
      , { name := symH, ty := .tInt
          defaultExpr := some (.eCall symHelper .nil) }
      , { name := symLam, ty := .tInt
          defaultExpr := some (.eLambdaApply symZ (.eBinary .bAdd (.eVar symZ) (.eField (.eVar symP) symY)) (.eVar symH)) } ]
    retTy := .tInt
    body := .eVar symLam }

theorem concrete_struct_nested_call_and_lambda_defaults :
    fillCallArgs testProg fnRichDefaults [] [] 24 =
      .ok [.vStruct symPoint [(symX, .pvInt 4), (symY, .pvInt 40)], .vInt 11, .vInt 51] := by
  decide

/-- **Test 8 (Forward Reference to Later Parameter Fails Closed):** -/
def fnForwardRef : FnDecl :=
  { name := symFn
    unitIdx := 1
    params :=
      [ { name := symA, ty := .tInt, defaultExpr := some (.eBinary .bAdd (.eVar symLater) (.eInt 1)) }
      , { name := symLater, ty := .tInt, defaultExpr := some (.eInt 10) } ]
    retTy := .tInt
    body := .eVar symA }

theorem concrete_forward_ref_rejected :
    fillCallArgs testProg fnForwardRef [some symLater] [.vInt 5] 16 = .err (.errUnboundVar symLater) := by
  decide

end Counterexamples

end ZedVerify.Stage1S41DefaultArgFullExprSound
