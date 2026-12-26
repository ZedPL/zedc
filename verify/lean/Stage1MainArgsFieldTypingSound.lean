/-
  Wave 58 — CLAUDE S59 `#mainArgs` Field Typing (`args`/`stdin` -> `[Utf8String]`)
  & Bounds Guard Soundness
  (`verify/lean/Stage1MainArgsFieldTypingSound.lean`).

  Formalizes Stage 1 S59 (`zed/selfhost/stage1_driver/lam_ret_methods.zed`,
  `zed/selfhost/stage1_driver/lower_rt_coll.zed`, and
  `zed/selfhost/stage1_driver/lower_box_ext.zed`):
  1. `#mainArgs` field projection typing maps `.args` and `.stdin` to
     `#array(#str)` (`[Utf8String]`), lowers them to `s1_main_args_get` /
     `s1_main_stdin_get`, and rejects all unknown fields with
     `unknownMainArgsProperty`.
  2. Structural record coercion `{ args: [Utf8String], stdin?: [Utf8String], ... }`
     into `#mainArgs` preserves `.args`/`.stdin`, defaults omitted `stdin` to `[]`,
     and hides extra record fields from `#mainArgs` projection.
  3. Bounds-guarded indexing `if i < m.args.len then m.args[i] else fb` (for
     non-negative `i : Nat`) and `if 0 <= i && i < m.args.len then m.args[i] else fb`
     (for arbitrary signed `i : Int`) typechecks to `#str`, never traps with
     `trapOob`, and evaluates to the exact element or fallback.
  4. Static guard-fact extraction (`extractGuardFacts` / `isProvablyInBounds`)
     is sound with respect to operational semantics and rejects off-by-one (`<=`),
     missing lower-bound, and cross-field (`m.stdin.len` guarding `m.args[i]`) guards.
  5. Explicit negative counterexamples witness OOB traps for unguarded indexing,
     `<=` off-by-one guards, negative signed indices without `0 <= i`, and
     cross-field length guards.
-/

namespace ZedVerify.Stage1MainArgsFieldTypingSound

/-! ## 1. Core Stage 1 Types, Values, and Runtime Typing Relation -/

inductive PrimTy where
  | pInt | pBool | pStr | pStruct (name : String)
  deriving DecidableEq, Repr

inductive S1Type where
  | prim (p : PrimTy)
  | tAny
  | tMainArgs
  | tArray (elem : PrimTy)
  | tRecord (fieldNames : List String)
  deriving DecidableEq, Repr

abbrev S1Type.tInt  : S1Type := .prim .pInt
abbrev S1Type.tBool : S1Type := .prim .pBool
abbrev S1Type.tStr  : S1Type := .prim .pStr

structure MainArgsVal where
  args  : List String
  stdin : List String
  deriving DecidableEq, Repr

inductive PrimVal where
  | pvInt (z : Int) | pvBool (b : Bool) | pvStr (s : String) | pvStruct (name : String)
  deriving DecidableEq, Repr

inductive Val where
  | vPrim (p : PrimVal)
  | vArray (elems : List PrimVal)
  | vMainArgs (m : MainArgsVal)
  deriving DecidableEq, Repr

abbrev Val.vInt  (z : Int)    : Val := .vPrim (.pvInt z)
abbrev Val.vBool (b : Bool)   : Val := .vPrim (.pvBool b)
abbrev Val.vStr  (s : String) : Val := .vPrim (.pvStr s)

def strsToVals (xs : List String) : List PrimVal :=
  xs.map PrimVal.pvStr

inductive MainArgsField where
  | fArgs | fStdin
  deriving DecidableEq, Repr

def MainArgsField.name : MainArgsField → String
  | .fArgs  => "args"
  | .fStdin => "stdin"

def MainArgsVal.getField (m : MainArgsVal) : MainArgsField → List String
  | .fArgs  => m.args
  | .fStdin => m.stdin

inductive PrimHasTy : PrimVal → PrimTy → Prop where
  | tyInt (z : Int) : PrimHasTy (.pvInt z) .pInt
  | tyBool (b : Bool) : PrimHasTy (.pvBool b) .pBool
  | tyStr (s : String) : PrimHasTy (.pvStr s) .pStr
  | tyStruct (nm : String) : PrimHasTy (.pvStruct nm) (.pStruct nm)

inductive ValHasTy : Val → S1Type → Prop where
  | tyAny (v : Val) : ValHasTy v .tAny
  | tyPrim {p : PrimVal} {pt : PrimTy} (hp : PrimHasTy p pt) :
      ValHasTy (.vPrim p) (.prim pt)
  | tyMainArgs (m : MainArgsVal) : ValHasTy (.vMainArgs m) .tMainArgs
  | tyArray (elems : List PrimVal) (elemTy : PrimTy)
      (hAll : ∀ v ∈ elems, PrimHasTy v elemTy) :
      ValHasTy (.vArray elems) (.tArray elemTy)

/-! ## 2. `#mainArgs` Field Typing, Lowering, and Runtime Helper Dispatch -/

inductive RtCall where
  | s1MainArgsGet | s1MainStdinGet
  deriving DecidableEq, Repr

inductive CheckErr where
  | unknownMainArgsProperty (field : String)
  | notMainArgs (ty : S1Type)
  | unknownField (ty : S1Type) (field : String)
  | notIndexable (ty : S1Type)
  | indexNotInt (ty : S1Type)
  | condNotBool (ty : S1Type)
  | cmpOperandNotInt (ty : S1Type)
  | boolOperandNotBool (ty : S1Type)
  | branchTypeMismatch (thnTy elsTy : S1Type)
  deriving DecidableEq, Repr

/-- Models `lam_ret_methods.zed`:
    `#mainArgs -> if fnm == "args" || fnm == "stdin" then #array(#str) else #any`. -/
def lamResolveFieldTy (ty : S1Type) (fnm : String) : S1Type :=
  match ty with
  | .tMainArgs => if fnm == "args" || fnm == "stdin" then .tArray .pStr else .tAny
  | .tArray _  => if fnm == "len" then .tInt else .tAny
  | _          => .tAny

/-- Models `lower_rt_coll.zed` for `#mainArgs` property lowering. -/
def lowerMainArgsField (ty : S1Type) (fnm : String) : Except CheckErr (RtCall × S1Type) :=
  match ty with
  | .tMainArgs =>
      if fnm == "args" then .ok (.s1MainArgsGet, .tArray .pStr)
      else if fnm == "stdin" then .ok (.s1MainStdinGet, .tArray .pStr)
      else .error (.unknownMainArgsProperty fnm)
  | other => .error (.notMainArgs other)

def evalMainArgsRtCall (m : MainArgsVal) : RtCall → Val
  | .s1MainArgsGet  => .vArray (strsToVals m.args)
  | .s1MainStdinGet => .vArray (strsToVals m.stdin)

def evalFieldAccess (v : Val) (fnm : String) : Except CheckErr Val :=
  match v with
  | .vMainArgs m =>
      if fnm == "args" then .ok (.vArray (strsToVals m.args))
      else if fnm == "stdin" then .ok (.vArray (strsToVals m.stdin))
      else .error (.unknownMainArgsProperty fnm)
  | .vArray elems =>
      if fnm == "len" then .ok (.vInt (Int.ofNat elems.length))
      else .error (.unknownField (.tArray .pStr) fnm)
  | _ => .error (.unknownField .tAny fnm)

/-! ## 3. Structural Record Coercion (`{ args, stdin?, ... } -> #mainArgs`) -/

def extractStrList : List PrimVal → Option (List String)
  | [] => some []
  | .pvStr s :: tl => (extractStrList tl).map (fun ss => s :: ss)
  | _ :: _ => none

def findRecordStrList (fields : List (String × Val)) (key : String) : Option (List String) :=
  match fields with
  | [] => none
  | (k, v) :: rest =>
      if k == key then
        match v with
        | .vArray elems => extractStrList elems
        | _ => none
      else findRecordStrList rest key

/-- Models `coerce_record_to_main_args` in `lower_box_ext.zed`. -/
def coerceRecordToMainArgs (fields : List (String × Val)) : Option MainArgsVal :=
  match findRecordStrList fields "args" with
  | none => none
  | some argsList =>
      some { args := argsList, stdin := (findRecordStrList fields "stdin").getD [] }

/-! ## 4. Expression AST, Typechecker, Operational Semantics, and Guard Facts -/

inductive Expr where
  | varMain | varIdx
  | intLit (z : Int) | boolLit (b : Bool) | strLit (s : String)
  | fieldProj (recv : Expr) (field : String)
  | lt (lhs rhs : Expr) | le (lhs rhs : Expr) | andE (lhs rhs : Expr)
  | arrIndex (arr idx : Expr)
  | ite (cond thn els : Expr)
  deriving DecidableEq, Repr

inductive EvalResult where
  | ok (v : Val) | trapOob | typeErr (e : CheckErr)
  deriving DecidableEq, Repr

def typecheckExpr : Expr → Except CheckErr S1Type
  | .varMain => .ok .tMainArgs
  | .varIdx => .ok .tInt
  | .intLit _ => .ok .tInt
  | .boolLit _ => .ok .tBool
  | .strLit _ => .ok .tStr
  | .fieldProj recv fnm =>
      match typecheckExpr recv with
      | .error e => .error e
      | .ok .tMainArgs =>
          match lowerMainArgsField .tMainArgs fnm with
          | .ok (_, fty) => .ok fty
          | .error e => .error e
      | .ok (.tArray elem) =>
          if fnm == "len" then .ok .tInt else .error (.unknownField (.tArray elem) fnm)
      | .ok other => .error (.unknownField other fnm)
  | .lt a b =>
      match typecheckExpr a, typecheckExpr b with
      | .error e, _ => .error e
      | _, .error e => .error e
      | .ok ta, .ok tb =>
          if ta != .tInt then .error (.cmpOperandNotInt ta)
          else if tb != .tInt then .error (.cmpOperandNotInt tb)
          else .ok .tBool
  | .le a b =>
      match typecheckExpr a, typecheckExpr b with
      | .error e, _ => .error e
      | _, .error e => .error e
      | .ok ta, .ok tb =>
          if ta != .tInt then .error (.cmpOperandNotInt ta)
          else if tb != .tInt then .error (.cmpOperandNotInt tb)
          else .ok .tBool
  | .andE a b =>
      match typecheckExpr a, typecheckExpr b with
      | .error e, _ => .error e
      | _, .error e => .error e
      | .ok ta, .ok tb =>
          if ta != .tBool then .error (.boolOperandNotBool ta)
          else if tb != .tBool then .error (.boolOperandNotBool tb)
          else .ok .tBool
  | .arrIndex arr idx =>
      match typecheckExpr arr, typecheckExpr idx with
      | .error e, _ => .error e
      | _, .error e => .error e
      | .ok (.tArray elemTy), .ok ity =>
          if ity == .tInt then .ok (.prim elemTy) else .error (.indexNotInt ity)
      | .ok other, .ok _ => .error (.notIndexable other)
  | .ite cond thn els =>
      match typecheckExpr cond with
      | .error e => .error e
      | .ok cty =>
          if cty != .tBool then .error (.condNotBool cty)
          else
            match typecheckExpr thn, typecheckExpr els with
            | .error e, _ => .error e
            | _, .error e => .error e
            | .ok tty, .ok ety =>
                if tty == ety then .ok tty else .error (.branchTypeMismatch tty ety)

def evalArrayGet (elems : List PrimVal) (idx : Int) : EvalResult :=
  if 0 ≤ idx then
    if h1 : idx.toNat < elems.length then .ok (.vPrim (elems[idx.toNat]'h1))
    else .trapOob
  else .trapOob

def evalExpr (m : MainArgsVal) (i : Int) : Expr → EvalResult
  | .varMain => .ok (.vMainArgs m)
  | .varIdx => .ok (.vInt i)
  | .intLit z => .ok (.vInt z)
  | .boolLit b => .ok (.vBool b)
  | .strLit s => .ok (.vStr s)
  | .fieldProj recv fnm =>
      match evalExpr m i recv with
      | .ok v =>
          match evalFieldAccess v fnm with
          | .ok fv => .ok fv
          | .error e => .typeErr e
      | .trapOob => .trapOob
      | .typeErr e => .typeErr e
  | .lt a b =>
      match evalExpr m i a, evalExpr m i b with
      | .ok (.vPrim (.pvInt za)), .ok (.vPrim (.pvInt zb)) => .ok (.vBool (decide (za < zb)))
      | .trapOob, _ | _, .trapOob => .trapOob
      | .typeErr e, _ | _, .typeErr e => .typeErr e
      | _, _ => .typeErr (.cmpOperandNotInt .tAny)
  | .le a b =>
      match evalExpr m i a, evalExpr m i b with
      | .ok (.vPrim (.pvInt za)), .ok (.vPrim (.pvInt zb)) => .ok (.vBool (decide (za ≤ zb)))
      | .trapOob, _ | _, .trapOob => .trapOob
      | .typeErr e, _ | _, .typeErr e => .typeErr e
      | _, _ => .typeErr (.cmpOperandNotInt .tAny)
  | .andE a b =>
      match evalExpr m i a with
      | .ok (.vPrim (.pvBool false)) => .ok (.vBool false)
      | .ok (.vPrim (.pvBool true)) =>
          match evalExpr m i b with
          | .ok (.vPrim (.pvBool vb)) => .ok (.vBool vb)
          | .trapOob => .trapOob
          | .typeErr e => .typeErr e
          | _ => .typeErr (.boolOperandNotBool .tAny)
      | .trapOob => .trapOob
      | .typeErr e => .typeErr e
      | _ => .typeErr (.boolOperandNotBool .tAny)
  | .arrIndex arr idx =>
      match evalExpr m i arr, evalExpr m i idx with
      | .ok (.vArray elems), .ok (.vPrim (.pvInt z)) => evalArrayGet elems z
      | .trapOob, _ | _, .trapOob => .trapOob
      | .typeErr e, _ | _, .typeErr e => .typeErr e
      | .ok (.vArray _), _ => .typeErr (.indexNotInt .tAny)
      | _, _ => .typeErr (.notIndexable .tAny)
  | .ite cond thn els =>
      match evalExpr m i cond with
      | .ok (.vPrim (.pvBool true)) => evalExpr m i thn
      | .ok (.vPrim (.pvBool false)) => evalExpr m i els
      | .trapOob => .trapOob
      | .typeErr e => .typeErr e
      | _ => .typeErr (.condNotBool .tAny)

def mainFieldExpr (f : MainArgsField) : Expr := .fieldProj .varMain f.name
def mainFieldLenExpr (f : MainArgsField) : Expr := .fieldProj (mainFieldExpr f) "len"
def mainFieldIndexExpr (f : MainArgsField) : Expr := .arrIndex (mainFieldExpr f) .varIdx

/-- `if i < m.<f>.len then m.<f>[i] else fb` (sound for non-negative `i : Nat`). -/
def natGuardedIndexExpr (f : MainArgsField) (fb : String) : Expr :=
  .ite (.lt .varIdx (mainFieldLenExpr f)) (mainFieldIndexExpr f) (.strLit fb)

/-- `if 0 <= i && i < m.<f>.len then m.<f>[i] else fb` (sound for all `i : Int`). -/
def signedGuardedIndexExpr (f : MainArgsField) (fb : String) : Expr :=
  .ite (.andE (.le (.intLit 0) .varIdx) (.lt .varIdx (mainFieldLenExpr f)))
       (mainFieldIndexExpr f) (.strLit fb)

structure BoundsFacts where
  nonNeg     : Bool := false
  ltArgsLen  : Bool := false
  ltStdinLen : Bool := false
  deriving DecidableEq, Repr

def BoundsFacts.merge (a b : BoundsFacts) : BoundsFacts :=
  { nonNeg     := a.nonNeg || b.nonNeg
    ltArgsLen  := a.ltArgsLen || b.ltArgsLen
    ltStdinLen := a.ltStdinLen || b.ltStdinLen }

def extractGuardFacts : Expr → BoundsFacts
  | .le (.intLit 0) .varIdx => { nonNeg := true }
  | .lt .varIdx (.fieldProj (.fieldProj .varMain "args") "len") => { ltArgsLen := true }
  | .lt .varIdx (.fieldProj (.fieldProj .varMain "stdin") "len") => { ltStdinLen := true }
  | .andE a b => (extractGuardFacts a).merge (extractGuardFacts b)
  | _ => {}

def isProvablyInBounds (facts : BoundsFacts) (f : MainArgsField) : Bool :=
  match f with
  | .fArgs  => facts.nonNeg && facts.ltArgsLen
  | .fStdin => facts.nonNeg && facts.ltStdinLen

/-! ## 5. Part A: `#mainArgs` Field Typing & Lowering Soundness Theorems -/

/-- Theorem 1: `lamResolveFieldTy` types `#mainArgs.args` as `#array(#str)`. -/
theorem lamResolve_mainArgs_args :
    lamResolveFieldTy .tMainArgs "args" = .tArray .pStr := rfl

/-- Theorem 2: `lamResolveFieldTy` types `#mainArgs.stdin` as `#array(#str)`. -/
theorem lamResolve_mainArgs_stdin :
    lamResolveFieldTy .tMainArgs "stdin" = .tArray .pStr := rfl

/-- Theorem 3: `lamResolveFieldTy` maps any unknown `#mainArgs` field to `#any`. -/
theorem lamResolve_mainArgs_unknown_is_any (fnm : String)
    (hArgs : fnm ≠ "args") (hStdin : fnm ≠ "stdin") :
    lamResolveFieldTy .tMainArgs fnm = .tAny := by
  unfold lamResolveFieldTy
  have h1 : (fnm == "args") = false := beq_false_of_ne hArgs
  have h2 : (fnm == "stdin") = false := beq_false_of_ne hStdin
  simp [h1, h2]

/-- Theorem 4: `lowerMainArgsField` lowers `.args` to `(s1MainArgsGet, #array(#str))`. -/
theorem lowerMainArgsField_args_ok :
    lowerMainArgsField .tMainArgs "args" = .ok (.s1MainArgsGet, .tArray .pStr) := rfl

/-- Theorem 5: `lowerMainArgsField` lowers `.stdin` to `(s1MainStdinGet, #array(#str))`. -/
theorem lowerMainArgsField_stdin_ok :
    lowerMainArgsField .tMainArgs "stdin" = .ok (.s1MainStdinGet, .tArray .pStr) := rfl

/-- Theorem 6: `lowerMainArgsField` rejects every unknown field on `#mainArgs`. -/
theorem lowerMainArgsField_unknown_rejected (fnm : String)
    (hArgs : fnm ≠ "args") (hStdin : fnm ≠ "stdin") :
    lowerMainArgsField .tMainArgs fnm = .error (.unknownMainArgsProperty fnm) := by
  unfold lowerMainArgsField
  have h1 : (fnm == "args") = false := beq_false_of_ne hArgs
  have h2 : (fnm == "stdin") = false := beq_false_of_ne hStdin
  simp [h1, h2]

/-- Theorem 7: `lowerMainArgsField` rejects any non-`#mainArgs` receiver type. -/
theorem lowerMainArgsField_nonMainArgs_rejected (ty : S1Type) (fnm : String)
    (hNe : ty ≠ .tMainArgs) :
    lowerMainArgsField ty fnm = .error (.notMainArgs ty) := by
  cases ty with
  | tMainArgs => exact absurd rfl hNe
  | prim _ | tAny | tArray _ | tRecord _ => rfl

/-- Theorem 8: Complete bidirectional characterization of `lowerMainArgsField` success. -/
theorem lowerMainArgsField_ok_iff (ty : S1Type) (fnm : String) (res : RtCall × S1Type) :
    lowerMainArgsField ty fnm = .ok res ↔
      ty = .tMainArgs ∧
        ((fnm = "args" ∧ res = (.s1MainArgsGet, .tArray .pStr)) ∨
         (fnm = "stdin" ∧ res = (.s1MainStdinGet, .tArray .pStr))) := by
  constructor
  · intro h
    cases ty with
    | tMainArgs =>
        unfold lowerMainArgsField at h
        by_cases hA : fnm = "args"
        · subst hA; simp at h; exact ⟨rfl, Or.inl ⟨rfl, h.symm⟩⟩
        · have hA' : (fnm == "args") = false := beq_false_of_ne hA
          by_cases hS : fnm = "stdin"
          · subst hS; simp [hA'] at h; exact ⟨rfl, Or.inr ⟨rfl, h.symm⟩⟩
          · have hS' : (fnm == "stdin") = false := beq_false_of_ne hS
            simp [hA', hS'] at h
    | prim _ | tAny | tArray _ | tRecord _ => simp [lowerMainArgsField] at h
  · rintro ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> rfl

/-- Theorem 9: Lowered field type always agrees with `lamResolveFieldTy`. -/
theorem lowerMainArgsField_agrees_with_lamResolve (ty : S1Type) (fnm : String)
    (rt : RtCall) (rty : S1Type)
    (h : lowerMainArgsField ty fnm = .ok (rt, rty)) :
    lamResolveFieldTy ty fnm = rty := by
  rw [lowerMainArgsField_ok_iff] at h
  rcases h with ⟨rfl, (⟨rfl, hEq⟩ | ⟨rfl, hEq⟩)⟩ <;> cases hEq <;> rfl

/-! ## 6. Part B: String Array Value Typing & Length Projection Soundness -/

/-- Theorem 10: `strsToVals` preserves list length exactly. -/
theorem strsToVals_length (xs : List String) :
    (strsToVals xs).length = xs.length := by
  simp [strsToVals]

/-- Theorem 11: Every `strsToVals xs` array has runtime type `#array(#str)`. -/
theorem strsToVals_hasTy (xs : List String) :
    ValHasTy (.vArray (strsToVals xs)) (.tArray .pStr) := by
  apply ValHasTy.tyArray
  intro v hv
  simp [strsToVals] at hv
  rcases hv with ⟨s, _, rfl⟩
  exact PrimHasTy.tyStr s

/-- Theorem 12: Indexed lookup in `strsToVals xs` returns `.pvStr xs[k]` in-bounds. -/
theorem strsToVals_getElem (xs : List String) (k : Nat) (hk : k < xs.length) :
    (strsToVals xs)[k]'(by simpa [strsToVals_length] using hk) = .pvStr (xs[k]'hk) := by
  simp [strsToVals]

/-- Theorem 13: Lowered `#mainArgs` runtime call always produces a well-typed value. -/
theorem lowerMainArgsField_preserves_typing (m : MainArgsVal) (fnm : String)
    (rt : RtCall) (rty : S1Type)
    (h : lowerMainArgsField .tMainArgs fnm = .ok (rt, rty)) :
    ValHasTy (evalMainArgsRtCall m rt) rty := by
  rw [lowerMainArgsField_ok_iff] at h
  rcases h with ⟨_, (⟨rfl, hEq⟩ | ⟨rfl, hEq⟩)⟩
  · cases hEq; exact strsToVals_hasTy m.args
  · cases hEq; exact strsToVals_hasTy m.stdin

/-- Theorem 14: Runtime `evalFieldAccess` on `#mainArgs` agrees with `lowerMainArgsField`
    and preserves typing. -/
theorem evalFieldAccess_mainArgs_sound (m : MainArgsVal) (fnm : String)
    (rt : RtCall) (rty : S1Type)
    (h : lowerMainArgsField .tMainArgs fnm = .ok (rt, rty)) :
    evalFieldAccess (.vMainArgs m) fnm = .ok (evalMainArgsRtCall m rt) ∧
    ValHasTy (evalMainArgsRtCall m rt) rty := by
  rw [lowerMainArgsField_ok_iff] at h
  rcases h with ⟨_, (⟨rfl, hEq⟩ | ⟨rfl, hEq⟩)⟩
  · cases hEq; exact ⟨rfl, strsToVals_hasTy m.args⟩
  · cases hEq; exact ⟨rfl, strsToVals_hasTy m.stdin⟩

/-- Theorem 15: Runtime `evalFieldAccess` rejects unknown `#mainArgs` fields. -/
theorem evalFieldAccess_mainArgs_unknown_err (m : MainArgsVal) (fnm : String)
    (hArgs : fnm ≠ "args") (hStdin : fnm ≠ "stdin") :
    evalFieldAccess (.vMainArgs m) fnm = .error (.unknownMainArgsProperty fnm) := by
  unfold evalFieldAccess
  have h1 : (fnm == "args") = false := beq_false_of_ne hArgs
  have h2 : (fnm == "stdin") = false := beq_false_of_ne hStdin
  simp [h1, h2]

/-- Theorem 16: `m.<f>.len` typechecks to `#int` for both `.args` and `.stdin`. -/
theorem mainFieldLen_typechecks (f : MainArgsField) :
    typecheckExpr (mainFieldLenExpr f) = .ok .tInt := by
  cases f <;> rfl

/-- Theorem 17: `m.<f>.len` evaluates exactly to `Int.ofNat (m.getField f).length`. -/
theorem mainFieldLen_evals_exact (m : MainArgsVal) (i : Int) (f : MainArgsField) :
    evalExpr m i (mainFieldLenExpr f) = .ok (.vInt (Int.ofNat (m.getField f).length)) := by
  cases f <;> simp [mainFieldLenExpr, mainFieldExpr, MainArgsField.name, MainArgsVal.getField,
    evalExpr, evalFieldAccess, strsToVals_length]

/-- Theorem 18: `m.<f>.len` always evaluates to a non-negative integer. -/
theorem mainFieldLen_nonneg (m : MainArgsVal) (i : Int) (f : MainArgsField) :
    ∃ n : Nat, evalExpr m i (mainFieldLenExpr f) = .ok (.vInt (Int.ofNat n)) ∧
      (0 : Int) ≤ Int.ofNat n :=
  ⟨(m.getField f).length, mainFieldLen_evals_exact m i f, Int.natCast_nonneg _⟩

/-! ## 7. Part C: Bounds Guard Soundness (`if i < m.args.len then m.args[i]`) -/

/-- Theorem 19: `if i < m.<f>.len then m.<f>[i] else fb` typechecks to `#str`. -/
theorem natGuarded_typechecks (f : MainArgsField) (fb : String) :
    typecheckExpr (natGuardedIndexExpr f fb) = .ok .tStr := by
  cases f <;> rfl

/-- Theorem 20: `if 0 <= i && i < m.<f>.len then m.<f>[i] else fb` typechecks to `#str`. -/
theorem signedGuarded_typechecks (f : MainArgsField) (fb : String) :
    typecheckExpr (signedGuardedIndexExpr f fb) = .ok .tStr := by
  cases f <;> rfl

private theorem evalMainFieldIndex_inBounds (m : MainArgsVal) (f : MainArgsField)
    (z : Int) (h0 : 0 ≤ z) (h1 : z.toNat < (m.getField f).length) :
    evalExpr m z (mainFieldIndexExpr f) = .ok (.vStr ((m.getField f)[z.toNat]'h1)) := by
  have hLtInt : z < ((m.getField f).length : Int) := by omega
  cases f <;> simp [mainFieldIndexExpr, mainFieldExpr, MainArgsField.name,
    MainArgsVal.getField, evalExpr, evalFieldAccess, evalArrayGet, h0, strsToVals] <;>
    simp [MainArgsVal.getField] at hLtInt <;> simp [hLtInt]

/-- Theorem 21: Exact operational semantics of `if i < m.args.len then m.args[i] else fb`
    for any non-negative index `i : Nat`. -/
theorem natGuarded_args_exact (m : MainArgsVal) (i : Nat) (fb : String) :
    evalExpr m (Int.ofNat i) (natGuardedIndexExpr .fArgs fb) =
      .ok (.vStr (if h : i < m.args.length then m.args[i]'h else fb)) := by
  unfold natGuardedIndexExpr
  have hLenEval := mainFieldLen_evals_exact m (Int.ofNat i) .fArgs
  simp only [evalExpr, hLenEval]
  by_cases hLt : i < m.args.length
  · have h0 : (0 : Int) ≤ Int.ofNat i := Int.natCast_nonneg i
    have h1 : (Int.ofNat i).toNat < m.args.length := by simpa using hLt
    have hEv := evalMainFieldIndex_inBounds m .fArgs (Int.ofNat i) h0 h1
    simpa [MainArgsVal.getField, hLt] using hEv
  · simp [MainArgsVal.getField, hLt]

/-- Theorem 22: Exact operational semantics of `if i < m.stdin.len then m.stdin[i] else fb`
    for any non-negative index `i : Nat`. -/
theorem natGuarded_stdin_exact (m : MainArgsVal) (i : Nat) (fb : String) :
    evalExpr m (Int.ofNat i) (natGuardedIndexExpr .fStdin fb) =
      .ok (.vStr (if h : i < m.stdin.length then m.stdin[i]'h else fb)) := by
  unfold natGuardedIndexExpr
  have hLenEval := mainFieldLen_evals_exact m (Int.ofNat i) .fStdin
  simp only [evalExpr, hLenEval]
  by_cases hLt : i < m.stdin.length
  · have h0 : (0 : Int) ≤ Int.ofNat i := Int.natCast_nonneg i
    have h1 : (Int.ofNat i).toNat < m.stdin.length := by simpa using hLt
    have hEv := evalMainFieldIndex_inBounds m .fStdin (Int.ofNat i) h0 h1
    simpa [MainArgsVal.getField, hLt] using hEv
  · simp [MainArgsVal.getField, hLt]

/-- Theorem 23: Bounds safety & type preservation for `natGuardedIndexExpr`:
    never traps (`≠ trapOob`), never type-errors, and always yields a well-typed `#str`. -/
theorem natGuarded_safe_and_typed (m : MainArgsVal) (i : Nat) (f : MainArgsField) (fb : String) :
    ∃ s : String,
      evalExpr m (Int.ofNat i) (natGuardedIndexExpr f fb) = .ok (.vStr s) ∧
      ValHasTy (.vStr s) .tStr ∧
      evalExpr m (Int.ofNat i) (natGuardedIndexExpr f fb) ≠ .trapOob := by
  cases f with
  | fArgs =>
      refine ⟨if h : i < m.args.length then m.args[i]'h else fb,
        natGuarded_args_exact m i fb, ValHasTy.tyPrim (PrimHasTy.tyStr _), ?_⟩
      rw [natGuarded_args_exact]; intro h; cases h
  | fStdin =>
      refine ⟨if h : i < m.stdin.length then m.stdin[i]'h else fb,
        natGuarded_stdin_exact m i fb, ValHasTy.tyPrim (PrimHasTy.tyStr _), ?_⟩
      rw [natGuarded_stdin_exact]; intro h; cases h

/-- Theorem 24: Exact operational semantics and total bounds safety of
    `if 0 <= i && i < m.<f>.len then m.<f>[i] else fb` for arbitrary signed `i : Int`. -/
theorem signedGuarded_exact_and_safe (m : MainArgsVal) (i : Int)
    (f : MainArgsField) (fb : String) :
    evalExpr m i (signedGuardedIndexExpr f fb) =
      .ok (.vStr (if h : 0 ≤ i ∧ i.toNat < (m.getField f).length then
        (m.getField f)[i.toNat]'h.2 else fb)) := by
  unfold signedGuardedIndexExpr
  have hLenEval := mainFieldLen_evals_exact m i f
  by_cases h0 : (0 : Int) ≤ i
  · by_cases h1 : i.toNat < (m.getField f).length
    · have hIntLt : i < Int.ofNat (m.getField f).length := by rw [Int.ofNat_eq_natCast]; omega
      have hEv := evalMainFieldIndex_inBounds m f i h0 h1
      simp only [evalExpr, hLenEval, h0, hIntLt, decide_true, h1, and_self, ↓reduceDIte]
      exact hEv
    · have hIntNotLt : ¬ (i < ((m.getField f).length : Int)) := by omega
      simp [evalExpr, hLenEval, h0, hIntNotLt, h1]
  · simp [evalExpr, h0]

private theorem extractGuardFacts_sound (m : MainArgsVal) (i : Int) (cond : Expr)
    (hTrue : evalExpr m i cond = .ok (.vBool true)) :
    ((extractGuardFacts cond).nonNeg = true → (0 : Int) ≤ i) ∧
    ((extractGuardFacts cond).ltArgsLen = true → i < Int.ofNat m.args.length) ∧
    ((extractGuardFacts cond).ltStdinLen = true → i < Int.ofNat m.stdin.length) := by
  induction cond with
  | le a b _ _ =>
      cases a with
      | intLit z =>
          cases b with
          | varIdx =>
              cases z with
              | ofNat n =>
                  cases n with
                  | zero =>
                      simp [extractGuardFacts]
                      simp [evalExpr] at hTrue
                      exact hTrue
                  | succ _ =>
                      exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
              | negSucc _ => simp [extractGuardFacts]
          | _ => simp [extractGuardFacts]
      | _ => simp [extractGuardFacts]
  | lt a b _ _ =>
      cases a with
      | varIdx =>
          cases b with
          | fieldProj recv fnm =>
              cases recv with
              | fieldProj recv2 fnm2 =>
                  cases recv2 with
                  | varMain =>
                      by_cases hLen : fnm = "len"
                      · subst hLen
                        by_cases hArgs : fnm2 = "args"
                        · subst hArgs
                          simp [extractGuardFacts]
                          simp [evalExpr, evalFieldAccess, strsToVals_length] at hTrue
                          exact hTrue
                        · by_cases hStdin : fnm2 = "stdin"
                          · subst hStdin
                            simp [extractGuardFacts]
                            simp [evalExpr, evalFieldAccess, strsToVals_length] at hTrue
                            exact hTrue
                          · simp [extractGuardFacts, hArgs, hStdin]
                      · simp [extractGuardFacts, hLen]
                  | _ => simp [extractGuardFacts]
              | _ => simp [extractGuardFacts]
          | _ => simp [extractGuardFacts]
      | _ => simp [extractGuardFacts]
  | andE a b iha ihb =>
      simp [evalExpr] at hTrue
      cases ha : evalExpr m i a with
      | ok va =>
          cases va with
          | vPrim pa =>
              cases pa with
              | pvBool ba =>
                  cases ba with
                  | false => simp [ha] at hTrue
                  | true =>
                      simp [ha] at hTrue
                      cases hb : evalExpr m i b with
                      | ok vb =>
                          cases vb with
                          | vPrim pb =>
                              cases pb with
                              | pvBool bb =>
                                  cases bb with
                                  | false => simp [hb] at hTrue
                                  | true =>
                                      have ⟨ha0, ha1, ha2⟩ := iha ha
                                      have ⟨hb0, hb1, hb2⟩ := ihb hb
                                      simp [extractGuardFacts, BoundsFacts.merge]
                                      exact ⟨fun h => h.elim ha0 hb0,
                                             fun h => h.elim ha1 hb1,
                                             fun h => h.elim ha2 hb2⟩
                              | _ => simp [hb] at hTrue
                          | _ => simp [hb] at hTrue
                      | trapOob => simp [hb] at hTrue
                      | typeErr _ => simp [hb] at hTrue
              | _ => simp [ha] at hTrue
          | _ => simp [ha] at hTrue
      | trapOob => simp [ha] at hTrue
      | typeErr _ => simp [ha] at hTrue
  | _ => simp [extractGuardFacts]

/-- Theorem 25: End-to-end soundness of static bounds-fact verification:
    whenever `isProvablyInBounds (extractGuardFacts cond) f = true` and `cond`
    evaluates to `true`, indexing `m.<f>[i]` is provably in-bounds, never traps,
    and returns `.ok (.vStr s)` with `ValHasTy (.vStr s) .tStr`. -/
theorem provablyInBounds_eliminates_trap (m : MainArgsVal) (i : Int)
    (cond : Expr) (f : MainArgsField)
    (hProv : isProvablyInBounds (extractGuardFacts cond) f = true)
    (hTrue : evalExpr m i cond = .ok (.vBool true)) :
    ∃ s : String,
      evalExpr m i (mainFieldIndexExpr f) = .ok (.vStr s) ∧
      ValHasTy (.vStr s) .tStr ∧
      evalExpr m i (mainFieldIndexExpr f) ≠ .trapOob := by
  have ⟨hNonNeg, hLtArgs, hLtStdin⟩ := extractGuardFacts_sound m i cond hTrue
  cases f with
  | fArgs =>
      simp [isProvablyInBounds] at hProv
      have h0 : (0 : Int) ≤ i := hNonNeg hProv.1
      have hLt : i < Int.ofNat m.args.length := hLtArgs hProv.2
      have h1 : i.toNat < m.args.length := by rw [Int.ofNat_eq_natCast] at hLt; omega
      have hEv := evalMainFieldIndex_inBounds m .fArgs i h0 h1
      refine ⟨m.args[i.toNat]'h1, hEv, ValHasTy.tyPrim (PrimHasTy.tyStr _), ?_⟩
      rw [hEv]; intro h; cases h
  | fStdin =>
      simp [isProvablyInBounds] at hProv
      have h0 : (0 : Int) ≤ i := hNonNeg hProv.1
      have hLt : i < Int.ofNat m.stdin.length := hLtStdin hProv.2
      have h1 : i.toNat < m.stdin.length := by rw [Int.ofNat_eq_natCast] at hLt; omega
      have hEv := evalMainFieldIndex_inBounds m .fStdin i h0 h1
      refine ⟨m.stdin[i.toNat]'h1, hEv, ValHasTy.tyPrim (PrimHasTy.tyStr _), ?_⟩
      rw [hEv]; intro h; cases h

/-! ## 8. Part D: Structural Record Coercion Soundness -/

private theorem extractStrList_strsToVals (xs : List String) :
    extractStrList (strsToVals xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons s tl ih => simp [strsToVals, extractStrList] at ih ⊢; exact ih

/-- Theorem 26: Coercing `{ args: xs, stdin: ys }` preserves both fields verbatim. -/
theorem coerceRecord_preserves_args_stdin (xs ys : List String) :
    coerceRecordToMainArgs
      [("args", .vArray (strsToVals xs)), ("stdin", .vArray (strsToVals ys))] =
      some { args := xs, stdin := ys } := by
  simp [coerceRecordToMainArgs, findRecordStrList, extractStrList_strsToVals]

/-- Theorem 27: Coercing `{ args: xs }` with omitted `stdin` defaults `stdin` to `[]`. -/
theorem coerceRecord_missing_stdin_defaults_empty (xs : List String) :
    coerceRecordToMainArgs [("args", .vArray (strsToVals xs))] =
      some { args := xs, stdin := [] } := by
  simp [coerceRecordToMainArgs, findRecordStrList, extractStrList_strsToVals]

/-- Theorem 28: Extra fields present on a coerced record (e.g. `"env"`) are never
    exposed through `#mainArgs` field projection. -/
theorem coerceRecord_hides_extra_fields (xs : List String) (extraVal : Val) :
    ∃ m : MainArgsVal,
      coerceRecordToMainArgs
        [("args", .vArray (strsToVals xs)), ("env", extraVal)] = some m ∧
      evalFieldAccess (.vMainArgs m) "env" = .error (.unknownMainArgsProperty "env") := by
  refine ⟨{ args := xs, stdin := [] }, ?_, rfl⟩
  simp [coerceRecordToMainArgs, findRecordStrList, extractStrList_strsToVals]

/-! ## 9. Part E: Negative Counterexamples & Rejection Properties -/

/-- Theorem 29: Unknown `#mainArgs` fields (`"argv"`, `"argc"`, `"env"`, `"len"`)
    are statically rejected by `typecheckExpr`. -/
theorem reject_unknown_mainArgs_fields :
    typecheckExpr (.fieldProj .varMain "argv") = .error (.unknownMainArgsProperty "argv") ∧
    typecheckExpr (.fieldProj .varMain "argc") = .error (.unknownMainArgsProperty "argc") ∧
    typecheckExpr (.fieldProj .varMain "env")  = .error (.unknownMainArgsProperty "env")  ∧
    typecheckExpr (.fieldProj .varMain "len")  = .error (.unknownMainArgsProperty "len") :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Theorem 30: Indexing an unknown `#mainArgs` field fails static typechecking. -/
theorem reject_unknown_mainArgs_field_index (fnm : String)
    (hArgs : fnm ≠ "args") (hStdin : fnm ≠ "stdin") :
    typecheckExpr (.arrIndex (.fieldProj .varMain fnm) .varIdx) =
      .error (.unknownMainArgsProperty fnm) := by
  simp [typecheckExpr, lowerMainArgsField_unknown_rejected fnm hArgs hStdin]

/-- Theorem 31: Directly indexing `#mainArgs` without `.args`/`.stdin` is rejected. -/
theorem reject_direct_mainArgs_index :
    typecheckExpr (.arrIndex .varMain .varIdx) = .error (.notIndexable .tMainArgs) := rfl

/-- Theorem 32: Negative counterexample — unguarded `m.args[0]` traps with `trapOob`
    on empty `args = []`. -/
theorem counterexample_unguarded_empty_traps :
    evalExpr { args := [], stdin := [] } 0 (mainFieldIndexExpr .fArgs) = .trapOob := rfl

/-- Theorem 33: Negative counterexample — off-by-one guard `0 <= i && i <= m.args.len`
    traps with `trapOob` when `i = m.args.length`. -/
theorem counterexample_le_off_by_one_traps :
    let m : MainArgsVal := { args := ["zedc"], stdin := [] }
    let badGuard : Expr :=
      .ite (.andE (.le (.intLit 0) .varIdx) (.le .varIdx (mainFieldLenExpr .fArgs)))
           (mainFieldIndexExpr .fArgs) (.strLit "fallback")
    evalExpr m 1 badGuard = .trapOob := rfl

/-- Theorem 34: Negative counterexample — omitting `0 <= i` in
    `if i < m.args.len then m.args[i] else fb` traps with `trapOob` for `i = -1`. -/
theorem counterexample_negative_signed_index_traps :
    let m : MainArgsVal := { args := ["zedc"], stdin := [] }
    evalExpr m (-1) (natGuardedIndexExpr .fArgs "fallback") = .trapOob := rfl

/-- Theorem 35: Negative counterexample — cross-field guard using `m.stdin.len`
    to guard `m.args[i]` traps with `trapOob` when `m.args` is shorter than `m.stdin`. -/
theorem counterexample_cross_field_guard_traps :
    let m : MainArgsVal := { args := [], stdin := ["line0"] }
    let crossGuard : Expr :=
      .ite (.andE (.le (.intLit 0) .varIdx) (.lt .varIdx (mainFieldLenExpr .fStdin)))
           (mainFieldIndexExpr .fArgs) (.strLit "fallback")
    evalExpr m 0 crossGuard = .trapOob := rfl

/-- Theorem 36: Static guard checker rejects off-by-one (`<=`), missing lower bound,
    and cross-field (`stdin.len` for `.fArgs`) guards, while accepting the sound guard. -/
theorem boundsFacts_rejects_unsound_guards_and_accepts_sound :
    let offByOne := Expr.andE (.le (.intLit 0) .varIdx) (.le .varIdx (mainFieldLenExpr .fArgs))
    let noLower  := Expr.lt .varIdx (mainFieldLenExpr .fArgs)
    let crossFld := Expr.andE (.le (.intLit 0) .varIdx) (.lt .varIdx (mainFieldLenExpr .fStdin))
    let soundG   := Expr.andE (.le (.intLit 0) .varIdx) (.lt .varIdx (mainFieldLenExpr .fArgs))
    isProvablyInBounds (extractGuardFacts offByOne) .fArgs = false ∧
    isProvablyInBounds (extractGuardFacts noLower)  .fArgs = false ∧
    isProvablyInBounds (extractGuardFacts crossFld) .fArgs = false ∧
    isProvablyInBounds (extractGuardFacts soundG)   .fArgs = true :=
  ⟨rfl, rfl, rfl, rfl⟩

end ZedVerify.Stage1MainArgsFieldTypingSound
