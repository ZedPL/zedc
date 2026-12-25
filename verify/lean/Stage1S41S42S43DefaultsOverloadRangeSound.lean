/-
  Wave 48 — Stage 1 S41 + S27 + S42 + S43 Unified Soundness Proof (#433)
  `verify/lean/Stage1S41S42S43DefaultsOverloadRangeSound.lean`

  Formally models and proves three Stage 1 frontend/typecheck/lowering invariants:
  1. **Default-Argument Evaluation & Named-Argument Slot Resolution Soundness (`S41` + `S27`)**:
     - Parameter declarations with optional default expressions evaluated in the callee's
       module environment extended with earlier bound parameters.
     - Lowering a well-typed default expression NEVER substitutes untyped integer `0` for
       non-int types (`Utf8String`, `Array`, `Rat`, `F64`, `Struct`).
     - Named-argument slot resolution is strictly injective, total on valid calls, rejects
       positional-after-named (`E_CALL_POS_AFTER_NAMED`), arity overflow (`E_CALL_ARITY`),
       unknown labels (`E_CALL_UNKNOWN_ARG`), duplicate labels (`E_CALL_DUP_ARG`), and
       missing required parameters (`E_CALL_MISSING_ARG`), and preserves written-order
       side-effect evaluation before permutation.
  2. **Overloaded Function Facet-Check Dispatch Soundness (`S42`)**:
     - Overloaded function tables (`String → List FnSig`) resolving calls to the exact
       selected overload and checking taint (`#secret`/`#clean`), physical units, and
       integer range bounds against that exact overload.
     - Adding any unrelated (or more permissive) later overload NEVER bypasses any taint,
       physical-unit, or range obligation of the selected overload.
  3. **Compile-Time Constant Range Bound Soundness (`S43`)**:
     - Range bounds distinguishing `#unbounded` vs `#constExpr(e)` evaluated in a module
       constant environment.
     - Any written bound referencing an undefined constant or non-constant expression
       (runtime variable or function call) fails closed with `#invalidRange`.
     - Valid constant expressions (`LIM`, `2 * 5`, `0..<LIM`) produce exact sound interval
       constraints.

  Standalone zero-trust Lean 4.36 proof (zero external imports, zero custom axioms,
  zero `opaqueInfo`, zero `sorry`/`admit`/`native_decide`/`partial`/`unsafe`).
-/

namespace ZedVerify.Stage1S41S42S43DefaultsOverloadRangeSound

/-! ============================================================================
    PART 1: DEFAULT-ARGUMENT EVALUATION & NAMED-ARGUMENT SLOT RESOLUTION (S41+S27)
    ============================================================================ -/

/-- Core Zed value types relevant to default-argument lowering (`S41`). -/
inductive ZedTy where
  | intTy | utf8String | arrayTy | ratTy | f64Ty | structTy
  deriving DecidableEq

/-- Runtime values tagged by their concrete Zed representation. -/
inductive Val where
  | vInt (n : Int)
  | vStr (s : String)
  | vArr (elems : List Int)
  | vRat (num : Int) (den : Nat)
  | vF64 (bits : UInt64)
  | vStruct (tag : Nat) (fields : List Int)

def valTy : Val → ZedTy
  | Val.vInt _ => ZedTy.intTy
  | Val.vStr _ => ZedTy.utf8String
  | Val.vArr _ => ZedTy.arrayTy
  | Val.vRat _ _ => ZedTy.ratTy
  | Val.vF64 _ => ZedTy.f64Ty
  | Val.vStruct _ _ => ZedTy.structTy

/-- Non-int Zed types (`Utf8String`, `Array`, `Rat`, `F64`, `Struct`). -/
def isNonIntTy (ty : ZedTy) : Prop := ty ≠ ZedTy.intTy

theorem val_of_nonIntTy_ne_zero {v : Val} {ty : ZedTy}
    (hty : valTy v = ty) (hnon : isNonIntTy ty) : v ≠ Val.vInt 0 := by
  intro heq; subst heq; exact hnon hty.symm

/-- Default-argument expression AST evaluated in callee module env + earlier bound params. -/
inductive DefExpr where
  | litInt (n : Int)
  | litStr (s : String)
  | litArr (elems : List Int)
  | litRat (num : Int) (den : Nat)
  | litF64 (bits : UInt64)
  | litStruct (tag : Nat) (fields : List Int)
  | varRef (name : String)
  | addInt (a b : DefExpr)
  | concatStr (a b : DefExpr)

abbrev ValEnv := List (String × Val)
abbrev TyEnv := List (String × ZedTy)

def envLookup : ValEnv → String → Option Val
  | [], _ => none
  | (k, v) :: rest, name => if k = name then some v else envLookup rest name

def tyEnvLookup : TyEnv → String → Option ZedTy
  | [], _ => none
  | (k, t) :: rest, name => if k = name then some t else tyEnvLookup rest name

def envWellTyped (env : ValEnv) (tyEnv : TyEnv) : Prop :=
  ∀ x ty, tyEnvLookup tyEnv x = some ty → ∃ v, envLookup env x = some v ∧ valTy v = ty

theorem envWellTyped_extend {env : ValEnv} {tyEnv : TyEnv} {x : String} {v : Val} {ty : ZedTy}
    (hwt : envWellTyped env tyEnv) (hv : valTy v = ty) :
    envWellTyped ((x, v) :: env) ((x, ty) :: tyEnv) := by
  intro y ty' hlook
  unfold tyEnvLookup at hlook; unfold envLookup
  by_cases hxy : x = y
  · subst hxy; simp at hlook; subst hlook; exact ⟨v, by simp, hv⟩
  · simp [hxy] at hlook ⊢; exact hwt y ty' hlook

inductive DefExprHasTy (tyEnv : TyEnv) : DefExpr → ZedTy → Prop where
  | litInt (n : Int) : DefExprHasTy tyEnv (DefExpr.litInt n) ZedTy.intTy
  | litStr (s : String) : DefExprHasTy tyEnv (DefExpr.litStr s) ZedTy.utf8String
  | litArr (es : List Int) : DefExprHasTy tyEnv (DefExpr.litArr es) ZedTy.arrayTy
  | litRat (n : Int) (d : Nat) : DefExprHasTy tyEnv (DefExpr.litRat n d) ZedTy.ratTy
  | litF64 (b : UInt64) : DefExprHasTy tyEnv (DefExpr.litF64 b) ZedTy.f64Ty
  | litStruct (t : Nat) (fs : List Int) : DefExprHasTy tyEnv (DefExpr.litStruct t fs) ZedTy.structTy
  | varRef {x : String} {ty : ZedTy} (h : tyEnvLookup tyEnv x = some ty) :
      DefExprHasTy tyEnv (DefExpr.varRef x) ty
  | addInt {a b : DefExpr}
      (ha : DefExprHasTy tyEnv a ZedTy.intTy) (hb : DefExprHasTy tyEnv b ZedTy.intTy) :
      DefExprHasTy tyEnv (DefExpr.addInt a b) ZedTy.intTy
  | concatStr {a b : DefExpr}
      (ha : DefExprHasTy tyEnv a ZedTy.utf8String) (hb : DefExprHasTy tyEnv b ZedTy.utf8String) :
      DefExprHasTy tyEnv (DefExpr.concatStr a b) ZedTy.utf8String

def evalDefExpr (env : ValEnv) : DefExpr → Option Val
  | DefExpr.litInt n => some (Val.vInt n)
  | DefExpr.litStr s => some (Val.vStr s)
  | DefExpr.litArr es => some (Val.vArr es)
  | DefExpr.litRat n d => some (Val.vRat n d)
  | DefExpr.litF64 b => some (Val.vF64 b)
  | DefExpr.litStruct t fs => some (Val.vStruct t fs)
  | DefExpr.varRef x => envLookup env x
  | DefExpr.addInt a b =>
      match evalDefExpr env a, evalDefExpr env b with
      | some (Val.vInt x), some (Val.vInt y) => some (Val.vInt (x + y))
      | _, _ => none
  | DefExpr.concatStr a b =>
      match evalDefExpr env a, evalDefExpr env b with
      | some (Val.vStr x), some (Val.vStr y) => some (Val.vStr (x ++ y))
      | _, _ => none

/-- Type soundness of default-argument evaluation in callee module env + earlier bound params. -/
theorem evalDefExpr_sound {env : ValEnv} {tyEnv : TyEnv} {e : DefExpr} {ty : ZedTy}
    (hwt : envWellTyped env tyEnv) (hty : DefExprHasTy tyEnv e ty) :
    ∃ v, evalDefExpr env e = some v ∧ valTy v = ty := by
  induction hty with
  | litInt n => exact ⟨Val.vInt n, rfl, rfl⟩
  | litStr s => exact ⟨Val.vStr s, rfl, rfl⟩
  | litArr es => exact ⟨Val.vArr es, rfl, rfl⟩
  | litRat n d => exact ⟨Val.vRat n d, rfl, rfl⟩
  | litF64 b => exact ⟨Val.vF64 b, rfl, rfl⟩
  | litStruct t fs => exact ⟨Val.vStruct t fs, rfl, rfl⟩
  | varRef h => exact hwt _ _ h
  | addInt _ _ iha ihb =>
      rcases iha with ⟨va, hva, htya⟩; rcases ihb with ⟨vb, hvb, htyb⟩
      cases va <;> simp [valTy] at htya
      cases vb <;> simp [valTy] at htyb
      rename_i na nb
      exact ⟨Val.vInt (na + nb), by simp [evalDefExpr, hva, hvb], rfl⟩
  | concatStr _ _ iha ihb =>
      rcases iha with ⟨va, hva, htya⟩; rcases ihb with ⟨vb, hvb, htyb⟩
      cases va <;> simp [valTy] at htya
      cases vb <;> simp [valTy] at htyb
      rename_i sa sb
      exact ⟨Val.vStr (sa ++ sb), by simp [evalDefExpr, hva, hvb], rfl⟩

/-- S41(a): Lowering a well-typed default expression in `boundEnv ++ modEnv` NEVER
    substitutes untyped integer `0` for any non-int type. -/
theorem lowerDefault_no_untyped_zero {boundEnv modEnv : ValEnv} {tyEnv : TyEnv}
    {e : DefExpr} {ty : ZedTy}
    (hwt : envWellTyped (boundEnv ++ modEnv) tyEnv)
    (hty : DefExprHasTy tyEnv e ty) (hnon : isNonIntTy ty) :
    ∃ v, evalDefExpr (boundEnv ++ modEnv) e = some v ∧ valTy v = ty ∧ v ≠ Val.vInt 0 := by
  rcases evalDefExpr_sound hwt hty with ⟨v, hev, hvt⟩
  exact ⟨v, hev, hvt, val_of_nonIntTy_ne_zero hvt hnon⟩

theorem lowerDefault_no_zero_utf8String {env : ValEnv} {tyEnv : TyEnv} {e : DefExpr}
    (hwt : envWellTyped env tyEnv) (hty : DefExprHasTy tyEnv e ZedTy.utf8String) :
    ∃ v, evalDefExpr env e = some v ∧ valTy v = ZedTy.utf8String ∧ v ≠ Val.vInt 0 := by
  rcases evalDefExpr_sound hwt hty with ⟨v, hev, hvt⟩
  exact ⟨v, hev, hvt, val_of_nonIntTy_ne_zero hvt (by intro h; cases h)⟩

theorem lowerDefault_no_zero_array {env : ValEnv} {tyEnv : TyEnv} {e : DefExpr}
    (hwt : envWellTyped env tyEnv) (hty : DefExprHasTy tyEnv e ZedTy.arrayTy) :
    ∃ v, evalDefExpr env e = some v ∧ valTy v = ZedTy.arrayTy ∧ v ≠ Val.vInt 0 := by
  rcases evalDefExpr_sound hwt hty with ⟨v, hev, hvt⟩
  exact ⟨v, hev, hvt, val_of_nonIntTy_ne_zero hvt (by intro h; cases h)⟩

theorem lowerDefault_no_zero_rat {env : ValEnv} {tyEnv : TyEnv} {e : DefExpr}
    (hwt : envWellTyped env tyEnv) (hty : DefExprHasTy tyEnv e ZedTy.ratTy) :
    ∃ v, evalDefExpr env e = some v ∧ valTy v = ZedTy.ratTy ∧ v ≠ Val.vInt 0 := by
  rcases evalDefExpr_sound hwt hty with ⟨v, hev, hvt⟩
  exact ⟨v, hev, hvt, val_of_nonIntTy_ne_zero hvt (by intro h; cases h)⟩

theorem lowerDefault_no_zero_f64 {env : ValEnv} {tyEnv : TyEnv} {e : DefExpr}
    (hwt : envWellTyped env tyEnv) (hty : DefExprHasTy tyEnv e ZedTy.f64Ty) :
    ∃ v, evalDefExpr env e = some v ∧ valTy v = ZedTy.f64Ty ∧ v ≠ Val.vInt 0 := by
  rcases evalDefExpr_sound hwt hty with ⟨v, hev, hvt⟩
  exact ⟨v, hev, hvt, val_of_nonIntTy_ne_zero hvt (by intro h; cases h)⟩

theorem lowerDefault_no_zero_struct {env : ValEnv} {tyEnv : TyEnv} {e : DefExpr}
    (hwt : envWellTyped env tyEnv) (hty : DefExprHasTy tyEnv e ZedTy.structTy) :
    ∃ v, evalDefExpr env e = some v ∧ valTy v = ZedTy.structTy ∧ v ≠ Val.vInt 0 := by
  rcases evalDefExpr_sound hwt hty with ⟨v, hev, hvt⟩
  exact ⟨v, hev, hvt, val_of_nonIntTy_ne_zero hvt (by intro h; cases h)⟩

/-- Parameter declaration with optional default expression. -/
structure ParamDecl where
  name : String
  ty : ZedTy
  defaultExpr : Option DefExpr

/-- Sequential parameter-frame binding: each parameter either takes its provided value
    or evaluates its default expression in `env` extended with earlier bound parameters. -/
def bindParamFrame : List (ParamDecl × Option Val) → ValEnv → Option (List Val × ValEnv)
  | [], env => some ([], env)
  | (p, some v) :: rest, env =>
      match bindParamFrame rest ((p.name, v) :: env) with
      | some (vs, env') => some (v :: vs, env')
      | none => none
  | (p, none) :: rest, env =>
      match p.defaultExpr with
      | none => none
      | some e =>
          match evalDefExpr env e with
          | none => none
          | some v =>
              match bindParamFrame rest ((p.name, v) :: env) with
              | some (vs, env') => some (v :: vs, env')
              | none => none

inductive FrameSlotsWellTyped : List (ParamDecl × Option Val) → TyEnv → Prop where
  | nil (tyEnv : TyEnv) : FrameSlotsWellTyped [] tyEnv
  | provided {p : ParamDecl} {v : Val} {rest : List (ParamDecl × Option Val)} {tyEnv : TyEnv}
      (hv : valTy v = p.ty)
      (hrest : FrameSlotsWellTyped rest ((p.name, p.ty) :: tyEnv)) :
      FrameSlotsWellTyped ((p, some v) :: rest) tyEnv
  | defaulted {p : ParamDecl} {e : DefExpr} {rest : List (ParamDecl × Option Val)} {tyEnv : TyEnv}
      (hdef : p.defaultExpr = some e) (he : DefExprHasTy tyEnv e p.ty)
      (hrest : FrameSlotsWellTyped rest ((p.name, p.ty) :: tyEnv)) :
      FrameSlotsWellTyped ((p, none) :: rest) tyEnv

/-- Full frame binding preserves parameter types across all provided and defaulted slots. -/
theorem bindParamFrame_sound {slots : List (ParamDecl × Option Val)}
    {env : ValEnv} {tyEnv : TyEnv}
    (hwt : envWellTyped env tyEnv) (hsl : FrameSlotsWellTyped slots tyEnv) :
    ∃ vs env', bindParamFrame slots env = some (vs, env') ∧
      vs.map valTy = slots.map (fun s => s.1.ty) := by
  induction hsl generalizing env with
  | nil _ => exact ⟨[], env, rfl, rfl⟩
  | @provided p v rest _ hv _ ih =>
      rcases ih (envWellTyped_extend hwt hv) with ⟨vs, env', hbind, hmap⟩
      exact ⟨v :: vs, env', by simp [bindParamFrame, hbind], by simp [hv, hmap]⟩
  | @defaulted p e rest _ hdef he _ ih =>
      rcases evalDefExpr_sound hwt he with ⟨v, hev, hvt⟩
      rcases ih (envWellTyped_extend hwt hvt) with ⟨vs, env', hbind, hmap⟩
      exact ⟨v :: vs, env', by simp [bindParamFrame, hdef, hev, hbind], by simp [hvt, hmap]⟩

/-! --- Part 1B: S27 Named-Argument Slot Resolution, Error Tags & Evaluation Order --- -/

inductive CallArgError where
  | posAfterNamed | arity
  | unknownArg (label : String)
  | dupArg (label : String)
  | missingArg (param : String)
  deriving DecidableEq

def CallArgError.tag : CallArgError → String
  | CallArgError.posAfterNamed => "E_CALL_POS_AFTER_NAMED"
  | CallArgError.arity => "E_CALL_ARITY"
  | CallArgError.unknownArg _ => "E_CALL_UNKNOWN_ARG"
  | CallArgError.dupArg _ => "E_CALL_DUP_ARG"
  | CallArgError.missingArg _ => "E_CALL_MISSING_ARG"

abbrev ArgLabel := Option String

def findParamIdxAux : List String → String → Nat → Option Nat
  | [], _, _ => none
  | n :: rest, lbl, idx => if n = lbl then some idx else findParamIdxAux rest lbl (idx + 1)

def findParamIdx (paramNames : List String) (lbl : String) : Option Nat :=
  findParamIdxAux paramNames lbl 0

theorem findParamIdxAux_lt {ps : List String} {lbl : String} {k p : Nat}
    (h : findParamIdxAux ps lbl k = some p) : k ≤ p ∧ p < k + ps.length := by
  induction ps generalizing k with
  | nil => simp [findParamIdxAux] at h
  | cons n rest ih =>
      unfold findParamIdxAux at h
      split at h
      · injection h with hp; subst hp; exact ⟨Nat.le_refl k, by simp⟩
      · rcases ih h with ⟨hle, hlt⟩; exact ⟨Nat.le_trans (Nat.le_succ k) hle, by simp; omega⟩

theorem findParamIdx_lt {ps : List String} {lbl : String} {p : Nat}
    (h : findParamIdx ps lbl = some p) : p < ps.length := by
  have := findParamIdxAux_lt h; omega

def resolveLabelsAux (paramNames : List String) :
    List ArgLabel → Nat → Bool → List Nat → Except CallArgError (List Nat)
  | [], _, _, acc => Except.ok acc.reverse
  | none :: rest, argIdx, seenNamed, acc =>
      if seenNamed then Except.error CallArgError.posAfterNamed
      else if argIdx ≥ paramNames.length then Except.error CallArgError.arity
      else if acc.contains argIdx then Except.error (CallArgError.dupArg (paramNames.getD argIdx ""))
      else resolveLabelsAux paramNames rest (argIdx + 1) false (argIdx :: acc)
  | some lbl :: rest, argIdx, _, acc =>
      match findParamIdx paramNames lbl with
      | none => Except.error (CallArgError.unknownArg lbl)
      | some slot =>
          if acc.contains slot then Except.error (CallArgError.dupArg lbl)
          else resolveLabelsAux paramNames rest (argIdx + 1) true (slot :: acc)

def checkMissingAux : List String → List Bool → List Nat → Nat → Except CallArgError Unit
  | [], _, _, _ => Except.ok ()
  | name :: restNames, hasDef, boundSlots, p =>
      if boundSlots.contains p || hasDef.getD p false then
        checkMissingAux restNames hasDef boundSlots (p + 1)
      else Except.error (CallArgError.missingArg name)

def resolveCallArgs (paramNames : List String) (hasDefault : List Bool)
    (labels : List ArgLabel) : Except CallArgError (List Nat) :=
  match resolveLabelsAux paramNames labels 0 false [] with
  | Except.error e => Except.error e
  | Except.ok argToSlot =>
      match checkMissingAux paramNames hasDefault argToSlot 0 with
      | Except.error e => Except.error e
      | Except.ok () => Except.ok argToSlot

def NoDups : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDups xs

theorem noDups_append_singleton {xs : List Nat} {x : Nat}
    (hnd : NoDups xs) (hnot : x ∉ xs) : NoDups (xs ++ [x]) := by
  induction xs with
  | nil => exact ⟨by simp, trivial⟩
  | cons y ys ih =>
      rcases hnd with ⟨hynot, hys⟩
      refine ⟨?_, ih hys (fun h => hnot (List.mem_cons_of_mem y h))⟩
      intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hynot h1
      · simp at h2; exact hnot (by simp [h2])

theorem noDups_reverse {xs : List Nat} (hnd : NoDups xs) : NoDups xs.reverse := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
      rcases hnd with ⟨hnot, hxs⟩
      rw [List.reverse_cons]
      exact noDups_append_singleton (ih hxs) (fun h => hnot (List.mem_reverse.mp h))

theorem resolveLabelsAux_noDups {ps : List String} {lbls : List ArgLabel}
    {idx : Nat} {seen : Bool} {acc res : List Nat}
    (hacc : NoDups acc) (hres : resolveLabelsAux ps lbls idx seen acc = Except.ok res) :
    NoDups res := by
  induction lbls generalizing idx seen acc with
  | nil => simp [resolveLabelsAux] at hres; subst hres; exact noDups_reverse hacc
  | cons lbl rest ih =>
      cases lbl with
      | none =>
          unfold resolveLabelsAux at hres
          split at hres
          · contradiction
          · split at hres
            · contradiction
            · split at hres
              · contradiction
              · rename_i hnot
                have hmem : idx ∉ acc := fun hm => hnot (List.contains_iff_mem.mpr hm)
                have hnd : NoDups (idx :: acc) := ⟨hmem, hacc⟩
                exact ih hnd hres
      | some s =>
          unfold resolveLabelsAux at hres
          cases hfind : findParamIdx ps s with
          | none => simp [hfind] at hres
          | some slot =>
              simp [hfind] at hres
              split at hres
              · contradiction
              · rename_i hnot
                have hnd : NoDups (slot :: acc) := ⟨hnot, hacc⟩
                exact ih hnd hres

theorem resolveLabelsAux_inBounds {ps : List String} {lbls : List ArgLabel}
    {idx : Nat} {seen : Bool} {acc res : List Nat}
    (hacc : ∀ x ∈ acc, x < ps.length)
    (hres : resolveLabelsAux ps lbls idx seen acc = Except.ok res) :
    ∀ x ∈ res, x < ps.length := by
  induction lbls generalizing idx seen acc with
  | nil =>
      simp [resolveLabelsAux] at hres; subst hres
      exact fun x hx => hacc x (List.mem_reverse.mp hx)
  | cons lbl rest ih =>
      cases lbl with
      | none =>
          unfold resolveLabelsAux at hres
          split at hres
          · contradiction
          · split at hres
            · contradiction
            · split at hres
              · contradiction
              · rename_i _ hlt _
                exact ih (fun x hx => by rcases List.mem_cons.mp hx with rfl | h; omega; exact hacc x h) hres
      | some s =>
          unfold resolveLabelsAux at hres
          cases hfind : findParamIdx ps s with
          | none => simp [hfind] at hres
          | some slot =>
              simp [hfind] at hres
              split at hres
              · contradiction
              · exact ih (fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | h
                  · exact findParamIdx_lt hfind
                  · exact hacc x h) hres

theorem resolveLabelsAux_length {ps : List String} {lbls : List ArgLabel}
    {idx : Nat} {seen : Bool} {acc res : List Nat}
    (hres : resolveLabelsAux ps lbls idx seen acc = Except.ok res) :
    res.length = acc.length + lbls.length := by
  induction lbls generalizing idx seen acc with
  | nil => simp [resolveLabelsAux] at hres; subst hres; simp
  | cons lbl rest ih =>
      cases lbl with
      | none =>
          unfold resolveLabelsAux at hres
          split at hres
          · contradiction
          · split at hres
            · contradiction
            · split at hres
              · contradiction
              · have := ih hres; simp at this ⊢; omega
      | some s =>
          unfold resolveLabelsAux at hres
          cases hfind : findParamIdx ps s with
          | none => simp [hfind] at hres
          | some slot =>
              simp [hfind] at hres
              split at hres
              · contradiction
              · have := ih hres; simp at this ⊢; omega

theorem noDups_index_injective {l : List Nat} (hnd : NoDups l) :
    ∀ i j, i < l.length → j < l.length → l[i]? = l[j]? → i = j := by
  induction l with
  | nil => intro i _ hi; simp at hi
  | cons x xs ih =>
      rcases hnd with ⟨hnot, hxs⟩
      intro i j hi hj heq
      cases i with
      | zero =>
          cases j with
          | zero => rfl
          | succ j' =>
              simp at heq hj
              have hget : xs[j'] = x := by
                rw [List.getElem?_eq_getElem hj] at heq; injection heq with h2; exact h2.symm
              exact False.elim (hnot (hget ▸ List.getElem_mem hj))
      | succ i' =>
          cases j with
          | zero =>
              simp at heq hi
              have hget : xs[i'] = x := by
                simp only [List.getElem?_eq_getElem hi, Option.some.injEq] at heq; exact heq
              exact False.elim (hnot (hget ▸ List.getElem_mem hi))
          | succ j' =>
              simp at hi hj heq
              exact congrArg Nat.succ (ih hxs i' j' hi hj heq)

/-- S27(b) Injectivity & Bounds: Every accepted call produces a strictly injective `argToSlot`. -/
theorem resolveCallArgs_injective {paramNames : List String} {hasDefault : List Bool}
    {labels : List ArgLabel} {argToSlot : List Nat}
    (hok : resolveCallArgs paramNames hasDefault labels = Except.ok argToSlot) :
    argToSlot.length = labels.length ∧
    (∀ s ∈ argToSlot, s < paramNames.length) ∧
    (∀ i j, i < argToSlot.length → j < argToSlot.length →
      argToSlot[i]? = argToSlot[j]? → i = j) := by
  unfold resolveCallArgs at hok
  cases haux : resolveLabelsAux paramNames labels 0 false [] with
  | error e => simp [haux] at hok
  | ok slots =>
      simp [haux] at hok
      cases hmiss : checkMissingAux paramNames hasDefault slots 0 with
      | error e => simp [hmiss] at hok
      | ok _ =>
          simp [hmiss] at hok; subst hok
          have hnd0 : NoDups [] := trivial
          refine ⟨?_, resolveLabelsAux_inBounds (by intro _ h; simp at h) haux,
            noDups_index_injective (resolveLabelsAux_noDups hnd0 haux)⟩
          have hlen := resolveLabelsAux_length haux; simp at hlen; exact hlen

/-- S27(b) Exact Documented Error-Tag Rejections. -/
theorem reject_pos_after_named_tag (ps : List String) (lbl : String) (slot : Nat)
    (hfind : findParamIdx ps lbl = some slot) (rest : List ArgLabel) :
    ∃ e, resolveLabelsAux ps (some lbl :: none :: rest) 0 false [] = Except.error e ∧
      e.tag = "E_CALL_POS_AFTER_NAMED" :=
  ⟨CallArgError.posAfterNamed, by simp [resolveLabelsAux, hfind], rfl⟩

theorem reject_arity_tag (ps : List String) (rest : List ArgLabel)
    (idx : Nat) (hge : idx ≥ ps.length) :
    ∃ e, resolveLabelsAux ps (none :: rest) idx false [] = Except.error e ∧
      e.tag = "E_CALL_ARITY" :=
  ⟨CallArgError.arity, by simp [resolveLabelsAux, hge], rfl⟩

theorem reject_unknown_tag (ps : List String) (lbl : String) (rest : List ArgLabel)
    (hnone : findParamIdx ps lbl = none) :
    ∃ e, resolveLabelsAux ps (some lbl :: rest) 0 false [] = Except.error e ∧
      e.tag = "E_CALL_UNKNOWN_ARG" :=
  ⟨CallArgError.unknownArg lbl, by simp [resolveLabelsAux, hnone], rfl⟩

theorem reject_dup_tag (ps : List String) (lbl : String) (slot : Nat) (rest : List ArgLabel)
    (hfind : findParamIdx ps lbl = some slot) :
    ∃ e, resolveLabelsAux ps (some lbl :: some lbl :: rest) 0 false [] = Except.error e ∧
      e.tag = "E_CALL_DUP_ARG" :=
  ⟨CallArgError.dupArg lbl, by simp [resolveLabelsAux, hfind], rfl⟩

theorem reject_missing_required_tag (name : String) (restNames : List String) :
    ∃ e, checkMissingAux (name :: restNames) [false] [] 0 = Except.error e ∧
      e.tag = "E_CALL_MISSING_ARG" :=
  ⟨CallArgError.missingArg name, by simp [checkMissingAux], rfl⟩

/-- Valid call-site label sequence predicate. -/
def ValidLabelsAux (ps : List String) : List ArgLabel → Nat → Bool → List Nat → Prop
  | [], _, _, _ => True
  | none :: rest, idx, seen, acc =>
      seen = false ∧ idx < ps.length ∧ idx ∉ acc ∧
      ValidLabelsAux ps rest (idx + 1) false (idx :: acc)
  | some lbl :: rest, idx, _, acc =>
      ∃ slot, findParamIdx ps lbl = some slot ∧ slot ∉ acc ∧
      ValidLabelsAux ps rest (idx + 1) true (slot :: acc)

theorem resolveLabelsAux_total_valid {ps : List String} {lbls : List ArgLabel}
    {idx : Nat} {seen : Bool} {acc : List Nat} (hv : ValidLabelsAux ps lbls idx seen acc) :
    ∃ res, resolveLabelsAux ps lbls idx seen acc = Except.ok res := by
  induction lbls generalizing idx seen acc with
  | nil => exact ⟨acc.reverse, rfl⟩
  | cons lbl rest ih =>
      cases lbl with
      | none =>
          rcases hv with ⟨hseen, hlt, hnot, hrest⟩
          subst hseen
          have hge : ¬ (idx ≥ ps.length) := by omega
          simp [resolveLabelsAux, hge, hnot]
          exact ih hrest
      | some s =>
          rcases hv with ⟨slot, hfind, hnot, hrest⟩
          simp [resolveLabelsAux, hfind, hnot]
          exact ih hrest

def AllOmittedHaveDefault : List String → List Bool → List Nat → Nat → Prop
  | [], _, _, _ => True
  | _ :: rest, hasDef, bound, p =>
      (p ∈ bound ∨ hasDef.getD p false = true) ∧
      AllOmittedHaveDefault rest hasDef bound (p + 1)

theorem checkMissingAux_total_valid {ps : List String} {hasDef : List Bool}
    {bound : List Nat} {p : Nat} (h : AllOmittedHaveDefault ps hasDef bound p) :
    checkMissingAux ps hasDef bound p = Except.ok () := by
  induction ps generalizing p with
  | nil => rfl
  | cons n rest ih =>
      rcases h with ⟨hor, hrest⟩
      unfold checkMissingAux
      have hcond : (bound.contains p || hasDef.getD p false) = true := by
        rcases hor with h1 | h2
        · rw [List.contains_iff_mem.mpr h1]; rfl
        · rw [h2]; simp
      simp only [hcond, ↓reduceIte]
      exact ih hrest

/-- S27(b) Totality on Valid Calls. -/
theorem resolveCallArgs_total_valid {ps : List String} {hasDef : List Bool} {lbls : List ArgLabel}
    (hv : ValidLabelsAux ps lbls 0 false [])
    (hdef : ∀ slots, resolveLabelsAux ps lbls 0 false [] = Except.ok slots →
      AllOmittedHaveDefault ps hasDef slots 0) :
    ∃ argToSlot, resolveCallArgs ps hasDef lbls = Except.ok argToSlot := by
  rcases resolveLabelsAux_total_valid hv with ⟨slots, hres⟩
  exact ⟨slots, by simp [resolveCallArgs, hres, checkMissingAux_total_valid (hdef slots hres)]⟩

/-- Stateful call argument recording its value and observable side-effect ID. -/
structure EffectArg where
  val : Val
  effectId : Nat

def evalWrittenOrder (args : List EffectArg) : List Val × List Nat :=
  (args.map EffectArg.val, args.map EffectArg.effectId)

def permuteEvaluatedArgs (nparams : Nat) (argToSlot : List Nat) (vals : List Val) :
    List (Option Val) :=
  (List.range nparams).map fun p =>
    match (argToSlot.zip vals).find? (fun kv => kv.1 == p) with
    | some (_, v) => some v
    | none => none

def evalThenPermute (nparams : Nat) (argToSlot : List Nat) (args : List EffectArg) :
    List (Option Val) × List Nat :=
  let (vals, trace) := evalWrittenOrder args
  (permuteEvaluatedArgs nparams argToSlot vals, trace)

/-- S27(b): Written evaluation order is strictly preserved before permutation. -/
theorem evalThenPermute_preserves_written_order (nparams : Nat) (argToSlot : List Nat)
    (args : List EffectArg) :
    (evalThenPermute nparams argToSlot args).2 = args.map EffectArg.effectId := rfl

/-! ============================================================================
    PART 2: OVERLOADED FUNCTION FACET-CHECK DISPATCH SOUNDNESS (S42)
    ============================================================================ -/

inductive Taint where
  | clean | secret
  deriving DecidableEq

def taintLeq : Taint → Taint → Bool
  | Taint.clean, _ => true
  | Taint.secret, Taint.secret => true
  | Taint.secret, Taint.clean => false

inductive PhysUnit where
  | unitless | meters | seconds | kilograms | volts | metersPerSec
  deriving DecidableEq

structure IntInterval where
  lo : Option Int
  hi : Option Int
  deriving DecidableEq

def inInterval (z : Int) (iv : IntInterval) : Prop :=
  (match iv.lo with | none => True | some l => l ≤ z) ∧
  (match iv.hi with | none => True | some h => z ≤ h)

def intervalSubsumed (argIv reqIv : IntInterval) : Bool :=
  let loOk := match reqIv.lo, argIv.lo with
    | none, _ => true
    | some _, none => false
    | some rl, some al => decide (rl ≤ al)
  let hiOk := match reqIv.hi, argIv.hi with
    | none, _ => true
    | some _, none => false
    | some rh, some ah => decide (ah ≤ rh)
  loOk && hiOk

theorem intervalSubsumed_sound {argIv reqIv : IntInterval}
    (h : intervalSubsumed argIv reqIv = true) :
    ∀ z, inInterval z argIv → inInterval z reqIv := by
  intro z hz
  unfold intervalSubsumed at h
  rcases Bool.and_eq_true_iff.mp h with ⟨hlo, hhi⟩
  rcases hz with ⟨hzlo, hzhi⟩
  constructor
  · cases hrl : reqIv.lo with
    | none => trivial
    | some rl =>
        cases hal : argIv.lo with
        | none => simp [hrl, hal] at hlo
        | some al => simp [hrl, hal] at hlo; simp [hal] at hzlo; omega
  · cases hrh : reqIv.hi with
    | none => trivial
    | some rh =>
        cases hah : argIv.hi with
        | none => simp [hrh, hah] at hhi
        | some ah => simp [hrh, hah] at hhi; simp [hah] at hzhi; omega

structure ParamFacet where
  ty : ZedTy
  maxTaint : Taint
  reqUnit : PhysUnit
  reqRange : IntInterval
  deriving DecidableEq

structure ArgFacet where
  ty : ZedTy
  taint : Taint
  unit : PhysUnit
  range : IntInterval
  deriving DecidableEq

def facetSatisfies (arg : ArgFacet) (req : ParamFacet) : Bool :=
  taintLeq arg.taint req.maxTaint &&
  decide (arg.unit = req.reqUnit) &&
  intervalSubsumed arg.range req.reqRange

def allFacetsSatisfied : List ArgFacet → List ParamFacet → Bool
  | [], [] => true
  | a :: as, p :: ps => facetSatisfies a p && allFacetsSatisfied as ps
  | _, _ => false

theorem allFacetsSatisfied_getElem {args : List ArgFacet} {params : List ParamFacet}
    (h : allFacetsSatisfied args params = true) :
    args.length = params.length ∧
    ∀ k (hk1 : k < args.length) (hk2 : k < params.length),
      facetSatisfies args[k] params[k] = true := by
  induction args generalizing params with
  | nil =>
      cases params with
      | nil => exact ⟨rfl, fun k hk _ => by simp at hk⟩
      | cons _ _ => simp [allFacetsSatisfied] at h
  | cons a as ih =>
      cases params with
      | nil => simp [allFacetsSatisfied] at h
      | cons p ps =>
          simp [allFacetsSatisfied] at h
          rcases h with ⟨hhead, htail⟩
          rcases ih htail with ⟨hlen, hall⟩
          refine ⟨by simp [hlen], fun k hk1 hk2 => ?_⟩
          cases k with
          | zero => exact hhead
          | succ k' => exact hall k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)

structure FnSig where
  sigId : Nat
  paramFacets : List ParamFacet
  deriving DecidableEq

def FnSig.paramTys (s : FnSig) : List ZedTy := s.paramFacets.map ParamFacet.ty

/-- Overloaded function table (`name → List FnSig`). -/
abbrev OverloadTable := String → List FnSig

def appendOverloads (tbl : OverloadTable) (fnName : String) (extra : List FnSig) : OverloadTable :=
  fun name => if name = fnName then tbl name ++ extra else tbl name

def resolveOverload : List FnSig → List ZedTy → Option FnSig
  | [], _ => none
  | s :: rest, argTys =>
      if decide (s.paramTys = argTys) then some s else resolveOverload rest argTys

def checkOverloadCallFacets (tbl : OverloadTable) (fnName : String) (args : List ArgFacet) :
    Option Bool :=
  match resolveOverload (tbl fnName) (args.map ArgFacet.ty) with
  | none => none
  | some sig => some (allFacetsSatisfied args sig.paramFacets)

theorem resolveOverload_append_invariant {sigs extra : List FnSig} {argTys : List ZedTy}
    {sig : FnSig} (hres : resolveOverload sigs argTys = some sig) :
    resolveOverload (sigs ++ extra) argTys = some sig := by
  induction sigs with
  | nil => simp [resolveOverload] at hres
  | cons s rest ih =>
      unfold resolveOverload at hres ⊢
      split at hres
      · rename_i hm; simp [hm] at hres ⊢; exact hres
      · rename_i hn; simp [hn] at hres ⊢; exact ih hres

/-- S42 Master Invariance: Adding ANY unrelated or permissive later overloads cannot alter
    the facet-check verdict of the resolved overload. -/
theorem checkOverloadCallFacets_append_invariant (tbl : OverloadTable) (fnName : String)
    (extra : List FnSig) (args : List ArgFacet) {sig : FnSig}
    (hres : resolveOverload (tbl fnName) (args.map ArgFacet.ty) = some sig) :
    checkOverloadCallFacets (appendOverloads tbl fnName extra) fnName args =
    checkOverloadCallFacets tbl fnName args := by
  unfold checkOverloadCallFacets appendOverloads
  simp [hres, resolveOverload_append_invariant hres]

theorem allFacetsSatisfied_false_of_elem_false {args : List ArgFacet} {params : List ParamFacet}
    {k : Nat} (hk1 : k < args.length) (hk2 : k < params.length)
    (hbad : facetSatisfies args[k] params[k] = false) :
    allFacetsSatisfied args params = false := by
  cases hall : allFacetsSatisfied args params with
  | false => rfl
  | true =>
      have hok := (allFacetsSatisfied_getElem hall).2 k hk1 hk2
      rw [hbad] at hok; contradiction

/-- S42 Taint Non-Bypass: `#secret` passed to `#clean` is rejected even with later overloads. -/
theorem overload_taint_no_bypass (tbl : OverloadTable) (fnName : String)
    (extra : List FnSig) (args : List ArgFacet) {sig : FnSig} {k : Nat}
    (hres : resolveOverload (tbl fnName) (args.map ArgFacet.ty) = some sig)
    (hk1 : k < args.length) (hk2 : k < sig.paramFacets.length)
    (hsec : args[k].taint = Taint.secret) (hcln : sig.paramFacets[k].maxTaint = Taint.clean) :
    checkOverloadCallFacets (appendOverloads tbl fnName extra) fnName args = some false := by
  rw [checkOverloadCallFacets_append_invariant tbl fnName extra args hres]
  unfold checkOverloadCallFacets; rw [hres]
  have hbad : facetSatisfies args[k] sig.paramFacets[k] = false := by
    simp [facetSatisfies, hsec, hcln, taintLeq]
  simp [allFacetsSatisfied_false_of_elem_false hk1 hk2 hbad]

/-- S42 Physical-Unit Non-Bypass. -/
theorem overload_unit_no_bypass (tbl : OverloadTable) (fnName : String)
    (extra : List FnSig) (args : List ArgFacet) {sig : FnSig} {k : Nat}
    (hres : resolveOverload (tbl fnName) (args.map ArgFacet.ty) = some sig)
    (hk1 : k < args.length) (hk2 : k < sig.paramFacets.length)
    (hne : args[k].unit ≠ sig.paramFacets[k].reqUnit) :
    checkOverloadCallFacets (appendOverloads tbl fnName extra) fnName args = some false := by
  rw [checkOverloadCallFacets_append_invariant tbl fnName extra args hres]
  unfold checkOverloadCallFacets; rw [hres]
  have hbad : facetSatisfies args[k] sig.paramFacets[k] = false := by
    simp [facetSatisfies, hne]
  simp [allFacetsSatisfied_false_of_elem_false hk1 hk2 hbad]

/-- S42 Range Non-Bypass. -/
theorem overload_range_no_bypass (tbl : OverloadTable) (fnName : String)
    (extra : List FnSig) (args : List ArgFacet) {sig : FnSig} {k : Nat}
    (hres : resolveOverload (tbl fnName) (args.map ArgFacet.ty) = some sig)
    (hk1 : k < args.length) (hk2 : k < sig.paramFacets.length)
    (hnsub : intervalSubsumed args[k].range sig.paramFacets[k].reqRange = false) :
    checkOverloadCallFacets (appendOverloads tbl fnName extra) fnName args = some false := by
  rw [checkOverloadCallFacets_append_invariant tbl fnName extra args hres]
  unfold checkOverloadCallFacets; rw [hres]
  have hbad : facetSatisfies args[k] sig.paramFacets[k] = false := by
    simp [facetSatisfies, hnsub]
  simp [allFacetsSatisfied_false_of_elem_false hk1 hk2 hbad]

/-- S42 Semantic Soundness: Accepted calls satisfy taint, unit, and range for exact overload. -/
theorem checkOverloadCallFacets_sound {tbl : OverloadTable} {fnName : String}
    {args : List ArgFacet} {sig : FnSig}
    (hres : resolveOverload (tbl fnName) (args.map ArgFacet.ty) = some sig)
    (hok : checkOverloadCallFacets tbl fnName args = some true) :
    args.length = sig.paramFacets.length ∧
    ∀ k (hk1 : k < args.length) (hk2 : k < sig.paramFacets.length),
      taintLeq args[k].taint sig.paramFacets[k].maxTaint = true ∧
      args[k].unit = sig.paramFacets[k].reqUnit ∧
      ∀ z, inInterval z args[k].range → inInterval z sig.paramFacets[k].reqRange := by
  unfold checkOverloadCallFacets at hok; rw [hres] at hok; injection hok with hall
  rcases allFacetsSatisfied_getElem hall with ⟨hlen, hget⟩
  refine ⟨hlen, fun k hk1 hk2 => ?_⟩
  have hf := hget k hk1 hk2; unfold facetSatisfies at hf
  rcases Bool.and_eq_true_iff.mp hf with ⟨h12, h3⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨h1, h2⟩
  exact ⟨h1, of_decide_eq_true h2, intervalSubsumed_sound h3⟩

/-! ============================================================================
    PART 3: COMPILE-TIME CONSTANT RANGE BOUND SOUNDNESS (S43)
    ============================================================================ -/

inductive BoundExpr where
  | intLit (n : Int)
  | constRef (name : String)
  | runtimeVar (name : String)
  | callExpr (fnName : String)
  | neg (e : BoundExpr)
  | add (a b : BoundExpr)
  | sub (a b : BoundExpr)
  | mul (a b : BoundExpr)

inductive RangeBoundSpec where
  | unbounded
  | constExpr (e : BoundExpr)

structure RangeSpec where
  lo : RangeBoundSpec
  hi : RangeBoundSpec
  hiExclusive : Bool

abbrev ConstEnv := List (String × Int)

def constLookup : ConstEnv → String → Option Int
  | [], _ => none
  | (k, v) :: rest, name => if k = name then some v else constLookup rest name

def evalConstBound (env : ConstEnv) : BoundExpr → Option Int
  | BoundExpr.intLit n => some n
  | BoundExpr.constRef name => constLookup env name
  | BoundExpr.runtimeVar _ => none
  | BoundExpr.callExpr _ => none
  | BoundExpr.neg e => (evalConstBound env e).map (fun x => -x)
  | BoundExpr.add a b =>
      match evalConstBound env a, evalConstBound env b with
      | some x, some y => some (x + y)
      | _, _ => none
  | BoundExpr.sub a b =>
      match evalConstBound env a, evalConstBound env b with
      | some x, some y => some (x - y)
      | _, _ => none
  | BoundExpr.mul a b =>
      match evalConstBound env a, evalConstBound env b with
      | some x, some y => some (x * y)
      | _, _ => none

inductive RangeCheckResult where
  | validInterval (iv : IntInterval)
  | invalidRange
  deriving DecidableEq

def evalRangeBound (env : ConstEnv) : RangeBoundSpec → Option (Option Int)
  | RangeBoundSpec.unbounded => some none
  | RangeBoundSpec.constExpr e =>
      match evalConstBound env e with
      | some v => some (some v)
      | none => none

def evalRangeSpec (env : ConstEnv) (spec : RangeSpec) : RangeCheckResult :=
  match evalRangeBound env spec.lo, evalRangeBound env spec.hi with
  | some loOpt, some hiOptRaw =>
      let hiOpt := hiOptRaw.map (fun h => if spec.hiExclusive then h - 1 else h)
      match loOpt, hiOpt with
      | some l, some h =>
          if decide (l ≤ h) then RangeCheckResult.validInterval { lo := some l, hi := some h }
          else RangeCheckResult.invalidRange
      | _, _ => RangeCheckResult.validInterval { lo := loOpt, hi := hiOpt }
  | _, _ => RangeCheckResult.invalidRange

def hasNonConst : BoundExpr → Prop
  | BoundExpr.intLit _ => False
  | BoundExpr.constRef _ => False
  | BoundExpr.runtimeVar _ => True
  | BoundExpr.callExpr _ => True
  | BoundExpr.neg e => hasNonConst e
  | BoundExpr.add a b => hasNonConst a ∨ hasNonConst b
  | BoundExpr.sub a b => hasNonConst a ∨ hasNonConst b
  | BoundExpr.mul a b => hasNonConst a ∨ hasNonConst b

def hasUndefConst (env : ConstEnv) : BoundExpr → Prop
  | BoundExpr.intLit _ => False
  | BoundExpr.constRef name => constLookup env name = none
  | BoundExpr.runtimeVar _ => False
  | BoundExpr.callExpr _ => False
  | BoundExpr.neg e => hasUndefConst env e
  | BoundExpr.add a b => hasUndefConst env a ∨ hasUndefConst env b
  | BoundExpr.sub a b => hasUndefConst env a ∨ hasUndefConst env b
  | BoundExpr.mul a b => hasUndefConst env a ∨ hasUndefConst env b

theorem evalConstBound_nonConst_none {env : ConstEnv} {e : BoundExpr}
    (h : hasNonConst e) : evalConstBound env e = none := by
  induction e with
  | intLit _ => exact False.elim h
  | constRef _ => exact False.elim h
  | runtimeVar _ => rfl
  | callExpr _ => rfl
  | neg _ ih => simp [evalConstBound, ih h]
  | add _ _ iha ihb =>
      rcases h with ha | hb
      · simp [evalConstBound, iha ha]
      · simp [evalConstBound, ihb hb]
  | sub _ _ iha ihb =>
      rcases h with ha | hb
      · simp [evalConstBound, iha ha]
      · simp [evalConstBound, ihb hb]
  | mul _ _ iha ihb =>
      rcases h with ha | hb
      · simp [evalConstBound, iha ha]
      · simp [evalConstBound, ihb hb]

theorem evalConstBound_undefConst_none {env : ConstEnv} {e : BoundExpr}
    (h : hasUndefConst env e) : evalConstBound env e = none := by
  induction e with
  | intLit _ => exact False.elim h
  | constRef _ => exact h
  | runtimeVar _ => exact False.elim h
  | callExpr _ => exact False.elim h
  | neg _ ih => simp [evalConstBound, ih h]
  | add _ _ iha ihb =>
      rcases h with ha | hb
      · simp [evalConstBound, iha ha]
      · simp [evalConstBound, ihb hb]
  | sub _ _ iha ihb =>
      rcases h with ha | hb
      · simp [evalConstBound, iha ha]
      · simp [evalConstBound, ihb hb]
  | mul _ _ iha ihb =>
      rcases h with ha | hb
      · simp [evalConstBound, iha ha]
      · simp [evalConstBound, ihb hb]

/-- S43 Fail-Closed: Non-constant bound expression fails closed with `#invalidRange`. -/
theorem evalRangeSpec_nonConst_fails_closed (env : ConstEnv) (spec : RangeSpec)
    (h : (∃ e, spec.lo = RangeBoundSpec.constExpr e ∧ hasNonConst e) ∨
         (∃ e, spec.hi = RangeBoundSpec.constExpr e ∧ hasNonConst e)) :
    evalRangeSpec env spec = RangeCheckResult.invalidRange := by
  unfold evalRangeSpec
  rcases h with ⟨e, hlo, hnc⟩ | ⟨e, hhi, hnc⟩
  · simp [hlo, evalRangeBound, evalConstBound_nonConst_none hnc]
  · cases evalRangeBound env spec.lo <;>
      simp [hhi, evalRangeBound, evalConstBound_nonConst_none hnc]

/-- S43 Fail-Closed: Undefined constant reference fails closed with `#invalidRange`. -/
theorem evalRangeSpec_undefConst_fails_closed (env : ConstEnv) (spec : RangeSpec)
    (h : (∃ e, spec.lo = RangeBoundSpec.constExpr e ∧ hasUndefConst env e) ∨
         (∃ e, spec.hi = RangeBoundSpec.constExpr e ∧ hasUndefConst env e)) :
    evalRangeSpec env spec = RangeCheckResult.invalidRange := by
  unfold evalRangeSpec
  rcases h with ⟨e, hlo, hu⟩ | ⟨e, hhi, hu⟩
  · simp [hlo, evalRangeBound, evalConstBound_undefConst_none hu]
  · cases evalRangeBound env spec.lo <;>
      simp [hhi, evalRangeBound, evalConstBound_undefConst_none hu]

/-- S43 Sound Interval Constraints: Valid constant expressions yield exact sound intervals. -/
theorem evalRangeSpec_sound_interval {env : ConstEnv} {spec : RangeSpec} {iv : IntInterval}
    (hok : evalRangeSpec env spec = RangeCheckResult.validInterval iv) :
    (∀ e l, spec.lo = RangeBoundSpec.constExpr e → evalConstBound env e = some l →
      iv.lo = some l ∧ ∀ z, inInterval z iv → l ≤ z) ∧
    (∀ e h, spec.hi = RangeBoundSpec.constExpr e → evalConstBound env e = some h →
      if spec.hiExclusive then
        iv.hi = some (h - 1) ∧ ∀ z, inInterval z iv → z < h
      else
        iv.hi = some h ∧ ∀ z, inInterval z iv → z ≤ h) := by
  rcases spec with ⟨loSpec, hiSpec, hiExcl⟩
  unfold evalRangeSpec at hok
  dsimp at hok ⊢
  cases hloB : evalRangeBound env loSpec with
  | none => simp [hloB] at hok
  | some loOpt =>
      cases hhiB : evalRangeBound env hiSpec with
      | none => simp [hloB, hhiB] at hok
      | some hiOptRaw =>
          simp only [hloB, hhiB] at hok
          have hiv_eq : iv = { lo := loOpt, hi := hiOptRaw.map (fun h => if hiExcl then h - 1 else h) } := by
            cases loOpt with
            | none => injection hok with h; exact h.symm
            | some l =>
                cases hiOptRaw with
                | none => injection hok with h; exact h.symm
                | some h =>
                    cases hiExcl <;> simp only [Option.map_some, Bool.false_eq_true, ↓reduceIte] at hok ⊢
                    · split at hok
                      · injection hok with heq; exact heq.symm
                      · contradiction
                    · split at hok
                      · injection hok with heq; exact heq.symm
                      · contradiction
          subst hiv_eq
          constructor
          · intro e l hspec hev
            rw [hspec] at hloB; simp [evalRangeBound, hev] at hloB; subst hloB
            exact ⟨rfl, fun z hz => hz.1⟩
          · intro e h hspec hev
            rw [hspec] at hhiB; simp [evalRangeBound, hev] at hhiB; subst hhiB
            cases hiExcl with
            | true =>
                exact ⟨rfl, fun z hz => by have h2 := hz.2; dsimp at h2; omega⟩
            | false =>
                exact ⟨rfl, fun z hz => by have h2 := hz.2; dsimp at h2; exact h2⟩

/-- Concrete verified S43 examples: `LIM`, `2 * 5`, `0..<LIM`, undefined const, runtime expr. -/
theorem example_range_const_LIM :
    evalRangeSpec [("LIM", 100)]
      { lo := RangeBoundSpec.constExpr (BoundExpr.intLit 0),
        hi := RangeBoundSpec.constExpr (BoundExpr.constRef "LIM"),
        hiExclusive := false } =
    RangeCheckResult.validInterval { lo := some 0, hi := some 100 } := rfl

theorem example_range_mul_2_5 :
    evalRangeSpec []
      { lo := RangeBoundSpec.constExpr (BoundExpr.intLit 0),
        hi := RangeBoundSpec.constExpr (BoundExpr.mul (BoundExpr.intLit 2) (BoundExpr.intLit 5)),
        hiExclusive := false } =
    RangeCheckResult.validInterval { lo := some 0, hi := some 10 } := rfl

theorem example_range_excl_0_lt_LIM :
    evalRangeSpec [("LIM", 10)]
      { lo := RangeBoundSpec.constExpr (BoundExpr.intLit 0),
        hi := RangeBoundSpec.constExpr (BoundExpr.constRef "LIM"),
        hiExclusive := true } =
    RangeCheckResult.validInterval { lo := some 0, hi := some 9 } := rfl

theorem example_range_excl_boundary :
    inInterval 9 { lo := some 0, hi := some 9 } ∧
    ¬ inInterval 10 { lo := some 0, hi := some 9 } :=
  ⟨⟨by omega, by omega⟩, fun h => by rcases h with ⟨_, hhi⟩; omega⟩

theorem example_range_undef_fails_closed :
    evalRangeSpec [("LIM", 10)]
      { lo := RangeBoundSpec.constExpr (BoundExpr.intLit 0),
        hi := RangeBoundSpec.constExpr (BoundExpr.constRef "UNDEF"),
        hiExclusive := true } = RangeCheckResult.invalidRange := rfl

theorem example_range_runtime_fails_closed :
    evalRangeSpec [("LIM", 10)]
      { lo := RangeBoundSpec.constExpr (BoundExpr.intLit 0),
        hi := RangeBoundSpec.constExpr (BoundExpr.add (BoundExpr.runtimeVar "n") (BoundExpr.intLit 1)),
        hiExclusive := true } = RangeCheckResult.invalidRange := rfl

/-! ============================================================================
    PART 4: MASTER SOUNDNESS THEOREM & CONSTRUCTIVE NEGATIVE CONTROLS
    ============================================================================ -/

theorem stage1_s41_s42_s43_master_sound
    {boundEnv modEnv : ValEnv} {tyEnv : TyEnv} {defE : DefExpr} {defTy : ZedTy}
    (hwt : envWellTyped (boundEnv ++ modEnv) tyEnv)
    (hdefTy : DefExprHasTy tyEnv defE defTy) (hnonInt : isNonIntTy defTy)
    {paramNames : List String} {hasDef : List Bool} {labels : List ArgLabel}
    {argToSlot : List Nat} {effArgs : List EffectArg}
    (hcall : resolveCallArgs paramNames hasDef labels = Except.ok argToSlot)
    {tbl : OverloadTable} {fnName : String} {extra : List FnSig}
    {callFacets : List ArgFacet} {sig : FnSig}
    (hres : resolveOverload (tbl fnName) (callFacets.map ArgFacet.ty) = some sig)
    (hfac : checkOverloadCallFacets tbl fnName callFacets = some true)
    {cenv : ConstEnv} {spec : RangeSpec} {iv : IntInterval}
    (hrng : evalRangeSpec cenv spec = RangeCheckResult.validInterval iv) :
    (∃ v, evalDefExpr (boundEnv ++ modEnv) defE = some v ∧ valTy v = defTy ∧ v ≠ Val.vInt 0) ∧
    ((∀ i j, i < argToSlot.length → j < argToSlot.length →
        argToSlot[i]? = argToSlot[j]? → i = j) ∧
      (evalThenPermute paramNames.length argToSlot effArgs).2 = effArgs.map EffectArg.effectId) ∧
    (checkOverloadCallFacets (appendOverloads tbl fnName extra) fnName callFacets = some true ∧
      ∀ k (hk1 : k < callFacets.length) (hk2 : k < sig.paramFacets.length),
        taintLeq callFacets[k].taint sig.paramFacets[k].maxTaint = true ∧
        callFacets[k].unit = sig.paramFacets[k].reqUnit ∧
        ∀ z, inInterval z callFacets[k].range → inInterval z sig.paramFacets[k].reqRange) ∧
    (∀ e l, spec.lo = RangeBoundSpec.constExpr e → evalConstBound cenv e = some l →
      iv.lo = some l ∧ ∀ z, inInterval z iv → l ≤ z) :=
  ⟨lowerDefault_no_untyped_zero hwt hdefTy hnonInt,
   ⟨(resolveCallArgs_injective hcall).2.2,
    evalThenPermute_preserves_written_order paramNames.length argToSlot effArgs⟩,
   ⟨by rw [checkOverloadCallFacets_append_invariant tbl fnName extra callFacets hres]; exact hfac,
    (checkOverloadCallFacets_sound hres hfac).2⟩,
   (evalRangeSpec_sound_interval hrng).1⟩

theorem neg_control_s41_buggy_zero_breaks_utf8String :
    valTy (Val.vInt 0) ≠ ZedTy.utf8String := by decide

theorem neg_control_s27_param_order_corrupts_trace :
    let a0 : EffectArg := { val := Val.vInt 1, effectId := 10 }
    let a1 : EffectArg := { val := Val.vInt 2, effectId := 20 }
    (evalThenPermute 2 [1, 0] [a0, a1]).2 ≠ [a1.effectId, a0.effectId] := by decide

def buggyCheckLastOverload (tbl : OverloadTable) (fnName : String) (args : List ArgFacet) :
    Option Bool :=
  match (tbl fnName).reverse with
  | [] => none
  | lastSig :: _ => some (allFacetsSatisfied args lastSig.paramFacets)

theorem neg_control_s42_buggy_last_overload_bypasses_taint :
    let unb : IntInterval := IntInterval.mk none none
    let cleanSig : FnSig :=
      FnSig.mk 1 [ParamFacet.mk ZedTy.intTy Taint.clean PhysUnit.unitless unb]
    let secretSig : FnSig :=
      FnSig.mk 2 [ParamFacet.mk ZedTy.intTy Taint.secret PhysUnit.unitless unb]
    let baseTbl : OverloadTable := fun name => if name = "send" then [cleanSig] else []
    let extTbl := appendOverloads baseTbl "send" [secretSig]
    let secretArg : List ArgFacet :=
      [{ ty := ZedTy.intTy, taint := Taint.secret,
         unit := PhysUnit.unitless, range := { lo := some 0, hi := some 1 } }]
    checkOverloadCallFacets extTbl "send" secretArg = some false ∧
    buggyCheckLastOverload extTbl "send" secretArg = some true := ⟨rfl, rfl⟩

def buggyEvalRangeBoundPermissive (env : ConstEnv) : RangeBoundSpec → Option Int
  | RangeBoundSpec.unbounded => none
  | RangeBoundSpec.constExpr e => evalConstBound env e

theorem neg_control_s43_buggy_undef_admits_out_of_bounds :
    let spec : RangeSpec :=
      { lo := RangeBoundSpec.constExpr (BoundExpr.intLit 0),
        hi := RangeBoundSpec.constExpr (BoundExpr.constRef "UNDEF"),
        hiExclusive := false }
    let buggyIv : IntInterval :=
      { lo := buggyEvalRangeBoundPermissive [] spec.lo,
        hi := buggyEvalRangeBoundPermissive [] spec.hi }
    evalRangeSpec [] spec = RangeCheckResult.invalidRange ∧
    inInterval 999999 buggyIv := by
  exact ⟨rfl, ⟨by simp [buggyEvalRangeBoundPermissive, evalConstBound], trivial⟩⟩

end ZedVerify.Stage1S41S42S43DefaultsOverloadRangeSound
