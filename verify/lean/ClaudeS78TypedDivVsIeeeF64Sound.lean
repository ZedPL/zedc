/-
  Wave 70 — Claude S78 Typed Division-by-Zero vs. IEEE-754 `f64` Soundness
  (`verify/lean/ClaudeS78TypedDivVsIeeeF64Sound.lean`).

  Formalizes Zed's typed division check (`s5_div_check*`, `CLAUDE_AUDIT S78`) separating:
    1. Integer `div` (Euclidean division, traps `#divByZero` iff `b = 0`) and `mod`
       (Euclidean modulo, traps `#divByZero` iff `b ≤ 0`), which require a static
       non-zero (`div`) or strictly-positive (`mod`) proof or an active `#divByZero` handler.
    2. Standard IEEE-754 `f64` `/` (total across all `f64` bit classes including `±0.0`,
       yielding `±Inf` or `qNaN` without `#divByZero`), vs. `@checked f64` `/` (which traps
       `#divByZero` on `±0.0` and therefore requires proof or handler).
    3. Compositional expression semantics with flow-sensitive `if x != 0` / `if x > 0`
       narrowing, `else #divByZero` handler absorption, and lambda handler isolation
       (lambdas never inherit `#divByZero` handling from an enclosing function/handler).
    4. Negative-control counterexamples proving every soundness precondition is necessary.

  Zero external imports (`Init` only).
  Zero-trust standalone Lean 4.36 proof (no unproven assumptions or kernel escape hatches).
-/

namespace ZedVerify.ClaudeS78TypedDivVsIeeeF64Sound

/-! ## 1. IEEE-754 `f64` Value Model & Total Division Semantics -/

/-- Floating-point checking mode: standard total IEEE-754 vs. `@checked` trapping mode. -/
inductive F64Mode where
  | ieee
  | checked
  deriving DecidableEq, Repr

/-- Algebraic IEEE-754 `f64` value classes.
    `finite neg mag` models a finite non-zero float with sign `neg` and magnitude `mag + 1`. -/
inductive F64Val where
  | posZero
  | negZero
  | posInf
  | negInf
  | qNaN
  | finite (neg : Bool) (mag : Nat)
  deriving DecidableEq, Repr

def F64Val.isZero : F64Val → Bool
  | .posZero | .negZero => true
  | _ => false

def F64Val.signBit : F64Val → Bool
  | .negZero | .negInf => true
  | .finite neg _ => neg
  | _ => false

/-- Total IEEE-754 `f64` division: defined for every `(a, b)`, never traps `#divByZero`. -/
def F64Val.ieeeDiv (a b : F64Val) : F64Val :=
  let s := xor a.signBit b.signBit
  match a, b with
  | .qNaN, _ | _, .qNaN => .qNaN
  | .posZero, .posZero | .posZero, .negZero | .negZero, .posZero | .negZero, .negZero => .qNaN
  | .posInf, .posInf | .posInf, .negInf | .negInf, .posInf | .negInf, .negInf => .qNaN
  | .posInf, _ | .negInf, _ => if s then .negInf else .posInf
  | .finite _ _, .posZero | .finite _ _, .negZero => if s then .negInf else .posInf
  | .posZero, _ | .negZero, _ => if s then .negZero else .posZero
  | .finite _ _, .posInf | .finite _ _, .negInf => if s then .negZero else .posZero
  | .finite _ m1, .finite _ m2 => .finite s (m1 / (m2 + 1))

/-! ## 2. Runtime Values, Division Operators, and Operational Semantics -/

inductive Val where
  | vInt (n : Int)
  | vF64 (m : F64Mode) (v : F64Val)
  deriving DecidableEq, Repr

def Val.isZero : Val → Bool
  | .vInt n => n == 0
  | .vF64 _ fv => fv.isZero

def Val.isPosInt : Val → Bool
  | .vInt n => decide (0 < n)
  | .vF64 _ _ => false

inductive DivOp where
  | intDiv
  | intMod
  | slash
  deriving DecidableEq, Repr

inductive EvalOutcome where
  | ok (v : Val)
  | divByZero
  | typeError
  deriving DecidableEq, Repr

/-- Runtime semantics of Zed's division operators:
    - `intDiv`: Euclidean integer division; traps `.divByZero` iff `rhs = 0`.
    - `intMod`: Euclidean integer modulo; traps `.divByZero` iff `rhs ≤ 0`.
    - `slash` on `f64`: total when both operands are standard `.ieee`; traps `.divByZero`
      on `±0.0` when either operand is `@checked`.
    - `slash` on `int`: traps `.divByZero` iff `rhs = 0`. -/
def evalDiv (op : DivOp) (lhs rhs : Val) : EvalOutcome :=
  match op, lhs, rhs with
  | .intDiv, .vInt a, .vInt b =>
      if b == 0 then .divByZero else .ok (.vInt (Int.ediv a b))
  | .intMod, .vInt a, .vInt b =>
      if decide (b ≤ 0) then .divByZero else .ok (.vInt (Int.emod a b))
  | .slash, .vF64 m1 a, .vF64 m2 b =>
      if m1 == .checked || m2 == .checked then
        if b.isZero then .divByZero else .ok (.vF64 .checked (F64Val.ieeeDiv a b))
      else
        .ok (.vF64 .ieee (F64Val.ieeeDiv a b))
  | .slash, .vInt a, .vInt b =>
      if b == 0 then .divByZero else .ok (.vInt (Int.ediv a b))
  | _, _, _ => .typeError

/-- Standard IEEE-754 `f64` `/` is unconditionally total: it always yields `.ok`. -/
theorem ieee_f64_slash_total (a b : F64Val) :
    evalDiv .slash (.vF64 .ieee a) (.vF64 .ieee b) = .ok (.vF64 .ieee (F64Val.ieeeDiv a b)) :=
  rfl

/-- Standard IEEE-754 `f64` `/` never produces `.divByZero` for any inputs (including `±0.0`). -/
theorem ieee_f64_slash_never_divByZero (a b : F64Val) :
    evalDiv .slash (.vF64 .ieee a) (.vF64 .ieee b) ≠ .divByZero := by
  simp [evalDiv]

/-- Finite positive `f64` divided by `+0.0` yields `+Inf` (not `#divByZero`). -/
theorem ieee_f64_finite_pos_div_posZero (m : Nat) :
    evalDiv .slash (.vF64 .ieee (.finite false m)) (.vF64 .ieee .posZero) =
      .ok (.vF64 .ieee .posInf) := by
  rfl

/-- Finite positive `f64` divided by `-0.0` yields `-Inf` (signed zero preserved). -/
theorem ieee_f64_finite_pos_div_negZero (m : Nat) :
    evalDiv .slash (.vF64 .ieee (.finite false m)) (.vF64 .ieee .negZero) =
      .ok (.vF64 .ieee .negInf) := by
  rfl

/-- `±0.0 / ±0.0` yields `qNaN` under IEEE-754 `f64` (never `#divByZero`). -/
theorem ieee_f64_zero_div_zero_nan :
    evalDiv .slash (.vF64 .ieee .posZero) (.vF64 .ieee .posZero) = .ok (.vF64 .ieee .qNaN) ∧
    evalDiv .slash (.vF64 .ieee .posZero) (.vF64 .ieee .negZero) = .ok (.vF64 .ieee .qNaN) ∧
    evalDiv .slash (.vF64 .ieee .negZero) (.vF64 .ieee .posZero) = .ok (.vF64 .ieee .qNaN) ∧
    evalDiv .slash (.vF64 .ieee .negZero) (.vF64 .ieee .negZero) = .ok (.vF64 .ieee .qNaN) := by
  decide

/-! ## 3. Static Numeric Type System, Interval Bounds, and Guard Narrowing -/

def boundContains (lo hi : Option Int) (n : Int) : Bool :=
  (match lo with | none => true | some l => decide (l ≤ n)) &&
  (match hi with | none => true | some h => decide (n ≤ h))

def boundExcludesZero (lo hi : Option Int) : Bool :=
  (match lo with | none => false | some l => decide (0 < l)) ||
  (match hi with | none => false | some h => decide (h < 0))

def boundStrictlyPos (lo : Option Int) : Bool :=
  match lo with
  | none => false
  | some l => decide (0 < l)

inductive DivTy where
  | tInt (lo hi : Option Int) (nz : Bool := false)
  | tF64 (m : F64Mode) (nz : Bool := false)
  | tUnion (a b : DivTy)
  | tAny
  deriving DecidableEq, Repr

/-- Semantic typing relation between runtime values and static `DivTy`. -/
def valMatchesTy : Val → DivTy → Bool
  | _, .tAny => true
  | .vInt n, .tInt lo hi nz => boundContains lo hi n && (!nz || n != 0)
  | .vF64 m fv, .tF64 tm nz => (m == tm) && (!nz || !fv.isZero)
  | v, .tUnion a b => valMatchesTy v a || valMatchesTy v b
  | _, _ => false

/-- True iff every possible runtime value of type `t` is an unchecked IEEE-754 `f64`. -/
def isUncheckedIeeeF64 : DivTy → Bool
  | .tF64 .ieee _ => true
  | .tUnion a b => isUncheckedIeeeF64 a && isUncheckedIeeeF64 b
  | _ => false

/-- True iff type `t` statically guarantees the value is non-zero (`≠ 0` / `≠ ±0.0`). -/
def provenNonZero : DivTy → Bool
  | .tInt lo hi nz => nz || boundExcludesZero lo hi
  | .tF64 _ nz => nz
  | .tUnion a b => provenNonZero a && provenNonZero b
  | .tAny => false

/-- True iff type `t` statically guarantees the value is a strictly positive integer (`> 0`). -/
def provenPosInt : DivTy → Bool
  | .tInt lo _ _ => boundStrictlyPos lo
  | .tUnion a b => provenPosInt a && provenPosInt b
  | _ => false

/-- Flow-sensitive narrowing under an `if x != 0` guard. -/
def narrowNonZero : DivTy → DivTy
  | .tInt lo hi _ => .tInt lo hi true
  | .tF64 m _ => .tF64 m true
  | .tUnion a b => .tUnion (narrowNonZero a) (narrowNonZero b)
  | .tAny => .tAny

/-- Flow-sensitive narrowing under an `if x > 0` guard. -/
def narrowPosInt : DivTy → DivTy
  | .tInt lo hi _ =>
      let lo' := match lo with
        | none => some 1
        | some l => some (if l < 1 then 1 else l)
      .tInt lo' hi true
  | .tUnion a b => .tUnion (narrowPosInt a) (narrowPosInt b)
  | t => t

/-! ## 4. Semantic Soundness of Static Predicates & Narrowing -/

theorem boundExcludesZero_implies_ne_zero (lo hi : Option Int) (n : Int)
    (hc : boundContains lo hi n = true) (he : boundExcludesZero lo hi = true) :
    n ≠ 0 := by
  cases lo <;> cases hi <;> simp [boundContains, boundExcludesZero] at hc he
  · omega
  · omega
  · cases he <;> omega

theorem boundStrictlyPos_implies_pos (lo hi : Option Int) (n : Int)
    (hc : boundContains lo hi n = true) (hp : boundStrictlyPos lo = true) :
    0 < n := by
  cases lo <;> cases hi <;> simp [boundContains, boundStrictlyPos] at hc hp <;> omega

theorem isUncheckedIeeeF64_sound (v : Val) (t : DivTy)
    (ht : valMatchesTy v t = true) (hi : isUncheckedIeeeF64 t = true) :
    ∃ fv : F64Val, v = .vF64 .ieee fv := by
  induction t with
  | tInt _ _ _ => simp [isUncheckedIeeeF64] at hi
  | tF64 m nz =>
      cases m with
      | checked => simp [isUncheckedIeeeF64] at hi
      | ieee =>
          cases v with
          | vInt _ => simp [valMatchesTy] at ht
          | vF64 vm fv =>
              simp [valMatchesTy] at ht
              exact ⟨fv, by rw [ht.1]⟩
  | tUnion a b iha ihb =>
      simp [isUncheckedIeeeF64] at hi
      simp [valMatchesTy] at ht
      cases ht with
      | inl h => exact iha h hi.1
      | inr h => exact ihb h hi.2
  | tAny => simp [isUncheckedIeeeF64] at hi

theorem provenNonZero_sound (v : Val) (t : DivTy)
    (ht : valMatchesTy v t = true) (hnz : provenNonZero t = true) :
    v.isZero = false := by
  induction t with
  | tInt lo hi nz =>
      cases v with
      | vF64 _ _ => simp [valMatchesTy] at ht
      | vInt n =>
          simp [valMatchesTy] at ht
          simp [provenNonZero] at hnz
          simp [Val.isZero]
          cases hnz with
          | inl h =>
              subst h
              simpa using ht.2
          | inr h =>
              exact boundExcludesZero_implies_ne_zero lo hi n ht.1 h
  | tF64 m nz =>
      cases v with
      | vInt _ => simp [valMatchesTy] at ht
      | vF64 vm fv =>
          simp [provenNonZero] at hnz
          subst hnz
          simp [valMatchesTy] at ht
          simp [Val.isZero, ht.2]
  | tUnion a b iha ihb =>
      simp [provenNonZero] at hnz
      simp [valMatchesTy] at ht
      cases ht with
      | inl h => exact iha h hnz.1
      | inr h => exact ihb h hnz.2
  | tAny => simp [provenNonZero] at hnz

theorem provenPosInt_sound (v : Val) (t : DivTy)
    (ht : valMatchesTy v t = true) (hp : provenPosInt t = true) :
    ∃ n : Int, v = .vInt n ∧ 0 < n := by
  induction t with
  | tInt lo hi nz =>
      cases v with
      | vF64 _ _ => simp [valMatchesTy] at ht
      | vInt n =>
          simp [valMatchesTy] at ht
          simp [provenPosInt] at hp
          exact ⟨n, rfl, boundStrictlyPos_implies_pos lo hi n ht.1 hp⟩
  | tF64 _ _ => simp [provenPosInt] at hp
  | tUnion a b iha ihb =>
      simp [provenPosInt] at hp
      simp [valMatchesTy] at ht
      cases ht with
      | inl h => exact iha h hp.1
      | inr h => exact ihb h hp.2
  | tAny => simp [provenPosInt] at hp

theorem narrowNonZero_preserves (v : Val) (t : DivTy)
    (ht : valMatchesTy v t = true) (hnz : v.isZero = false) :
    valMatchesTy v (narrowNonZero t) = true := by
  induction t with
  | tInt lo hi nz =>
      cases v with
      | vF64 _ _ => simp [valMatchesTy] at ht
      | vInt n =>
          simp [valMatchesTy, narrowNonZero] at ht ⊢
          simp [Val.isZero] at hnz
          exact ⟨ht.1, hnz⟩
  | tF64 m nz =>
      cases v with
      | vInt _ => simp [valMatchesTy] at ht
      | vF64 vm fv =>
          simp [valMatchesTy, narrowNonZero] at ht ⊢
          simp [Val.isZero] at hnz
          exact ⟨ht.1, hnz⟩
  | tUnion a b iha ihb =>
      simp [valMatchesTy, narrowNonZero] at ht ⊢
      cases ht with
      | inl h => exact Or.inl (iha h)
      | inr h => exact Or.inr (ihb h)
  | tAny => simp [valMatchesTy, narrowNonZero]

theorem narrowPosInt_preserves (v : Val) (t : DivTy)
    (ht : valMatchesTy v t = true) (hpos : v.isPosInt = true) :
    valMatchesTy v (narrowPosInt t) = true := by
  induction t with
  | tInt lo hi nz =>
      cases v with
      | vF64 _ _ => simp [Val.isPosInt] at hpos
      | vInt n =>
          simp [Val.isPosInt] at hpos
          simp [valMatchesTy, narrowPosInt] at ht ⊢
          cases lo <;> cases hi <;> simp [boundContains] at ht ⊢ <;> omega
  | tF64 m nz =>
      simpa [narrowPosInt] using ht
  | tUnion a b iha ihb =>
      simp [valMatchesTy, narrowPosInt] at ht ⊢
      cases ht with
      | inl h => exact Or.inl (iha h)
      | inr h => exact Or.inr (ihb h)
  | tAny => simp [valMatchesTy, narrowPosInt]

/-! ## 5. Single-Operation S78 Typed Division Checker & Soundness -/

structure HandlerCtx where
  handlesDivByZero : Bool
  deriving DecidableEq, Repr

/-- Lambda boundary: lambdas NEVER inherit `#divByZero` handling from enclosing scopes. -/
def HandlerCtx.enterLambda (_ctx : HandlerCtx) : HandlerCtx :=
  { handlesDivByZero := false }

/-- S78 static `#divByZero` check for a single division operation. -/
def checkDivOp (ctx : HandlerCtx) (op : DivOp) (lt rt : DivTy) : Bool :=
  if ctx.handlesDivByZero then true
  else
    match op with
    | .slash => (isUncheckedIeeeF64 lt && isUncheckedIeeeF64 rt) || provenNonZero rt
    | .intDiv => provenNonZero rt
    | .intMod => provenPosInt rt

/-- **Core S78 Soundness Theorem (Single Operation)**:
    Whenever `checkDivOp` accepts an unhandled division (`ctx.handlesDivByZero = false`),
    evaluating `evalDiv op lv rv` on well-typed operands NEVER traps with `.divByZero`. -/
theorem checkDivOp_sound (op : DivOp) (lt rt : DivTy) (lv rv : Val)
    (hl : valMatchesTy lv lt = true)
    (hr : valMatchesTy rv rt = true)
    (hchk : checkDivOp { handlesDivByZero := false } op lt rt = true) :
    evalDiv op lv rv ≠ .divByZero := by
  cases op with
  | intDiv =>
      simp [checkDivOp] at hchk
      have hnz := provenNonZero_sound rv rt hr hchk
      cases lv <;> cases rv <;> simp [evalDiv, Val.isZero] at hnz ⊢
      intro h0
      exact hnz h0
  | intMod =>
      simp [checkDivOp] at hchk
      obtain ⟨n, rfl, hpos⟩ := provenPosInt_sound rv rt hr hchk
      cases lv with
      | vF64 _ _ => simp [evalDiv]
      | vInt a =>
          simp [evalDiv]
          omega
  | slash =>
      simp [checkDivOp] at hchk
      cases hchk with
      | inl hieee =>
          obtain ⟨fa, rfl⟩ := isUncheckedIeeeF64_sound lv lt hl hieee.1
          obtain ⟨fb, rfl⟩ := isUncheckedIeeeF64_sound rv rt hr hieee.2
          exact ieee_f64_slash_never_divByZero fa fb
      | inr hnz_ty =>
          have hnz := provenNonZero_sound rv rt hr hnz_ty
          cases lv <;> cases rv <;> simp [evalDiv, Val.isZero] at hnz ⊢
          · intro h0; exact hnz h0
          · rename_i m1 a m2 b
            cases m1 <;> cases m2 <;> simp [hnz]

/-! ## 6. Compositional Expression Language: Narrowing, Handlers & Lambdas -/

/-- Expression AST modeling Zed's division sites, guard narrowing, `#divByZero` handlers,
    and lambda handler isolation. -/
inductive Expr where
  | litInt (n : Int)
  | litF64 (m : F64Mode) (v : F64Val)
  | var (x : Nat)
  | div (op : DivOp) (lhs rhs : Expr)
  | ifNz (x : Nat) (thenBr elseBr : Expr)
  | ifPos (x : Nat) (thenBr elseBr : Expr)
  | handleDbz (body fallback : Expr)
  | lambdaBody (body : Expr)
  deriving DecidableEq, Repr

abbrev TyEnv := Nat → DivTy
abbrev ValEnv := Nat → Val

def TyEnv.set (env : TyEnv) (x : Nat) (t : DivTy) : TyEnv :=
  fun y => if y == x then t else env y

def envMatches (venv : ValEnv) (tenv : TyEnv) : Prop :=
  ∀ x : Nat, valMatchesTy (venv x) (tenv x) = true

/-- Static type synthesis for expressions (conservative `.tAny` at joins/handlers). -/
def synthTy (env : TyEnv) : Expr → DivTy
  | .litInt n => .tInt (some n) (some n) (n != 0)
  | .litF64 m v => .tF64 m (!v.isZero)
  | .var x => env x
  | .div .slash e1 e2 =>
      if isUncheckedIeeeF64 (synthTy env e1) && isUncheckedIeeeF64 (synthTy env e2) then
        .tF64 .ieee false
      else
        .tAny
  | .div .intDiv _ _ => .tInt none none false
  | .div .intMod _ _ => .tInt none none false
  | .ifNz x t e => .tUnion (synthTy (env.set x (narrowNonZero (env x))) t) (synthTy env e)
  | .ifPos x t e => .tUnion (synthTy (env.set x (narrowPosInt (env x))) t) (synthTy env e)
  | .handleDbz b f => .tUnion (synthTy env b) (synthTy env f)
  | .lambdaBody b => synthTy env b

/-- Compositional S78 static verifier over expressions. -/
def checkExpr (env : TyEnv) (ctx : HandlerCtx) : Expr → Bool
  | .litInt _ => true
  | .litF64 _ _ => true
  | .var _ => true
  | .div op e1 e2 =>
      checkExpr env ctx e1 &&
      checkExpr env ctx e2 &&
      checkDivOp ctx op (synthTy env e1) (synthTy env e2)
  | .ifNz x t e =>
      checkExpr (env.set x (narrowNonZero (env x))) ctx t &&
      checkExpr env ctx e
  | .ifPos x t e =>
      checkExpr (env.set x (narrowPosInt (env x))) ctx t &&
      checkExpr env ctx e
  | .handleDbz body fallback =>
      checkExpr env { handlesDivByZero := true } body &&
      checkExpr env ctx fallback
  | .lambdaBody body =>
      checkExpr env ctx.enterLambda body

/-- Big-step runtime evaluator for `Expr`. -/
def evalExpr (venv : ValEnv) : Expr → EvalOutcome
  | .litInt n => .ok (.vInt n)
  | .litF64 m v => .ok (.vF64 m v)
  | .var x => .ok (venv x)
  | .div op e1 e2 =>
      match evalExpr venv e1 with
      | .ok v1 =>
          match evalExpr venv e2 with
          | .ok v2 => evalDiv op v1 v2
          | err => err
      | err => err
  | .ifNz x t e =>
      if !(venv x).isZero then evalExpr venv t else evalExpr venv e
  | .ifPos x t e =>
      if (venv x).isPosInt then evalExpr venv t else evalExpr venv e
  | .handleDbz body fallback =>
      match evalExpr venv body with
      | .divByZero => evalExpr venv fallback
      | other => other
  | .lambdaBody body =>
      evalExpr venv body

theorem valMatchesTy_union_left (v : Val) (a b : DivTy) (h : valMatchesTy v a = true) :
    valMatchesTy v (.tUnion a b) = true := by
  simp [valMatchesTy, h]

theorem valMatchesTy_union_right (v : Val) (a b : DivTy) (h : valMatchesTy v b = true) :
    valMatchesTy v (.tUnion a b) = true := by
  simp [valMatchesTy, h]

theorem envMatches_set (venv : ValEnv) (tenv : TyEnv) (x : Nat) (t : DivTy)
    (hm : envMatches venv tenv) (hx : valMatchesTy (venv x) t = true) :
    envMatches venv (tenv.set x t) := by
  intro y
  unfold TyEnv.set
  by_cases hy : y = x
  · subst hy; simpa using hx
  · have hne : (y == x) = false := beq_false_of_ne hy
    simpa [hne] using hm y

/-- Type preservation: whenever `evalExpr` yields `.ok v`, `v` matches `synthTy env e`. -/
theorem evalExpr_preserves_ty (e : Expr) :
    ∀ (venv : ValEnv) (tenv : TyEnv) (v : Val),
      envMatches venv tenv →
      evalExpr venv e = .ok v →
      valMatchesTy v (synthTy tenv e) = true := by
  induction e with
  | litInt n =>
      intro venv tenv v _ hev
      simp [evalExpr] at hev
      subst hev
      simp [synthTy, valMatchesTy, boundContains]
  | litF64 m fv =>
      intro venv tenv v _ hev
      simp [evalExpr] at hev
      subst hev
      cases h : fv.isZero <;> simp [synthTy, valMatchesTy, h]
  | var x =>
      intro venv tenv v hm hev
      simp [evalExpr] at hev
      subst hev
      exact hm x
  | div op e1 e2 ih1 ih2 =>
      intro venv tenv v hm hev
      simp [evalExpr] at hev
      cases h1 : evalExpr venv e1 with
      | divByZero => simp [h1] at hev
      | typeError => simp [h1] at hev
      | ok v1 =>
          simp [h1] at hev
          cases h2 : evalExpr venv e2 with
          | divByZero => simp [h2] at hev
          | typeError => simp [h2] at hev
          | ok v2 =>
              simp [h2] at hev
              have ht1 := ih1 venv tenv v1 hm h1
              have ht2 := ih2 venv tenv v2 hm h2
              cases op with
              | intDiv =>
                  cases v1 <;> cases v2 <;> simp [evalDiv] at hev
                  split at hev
                  · contradiction
                  · cases hev; simp [synthTy, valMatchesTy, boundContains]
              | intMod =>
                  cases v1 <;> cases v2 <;> simp [evalDiv] at hev
                  split at hev
                  · contradiction
                  · cases hev; simp [synthTy, valMatchesTy, boundContains]
              | slash =>
                  by_cases hi : (isUncheckedIeeeF64 (synthTy tenv e1) &&
                                 isUncheckedIeeeF64 (synthTy tenv e2)) = true
                  · simp [synthTy, hi]
                    have hi1 : isUncheckedIeeeF64 (synthTy tenv e1) = true := by
                      cases h : isUncheckedIeeeF64 (synthTy tenv e1) <;> simp [h] at hi ⊢
                    have hi2 : isUncheckedIeeeF64 (synthTy tenv e2) = true := by
                      cases h : isUncheckedIeeeF64 (synthTy tenv e2) <;> simp [h] at hi ⊢
                    obtain ⟨f1, rfl⟩ := isUncheckedIeeeF64_sound v1 _ ht1 hi1
                    obtain ⟨f2, rfl⟩ := isUncheckedIeeeF64_sound v2 _ ht2 hi2
                    simp [evalDiv] at hev
                    subst hev
                    simp [valMatchesTy]
                  · simp [synthTy, hi, valMatchesTy]
  | ifNz x t e iht ihe =>
      intro venv tenv v hm hev
      simp [evalExpr] at hev
      by_cases hz : (venv x).isZero = false
      · simp [hz] at hev
        have hm' := envMatches_set venv tenv x (narrowNonZero (tenv x)) hm
          (narrowNonZero_preserves (venv x) (tenv x) (hm x) hz)
        exact valMatchesTy_union_left v _ _ (iht venv _ v hm' hev)
      · have hz' : (venv x).isZero = true := by
          cases h : (venv x).isZero <;> simp [h] at hz ⊢
        simp [hz'] at hev
        exact valMatchesTy_union_right v _ _ (ihe venv tenv v hm hev)
  | ifPos x t e iht ihe =>
      intro venv tenv v hm hev
      simp [evalExpr] at hev
      by_cases hp : (venv x).isPosInt = true
      · simp [hp] at hev
        have hm' := envMatches_set venv tenv x (narrowPosInt (tenv x)) hm
          (narrowPosInt_preserves (venv x) (tenv x) (hm x) hp)
        exact valMatchesTy_union_left v _ _ (iht venv _ v hm' hev)
      · have hp' : (venv x).isPosInt = false := by
          cases h : (venv x).isPosInt <;> simp [h] at hp ⊢
        simp [hp'] at hev
        exact valMatchesTy_union_right v _ _ (ihe venv tenv v hm hev)
  | handleDbz body fallback ihb ihf =>
      intro venv tenv v hm hev
      simp [evalExpr] at hev
      cases hb : evalExpr venv body with
      | ok vb =>
          simp [hb] at hev
          subst hev
          exact valMatchesTy_union_left vb _ _ (ihb venv tenv vb hm hb)
      | divByZero =>
          simp [hb] at hev
          exact valMatchesTy_union_right v _ _ (ihf venv tenv v hm hev)
      | typeError =>
          simp [hb] at hev
  | lambdaBody body ihb =>
      intro venv tenv v hm hev
      exact ihb venv tenv v hm hev

/-- **Master Compositional S78 Soundness Theorem**:
    Any expression accepted by `checkExpr` with `handlesDivByZero = false` NEVER evaluates
    to `.divByZero` under any well-typed runtime environment. -/
theorem checkExpr_sound (e : Expr) :
    ∀ (venv : ValEnv) (tenv : TyEnv),
      envMatches venv tenv →
      checkExpr tenv { handlesDivByZero := false } e = true →
      evalExpr venv e ≠ .divByZero := by
  induction e with
  | litInt n => intro _ _ _ _; simp [evalExpr]
  | litF64 m v => intro _ _ _ _; simp [evalExpr]
  | var x => intro _ _ _ _; simp [evalExpr]
  | div op e1 e2 ih1 ih2 =>
      intro venv tenv hm hchk
      simp [checkExpr] at hchk
      rcases hchk with ⟨⟨hc1, hc2⟩, hcop⟩
      have hne1 := ih1 venv tenv hm hc1
      have hne2 := ih2 venv tenv hm hc2
      simp [evalExpr]
      cases h1 : evalExpr venv e1 with
      | divByZero => exact False.elim (hne1 h1)
      | typeError => simp
      | ok v1 =>
          simp
          cases h2 : evalExpr venv e2 with
          | divByZero => exact False.elim (hne2 h2)
          | typeError => simp
          | ok v2 =>
              simp
              have ht1 := evalExpr_preserves_ty e1 venv tenv v1 hm h1
              have ht2 := evalExpr_preserves_ty e2 venv tenv v2 hm h2
              exact checkDivOp_sound op _ _ v1 v2 ht1 ht2 hcop
  | ifNz x t e iht ihe =>
      intro venv tenv hm hchk
      simp [checkExpr] at hchk
      simp [evalExpr]
      by_cases hz : (venv x).isZero = false
      · simp [hz]
        have hm' := envMatches_set venv tenv x (narrowNonZero (tenv x)) hm
          (narrowNonZero_preserves (venv x) (tenv x) (hm x) hz)
        exact iht venv _ hm' hchk.1
      · have hz' : (venv x).isZero = true := by
          cases h : (venv x).isZero <;> simp [h] at hz ⊢
        simp [hz']
        exact ihe venv tenv hm hchk.2
  | ifPos x t e iht ihe =>
      intro venv tenv hm hchk
      simp [checkExpr] at hchk
      simp [evalExpr]
      by_cases hp : (venv x).isPosInt = true
      · simp [hp]
        have hm' := envMatches_set venv tenv x (narrowPosInt (tenv x)) hm
          (narrowPosInt_preserves (venv x) (tenv x) (hm x) hp)
        exact iht venv _ hm' hchk.1
      · have hp' : (venv x).isPosInt = false := by
          cases h : (venv x).isPosInt <;> simp [h] at hp ⊢
        simp [hp']
        exact ihe venv tenv hm hchk.2
  | handleDbz body fallback _ ihf =>
      intro venv tenv hm hchk
      simp [checkExpr] at hchk
      simp [evalExpr]
      cases hb : evalExpr venv body with
      | ok _ => simp
      | typeError => simp
      | divByZero =>
          simp
          exact ihf venv tenv hm hchk.2
  | lambdaBody body ihb =>
      intro venv tenv hm hchk
      simp [checkExpr, HandlerCtx.enterLambda] at hchk
      exact ihb venv tenv hm hchk

/-! ## 7. Positive Witnesses & Negative-Control Counterexample Theorems -/

/-- Positive witness 1: IEEE-754 `f64` `/` with unconstrained `f64` divisor (`±0.0` possible)
    is accepted WITHOUT `#divByZero` proof or handler and returns `+Inf`. -/
theorem pos_ieee_f64_slash_accepted_without_handler :
    checkDivOp { handlesDivByZero := false } .slash (.tF64 .ieee false) (.tF64 .ieee false) = true ∧
    evalDiv .slash (.vF64 .ieee (.finite false 42)) (.vF64 .ieee .posZero) =
      .ok (.vF64 .ieee .posInf) := by
  decide

/-- Positive witness 2: Integer `div` inside `if x != 0` narrowing is accepted and safe. -/
theorem pos_intDiv_under_ifNz_accepted :
    let tenv : TyEnv := fun _ => .tInt none none false
    let expr := Expr.ifNz 0 (.div .intDiv (.litInt 10) (.var 0)) (.litInt 0)
    checkExpr tenv { handlesDivByZero := false } expr = true := by
  decide

/-- Positive witness 3: Integer `mod` inside `if x > 0` narrowing is accepted and safe. -/
theorem pos_intMod_under_ifPos_accepted :
    let tenv : TyEnv := fun _ => .tInt none none false
    let expr := Expr.ifPos 0 (.div .intMod (.litInt 10) (.var 0)) (.litInt 0)
    checkExpr tenv { handlesDivByZero := false } expr = true := by
  decide

/-- Positive witness 4: Unguarded integer `div` inside `else #divByZero` handler is accepted
    and recovers cleanly to fallback `0`. -/
theorem pos_intDiv_with_handler_recovers :
    let tenv : TyEnv := fun _ => .tInt none none false
    let venv : ValEnv := fun _ => .vInt 0
    let expr := Expr.handleDbz (.div .intDiv (.litInt 10) (.var 0)) (.litInt 0)
    checkExpr tenv { handlesDivByZero := false } expr = true ∧
    evalExpr venv expr = .ok (.vInt 0) := by
  decide

/-- Negative control 1: Unguarded integer `div` by `0` is rejected and traps `.divByZero`. -/
theorem neg_intDiv_zero_rejected_and_traps :
    checkDivOp { handlesDivByZero := false } .intDiv
      (.tInt none none false) (.tInt none none false) = false ∧
    evalDiv .intDiv (.vInt 10) (.vInt 0) = .divByZero := by
  decide

/-- Negative control 2: Integer `mod` with `provenNonZero` (`nz = true`) is STILL rejected
    and traps `.divByZero` on negative divisors (`-3`), proving `provenPosInt` is necessary! -/
theorem neg_intMod_nonzero_neg_divisor_rejected_and_traps :
    provenNonZero (.tInt none none true) = true ∧
    checkDivOp { handlesDivByZero := false } .intMod
      (.tInt none none false) (.tInt none none true) = false ∧
    valMatchesTy (.vInt (-3)) (.tInt none none true) = true ∧
    evalDiv .intMod (.vInt 10) (.vInt (-3)) = .divByZero := by
  decide

/-- Negative control 3: `@checked f64` `/` with unguarded divisor is rejected and traps
    `.divByZero` on both `+0.0` and `-0.0`. -/
theorem neg_checked_f64_slash_zero_rejected_and_traps :
    checkDivOp { handlesDivByZero := false } .slash
      (.tF64 .checked false) (.tF64 .checked false) = false ∧
    evalDiv .slash (.vF64 .checked (.finite false 1)) (.vF64 .checked .posZero) = .divByZero ∧
    evalDiv .slash (.vF64 .checked (.finite false 1)) (.vF64 .checked .negZero) = .divByZero := by
  decide

/-- Negative control 4: Mixed `f64 / (@checked f64)` traps `.divByZero` on `0.0`!
    Proves BOTH operands must be unchecked IEEE-754 `f64` (an `||` check would be unsound). -/
theorem neg_mixed_ieee_and_checked_f64_rejected_and_traps :
    isUncheckedIeeeF64 (.tF64 .ieee false) = true ∧
    checkDivOp { handlesDivByZero := false } .slash
      (.tF64 .ieee false) (.tF64 .checked false) = false ∧
    evalDiv .slash (.vF64 .ieee (.finite false 5)) (.vF64 .checked .posZero) = .divByZero := by
  decide

/-- Negative control 5: Mixed union `f64 | int` fails closed under `/` and traps on `0`. -/
theorem neg_union_f64_int_fails_closed_and_traps :
    let u := DivTy.tUnion (.tF64 .ieee false) (.tInt none none false)
    isUncheckedIeeeF64 u = false ∧
    checkDivOp { handlesDivByZero := false } .slash u u = false ∧
    valMatchesTy (.vInt 0) u = true ∧
    evalDiv .slash (.vInt 7) (.vInt 0) = .divByZero := by
  decide

/-- Negative control 6: `tAny` divisor fails closed under `/` and traps on `0`. -/
theorem neg_any_divisor_fails_closed_and_traps :
    checkDivOp { handlesDivByZero := false } .slash (.tF64 .ieee false) .tAny = false ∧
    valMatchesTy (.vInt 0) .tAny = true ∧
    evalDiv .slash (.vInt 7) (.vInt 0) = .divByZero := by
  decide

/-- Negative control 7: Lambda handler isolation — a lambda inside `else #divByZero` does NOT
    inherit `#divByZero` handling, so an unguarded `div` inside the lambda is rejected! -/
theorem neg_lambda_does_not_inherit_dbz_handler :
    let tenv : TyEnv := fun _ => .tInt none none false
    let lam := Expr.lambdaBody (.div .intDiv (.litInt 10) (.var 0))
    let outer := Expr.handleDbz lam (.litInt 0)
    checkExpr tenv { handlesDivByZero := false } outer = false ∧
    evalExpr (fun _ => .vInt 0) lam = .divByZero := by
  decide

end ZedVerify.ClaudeS78TypedDivVsIeeeF64Sound
