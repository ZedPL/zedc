/-
  Wave 65 — Stage 1 S78 Typed Division-by-Zero Checking Soundness: IEEE 754 Floats
  vs. `int`, `rat`, and `@checked` Floats (`verify/lean/Stage1S78TypedDivByZeroFloatIeeeSound.lean`).
  SCOPE (per `CLAUDE_AUDIT S78`, aligned with `s5_div_check*.zed`):
    1. Standard IEEE 754 `/` across all four widths (`f64`, `f32`, `f16`, `bf16`) is total
       and never produces `#divByZero` (yielding `±Inf` or `NaN` on `±0.0` divisors).
    2. `int` (`/`/`div`/`mod`), `rat` (`/`), `@checked` floats, mixed unions (`f64 | int`,
       `f64 | @checked f64`), and `any` fail closed unless proven non-zero (`> 0` for `mod`)
       via bounds, non-zero facts, or `if x != 0` narrowing, or handled (`else #divByZero`).
    3. Executable counterexample/witness theorems (`decide`) proving every negative control
       genuinely traps with `.divByZero` without the S78 invariant.
  Zero external imports (`Init` only). Zero `sorry`, `admit`, `axiom`, `unsafe`,
  `implemented_by`, `partial`, or `native_decide`.
-/

namespace ZedVerify.Stage1S78TypedDivByZeroFloatIeeeSound

/-! ## 1. IEEE 754 Widths, Modes, Values, and Runtime Division Semantics -/

inductive FloatWidth where | f64 | f32 | f16 | bf16 deriving DecidableEq, Repr
inductive FloatMode  where | ieee | checked deriving DecidableEq, Repr

/-- Algebraic IEEE 754 value class (`finiteNonZero` represents magnitude `mag + 1 > 0`). -/
inductive FloatVal where
  | posZero | negZero | posInf | negInf | nan | finiteNonZero (neg : Bool) (mag : Nat)
  deriving DecidableEq, Repr
def FloatVal.isZero : FloatVal → Bool | .posZero | .negZero => true | _ => false
def FloatVal.signBit : FloatVal → Bool
  | .negZero | .negInf => true | .finiteNonZero neg _ => neg | _ => false

/-- Total IEEE 754 division across `f64`/`f32`/`f16`/`bf16`. Never produces `#divByZero`. -/
def FloatVal.ieeeDiv (_w : FloatWidth) (a b : FloatVal) : FloatVal :=
  let s := xor a.signBit b.signBit
  match a, b with
  | .nan, _ | _, .nan => .nan
  | .posZero, .posZero | .posZero, .negZero | .negZero, .posZero | .negZero, .negZero => .nan
  | .posInf, .posInf | .posInf, .negInf | .negInf, .posInf | .negInf, .negInf => .nan
  | .posInf, _ | .negInf, _ => if s then .negInf else .posInf
  | .finiteNonZero _ _, .posZero | .finiteNonZero _ _, .negZero => if s then .negInf else .posInf
  | .posZero, _ | .negZero, _ => if s then .negZero else .posZero
  | .finiteNonZero _ _, .posInf | .finiteNonZero _ _, .negInf => if s then .negZero else .posZero
  | .finiteNonZero _ m1, .finiteNonZero _ m2 => .finiteNonZero s (m1 / (m2 + 1))

/-- Exact rational `num / (denPred + 1)` with strictly positive denominator. -/
structure RatVal where
  num : Int
  denPred : Nat := 0
  deriving DecidableEq, Repr
def RatVal.divNonZero (a b : RatVal) : RatVal :=
  let s : Int := if b.num < 0 then -1 else 1
  { num := s * a.num * Int.ofNat (b.denPred + 1)
    denPred := (a.denPred + 1) * b.num.natAbs - 1 }
inductive Val where
  | vInt (n : Int) | vRat (q : RatVal) | vFloat (w : FloatWidth) (m : FloatMode) (v : FloatVal)
  deriving DecidableEq, Repr
def Val.isZero : Val → Bool
  | .vInt n => n == 0 | .vRat q => q.num == 0 | .vFloat _ _ fv => fv.isZero
inductive DivOp where | slash | intDiv | intMod deriving DecidableEq, Repr
inductive EvalResult where | ok (v : Val) | divByZero | typeError deriving DecidableEq, Repr

/-- Runtime division: IEEE 754 `f64`/`f32`/`f16`/`bf16` `/` is total; `int`, `rat`, and
    `@checked` float divisions trap with `.divByZero` on zero (`mod` requires `> 0`). -/
def evalDiv (op : DivOp) (a b : Val) : EvalResult :=
  match op, a, b with
  | .slash, .vFloat w1 m1 x, .vFloat w2 m2 y =>
      if w1 != w2 then .typeError
      else if m1 == .checked || m2 == .checked then
        if y.isZero then .divByZero else .ok (.vFloat w1 .checked (FloatVal.ieeeDiv w1 x y))
      else .ok (.vFloat w1 .ieee (FloatVal.ieeeDiv w1 x y))
  | .slash, .vInt x, .vInt y => if y == 0 then .divByZero else .ok (.vInt (x / y))
  | .slash, .vRat x, .vRat y =>
      if y.num == 0 then .divByZero else .ok (.vRat (RatVal.divNonZero x y))
  | .intDiv, .vInt x, .vInt y => if y == 0 then .divByZero else .ok (.vInt (x / y))
  | .intMod, .vInt x, .vInt y => if y ≤ 0 then .divByZero else .ok (.vInt (x % y))
  | _, _, _ => .typeError

/-! ## 2. Static Numeric Type System & Semantic Typing -/

def boundContains (lo hi : Option Int) (x : Int) : Bool :=
  (match lo with | none => true | some l => decide (l ≤ x)) &&
  (match hi with | none => true | some h => decide (x ≤ h))
def boundExcludesZero (lo hi : Option Int) : Bool :=
  (match lo with | none => false | some l => decide (0 < l)) ||
  (match hi with | none => false | some h => decide (h < 0))
def boundStrictlyPos (lo : Option Int) : Bool :=
  match lo with | none => false | some l => decide (0 < l)
inductive NumType where
  | tInt (lo hi : Option Int) (nz : Bool := false)
  | tRat (nz : Bool := false)
  | tFloat (w : FloatWidth) (m : FloatMode) (nz : Bool := false)
  | tUnion (a b : NumType)
  | tAny
  deriving DecidableEq, Repr
def valHasType : Val → NumType → Bool
  | _, .tAny => true
  | .vInt n, .tInt lo hi nz => boundContains lo hi n && (!nz || n != 0)
  | .vRat q, .tRat nz => !nz || q.num != 0
  | .vFloat w m fv, .tFloat tw tm nz => w == tw && m == tm && (!nz || !fv.isZero)
  | v, .tUnion a b => valHasType v a || valHasType v b
  | _, _ => false
def isIeeeFloatOnly : NumType → Bool
  | .tFloat _ .ieee _ => true
  | .tUnion a b => isIeeeFloatOnly a && isIeeeFloatOnly b
  | _ => false
def isProvenNonZero : NumType → Bool
  | .tInt lo hi nz => nz || boundExcludesZero lo hi
  | .tRat nz => nz
  | .tFloat _ _ nz => nz
  | .tUnion a b => isProvenNonZero a && isProvenNonZero b
  | .tAny => false
def isProvenPosInt : NumType → Bool
  | .tInt lo _ _ => boundStrictlyPos lo
  | .tUnion a b => isProvenPosInt a && isProvenPosInt b
  | _ => false
def narrowNonZero : NumType → NumType
  | .tInt lo hi _ => .tInt lo hi true
  | .tRat _ => .tRat true
  | .tFloat w m _ => .tFloat w m true
  | .tUnion a b => .tUnion (narrowNonZero a) (narrowNonZero b)
  | .tAny => .tAny

/-! ## 3. Core Static-to-Semantic Soundness Lemmas -/

theorem ieeeDiv_total (w : FloatWidth) (a b : FloatVal) :
    evalDiv .slash (.vFloat w .ieee a) (.vFloat w .ieee b) =
      .ok (.vFloat w .ieee (FloatVal.ieeeDiv w a b)) := by simp [evalDiv]
theorem ieeeDiv_never_divByZero (w : FloatWidth) (a b : FloatVal) :
    evalDiv .slash (.vFloat w .ieee a) (.vFloat w .ieee b) ≠ .divByZero := by
  rw [ieeeDiv_total]; intro h; cases h
theorem ieee_all_four_widths_div_zero_total (w : FloatWidth) (a : FloatVal) :
    evalDiv .slash (.vFloat w .ieee a) (.vFloat w .ieee .posZero) ≠ .divByZero ∧
    evalDiv .slash (.vFloat w .ieee a) (.vFloat w .ieee .negZero) ≠ .divByZero :=
  ⟨ieeeDiv_never_divByZero w a .posZero, ieeeDiv_never_divByZero w a .negZero⟩
theorem boundExcludesZero_sound (lo hi : Option Int) (n : Int)
    (hex : boundExcludesZero lo hi = true) (hmem : boundContains lo hi n = true) : n ≠ 0 := by
  simp only [boundExcludesZero, Bool.or_eq_true] at hex
  simp only [boundContains, Bool.and_eq_true] at hmem
  rcases hex with hpos | hneg
  · cases lo with
    | none => simp at hpos
    | some l => simp only [decide_eq_true_eq] at hpos hmem; omega
  · cases hi with
    | none => simp at hneg
    | some h => simp only [decide_eq_true_eq] at hneg hmem; omega
theorem boundStrictlyPos_sound (lo hi : Option Int) (n : Int)
    (hpos : boundStrictlyPos lo = true) (hmem : boundContains lo hi n = true) : 0 < n := by
  simp only [boundContains, Bool.and_eq_true] at hmem
  cases lo with
  | none => simp [boundStrictlyPos] at hpos
  | some l =>
    have hl : 0 < l := by simpa [boundStrictlyPos] using hpos
    have hle : l ≤ n := by simpa using hmem.1
    omega
theorem isIeeeFloatOnly_sound : ∀ (ty : NumType) (v : Val),
    isIeeeFloatOnly ty = true → valHasType v ty = true → ∃ w fv, v = .vFloat w .ieee fv
  | .tFloat _ .ieee _, .vFloat w _ fv, _, hty => by
      simp only [valHasType, Bool.and_eq_true, beq_iff_eq] at hty; exact ⟨w, fv, by rw [hty.1.2]⟩
  | .tUnion a b, v, h, hty => by
      simp only [isIeeeFloatOnly, Bool.and_eq_true] at h
      simp only [valHasType, Bool.or_eq_true] at hty
      exact hty.elim (isIeeeFloatOnly_sound a v h.1) (isIeeeFloatOnly_sound b v h.2)
  | .tFloat _ .checked _, _, h, _ | .tInt _ _ _, _, h, _ | .tRat _, _, h, _
  | .tAny, _, h, _ => by simp [isIeeeFloatOnly] at h
  | .tFloat _ .ieee _, .vInt _, _, hty | .tFloat _ .ieee _, .vRat _, _, hty => by
      simp [valHasType] at hty
theorem isProvenNonZero_sound : ∀ (ty : NumType) (v : Val),
    isProvenNonZero ty = true → valHasType v ty = true → v.isZero = false
  | .tInt lo hi nz, .vInt n, hnz, hty => by
      simp only [valHasType, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at hty
      simp only [isProvenNonZero, Bool.or_eq_true] at hnz
      have hne : n ≠ 0 := hnz.elim
        (fun hf => hty.2.elim (fun hn => by simp [hf] at hn) id)
        (fun hex => boundExcludesZero_sound lo hi n hex hty.1)
      simp [Val.isZero, beq_false_of_ne hne]
  | .tRat nz, .vRat q, hnz, hty => by
      simp only [isProvenNonZero] at hnz
      simp only [valHasType, hnz, Bool.not_true, Bool.false_or, bne_iff_ne] at hty
      simp [Val.isZero, beq_false_of_ne hty]
  | .tFloat _ _ nz, .vFloat _ _ fv, hnz, hty => by
      simp only [isProvenNonZero] at hnz
      simp only [valHasType, hnz, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        Bool.not_eq_true'] at hty; exact hty.2
  | .tUnion a b, v, hnz, hty => by
      simp only [isProvenNonZero, Bool.and_eq_true] at hnz
      simp only [valHasType, Bool.or_eq_true] at hty
      exact hty.elim (isProvenNonZero_sound a v hnz.1) (isProvenNonZero_sound b v hnz.2)
  | .tAny, _, hnz, _ => by simp [isProvenNonZero] at hnz
  | .tInt _ _ _, .vRat _, _, hty | .tInt _ _ _, .vFloat _ _ _, _, hty
  | .tRat _, .vInt _, _, hty | .tRat _, .vFloat _ _ _, _, hty
  | .tFloat _ _ _, .vInt _, _, hty | .tFloat _ _ _, .vRat _, _, hty => by simp [valHasType] at hty
theorem isProvenPosInt_sound : ∀ (ty : NumType) (v : Val),
    isProvenPosInt ty = true → valHasType v ty = true → ∃ n, v = .vInt n ∧ 0 < n
  | .tInt lo hi _, .vInt n, hpos, hty => by
      simp only [isProvenPosInt] at hpos; simp only [valHasType, Bool.and_eq_true] at hty
      exact ⟨n, rfl, boundStrictlyPos_sound lo hi n hpos hty.1⟩
  | .tUnion a b, v, hpos, hty => by
      simp only [isProvenPosInt, Bool.and_eq_true] at hpos
      simp only [valHasType, Bool.or_eq_true] at hty
      exact hty.elim (isProvenPosInt_sound a v hpos.1) (isProvenPosInt_sound b v hpos.2)
  | .tRat _, _, hpos, _ | .tFloat _ _ _, _, hpos, _ | .tAny, _, hpos, _ => by
      simp [isProvenPosInt] at hpos
  | .tInt _ _ _, .vRat _, _, hty | .tInt _ _ _, .vFloat _ _ _, _, hty => by simp [valHasType] at hty
theorem narrowNonZero_sound : ∀ (ty : NumType) (v : Val),
    valHasType v ty = true → v.isZero = false → valHasType v (narrowNonZero ty) = true
  | .tInt lo hi _, .vInt n, hty, hnz => by
      simp only [Val.isZero, beq_eq_false_iff_ne] at hnz
      simp only [valHasType, Bool.and_eq_true] at hty
      simp [narrowNonZero, valHasType, hty.1, hnz]
  | .tRat _, .vRat q, _, hnz => by
      simp only [Val.isZero, beq_eq_false_iff_ne] at hnz; simp [narrowNonZero, valHasType, hnz]
  | .tFloat _ _ _, .vFloat _ _ fv, hty, hnz => by
      simp only [Val.isZero] at hnz; simp only [valHasType, Bool.and_eq_true] at hty
      simp [narrowNonZero, valHasType, hty.1, hnz]
  | .tUnion a b, v, hty, hnz => by
      simp only [valHasType, Bool.or_eq_true] at hty
      simp only [narrowNonZero, valHasType, Bool.or_eq_true]
      exact hty.elim (fun h => Or.inl (narrowNonZero_sound a v h hnz))
                     (fun h => Or.inr (narrowNonZero_sound b v h hnz))
  | .tAny, _, _, _ => by simp [narrowNonZero, valHasType]
  | .tInt _ _ _, .vRat _, hty, _ | .tInt _ _ _, .vFloat _ _ _, hty, _
  | .tRat _, .vInt _, hty, _ | .tRat _, .vFloat _ _ _, hty, _
  | .tFloat _ _ _, .vInt _, hty, _ | .tFloat _ _ _, .vRat _, hty, _ => by simp [valHasType] at hty

/-! ## 4. Inductive Expression Language, S78 Checker, and End-to-End Soundness -/

abbrev VarId := Nat
abbrev ValEnv := VarId → Val
inductive Expr where
  | litInt (n : Int) | litRat (q : RatVal) | litFloat (w : FloatWidth) (m : FloatMode) (v : FloatVal)
  | var (x : VarId) | div (op : DivOp) (lhs rhs : Expr)
  | ifNonZero (x : VarId) (thenE elseE : Expr) | handleDbz (body fallback : Expr)
  deriving DecidableEq, Repr
structure TypeEnv where
  vars : VarId → NumType
  dbzHandled : Bool := false
def TypeEnv.withNarrowNz (tenv : TypeEnv) (x : VarId) : TypeEnv :=
  { tenv with vars := fun y => if y == x then narrowNonZero (tenv.vars y) else tenv.vars y }
def envAgrees (venv : ValEnv) (tenv : TypeEnv) : Prop := ∀ x, valHasType (venv x) (tenv.vars x) = true
def inferType (tenv : TypeEnv) : Expr → NumType
  | .litInt n => .tInt (some n) (some n) (n != 0)
  | .litRat q => .tRat (q.num != 0)
  | .litFloat w m v => .tFloat w m (!v.isZero)
  | .var x => tenv.vars x
  | .div .slash l r =>
      match inferType tenv l, inferType tenv r with
      | .tFloat w1 .ieee _, .tFloat w2 .ieee _ => if w1 == w2 then .tFloat w1 .ieee false else .tAny
      | _, _ => .tAny
  | .div _ _ _ | .ifNonZero _ _ _ | .handleDbz _ _ => .tAny

/-- S78 fail-closed division-site check: IEEE 754 `/` is exempt only when BOTH operands are
    purely unchecked IEEE floats; `int`, `rat`, `@checked` float, mixed unions, and `any`
    require a non-zero proof (`> 0` for `mod`) or an active `#divByZero` handler. -/
def checkDivSite (tenv : TypeEnv) (op : DivOp) (lhs rhs : Expr) : Bool :=
  if tenv.dbzHandled then true
  else match op with
  | .slash => (isIeeeFloatOnly (inferType tenv lhs) && isIeeeFloatOnly (inferType tenv rhs)) ||
              isProvenNonZero (inferType tenv rhs)
  | .intDiv => isProvenNonZero (inferType tenv rhs)
  | .intMod => isProvenPosInt (inferType tenv rhs)
def checkExpr (tenv : TypeEnv) : Expr → Bool
  | .litInt _ | .litRat _ | .litFloat _ _ _ | .var _ => true
  | .div op l r => checkExpr tenv l && checkExpr tenv r && checkDivSite tenv op l r
  | .ifNonZero x t e => checkExpr (tenv.withNarrowNz x) t && checkExpr tenv e
  | .handleDbz body fb => checkExpr { tenv with dbzHandled := true } body && checkExpr tenv fb
def evalExpr (venv : ValEnv) : Expr → EvalResult
  | .litInt n => .ok (.vInt n) | .litRat q => .ok (.vRat q)
  | .litFloat w m v => .ok (.vFloat w m v) | .var x => .ok (venv x)
  | .div op l r => match evalExpr venv l with
      | .ok vl => match evalExpr venv r with | .ok vr => evalDiv op vl vr | err => err
      | err => err
  | .ifNonZero x t e => if (venv x).isZero then evalExpr venv e else evalExpr venv t
  | .handleDbz body fb => match evalExpr venv body with | .divByZero => evalExpr venv fb | res => res
theorem checkDivSite_sound (tenv : TypeEnv) (op : DivOp) (l r : Expr) (va vb : Val)
    (hno : tenv.dbzHandled = false) (hchk : checkDivSite tenv op l r = true)
    (hl : valHasType va (inferType tenv l) = true)
    (hr : valHasType vb (inferType tenv r) = true) : evalDiv op va vb ≠ .divByZero := by
  simp only [checkDivSite, hno, Bool.false_eq_true, ↓reduceIte] at hchk
  cases op with
  | slash =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hfl, hfr⟩ | hnz
    · rcases isIeeeFloatOnly_sound _ va hfl hl with ⟨w1, x, rfl⟩
      rcases isIeeeFloatOnly_sound _ vb hfr hr with ⟨w2, y, rfl⟩
      by_cases hw : w1 = w2
      · subst hw; exact ieeeDiv_never_divByZero w1 x y
      · simp [evalDiv, bne_iff_ne, hw]
    · have hvb := isProvenNonZero_sound _ vb hnz hr
      cases va <;> cases vb <;> simp [evalDiv]
      case vInt.vInt x y => simp only [Val.isZero, beq_eq_false_iff_ne] at hvb; exact hvb
      case vRat.vRat x y => simp only [Val.isZero, beq_eq_false_iff_ne] at hvb; exact hvb
      case vFloat.vFloat w1 m1 x w2 m2 y =>
        simp only [Val.isZero] at hvb
        split <;> try (intro h; cases h)
        split <;> simp [hvb]
  | intDiv =>
    have hvb := isProvenNonZero_sound _ vb hchk hr
    cases va <;> cases vb <;> simp [evalDiv]
    case vInt.vInt x y => simp only [Val.isZero, beq_eq_false_iff_ne] at hvb; exact hvb
  | intMod =>
    rcases isProvenPosInt_sound _ vb hchk hr with ⟨y, rfl, hypos⟩
    cases va <;> simp [evalDiv]
    case vInt x => exact hypos
theorem evalExpr_type_sound (e : Expr) :
    ∀ (tenv : TypeEnv) (venv : ValEnv) (v : Val),
    envAgrees venv tenv → evalExpr venv e = .ok v → valHasType v (inferType tenv e) = true := by
  induction e with
  | litInt n => intro _ _ _ _ hev; cases hev; simp [inferType, valHasType, boundContains]
  | litRat q =>
    intro _ _ _ _ hev; cases hev; by_cases h : q.num = 0 <;> simp [inferType, valHasType, h]
  | litFloat w m fv =>
    intro _ _ _ _ hev; cases hev; cases fv <;> simp [inferType, valHasType, FloatVal.isZero]
  | var x => intro _ _ _ hag hev; cases hev; exact hag x
  | div op l r ihl ihr =>
    intro tenv venv v hag hev; simp only [evalExpr] at hev
    cases hl : evalExpr venv l with
    | divByZero | typeError => rw [hl] at hev; cases hev
    | ok vl =>
      rw [hl] at hev
      cases hr : evalExpr venv r with
      | divByZero | typeError => rw [hr] at hev; cases hev
      | ok vr =>
        rw [hr] at hev; dsimp only at hev
        cases op with
        | intDiv | intMod => simp [inferType, valHasType]
        | slash =>
          simp only [inferType]
          have htl := ihl tenv venv vl hag hl; have htr := ihr tenv venv vr hag hr
          cases hlTy : inferType tenv l <;> cases hrTy : inferType tenv r <;> simp [valHasType]
          case tFloat.tFloat w1 m1 nz1 w2 m2 nz2 =>
            cases m1 <;> cases m2 <;> simp [valHasType]
            rw [hlTy] at htl; rw [hrTy] at htr
            cases vl with
            | vFloat w1' m1' x1 =>
              cases vr with
              | vFloat w2' m2' x2 =>
                simp only [valHasType, Bool.and_eq_true, beq_iff_eq] at htl htr
                rcases htl with ⟨⟨rfl, rfl⟩, _⟩; rcases htr with ⟨⟨rfl, rfl⟩, _⟩
                by_cases hw : w1' = w2'
                · subst hw; rw [ieeeDiv_total] at hev; cases hev; simp [valHasType]
                · simp [evalDiv, bne_iff_ne, hw] at hev
              | _ => simp [valHasType] at htr
            | _ => simp [valHasType] at htl
  | ifNonZero _ _ _ _ _ | handleDbz _ _ _ _ => intro _ _ _ _ _; simp [inferType, valHasType]

/-- Main End-to-End S78 Soundness Theorem: any expression accepted by `checkExpr`
    under a well-typed environment with `dbzHandled = false` NEVER evaluates to `.divByZero`. -/
theorem checkExpr_no_unhandled_divByZero (e : Expr) :
    ∀ (tenv : TypeEnv) (venv : ValEnv),
    envAgrees venv tenv → tenv.dbzHandled = false → checkExpr tenv e = true →
    evalExpr venv e ≠ .divByZero := by
  induction e with
  | litInt _ | litRat _ | litFloat _ _ _ | var _ => intro _ _ _ _ _; simp [evalExpr]
  | div op l r ihl ihr =>
    intro tenv venv hag hno hchk
    simp only [checkExpr, Bool.and_eq_true] at hchk; rcases hchk with ⟨⟨hcl, hcr⟩, hsite⟩
    simp only [evalExpr]
    cases hl : evalExpr venv l with
    | divByZero => exact absurd hl (ihl tenv venv hag hno hcl)
    | typeError => simp
    | ok vl =>
      cases hr : evalExpr venv r with
      | divByZero => exact absurd hr (ihr tenv venv hag hno hcr)
      | typeError => simp
      | ok vr =>
        exact checkDivSite_sound tenv op l r vl vr hno hsite
          (evalExpr_type_sound l tenv venv vl hag hl)
          (evalExpr_type_sound r tenv venv vr hag hr)
  | ifNonZero x t e iht ihe =>
    intro tenv venv hag hno hchk
    simp only [checkExpr, Bool.and_eq_true] at hchk; simp only [evalExpr]
    by_cases hz : (venv x).isZero = true
    · simp only [hz, ↓reduceIte]; exact ihe tenv venv hag hno hchk.2
    · have hnz : (venv x).isZero = false := Bool.eq_false_iff.mpr hz
      simp only [hnz, Bool.false_eq_true, ↓reduceIte]
      have hag' : envAgrees venv (tenv.withNarrowNz x) := by
        intro y; simp only [TypeEnv.withNarrowNz]
        by_cases hy : y = x
        · subst hy; simp [narrowNonZero_sound _ _ (hag y) hnz]
        · simp [beq_false_of_ne hy, hag y]
      exact iht (tenv.withNarrowNz x) venv hag' hno hchk.1
  | handleDbz body fb _ ihf =>
    intro tenv venv hag hno hchk
    simp only [checkExpr, Bool.and_eq_true] at hchk; simp only [evalExpr]
    cases evalExpr venv body with
    | divByZero => exact ihf tenv venv hag hno hchk.2
    | ok _ | typeError => simp

/-! ## 5. Executable Counterexample Refutation & Positive Witness Suite -/

def buggyIgnoresChecked : NumType → Bool | .tFloat _ _ _ => true | _ => false
def buggyOrFloatSite (tenv : TypeEnv) (l r : Expr) : Bool :=
  isIeeeFloatOnly (inferType tenv l) || isIeeeFloatOnly (inferType tenv r)
def buggyUnionAnyFloat : NumType → Bool
  | .tFloat _ .ieee _ => true
  | .tUnion a b => buggyUnionAnyFloat a || buggyUnionAnyFloat b
  | _ => false
private def env1 (ty : NumType) : TypeEnv := { vars := fun _ => ty, dbzHandled := false }
private def val1 (v : Val) : ValEnv := fun _ => v
theorem cex_1_int_div_zero_fails_closed :
    let e := Expr.div .slash (.litInt 10) (.var 0)
    checkExpr (env1 (.tInt none none false)) e = false ∧
    evalExpr (val1 (.vInt 0)) e = .divByZero := by decide
theorem cex_2_rat_div_zero_fails_closed :
    let e := Expr.div .slash (.litRat { num := 3 }) (.var 0)
    checkExpr (env1 (.tRat false)) e = false ∧
    evalExpr (val1 (.vRat { num := 0 })) e = .divByZero := by decide
theorem cex_3_buggy_ignores_checked_float :
    let ty := NumType.tFloat .f64 .checked false
    let e := Expr.div .slash (.litFloat .f64 .checked (.finiteNonZero false 0)) (.var 0)
    buggyIgnoresChecked ty = true ∧ checkExpr (env1 ty) e = false ∧
    evalExpr (val1 (.vFloat .f64 .checked .negZero)) e = .divByZero := by decide
theorem cex_4_buggy_or_mixed_ieee_checked_float :
    let tenv := env1 (.tFloat .f64 .checked false)
    let l := Expr.litFloat .f64 .ieee (.finiteNonZero false 0); let r := Expr.var 0
    buggyOrFloatSite tenv l r = true ∧ checkExpr tenv (.div .slash l r) = false ∧
    evalExpr (val1 (.vFloat .f64 .checked .posZero)) (.div .slash l r) = .divByZero := by decide
theorem cex_5_buggy_union_any_float :
    let ty := NumType.tUnion (.tFloat .f64 .ieee false) (.tInt none none false)
    let e := Expr.div .slash (.litInt 1) (.var 0)
    buggyUnionAnyFloat ty = true ∧ isIeeeFloatOnly ty = false ∧
    checkExpr (env1 ty) e = false ∧ evalExpr (val1 (.vInt 0)) e = .divByZero := by decide
theorem cex_6_any_type_fails_closed :
    let e := Expr.div .slash (.litInt 1) (.var 0)
    isIeeeFloatOnly .tAny = false ∧ isProvenNonZero .tAny = false ∧
    checkExpr (env1 .tAny) e = false ∧ evalExpr (val1 (.vInt 0)) e = .divByZero := by decide
theorem witness_7_all_four_ieee_widths_total :
    let mk (w : FloatWidth) := Expr.div .slash (.litFloat w .ieee (.finiteNonZero false 0)) (.var 0)
    (checkExpr (env1 (.tFloat .f64 .ieee false)) (mk .f64) = true ∧
     evalExpr (val1 (.vFloat .f64 .ieee .posZero)) (mk .f64) = .ok (.vFloat .f64 .ieee .posInf)) ∧
    (checkExpr (env1 (.tFloat .f32 .ieee false)) (mk .f32) = true ∧
     evalExpr (val1 (.vFloat .f32 .ieee .negZero)) (mk .f32) = .ok (.vFloat .f32 .ieee .negInf)) ∧
    (checkExpr (env1 (.tFloat .f16 .ieee false)) (mk .f16) = true ∧
     evalExpr (val1 (.vFloat .f16 .ieee .posZero)) (mk .f16) = .ok (.vFloat .f16 .ieee .posInf)) ∧
    (checkExpr (env1 (.tFloat .bf16 .ieee false)) (mk .bf16) = true ∧
     evalExpr (val1 (.vFloat .bf16 .ieee .negZero)) (mk .bf16) = .ok (.vFloat .bf16 .ieee .negInf)) := by
  decide
theorem witness_8_checked_float_and_int_safe_under_guards :
    let eF := Expr.ifNonZero 0
      (.div .slash (.litFloat .f32 .checked (.finiteNonZero false 1)) (.var 0))
      (.litFloat .f32 .checked .posZero)
    let eI := Expr.handleDbz (.div .slash (.litInt 9) (.var 0)) (.litInt 0)
    checkExpr (env1 (.tFloat .f32 .checked false)) eF = true ∧
    evalExpr (val1 (.vFloat .f32 .checked .posZero)) eF = .ok (.vFloat .f32 .checked .posZero) ∧
    checkExpr (env1 (.tInt none none false)) eI = true ∧
    evalExpr (val1 (.vInt 0)) eI = .ok (.vInt 0) := by decide

end ZedVerify.Stage1S78TypedDivByZeroFloatIeeeSound
