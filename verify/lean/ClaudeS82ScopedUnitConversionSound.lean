/-
  Wave 70 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/ClaudeS82ScopedUnitConversionSound.lean

  Lexically-Scoped, Overload-Aware Physical Unit Type Propagation &
  Dimensional Conversion Soundness (`CLAUDE_AUDIT S82`):
    1. Exact SI dimension exponent algebra (`Dim`) and exact positive-denominator
       rational quantities (`RatVal`, `PhysUnit`), with SI base projection
       (`toBase`) and dimensional conversion (`convertVal`) satisfying reflexivity,
       round-trip invertibility, SI quantity conservation, and exact chained
       `.to(u1).to(u2)` compositionality.
    2. Compound unit types (`UnitTy`: quantities, booleans, structs, arrays),
       lexically-framed scope stacks (`ScopeStack`), and fail-closed
       dimension-aware overload resolution (`resolveOverload`).
    3. Static unit type propagation (`inferExpr`) and big-step operational
       semantics (`evalExpr`) across blocks, overload-aware calls with call-site
       argument rescaling, structs, arrays, chained `.to(u1).to(u2)`, and
       dimension-normalized comparisons (`<`, `==`, `min`).
    4. Soundness theorems (`evalExpr_sound`, `chained_to_sound`,
       `block_shadowing_invariance`, `cmpLt_scale_invariant`,
       `cmpEq_scale_invariant`) and 6 negative-control counterexamples proving
       each precondition is necessary.

  Zero external dependencies (pure Lean 4 `Init` only).
  Zero trust assumptions: zero `sorry`, `axiom`, `admit`, `unsafe`, `implemented_by`.
  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/ClaudeS82ScopedUnitConversionSound.lean
-/

namespace ZedVerify.ClaudeS82ScopedUnitConversionSound

/-! ## Section 1: Dimensions, Exact Rationals, and Physical Units -/

structure Dim where
  len  : Int := 0
  mass : Int := 0
  time : Int := 0
  temp : Int := 0
  deriving DecidableEq, Repr

namespace Dim
def one : Dim := {}
def m   : Dim := { len := 1 }
def kg  : Dim := { mass := 1 }
def s   : Dim := { time := 1 }
def k   : Dim := { temp := 1 }
def mps : Dim := { len := 1, time := -1 }
end Dim

/-- Exact rational quantity `num / den` with `den > 0`. -/
structure RatVal where
  num     : Int
  den     : Nat
  den_pos : 0 < den
  deriving Repr

namespace RatVal

def equiv (a b : RatVal) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem equiv_refl (a : RatVal) : equiv a a := rfl
theorem equiv_symm {a b : RatVal} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : RatVal} (hab : equiv a b) (hbc : equiv b c) : equiv a c := by
  unfold equiv at *
  have hb : (b.den : Int) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr b.den_pos)
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb h1

def ofInt (n : Int) : RatVal := ⟨n, 1, Nat.zero_lt_one⟩
def ltBool (a b : RatVal) : Bool := decide (a.num * (b.den : Int) < b.num * (a.den : Int))
def leBool (a b : RatVal) : Bool := decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))
def eqBool (a b : RatVal) : Bool := decide (a.num * (b.den : Int) = b.num * (a.den : Int))

def scalePos (a : RatVal) (sNum sDen : Nat) (hDen : 0 < sDen) : RatVal :=
  ⟨a.num * (sNum : Int), a.den * sDen, Nat.mul_pos a.den_pos hDen⟩

theorem ltBool_scale_invariant (a b : RatVal) (kNum kDen : Nat)
    (hNum : 0 < kNum) (hDen : 0 < kDen) :
    ltBool (scalePos a kNum kDen hDen) (scalePos b kNum kDen hDen) = ltBool a b := by
  unfold ltBool scalePos
  have hk : (0 : Int) < (kNum : Int) * (kDen : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr hNum) (Int.natCast_pos.mpr hDen)
  have hL : a.num * (kNum : Int) * ((b.den * kDen : Nat) : Int) =
      (a.num * (b.den : Int)) * ((kNum : Int) * (kDen : Int)) := by
    rw [Int.natCast_mul]; ac_rfl
  have hR : b.num * (kNum : Int) * ((a.den * kDen : Nat) : Int) =
      (b.num * (a.den : Int)) * ((kNum : Int) * (kDen : Int)) := by
    rw [Int.natCast_mul]; ac_rfl
  rw [hL, hR]
  exact Bool.eq_iff_iff.mpr (by simp [Int.mul_lt_mul_right hk])

theorem eqBool_scale_invariant (a b : RatVal) (kNum kDen : Nat)
    (hNum : 0 < kNum) (hDen : 0 < kDen) :
    eqBool (scalePos a kNum kDen hDen) (scalePos b kNum kDen hDen) = eqBool a b := by
  unfold eqBool scalePos
  have hk : (kNum : Int) * (kDen : Int) ≠ 0 :=
    Int.ne_of_gt (Int.mul_pos (Int.natCast_pos.mpr hNum) (Int.natCast_pos.mpr hDen))
  have hL : a.num * (kNum : Int) * ((b.den * kDen : Nat) : Int) =
      (a.num * (b.den : Int)) * ((kNum : Int) * (kDen : Int)) := by
    rw [Int.natCast_mul]; ac_rfl
  have hR : b.num * (kNum : Int) * ((a.den * kDen : Nat) : Int) =
      (b.num * (a.den : Int)) * ((kNum : Int) * (kDen : Int)) := by
    rw [Int.natCast_mul]; ac_rfl
  rw [hL, hR]
  exact Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq]
    exact ⟨Int.eq_of_mul_eq_mul_right hk, fun h => by rw [h]⟩)

end RatVal

structure PhysUnit where
  dim      : Dim
  scaleNum : Nat
  scaleDen : Nat
  num_pos  : 0 < scaleNum
  den_pos  : 0 < scaleDen
  deriving DecidableEq, Repr

namespace PhysUnit

def unitOne : PhysUnit := ⟨Dim.one, 1, 1, by omega, by omega⟩
def meter   : PhysUnit := ⟨Dim.m, 1, 1, by omega, by omega⟩
def km      : PhysUnit := ⟨Dim.m, 1000, 1, by omega, by omega⟩
def cm      : PhysUnit := ⟨Dim.m, 1, 100, by omega, by omega⟩
def mm      : PhysUnit := ⟨Dim.m, 1, 1000, by omega, by omega⟩
def second  : PhysUnit := ⟨Dim.s, 1, 1, by omega, by omega⟩
def minute  : PhysUnit := ⟨Dim.s, 60, 1, by omega, by omega⟩
def kg      : PhysUnit := ⟨Dim.kg, 1, 1, by omega, by omega⟩

def toBase (q : RatVal) (u : PhysUnit) : RatVal :=
  q.scalePos u.scaleNum u.scaleDen u.den_pos

def convertVal (q : RatVal) (src dst : PhysUnit) : RatVal :=
  ⟨q.num * ((src.scaleNum * dst.scaleDen : Nat) : Int),
   q.den * (src.scaleDen * dst.scaleNum),
   Nat.mul_pos q.den_pos (Nat.mul_pos src.den_pos dst.num_pos)⟩

theorem convertVal_self (q : RatVal) (u : PhysUnit) :
    RatVal.equiv (convertVal q u u) q := by
  unfold RatVal.equiv convertVal; simp only [Int.natCast_mul]; ac_rfl

theorem toBase_convertVal (q : RatVal) (src dst : PhysUnit) :
    RatVal.equiv (toBase (convertVal q src dst) dst) (toBase q src) := by
  unfold RatVal.equiv toBase convertVal RatVal.scalePos; simp only [Int.natCast_mul]; ac_rfl

theorem convertVal_chained (q : RatVal) (u0 u1 u2 : PhysUnit) :
    RatVal.equiv (convertVal (convertVal q u0 u1) u1 u2) (convertVal q u0 u2) := by
  unfold RatVal.equiv convertVal; simp only [Int.natCast_mul]; ac_rfl

theorem convertVal_roundtrip (q : RatVal) (u0 u1 : PhysUnit) :
    RatVal.equiv (convertVal (convertVal q u0 u1) u1 u0) q :=
  RatVal.equiv_trans (convertVal_chained q u0 u1 u0) (convertVal_self q u0)

private theorem convertVal_eq_scale_toBase (q : RatVal) (src dst : PhysUnit) :
    convertVal q src dst = (toBase q src).scalePos dst.scaleDen dst.scaleNum dst.num_pos := by
  unfold convertVal toBase RatVal.scalePos
  congr 1
  · simp only [Int.natCast_mul]; ac_rfl
  · exact (Nat.mul_assoc _ _ _).symm

theorem cmpLt_scale_invariant (q1 q2 : RatVal) (u1 u2 u : PhysUnit) :
    RatVal.ltBool (convertVal q1 u1 u) (convertVal q2 u2 u) =
    RatVal.ltBool (toBase q1 u1) (toBase q2 u2) := by
  rw [convertVal_eq_scale_toBase q1 u1 u, convertVal_eq_scale_toBase q2 u2 u]
  exact RatVal.ltBool_scale_invariant (toBase q1 u1) (toBase q2 u2)
    u.scaleDen u.scaleNum u.den_pos u.num_pos

theorem cmpEq_scale_invariant (q1 q2 : RatVal) (u1 u2 u : PhysUnit) :
    RatVal.eqBool (convertVal q1 u1 u) (convertVal q2 u2 u) =
    RatVal.eqBool (toBase q1 u1) (toBase q2 u2) := by
  rw [convertVal_eq_scale_toBase q1 u1 u, convertVal_eq_scale_toBase q2 u2 u]
  exact RatVal.eqBool_scale_invariant (toBase q1 u1) (toBase q2 u2)
    u.scaleDen u.scaleNum u.den_pos u.num_pos

end PhysUnit

/-! ## Section 2: Compound Unit Types, Lexical Scopes, and Overload Resolution -/

inductive UnitTy where
  | qty      : PhysUnit → UnitTy
  | bool     : UnitTy
  | structTy : List (String × UnitTy) → UnitTy
  | arrayTy  : UnitTy → UnitTy
  deriving Repr

mutual
  def unitTyEq : UnitTy → UnitTy → Bool
    | .qty u1, .qty u2 => decide (u1 = u2)
    | .bool, .bool => true
    | .structTy f1, .structTy f2 => fieldTysEq f1 f2
    | .arrayTy e1, .arrayTy e2 => unitTyEq e1 e2
    | _, _ => false

  def fieldTysEq : List (String × UnitTy) → List (String × UnitTy) → Bool
    | [], [] => true
    | (k1, t1) :: r1, (k2, t2) :: r2 => (k1 == k2) && unitTyEq t1 t2 && fieldTysEq r1 r2
    | _, _ => false
end

theorem unitTyEq_iff_eq : ∀ (a b : UnitTy), unitTyEq a b = true ↔ a = b := by
  intro a
  cases a with
  | qty u1 =>
    intro b; cases b <;> simp [unitTyEq]
  | bool =>
    intro b; cases b <;> simp [unitTyEq]
  | arrayTy e1 =>
    intro b
    cases b with
    | arrayTy e2 =>
      simp only [unitTyEq, UnitTy.arrayTy.injEq]
      exact unitTyEq_iff_eq e1 e2
    | qty _ | bool | structTy _ => simp [unitTyEq]
  | structTy f1 =>
    intro b
    cases b with
    | qty _ | bool | arrayTy _ => simp [unitTyEq]
    | structTy f2 =>
      simp only [unitTyEq, UnitTy.structTy.injEq]
      have hList : ∀ (l1 l2 : List (String × UnitTy)),
          (∀ p ∈ l1, ∀ q, unitTyEq p.2 q = true ↔ p.2 = q) →
          (fieldTysEq l1 l2 = true ↔ l1 = l2) := by
        intro l1
        induction l1 with
        | nil => intro l2 _; cases l2 <;> simp [fieldTysEq]
        | cons p1 r1 ihr =>
          intro l2 hall
          cases l2 with
          | nil => simp [fieldTysEq]
          | cons p2 r2 =>
            simp only [fieldTysEq, Bool.and_eq_true, beq_iff_eq]
            have hp1 := hall p1 (by simp) p2.2
            have hrest := ihr r2 (fun p hp => hall p (by simp [hp]))
            rw [hp1, hrest]
            cases p1; cases p2; simp [and_assoc]
      exact hList f1 f2 (fun p hp q => by
        have : sizeOf p.2 < 1 + sizeOf f1 := by
          have hmem := List.sizeOf_lt_of_mem hp
          have hp2 : sizeOf p.2 < sizeOf p := by cases p; simp; omega
          omega
        exact unitTyEq_iff_eq p.2 q)
termination_by a => sizeOf a

instance : BEq UnitTy := ⟨unitTyEq⟩
instance : LawfulBEq UnitTy where
  eq_of_beq {a b} h := (unitTyEq_iff_eq a b).mp h
  rfl {a} := (unitTyEq_iff_eq a a).mpr rfl

/-- Dimensional compatibility for overload-aware call-site rescaling. -/
def tyCompat : UnitTy → UnitTy → Bool
  | .qty u1, .qty u2 => decide (u1.dim = u2.dim)
  | .bool, .bool => true
  | .structTy f1, .structTy f2 => fieldTysEq f1 f2
  | .arrayTy e1, .arrayTy e2 => unitTyEq e1 e2
  | _, _ => false

def tyCompatList : List UnitTy → List UnitTy → Bool
  | [], [] => true
  | a :: as, p :: ps => tyCompat a p && tyCompatList as ps
  | _, _ => false

abbrev ScopeStack (α : Type) := List (List (String × α))
def pushScope {α : Type} (st : ScopeStack α) : ScopeStack α := [] :: st
def popScope {α : Type} : ScopeStack α → ScopeStack α
  | [] => []
  | _ :: rest => rest
def bindLocal {α : Type} (st : ScopeStack α) (x : String) (v : α) : ScopeStack α :=
  match st with
  | [] => [[(x, v)]]
  | frame :: rest => ((x, v) :: frame) :: rest
def lookupFrame {α : Type} (x : String) : List (String × α) → Option α
  | [] => none
  | (k, v) :: rest => if k == x then some v else lookupFrame x rest
def lookupScope {α : Type} (st : ScopeStack α) (x : String) : Option α :=
  match st with
  | [] => none
  | frame :: rest =>
    match lookupFrame x frame with
    | some v => some v
    | none => lookupScope rest x

theorem lookupScope_shadow_same {α : Type} (st : ScopeStack α) (x : String) (v : α) :
    lookupScope (bindLocal st x v) x = some v := by
  cases st <;> simp [bindLocal, lookupScope, lookupFrame]

theorem lookupScope_outer_visible {α : Type} (st : ScopeStack α) (x y : String) (v : α)
    (hne : y ≠ x) : lookupScope (bindLocal st y v) x = lookupScope st x := by
  have hbeq : (y == x) = false := beq_false_of_ne hne
  cases st <;> simp [bindLocal, lookupScope, lookupFrame, hbeq]

theorem popScope_bindLocal_in_pushed {α : Type} (st : ScopeStack α) (bindings : List (String × α)) :
    popScope (bindings.foldl (fun acc kv => bindLocal acc kv.1 kv.2) (pushScope st)) = st := by
  suffices ∀ (frame : List (String × α)),
      popScope (bindings.foldl (fun acc kv => bindLocal acc kv.1 kv.2) (frame :: st)) = st from
    this []
  induction bindings with
  | nil => intro _; rfl
  | cons kv rest ih => intro frame; exact ih ((kv.1, kv.2) :: frame)

/-! ## Section 3: AST, Static Propagation, and Operational Semantics -/

mutual
  inductive Expr where
    | litQty   : RatVal → PhysUnit → Expr
    | var      : String → Expr
    | block    : List Stmt → Expr → Expr
    | call     : String → List Expr → Expr
    | mkStruct : List (String × Expr) → Expr
    | fieldGet : Expr → String → Expr
    | mkArray  : List Expr → Expr
    | arrGet   : Expr → Nat → Expr
    | toUnit   : Expr → PhysUnit → Expr
    | cmpLt    : Expr → Expr → Expr
    | cmpEq    : Expr → Expr → Expr
    | cmpMin   : Expr → Expr → Expr
  inductive Stmt where
    | bind : String → Expr → Stmt
end

structure FnDecl where
  name   : String
  params : List (String × UnitTy)
  ret    : UnitTy
  body   : Expr

abbrev Program := List FnDecl

/-- Fail-closed overload resolution: succeeds iff a unique overload matches `(fname, argTys)`. -/
def resolveOverload (prog : Program) (fname : String) (argTys : List UnitTy) : Option FnDecl :=
  match prog.filter (fun fn => fn.name == fname && tyCompatList argTys (fn.params.map Prod.snd)) with
  | [fn] => some fn
  | _    => none

mutual
  def inferExpr (prog : Program) (env : ScopeStack UnitTy) : Expr → Option UnitTy
    | .litQty _ u => some (.qty u)
    | .var x => lookupScope env x
    | .block stmts tail =>
      match inferStmts prog (pushScope env) stmts with
      | some env' => inferExpr prog env' tail
      | none => none
    | .call fname args =>
      match inferExprList prog env args with
      | some argTys =>
        match resolveOverload prog fname argTys with
        | some fn => some fn.ret
        | none => none
      | none => none
    | .mkStruct fields =>
      match inferFields prog env fields with
      | some fTys => some (.structTy fTys)
      | none => none
    | .fieldGet base fname =>
      match inferExpr prog env base with
      | some (.structTy fTys) => lookupFrame fname fTys
      | _ => none
    | .mkArray elems =>
      match inferExprList prog env elems with
      | some (t :: ts) => if ts.all (fun t' => t' == t) then some (.arrayTy t) else none
      | _ => none
    | .arrGet arr _ =>
      match inferExpr prog env arr with
      | some (.arrayTy elemTy) => some elemTy
      | _ => none
    | .toUnit e target =>
      match inferExpr prog env e with
      | some (.qty src) => if src.dim == target.dim then some (.qty target) else none
      | _ => none
    | .cmpLt lhs rhs =>
      match inferExpr prog env lhs, inferExpr prog env rhs with
      | some (.qty u1), some (.qty u2) => if u1.dim == u2.dim then some .bool else none
      | _, _ => none
    | .cmpEq lhs rhs =>
      match inferExpr prog env lhs, inferExpr prog env rhs with
      | some (.qty u1), some (.qty u2) => if u1.dim == u2.dim then some .bool else none
      | _, _ => none
    | .cmpMin lhs rhs =>
      match inferExpr prog env lhs, inferExpr prog env rhs with
      | some (.qty u1), some (.qty u2) => if u1.dim == u2.dim then some (.qty u1) else none
      | _, _ => none

  def inferStmts (prog : Program) (env : ScopeStack UnitTy) : List Stmt → Option (ScopeStack UnitTy)
    | [] => some env
    | .bind x rhs :: rest =>
      match inferExpr prog env rhs with
      | some ty => inferStmts prog (bindLocal env x ty) rest
      | none => none

  def inferExprList (prog : Program) (env : ScopeStack UnitTy) : List Expr → Option (List UnitTy)
    | [] => some []
    | e :: es =>
      match inferExpr prog env e, inferExprList prog env es with
      | some t, some ts => some (t :: ts)
      | _, _ => none

  def inferFields (prog : Program) (env : ScopeStack UnitTy) :
      List (String × Expr) → Option (List (String × UnitTy))
    | [] => some []
    | (k, e) :: rest =>
      match inferExpr prog env e, inferFields prog env rest with
      | some t, some ts => some ((k, t) :: ts)
      | _, _ => none
end

inductive Val where
  | vQty    : RatVal → PhysUnit → Val
  | vBool   : Bool → Val
  | vStruct : List (String × Val) → Val
  | vArray  : List Val → UnitTy → Val

mutual
  def valTy : Val → UnitTy
    | .vQty _ u => .qty u
    | .vBool _ => .bool
    | .vStruct fs => .structTy (valFieldsTy fs)
    | .vArray _ elemTy => .arrayTy elemTy

  def valFieldsTy : List (String × Val) → List (String × UnitTy)
    | [] => []
    | (k, v) :: rest => (k, valTy v) :: valFieldsTy rest
end

inductive ValHasTy : Val → UnitTy → Prop where
  | qty (q : RatVal) (u : PhysUnit) : ValHasTy (.vQty q u) (.qty u)
  | bool (b : Bool) : ValHasTy (.vBool b) .bool
  | structNil : ValHasTy (.vStruct []) (.structTy [])
  | structCons {k : String} {v : Val} {t : UnitTy} {vs : List (String × Val)}
      {ts : List (String × UnitTy)} :
      ValHasTy v t → ValHasTy (.vStruct vs) (.structTy ts) →
      ValHasTy (.vStruct ((k, v) :: vs)) (.structTy ((k, t) :: ts))
  | array (vs : List Val) (elemTy : UnitTy) :
      (∀ v ∈ vs, ValHasTy v elemTy) → ValHasTy (.vArray vs elemTy) (.arrayTy elemTy)

theorem valTy_of_ValHasTy {v : Val} {t : UnitTy} (h : ValHasTy v t) : valTy v = t := by
  induction h with
  | qty _ _ => rfl
  | bool _ => rfl
  | structNil => rfl
  | structCons _ _ ih1 ih2 =>
    simp only [valTy, valFieldsTy, UnitTy.structTy.injEq] at ih2 ⊢
    rw [ih1, ih2]
  | array _ _ _ => rfl

def coerceVal (v : Val) (targetTy : UnitTy) : Option Val :=
  match v, targetTy with
  | .vQty q src, .qty dst =>
    if src.dim == dst.dim then some (.vQty (PhysUnit.convertVal q src dst) dst) else none
  | .vBool b, .bool => some (.vBool b)
  | .vStruct fs, .structTy fTys =>
    if fieldTysEq (valFieldsTy fs) fTys then some (.vStruct fs) else none
  | .vArray vs elemTy, .arrayTy tElem =>
    if elemTy == tElem then some (.vArray vs elemTy) else none
  | _, _ => none

def coerceArgs : List Val → List (String × UnitTy) → Option (List (String × Val))
  | [], [] => some []
  | v :: vs, (pName, pTy) :: ps =>
    match coerceVal v pTy, coerceArgs vs ps with
    | some v', some rest => some ((pName, v') :: rest)
    | _, _ => none
  | _, _ => none

def evalStmtsWith (evalFn : ScopeStack Val → Expr → Option Val)
    (st : ScopeStack Val) : List Stmt → Option (ScopeStack Val)
  | [] => some st
  | .bind x rhs :: rest =>
    match evalFn st rhs with
    | some v => evalStmtsWith evalFn (bindLocal st x v) rest
    | none => none

def evalListWith (evalFn : Expr → Option Val) : List Expr → Option (List Val)
  | [] => some []
  | a :: as =>
    match evalFn a, evalListWith evalFn as with
    | some v, some vs => some (v :: vs)
    | _, _ => none

def evalFieldsWith (evalFn : Expr → Option Val) :
    List (String × Expr) → Option (List (String × Val))
  | [] => some []
  | (k, fe) :: rest =>
    match evalFn fe, evalFieldsWith evalFn rest with
    | some v, some vs => some ((k, v) :: vs)
    | _, _ => none

/-- Fuel-indexed big-step evaluator with lexical block scoping and dimensional conversion. -/
def evalExpr : Nat → Program → ScopeStack Val → Expr → Option Val
  | 0, _, _, _ => none
  | fuel' + 1, prog, env, e =>
    match e with
    | .litQty q u => some (.vQty q u)
    | .var x => lookupScope env x
    | .block stmts tail =>
      match evalStmtsWith (evalExpr fuel' prog) (pushScope env) stmts with
      | some env' => evalExpr fuel' prog env' tail
      | none => none
    | .call fname args =>
      match evalListWith (evalExpr fuel' prog env) args with
      | some argVals =>
        match resolveOverload prog fname (argVals.map valTy) with
        | some fn =>
          match coerceArgs argVals fn.params with
          | some boundFrame => evalExpr fuel' prog [boundFrame] fn.body
          | none => none
        | none => none
      | none => none
    | .mkStruct fields =>
      match evalFieldsWith (evalExpr fuel' prog env) fields with
      | some fVals => some (.vStruct fVals)
      | none => none
    | .fieldGet base fname =>
      match evalExpr fuel' prog env base with
      | some (.vStruct fVals) => lookupFrame fname fVals
      | _ => none
    | .mkArray elems =>
      match evalListWith (evalExpr fuel' prog env) elems with
      | some (v :: vs) =>
        let t := valTy v
        if vs.all (fun v' => valTy v' == t) then some (.vArray (v :: vs) t) else none
      | _ => none
    | .arrGet arr idx =>
      match evalExpr fuel' prog env arr with
      | some (.vArray vs _) => vs[idx]?
      | _ => none
    | .toUnit inner target =>
      match evalExpr fuel' prog env inner with
      | some (.vQty q src) =>
        if src.dim == target.dim then some (.vQty (PhysUnit.convertVal q src target) target)
        else none
      | _ => none
    | .cmpLt lhs rhs =>
      match evalExpr fuel' prog env lhs, evalExpr fuel' prog env rhs with
      | some (.vQty q1 u1), some (.vQty q2 u2) =>
        if u1.dim == u2.dim then
          some (.vBool (RatVal.ltBool (PhysUnit.toBase q1 u1) (PhysUnit.toBase q2 u2)))
        else none
      | _, _ => none
    | .cmpEq lhs rhs =>
      match evalExpr fuel' prog env lhs, evalExpr fuel' prog env rhs with
      | some (.vQty q1 u1), some (.vQty q2 u2) =>
        if u1.dim == u2.dim then
          some (.vBool (RatVal.eqBool (PhysUnit.toBase q1 u1) (PhysUnit.toBase q2 u2)))
        else none
      | _, _ => none
    | .cmpMin lhs rhs =>
      match evalExpr fuel' prog env lhs, evalExpr fuel' prog env rhs with
      | some (.vQty q1 u1), some (.vQty q2 u2) =>
        if u1.dim == u2.dim then
          if RatVal.leBool (PhysUnit.toBase q1 u1) (PhysUnit.toBase q2 u2) then
            some (.vQty q1 u1)
          else some (.vQty (PhysUnit.convertVal q2 u2 u1) u1)
        else none
      | _, _ => none

/-! ## Section 4: Environment Agreement & Main Soundness Theorem -/

inductive FrameAgrees : List (String × Val) → List (String × UnitTy) → Prop where
  | nil : FrameAgrees [] []
  | cons {k : String} {v : Val} {t : UnitTy} {vs : List (String × Val)}
      {ts : List (String × UnitTy)} :
      ValHasTy v t → FrameAgrees vs ts → FrameAgrees ((k, v) :: vs) ((k, t) :: ts)

inductive EnvAgrees : ScopeStack Val → ScopeStack UnitTy → Prop where
  | nil : EnvAgrees [] []
  | cons {fv : List (String × Val)} {ft : List (String × UnitTy)}
      {rv : ScopeStack Val} {rt : ScopeStack UnitTy} :
      FrameAgrees fv ft → EnvAgrees rv rt → EnvAgrees (fv :: rv) (ft :: rt)

inductive ValsHasTys : List Val → List UnitTy → Prop where
  | nil : ValsHasTys [] []
  | cons {v : Val} {t : UnitTy} {vs : List Val} {ts : List UnitTy} :
      ValHasTy v t → ValsHasTys vs ts → ValsHasTys (v :: vs) (t :: ts)

theorem lookupFrame_agrees {fv : List (String × Val)} {ft : List (String × UnitTy)}
    (h : FrameAgrees fv ft) (x : String) :
    (lookupFrame x fv = none ∧ lookupFrame x ft = none) ∨
    (∃ v t, lookupFrame x fv = some v ∧ lookupFrame x ft = some t ∧ ValHasTy v t) := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons k v t _ _ hvt _ ih =>
    simp only [lookupFrame]
    by_cases hk : (k == x) = true
    · simp only [hk, ↓reduceIte]; exact Or.inr ⟨v, t, rfl, rfl, hvt⟩
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]; exact ih

theorem lookupScope_agrees {dv : ScopeStack Val} {st : ScopeStack UnitTy}
    (h : EnvAgrees dv st) (x : String) {v : Val} {t : UnitTy}
    (hd : lookupScope dv x = some v) (hs : lookupScope st x = some t) : ValHasTy v t := by
  induction h with
  | nil => simp [lookupScope] at hd
  | cons hf _ ih =>
    simp only [lookupScope] at hd hs
    rcases lookupFrame_agrees hf x with ⟨hnv, hnt⟩ | ⟨_, _, hsv, hst, hvt⟩
    · rw [hnv] at hd; rw [hnt] at hs; exact ih hd hs
    · rw [hsv] at hd; rw [hst] at hs; cases hd; cases hs; exact hvt

theorem bindLocal_agrees {dv : ScopeStack Val} {st : ScopeStack UnitTy}
    (h : EnvAgrees dv st) (x : String) {v : Val} {t : UnitTy} (hvt : ValHasTy v t) :
    EnvAgrees (bindLocal dv x v) (bindLocal st x t) := by
  cases h with
  | nil => exact .cons (.cons hvt .nil) .nil
  | cons hf hr => exact .cons (.cons hvt hf) hr

theorem lookupStructField_sound {vs : List (String × Val)} {ts : List (String × UnitTy)}
    (h : ValHasTy (.vStruct vs) (.structTy ts)) (fname : String) {v : Val} {t : UnitTy}
    (hv : lookupFrame fname vs = some v) (ht : lookupFrame fname ts = some t) : ValHasTy v t := by
  induction vs generalizing ts with
  | nil => cases h; simp [lookupFrame] at hv
  | cons kv rest ih =>
    cases h with
    | @structCons k _ _ _ _ hvt hs =>
      simp only [lookupFrame] at hv ht
      by_cases hk : (k == fname) = true
      · simp only [hk, ↓reduceIte] at hv ht; cases hv; cases ht; exact hvt
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hv ht; exact ih hs hv ht

theorem coerceVal_sound {v : Val} {tArg tParam : UnitTy} {v' : Val}
    (hv : ValHasTy v tArg) (hc : coerceVal v tParam = some v') : ValHasTy v' tParam := by
  cases hv with
  | qty _ _ =>
    cases tParam <;> simp [coerceVal] at hc
    cases hc.2; exact .qty _ _
  | bool b =>
    cases tParam <;> simp [coerceVal] at hc
    cases hc; exact .bool b
  | structNil =>
    cases tParam <;> simp [coerceVal] at hc
    rename_i fTys
    have hEq : UnitTy.structTy [] = UnitTy.structTy fTys :=
      (unitTyEq_iff_eq (.structTy []) (.structTy fTys)).mp hc.1
    cases hEq; cases hc.2; exact .structNil
  | @structCons k v0 t0 vs0 ts0 h0 hs0 =>
    cases tParam <;> simp [coerceVal] at hc
    rename_i fTys
    have hty := valTy_of_ValHasTy (@ValHasTy.structCons k v0 t0 vs0 ts0 h0 hs0)
    have hEq : UnitTy.structTy (valFieldsTy ((k, v0) :: vs0)) = UnitTy.structTy fTys :=
      (unitTyEq_iff_eq _ _).mp hc.1
    have hty' : UnitTy.structTy (valFieldsTy ((k, v0) :: vs0)) = UnitTy.structTy ((k, t0) :: ts0) :=
      hty
    rw [hty'] at hEq; cases hEq; cases hc.2; exact .structCons h0 hs0
  | array vs elemTy hall =>
    cases tParam <;> simp [coerceVal] at hc
    cases hc.1; cases hc.2; exact .array vs elemTy hall

theorem coerceArgs_sound {vs : List Val} {argTys : List UnitTy}
    {params : List (String × UnitTy)} {frame : List (String × Val)}
    (hvs : ValsHasTys vs argTys) (hc : coerceArgs vs params = some frame) :
    FrameAgrees frame params := by
  induction hvs generalizing params frame with
  | nil =>
    cases params <;> simp [coerceArgs] at hc
    cases hc; exact .nil
  | @cons v _ vs _ hvt _ ih =>
    cases params with
    | nil => simp [coerceArgs] at hc
    | cons p ps =>
      simp only [coerceArgs] at hc
      cases h1 : coerceVal v p.2 with
      | none => simp [h1] at hc
      | some v' =>
        cases h2 : coerceArgs vs ps with
        | none => simp [h1, h2] at hc
        | some rest =>
          simp [h1, h2] at hc; cases hc
          exact .cons (coerceVal_sound hvt h1) (ih h2)

theorem map_valTy_of_ValsHasTys {vs : List Val} {ts : List UnitTy}
    (h : ValsHasTys vs ts) : vs.map valTy = ts := by
  induction h with
  | nil => rfl
  | cons hvt _ ih => simp [valTy_of_ValHasTy hvt, ih]

def ProgWellTyped (prog : Program) : Prop :=
  ∀ fn ∈ prog, inferExpr prog [fn.params] fn.body = some fn.ret

theorem resolveOverload_mem {prog : Program} {fname : String} {argTys : List UnitTy} {fn : FnDecl}
    (h : resolveOverload prog fname argTys = some fn) : fn ∈ prog := by
  unfold resolveOverload at h
  cases hf : prog.filter (fun f => f.name == fname && tyCompatList argTys (f.params.map Prod.snd)) with
  | nil => simp [hf] at h
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [hf, Option.some.injEq] at h; subst h
      have hmem : x ∈ prog.filter (fun f =>
          f.name == fname && tyCompatList argTys (f.params.map Prod.snd)) := by rw [hf]; simp
      exact (List.mem_filter.mp hmem).1
    | cons _ _ => simp [hf] at h

/-- Main Soundness Theorem: every well-typed expression evaluates to a value whose
    physical unit and compound type match the statically propagated `UnitTy`. -/
theorem evalExpr_sound (fuel : Nat) (prog : Program) (hProg : ProgWellTyped prog) :
    ∀ {dv : ScopeStack Val} {st : ScopeStack UnitTy} {e : Expr} {t : UnitTy} {v : Val},
      EnvAgrees dv st → inferExpr prog st e = some t → evalExpr fuel prog dv e = some v →
      ValHasTy v t := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ hev; simp [evalExpr] at hev
  | succ fuel' ih =>
    intro dv st e t v hEnv hInf hEv
    cases e with
    | litQty q u =>
      simp [inferExpr] at hInf; simp [evalExpr] at hEv; cases hInf; cases hEv; exact .qty q u
    | var x =>
      simp [inferExpr] at hInf; simp [evalExpr] at hEv; exact lookupScope_agrees hEnv x hEv hInf
    | block stmts tail =>
      simp only [inferExpr] at hInf; simp only [evalExpr] at hEv
      cases hsInf : inferStmts prog (pushScope st) stmts with
      | none => simp [hsInf] at hInf
      | some st' =>
        simp only [hsInf] at hInf
        cases hsEv : evalStmtsWith (evalExpr fuel' prog) (pushScope dv) stmts with
        | none => simp [hsEv] at hEv
        | some dv' =>
          simp only [hsEv] at hEv
          have hStmts : ∀ (ss : List Stmt) (d0 : ScopeStack Val) (s0 : ScopeStack UnitTy)
              (d1 : ScopeStack Val) (s1 : ScopeStack UnitTy),
              EnvAgrees d0 s0 → inferStmts prog s0 ss = some s1 →
              evalStmtsWith (evalExpr fuel' prog) d0 ss = some d1 → EnvAgrees d1 s1 := by
            intro ss
            induction ss with
            | nil =>
              intro d0 s0 d1 s1 h0 hi he
              simp [inferStmts] at hi; simp [evalStmtsWith] at he; cases hi; cases he; exact h0
            | cons stmt rest ihr =>
              intro d0 s0 d1 s1 h0 hi he
              cases stmt with
              | bind x rhs =>
                simp only [inferStmts] at hi; simp only [evalStmtsWith] at he
                cases hri : inferExpr prog s0 rhs with
                | none => simp [hri] at hi
                | some tr =>
                  simp only [hri] at hi
                  cases hre : evalExpr fuel' prog d0 rhs with
                  | none => simp [hre] at he
                  | some vr =>
                    simp only [hre] at he
                    exact ihr _ _ _ _ (bindLocal_agrees h0 x (ih h0 hri hre)) hi he
          exact ih (hStmts stmts _ _ dv' st' (.cons .nil hEnv) hsInf hsEv) hInf hEv
    | call fname args =>
      simp only [inferExpr] at hInf; simp only [evalExpr] at hEv
      cases hli : inferExprList prog st args with
      | none => simp [hli] at hInf
      | some argTys =>
        simp only [hli] at hInf
        cases hle : evalListWith (evalExpr fuel' prog dv) args with
        | none => simp [hle] at hEv
        | some argVals =>
          simp only [hle] at hEv
          have hList : ∀ (es : List Expr) (vs : List Val) (ts : List UnitTy),
              inferExprList prog st es = some ts →
              evalListWith (evalExpr fuel' prog dv) es = some vs → ValsHasTys vs ts := by
            intro es
            induction es with
            | nil =>
              intro vs ts hi he
              simp [inferExprList] at hi; simp [evalListWith] at he; cases hi; cases he; exact .nil
            | cons a as iha =>
              intro vs ts hi he
              simp only [inferExprList] at hi; simp only [evalListWith] at he
              cases hai : inferExpr prog st a with
              | none => simp [hai] at hi
              | some ta =>
                cases hasi : inferExprList prog st as with
                | none => simp [hai, hasi] at hi
                | some tas =>
                  simp [hai, hasi] at hi; cases hi
                  cases hae : evalExpr fuel' prog dv a with
                  | none => simp [hae] at he
                  | some va =>
                    cases hase : evalListWith (evalExpr fuel' prog dv) as with
                    | none => simp [hae, hase] at he
                    | some vas =>
                      simp [hae, hase] at he; cases he
                      exact .cons (ih hEnv hai hae) (iha _ _ hasi hase)
          have hForall := hList args argVals argTys hli hle
          rw [map_valTy_of_ValsHasTys hForall] at hEv
          cases hRes : resolveOverload prog fname argTys with
          | none => simp [hRes] at hInf
          | some fn =>
            simp only [hRes, Option.some.injEq] at hInf; simp only [hRes] at hEv
            cases hCo : coerceArgs argVals fn.params with
            | none => simp [hCo] at hEv
            | some boundFrame =>
              simp only [hCo] at hEv; rw [← hInf]
              exact ih (.cons (coerceArgs_sound hForall hCo) .nil)
                (hProg fn (resolveOverload_mem hRes)) hEv
    | mkStruct fields =>
      simp only [inferExpr] at hInf; simp only [evalExpr] at hEv
      cases hfi : inferFields prog st fields with
      | none => simp [hfi] at hInf
      | some fTys =>
        simp only [hfi, Option.some.injEq] at hInf; subst hInf
        cases hfe : evalFieldsWith (evalExpr fuel' prog dv) fields with
        | none => simp [hfe] at hEv
        | some fVals =>
          simp only [hfe, Option.some.injEq] at hEv; subst hEv
          have hFields : ∀ (fs : List (String × Expr)) (vs : List (String × Val))
              (ts : List (String × UnitTy)),
              inferFields prog st fs = some ts →
              evalFieldsWith (evalExpr fuel' prog dv) fs = some vs →
              ValHasTy (.vStruct vs) (.structTy ts) := by
            intro fs
            induction fs with
            | nil =>
              intro vs ts hi he
              simp [inferFields] at hi; simp [evalFieldsWith] at he
              cases hi; cases he; exact .structNil
            | cons kv rest ihr =>
              intro vs ts hi he
              simp only [inferFields] at hi; simp only [evalFieldsWith] at he
              cases hki : inferExpr prog st kv.2 with
              | none => simp [hki] at hi
              | some tk =>
                cases hri : inferFields prog st rest with
                | none => simp [hki, hri] at hi
                | some tr =>
                  simp [hki, hri] at hi; cases hi
                  cases hke : evalExpr fuel' prog dv kv.2 with
                  | none => simp [hke] at he
                  | some vk =>
                    cases hre : evalFieldsWith (evalExpr fuel' prog dv) rest with
                    | none => simp [hke, hre] at he
                    | some vr =>
                      simp [hke, hre] at he; cases he
                      exact .structCons (ih hEnv hki hke) (ihr _ _ hri hre)
          exact hFields fields fVals fTys hfi hfe
    | fieldGet base fname =>
      simp only [inferExpr] at hInf; simp only [evalExpr] at hEv
      cases hbi : inferExpr prog st base with
      | none => simp [hbi] at hInf
      | some bt =>
        cases bt with
        | qty _ | bool | arrayTy _ => simp [hbi] at hInf
        | structTy fTys =>
          simp only [hbi] at hInf
          cases hbe : evalExpr fuel' prog dv base with
          | none => simp [hbe] at hEv
          | some bv =>
            cases bv with
            | vQty _ _ | vBool _ | vArray _ _ => simp [hbe] at hEv
            | vStruct fVals =>
              simp only [hbe] at hEv
              exact lookupStructField_sound (ih hEnv hbi hbe) fname hEv hInf
    | mkArray elems =>
      simp only [inferExpr] at hInf; simp only [evalExpr] at hEv
      cases hli : inferExprList prog st elems with
      | none => simp [hli] at hInf
      | some ts =>
        cases ts with
        | nil => simp [hli] at hInf
        | cons t0 trest =>
          simp only [hli] at hInf
          split at hInf
          · rename_i hallT
            simp only [Option.some.injEq] at hInf; subst hInf
            cases hle : evalListWith (evalExpr fuel' prog dv) elems with
            | none => simp [hle] at hEv
            | some vs =>
              cases vs with
              | nil => simp [hle] at hEv
              | cons v0 vrest =>
                simp only [hle] at hEv
                split at hEv
                · simp only [Option.some.injEq] at hEv; subst hEv
                  have hList : ∀ (es : List Expr) (vs' : List Val) (ts' : List UnitTy),
                      inferExprList prog st es = some ts' →
                      evalListWith (evalExpr fuel' prog dv) es = some vs' → ValsHasTys vs' ts' := by
                    intro es
                    induction es with
                    | nil =>
                      intro vs' ts' hi he
                      simp [inferExprList] at hi; simp [evalListWith] at he
                      cases hi; cases he; exact .nil
                    | cons a as iha =>
                      intro vs' ts' hi he
                      simp only [inferExprList] at hi; simp only [evalListWith] at he
                      cases hai : inferExpr prog st a with
                      | none => simp [hai] at hi
                      | some ta =>
                        cases hasi : inferExprList prog st as with
                        | none => simp [hai, hasi] at hi
                        | some tas =>
                          simp [hai, hasi] at hi; cases hi
                          cases hae : evalExpr fuel' prog dv a with
                          | none => simp [hae] at he
                          | some va =>
                            cases hase : evalListWith (evalExpr fuel' prog dv) as with
                            | none => simp [hae, hase] at he
                            | some vas =>
                              simp [hae, hase] at he; cases he
                              exact .cons (ih hEnv hai hae) (iha _ _ hasi hase)
                  cases hList elems (v0 :: vrest) (t0 :: trest) hli hle with
                  | cons hv0 hrest =>
                    rw [valTy_of_ValHasTy hv0]
                    refine .array (v0 :: vrest) t0 fun w hw => ?_
                    cases List.mem_cons.mp hw with
                    | inl heq => subst heq; exact hv0
                    | inr hmem =>
                      have hAll : ∀ {l1 : List Val} {l2 : List UnitTy},
                          ValsHasTys l1 l2 → l2.all (fun t' => t' == t0) = true →
                          ∀ x ∈ l1, ValHasTy x t0 := by
                        intro l1 l2 hf2 hal x hx
                        induction hf2 with
                        | nil => cases hx
                        | cons hxy _ ihr =>
                          simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hal
                          cases List.mem_cons.mp hx with
                          | inl heqx => subst heqx; rw [← hal.1]; exact hxy
                          | inr hxr => exact ihr hal.2 hxr
                      exact hAll hrest hallT w hmem
                · cases hEv
          · cases hInf
    | arrGet arr idx =>
      simp only [inferExpr] at hInf; simp only [evalExpr] at hEv
      cases hai : inferExpr prog st arr with
      | none => simp [hai] at hInf
      | some aty =>
        cases aty with
        | qty _ | bool | structTy _ => simp [hai] at hInf
        | arrayTy elemTy =>
          simp only [hai, Option.some.injEq] at hInf; subst hInf
          cases hae : evalExpr fuel' prog dv arr with
          | none => simp [hae] at hEv
          | some av =>
            cases av with
            | vQty _ _ | vBool _ | vStruct _ => simp [hae] at hEv
            | vArray vs _ =>
              simp only [hae] at hEv
              cases ih hEnv hai hae with
              | array _ _ hall => exact hall v (List.mem_of_getElem? hEv)
    | toUnit inner target =>
      simp only [inferExpr] at hInf; simp only [evalExpr] at hEv
      cases hii : inferExpr prog st inner with
      | none => simp [hii] at hInf
      | some ti =>
        cases ti with
        | bool | structTy _ | arrayTy _ => simp [hii] at hInf
        | qty src =>
          simp only [hii] at hInf; split at hInf
          · simp only [Option.some.injEq] at hInf; subst hInf
            cases hie : evalExpr fuel' prog dv inner with
            | none => simp [hie] at hEv
            | some vi =>
              cases vi with
              | vBool _ | vStruct _ | vArray _ _ => simp [hie] at hEv
              | vQty q src' =>
                simp only [hie] at hEv; split at hEv
                · simp only [Option.some.injEq] at hEv; subst hEv; exact .qty _ target
                · cases hEv
          · cases hInf
    | cmpLt lhs rhs =>
      simp only [inferExpr] at hInf; simp only [evalExpr] at hEv
      cases h1 : inferExpr prog st lhs with
      | none => simp [h1] at hInf
      | some t1 =>
        cases t1 with
        | bool | structTy _ | arrayTy _ => simp [h1] at hInf
        | qty u1 =>
          cases h2 : inferExpr prog st rhs with
          | none => simp [h1, h2] at hInf
          | some t2 =>
            cases t2 with
            | bool | structTy _ | arrayTy _ => simp [h1, h2] at hInf
            | qty u2 =>
              simp only [h1, h2] at hInf; split at hInf
              · simp only [Option.some.injEq] at hInf; subst hInf
                cases he1 : evalExpr fuel' prog dv lhs with
                | none => simp [he1] at hEv
                | some v1 =>
                  cases v1 with
                  | vBool _ | vStruct _ | vArray _ _ => simp [he1] at hEv
                  | vQty _ _ =>
                    cases he2 : evalExpr fuel' prog dv rhs with
                    | none => simp [he1, he2] at hEv
                    | some v2 =>
                      cases v2 with
                      | vBool _ | vStruct _ | vArray _ _ => simp [he1, he2] at hEv
                      | vQty _ _ =>
                        simp only [he1, he2] at hEv; split at hEv
                        · simp only [Option.some.injEq] at hEv; subst hEv; exact .bool _
                        · cases hEv
              · cases hInf
    | cmpEq lhs rhs =>
      simp only [inferExpr] at hInf; simp only [evalExpr] at hEv
      cases h1 : inferExpr prog st lhs with
      | none => simp [h1] at hInf
      | some t1 =>
        cases t1 with
        | bool | structTy _ | arrayTy _ => simp [h1] at hInf
        | qty u1 =>
          cases h2 : inferExpr prog st rhs with
          | none => simp [h1, h2] at hInf
          | some t2 =>
            cases t2 with
            | bool | structTy _ | arrayTy _ => simp [h1, h2] at hInf
            | qty u2 =>
              simp only [h1, h2] at hInf; split at hInf
              · simp only [Option.some.injEq] at hInf; subst hInf
                cases he1 : evalExpr fuel' prog dv lhs with
                | none => simp [he1] at hEv
                | some v1 =>
                  cases v1 with
                  | vBool _ | vStruct _ | vArray _ _ => simp [he1] at hEv
                  | vQty _ _ =>
                    cases he2 : evalExpr fuel' prog dv rhs with
                    | none => simp [he1, he2] at hEv
                    | some v2 =>
                      cases v2 with
                      | vBool _ | vStruct _ | vArray _ _ => simp [he1, he2] at hEv
                      | vQty _ _ =>
                        simp only [he1, he2] at hEv; split at hEv
                        · simp only [Option.some.injEq] at hEv; subst hEv; exact .bool _
                        · cases hEv
              · cases hInf
    | cmpMin lhs rhs =>
      simp only [inferExpr] at hInf; simp only [evalExpr] at hEv
      cases h1 : inferExpr prog st lhs with
      | none => simp [h1] at hInf
      | some t1 =>
        cases t1 with
        | bool | structTy _ | arrayTy _ => simp [h1] at hInf
        | qty u1 =>
          cases h2 : inferExpr prog st rhs with
          | none => simp [h1, h2] at hInf
          | some t2 =>
            cases t2 with
            | bool | structTy _ | arrayTy _ => simp [h1, h2] at hInf
            | qty u2 =>
              simp only [h1, h2] at hInf; split at hInf
              · simp only [Option.some.injEq] at hInf; subst hInf
                cases he1 : evalExpr fuel' prog dv lhs with
                | none => simp [he1] at hEv
                | some v1 =>
                  cases v1 with
                  | vBool _ | vStruct _ | vArray _ _ => simp [he1] at hEv
                  | vQty q1 u1' =>
                    have hu1 : u1' = u1 := by cases ih hEnv h1 he1; rfl
                    subst hu1
                    cases he2 : evalExpr fuel' prog dv rhs with
                    | none => simp [he1, he2] at hEv
                    | some v2 =>
                      cases v2 with
                      | vBool _ | vStruct _ | vArray _ _ => simp [he1, he2] at hEv
                      | vQty q2 u2' =>
                        simp only [he1, he2] at hEv; split at hEv
                        · split at hEv
                          · simp only [Option.some.injEq] at hEv; subst hEv; exact .qty _ _
                          · simp only [Option.some.injEq] at hEv; subst hEv; exact .qty _ _
                        · cases hEv
              · cases hInf

/-! ## Section 5: Chained `.to(u1).to(u2)` & Block-Shadowing Invariance -/

/-- Chained `.to(u1).to(u2)` is rationally equivalent to direct `.to(u2)` and conserves SI base value. -/
theorem chained_to_sound {fuel : Nat} {prog : Program} {dv : ScopeStack Val}
    {e : Expr} {q0 : RatVal} {u0 u1 u2 : PhysUnit}
    (hDim1 : u0.dim = u1.dim) (hDim2 : u1.dim = u2.dim)
    (he : evalExpr fuel prog dv e = some (.vQty q0 u0)) :
    ∃ qChain qDirect,
      evalExpr (fuel + 2) prog dv (.toUnit (.toUnit e u1) u2) = some (.vQty qChain u2) ∧
      evalExpr (fuel + 1) prog dv (.toUnit e u2) = some (.vQty qDirect u2) ∧
      RatVal.equiv qChain qDirect ∧
      RatVal.equiv (PhysUnit.toBase qChain u2) (PhysUnit.toBase q0 u0) := by
  have h1 : evalExpr (fuel + 1) prog dv (.toUnit e u1) =
      some (.vQty (PhysUnit.convertVal q0 u0 u1) u1) := by simp [evalExpr, he, hDim1]
  have h2 : evalExpr (fuel + 2) prog dv (.toUnit (.toUnit e u1) u2) =
      some (.vQty (PhysUnit.convertVal (PhysUnit.convertVal q0 u0 u1) u1 u2) u2) := by
    change (match evalExpr (fuel + 1) prog dv (.toUnit e u1) with
      | some (Val.vQty q src) =>
        if src.dim == u2.dim then some (Val.vQty (PhysUnit.convertVal q src u2) u2) else none
      | _ => none) = _
    rw [h1]
    simp [hDim2]
  have hDir : evalExpr (fuel + 1) prog dv (.toUnit e u2) =
      some (.vQty (PhysUnit.convertVal q0 u0 u2) u2) := by
    simp [evalExpr, he, hDim1.trans hDim2]
  refine ⟨_, _, h2, hDir, PhysUnit.convertVal_chained q0 u0 u1 u2, ?_⟩
  exact RatVal.equiv_trans (PhysUnit.toBase_convertVal _ u1 u2) (PhysUnit.toBase_convertVal q0 u0 u1)

/-- Block-shadowing invariance: inner block shadowing `x` with `uInner` yields `uInner` inside
    while leaving the enclosing outer scope's binding `x : uOuter` strictly unchanged. -/
theorem block_shadowing_invariance (prog : Program) (outer : ScopeStack UnitTy)
    (x : String) (uOuter uInner : PhysUnit) (qInner : RatVal)
    (hOuter : lookupScope outer x = some (.qty uOuter)) :
    inferExpr prog outer (.block [.bind x (.litQty qInner uInner)] (.var x)) = some (.qty uInner) ∧
    inferExpr prog outer (.var x) = some (.qty uOuter) :=
  ⟨by simp [inferExpr, inferStmts, pushScope, bindLocal, lookupScope, lookupFrame], hOuter⟩

/-- `min(lhs, rhs)` preserves `lhs`'s unit `u1` and yields a quantity whose SI base value
    equals the minimum of the two operands' SI base values. -/
theorem cmpMin_base_sound {fuel : Nat} {prog : Program} {dv : ScopeStack Val}
    {lhs rhs : Expr} {q1 q2 : RatVal} {u1 u2 : PhysUnit}
    (hDim : u1.dim = u2.dim)
    (h1 : evalExpr fuel prog dv lhs = some (.vQty q1 u1))
    (h2 : evalExpr fuel prog dv rhs = some (.vQty q2 u2)) :
    ∃ qRes,
      evalExpr (fuel + 1) prog dv (.cmpMin lhs rhs) = some (.vQty qRes u1) ∧
      RatVal.equiv (PhysUnit.toBase qRes u1)
        (if RatVal.leBool (PhysUnit.toBase q1 u1) (PhysUnit.toBase q2 u2)
         then PhysUnit.toBase q1 u1 else PhysUnit.toBase q2 u2) := by
  by_cases hle : RatVal.leBool (PhysUnit.toBase q1 u1) (PhysUnit.toBase q2 u2) = true
  · refine ⟨q1, ?_, ?_⟩
    · simp [evalExpr, h1, h2, hDim, hle]
    · simp [hle]; exact RatVal.equiv_refl _
  · have hleF : RatVal.leBool (PhysUnit.toBase q1 u1) (PhysUnit.toBase q2 u2) = false :=
      Bool.eq_false_iff.mpr hle
    refine ⟨PhysUnit.convertVal q2 u2 u1, ?_, ?_⟩
    · simp [evalExpr, h1, h2, hDim, hleF]
    · simp [hleF]; exact PhysUnit.toBase_convertVal q2 u2 u1

/-- End-to-end positive witness: overloaded call (`norm(m)` vs `norm(s)`) with `km -> m`
    call-site rescaling, struct field + array indexing, chained `.to(cm).to(mm)`, block
    shadowing of `x : m` by `x : s`, and cross-unit `min(3 km, 1500 m)`. -/
theorem pos_e2e_scoped_overload_chained_cmp_sound :
    let fnLen : FnDecl := ⟨"norm", [("d", .qty PhysUnit.meter)], .qty PhysUnit.meter, .var "d"⟩
    let fnTim : FnDecl := ⟨"norm", [("t", .qty PhysUnit.second)], .qty PhysUnit.second, .var "t"⟩
    let prog : Program := [fnLen, fnTim]
    let outer : ScopeStack UnitTy := [[("x", .qty PhysUnit.meter)]]
    let exprCall : Expr := .call "norm" [.litQty (RatVal.ofInt 2) PhysUnit.km]
    let exprStruct : Expr := .fieldGet (.mkStruct [("d", exprCall), ("t", .litQty (RatVal.ofInt 5) PhysUnit.second)]) "d"
    let exprArr : Expr := .arrGet (.mkArray [exprStruct, .litQty (RatVal.ofInt 500) PhysUnit.meter]) 0
    let exprChain : Expr := .toUnit (.toUnit exprArr PhysUnit.cm) PhysUnit.mm
    let exprMin : Expr := .cmpMin (.litQty (RatVal.ofInt 3) PhysUnit.km) (.litQty (RatVal.ofInt 1500) PhysUnit.meter)
    inferExpr prog outer exprChain = some (.qty PhysUnit.mm) ∧
    inferExpr prog outer exprMin = some (.qty PhysUnit.km) ∧
    inferExpr prog outer (.block [.bind "x" (.litQty (RatVal.ofInt 9) PhysUnit.second)] (.var "x"))
      = some (.qty PhysUnit.second) ∧
    inferExpr prog outer (.var "x") = some (.qty PhysUnit.meter) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Section 6: Negative-Control Counterexample Theorems -/

/-- Neg 1: Cross-dimension `.to(s)` on a `meter` quantity is rejected statically and dynamically. -/
theorem neg_cross_dim_to_rejected :
    inferExpr [] [] (.toUnit (.litQty (RatVal.ofInt 5) PhysUnit.meter) PhysUnit.second) = none ∧
    evalExpr 4 [] [] (.toUnit (.litQty (RatVal.ofInt 5) PhysUnit.meter) PhysUnit.second) = none := by
  exact ⟨rfl, rfl⟩

/-- Neg 2: Cross-dimension comparisons (`<`, `==`, `min`) between `meter` and `second` are rejected. -/
theorem neg_cross_dim_cmp_rejected :
    inferExpr [] [] (.cmpLt (.litQty (RatVal.ofInt 5) PhysUnit.meter)
                            (.litQty (RatVal.ofInt 5) PhysUnit.second)) = none ∧
    inferExpr [] [] (.cmpEq (.litQty (RatVal.ofInt 5) PhysUnit.meter)
                            (.litQty (RatVal.ofInt 5) PhysUnit.second)) = none ∧
    inferExpr [] [] (.cmpMin (.litQty (RatVal.ofInt 5) PhysUnit.meter)
                             (.litQty (RatVal.ofInt 5) PhysUnit.second)) = none := by
  exact ⟨rfl, rfl, rfl⟩

/-- Neg 3: Ambiguous overloads sharing the same dimension (`f(m)` and `f(km)`) fail closed. -/
theorem neg_ambiguous_overload_rejected :
    let fnM  : FnDecl := ⟨"norm", [("x", .qty PhysUnit.meter)], .qty PhysUnit.meter, .var "x"⟩
    let fnKm : FnDecl := ⟨"norm", [("x", .qty PhysUnit.km)], .qty PhysUnit.km, .var "x"⟩
    resolveOverload [fnM, fnKm] "norm" [.qty PhysUnit.cm] = none := rfl

/-- Neg 4: Heterogeneous arrays mixing incompatible units (`meter` and `second`) are rejected. -/
theorem neg_heterogeneous_array_rejected :
    inferExpr [] [] (.mkArray [.litQty (RatVal.ofInt 1) PhysUnit.meter,
                               .litQty (RatVal.ofInt 2) PhysUnit.second]) = none := rfl

/-- Neg 5: A naive flat environment (without `pushScope`/`popScope`) corrupts outer bindings
    when an inner block shadows `x : m` with `x : s`. -/
theorem neg_flat_env_shadowing_unsound :
    let outerFlat : List (String × UnitTy) := [("x", .qty PhysUnit.meter)]
    let afterUnsoundBlock := ("x", .qty PhysUnit.second) :: outerFlat
    lookupFrame "x" afterUnsoundBlock ≠ lookupFrame "x" outerFlat := by
  dsimp only
  intro h
  have h1 : lookupFrame "x" (("x", UnitTy.qty PhysUnit.second) :: [("x", UnitTy.qty PhysUnit.meter)])
      = some (.qty PhysUnit.second) := rfl
  have h2 : lookupFrame "x" [("x", UnitTy.qty PhysUnit.meter)]
      = some (.qty PhysUnit.meter) := rfl
  rw [h1, h2] at h
  injection h with hq
  injection hq with hu
  have hd : PhysUnit.second.dim = PhysUnit.meter.dim := congrArg PhysUnit.dim hu
  exact absurd hd (by decide)

/-- Neg 6: Raw numeric comparison without SI rescaling yields `3 km < 100 m = true`, contradicting
    the physically sound rescaled comparison (`3000 m < 100 m = false`). -/
theorem neg_raw_cmp_without_rescale_unsound :
    let q3km  := RatVal.ofInt 3
    let q100m := RatVal.ofInt 100
    RatVal.ltBool q3km q100m = true ∧
    RatVal.ltBool (PhysUnit.toBase q3km PhysUnit.km) (PhysUnit.toBase q100m PhysUnit.meter) = false := by
  decide

end ZedVerify.ClaudeS82ScopedUnitConversionSound
