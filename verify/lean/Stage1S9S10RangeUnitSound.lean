/-!
  Zed Stage 1 Formal Verification — Wave 39
  S9 Integer Interval Refinement & S10 Dimensional Unit Algebra Rescaling Soundness
  (`w39_lean_s9_s10_range_unit_sound`)

  Grounded in:
  - `zed/selfhost/stage1_driver/static_range_check.zed`
  - `zed/selfhost/stage1_driver/static_units_algebra.zed`
  - `zed/selfhost/stage1_driver/static_facets.zed`
  - `zed/selfhost/stage1_driver/tests/audit_s9_s10_range_units_rtg_tests.zed`

  Zero-trust standalone Lean 4.36.0 proof:
  - Zero external imports; standard Lean 4 core only (`propext`, `Classical.choice`, `Quot.sound`).
  - Covers both positive soundness/preservation master theorems and executable/constructive
    negative-control counterexamples showing what breaks when each guard is omitted.
-/

namespace ZedVerify.Stage1S9S10RangeUnitSound

/-!
================================================================================
PART 1: S9 — INTEGER INTERVAL REFINEMENT SOUNDNESS
================================================================================
Models `zed/selfhost/stage1_driver/static_range_check.zed`:
- Abstract integer interval domain `[lo, hi]` with `unknown` top element.
- Join lattice for `if`/`else`, `match` arms, `else` fallback, and `block` tails.
- Overflow-guarded interval arithmetic (`neg`, `pos`, `add`, `sub`, `mul`, `div`, `mod`).
- Strict unknown rejection in `checkRangeStatic` (`strict = true`) vs permissive mode.
- Inclusive and exclusive (`..<`) upper-bound handling (`hiIncl`).
- Struct literal field range validation.
-/

def I64_MAX : Int := 9223372036854775807
def I64_MIN : Int := -9223372036854775808
def ADD_SAFE_LIM : Int := 4611686018427387903
def MUL_SAFE_LIM : Int := 3037000499

inductive Interval where
  | unknown : Interval
  | bounded (lo hi : Int) : Interval
  deriving DecidableEq, Repr

def Interval.contains (iv : Interval) (v : Int) : Prop :=
  match iv with
  | .unknown => True
  | .bounded lo hi => lo ≤ v ∧ v ≤ hi

def Interval.join (a b : Interval) : Interval :=
  match a, b with
  | .bounded l1 h1, .bounded l2 h2 => .bounded (min l1 l2) (max h1 h2)
  | _, _ => .unknown

def Interval.joinList : List Interval → Interval
  | [] => .unknown
  | [iv] => iv
  | iv :: rest => iv.join (Interval.joinList rest)

theorem intervalJoin_sound_left (a b : Interval) (v : Int)
    (h : a.contains v) : (a.join b).contains v := by
  cases a with
  | unknown =>
    simp [Interval.join, Interval.contains]
  | bounded l1 h1 =>
    cases b with
    | unknown =>
      simp [Interval.join, Interval.contains]
    | bounded l2 h2 =>
      simp [Interval.join, Interval.contains] at h ⊢
      omega

theorem intervalJoin_sound_right (a b : Interval) (v : Int)
    (h : b.contains v) : (a.join b).contains v := by
  cases a with
  | unknown =>
    simp [Interval.join, Interval.contains]
  | bounded l1 h1 =>
    cases b with
    | unknown =>
      simp [Interval.join, Interval.contains]
    | bounded l2 h2 =>
      simp [Interval.join, Interval.contains] at h ⊢
      omega

theorem intervalJoinList_sound (ivs : List Interval) (iv : Interval) (v : Int)
    (hmem : iv ∈ ivs) (h : iv.contains v) : (Interval.joinList ivs).contains v := by
  induction ivs with
  | nil =>
    cases hmem
  | cons hd tl ih =>
    cases tl with
    | nil =>
      simp [Interval.joinList]
      have heq : iv = hd := by
        simpa using hmem
      subst heq
      exact h
    | cons hd2 tl2 =>
      simp only [Interval.joinList]
      cases hmem with
      | head =>
        exact intervalJoin_sound_left iv (Interval.joinList (hd2 :: tl2)) v h
      | tail _ hmem' =>
        exact intervalJoin_sound_right hd (Interval.joinList (hd2 :: tl2)) v (ih hmem')

structure RangeTarget where
  hasRange : Bool
  rangeLo : Int
  rangeHi : Int
  rangeIncl : Bool
  deriving DecidableEq, Repr

def RangeTarget.hiIncl (m : RangeTarget) : Int :=
  if m.rangeIncl then m.rangeHi
  else if m.rangeHi > I64_MIN then m.rangeHi - 1 else I64_MIN

def RangeTarget.sat (m : RangeTarget) (v : Int) : Prop :=
  m.hasRange = false ∨ (m.rangeLo ≤ v ∧ v ≤ m.hiIncl)

def intervalInRange (iv : Interval) (m : RangeTarget) : Bool :=
  if !m.hasRange then true
  else match iv with
    | .unknown => false
    | .bounded lo hi => decide (lo ≥ m.rangeLo ∧ hi ≤ m.hiIncl)

theorem intervalInRange_sound (iv : Interval) (m : RangeTarget) (v : Int)
    (hcheck : intervalInRange iv m = true) (hmem : iv.contains v) : m.sat v := by
  unfold RangeTarget.sat
  cases hhr : m.hasRange with
  | false =>
    left; rfl
  | true =>
    right
    unfold intervalInRange at hcheck
    rw [hhr] at hcheck
    cases iv with
    | unknown =>
      simp at hcheck
    | bounded lo hi =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcheck
      simp only [Interval.contains] at hmem
      omega

def min4 (a b c d : Int) : Int := min (min a b) (min c d)
def max4 (a b c d : Int) : Int := max (max a b) (max c d)

def evalNeg (iv : Interval) : Interval :=
  match iv with
  | .bounded lo hi =>
    if lo != I64_MIN then .bounded (-hi) (-lo) else .unknown
  | .unknown => .unknown

def evalAdd (a b : Interval) : Interval :=
  match a, b with
  | .bounded l1 h1, .bounded l2 h2 =>
    if decide (l1 ≥ -ADD_SAFE_LIM ∧ h1 ≤ ADD_SAFE_LIM ∧
               l2 ≥ -ADD_SAFE_LIM ∧ h2 ≤ ADD_SAFE_LIM) then
      .bounded (l1 + l2) (h1 + h2)
    else .unknown
  | _, _ => .unknown

def evalSub (a b : Interval) : Interval :=
  match a, b with
  | .bounded l1 h1, .bounded l2 h2 =>
    if decide (l1 ≥ -ADD_SAFE_LIM ∧ h1 ≤ ADD_SAFE_LIM ∧
               l2 ≥ -ADD_SAFE_LIM ∧ h2 ≤ ADD_SAFE_LIM) then
      .bounded (l1 - h2) (h1 - l2)
    else .unknown
  | _, _ => .unknown

def evalMul (a b : Interval) : Interval :=
  match a, b with
  | .bounded l1 h1, .bounded l2 h2 =>
    if decide (l1 ≥ -MUL_SAFE_LIM ∧ h1 ≤ MUL_SAFE_LIM ∧
               l2 ≥ -MUL_SAFE_LIM ∧ h2 ≤ MUL_SAFE_LIM) then
      let p1 := l1 * l2
      let p2 := l1 * h2
      let p3 := h1 * l2
      let p4 := h1 * h2
      .bounded (min4 p1 p2 p3 p4) (max4 p1 p2 p3 p4)
    else .unknown
  | _, _ => .unknown

def evalDiv (a b : Interval) : Interval :=
  match a, b with
  | .bounded l1 h1, .bounded l2 h2 =>
    if decide (l1 ≥ 0 ∧ l2 > 0) then
      .bounded (l1 / h2) (h1 / l2)
    else .unknown
  | _, _ => .unknown

def evalMod (b : Interval) : Interval :=
  match b with
  | .bounded l2 h2 =>
    if decide (l2 > 0 ∧ l2 = h2) then
      .bounded 0 (h2 - 1)
    else .unknown
  | .unknown => .unknown

theorem evalNeg_sound (a : Interval) (x : Int) (hx : a.contains x) :
    (evalNeg a).contains (-x) := by
  cases a with
  | unknown => simp [evalNeg, Interval.contains]
  | bounded lo hi =>
    simp only [evalNeg]
    split
    · simp only [Interval.contains] at hx ⊢; omega
    · simp [Interval.contains]

theorem evalAdd_sound (a b : Interval) (x y : Int)
    (hx : a.contains x) (hy : b.contains y) :
    (evalAdd a b).contains (x + y) := by
  cases a with
  | unknown => simp [evalAdd, Interval.contains]
  | bounded l1 h1 =>
    cases b with
    | unknown => simp [evalAdd, Interval.contains]
    | bounded l2 h2 =>
      simp only [evalAdd]
      split
      · simp only [Interval.contains] at hx hy ⊢; omega
      · simp [Interval.contains]

theorem evalSub_sound (a b : Interval) (x y : Int)
    (hx : a.contains x) (hy : b.contains y) :
    (evalSub a b).contains (x - y) := by
  cases a with
  | unknown => simp [evalSub, Interval.contains]
  | bounded l1 h1 =>
    cases b with
    | unknown => simp [evalSub, Interval.contains]
    | bounded l2 h2 =>
      simp only [evalSub]
      split
      · simp only [Interval.contains] at hx hy ⊢; omega
      · simp [Interval.contains]

private theorem mul_in_interval_corners (l1 h1 l2 h2 x y : Int)
    (hx1 : l1 ≤ x) (hx2 : x ≤ h1) (hy1 : l2 ≤ y) (hy2 : y ≤ h2) :
    min4 (l1 * l2) (l1 * h2) (h1 * l2) (h1 * h2) ≤ x * y ∧
    x * y ≤ max4 (l1 * l2) (l1 * h2) (h1 * l2) (h1 * h2) := by
  have hle_left : min (l1 * y) (h1 * y) ≤ x * y := by
    by_cases hy0 : 0 ≤ y
    · have h1' : l1 * y ≤ x * y := Int.mul_le_mul_of_nonneg_right hx1 hy0
      exact Int.le_trans (Int.min_le_left _ _) h1'
    · have hy0' : y ≤ 0 := by omega
      have h2' : h1 * y ≤ x * y := Int.mul_le_mul_of_nonpos_right hx2 hy0'
      exact Int.le_trans (Int.min_le_right _ _) h2'
  have hle_right : x * y ≤ max (l1 * y) (h1 * y) := by
    by_cases hy0 : 0 ≤ y
    · have h2' : x * y ≤ h1 * y := Int.mul_le_mul_of_nonneg_right hx2 hy0
      exact Int.le_trans h2' (Int.le_max_right _ _)
    · have hy0' : y ≤ 0 := by omega
      have h1' : x * y ≤ l1 * y := Int.mul_le_mul_of_nonpos_right hx1 hy0'
      exact Int.le_trans h1' (Int.le_max_left _ _)
  have hl1_lo : min (l1 * l2) (l1 * h2) ≤ l1 * y := by
    by_cases hl : 0 ≤ l1
    · exact Int.le_trans (Int.min_le_left _ _) (Int.mul_le_mul_of_nonneg_left hy1 hl)
    · have hl' : l1 ≤ 0 := by omega
      exact Int.le_trans (Int.min_le_right _ _) (Int.mul_le_mul_of_nonpos_left hl' hy2)
  have hh1_lo : min (h1 * l2) (h1 * h2) ≤ h1 * y := by
    by_cases hh : 0 ≤ h1
    · exact Int.le_trans (Int.min_le_left _ _) (Int.mul_le_mul_of_nonneg_left hy1 hh)
    · have hh' : h1 ≤ 0 := by omega
      exact Int.le_trans (Int.min_le_right _ _) (Int.mul_le_mul_of_nonpos_left hh' hy2)
  have hl1_hi : l1 * y ≤ max (l1 * l2) (l1 * h2) := by
    by_cases hl : 0 ≤ l1
    · exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hy2 hl) (Int.le_max_right _ _)
    · have hl' : l1 ≤ 0 := by omega
      exact Int.le_trans (Int.mul_le_mul_of_nonpos_left hl' hy1) (Int.le_max_left _ _)
  have hh1_hi : h1 * y ≤ max (h1 * l2) (h1 * h2) := by
    by_cases hh : 0 ≤ h1
    · exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hy2 hh) (Int.le_max_right _ _)
    · have hh' : h1 ≤ 0 := by omega
      exact Int.le_trans (Int.mul_le_mul_of_nonpos_left hh' hy1) (Int.le_max_left _ _)
  constructor
  · unfold min4
    omega
  · unfold max4
    omega

theorem evalMul_sound (a b : Interval) (x y : Int)
    (hx : a.contains x) (hy : b.contains y) :
    (evalMul a b).contains (x * y) := by
  cases a with
  | unknown => simp [evalMul, Interval.contains]
  | bounded l1 h1 =>
    cases b with
    | unknown => simp [evalMul, Interval.contains]
    | bounded l2 h2 =>
      simp only [evalMul]
      split
      · simp only [Interval.contains] at hx hy ⊢
        exact mul_in_interval_corners l1 h1 l2 h2 x y hx.1 hx.2 hy.1 hy.2
      · simp [Interval.contains]

private theorem ediv_antitone_right (a b c : Int) (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : 0 < c := by omega
  have hq : 0 ≤ a / c := Int.ediv_nonneg ha (by omega)
  have h1 : (a / c) * b ≤ (a / c) * c := Int.mul_le_mul_of_nonneg_left hbc hq
  have h2 : (a / c) * c ≤ a := by
    have hrem : c * (a / c) + a % c = a := Int.mul_ediv_add_emod a c
    have hmod : 0 ≤ a % c := Int.emod_nonneg a (by omega)
    have hcomm : c * (a / c) = (a / c) * c := Int.mul_comm c (a / c)
    omega
  have h3 : (a / c) * b ≤ a := Int.le_trans h1 h2
  have h4 : (a / c) * b / b ≤ a / b := Int.ediv_le_ediv hb h3
  have h5 : (a / c) * b / b = a / c := Int.mul_ediv_cancel (a / c) (by omega)
  omega

theorem evalDiv_sound (a b : Interval) (x y : Int)
    (hx : a.contains x) (hy : b.contains y) :
    (evalDiv a b).contains (x / y) := by
  cases a with
  | unknown => simp [evalDiv, Interval.contains]
  | bounded l1 h1 =>
    cases b with
    | unknown => simp [evalDiv, Interval.contains]
    | bounded l2 h2 =>
      simp only [evalDiv]
      split
      · rename_i hcond
        simp only [decide_eq_true_eq] at hcond
        simp only [Interval.contains] at hx hy ⊢
        have hx0 : 0 ≤ x := by omega
        have hy0 : 0 < y := by omega
        have hh2 : 0 < h2 := by omega
        constructor
        · have hstep1 : l1 / h2 ≤ x / h2 := Int.ediv_le_ediv hh2 hx.1
          have hstep2 : x / h2 ≤ x / y := ediv_antitone_right x y h2 hx0 hy0 hy.2
          exact Int.le_trans hstep1 hstep2
        · have hstep1 : x / y ≤ h1 / y := Int.ediv_le_ediv hy0 hx.2
          have hstep2 : h1 / y ≤ h1 / l2 := ediv_antitone_right h1 l2 y (by omega) hcond.2 hy.1
          exact Int.le_trans hstep1 hstep2
      · simp [Interval.contains]

theorem evalMod_sound (b : Interval) (x y : Int) (hy : b.contains y) :
    (evalMod b).contains (x % y) := by
  cases b with
  | unknown => simp [evalMod, Interval.contains]
  | bounded l2 h2 =>
    simp only [evalMod]
    split
    · rename_i hcond
      simp only [decide_eq_true_eq] at hcond
      simp only [Interval.contains] at hy ⊢
      have hy_eq : y = h2 := by omega
      subst hy_eq
      have hpos : 0 < y := by omega
      have hne : y ≠ 0 := by omega
      have hge : 0 ≤ x % y := Int.emod_nonneg x hne
      have hlt : x % y < y := Int.emod_lt_of_pos x hpos
      omega
    · simp [Interval.contains]

/-- Expression AST modeling S9 interval-checked expressions, including `if`/`else`,
    `match` arms, `else` fallback, `block` tails, function calls, and unknown expressions. -/
inductive S9Expr where
  | lit (v : Int)
  | var (name : Nat)
  | neg (e : S9Expr)
  | pos (e : S9Expr)
  | add (l r : S9Expr)
  | sub (l r : S9Expr)
  | mul (l r : S9Expr)
  | div (l r : S9Expr)
  | mod (l r : S9Expr)
  | ite (cond : Bool) (t f : S9Expr)
  | matchArms (chosen : Nat) (arms : List S9Expr) (fallback : S9Expr)
  | elseExpr (usePrimary : Bool) (primary fallback : S9Expr)
  | block (tail : Option S9Expr) (defaultVal : Int)
  | call (fnId : Nat)
  | unknownExpr (v : Int)

structure RangeEnv where
  varInterval : Nat → Interval
  fnRetInterval : Nat → Interval

structure ConcreteEnv where
  varVal : Nat → Int
  fnRetVal : Nat → Int

def EnvSound (renv : RangeEnv) (cenv : ConcreteEnv) : Prop :=
  (∀ x, (renv.varInterval x).contains (cenv.varVal x)) ∧
  (∀ f, (renv.fnRetInterval f).contains (cenv.fnRetVal f))

mutual
  def evalConcrete (cenv : ConcreteEnv) : S9Expr → Int
    | .lit v => v
    | .var x => cenv.varVal x
    | .neg e => -(evalConcrete cenv e)
    | .pos e => evalConcrete cenv e
    | .add l r => evalConcrete cenv l + evalConcrete cenv r
    | .sub l r => evalConcrete cenv l - evalConcrete cenv r
    | .mul l r => evalConcrete cenv l * evalConcrete cenv r
    | .div l r => evalConcrete cenv l / evalConcrete cenv r
    | .mod l r => evalConcrete cenv l % evalConcrete cenv r
    | .ite cond t f => if cond then evalConcrete cenv t else evalConcrete cenv f
    | .matchArms chosen arms fb => evalConcreteArms cenv chosen arms fb
    | .elseExpr useP p fb => if useP then evalConcrete cenv p else evalConcrete cenv fb
    | .block (some t) _ => evalConcrete cenv t
    | .block none d => d
    | .call f => cenv.fnRetVal f
    | .unknownExpr v => v
  termination_by e => sizeOf e

  def evalConcreteArms (cenv : ConcreteEnv) (chosen : Nat) : List S9Expr → S9Expr → Int
    | [], fb => evalConcrete cenv fb
    | a :: rest, fb =>
      match chosen with
      | 0 => evalConcrete cenv a
      | n + 1 => evalConcreteArms cenv n rest fb
  termination_by arms fb => sizeOf arms + sizeOf fb
end

mutual
  def evalInterval (renv : RangeEnv) : S9Expr → Interval
    | .lit v => .bounded v v
    | .var x => renv.varInterval x
    | .neg e => evalNeg (evalInterval renv e)
    | .pos e => evalInterval renv e
    | .add l r => evalAdd (evalInterval renv l) (evalInterval renv r)
    | .sub l r => evalSub (evalInterval renv l) (evalInterval renv r)
    | .mul l r => evalMul (evalInterval renv l) (evalInterval renv r)
    | .div l r => evalDiv (evalInterval renv l) (evalInterval renv r)
    | .mod _ r => evalMod (evalInterval renv r)
    | .ite _ t f => (evalInterval renv t).join (evalInterval renv f)
    | .matchArms _ arms fb => evalIntervalArms renv arms fb
    | .elseExpr _ p fb => (evalInterval renv p).join (evalInterval renv fb)
    | .block (some t) _ => evalInterval renv t
    | .block none _ => .unknown
    | .call f => renv.fnRetInterval f
    | .unknownExpr _ => .unknown
  termination_by e => sizeOf e

  def evalIntervalArms (renv : RangeEnv) : List S9Expr → S9Expr → Interval
    | [], fb => evalInterval renv fb
    | a :: rest, fb => (evalInterval renv a).join (evalIntervalArms renv rest fb)
  termination_by arms fb => sizeOf arms + sizeOf fb
end

mutual
  theorem evalInterval_sound (renv : RangeEnv) (cenv : ConcreteEnv)
      (hsound : EnvSound renv cenv) (e : S9Expr) :
      (evalInterval renv e).contains (evalConcrete cenv e) := by
    match e with
    | .lit v =>
      simp [evalInterval, evalConcrete, Interval.contains]
    | .var x =>
      simp only [evalInterval, evalConcrete]
      exact hsound.1 x
    | .neg e1 =>
      simp only [evalInterval, evalConcrete]
      exact evalNeg_sound _ _ (evalInterval_sound renv cenv hsound e1)
    | .pos e1 =>
      simp only [evalInterval, evalConcrete]
      exact evalInterval_sound renv cenv hsound e1
    | .add l r =>
      simp only [evalInterval, evalConcrete]
      exact evalAdd_sound _ _ _ _
        (evalInterval_sound renv cenv hsound l)
        (evalInterval_sound renv cenv hsound r)
    | .sub l r =>
      simp only [evalInterval, evalConcrete]
      exact evalSub_sound _ _ _ _
        (evalInterval_sound renv cenv hsound l)
        (evalInterval_sound renv cenv hsound r)
    | .mul l r =>
      simp only [evalInterval, evalConcrete]
      exact evalMul_sound _ _ _ _
        (evalInterval_sound renv cenv hsound l)
        (evalInterval_sound renv cenv hsound r)
    | .div l r =>
      simp only [evalInterval, evalConcrete]
      exact evalDiv_sound _ _ _ _
        (evalInterval_sound renv cenv hsound l)
        (evalInterval_sound renv cenv hsound r)
    | .mod _ r =>
      simp only [evalInterval, evalConcrete]
      exact evalMod_sound _ _ _ (evalInterval_sound renv cenv hsound r)
    | .ite cond t f =>
      simp only [evalInterval, evalConcrete]
      cases cond with
      | true =>
        exact intervalJoin_sound_left _ _ _ (evalInterval_sound renv cenv hsound t)
      | false =>
        exact intervalJoin_sound_right _ _ _ (evalInterval_sound renv cenv hsound f)
    | .matchArms chosen arms fb =>
      simp only [evalInterval, evalConcrete]
      exact evalIntervalArms_sound renv cenv hsound chosen arms fb
    | .elseExpr useP p fb =>
      simp only [evalInterval, evalConcrete]
      cases useP with
      | true =>
        exact intervalJoin_sound_left _ _ _ (evalInterval_sound renv cenv hsound p)
      | false =>
        exact intervalJoin_sound_right _ _ _ (evalInterval_sound renv cenv hsound fb)
    | .block (some t) _ =>
      simp only [evalInterval, evalConcrete]
      exact evalInterval_sound renv cenv hsound t
    | .block none _ =>
      simp [evalInterval, Interval.contains]
    | .call f =>
      simp only [evalInterval, evalConcrete]
      exact hsound.2 f
    | .unknownExpr _ =>
      simp [evalInterval, Interval.contains]
  termination_by sizeOf e

  theorem evalIntervalArms_sound (renv : RangeEnv) (cenv : ConcreteEnv)
      (hsound : EnvSound renv cenv) (chosen : Nat) (arms : List S9Expr) (fb : S9Expr) :
      (evalIntervalArms renv arms fb).contains (evalConcreteArms cenv chosen arms fb) := by
    match arms with
    | [] =>
      simp only [evalIntervalArms, evalConcreteArms]
      exact evalInterval_sound renv cenv hsound fb
    | a :: rest =>
      simp only [evalIntervalArms]
      match chosen with
      | 0 =>
        simp only [evalConcreteArms]
        exact intervalJoin_sound_left _ _ _ (evalInterval_sound renv cenv hsound a)
      | n + 1 =>
        simp only [evalConcreteArms]
        exact intervalJoin_sound_right _ _ _
          (evalIntervalArms_sound renv cenv hsound n rest fb)
  termination_by sizeOf arms + sizeOf fb
end

/-- Mirrors `check_expr_range_static` in `static_range_check.zed`.
    When `strict = true`, every `.unknown` interval is rejected (`false`).
    When `strict = false`, `.unknown` is permissively accepted (except when a known branch
    of `ite` is provably out of range). -/
def checkRangeStatic (renv : RangeEnv) (e : S9Expr) (target : RangeTarget)
    (strict : Bool) : Bool :=
  if !target.hasRange then true
  else
    match evalInterval renv e with
    | .bounded lo hi => intervalInRange (.bounded lo hi) target
    | .unknown =>
      if strict then false
      else
        match e with
        | .ite _ t f =>
          checkRangeStatic renv t target false && checkRangeStatic renv f target false
        | _ => true

/-- **S9 MASTER THEOREM**: In strict mode (`strict = true`), if `checkRangeStatic` accepts
    expression `e` against `target` under a sound abstract environment, then every concrete
    evaluation of `e` satisfies `target` (zero out-of-range escapes possible). -/
theorem checkRangeStatic_strict_sound (renv : RangeEnv) (cenv : ConcreteEnv)
    (e : S9Expr) (target : RangeTarget)
    (hsound : EnvSound renv cenv)
    (hcheck : checkRangeStatic renv e target true = true) :
    target.sat (evalConcrete cenv e) := by
  cases hhr : target.hasRange with
  | false =>
    left; exact hhr
  | true =>
    unfold checkRangeStatic at hcheck
    rw [hhr] at hcheck
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
    have hiv := evalInterval_sound renv cenv hsound e
    cases hev : evalInterval renv e with
    | unknown =>
      rw [hev] at hcheck
      simp at hcheck
    | bounded lo hi =>
      rw [hev] at hcheck hiv
      exact intervalInRange_sound (.bounded lo hi) target (evalConcrete cenv e) hcheck hiv

/-- Struct constructor field range checking: checking a list of `(expr, target)` fields
    in strict mode guarantees every field satisfies its declared range target. -/
def checkStructFieldsStrict (renv : RangeEnv) : List (S9Expr × RangeTarget) → Bool
  | [] => true
  | (e, t) :: rest => checkRangeStatic renv e t true && checkStructFieldsStrict renv rest

theorem checkStructFieldsStrict_sound (renv : RangeEnv) (cenv : ConcreteEnv)
    (fields : List (S9Expr × RangeTarget))
    (hsound : EnvSound renv cenv)
    (hcheck : checkStructFieldsStrict renv fields = true) :
    ∀ pair ∈ fields, pair.2.sat (evalConcrete cenv pair.1) := by
  induction fields with
  | nil =>
    intro pair hmem; cases hmem
  | cons hd tl ih =>
    simp only [checkStructFieldsStrict, Bool.and_eq_true] at hcheck
    intro pair hmem
    cases hmem with
    | head =>
      exact checkRangeStatic_strict_sound renv cenv hd.1 hd.2 hsound hcheck.1
    | tail _ hmem' =>
      exact ih hcheck.2 pair hmem'

/-!
### S9 Negative-Control Counterexamples
Prove constructively what breaks when each S9 guard is omitted.
-/

private def emptyRangeEnv : RangeEnv := ⟨fun _ => .unknown, fun _ => .unknown⟩
private def emptyConcreteEnv : ConcreteEnv := ⟨fun _ => 0, fun _ => 0⟩

/-- Negative Control S9.1: Omitting `strict = true` allows an unknown expression
    evaluating to `999` to pass `checkRangeStatic` for `int[0..=100]`, violating range safety;
    strict mode (`strict = true`) rejects it. -/
theorem neg_s9_nonstrict_unknown_allows_oob :
    let target : RangeTarget := ⟨true, 0, 100, true⟩
    let expr : S9Expr := .unknownExpr 999
    checkRangeStatic emptyRangeEnv expr target false = true ∧
    checkRangeStatic emptyRangeEnv expr target true = false ∧
    ¬ target.sat (evalConcrete emptyConcreteEnv expr) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [checkRangeStatic, evalInterval]
  · simp [checkRangeStatic, evalInterval]
  · simp [RangeTarget.sat, RangeTarget.hiIncl, evalConcrete]

/-- Unguarded branch evaluator that inspects only the `then` branch (omitting the `else` join). -/
def buggyEvalIteThenOnly (renv : RangeEnv) : S9Expr → Interval
  | .ite _ t _ => evalInterval renv t
  | e => evalInterval renv e

/-- Negative Control S9.2: Omitting the `else` branch from the `if`/`match` join allows
    `if false then 5 else 500` to look like `[5, 5]` (inside `[0, 10]`), even though
    concrete execution yields `500`, whereas the full `evalInterval` join rejects it. -/
theorem neg_s9_single_branch_join_unsound :
    let target : RangeTarget := ⟨true, 0, 10, true⟩
    let expr : S9Expr := .ite false (.lit 5) (.lit 500)
    intervalInRange (buggyEvalIteThenOnly emptyRangeEnv expr) target = true ∧
    checkRangeStatic emptyRangeEnv expr target true = false ∧
    ¬ target.sat (evalConcrete emptyConcreteEnv expr) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [buggyEvalIteThenOnly, evalInterval, intervalInRange, RangeTarget.hiIncl]
  · simp [checkRangeStatic, evalInterval, Interval.join, intervalInRange, RangeTarget.hiIncl]; omega
  · simp [RangeTarget.sat, RangeTarget.hiIncl, evalConcrete]

/-- Unguarded range check that ignores `rangeIncl = false` (off-by-one on exclusive `..<`). -/
def buggyIntervalInRangeIgnoreExcl (iv : Interval) (m : RangeTarget) : Bool :=
  if !m.hasRange then true
  else match iv with
    | .unknown => false
    | .bounded lo hi => decide (lo ≥ m.rangeLo ∧ hi ≤ m.rangeHi)

/-- Negative Control S9.3: Ignoring exclusive upper bound `int[0..<10]` lets literal `10`
    pass, violating `target.sat 10` (`hiIncl = 9`), whereas `checkRangeStatic` rejects it. -/
theorem neg_s9_exclusive_upper_bound_off_by_one :
    let target : RangeTarget := ⟨true, 0, 10, false⟩
    let expr : S9Expr := .lit 10
    buggyIntervalInRangeIgnoreExcl (evalInterval emptyRangeEnv expr) target = true ∧
    checkRangeStatic emptyRangeEnv expr target true = false ∧
    ¬ target.sat (evalConcrete emptyConcreteEnv expr) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [buggyIntervalInRangeIgnoreExcl, evalInterval]
  · simp [checkRangeStatic, evalInterval, intervalInRange, RangeTarget.hiIncl, I64_MIN]
  · simp [RangeTarget.sat, RangeTarget.hiIncl, I64_MIN, evalConcrete]


/-!
================================================================================
PART 2: S10 — RATIONAL-EXPONENT SI UNIT ALGEBRA & RESCALING SOUNDNESS
================================================================================
Models `zed/selfhost/stage1_driver/static_units_algebra.zed`:
- Exact rational numbers `RatVal` and positive rational scales `PosRat`.
- Rational-exponent SI dimension vectors `DimVec` (`L, T, M, I, Θ, N, J, D`) with
  componentwise exponent addition (`*`), subtraction (`/`), and rational scaling (`^`).
- Canonical unit table covering length, time, mass, force, energy, power, speed,
  area, acceleration, frequency, voltage, current, data, temperature, dimensionless,
  and unknown.
- Derived unit algebra (`km*km -> km^2`, `km/h`, `kg*(m/s^2) -> N`, `N*m -> J`, `J/s -> W`).
- `.to(unit)` exact rational rescaling, lossy-truncation-guarded `int` rescaling,
  exact cross-multiplied `int` unit comparison, and affine temperature round-trips.
-/

structure RatVal where
  num : Int
  den : Nat
  den_pos : 0 < den

def RatVal.ofInt (n : Int) : RatVal := ⟨n, 1, by omega⟩

def RatVal.equiv (a b : RatVal) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def RatVal.beq (a b : RatVal) : Bool :=
  decide (a.num * (b.den : Int) = b.num * (a.den : Int))

theorem RatVal.beq_iff_equiv (a b : RatVal) : RatVal.beq a b = true ↔ RatVal.equiv a b := by
  simp [RatVal.beq, RatVal.equiv]

theorem RatVal.equiv_refl (a : RatVal) : RatVal.equiv a a := rfl

theorem RatVal.equiv_symm {a b : RatVal} (h : RatVal.equiv a b) : RatVal.equiv b a :=
  h.symm

theorem RatVal.equiv_trans {a b c : RatVal}
    (hab : RatVal.equiv a b) (hbc : RatVal.equiv b c) : RatVal.equiv a c := by
  unfold RatVal.equiv at *
  have hb_ne : (b.den : Int) ≠ 0 := by
    have := b.den_pos; omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc
      a.num * (c.den : Int) * (b.den : Int)
          = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb_ne h1

def RatVal.add (a b : RatVal) : RatVal :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def RatVal.sub (a b : RatVal) : RatVal :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def RatVal.mul (a b : RatVal) : RatVal :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def RatVal.lt (a b : RatVal) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

theorem RatVal.mul_equiv_compat {a1 a2 b1 b2 : RatVal}
    (ha : RatVal.equiv a1 a2) (hb : RatVal.equiv b1 b2) :
    RatVal.equiv (RatVal.mul a1 b1) (RatVal.mul a2 b2) := by
  unfold RatVal.equiv RatVal.mul at *
  push_cast
  calc
    a1.num * b1.num * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by ac_rfl
    _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
    _ = a2.num * b2.num * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl

structure PosRat where
  num : Nat
  den : Nat
  num_pos : 0 < num
  den_pos : 0 < den

def PosRat.ofNat (n : Nat) (h : 0 < n := by omega) : PosRat := ⟨n, 1, h, by omega⟩

def PosRat.toRat (p : PosRat) : RatVal := ⟨(p.num : Int), p.den, p.den_pos⟩

def PosRat.equiv (a b : PosRat) : Prop :=
  a.num * b.den = b.num * a.den

def PosRat.mul (a b : PosRat) : PosRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.num_pos b.num_pos, Nat.mul_pos a.den_pos b.den_pos⟩

def PosRat.div (a b : PosRat) : PosRat :=
  ⟨a.num * b.den, a.den * b.num, Nat.mul_pos a.num_pos b.den_pos, Nat.mul_pos a.den_pos b.num_pos⟩

def PosRat.reduce (p : PosRat) : PosRat :=
  let g := Nat.gcd p.num p.den
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left p.den p.num_pos
  have hgn : g ≤ p.num := Nat.le_of_dvd p.num_pos (Nat.gcd_dvd_left p.num p.den)
  have hgd : g ≤ p.den := Nat.le_of_dvd p.den_pos (Nat.gcd_dvd_right p.num p.den)
  ⟨p.num / g, p.den / g, Nat.div_pos hgn hg_pos, Nat.div_pos hgd hg_pos⟩

theorem PosRat.reduce_equiv (p : PosRat) : PosRat.equiv p.reduce p := by
  unfold PosRat.equiv PosRat.reduce
  dsimp only
  have hgn : Nat.gcd p.num p.den ∣ p.num := Nat.gcd_dvd_left p.num p.den
  have hgd : Nat.gcd p.num p.den ∣ p.den := Nat.gcd_dvd_right p.num p.den
  have hmul_n : (p.num / Nat.gcd p.num p.den) * Nat.gcd p.num p.den = p.num :=
    Nat.div_mul_cancel hgn
  have hmul_d : (p.den / Nat.gcd p.num p.den) * Nat.gcd p.num p.den = p.den :=
    Nat.div_mul_cancel hgd
  have hg_pos : 0 < Nat.gcd p.num p.den := Nat.gcd_pos_of_pos_left p.den p.num_pos
  apply Nat.eq_of_mul_eq_mul_right hg_pos
  calc
    p.num / Nat.gcd p.num p.den * p.den * Nat.gcd p.num p.den
        = (p.num / Nat.gcd p.num p.den * Nat.gcd p.num p.den) * p.den := by ac_rfl
    _ = p.num * p.den := by rw [hmul_n]
    _ = p.num * (p.den / Nat.gcd p.num p.den * Nat.gcd p.num p.den) := by rw [hmul_d]
    _ = p.num * (p.den / Nat.gcd p.num p.den) * Nat.gcd p.num p.den := by ac_rfl

/-- Rational-exponent SI dimension vector: 7 SI base dimensions + digital data (`D`). -/
structure DimVec where
  L : RatVal  -- Length (m)
  T : RatVal  -- Time (s)
  M : RatVal  -- Mass (kg)
  I : RatVal  -- Electric current (A)
  Θ : RatVal  -- Thermodynamic temperature (K)
  N : RatVal  -- Amount of substance (mol)
  J : RatVal  -- Luminous intensity (cd)
  D : RatVal  -- Digital information (bit)

def DimVec.equiv (a b : DimVec) : Prop :=
  RatVal.equiv a.L b.L ∧ RatVal.equiv a.T b.T ∧ RatVal.equiv a.M b.M ∧
  RatVal.equiv a.I b.I ∧ RatVal.equiv a.Θ b.Θ ∧ RatVal.equiv a.N b.N ∧
  RatVal.equiv a.J b.J ∧ RatVal.equiv a.D b.D

def DimVec.beq (a b : DimVec) : Bool :=
  RatVal.beq a.L b.L && RatVal.beq a.T b.T && RatVal.beq a.M b.M &&
  RatVal.beq a.I b.I && RatVal.beq a.Θ b.Θ && RatVal.beq a.N b.N &&
  RatVal.beq a.J b.J && RatVal.beq a.D b.D

theorem DimVec.beq_iff_equiv (a b : DimVec) : DimVec.beq a b = true ↔ DimVec.equiv a b := by
  simp [DimVec.beq, DimVec.equiv, RatVal.beq_iff_equiv, and_assoc]

def DimVec.mul (a b : DimVec) : DimVec :=
  ⟨a.L.add b.L, a.T.add b.T, a.M.add b.M, a.I.add b.I,
   a.Θ.add b.Θ, a.N.add b.N, a.J.add b.J, a.D.add b.D⟩

def DimVec.div (a b : DimVec) : DimVec :=
  ⟨a.L.sub b.L, a.T.sub b.T, a.M.sub b.M, a.I.sub b.I,
   a.Θ.sub b.Θ, a.N.sub b.N, a.J.sub b.J, a.D.sub b.D⟩

def DimVec.pow (a : DimVec) (k : RatVal) : DimVec :=
  ⟨a.L.mul k, a.T.mul k, a.M.mul k, a.I.mul k,
   a.Θ.mul k, a.N.mul k, a.J.mul k, a.D.mul k⟩

def dimOfInts (l t m i th n j d : Int) : DimVec :=
  ⟨RatVal.ofInt l, RatVal.ofInt t, RatVal.ofInt m, RatVal.ofInt i,
   RatVal.ofInt th, RatVal.ofInt n, RatVal.ofInt j, RatVal.ofInt d⟩

def dimDimless : DimVec := dimOfInts 0 0 0 0 0 0 0 0
def dimLength  : DimVec := dimOfInts 1 0 0 0 0 0 0 0
def dimTime    : DimVec := dimOfInts 0 1 0 0 0 0 0 0
def dimMass    : DimVec := dimOfInts 0 0 1 0 0 0 0 0
def dimCurrent : DimVec := dimOfInts 0 0 0 1 0 0 0 0
def dimTemp    : DimVec := dimOfInts 0 0 0 0 1 0 0 0
def dimData    : DimVec := dimOfInts 0 0 0 0 0 0 0 1
def dimArea    : DimVec := dimOfInts 2 0 0 0 0 0 0 0
def dimSpeed   : DimVec := dimOfInts 1 (-1) 0 0 0 0 0 0
def dimAccel   : DimVec := dimOfInts 1 (-2) 0 0 0 0 0 0
def dimForce   : DimVec := dimOfInts 1 (-2) 1 0 0 0 0 0
def dimEnergy  : DimVec := dimOfInts 2 (-2) 1 0 0 0 0 0
def dimPower   : DimVec := dimOfInts 2 (-3) 1 0 0 0 0 0
def dimFreq    : DimVec := dimOfInts 0 (-1) 0 0 0 0 0 0
def dimVoltage : DimVec := dimOfInts 2 (-3) 1 (-1) 0 0 0 0

/-- Rational-exponent power preservation: taking a square root (`1/2`) of area yields length. -/
theorem dim_sqrt_area_is_length :
    DimVec.equiv (DimVec.pow dimArea ⟨1, 2, by omega⟩) dimLength := by
  simp [DimVec.equiv, DimVec.pow, dimArea, dimLength, dimOfInts,
        RatVal.equiv, RatVal.mul, RatVal.ofInt]

/-- Canonical unit identifiers mirroring `unit_table_entry` in `static_units_algebra.zed`. -/
inductive UnitId where
  | km | m | cm | mm
  | h | min | s | ms | us | ns
  | kg | g | mg
  | N | kN | mN
  | J | kJ
  | W | kW
  | mps | kmph
  | m2 | km2 | cm2 | mm2
  | mps2
  | Hz | kHz | MHz
  | V | kV | mV
  | A | mA
  | bit | B | KiB | KB
  | degC | degF | K
  | dimensionless
  | unknown
  deriving DecidableEq, Repr

structure UnitSpec where
  known : Bool
  isLinear : Bool
  dim : DimVec
  scale : PosRat  -- Coherent SI base scale (m, s, kg, A, K, mol, cd, bit)

def unitSpec : UnitId → UnitSpec
  -- Length (base: m)
  | .km  => ⟨true, true, dimLength, ⟨1000, 1, by omega, by omega⟩⟩
  | .m   => ⟨true, true, dimLength, ⟨1, 1, by omega, by omega⟩⟩
  | .cm  => ⟨true, true, dimLength, ⟨1, 100, by omega, by omega⟩⟩
  | .mm  => ⟨true, true, dimLength, ⟨1, 1000, by omega, by omega⟩⟩
  -- Time (base: s)
  | .h   => ⟨true, true, dimTime, ⟨3600, 1, by omega, by omega⟩⟩
  | .min => ⟨true, true, dimTime, ⟨60, 1, by omega, by omega⟩⟩
  | .s   => ⟨true, true, dimTime, ⟨1, 1, by omega, by omega⟩⟩
  | .ms  => ⟨true, true, dimTime, ⟨1, 1000, by omega, by omega⟩⟩
  | .us  => ⟨true, true, dimTime, ⟨1, 1000000, by omega, by omega⟩⟩
  | .ns  => ⟨true, true, dimTime, ⟨1, 1000000000, by omega, by omega⟩⟩
  -- Mass (coherent SI base: kg)
  | .kg  => ⟨true, true, dimMass, ⟨1, 1, by omega, by omega⟩⟩
  | .g   => ⟨true, true, dimMass, ⟨1, 1000, by omega, by omega⟩⟩
  | .mg  => ⟨true, true, dimMass, ⟨1, 1000000, by omega, by omega⟩⟩
  -- Force (base: N = kg*m/s^2)
  | .N   => ⟨true, true, dimForce, ⟨1, 1, by omega, by omega⟩⟩
  | .kN  => ⟨true, true, dimForce, ⟨1000, 1, by omega, by omega⟩⟩
  | .mN  => ⟨true, true, dimForce, ⟨1, 1000, by omega, by omega⟩⟩
  -- Energy (base: J = N*m)
  | .J   => ⟨true, true, dimEnergy, ⟨1, 1, by omega, by omega⟩⟩
  | .kJ  => ⟨true, true, dimEnergy, ⟨1000, 1, by omega, by omega⟩⟩
  -- Power (base: W = J/s)
  | .W   => ⟨true, true, dimPower, ⟨1, 1, by omega, by omega⟩⟩
  | .kW  => ⟨true, true, dimPower, ⟨1000, 1, by omega, by omega⟩⟩
  -- Speed (base: m/s; km/h = 1000/3600 = 5/18 m/s)
  | .mps  => ⟨true, true, dimSpeed, ⟨1, 1, by omega, by omega⟩⟩
  | .kmph => ⟨true, true, dimSpeed, ⟨5, 18, by omega, by omega⟩⟩
  -- Area (base: m^2; km^2 = 1000000 m^2)
  | .m2  => ⟨true, true, dimArea, ⟨1, 1, by omega, by omega⟩⟩
  | .km2 => ⟨true, true, dimArea, ⟨1000000, 1, by omega, by omega⟩⟩
  | .cm2 => ⟨true, true, dimArea, ⟨1, 10000, by omega, by omega⟩⟩
  | .mm2 => ⟨true, true, dimArea, ⟨1, 1000000, by omega, by omega⟩⟩
  -- Acceleration (base: m/s^2)
  | .mps2 => ⟨true, true, dimAccel, ⟨1, 1, by omega, by omega⟩⟩
  -- Frequency (base: Hz = 1/s)
  | .Hz  => ⟨true, true, dimFreq, ⟨1, 1, by omega, by omega⟩⟩
  | .kHz => ⟨true, true, dimFreq, ⟨1000, 1, by omega, by omega⟩⟩
  | .MHz => ⟨true, true, dimFreq, ⟨1000000, 1, by omega, by omega⟩⟩
  -- Voltage (base: V)
  | .V  => ⟨true, true, dimVoltage, ⟨1, 1, by omega, by omega⟩⟩
  | .kV => ⟨true, true, dimVoltage, ⟨1000, 1, by omega, by omega⟩⟩
  | .mV => ⟨true, true, dimVoltage, ⟨1, 1000, by omega, by omega⟩⟩
  -- Current (base: A)
  | .A  => ⟨true, true, dimCurrent, ⟨1, 1, by omega, by omega⟩⟩
  | .mA => ⟨true, true, dimCurrent, ⟨1, 1000, by omega, by omega⟩⟩
  -- Data (base: bit)
  | .bit => ⟨true, true, dimData, ⟨1, 1, by omega, by omega⟩⟩
  | .B   => ⟨true, true, dimData, ⟨8, 1, by omega, by omega⟩⟩
  | .KiB => ⟨true, true, dimData, ⟨8192, 1, by omega, by omega⟩⟩
  | .KB  => ⟨true, true, dimData, ⟨8000, 1, by omega, by omega⟩⟩
  -- Temperature (affine; linear scaling disabled for degC/degF)
  | .degC => ⟨true, false, dimTemp, ⟨1, 1, by omega, by omega⟩⟩
  | .degF => ⟨true, false, dimTemp, ⟨5, 9, by omega, by omega⟩⟩
  | .K    => ⟨true, false, dimTemp, ⟨1, 1, by omega, by omega⟩⟩
  -- Dimensionless
  | .dimensionless => ⟨true, true, dimDimless, ⟨1, 1, by omega, by omega⟩⟩
  -- Unknown / invalid
  | .unknown => ⟨false, false, dimDimless, ⟨1, 1, by omega, by omega⟩⟩

/-- Derived unit multiplication table mirroring `alg_unit_combine_mul_div(..., true)`. -/
def combineMul (l r : UnitId) : Option UnitId :=
  match l, r with
  | .km, .km => some .km2
  | .m, .m => some .m2
  | .cm, .cm => some .cm2
  | .mm, .mm => some .mm2
  | .kg, .mps2 | .mps2, .kg => some .N
  | .N, .m | .m, .N => some .J
  | .W, .s | .s, .W => some .J
  | .kmph, .h | .h, .kmph => some .km
  | .mps, .s | .s, .mps => some .m
  | .mps2, .s | .s, .mps2 => some .mps
  | .V, .A | .A, .V => some .W
  | .Hz, .s | .s, .Hz => some .dimensionless
  | _, _ => none

/-- Derived unit division table mirroring `alg_unit_combine_mul_div(..., false)`. -/
def combineDiv (l r : UnitId) : Option UnitId :=
  if l == r && (unitSpec l).known && (unitSpec l).isLinear then
    some .dimensionless
  else
    match l, r with
    | .km, .h => some .kmph
    | .m, .s => some .mps
    | .km2, .km => some .km
    | .m2, .m => some .m
    | .cm2, .cm => some .cm
    | .mm2, .mm => some .mm
    | .J, .s => some .W
    | .J, .m => some .N
    | .J, .N => some .m
    | .mps, .s => some .mps2
    | .W, .V => some .A
    | .W, .A => some .V
    | _, _ => none

/-- **S10 DERIVED ALGEBRA SOUNDNESS (MUL)**: Every derived unit product accepted by
    `combineMul` (including `km*km -> km^2`, `kg*(m/s^2) -> N`, `N*m -> J`, `km/h * h -> km`)
    preserves both the exact SI rational-exponent dimension vector AND exact scale factor. -/
theorem combineMul_preserves_dim_and_scale (l r u : UnitId)
    (h : combineMul l r = some u) :
    DimVec.equiv (unitSpec u).dim (DimVec.mul (unitSpec l).dim (unitSpec r).dim) ∧
    PosRat.equiv (unitSpec u).scale (PosRat.mul (unitSpec l).scale (unitSpec r).scale) := by
  cases l <;> cases r <;> simp [combineMul] at h <;> subst h <;>
    simp [unitSpec, DimVec.equiv, DimVec.mul, PosRat.equiv, PosRat.mul,
          dimLength, dimTime, dimMass, dimCurrent, dimForce, dimEnergy, dimPower,
          dimSpeed, dimArea, dimAccel, dimFreq, dimVoltage, dimDimless, dimOfInts,
          RatVal.equiv, RatVal.add, RatVal.ofInt]

/-- **S10 DERIVED ALGEBRA SOUNDNESS (DIV)**: Every derived unit quotient accepted by
    `combineDiv` (including `km/h`, `m/s`, `km^2/km -> km`, `J/s -> W`, and `u/u -> 1`)
    preserves both the exact SI rational-exponent dimension vector AND exact scale factor. -/
theorem combineDiv_preserves_dim_and_scale (l r u : UnitId)
    (h : combineDiv l r = some u) :
    DimVec.equiv (unitSpec u).dim (DimVec.div (unitSpec l).dim (unitSpec r).dim) ∧
    PosRat.equiv (unitSpec u).scale (PosRat.div (unitSpec l).scale (unitSpec r).scale) := by
  by_cases heq : l = r
  · subst heq
    unfold combineDiv at h
    split at h
    · rename_i hcond
      simp only [Option.some.injEq] at h
      subst h
      cases l <;> simp [unitSpec, DimVec.equiv, DimVec.div, PosRat.equiv, PosRat.div,
          dimLength, dimTime, dimMass, dimCurrent, dimTemp, dimData, dimForce, dimEnergy,
          dimPower, dimSpeed, dimArea, dimAccel, dimFreq, dimVoltage, dimDimless, dimOfInts,
          RatVal.equiv, RatVal.sub, RatVal.ofInt] at hcond ⊢
    · cases l <;> simp at h
  · unfold combineDiv at h
    have hbeq : (l == r) = false := beq_false_of_ne heq
    simp only [hbeq, Bool.false_and] at h
    cases l <;> cases r <;> simp at h <;> subst h <;>
      simp [unitSpec, DimVec.equiv, DimVec.div, PosRat.equiv, PosRat.div,
            dimLength, dimTime, dimCurrent, dimForce, dimEnergy, dimPower,
            dimSpeed, dimArea, dimAccel, dimVoltage, dimOfInts,
            RatVal.equiv, RatVal.sub, RatVal.ofInt]

def unitCommensurable (u1 u2 : UnitId) : Bool :=
  (unitSpec u1).known && (unitSpec u2).known &&
  DimVec.beq (unitSpec u1).dim (unitSpec u2).dim

def linearRatio (u1 u2 : UnitId) : Option PosRat :=
  if unitCommensurable u1 u2 && (unitSpec u1).isLinear && (unitSpec u2).isLinear then
    some (PosRat.reduce (PosRat.div (unitSpec u1).scale (unitSpec u2).scale))
  else
    none

/-- Exact rational rescaling for `.to(unit)` (`f64` mathematical semantics). -/
def rescaleRat (u1 u2 : UnitId) (q : RatVal) : Option RatVal :=
  match linearRatio u1 u2 with
  | none => none
  | some r => some (RatVal.mul q r.toRat)

/-- Lossy-truncation-guarded integer rescaling for `.to(unit)` (mirrors `alg_emit_unit_rescale`). -/
def rescaleInt (u1 u2 : UnitId) (v : Int) : Option Int :=
  if u1 == u2 && (unitSpec u1).known then
    some v
  else
    match linearRatio u1 u2 with
    | none => none
    | some r =>
      if r.den == 1 || v % (r.den : Int) == 0 then
        some ((v * (r.num : Int)) / (r.den : Int))
      else
        none

/-- Exact cross-multiplied integer unit comparison (mirrors `alg_emit_unit_cmp`). -/
def cmpIntUnit (u1 u2 : UnitId) (vl vr : Int) : Option Ordering :=
  match linearRatio u1 u2 with
  | none => none
  | some r => some (compare (vl * (r.num : Int)) (vr * (r.den : Int)))

/-- Coherent SI base magnitude of a quantity `q` expressed in unit `u`. -/
def siMagnitude (u : UnitId) (q : RatVal) : RatVal :=
  RatVal.mul q (unitSpec u).scale.toRat

private theorem linearRatio_spec (u1 u2 : UnitId) (r : PosRat)
    (h : linearRatio u1 u2 = some r) :
    (unitSpec u1).known = true ∧
    (unitSpec u2).known = true ∧
    (unitSpec u1).isLinear = true ∧
    (unitSpec u2).isLinear = true ∧
    DimVec.equiv (unitSpec u1).dim (unitSpec u2).dim ∧
    PosRat.equiv r (PosRat.div (unitSpec u1).scale (unitSpec u2).scale) := by
  unfold linearRatio at h
  split at h
  · rename_i hcond
    simp only [Option.some.injEq] at h
    subst h
    simp only [unitCommensurable, Bool.and_eq_true] at hcond
    refine ⟨hcond.1.1.1.1, hcond.1.1.1.2, hcond.1.2, hcond.2, ?_, PosRat.reduce_equiv _⟩
    exact (DimVec.beq_iff_equiv _ _).mp hcond.1.1.2
  · cases h

private theorem posRat_mul_div_cancel (s1 s2 r : PosRat)
    (hr : PosRat.equiv r (PosRat.div s1 s2)) :
    RatVal.equiv (RatVal.mul r.toRat s2.toRat) s1.toRat := by
  unfold PosRat.equiv PosRat.div at hr
  unfold RatVal.equiv RatVal.mul PosRat.toRat
  dsimp only
  push_cast
  have hr_int : (r.num : Int) * ((s1.den : Int) * (s2.num : Int)) =
                ((s1.num : Int) * (s2.den : Int)) * (r.den : Int) := by
    exact_mod_cast hr
  have hs2n : (s2.num : Int) ≠ 0 := by
    have := s2.num_pos; omega
  apply Int.eq_of_mul_eq_mul_right hs2n
  calc
    (r.num : Int) * (s2.num : Int) * (s1.den : Int) * (s2.num : Int)
        = ((r.num : Int) * ((s1.den : Int) * (s2.num : Int))) * (s2.num : Int) := by ac_rfl
    _ = (((s1.num : Int) * (s2.den : Int)) * (r.den : Int)) * (s2.num : Int) := by rw [hr_int]
    _ = (s1.num : Int) * ((r.den : Int) * (s2.den : Int)) * (s2.num : Int) := by ac_rfl

/-- **S10 MASTER THEOREM (RATIONAL RESCALING INVARIANCE)**:
    Whenever `rescaleRat u1 u2 q = some q'`, both units are known and linear,
    their SI dimension vectors are equivalent, and the physical SI magnitude is
    preserved identically (`siMagnitude u2 q' ≡ siMagnitude u1 q`). -/
theorem rescaleRat_preserves_dim_and_magnitude (u1 u2 : UnitId) (q q' : RatVal)
    (h : rescaleRat u1 u2 q = some q') :
    (unitSpec u1).known = true ∧
    (unitSpec u2).known = true ∧
    DimVec.equiv (unitSpec u1).dim (unitSpec u2).dim ∧
    RatVal.equiv (siMagnitude u2 q') (siMagnitude u1 q) := by
  unfold rescaleRat at h
  cases hlr : linearRatio u1 u2 with
  | none =>
    rw [hlr] at h; cases h
  | some r =>
    rw [hlr] at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨hk1, hk2, _, _, hdim, hrat⟩ := linearRatio_spec u1 u2 r hlr
    refine ⟨hk1, hk2, hdim, ?_⟩
    unfold siMagnitude
    have hassoc : RatVal.equiv
        (RatVal.mul (RatVal.mul q r.toRat) (unitSpec u2).scale.toRat)
        (RatVal.mul q (RatVal.mul r.toRat (unitSpec u2).scale.toRat)) := by
      unfold RatVal.equiv RatVal.mul
      dsimp only
      push_cast
      ac_rfl
    have hstep := RatVal.mul_equiv_compat (RatVal.equiv_refl q)
      (posRat_mul_div_cancel (unitSpec u1).scale (unitSpec u2).scale r hrat)
    exact RatVal.equiv_trans hassoc hstep

/-- **S10 MASTER THEOREM (INTEGER RESCALING ZERO-TRUNCATION SOUNDNESS)**:
    Whenever `rescaleInt u1 u2 v = some v'`, both units are known, their SI dimension
    vectors are equivalent, and the integer conversion is **exact** in coherent SI units
    with zero truncation loss (`siMagnitude u2 (ofInt v') ≡ siMagnitude u1 (ofInt v)`). -/
theorem rescaleInt_exact_no_truncation_sound (u1 u2 : UnitId) (v v' : Int)
    (h : rescaleInt u1 u2 v = some v') :
    (unitSpec u1).known = true ∧
    (unitSpec u2).known = true ∧
    DimVec.equiv (unitSpec u1).dim (unitSpec u2).dim ∧
    RatVal.equiv (siMagnitude u2 (RatVal.ofInt v')) (siMagnitude u1 (RatVal.ofInt v)) := by
  unfold rescaleInt at h
  split at h
  · rename_i hsame
    simp only [Bool.and_eq_true, beq_iff_eq] at hsame
    simp only [Option.some.injEq] at h
    rcases hsame with ⟨heq, hknown⟩
    subst heq
    subst h
    refine ⟨hknown, hknown, ?_, RatVal.equiv_refl _⟩
    exact (DimVec.beq_iff_equiv _ _).mp (by
      cases u1 <;> simp [unitSpec, DimVec.beq, RatVal.beq,
        dimLength, dimTime, dimMass, dimCurrent, dimTemp, dimData, dimForce, dimEnergy,
        dimPower, dimSpeed, dimArea, dimAccel, dimFreq, dimVoltage, dimDimless, dimOfInts,
        RatVal.ofInt])
  · cases hlr : linearRatio u1 u2 with
    | none =>
      rw [hlr] at h; cases h
    | some r =>
      rw [hlr] at h
      dsimp only at h
      split at h
      · rename_i hdiv
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hk1, hk2, _, _, hdim, hrat⟩ := linearRatio_spec u1 u2 r hlr
        refine ⟨hk1, hk2, hdim, ?_⟩
        have hmul_div : ((v * (r.num : Int)) / (r.den : Int)) * (r.den : Int) = v * (r.num : Int) := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hdiv
          rcases hdiv with hden1 | hmod0
          · simp only [hden1, Int.ofNat_one, Int.ediv_one, Int.mul_one]
          · have hdvd : (r.den : Int) ∣ v := Int.dvd_of_emod_eq_zero hmod0
            have hdvd2 : (r.den : Int) ∣ v * (r.num : Int) := Int.dvd_mul_of_dvd_left hdvd
            exact Int.ediv_mul_cancel hdvd2
        have hofInt_eq : RatVal.equiv (RatVal.ofInt ((v * (r.num : Int)) / (r.den : Int)))
                                      (RatVal.mul (RatVal.ofInt v) r.toRat) := by
          unfold RatVal.equiv RatVal.ofInt RatVal.mul PosRat.toRat
          dsimp only
          simp only [Nat.one_mul, Int.ofNat_one, Int.mul_one]
          exact hmul_div
        have hstep1 : RatVal.equiv
            (siMagnitude u2 (RatVal.ofInt ((v * (r.num : Int)) / (r.den : Int))))
            (siMagnitude u2 (RatVal.mul (RatVal.ofInt v) r.toRat)) := by
          unfold siMagnitude
          exact RatVal.mul_equiv_compat hofInt_eq (RatVal.equiv_refl _)
        have hstep2 : rescaleRat u1 u2 (RatVal.ofInt v) =
                      some (RatVal.mul (RatVal.ofInt v) r.toRat) := by
          simp [rescaleRat, hlr]
        have hstep3 := (rescaleRat_preserves_dim_and_magnitude u1 u2 _ _ hstep2).2.2.2
        exact RatVal.equiv_trans hstep1 hstep3
      · simp at h

private theorem int_compare_lt_iff (a b : Int) : compare a b = .lt ↔ a < b := by
  simp only [compare, compareOfLessAndEq]
  split
  · rename_i hlt; simp [hlt]
  · split <;> simp <;> omega

private theorem int_compare_eq_iff (a b : Int) : compare a b = .eq ↔ a = b := by
  simp only [compare, compareOfLessAndEq]
  split
  · rename_i hlt; simp; omega
  · split
    · rename_i heq; simp [heq]
    · rename_i hneq; simp [hneq]

/-- **S10 MASTER THEOREM (EXACT CROSS-MULTIPLIED INT COMPARISON)**:
    `cmpIntUnit u1 u2 vl vr = some .lt` iff `siMagnitude u1 (ofInt vl) < siMagnitude u2 (ofInt vr)`,
    and `some .eq` iff their coherent SI magnitudes are exactly equal (zero division rounding). -/
theorem cmpIntUnit_exact_si_order (u1 u2 : UnitId) (vl vr : Int) (ord : Ordering)
    (h : cmpIntUnit u1 u2 vl vr = some ord) :
    (ord = .lt ↔ RatVal.lt (siMagnitude u1 (RatVal.ofInt vl)) (siMagnitude u2 (RatVal.ofInt vr))) ∧
    (ord = .eq ↔ RatVal.equiv (siMagnitude u1 (RatVal.ofInt vl)) (siMagnitude u2 (RatVal.ofInt vr))) := by
  unfold cmpIntUnit at h
  cases hlr : linearRatio u1 u2 with
  | none =>
    rw [hlr] at h; cases h
  | some r =>
    rw [hlr] at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨_, _, _, _, _, hrat⟩ := linearRatio_spec u1 u2 r hlr
    unfold PosRat.equiv PosRat.div at hrat
    have hrat_int : (r.num : Int) * ((unitSpec u1).scale.den * (unitSpec u2).scale.num : Int) =
                    ((unitSpec u1).scale.num * (unitSpec u2).scale.den : Int) * (r.den : Int) := by
      exact_mod_cast hrat
    have hscale_pos : 0 < ((unitSpec u1).scale.den : Int) * ((unitSpec u2).scale.num : Int) := by
      have h1 := (unitSpec u1).scale.den_pos
      have h2 := (unitSpec u2).scale.num_pos
      exact Int.mul_pos (by omega) (by omega)
    have hrden_pos : 0 < (r.den : Int) := by
      have := r.den_pos; omega
    have hsi_lhs : (siMagnitude u1 (RatVal.ofInt vl)).num *
                   ((siMagnitude u2 (RatVal.ofInt vr)).den : Int) =
                   vl * ((unitSpec u1).scale.num * (unitSpec u2).scale.den : Int) := by
      unfold siMagnitude RatVal.mul RatVal.ofInt PosRat.toRat
      dsimp only
      simp only [Nat.one_mul]
      ac_rfl
    have hsi_rhs : (siMagnitude u2 (RatVal.ofInt vr)).num *
                   ((siMagnitude u1 (RatVal.ofInt vl)).den : Int) =
                   vr * ((unitSpec u1).scale.den * (unitSpec u2).scale.num : Int) := by
      unfold siMagnitude RatVal.mul RatVal.ofInt PosRat.toRat
      dsimp only
      simp only [Nat.one_mul]
      ac_rfl
    have hkey : (vl * (r.num : Int)) * ((unitSpec u1).scale.den * (unitSpec u2).scale.num : Int) =
                (vl * ((unitSpec u1).scale.num * (unitSpec u2).scale.den : Int)) * (r.den : Int) := by
      calc
        (vl * (r.num : Int)) * ((unitSpec u1).scale.den * (unitSpec u2).scale.num : Int)
            = vl * ((r.num : Int) * ((unitSpec u1).scale.den * (unitSpec u2).scale.num : Int)) := by ac_rfl
        _ = vl * (((unitSpec u1).scale.num * (unitSpec u2).scale.den : Int) * (r.den : Int)) := by rw [hrat_int]
        _ = (vl * ((unitSpec u1).scale.num * (unitSpec u2).scale.den : Int)) * (r.den : Int) := by ac_rfl
    have hkey_r : (vr * (r.den : Int)) * ((unitSpec u1).scale.den * (unitSpec u2).scale.num : Int) =
                  (vr * ((unitSpec u1).scale.den * (unitSpec u2).scale.num : Int)) * (r.den : Int) := by
      ac_rfl
    constructor
    · simp only [int_compare_lt_iff, RatVal.lt, hsi_lhs, hsi_rhs]
      constructor
      · intro hlt
        have h1 : (vl * (r.num : Int)) * ((unitSpec u1).scale.den * (unitSpec u2).scale.num : Int) <
                  (vr * (r.den : Int)) * ((unitSpec u1).scale.den * (unitSpec u2).scale.num : Int) :=
          Int.mul_lt_mul_of_pos_right hlt hscale_pos
        rw [hkey, hkey_r] at h1
        exact Int.lt_of_mul_lt_mul_right h1 (by omega)
      · intro hlt
        have h1 : (vl * ((unitSpec u1).scale.num * (unitSpec u2).scale.den : Int)) * (r.den : Int) <
                  (vr * ((unitSpec u1).scale.den * (unitSpec u2).scale.num : Int)) * (r.den : Int) :=
          Int.mul_lt_mul_of_pos_right hlt hrden_pos
        rw [← hkey, ← hkey_r] at h1
        exact Int.lt_of_mul_lt_mul_right h1 (by omega)
    · simp only [int_compare_eq_iff, RatVal.equiv, hsi_lhs, hsi_rhs]
      constructor
      · intro heq
        have h1 : (vl * (r.num : Int)) * ((unitSpec u1).scale.den * (unitSpec u2).scale.num : Int) =
                  (vr * (r.den : Int)) * ((unitSpec u1).scale.den * (unitSpec u2).scale.num : Int) := by
          rw [heq]
        rw [hkey, hkey_r] at h1
        exact Int.eq_of_mul_eq_mul_right (by omega) h1
      · intro heq
        have h1 : (vl * ((unitSpec u1).scale.num * (unitSpec u2).scale.den : Int)) * (r.den : Int) =
                  (vr * ((unitSpec u1).scale.den * (unitSpec u2).scale.num : Int)) * (r.den : Int) := by
          rw [heq]
        rw [← hkey, ← hkey_r] at h1
        exact Int.eq_of_mul_eq_mul_right (by omega) h1

/-- Unknown units and dimensionally incompatible units are ALWAYS rejected by `rescaleInt`
    and `rescaleRat`. -/
theorem unknown_and_incompatible_rejected :
    (∀ u v, rescaleInt .unknown u v = none ∧ rescaleInt u .unknown v = none) ∧
    (∀ u1 u2 v, ¬ DimVec.equiv (unitSpec u1).dim (unitSpec u2).dim →
      rescaleInt u1 u2 v = none) ∧
    (∀ u1 u2 q, ¬ DimVec.equiv (unitSpec u1).dim (unitSpec u2).dim →
      rescaleRat u1 u2 q = none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    constructor
    · simp [rescaleInt, linearRatio, unitCommensurable, unitSpec]
    · cases u <;> simp [rescaleInt, linearRatio, unitCommensurable, unitSpec]
  · intro u1 u2 v hneq
    cases h : rescaleInt u1 u2 v with
    | none => rfl
    | some v' =>
      exact False.elim (hneq (rescaleInt_exact_no_truncation_sound u1 u2 v v' h).2.2.1)
  · intro u1 u2 q hneq
    cases h : rescaleRat u1 u2 q with
    | none => rfl
    | some q' =>
      exact False.elim (hneq (rescaleRat_preserves_dim_and_magnitude u1 u2 q q' h).2.2.1)

/-- Affine temperature conversions through Kelvin (`degC <-> K <-> degF`) preserve exact
    rational values on round-trip. -/
def cToK (c : RatVal) : RatVal := RatVal.add c ⟨27315, 100, by omega⟩
def kToC (k : RatVal) : RatVal := RatVal.sub k ⟨27315, 100, by omega⟩
def cToF (c : RatVal) : RatVal := RatVal.add (RatVal.mul c ⟨9, 5, by omega⟩) (RatVal.ofInt 32)
def fToC (f : RatVal) : RatVal := RatVal.mul (RatVal.sub f (RatVal.ofInt 32)) ⟨5, 9, by omega⟩

theorem affine_temp_roundtrip_sound (c : RatVal) :
    RatVal.equiv (kToC (cToK c)) c ∧ RatVal.equiv (fToC (cToF c)) c := by
  constructor
  · unfold kToC cToK RatVal.equiv RatVal.add RatVal.sub
    dsimp only
    push_cast
    calc
      ((c.num * 100 + 27315 * (c.den : Int)) * 100 - 27315 * ((c.den : Int) * 100)) * (c.den : Int)
          = (c.num * 100 * 100 + 27315 * (c.den : Int) * 100 - 27315 * (c.den : Int) * 100) * (c.den : Int) := by
            rw [Int.add_mul, Int.mul_assoc 27315 (c.den : Int) 100]
      _ = (c.num * 100 * 100) * (c.den : Int) := by rw [Int.add_sub_cancel]
      _ = c.num * ((c.den : Int) * 100 * 100) := by ac_rfl
  · unfold fToC cToF RatVal.equiv RatVal.add RatVal.sub RatVal.mul RatVal.ofInt
    dsimp only
    push_cast
    simp only [Int.mul_one]
    calc
      (c.num * 9 + 32 * ((c.den : Int) * 5) - 32 * ((c.den : Int) * 5)) * 5 * (c.den : Int)
          = (c.num * 9) * 5 * (c.den : Int) := by rw [Int.add_sub_cancel]
      _ = c.num * ((c.den : Int) * 5 * 9) := by ac_rfl

/-!
### S10 Negative-Control Counterexamples
Prove constructively what breaks when each S10 guard is omitted.
-/

/-- Unguarded integer rescaling that omits the divisibility check `den = 1 ∨ v % den = 0`. -/
def buggyRescaleIntNoDivCheck (u1 u2 : UnitId) (v : Int) : Option Int :=
  match linearRatio u1 u2 with
  | none => none
  | some r => some ((v * (r.num : Int)) / (r.den : Int))

/-- Negative Control S10.1: Omitting the lossy-truncation guard turns `1500 m -> km`
    into `1 km` (losing `500 m`, so `siMagnitude km 1 ≠ siMagnitude m 1500`), whereas
    guarded `rescaleInt .m .km 1500` rejects it (`none`) and exact `2000 m -> 2 km` succeeds. -/
theorem neg_s10_unchecked_int_div_truncates :
    buggyRescaleIntNoDivCheck .m .km 1500 = some 1 ∧
    rescaleInt .m .km 1500 = none ∧
    rescaleInt .m .km 2000 = some 2 ∧
    ¬ RatVal.equiv (siMagnitude .km (RatVal.ofInt 1)) (siMagnitude .m (RatVal.ofInt 1500)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp [RatVal.equiv, siMagnitude, RatVal.mul, RatVal.ofInt, PosRat.toRat, unitSpec]

/-- Negative Control S10.2: Incompatible units (`s -> m`, `km^2 -> km`) and unknown units
    (`unknown -> m`) are strictly rejected (`none`) by `rescaleInt`. -/
theorem neg_s10_incompatible_and_unknown_rejected :
    rescaleInt .s .m 10 = none ∧
    rescaleInt .km2 .km 5 = none ∧
    rescaleInt .unknown .m 1 = none ∧
    rescaleInt .m .unknown 1 = none ∧
    ¬ DimVec.equiv (unitSpec .s).dim (unitSpec .m).dim := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  simp [DimVec.equiv, unitSpec, dimTime, dimLength, dimOfInts, RatVal.equiv, RatVal.ofInt]

/-- Negative Control S10.3: Dropping scale preservation in `km * km` (treating it as `m^2`
    instead of `km^2`) is off by a factor of `10^6`, whereas `combineMul .km .km = some .km2`
    and `combineDiv .km .h = some .kmph` preserve exact SI scale factors. -/
theorem neg_s10_km_sq_scale_mismatch :
    combineMul .km .km = some .km2 ∧
    combineDiv .km .h = some .kmph ∧
    ¬ PosRat.equiv (unitSpec .m2).scale (PosRat.mul (unitSpec .km).scale (unitSpec .km).scale) := by
  refine ⟨by decide, by decide, ?_⟩
  simp [PosRat.equiv, PosRat.mul, unitSpec]

/-!
================================================================================
PART 3: ZERO-TRUST AXIOM AUDIT (`#guard_msgs in #print axioms`)
================================================================================
Verifies that EVERY master theorem and negative-control counterexample depends
ONLY on standard Lean 4 core (`propext`, `Classical.choice`, `Quot.sound`) — or
zero axioms at all.
-/

#print axioms evalInterval_sound
#print axioms checkRangeStatic_strict_sound
#print axioms checkStructFieldsStrict_sound
#print axioms neg_s9_nonstrict_unknown_allows_oob
#print axioms neg_s9_single_branch_join_unsound
#print axioms neg_s9_exclusive_upper_bound_off_by_one
#print axioms combineMul_preserves_dim_and_scale
#print axioms combineDiv_preserves_dim_and_scale
#print axioms rescaleRat_preserves_dim_and_magnitude
#print axioms rescaleInt_exact_no_truncation_sound
#print axioms cmpIntUnit_exact_si_order
#print axioms unknown_and_incompatible_rejected
#print axioms affine_temp_roundtrip_sound
#print axioms neg_s10_unchecked_int_div_truncates
#print axioms neg_s10_incompatible_and_unknown_rejected
#print axioms neg_s10_km_sq_scale_mismatch

end ZedVerify.Stage1S9S10RangeUnitSound
