/-
  Stage1S36StaticRangeLoopEnvSound.lean
  Zero-trust Lean 4.36 formal proof of soundness for Stage 1 static range
  interval environment propagation (CLAUDE_AUDIT S36):
    1. Interval lattice & abstract expression evaluation (`evalExprIv`)
    2. Condition narrowing (`narrowEnv`) for `<`, `<=`, `>`, `>=`, `==`, `&&`, `!`
    3. `while i < N` condition narrowing into loop bodies
    4. Annotated loop variables (inductive init + update invariant preservation)
    5. `match` arm binding with `where` guards
    6. Struct field range propagation (`s.field`)
    7. `for i in lo..<hi` induction variables (with optional `where` guard)
    8. Concrete negative-control counterexamples for buggy variants
-/

namespace Stage1S36StaticRangeLoopEnvSound

/-- Variable keys in the static range environment: local bindings and struct fields. -/
inductive Var where
  | localVar (name : String)
  | field (base : String) (fld : String)
  deriving DecidableEq, Repr

/-- Optional-endpoint closed integer interval `[lo, hi]` (`none` = unbounded). -/
structure Iv where
  lo : Option Int
  hi : Option Int
  deriving DecidableEq, Repr

namespace Iv

def top : Iv := { lo := none, hi := none }
def closed (l h : Int) : Iv := { lo := some l, hi := some h }
def singleton (v : Int) : Iv := closed v v
def upper (h : Int) : Iv := { lo := none, hi := some h }
def lower (l : Int) : Iv := { lo := some l, hi := none }

def mem (iv : Iv) (v : Int) : Prop :=
  (∀ l, iv.lo = some l → l ≤ v) ∧ (∀ h, iv.hi = some h → v ≤ h)

def subsumed (sub sup : Iv) : Bool :=
  (match sup.lo, sub.lo with
   | none, _ => true | some l2, some l1 => decide (l2 ≤ l1) | some _, none => false) &&
  (match sup.hi, sub.hi with
   | none, _ => true | some h2, some h1 => decide (h1 ≤ h2) | some _, none => false)

def maxOpt (a b : Option Int) : Option Int :=
  match a, b with
  | none, x => x | x, none => x | some x, some y => some (if x ≤ y then y else x)

def minOpt (a b : Option Int) : Option Int :=
  match a, b with
  | none, x => x | x, none => x | some x, some y => some (if x ≤ y then x else y)

def isect (a b : Iv) : Iv := { lo := maxOpt a.lo b.lo, hi := minOpt a.hi b.hi }

def addOpt (a b : Option Int) : Option Int :=
  match a, b with | some x, some y => some (x + y) | _, _ => none

def subOpt (a b : Option Int) : Option Int :=
  match a, b with | some x, some y => some (x - y) | _, _ => none

def add (a b : Iv) : Iv := { lo := addOpt a.lo b.lo, hi := addOpt a.hi b.hi }
def sub (a b : Iv) : Iv := { lo := subOpt a.lo b.hi, hi := subOpt a.hi b.lo }

theorem mem_top (v : Int) : top.mem v :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

theorem mem_closed {l h v : Int} (hl : l ≤ v) (hh : v ≤ h) : (closed l h).mem v :=
  ⟨(fun _ hx => by cases hx; exact hl), (fun _ hx => by cases hx; exact hh)⟩

theorem mem_singleton (v : Int) : (singleton v).mem v :=
  mem_closed (Int.le_refl v) (Int.le_refl v)

theorem mem_upper {h v : Int} (hh : v ≤ h) : (upper h).mem v :=
  ⟨(fun _ hx => nomatch hx), (fun _ hx => by cases hx; exact hh)⟩

theorem mem_lower {l v : Int} (hl : l ≤ v) : (lower l).mem v :=
  ⟨(fun _ hx => by cases hx; exact hl), (fun _ hx => nomatch hx)⟩

theorem subsumed_sound {sub sup : Iv} {v : Int}
    (hsub : subsumed sub sup = true) (hmem : sub.mem v) : sup.mem v := by
  unfold subsumed at hsub; simp only [Bool.and_eq_true] at hsub
  rcases hsub with ⟨hlo, hhi⟩; rcases hmem with ⟨mlo, mhi⟩
  constructor
  · intro l2 hl2; rw [hl2] at hlo
    cases h1 : sub.lo with
    | none => rw [h1] at hlo; cases hlo
    | some l1 => rw [h1] at hlo; exact Int.le_trans (of_decide_eq_true hlo) (mlo l1 h1)
  · intro h2 hh2; rw [hh2] at hhi
    cases h1 : sub.hi with
    | none => rw [h1] at hhi; cases hhi
    | some hi1 => rw [h1] at hhi; exact Int.le_trans (mhi hi1 h1) (of_decide_eq_true hhi)

theorem isect_sound {a b : Iv} {v : Int} (ha : a.mem v) (hb : b.mem v) : (isect a b).mem v := by
  rcases ha with ⟨alo, ahi⟩; rcases hb with ⟨blo, bhi⟩
  constructor
  · intro l hl; unfold isect maxOpt at hl
    cases h1 : a.lo <;> cases h2 : b.lo <;> simp only [h1, h2] at hl
    · cases hl
    · cases hl; exact blo l h2
    · cases hl; exact alo l h1
    · cases hl; split; exact blo _ h2; exact alo _ h1
  · intro h hh; unfold isect minOpt at hh
    cases h1 : a.hi <;> cases h2 : b.hi <;> simp only [h1, h2] at hh
    · cases hh
    · cases hh; exact bhi h h2
    · cases hh; exact ahi h h1
    · cases hh; split; exact ahi _ h1; exact bhi _ h2

theorem add_sound {a b : Iv} {x y : Int} (hx : a.mem x) (hy : b.mem y) :
    (add a b).mem (x + y) := by
  rcases hx with ⟨xlo, xhi⟩; rcases hy with ⟨ylo, yhi⟩
  constructor
  · intro l hl; unfold add addOpt at hl
    cases h1 : a.lo <;> cases h2 : b.lo <;> simp only [h1, h2] at hl <;> cases hl
    have := xlo _ h1; have := ylo _ h2; omega
  · intro h hh; unfold add addOpt at hh
    cases h1 : a.hi <;> cases h2 : b.hi <;> simp only [h1, h2] at hh <;> cases hh
    have := xhi _ h1; have := yhi _ h2; omega

theorem sub_sound {a b : Iv} {x y : Int} (hx : a.mem x) (hy : b.mem y) :
    (sub a b).mem (x - y) := by
  rcases hx with ⟨xlo, xhi⟩; rcases hy with ⟨ylo, yhi⟩
  constructor
  · intro l hl; unfold sub subOpt at hl
    cases h1 : a.lo <;> cases h2 : b.hi <;> simp only [h1, h2] at hl <;> cases hl
    have := xlo _ h1; have := yhi _ h2; omega
  · intro h hh; unfold sub subOpt at hh
    cases h1 : a.hi <;> cases h2 : b.lo <;> simp only [h1, h2] at hh <;> cases hh
    have := xhi _ h1; have := ylo _ h2; omega

end Iv

/-- Concrete runtime store and abstract static range environment. -/
abbrev CEnv := Var → Int
abbrev AEnv := Var → Iv

def CEnv.set (ce : CEnv) (x : Var) (v : Int) : CEnv := fun y => if y = x then v else ce y
def AEnv.set (ae : AEnv) (x : Var) (iv : Iv) : AEnv := fun y => if y = x then iv else ae y
def AEnv.refine (ae : AEnv) (x : Var) (iv : Iv) : AEnv := ae.set x (Iv.isect (ae x) iv)

/-- Core soundness invariant: every concrete value lies in its statically tracked interval. -/
def EnvSound (ae : AEnv) (ce : CEnv) : Prop := ∀ x : Var, (ae x).mem (ce x)

theorem envSound_set {ae : AEnv} {ce : CEnv} {x : Var} {iv : Iv} {v : Int}
    (hs : EnvSound ae ce) (hv : iv.mem v) : EnvSound (ae.set x iv) (ce.set x v) := by
  intro y; unfold AEnv.set CEnv.set; split; exact hv; exact hs y

theorem envSound_refine {ae : AEnv} {ce : CEnv} {x : Var} {iv : Iv}
    (hs : EnvSound ae ce) (hv : iv.mem (ce x)) : EnvSound (ae.refine x iv) ce := by
  intro y; unfold AEnv.refine AEnv.set; split
  · rename_i hxy; subst hxy; exact Iv.isect_sound (hs y) hv
  · exact hs y

/-- Integer expressions over literals, variables/struct fields, and addition/subtraction. -/
inductive Expr where
  | lit (n : Int) | var (x : Var) | add (a b : Expr) | sub (a b : Expr)
  deriving DecidableEq, Repr

def evalExpr (ce : CEnv) : Expr → Int
  | .lit n => n | .var x => ce x
  | .add a b => evalExpr ce a + evalExpr ce b
  | .sub a b => evalExpr ce a - evalExpr ce b

def evalExprIv (ae : AEnv) : Expr → Iv
  | .lit n => Iv.singleton n | .var x => ae x
  | .add a b => Iv.add (evalExprIv ae a) (evalExprIv ae b)
  | .sub a b => Iv.sub (evalExprIv ae a) (evalExprIv ae b)

/-- Theorem 1: Abstract interval expression evaluation is sound w.r.t. concrete evaluation. -/
theorem evalExprIv_sound {ae : AEnv} {ce : CEnv} (hs : EnvSound ae ce) :
    ∀ e : Expr, (evalExprIv ae e).mem (evalExpr ce e)
  | .lit n => Iv.mem_singleton n
  | .var x => hs x
  | .add a b => Iv.add_sound (evalExprIv_sound hs a) (evalExprIv_sound hs b)
  | .sub a b => Iv.sub_sound (evalExprIv_sound hs a) (evalExprIv_sound hs b)

/-- Boolean conditions appearing in `while`, `if`, and `match ... where` guards. -/
inductive Cond where
  | lt (a b : Expr) | le (a b : Expr) | gt (a b : Expr) | ge (a b : Expr) | eq (a b : Expr)
  | and (c1 c2 : Cond) | not (c : Cond)
  deriving DecidableEq, Repr

def evalCond (ce : CEnv) : Cond → Bool
  | .lt a b => decide (evalExpr ce a < evalExpr ce b)
  | .le a b => decide (evalExpr ce a ≤ evalExpr ce b)
  | .gt a b => decide (evalExpr ce a > evalExpr ce b)
  | .ge a b => decide (evalExpr ce a ≥ evalExpr ce b)
  | .eq a b => decide (evalExpr ce a = evalExpr ce b)
  | .and c1 c2 => evalCond ce c1 && evalCond ce c2
  | .not c => !(evalCond ce c)

/-- Single-sided variable narrowing helpers matching `narrow_one` in `static_range_eval_ext.zed`. -/
def refineExprUpper (ae : AEnv) (e : Expr) (oh : Option Int) (delta : Int) : AEnv :=
  match e, oh with | .var x, some h => ae.refine x (Iv.upper (h - delta)) | _, _ => ae

def refineExprLower (ae : AEnv) (e : Expr) (ol : Option Int) (delta : Int) : AEnv :=
  match e, ol with | .var x, some l => ae.refine x (Iv.lower (l + delta)) | _, _ => ae

def refineExprIv (ae : AEnv) (e : Expr) (iv : Iv) : AEnv :=
  match e with | .var x => ae.refine x iv | _ => ae

def narrowLt (ae : AEnv) (a b : Expr) : AEnv :=
  refineExprLower (refineExprUpper ae a (evalExprIv ae b).hi 1) b (evalExprIv ae a).lo 1

def narrowLe (ae : AEnv) (a b : Expr) : AEnv :=
  refineExprLower (refineExprUpper ae a (evalExprIv ae b).hi 0) b (evalExprIv ae a).lo 0

def narrowEq (ae : AEnv) (a b : Expr) : AEnv :=
  refineExprIv (refineExprIv ae a (evalExprIv ae b)) b (evalExprIv ae a)

/-- Condition environment narrowing matching `narrow_env_for_cond` in `static_range_eval.zed`. -/
def narrowEnv (ae : AEnv) : Cond → Bool → AEnv
  | .not c, truth => narrowEnv ae c (!truth)
  | .and c1 c2, true => narrowEnv (narrowEnv ae c1 true) c2 true
  | .and _ _, false => ae
  | .lt a b, true => narrowLt ae a b | .lt a b, false => narrowLe ae b a
  | .le a b, true => narrowLe ae a b | .le a b, false => narrowLt ae b a
  | .gt a b, true => narrowLt ae b a | .gt a b, false => narrowLe ae a b
  | .ge a b, true => narrowLe ae b a | .ge a b, false => narrowLt ae a b
  | .eq a b, true => narrowEq ae a b | .eq _ _, false => ae

theorem refineExprUpper_sound {ae : AEnv} {ce : CEnv} {e : Expr} {oh : Option Int} {d : Int}
    (hs : EnvSound ae ce) (hb : ∀ h, oh = some h → evalExpr ce e ≤ h - d) :
    EnvSound (refineExprUpper ae e oh d) ce := by
  unfold refineExprUpper
  cases e with
  | var x => cases oh with | none => exact hs | some h => exact envSound_refine hs (Iv.mem_upper (hb h rfl))
  | lit _ | add _ _ | sub _ _ => exact hs

theorem refineExprLower_sound {ae : AEnv} {ce : CEnv} {e : Expr} {ol : Option Int} {d : Int}
    (hs : EnvSound ae ce) (hb : ∀ l, ol = some l → l + d ≤ evalExpr ce e) :
    EnvSound (refineExprLower ae e ol d) ce := by
  unfold refineExprLower
  cases e with
  | var x => cases ol with | none => exact hs | some l => exact envSound_refine hs (Iv.mem_lower (hb l rfl))
  | lit _ | add _ _ | sub _ _ => exact hs

theorem refineExprIv_sound {ae : AEnv} {ce : CEnv} {e : Expr} {iv : Iv}
    (hs : EnvSound ae ce) (hm : iv.mem (evalExpr ce e)) : EnvSound (refineExprIv ae e iv) ce := by
  unfold refineExprIv
  cases e with | var x => exact envSound_refine hs hm | lit _ | add _ _ | sub _ _ => exact hs

theorem narrowLt_sound {ae : AEnv} {ce : CEnv} {a b : Expr}
    (hs : EnvSound ae ce) (hlt : evalExpr ce a < evalExpr ce b) : EnvSound (narrowLt ae a b) ce := by
  have ha := evalExprIv_sound hs a; have hb := evalExprIv_sound hs b
  apply refineExprLower_sound
  · exact refineExprUpper_sound hs (fun h hh => by have := hb.2 h hh; omega)
  · exact fun l hl => by have := ha.1 l hl; omega

theorem narrowLe_sound {ae : AEnv} {ce : CEnv} {a b : Expr}
    (hs : EnvSound ae ce) (hle : evalExpr ce a ≤ evalExpr ce b) : EnvSound (narrowLe ae a b) ce := by
  have ha := evalExprIv_sound hs a; have hb := evalExprIv_sound hs b
  apply refineExprLower_sound
  · exact refineExprUpper_sound hs (fun h hh => by have := hb.2 h hh; omega)
  · exact fun l hl => by have := ha.1 l hl; omega

theorem narrowEq_sound {ae : AEnv} {ce : CEnv} {a b : Expr}
    (hs : EnvSound ae ce) (heq : evalExpr ce a = evalExpr ce b) : EnvSound (narrowEq ae a b) ce :=
  refineExprIv_sound (refineExprIv_sound hs (heq ▸ evalExprIv_sound hs b)) (heq ▸ evalExprIv_sound hs a)

/-- Theorem 2: General condition narrowing is sound for every condition and polarity. -/
theorem narrowEnv_sound {ae : AEnv} {ce : CEnv} (c : Cond) (truth : Bool)
    (hs : EnvSound ae ce) (hc : evalCond ce c = truth) : EnvSound (narrowEnv ae c truth) ce := by
  induction c generalizing ae truth with
  | not c ih =>
    apply ih (!truth) hs
    simp only [evalCond] at hc; cases truth <;> cases h : evalCond ce c <;> simp_all
  | and c1 c2 ih1 ih2 =>
    cases truth with
    | false => exact hs
    | true => simp only [evalCond, Bool.and_eq_true] at hc; exact ih2 true (ih1 true hs hc.1) hc.2
  | lt a b =>
    cases truth <;> simp only [evalCond] at hc
    · exact narrowLe_sound hs (by simp only [decide_eq_false_iff_not] at hc; omega)
    · exact narrowLt_sound hs (of_decide_eq_true hc)
  | le a b =>
    cases truth <;> simp only [evalCond] at hc
    · exact narrowLt_sound hs (by simp only [decide_eq_false_iff_not] at hc; omega)
    · exact narrowLe_sound hs (of_decide_eq_true hc)
  | gt a b =>
    cases truth <;> simp only [evalCond] at hc
    · exact narrowLe_sound hs (by simp only [decide_eq_false_iff_not] at hc; omega)
    · exact narrowLt_sound hs (by have := of_decide_eq_true hc; omega)
  | ge a b =>
    cases truth <;> simp only [evalCond] at hc
    · exact narrowLt_sound hs (by simp only [decide_eq_false_iff_not] at hc; omega)
    · exact narrowLe_sound hs (by have := of_decide_eq_true hc; omega)
  | eq a b =>
    cases truth <;> simp only [evalCond] at hc
    · exact hs
    · exact narrowEq_sound hs (of_decide_eq_true hc)

/-- Theorem 3: `while i < N` narrows `i` soundly inside the loop body, proving `i ≤ N - 1`. -/
theorem while_lt_body_sound {ae : AEnv} {ce : CEnv} {i : Var} {nExpr : Expr} {N : Int}
    (hs : EnvSound ae ce) (hN : (evalExprIv ae nExpr).hi = some N)
    (hcond : evalCond ce (.lt (.var i) nExpr) = true) :
    EnvSound (narrowEnv ae (.lt (.var i) nExpr) true) ce ∧ ce i ≤ N - 1 := by
  refine ⟨narrowEnv_sound (.lt (.var i) nExpr) true hs hcond, ?_⟩
  have hlt : ce i < evalExpr ce nExpr := of_decide_eq_true hcond
  have hnb : evalExpr ce nExpr ≤ N := (evalExprIv_sound hs nExpr).2 N hN
  omega

/-- Concrete multi-step execution of a loop updating variable `x` while `cond` holds. -/
def runLoop (x : Var) (cond : Cond) (updE : Expr) : Nat → CEnv → CEnv
  | 0, ce => ce
  | k + 1, ce => if evalCond ce cond = true then runLoop x cond updE k (ce.set x (evalExpr ce updE)) else ce

/-- Static inductive check for an annotated loop variable (`initial x : iv = initE; while cond; x' = updE`). -/
def checkAnnotatedLoop (ae0 : AEnv) (x : Var) (iv : Iv) (initE : Expr) (cond : Cond) (updE : Expr) : Bool :=
  Iv.subsumed (evalExprIv ae0 initE) iv &&
  Iv.subsumed (evalExprIv (narrowEnv (ae0.set x iv) cond true) updE) iv

/-- Theorem 4: Inductive preservation & soundness of annotated loop variables across arbitrary iterations. -/
theorem annotated_loop_invariant_sound {ae0 : AEnv} {ce0 : CEnv}
    {x : Var} {iv : Iv} {initE : Expr} {cond : Cond} {updE : Expr}
    (hs0 : EnvSound ae0 ce0) (hchk : checkAnnotatedLoop ae0 x iv initE cond updE = true) :
    ∀ fuel : Nat,
      EnvSound (ae0.set x iv) (runLoop x cond updE fuel (ce0.set x (evalExpr ce0 initE))) := by
  unfold checkAnnotatedLoop at hchk; simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hInitSub, hUpdSub⟩
  have hBase : EnvSound (ae0.set x iv) (ce0.set x (evalExpr ce0 initE)) :=
    envSound_set hs0 (Iv.subsumed_sound hInitSub (evalExprIv_sound hs0 initE))
  have hStep : ∀ fuel ce, EnvSound (ae0.set x iv) ce →
      EnvSound (ae0.set x iv) (runLoop x cond updE fuel ce) := by
    intro fuel; induction fuel with
    | zero => intro ce hs; exact hs
    | succ k ih =>
      intro ce hs; unfold runLoop; split
      · rename_i hc
        have hsBody := narrowEnv_sound cond true hs hc
        have hUpdMem := Iv.subsumed_sound hUpdSub (evalExprIv_sound hsBody updE)
        have hNext : EnvSound ((ae0.set x iv).set x iv) (ce.set x (evalExpr ce updE)) :=
          envSound_set hs hUpdMem
        apply ih; intro y; have hy := hNext y; unfold AEnv.set at hy ⊢; split at hy <;> simp_all
      · exact hs
  intro fuel; exact hStep fuel _ hBase

/-- Theorem 5: `match` arm pattern binding + `where` guard narrowing is sound in the arm body. -/
theorem match_where_guard_sound {ae : AEnv} {ce : CEnv}
    {patVar : Var} {scrutE : Expr} {guard : Cond}
    (hs : EnvSound ae ce) (hguard : evalCond (ce.set patVar (evalExpr ce scrutE)) guard = true) :
    EnvSound (narrowEnv (ae.set patVar (evalExprIv ae scrutE)) guard true)
             (ce.set patVar (evalExpr ce scrutE)) :=
  narrowEnv_sound guard true (envSound_set hs (evalExprIv_sound hs scrutE)) hguard

/-- Bind declared ranged struct fields `base.fld` into abstract and concrete environments. -/
def bindStructFieldsA (base : String) (fields : List (String × Iv)) (ae : AEnv) : AEnv :=
  fields.foldl (fun acc (f, iv) => acc.set (.field base f) iv) ae

def bindStructFieldsC (base : String) (vals : List (String × Int)) (ce : CEnv) : CEnv :=
  vals.foldl (fun acc (f, v) => acc.set (.field base f) v) ce

inductive StructValsConform : List (String × Iv) → List (String × Int) → Prop where
  | nil : StructValsConform [] []
  | cons {f : String} {iv : Iv} {v : Int} {fs : List (String × Iv)} {vs : List (String × Int)} :
      iv.mem v → StructValsConform fs vs → StructValsConform ((f, iv) :: fs) ((f, v) :: vs)

/-- Theorem 6: Struct field range propagation preserves environment soundness for all fields. -/
theorem struct_fields_bind_sound {base : String}
    {fs : List (String × Iv)} {vs : List (String × Int)} (hconf : StructValsConform fs vs) :
    ∀ {ae : AEnv} {ce : CEnv}, EnvSound ae ce →
      EnvSound (bindStructFieldsA base fs ae) (bindStructFieldsC base vs ce) := by
  induction hconf with
  | nil => intro _ _ hs; exact hs
  | cons hmem _ ih => intro _ _ hs; exact ih (envSound_set hs hmem)

/-- Theorem 7: `for i in lo..<hi` induction variable (with optional `where` guard) is sound. -/
theorem for_half_open_range_sound {ae : AEnv} {ce : CEnv}
    {i : Var} {lo hi k : Int} {guard : Option Cond}
    (hs : EnvSound ae ce) (hlo : lo ≤ k) (hhi : k < hi)
    (hguard : ∀ g, guard = some g → evalCond (ce.set i k) g = true) :
    let ae0 := ae.set i (Iv.closed lo (hi - 1))
    EnvSound (match guard with | none => ae0 | some g => narrowEnv ae0 g true) (ce.set i k) := by
  have hk : (Iv.closed lo (hi - 1)).mem k := Iv.mem_closed hlo (by omega)
  have hs0 : EnvSound (ae.set i (Iv.closed lo (hi - 1))) (ce.set i k) := envSound_set hs hk
  cases guard with
  | none => exact hs0
  | some g => exact narrowEnv_sound g true hs0 (hguard g rfl)

/-! ## Concrete Negative-Control Counterexamples (Why Buggy Variants Fail) -/

/-- Buggy loop checker that validates only `initial` and omits the inductive update check. -/
def buggyCheckLoopInitOnly (ae0 : AEnv) (iv : Iv) (initE : Expr) : Bool :=
  Iv.subsumed (evalExprIv ae0 initE) iv

/-- Theorem 8 (Negative Control 1): Init-only loop checking without update invariant is UNSOUND
    (`x = 0; while x < 10; x' = x + 6` reaches `x = 12 ∉ [0, 10]` at step 2). -/
theorem buggy_loop_init_only_unsound :
    let x := Var.localVar "x"; let iv := Iv.closed 0 10
    let initE := Expr.lit 0; let cond := Cond.lt (.var x) (.lit 10)
    let updE := Expr.add (.var x) (.lit 6)
    let ae0 : AEnv := fun _ => Iv.top; let ce0 : CEnv := fun _ => 0
    EnvSound ae0 ce0 ∧ buggyCheckLoopInitOnly ae0 iv initE = true ∧
    checkAnnotatedLoop ae0 x iv initE cond updE = false ∧
    ¬ EnvSound (ae0.set x iv) (runLoop x cond updE 2 (ce0.set x (evalExpr ce0 initE))) := by
  refine ⟨fun _ => Iv.mem_top _, by decide, by decide, ?_⟩
  intro hSound
  have hhi := (hSound (Var.localVar "x")).2 10 rfl
  simp only [evalExpr] at hhi
  have hval : runLoop (Var.localVar "x") (Cond.lt (.var (Var.localVar "x")) (.lit 10))
      (Expr.add (.var (Var.localVar "x")) (.lit 6)) 2
      (CEnv.set (fun _ => 0) (Var.localVar "x") 0) (Var.localVar "x") = 12 := by decide
  omega

/-- Theorem 9 (Negative Control 2): Narrowing by a `match ... where` guard BEFORE evaluating the
    guard (rather than only inside the arm body) is UNSOUND when the scrutinee fails the guard. -/
theorem buggy_match_guard_pre_narrow_unsound :
    let x := Var.localVar "x"; let ae : AEnv := fun _ => Iv.top
    let ce : CEnv := CEnv.set (fun _ => 0) x 20; let guard := Cond.lt (.var x) (.lit 10)
    EnvSound ae ce ∧ evalCond ce guard = false ∧ ¬ EnvSound (narrowEnv ae guard true) ce := by
  refine ⟨fun _ => Iv.mem_top _, by decide, ?_⟩
  intro hSound
  have hhi := (hSound (Var.localVar "x")).2 9 rfl
  have hval : CEnv.set (fun _ => 0) (Var.localVar "x") 20 (Var.localVar "x") = 20 := by decide
  omega

/-- Buggy `while i < N` negation that narrows the false branch using `i > N` instead of `i ≥ N`. -/
def buggyNarrowLtFalse (ae : AEnv) (a b : Expr) : AEnv := narrowLt ae b a

/-- Theorem 10 (Negative Control 3): Mis-negating `i < N` as `i > N` (strict instead of `≥`)
    is UNSOUND at the exact loop-exit boundary `i = N`. -/
theorem buggy_while_lt_negation_unsound :
    let i := Var.localVar "i"; let ae : AEnv := fun _ => Iv.top
    let ce : CEnv := CEnv.set (fun _ => 0) i 10; let cond := Cond.lt (.var i) (.lit 10)
    EnvSound ae ce ∧ evalCond ce cond = false ∧
    ¬ EnvSound (buggyNarrowLtFalse ae (.var i) (.lit 10)) ce := by
  refine ⟨fun _ => Iv.mem_top _, by decide, ?_⟩
  intro hSound
  have hlo := (hSound (Var.localVar "i")).1 11 rfl
  have hval : CEnv.set (fun _ => 0) (Var.localVar "i") 10 (Var.localVar "i") = 10 := by decide
  omega

end Stage1S36StaticRangeLoopEnvSound

#print axioms Stage1S36StaticRangeLoopEnvSound.evalExprIv_sound
#print axioms Stage1S36StaticRangeLoopEnvSound.narrowEnv_sound
#print axioms Stage1S36StaticRangeLoopEnvSound.while_lt_body_sound
#print axioms Stage1S36StaticRangeLoopEnvSound.annotated_loop_invariant_sound
#print axioms Stage1S36StaticRangeLoopEnvSound.match_where_guard_sound
#print axioms Stage1S36StaticRangeLoopEnvSound.struct_fields_bind_sound
#print axioms Stage1S36StaticRangeLoopEnvSound.for_half_open_range_sound
#print axioms Stage1S36StaticRangeLoopEnvSound.buggy_loop_init_only_unsound
#print axioms Stage1S36StaticRangeLoopEnvSound.buggy_match_guard_pre_narrow_unsound
#print axioms Stage1S36StaticRangeLoopEnvSound.buggy_while_lt_negation_unsound
