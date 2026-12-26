/-
  Wave 66 — ZED-014: Semantic Preservation (Futamura Projection 1 Soundness) of Surface
  `mix(fn, static_arg)` Specializing Static Branches While Preserving Dynamic Argument Semantics
  (`verify/lean/GenieZed014SurfaceMixPartialEvalSound.lean`).

  Standalone, zero-trust Lean 4.36.0 proof (pure `Init` only; zero Mathlib; zero
  `sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/`partial`/`native_decide`):
  models surface `mix(fn, static_arg)` partial evaluation (`Expr`, `MatchArms`, `SurfaceFn`,
  `ResidualFn`, failure-as-data `ErrAtom`, purity admission, static branch & tag-dispatch
  elimination, lexical shadow clearing, and Jones's "The Trick"), proves Futamura Projection 1
  soundness (`surfaceMix_futamura1_sound`), and gives executable refutations (`CE1`–`CE6`).
-/
namespace ZedMix014

/-! ## 1. Surface IR, Values, Failure Atoms & Purity Model -/
abbrev Var := Nat
inductive ErrAtom where | divByZero | typeMismatch | unboundVar deriving DecidableEq, Repr
inductive Val where
  | int (n : Int) | bool (b : Bool) | tag (k : Nat) | err (e : ErrAtom)
  deriving DecidableEq, Repr
inductive BinOp where | add | sub | mul | eq | lt | div deriving DecidableEq, Repr

mutual
  inductive Expr where
    | lit (v : Val) | var (x : Var) | neg (e : Expr)
    | binop (op : BinOp) (lhs rhs : Expr) | ite (cond thenE elseE : Expr)
    | matchTag (scrut : Expr) (arms : MatchArms) (dflt : Expr)
    | letIn (x : Var) (rhs body : Expr) | effectRead (portId : Nat)
    deriving DecidableEq, Repr
  inductive MatchArms where
    | nil | cons (tag : Nat) (arm : Expr) (rest : MatchArms)
    deriving DecidableEq, Repr
end
structure SurfaceFn where
  staticParam : Var
  dynParam : Var
  body : Expr
  deriving DecidableEq, Repr
structure ResidualFn where
  dynParam : Var
  body : Expr
  deriving DecidableEq, Repr

/-! ## 2. Reference Big-Step Semantics & Purity Predicate -/
abbrev Env := Var → Option Val
abbrev PortOracle := Nat → Val
def envEmpty : Env := fun _ => none
def envUpdate (ρ : Env) (x : Var) (v : Val) : Env := fun y => if y == x then some v else ρ y
def evalNeg : Val → Val
  | .int n => .int (-n) | .bool b => .bool (!b) | .err e => .err e | .tag _ => .err .typeMismatch
def evalBinOp (op : BinOp) (v1 v2 : Val) : Val :=
  match v1, v2 with
  | .err e, _ | _, .err e => .err e
  | .int a, .int b => match op with
      | .add => .int (a + b) | .sub => .int (a - b) | .mul => .int (a * b)
      | .eq  => .bool (a == b) | .lt => .bool (a < b)
      | .div => if b == 0 then .err .divByZero else .int (a / b)
  | .bool a, .bool b => match op with | .eq => .bool (a == b) | _ => .err .typeMismatch
  | .tag a, .tag b   => match op with | .eq => .bool (a == b) | _ => .err .typeMismatch
  | _, _ => .err .typeMismatch

mutual
  def evalExpr (oracle : PortOracle) (ρ : Env) : Expr → Val
    | .lit v => v
    | .var x => match ρ x with | some v => v | none => .err .unboundVar
    | .neg e => evalNeg (evalExpr oracle ρ e)
    | .binop op l r => evalBinOp op (evalExpr oracle ρ l) (evalExpr oracle ρ r)
    | .ite c t e => match evalExpr oracle ρ c with
        | .bool true => evalExpr oracle ρ t | .bool false => evalExpr oracle ρ e
        | .err err => .err err | _ => .err .typeMismatch
    | .matchTag s arms dflt => match evalExpr oracle ρ s with
        | .tag k => match evalArms oracle ρ k arms with
            | some v => v | none => evalExpr oracle ρ dflt
        | .err err => .err err | _ => .err .typeMismatch
    | .letIn x rhs body => evalExpr oracle (envUpdate ρ x (evalExpr oracle ρ rhs)) body
    | .effectRead p => oracle p
  def evalArms (oracle : PortOracle) (ρ : Env) (k : Nat) : MatchArms → Option Val
    | .nil => none
    | .cons t e rest => if t == k then some (evalExpr oracle ρ e) else evalArms oracle ρ k rest
end
mutual
  def isPure : Expr → Bool
    | .lit _ | .var _ => true | .neg e => isPure e
    | .binop _ l r => isPure l && isPure r | .ite c t e => isPure c && isPure t && isPure e
    | .matchTag s arms dflt => isPure s && isPureArms arms && isPure dflt
    | .letIn _ rhs body => isPure rhs && isPure body | .effectRead _ => false
  def isPureArms : MatchArms → Bool
    | .nil => true | .cons _ e rest => isPure e && isPureArms rest
end
def evalFn (oracle : PortOracle) (f : SurfaceFn) (sVal dVal : Val) : Val :=
  evalExpr oracle (envUpdate (envUpdate envEmpty f.staticParam sVal) f.dynParam dVal) f.body
def evalResidual (oracle : PortOracle) (rf : ResidualFn) (dVal : Val) : Val :=
  evalExpr oracle (envUpdate envEmpty rf.dynParam dVal) rf.body

/-! ## 3. Surface `mix` Partial Evaluator (Static Branch & Dispatch Specialization) -/
abbrev StaticEnv := Var → Option Val
def senvEmpty : StaticEnv := fun _ => none
def senvUpdate (σ : StaticEnv) (x : Var) (v : Option Val) : StaticEnv :=
  fun y => if y == x then v else σ y

mutual
  def peExpr (σ : StaticEnv) : Expr → Expr
    | .lit v => .lit v
    | .var x => match σ x with | some v => .lit v | none => .var x
    | .neg e => match peExpr σ e with | .lit v => .lit (evalNeg v) | e' => .neg e'
    | .binop op l r => match peExpr σ l, peExpr σ r with
        | .lit v1, .lit v2 => .lit (evalBinOp op v1 v2)
        | .lit (.err e), _ => .lit (.err e) | l', r' => .binop op l' r'
    | .ite c t e => match peExpr σ c with
        | .lit (.bool true) => peExpr σ t | .lit (.bool false) => peExpr σ e
        | .lit (.err err) => .lit (.err err) | .lit _ => .lit (.err .typeMismatch)
        | c' => .ite c' (peExpr σ t) (peExpr σ e)
    | .matchTag s arms dflt => match peExpr σ s with
        | .lit (.tag k) => match peSelectArm σ k arms with | some e' => e' | none => peExpr σ dflt
        | .lit (.err err) => .lit (.err err) | .lit _ => .lit (.err .typeMismatch)
        | s' => .matchTag s' (peArms σ arms) (peExpr σ dflt)
    | .letIn x rhs body => match peExpr σ rhs with
        | .lit v => peExpr (senvUpdate σ x (some v)) body
        | rhs'   => .letIn x rhs' (peExpr (senvUpdate σ x none) body)
    | .effectRead p => .effectRead p
  def peSelectArm (σ : StaticEnv) (k : Nat) : MatchArms → Option Expr
    | .nil => none
    | .cons t e rest => if t == k then some (peExpr σ e) else peSelectArm σ k rest
  def peArms (σ : StaticEnv) : MatchArms → MatchArms
    | .nil => .nil | .cons t e rest => .cons t (peExpr σ e) (peArms σ rest)
end
def surfaceMix (f : SurfaceFn) (sVal : Val) : Option ResidualFn :=
  if f.staticParam != f.dynParam && isPure f.body then
    some ⟨f.dynParam, peExpr (senvUpdate senvEmpty f.staticParam (some sVal)) f.body⟩
  else none

def mkTrickArms (σ : StaticEnv) (x : Var) (body : Expr) : List Nat → MatchArms
  | [] => .nil
  | k :: rest => .cons k (peExpr (senvUpdate σ x (some (.tag k))) body) (mkTrickArms σ x body rest)
/-- Jones's "The Trick": finite-domain specialization over a known tag set `dom`. -/
def applyTheTrick (σ : StaticEnv) (x : Var) (dom : List Nat) (body : Expr) : Expr :=
  .matchTag (.var x) (mkTrickArms σ x body dom) body

/-! ## 4. Soundness Invariant & Core Preservation Proofs -/
def EnvMatch (σ : StaticEnv) (ρRes ρFull : Env) : Prop :=
  (∀ x v, σ x = some v → ρFull x = some v) ∧ (∀ x, σ x = none → ρRes x = ρFull x)

theorem envMatch_update_static {σ : StaticEnv} {ρRes ρFull : Env} {x : Var} {v : Val}
    (h : EnvMatch σ ρRes ρFull) : EnvMatch (senvUpdate σ x (some v)) ρRes (envUpdate ρFull x v) := by
  constructor
  · intro y w hy; unfold senvUpdate at hy; unfold envUpdate
    by_cases hyx : y == x <;> simp [hyx] at hy ⊢; · exact hy
    · exact h.1 y w hy
  · intro y hy; unfold senvUpdate at hy; unfold envUpdate
    by_cases hyx : y == x <;> simp [hyx] at hy ⊢; exact h.2 y hy

theorem envMatch_update_dyn {σ : StaticEnv} {ρRes ρFull : Env} {x : Var} {v : Val}
    (h : EnvMatch σ ρRes ρFull) :
    EnvMatch (senvUpdate σ x none) (envUpdate ρRes x v) (envUpdate ρFull x v) := by
  constructor
  · intro y w hy; unfold senvUpdate at hy; unfold envUpdate
    by_cases hyx : y == x <;> simp [hyx] at hy ⊢; exact h.1 y w hy
  · intro y hy; unfold senvUpdate at hy; unfold envUpdate
    by_cases hyx : y == x <;> simp [hyx] at hy ⊢; exact h.2 y hy

theorem envMatch_mix_init {sParam dParam : Var} {sVal dVal : Val} (hne : sParam ≠ dParam) :
    EnvMatch (senvUpdate senvEmpty sParam (some sVal)) (envUpdate envEmpty dParam dVal)
             (envUpdate (envUpdate envEmpty sParam sVal) dParam dVal) := by
  constructor
  · intro y w hy; unfold senvUpdate senvEmpty at hy
    by_cases hys : y == sParam
    · simp [hys] at hy; subst hy; have hyEq : y = sParam := beq_iff_eq.mp hys; subst hyEq
      simp [envUpdate, beq_false_of_ne hne]
    · simp [hys] at hy
  · intro y hy; unfold senvUpdate senvEmpty at hy
    by_cases hys : y == sParam
    · simp [hys] at hy
    · unfold envUpdate; by_cases hyd : y == dParam <;> simp [hyd, hys]

private theorem evalBinOp_err_left (op : BinOp) (e : ErrAtom) (v : Val) :
    evalBinOp op (.err e) v = .err e := by cases v <;> rfl

mutual
  theorem peExpr_sound (oracle : PortOracle) (σ : StaticEnv) (ρRes ρFull : Env)
      (h : EnvMatch σ ρRes ρFull) :
      ∀ (e : Expr), evalExpr oracle ρRes (peExpr σ e) = evalExpr oracle ρFull e
    | .lit _ | .effectRead _ => rfl
    | .var x => by
        simp only [peExpr]; cases hσ : σ x with
        | none => simp [evalExpr, h.2 x hσ] | some v => simp [evalExpr, h.1 x v hσ]
    | .neg e => by
        simp only [peExpr]; have ih := peExpr_sound oracle σ ρRes ρFull h e
        cases hpe : peExpr σ e <;> simp [evalExpr, ← ih, hpe]
    | .binop op l r => by
        simp only [peExpr]
        have ihl := peExpr_sound oracle σ ρRes ρFull h l
        have ihr := peExpr_sound oracle σ ρRes ρFull h r
        cases hpl : peExpr σ l with
        | lit v1 => cases v1 with
            | err e => cases hpr : peExpr σ r <;>
                simp [evalExpr, ← ihl, ← ihr, hpl, hpr, evalBinOp_err_left]
            | int _ | bool _ | tag _ => cases hpr : peExpr σ r <;>
                simp [evalExpr, ← ihl, ← ihr, hpl, hpr]
        | var _ | neg _ | binop _ _ _ | ite _ _ _ | matchTag _ _ _ | letIn _ _ _ | effectRead _ =>
            cases hpr : peExpr σ r <;> simp [evalExpr, ← ihl, ← ihr, hpl, hpr]
    | .ite c t e => by
        simp only [peExpr]
        have ihc := peExpr_sound oracle σ ρRes ρFull h c
        have iht := peExpr_sound oracle σ ρRes ρFull h t
        have ihe := peExpr_sound oracle σ ρRes ρFull h e
        cases hpc : peExpr σ c with
        | lit v => cases v with
            | bool b => cases b <;> simp [evalExpr, ← ihc, hpc, iht, ihe]
            | err _ | int _ | tag _ => simp [evalExpr, ← ihc, hpc]
        | var _ | neg _ | binop _ _ _ | ite _ _ _ | matchTag _ _ _ | letIn _ _ _ | effectRead _ =>
            rw [hpc] at ihc; rw [evalExpr, ihc]; rw [evalExpr]
            cases evalExpr oracle ρFull c with
            | bool b => cases b <;> simp [iht, ihe] | err _ | int _ | tag _ => rfl
    | .matchTag s arms dflt => by
        simp only [peExpr]
        have ihs := peExpr_sound oracle σ ρRes ρFull h s
        have ihd := peExpr_sound oracle σ ρRes ρFull h dflt
        cases hps : peExpr σ s with
        | lit v => cases v with
            | tag k =>
                have ha := peSelectArm_sound oracle σ ρRes ρFull h k arms
                simp only [evalExpr, ← ihs, hps]
                cases hsel : peSelectArm σ k arms with
                | none => simp [hsel] at ha; simp [← ha, ihd]
                | some e' => simp [hsel] at ha; simp [← ha]
            | err _ | int _ | bool _ => simp [evalExpr, ← ihs, hps]
        | var _ | neg _ | binop _ _ _ | ite _ _ _ | matchTag _ _ _ | letIn _ _ _ | effectRead _ =>
            rw [hps] at ihs; rw [evalExpr, ihs]; rw [evalExpr]
            cases evalExpr oracle ρFull s with
            | tag k =>
                dsimp only; rw [peArms_sound oracle σ ρRes ρFull h k arms]
                cases evalArms oracle ρFull k arms <;> simp [ihd]
            | err _ | int _ | bool _ => rfl
    | .letIn x rhs body => by
        simp only [peExpr]; have ihr := peExpr_sound oracle σ ρRes ρFull h rhs
        cases hpr : peExpr σ rhs with
        | lit v =>
            have hrv : evalExpr oracle ρFull rhs = v := by simpa [evalExpr, hpr] using ihr.symm
            simp only [evalExpr, hrv]
            exact peExpr_sound oracle (senvUpdate σ x (some v)) ρRes (envUpdate ρFull x v)
              (envMatch_update_static h) body
        | var _ | neg _ | binop _ _ _ | ite _ _ _ | matchTag _ _ _ | letIn _ _ _ | effectRead _ =>
            rw [hpr] at ihr; rw [evalExpr, ihr]; rw [evalExpr]
            exact peExpr_sound oracle (senvUpdate σ x none)
              (envUpdate ρRes x (evalExpr oracle ρFull rhs))
              (envUpdate ρFull x (evalExpr oracle ρFull rhs)) (envMatch_update_dyn h) body
  theorem peSelectArm_sound (oracle : PortOracle) (σ : StaticEnv) (ρRes ρFull : Env)
      (h : EnvMatch σ ρRes ρFull) (k : Nat) :
      ∀ (arms : MatchArms),
        (peSelectArm σ k arms).map (evalExpr oracle ρRes) = evalArms oracle ρFull k arms
    | .nil => rfl
    | .cons t e rest => by
        simp only [peSelectArm, evalArms]; by_cases htk : t == k
        · simp [htk, peExpr_sound oracle σ ρRes ρFull h e]
        · simp [htk, peSelectArm_sound oracle σ ρRes ρFull h k rest]
  theorem peArms_sound (oracle : PortOracle) (σ : StaticEnv) (ρRes ρFull : Env)
      (h : EnvMatch σ ρRes ρFull) (k : Nat) :
      ∀ (arms : MatchArms), evalArms oracle ρRes k (peArms σ arms) = evalArms oracle ρFull k arms
    | .nil => rfl
    | .cons t e rest => by
        simp only [peArms, evalArms]; by_cases htk : t == k
        · simp [htk, peExpr_sound oracle σ ρRes ρFull h e]
        · simp [htk, peArms_sound oracle σ ρRes ρFull h k rest]
end
/-! ## 5. Purity Oracle Independence, Futamura Projection 1 & The Trick -/
mutual
  theorem evalExpr_pure_oracle_indep (o1 o2 : PortOracle) (ρ : Env) :
      ∀ (e : Expr), isPure e = true → evalExpr o1 ρ e = evalExpr o2 ρ e
    | .lit _, _ | .var _, _ => rfl
    | .neg e, hp => by simp only [evalExpr]; rw [evalExpr_pure_oracle_indep o1 o2 ρ e hp]
    | .binop _ l r, hp => by
        simp only [isPure, Bool.and_eq_true] at hp; simp only [evalExpr]
        rw [evalExpr_pure_oracle_indep o1 o2 ρ l hp.1, evalExpr_pure_oracle_indep o1 o2 ρ r hp.2]
    | .ite c t e, hp => by
        simp only [isPure, Bool.and_eq_true] at hp; simp only [evalExpr]
        rw [evalExpr_pure_oracle_indep o1 o2 ρ c hp.1.1]
        cases evalExpr o2 ρ c with
        | bool b =>
            cases b
            · exact evalExpr_pure_oracle_indep o1 o2 ρ e hp.2
            · exact evalExpr_pure_oracle_indep o1 o2 ρ t hp.1.2
        | err _ | int _ | tag _ => rfl
    | .matchTag s arms dflt, hp => by
        simp only [isPure, Bool.and_eq_true] at hp; simp only [evalExpr]
        rw [evalExpr_pure_oracle_indep o1 o2 ρ s hp.1.1]
        cases evalExpr o2 ρ s with
        | tag k =>
            dsimp only; rw [evalArms_pure_oracle_indep o1 o2 ρ k arms hp.1.2]
            cases evalArms o2 ρ k arms
            · exact evalExpr_pure_oracle_indep o1 o2 ρ dflt hp.2
            · rfl
        | err _ | int _ | bool _ => rfl
    | .letIn x rhs body, hp => by
        simp only [isPure, Bool.and_eq_true] at hp; simp only [evalExpr]
        rw [evalExpr_pure_oracle_indep o1 o2 ρ rhs hp.1]
        exact evalExpr_pure_oracle_indep o1 o2 (envUpdate ρ x (evalExpr o2 ρ rhs)) body hp.2
    | .effectRead _, hp => by simp [isPure] at hp
  theorem evalArms_pure_oracle_indep (o1 o2 : PortOracle) (ρ : Env) (k : Nat) :
      ∀ (arms : MatchArms), isPureArms arms = true →
        evalArms o1 ρ k arms = evalArms o2 ρ k arms
    | .nil, _ => rfl
    | .cons t e rest, ha => by
        simp only [isPureArms, Bool.and_eq_true] at ha; simp only [evalArms]
        by_cases htk : t == k
        · simp [htk, evalExpr_pure_oracle_indep o1 o2 ρ e ha.1]
        · simp [htk, evalArms_pure_oracle_indep o1 o2 ρ k rest ha.2]
end
/-- **Futamura Projection 1 Soundness (ZED-014):**
    Whenever `surfaceMix f sVal = some rf`, running `rf` on any dynamic argument `dVal` matches
    `evalFn f sVal dVal` identically, independent of runtime port oracles. -/
theorem surfaceMix_futamura1_sound {f : SurfaceFn} {sVal : Val} {rf : ResidualFn}
    (hmix : surfaceMix f sVal = some rf) (dVal : Val) (o1 o2 : PortOracle) :
    evalResidual o1 rf dVal = evalFn o2 f sVal dVal := by
  unfold surfaceMix at hmix; split at hmix
  · next hcond =>
      simp only [Option.some.injEq] at hmix; subst hmix
      simp only [Bool.and_eq_true, bne_iff_ne] at hcond; rcases hcond with ⟨hne, hpure⟩
      unfold evalResidual evalFn
      rw [peExpr_sound o1 _ _ _ (envMatch_mix_init hne) f.body]
      exact evalExpr_pure_oracle_indep o1 o2 _ f.body hpure
  · simp at hmix

theorem static_branch_pruned_true (σ : StaticEnv) (c t e : Expr)
    (hc : peExpr σ c = .lit (.bool true)) : peExpr σ (.ite c t e) = peExpr σ t := by
  simp [peExpr, hc]
theorem static_branch_pruned_false (σ : StaticEnv) (c t e : Expr)
    (hc : peExpr σ c = .lit (.bool false)) : peExpr σ (.ite c t e) = peExpr σ e := by
  simp [peExpr, hc]
theorem static_matchTag_eliminated (σ : StaticEnv) (s : Expr) (arms : MatchArms) (dflt : Expr)
    (k : Nat) (e' : Expr) (hs : peExpr σ s = .lit (.tag k)) (ha : peSelectArm σ k arms = some e') :
    peExpr σ (.matchTag s arms dflt) = e' := by simp [peExpr, hs, ha]

theorem theTrick_finite_domain_sound (oracle : PortOracle) (σ : StaticEnv) (ρ : Env)
    (h : EnvMatch σ ρ ρ) (x : Var) (dom : List Nat) (body : Expr) (k : Nat)
    (hx : ρ x = some (.tag k)) :
    evalExpr oracle ρ (applyTheTrick σ x dom body) = evalExpr oracle ρ body := by
  unfold applyTheTrick; simp only [evalExpr, hx]
  induction dom with
  | nil => rfl
  | cons d rest ih =>
      simp only [mkTrickArms, evalArms]; by_cases hdk : d == k
      · simp only [hdk, ↓reduceIte]
        have hdeq : d = k := beq_iff_eq.mp hdk; subst hdeq
        have hm : EnvMatch (senvUpdate σ x (some (.tag d))) ρ ρ := by
          constructor
          · intro y w hy; unfold senvUpdate at hy
            by_cases hyx : y == x
            · simp [hyx] at hy; subst hy; have hyEq : y = x := beq_iff_eq.mp hyx
              subst hyEq; exact hx
            · simp [hyx] at hy; exact h.1 y w hy
          · intro _ _; rfl
        exact peExpr_sound oracle (senvUpdate σ x (some (.tag d))) ρ ρ hm body
      · simp only [hdk, Bool.false_eq_true, ↓reduceIte]; exact ih

/-! ## 6. Futamura 1 Witness & Executable Counterexamples (`CE1`–`CE6`) -/
def zeroOracle : PortOracle := fun _ => .int 0
def oneOracle : PortOracle := fun _ => .int 1
def tinyInterp : SurfaceFn :=
  ⟨0, 1, .matchTag (.var 0)
    (.cons 0 (.binop .add (.binop .mul (.lit (.int 2)) (.var 1)) (.lit (.int 1)))
    (.cons 1 (.binop .sub (.var 1) (.lit (.int 10))) .nil)) (.lit (.int 0))⟩

theorem witness_futamura1_tiny_interp :
    let expected : ResidualFn :=
      ⟨1, .binop .add (.binop .mul (.lit (.int 2)) (.var 1)) (.lit (.int 1))⟩
    surfaceMix tinyInterp (.tag 0) = some expected ∧
    evalResidual zeroOracle expected (.int 7) = .int 15 ∧
    evalFn oneOracle tinyInterp (.tag 0) (.int 7) = .int 15 := by decide

/-- CE1: Bypassing `staticParam ≠ dynParam` breaks specialization when parameters alias. -/
theorem ce1_param_aliasing_breaks_mix :
    let f : SurfaceFn := ⟨0, 0, .var 0⟩
    let naiveRes : ResidualFn := ⟨0, peExpr (senvUpdate senvEmpty 0 (some (.int 10))) f.body⟩
    surfaceMix f (.int 10) = none ∧ evalResidual zeroOracle naiveRes (.int 99) = .int 10 ∧
    evalFn zeroOracle f (.int 10) (.int 99) = .int 99 := by decide

def peExprNoShadowClear (σ : StaticEnv) : Expr → Expr
  | .letIn x rhs body => match peExpr σ rhs with
      | .lit v => peExpr (senvUpdate σ x (some v)) body | rhs' => .letIn x rhs' (peExpr σ body)
  | e => peExpr σ e
/-- CE2: Missing shadow-clear on dynamic `let` corrupts lexical scoping (`10 ≠ 99`). -/
theorem ce2_missing_shadow_clear_unsound :
    let body : Expr := .letIn 0 (.var 1) (.var 0)
    let σ := senvUpdate senvEmpty 0 (some (.int 10))
    let ρFull := envUpdate (envUpdate envEmpty 0 (.int 10)) 1 (.int 99)
    let ρRes := envUpdate envEmpty 1 (.int 99)
    evalExpr zeroOracle ρRes (peExprNoShadowClear σ body) = .int 10 ∧
    evalExpr zeroOracle ρRes (peExpr σ body) = .int 99 ∧
    evalExpr zeroOracle ρFull body = .int 99 := by decide

/-- CE3: Impure port read is rejected by `surfaceMix`; bypassing purity breaks oracle parity. -/
theorem ce3_impure_port_breaks_oracle_parity :
    let f : SurfaceFn := ⟨0, 1, .effectRead 0⟩
    let unsafeRes : ResidualFn := ⟨1, peExpr (senvUpdate senvEmpty 0 (some (.int 0))) f.body⟩
    surfaceMix f (.int 0) = none ∧ evalResidual zeroOracle unsafeRes (.int 5) = .int 0 ∧
    evalFn oneOracle f (.int 0) (.int 5) = .int 1 := by decide

def peExprEagerDeadBranch (σ : StaticEnv) : Expr → Expr
  | .ite c t e => match peExpr σ e with
      | .lit (.err err) => .lit (.err err) | _ => peExpr σ (.ite c t e)
  | e => peExpr σ e
/-- CE4: Eagerly evaluating a dead static branch triggers spurious `#divByZero`; `mix` prunes it. -/
theorem ce4_eager_dead_branch_eval_unsound :
    let deadErr : Expr := .binop .div (.lit (.int 1)) (.lit (.int 0))
    let f : SurfaceFn := ⟨0, 1, .ite (.var 0) (.binop .add (.var 1) (.lit (.int 5))) deadErr⟩
    let σ := senvUpdate senvEmpty 0 (some (.bool true))
    let ρRes := envUpdate envEmpty 1 (.int 7)
    evalExpr zeroOracle ρRes (peExprEagerDeadBranch σ f.body) = .err .divByZero ∧
    evalExpr zeroOracle ρRes (peExpr σ f.body) = .int 12 ∧
    evalFn zeroOracle f (.bool true) (.int 7) = .int 12 := by decide

/-- CE5: Speculatively pruning a dynamic `ite` to its `then` arm disagrees when `cond = false`. -/
theorem ce5_speculative_dynamic_branch_prune_unsound :
    let f : SurfaceFn := ⟨0, 1, .ite (.var 1) (.lit (.int 1)) (.lit (.int 2))⟩
    let badRes : ResidualFn := ⟨1, .lit (.int 1)⟩
    evalResidual zeroOracle badRes (.bool false) = .int 1 ∧
    evalFn zeroOracle f (.int 0) (.bool false) = .int 2 := by decide

/-- CE6: Violating `EnvMatch` (stale static assumption `σ 0 = 1` vs `ρ 0 = 2`) breaks soundness. -/
theorem ce6_stale_static_env_disagreement_unsound :
    let σ := senvUpdate senvEmpty 0 (some (.int 1))
    let ρ := envUpdate envEmpty 0 (.int 2)
    evalExpr zeroOracle ρ (peExpr σ (.var 0)) = .int 1 ∧
    evalExpr zeroOracle ρ (.var 0) = .int 2 := by decide

/-! ## 7. Zero-Trust Kernel Axiom Audit (`#guard_msgs in #print axioms`) -/
/-- info: 'ZedMix014.peExpr_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms peExpr_sound
/--
info: 'ZedMix014.surfaceMix_futamura1_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms surfaceMix_futamura1_sound
/--
info: 'ZedMix014.static_branch_pruned_true' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms static_branch_pruned_true
/--
info: 'ZedMix014.static_matchTag_eliminated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms static_matchTag_eliminated
/--
info: 'ZedMix014.theTrick_finite_domain_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms theTrick_finite_domain_sound
end ZedMix014
