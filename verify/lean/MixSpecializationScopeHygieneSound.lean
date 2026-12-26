/-
  Wave 88 — CLAUDE_AUDIT S84: Formal Soundness of Compile-Time `mix()` Specialization
  Lexical Hygiene, Function-Parameter Target Dispatch, and Range/Unit Preservation
  (`verify/lean/MixSpecializationScopeHygieneSound.lean`).

  Pure Lean 4.36 (`Init` only — zero Mathlib, zero `sorry`, zero `admit`, zero `axiom`,
  zero `unsafe`, zero `implemented_by`).

  Proves:
  1. Capture-avoiding alpha-renaming & substitution soundness (`eval_subst_sound`),
     preserving local shadowing (`g(1) == 13`, not `73`).
  2. Call-site lexical scope resolution for both top-level constants (local/param/lambda
     shadowing forces dynamic fallback) and function-parameter target dispatch
     (shadowed function name dispatches dynamically to the passed-in function).
  3. Parameter & return facet preservation across `mix()` specialization:
     - Static-argument range and physical-unit checking at compile time.
     - Exact preservation of remaining dynamic parameter ranges and physical units
       (including commensurable unit acceptance, e.g., `m` vs `km`, and rejection of `s`).
     - Exact preservation of return range and physical-unit facets.
     - Full Futamura-1 specialization equivalence (`specializeMix_eval_sound`) and
       curried multi-stage `mix` composition (`specializeMix_curried_equiv`).
  4. Six concrete negative-control refutation theorems (`¬ ...`) proving buggy variants
     (naive capture-prone substitution, unshadowed constant folding, unshadowed target
     dispatch, dropped parameter ranges, dropped physical units, and unchecked static
     argument ranges) are unsound.
  5. Six executable `rfl`/`decide` witnesses and a bundled master soundness certificate.
-/

namespace MixSpecializationScopeHygieneSound

/-! ## 1. Identifiers, Physical Units, Integer Ranges, Facets & Values -/

abbrev Var := Nat
abbrev FnId := Nat

/-- Physical dimension for compile-time unit checking (`with units(...)`). -/
inductive Dim where
  | dimensionless
  | length
  | time
  | mass
  | velocity
  deriving DecidableEq, Repr

/-- Physical unit carrying its physical dimension and positive integer scale factor
    (e.g., meter = `(length, 1)`, kilometer = `(length, 1000)`, second = `(time, 1)`). -/
structure PhysUnit where
  dim : Dim
  scale : Nat
  deriving DecidableEq, Repr

def unitNone : PhysUnit := { dim := .dimensionless, scale := 1 }
def unitMeter : PhysUnit := { dim := .length, scale := 1 }
def unitKilometer : PhysUnit := { dim := .length, scale := 1000 }
def unitSecond : PhysUnit := { dim := .time, scale := 1 }
def unitKilogram : PhysUnit := { dim := .mass, scale := 1 }

/-- Two physical units are commensurable iff they share the same physical dimension
    (so `"m"` and `"km"` are commensurable, while `"m"` and `"s"` are not). -/
def PhysUnit.commensurable (u1 u2 : PhysUnit) : Bool :=
  decide (u1.dim = u2.dim)

/-- Inclusive integer range facet `int[lo..=hi]`. -/
structure IntRange where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def IntRange.contains (r : IntRange) (n : Int) : Bool :=
  decide (r.lo ≤ n ∧ n ≤ r.hi)

inductive BaseTy where
  | int
  | bool
  | fn
  deriving DecidableEq, Repr

/-- Compile-time type facet combining base type, optional inclusive integer range,
    and physical unit. -/
structure Facet where
  base : BaseTy
  range : Option IntRange
  unit : PhysUnit
  deriving DecidableEq, Repr

def facetIntAny : Facet := { base := .int, range := none, unit := unitNone }

structure Param where
  name : Var
  facet : Facet
  deriving DecidableEq, Repr

/-- Runtime and compile-time evaluation errors. -/
inductive EvalErr where
  | unboundVar (x : Var)
  | typeMismatch
  | unitMismatch
  | rangeViolation
  | arityMismatch
  | divByZero
  | unresolvedFn (name : Var)
  deriving DecidableEq, Repr

/-- Runtime values. -/
inductive Val where
  | int (n : Int) (u : PhysUnit)
  | bool (b : Bool)
  | fnRef (id : FnId)
  | err (e : EvalErr)
  deriving DecidableEq, Repr

/-- Checks whether a value satisfies a parameter or return facet. -/
def checkFacet (f : Facet) : Val → Option EvalErr
  | .err e => some e
  | .int n u =>
      if f.base != .int then some .typeMismatch
      else if !PhysUnit.commensurable u f.unit then some .unitMismatch
      else match f.range with
        | none => none
        | some r => if r.contains n then none else some .rangeViolation
  | .bool _ =>
      if f.base != .bool then some .typeMismatch else none
  | .fnRef _ =>
      if f.base != .fn then some .typeMismatch else none

/-- Applies a facet check to a value, converting violations into `Val.err`. -/
def enforceFacet (f : Facet) (v : Val) : Val :=
  match checkFacet f v with
  | none => v
  | some e => .err e

/-! ## 2. Surface Expression AST, Size, Free Variables & Capture-Avoiding Substitution -/

inductive BinOp where
  | add
  | sub
  | mul
  | div
  deriving DecidableEq, Repr

/-- Surface expression IR with local `let` bindings (lexical shadowing) and conditionals. -/
inductive Expr where
  | litInt (n : Int) (u : PhysUnit)
  | litBool (b : Bool)
  | var (x : Var)
  | binop (op : BinOp) (e1 e2 : Expr)
  | letE (x : Var) (rhs body : Expr)
  | ifE (cond thn els : Expr)
  deriving DecidableEq, Repr

/-- Structural size of an expression (sufficient fuel bound for structurally recursive substitution). -/
def exprSize : Expr → Nat
  | .litInt _ _ => 1
  | .litBool _ => 1
  | .var _ => 1
  | .binop _ e1 e2 => 1 + exprSize e1 + exprSize e2
  | .letE _ rhs body => 1 + exprSize rhs + exprSize body
  | .ifE c t f => 1 + exprSize c + exprSize t + exprSize f

/-- Executable free-variable list of an expression. -/
def freeVars : Expr → List Var
  | .litInt _ _ => []
  | .litBool _ => []
  | .var x => [x]
  | .binop _ e1 e2 => freeVars e1 ++ freeVars e2
  | .letE x rhs body => freeVars rhs ++ (freeVars body).filter (fun v => v != x)
  | .ifE c t f => freeVars c ++ freeVars t ++ freeVars f

/-- Upper bound on all variable identifiers (both free and bound) occurring in an expression. -/
def maxVar : Expr → Var
  | .litInt _ _ => 0
  | .litBool _ => 0
  | .var x => x
  | .binop _ e1 e2 => max (maxVar e1) (maxVar e2)
  | .letE x rhs body => max x (max (maxVar rhs) (maxVar body))
  | .ifE c t f => max (maxVar c) (max (maxVar t) (maxVar f))

/-- Alpha-renames free occurrences of `old` to `new` inside `e`, stopping under binders
    that shadow `old`. -/
def renameVar (old new : Var) : Expr → Expr
  | .litInt n u => .litInt n u
  | .litBool b => .litBool b
  | .var x => if x == old then .var new else .var x
  | .binop op e1 e2 => .binop op (renameVar old new e1) (renameVar old new e2)
  | .letE x rhs body =>
      let rhs' := renameVar old new rhs
      if x == old then .letE x rhs' body
      else .letE x rhs' (renameVar old new body)
  | .ifE c t f => .ifE (renameVar old new c) (renameVar old new t) (renameVar old new f)

/-- Theorem 1: Alpha-renaming strictly preserves `exprSize`. -/
theorem exprSize_renameVar (old new : Var) (e : Expr) :
    exprSize (renameVar old new e) = exprSize e := by
  induction e with
  | litInt _ _ => rfl
  | litBool _ => rfl
  | var x =>
      simp only [renameVar]
      split <;> rfl
  | binop _ _ _ ih1 ih2 =>
      simp only [renameVar, exprSize, ih1, ih2]
  | letE _ _ _ ihr ihb =>
      simp only [renameVar]
      split <;> simp only [exprSize, ihr, ihb]
  | ifE _ _ _ ihc iht ihf =>
      simp only [renameVar, exprSize, ihc, iht, ihf]

/-- Picks a fresh variable strictly larger than `x`, `y`, and all variables in `body` and `repl`. -/
def freshFor (x y : Var) (body repl : Expr) : Var :=
  max (maxVar body) (max (maxVar repl) (max x y)) + 1

/-- Fuel-indexed structurally recursive capture-avoiding substitution (100% kernel-reducible
    for `rfl`/`decide` witnesses). -/
def substFuel : Nat → Var → Expr → Expr → Expr
  | 0, _, _, e => e
  | fuel + 1, x, repl, e =>
      match e with
      | .litInt n u => .litInt n u
      | .litBool b => .litBool b
      | .var y => if y == x then repl else .var y
      | .binop op e1 e2 => .binop op (substFuel fuel x repl e1) (substFuel fuel x repl e2)
      | .letE y rhs body =>
          let rhs' := substFuel fuel x repl rhs
          if y == x then
            .letE y rhs' body
          else if (freeVars repl).contains y then
            let z := freshFor x y body repl
            .letE z rhs' (substFuel fuel x repl (renameVar y z body))
          else
            .letE y rhs' (substFuel fuel x repl body)
      | .ifE c t f =>
          .ifE (substFuel fuel x repl c) (substFuel fuel x repl t) (substFuel fuel x repl f)

/-- Capture-avoiding substitution `subst x repl e` with automatic alpha-renaming whenever
    a local `letE y rhs body` binder would otherwise capture a free variable `y` of `repl`. -/
def subst (x : Var) (repl e : Expr) : Expr :=
  substFuel (exprSize e) x repl e

/-! ## 3. Dynamic Semantics & Capture-Avoiding Substitution Soundness -/

abbrev Env := Var → Option Val

def envEmpty : Env := fun _ => none

def envExtend (env : Env) (x : Var) (v : Val) : Env :=
  fun y => if y == x then some v else env y

def evalBinOp (op : BinOp) (v1 v2 : Val) : Val :=
  match v1, v2 with
  | .err e, _ => .err e
  | _, .err e => .err e
  | .int n1 u1, .int n2 u2 =>
      match op with
      | .add =>
          if PhysUnit.commensurable u1 u2 then .int (n1 + n2) u1
          else .err .unitMismatch
      | .sub =>
          if PhysUnit.commensurable u1 u2 then .int (n1 - n2) u1
          else .err .unitMismatch
      | .mul =>
          if u1.dim == .dimensionless then .int (n1 * n2) u2
          else if u2.dim == .dimensionless then .int (n1 * n2) u1
          else .err .unitMismatch
      | .div =>
          if n2 == 0 then .err .divByZero
          else if u2.dim == .dimensionless then .int (n1 / n2) u1
          else .err .unitMismatch
  | _, _ => .err .typeMismatch

/-- Big-step lexical-scope evaluator for `Expr`. -/
def eval (env : Env) : Expr → Val
  | .litInt n u => .int n u
  | .litBool b => .bool b
  | .var x =>
      match env x with
      | some v => v
      | none => .err (.unboundVar x)
  | .binop op e1 e2 => evalBinOp op (eval env e1) (eval env e2)
  | .letE x rhs body =>
      match eval env rhs with
      | .err e => .err e
      | v => eval (envExtend env x v) body
  | .ifE c t f =>
      match eval env c with
      | .err e => .err e
      | .bool true => eval env t
      | .bool false => eval env f
      | _ => .err .typeMismatch

/-- Theorem 2: Extending an environment at `x` twice overwrites the inner binding (shadowing). -/
theorem envExtend_shadow (env : Env) (x : Var) (v1 v2 : Val) :
    envExtend (envExtend env x v1) x v2 = envExtend env x v2 := by
  funext y
  simp only [envExtend]
  split <;> rfl

/-- Theorem 3: Extending an environment at distinct variables commutes. -/
theorem envExtend_comm (env : Env) (x y : Var) (vx vy : Val) (hxy : x ≠ y) :
    envExtend (envExtend env x vx) y vy = envExtend (envExtend env y vy) x vx := by
  funext z
  simp only [envExtend]
  cases hzy : (z == y) with
  | true =>
      have hz_eq : z = y := eq_of_beq hzy
      have hzx : (z == x) = false := beq_false_of_ne (fun h => hxy (h ▸ hz_eq))
      simp [hzx]
  | false =>
      simp

/-- Theorem 4: Any variable in `freeVars e` is bounded by `maxVar e`. -/
theorem le_maxVar_of_mem_freeVars (e : Expr) (v : Var) (hv : v ∈ freeVars e) :
    v ≤ maxVar e := by
  induction e with
  | litInt _ _ => simp [freeVars] at hv
  | litBool _ => simp [freeVars] at hv
  | var x =>
      simp [freeVars] at hv
      subst hv
      simp [maxVar]
  | binop _ e1 e2 ih1 ih2 =>
      simp only [freeVars, List.mem_append] at hv
      simp only [maxVar]
      rcases hv with h1 | h2
      · exact Nat.le_trans (ih1 h1) (Nat.le_max_left _ _)
      · exact Nat.le_trans (ih2 h2) (Nat.le_max_right _ _)
  | letE x rhs body ihr ihb =>
      simp only [freeVars, List.mem_append, List.mem_filter] at hv
      simp only [maxVar]
      rcases hv with h1 | ⟨h2, _⟩
      · exact Nat.le_trans (ihr h1) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · exact Nat.le_trans (ihb h2) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | ifE c t f ihc iht ihf =>
      simp only [freeVars, List.mem_append] at hv
      simp only [maxVar]
      rcases hv with (hc | ht) | hf
      · exact Nat.le_trans (ihc hc) (Nat.le_max_left _ _)
      · exact Nat.le_trans (iht ht) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · exact Nat.le_trans (ihf hf) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

/-- Theorem 5: A variable strictly greater than `maxVar e` is not free in `e`. -/
theorem not_mem_freeVars_of_gt_maxVar (e : Expr) (z : Var) (hz : maxVar e < z) :
    z ∉ freeVars e := by
  intro hmem
  exact Nat.not_lt.mpr (le_maxVar_of_mem_freeVars e z hmem) hz

/-- Theorem 6: Evaluation depends only on the bindings of free variables in `e`. -/
theorem eval_env_congr (e : Expr) (env1 env2 : Env)
    (h : ∀ v ∈ freeVars e, env1 v = env2 v) :
    eval env1 e = eval env2 e := by
  induction e generalizing env1 env2 with
  | litInt _ _ => rfl
  | litBool _ => rfl
  | var x =>
      simp only [eval]
      have hx : env1 x = env2 x := h x (by simp [freeVars])
      rw [hx]
  | binop _ _ _ ih1 ih2 =>
      simp only [eval]
      rw [ih1 env1 env2 (fun v hv => h v (by simp [freeVars, hv])),
          ih2 env1 env2 (fun v hv => h v (by simp [freeVars, hv]))]
  | letE x rhs body ihr ihb =>
      simp only [eval]
      rw [ihr env1 env2 (fun v hv => h v (by simp [freeVars, hv]))]
      have hbody : ∀ (w : Val), eval (envExtend env1 x w) body = eval (envExtend env2 x w) body := by
        intro w
        apply ihb
        intro v hv
        simp only [envExtend]
        cases hvx : (v == x) with
        | true => rfl
        | false =>
            have hne : v ≠ x := fun heq => by rw [beq_iff_eq.mpr heq] at hvx; exact Bool.noConfusion hvx
            exact h v (by simp [freeVars, hv, hne])
      cases eval env2 rhs with
      | err _ => rfl
      | int n u => exact hbody (.int n u)
      | bool b => exact hbody (.bool b)
      | fnRef id => exact hbody (.fnRef id)
  | ifE _ _ _ ihc iht ihf =>
      simp only [eval]
      rw [ihc env1 env2 (fun v hv => h v (by simp [freeVars, hv]))]
      cases eval env2 _ with
      | bool b =>
          cases b
          · exact ihf env1 env2 (fun v hv => h v (by simp [freeVars, hv]))
          · exact iht env1 env2 (fun v hv => h v (by simp [freeVars, hv]))
      | _ => rfl

/-- Theorem 7: Extending an environment with a variable not free in `e` leaves evaluation unchanged. -/
theorem eval_envExtend_not_free (e : Expr) (env : Env) (x : Var) (v : Val)
    (hx : x ∉ freeVars e) :
    eval (envExtend env x v) e = eval env e := by
  apply eval_env_congr
  intro y hy
  simp only [envExtend]
  have hyx : (y == x) = false := beq_false_of_ne (fun h => hx (h ▸ hy))
  simp [hyx]

/-- Theorem 8: Alpha-renaming a bound variable `old` to a fresh `new > maxVar e` preserves
    evaluation under any pair of environments mapping `new ↦ env1 old = some v0` and agreeing
    elsewhere on `freeVars e`. -/
theorem eval_renameVar_fresh (e : Expr) (old new : Var) (env1 env2 : Env)
    (hfresh : maxVar e < new)
    (h_bound : ∃ v0, env1 old = some v0)
    (h_old : env2 new = env1 old)
    (h_other : ∀ v ∈ freeVars e, v ≠ old → env2 v = env1 v) :
    eval env2 (renameVar old new e) = eval env1 e := by
  induction e generalizing env1 env2 with
  | litInt _ _ => rfl
  | litBool _ => rfl
  | var x =>
      simp only [renameVar]
      cases hx : (x == old) with
      | true =>
          have hxeq : x = old := eq_of_beq hx
          subst hxeq
          rcases h_bound with ⟨v0, hv0⟩
          simp only [↓reduceIte, eval, h_old, hv0]
      | false =>
          have hne : x ≠ old := fun heq => by rw [beq_iff_eq.mpr heq] at hx; exact Bool.noConfusion hx
          simp only [Bool.false_eq_true, ↓reduceIte, eval]
          rw [h_other x (by simp [freeVars]) hne]
  | binop _ e1 e2 ih1 ih2 =>
      simp only [maxVar] at hfresh
      have h1 : maxVar e1 < new := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hfresh
      have h2 : maxVar e2 < new := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hfresh
      simp only [renameVar, eval]
      rw [ih1 env1 env2 h1 h_bound h_old (fun v hv hne => h_other v (by simp [freeVars, hv]) hne),
          ih2 env1 env2 h2 h_bound h_old (fun v hv hne => h_other v (by simp [freeVars, hv]) hne)]
  | letE x rhs body ihr ihb =>
      simp only [maxVar] at hfresh
      have hx_lt : x < new := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hfresh
      have h_rb : max (maxVar rhs) (maxVar body) < new :=
        Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hfresh
      have hr : maxVar rhs < new := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h_rb
      have hb : maxVar body < new := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h_rb
      have hne_x_new : x ≠ new := Nat.ne_of_lt hx_lt
      have hr_eval : eval env2 (renameVar old new rhs) = eval env1 rhs :=
        ihr env1 env2 hr h_bound h_old (fun v hv hne => h_other v (by simp [freeVars, hv]) hne)
      simp only [renameVar]
      cases hx : (x == old) with
      | true =>
          have hxeq : x = old := eq_of_beq hx
          subst hxeq
          simp only [↓reduceIte, eval, hr_eval]
          have hbody : ∀ (w : Val), eval (envExtend env2 x w) body = eval (envExtend env1 x w) body := by
            intro w
            apply eval_env_congr
            intro v hv
            simp only [envExtend]
            cases hvx : (v == x) with
            | true => rfl
            | false =>
                have hne : v ≠ x := fun heq => by rw [beq_iff_eq.mpr heq] at hvx; exact Bool.noConfusion hvx
                exact h_other v (by simp [freeVars, hv, hne]) hne
          cases eval env1 rhs with
          | err _ => rfl
          | int n u => exact hbody (.int n u)
          | bool b => exact hbody (.bool b)
          | fnRef id => exact hbody (.fnRef id)
      | false =>
          have hne_x_old : x ≠ old := fun heq => by rw [beq_iff_eq.mpr heq] at hx; exact Bool.noConfusion hx
          simp only [Bool.false_eq_true, ↓reduceIte, eval, hr_eval]
          have hbody : ∀ (w : Val),
              eval (envExtend env2 x w) (renameVar old new body) = eval (envExtend env1 x w) body := by
            intro w
            have hnx : (new == x) = false := beq_false_of_ne hne_x_new.symm
            have hox : (old == x) = false := beq_false_of_ne hne_x_old.symm
            apply ihb (envExtend env1 x w) (envExtend env2 x w) hb
            · rcases h_bound with ⟨v0, hv0⟩
              exact ⟨v0, by simp [envExtend, hox, hv0]⟩
            · simp [envExtend, hnx, hox, h_old]
            · intro v hv hne_v_old
              simp only [envExtend]
              cases hvx : (v == x) with
              | true => rfl
              | false =>
                  have hne_vx : v ≠ x := fun heq => by rw [beq_iff_eq.mpr heq] at hvx; exact Bool.noConfusion hvx
                  exact h_other v (by simp [freeVars, hv, hne_vx]) hne_v_old
          cases eval env1 rhs with
          | err _ => rfl
          | int n u => exact hbody (.int n u)
          | bool b => exact hbody (.bool b)
          | fnRef id => exact hbody (.fnRef id)
  | ifE c t f ihc iht ihf =>
      simp only [maxVar] at hfresh
      have hc : maxVar c < new := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hfresh
      have htf : max (maxVar t) (maxVar f) < new :=
        Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hfresh
      have ht : maxVar t < new := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) htf
      have hf : maxVar f < new := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) htf
      simp only [renameVar, eval]
      rw [ihc env1 env2 hc h_bound h_old (fun v hv hne => h_other v (by simp [freeVars, hv]) hne)]
      cases eval env1 c with
      | bool b =>
          cases b
          · exact ihf env1 env2 hf h_bound h_old (fun v hv hne => h_other v (by simp [freeVars, hv]) hne)
          · exact iht env1 env2 ht h_bound h_old (fun v hv hne => h_other v (by simp [freeVars, hv]) hne)
      | _ => rfl

/-- Theorem 9: Corollary — alpha-renaming a freshly bound variable preserves `let`-body semantics. -/
theorem eval_renameVar_bind (e : Expr) (env : Env) (old new : Var) (v : Val)
    (hfresh : maxVar e < new) :
    eval (envExtend env new v) (renameVar old new e) = eval (envExtend env old v) e := by
  apply eval_renameVar_fresh e old new (envExtend env old v) (envExtend env new v) hfresh
  · exact ⟨v, by simp [envExtend]⟩
  · simp [envExtend]
  · intro u hu hne
    have hlt : u < new := Nat.lt_of_le_of_lt (le_maxVar_of_mem_freeVars e u hu) hfresh
    have hnu : (u == new) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
    have hou : (u == old) = false := beq_false_of_ne hne
    simp [envExtend, hnu, hou]

private theorem eval_substFuel_sound (fuel : Nat) :
    ∀ (e : Expr) (env : Env) (x : Var) (repl : Expr),
      exprSize e ≤ fuel →
      eval env (substFuel fuel x repl e) = eval (envExtend env x (eval env repl)) e := by
  induction fuel with
  | zero =>
      intro e _ _ _ hle
      cases e <;> simp [exprSize] at hle
  | succ k ih =>
      intro e env x repl hle
      cases e with
      | litInt _ _ => rfl
      | litBool _ => rfl
      | var y =>
          simp only [substFuel]
          cases hyx : (y == x) with
          | true =>
              have hyeq : y = x := eq_of_beq hyx
              subst hyeq
              simp [eval, envExtend]
          | false =>
              simp [eval, envExtend, hyx]
      | binop _ e1 e2 =>
          simp only [exprSize] at hle
          simp only [substFuel, eval]
          rw [ih e1 env x repl (by omega), ih e2 env x repl (by omega)]
      | ifE c t f =>
          simp only [exprSize] at hle
          simp only [substFuel, eval]
          rw [ih c env x repl (by omega)]
          cases eval (envExtend env x (eval env repl)) c with
          | bool b =>
              cases b
              · exact ih f env x repl (by omega)
              · exact ih t env x repl (by omega)
          | _ => rfl
      | letE y rhs body =>
          simp only [exprSize] at hle
          have ihr : eval env (substFuel k x repl rhs) =
              eval (envExtend env x (eval env repl)) rhs :=
            ih rhs env x repl (by omega)
          simp only [substFuel]
          cases hyx : (y == x) with
          | true =>
              have hyeq : y = x := eq_of_beq hyx
              subst hyeq
              simp only [↓reduceIte, eval, ihr]
              cases eval (envExtend env y (eval env repl)) rhs with
              | err _ => rfl
              | int _ _ => simp only [envExtend_shadow]
              | bool _ => simp only [envExtend_shadow]
              | fnRef _ => simp only [envExtend_shadow]
          | false =>
              have hne_yx : y ≠ x := fun heq => by rw [beq_iff_eq.mpr heq] at hyx; exact Bool.noConfusion hyx
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases hcap : (freeVars repl).contains y with
              | true =>
                  simp only [↓reduceIte, eval, ihr]
                  let z := freshFor x y body repl
                  have hz_body : maxVar body < z :=
                    Nat.lt_succ_of_le (Nat.le_max_left _ _)
                  have hz_repl : maxVar repl < z :=
                    Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
                  have hz_x : x < z :=
                    Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_left _ _)
                      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
                  have hz_ne_x : z ≠ x := Nat.ne_of_gt hz_x
                  have hz_not_free_repl : z ∉ freeVars repl :=
                    not_mem_freeVars_of_gt_maxVar repl z hz_repl
                  have hsize_ren : exprSize (renameVar y z body) ≤ k := by
                    rw [exprSize_renameVar]; omega
                  have hstep : ∀ (w : Val),
                      eval (envExtend env z w) (substFuel k x repl (renameVar y z body)) =
                        eval (envExtend (envExtend env x (eval env repl)) y w) body := by
                    intro w
                    rw [ih (renameVar y z body) (envExtend env z w) x repl hsize_ren]
                    rw [eval_envExtend_not_free repl env z w hz_not_free_repl]
                    rw [envExtend_comm env z x w (eval env repl) hz_ne_x]
                    exact eval_renameVar_bind body (envExtend env x (eval env repl)) y z w hz_body
                  cases eval (envExtend env x (eval env repl)) rhs with
                  | err _ => rfl
                  | int m u => exact hstep (.int m u)
                  | bool b => exact hstep (.bool b)
                  | fnRef id => exact hstep (.fnRef id)
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, eval, ihr]
                  have hy_not_free_repl : y ∉ freeVars repl := by
                    intro hmem
                    have hct : (freeVars repl).contains y = true :=
                      List.contains_iff_mem.mpr hmem
                    rw [hcap] at hct
                    exact Bool.false_ne_true hct
                  have hstep : ∀ (w : Val),
                      eval (envExtend env y w) (substFuel k x repl body) =
                        eval (envExtend (envExtend env x (eval env repl)) y w) body := by
                    intro w
                    rw [ih body (envExtend env y w) x repl (by omega)]
                    rw [eval_envExtend_not_free repl env y w hy_not_free_repl]
                    rw [envExtend_comm env y x w (eval env repl) hne_yx]
                  cases eval (envExtend env x (eval env repl)) rhs with
                  | err _ => rfl
                  | int m u => exact hstep (.int m u)
                  | bool b => exact hstep (.bool b)
                  | fnRef id => exact hstep (.fnRef id)

/-- Theorem 10 (**Capture-Avoiding Substitution Soundness**):
    Substituting `x := repl` with automatic alpha-renaming is unconditionally equivalent
    to evaluating `e` in `env` extended with `x ↦ eval env repl`. -/
theorem eval_subst_sound (env : Env) (x : Var) (repl e : Expr) :
    eval env (subst x repl e) = eval (envExtend env x (eval env repl)) e :=
  eval_substFuel_sound (exprSize e) e env x repl (Nat.le_refl _)

/-! ## 4. Functions, Call-Site Lexical Hygiene & Function-Parameter Target Dispatch -/

/-- A function definition with typed, range-bounded, unit-annotated parameters and return facet. -/
structure FnDef where
  fnId : FnId
  params : List Param
  retFacet : Facet
  body : Expr
  deriving DecidableEq, Repr

/-- Top-level program environment containing compile-time constants and top-level functions. -/
structure ProgramEnv where
  topConsts : List (Var × Val)
  topFns : List (Var × FnDef)
  deriving DecidableEq, Repr

/-- Active lexical scope at a `mix(f, static_args...)` call site. -/
structure LexScope where
  localVars : List Var
  localFnParams : List Var
  deriving DecidableEq, Repr

/-- Result of resolving the target function `f` in `mix(f, ...)`. -/
inductive MixTargetResolution where
  | staticFn (fd : FnDef)
  | dynamicDispatch (paramName : Var)
  | unresolved (name : Var)
  deriving DecidableEq, Repr

/-- Result of resolving a candidate static argument in `mix(f, arg)`. -/
inductive StaticArgResolution where
  | staticVal (v : Val)
  | dynamicArg (e : Expr)
  deriving DecidableEq, Repr

def lookupAssoc {α : Type} (k : Var) : List (Var × α) → Option α
  | [] => none
  | (k', v) :: rest => if k == k' then some v else lookupAssoc k rest

/-- Hygienic call-site target resolution for `mix(fnName, ...)`:
    if `fnName` is shadowed by a function parameter or local binding, force dynamic dispatch;
    only unshadowed top-level functions may statically specialize. -/
def resolveMixTarget (prog : ProgramEnv) (scope : LexScope) (fnName : Var) : MixTargetResolution :=
  if scope.localFnParams.contains fnName || scope.localVars.contains fnName then
    .dynamicDispatch fnName
  else
    match lookupAssoc fnName prog.topFns with
    | some fd => .staticFn fd
    | none => .unresolved fnName

/-- Hygienic call-site constant resolution for `mix(f, arg)`:
    a variable `x` resolves to a top-level constant ONLY when `x` is not shadowed in `scope.localVars`. -/
def resolveStaticArg (prog : ProgramEnv) (scope : LexScope) (arg : Expr) : StaticArgResolution :=
  match arg with
  | .litInt n u => .staticVal (.int n u)
  | .litBool b => .staticVal (.bool b)
  | .var x =>
      if scope.localVars.contains x then
        .dynamicArg (.var x)
      else
        match lookupAssoc x prog.topConsts with
        | some v => .staticVal v
        | none => .dynamicArg (.var x)
  | e => .dynamicArg e

/-- Evaluates a function definition on a full argument list, checking arity, every parameter's
    facet (base type, range, physical unit), and the return facet. -/
def bindAndCheckArgs (env : Env) : List Param → List Val → Except EvalErr Env
  | [], [] => .ok env
  | [], _ :: _ => .error .arityMismatch
  | _ :: _, [] => .error .arityMismatch
  | p :: ps, v :: vs =>
      match checkFacet p.facet v with
      | some e => .error e
      | none => bindAndCheckArgs (envExtend env p.name v) ps vs

def evalFnDef (baseEnv : Env) (fd : FnDef) (args : List Val) : Val :=
  match bindAndCheckArgs baseEnv fd.params args with
  | .error e => .err e
  | .ok callEnv => enforceFacet fd.retFacet (eval callEnv fd.body)

/-- Runtime dispatch table mapping `FnId` to `FnDef` for dynamic function-parameter calls. -/
abbrev FnTable := FnId → Option FnDef

/-- Dynamic dispatch for a `mix` call whose target was shadowed by a function parameter or local. -/
def evalDynamicMixCall (fnTab : FnTable) (runtimeEnv : Env) (fnName : Var)
    (staticArgs dynArgs : List Val) : Val :=
  match runtimeEnv fnName with
  | some (.fnRef fid) =>
      match fnTab fid with
      | some fd => evalFnDef runtimeEnv fd (staticArgs ++ dynArgs)
      | none => .err (.unresolvedFn fnName)
  | some _ => .err .typeMismatch
  | none => .err (.unresolvedFn fnName)

/-- Theorem 11: Shadowing a top-level constant forces dynamic fallback in `resolveStaticArg`. -/
theorem shadowed_const_forces_dynamic (prog : ProgramEnv) (scope : LexScope) (x : Var)
    (hshadow : scope.localVars.contains x = true) :
    resolveStaticArg prog scope (.var x) = .dynamicArg (.var x) := by
  simp only [resolveStaticArg, hshadow, ↓reduceIte]

/-- Theorem 12: An unshadowed top-level constant still statically specializes. -/
theorem unshadowed_const_specializes (prog : ProgramEnv) (scope : LexScope) (x : Var) (v : Val)
    (hunshadow : scope.localVars.contains x = false)
    (htop : lookupAssoc x prog.topConsts = some v) :
    resolveStaticArg prog scope (.var x) = .staticVal v := by
  simp only [resolveStaticArg, hunshadow, Bool.false_eq_true, ↓reduceIte, htop]

/-- Theorem 13: Shadowing a top-level function via a function parameter forces dynamic dispatch. -/
theorem fn_param_shadow_forces_dynamic_dispatch (prog : ProgramEnv) (scope : LexScope) (fnName : Var)
    (hshadow : scope.localFnParams.contains fnName = true) :
    resolveMixTarget prog scope fnName = .dynamicDispatch fnName := by
  simp only [resolveMixTarget, hshadow, Bool.true_or, ↓reduceIte]

/-- Theorem 14: Shadowing a top-level function via a local variable also forces dynamic dispatch. -/
theorem local_var_shadow_forces_dynamic_dispatch (prog : ProgramEnv) (scope : LexScope) (fnName : Var)
    (hshadow : scope.localVars.contains fnName = true) :
    resolveMixTarget prog scope fnName = .dynamicDispatch fnName := by
  simp only [resolveMixTarget, hshadow, Bool.or_true, ↓reduceIte]

/-- Theorem 15: Unshadowed top-level functions resolve statically to their `FnDef`. -/
theorem unshadowed_top_fn_resolves_static (prog : ProgramEnv) (scope : LexScope)
    (fnName : Var) (fd : FnDef)
    (h1 : scope.localFnParams.contains fnName = false)
    (h2 : scope.localVars.contains fnName = false)
    (htop : lookupAssoc fnName prog.topFns = some fd) :
    resolveMixTarget prog scope fnName = .staticFn fd := by
  simp only [resolveMixTarget, h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, htop]

/-- Theorem 16 (**Function-Parameter Target Dispatch Soundness**):
    When a function parameter `fnName` is bound at runtime to `fnRef fid` pointing to `targetFd`,
    dynamic dispatch evaluates `targetFd` on `staticArgs ++ dynArgs` regardless of any top-level
    function with the same name. -/
theorem dynamic_fn_param_dispatch_sound (fnTab : FnTable) (runtimeEnv : Env)
    (fnName : Var) (fid : FnId) (targetFd : FnDef) (staticArgs dynArgs : List Val)
    (hbound : runtimeEnv fnName = some (.fnRef fid))
    (htab : fnTab fid = some targetFd) :
    evalDynamicMixCall fnTab runtimeEnv fnName staticArgs dynArgs =
      evalFnDef runtimeEnv targetFd (staticArgs ++ dynArgs) := by
  simp only [evalDynamicMixCall, hbound, htab]

/-! ## 5. `mix()` Specialization Engine & Facet Preservation Soundness -/

/-- Specializes a `FnDef` on a prefix of `(expr, val)` static arguments:
    1. Checks arity and checks each static argument value against its parameter facet
       (rejecting range violations and unit mismatches at compile time).
    2. Respects left-to-right parameter shadowing and applies capture-avoiding `subst`.
    3. Preserves all remaining dynamic parameters (with exact ranges and physical units)
       and the exact return facet. -/
def specializeStep (params : List Param) (body : Expr) :
    List (Expr × Val) → Except EvalErr (List Param × Expr)
  | [] => .ok (params, body)
  | (argExpr, argVal) :: rest =>
      match params with
      | [] => .error .arityMismatch
      | p :: ps =>
          match checkFacet p.facet argVal with
          | some e => .error e
          | none =>
              let body' := if ps.any (fun q => q.name == p.name) then body else subst p.name argExpr body
              specializeStep ps body' rest

def specializeMix (fd : FnDef) (staticArgs : List (Expr × Val)) : Except EvalErr FnDef :=
  match specializeStep fd.params fd.body staticArgs with
  | .error e => .error e
  | .ok (remParams, specBody) =>
      .ok { fnId := fd.fnId, params := remParams, retFacet := fd.retFacet, body := specBody }

/-- Evaluates the result of `specializeMix` on dynamic arguments, propagating compile-time errors. -/
def evalMixSpecialized (baseEnv : Env) (res : Except EvalErr FnDef) (dynArgs : List Val) : Val :=
  match res with
  | .error e => .err e
  | .ok specFd => evalFnDef baseEnv specFd dynArgs

/-- Theorem 17: `specializeStep` always preserves the exact suffix of remaining parameters. -/
theorem specializeStep_params (params : List Param) (body : Expr)
    (sargs : List (Expr × Val)) (remParams : List Param) (specBody : Expr)
    (h : specializeStep params body sargs = .ok (remParams, specBody)) :
    remParams = params.drop sargs.length := by
  induction sargs generalizing params body with
  | nil =>
      simp only [specializeStep, Except.ok.injEq, Prod.mk.injEq] at h
      simp [h.1]
  | cons hd tl ih =>
      rcases hd with ⟨argE, argV⟩
      cases params with
      | nil => simp [specializeStep] at h
      | cons p ps =>
          simp only [specializeStep] at h
          cases hc : checkFacet p.facet argV with
          | some _ => simp [hc] at h
          | none =>
              simp only [hc] at h
              have hrec := ih ps _ h
              simpa [List.drop] using hrec

/-- Theorem 18 (**Remaining Parameter Range & Unit Facet Preservation**):
    `specializeMix` preserves the exact parameter list suffix `fd.params.drop sargs.length`,
    so every remaining dynamic parameter keeps its exact `IntRange` and `PhysUnit`. -/
theorem specializeMix_preserves_remaining_params (fd : FnDef) (sargs : List (Expr × Val))
    (spec : FnDef) (h : specializeMix fd sargs = .ok spec) :
    spec.params = fd.params.drop sargs.length := by
  unfold specializeMix at h
  cases hs : specializeStep fd.params fd.body sargs with
  | error _ => simp [hs] at h
  | ok pair =>
      rcases pair with ⟨remP, specB⟩
      simp only [hs, Except.ok.injEq] at h
      subst h
      exact specializeStep_params fd.params fd.body sargs remP specB hs

/-- Theorem 19 (**Return Range & Physical-Unit Facet Preservation**):
    `specializeMix` preserves `fd.retFacet` identically (both return range and return unit). -/
theorem specializeMix_preserves_retFacet (fd : FnDef) (sargs : List (Expr × Val))
    (spec : FnDef) (h : specializeMix fd sargs = .ok spec) :
    spec.retFacet = fd.retFacet := by
  unfold specializeMix at h
  cases hs : specializeStep fd.params fd.body sargs with
  | error _ => simp [hs] at h
  | ok _ =>
      simp only [hs, Except.ok.injEq] at h
      subst h
      rfl

/-- Theorem 20 (**Compile-Time Static Argument Range Rejection**):
    If the first static argument is an integer outside the first parameter's `IntRange`,
    `specializeMix` fails at compile time with `.error .rangeViolation`. -/
theorem specializeMix_rejects_static_range_violation (fd : FnDef)
    (p : Param) (ps : List Param) (r : IntRange) (n : Int) (u : PhysUnit)
    (argE : Expr) (rest : List (Expr × Val))
    (hparams : fd.params = p :: ps)
    (hbase : p.facet.base = .int)
    (hunit : PhysUnit.commensurable u p.facet.unit = true)
    (hrange : p.facet.range = some r)
    (hoob : r.contains n = false) :
    specializeMix fd ((argE, .int n u) :: rest) = .error .rangeViolation := by
  simp [specializeMix, specializeStep, hparams, checkFacet, hbase, hunit, hrange, hoob]

/-- Theorem 21 (**Compile-Time Static Argument Physical-Unit Rejection**):
    If the first static argument has a non-commensurable physical unit, `specializeMix`
    fails at compile time with `.error .unitMismatch`. -/
theorem specializeMix_rejects_static_unit_mismatch (fd : FnDef)
    (p : Param) (ps : List Param) (n : Int) (u : PhysUnit)
    (argE : Expr) (rest : List (Expr × Val))
    (hparams : fd.params = p :: ps)
    (hbase : p.facet.base = .int)
    (hunit : PhysUnit.commensurable u p.facet.unit = false) :
    specializeMix fd ((argE, .int n u) :: rest) = .error .unitMismatch := by
  simp [specializeMix, specializeStep, hparams, checkFacet, hbase, hunit]

/-- Theorem 22 (**Commensurable Physical Unit Acceptance**):
    Meters (`unitMeter`) and kilometers (`unitKilometer`) are commensurable, while
    meters (`unitMeter`) and seconds (`unitSecond`) are not. -/
theorem physUnit_commensurable_m_km_not_s :
    PhysUnit.commensurable unitMeter unitMeter = true ∧
    PhysUnit.commensurable unitKilometer unitMeter = true ∧
    PhysUnit.commensurable unitSecond unitMeter = false := by
  decide

private theorem bindAndCheckArgs_shadowed (env : Env) (x : Var) (vx : Val)
    (qs : List Param) (vals : List Val)
    (hshad : qs.any (fun q => q.name == x) = true) :
    bindAndCheckArgs (envExtend env x vx) qs vals = bindAndCheckArgs env qs vals := by
  induction qs generalizing env vals with
  | nil => simp at hshad
  | cons q qs ih =>
      cases vals with
      | nil => simp [bindAndCheckArgs]
      | cons v vs =>
          simp only [bindAndCheckArgs]
          cases checkFacet q.facet v with
          | some _ => rfl
          | none =>
              simp only [List.any_cons, Bool.or_eq_true] at hshad
              rcases hshad with hqx | hrest
              · have hqeq : q.name = x := eq_of_beq hqx
                subst hqeq
                rw [envExtend_shadow]
              · by_cases hqx : q.name = x
                · subst hqx; rw [envExtend_shadow]
                · rw [envExtend_comm env x q.name vx v (Ne.symm hqx)]
                  exact ih (envExtend env q.name v) vs hrest

private theorem bindAndCheckArgs_subst_comm (env : Env) (p : Param) (argE : Expr) (argV : Val)
    (qs : List Param) (vals : List Val) (b : Expr) (retFacet : Facet)
    (hev : eval env argE = argV)
    (hnotshad : qs.any (fun q => q.name == p.name) = false)
    (hdisj : ∀ q ∈ qs, q.name ∉ freeVars argE) :
    (match bindAndCheckArgs env qs vals with
     | .error e => Val.err e
     | .ok cEnv => enforceFacet retFacet (eval cEnv (subst p.name argE b))) =
    (match bindAndCheckArgs (envExtend env p.name argV) qs vals with
     | .error e => Val.err e
     | .ok cEnv => enforceFacet retFacet (eval cEnv b)) := by
  induction qs generalizing env vals with
  | nil =>
      cases vals with
      | nil =>
          simp only [bindAndCheckArgs]
          rw [eval_subst_sound, hev]
      | cons _ _ =>
          simp [bindAndCheckArgs]
  | cons q qs ih =>
      cases vals with
      | nil => simp [bindAndCheckArgs]
      | cons v vs =>
          simp only [bindAndCheckArgs]
          cases checkFacet q.facet v with
          | some _ => rfl
          | none =>
              simp only [List.any_cons, Bool.or_eq_false_iff] at hnotshad
              have hqp : q.name ≠ p.name := fun h => by
                have : (q.name == p.name) = true := beq_iff_eq.mpr h
                rw [this] at hnotshad
                exact Bool.false_ne_true hnotshad.1.symm
              have hev' : eval (envExtend env q.name v) argE = argV := by
                rw [eval_envExtend_not_free argE env q.name v (hdisj q (by simp))]
                exact hev
              rw [envExtend_comm env p.name q.name argV v (Ne.symm hqp)]
              exact ih (envExtend env q.name v) vs hev' hnotshad.2
                (fun r hr => hdisj r (by simp [hr]))

private theorem specializeStep_eval_equiv (baseEnv : Env) (params : List Param) (body : Expr)
    (sargs : List (Expr × Val)) (dynArgs : List Val) (retFacet : Facet)
    (hsound : ∀ (argE : Expr) (argV : Val), (argE, argV) ∈ sargs →
      eval baseEnv argE = argV ∧ ∀ p ∈ params, p.name ∉ freeVars argE) :
    (match specializeStep params body sargs with
     | .error e => Val.err e
     | .ok (remP, specB) =>
         match bindAndCheckArgs baseEnv remP dynArgs with
         | .error e => Val.err e
         | .ok callEnv => enforceFacet retFacet (eval callEnv specB)) =
    (match bindAndCheckArgs baseEnv params (sargs.map Prod.snd ++ dynArgs) with
     | .error e => Val.err e
     | .ok callEnv => enforceFacet retFacet (eval callEnv body)) := by
  induction sargs generalizing baseEnv params body with
  | nil =>
      simp [specializeStep]
  | cons hd tl ih =>
      rcases hd with ⟨argE, argV⟩
      cases params with
      | nil =>
          simp [specializeStep, bindAndCheckArgs]
      | cons p ps =>
          simp only [specializeStep, List.map_cons, List.cons_append, bindAndCheckArgs]
          cases hc : checkFacet p.facet argV with
          | some _ => rfl
          | none =>
              have hhd := hsound argE argV (by simp)
              have hstep := ih baseEnv ps
                (if ps.any (fun q => q.name == p.name) then body else subst p.name argE body)
                (by
                  intro e' v' hmem
                  have h0 := hsound e' v' (by simp [hmem])
                  exact ⟨h0.1, fun q hq => h0.2 q (by simp [hq])⟩)
              rw [hstep]
              cases hsh : ps.any (fun q => q.name == p.name) with
              | true =>
                  simp only [↓reduceIte]
                  rw [bindAndCheckArgs_shadowed baseEnv p.name argV ps (tl.map Prod.snd ++ dynArgs) hsh]
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact bindAndCheckArgs_subst_comm baseEnv p argE argV ps
                    (tl.map Prod.snd ++ dynArgs) body retFacet hhd.1 hsh
                    (fun q hq => hhd.2 q (by simp [hq]))

/-- Theorem 23 (**End-to-End Futamura-1 Specialization Soundness**):
    Evaluating `specializeMix fd sargs` on dynamic arguments `dynArgs` produces the EXACT
    same result (value or facet/range/unit/arity error) as evaluating `fd` directly on
    `sargs.map Prod.snd ++ dynArgs`. -/
theorem specializeMix_eval_sound (baseEnv : Env) (fd : FnDef)
    (sargs : List (Expr × Val)) (dynArgs : List Val)
    (hsound : ∀ (argE : Expr) (argV : Val), (argE, argV) ∈ sargs →
      eval baseEnv argE = argV ∧ ∀ p ∈ fd.params, p.name ∉ freeVars argE) :
    evalMixSpecialized baseEnv (specializeMix fd sargs) dynArgs =
      evalFnDef baseEnv fd (sargs.map Prod.snd ++ dynArgs) := by
  unfold evalMixSpecialized specializeMix evalFnDef
  have h := specializeStep_eval_equiv baseEnv fd.params fd.body sargs dynArgs fd.retFacet hsound
  cases hs : specializeStep fd.params fd.body sargs with
  | error e =>
      simp only [hs] at h
      exact h
  | ok pair =>
      simp only [hs] at h
      exact h

/-- Theorem 24 (**Curried Multi-Stage `mix` Composition Soundness**):
    Two-stage curried specialization `mix(mix(fd, s1), s2)` is semantically identical to
    single-stage specialization `mix(fd, s1 ++ s2)` and preserves all parameter/return facets. -/
theorem specializeMix_curried_equiv (baseEnv : Env) (fd : FnDef)
    (s1 s2 : List (Expr × Val)) (dynArgs : List Val)
    (hsound : ∀ (argE : Expr) (argV : Val), (argE, argV) ∈ s1 ++ s2 →
      eval baseEnv argE = argV ∧ ∀ p ∈ fd.params, p.name ∉ freeVars argE) :
    (match specializeMix fd s1 with
     | .error e => Val.err e
     | .ok fd1 => evalMixSpecialized baseEnv (specializeMix fd1 s2) dynArgs) =
    evalMixSpecialized baseEnv (specializeMix fd (s1 ++ s2)) dynArgs := by
  have hs1 : ∀ (argE : Expr) (argV : Val), (argE, argV) ∈ s1 →
      eval baseEnv argE = argV ∧ ∀ p ∈ fd.params, p.name ∉ freeVars argE :=
    fun e v hm => hsound e v (List.mem_append_left s2 hm)
  rw [specializeMix_eval_sound baseEnv fd (s1 ++ s2) dynArgs hsound]
  cases h1 : specializeMix fd s1 with
  | error e =>
      simp only
      have h1e := specializeMix_eval_sound baseEnv fd s1 (s2.map Prod.snd ++ dynArgs) hs1
      simp only [evalMixSpecialized, h1] at h1e
      simpa [List.map_append, List.append_assoc] using h1e
  | ok fd1 =>
      simp only
      have hparams1 : fd1.params = fd.params.drop s1.length :=
        specializeMix_preserves_remaining_params fd s1 fd1 h1
      have hs2 : ∀ (argE : Expr) (argV : Val), (argE, argV) ∈ s2 →
          eval baseEnv argE = argV ∧ ∀ p ∈ fd1.params, p.name ∉ freeVars argE := by
        intro e v hm
        have h0 := hsound e v (List.mem_append_right s1 hm)
        refine ⟨h0.1, fun p hp => h0.2 p ?_⟩
        rw [hparams1] at hp
        exact List.mem_of_mem_drop hp
      rw [specializeMix_eval_sound baseEnv fd1 s2 dynArgs hs2]
      have h1e := specializeMix_eval_sound baseEnv fd s1 (s2.map Prod.snd ++ dynArgs) hs1
      simp only [evalMixSpecialized, h1] at h1e
      simpa [List.map_append, List.append_assoc] using h1e

/-! ## 6. Concrete `g(1) == 13` vs `73` Lexical Hygiene Model & Buggy Variants -/

-- Canonical S84 capture-avoiding alpha-renaming scenario:
--   f(a, b) = (let k = 70 in a + 2) + b
--   g(x)    = let k = 10 in (mix(f, k))(x)
-- Under capture-avoiding alpha-renaming: inner `k` in `f` is renamed to fresh `k'`,
-- so `a := k` refers to caller's `k = 10`, yielding `g(1) = (10 + 2) + 1 = 13`.
-- Under buggy naive substitution (no alpha-renaming): `a := k` is captured by `let k = 70`,
-- yielding `g(1) = (70 + 2) + 1 = 73`.

def varA : Var := 0
def varB : Var := 1
def varK : Var := 2
def varN : Var := 3
def varAdd : Var := 10
def varMul : Var := 11

def fnF_capture : FnDef :=
  { fnId := 1
    params := [{ name := varA, facet := facetIntAny }, { name := varB, facet := facetIntAny }]
    retFacet := facetIntAny
    body := .binop .add
      (.letE varK (.litInt 70 unitNone) (.binop .add (.var varA) (.litInt 2 unitNone)))
      (.var varB) }

/-- Caller environment inside `g(x)` where local `k = 10` shadows any outer `k`. -/
def envCallerK10 : Env := envExtend envEmpty varK (.int 10 unitNone)

/-- Hygienic evaluation of `g(x) = let k = 10 in (mix(f, k))(x)` using capture-avoiding `subst`. -/
def evalG_hygienic (x : Int) : Val :=
  let spec := specializeMix fnF_capture [(.var varK, .int 10 unitNone)]
  evalMixSpecialized envCallerK10 spec [.int x unitNone]

/-- Buggy capture-prone substitution (omits alpha-renaming when `y ∈ freeVars repl`). -/
def buggySubst (x : Var) (repl : Expr) : Expr → Expr
  | .litInt n u => .litInt n u
  | .litBool b => .litBool b
  | .var y => if y == x then repl else .var y
  | .binop op e1 e2 => .binop op (buggySubst x repl e1) (buggySubst x repl e2)
  | .letE y rhs body =>
      let rhs' := buggySubst x repl rhs
      if y == x then .letE y rhs' body
      else .letE y rhs' (buggySubst x repl body)
  | .ifE c t f => .ifE (buggySubst x repl c) (buggySubst x repl t) (buggySubst x repl f)

/-- Buggy evaluation of `g(x)` using naive capture-prone `buggySubst`. -/
def evalG_buggy (x : Int) : Val :=
  let buggyBody := buggySubst varA (.var varK) fnF_capture.body
  let buggySpec : FnDef :=
    { fnId := fnF_capture.fnId
      params := [{ name := varB, facet := facetIntAny }]
      retFacet := fnF_capture.retFacet
      body := buggyBody }
  evalFnDef envCallerK10 buggySpec [.int x unitNone]

/-- Buggy constant folder that ignores `scope.localVars` and folds top-level `N = 70`. -/
def buggyResolveStaticArg (prog : ProgramEnv) : Expr → StaticArgResolution
  | .litInt n u => .staticVal (.int n u)
  | .litBool b => .staticVal (.bool b)
  | .var x =>
      match lookupAssoc x prog.topConsts with
      | some v => .staticVal v
      | none => .dynamicArg (.var x)
  | e => .dynamicArg e

/-- Buggy target resolver that ignores `scope.localFnParams` and always picks top-level `f`. -/
def buggyResolveMixTarget (prog : ProgramEnv) (fnName : Var) : MixTargetResolution :=
  match lookupAssoc fnName prog.topFns with
  | some fd => .staticFn fd
  | none => .unresolved fnName

/-- Buggy specialization that drops remaining dynamic parameter ranges. -/
def buggySpecializeDropRanges (fd : FnDef) (sargs : List (Expr × Val)) : Except EvalErr FnDef :=
  match specializeMix fd sargs with
  | .error e => .error e
  | .ok spec =>
      .ok { spec with
        params := spec.params.map (fun p => { p with facet := { p.facet with range := none } }) }

/-- Buggy specialization that drops remaining dynamic parameter physical units. -/
def buggySpecializeDropUnits (fd : FnDef) (sargs : List (Expr × Val)) : Except EvalErr FnDef :=
  match specializeMix fd sargs with
  | .error e => .error e
  | .ok spec =>
      .ok { spec with
        params := spec.params.map (fun p => { p with facet := { p.facet with unit := unitNone } }) }

/-- Buggy specialization that skips static-argument facet/range checking. -/
def buggySpecializeNoStaticCheck (fd : FnDef) (sargs : List (Expr × Val)) : Except EvalErr FnDef :=
  let rec go (params : List Param) (body : Expr) : List (Expr × Val) → Except EvalErr (List Param × Expr)
    | [] => .ok (params, body)
    | (argE, _) :: rest =>
        match params with
        | [] => .error .arityMismatch
        | p :: ps => go ps (subst p.name argE body) rest
  match go fd.params fd.body sargs with
  | .error e => .error e
  | .ok (remP, specB) =>
      .ok { fnId := fd.fnId, params := remP, retFacet := fd.retFacet, body := specB }

/-! ## 7. Executable `rfl`/`decide` Witnesses (>= 4 Required; 6 Proven) -/

/-- Witness 1 (`rfl`): Capture-avoiding alpha-renaming preserves local shadowing (`g(1) == 13`). -/
theorem witness_1_hygienic_g1_eq_13 :
    evalG_hygienic 1 = .int 13 unitNone := rfl

/-- Witness 2 (`rfl`): Naive capture-prone substitution corrupts `g(1)` to `73` (not `13`). -/
theorem witness_2_buggy_capture_g1_eq_73 :
    evalG_buggy 1 = .int 73 unitNone := rfl

/-- Witness 3 (`rfl`): Function-parameter target dispatch calls passed-in `mul` (`2 * 3 = 6`),
    not top-level `add` (`2 + 3 = 5`). -/
theorem witness_3_fn_param_dispatch_mul_eq_6 :
    let fnAdd : FnDef :=
      { fnId := 10
        params := [{ name := varA, facet := facetIntAny }, { name := varB, facet := facetIntAny }]
        retFacet := facetIntAny
        body := .binop .add (.var varA) (.var varB) }
    let fnMul : FnDef :=
      { fnId := 11
        params := [{ name := varA, facet := facetIntAny }, { name := varB, facet := facetIntAny }]
        retFacet := facetIntAny
        body := .binop .mul (.var varA) (.var varB) }
    let fnTab : FnTable := fun fid =>
      if fid == 10 then some fnAdd else if fid == 11 then some fnMul else none
    let prog : ProgramEnv := { topConsts := [], topFns := [(varAdd, fnAdd), (varMul, fnMul)] }
    let scope : LexScope := { localVars := [], localFnParams := [varAdd] }
    let runtimeEnv : Env := envExtend envEmpty varAdd (.fnRef 11)
    resolveMixTarget prog scope varAdd = .dynamicDispatch varAdd ∧
      evalDynamicMixCall fnTab runtimeEnv varAdd [.int 2 unitNone] [.int 3 unitNone] = .int 6 unitNone := by
  exact ⟨rfl, rfl⟩

/-- Witness 4 (`rfl`): Out-of-range static argument `mix(f, 9)` for `n: int[0..=3]` is rejected
    at compile time with `.error .rangeViolation`. -/
theorem witness_4_static_arg_range_rejected :
    let facet03 : Facet := { base := .int, range := some { lo := 0, hi := 3 }, unit := unitNone }
    let fnRange : FnDef :=
      { fnId := 20
        params := [{ name := varA, facet := facet03 }, { name := varB, facet := facetIntAny }]
        retFacet := facetIntAny
        body := .binop .add (.var varA) (.var varB) }
    specializeMix fnRange [(.litInt 9 unitNone, .int 9 unitNone)] = .error .rangeViolation := rfl

/-- Witness 5 (`rfl`): Remaining dynamic parameter range `x: int[1..=9]` is preserved across `mix`:
    `g(0)` is rejected with `.err .rangeViolation` while `g(5)` evaluates cleanly to `21`. -/
theorem witness_5_remaining_param_range_preserved :
    let facet19 : Facet := { base := .int, range := some { lo := 1, hi := 9 }, unit := unitNone }
    let fnDiv : FnDef :=
      { fnId := 21
        params := [{ name := varA, facet := facetIntAny }, { name := varB, facet := facet19 }]
        retFacet := facetIntAny
        body := .binop .add (.var varA) (.binop .div (.litInt 100 unitNone) (.var varB)) }
    let spec := specializeMix fnDiv [(.litInt 1 unitNone, .int 1 unitNone)]
    evalMixSpecialized envEmpty spec [.int 0 unitNone] = .err .rangeViolation ∧
      evalMixSpecialized envEmpty spec [.int 5 unitNone] = .int 21 unitNone := by
  exact ⟨rfl, rfl⟩

/-- Witness 6 (`rfl`): Physical unit `with units("m")` is preserved across `mix`:
    calling with `"s"` fails with `.err .unitMismatch`, while `"m"` and commensurable `"km"` succeed. -/
theorem witness_6_physical_unit_preserved_m_km_not_s :
    let facetMeters : Facet := { base := .int, range := none, unit := unitMeter }
    let fnDist : FnDef :=
      { fnId := 22
        params := [{ name := varA, facet := facetIntAny }, { name := varB, facet := facetMeters }]
        retFacet := facetMeters
        body := .binop .mul (.var varA) (.var varB) }
    let spec := specializeMix fnDist [(.litInt 3 unitNone, .int 3 unitNone)]
    evalMixSpecialized envEmpty spec [.int 2 unitSecond] = .err .unitMismatch ∧
      evalMixSpecialized envEmpty spec [.int 2 unitMeter] = .int 6 unitMeter ∧
      evalMixSpecialized envEmpty spec [.int 2 unitKilometer] = .int 6 unitKilometer := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 8. Negative-Control Refutation Theorems (`¬ ...`, >= 4 Required; 6 Proven) -/

/-- Negative Control 1 (`¬ ...`): Naive capture-prone substitution `buggySubst` is unsound —
    it captures caller's `k = 10` under `let k = 70`, producing `73` instead of `13`. -/
theorem neg_ctrl_1_naive_subst_capture_unsound :
    ¬ (∀ (env : Env) (x : Var) (repl e : Expr),
        eval env (buggySubst x repl e) = eval (envExtend env x (eval env repl)) e) := by
  intro h
  have hbad1 := h (envExtend envCallerK10 varB (.int 1 unitNone)) varA (.var varK) fnF_capture.body
  have h73 : eval (envExtend envCallerK10 varB (.int 1 unitNone))
      (buggySubst varA (.var varK) fnF_capture.body) = .int 73 unitNone := rfl
  have h13 : eval (envExtend (envExtend envCallerK10 varB (.int 1 unitNone)) varA
      (eval (envExtend envCallerK10 varB (.int 1 unitNone)) (.var varK))) fnF_capture.body =
      .int 13 unitNone := rfl
  rw [h73, h13] at hbad1
  injection hbad1 with hn
  exact absurd hn (by decide)

/-- Negative Control 2 (`¬ ...`): Buggy top-level constant folding ignores local shadowing of `N`
    (`N = 10` locally vs `N = 70` top-level), diverging from hygienic `resolveStaticArg`. -/
theorem neg_ctrl_2_unshadowed_const_fold_unsound :
    ¬ (∀ (prog : ProgramEnv) (scope : LexScope) (e : Expr),
        buggyResolveStaticArg prog e = resolveStaticArg prog scope e) := by
  intro h
  let prog : ProgramEnv := { topConsts := [(varN, .int 70 unitNone)], topFns := [] }
  let scope : LexScope := { localVars := [varN], localFnParams := [] }
  have hbad := h prog scope (.var varN)
  have hbug : buggyResolveStaticArg prog (.var varN) = .staticVal (.int 70 unitNone) := rfl
  have hhyg : resolveStaticArg prog scope (.var varN) = .dynamicArg (.var varN) := rfl
  rw [hbug, hhyg] at hbad
  exact StaticArgResolution.noConfusion hbad

/-- Negative Control 3 (`¬ ...`): Buggy target dispatch ignores function-parameter shadowing of
    `add`, erroneously resolving to top-level `add` instead of dynamic dispatch to `mul`. -/
theorem neg_ctrl_3_unshadowed_fn_dispatch_unsound :
    ¬ (∀ (prog : ProgramEnv) (scope : LexScope) (fnName : Var),
        buggyResolveMixTarget prog fnName = resolveMixTarget prog scope fnName) := by
  intro h
  let fnAdd : FnDef :=
    { fnId := 10
      params := [{ name := varA, facet := facetIntAny }, { name := varB, facet := facetIntAny }]
      retFacet := facetIntAny
      body := .binop .add (.var varA) (.var varB) }
  let prog : ProgramEnv := { topConsts := [], topFns := [(varAdd, fnAdd)] }
  let scope : LexScope := { localVars := [], localFnParams := [varAdd] }
  have hbad := h prog scope varAdd
  have hbug : buggyResolveMixTarget prog varAdd = .staticFn fnAdd := rfl
  have hhyg : resolveMixTarget prog scope varAdd = .dynamicDispatch varAdd := rfl
  rw [hbug, hhyg] at hbad
  exact MixTargetResolution.noConfusion hbad

/-- Negative Control 4 (`¬ ...`): Buggy specialization that drops remaining parameter ranges
    violates Futamura-1 soundness (`g(0)` triggers `divByZero` instead of `rangeViolation`). -/
theorem neg_ctrl_4_dropped_param_range_unsound :
    ¬ (∀ (fd : FnDef) (sargs : List (Expr × Val)) (dynArgs : List Val),
        evalMixSpecialized envEmpty (buggySpecializeDropRanges fd sargs) dynArgs =
          evalFnDef envEmpty fd (sargs.map Prod.snd ++ dynArgs)) := by
  intro h
  let facet19 : Facet := { base := .int, range := some { lo := 1, hi := 9 }, unit := unitNone }
  let fnDiv : FnDef :=
    { fnId := 21
      params := [{ name := varA, facet := facetIntAny }, { name := varB, facet := facet19 }]
      retFacet := facetIntAny
      body := .binop .add (.var varA) (.binop .div (.litInt 100 unitNone) (.var varB)) }
  have hbad := h fnDiv [(.litInt 1 unitNone, .int 1 unitNone)] [.int 0 unitNone]
  have hbug : evalMixSpecialized envEmpty
      (buggySpecializeDropRanges fnDiv [(.litInt 1 unitNone, .int 1 unitNone)])
      [.int 0 unitNone] = .err .divByZero := rfl
  have horig : evalFnDef envEmpty fnDiv
      (([(Expr.litInt 1 unitNone, Val.int 1 unitNone)].map Prod.snd) ++ [.int 0 unitNone]) =
      .err .rangeViolation := rfl
  rw [hbug, horig] at hbad
  injection hbad with he
  exact EvalErr.noConfusion he

/-- Negative Control 5 (`¬ ...`): Buggy specialization that erases physical units on remaining
    parameters erroneously accepts dimensionless `2` where `"m"` (`unitMeter`) was required. -/
theorem neg_ctrl_5_dropped_unit_facet_unsound :
    ¬ (∀ (fd : FnDef) (sargs : List (Expr × Val)) (dynArgs : List Val),
        evalMixSpecialized envEmpty (buggySpecializeDropUnits fd sargs) dynArgs =
          evalFnDef envEmpty fd (sargs.map Prod.snd ++ dynArgs)) := by
  intro h
  let facetMeters : Facet := { base := .int, range := none, unit := unitMeter }
  let fnDist : FnDef :=
    { fnId := 22
      params := [{ name := varA, facet := facetIntAny }, { name := varB, facet := facetMeters }]
      retFacet := facetIntAny
      body := .var varA }
  have hbad := h fnDist [(.litInt 3 unitNone, .int 3 unitNone)] [.int 2 unitNone]
  have hbug : evalMixSpecialized envEmpty
      (buggySpecializeDropUnits fnDist [(.litInt 3 unitNone, .int 3 unitNone)])
      [.int 2 unitNone] = .int 3 unitNone := rfl
  have horig : evalFnDef envEmpty fnDist
      (([(Expr.litInt 3 unitNone, Val.int 3 unitNone)].map Prod.snd) ++ [.int 2 unitNone]) =
      .err .unitMismatch := rfl
  rw [hbug, horig] at hbad
  exact Val.noConfusion hbad

/-- Negative Control 6 (`¬ ...`): Buggy specialization that omits compile-time static-argument
    range checking erroneously accepts out-of-range `mix(f, 9)` for `int[0..=3]`. -/
theorem neg_ctrl_6_unchecked_static_arg_range_unsound :
    ¬ (∀ (fd : FnDef) (sargs : List (Expr × Val)),
        (buggySpecializeNoStaticCheck fd sargs).isOk = (specializeMix fd sargs).isOk) := by
  intro h
  let facet03 : Facet := { base := .int, range := some { lo := 0, hi := 3 }, unit := unitNone }
  let fnRange : FnDef :=
    { fnId := 20
      params := [{ name := varA, facet := facet03 }, { name := varB, facet := facetIntAny }]
      retFacet := facetIntAny
      body := .binop .add (.var varA) (.var varB) }
  have hbad := h fnRange [(.litInt 9 unitNone, .int 9 unitNone)]
  have hbug : (buggySpecializeNoStaticCheck fnRange
      [(.litInt 9 unitNone, .int 9 unitNone)]).isOk = true := rfl
  have hhyg : (specializeMix fnRange
      [(.litInt 9 unitNone, .int 9 unitNone)]).isOk = false := rfl
  rw [hbug, hhyg] at hbad
  exact Bool.noConfusion hbad

/-! ## 9. Bundled Master Soundness Certificate -/

/-- Theorem 25 (**CLAUDE_AUDIT S84 Master Soundness Certificate**):
    Certifies capture-avoiding alpha-renaming soundness (`g(1) == 13 ≠ 73`), call-site lexical
    hygiene for shadowed constants and function-parameter target dispatch, parameter/return
    range and physical-unit preservation, and Futamura-1 specialization equivalence. -/
theorem s84_mix_specialization_hygiene_master_soundness :
    (∀ env x repl e, eval env (subst x repl e) = eval (envExtend env x (eval env repl)) e) ∧
    (evalG_hygienic 1 = .int 13 unitNone ∧ evalG_buggy 1 = .int 73 unitNone ∧
      evalG_hygienic 1 ≠ evalG_buggy 1) ∧
    (∀ prog scope fnName, scope.localFnParams.contains fnName = true →
      resolveMixTarget prog scope fnName = .dynamicDispatch fnName) ∧
    (∀ prog scope x, scope.localVars.contains x = true →
      resolveStaticArg prog scope (.var x) = .dynamicArg (.var x)) ∧
    (∀ fd sargs spec, specializeMix fd sargs = .ok spec →
      spec.params = fd.params.drop sargs.length ∧ spec.retFacet = fd.retFacet) ∧
    (∀ baseEnv fd sargs dynArgs,
      (∀ argE argV, (argE, argV) ∈ sargs →
        eval baseEnv argE = argV ∧ ∀ p ∈ fd.params, p.name ∉ freeVars argE) →
      evalMixSpecialized baseEnv (specializeMix fd sargs) dynArgs =
        evalFnDef baseEnv fd (sargs.map Prod.snd ++ dynArgs)) := by
  refine ⟨eval_subst_sound, ⟨rfl, rfl, by decide⟩, ?_, ?_, ?_, ?_⟩
  · exact fn_param_shadow_forces_dynamic_dispatch
  · exact shadowed_const_forces_dynamic
  · intro fd sargs spec h
    exact ⟨specializeMix_preserves_remaining_params fd sargs spec h,
           specializeMix_preserves_retFacet fd sargs spec h⟩
  · exact specializeMix_eval_sound

end MixSpecializationScopeHygieneSound
