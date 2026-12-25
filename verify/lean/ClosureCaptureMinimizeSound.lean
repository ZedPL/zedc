/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Closure Capture Minimization — Dropping Unused, Compile-Time Constant,
  and Module-Level Captures Preserves Closure Evaluation Semantics

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ClosureCaptureMinimizeSound.lean
  Mirrors:
    - `zed/selfhost/check/elab/lower_closure.zed`
        (`compute_lambda_captures`, `compute_lambda_captures_typed`)
    - `zed/selfhost/check/elab/lower_closure_walk.zed`
    - `zed/selfhost/check/s4_core/closure_types.zed`
        (`CaptureInputs`, `CaptureScratch`, `CaptureSet`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Core Closure IR Syntax, Values, Capture Environments, Module Store,
             Fuel-Indexed Operational Semantics, and Fuel Monotonicity
    Part 2 — Free-Variable / Capture-Usage Analysis, Coincidence Theorem, and
             Unused Capture Elimination Soundness
    Part 3 — Compile-Time Constant Capture Substitution, Shadowing Safety, and
             Constant Capture Dropping Soundness (Single & Batch)
    Part 4 — Immutable Module-Level Binding Capture Lifting, Store Evolution
             Invariance, Function Reference Lifting, and Module Capture Dropping
    Part 5 — Flat Slot-Indexed Closure IR, Slot Compaction Bijection, Layout
             Remapping Soundness, and Zero-Capture Static Function Promotion
    Part 6 — Combined 3-Way Closure Capture Minimization Pipeline, Structural
             Value Simulation (`ValSim`), Nested-Closure Cascading Minimization,
             Perceus RC & Allocation Footprint Monotonicity, and End-to-End Soundness
    Part 7 — Constructive Negative-Control Counterexamples (10 theorems proving
             strict necessity of every guard and precondition)
    Part 8 — Kernel-Checked Executable Positive Witnesses (`decide`) &
             Zero-Trust Axiom Verification Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/ClosureCaptureMinimizeSound.lean
-/

namespace ZedVerify.ClosureCaptureMinimizeSound

/-! ============================================================================
    Part 1: Core Closure IR Syntax, Values, Capture Environments, Module Store,
            and Fuel-Indexed Operational Semantics
    ============================================================================ -/

/-- Local variable / parameter identifier. -/
abbrev VarId := Nat

/-- Module-level immutable/mutable binding symbol identifier. -/
abbrev ModSym := Nat

/-- Top-level compiled function identifier. -/
abbrev FnId := Nat

/-- Zero-based flat closure environment slot index. -/
abbrev SlotIdx := Nat

/-- Compile-time constant literal values representable without heap captures. -/
inductive ConstVal where
  | int   : Int → ConstVal
  | bool  : Bool → ConstVal
  | unit  : ConstVal
  | fnRef : FnId → ConstVal
  deriving DecidableEq, Repr

/-- Pure unary operators in the closure IR. -/
inductive UnOp where
  | neg  : UnOp
  | lnot : UnOp
  | fst  : UnOp
  | snd  : UnOp
  deriving DecidableEq, Repr

/-- Pure binary operators in the closure IR. -/
inductive BinOp where
  | add  : BinOp
  | sub  : BinOp
  | mul  : BinOp
  | eq   : BinOp
  | lt   : BinOp
  | land : BinOp
  | lor  : BinOp
  | pair : BinOp
  deriving DecidableEq, Repr

/-- Core Closure IR expressions with explicit capture lists on lambdas,
    local `let` shadowing, module-level loads, direct calls, and closure calls. -/
inductive Expr where
  | const       : ConstVal → Expr
  | var         : VarId → Expr
  | modLoad     : ModSym → Expr
  | unOp        : UnOp → Expr → Expr
  | binOp       : BinOp → Expr → Expr → Expr
  | ite         : Expr → Expr → Expr → Expr
  | letBind     : VarId → Expr → Expr → Expr
  | lam         : VarId → List VarId → Expr → Expr
  | callDirect  : FnId → Expr → Expr
  | callClosure : Expr → Expr → Expr
  deriving DecidableEq, Repr

mutual
  /-- Runtime values produced by the closure evaluator. -/
  inductive Val where
    | int   : Int → Val
    | bool  : Bool → Val
    | unit  : Val
    | fnRef : FnId → Val
    | pair  : Val → Val → Val
    | clos  : VarId → CapEnv → Expr → Val
    deriving Repr

  /-- Flat association list of captured variable bindings. -/
  inductive CapEnv where
    | nil  : CapEnv
    | cons : VarId → Val → CapEnv → CapEnv
    deriving Repr
end

/-- Lift a compile-time constant literal to a runtime value. -/
def constToVal : ConstVal → Val
  | .int n   => .int n
  | .bool b  => .bool b
  | .unit    => .unit
  | .fnRef f => .fnRef f

/-- Structural boolean equality on observable scalar/pair values (used by `BinOp.eq`). -/
def valEqBool : Val → Val → Option Bool
  | .int a, .int b       => some (a == b)
  | .bool a, .bool b     => some (a == b)
  | .unit, .unit         => some true
  | .fnRef a, .fnRef b   => some (a == b)
  | .pair a1 b1, .pair a2 b2 =>
      match valEqBool a1 a2, valEqBool b1 b2 with
      | some r1, some r2 => some (r1 && r2)
      | _, _ => none
  | _, _ => none

/-- Predicate identifying directly observable (closure-free) values. -/
def isObservable : Val → Bool
  | .int _      => true
  | .bool _     => true
  | .unit       => true
  | .fnRef _    => true
  | .pair v1 v2 => isObservable v1 && isObservable v2
  | .clos _ _ _ => false

/-- Extract an integer payload if the value is `Val.int`. -/
def Val.asInt : Val → Option Int
  | .int n => some n
  | _      => none

/-- Extract a boolean payload if the value is `Val.bool`. -/
def Val.asBool : Val → Option Bool
  | .bool b => some b
  | _       => none

/-- Look up a variable in a capture/local environment (head shadows tail). -/
def CapEnv.lookup : CapEnv → VarId → Option Val
  | .nil, _            => none
  | .cons y v rest, x  => if x == y then some v else rest.lookup x

/-- Number of captured slots stored in a `CapEnv`. -/
def CapEnv.size : CapEnv → Nat
  | .nil           => 0
  | .cons _ _ rest => 1 + rest.size

/-- Ordered list of variable keys bound in a `CapEnv`. -/
def CapEnv.keys : CapEnv → List VarId
  | .nil           => []
  | .cons y _ rest => y :: rest.keys

/-- Capture a list of variables from an enclosing environment into a flat `CapEnv`.
    Fails (`none`) if any requested capture variable is unbound in `ρ`. -/
def CapEnv.capture (ρ : CapEnv) : List VarId → Option CapEnv
  | []      => some .nil
  | x :: xs =>
      match ρ.lookup x, ρ.capture xs with
      | some v, some rest => some (.cons x v rest)
      | _, _              => none

/-- All variables in `caps` are bound in environment `ρ`. -/
def CapsBound (ρ : CapEnv) (caps : List VarId) : Prop :=
  ∀ x, x ∈ caps → (ρ.lookup x).isSome = true

/-- Immutable/mutable module-level store and top-level function table. -/
structure ModStore where
  globals     : ModSym → Option Val
  isImmutable : ModSym → Bool
  fns         : FnId → Option (VarId × Expr)

/-- Empty module store with no globals and no functions. -/
def ModStore.empty : ModStore where
  globals     := fun _ => none
  isImmutable := fun _ => false
  fns         := fun _ => none

/-- Evaluate a unary operator on a runtime value. -/
def evalUnOp : UnOp → Val → Option Val
  | .neg,  .int n      => some (.int (-n))
  | .lnot, .bool b     => some (.bool (!b))
  | .fst,  .pair v1 _  => some v1
  | .snd,  .pair _ v2  => some v2
  | _,     _           => none

/-- Evaluate a binary operator on two runtime values. -/
def evalBinOp : BinOp → Val → Val → Option Val
  | .add,  .int a,  .int b  => some (.int (a + b))
  | .sub,  .int a,  .int b  => some (.int (a - b))
  | .mul,  .int a,  .int b  => some (.int (a * b))
  | .eq,   v1,      v2      => (valEqBool v1 v2).map Val.bool
  | .lt,   .int a,  .int b  => some (.bool (decide (a < b)))
  | .land, .bool a, .bool b => some (.bool (a && b))
  | .lor,  .bool a, .bool b => some (.bool (a || b))
  | .pair, v1,      v2      => some (.pair v1 v2)
  | _,     _,       _       => none

/-- Fuel-indexed big-step operational semantics for the Closure IR. -/
def eval : Nat → ModStore → CapEnv → Expr → Option Val
  | 0, _, _, _ => none
  | fuel + 1, M, ρ, e =>
      match e with
      | .const c => some (constToVal c)
      | .var x => ρ.lookup x
      | .modLoad m => M.globals m
      | .unOp op e1 =>
          match eval fuel M ρ e1 with
          | some v1 => evalUnOp op v1
          | none    => none
      | .binOp op e1 e2 =>
          match eval fuel M ρ e1, eval fuel M ρ e2 with
          | some v1, some v2 => evalBinOp op v1 v2
          | _, _             => none
      | .ite c t f =>
          match eval fuel M ρ c with
          | some (.bool true)  => eval fuel M ρ t
          | some (.bool false) => eval fuel M ρ f
          | _                  => none
      | .letBind x rhs body =>
          match eval fuel M ρ rhs with
          | some v => eval fuel M (.cons x v ρ) body
          | none   => none
      | .lam param caps body =>
          match ρ.capture caps with
          | some cenv => some (.clos param cenv body)
          | none      => none
      | .callDirect fid arg =>
          match eval fuel M ρ arg, M.fns fid with
          | some av, some (p, body) => eval fuel M (.cons p av .nil) body
          | _, _                    => none
      | .callClosure callee arg =>
          match eval fuel M ρ callee, eval fuel M ρ arg with
          | some (.clos p cenv body), some av =>
              eval fuel M (.cons p av cenv) body
          | some (.fnRef fid), some av =>
              match M.fns fid with
              | some (p, body) => eval fuel M (.cons p av .nil) body
              | none           => none
          | _, _ => none

/-- Apply a closure value directly to an argument value under fuel `fuel`. -/
def applyClosure (fuel : Nat) (M : ModStore) (closVal arg : Val) : Option Val :=
  match closVal with
  | .clos p cenv body => eval fuel M (.cons p arg cenv) body
  | .fnRef fid =>
      match M.fns fid with
      | some (p, body) => eval fuel M (.cons p arg .nil) body
      | none           => none
  | _ => none

/-! ### Capture Environment Lemmas & Fuel Monotonicity -/

theorem CapEnv.lookup_cons_self (x : VarId) (v : Val) (ρ : CapEnv) :
    (CapEnv.cons x v ρ).lookup x = some v := by
  simp [CapEnv.lookup]

theorem CapEnv.lookup_cons_ne {x y : VarId} (h : x ≠ y) (v : Val) (ρ : CapEnv) :
    (CapEnv.cons y v ρ).lookup x = ρ.lookup x := by
  simp [CapEnv.lookup, beq_iff_eq, h]

theorem CapEnv.capture_size {ρ cenv : CapEnv} {caps : List VarId}
    (h : ρ.capture caps = some cenv) : cenv.size = caps.length := by
  induction caps generalizing cenv with
  | nil =>
      simp [CapEnv.capture] at h
      subst h
      rfl
  | cons y ys ih =>
      simp only [CapEnv.capture] at h
      cases hly : ρ.lookup y with
      | none => simp [hly] at h
      | some v =>
          cases hys : ρ.capture ys with
          | none => simp [hly, hys] at h
          | some rest =>
              simp [hly, hys] at h
              subst h
              simp [CapEnv.size, ih hys, Nat.add_comm]

theorem CapEnv.capture_keys {ρ cenv : CapEnv} {caps : List VarId}
    (h : ρ.capture caps = some cenv) : cenv.keys = caps := by
  induction caps generalizing cenv with
  | nil =>
      simp [CapEnv.capture] at h
      subst h
      rfl
  | cons y ys ih =>
      simp only [CapEnv.capture] at h
      cases hly : ρ.lookup y with
      | none => simp [hly] at h
      | some v =>
          cases hys : ρ.capture ys with
          | none => simp [hly, hys] at h
          | some rest =>
              simp [hly, hys] at h
              subst h
              simp [CapEnv.keys, ih hys]

/-- Exact lookup characterization for a flat captured environment:
    every captured variable resolves to its enclosing binding, and every
    uncaptured variable resolves to `none` (even when `caps` has duplicates). -/
theorem CapEnv.capture_lookup_eq {ρ cenv : CapEnv} {caps : List VarId}
    (h : ρ.capture caps = some cenv) (x : VarId) :
    cenv.lookup x = if x ∈ caps then ρ.lookup x else none := by
  induction caps generalizing cenv with
  | nil =>
      simp [CapEnv.capture] at h
      subst h
      simp [CapEnv.lookup]
  | cons y ys ih =>
      simp only [CapEnv.capture] at h
      cases hly : ρ.lookup y with
      | none => simp [hly] at h
      | some v =>
          cases hys : ρ.capture ys with
          | none => simp [hly, hys] at h
          | some rest =>
              simp [hly, hys] at h
              subst h
              by_cases hxy : x = y
              · subst hxy
                simp [CapEnv.lookup, hly]
              · simp [CapEnv.lookup, beq_iff_eq, hxy, ih hys]

/-- `CapsBound ρ caps` guarantees `ρ.capture caps` succeeds. -/
theorem CapEnv.capture_isSome_of_bound {ρ : CapEnv} {caps : List VarId}
    (hb : CapsBound ρ caps) : ∃ cenv, ρ.capture caps = some cenv := by
  induction caps with
  | nil => exact ⟨.nil, rfl⟩
  | cons y ys ih =>
      have hy : (ρ.lookup y).isSome = true := hb y (List.mem_cons_self ..)
      have hys : CapsBound ρ ys := fun z hz => hb z (List.mem_cons_of_mem y hz)
      obtain ⟨rest, hrest⟩ := ih hys
      cases hly : ρ.lookup y with
      | none => simp [hly] at hy
      | some v => exact ⟨.cons y v rest, by simp [CapEnv.capture, hly, hrest]⟩

/-- Conversely, if `ρ.capture caps` succeeds then all variables in `caps` are bound in `ρ`. -/
theorem CapEnv.bound_of_capture_some {ρ cenv : CapEnv} {caps : List VarId}
    (h : ρ.capture caps = some cenv) : CapsBound ρ caps := by
  induction caps generalizing cenv with
  | nil =>
      intro x hx
      cases hx
  | cons y ys ih =>
      simp only [CapEnv.capture] at h
      cases hly : ρ.lookup y with
      | none => simp [hly] at h
      | some v =>
          cases hys : ρ.capture ys with
          | none => simp [hly, hys] at h
          | some rest =>
              simp [hly, hys] at h
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hmem
              · simp [hly]
              · exact ih hys x hmem

/-- Filtering a bound capture list preserves `CapsBound` and capture success. -/
theorem CapEnv.capture_filter_of_some {ρ cenv : CapEnv} {caps : List VarId}
    (p : VarId → Bool) (h : ρ.capture caps = some cenv) :
    ∃ cenv', ρ.capture (caps.filter p) = some cenv' := by
  apply CapEnv.capture_isSome_of_bound
  have hb := CapEnv.bound_of_capture_some h
  intro x hx
  exact hb x (List.mem_filter.mp hx).1

/-- Fuel monotonicity: if evaluation terminates with `some v` at fuel `f`,
    it produces the exact same value `some v` at any larger fuel `f' ≥ f`. -/
theorem eval_fuel_mono {f f' : Nat} (hle : f ≤ f') {M : ModStore} {ρ : CapEnv}
    {e : Expr} {v : Val} (h : eval f M ρ e = some v) :
    eval f' M ρ e = some v := by
  induction f generalizing f' ρ e v with
  | zero =>
      simp [eval] at h
  | succ k ih =>
      cases f' with
      | zero => omega
      | succ k' =>
          have hk : k ≤ k' := Nat.le_of_succ_le_succ hle
          cases e with
          | const c => simpa [eval] using h
          | var x => simpa [eval] using h
          | modLoad m => simpa [eval] using h
          | unOp op e1 =>
              simp only [eval] at h ⊢
              cases he1 : eval k M ρ e1 with
              | none => simp [he1] at h
              | some v1 =>
                  simp [he1] at h
                  rw [ih hk he1]
                  exact h
          | binOp op e1 e2 =>
              simp only [eval] at h ⊢
              cases he1 : eval k M ρ e1 with
              | none => simp [he1] at h
              | some v1 =>
                  cases he2 : eval k M ρ e2 with
                  | none => simp [he1, he2] at h
                  | some v2 =>
                      simp [he1, he2] at h
                      rw [ih hk he1, ih hk he2]
                      exact h
          | ite c t fl =>
              simp only [eval] at h ⊢
              cases hc : eval k M ρ c with
              | none => simp [hc] at h
              | some vc =>
                  cases vc with
                  | bool b =>
                      rw [ih hk hc]
                      cases b <;> simp [hc] at h ⊢ <;> exact ih hk h
                  | _ => simp [hc] at h
          | letBind x rhs body =>
              simp only [eval] at h ⊢
              cases hr : eval k M ρ rhs with
              | none => simp [hr] at h
              | some vr =>
                  simp [hr] at h
                  rw [ih hk hr]
                  exact ih hk h
          | lam param caps body =>
              simpa [eval] using h
          | callDirect fid arg =>
              simp only [eval] at h ⊢
              cases ha : eval k M ρ arg with
              | none => simp [ha] at h
              | some av =>
                  cases hf : M.fns fid with
                  | none => simp [ha, hf] at h
                  | some pb =>
                      simp [ha, hf] at h
                      rw [ih hk ha]
                      exact ih hk h
          | callClosure callee arg =>
              simp only [eval] at h ⊢
              cases hc : eval k M ρ callee with
              | none => simp [hc] at h
              | some cv =>
                  cases ha : eval k M ρ arg with
                  | none => simp [hc, ha] at h
                  | some av =>
                      rw [ih hk hc, ih hk ha]
                      cases cv with
                      | clos p cenv body =>
                          simp [hc, ha] at h
                          exact ih hk h
                      | fnRef fid =>
                          simp [hc, ha] at h ⊢
                          cases hf : M.fns fid with
                          | none => simp [hf] at h
                          | some pb =>
                              simp [hf] at h
                              exact ih hk h
                      | _ => simp [hc, ha] at h

/-! ============================================================================
    Part 2: Free-Variable Analysis, Coincidence Theorem, and
            Unused Capture Elimination Soundness
    ============================================================================ -/

/-- Decidable free-variable usage check: returns `true` iff variable `x` is read
    from the enclosing environment during evaluation of `e`.
    Respects `letBind` shadowing; for nested `lam param caps body`, only `caps`
    are read from the enclosing environment at closure creation time. -/
def usesVar (x : VarId) : Expr → Bool
  | .const _            => false
  | .var y              => x == y
  | .modLoad _          => false
  | .unOp _ e1          => usesVar x e1
  | .binOp _ e1 e2      => usesVar x e1 || usesVar x e2
  | .ite c t f          => usesVar x c || usesVar x t || usesVar x f
  | .letBind y rhs body => usesVar x rhs || (if x == y then false else usesVar x body)
  | .lam _ caps _       => caps.contains x
  | .callDirect _ arg   => usesVar x arg
  | .callClosure f arg  => usesVar x f || usesVar x arg

/-- Compute the explicit list of free variables of an expression `e`. -/
def freeVars : Expr → List VarId
  | .const _            => []
  | .var y              => [y]
  | .modLoad _          => []
  | .unOp _ e1          => freeVars e1
  | .binOp _ e1 e2      => freeVars e1 ++ freeVars e2
  | .ite c t f          => freeVars c ++ freeVars t ++ freeVars f
  | .letBind y rhs body => freeVars rhs ++ (freeVars body).filter (fun z => z != y)
  | .lam _ caps _       => caps
  | .callDirect _ arg   => freeVars arg
  | .callClosure f arg  => freeVars f ++ freeVars arg

/-- Returns `true` iff no nested `lam` inside `e` lists `x` in its capture list
    (unless shadowed by an intervening `letBind`). -/
def noNestedCap (x : VarId) : Expr → Bool
  | .const _            => true
  | .var _              => true
  | .modLoad _          => true
  | .unOp _ e1          => noNestedCap x e1
  | .binOp _ e1 e2      => noNestedCap x e1 && noNestedCap x e2
  | .ite c t f          => noNestedCap x c && noNestedCap x t && noNestedCap x f
  | .letBind y rhs body => noNestedCap x rhs && (if x == y then true else noNestedCap x body)
  | .lam _ caps _       => !(caps.contains x)
  | .callDirect _ arg   => noNestedCap x arg
  | .callClosure f arg  => noNestedCap x f && noNestedCap x arg

/-- Exact equivalence between list membership in `freeVars e` and `usesVar x e = true`. -/
theorem mem_freeVars_iff_usesVar (x : VarId) (e : Expr) :
    x ∈ freeVars e ↔ usesVar x e = true := by
  induction e with
  | const _ => simp [freeVars, usesVar]
  | var y => simp [freeVars, usesVar, beq_iff_eq]
  | modLoad _ => simp [freeVars, usesVar]
  | unOp _ e1 ih => simpa [freeVars, usesVar] using ih
  | binOp _ e1 e2 ih1 ih2 =>
      simp [freeVars, usesVar, List.mem_append, Bool.or_eq_true, ih1, ih2]
  | ite c t f ihc iht ihf =>
      simp [freeVars, usesVar, List.mem_append, Bool.or_eq_true, ihc, iht, ihf, or_assoc]
  | letBind y rhs body ihr ihb =>
      simp only [freeVars, usesVar, List.mem_append, List.mem_filter, Bool.or_eq_true,
        bne_iff_ne, ihr]
      by_cases hxy : x = y
      · subst hxy
        simp
      · simp [beq_iff_eq, hxy, ihb]
  | lam _ caps _ =>
      simp [freeVars, usesVar]
  | callDirect _ arg iha => simpa [freeVars, usesVar] using iha
  | callClosure f arg ihf iha =>
      simp [freeVars, usesVar, List.mem_append, Bool.or_eq_true, ihf, iha]

/-- Two environments agree on all free variables used by `e`. -/
def EnvAgreeOn (e : Expr) (ρ1 ρ2 : CapEnv) : Prop :=
  ∀ x, usesVar x e = true → ρ1.lookup x = ρ2.lookup x

theorem EnvAgreeOn.symm {e : Expr} {ρ1 ρ2 : CapEnv} (h : EnvAgreeOn e ρ1 ρ2) :
    EnvAgreeOn e ρ2 ρ1 :=
  fun x hx => (h x hx).symm

theorem EnvAgreeOn.trans {e : Expr} {ρ1 ρ2 ρ3 : CapEnv}
    (h12 : EnvAgreeOn e ρ1 ρ2) (h23 : EnvAgreeOn e ρ2 ρ3) :
    EnvAgreeOn e ρ1 ρ3 :=
  fun x hx => (h12 x hx).trans (h23 x hx)

/-- If two environments agree on all variables in `caps`, capturing `caps`
    produces the exact same `Option CapEnv`. -/
theorem capture_eq_of_agree {ρ1 ρ2 : CapEnv} {caps : List VarId}
    (h : ∀ x, x ∈ caps → ρ1.lookup x = ρ2.lookup x) :
    ρ1.capture caps = ρ2.capture caps := by
  induction caps with
  | nil => rfl
  | cons y ys ih =>
      simp only [CapEnv.capture]
      rw [h y (List.mem_cons_self ..)]
      rw [ih (fun z hz => h z (List.mem_cons_of_mem y hz))]

/-- **Coincidence Theorem**: evaluating an expression `e` depends ONLY on the
    bindings of its free variables (`usesVar x e = true`). Any extra or differing
    bindings outside `freeVars e` have zero effect on evaluation. -/
theorem eval_env_agree (fuel : Nat) (M : ModStore) :
    ∀ {ρ1 ρ2 : CapEnv} {e : Expr},
      EnvAgreeOn e ρ1 ρ2 →
      eval fuel M ρ1 e = eval fuel M ρ2 e := by
  induction fuel with
  | zero =>
      intro _ _ _ _
      rfl
  | succ k ih =>
      intro ρ1 ρ2 e hAgree
      cases e with
      | const c => rfl
      | var x =>
          simp only [eval]
          exact hAgree x (by simp [usesVar])
      | modLoad m => rfl
      | unOp op e1 =>
          simp only [eval]
          have h1 : EnvAgreeOn e1 ρ1 ρ2 := fun x hx => hAgree x (by simpa [usesVar] using hx)
          rw [ih h1]
      | binOp op e1 e2 =>
          simp only [eval]
          have h1 : EnvAgreeOn e1 ρ1 ρ2 := fun x hx => hAgree x (by simp [usesVar, hx])
          have h2 : EnvAgreeOn e2 ρ1 ρ2 := fun x hx => hAgree x (by simp [usesVar, hx])
          rw [ih h1, ih h2]
      | ite c t f =>
          simp only [eval]
          have hc : EnvAgreeOn c ρ1 ρ2 := fun x hx => hAgree x (by simp [usesVar, hx])
          have ht : EnvAgreeOn t ρ1 ρ2 := fun x hx => hAgree x (by simp [usesVar, hx])
          have hf : EnvAgreeOn f ρ1 ρ2 := fun x hx => hAgree x (by simp [usesVar, hx])
          rw [ih hc]
          cases eval k M ρ2 c with
          | none => rfl
          | some vc =>
              cases vc with
              | bool b => cases b <;> simp [ih ht, ih hf]
              | _ => rfl
      | letBind y rhs body =>
          simp only [eval]
          have hr : EnvAgreeOn rhs ρ1 ρ2 := fun x hx => hAgree x (by simp [usesVar, hx])
          rw [ih hr]
          cases eval k M ρ2 rhs with
          | none => rfl
          | some v =>
              apply ih
              intro x hx
              by_cases hxy : x = y
              · subst hxy
                simp [CapEnv.lookup]
              · simp only [CapEnv.lookup, beq_iff_eq, hxy, ↓reduceIte]
                exact hAgree x (by simp [usesVar, beq_iff_eq, hxy, hx])
      | lam param caps body =>
          simp only [eval]
          have hc : ρ1.capture caps = ρ2.capture caps := by
            apply capture_eq_of_agree
            intro x hx
            exact hAgree x (by simp [usesVar, hx])
          rw [hc]
      | callDirect fid arg =>
          simp only [eval]
          have ha : EnvAgreeOn arg ρ1 ρ2 := fun x hx => hAgree x (by simpa [usesVar] using hx)
          rw [ih ha]
      | callClosure callee arg =>
          simp only [eval]
          have hf : EnvAgreeOn callee ρ1 ρ2 := fun x hx => hAgree x (by simp [usesVar, hx])
          have ha : EnvAgreeOn arg ρ1 ρ2 := fun x hx => hAgree x (by simp [usesVar, hx])
          rw [ih hf, ih ha]

/-- Predicate selecting captures actually used free in `body` and not shadowed by `param`. -/
def isCapUsed (param : VarId) (body : Expr) (x : VarId) : Bool :=
  (x != param) && usesVar x body

/-- Drop all unused captures (including captures shadowed by `param`) from a closure's
    capture list. Mirrors `zedc` minimal free-variable capture pruning. -/
def dropUnusedCaps (param : VarId) (caps : List VarId) (body : Expr) : List VarId :=
  caps.filter (isCapUsed param body)

/-- Apply unused-capture elimination to a closure lambda expression. -/
def dropUnusedClosure (param : VarId) (caps : List VarId) (body : Expr) : Expr :=
  .lam param (dropUnusedCaps param caps body) body

theorem dropUnusedCaps_subset (param : VarId) (caps : List VarId) (body : Expr) :
    ∀ x, x ∈ dropUnusedCaps param caps body → x ∈ caps :=
  fun _ hx => (List.mem_filter.mp hx).1

theorem dropUnusedCaps_len_le (param : VarId) (caps : List VarId) (body : Expr) :
    (dropUnusedCaps param caps body).length ≤ caps.length :=
  List.length_filter_le _ _

theorem dropUnusedCaps_no_param (param : VarId) (caps : List VarId) (body : Expr) :
    param ∉ dropUnusedCaps param caps body := by
  intro hmem
  have hp := (List.mem_filter.mp hmem).2
  simp [isCapUsed] at hp

theorem dropUnusedCaps_idempotent (param : VarId) (caps : List VarId) (body : Expr) :
    dropUnusedCaps param (dropUnusedCaps param caps body) body =
      dropUnusedCaps param caps body := by
  unfold dropUnusedCaps
  induction caps with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.filter]
      cases h : isCapUsed param body x <;> simp [h, ih]

theorem dropUnusedCaps_preserves_used {param : VarId} {caps : List VarId} {body : Expr}
    {x : VarId} (hmem : x ∈ caps) (hne : x ≠ param) (huse : usesVar x body = true) :
    x ∈ dropUnusedCaps param caps body := by
  rw [dropUnusedCaps, List.mem_filter]
  exact ⟨hmem, by simp [isCapUsed, hne, huse]⟩

/-- When capturing from `ρ`, the original closure environment and the unused-pruned
    closure environment agree on all free variables of `body` once `param` is bound. -/
theorem dropUnusedCaps_env_agree {ρ cenv1 cenv2 : CapEnv} {param : VarId}
    {caps : List VarId} {body : Expr}
    (hc1 : ρ.capture caps = some cenv1)
    (hc2 : ρ.capture (dropUnusedCaps param caps body) = some cenv2)
    (arg : Val) :
    EnvAgreeOn body (.cons param arg cenv1) (.cons param arg cenv2) := by
  intro x hx
  by_cases hxp : x = param
  · subst hxp
    simp [CapEnv.lookup]
  · simp only [CapEnv.lookup, beq_iff_eq, hxp, ↓reduceIte]
    rw [CapEnv.capture_lookup_eq hc1 x, CapEnv.capture_lookup_eq hc2 x]
    by_cases hmem : x ∈ caps
    · have hmem2 : x ∈ dropUnusedCaps param caps body :=
        dropUnusedCaps_preserves_used hmem hxp hx
      simp [hmem, hmem2]
    · have hnot2 : x ∉ dropUnusedCaps param caps body :=
        fun h => hmem (dropUnusedCaps_subset param caps body x h)
      simp [hmem, hnot2]

/-- **Unused Capture Elimination Soundness (Closure Application)**:
    If the enclosing environment binds `caps` (so closure construction succeeds),
    then dropping unused and parameter-shadowed captures preserves closure evaluation
    semantics identically for every argument `arg` and every fuel budget `fuel`. -/
theorem dropUnusedCaps_apply_sound (fuel : Nat) (M : ModStore) (ρ : CapEnv)
    (param : VarId) (caps : List VarId) (body : Expr) (arg : Val)
    (hb : CapsBound ρ caps) :
    ∃ v1 v2,
      eval 1 M ρ (.lam param caps body) = some v1 ∧
      eval 1 M ρ (dropUnusedClosure param caps body) = some v2 ∧
      applyClosure fuel M v1 arg = applyClosure fuel M v2 arg := by
  obtain ⟨cenv1, hc1⟩ := CapEnv.capture_isSome_of_bound hb
  obtain ⟨cenv2, hc2⟩ := CapEnv.capture_filter_of_some (isCapUsed param body) hc1
  refine ⟨.clos param cenv1 body, .clos param cenv2 body, ?_, ?_, ?_⟩
  · simp [eval, hc1]
  · simp [dropUnusedClosure, dropUnusedCaps, eval, hc2]
  · simp only [applyClosure]
    exact eval_env_agree fuel M (dropUnusedCaps_env_agree hc1 hc2 arg)

/-- Direct `callClosure` soundness for unused capture elimination. -/
theorem dropUnusedCaps_callClosure_sound (fuel : Nat) (M : ModStore) (ρ : CapEnv)
    (param : VarId) (caps : List VarId) (body argExpr : Expr)
    (hb : CapsBound ρ caps) :
    eval (fuel + 2) M ρ (.callClosure (.lam param caps body) argExpr) =
      eval (fuel + 2) M ρ (.callClosure (dropUnusedClosure param caps body) argExpr) := by
  obtain ⟨cenv1, hc1⟩ := CapEnv.capture_isSome_of_bound hb
  obtain ⟨cenv2, hc2⟩ := CapEnv.capture_filter_of_some (isCapUsed param body) hc1
  have h1 : eval (fuel + 1) M ρ (.lam param caps body) = some (.clos param cenv1 body) := by
    simp [eval, hc1]
  have h2 : eval (fuel + 1) M ρ (dropUnusedClosure param caps body) =
      some (.clos param cenv2 body) := by
    simp [dropUnusedClosure, dropUnusedCaps, eval, hc2]
  change (match eval (fuel + 1) M ρ (.lam param caps body), eval (fuel + 1) M ρ argExpr with
    | some (.clos p cenv b), some av => eval (fuel + 1) M (.cons p av cenv) b
    | some (.fnRef fid), some av =>
        match M.fns fid with
        | some (p, b) => eval (fuel + 1) M (.cons p av .nil) b
        | none => none
    | _, _ => none) =
    (match eval (fuel + 1) M ρ (dropUnusedClosure param caps body), eval (fuel + 1) M ρ argExpr with
    | some (.clos p cenv b), some av => eval (fuel + 1) M (.cons p av cenv) b
    | some (.fnRef fid), some av =>
        match M.fns fid with
        | some (p, b) => eval (fuel + 1) M (.cons p av .nil) b
        | none => none
    | _, _ => none)
  rw [h1, h2]
  cases eval (fuel + 1) M ρ argExpr with
  | none => rfl
  | some av =>
      exact eval_env_agree (fuel + 1) M (dropUnusedCaps_env_agree hc1 hc2 av)

/-! ============================================================================
    Part 3: Compile-Time Constant Capture Substitution, Shadowing Safety, and
            Constant Capture Dropping Soundness (Single & Batch)
    ============================================================================ -/

/-- Compile-time constant environment mapping known variables to literal constants. -/
abbrev ConstEnv := List (VarId × ConstVal)

/-- Look up a variable in a `ConstEnv` (head shadows tail). -/
def ConstEnv.lookup : ConstEnv → VarId → Option ConstVal
  | [],            _ => none
  | (y, c) :: rest, x => if x == y then some c else ConstEnv.lookup rest x

/-- Remove all bindings for `y` from `C` (used when entering a shadowing `letBind` or `lam` param). -/
def ConstEnv.remove (C : ConstEnv) (y : VarId) : ConstEnv :=
  C.filter (fun p => p.1 != y)

/-- Semantic soundness invariant: every constant binding in `C` matches `ρ`. -/
def ConstEnvValid (ρ : CapEnv) (C : ConstEnv) : Prop :=
  ∀ x c, ConstEnv.lookup C x = some c → ρ.lookup x = some (constToVal c)

theorem ConstEnv.lookup_remove_self (C : ConstEnv) (y : VarId) :
    ConstEnv.lookup (ConstEnv.remove C y) y = none := by
  induction C with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨k, c⟩
      unfold ConstEnv.remove at ih ⊢
      simp only [List.filter]
      by_cases hky : k = y
      · subst hky
        simp only [bne_self_eq_false]
        exact ih
      · have hne : (k != y) = true := bne_iff_ne.mpr hky
        have hyk : (y == k) = false := beq_false_of_ne (Ne.symm hky)
        simp only [hne, ConstEnv.lookup, hyk]
        exact ih

theorem ConstEnv.lookup_remove_ne (C : ConstEnv) {x y : VarId} (hxy : x ≠ y) :
    ConstEnv.lookup (ConstEnv.remove C y) x = ConstEnv.lookup C x := by
  induction C with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨k, c⟩
      unfold ConstEnv.remove at ih ⊢
      simp only [List.filter]
      by_cases hky : k = y
      · subst hky
        have hxk : (x == k) = false := beq_false_of_ne hxy
        simp only [bne_self_eq_false, ConstEnv.lookup, hxk]
        exact ih
      · have hne : (k != y) = true := bne_iff_ne.mpr hky
        simp only [hne, ConstEnv.lookup]
        by_cases hxk : x = k
        · subst hxk; simp
        · have hxkf : (x == k) = false := beq_false_of_ne hxk
          simp only [hxkf]
          exact ih

theorem ConstEnv.lookup_filter_contains {C : ConstEnv} {caps : List VarId} {x : VarId}
    {c : ConstVal} (hmem : x ∈ caps) (hlook : ConstEnv.lookup C x = some c) :
    ConstEnv.lookup (C.filter (fun p => caps.contains p.1)) x = some c := by
  induction C with
  | nil => cases hlook
  | cons p rest ih =>
      rcases p with ⟨k, ck⟩
      simp only [ConstEnv.lookup] at hlook
      simp only [List.filter]
      by_cases hxk : x = k
      · subst hxk
        simp at hlook
        subst hlook
        have hck : caps.contains x = true := List.contains_iff_mem.mpr hmem
        simp only [hck, ConstEnv.lookup, beq_self_eq_true, ↓reduceIte]
      · have hxkf : (x == k) = false := beq_false_of_ne hxk
        simp only [hxkf, Bool.false_eq_true, ↓reduceIte] at hlook
        cases hck : caps.contains k with
        | false => exact ih hlook
        | true =>
            simp only [ConstEnv.lookup, hxkf, Bool.false_eq_true, ↓reduceIte]
            exact ih hlook

/-- Extending `ρ` with a shadowing binding `y ↦ v` preserves `ConstEnvValid` once `y` is removed from `C`. -/
theorem ConstEnvValid.cons_remove {ρ : CapEnv} {C : ConstEnv} (hV : ConstEnvValid ρ C)
    (y : VarId) (v : Val) :
    ConstEnvValid (.cons y v ρ) (ConstEnv.remove C y) := by
  intro x c hlook
  by_cases hxy : x = y
  · subst hxy
    rw [ConstEnv.lookup_remove_self] at hlook
    cases hlook
  · rw [ConstEnv.lookup_remove_ne C hxy] at hlook
    rw [CapEnv.lookup_cons_ne hxy]
    exact hV x c hlook

/-- Restricting `ConstEnvValid` from an enclosing `ρ` to a captured sub-environment `cenv`:
    holds for every constant variable that is present in `caps`. -/
theorem ConstEnvValid.capture_filter {ρ cenv : CapEnv} {caps : List VarId} {C : ConstEnv}
    (hc : ρ.capture caps = some cenv) (hV : ConstEnvValid ρ C) :
    ConstEnvValid cenv (C.filter (fun p => caps.contains p.1)) := by
  intro x c hlook
  have haux : ∀ L : ConstEnv,
      ConstEnv.lookup (L.filter (fun p => caps.contains p.1)) x = some c →
      x ∈ caps ∧ ConstEnv.lookup L x = some c := by
    intro L
    induction L with
    | nil =>
        intro h; cases h
    | cons p rest ih =>
        rcases p with ⟨k, ck⟩
        simp only [List.filter]
        cases hmem : caps.contains k with
        | false =>
            intro h
            obtain ⟨hxcap, hrest⟩ := ih h
            have hxk : x ≠ k := by
              intro heq; subst heq
              simp [List.contains_eq_mem] at hmem
              exact hmem hxcap
            exact ⟨hxcap, by simp [ConstEnv.lookup, beq_iff_eq, hxk, hrest]⟩
        | true =>
            simp only [ConstEnv.lookup]
            by_cases hxk : x = k
            · subst hxk
              intro h
              simp at h
              subst h
              exact ⟨List.contains_iff_mem.mp hmem, by simp⟩
            · simp [beq_iff_eq, hxk]
              intro h
              exact ih h
  obtain ⟨hxcap, hC⟩ := haux C hlook
  rw [CapEnv.capture_lookup_eq hc x]
  simp [hxcap, hV x c hC]

/-- Single-variable shadowing-safe constant substitution on expressions
    (leaves nested `lam` capture lists untouched; Part 6 handles nested cascading). -/
def substConst (x : VarId) (c : ConstVal) : Expr → Expr
  | .const k            => .const k
  | .var y              => if y == x then .const c else .var y
  | .modLoad m          => .modLoad m
  | .unOp op e1         => .unOp op (substConst x c e1)
  | .binOp op e1 e2     => .binOp op (substConst x c e1) (substConst x c e2)
  | .ite cond t f       => .ite (substConst x c cond) (substConst x c t) (substConst x c f)
  | .letBind y rhs body =>
      .letBind y (substConst x c rhs) (if y == x then body else substConst x c body)
  | .lam param caps b   => .lam param caps b
  | .callDirect fid arg => .callDirect fid (substConst x c arg)
  | .callClosure f arg  => .callClosure (substConst x c f) (substConst x c arg)

/-- Batch shadowing-safe constant substitution using a `ConstEnv`. -/
def substConstEnv (C : ConstEnv) : Expr → Expr
  | .const k            => .const k
  | .var y              =>
      match ConstEnv.lookup C y with
      | some c => .const c
      | none   => .var y
  | .modLoad m          => .modLoad m
  | .unOp op e1         => .unOp op (substConstEnv C e1)
  | .binOp op e1 e2     => .binOp op (substConstEnv C e1) (substConstEnv C e2)
  | .ite cond t f       => .ite (substConstEnv C cond) (substConstEnv C t) (substConstEnv C f)
  | .letBind y rhs body =>
      .letBind y (substConstEnv C rhs) (substConstEnv (ConstEnv.remove C y) body)
  | .lam param caps b   => .lam param caps b
  | .callDirect fid arg => .callDirect fid (substConstEnv C arg)
  | .callClosure f arg  => .callClosure (substConstEnv C f) (substConstEnv C arg)

/-- Single-variable constant substitution eliminates all non-nested-lambda uses of `x`. -/
theorem substConst_not_usesVar (x : VarId) (c : ConstVal) (e : Expr)
    (hno : noNestedCap x e = true) :
    usesVar x (substConst x c e) = false := by
  induction e with
  | const _ => rfl
  | var y =>
      by_cases hyx : y = x
      · subst hyx; simp [substConst, usesVar]
      · have hxy : x ≠ y := Ne.symm hyx
        simp [substConst, usesVar, beq_iff_eq, hyx, hxy]
  | modLoad _ => rfl
  | unOp _ e1 ih =>
      simp only [noNestedCap] at hno
      simpa [substConst, usesVar] using ih hno
  | binOp _ e1 e2 ih1 ih2 =>
      simp only [noNestedCap, Bool.and_eq_true] at hno
      simp [substConst, usesVar, ih1 hno.1, ih2 hno.2]
  | ite cond t f ihc iht ihf =>
      simp only [noNestedCap, Bool.and_eq_true] at hno
      simp [substConst, usesVar, ihc hno.1.1, iht hno.1.2, ihf hno.2]
  | letBind y rhs body ihr ihb =>
      simp only [noNestedCap, Bool.and_eq_true] at hno
      simp only [substConst, usesVar, ihr hno.1, Bool.false_or]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hyx : y ≠ x := Ne.symm hxy
        simp [beq_iff_eq, hxy, hyx] at hno ⊢
        exact ihb hno.2
  | lam _ caps _ =>
      simp only [noNestedCap, Bool.not_eq_true'] at hno
      simpa [substConst, usesVar] using hno
  | callDirect _ arg iha =>
      simp only [noNestedCap] at hno
      simpa [substConst, usesVar] using iha hno
  | callClosure f arg ihf iha =>
      simp only [noNestedCap, Bool.and_eq_true] at hno
      simp [substConst, usesVar, ihf hno.1, iha hno.2]

/-- Batch constant substitution eliminates all non-nested-lambda uses of every
    variable bound in `C`. -/
theorem substConstEnv_not_usesVar (x : VarId) (e : Expr) :
    ∀ (C : ConstEnv) (c : ConstVal),
      ConstEnv.lookup C x = some c →
      noNestedCap x e = true →
      usesVar x (substConstEnv C e) = false := by
  induction e with
  | const _ => intro _ _ _ _; rfl
  | var y =>
      intro C c hlook _
      by_cases hyx : y = x
      · subst hyx
        simp [substConstEnv, hlook, usesVar]
      · have hxy : x ≠ y := Ne.symm hyx
        simp only [substConstEnv]
        cases ConstEnv.lookup C y with
        | some _ => rfl
        | none => simp [usesVar, hxy]
  | modLoad _ => intro _ _ _ _; rfl
  | unOp _ e1 ih =>
      intro C c hlook hno
      simpa [substConstEnv, usesVar] using ih C c hlook hno
  | binOp _ e1 e2 ih1 ih2 =>
      intro C c hlook hno
      simp only [noNestedCap, Bool.and_eq_true] at hno
      simp [substConstEnv, usesVar, ih1 C c hlook hno.1, ih2 C c hlook hno.2]
  | ite cond t f ihc iht ihf =>
      intro C c hlook hno
      simp only [noNestedCap, Bool.and_eq_true] at hno
      simp [substConstEnv, usesVar, ihc C c hlook hno.1.1,
            iht C c hlook hno.1.2, ihf C c hlook hno.2]
  | letBind y rhs body ihr ihb =>
      intro C c hlook hno
      simp only [noNestedCap, Bool.and_eq_true] at hno
      simp only [substConstEnv, usesVar, ihr C c hlook hno.1, Bool.false_or]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [beq_iff_eq, hxy] at hno ⊢
        have hlook' : ConstEnv.lookup (ConstEnv.remove C y) x = some c := by
          rw [ConstEnv.lookup_remove_ne C hxy]; exact hlook
        exact ihb (ConstEnv.remove C y) c hlook' hno.2
  | lam _ caps _ =>
      intro C _ _ hno
      simp only [noNestedCap, Bool.not_eq_true'] at hno
      simpa [substConstEnv, usesVar] using hno
  | callDirect _ arg iha =>
      intro C c hlook hno
      simpa [substConstEnv, usesVar] using iha C c hlook hno
  | callClosure f arg ihf iha =>
      intro C c hlook hno
      simp only [noNestedCap, Bool.and_eq_true] at hno
      simp [substConstEnv, usesVar, ihf C c hlook hno.1, iha C c hlook hno.2]

/-- Batch constant substitution never introduces new free variables. -/
theorem substConstEnv_usesVar_subset (x : VarId) (e : Expr) :
    ∀ (C : ConstEnv),
      usesVar x (substConstEnv C e) = true → usesVar x e = true := by
  induction e with
  | const _ => intro _ h; exact h
  | var y =>
      intro C h
      simp only [substConstEnv] at h
      cases hlook : ConstEnv.lookup C y with
      | some _ => simp [hlook, usesVar] at h
      | none => simp [hlook, usesVar] at h ⊢; exact h
  | modLoad _ => intro _ h; exact h
  | unOp _ e1 ih => intro C h; exact ih C h
  | binOp _ e1 e2 ih1 ih2 =>
      intro C h
      simp only [substConstEnv, usesVar, Bool.or_eq_true] at h ⊢
      rcases h with h1 | h2
      · exact Or.inl (ih1 C h1)
      · exact Or.inr (ih2 C h2)
  | ite cond t f ihc iht ihf =>
      intro C h
      simp only [substConstEnv, usesVar, Bool.or_eq_true] at h ⊢
      rcases h with (hc | ht) | hf
      · exact Or.inl (Or.inl (ihc C hc))
      · exact Or.inl (Or.inr (iht C ht))
      · exact Or.inr (ihf C hf)
  | letBind y rhs body ihr ihb =>
      intro C h
      simp only [substConstEnv, usesVar, Bool.or_eq_true] at h ⊢
      rcases h with hr | hb
      · exact Or.inl (ihr C hr)
      · right
        by_cases hxy : x = y
        · subst hxy; simp at hb
        · simp [beq_iff_eq, hxy] at hb ⊢
          exact ihb (ConstEnv.remove C y) hb
  | lam _ _ _ => intro _ h; exact h
  | callDirect _ arg iha => intro C h; exact iha C h
  | callClosure f arg ihf iha =>
      intro C h
      simp only [substConstEnv, usesVar, Bool.or_eq_true] at h ⊢
      rcases h with hf | ha
      · exact Or.inl (ihf C hf)
      · exact Or.inr (iha C ha)

/-- **Exact Semantics Preservation of Batch Constant Substitution**:
    Whenever `ConstEnvValid ρ C`, evaluating `substConstEnv C e` produces the
    exact same `Option Val` as evaluating `e` under every fuel budget `fuel`. -/
theorem substConstEnv_eval_exact (fuel : Nat) (M : ModStore) :
    ∀ {ρ : CapEnv} {C : ConstEnv} {e : Expr},
      ConstEnvValid ρ C →
      eval fuel M ρ (substConstEnv C e) = eval fuel M ρ e := by
  induction fuel with
  | zero => intro _ _ _ _; rfl
  | succ k ih =>
      intro ρ C e hV
      cases e with
      | const _ => rfl
      | var y =>
          simp only [substConstEnv]
          cases hlook : ConstEnv.lookup C y with
          | none => rfl
          | some c =>
              simp only [eval]
              exact (hV y c hlook).symm
      | modLoad _ => rfl
      | unOp op e1 =>
          simp only [substConstEnv, eval]
          rw [ih hV]
      | binOp op e1 e2 =>
          simp only [substConstEnv, eval]
          rw [ih hV, ih hV]
      | ite cond t f =>
          simp only [substConstEnv, eval]
          rw [ih hV]
          cases eval k M ρ cond with
          | none => rfl
          | some vc =>
              cases vc with
              | bool b => cases b <;> simp [ih hV]
              | _ => rfl
      | letBind y rhs body =>
          simp only [substConstEnv, eval]
          rw [ih hV]
          cases eval k M ρ rhs with
          | none => rfl
          | some v =>
              exact ih (ConstEnvValid.cons_remove hV y v)
      | lam _ _ _ => rfl
      | callDirect fid arg =>
          simp only [substConstEnv, eval]
          rw [ih hV]
      | callClosure f arg =>
          simp only [substConstEnv, eval]
          rw [ih hV, ih hV]

/-- Exact semantics preservation of single-variable constant substitution. -/
theorem substConst_eval_exact (fuel : Nat) (M : ModStore) {ρ : CapEnv}
    {x : VarId} {c : ConstVal} (e : Expr) (hx : ρ.lookup x = some (constToVal c)) :
    eval fuel M ρ (substConst x c e) = eval fuel M ρ e := by
  have heq : substConst x c e = substConstEnv [(x, c)] e := by
    induction e with
    | const _ => rfl
    | var y =>
        simp only [substConst, substConstEnv, ConstEnv.lookup]
        by_cases hyx : y = x
        · subst hyx; simp
        · simp [beq_iff_eq, hyx]
    | modLoad _ => rfl
    | unOp _ _ ih => simp [substConst, substConstEnv, ih]
    | binOp _ _ _ ih1 ih2 => simp [substConst, substConstEnv, ih1, ih2]
    | ite _ _ _ ihc iht ihf => simp [substConst, substConstEnv, ihc, iht, ihf]
    | letBind y rhs body ihr ihb =>
        simp only [substConst, substConstEnv, ihr]
        congr 1
        by_cases hyx : y = x
        · subst hyx
          have hrem : ConstEnv.remove [(y, c)] y = [] := by simp [ConstEnv.remove]
          rw [hrem]
          have hnil : ∀ b : Expr, substConstEnv [] b = b := by
            intro b
            induction b with
            | const _ => rfl
            | var _ => rfl
            | modLoad _ => rfl
            | unOp _ _ ih => simp [substConstEnv, ih]
            | binOp _ _ _ ih1 ih2 => simp [substConstEnv, ih1, ih2]
            | ite _ _ _ ihc iht ihf => simp [substConstEnv, ihc, iht, ihf]
            | letBind z _ _ ihr ihb =>
                have hr : ConstEnv.remove [] z = [] := rfl
                simp [substConstEnv, hr, ihr, ihb]
            | lam _ _ _ => rfl
            | callDirect _ _ ih => simp [substConstEnv, ih]
            | callClosure _ _ ih1 ih2 => simp [substConstEnv, ih1, ih2]
          simp [hnil]
        · have hrem : ConstEnv.remove [(x, c)] y = [(x, c)] := by
            simp [ConstEnv.remove, bne_iff_ne, Ne.symm hyx]
          simp [beq_iff_eq, hyx, hrem, ihb]
    | lam _ _ _ => rfl
    | callDirect _ _ ih => simp [substConst, substConstEnv, ih]
    | callClosure _ _ ih1 ih2 => simp [substConst, substConstEnv, ih1, ih2]
  rw [heq]
  apply substConstEnv_eval_exact fuel M
  intro y cy hlook
  simp only [ConstEnv.lookup] at hlook
  by_cases hyx : y = x
  · subst hyx
    simp at hlook
    subst hlook
    exact hx
  · simp [beq_iff_eq, hyx] at hlook

/-- Constant-capture dropping pass on a closure: substitutes known compile-time
    constants (excluding `param`) into `body`, then prunes all now-unused captures. -/
def dropConstClosure (C : ConstEnv) (param : VarId) (caps : List VarId) (body : Expr) :
    List VarId × Expr :=
  let C'    := ConstEnv.remove (C.filter (fun p => caps.contains p.1)) param
  let body' := substConstEnv C' body
  let caps' := dropUnusedCaps param caps body'
  (caps', body')

/-- Dropping compile-time constant captures never increases capture count. -/
theorem dropConstClosure_len_le (C : ConstEnv) (param : VarId) (caps : List VarId) (body : Expr) :
    (dropConstClosure C param caps body).1.length ≤ caps.length :=
  dropUnusedCaps_len_le _ _ _

/-- Every non-shadowed constant variable with no nested-lambda capture is strictly
    dropped from the minimized capture list. -/
theorem dropConstClosure_drops_const {C : ConstEnv} {param x : VarId} {c : ConstVal}
    {caps : List VarId} {body : Expr}
    (hmem : x ∈ caps) (hne : x ≠ param)
    (hlook : ConstEnv.lookup C x = some c)
    (hno : noNestedCap x body = true) :
    x ∉ (dropConstClosure C param caps body).1 := by
  intro hx
  simp only [dropConstClosure, dropUnusedCaps, List.mem_filter, isCapUsed,
             Bool.and_eq_true, bne_iff_ne] at hx
  have hlookFilt : ConstEnv.lookup (C.filter (fun p => caps.contains p.1)) x = some c :=
    ConstEnv.lookup_filter_contains hmem hlook
  have hlook' : ConstEnv.lookup
      (ConstEnv.remove (C.filter (fun p => caps.contains p.1)) param) x = some c := by
    rw [ConstEnv.lookup_remove_ne _ hne]
    exact hlookFilt
  have hnot := substConstEnv_not_usesVar x body _ c hlook' hno
  rw [hnot] at hx
  exact Bool.false_ne_true hx.2.2

/-- **Compile-Time Constant Capture Dropping Soundness (Batch)**:
    Substituting known compile-time constants into a closure body and dropping
    the resulting unused constant captures preserves closure evaluation identically
    for every argument `arg` and every fuel budget `fuel`. -/
theorem dropConstClosure_apply_sound (fuel : Nat) (M : ModStore) (ρ : CapEnv)
    (C : ConstEnv) (param : VarId) (caps : List VarId) (body : Expr) (arg : Val)
    (hb : CapsBound ρ caps) (hV : ConstEnvValid ρ C) :
    ∃ v1 v2,
      eval 1 M ρ (.lam param caps body) = some v1 ∧
      eval 1 M ρ (.lam param (dropConstClosure C param caps body).1
                              (dropConstClosure C param caps body).2) = some v2 ∧
      applyClosure fuel M v1 arg = applyClosure fuel M v2 arg := by
  obtain ⟨cenv1, hc1⟩ := CapEnv.capture_isSome_of_bound hb
  let C'    := ConstEnv.remove (C.filter (fun p => caps.contains p.1)) param
  let body' := substConstEnv C' body
  let caps' := dropUnusedCaps param caps body'
  obtain ⟨cenv2, hc2⟩ := CapEnv.capture_filter_of_some (isCapUsed param body') hc1
  refine ⟨.clos param cenv1 body, .clos param cenv2 body', ?_, ?_, ?_⟩
  · simp [eval, hc1]
  · simp only [dropConstClosure, dropUnusedCaps, eval]
    rw [show ρ.capture (List.filter (isCapUsed param (substConstEnv C' body)) caps) = some cenv2 from hc2]
  · simp only [applyClosure]
    have hV1 : ConstEnvValid cenv1 (C.filter (fun p => caps.contains p.1)) :=
      ConstEnvValid.capture_filter hc1 hV
    have hV2 : ConstEnvValid (.cons param arg cenv1) C' :=
      ConstEnvValid.cons_remove hV1 param arg
    have hsubst : eval fuel M (.cons param arg cenv1) body' =
        eval fuel M (.cons param arg cenv1) body :=
      substConstEnv_eval_exact fuel M hV2
    have hagree : eval fuel M (.cons param arg cenv1) body' =
        eval fuel M (.cons param arg cenv2) body' :=
      eval_env_agree fuel M (dropUnusedCaps_env_agree hc1 hc2 arg)
    exact hsubst.symm.trans hagree

/-! ============================================================================
    Part 4: Immutable Module-Level Binding Capture Lifting, Store Evolution
            Invariance, Function Reference Lifting, and Module Capture Dropping
    ============================================================================ -/

/-- Mapping from captured local variables to module-level global symbols. -/
abbrev ModMap := List (VarId × ModSym)

/-- Look up a variable in a `ModMap` (head shadows tail). -/
def ModMap.lookup : ModMap → VarId → Option ModSym
  | [],            _ => none
  | (y, m) :: rest, x => if x == y then some m else ModMap.lookup rest x

/-- Remove all bindings for `y` from `G` (used when entering a shadowing `letBind` or `lam` param). -/
def ModMap.remove (G : ModMap) (y : VarId) : ModMap :=
  G.filter (fun p => p.1 != y)

/-- Semantic soundness invariant: every mapping `x ↦ m` in `G` refers to an
    **immutable** module-level binding whose value in `M` equals `ρ.lookup x`. -/
def ModMapValid (M : ModStore) (ρ : CapEnv) (G : ModMap) : Prop :=
  ∀ x m, ModMap.lookup G x = some m →
    M.isImmutable m = true ∧ ρ.lookup x = M.globals m

/-- Module store evolution: mutable globals may change between closure creation (`M1`)
    and closure invocation (`M2`), but every immutable global retains its exact value
    and immutability status. -/
def ModStoreEvolves (M1 M2 : ModStore) : Prop :=
  ∀ m, M1.isImmutable m = true → M2.globals m = M1.globals m ∧ M2.isImmutable m = true

theorem ModStoreEvolves.refl (M : ModStore) : ModStoreEvolves M M :=
  fun _ hm => ⟨rfl, hm⟩

theorem ModStoreEvolves.trans {M1 M2 M3 : ModStore}
    (h12 : ModStoreEvolves M1 M2) (h23 : ModStoreEvolves M2 M3) :
    ModStoreEvolves M1 M3 := by
  intro m hm1
  obtain ⟨hg12, hi12⟩ := h12 m hm1
  obtain ⟨hg23, hi23⟩ := h23 m hi12
  exact ⟨hg23.trans hg12, hi23⟩

theorem ModMap.lookup_remove_self (G : ModMap) (y : VarId) :
    ModMap.lookup (ModMap.remove G y) y = none := by
  induction G with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨k, m⟩
      unfold ModMap.remove at ih ⊢
      simp only [List.filter]
      by_cases hky : k = y
      · subst hky
        simp only [bne_self_eq_false]
        exact ih
      · have hne : (k != y) = true := bne_iff_ne.mpr hky
        have hyk : (y == k) = false := beq_false_of_ne (Ne.symm hky)
        simp only [hne, ModMap.lookup, hyk]
        exact ih

theorem ModMap.lookup_remove_ne (G : ModMap) {x y : VarId} (hxy : x ≠ y) :
    ModMap.lookup (ModMap.remove G y) x = ModMap.lookup G x := by
  induction G with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨k, m⟩
      unfold ModMap.remove at ih ⊢
      simp only [List.filter]
      by_cases hky : k = y
      · subst hky
        have hxk : (x == k) = false := beq_false_of_ne hxy
        simp only [bne_self_eq_false, ModMap.lookup, hxk]
        exact ih
      · have hne : (k != y) = true := bne_iff_ne.mpr hky
        simp only [hne, ModMap.lookup]
        by_cases hxk : x = k
        · subst hxk; simp
        · have hxkf : (x == k) = false := beq_false_of_ne hxk
          simp only [hxkf]
          exact ih

theorem ModMap.lookup_filter_contains {G : ModMap} {caps : List VarId} {x : VarId}
    {m : ModSym} (hmem : x ∈ caps) (hlook : ModMap.lookup G x = some m) :
    ModMap.lookup (G.filter (fun p => caps.contains p.1)) x = some m := by
  induction G with
  | nil => cases hlook
  | cons p rest ih =>
      rcases p with ⟨k, mk⟩
      simp only [ModMap.lookup] at hlook
      simp only [List.filter]
      by_cases hxk : x = k
      · subst hxk
        simp at hlook
        subst hlook
        have hck : caps.contains x = true := List.contains_iff_mem.mpr hmem
        simp only [hck, ModMap.lookup, beq_self_eq_true, ↓reduceIte]
      · have hxkf : (x == k) = false := beq_false_of_ne hxk
        simp only [hxkf, Bool.false_eq_true, ↓reduceIte] at hlook
        cases hck : caps.contains k with
        | false => exact ih hlook
        | true =>
            simp only [ModMap.lookup, hxkf, Bool.false_eq_true, ↓reduceIte]
            exact ih hlook

/-- `ModMapValid` is preserved across module store evolution `M1 → M2` because every
    symbol in `G` is immutable. -/
theorem ModMapValid.evolve {M1 M2 : ModStore} {ρ : CapEnv} {G : ModMap}
    (hV : ModMapValid M1 ρ G) (hEv : ModStoreEvolves M1 M2) :
    ModMapValid M2 ρ G := by
  intro x m hlook
  obtain ⟨himm, hval⟩ := hV x m hlook
  obtain ⟨hg2, himm2⟩ := hEv m himm
  exact ⟨himm2, hval.trans hg2.symm⟩

/-- Extending `ρ` with a shadowing binding `y ↦ v` preserves `ModMapValid` once `y` is removed. -/
theorem ModMapValid.cons_remove {M : ModStore} {ρ : CapEnv} {G : ModMap}
    (hV : ModMapValid M ρ G) (y : VarId) (v : Val) :
    ModMapValid M (.cons y v ρ) (ModMap.remove G y) := by
  intro x m hlook
  by_cases hxy : x = y
  · subst hxy
    rw [ModMap.lookup_remove_self] at hlook
    cases hlook
  · rw [ModMap.lookup_remove_ne G hxy] at hlook
    rw [CapEnv.lookup_cons_ne hxy]
    exact hV x m hlook

/-- Restricting `ModMapValid` from enclosing `ρ` to captured sub-environment `cenv`. -/
theorem ModMapValid.capture_filter {M : ModStore} {ρ cenv : CapEnv} {caps : List VarId}
    {G : ModMap} (hc : ρ.capture caps = some cenv) (hV : ModMapValid M ρ G) :
    ModMapValid M cenv (G.filter (fun p => caps.contains p.1)) := by
  intro x m hlook
  have haux : ∀ L : ModMap,
      ModMap.lookup (L.filter (fun p => caps.contains p.1)) x = some m →
      x ∈ caps ∧ ModMap.lookup L x = some m := by
    intro L
    induction L with
    | nil => intro h; cases h
    | cons p rest ih =>
        rcases p with ⟨k, mk⟩
        simp only [List.filter]
        cases hmem : caps.contains k with
        | false =>
            intro h
            obtain ⟨hxcap, hrest⟩ := ih h
            have hxk : x ≠ k := by
              intro heq; subst heq
              simp [List.contains_eq_mem] at hmem
              exact hmem hxcap
            exact ⟨hxcap, by simp [ModMap.lookup, beq_iff_eq, hxk, hrest]⟩
        | true =>
            simp only [ModMap.lookup]
            by_cases hxk : x = k
            · subst hxk
              intro h; simp at h; subst h
              exact ⟨List.contains_iff_mem.mp hmem, by simp⟩
            · simp [beq_iff_eq, hxk]
              intro h; exact ih h
  obtain ⟨hxcap, hG⟩ := haux G hlook
  obtain ⟨himm, hval⟩ := hV x m hG
  refine ⟨himm, ?_⟩
  rw [CapEnv.capture_lookup_eq hc x]
  simp [hxcap, hval]

/-- Shadowing-safe lifting of module-level variable reads `var y` to direct `modLoad m`. -/
def substModMap (G : ModMap) : Expr → Expr
  | .const k            => .const k
  | .var y              =>
      match ModMap.lookup G y with
      | some m => .modLoad m
      | none   => .var y
  | .modLoad m          => .modLoad m
  | .unOp op e1         => .unOp op (substModMap G e1)
  | .binOp op e1 e2     => .binOp op (substModMap G e1) (substModMap G e2)
  | .ite cond t f       => .ite (substModMap G cond) (substModMap G t) (substModMap G f)
  | .letBind y rhs body =>
      .letBind y (substModMap G rhs) (substModMap (ModMap.remove G y) body)
  | .lam param caps b   => .lam param caps b
  | .callDirect fid arg => .callDirect fid (substModMap G arg)
  | .callClosure f arg  => .callClosure (substModMap G f) (substModMap G arg)

/-- Lifting module-level captures eliminates all non-nested-lambda uses of every
    variable in `G`. -/
theorem substModMap_not_usesVar (x : VarId) (e : Expr) :
    ∀ (G : ModMap) (m : ModSym),
      ModMap.lookup G x = some m →
      noNestedCap x e = true →
      usesVar x (substModMap G e) = false := by
  induction e with
  | const _ => intro _ _ _ _; rfl
  | var y =>
      intro G m hlook _
      by_cases hyx : y = x
      · subst hyx
        simp [substModMap, hlook, usesVar]
      · have hxy : x ≠ y := Ne.symm hyx
        simp only [substModMap]
        cases ModMap.lookup G y with
        | some _ => rfl
        | none => simp [usesVar, hxy]
  | modLoad _ => intro _ _ _ _; rfl
  | unOp _ e1 ih =>
      intro G m hlook hno
      simpa [substModMap, usesVar] using ih G m hlook hno
  | binOp _ e1 e2 ih1 ih2 =>
      intro G m hlook hno
      simp only [noNestedCap, Bool.and_eq_true] at hno
      simp [substModMap, usesVar, ih1 G m hlook hno.1, ih2 G m hlook hno.2]
  | ite cond t f ihc iht ihf =>
      intro G m hlook hno
      simp only [noNestedCap, Bool.and_eq_true] at hno
      simp [substModMap, usesVar, ihc G m hlook hno.1.1,
            iht G m hlook hno.1.2, ihf G m hlook hno.2]
  | letBind y rhs body ihr ihb =>
      intro G m hlook hno
      simp only [noNestedCap, Bool.and_eq_true] at hno
      simp only [substModMap, usesVar, ihr G m hlook hno.1, Bool.false_or]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [beq_iff_eq, hxy] at hno ⊢
        have hlook' : ModMap.lookup (ModMap.remove G y) x = some m := by
          rw [ModMap.lookup_remove_ne G hxy]; exact hlook
        exact ihb (ModMap.remove G y) m hlook' hno.2
  | lam _ caps _ =>
      intro G _ _ hno
      simp only [noNestedCap, Bool.not_eq_true'] at hno
      simpa [substModMap, usesVar] using hno
  | callDirect _ arg iha =>
      intro G m hlook hno
      simpa [substModMap, usesVar] using iha G m hlook hno
  | callClosure f arg ihf iha =>
      intro G m hlook hno
      simp only [noNestedCap, Bool.and_eq_true] at hno
      simp [substModMap, usesVar, ihf G m hlook hno.1, iha G m hlook hno.2]

/-- **Exact Semantics Preservation of Module-Level Capture Lifting**:
    Whenever `ModMapValid M ρ G`, lifting `var y` to `modLoad m` preserves
    evaluation identically under every fuel budget `fuel`. -/
theorem substModMap_eval_exact (fuel : Nat) (M : ModStore) :
    ∀ {ρ : CapEnv} {G : ModMap} {e : Expr},
      ModMapValid M ρ G →
      eval fuel M ρ (substModMap G e) = eval fuel M ρ e := by
  induction fuel with
  | zero => intro _ _ _ _; rfl
  | succ k ih =>
      intro ρ G e hV
      cases e with
      | const _ => rfl
      | var y =>
          simp only [substModMap]
          cases hlook : ModMap.lookup G y with
          | none => rfl
          | some m =>
              simp only [eval]
              exact (hV y m hlook).2.symm
      | modLoad _ => rfl
      | unOp op e1 =>
          simp only [substModMap, eval]
          rw [ih hV]
      | binOp op e1 e2 =>
          simp only [substModMap, eval]
          rw [ih hV, ih hV]
      | ite cond t f =>
          simp only [substModMap, eval]
          rw [ih hV]
          cases eval k M ρ cond with
          | none => rfl
          | some vc =>
              cases vc with
              | bool b => cases b <;> simp [ih hV]
              | _ => rfl
      | letBind y rhs body =>
          simp only [substModMap, eval]
          rw [ih hV]
          cases eval k M ρ rhs with
          | none => rfl
          | some v =>
              exact ih (ModMapValid.cons_remove hV y v)
      | lam _ _ _ => rfl
      | callDirect fid arg =>
          simp only [substModMap, eval]
          rw [ih hV]
      | callClosure f arg =>
          simp only [substModMap, eval]
          rw [ih hV, ih hV]

/-- Module-level capture dropping pass on a closure: lifts immutable module-level
    reads (excluding `param`) to `modLoad`, then prunes all now-unused captures. -/
def dropModClosure (G : ModMap) (param : VarId) (caps : List VarId) (body : Expr) :
    List VarId × Expr :=
  let G'    := ModMap.remove (G.filter (fun p => caps.contains p.1)) param
  let body' := substModMap G' body
  let caps' := dropUnusedCaps param caps body'
  (caps', body')

theorem dropModClosure_len_le (G : ModMap) (param : VarId) (caps : List VarId) (body : Expr) :
    (dropModClosure G param caps body).1.length ≤ caps.length :=
  dropUnusedCaps_len_le _ _ _

/-- Every non-shadowed immutable module-level capture with no nested-lambda capture
    is strictly dropped from the minimized capture list. -/
theorem dropModClosure_drops_mod {G : ModMap} {param x : VarId} {m : ModSym}
    {caps : List VarId} {body : Expr}
    (hmem : x ∈ caps) (hne : x ≠ param)
    (hlook : ModMap.lookup G x = some m)
    (hno : noNestedCap x body = true) :
    x ∉ (dropModClosure G param caps body).1 := by
  intro hx
  simp only [dropModClosure, dropUnusedCaps, List.mem_filter, isCapUsed,
             Bool.and_eq_true, bne_iff_ne] at hx
  have hlookFilt : ModMap.lookup (G.filter (fun p => caps.contains p.1)) x = some m :=
    ModMap.lookup_filter_contains hmem hlook
  have hlook' : ModMap.lookup
      (ModMap.remove (G.filter (fun p => caps.contains p.1)) param) x = some m := by
    rw [ModMap.lookup_remove_ne _ hne]
    exact hlookFilt
  have hnot := substModMap_not_usesVar x body _ m hlook' hno
  rw [hnot] at hx
  exact Bool.false_ne_true hx.2.2

/-- **Immutable Module-Level Capture Dropping Soundness Across Store Evolution**:
    Even if mutable module globals change between closure creation (`M1`) and
    closure invocation (`M2`) (`ModStoreEvolves M1 M2`), lifting immutable
    module-level captures to `modLoad` and dropping them from the closure
    environment preserves closure evaluation identically! -/
theorem dropModClosure_apply_sound_evolve (fuel : Nat) (M1 M2 : ModStore) (ρ : CapEnv)
    (G : ModMap) (param : VarId) (caps : List VarId) (body : Expr) (arg : Val)
    (hb : CapsBound ρ caps) (hV : ModMapValid M1 ρ G) (hEv : ModStoreEvolves M1 M2) :
    ∃ v1 v2,
      eval 1 M1 ρ (.lam param caps body) = some v1 ∧
      eval 1 M1 ρ (.lam param (dropModClosure G param caps body).1
                               (dropModClosure G param caps body).2) = some v2 ∧
      applyClosure fuel M2 v1 arg = applyClosure fuel M2 v2 arg := by
  obtain ⟨cenv1, hc1⟩ := CapEnv.capture_isSome_of_bound hb
  let G'    := ModMap.remove (G.filter (fun p => caps.contains p.1)) param
  let body' := substModMap G' body
  let caps' := dropUnusedCaps param caps body'
  obtain ⟨cenv2, hc2⟩ := CapEnv.capture_filter_of_some (isCapUsed param body') hc1
  refine ⟨.clos param cenv1 body, .clos param cenv2 body', ?_, ?_, ?_⟩
  · simp [eval, hc1]
  · simp only [dropModClosure, dropUnusedCaps, eval]
    rw [show ρ.capture (List.filter (isCapUsed param (substModMap G' body)) caps) = some cenv2 from hc2]
  · simp only [applyClosure]
    have hV1 : ModMapValid M1 cenv1 (G.filter (fun p => caps.contains p.1)) :=
      ModMapValid.capture_filter hc1 hV
    have hV1' : ModMapValid M2 cenv1 (G.filter (fun p => caps.contains p.1)) :=
      ModMapValid.evolve hV1 hEv
    have hV2 : ModMapValid M2 (.cons param arg cenv1) G' :=
      ModMapValid.cons_remove hV1' param arg
    have hsubst : eval fuel M2 (.cons param arg cenv1) body' =
        eval fuel M2 (.cons param arg cenv1) body :=
      substModMap_eval_exact fuel M2 hV2
    have hagree : eval fuel M2 (.cons param arg cenv1) body' =
        eval fuel M2 (.cons param arg cenv2) body' :=
      eval_env_agree fuel M2 (dropUnusedCaps_env_agree hc1 hc2 arg)
    exact hsubst.symm.trans hagree

/-- Corollary: module-level capture dropping soundness under a stationary module store `M`. -/
theorem dropModClosure_apply_sound (fuel : Nat) (M : ModStore) (ρ : CapEnv)
    (G : ModMap) (param : VarId) (caps : List VarId) (body : Expr) (arg : Val)
    (hb : CapsBound ρ caps) (hV : ModMapValid M ρ G) :
    ∃ v1 v2,
      eval 1 M ρ (.lam param caps body) = some v1 ∧
      eval 1 M ρ (.lam param (dropModClosure G param caps body).1
                              (dropModClosure G param caps body).2) = some v2 ∧
      applyClosure fuel M v1 arg = applyClosure fuel M v2 arg :=
  dropModClosure_apply_sound_evolve fuel M M ρ G param caps body arg hb hV (ModStoreEvolves.refl M)

/-- Module-level function reference capture dropping: if a captured variable `x`
    holds a module-level function reference `Val.fnRef fid`, substituting
    `ConstVal.fnRef fid` drops the capture identically. -/
theorem dropModFnRef_apply_sound (fuel : Nat) (M : ModStore) (ρ : CapEnv)
    (param x : VarId) (fid : FnId) (caps : List VarId) (body : Expr) (arg : Val)
    (hb : CapsBound ρ caps) (hfn : ρ.lookup x = some (.fnRef fid)) :
    ∃ v1 v2,
      eval 1 M ρ (.lam param caps body) = some v1 ∧
      eval 1 M ρ (.lam param (dropConstClosure [(x, .fnRef fid)] param caps body).1
                              (dropConstClosure [(x, .fnRef fid)] param caps body).2) = some v2 ∧
      applyClosure fuel M v1 arg = applyClosure fuel M v2 arg := by
  apply dropConstClosure_apply_sound fuel M ρ [(x, .fnRef fid)] param caps body arg hb
  intro y c hlook
  simp only [ConstEnv.lookup] at hlook
  by_cases hyx : y = x
  · subst hyx
    simp at hlook; subst hlook
    exact hfn
  · simp [beq_iff_eq, hyx] at hlook

/-! ============================================================================
    Part 5: Flat Slot-Indexed Closure IR, Slot Compaction Bijection, Layout
            Remapping Soundness, and Zero-Capture Static Function Promotion
    ============================================================================ -/

/-- Flat slot-indexed closure body IR: captured variables are addressed directly
    by zero-based slot index `capSlot i` into a dense flat environment vector. -/
inductive FlatExpr where
  | const      : ConstVal → FlatExpr
  | var        : VarId → FlatExpr
  | capSlot    : SlotIdx → FlatExpr
  | modLoad    : ModSym → FlatExpr
  | unOp       : UnOp → FlatExpr → FlatExpr
  | binOp      : BinOp → FlatExpr → FlatExpr → FlatExpr
  | ite        : FlatExpr → FlatExpr → FlatExpr → FlatExpr
  | letBind    : VarId → FlatExpr → FlatExpr → FlatExpr
  | callDirect : FnId → FlatExpr → FlatExpr
  deriving DecidableEq, Repr

/-- Flat closure environment layout: ordered list of captured variable names
    corresponding 1-to-1 with indices `0, 1, ..., layout.length - 1`. -/
abbrev SlotLayout := List VarId

/-- Look up the first zero-based slot index of `x` in `layout`. -/
def findSlot : SlotLayout → VarId → Option SlotIdx
  | [],      _ => none
  | y :: ys, x =>
      if x == y then some 0
      else (findSlot ys x).map (· + 1)

/-- Pack a flat dense value vector from enclosing environment `ρ` according to `layout`. -/
def packSlots (ρ : CapEnv) : SlotLayout → Option (List Val)
  | []      => some []
  | x :: xs =>
      match ρ.lookup x, packSlots ρ xs with
      | some v, some rest => some (v :: rest)
      | _, _              => none

/-- Lower a named closure body (with local bound set `locals`) to flat slot-indexed IR.
    Variables in `locals` stay as `FlatExpr.var`; other variables present in `layout`
    become `FlatExpr.capSlot i`. -/
def lowerToFlat (locals : List VarId) (layout : SlotLayout) : Expr → Option FlatExpr
  | .const c => some (.const c)
  | .var x =>
      if locals.contains x then some (.var x)
      else
        match findSlot layout x with
        | some i => some (.capSlot i)
        | none   => some (.var x)
  | .modLoad m => some (.modLoad m)
  | .unOp op e1 => (lowerToFlat locals layout e1).map (.unOp op)
  | .binOp op e1 e2 =>
      match lowerToFlat locals layout e1, lowerToFlat locals layout e2 with
      | some f1, some f2 => some (.binOp op f1 f2)
      | _, _             => none
  | .ite c t f =>
      match lowerToFlat locals layout c, lowerToFlat locals layout t, lowerToFlat locals layout f with
      | some fc, some ft, some ff => some (.ite fc ft ff)
      | _, _, _                   => none
  | .letBind y rhs body =>
      match lowerToFlat locals layout rhs, lowerToFlat (y :: locals) layout body with
      | some fr, some fb => some (.letBind y fr fb)
      | _, _             => none
  | .lam _ _ _ => none
  | .callDirect fid arg => (lowerToFlat locals layout arg).map (.callDirect fid)
  | .callClosure _ _ => none

/-- Fuel-indexed big-step evaluator for flat slot-indexed closure bodies. -/
def evalFlat : Nat → ModStore → List Val → CapEnv → FlatExpr → Option Val
  | 0, _, _, _, _ => none
  | fuel + 1, M, slots, locals, fe =>
      match fe with
      | .const c => some (constToVal c)
      | .var x => locals.lookup x
      | .capSlot i => slots[i]?
      | .modLoad m => M.globals m
      | .unOp op e1 =>
          match evalFlat fuel M slots locals e1 with
          | some v1 => evalUnOp op v1
          | none    => none
      | .binOp op e1 e2 =>
          match evalFlat fuel M slots locals e1, evalFlat fuel M slots locals e2 with
          | some v1, some v2 => evalBinOp op v1 v2
          | _, _             => none
      | .ite c t f =>
          match evalFlat fuel M slots locals c with
          | some (.bool true)  => evalFlat fuel M slots locals t
          | some (.bool false) => evalFlat fuel M slots locals f
          | _                  => none
      | .letBind x rhs body =>
          match evalFlat fuel M slots locals rhs with
          | some v => evalFlat fuel M slots (.cons x v locals) body
          | none   => none
      | .callDirect fid arg =>
          match evalFlat fuel M slots locals arg, M.fns fid with
          | some av, some (p, body) => eval fuel M (.cons p av .nil) body
          | _, _                    => none

/-- Remap a flat slot index from `oldLayout` to compacted `newLayout`. -/
def remapSlot (oldLayout newLayout : SlotLayout) (i : SlotIdx) : Option SlotIdx :=
  match oldLayout[i]? with
  | some x => findSlot newLayout x
  | none   => none

/-- Remap all `capSlot` indices in a `FlatExpr` from `oldLayout` to `newLayout`. -/
def remapFlatExpr (oldLayout newLayout : SlotLayout) : FlatExpr → Option FlatExpr
  | .const c => some (.const c)
  | .var x => some (.var x)
  | .capSlot i => (remapSlot oldLayout newLayout i).map FlatExpr.capSlot
  | .modLoad m => some (.modLoad m)
  | .unOp op e1 => (remapFlatExpr oldLayout newLayout e1).map (.unOp op)
  | .binOp op e1 e2 =>
      match remapFlatExpr oldLayout newLayout e1, remapFlatExpr oldLayout newLayout e2 with
      | some f1, some f2 => some (.binOp op f1 f2)
      | _, _             => none
  | .ite c t f =>
      match remapFlatExpr oldLayout newLayout c,
            remapFlatExpr oldLayout newLayout t,
            remapFlatExpr oldLayout newLayout f with
      | some fc, some ft, some ff => some (.ite fc ft ff)
      | _, _, _                   => none
  | .letBind x rhs body =>
      match remapFlatExpr oldLayout newLayout rhs, remapFlatExpr oldLayout newLayout body with
      | some fr, some fb => some (.letBind x fr fb)
      | _, _             => none
  | .callDirect fid arg => (remapFlatExpr oldLayout newLayout arg).map (.callDirect fid)

/-- Predicate: every `capSlot i` referenced in `fe` is kept by `keep` in `oldLayout`. -/
def flatSlotsKept (oldLayout : SlotLayout) (keep : VarId → Bool) : FlatExpr → Bool
  | .const _         => true
  | .var _           => true
  | .capSlot i       =>
      match oldLayout[i]? with
      | some x => keep x
      | none   => false
  | .modLoad _       => true
  | .unOp _ e1       => flatSlotsKept oldLayout keep e1
  | .binOp _ e1 e2   => flatSlotsKept oldLayout keep e1 && flatSlotsKept oldLayout keep e2
  | .ite c t f       =>
      flatSlotsKept oldLayout keep c && flatSlotsKept oldLayout keep t && flatSlotsKept oldLayout keep f
  | .letBind _ r b   => flatSlotsKept oldLayout keep r && flatSlotsKept oldLayout keep b
  | .callDirect _ a  => flatSlotsKept oldLayout keep a

/-- Append two `CapEnv`s (head environment shadows tail environment). -/
def CapEnv.append : CapEnv → CapEnv → CapEnv
  | .nil, tail          => tail
  | .cons k v r, tail   => .cons k v (r.append tail)

theorem CapEnv.lookup_append : ∀ (l tail : CapEnv) (x : VarId),
    (l.append tail).lookup x =
      match l.lookup x with
      | some v => some v
      | none   => tail.lookup x
  | .nil, _, _ => rfl
  | .cons k v r, tail, x => by
      simp only [CapEnv.append, CapEnv.lookup]
      by_cases hxk : x = k
      · subst hxk; simp
      · simp [beq_iff_eq, hxk, CapEnv.lookup_append r tail x]

/-! ### Flat Slot Packing & Compaction Lemmas -/

theorem packSlots_length {ρ : CapEnv} {layout : SlotLayout} {vals : List Val}
    (h : packSlots ρ layout = some vals) : vals.length = layout.length := by
  induction layout generalizing vals with
  | nil =>
      simp [packSlots] at h; subst h; rfl
  | cons y ys ih =>
      simp only [packSlots] at h
      cases hly : ρ.lookup y with
      | none => simp [hly] at h
      | some v =>
          cases hys : packSlots ρ ys with
          | none => simp [hly, hys] at h
          | some rest =>
              simp [hly, hys] at h
              subst h
              simp [ih hys]

theorem packSlots_isSome_of_bound {ρ : CapEnv} {layout : SlotLayout}
    (hb : CapsBound ρ layout) : ∃ vals, packSlots ρ layout = some vals := by
  induction layout with
  | nil => exact ⟨[], rfl⟩
  | cons y ys ih =>
      have hy : (ρ.lookup y).isSome = true := hb y (List.mem_cons_self ..)
      have hys : CapsBound ρ ys := fun z hz => hb z (List.mem_cons_of_mem y hz)
      obtain ⟨rest, hrest⟩ := ih hys
      cases hly : ρ.lookup y with
      | none => simp [hly] at hy
      | some v => exact ⟨v :: rest, by simp [packSlots, hly, hrest]⟩

theorem bound_of_packSlots_some {ρ : CapEnv} {layout : SlotLayout} {vals : List Val}
    (h : packSlots ρ layout = some vals) : CapsBound ρ layout := by
  induction layout generalizing vals with
  | nil => intro _ hx; cases hx
  | cons y ys ih =>
      simp only [packSlots] at h
      cases hly : ρ.lookup y with
      | none => simp [hly] at h
      | some v =>
          cases hys : packSlots ρ ys with
          | none => simp [hly, hys] at h
          | some rest =>
              simp [hly, hys] at h
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hmem
              · simp [hly]
              · exact ih hys x hmem

/-- Exact slot lookup correspondence: indexing into `packSlots ρ layout` at `i`
    returns `ρ.lookup x` whenever `layout[i]? = some x`. -/
theorem packSlots_getElem?_eq {ρ : CapEnv} {layout : SlotLayout} {vals : List Val}
    (h : packSlots ρ layout = some vals) :
    ∀ (i : SlotIdx) (x : VarId), layout[i]? = some x → vals[i]? = ρ.lookup x := by
  induction layout generalizing vals with
  | nil =>
      intro i x hx; simp at hx
  | cons y ys ih =>
      simp only [packSlots] at h
      cases hly : ρ.lookup y with
      | none => simp [hly] at h
      | some v =>
          cases hys : packSlots ρ ys with
          | none => simp [hly, hys] at h
          | some rest =>
              simp [hly, hys] at h
              subst h
              intro i x hx
              cases i with
              | zero =>
                  simp at hx
                  subst hx
                  simp [hly]
              | succ i' =>
                  simp at hx ⊢
                  exact ih hys i' x hx

/-- `findSlot layout x = some i` implies `layout[i]? = some x`. -/
theorem findSlot_getElem? {layout : SlotLayout} {x : VarId} {i : SlotIdx}
    (h : findSlot layout x = some i) : layout[i]? = some x := by
  induction layout generalizing i with
  | nil => simp [findSlot] at h
  | cons y ys ih =>
      simp only [findSlot] at h
      by_cases hxy : x = y
      · subst hxy
        simp at h; subst h; simp
      · have hxf : (x == y) = false := beq_false_of_ne hxy
        simp only [hxf, Bool.false_eq_true, ↓reduceIte] at h
        cases hf : findSlot ys x with
        | none => simp [hf] at h
        | some i' =>
            simp [hf] at h
            subst h
            simp [ih hf]

/-- If `x ∈ layout`, then `findSlot layout x` succeeds with some slot index `i`. -/
theorem findSlot_isSome_of_mem {layout : SlotLayout} {x : VarId} (h : x ∈ layout) :
    ∃ i, findSlot layout x = some i := by
  induction layout with
  | nil => cases h
  | cons y ys ih =>
      simp only [findSlot]
      by_cases hxy : x = y
      · subst hxy; exact ⟨0, by simp⟩
      · have hxf : (x == y) = false := beq_false_of_ne hxy
        simp only [hxf, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp h with rfl | hmem
        · exact absurd rfl hxy
        · obtain ⟨i', hi'⟩ := ih hmem
          exact ⟨i' + 1, by simp [hi']⟩

/-- If `findSlot layout x = none`, then `x ∉ layout`. -/
theorem not_mem_of_findSlot_none {layout : SlotLayout} {x : VarId}
    (h : findSlot layout x = none) : x ∉ layout := by
  intro hmem
  obtain ⟨i, hi⟩ := findSlot_isSome_of_mem hmem
  rw [h] at hi
  cases hi

/-- Combining `findSlot` and `packSlots`: slot index `i` always yields `ρ.lookup x`. -/
theorem findSlot_packSlots_exact {ρ : CapEnv} {layout : SlotLayout} {vals : List Val}
    {x : VarId} {i : SlotIdx}
    (hpack : packSlots ρ layout = some vals) (hfind : findSlot layout x = some i) :
    vals[i]? = ρ.lookup x :=
  packSlots_getElem?_eq hpack i x (findSlot_getElem? hfind)

/-- **Flat Closure Lowering Soundness**:
    Lowering a closure body to flat slot-indexed IR (`lowerToFlat`) and evaluating
    with packed flat slots `vals` produces the exact same `Option Val` as evaluating
    the named closure body with `CapEnv` `locals.append cenv`. -/
theorem lowerToFlat_eval_sound (fuel : Nat) (M : ModStore) (ρ cenv : CapEnv)
    (layout : SlotLayout) (vals : List Val)
    (hc : ρ.capture layout = some cenv)
    (hp : packSlots ρ layout = some vals) :
    ∀ (localNames : List VarId) (locals : CapEnv) (e : Expr) (fe : FlatExpr),
      (∀ x, x ∈ localNames ↔ (locals.lookup x).isSome = true) →
      lowerToFlat localNames layout e = some fe →
      evalFlat fuel M vals locals fe = eval fuel M (locals.append cenv) e := by
  induction fuel with
  | zero => intro _ _ _ _ _ _; rfl
  | succ k ih =>
      intro localNames locals e fe hDom hlow
      cases e with
      | const c =>
          simp [lowerToFlat] at hlow; subst hlow; rfl
      | var x =>
          simp only [lowerToFlat] at hlow
          cases hloc : localNames.contains x with
          | true =>
              simp only [hloc, ↓reduceIte] at hlow
              injection hlow with hfe; subst hfe
              have hmem : x ∈ localNames := List.contains_iff_mem.mp hloc
              have hisSome : (locals.lookup x).isSome = true := (hDom x).mp hmem
              simp only [evalFlat, eval]
              rw [CapEnv.lookup_append locals cenv x]
              cases hlu : locals.lookup x with
              | none => simp [hlu] at hisSome
              | some v => rfl
          | false =>
              have hnotmem : x ∉ localNames := by
                intro hm; exact Bool.false_ne_true (hloc ▸ List.contains_iff_mem.mpr hm)
              have hlocNone : locals.lookup x = none := by
                cases hlu : locals.lookup x with
                | none => rfl
                | some v =>
                    have hm : x ∈ localNames := (hDom x).mpr (by simp [hlu])
                    exact absurd hm hnotmem
              simp only [hloc, Bool.false_eq_true, ↓reduceIte] at hlow
              cases hfs : findSlot layout x with
              | some i =>
                  simp [hfs] at hlow; subst hlow
                  simp only [evalFlat, eval]
                  rw [CapEnv.lookup_append locals cenv x, hlocNone]
                  rw [CapEnv.capture_lookup_eq hc x]
                  have hmem : x ∈ layout := List.mem_of_getElem? (findSlot_getElem? hfs)
                  simp only [hmem, ↓reduceIte]
                  exact findSlot_packSlots_exact hp hfs
              | none =>
                  simp [hfs] at hlow; subst hlow
                  simp only [evalFlat, eval]
                  rw [CapEnv.lookup_append locals cenv x, hlocNone]
                  rw [CapEnv.capture_lookup_eq hc x]
                  have hnotlay : x ∉ layout := not_mem_of_findSlot_none hfs
                  simp [hnotlay]
      | modLoad m =>
          simp [lowerToFlat] at hlow; subst hlow; rfl
      | unOp op e1 =>
          simp only [lowerToFlat] at hlow
          cases hl1 : lowerToFlat localNames layout e1 with
          | none => simp [hl1] at hlow
          | some f1 =>
              simp [hl1] at hlow; subst hlow
              simp only [evalFlat, eval]
              rw [ih localNames locals e1 f1 hDom hl1]
      | binOp op e1 e2 =>
          simp only [lowerToFlat] at hlow
          cases hl1 : lowerToFlat localNames layout e1 with
          | none => simp [hl1] at hlow
          | some f1 =>
              cases hl2 : lowerToFlat localNames layout e2 with
              | none => simp [hl1, hl2] at hlow
              | some f2 =>
                  simp [hl1, hl2] at hlow; subst hlow
                  simp only [evalFlat, eval]
                  rw [ih localNames locals e1 f1 hDom hl1,
                      ih localNames locals e2 f2 hDom hl2]
      | ite c t fl =>
          simp only [lowerToFlat] at hlow
          cases hlc : lowerToFlat localNames layout c with
          | none => simp [hlc] at hlow
          | some fc =>
              cases hlt : lowerToFlat localNames layout t with
              | none => simp [hlc, hlt] at hlow
              | some ft =>
                  cases hlf : lowerToFlat localNames layout fl with
                  | none => simp [hlc, hlt, hlf] at hlow
                  | some ff =>
                      simp [hlc, hlt, hlf] at hlow; subst hlow
                      simp only [evalFlat, eval]
                      rw [ih localNames locals c fc hDom hlc]
                      cases eval k M (locals.append cenv) c with
                      | none => rfl
                      | some vc =>
                          cases vc with
                          | bool b =>
                              cases b
                              · exact ih localNames locals fl ff hDom hlf
                              · exact ih localNames locals t ft hDom hlt
                          | _ => rfl
      | letBind y rhs body =>
          simp only [lowerToFlat] at hlow
          cases hlr : lowerToFlat localNames layout rhs with
          | none => simp [hlr] at hlow
          | some fr =>
              cases hlb : lowerToFlat (y :: localNames) layout body with
              | none => simp [hlr, hlb] at hlow
              | some fb =>
                  simp [hlr, hlb] at hlow; subst hlow
                  simp only [evalFlat, eval]
                  rw [ih localNames locals rhs fr hDom hlr]
                  cases eval k M (locals.append cenv) rhs with
                  | none => rfl
                  | some v =>
                      have hDom' : ∀ z, z ∈ (y :: localNames) ↔
                          ((CapEnv.cons y v locals).lookup z).isSome = true := by
                        intro z
                        by_cases hzy : z = y
                        · subst hzy; simp [CapEnv.lookup]
                        · simp [List.mem_cons, hzy, CapEnv.lookup, beq_iff_eq, hDom z]
                      exact ih (y :: localNames) (.cons y v locals) body fb hDom' hlb
      | lam _ _ _ => simp [lowerToFlat] at hlow
      | callDirect fid arg =>
          simp only [lowerToFlat] at hlow
          cases hla : lowerToFlat localNames layout arg with
          | none => simp [hla] at hlow
          | some fa =>
              simp [hla] at hlow; subst hlow
              simp only [evalFlat, eval]
              rw [ih localNames locals arg fa hDom hla]
      | callClosure _ _ => simp [lowerToFlat] at hlow

/-- **Flat Slot Compaction & Remapping Soundness**:
    Filtering `oldLayout` by `keep` to produce `newLayout = oldLayout.filter keep`,
    packing `newVals` from `ρ`, and remapping all `capSlot` indices in `fe` via
    `remapFlatExpr oldLayout newLayout` preserves `evalFlat` identically while
    never increasing flat environment slot count (`newVals.length ≤ oldVals.length`). -/
theorem compactFlatClosure_sound (fuel : Nat) (M : ModStore) (ρ : CapEnv)
    (oldLayout : SlotLayout) (keep : VarId → Bool)
    (oldVals : List Val) (hpOld : packSlots ρ oldLayout = some oldVals) :
    ∃ newVals,
      packSlots ρ (oldLayout.filter keep) = some newVals ∧
      newVals.length ≤ oldVals.length ∧
      ∀ (locals : CapEnv) (fe : FlatExpr),
        flatSlotsKept oldLayout keep fe = true →
        ∃ fe',
          remapFlatExpr oldLayout (oldLayout.filter keep) fe = some fe' ∧
          evalFlat fuel M oldVals locals fe = evalFlat fuel M newVals locals fe' := by
  have hbOld : CapsBound ρ oldLayout := bound_of_packSlots_some hpOld
  have hbNew : CapsBound ρ (oldLayout.filter keep) :=
    fun x hx => hbOld x (List.mem_filter.mp hx).1
  obtain ⟨newVals, hpNew⟩ := packSlots_isSome_of_bound hbNew
  refine ⟨newVals, hpNew, ?_, ?_⟩
  · rw [packSlots_length hpOld, packSlots_length hpNew]
    exact List.length_filter_le keep oldLayout
  · induction fuel with
    | zero =>
        intro locals fe hkept
        have hEx : ∀ e : FlatExpr, flatSlotsKept oldLayout keep e = true →
            ∃ e', remapFlatExpr oldLayout (oldLayout.filter keep) e = some e' := by
          intro e
          induction e with
          | const c => intro _; exact ⟨.const c, rfl⟩
          | var x => intro _; exact ⟨.var x, rfl⟩
          | capSlot i =>
              intro hk
              simp only [flatSlotsKept] at hk
              cases hget : oldLayout[i]? with
              | none => simp [hget] at hk
              | some x =>
                  simp [hget] at hk
                  have hmem : x ∈ oldLayout.filter keep :=
                    List.mem_filter.mpr ⟨List.mem_of_getElem? hget, hk⟩
                  obtain ⟨j, hj⟩ := findSlot_isSome_of_mem hmem
                  exact ⟨.capSlot j, by simp [remapFlatExpr, remapSlot, hget, hj]⟩
          | modLoad m => intro _; exact ⟨.modLoad m, rfl⟩
          | unOp op e1 ih1 =>
              intro hk
              obtain ⟨f1, hf1⟩ := ih1 hk
              exact ⟨.unOp op f1, by simp [remapFlatExpr, hf1]⟩
          | binOp op e1 e2 ih1 ih2 =>
              intro hk
              simp only [flatSlotsKept, Bool.and_eq_true] at hk
              obtain ⟨f1, hf1⟩ := ih1 hk.1
              obtain ⟨f2, hf2⟩ := ih2 hk.2
              exact ⟨.binOp op f1 f2, by simp [remapFlatExpr, hf1, hf2]⟩
          | ite c t f ihc iht ihf =>
              intro hk
              simp only [flatSlotsKept, Bool.and_eq_true] at hk
              obtain ⟨fc, hfc⟩ := ihc hk.1.1
              obtain ⟨ft, hft⟩ := iht hk.1.2
              obtain ⟨ff, hff⟩ := ihf hk.2
              exact ⟨.ite fc ft ff, by simp [remapFlatExpr, hfc, hft, hff]⟩
          | letBind x r b ihr ihb =>
              intro hk
              simp only [flatSlotsKept, Bool.and_eq_true] at hk
              obtain ⟨fr, hfr⟩ := ihr hk.1
              obtain ⟨fb, hfb⟩ := ihb hk.2
              exact ⟨.letBind x fr fb, by simp [remapFlatExpr, hfr, hfb]⟩
          | callDirect fid a iha =>
              intro hk
              obtain ⟨fa, hfa⟩ := iha hk
              exact ⟨.callDirect fid fa, by simp [remapFlatExpr, hfa]⟩
        obtain ⟨fe', hfe'⟩ := hEx fe hkept
        exact ⟨fe', hfe', rfl⟩
    | succ k ih =>
        intro locals fe hkept
        cases fe with
        | const c => exact ⟨.const c, rfl, rfl⟩
        | var x => exact ⟨.var x, rfl, rfl⟩
        | capSlot i =>
            simp only [flatSlotsKept] at hkept
            cases hget : oldLayout[i]? with
            | none => simp [hget] at hkept
            | some x =>
                simp [hget] at hkept
                have hmem : x ∈ oldLayout.filter keep :=
                  List.mem_filter.mpr ⟨List.mem_of_getElem? hget, hkept⟩
                obtain ⟨j, hj⟩ := findSlot_isSome_of_mem hmem
                refine ⟨.capSlot j, by simp [remapFlatExpr, remapSlot, hget, hj], ?_⟩
                simp only [evalFlat]
                rw [packSlots_getElem?_eq hpOld i x hget, findSlot_packSlots_exact hpNew hj]
        | modLoad m => exact ⟨.modLoad m, rfl, rfl⟩
        | unOp op e1 =>
            obtain ⟨f1, hf1, heq1⟩ := ih locals e1 hkept
            refine ⟨.unOp op f1, by simp [remapFlatExpr, hf1], ?_⟩
            simp only [evalFlat, heq1]
        | binOp op e1 e2 =>
            simp only [flatSlotsKept, Bool.and_eq_true] at hkept
            obtain ⟨f1, hf1, heq1⟩ := ih locals e1 hkept.1
            obtain ⟨f2, hf2, heq2⟩ := ih locals e2 hkept.2
            refine ⟨.binOp op f1 f2, by simp [remapFlatExpr, hf1, hf2], ?_⟩
            simp only [evalFlat, heq1, heq2]
        | ite c t f =>
            simp only [flatSlotsKept, Bool.and_eq_true] at hkept
            obtain ⟨fc, hfc, heqc⟩ := ih locals c hkept.1.1
            obtain ⟨ft, hft, heqt⟩ := ih locals t hkept.1.2
            obtain ⟨ff, hff, heqf⟩ := ih locals f hkept.2
            refine ⟨.ite fc ft ff, by simp [remapFlatExpr, hfc, hft, hff], ?_⟩
            simp only [evalFlat, heqc]
            cases evalFlat k M newVals locals fc with
            | none => rfl
            | some vc =>
                cases vc with
                | bool b => cases b <;> simp [heqt, heqf]
                | _ => rfl
        | letBind x r b =>
            simp only [flatSlotsKept, Bool.and_eq_true] at hkept
            obtain ⟨fr, hfr, heqr⟩ := ih locals r hkept.1
            obtain ⟨fb, hfb, _⟩ := ih (.cons x .unit locals) b hkept.2
            refine ⟨.letBind x fr fb, by simp [remapFlatExpr, hfr, hfb], ?_⟩
            simp only [evalFlat, heqr]
            cases evalFlat k M newVals locals fr with
            | none => rfl
            | some v =>
                obtain ⟨fb2, hfb2, heqb⟩ := ih (.cons x v locals) b hkept.2
                rw [hfb] at hfb2
                injection hfb2 with hEq
                subst hEq
                exact heqb
        | callDirect fid arg =>
            obtain ⟨fa, hfa, heqa⟩ := ih locals arg hkept
            refine ⟨.callDirect fid fa, by simp [remapFlatExpr, hfa], ?_⟩
            simp only [evalFlat, heqa]

/-! ### Zero-Capture Static Function Promotion -/

/-- Predicate: a closure has zero runtime captures and can be promoted to a
    static top-level function reference (`Val.fnRef fid`) with zero heap allocation. -/
def isZeroCapture (caps : List VarId) : Bool :=
  caps.isEmpty

/-- **Zero-Capture Static Promotion Soundness (Direct Application)**:
    When a closure has an empty capture list (`caps = []`) and its code is registered
    at `M.fns fid = some (param, body)`, invoking the closure is identically equal
    to invoking the static function reference `Val.fnRef fid`. -/
theorem zeroCapture_promote_apply_exact (fuel : Nat) (M : ModStore)
    (fid : FnId) (param : VarId) (body : Expr) (arg : Val)
    (hfn : M.fns fid = some (param, body)) :
    applyClosure fuel M (.clos param .nil body) arg =
      applyClosure fuel M (.fnRef fid) arg := by
  simp [applyClosure, hfn]

/-- **Zero-Capture Static Promotion Soundness (`callClosure`)**:
    Replacing `.lam param [] body` with `.const (.fnRef fid)` at any call site
    preserves `eval` identically for every environment `ρ`, argument `argExpr`,
    and fuel budget `fuel + 2`. -/
theorem zeroCapture_promote_callClosure_exact (fuel : Nat) (M : ModStore) (ρ : CapEnv)
    (fid : FnId) (param : VarId) (body argExpr : Expr)
    (hfn : M.fns fid = some (param, body)) :
    eval (fuel + 2) M ρ (.callClosure (.lam param [] body) argExpr) =
      eval (fuel + 2) M ρ (.callClosure (.const (.fnRef fid)) argExpr) := by
  have h1 : eval (fuel + 1) M ρ (.lam param [] body) = some (.clos param .nil body) := rfl
  have h2 : eval (fuel + 1) M ρ (.const (.fnRef fid)) = some (.fnRef fid) := rfl
  change (match eval (fuel + 1) M ρ (.lam param [] body), eval (fuel + 1) M ρ argExpr with
    | some (.clos p cenv b), some av => eval (fuel + 1) M (.cons p av cenv) b
    | some (.fnRef f), some av =>
        match M.fns f with
        | some (p, b) => eval (fuel + 1) M (.cons p av .nil) b
        | none => none
    | _, _ => none) =
    (match eval (fuel + 1) M ρ (.const (.fnRef fid)), eval (fuel + 1) M ρ argExpr with
    | some (.clos p cenv b), some av => eval (fuel + 1) M (.cons p av cenv) b
    | some (.fnRef f), some av =>
        match M.fns f with
        | some (p, b) => eval (fuel + 1) M (.cons p av .nil) b
        | none => none
    | _, _ => none)
  rw [h1, h2]
  cases eval (fuel + 1) M ρ argExpr with
  | none => rfl
  | some av => simp [hfn]

/-! ============================================================================
    Part 6: Combined 3-Way Closure Capture Minimization Pipeline, Structural
            Value Simulation (`ValSim`), Nested-Closure Cascading Minimization,
            Perceus RC & Allocation Footprint Monotonicity, and End-to-End Soundness
    ============================================================================ -/

/-- Well-scopedness predicate: every variable reference and every lambda capture
    list (at arbitrary nesting depth) is in scope under `bound`. -/
def WellScoped (bound : List VarId) : Expr → Prop
  | .const _            => True
  | .var x              => x ∈ bound
  | .modLoad _          => True
  | .unOp _ e1          => WellScoped bound e1
  | .binOp _ e1 e2      => WellScoped bound e1 ∧ WellScoped bound e2
  | .ite c t f          => WellScoped bound c ∧ WellScoped bound t ∧ WellScoped bound f
  | .letBind y rhs body => WellScoped bound rhs ∧ WellScoped (y :: bound) body
  | .lam param caps b   => (∀ x, x ∈ caps → x ∈ bound) ∧ WellScoped (param :: caps) b
  | .callDirect _ arg   => WellScoped bound arg
  | .callClosure f arg  => WellScoped bound f ∧ WellScoped bound arg

/-- Environment `ρ` binds every variable in scope list `bound`. -/
def EnvCovers (ρ : CapEnv) (bound : List VarId) : Prop :=
  ∀ x, x ∈ bound → (ρ.lookup x).isSome = true

theorem CapEnv.covers_keys : ∀ (ρ : CapEnv), EnvCovers ρ ρ.keys
  | .nil => fun _ hx => by cases hx
  | .cons y v r => fun x hx => by
      by_cases hxy : x = y
      · subst hxy; simp [CapEnv.lookup]
      · simp only [CapEnv.keys, List.mem_cons] at hx
        rcases hx with rfl | hm
        · exact absurd rfl hxy
        · simp [CapEnv.lookup, beq_iff_eq, hxy, CapEnv.covers_keys r x hm]

theorem EnvCovers.cons {ρ : CapEnv} {bound : List VarId} (h : EnvCovers ρ bound)
    (y : VarId) (v : Val) : EnvCovers (.cons y v ρ) (y :: bound) := by
  intro x hx
  by_cases hxy : x = y
  · subst hxy; simp [CapEnv.lookup]
  · rcases List.mem_cons.mp hx with rfl | hm
    · exact absurd rfl hxy
    · simp [CapEnv.lookup, beq_iff_eq, hxy, h x hm]

theorem WellScoped.mono {b1 b2 : List VarId} (hsub : ∀ x, x ∈ b1 → x ∈ b2) :
    ∀ {e : Expr}, WellScoped b1 e → WellScoped b2 e := by
  intro e
  induction e generalizing b1 b2 with
  | const _ => intro _; trivial
  | var x => intro hx; exact hsub x hx
  | modLoad _ => intro _; trivial
  | unOp _ e1 ih => intro h; exact ih hsub h
  | binOp _ e1 e2 ih1 ih2 => intro h; exact ⟨ih1 hsub h.1, ih2 hsub h.2⟩
  | ite c t f ihc iht ihf => intro h; exact ⟨ihc hsub h.1, iht hsub h.2.1, ihf hsub h.2.2⟩
  | letBind y rhs body ihr ihb =>
      intro h
      refine ⟨ihr hsub h.1, ihb (fun z hz => ?_) h.2⟩
      rcases List.mem_cons.mp hz with rfl | hm
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem y (hsub z hm)
  | lam param caps b =>
      intro h
      exact ⟨fun x hx => hsub x (h.1 x hx), h.2⟩
  | callDirect _ arg iha => intro h; exact iha hsub h
  | callClosure f arg ihf iha => intro h; exact ⟨ihf hsub h.1, iha hsub h.2⟩

/-- Combined recursive 3-way closure capture minimization pass:
    1. Folds compile-time constant variables (`C`) to `.const c`.
    2. Lifts immutable module-level variables (`G`) to `.modLoad m`.
    3. Recurses into nested `lam param caps body` (filtering `C` and `G` to `caps`
       and removing `param`), then prunes all unused, constant, and module-level
       captures via `dropUnusedCaps` — achieving **cascading** capture elimination
       across arbitrary closure nesting depths. -/
def minimizeExpr (C : ConstEnv) (G : ModMap) : Expr → Expr
  | .const k            => .const k
  | .var y              =>
      match ConstEnv.lookup C y with
      | some c => .const c
      | none   =>
          match ModMap.lookup G y with
          | some m => .modLoad m
          | none   => .var y
  | .modLoad m          => .modLoad m
  | .unOp op e1         => .unOp op (minimizeExpr C G e1)
  | .binOp op e1 e2     => .binOp op (minimizeExpr C G e1) (minimizeExpr C G e2)
  | .ite cond t f       =>
      .ite (minimizeExpr C G cond) (minimizeExpr C G t) (minimizeExpr C G f)
  | .letBind y rhs body =>
      .letBind y (minimizeExpr C G rhs)
        (minimizeExpr (ConstEnv.remove C y) (ModMap.remove G y) body)
  | .lam param caps body =>
      let C'    := ConstEnv.remove (C.filter (fun p => caps.contains p.1)) param
      let G'    := ModMap.remove (G.filter (fun p => caps.contains p.1)) param
      let body' := minimizeExpr C' G' body
      let caps' := dropUnusedCaps param caps body'
      .lam param caps' body'
  | .callDirect fid arg => .callDirect fid (minimizeExpr C G arg)
  | .callClosure f arg  => .callClosure (minimizeExpr C G f) (minimizeExpr C G arg)

/-- Convenience wrapper returning `(caps', body')` for minimizing a single closure. -/
def minimizeClosure (C : ConstEnv) (G : ModMap) (param : VarId) (caps : List VarId) (body : Expr) :
    List VarId × Expr :=
  let C'    := ConstEnv.remove (C.filter (fun p => caps.contains p.1)) param
  let G'    := ModMap.remove (G.filter (fun p => caps.contains p.1)) param
  let body' := minimizeExpr C' G' body
  let caps' := dropUnusedCaps param caps body'
  (caps', body')

/-- Recursive `minimizeExpr` eliminates `x` from `usesVar` even across arbitrarily
    deeply nested lambdas whenever `x` is bound as a constant in `C`! -/
theorem minimizeExpr_not_usesVar_const (x : VarId) (e : Expr) :
    ∀ (C : ConstEnv) (G : ModMap) (c : ConstVal),
      ConstEnv.lookup C x = some c →
      usesVar x (minimizeExpr C G e) = false := by
  induction e with
  | const _ => intro _ _ _ _; rfl
  | var y =>
      intro C G c hlook
      by_cases hyx : y = x
      · subst hyx
        simp [minimizeExpr, hlook, usesVar]
      · have hxy : x ≠ y := Ne.symm hyx
        simp only [minimizeExpr]
        cases ConstEnv.lookup C y with
        | some _ => rfl
        | none =>
            cases ModMap.lookup G y with
            | some _ => rfl
            | none => simp [usesVar, hxy]
  | modLoad _ => intro _ _ _ _; rfl
  | unOp _ e1 ih =>
      intro C G c hlook
      simpa [minimizeExpr, usesVar] using ih C G c hlook
  | binOp _ e1 e2 ih1 ih2 =>
      intro C G c hlook
      simp [minimizeExpr, usesVar, ih1 C G c hlook, ih2 C G c hlook]
  | ite cond t f ihc iht ihf =>
      intro C G c hlook
      simp [minimizeExpr, usesVar, ihc C G c hlook, iht C G c hlook, ihf C G c hlook]
  | letBind y rhs body ihr ihb =>
      intro C G c hlook
      simp only [minimizeExpr, usesVar, ihr C G c hlook, Bool.false_or]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp only [beq_iff_eq, hxy, ↓reduceIte]
        have hlook' : ConstEnv.lookup (ConstEnv.remove C y) x = some c := by
          rw [ConstEnv.lookup_remove_ne C hxy]; exact hlook
        exact ihb (ConstEnv.remove C y) (ModMap.remove G y) c hlook'
  | lam param caps body ihb =>
      intro C G c hlook
      simp only [minimizeExpr, usesVar]
      cases hmem : caps.contains x with
      | false =>
          have hnot : x ∉ caps := fun hm => Bool.false_ne_true (hmem ▸ List.contains_iff_mem.mpr hm)
          have hnot2 : x ∉ dropUnusedCaps param caps
              (minimizeExpr (ConstEnv.remove (C.filter (fun p => caps.contains p.1)) param)
                            (ModMap.remove (G.filter (fun p => caps.contains p.1)) param) body) :=
            fun hm => hnot (dropUnusedCaps_subset _ _ _ _ hm)
          cases hc2 : (dropUnusedCaps param caps _).contains x with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp hc2) hnot2
      | true =>
          have hxmem : x ∈ caps := List.contains_iff_mem.mp hmem
          by_cases hxp : x = param
          · subst hxp
            have hnot2 := dropUnusedCaps_no_param x caps
              (minimizeExpr (ConstEnv.remove (C.filter (fun p => caps.contains p.1)) x)
                            (ModMap.remove (G.filter (fun p => caps.contains p.1)) x) body)
            cases hc2 : (dropUnusedCaps x caps _).contains x with
            | false => rfl
            | true => exact absurd (List.contains_iff_mem.mp hc2) hnot2
          · have hlook' : ConstEnv.lookup
                (ConstEnv.remove (C.filter (fun p => caps.contains p.1)) param) x = some c := by
              rw [ConstEnv.lookup_remove_ne _ hxp]
              exact ConstEnv.lookup_filter_contains hxmem hlook
            have hbody0 := ihb _ (ModMap.remove (G.filter (fun p => caps.contains p.1)) param) c hlook'
            have hnot2 : x ∉ dropUnusedCaps param caps
                (minimizeExpr (ConstEnv.remove (C.filter (fun p => caps.contains p.1)) param)
                              (ModMap.remove (G.filter (fun p => caps.contains p.1)) param) body) := by
              intro hm
              simp only [dropUnusedCaps, List.mem_filter, isCapUsed, Bool.and_eq_true] at hm
              rw [hbody0] at hm
              exact Bool.false_ne_true hm.2.2
            cases hc2 : (dropUnusedCaps param caps _).contains x with
            | false => rfl
            | true => exact absurd (List.contains_iff_mem.mp hc2) hnot2
  | callDirect _ arg iha =>
      intro C G c hlook
      simpa [minimizeExpr, usesVar] using iha C G c hlook
  | callClosure f arg ihf iha =>
      intro C G c hlook
      simp [minimizeExpr, usesVar, ihf C G c hlook, iha C G c hlook]

/-- Recursive `minimizeExpr` eliminates `x` from `usesVar` even across arbitrarily
    deeply nested lambdas whenever `x` is bound as an immutable module symbol in `G`! -/
theorem minimizeExpr_not_usesVar_mod (x : VarId) (e : Expr) :
    ∀ (C : ConstEnv) (G : ModMap) (m : ModSym),
      ModMap.lookup G x = some m →
      usesVar x (minimizeExpr C G e) = false := by
  induction e with
  | const _ => intro _ _ _ _; rfl
  | var y =>
      intro C G m hlook
      by_cases hyx : y = x
      · subst hyx
        simp only [minimizeExpr]
        cases ConstEnv.lookup C y with
        | some _ => rfl
        | none => simp [hlook, usesVar]
      · have hxy : x ≠ y := Ne.symm hyx
        simp only [minimizeExpr]
        cases ConstEnv.lookup C y with
        | some _ => rfl
        | none =>
            cases ModMap.lookup G y with
            | some _ => rfl
            | none => simp [usesVar, hxy]
  | modLoad _ => intro _ _ _ _; rfl
  | unOp _ e1 ih =>
      intro C G m hlook
      simpa [minimizeExpr, usesVar] using ih C G m hlook
  | binOp _ e1 e2 ih1 ih2 =>
      intro C G m hlook
      simp [minimizeExpr, usesVar, ih1 C G m hlook, ih2 C G m hlook]
  | ite cond t f ihc iht ihf =>
      intro C G m hlook
      simp [minimizeExpr, usesVar, ihc C G m hlook, iht C G m hlook, ihf C G m hlook]
  | letBind y rhs body ihr ihb =>
      intro C G m hlook
      simp only [minimizeExpr, usesVar, ihr C G m hlook, Bool.false_or]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp only [beq_iff_eq, hxy, ↓reduceIte]
        have hlook' : ModMap.lookup (ModMap.remove G y) x = some m := by
          rw [ModMap.lookup_remove_ne G hxy]; exact hlook
        exact ihb (ConstEnv.remove C y) (ModMap.remove G y) m hlook'
  | lam param caps body ihb =>
      intro C G m hlook
      simp only [minimizeExpr, usesVar]
      cases hmem : caps.contains x with
      | false =>
          have hnot : x ∉ caps := fun hm => Bool.false_ne_true (hmem ▸ List.contains_iff_mem.mpr hm)
          have hnot2 : x ∉ dropUnusedCaps param caps
              (minimizeExpr (ConstEnv.remove (C.filter (fun p => caps.contains p.1)) param)
                            (ModMap.remove (G.filter (fun p => caps.contains p.1)) param) body) :=
            fun hm => hnot (dropUnusedCaps_subset _ _ _ _ hm)
          cases hc2 : (dropUnusedCaps param caps _).contains x with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp hc2) hnot2
      | true =>
          have hxmem : x ∈ caps := List.contains_iff_mem.mp hmem
          by_cases hxp : x = param
          · subst hxp
            have hnot2 := dropUnusedCaps_no_param x caps
              (minimizeExpr (ConstEnv.remove (C.filter (fun p => caps.contains p.1)) x)
                            (ModMap.remove (G.filter (fun p => caps.contains p.1)) x) body)
            cases hc2 : (dropUnusedCaps x caps _).contains x with
            | false => rfl
            | true => exact absurd (List.contains_iff_mem.mp hc2) hnot2
          · have hlook' : ModMap.lookup
                (ModMap.remove (G.filter (fun p => caps.contains p.1)) param) x = some m := by
              rw [ModMap.lookup_remove_ne _ hxp]
              exact ModMap.lookup_filter_contains hxmem hlook
            have hbody0 := ihb (ConstEnv.remove (C.filter (fun p => caps.contains p.1)) param) _ m hlook'
            have hnot2 : x ∉ dropUnusedCaps param caps
                (minimizeExpr (ConstEnv.remove (C.filter (fun p => caps.contains p.1)) param)
                              (ModMap.remove (G.filter (fun p => caps.contains p.1)) param) body) := by
              intro hm
              simp only [dropUnusedCaps, List.mem_filter, isCapUsed, Bool.and_eq_true] at hm
              rw [hbody0] at hm
              exact Bool.false_ne_true hm.2.2
            cases hc2 : (dropUnusedCaps param caps _).contains x with
            | false => rfl
            | true => exact absurd (List.contains_iff_mem.mp hc2) hnot2
  | callDirect _ arg iha =>
      intro C G m hlook
      simpa [minimizeExpr, usesVar] using iha C G m hlook
  | callClosure f arg ihf iha =>
      intro C G m hlook
      simp [minimizeExpr, usesVar, ihf C G m hlook, iha C G m hlook]

/-- **Cascading Nested-Closure Capture Elimination Theorem**:
    If `x` is a compile-time constant or immutable module binding, `minimizeClosure`
    drops `x` from BOTH the outer closure AND every nested inner closure! -/
theorem nested_closure_cascade_drops_const {C : ConstEnv} {G : ModMap}
    {param x : VarId} {c : ConstVal} {caps : List VarId} {body : Expr}
    (hmem : x ∈ caps) (hne : x ≠ param) (hlook : ConstEnv.lookup C x = some c) :
    x ∉ (minimizeClosure C G param caps body).1 := by
  intro hx
  simp only [minimizeClosure, dropUnusedCaps, List.mem_filter, isCapUsed, Bool.and_eq_true] at hx
  have hlook' : ConstEnv.lookup
      (ConstEnv.remove (C.filter (fun p => caps.contains p.1)) param) x = some c := by
    rw [ConstEnv.lookup_remove_ne _ hne]
    exact ConstEnv.lookup_filter_contains hmem hlook
  have h0 := minimizeExpr_not_usesVar_const x body _ (ModMap.remove (G.filter (fun p => caps.contains p.1)) param) c hlook'
  rw [h0] at hx
  exact Bool.false_ne_true hx.2.2

theorem nested_closure_cascade_drops_mod {C : ConstEnv} {G : ModMap}
    {param x : VarId} {m : ModSym} {caps : List VarId} {body : Expr}
    (hmem : x ∈ caps) (hne : x ≠ param) (hlook : ModMap.lookup G x = some m) :
    x ∉ (minimizeClosure C G param caps body).1 := by
  intro hx
  simp only [minimizeClosure, dropUnusedCaps, List.mem_filter, isCapUsed, Bool.and_eq_true] at hx
  have hlook' : ModMap.lookup
      (ModMap.remove (G.filter (fun p => caps.contains p.1)) param) x = some m := by
    rw [ModMap.lookup_remove_ne _ hne]
    exact ModMap.lookup_filter_contains hmem hlook
  have h0 := minimizeExpr_not_usesVar_mod x body (ConstEnv.remove (C.filter (fun p => caps.contains p.1)) param) _ m hlook'
  rw [h0] at hx
  exact Bool.false_ne_true hx.2.2

/-! ### Structural Value Simulation (`ValSim`) & End-to-End Soundness -/

mutual
  /-- Structural simulation between an unoptimized runtime value `v1` and a
      capture-minimized runtime value `v2` under module store `M`.
      Purely structural on `v1 : Val` and `e1 : CapEnv`. -/
  def ValSim (M : ModStore) : Val → Val → Prop
    | .int n1,        .int n2        => n1 = n2
    | .bool b1,       .bool b2       => b1 = b2
    | .unit,          .unit          => True
    | .fnRef f1,      .fnRef f2      => f1 = f2
    | .pair a1 b1,    .pair a2 b2    => ValSim M a1 a2 ∧ ValSim M b1 b2
    | .clos p1 e1 b1, .clos p2 e2 b2 =>
        p1 = p2 ∧
        ((b2 = b1 ∧ ∀ x, usesVar x b1 = true → x ≠ p1 → EnvEntrySim M e1 x (e2.lookup x)) ∨
         (WellScoped (p1 :: e1.keys) b1 ∧
          ∃ (C : ConstEnv) (G : ModMap),
            ConstEnvValid e1 C ∧
            ModMapValid M e1 G ∧
            b2 = minimizeExpr (ConstEnv.remove C p1) (ModMap.remove G p1) b1 ∧
            ∀ x, usesVar x b2 = true → x ≠ p1 → EnvEntrySim M e1 x (e2.lookup x)))
    | _,              _              => False

  /-- Lookup-level structural simulation for `CapEnv`: `e1.lookup x` is `ValSim`-related to `o2`. -/
  def EnvEntrySim (M : ModStore) : CapEnv → VarId → Option Val → Prop
    | .nil,          _, o2 => o2 = none
    | .cons y v1 r1, x, o2 =>
        if x == y then
          match o2 with
          | some v2 => ValSim M v1 v2
          | none    => False
        else
          EnvEntrySim M r1 x o2
end

/-- Lifting `ValSim` to `Option Val`. -/
def OptValSim (M : ModStore) : Option Val → Option Val → Prop
  | some v1, some v2 => ValSim M v1 v2
  | none,    none    => True
  | _,       _       => False

/-- Equivalence between structural `EnvEntrySim` and `OptValSim` on `lookup`. -/
theorem envEntrySim_iff_optValSim (M : ModStore) :
    ∀ (e1 : CapEnv) (x : VarId) (o2 : Option Val),
      EnvEntrySim M e1 x o2 ↔ OptValSim M (e1.lookup x) o2
  | .nil, _, o2 => by cases o2 <;> simp [EnvEntrySim, CapEnv.lookup, OptValSim]
  | .cons y v1 r1, x, o2 => by
      by_cases hxy : x = y
      · subst hxy
        cases o2 <;> simp [EnvEntrySim, CapEnv.lookup, OptValSim]
      · have hxf : (x == y) = false := beq_false_of_ne hxy
        simp [EnvEntrySim, CapEnv.lookup, hxf, envEntrySim_iff_optValSim M r1 x o2]

/-- Reflexivity of `ValSim` and `EnvEntrySim` proved mutually by structural recursion. -/
theorem valSim_refl (M : ModStore) :
    (∀ v : Val, ValSim M v v) ∧
    (∀ (e : CapEnv) (x : VarId), EnvEntrySim M e x (e.lookup x)) :=
  ⟨valSim_refl_aux M, envEntrySim_refl_aux M⟩
where
  valSim_refl_aux (M : ModStore) : (v : Val) → ValSim M v v
    | .int _    => rfl
    | .bool _   => rfl
    | .unit     => trivial
    | .fnRef _  => rfl
    | .pair a b => ⟨valSim_refl_aux M a, valSim_refl_aux M b⟩
    | .clos p e b =>
        ⟨rfl, Or.inl ⟨rfl, fun x _ _ => envEntrySim_refl_aux M e x⟩⟩
  envEntrySim_refl_aux (M : ModStore) : (e : CapEnv) → (x : VarId) → EnvEntrySim M e x (e.lookup x)
    | .nil, _ => rfl
    | .cons y v r, x => by
        by_cases hxy : x = y
        · subst hxy
          simp only [EnvEntrySim, CapEnv.lookup, beq_self_eq_true, ↓reduceIte]
          exact valSim_refl_aux M v
        · have hxf : (x == y) = false := beq_false_of_ne hxy
          simp only [EnvEntrySim, CapEnv.lookup, hxf, Bool.false_eq_true, ↓reduceIte]
          exact envEntrySim_refl_aux M r x

/-- On observable (closure-free) values, `ValSim` implies exact syntactic equality. -/
theorem ValSim.observable_eq {M : ModStore} :
    ∀ {v1 v2 : Val}, isObservable v1 = true → ValSim M v1 v2 → v1 = v2
  | .int n1, v2, _, h => by cases v2 <;> simp [ValSim] at h; exact congrArg Val.int h
  | .bool b1, v2, _, h => by cases v2 <;> simp [ValSim] at h; exact congrArg Val.bool h
  | .unit, v2, _, h => by cases v2 <;> simp [ValSim] at h; rfl
  | .fnRef f1, v2, _, h => by cases v2 <;> simp [ValSim] at h; exact congrArg Val.fnRef h
  | .pair a1 b1, v2, hobs, h => by
      simp only [isObservable, Bool.and_eq_true] at hobs
      cases v2 with
      | pair a2 b2 =>
          simp only [ValSim] at h
          rw [ValSim.observable_eq hobs.1 h.1, ValSim.observable_eq hobs.2 h.2]
      | _ => simp [ValSim] at h
  | .clos _ _ _, _, hobs, _ => by simp [isObservable] at hobs

/-- `valEqBool` is invariant under `ValSim`. -/
theorem valEqBool_valSim {M : ModStore} :
    ∀ {a1 a2 b1 b2 : Val}, ValSim M a1 a2 → ValSim M b1 b2 → valEqBool a1 b1 = valEqBool a2 b2
  | .int n1, a2, b1, b2, ha, hb => by
      cases a2 <;> simp [ValSim] at ha; subst ha
      cases b1 <;> cases b2 <;> simp [ValSim] at hb <;> simp [valEqBool, hb]
  | .bool x1, a2, b1, b2, ha, hb => by
      cases a2 <;> simp [ValSim] at ha; subst ha
      cases b1 <;> cases b2 <;> simp [ValSim] at hb <;> simp [valEqBool, hb]
  | .unit, a2, b1, b2, ha, hb => by
      cases a2 <;> simp [ValSim] at ha
      cases b1 <;> cases b2 <;> simp [ValSim] at hb <;> simp [valEqBool]
  | .fnRef f1, a2, b1, b2, ha, hb => by
      cases a2 <;> simp [ValSim] at ha; subst ha
      cases b1 <;> cases b2 <;> simp [ValSim] at hb <;> simp [valEqBool, hb]
  | .pair p1 q1, a2, b1, b2, ha, hb => by
      cases a2 with
      | pair p2 q2 =>
          simp only [ValSim] at ha
          cases b1 with
          | pair r1 s1 =>
              cases b2 with
              | pair r2 s2 =>
                  simp only [ValSim] at hb
                  simp only [valEqBool, valEqBool_valSim ha.1 hb.1, valEqBool_valSim ha.2 hb.2]
              | _ => simp [ValSim] at hb
          | _ =>
              cases b2 <;> simp [ValSim] at hb <;> simp [valEqBool]
      | _ => simp [ValSim] at ha
  | .clos _ _ _, a2, _, _, ha, _ => by
      cases a2 <;> simp [ValSim] at ha
      simp [valEqBool]

/-- `evalUnOp` preserves `ValSim`. -/
theorem evalUnOp_valSim {M : ModStore} (op : UnOp) {v1 v2 : Val}
    (hv : ValSim M v1 v2) :
    OptValSim M (evalUnOp op v1) (evalUnOp op v2) := by
  cases op <;> cases v1 <;> cases v2 <;>
    simp [ValSim, evalUnOp, OptValSim] at hv ⊢
  all_goals first | exact hv | exact hv.1 | exact hv.2 | (subst hv; rfl)

/-- `evalBinOp` preserves `ValSim`. -/
theorem evalBinOp_valSim {M : ModStore} (op : BinOp) {v1 v2 w1 w2 : Val}
    (hv : ValSim M v1 v2) (hw : ValSim M w1 w2) :
    OptValSim M (evalBinOp op v1 w1) (evalBinOp op v2 w2) := by
  cases op with
  | eq =>
      simp only [evalBinOp, valEqBool_valSim hv hw]
      cases valEqBool v2 w2 with
      | none => trivial
      | some b => rfl
  | pair => exact ⟨hv, hw⟩
  | add =>
      cases v1 <;> cases v2 <;> simp [ValSim] at hv <;>
      cases w1 <;> cases w2 <;> simp [ValSim] at hw <;>
      simp [evalBinOp, OptValSim, ValSim, hv, hw]
  | sub =>
      cases v1 <;> cases v2 <;> simp [ValSim] at hv <;>
      cases w1 <;> cases w2 <;> simp [ValSim] at hw <;>
      simp [evalBinOp, OptValSim, ValSim, hv, hw]
  | mul =>
      cases v1 <;> cases v2 <;> simp [ValSim] at hv <;>
      cases w1 <;> cases w2 <;> simp [ValSim] at hw <;>
      simp [evalBinOp, OptValSim, ValSim, hv, hw]
  | lt =>
      cases v1 <;> cases v2 <;> simp [ValSim] at hv <;>
      cases w1 <;> cases w2 <;> simp [ValSim] at hw <;>
      simp [evalBinOp, OptValSim, ValSim, hv, hw]
  | land =>
      cases v1 <;> cases v2 <;> simp [ValSim] at hv <;>
      cases w1 <;> cases w2 <;> simp [ValSim] at hw <;>
      simp [evalBinOp, OptValSim, ValSim, hv, hw]
  | lor =>
      cases v1 <;> cases v2 <;> simp [ValSim] at hv <;>
      cases w1 <;> cases w2 <;> simp [ValSim] at hw <;>
      simp [evalBinOp, OptValSim, ValSim, hv, hw]

/-- `EnvSimOn M e ρ1 ρ2` states that `ρ1` and `ρ2` are `ValSim`-related on all
    free variables used by `e`. -/
def EnvSimOn (M : ModStore) (e : Expr) (ρ1 ρ2 : CapEnv) : Prop :=
  ∀ x, usesVar x e = true → OptValSim M (ρ1.lookup x) (ρ2.lookup x)

/-- **Master Simulation Theorem for Full Recursive 3-Way Closure Capture Minimization**:
    Proved simultaneously by induction on fuel `fuel`:
    (1) `eval` respects `ValSim` on unchanged expressions, and
    (2) `minimizeExpr C G e` (dropping unused, compile-time constant, and immutable
        module-level captures at EVERY nesting depth!) simulates `e` under `ValSim`
        for every well-scoped expression `e`. -/
theorem eval_minimizeExpr_sim (fuel : Nat) (M : ModStore) :
    (∀ (ρ1 ρ2 : CapEnv) (e : Expr),
        EnvSimOn M e ρ1 ρ2 →
        OptValSim M (eval fuel M ρ1 e) (eval fuel M ρ2 e)) ∧
    (∀ (bound : List VarId) (ρ1 ρ2 : CapEnv) (C : ConstEnv) (G : ModMap) (e : Expr),
        WellScoped bound e →
        EnvCovers ρ1 bound →
        ConstEnvValid ρ1 C →
        ModMapValid M ρ1 G →
        EnvSimOn M (minimizeExpr C G e) ρ1 ρ2 →
        OptValSim M (eval fuel M ρ1 e) (eval fuel M ρ2 (minimizeExpr C G e))) := by
  induction fuel with
  | zero =>
      exact ⟨fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ => trivial⟩
  | succ k ih =>
      have ihId  := ih.1
      have ihMin := ih.2
      have hIdSucc : ∀ (ρ1 ρ2 : CapEnv) (e : Expr),
          EnvSimOn M e ρ1 ρ2 →
          OptValSim M (eval (k + 1) M ρ1 e) (eval (k + 1) M ρ2 e) := by
        intro ρ1 ρ2 e hSim
        cases e with
        | const c =>
            simp only [eval, OptValSim]
            exact (valSim_refl M).1 (constToVal c)
        | var x =>
            simp only [eval]
            exact hSim x (by simp [usesVar])
        | modLoad m =>
            simp only [eval]
            cases M.globals m with
            | none => trivial
            | some v => exact (valSim_refl M).1 v
        | unOp op e1 =>
            simp only [eval]
            have h1 := ihId ρ1 ρ2 e1 (fun x hx => hSim x (by simpa [usesVar] using hx))
            cases he1 : eval k M ρ1 e1 <;> cases he2 : eval k M ρ2 e1 <;>
              simp [he1, he2, OptValSim] at h1 ⊢
            exact evalUnOp_valSim op h1
        | binOp op e1 e2 =>
            simp only [eval]
            have h1 := ihId ρ1 ρ2 e1 (fun x hx => hSim x (by simp [usesVar, hx]))
            have h2 := ihId ρ1 ρ2 e2 (fun x hx => hSim x (by simp [usesVar, hx]))
            cases he1 : eval k M ρ1 e1 <;> cases he2 : eval k M ρ2 e1 <;>
              simp [he1, he2, OptValSim] at h1 ⊢
            cases hf1 : eval k M ρ1 e2 <;> cases hf2 : eval k M ρ2 e2 <;>
              simp [hf1, hf2, OptValSim] at h2 ⊢
            exact evalBinOp_valSim op h1 h2
        | ite c t f =>
            simp only [eval]
            have hc := ihId ρ1 ρ2 c (fun x hx => hSim x (by simp [usesVar, hx]))
            cases hec1 : eval k M ρ1 c <;> cases hec2 : eval k M ρ2 c <;>
              simp [hec1, hec2, OptValSim] at hc ⊢
            rename_i vc1 vc2
            cases vc1 <;> cases vc2 <;> simp [ValSim] at hc ⊢
            rename_i b1 b2
            subst hc
            cases b1 with
            | true  => exact ihId ρ1 ρ2 t (fun x hx => hSim x (by simp [usesVar, hx]))
            | false => exact ihId ρ1 ρ2 f (fun x hx => hSim x (by simp [usesVar, hx]))
        | letBind y rhs body =>
            simp only [eval]
            have hr := ihId ρ1 ρ2 rhs (fun x hx => hSim x (by simp [usesVar, hx]))
            cases h1 : eval k M ρ1 rhs <;> cases h2 : eval k M ρ2 rhs <;>
              simp [h1, h2, OptValSim] at hr ⊢
            apply ihId _ _ body
            intro x hx
            by_cases hxy : x = y
            · subst hxy; simp [CapEnv.lookup, OptValSim, hr]
            · simp only [CapEnv.lookup, beq_iff_eq, hxy, ↓reduceIte]
              exact hSim x (by simp [usesVar, beq_iff_eq, hxy, hx])
        | lam param caps body =>
            simp only [eval]
            have hCapSim : ∀ x, x ∈ caps → OptValSim M (ρ1.lookup x) (ρ2.lookup x) :=
              fun x hx => hSim x (by simp [usesVar, hx])
            have hCap : match ρ1.capture caps, ρ2.capture caps with
              | some _, some _ => True
              | none, none => True
              | _, _ => False := by
              clear hSim
              induction caps with
              | nil => trivial
              | cons y ys ihy =>
                  simp only [CapEnv.capture]
                  have hy := hCapSim y (List.mem_cons_self ..)
                  have hys := ihy (fun z hz => hCapSim z (List.mem_cons_of_mem y hz))
                  cases hl1 : ρ1.lookup y <;> cases hl2 : ρ2.lookup y <;>
                    simp [hl1, hl2, OptValSim] at hy ⊢
                  cases hc1 : ρ1.capture ys <;> cases hc2 : ρ2.capture ys <;>
                    simp [hc1, hc2] at hys ⊢
            cases hc1 : ρ1.capture caps <;> cases hc2 : ρ2.capture caps <;>
              simp [hc1, hc2, OptValSim] at hCap ⊢
            rename_i c1 c2
            refine ⟨rfl, Or.inl ⟨rfl, fun x _ _ => ?_⟩⟩
            rw [envEntrySim_iff_optValSim,
                CapEnv.capture_lookup_eq hc1 x, CapEnv.capture_lookup_eq hc2 x]
            by_cases hmem : x ∈ caps
            · simp only [hmem, ↓reduceIte]
              exact hCapSim x hmem
            · simp [hmem, OptValSim]
        | callDirect fid arg =>
            simp only [eval]
            have ha := ihId ρ1 ρ2 arg (fun x hx => hSim x (by simpa [usesVar] using hx))
            cases h1 : eval k M ρ1 arg <;> cases h2 : eval k M ρ2 arg <;>
              simp [h1, h2, OptValSim] at ha ⊢
            cases hf : M.fns fid with
            | none => trivial
            | some pb =>
                apply ihId _ _ pb.2
                intro x _
                by_cases hxp : x = pb.1
                · subst hxp; simp [CapEnv.lookup, OptValSim, ha]
                · simp [CapEnv.lookup, beq_iff_eq, hxp, OptValSim]
        | callClosure callee arg =>
            simp only [eval]
            have hf := ihId ρ1 ρ2 callee (fun x hx => hSim x (by simp [usesVar, hx]))
            have ha := ihId ρ1 ρ2 arg (fun x hx => hSim x (by simp [usesVar, hx]))
            cases hc1 : eval k M ρ1 callee <;> cases hc2 : eval k M ρ2 callee <;>
              simp [hc1, hc2, OptValSim] at hf ⊢
            cases ha1 : eval k M ρ1 arg <;> cases ha2 : eval k M ρ2 arg <;>
              simp [ha1, ha2, OptValSim] at ha ⊢
            rename_i cv1 cv2 av1 av2
            cases cv1 <;> cases cv2 <;> simp [ValSim] at hf ⊢
            · subst hf
              cases hfn : M.fns _ with
              | none => trivial
              | some pb =>
                  apply ihId _ _ pb.2
                  intro x _
                  by_cases hxp : x = pb.1
                  · subst hxp; simp [CapEnv.lookup, OptValSim, ha]
                  · simp [CapEnv.lookup, beq_iff_eq, hxp, OptValSim]
            · rename_i p1 e1 b1 p2 e2 b2
              rcases hf with ⟨rfl, hbr⟩
              rcases hbr with ⟨hbEq, hEnv⟩ | ⟨hWS, C', hCV, G', hGV, hbEq, hEnv⟩
              · rw [hbEq]
                apply ihId _ _ b1
                intro x hx
                by_cases hxp : x = p1
                · subst hxp; simp [CapEnv.lookup, OptValSim, ha]
                · simp only [CapEnv.lookup, beq_iff_eq, hxp, ↓reduceIte]
                  exact (envEntrySim_iff_optValSim M e1 x (e2.lookup x)).mp (hEnv x hx hxp)
              · subst hbEq
                apply ihMin (p1 :: e1.keys) (.cons p1 av1 e1) (.cons p1 av2 e2)
                  (ConstEnv.remove C' p1) (ModMap.remove G' p1) b1
                  hWS (EnvCovers.cons (CapEnv.covers_keys e1) p1 av1)
                  (ConstEnvValid.cons_remove hCV p1 av1)
                  (ModMapValid.cons_remove hGV p1 av1)
                intro x hx
                by_cases hxp : x = p1
                · subst hxp; simp [CapEnv.lookup, OptValSim, ha]
                · simp only [CapEnv.lookup, beq_iff_eq, hxp, ↓reduceIte]
                  exact (envEntrySim_iff_optValSim M e1 x (e2.lookup x)).mp (hEnv x hx hxp)
      refine ⟨hIdSucc, ?_⟩
      intro bound ρ1 ρ2 C G e hWS hCov hCV hGV hSim
      cases e with
      | const c =>
          simp only [minimizeExpr, eval, OptValSim]
          exact (valSim_refl M).1 (constToVal c)
      | var y =>
          simp only [minimizeExpr]
          cases hc : ConstEnv.lookup C y with
          | some c =>
              simp only [eval]
              rw [hCV y c hc]
              exact (valSim_refl M).1 (constToVal c)
          | none =>
              cases hg : ModMap.lookup G y with
              | some m =>
                  simp only [eval]
                  rw [(hGV y m hg).2]
                  cases M.globals m with
                  | none => trivial
                  | some v => exact (valSim_refl M).1 v
              | none =>
                  simp only [eval]
                  exact hSim y (by simp [minimizeExpr, hc, hg, usesVar])
      | modLoad m =>
          simp only [minimizeExpr, eval]
          cases M.globals m with
          | none => trivial
          | some v => exact (valSim_refl M).1 v
      | unOp op e1 =>
          simp only [minimizeExpr, eval]
          have h1 := ihMin bound ρ1 ρ2 C G e1 hWS hCov hCV hGV
            (fun x hx => hSim x (by simpa [minimizeExpr, usesVar] using hx))
          cases he1 : eval k M ρ1 e1 <;> cases he2 : eval k M ρ2 (minimizeExpr C G e1) <;>
            simp [he1, he2, OptValSim] at h1 ⊢
          exact evalUnOp_valSim op h1
      | binOp op e1 e2 =>
          simp only [minimizeExpr, eval]
          have h1 := ihMin bound ρ1 ρ2 C G e1 hWS.1 hCov hCV hGV
            (fun x hx => hSim x (by simp [minimizeExpr, usesVar, hx]))
          have h2 := ihMin bound ρ1 ρ2 C G e2 hWS.2 hCov hCV hGV
            (fun x hx => hSim x (by simp [minimizeExpr, usesVar, hx]))
          cases he1 : eval k M ρ1 e1 <;> cases he2 : eval k M ρ2 (minimizeExpr C G e1) <;>
            simp [he1, he2, OptValSim] at h1 ⊢
          cases hf1 : eval k M ρ1 e2 <;> cases hf2 : eval k M ρ2 (minimizeExpr C G e2) <;>
            simp [hf1, hf2, OptValSim] at h2 ⊢
          exact evalBinOp_valSim op h1 h2
      | ite c t f =>
          simp only [minimizeExpr, eval]
          have hc := ihMin bound ρ1 ρ2 C G c hWS.1 hCov hCV hGV
            (fun x hx => hSim x (by simp [minimizeExpr, usesVar, hx]))
          cases hec1 : eval k M ρ1 c <;> cases hec2 : eval k M ρ2 (minimizeExpr C G c) <;>
            simp [hec1, hec2, OptValSim] at hc ⊢
          rename_i vc1 vc2
          cases vc1 <;> cases vc2 <;> simp [ValSim] at hc ⊢
          rename_i b1 b2
          subst hc
          cases b1 with
          | true =>
              exact ihMin bound ρ1 ρ2 C G t hWS.2.1 hCov hCV hGV
                (fun x hx => hSim x (by simp [minimizeExpr, usesVar, hx]))
          | false =>
              exact ihMin bound ρ1 ρ2 C G f hWS.2.2 hCov hCV hGV
                (fun x hx => hSim x (by simp [minimizeExpr, usesVar, hx]))
      | letBind y rhs body =>
          simp only [minimizeExpr, eval]
          have hr := ihMin bound ρ1 ρ2 C G rhs hWS.1 hCov hCV hGV
            (fun x hx => hSim x (by simp [minimizeExpr, usesVar, hx]))
          cases h1 : eval k M ρ1 rhs <;> cases h2 : eval k M ρ2 (minimizeExpr C G rhs) <;>
            simp [h1, h2, OptValSim] at hr ⊢
          rename_i v1 v2
          apply ihMin (y :: bound) (.cons y v1 ρ1) (.cons y v2 ρ2)
            (ConstEnv.remove C y) (ModMap.remove G y) body
            hWS.2 (EnvCovers.cons hCov y v1)
            (ConstEnvValid.cons_remove hCV y v1)
            (ModMapValid.cons_remove hGV y v1)
          intro x hx
          by_cases hxy : x = y
          · subst hxy; simp [CapEnv.lookup, OptValSim, hr]
          · simp only [CapEnv.lookup, beq_iff_eq, hxy, ↓reduceIte]
            exact hSim x (by simp [minimizeExpr, usesVar, beq_iff_eq, hxy, hx])
      | lam param caps body =>
          simp only [minimizeExpr, eval]
          let C0    := C.filter (fun p => caps.contains p.1)
          let G0    := G.filter (fun p => caps.contains p.1)
          let body' := minimizeExpr (ConstEnv.remove C0 param) (ModMap.remove G0 param) body
          let caps' := dropUnusedCaps param caps body'
          have hBound1 : CapsBound ρ1 caps := fun x hx => hCov x (hWS.1 x hx)
          obtain ⟨c1, hc1⟩ := CapEnv.capture_isSome_of_bound hBound1
          have hSimCaps : ∀ x, x ∈ caps' → OptValSim M (ρ1.lookup x) (ρ2.lookup x) := by
            intro x hx
            apply hSim x
            change caps'.contains x = true
            exact List.contains_iff_mem.mpr hx
          have hBound2 : CapsBound ρ2 caps' := by
            intro x hx
            have h1 := hBound1 x (dropUnusedCaps_subset param caps body' x hx)
            have hs := hSimCaps x hx
            cases hl1 : ρ1.lookup x <;> cases hl2 : ρ2.lookup x <;>
              simp [hl1, hl2, OptValSim] at h1 hs ⊢
          obtain ⟨c2, hc2⟩ := CapEnv.capture_isSome_of_bound hBound2
          rw [hc1]
          change OptValSim M (some (.clos param c1 body))
            (match ρ2.capture caps' with | some cenv => some (.clos param cenv body') | none => none)
          rw [hc2]
          simp only [OptValSim, ValSim]
          refine ⟨trivial, Or.inr ?_⟩
          have hKeys : c1.keys = caps := CapEnv.capture_keys hc1
          refine ⟨by rw [hKeys]; exact hWS.2, C0, G0,
                  ConstEnvValid.capture_filter hc1 hCV,
                  ModMapValid.capture_filter hc1 hGV, rfl, ?_⟩
          intro x hxuse hxne
          rw [envEntrySim_iff_optValSim,
              CapEnv.capture_lookup_eq hc1 x, CapEnv.capture_lookup_eq hc2 x]
          by_cases hmem : x ∈ caps
          · have hmem2 : x ∈ caps' := dropUnusedCaps_preserves_used hmem hxne hxuse
            simp only [hmem, hmem2, ↓reduceIte]
            exact hSimCaps x hmem2
          · have hnot2 : x ∉ caps' := fun hm => hmem (dropUnusedCaps_subset _ _ _ _ hm)
            simp only [hmem, hnot2, ↓reduceIte]
            trivial
      | callDirect fid arg =>
          simp only [minimizeExpr, eval]
          have ha := ihMin bound ρ1 ρ2 C G arg hWS hCov hCV hGV
            (fun x hx => hSim x (by simpa [minimizeExpr, usesVar] using hx))
          cases h1 : eval k M ρ1 arg <;> cases h2 : eval k M ρ2 (minimizeExpr C G arg) <;>
            simp [h1, h2, OptValSim] at ha ⊢
          cases hf : M.fns fid with
          | none => trivial
          | some pb =>
              apply ihId _ _ pb.2
              intro x _
              by_cases hxp : x = pb.1
              · subst hxp; simp [CapEnv.lookup, OptValSim, ha]
              · simp [CapEnv.lookup, beq_iff_eq, hxp, OptValSim]
      | callClosure callee arg =>
          simp only [minimizeExpr, eval]
          have hf := ihMin bound ρ1 ρ2 C G callee hWS.1 hCov hCV hGV
            (fun x hx => hSim x (by simp [minimizeExpr, usesVar, hx]))
          have ha := ihMin bound ρ1 ρ2 C G arg hWS.2 hCov hCV hGV
            (fun x hx => hSim x (by simp [minimizeExpr, usesVar, hx]))
          cases hc1 : eval k M ρ1 callee <;>
            cases hc2 : eval k M ρ2 (minimizeExpr C G callee) <;>
            simp [hc1, hc2, OptValSim] at hf ⊢
          cases ha1 : eval k M ρ1 arg <;>
            cases ha2 : eval k M ρ2 (minimizeExpr C G arg) <;>
            simp [ha1, ha2, OptValSim] at ha ⊢
          rename_i cv1 cv2 av1 av2
          cases cv1 <;> cases cv2 <;> simp [ValSim] at hf ⊢
          · subst hf
            cases hfn : M.fns _ with
            | none => trivial
            | some pb =>
                apply ihId _ _ pb.2
                intro x _
                by_cases hxp : x = pb.1
                · subst hxp; simp [CapEnv.lookup, OptValSim, ha]
                · simp [CapEnv.lookup, beq_iff_eq, hxp, OptValSim]
          · rename_i p1 e1 b1 p2 e2 b2
            rcases hf with ⟨rfl, hbr⟩
            rcases hbr with ⟨hbEq, hEnv⟩ | ⟨hWSb, C', hCV', G', hGV', hbEq, hEnv⟩
            · rw [hbEq]
              apply ihId _ _ b1
              intro x hx
              by_cases hxp : x = p1
              · subst hxp; simp [CapEnv.lookup, OptValSim, ha]
              · simp only [CapEnv.lookup, beq_iff_eq, hxp, ↓reduceIte]
                exact (envEntrySim_iff_optValSim M e1 x (e2.lookup x)).mp (hEnv x hx hxp)
            · subst hbEq
              apply ihMin (p1 :: e1.keys) (.cons p1 av1 e1) (.cons p1 av2 e2)
                (ConstEnv.remove C' p1) (ModMap.remove G' p1) b1
                hWSb (EnvCovers.cons (CapEnv.covers_keys e1) p1 av1)
                (ConstEnvValid.cons_remove hCV' p1 av1)
                (ModMapValid.cons_remove hGV' p1 av1)
              intro x hx
              by_cases hxp : x = p1
              · subst hxp; simp [CapEnv.lookup, OptValSim, ha]
              · simp only [CapEnv.lookup, beq_iff_eq, hxp, ↓reduceIte]
                exact (envEntrySim_iff_optValSim M e1 x (e2.lookup x)).mp (hEnv x hx hxp)

/-- **End-to-End Closure Capture Minimization Soundness (Observable Exactness)**:
    For ANY well-scoped expression `e` (with arbitrary nested closures, let-bindings,
    conditionals, and closure calls), if `eval fuel M ρ e = some v` where `v` is an
    observable value (`int`, `bool`, `unit`, `fnRef`, or nested `pair` of observables),
    then `eval fuel M ρ (minimizeExpr C G e) = some v` — exact syntactic equality! -/
theorem closure_capture_minimize_pipeline_sound (fuel : Nat) (M : ModStore)
    (bound : List VarId) (ρ : CapEnv) (C : ConstEnv) (G : ModMap) (e : Expr) (v : Val)
    (hWS : WellScoped bound e)
    (hCov : EnvCovers ρ bound)
    (hCV : ConstEnvValid ρ C)
    (hGV : ModMapValid M ρ G)
    (heval : eval fuel M ρ e = some v)
    (hobs : isObservable v = true) :
    eval fuel M ρ (minimizeExpr C G e) = some v := by
  have hSimEnv : EnvSimOn M (minimizeExpr C G e) ρ ρ := by
    intro x _
    cases ρ.lookup x with
    | none => trivial
    | some vx => exact (valSim_refl M).1 vx
  have hRes := (eval_minimizeExpr_sim fuel M).2 bound ρ ρ C G e hWS hCov hCV hGV hSimEnv
  rw [heval] at hRes
  cases h2 : eval fuel M ρ (minimizeExpr C G e) with
  | none => simp [h2, OptValSim] at hRes
  | some v2 =>
      simp only [h2, OptValSim] at hRes
      have heq := ValSim.observable_eq hobs hRes
      subst heq
      rfl

/-! ### Perceus RC & Closure Heap Allocation Footprint Monotonicity -/

/-- Perceus RC cost of capturing a single runtime value (0 for unboxed scalars, 1 for heap objects). -/
def rcCostOfVal : Val → Nat
  | .int _      => 0
  | .bool _     => 0
  | .unit       => 0
  | .fnRef _    => 0
  | .pair _ _   => 1
  | .clos _ _ _ => 1

/-- Heap allocation words for a flat closure object: 0 words when promoted to
    zero-capture static function reference, otherwise 1 header/code word + `caps.length` slots. -/
def closureAllocWords (caps : List VarId) : Nat :=
  if caps.isEmpty then 0 else 1 + caps.length

/-- Total Perceus RC `dup`/`drop` traffic (in pair-units) incurred by capturing `caps` from `ρ`. -/
def closureRcTraffic (ρ : CapEnv) : List VarId → Nat
  | []      => 0
  | x :: xs =>
      let c := match ρ.lookup x with | some v => rcCostOfVal v | none => 0
      c + closureRcTraffic ρ xs

theorem closureAllocWords_mono_length {c1 c2 : List VarId} (h : c1.length ≤ c2.length) :
    closureAllocWords c1 ≤ closureAllocWords c2 := by
  unfold closureAllocWords
  cases c1 with
  | nil => simp
  | cons _ _ =>
      cases c2 with
      | nil => simp at h
      | cons _ _ => simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]; omega

theorem closureRcTraffic_filter_le (ρ : CapEnv) (p : VarId → Bool) (caps : List VarId) :
    closureRcTraffic ρ (caps.filter p) ≤ closureRcTraffic ρ caps := by
  induction caps with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      simp only [List.filter]
      cases p x with
      | false =>
          simp only [closureRcTraffic]
          omega
      | true =>
          simp only [closureRcTraffic]
          omega

/-- Minimizing a closure never increases captured slot count, heap allocation words,
    or Perceus RC `dup`/`drop` traffic. -/
theorem minimizeClosure_footprint_le (ρ : CapEnv) (C : ConstEnv) (G : ModMap)
    (param : VarId) (caps : List VarId) (body : Expr) :
    let caps' := (minimizeClosure C G param caps body).1
    caps'.length ≤ caps.length ∧
    closureAllocWords caps' ≤ closureAllocWords caps ∧
    closureRcTraffic ρ caps' ≤ closureRcTraffic ρ caps := by
  refine ⟨?_, ?_, ?_⟩
  · exact dropUnusedCaps_len_le _ _ _
  · exact closureAllocWords_mono_length (dropUnusedCaps_len_le _ _ _)
  · exact closureRcTraffic_filter_le ρ _ caps

/-- When all captures are eliminated (`caps' = []`), the closure incurs ZERO heap
    allocation words and ZERO Perceus RC traffic. -/
theorem zero_capture_zero_alloc_and_rc (ρ : CapEnv) :
    closureAllocWords [] = 0 ∧ closureRcTraffic ρ [] = 0 :=
  ⟨rfl, rfl⟩

/-! ============================================================================
    Part 7: Constructive Negative-Control Counterexamples (10 Theorems Proving
            Strict Necessity of Every Safety Guard and Precondition)
    ============================================================================ -/

/-- Helper to extract observable integer output for executable checks (`decide`). -/
def evalInt (fuel : Nat) (M : ModStore) (ρ : CapEnv) (e : Expr) : Option Int :=
  (eval fuel M ρ e).bind Val.asInt

/-- Helper to extract observable integer output from flat-slot evaluation (`decide`). -/
def evalFlatInt (fuel : Nat) (M : ModStore) (slots : List Val) (locals : CapEnv) (fe : FlatExpr) :
    Option Int :=
  (evalFlat fuel M slots locals fe).bind Val.asInt

/-- Negative Control 1: Dropping a capture that IS used in `body` breaks evaluation
    (`some 15` becomes `none`). -/
theorem neg_ctrl_1_drop_used_capture_breaks_eval :
    let ρ : CapEnv := .cons 1 (.int 10) .nil
    let body : Expr := .binOp .add (.var 0) (.var 1)
    let orig : Expr := .callClosure (.lam 0 [1] body) (.const (.int 5))
    let bad  : Expr := .callClosure (.lam 0 []  body) (.const (.int 5))
    evalInt 6 ModStore.empty ρ orig = some 15 ∧
    evalInt 6 ModStore.empty ρ bad  = none := by
  decide

/-- Negative Control 2: Dropping an UNBOUND unused capture changes closure construction
    from trapping (`none`) to succeeding (`some 5`), proving `CapsBound ρ caps` is necessary. -/
theorem neg_ctrl_2_unbound_unused_capture_changes_trap :
    let ρ : CapEnv := .nil
    let body : Expr := .var 0
    let orig : Expr := .callClosure (.lam 0 [99] body) (.const (.int 5))
    let bad  : Expr := .callClosure (.lam 0 []   body) (.const (.int 5))
    evalInt 6 ModStore.empty ρ orig = none ∧
    evalInt 6 ModStore.empty ρ bad  = some 5 := by
  decide

/-- Negative Control 3: Constant-folding with a mismatched constant value (`c ≠ ρ[x]`)
    silently corrupts the closure result (`15 ≠ 105`). -/
theorem neg_ctrl_3_const_fold_wrong_value_breaks_eval :
    let ρ : CapEnv := .cons 1 (.int 10) .nil
    let body : Expr := .binOp .add (.var 0) (.var 1)
    let orig : Expr := .callClosure (.lam 0 [1] body) (.const (.int 5))
    let bad  : Expr := .callClosure (.lam 0 [] (substConst 1 (.int 100) body)) (.const (.int 5))
    evalInt 6 ModStore.empty ρ orig = some 15 ∧
    evalInt 6 ModStore.empty ρ bad  = some 105 := by
  decide

/-- Naive (unsound) constant substitution that ignores `letBind` shadowing. -/
def naiveSubstConstNoShadow (x : VarId) (c : ConstVal) : Expr → Expr
  | .var y => if y == x then .const c else .var y
  | .letBind y rhs body =>
      .letBind y (naiveSubstConstNoShadow x c rhs) (naiveSubstConstNoShadow x c body)
  | .unOp op e1 => .unOp op (naiveSubstConstNoShadow x c e1)
  | .binOp op e1 e2 => .binOp op (naiveSubstConstNoShadow x c e1) (naiveSubstConstNoShadow x c e2)
  | e => e

/-- Negative Control 4: Constant substitution that ignores `letBind` shadowing
    corrupts `let x = 99 in x` from `some 99` to `some 10`. -/
theorem neg_ctrl_4_const_fold_ignoring_let_shadow_breaks_eval :
    let ρ : CapEnv := .cons 1 (.int 10) .nil
    let body : Expr := .letBind 1 (.const (.int 99)) (.var 1)
    let orig : Expr := .callClosure (.lam 0 [1] body) (.const (.int 0))
    let bad  : Expr := .callClosure (.lam 0 [] (naiveSubstConstNoShadow 1 (.int 10) body)) (.const (.int 0))
    evalInt 8 ModStore.empty ρ orig = some 99 ∧
    evalInt 8 ModStore.empty ρ bad  = some 10 := by
  decide

/-- Negative Control 5: Constant substitution that ignores lambda parameter shadowing
    (`param = x`) corrupts `(fun x => x) 42` from `some 42` to `some 10`. -/
theorem neg_ctrl_5_const_fold_ignoring_param_shadow_breaks_eval :
    let ρ : CapEnv := .cons 1 (.int 10) .nil
    let body : Expr := .var 1
    let orig : Expr := .callClosure (.lam 1 [1] body) (.const (.int 42))
    let bad  : Expr := .callClosure (.lam 1 [] (substConst 1 (.int 10) body)) (.const (.int 42))
    evalInt 6 ModStore.empty ρ orig = some 42 ∧
    evalInt 6 ModStore.empty ρ bad  = some 10 := by
  decide

/-- Negative Control 6: Lifting a MUTABLE module-level global (`isImmutable m = false`)
    to `modLoad m` breaks snapshot semantics when the store evolves (`M1 → M2`):
    the original closure returns `some 7`, while the lifted closure returns `some 999`. -/
theorem neg_ctrl_6_mutable_module_capture_breaks_under_evolution :
    let M1 : ModStore := {
      globals     := fun m => if m == 0 then some (.int 7) else none
      isImmutable := fun _ => false
      fns         := fun _ => none
    }
    let M2 : ModStore := {
      globals     := fun m => if m == 0 then some (.int 999) else none
      isImmutable := fun _ => false
      fns         := fun _ => none
    }
    let ρ : CapEnv := .cons 1 (.int 7) .nil
    let body : Expr := .var 1
    let origClos := eval 2 M1 ρ (.lam 0 [1] body)
    let badClos  := eval 2 M1 ρ (.lam 0 [] (.modLoad 0))
    (origClos.bind (fun c => (applyClosure 4 M2 c (.int 0)).bind Val.asInt)) = some 7 ∧
    (badClos.bind  (fun c => (applyClosure 4 M2 c (.int 0)).bind Val.asInt)) = some 999 := by
  decide

/-- Naive (unsound) module lifting that ignores `letBind` shadowing. -/
def naiveSubstModNoShadow (x : VarId) (m : ModSym) : Expr → Expr
  | .var y => if y == x then .modLoad m else .var y
  | .letBind y rhs body =>
      .letBind y (naiveSubstModNoShadow x m rhs) (naiveSubstModNoShadow x m body)
  | e => e

/-- Negative Control 7: Module-level lifting that ignores `letBind` shadowing
    reads the module global (`77`) instead of the local shadow (`5`). -/
theorem neg_ctrl_7_mod_lift_ignoring_let_shadow_breaks_eval :
    let M : ModStore := {
      globals     := fun m => if m == 0 then some (.int 77) else none
      isImmutable := fun m => m == 0
      fns         := fun _ => none
    }
    let ρ : CapEnv := .cons 1 (.int 77) .nil
    let body : Expr := .letBind 1 (.const (.int 5)) (.var 1)
    let orig : Expr := .callClosure (.lam 0 [1] body) (.const (.int 0))
    let bad  : Expr := .callClosure (.lam 0 [] (naiveSubstModNoShadow 1 0 body)) (.const (.int 0))
    evalInt 8 M ρ orig = some 5 ∧
    evalInt 8 M ρ bad  = some 77 := by
  decide

/-- Negative Control 8: Dropping a capture used ONLY inside a nested closure breaks
    evaluation when the outer closure constructs and returns the inner closure. -/
theorem neg_ctrl_8_drop_nested_closure_only_capture_breaks_eval :
    let ρ : CapEnv := .cons 2 (.int 30) .nil
    let inner : Expr := .lam 1 [2] (.binOp .add (.var 1) (.var 2))
    let orig  : Expr := .callClosure (.callClosure (.lam 0 [2] inner) (.const (.int 0))) (.const (.int 4))
    let bad   : Expr := .callClosure (.callClosure (.lam 0 []  inner) (.const (.int 0))) (.const (.int 4))
    evalInt 10 ModStore.empty ρ orig = some 34 ∧
    evalInt 10 ModStore.empty ρ bad  = none := by
  decide

/-- Negative Control 9: Compacting flat closure slots `[1, 2]` to `[2]` without
    remapping `capSlot 1` to `capSlot 0` reads out-of-bounds (`none` instead of `some 20`). -/
theorem neg_ctrl_9_flat_slot_drop_without_remap_breaks_eval :
    let oldSlots : List Val := [.int 10, .int 20]
    let newSlots : List Val := [.int 20]
    let fe : FlatExpr := .capSlot 1
    evalFlatInt 4 ModStore.empty oldSlots .nil fe = some 20 ∧
    evalFlatInt 4 ModStore.empty newSlots .nil fe = none := by
  decide

/-- Negative Control 10: Promoting a zero-capture closure to the wrong static `FnId`
    produces a corrupted result (`11 ≠ 20`). -/
theorem neg_ctrl_10_zero_capture_promote_wrong_fn_breaks_eval :
    let M : ModStore := {
      globals     := fun _ => none
      isImmutable := fun _ => false
      fns         := fun fid =>
        if fid == 0 then some (0, .binOp .add (.var 0) (.const (.int 1)))
        else if fid == 1 then some (0, .binOp .mul (.var 0) (.const (.int 2)))
        else none
    }
    let orig : Expr := .callClosure (.lam 0 [] (.binOp .add (.var 0) (.const (.int 1)))) (.const (.int 10))
    let bad  : Expr := .callClosure (.const (.fnRef 1)) (.const (.int 10))
    evalInt 6 M .nil orig = some 11 ∧
    evalInt 6 M .nil bad  = some 20 := by
  decide

/-! ============================================================================
    Part 8: Kernel-Checked Executable Positive Witnesses (`decide`) &
            Zero-Trust Axiom Verification Audit (`#guard_msgs`)
    ============================================================================ -/

/-- Witness 1: Unused and parameter-shadowed captures `[0, 1, 2, 3]` are pruned to `[1]`
    while preserving exact closure evaluation (`some 17`). -/
theorem witness_1_drop_unused_and_shadowed :
    let ρ : CapEnv := .cons 0 (.int 99) (.cons 1 (.int 12) (.cons 2 (.int 77) (.cons 3 (.int 88) .nil)))
    let body : Expr := .binOp .add (.var 0) (.var 1)
    let caps' := dropUnusedCaps 0 [0, 1, 2, 3] body
    caps' = [1] ∧
    evalInt 8 ModStore.empty ρ (.callClosure (.lam 0 [0, 1, 2, 3] body) (.const (.int 5))) = some 17 ∧
    evalInt 8 ModStore.empty ρ (.callClosure (dropUnusedClosure 0 [0, 1, 2, 3] body) (.const (.int 5))) = some 17 := by
  decide

/-- Witness 2: Batch compile-time constant capture folding drops `[1, 2]` completely
    while preserving `letBind` shadowing of variable `1` and exact output (`some 125`). -/
theorem witness_2_batch_const_fold_with_shadowing :
    let ρ : CapEnv := .cons 1 (.int 10) (.cons 2 (.int 20) .nil)
    let C : ConstEnv := [(1, .int 10), (2, .int 20)]
    let body : Expr :=
      .binOp .add (.binOp .add (.var 0) (.var 2))
                  (.letBind 1 (.const (.int 100)) (.var 1))
    let res := dropConstClosure C 0 [1, 2] body
    res.1 = [] ∧
    evalInt 10 ModStore.empty ρ (.callClosure (.lam 0 [1, 2] body) (.const (.int 5))) = some 125 ∧
    evalInt 10 ModStore.empty ρ (.callClosure (.lam 0 res.1 res.2) (.const (.int 5))) = some 125 := by
  decide

/-- Witness 3: Immutable module-level capture lifting across a mutated `ModStore`
    evolution (`M1 → M2`, where mutable symbol `1` changes from `1` to `500`, while
    immutable symbol `0` stays `42`) drops the capture and matches identically (`some 50`). -/
theorem witness_3_immutable_mod_lift_across_evolution :
    let M1 : ModStore := {
      globals     := fun m => if m == 0 then some (.int 42) else if m == 1 then some (.int 1) else none
      isImmutable := fun m => m == 0
      fns         := fun _ => none
    }
    let M2 : ModStore := {
      globals     := fun m => if m == 0 then some (.int 42) else if m == 1 then some (.int 500) else none
      isImmutable := fun m => m == 0
      fns         := fun _ => none
    }
    let ρ : CapEnv := .cons 1 (.int 42) .nil
    let G : ModMap := [(1, 0)]
    let body : Expr := .binOp .add (.var 0) (.var 1)
    let res := dropModClosure G 0 [1] body
    let c1 := eval 2 M1 ρ (.lam 0 [1] body)
    let c2 := eval 2 M1 ρ (.lam 0 res.1 res.2)
    res.1 = [] ∧
    (c1.bind (fun c => (applyClosure 6 M2 c (.int 8)).bind Val.asInt)) = some 50 ∧
    (c2.bind (fun c => (applyClosure 6 M2 c (.int 8)).bind Val.asInt)) = some 50 := by
  decide

/-- Witness 4: Combined 3-way minimization drops unused (`4`), parameter-shadowed (`0`),
    compile-time constant (`2`), and immutable module (`3`) captures simultaneously,
    shrinking 5 captures `[0, 1, 2, 3, 4]` down to `[1]` with identical result (`some 100`). -/
theorem witness_4_combined_3way_minimize :
    let M : ModStore := {
      globals     := fun m => if m == 0 then some (.int 50) else none
      isImmutable := fun m => m == 0
      fns         := fun _ => none
    }
    let ρ : CapEnv :=
      .cons 0 (.int 999) (.cons 1 (.int 30) (.cons 2 (.int 15) (.cons 3 (.int 50) (.cons 4 (.int 77) .nil))))
    let C : ConstEnv := [(2, .int 15)]
    let G : ModMap   := [(3, 0)]
    let body : Expr := .binOp .add (.binOp .add (.var 0) (.var 1)) (.binOp .add (.var 2) (.var 3))
    let orig : Expr := .callClosure (.lam 0 [0, 1, 2, 3, 4] body) (.const (.int 5))
    let opt  : Expr := minimizeExpr C G orig
    (minimizeClosure C G 0 [0, 1, 2, 3, 4] body).1 = [1] ∧
    evalInt 12 M ρ orig = some 100 ∧
    evalInt 12 M ρ opt  = some 100 := by
  decide

/-- Witness 5: Cascading nested-closure capture minimization — inner closure drops
    constant (`2`) and immutable module (`3`) captures, causing the outer closure to
    cascade and drop ALL captures (`[2, 3] → []`) with identical result (`some 67`). -/
theorem witness_5_nested_closure_cascade_to_zero_captures :
    let M : ModStore := {
      globals     := fun m => if m == 0 then some (.int 40) else none
      isImmutable := fun m => m == 0
      fns         := fun _ => none
    }
    let ρ : CapEnv := .cons 2 (.int 20) (.cons 3 (.int 40) .nil)
    let C : ConstEnv := [(2, .int 20)]
    let G : ModMap   := [(3, 0)]
    let inner : Expr := .lam 1 [2, 3] (.binOp .add (.var 1) (.binOp .add (.var 2) (.var 3)))
    let outer : Expr := .lam 0 [2, 3] inner
    let orig  : Expr := .callClosure (.callClosure outer (.const (.int 0))) (.const (.int 7))
    let opt   : Expr := minimizeExpr C G orig
    (minimizeClosure C G 0 [2, 3] inner).1 = [] ∧
    evalInt 14 M ρ orig = some 67 ∧
    evalInt 14 M ρ opt  = some 67 := by
  decide

/-- Witness 6: Flat slot-indexed IR lowering + slot compaction + remapping shrinks
    3 flat slots `[1, 2, 3]` to 1 slot `[2]` and evaluates identically (`some 25`). -/
theorem witness_6_flat_slot_compaction_and_remap :
    let ρ : CapEnv := .cons 1 (.int 10) (.cons 2 (.int 20) (.cons 3 (.int 30) .nil))
    let oldLayout : SlotLayout := [1, 2, 3]
    let keep : VarId → Bool := fun x => x == 2
    let newLayout : SlotLayout := oldLayout.filter keep
    let body : Expr := .binOp .add (.var 0) (.var 2)
    let fe := lowerToFlat [0] oldLayout body
    let fe' := fe.bind (remapFlatExpr oldLayout newLayout)
    let oldSlots := packSlots ρ oldLayout
    let newSlots := packSlots ρ newLayout
    newLayout = [2] ∧
    (oldSlots.bind fun s => fe.bind fun f => evalFlatInt 8 ModStore.empty s (.cons 0 (.int 5) .nil) f) = some 25 ∧
    (newSlots.bind fun s => fe'.bind fun f => evalFlatInt 8 ModStore.empty s (.cons 0 (.int 5) .nil) f) = some 25 := by
  decide

/-- Witness 7: Zero-capture static promotion & Perceus RC/allocation footprint reduction
    (2 heap-pair captures → 0 captures, alloc words `3 → 0`, RC traffic `2 → 0`). -/
theorem witness_7_zero_capture_rc_and_alloc_drop :
    let pVal : Val := .pair (.int 1) (.int 2)
    let ρ : CapEnv := .cons 1 pVal (.cons 2 pVal .nil)
    let body : Expr := .binOp .add (.var 0) (.const (.int 1))
    let caps' := dropUnusedCaps 0 [1, 2] body
    caps' = [] ∧
    closureAllocWords [1, 2] = 3 ∧
    closureAllocWords caps'  = 0 ∧
    closureRcTraffic ρ [1, 2] = 2 ∧
    closureRcTraffic ρ caps'  = 0 := by
  decide

end ZedVerify.ClosureCaptureMinimizeSound

/-! ### Zero-Trust Axiom Verification Audit (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.ClosureCaptureMinimizeSound.eval_env_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClosureCaptureMinimizeSound.eval_env_agree

/-- info: 'ZedVerify.ClosureCaptureMinimizeSound.dropUnusedCaps_apply_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClosureCaptureMinimizeSound.dropUnusedCaps_apply_sound

/-- info: 'ZedVerify.ClosureCaptureMinimizeSound.dropConstClosure_apply_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClosureCaptureMinimizeSound.dropConstClosure_apply_sound

/-- info: 'ZedVerify.ClosureCaptureMinimizeSound.dropModClosure_apply_sound_evolve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClosureCaptureMinimizeSound.dropModClosure_apply_sound_evolve

/-- info: 'ZedVerify.ClosureCaptureMinimizeSound.lowerToFlat_eval_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClosureCaptureMinimizeSound.lowerToFlat_eval_sound

/-- info: 'ZedVerify.ClosureCaptureMinimizeSound.compactFlatClosure_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClosureCaptureMinimizeSound.compactFlatClosure_sound

/-- info: 'ZedVerify.ClosureCaptureMinimizeSound.zeroCapture_promote_callClosure_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClosureCaptureMinimizeSound.zeroCapture_promote_callClosure_exact

/-- info: 'ZedVerify.ClosureCaptureMinimizeSound.closure_capture_minimize_pipeline_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClosureCaptureMinimizeSound.closure_capture_minimize_pipeline_sound

/-- info: 'ZedVerify.ClosureCaptureMinimizeSound.minimizeClosure_footprint_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClosureCaptureMinimizeSound.minimizeClosure_footprint_le

/-- info: 'ZedVerify.ClosureCaptureMinimizeSound.witness_5_nested_closure_cascade_to_zero_captures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClosureCaptureMinimizeSound.witness_5_nested_closure_cascade_to_zero_captures
