/-
  Zero-Trust Lean 4.36.0 Soundness Proofs:
  PGO Callsite Inlining, ARM64 Peephole Optimization, & 2-Wide NEON `f64x2` Strict-IEEE Vectorization
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/PgoInlineArm64Sound.lean

  Standalone, zero-import, zero-trust (`--trust=0 -DwarningAsError=true`) formal soundness proofs
  covering three compiler optimization pillars plus five fail-closed negative-control counterexamples:

    Part 1 — PGO Callsite Inlining & Acyclic Callgraph Termination Soundness
             (models `zed/selfhost/stage1_driver/ir_opt_pgo_inline.zed`)
      - Positive:
          * `inline_callsite_semantic_equiv`
          * `acyclic_inline_plan_terminates`
          * `cumulative_growth_cap_sound`
          * `cryptosafe_inline_guard_rejects`
      - Negative Controls:
          * `neg_cyclic_inline_diverges`
          * `neg_cryptosafe_inline_boundary_violation`

    Part 2 — ARM64 Machine-Code Peephole Soundness
             (models `zed/backend/arm64_full/peephole_neon.zed`, Rules 1–4)
      - Positive:
          * `arm64_mov_self_noop`
          * `arm64_add_sub_zero_gpr_noop`
          * `arm64_ldr_pair_to_ldp_sound`
          * `arm64_str_pair_to_stp_sound`
          * `arm64_cmp_zero_beq_to_cbz_sound`
          * `arm64_cmp_zero_bne_to_cbnz_sound`
      - Negative Controls:
          * `neg_ldp_base_clobber_unsound`
          * `neg_cbz_live_flags_unsound`

    Part 3 — Exact-SSA 2-Wide NEON `f64x2` Strict-IEEE Vectorization Soundness
             (models `zed/backend/arm64_full/peephole_neon.zed`, NEON `f64x2` kernels)
      - Positive:
          * `neon_map_fadd_2d_bit_exact`
          * `neon_map_fmul_2d_bit_exact`
          * `neon_strict_dot_2d_eq_scalar_loop`
      - Negative Controls:
          * `neg_fma_breaks_strict_ieee`
          * `neg_faddp_reassoc_breaks_strict_ieee`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/PgoInlineArm64Sound.lean
-/

namespace ZedVerify.PgoInlineArm64Sound

/-! ============================================================================
    Part 1: PGO Callsite Inlining & Acyclic Callgraph Termination Soundness
    (models `zed/selfhost/stage1_driver/ir_opt_pgo_inline.zed`)
    ============================================================================ -/

/-- Function identifier in the workspace IR table. -/
abbrev FnId := Nat

/-- SSA / lexical variable identifier. -/
abbrev VarId := Nat

/-- Variable value environment mapping variable IDs to 64-bit integer semantics. -/
abbrev Env := VarId → Int

/-- Pointwise environment update `env[x ↦ v]`. -/
def updateEnv (env : Env) (x : VarId) (v : Int) : Env :=
  fun y => if y == x then v else env y

/-- Fresh callee parameter environment mapping parameter index `i` to `vals[i]` (0 default). -/
def mkParamEnv (vals : List Int) : Env :=
  fun i => vals.getD i 0

/-- Pure binary arithmetic opcodes in the functional IR. -/
inductive BinOp where
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

/-- Exact binary arithmetic evaluation. -/
def evalBinOp : BinOp → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

/-- Functional IR expression with direct calls, local `let` bindings, and branches. -/
inductive Expr where
  | const (v : Int)
  | var (x : VarId)
  | bin (op : BinOp) (lhs rhs : Expr)
  | ite (cond tBranch eBranch : Expr)
  | letBind (x : VarId) (rhs body : Expr)
  | call (callee : FnId) (args : List Expr)

/-- Function definition: positional parameter count `arity`, body expression, and `@cryptosafe` bit. -/
structure FnDef where
  arity : Nat
  body : Expr
  cryptosafe : Bool

/-- Whole-workspace function table (`none` represents an external / opaque symbol). -/
abbrev Program := FnId → Option FnDef

/-- Replaces function `fid` in `prog` with `fn`. -/
def updateProg (prog : Program) (fid : FnId) (fn : FnDef) : Program :=
  fun id => if id == fid then some fn else prog id

-- Big-step operational semantics of functional IR expressions and argument lists.
mutual
  /-- Big-step evaluation relation `Eval prog env e v`. -/
  inductive Eval (prog : Program) : Env → Expr → Int → Prop where
    | const (env : Env) (v : Int) :
        Eval prog env (.const v) v
    | var (env : Env) (x : VarId) :
        Eval prog env (.var x) (env x)
    | bin (env : Env) (op : BinOp) (l r : Expr) (vl vr : Int) :
        Eval prog env l vl → Eval prog env r vr →
        Eval prog env (.bin op l r) (evalBinOp op vl vr)
    | iteTrue (env : Env) (c t e : Expr) (vc vt : Int) :
        Eval prog env c vc → vc ≠ 0 → Eval prog env t vt →
        Eval prog env (.ite c t e) vt
    | iteFalse (env : Env) (c t e : Expr) (ve : Int) :
        Eval prog env c 0 → Eval prog env e ve →
        Eval prog env (.ite c t e) ve
    | letBind (env : Env) (x : VarId) (rhs body : Expr) (vr vb : Int) :
        Eval prog env rhs vr → Eval prog (updateEnv env x vr) body vb →
        Eval prog env (.letBind x rhs body) vb
    | call (env : Env) (callee : FnId) (args : List Expr) (fn : FnDef)
        (argVals : List Int) (res : Int) :
        prog callee = some fn →
        EvalList prog env args argVals →
        argVals.length = fn.arity →
        Eval prog (mkParamEnv argVals) fn.body res →
        Eval prog env (.call callee args) res

  inductive EvalList (prog : Program) : Env → List Expr → List Int → Prop where
    | nil (env : Env) :
        EvalList prog env [] []
    | cons (env : Env) (a : Expr) (as : List Expr) (v : Int) (vs : List Int) :
        Eval prog env a v → EvalList prog env as vs →
        EvalList prog env (a :: as) (v :: vs)
end

/-- Every variable referenced in `e` is bound either by `bound` or by an enclosing `letBind`. -/
def WellScoped (bound : VarId → Bool) : Expr → Prop
  | .const _ => True
  | .var x => bound x = true
  | .bin _ l r => WellScoped bound l ∧ WellScoped bound r
  | .ite c t e => WellScoped bound c ∧ WellScoped bound t ∧ WellScoped bound e
  | .letBind x rhs body =>
      WellScoped bound rhs ∧ WellScoped (fun y => (y == x) || bound y) body
  | .call _ args => WellScopedList bound args
where
  WellScopedList (bound : VarId → Bool) : List Expr → Prop
    | [] => True
    | a :: as => WellScoped bound a ∧ WellScopedList bound as

/-- Every variable ID (free or let-bound) occurring in `e` is strictly below `limit`. -/
def AllVarsBelow (limit : Nat) : Expr → Prop
  | .const _ => True
  | .var x => x < limit
  | .bin _ l r => AllVarsBelow limit l ∧ AllVarsBelow limit r
  | .ite c t e => AllVarsBelow limit c ∧ AllVarsBelow limit t ∧ AllVarsBelow limit e
  | .letBind x rhs body =>
      x < limit ∧ AllVarsBelow limit rhs ∧ AllVarsBelow limit body
  | .call _ args => AllVarsBelowList limit args
where
  AllVarsBelowList (limit : Nat) : List Expr → Prop
    | [] => True
    | a :: as => AllVarsBelow limit a ∧ AllVarsBelowList limit as

/-- Strict upper bound on all variable IDs occurring in an expression / expression list. -/
def maxVar : Expr → Nat
  | .const _ => 0
  | .var x => x + 1
  | .bin _ l r => Nat.max (maxVar l) (maxVar r)
  | .ite c t e => Nat.max (maxVar c) (Nat.max (maxVar t) (maxVar e))
  | .letBind x rhs body => Nat.max (x + 1) (Nat.max (maxVar rhs) (maxVar body))
  | .call _ args => maxVarList args
where
  maxVarList : List Expr → Nat
    | [] => 0
    | a :: as => Nat.max (maxVar a) (maxVarList as)

/-- Alpha-renames all variable IDs in `e` by adding `offset` (captures nothing below `offset`). -/
def renameExpr (offset : Nat) : Expr → Expr
  | .const v => .const v
  | .var x => .var (offset + x)
  | .bin op l r => .bin op (renameExpr offset l) (renameExpr offset r)
  | .ite c t e => .ite (renameExpr offset c) (renameExpr offset t) (renameExpr offset e)
  | .letBind x rhs body => .letBind (offset + x) (renameExpr offset rhs) (renameExpr offset body)
  | .call c args => .call c (renameList offset args)
where
  renameList (offset : Nat) : List Expr → List Expr
    | [] => []
    | a :: as => renameExpr offset a :: renameList offset as

/-- Wraps `body` in sequential `let` bindings assigning `base + idx + k := args[k]`. -/
def wrapLets (base idx : Nat) : List Expr → Expr → Expr
  | [], body => body
  | a :: rest, body => .letBind (base + idx) a (wrapLets base (idx + 1) rest body)

/-- Substitutes a single callsite: evaluates `args` into fresh bindings `base + 0 .. base + arity - 1`,
    then evaluates the alpha-renamed callee body and returns its result. -/
def inlineCallWith (fn : FnDef) (args : List Expr) : Expr :=
  let base := maxVar.maxVarList args
  wrapLets base 0 args (renameExpr base fn.body)

/-- Bottom-up replaces every arity-matching direct call to `target` in `e` with `inlineCallWith fn`. -/
def inlineCallsTo (target : FnId) (fn : FnDef) : Expr → Expr
  | .const v => .const v
  | .var x => .var x
  | .bin op l r => .bin op (inlineCallsTo target fn l) (inlineCallsTo target fn r)
  | .ite c t e =>
      .ite (inlineCallsTo target fn c) (inlineCallsTo target fn t) (inlineCallsTo target fn e)
  | .letBind x rhs body =>
      .letBind x (inlineCallsTo target fn rhs) (inlineCallsTo target fn body)
  | .call c args =>
      let args' := inlineCallsToList target fn args
      if c == target && args'.length == fn.arity then
        inlineCallWith fn args'
      else
        .call c args'
where
  inlineCallsToList (target : FnId) (fn : FnDef) : List Expr → List Expr
    | [] => []
    | a :: as => inlineCallsTo target fn a :: inlineCallsToList target fn as

/-- Program transformation inlining direct calls to `target` inside caller `caller`. -/
def inlineCallsiteInProg (prog : Program) (caller target : FnId) : Program :=
  match prog caller, prog target with
  | some callerFn, some calleeFn =>
      updateProg prog caller { callerFn with body := inlineCallsTo target calleeFn callerFn.body }
  | _, _ => prog

/-- Sequentially updates `env` with `base + idx + k ↦ vals[k]`. -/
def bindFrom (env : Env) (base idx : Nat) : List Int → Env
  | [] => env
  | w :: ws => bindFrom (updateEnv env (base + idx) w) base (idx + 1) ws

private theorem allVarsBelow_mono {b1 b2 : Nat} (h : b1 ≤ b2) :
    ∀ e : Expr, AllVarsBelow b1 e → AllVarsBelow b2 e
  | .const _, _ => trivial
  | .var _, hx => Nat.lt_of_lt_of_le hx h
  | .bin _ l r, ⟨hl, hr⟩ => ⟨allVarsBelow_mono h l hl, allVarsBelow_mono h r hr⟩
  | .ite c t e, ⟨hc, ht, he⟩ =>
      ⟨allVarsBelow_mono h c hc, allVarsBelow_mono h t ht, allVarsBelow_mono h e he⟩
  | .letBind _ rhs body, ⟨hx, hr, hb⟩ =>
      ⟨Nat.lt_of_lt_of_le hx h, allVarsBelow_mono h rhs hr, allVarsBelow_mono h body hb⟩
  | .call _ args, hArgs => allVarsBelowList_mono h args hArgs
where
  allVarsBelowList_mono {b1 b2 : Nat} (h : b1 ≤ b2) :
      ∀ args : List Expr, AllVarsBelow.AllVarsBelowList b1 args →
        AllVarsBelow.AllVarsBelowList b2 args
    | [], _ => trivial
    | a :: as, ⟨ha, has⟩ => ⟨allVarsBelow_mono h a ha, allVarsBelowList_mono h as has⟩

private theorem allVarsBelow_maxVar : ∀ e : Expr, AllVarsBelow (maxVar e) e
  | .const _ => trivial
  | .var x => Nat.lt_succ_self x
  | .bin _ l r =>
      ⟨allVarsBelow_mono (Nat.le_max_left _ _) l (allVarsBelow_maxVar l),
       allVarsBelow_mono (Nat.le_max_right _ _) r (allVarsBelow_maxVar r)⟩
  | .ite c t e =>
      ⟨allVarsBelow_mono (Nat.le_max_left _ _) c (allVarsBelow_maxVar c),
       allVarsBelow_mono (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) t
         (allVarsBelow_maxVar t),
       allVarsBelow_mono (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) e
         (allVarsBelow_maxVar e)⟩
  | .letBind x rhs body =>
      ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.le_max_left _ _),
       allVarsBelow_mono (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) rhs
         (allVarsBelow_maxVar rhs),
       allVarsBelow_mono (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) body
         (allVarsBelow_maxVar body)⟩
  | .call _ args => allVarsBelowList_maxVarList args
where
  allVarsBelowList_maxVarList :
      ∀ args : List Expr, AllVarsBelow.AllVarsBelowList (maxVar.maxVarList args) args
    | [] => trivial
    | a :: as =>
        ⟨allVarsBelow_mono (Nat.le_max_left _ _) a (allVarsBelow_maxVar a),
         allVarsBelow_mono.allVarsBelowList_mono (Nat.le_max_right _ _) as
           (allVarsBelowList_maxVarList as)⟩

private theorem eval_env_agree_below (prog : Program) (limit : Nat) :
    ∀ (e : Expr) (env1 env2 : Env) (v : Int),
      AllVarsBelow limit e →
      (∀ y, y < limit → env2 y = env1 y) →
      (Eval prog env2 e v ↔ Eval prog env1 e v)
  | .const _, _, _, _, _, _ => by
      constructor <;> intro h <;> cases h <;> exact Eval.const _ _
  | .var x, env1, env2, _, hx, hAgree => by
      have hEq : env2 x = env1 x := hAgree x hx
      constructor <;> intro h <;> cases h
      · rw [hEq]; exact Eval.var _ _
      · rw [← hEq]; exact Eval.var _ _
  | .bin _ l r, env1, env2, _, ⟨hl, hr⟩, hAgree => by
      constructor
      · intro h; cases h with
        | bin _ _ _ _ vl vr h1 h2 =>
            exact Eval.bin _ _ _ _ vl vr
              ((eval_env_agree_below prog limit l env1 env2 vl hl hAgree).mp h1)
              ((eval_env_agree_below prog limit r env1 env2 vr hr hAgree).mp h2)
      · intro h; cases h with
        | bin _ _ _ _ vl vr h1 h2 =>
            exact Eval.bin _ _ _ _ vl vr
              ((eval_env_agree_below prog limit l env1 env2 vl hl hAgree).mpr h1)
              ((eval_env_agree_below prog limit r env1 env2 vr hr hAgree).mpr h2)
  | .ite c t e, env1, env2, v, ⟨hc, ht, he⟩, hAgree => by
      constructor
      · intro h; cases h with
        | iteTrue _ _ _ _ vc _ h1 hne h2 =>
            exact Eval.iteTrue _ _ _ _ vc v
              ((eval_env_agree_below prog limit c env1 env2 vc hc hAgree).mp h1)
              hne
              ((eval_env_agree_below prog limit t env1 env2 v ht hAgree).mp h2)
        | iteFalse _ _ _ _ _ h1 h2 =>
            exact Eval.iteFalse _ _ _ _ v
              ((eval_env_agree_below prog limit c env1 env2 0 hc hAgree).mp h1)
              ((eval_env_agree_below prog limit e env1 env2 v he hAgree).mp h2)
      · intro h; cases h with
        | iteTrue _ _ _ _ vc _ h1 hne h2 =>
            exact Eval.iteTrue _ _ _ _ vc v
              ((eval_env_agree_below prog limit c env1 env2 vc hc hAgree).mpr h1)
              hne
              ((eval_env_agree_below prog limit t env1 env2 v ht hAgree).mpr h2)
        | iteFalse _ _ _ _ _ h1 h2 =>
            exact Eval.iteFalse _ _ _ _ v
              ((eval_env_agree_below prog limit c env1 env2 0 hc hAgree).mpr h1)
              ((eval_env_agree_below prog limit e env1 env2 v he hAgree).mpr h2)
  | .letBind x rhs body, env1, env2, v, ⟨_, hr, hb⟩, hAgree => by
      have hUpd : ∀ vr y, y < limit → updateEnv env2 x vr y = updateEnv env1 x vr y := by
        intro vr y hy
        simp only [updateEnv]
        split
        · rfl
        · exact hAgree y hy
      constructor
      · intro h; cases h with
        | letBind _ _ _ _ vr _ h1 h2 =>
            exact Eval.letBind _ _ _ _ vr v
              ((eval_env_agree_below prog limit rhs env1 env2 vr hr hAgree).mp h1)
              ((eval_env_agree_below prog limit body _ _ v hb (hUpd vr)).mp h2)
      · intro h; cases h with
        | letBind _ _ _ _ vr _ h1 h2 =>
            exact Eval.letBind _ _ _ _ vr v
              ((eval_env_agree_below prog limit rhs env1 env2 vr hr hAgree).mpr h1)
              ((eval_env_agree_below prog limit body _ _ v hb (hUpd vr)).mpr h2)
  | .call _ args, env1, env2, v, hArgs, hAgree => by
      constructor
      · intro h; cases h with
        | call _ _ _ fn argVals _ hLook hEvL hLen hBody =>
            exact Eval.call _ _ _ fn argVals v hLook
              ((evalList_env_agree_below prog limit args env1 env2 argVals hArgs hAgree).mp hEvL)
              hLen hBody
      · intro h; cases h with
        | call _ _ _ fn argVals _ hLook hEvL hLen hBody =>
            exact Eval.call _ _ _ fn argVals v hLook
              ((evalList_env_agree_below prog limit args env1 env2 argVals hArgs hAgree).mpr hEvL)
              hLen hBody
where
  evalList_env_agree_below (prog : Program) (limit : Nat) :
      ∀ (args : List Expr) (env1 env2 : Env) (vals : List Int),
        AllVarsBelow.AllVarsBelowList limit args →
        (∀ y, y < limit → env2 y = env1 y) →
        (EvalList prog env2 args vals ↔ EvalList prog env1 args vals)
    | [], _, _, _, _, _ => by
        constructor <;> intro h <;> cases h <;> exact EvalList.nil _
    | a :: as, env1, env2, _, ⟨ha, has⟩, hAgree => by
        constructor
        · intro h; cases h with
          | cons _ _ _ w ws h1 h2 =>
              exact EvalList.cons _ _ _ w ws
                ((eval_env_agree_below prog limit a env1 env2 w ha hAgree).mp h1)
                ((evalList_env_agree_below prog limit as env1 env2 ws has hAgree).mp h2)
        · intro h; cases h with
          | cons _ _ _ w ws h1 h2 =>
              exact EvalList.cons _ _ _ w ws
                ((eval_env_agree_below prog limit a env1 env2 w ha hAgree).mpr h1)
                ((evalList_env_agree_below prog limit as env1 env2 ws has hAgree).mpr h2)

private theorem eval_renameExpr_iff (prog : Program) (offset : Nat) :
    ∀ (e : Expr) (bound : VarId → Bool) (env1 env2 : Env) (v : Int),
      WellScoped bound e →
      (∀ y, bound y = true → env2 (offset + y) = env1 y) →
      (Eval prog env2 (renameExpr offset e) v ↔ Eval prog env1 e v)
  | .const _, _, _, _, _, _, _ => by
      simp only [renameExpr]
      constructor <;> intro h <;> cases h <;> exact Eval.const _ _
  | .var x, bound, env1, env2, _, hx, hAgree => by
      simp only [renameExpr]
      have hEq : env2 (offset + x) = env1 x := hAgree x hx
      constructor <;> intro h <;> cases h
      · rw [hEq]; exact Eval.var _ _
      · rw [← hEq]; exact Eval.var _ _
  | .bin _ l r, bound, env1, env2, _, ⟨hl, hr⟩, hAgree => by
      simp only [renameExpr]
      constructor
      · intro h; cases h with
        | bin _ _ _ _ vl vr h1 h2 =>
            exact Eval.bin _ _ _ _ vl vr
              ((eval_renameExpr_iff prog offset l bound env1 env2 vl hl hAgree).mp h1)
              ((eval_renameExpr_iff prog offset r bound env1 env2 vr hr hAgree).mp h2)
      · intro h; cases h with
        | bin _ _ _ _ vl vr h1 h2 =>
            exact Eval.bin _ _ _ _ vl vr
              ((eval_renameExpr_iff prog offset l bound env1 env2 vl hl hAgree).mpr h1)
              ((eval_renameExpr_iff prog offset r bound env1 env2 vr hr hAgree).mpr h2)
  | .ite c t e, bound, env1, env2, v, ⟨hc, ht, he⟩, hAgree => by
      simp only [renameExpr]
      constructor
      · intro h; cases h with
        | iteTrue _ _ _ _ vc _ h1 hne h2 =>
            exact Eval.iteTrue _ _ _ _ vc v
              ((eval_renameExpr_iff prog offset c bound env1 env2 vc hc hAgree).mp h1)
              hne
              ((eval_renameExpr_iff prog offset t bound env1 env2 v ht hAgree).mp h2)
        | iteFalse _ _ _ _ _ h1 h2 =>
            exact Eval.iteFalse _ _ _ _ v
              ((eval_renameExpr_iff prog offset c bound env1 env2 0 hc hAgree).mp h1)
              ((eval_renameExpr_iff prog offset e bound env1 env2 v he hAgree).mp h2)
      · intro h; cases h with
        | iteTrue _ _ _ _ vc _ h1 hne h2 =>
            exact Eval.iteTrue _ _ _ _ vc v
              ((eval_renameExpr_iff prog offset c bound env1 env2 vc hc hAgree).mpr h1)
              hne
              ((eval_renameExpr_iff prog offset t bound env1 env2 v ht hAgree).mpr h2)
        | iteFalse _ _ _ _ _ h1 h2 =>
            exact Eval.iteFalse _ _ _ _ v
              ((eval_renameExpr_iff prog offset c bound env1 env2 0 hc hAgree).mpr h1)
              ((eval_renameExpr_iff prog offset e bound env1 env2 v he hAgree).mpr h2)
  | .letBind x rhs body, bound, env1, env2, v, ⟨hr, hb⟩, hAgree => by
      simp only [renameExpr]
      have hUpd : ∀ vr y, ((y == x) || bound y) = true →
          updateEnv env2 (offset + x) vr (offset + y) = updateEnv env1 x vr y := by
        intro vr y hy
        simp only [updateEnv]
        by_cases hxy : y = x
        · subst hxy; simp
        · have h1 : (offset + y == offset + x) = false :=
            beq_false_of_ne (fun hEq => hxy (Nat.add_left_cancel hEq))
          have h2 : (y == x) = false := beq_false_of_ne hxy
          simp only [h1, h2, Bool.false_eq_true, ite_false]
          simp only [h2, Bool.false_or] at hy
          exact hAgree y hy
      constructor
      · intro h; cases h with
        | letBind _ _ _ _ vr _ h1 h2 =>
            exact Eval.letBind _ _ _ _ vr v
              ((eval_renameExpr_iff prog offset rhs bound env1 env2 vr hr hAgree).mp h1)
              ((eval_renameExpr_iff prog offset body _ _ _ v hb (hUpd vr)).mp h2)
      · intro h; cases h with
        | letBind _ _ _ _ vr _ h1 h2 =>
            exact Eval.letBind _ _ _ _ vr v
              ((eval_renameExpr_iff prog offset rhs bound env1 env2 vr hr hAgree).mpr h1)
              ((eval_renameExpr_iff prog offset body _ _ _ v hb (hUpd vr)).mpr h2)
  | .call _ args, bound, env1, env2, v, hArgs, hAgree => by
      simp only [renameExpr]
      constructor
      · intro h; cases h with
        | call _ _ _ fn argVals _ hLook hEvL hLen hBody =>
            exact Eval.call _ _ _ fn argVals v hLook
              ((evalList_renameList_iff prog offset args bound env1 env2 argVals hArgs hAgree).mp hEvL)
              hLen hBody
      · intro h; cases h with
        | call _ _ _ fn argVals _ hLook hEvL hLen hBody =>
            exact Eval.call _ _ _ fn argVals v hLook
              ((evalList_renameList_iff prog offset args bound env1 env2 argVals hArgs hAgree).mpr hEvL)
              hLen hBody
where
  evalList_renameList_iff (prog : Program) (offset : Nat) :
      ∀ (args : List Expr) (bound : VarId → Bool) (env1 env2 : Env) (vals : List Int),
        WellScoped.WellScopedList bound args →
        (∀ y, bound y = true → env2 (offset + y) = env1 y) →
        (EvalList prog env2 (renameExpr.renameList offset args) vals ↔ EvalList prog env1 args vals)
    | [], _, _, _, _, _, _ => by
        simp only [renameExpr.renameList]
        constructor <;> intro h <;> cases h <;> exact EvalList.nil _
    | a :: as, bound, env1, env2, _, ⟨ha, has⟩, hAgree => by
        simp only [renameExpr.renameList]
        constructor
        · intro h; cases h with
          | cons _ _ _ w ws h1 h2 =>
              exact EvalList.cons _ _ _ w ws
                ((eval_renameExpr_iff prog offset a bound env1 env2 w ha hAgree).mp h1)
                ((evalList_renameList_iff prog offset as bound env1 env2 ws has hAgree).mp h2)
        · intro h; cases h with
          | cons _ _ _ w ws h1 h2 =>
              exact EvalList.cons _ _ _ w ws
                ((eval_renameExpr_iff prog offset a bound env1 env2 w ha hAgree).mpr h1)
                ((evalList_renameList_iff prog offset as bound env1 env2 ws has hAgree).mpr h2)

private theorem eval_wrapLets_iff (prog : Program) (base : Nat) :
    ∀ (args : List Expr) (idx : Nat) (body : Expr) (env0 env : Env) (v : Int),
      AllVarsBelow.AllVarsBelowList base args →
      (∀ y, y < base → env y = env0 y) →
      (Eval prog env (wrapLets base idx args body) v ↔
       ∃ argVals, EvalList prog env0 args argVals ∧
         Eval prog (bindFrom env base idx argVals) body v)
  | [], _, _, _, _, _, _, _ => by
      simp only [wrapLets]
      constructor
      · intro h; exact ⟨[], EvalList.nil _, h⟩
      · rintro ⟨vals, hEv, hBody⟩; cases hEv; exact hBody
  | a :: rest, idx, body, env0, env, v, ⟨ha, hrest⟩, hAgree => by
      simp only [wrapLets]
      have hUpd : ∀ w y, y < base → updateEnv env (base + idx) w y = env0 y := by
        intro w y hy
        simp only [updateEnv]
        have hne : (y == base + idx) = false := by
          simp only [beq_eq_false_iff_ne]; omega
        simp [hne, hAgree y hy]
      constructor
      · intro h
        cases h with
        | letBind _ _ _ _ w _ hA hRest =>
            have hA0 : Eval prog env0 a w :=
              (eval_env_agree_below prog base a env0 env w ha hAgree).mp hA
            rcases (eval_wrapLets_iff prog base rest (idx + 1) body env0
              (updateEnv env (base + idx) w) v hrest (hUpd w)).mp hRest with ⟨ws, hWs, hB⟩
            exact ⟨w :: ws, EvalList.cons _ _ _ w ws hA0 hWs, hB⟩
      · rintro ⟨vals, hEv, hB⟩
        cases hEv with
        | cons _ _ _ w ws hA0 hWs =>
            have hA : Eval prog env a w :=
              (eval_env_agree_below prog base a env0 env w ha hAgree).mpr hA0
            have hRest : Eval prog (updateEnv env (base + idx) w)
                (wrapLets base (idx + 1) rest body) v :=
              (eval_wrapLets_iff prog base rest (idx + 1) body env0
                (updateEnv env (base + idx) w) v hrest (hUpd w)).mpr ⟨ws, hWs, hB⟩
            exact Eval.letBind _ _ _ _ w v hA hRest

private theorem bindFrom_below (base : Nat) :
    ∀ (vals : List Int) (env : Env) (idx k : Nat),
      k < idx → bindFrom env base idx vals (base + k) = env (base + k)
  | [], _, _, _, _ => rfl
  | w :: ws, env, idx, k, hk => by
      simp only [bindFrom]
      rw [bindFrom_below base ws (updateEnv env (base + idx) w) (idx + 1) k (by omega)]
      simp only [updateEnv]
      have hne : (base + k == base + idx) = false := by
        simp only [beq_eq_false_iff_ne]; omega
      simp [hne]

private theorem bindFrom_get (base : Nat) :
    ∀ (vals : List Int) (env : Env) (idx j : Nat),
      j < vals.length → bindFrom env base idx vals (base + (idx + j)) = vals.getD j 0
  | [], _, _, _, hj => by cases hj
  | w :: ws, env, idx, 0, _ => by
      simp only [bindFrom, Nat.add_zero]
      rw [bindFrom_below base ws (updateEnv env (base + idx) w) (idx + 1) idx (Nat.lt_succ_self idx)]
      simp [updateEnv]
  | w :: ws, env, idx, j + 1, hj => by
      simp only [bindFrom]
      have hAssoc : idx + (j + 1) = (idx + 1) + j := by omega
      rw [hAssoc]
      have hj' : j < ws.length := Nat.lt_of_succ_lt_succ hj
      simpa [List.getD] using bindFrom_get base ws (updateEnv env (base + idx) w) (idx + 1) j hj'

private theorem evalList_length_eq (prog : Program) (env : Env) :
    ∀ {args : List Expr} {vals : List Int}, EvalList prog env args vals → vals.length = args.length
  | [], [], .nil _ => rfl
  | _ :: _, _ :: _, .cons _ _ _ _ _ _ hRest => congrArg Nat.succ (evalList_length_eq prog env hRest)

private theorem eval_inlineCallWith_iff (prog : Program) (target : FnId) (fn : FnDef)
    (hLook : prog target = some fn)
    (hScoped : WellScoped (fun y => decide (y < fn.arity)) fn.body)
    (args : List Expr) (hArity : args.length = fn.arity) (env : Env) (v : Int) :
    Eval prog env (inlineCallWith fn args) v ↔ Eval prog env (.call target args) v := by
  unfold inlineCallWith
  let base := maxVar.maxVarList args
  have hBelow : AllVarsBelow.AllVarsBelowList base args :=
    allVarsBelow_maxVar.allVarsBelowList_maxVarList args
  rw [eval_wrapLets_iff prog base args 0 (renameExpr base fn.body) env env v hBelow (fun _ _ => rfl)]
  constructor
  · rintro ⟨argVals, hEvArgs, hBodyRen⟩
    have hLen : argVals.length = fn.arity := by
      rw [evalList_length_eq prog env hEvArgs, hArity]
    have hAgree : ∀ y, decide (y < fn.arity) = true →
        bindFrom env base 0 argVals (base + y) = mkParamEnv argVals y := by
      intro y hy
      have hyLt : y < argVals.length := by rw [hLen]; exact of_decide_eq_true hy
      have hGet := bindFrom_get base argVals env 0 y hyLt
      simpa [mkParamEnv, Nat.zero_add] using hGet
    have hBody : Eval prog (mkParamEnv argVals) fn.body v :=
      (eval_renameExpr_iff prog base fn.body (fun y => decide (y < fn.arity))
        (mkParamEnv argVals) (bindFrom env base 0 argVals) v hScoped hAgree).mp hBodyRen
    exact Eval.call env target args fn argVals v hLook hEvArgs hLen hBody
  · intro hCall
    cases hCall with
    | call _ _ _ fn' argVals _ hLook' hEvArgs hLen hBody =>
        rw [hLook] at hLook'
        cases hLook'
        have hAgree : ∀ y, decide (y < fn.arity) = true →
            bindFrom env base 0 argVals (base + y) = mkParamEnv argVals y := by
          intro y hy
          have hyLt : y < argVals.length := by rw [hLen]; exact of_decide_eq_true hy
          have hGet := bindFrom_get base argVals env 0 y hyLt
          simpa [mkParamEnv, Nat.zero_add] using hGet
        have hBodyRen : Eval prog (bindFrom env base 0 argVals) (renameExpr base fn.body) v :=
          (eval_renameExpr_iff prog base fn.body (fun y => decide (y < fn.arity))
            (mkParamEnv argVals) (bindFrom env base 0 argVals) v hScoped hAgree).mpr hBody
        exact ⟨argVals, hEvArgs, hBodyRen⟩

private theorem eval_inlineCallsTo_iff (prog : Program) (target : FnId) (fn : FnDef)
    (hLook : prog target = some fn)
    (hScoped : WellScoped (fun y => decide (y < fn.arity)) fn.body) :
    ∀ (e : Expr) (env : Env) (v : Int),
      Eval prog env (inlineCallsTo target fn e) v ↔ Eval prog env e v
  | .const _, _, _ => Iff.rfl
  | .var _, _, _ => Iff.rfl
  | .bin _ l r, env, _ => by
      simp only [inlineCallsTo]
      constructor
      · intro h; cases h with
        | bin _ _ _ _ vl vr h1 h2 =>
            exact Eval.bin _ _ _ _ vl vr
              ((eval_inlineCallsTo_iff prog target fn hLook hScoped l env vl).mp h1)
              ((eval_inlineCallsTo_iff prog target fn hLook hScoped r env vr).mp h2)
      · intro h; cases h with
        | bin _ _ _ _ vl vr h1 h2 =>
            exact Eval.bin _ _ _ _ vl vr
              ((eval_inlineCallsTo_iff prog target fn hLook hScoped l env vl).mpr h1)
              ((eval_inlineCallsTo_iff prog target fn hLook hScoped r env vr).mpr h2)
  | .ite c t e, env, v => by
      simp only [inlineCallsTo]
      constructor
      · intro h; cases h with
        | iteTrue _ _ _ _ vc _ h1 hne h2 =>
            exact Eval.iteTrue _ _ _ _ vc v
              ((eval_inlineCallsTo_iff prog target fn hLook hScoped c env vc).mp h1)
              hne
              ((eval_inlineCallsTo_iff prog target fn hLook hScoped t env v).mp h2)
        | iteFalse _ _ _ _ _ h1 h2 =>
            exact Eval.iteFalse _ _ _ _ v
              ((eval_inlineCallsTo_iff prog target fn hLook hScoped c env 0).mp h1)
              ((eval_inlineCallsTo_iff prog target fn hLook hScoped e env v).mp h2)
      · intro h; cases h with
        | iteTrue _ _ _ _ vc _ h1 hne h2 =>
            exact Eval.iteTrue _ _ _ _ vc v
              ((eval_inlineCallsTo_iff prog target fn hLook hScoped c env vc).mpr h1)
              hne
              ((eval_inlineCallsTo_iff prog target fn hLook hScoped t env v).mpr h2)
        | iteFalse _ _ _ _ _ h1 h2 =>
            exact Eval.iteFalse _ _ _ _ v
              ((eval_inlineCallsTo_iff prog target fn hLook hScoped c env 0).mpr h1)
              ((eval_inlineCallsTo_iff prog target fn hLook hScoped e env v).mpr h2)
  | .letBind _ rhs body, env, v => by
      simp only [inlineCallsTo]
      constructor
      · intro h; cases h with
        | letBind _ _ _ _ vr _ h1 h2 =>
            exact Eval.letBind _ _ _ _ vr v
              ((eval_inlineCallsTo_iff prog target fn hLook hScoped rhs env vr).mp h1)
              ((eval_inlineCallsTo_iff prog target fn hLook hScoped body _ v).mp h2)
      · intro h; cases h with
        | letBind _ _ _ _ vr _ h1 h2 =>
            exact Eval.letBind _ _ _ _ vr v
              ((eval_inlineCallsTo_iff prog target fn hLook hScoped rhs env vr).mpr h1)
              ((eval_inlineCallsTo_iff prog target fn hLook hScoped body _ v).mpr h2)
  | .call c args, env, v => by
      simp only [inlineCallsTo]
      let args' := inlineCallsTo.inlineCallsToList target fn args
      have hArgsIff : ∀ vals, EvalList prog env args' vals ↔ EvalList prog env args vals :=
        fun vals => evalList_inlineCallsToList_iff prog target fn hLook hScoped args env vals
      by_cases hCond : (c == target && args'.length == fn.arity) = true
      · have hCond' : (c == target && (inlineCallsTo.inlineCallsToList target fn args).length == fn.arity) = true := hCond
        simp only [hCond', ite_true]
        have hEqC : c = target := by
          have := (Bool.and_eq_true _ _).mp hCond
          exact eq_of_beq this.1
        have hLen' : args'.length = fn.arity := by
          have := (Bool.and_eq_true _ _).mp hCond
          exact eq_of_beq this.2
        subst hEqC
        rw [eval_inlineCallWith_iff prog c fn hLook hScoped args' hLen' env v]
        constructor
        · intro h; cases h with
          | call _ _ _ fn' argVals _ hL hEv hLen hB =>
              exact Eval.call _ _ _ fn' argVals v hL ((hArgsIff argVals).mp hEv) hLen hB
        · intro h; cases h with
          | call _ _ _ fn' argVals _ hL hEv hLen hB =>
              exact Eval.call _ _ _ fn' argVals v hL ((hArgsIff argVals).mpr hEv) hLen hB
      · have hCond' : (c == target && (inlineCallsTo.inlineCallsToList target fn args).length == fn.arity) = false :=
          Bool.eq_false_iff.mpr hCond
        simp only [hCond', Bool.false_eq_true, ite_false]
        constructor
        · intro h; cases h with
          | call _ _ _ fn' argVals _ hL hEv hLen hB =>
              exact Eval.call _ _ _ fn' argVals v hL ((hArgsIff argVals).mp hEv) hLen hB
        · intro h; cases h with
          | call _ _ _ fn' argVals _ hL hEv hLen hB =>
              exact Eval.call _ _ _ fn' argVals v hL ((hArgsIff argVals).mpr hEv) hLen hB
where
  evalList_inlineCallsToList_iff (prog : Program) (target : FnId) (fn : FnDef)
      (hLook : prog target = some fn)
      (hScoped : WellScoped (fun y => decide (y < fn.arity)) fn.body) :
      ∀ (args : List Expr) (env : Env) (vals : List Int),
        EvalList prog env (inlineCallsTo.inlineCallsToList target fn args) vals ↔
        EvalList prog env args vals
    | [], _, _ => Iff.rfl
    | a :: as, env, _ => by
        simp only [inlineCallsTo.inlineCallsToList]
        constructor
        · intro h; cases h with
          | cons _ _ _ w ws h1 h2 =>
              exact EvalList.cons _ _ _ w ws
                ((eval_inlineCallsTo_iff prog target fn hLook hScoped a env w).mp h1)
                ((evalList_inlineCallsToList_iff prog target fn hLook hScoped as env ws).mp h2)
        · intro h; cases h with
          | cons _ _ _ w ws h1 h2 =>
              exact EvalList.cons _ _ _ w ws
                ((eval_inlineCallsTo_iff prog target fn hLook hScoped a env w).mpr h1)
                ((evalList_inlineCallsToList_iff prog target fn hLook hScoped as env ws).mpr h2)

private theorem eval_prog_to_inlined
    (prog : Program) (caller target : FnId) (callerFn calleeFn : FnDef)
    (hNe : target ≠ caller)
    (hCaller : prog caller = some callerFn)
    (hCallee : prog target = some calleeFn)
    (hScoped : WellScoped (fun y => decide (y < calleeFn.arity)) calleeFn.body)
    {env : Env} {e : Expr} {v : Int}
    (hEv : Eval prog env e v) :
    Eval (inlineCallsiteInProg prog caller target) env e v := by
  let prog' := inlineCallsiteInProg prog caller target
  have hProg'Def : prog' = updateProg prog caller
      { callerFn with body := inlineCallsTo target calleeFn callerFn.body } := by
    simp [prog', inlineCallsiteInProg, hCaller, hCallee]
  have hLookTarget' : prog' target = some calleeFn := by
    rw [hProg'Def]; simp only [updateProg]
    have hne : (target == caller) = false := beq_false_of_ne hNe
    simp [hne, hCallee]
  refine @Eval.rec prog
    (fun env e v _ => Eval prog' env e v)
    (fun env args vals _ => EvalList prog' env args vals)
    (fun env c => Eval.const env c)
    (fun env x => Eval.var env x)
    (fun env op l r vl vr _ _ ih1 ih2 => Eval.bin env op l r vl vr ih1 ih2)
    (fun env c t e vc vt _ hne _ ih1 ih2 => Eval.iteTrue env c t e vc vt ih1 hne ih2)
    (fun env c t e ve _ _ ih1 ih2 => Eval.iteFalse env c t e ve ih1 ih2)
    (fun env x rhs body vr vb _ _ ih1 ih2 => Eval.letBind env x rhs body vr vb ih1 ih2)
    (fun env fid args fn argVals res hLook _ hLen _ ihArgs ihBody => by
      by_cases hEq : fid = caller
      · subst hEq
        rw [hCaller] at hLook; cases hLook
        have hLookCaller' : prog' fid =
            some { callerFn with body := inlineCallsTo target calleeFn callerFn.body } := by
          rw [hProg'Def]; simp [updateProg]
        have hBodyInl : Eval prog' (mkParamEnv argVals)
            (inlineCallsTo target calleeFn callerFn.body) res :=
          (eval_inlineCallsTo_iff prog' target calleeFn hLookTarget' hScoped
            callerFn.body (mkParamEnv argVals) res).mpr ihBody
        exact Eval.call env fid args _ argVals res hLookCaller' ihArgs hLen hBodyInl
      · have hLook' : prog' fid = some fn := by
          rw [hProg'Def]; simp only [updateProg]
          simp [beq_false_of_ne hEq, hLook]
        exact Eval.call env fid args fn argVals res hLook' ihArgs hLen ihBody)
    (fun env => EvalList.nil env)
    (fun env a as w ws _ _ ih1 ih2 => EvalList.cons env a as w ws ih1 ih2)
    env e v hEv

private theorem eval_inlined_to_prog
    (prog : Program) (caller target : FnId) (callerFn calleeFn : FnDef)
    (hNe : target ≠ caller)
    (hCaller : prog caller = some callerFn)
    (hCallee : prog target = some calleeFn)
    (hScoped : WellScoped (fun y => decide (y < calleeFn.arity)) calleeFn.body)
    {env : Env} {e : Expr} {v : Int}
    (hEv : Eval (inlineCallsiteInProg prog caller target) env e v) :
    Eval prog env e v := by
  have hProg'Def : inlineCallsiteInProg prog caller target = updateProg prog caller
      { callerFn with body := inlineCallsTo target calleeFn callerFn.body } := by
    simp [inlineCallsiteInProg, hCaller, hCallee]
  refine @Eval.rec (inlineCallsiteInProg prog caller target)
    (fun env e v _ => Eval prog env e v)
    (fun env args vals _ => EvalList prog env args vals)
    (fun env c => Eval.const env c)
    (fun env x => Eval.var env x)
    (fun env op l r vl vr _ _ ih1 ih2 => Eval.bin env op l r vl vr ih1 ih2)
    (fun env c t e vc vt _ hne _ ih1 ih2 => Eval.iteTrue env c t e vc vt ih1 hne ih2)
    (fun env c t e ve _ _ ih1 ih2 => Eval.iteFalse env c t e ve ih1 ih2)
    (fun env x rhs body vr vb _ _ ih1 ih2 => Eval.letBind env x rhs body vr vb ih1 ih2)
    (fun env fid args fn argVals res hLook _ hLen _ ihArgs ihBody => by
      by_cases hEq : fid = caller
      · subst hEq
        rw [hProg'Def] at hLook
        simp only [updateProg, beq_self_eq_true, ite_true, Option.some.injEq] at hLook
        subst hLook
        have hBodyOrig : Eval prog (mkParamEnv argVals) callerFn.body res :=
          (eval_inlineCallsTo_iff prog target calleeFn hCallee hScoped
            callerFn.body (mkParamEnv argVals) res).mp ihBody
        exact Eval.call env fid args callerFn argVals res hCaller ihArgs hLen hBodyOrig
      · rw [hProg'Def] at hLook
        simp only [updateProg, beq_false_of_ne hEq, Bool.false_eq_true, ite_false] at hLook
        exact Eval.call env fid args fn argVals res hLook ihArgs hLen ihBody)
    (fun env => EvalList.nil env)
    (fun env a as w ws _ _ ih1 ih2 => EvalList.cons env a as w ws ih1 ih2)
    env e v hEv

/-- **Part 1 Theorem 1 (`inline_callsite_semantic_equiv`)**:
    Substituting a non-recursive callee body (binding callee params `0..arity-1` to evaluated call
    arguments via fresh `let` bindings and returning the callee result) preserves exact big-step
    semantic evaluation on all inputs — both at the inlined caller body and across the whole
    transformed workspace program `prog'`. -/
theorem inline_callsite_semantic_equiv
    (prog : Program) (caller target : FnId) (callerFn calleeFn : FnDef)
    (hNonSelf : target ≠ caller)
    (hCaller : prog caller = some callerFn)
    (hCallee : prog target = some calleeFn)
    (hScoped : WellScoped (fun y => decide (y < calleeFn.arity)) calleeFn.body) :
    let prog' := inlineCallsiteInProg prog caller target
    (∀ (env : Env) (e : Expr) (v : Int), Eval prog' env e v ↔ Eval prog env e v) ∧
    (∀ (argVals : List Int) (v : Int),
      Eval prog' (mkParamEnv argVals) (inlineCallsTo target calleeFn callerFn.body) v ↔
      Eval prog (mkParamEnv argVals) callerFn.body v) := by
  intro prog'
  have hProgIff : ∀ (env : Env) (e : Expr) (v : Int), Eval prog' env e v ↔ Eval prog env e v := by
    intro env e v
    exact ⟨eval_inlined_to_prog prog caller target callerFn calleeFn hNonSelf hCaller hCallee hScoped,
           eval_prog_to_inlined prog caller target callerFn calleeFn hNonSelf hCaller hCallee hScoped⟩
  refine ⟨hProgIff, ?_⟩
  intro argVals v
  rw [hProgIff]
  exact eval_inlineCallsTo_iff prog target calleeFn hCallee hScoped callerFn.body (mkParamEnv argVals) v

/--
info: 'ZedVerify.PgoInlineArm64Sound.inline_callsite_semantic_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineArm64Sound.inline_callsite_semantic_equiv

/-! ### Part 1.2: Callgraph Reachability & Acyclic Bottom-Up Termination -/

/-- Direct occurrence of a call targeting `callee` anywhere in expression `e`. -/
def DirectCallIn (callee : FnId) : Expr → Prop
  | .const _ => False
  | .var _ => False
  | .bin _ l r => DirectCallIn callee l ∨ DirectCallIn callee r
  | .ite c t e => DirectCallIn callee c ∨ DirectCallIn callee t ∨ DirectCallIn callee e
  | .letBind _ rhs body => DirectCallIn callee rhs ∨ DirectCallIn callee body
  | .call c args => c = callee ∨ DirectCallInList callee args
where
  DirectCallInList (callee : FnId) : List Expr → Prop
    | [] => False
    | a :: as => DirectCallIn callee a ∨ DirectCallInList callee as

/-- Direct callgraph edge `u → v` in workspace program `prog`. -/
def CallEdge (prog : Program) (u v : FnId) : Prop :=
  ∃ fn, prog u = some fn ∧ DirectCallIn v fn.body

/-- Transitive callgraph reachability (1 or more direct call edges). -/
inductive CallPath (prog : Program) : FnId → FnId → Prop where
  | single {u v : FnId} : CallEdge prog u v → CallPath prog u v
  | step {u v w : FnId} : CallEdge prog u v → CallPath prog v w → CallPath prog u w

/-- Acyclic topological callgraph ordering invariant (`topo(caller) > topo(callee)`),
    matching `ws_acyclic_levels` in `ir_opt_pgo_inline.zed`. -/
def AcyclicByTopo (prog : Program) (topo : FnId → Nat) : Prop :=
  ∀ u v, CallEdge prog u v → topo u > topo v

/-- Every direct call inside `e` targets a defined function with matching arity. -/
def WellArityCalls (prog : Program) : Expr → Prop
  | .const _ => True
  | .var _ => True
  | .bin _ l r => WellArityCalls prog l ∧ WellArityCalls prog r
  | .ite c t e => WellArityCalls prog c ∧ WellArityCalls prog t ∧ WellArityCalls prog e
  | .letBind _ rhs body => WellArityCalls prog rhs ∧ WellArityCalls prog body
  | .call c args =>
      (∃ fn, prog c = some fn ∧ args.length = fn.arity) ∧ WellArityCallsList prog args
where
  WellArityCallsList (prog : Program) : List Expr → Prop
    | [] => True
    | a :: as => WellArityCalls prog a ∧ WellArityCallsList prog as

/-- Total number of direct `.call` AST nodes inside `e`. -/
def callCount : Expr → Nat
  | .const _ => 0
  | .var _ => 0
  | .bin _ l r => callCount l + callCount r
  | .ite c t e => callCount c + callCount t + callCount e
  | .letBind _ rhs body => callCount rhs + callCount body
  | .call _ args => 1 + callCountList args
where
  callCountList : List Expr → Nat
    | [] => 0
    | a :: as => callCount a + callCountList as

/-- Topological call depth of `e`: `0` iff `e` is call-free; otherwise `1 + max (topo c)` over calls `c`. -/
def exprCallDepth (topo : FnId → Nat) : Expr → Nat
  | .const _ => 0
  | .var _ => 0
  | .bin _ l r => Nat.max (exprCallDepth topo l) (exprCallDepth topo r)
  | .ite c t e => Nat.max (exprCallDepth topo c) (Nat.max (exprCallDepth topo t) (exprCallDepth topo e))
  | .letBind _ rhs body => Nat.max (exprCallDepth topo rhs) (exprCallDepth topo body)
  | .call c args => Nat.max (topo c + 1) (exprCallDepthList topo args)
where
  exprCallDepthList (topo : FnId → Nat) : List Expr → Nat
    | [] => 0
    | a :: as => Nat.max (exprCallDepth topo a) (exprCallDepthList topo as)

/-- One bottom-up inlining round: expands every call targeting a callee at topological level `lvl`. -/
def inlineLevelStep (prog : Program) (topo : FnId → Nat) (lvl : Nat) : Expr → Expr
  | .const v => .const v
  | .var x => .var x
  | .bin op l r => .bin op (inlineLevelStep prog topo lvl l) (inlineLevelStep prog topo lvl r)
  | .ite c t e =>
      .ite (inlineLevelStep prog topo lvl c)
           (inlineLevelStep prog topo lvl t)
           (inlineLevelStep prog topo lvl e)
  | .letBind x rhs body =>
      .letBind x (inlineLevelStep prog topo lvl rhs) (inlineLevelStep prog topo lvl body)
  | .call c args =>
      let args' := inlineLevelStepList prog topo lvl args
      if topo c == lvl then
        match prog c with
        | some fn => if args'.length == fn.arity then inlineCallWith fn args' else .call c args'
        | none => .call c args'
      else
        .call c args'
where
  inlineLevelStepList (prog : Program) (topo : FnId → Nat) (lvl : Nat) : List Expr → List Expr
    | [] => []
    | a :: as => inlineLevelStep prog topo lvl a :: inlineLevelStepList prog topo lvl as

/-- Expands the highest remaining callee level (`exprCallDepth topo e - 1`) in `e`. -/
def inlineTopLevel (prog : Program) (topo : FnId → Nat) (e : Expr) : Expr :=
  match exprCallDepth topo e with
  | 0 => e
  | d + 1 => inlineLevelStep prog topo d e

/-- Iterates top-level expansion `steps` times (terminating when `exprCallDepth` hits 0). -/
def runBottomUpInline (prog : Program) (topo : FnId → Nat) : Nat → Expr → Expr
  | 0, e => e
  | k + 1, e => runBottomUpInline prog topo k (inlineTopLevel prog topo e)

private theorem callPath_topo_gt (prog : Program) (topo : FnId → Nat)
    (hAcyc : AcyclicByTopo prog topo) {u v : FnId} (hPath : CallPath prog u v) :
    topo u > topo v := by
  induction hPath with
  | single hEdge => exact hAcyc _ _ hEdge
  | step hEdge _ ih => exact Nat.lt_trans ih (hAcyc _ _ hEdge)

private theorem exprCallDepth_zero_iff_callCount_zero (topo : FnId → Nat) :
    ∀ e : Expr, exprCallDepth topo e = 0 ↔ callCount e = 0
  | .const _ => Iff.rfl
  | .var _ => Iff.rfl
  | .bin _ l r => by
      simp only [exprCallDepth, callCount, Nat.max_eq_zero_iff, Nat.add_eq_zero_iff]
      rw [exprCallDepth_zero_iff_callCount_zero topo l, exprCallDepth_zero_iff_callCount_zero topo r]
  | .ite c t e => by
      simp only [exprCallDepth, callCount, Nat.max_eq_zero_iff, Nat.add_eq_zero_iff]
      rw [exprCallDepth_zero_iff_callCount_zero topo c,
          exprCallDepth_zero_iff_callCount_zero topo t,
          exprCallDepth_zero_iff_callCount_zero topo e, and_assoc]
  | .letBind _ rhs body => by
      simp only [exprCallDepth, callCount, Nat.max_eq_zero_iff, Nat.add_eq_zero_iff]
      rw [exprCallDepth_zero_iff_callCount_zero topo rhs,
          exprCallDepth_zero_iff_callCount_zero topo body]
  | .call c args => by
      simp only [exprCallDepth, callCount]
      constructor
      · intro h
        have hGe : topo c + 1 ≤ Nat.max (topo c + 1) (exprCallDepth.exprCallDepthList topo args) :=
          Nat.le_max_left _ _
        omega
      · intro h; omega

private theorem exprCallDepth_renameExpr (topo : FnId → Nat) (offset : Nat) :
    ∀ e : Expr, exprCallDepth topo (renameExpr offset e) = exprCallDepth topo e
  | .const _ => rfl
  | .var _ => rfl
  | .bin _ l r => by
      simp only [renameExpr, exprCallDepth, exprCallDepth_renameExpr topo offset l,
        exprCallDepth_renameExpr topo offset r]
  | .ite c t e => by
      simp only [renameExpr, exprCallDepth, exprCallDepth_renameExpr topo offset c,
        exprCallDepth_renameExpr topo offset t, exprCallDepth_renameExpr topo offset e]
  | .letBind _ rhs body => by
      simp only [renameExpr, exprCallDepth, exprCallDepth_renameExpr topo offset rhs,
        exprCallDepth_renameExpr topo offset body]
  | .call c args => by
      simp only [renameExpr, exprCallDepth, exprCallDepthList_renameList topo offset args]
where
  exprCallDepthList_renameList (topo : FnId → Nat) (offset : Nat) :
      ∀ args : List Expr,
        exprCallDepth.exprCallDepthList topo (renameExpr.renameList offset args) =
        exprCallDepth.exprCallDepthList topo args
    | [] => rfl
    | a :: as => by
        simp only [renameExpr.renameList, exprCallDepth.exprCallDepthList,
          exprCallDepth_renameExpr topo offset a, exprCallDepthList_renameList topo offset as]

private theorem exprCallDepth_wrapLets (topo : FnId → Nat) (base : Nat) :
    ∀ (args : List Expr) (idx : Nat) (body : Expr),
      exprCallDepth topo (wrapLets base idx args body) =
      Nat.max (exprCallDepth.exprCallDepthList topo args) (exprCallDepth topo body)
  | [], _, body => by simp [wrapLets, exprCallDepth.exprCallDepthList]
  | a :: rest, idx, body => by
      simp only [wrapLets, exprCallDepth, exprCallDepth.exprCallDepthList,
        exprCallDepth_wrapLets topo base rest (idx + 1) body, Nat.max_assoc]

private theorem exprCallDepth_le_of_direct (topo : FnId → Nat) (bound : Nat) :
    ∀ e : Expr, (∀ c, DirectCallIn c e → topo c < bound) → exprCallDepth topo e ≤ bound
  | .const _, _ => Nat.zero_le _
  | .var _, _ => Nat.zero_le _
  | .bin _ l r, h =>
      Nat.max_le.mpr
        ⟨exprCallDepth_le_of_direct topo bound l (fun c hc => h c (Or.inl hc)),
         exprCallDepth_le_of_direct topo bound r (fun c hc => h c (Or.inr hc))⟩
  | .ite c t e, h =>
      Nat.max_le.mpr
        ⟨exprCallDepth_le_of_direct topo bound c (fun x hx => h x (Or.inl hx)),
         Nat.max_le.mpr
           ⟨exprCallDepth_le_of_direct topo bound t (fun x hx => h x (Or.inr (Or.inl hx))),
            exprCallDepth_le_of_direct topo bound e (fun x hx => h x (Or.inr (Or.inr hx)))⟩⟩
  | .letBind _ rhs body, h =>
      Nat.max_le.mpr
        ⟨exprCallDepth_le_of_direct topo bound rhs (fun c hc => h c (Or.inl hc)),
         exprCallDepth_le_of_direct topo bound body (fun c hc => h c (Or.inr hc))⟩
  | .call c args, h =>
      Nat.max_le.mpr
        ⟨h c (Or.inl rfl),
         exprCallDepthList_le_of_direct topo bound args (fun x hx => h x (Or.inr hx))⟩
where
  exprCallDepthList_le_of_direct (topo : FnId → Nat) (bound : Nat) :
      ∀ args : List Expr,
        (∀ c, DirectCallIn.DirectCallInList c args → topo c < bound) →
        exprCallDepth.exprCallDepthList topo args ≤ bound
    | [], _ => Nat.zero_le _
    | a :: as, h =>
        Nat.max_le.mpr
          ⟨exprCallDepth_le_of_direct topo bound a (fun c hc => h c (Or.inl hc)),
           exprCallDepthList_le_of_direct topo bound as (fun c hc => h c (Or.inr hc))⟩

private theorem inlineLevelStepList_length (prog : Program) (topo : FnId → Nat) (lvl : Nat) :
    ∀ args : List Expr, (inlineLevelStep.inlineLevelStepList prog topo lvl args).length = args.length
  | [] => rfl
  | _ :: as => congrArg Nat.succ (inlineLevelStepList_length prog topo lvl as)

private theorem wellArity_renameExpr (prog : Program) (offset : Nat) :
    ∀ e : Expr, WellArityCalls prog e → WellArityCalls prog (renameExpr offset e)
  | .const _, _ => trivial
  | .var _, _ => trivial
  | .bin _ l r, ⟨hl, hr⟩ => ⟨wellArity_renameExpr prog offset l hl, wellArity_renameExpr prog offset r hr⟩
  | .ite c t e, ⟨hc, ht, he⟩ =>
      ⟨wellArity_renameExpr prog offset c hc,
       wellArity_renameExpr prog offset t ht,
       wellArity_renameExpr prog offset e he⟩
  | .letBind _ rhs body, ⟨hr, hb⟩ =>
      ⟨wellArity_renameExpr prog offset rhs hr, wellArity_renameExpr prog offset body hb⟩
  | .call _ args, ⟨⟨fn, hL, hLen⟩, hArgs⟩ =>
      ⟨⟨fn, hL, by rw [renameList_length, hLen]⟩, wellArity_renameList prog offset args hArgs⟩
where
  renameList_length (offset : Nat) :
      ∀ args : List Expr, (renameExpr.renameList offset args).length = args.length
    | [] => rfl
    | _ :: as => congrArg Nat.succ (renameList_length offset as)
  wellArity_renameList (prog : Program) (offset : Nat) :
      ∀ args : List Expr, WellArityCalls.WellArityCallsList prog args →
        WellArityCalls.WellArityCallsList prog (renameExpr.renameList offset args)
    | [], _ => trivial
    | a :: as, ⟨ha, has⟩ => ⟨wellArity_renameExpr prog offset a ha, wellArity_renameList prog offset as has⟩

private theorem wellArity_wrapLets (prog : Program) (base : Nat) :
    ∀ (args : List Expr) (idx : Nat) (body : Expr),
      WellArityCalls.WellArityCallsList prog args →
      WellArityCalls prog body →
      WellArityCalls prog (wrapLets base idx args body)
  | [], _, _, _, hB => hB
  | _ :: rest, idx, body, ⟨ha, hrest⟩, hB =>
      ⟨ha, wellArity_wrapLets prog base rest (idx + 1) body hrest hB⟩

private theorem wellArity_inlineLevelStep (prog : Program) (topo : FnId → Nat) (lvl : Nat)
    (hProgWell : ∀ f fn, prog f = some fn → WellArityCalls prog fn.body) :
    ∀ e : Expr, WellArityCalls prog e → WellArityCalls prog (inlineLevelStep prog topo lvl e)
  | .const _, _ => trivial
  | .var _, _ => trivial
  | .bin _ l r, ⟨hl, hr⟩ =>
      ⟨wellArity_inlineLevelStep prog topo lvl hProgWell l hl,
       wellArity_inlineLevelStep prog topo lvl hProgWell r hr⟩
  | .ite c t e, ⟨hc, ht, he⟩ =>
      ⟨wellArity_inlineLevelStep prog topo lvl hProgWell c hc,
       wellArity_inlineLevelStep prog topo lvl hProgWell t ht,
       wellArity_inlineLevelStep prog topo lvl hProgWell e he⟩
  | .letBind _ rhs body, ⟨hr, hb⟩ =>
      ⟨wellArity_inlineLevelStep prog topo lvl hProgWell rhs hr,
       wellArity_inlineLevelStep prog topo lvl hProgWell body hb⟩
  | .call c args, ⟨⟨fn, hLook, hLen⟩, hArgs⟩ => by
      simp only [inlineLevelStep]
      have hArgs' := wellArity_inlineLevelStepList prog topo lvl hProgWell args hArgs
      have hLen' : (inlineLevelStep.inlineLevelStepList prog topo lvl args).length = fn.arity := by
        rw [inlineLevelStepList_length, hLen]
      split
      · rw [hLook]
        simp only [hLen', beq_self_eq_true, ite_true, inlineCallWith]
        exact wellArity_wrapLets prog _ _ 0 _ hArgs'
          (wellArity_renameExpr prog _ fn.body (hProgWell c fn hLook))
      · exact ⟨⟨fn, hLook, hLen'⟩, hArgs'⟩
where
  wellArity_inlineLevelStepList (prog : Program) (topo : FnId → Nat) (lvl : Nat)
      (hProgWell : ∀ f fn, prog f = some fn → WellArityCalls prog fn.body) :
      ∀ args : List Expr, WellArityCalls.WellArityCallsList prog args →
        WellArityCalls.WellArityCallsList prog (inlineLevelStep.inlineLevelStepList prog topo lvl args)
    | [], _ => trivial
    | a :: as, ⟨ha, has⟩ =>
        ⟨wellArity_inlineLevelStep prog topo lvl hProgWell a ha,
         wellArity_inlineLevelStepList prog topo lvl hProgWell as has⟩

private theorem exprCallDepth_inlineLevelStep_le (prog : Program) (topo : FnId → Nat) (d : Nat)
    (hAcyc : AcyclicByTopo prog topo) :
    ∀ e : Expr,
      WellArityCalls prog e →
      exprCallDepth topo e ≤ d + 1 →
      exprCallDepth topo (inlineLevelStep prog topo d e) ≤ d
  | .const _, _, _ => Nat.zero_le _
  | .var _, _, _ => Nat.zero_le _
  | .bin _ l r, ⟨hl, hr⟩, hDep => by
      simp only [exprCallDepth, Nat.max_le] at hDep
      simp only [inlineLevelStep, exprCallDepth, Nat.max_le]
      exact ⟨exprCallDepth_inlineLevelStep_le prog topo d hAcyc l hl hDep.1,
             exprCallDepth_inlineLevelStep_le prog topo d hAcyc r hr hDep.2⟩
  | .ite c t e, ⟨hc, ht, he⟩, hDep => by
      simp only [exprCallDepth, Nat.max_le] at hDep
      simp only [inlineLevelStep, exprCallDepth, Nat.max_le]
      exact ⟨exprCallDepth_inlineLevelStep_le prog topo d hAcyc c hc hDep.1,
             exprCallDepth_inlineLevelStep_le prog topo d hAcyc t ht hDep.2.1,
             exprCallDepth_inlineLevelStep_le prog topo d hAcyc e he hDep.2.2⟩
  | .letBind _ rhs body, ⟨hr, hb⟩, hDep => by
      simp only [exprCallDepth, Nat.max_le] at hDep
      simp only [inlineLevelStep, exprCallDepth, Nat.max_le]
      exact ⟨exprCallDepth_inlineLevelStep_le prog topo d hAcyc rhs hr hDep.1,
             exprCallDepth_inlineLevelStep_le prog topo d hAcyc body hb hDep.2⟩
  | .call c args, ⟨⟨fn, hLook, hLen⟩, hArgs⟩, hDep => by
      simp only [exprCallDepth, Nat.max_le] at hDep
      simp only [inlineLevelStep]
      have hArgsDep :
          exprCallDepth.exprCallDepthList topo (inlineLevelStep.inlineLevelStepList prog topo d args) ≤ d :=
        exprCallDepthList_inlineLevelStep_le prog topo d hAcyc args hArgs hDep.2
      by_cases hEq : topo c = d
      · simp only [hEq, beq_self_eq_true, ite_true, hLook, inlineLevelStepList_length, hLen,
          inlineCallWith]
        rw [exprCallDepth_wrapLets, exprCallDepth_renameExpr]
        refine Nat.max_le.mpr ⟨hArgsDep, ?_⟩
        apply exprCallDepth_le_of_direct topo d fn.body
        intro w hw
        have hEdge : CallEdge prog c w := ⟨fn, hLook, hw⟩
        have hGt : topo c > topo w := hAcyc c w hEdge
        omega
      · have hNeB : (topo c == d) = false := beq_false_of_ne hEq
        simp only [hNeB, Bool.false_eq_true, ite_false, exprCallDepth, Nat.max_le]
        exact ⟨by omega, hArgsDep⟩
where
  exprCallDepthList_inlineLevelStep_le (prog : Program) (topo : FnId → Nat) (d : Nat)
      (hAcyc : AcyclicByTopo prog topo) :
      ∀ args : List Expr,
        WellArityCalls.WellArityCallsList prog args →
        exprCallDepth.exprCallDepthList topo args ≤ d + 1 →
        exprCallDepth.exprCallDepthList topo (inlineLevelStep.inlineLevelStepList prog topo d args) ≤ d
    | [], _, _ => Nat.zero_le _
    | a :: as, ⟨ha, has⟩, hDep => by
        simp only [exprCallDepth.exprCallDepthList, Nat.max_le] at hDep
        simp only [inlineLevelStep.inlineLevelStepList, exprCallDepth.exprCallDepthList, Nat.max_le]
        exact ⟨exprCallDepth_inlineLevelStep_le prog topo d hAcyc a ha hDep.1,
               exprCallDepthList_inlineLevelStep_le prog topo d hAcyc as has hDep.2⟩

private theorem runBottomUpInline_reaches_zero
    (prog : Program) (topo : FnId → Nat)
    (hAcyc : AcyclicByTopo prog topo)
    (hProgWell : ∀ f fn, prog f = some fn → WellArityCalls prog fn.body) :
    ∀ (steps : Nat) (e : Expr),
      WellArityCalls prog e →
      exprCallDepth topo e ≤ steps →
      exprCallDepth topo (runBottomUpInline prog topo steps e) = 0
  | 0, e, _, hLe => Nat.le_zero.mp hLe
  | k + 1, e, hWell, hLe => by
      simp only [runBottomUpInline, inlineTopLevel]
      cases hDep : exprCallDepth topo e with
      | zero =>
          exact runBottomUpInline_reaches_zero prog topo hAcyc hProgWell k e hWell (by omega)
      | succ d =>
          have hWell' := wellArity_inlineLevelStep prog topo d hProgWell e hWell
          have hDep' : exprCallDepth topo (inlineLevelStep prog topo d e) ≤ d :=
            exprCallDepth_inlineLevelStep_le prog topo d hAcyc e hWell (by omega)
          have hLe' : exprCallDepth topo (inlineLevelStep prog topo d e) ≤ k := by omega
          exact runBottomUpInline_reaches_zero prog topo hAcyc hProgWell k _ hWell' hLe'

/-- **Part 1 Theorem 2 (`acyclic_inline_plan_terminates`)**:
    Along an acyclic callgraph (`topo_level(caller) > topo_level(callee)`):
    1. No callgraph cycle exists (`∀ u, ¬ CallPath prog u u`).
    2. Each bottom-up inlining step strictly reduces `exprCallDepth` whenever calls remain.
    3. Bottom-up inlining terminates in at most `exprCallDepth topo e` finite steps, reaching
       `exprCallDepth = 0` and `callCount = 0` (zero remaining direct calls). -/
theorem acyclic_inline_plan_terminates
    (prog : Program) (topo : FnId → Nat)
    (hAcyc : AcyclicByTopo prog topo)
    (hProgWell : ∀ f fn, prog f = some fn → WellArityCalls prog fn.body)
    (e : Expr) (hWell : WellArityCalls prog e) :
    (∀ u, ¬ CallPath prog u u) ∧
    (exprCallDepth topo e > 0 → exprCallDepth topo (inlineTopLevel prog topo e) < exprCallDepth topo e) ∧
    (∃ steps : Nat,
      steps ≤ exprCallDepth topo e ∧
      exprCallDepth topo (runBottomUpInline prog topo steps e) = 0 ∧
      callCount (runBottomUpInline prog topo steps e) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hCycle
    have hGt := callPath_topo_gt prog topo hAcyc hCycle
    omega
  · intro hPos
    unfold inlineTopLevel
    cases hDep : exprCallDepth topo e with
    | zero => omega
    | succ d =>
        dsimp only
        have hLe := exprCallDepth_inlineLevelStep_le prog topo d hAcyc e hWell (by omega)
        omega
  · refine ⟨exprCallDepth topo e, Nat.le_refl _, ?_, ?_⟩
    · exact runBottomUpInline_reaches_zero prog topo hAcyc hProgWell
        (exprCallDepth topo e) e hWell (Nat.le_refl _)
    · rw [← exprCallDepth_zero_iff_callCount_zero topo]
      exact runBottomUpInline_reaches_zero prog topo hAcyc hProgWell
        (exprCallDepth topo e) e hWell (Nat.le_refl _)

/--
info: 'ZedVerify.PgoInlineArm64Sound.acyclic_inline_plan_terminates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineArm64Sound.acyclic_inline_plan_terminates

/-! ### Part 1.3: Cumulative Per-Caller Growth Budget Cap (`plan_workspace_inlines`) -/

/-- Candidate inline plan entry mirroring `InlinePlanEntry` in `ir_opt_pgo_inline.zed`. -/
structure PlanCandidate where
  caller : FnId
  callee : FnId
  calleeLiveOps : Nat
  calleeMultiBlock : Bool
  deriving DecidableEq, Repr

/-- Exact per-entry caller code-size growth delta from `plan_workspace_inlines`:
    `callee_live_ops + (if num_blocks == 1 then 0 else 1)`. -/
def entryDelta (e : PlanCandidate) : Nat :=
  e.calleeLiveOps + if e.calleeMultiBlock then 1 else 0

/-- Per-caller cumulative usage counter update `used[u ↦ nxt]`. -/
def updateUsed (used : FnId → Nat) (u : FnId) (nxt : Nat) : FnId → Nat :=
  fun x => if x == u then nxt else used x

/-- Exact greedy admission loop from `plan_workspace_inlines`: accepts candidate `e` iff
    `used[e.caller] + entryDelta e ≤ maxGrowth`, updating `used[e.caller]`. -/
def greedyAdmitAux (maxGrowth : Nat) :
    List PlanCandidate → List PlanCandidate → (FnId → Nat) → List PlanCandidate × (FnId → Nat)
  | [], acc, used => (acc, used)
  | e :: rest, acc, used =>
      let nxt := used e.caller + entryDelta e
      if nxt ≤ maxGrowth then
        greedyAdmitAux maxGrowth rest (acc ++ [e]) (updateUsed used e.caller nxt)
      else
        greedyAdmitAux maxGrowth rest acc used

/-- Top-level greedy workspace inline planner admission pass starting from `used = 0`. -/
def greedyAdmit (maxGrowth : Nat) (cands : List PlanCandidate) :
    List PlanCandidate × (FnId → Nat) :=
  greedyAdmitAux maxGrowth cands [] (fun _ => 0)

/-- Exact total caller code-size growth contributed by `plan` to function `u`. -/
def totalGrowthFor (plan : List PlanCandidate) (u : FnId) : Nat :=
  plan.foldl (fun acc e => if e.caller == u then acc + entryDelta e else acc) 0

private theorem totalGrowthFor_append (p1 p2 : List PlanCandidate) (u : FnId) :
    totalGrowthFor (p1 ++ p2) u = totalGrowthFor p1 u + totalGrowthFor p2 u := by
  unfold totalGrowthFor
  rw [List.foldl_append]
  have hShift : ∀ (xs : List PlanCandidate) (init : Nat),
      xs.foldl (fun acc e => if e.caller == u then acc + entryDelta e else acc) init =
      init + xs.foldl (fun acc e => if e.caller == u then acc + entryDelta e else acc) 0 := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons x xs ih =>
        intro init
        simp only [List.foldl_cons]
        by_cases h : (x.caller == u) = true
        · simp only [h, ite_true, Nat.zero_add]
          rw [ih (init + entryDelta x), ih (entryDelta x)]
          omega
        · simp only [h]
          exact ih init
  exact hShift p2 _

private theorem greedyAdmitAux_inv (maxGrowth : Nat) :
    ∀ (cands acc : List PlanCandidate) (used : FnId → Nat),
      (∀ u, used u = totalGrowthFor acc u) →
      (∀ u, used u ≤ maxGrowth) →
      let res := greedyAdmitAux maxGrowth cands acc used
      (∀ u, res.2 u = totalGrowthFor res.1 u) ∧
      (∀ u, totalGrowthFor res.1 u ≤ maxGrowth)
  | [], acc, used, hEq, hCap => by
      simp only [greedyAdmitAux]
      exact ⟨hEq, fun u => by rw [← hEq u]; exact hCap u⟩
  | e :: rest, acc, used, hEq, hCap => by
      simp only [greedyAdmitAux]
      split
      · rename_i hLe
        apply greedyAdmitAux_inv maxGrowth rest (acc ++ [e])
          (updateUsed used e.caller (used e.caller + entryDelta e))
        · intro u
          rw [totalGrowthFor_append]
          simp only [updateUsed, hEq]
          by_cases h : e.caller = u
          · subst h
            simp only [beq_self_eq_true, ite_true]
            unfold totalGrowthFor
            simp
          · have hNe1 : (u == e.caller) = false := beq_false_of_ne (Ne.symm h)
            simp only [hNe1, Bool.false_eq_true, ite_false]
            have hSingle : totalGrowthFor [e] u = 0 := by
              unfold totalGrowthFor; simp [h]
            rw [hSingle, Nat.add_zero]
        · intro u
          simp only [updateUsed]
          split
          · exact hLe
          · exact hCap u
      · exact greedyAdmitAux_inv maxGrowth rest acc used hEq hCap

/-- **Part 1 Theorem 3 (`cumulative_growth_cap_sound`)**:
    Greedy admission enforcing `used[u] + delta ≤ max_caller_growth_ops` guarantees that for
    every caller function `u`, the tracked counter equals the exact sum of admitted deltas and
    the total caller code-size growth never exceeds `max_caller_growth_ops`. -/
theorem cumulative_growth_cap_sound (maxGrowth : Nat) (cands : List PlanCandidate) :
    let res := greedyAdmit maxGrowth cands
    (∀ u, res.2 u = totalGrowthFor res.1 u) ∧
    (∀ u, totalGrowthFor res.1 u ≤ maxGrowth) := by
  exact greedyAdmitAux_inv maxGrowth cands [] (fun _ => 0)
    (fun _ => rfl) (fun _ => Nat.zero_le _)

/--
info: 'ZedVerify.PgoInlineArm64Sound.cumulative_growth_cap_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineArm64Sound.cumulative_growth_cap_sound

/-! ### Part 1 Negative Controls (Mutual Recursion Divergence & `@cryptosafe` DOIT Violation) -/

/-- AST node count used to prove strict unbounded size explosion on cyclic inlining. -/
def exprSize : Expr → Nat
  | .const _ => 1
  | .var _ => 1
  | .bin _ l r => 1 + exprSize l + exprSize r
  | .ite c t e => 1 + exprSize c + exprSize t + exprSize e
  | .letBind _ rhs body => 1 + exprSize rhs + exprSize body
  | .call _ args => 1 + exprSizeList args
where
  exprSizeList : List Expr → Nat
    | [] => 0
    | a :: as => exprSize a + exprSizeList as

/-- Explicit 2-node mutually recursive workspace program `f (id 0) ↔ g (id 1)`. -/
def cyclicProg : Program
  | 0 => some { arity := 1, body := .bin .add (.call 1 [.var 0]) (.const 1), cryptosafe := false }
  | 1 => some { arity := 1, body := .bin .add (.call 0 [.var 0]) (.const 1), cryptosafe := false }
  | _ => none

/-- Unbounded single-pass inliner WITHOUT cycle rejection: expands every defined arity-matching call. -/
def unboundedInlineStep (prog : Program) : Expr → Expr
  | .const v => .const v
  | .var x => .var x
  | .bin op l r => .bin op (unboundedInlineStep prog l) (unboundedInlineStep prog r)
  | .ite c t e =>
      .ite (unboundedInlineStep prog c) (unboundedInlineStep prog t) (unboundedInlineStep prog e)
  | .letBind x rhs body =>
      .letBind x (unboundedInlineStep prog rhs) (unboundedInlineStep prog body)
  | .call c args =>
      let args' := unboundedInlineStepList prog args
      match prog c with
      | some fn => if args'.length == fn.arity then inlineCallWith fn args' else .call c args'
      | none => .call c args'
where
  unboundedInlineStepList (prog : Program) : List Expr → List Expr
    | [] => []
    | a :: as => unboundedInlineStep prog a :: unboundedInlineStepList prog as

/-- Iterates unbounded inlining `k` rounds. -/
def iterateUnbounded (prog : Program) : Nat → Expr → Expr
  | 0, e => e
  | k + 1, e => iterateUnbounded prog k (unboundedInlineStep prog e)

/-- Predicate stating that every `.call` in `e` targets `0` or `1` in `cyclicProg` with 1 argument. -/
def CyclicCallsOnly : Expr → Prop
  | .const _ => True
  | .var _ => True
  | .bin _ l r => CyclicCallsOnly l ∧ CyclicCallsOnly r
  | .ite c t e => CyclicCallsOnly c ∧ CyclicCallsOnly t ∧ CyclicCallsOnly e
  | .letBind _ rhs body => CyclicCallsOnly rhs ∧ CyclicCallsOnly body
  | .call c args => (c = 0 ∨ c = 1) ∧ args.length = 1 ∧ CyclicCallsOnlyList args
where
  CyclicCallsOnlyList : List Expr → Prop
    | [] => True
    | a :: as => CyclicCallsOnly a ∧ CyclicCallsOnlyList as

private theorem unbounded_cyclic_step_grows :
    ∀ e : Expr,
      CyclicCallsOnly e →
      CyclicCallsOnly (unboundedInlineStep cyclicProg e) ∧
      callCount (unboundedInlineStep cyclicProg e) ≥ callCount e ∧
      exprSize (unboundedInlineStep cyclicProg e) ≥ exprSize e + callCount e
  | .const _, _ => ⟨trivial, Nat.le_refl _, Nat.le_refl _⟩
  | .var _, _ => ⟨trivial, Nat.le_refl _, Nat.le_refl _⟩
  | .bin _ l r, ⟨hl, hr⟩ => by
      have ⟨hCl, hLl, hSl⟩ := unbounded_cyclic_step_grows l hl
      have ⟨hCr, hLr, hSr⟩ := unbounded_cyclic_step_grows r hr
      refine ⟨⟨hCl, hCr⟩, ?_, ?_⟩
      · simp only [unboundedInlineStep, callCount]; omega
      · simp only [unboundedInlineStep, exprSize, callCount]; omega
  | .ite c t e, ⟨hc, ht, he⟩ => by
      have ⟨hCc, hLc, hSc⟩ := unbounded_cyclic_step_grows c hc
      have ⟨hCt, hLt, hSt⟩ := unbounded_cyclic_step_grows t ht
      have ⟨hCe, hLe, hSe⟩ := unbounded_cyclic_step_grows e he
      refine ⟨⟨hCc, hCt, hCe⟩, ?_, ?_⟩
      · simp only [unboundedInlineStep, callCount]; omega
      · simp only [unboundedInlineStep, exprSize, callCount]; omega
  | .letBind _ rhs body, ⟨hr, hb⟩ => by
      have ⟨hCr, hLr, hSr⟩ := unbounded_cyclic_step_grows rhs hr
      have ⟨hCb, hLb, hSb⟩ := unbounded_cyclic_step_grows body hb
      refine ⟨⟨hCr, hCb⟩, ?_, ?_⟩
      · simp only [unboundedInlineStep, callCount]; omega
      · simp only [unboundedInlineStep, exprSize, callCount]; omega
  | .call c args, ⟨hC01, hLen1, hArgs⟩ => by
      cases args with
      | nil => cases hLen1
      | cons a rest =>
          cases rest with
          | cons _ _ => cases hLen1
          | nil =>
              have ⟨hCa, hLa, hSa⟩ := unbounded_cyclic_step_grows a hArgs.1
              rcases hC01 with rfl | rfl
              · refine ⟨?_, ?_, ?_⟩
                · simp [unboundedInlineStep, unboundedInlineStep.unboundedInlineStepList,
                    cyclicProg, inlineCallWith, wrapLets, renameExpr, renameExpr.renameList,
                    CyclicCallsOnly, CyclicCallsOnly.CyclicCallsOnlyList, hCa]
                · simp only [unboundedInlineStep, unboundedInlineStep.unboundedInlineStepList,
                    cyclicProg, inlineCallWith, wrapLets, renameExpr, renameExpr.renameList,
                    callCount, callCount.callCountList, List.length_cons, List.length_nil,
                    beq_self_eq_true, ite_true]
                  omega
                · simp only [unboundedInlineStep, unboundedInlineStep.unboundedInlineStepList,
                    cyclicProg, inlineCallWith, wrapLets, renameExpr, renameExpr.renameList,
                    exprSize, exprSize.exprSizeList, callCount, callCount.callCountList,
                    List.length_cons, List.length_nil, beq_self_eq_true, ite_true]
                  omega
              · refine ⟨?_, ?_, ?_⟩
                · simp [unboundedInlineStep, unboundedInlineStep.unboundedInlineStepList,
                    cyclicProg, inlineCallWith, wrapLets, renameExpr, renameExpr.renameList,
                    CyclicCallsOnly, CyclicCallsOnly.CyclicCallsOnlyList, hCa]
                · simp only [unboundedInlineStep, unboundedInlineStep.unboundedInlineStepList,
                    cyclicProg, inlineCallWith, wrapLets, renameExpr, renameExpr.renameList,
                    callCount, callCount.callCountList, List.length_cons, List.length_nil,
                    beq_self_eq_true, ite_true]
                  omega
                · simp only [unboundedInlineStep, unboundedInlineStep.unboundedInlineStepList,
                    cyclicProg, inlineCallWith, wrapLets, renameExpr, renameExpr.renameList,
                    exprSize, exprSize.exprSizeList, callCount, callCount.callCountList,
                    List.length_cons, List.length_nil, beq_self_eq_true, ite_true]
                  omega

private theorem iterateUnbounded_cyclic_inv :
    ∀ (k : Nat) (e : Expr),
      CyclicCallsOnly e →
      callCount e ≥ 1 →
      CyclicCallsOnly (iterateUnbounded cyclicProg k e) ∧
      callCount (iterateUnbounded cyclicProg k e) ≥ 1 ∧
      exprSize (iterateUnbounded cyclicProg k e) ≥ exprSize e + k
  | 0, e, hC, hCnt => ⟨hC, hCnt, Nat.le_refl _⟩
  | k + 1, e, hC, hCnt => by
      simp only [iterateUnbounded]
      have ⟨hC1, hCnt1, hSz1⟩ := unbounded_cyclic_step_grows e hC
      have hCntGe1 : callCount (unboundedInlineStep cyclicProg e) ≥ 1 := by omega
      have ⟨hCk, hCntk, hSzk⟩ := iterateUnbounded_cyclic_inv k _ hC1 hCntGe1
      exact ⟨hCk, hCntk, by omega⟩

/-- **Negative Control 1 (`neg_cyclic_inline_diverges`)**:
    On the explicit 2-node mutual recursion cycle `f (0) ↔ g (1)`:
    1. No acyclic topological ordering `topo` can exist (`¬ ∃ topo, AcyclicByTopo cyclicProg topo`).
    2. Unbounded inlining without cycle rejection NEVER reaches `callCount = 0` (`callCount ≥ 1`
       for all `k`), and AST size grows unboundedly past every finite bound `M`. -/
theorem neg_cyclic_inline_diverges :
    (¬ ∃ topo : FnId → Nat, AcyclicByTopo cyclicProg topo) ∧
    (∀ k : Nat, callCount (iterateUnbounded cyclicProg k (.call 0 [.var 0])) ≥ 1) ∧
    (∀ M : Nat, ∃ k : Nat, exprSize (iterateUnbounded cyclicProg k (.call 0 [.var 0])) > M) := by
  have hInitC : CyclicCallsOnly (.call 0 [.var 0]) := by
    simp [CyclicCallsOnly, CyclicCallsOnly.CyclicCallsOnlyList]
  have hInitCnt : callCount (.call 0 [.var 0]) ≥ 1 := by
    simp [callCount]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨topo, hAcyc⟩
    have h01 : CallEdge cyclicProg 0 1 :=
      ⟨{ arity := 1, body := .bin .add (.call 1 [.var 0]) (.const 1), cryptosafe := false },
       rfl, Or.inl (Or.inl rfl)⟩
    have h10 : CallEdge cyclicProg 1 0 :=
      ⟨{ arity := 1, body := .bin .add (.call 0 [.var 0]) (.const 1), cryptosafe := false },
       rfl, Or.inl (Or.inl rfl)⟩
    have hGt1 := hAcyc 0 1 h01
    have hGt2 := hAcyc 1 0 h10
    omega
  · intro k
    exact (iterateUnbounded_cyclic_inv k (.call 0 [.var 0]) hInitC hInitCnt).2.1
  · intro M
    refine ⟨M, ?_⟩
    have hSz := (iterateUnbounded_cyclic_inv M (.call 0 [.var 0]) hInitC hInitCnt).2.2
    have hInitSz : exprSize (.call 0 [.var 0]) = 2 := rfl
    omega

/--
info: 'ZedVerify.PgoInlineArm64Sound.neg_cyclic_inline_diverges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineArm64Sound.neg_cyclic_inline_diverges

/-! ### Negative Control 2: `@cryptosafe` Inline Boundary Violation Breaks DOIT Secrecy -/

/-- Observable DOIT branch trace of executing a function body locally (calls to un-inlined
    constant-time boundary symbols produce constant trace `[]`, whereas `ite` records its
    secret-dependent branch decision `vc != 0`). -/
def localEvalTrace (env : Env) : Expr → Int × List Bool
  | .const v => (v, [])
  | .var x => (env x, [])
  | .bin op l r =>
      let (vl, tl) := localEvalTrace env l
      let (vr, tr) := localEvalTrace env r
      (evalBinOp op vl vr, tl ++ tr)
  | .ite c t e =>
      let (vc, tc) := localEvalTrace env c
      if vc != 0 then
        let (vt, tt) := localEvalTrace env t
        (vt, tc ++ [true] ++ tt)
      else
        let (ve, te) := localEvalTrace env e
        (ve, tc ++ [false] ++ te)
  | .letBind x rhs body =>
      let (vr, tr) := localEvalTrace env rhs
      let (vb, tb) := localEvalTrace (updateEnv env x vr) body
      (vb, tr ++ tb)
  | .call _ args =>
      (0, localEvalTraceList env args)
where
  localEvalTraceList (env : Env) : List Expr → List Bool
    | [] => []
    | a :: as => (localEvalTrace env a).2 ++ localEvalTraceList env as

/-- Data-Operand-Independent Timing (DOIT) secrecy invariant: observable branch trace is
    identical across all pairs of secret inputs `(s1, s2)`. -/
def DOITSecretIndependent (body : Expr) : Prop :=
  ∀ s1 s2 : Int, (localEvalTrace (mkParamEnv [s1]) body).2 = (localEvalTrace (mkParamEnv [s2]) body).2

/-- Fail-closed `@cryptosafe` gate from `score_idx` (`if f.cryptosafe || g.cryptosafe { #denyCryptoSafe }`). -/
def pgoCryptoSafeAllowsInline (caller callee : FnDef) : Bool :=
  !caller.cryptosafe && !callee.cryptosafe

/-- Positive guard theorem: `ir_opt_pgo_inline.zed` fail-closed rejects inlining whenever either
    caller or callee is marked `@cryptosafe`. -/
theorem cryptosafe_inline_guard_rejects (caller callee : FnDef)
    (hCs : caller.cryptosafe = true ∨ callee.cryptosafe = true) :
    pgoCryptoSafeAllowsInline caller callee = false := by
  unfold pgoCryptoSafeAllowsInline
  rcases hCs with h | h <;> simp [h]

/--
info: 'ZedVerify.PgoInlineArm64Sound.cryptosafe_inline_guard_rejects' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineArm64Sound.cryptosafe_inline_guard_rejects

/-- **Negative Control 2 (`neg_cryptosafe_inline_boundary_violation`)**:
    Inlining a non-constant-time helper (`ite (var 0) 1 0`, `cryptosafe = false`) into a
    `@cryptosafe` caller whose pre-inline body is DOIT-secret-independent introduces a
    secret-dependent branch (`trace(0) = [false] ≠ [true] = trace(1)`), breaking DOIT secrecy;
    and the fail-closed PGO guard rejects it. -/
theorem neg_cryptosafe_inline_boundary_violation :
    let cryptoCaller : FnDef :=
      { arity := 1, body := .bin .add (.call 1 [.var 0]) (.const 7), cryptosafe := true }
    let nonCtHelper : FnDef :=
      { arity := 1, body := .ite (.var 0) (.const 1) (.const 0), cryptosafe := false }
    let badInlinedBody := inlineCallsTo 1 nonCtHelper cryptoCaller.body
    pgoCryptoSafeAllowsInline cryptoCaller nonCtHelper = false ∧
    DOITSecretIndependent cryptoCaller.body ∧
    (localEvalTrace (mkParamEnv [0]) badInlinedBody).2 = [false] ∧
    (localEvalTrace (mkParamEnv [1]) badInlinedBody).2 = [true] ∧
    ¬ DOITSecretIndependent badInlinedBody := by
  refine ⟨rfl, ?_, rfl, rfl, ?_⟩
  · intro s1 s2; rfl
  · intro hDoit
    have hEq := hDoit 0 1
    exact absurd hEq (by decide)

/--
info: 'ZedVerify.PgoInlineArm64Sound.neg_cryptosafe_inline_boundary_violation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineArm64Sound.neg_cryptosafe_inline_boundary_violation


/-! ============================================================================
    Part 2: ARM64 Machine-Code Peephole Soundness
    (models `zed/backend/arm64_full/peephole_neon.zed`, Rules 1–4)
    ============================================================================ -/

/-- 5-bit ARM64 register encoding `0..31` (`0..30` are `X0..X30`; `31` is `SP` or `XZR` by context). -/
abbrev Reg := Fin 32

/-- Architectural stack-pointer / zero-register encoding `31`. -/
def regSP : Reg := ⟨31, by decide⟩

/-- ARM64 NZCV condition flags. -/
structure Flags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving DecidableEq, Repr

/-- ARM64 architectural machine state: 31 GPRs (`X0..X30`), dedicated `SP`, `NZCV` flags,
    and 64-bit word memory. -/
structure Arm64State where
  regs : Fin 31 → BitVec 64
  sp   : BitVec 64
  nzcv : Flags
  mem  : BitVec 64 → BitVec 64

/-- Reads register `r` in XZR context (`31` reads `0`). -/
def readRegXZR (st : Arm64State) (r : Reg) : BitVec 64 :=
  if h : r.val < 31 then st.regs ⟨r.val, h⟩ else 0#64

/-- Writes `v` to register `r` in XZR context (`31` discards the write). -/
def writeRegXZR (st : Arm64State) (r : Reg) (v : BitVec 64) : Arm64State :=
  if h : r.val < 31 then
    { st with regs := fun x => if x == ⟨r.val, h⟩ then v else st.regs x }
  else
    st

/-- Reads register `r` in SP context (`31` reads `st.sp`). -/
def readRegSP (st : Arm64State) (r : Reg) : BitVec 64 :=
  if h : r.val < 31 then st.regs ⟨r.val, h⟩ else st.sp

/-- Writes `v` to register `r` in SP context (`31` writes `st.sp`). -/
def writeRegSP (st : Arm64State) (r : Reg) (v : BitVec 64) : Arm64State :=
  if h : r.val < 31 then
    { st with regs := fun x => if x == ⟨r.val, h⟩ then v else st.regs x }
  else
    { st with sp := v }

/-- Pointwise 64-bit memory update `mem[addr ↦ val]`. -/
def writeMem (m : BitVec 64 → BitVec 64) (addr val : BitVec 64) : BitVec 64 → BitVec 64 :=
  fun a => if a == addr then val else m a

/-- ARM64 branch / conditional-select condition codes. -/
inductive ArmCond where
  | eq
  | ne
  | lt
  | ge
  deriving DecidableEq, Repr

/-- Evaluates ARM64 condition `c` against NZCV flags `f`. -/
def condHolds : ArmCond → Flags → Bool
  | .eq, f => f.z
  | .ne, f => !f.z
  | .lt, f => f.n != f.v
  | .ge, f => f.n == f.v

/-- Exact NZCV flags produced by `cmp xN, #0` (`subs xzr, xN, #0`). -/
def cmpZeroFlags (v : BitVec 64) : Flags :=
  { n := v.msb, z := v == 0#64, c := true, v := false }

/-- Subset of ARM64 instructions modeled for peephole Rules 1–4 and flag-liveness checks. -/
inductive Arm64Inst where
  | mov (rd rm : Reg)
  | addImm (rd rn : Reg) (imm : BitVec 64)
  | subImm (rd rn : Reg) (imm : BitVec 64)
  | ldr (rt rn : Reg) (off : BitVec 64)
  | str (rt rn : Reg) (off : BitVec 64)
  | ldp (rt1 rt2 rn : Reg) (off : BitVec 64)
  | stp (rt1 rt2 rn : Reg) (off : BitVec 64)
  | cmpZero (rn : Reg)
  | csel (rd rn rm : Reg) (cond : ArmCond)
  | bCond (cond : ArmCond) (target : Nat)
  | cbz (rt : Reg) (target : Nat)
  | cbnz (rt : Reg) (target : Nat)
  deriving DecidableEq, Repr

/-- Single-instruction ARM64 operational step returning `(nextState, takenBranchTarget?)`. -/
def stepInst (st : Arm64State) : Arm64Inst → Arm64State × Option Nat
  | .mov rd rm =>
      (writeRegXZR st rd (readRegXZR st rm), none)
  | .addImm rd rn imm =>
      (writeRegSP st rd (readRegSP st rn + imm), none)
  | .subImm rd rn imm =>
      (writeRegSP st rd (readRegSP st rn - imm), none)
  | .ldr rt rn off =>
      let addr := readRegSP st rn + off
      (writeRegXZR st rt (st.mem addr), none)
  | .str rt rn off =>
      let addr := readRegSP st rn + off
      ({ st with mem := writeMem st.mem addr (readRegXZR st rt) }, none)
  | .ldp rt1 rt2 rn off =>
      let base := readRegSP st rn
      let v1 := st.mem (base + off)
      let v2 := st.mem (base + off + 8#64)
      (writeRegXZR (writeRegXZR st rt1 v1) rt2 v2, none)
  | .stp rt1 rt2 rn off =>
      let base := readRegSP st rn
      let v1 := readRegXZR st rt1
      let v2 := readRegXZR st rt2
      let m1 := writeMem st.mem (base + off) v1
      let m2 := writeMem m1 (base + off + 8#64) v2
      ({ st with mem := m2 }, none)
  | .cmpZero rn =>
      ({ st with nzcv := cmpZeroFlags (readRegSP st rn) }, none)
  | .csel rd rn rm cond =>
      let v := if condHolds cond st.nzcv then readRegXZR st rn else readRegXZR st rm
      (writeRegXZR st rd v, none)
  | .bCond cond target =>
      (st, if condHolds cond st.nzcv then some target else none)
  | .cbz rt target =>
      (st, if readRegXZR st rt == 0#64 then some target else none)
  | .cbnz rt target =>
      (st, if readRegXZR st rt != 0#64 then some target else none)

/-- Executes an ARM64 instruction sequence until completion or the first taken branch. -/
def execSeq (st : Arm64State) : List Arm64Inst → Arm64State × Option Nat
  | [] => (st, none)
  | i :: rest =>
      match stepInst st i with
      | (st', some tgt) => (st', some tgt)
      | (st', none) => execSeq st' rest

/-- Rule 3 base-clobber predicate matching `peephole_neon.zed` (`i0.rd == i0.rn || i1.rd == i0.rn`). -/
def baseClobber (rt1 rt2 rn : Reg) : Bool :=
  (rt1 == rn) || (rt2 == rn)

/-- Rule 3 duplicate-load-target predicate matching `peephole_neon.zed` (`i0.rd == i1.rd`). -/
def duplicateLoadTarget (rt1 rt2 : Reg) : Bool :=
  rt1 == rt2

/-- True iff `i` reads NZCV flags (matches `rd` in `flags_dead`, `peephole_neon.zed`). -/
def instReadsFlags : Arm64Inst → Bool
  | .csel _ _ _ _ | .bCond _ _ => true
  | _ => false

/-- True iff `i` unconditionally overwrites NZCV flags (matches `kl` in `flags_dead`). -/
def instKillsFlags : Arm64Inst → Bool
  | .cmpZero _ => true
  | _ => false

/-- Dead-flags continuation check: true iff no instruction in `seq` reads NZCV before a kill. -/
def flagsDeadIn : List Arm64Inst → Bool
  | [] => true
  | i :: rest =>
      if instReadsFlags i then false
      else if instKillsFlags i then true
      else flagsDeadIn rest

/-- Strong dead-flags check: true iff `seq` overwrites NZCV before any instruction reads NZCV. -/
def flagsKilledBeforeRead : List Arm64Inst → Bool
  | [] => false
  | i :: rest =>
      if instReadsFlags i then false
      else if instKillsFlags i then true
      else flagsKilledBeforeRead rest

/-- Architectural state equivalence ignoring dead NZCV flags. -/
def StateEqIgnoreFlags (s1 s2 : Arm64State) : Prop :=
  s1.regs = s2.regs ∧ s1.sp = s2.sp ∧ s1.mem = s2.mem

private theorem readRegSP_writeRegXZR_ne (st : Arm64State) (rt rn : Reg) (v : BitVec 64)
    (hNe : rt ≠ rn) :
    readRegSP (writeRegXZR st rt v) rn = readRegSP st rn := by
  unfold readRegSP writeRegXZR
  by_cases hrt : rt.val < 31
  · simp only [hrt, dite_true]
    by_cases hrn : rn.val < 31
    · simp only [hrn, dite_true]
      have hFinNe : (⟨rn.val, hrn⟩ : Fin 31) ≠ ⟨rt.val, hrt⟩ := by
        intro hEq
        apply hNe
        exact Fin.ext (congrArg Fin.val hEq).symm
      simp [beq_false_of_ne hFinNe]
    · simp [hrn]
  · simp [hrt]

private theorem writeRegXZR_mem (st : Arm64State) (rt : Reg) (v : BitVec 64) :
    (writeRegXZR st rt v).mem = st.mem := by
  unfold writeRegXZR
  split <;> rfl

/-- **Part 2 Theorem 1 (`arm64_mov_self_noop`)**:
    `mov xD, xD` (`orr xD, xzr, xD`) is an exact architectural no-op for every register `xD`
    (both `X0..X30` and `XZR`). -/
theorem arm64_mov_self_noop (st : Arm64State) (rd : Reg) :
    execSeq st [.mov rd rd] = (st, none) := by
  simp only [execSeq, stepInst, writeRegXZR, readRegXZR]
  by_cases h : rd.val < 31
  · simp only [h, dite_true]
    congr 1
    cases st with
    | mk regs sp nzcv mem =>
        simp only [Arm64State.mk.injEq, and_true]
        funext x
        split
        · rename_i hEq
          have hEq' : x = ⟨rd.val, h⟩ := eq_of_beq hEq
          rw [hEq']
        · rfl
  · simp [h]

/--
info: 'ZedVerify.PgoInlineArm64Sound.arm64_mov_self_noop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineArm64Sound.arm64_mov_self_noop

/-- **Part 2 Theorem 2 (`arm64_add_sub_zero_gpr_noop`)**:
    `add xD, xD, #0` and `sub xD, xD, #0` are exact architectural no-ops for every general-purpose
    register `rd ≠ sp` (`rd.val < 31`), preserving `regs`, `sp`, `nzcv`, and `mem`. -/
theorem arm64_add_sub_zero_gpr_noop (st : Arm64State) (rd : Reg) (hNotSp : rd ≠ regSP) :
    execSeq st [.addImm rd rd 0#64] = (st, none) ∧
    execSeq st [.subImm rd rd 0#64] = (st, none) := by
  have hLt : rd.val < 31 := by
    have hValNe : rd.val ≠ 31 := fun hv => hNotSp (Fin.ext hv)
    omega
  constructor
  · simp only [execSeq, stepInst, writeRegSP, readRegSP, hLt, dite_true, BitVec.add_zero]
    congr 1
    cases st with
    | mk regs sp nzcv mem =>
        simp only [Arm64State.mk.injEq, and_true]
        funext x
        split
        · rename_i hEq
          rw [eq_of_beq hEq]
        · rfl
  · simp only [execSeq, stepInst, writeRegSP, readRegSP, hLt, dite_true, BitVec.sub_zero]
    congr 1
    cases st with
    | mk regs sp nzcv mem =>
        simp only [Arm64State.mk.injEq, and_true]
        funext x
        split
        · rename_i hEq
          rw [eq_of_beq hEq]
        · rfl

/--
info: 'ZedVerify.PgoInlineArm64Sound.arm64_add_sub_zero_gpr_noop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineArm64Sound.arm64_add_sub_zero_gpr_noop

/-- **Part 2 Theorem 3 (`arm64_ldr_pair_to_ldp_sound`)**:
    Under `!baseClobber && !duplicateLoadTarget && off2 = off1 + 8`, fusing
    `ldr rt1, [rn, #off1]; ldr rt2, [rn, #off2]` into `ldp rt1, rt2, [rn, #off1]` preserves
    exact architectural machine state (and the two target register updates even commute). -/
theorem arm64_ldr_pair_to_ldp_sound (st : Arm64State) (rt1 rt2 rn : Reg)
    (off1 off2 : BitVec 64)
    (hNoClobber : baseClobber rt1 rt2 rn = false)
    (hNoDup : duplicateLoadTarget rt1 rt2 = false)
    (hOff : off2 = off1 + 8#64) :
    execSeq st [.ldr rt1 rn off1, .ldr rt2 rn off2] =
    execSeq st [.ldp rt1 rt2 rn off1] ∧
    (let base := readRegSP st rn
     writeRegXZR (writeRegXZR st rt1 (st.mem (base + off1))) rt2 (st.mem (base + off1 + 8#64)) =
     writeRegXZR (writeRegXZR st rt2 (st.mem (base + off1 + 8#64))) rt1 (st.mem (base + off1))) := by
  have hRt1NeRn : rt1 ≠ rn := by
    intro hEq
    simp [baseClobber, hEq] at hNoClobber
  have hRt1NeRt2 : rt1 ≠ rt2 := by
    intro hEq
    simp [duplicateLoadTarget, hEq] at hNoDup
  constructor
  · simp only [execSeq, stepInst, hOff]
    rw [readRegSP_writeRegXZR_ne st rt1 rn _ hRt1NeRn, writeRegXZR_mem, BitVec.add_assoc]
  · dsimp only
    unfold writeRegXZR
    by_cases h1 : rt1.val < 31 <;> by_cases h2 : rt2.val < 31
    · simp only [h1, h2, dite_true]
      cases st with
      | mk regs sp nzcv mem =>
          simp only [Arm64State.mk.injEq, and_true]
          funext x
          have hFinNe : (⟨rt1.val, h1⟩ : Fin 31) ≠ ⟨rt2.val, h2⟩ := by
            intro hEq
            exact hRt1NeRt2 (Fin.ext (by simpa using congrArg Fin.val hEq))
          by_cases hx2 : x = ⟨rt2.val, h2⟩
          · subst hx2
            simp [beq_false_of_ne hFinNe.symm]
          · by_cases hx1 : x = ⟨rt1.val, h1⟩
            · subst hx1
              simp [beq_false_of_ne hFinNe]
            · simp [beq_false_of_ne hx1, beq_false_of_ne hx2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]

/--
info: 'ZedVerify.PgoInlineArm64Sound.arm64_ldr_pair_to_ldp_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineArm64Sound.arm64_ldr_pair_to_ldp_sound

/-- **Part 2 Theorem 4 (`arm64_str_pair_to_stp_sound`)**:
    Under `off2 = off1 + 8`, fusing `str rt1, [rn, #off1]; str rt2, [rn, #off2]` into
    `stp rt1, rt2, [rn, #off1]` preserves exact architectural machine state for all `rt1, rt2, rn`. -/
theorem arm64_str_pair_to_stp_sound (st : Arm64State) (rt1 rt2 rn : Reg)
    (off1 off2 : BitVec 64) (hOff : off2 = off1 + 8#64) :
    execSeq st [.str rt1 rn off1, .str rt2 rn off2] =
    execSeq st [.stp rt1 rt2 rn off1] := by
  simp only [execSeq, stepInst, hOff, readRegSP, readRegXZR, BitVec.add_assoc]

/--
info: 'ZedVerify.PgoInlineArm64Sound.arm64_str_pair_to_stp_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineArm64Sound.arm64_str_pair_to_stp_sound

private theorem stepInst_ignoreFlags_eq (s1 s2 : Arm64State) (i : Arm64Inst)
    (hEq : StateEqIgnoreFlags s1 s2) (hNoRead : instReadsFlags i = false) :
    (stepInst s1 i).2 = (stepInst s2 i).2 ∧
    StateEqIgnoreFlags (stepInst s1 i).1 (stepInst s2 i).1 ∧
    (instKillsFlags i = true → (stepInst s1 i).1 = (stepInst s2 i).1) := by
  rcases hEq with ⟨hRegs, hSp, hMem⟩
  cases s1 with
  | mk r1 sp1 f1 m1 =>
    cases s2 with
    | mk r2 sp2 f2 m2 =>
      dsimp only at hRegs hSp hMem
      subst hRegs hSp hMem
      cases i with
      | mov rd rm =>
          refine ⟨rfl, ?_, fun h => by cases h⟩
          simp only [stepInst, writeRegXZR, readRegXZR, StateEqIgnoreFlags]
          split <;> exact ⟨rfl, rfl, rfl⟩
      | addImm rd rn imm =>
          refine ⟨rfl, ?_, fun h => by cases h⟩
          simp only [stepInst, writeRegSP, readRegSP, StateEqIgnoreFlags]
          split <;> exact ⟨rfl, rfl, rfl⟩
      | subImm rd rn imm =>
          refine ⟨rfl, ?_, fun h => by cases h⟩
          simp only [stepInst, writeRegSP, readRegSP, StateEqIgnoreFlags]
          split <;> exact ⟨rfl, rfl, rfl⟩
      | ldr rt rn off =>
          refine ⟨rfl, ?_, fun h => by cases h⟩
          simp only [stepInst, writeRegXZR, readRegSP, StateEqIgnoreFlags]
          split <;> exact ⟨rfl, rfl, rfl⟩
      | str rt rn off =>
          exact ⟨rfl, ⟨rfl, rfl, rfl⟩, fun h => by cases h⟩
      | ldp rt1 rt2 rn off =>
          refine ⟨rfl, ?_, fun h => by cases h⟩
          by_cases hrn : rn.val < 31 <;> by_cases h1 : rt1.val < 31 <;> by_cases h2 : rt2.val < 31 <;>
            simp [stepInst, writeRegXZR, readRegSP, StateEqIgnoreFlags, hrn, h1, h2]
      | stp rt1 rt2 rn off =>
          exact ⟨rfl, ⟨rfl, rfl, rfl⟩, fun h => by cases h⟩
      | cmpZero rn =>
          exact ⟨rfl, ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩
      | csel _ _ _ _ => cases hNoRead
      | bCond _ _ => cases hNoRead
      | cbz rt tgt =>
          exact ⟨rfl, ⟨rfl, rfl, rfl⟩, fun h => by cases h⟩
      | cbnz rt tgt =>
          exact ⟨rfl, ⟨rfl, rfl, rfl⟩, fun h => by cases h⟩

private theorem execSeq_flagsDead_equiv :
    ∀ (cont : List Arm64Inst) (s1 s2 : Arm64State),
      StateEqIgnoreFlags s1 s2 →
      flagsDeadIn cont = true →
      (execSeq s1 cont).2 = (execSeq s2 cont).2 ∧
      StateEqIgnoreFlags (execSeq s1 cont).1 (execSeq s2 cont).1
  | [], s1, s2, hEq, _ => ⟨rfl, hEq⟩
  | i :: rest, s1, s2, hEq, hDead => by
      simp only [flagsDeadIn] at hDead
      by_cases hRd : instReadsFlags i = true
      · simp [hRd] at hDead
      · have hRdF : instReadsFlags i = false := Bool.eq_false_iff.mpr hRd
        have ⟨hTgt, hSt, hKill⟩ := stepInst_ignoreFlags_eq s1 s2 i hEq hRdF
        simp only [execSeq]
        cases hS1 : stepInst s1 i with
        | mk s1' o1 =>
          cases hS2 : stepInst s2 i with
          | mk s2' o2 =>
            rw [hS1, hS2] at hTgt hSt hKill
            dsimp only at hTgt hSt hKill
            subst hTgt
            cases o1 with
            | some tgt => exact ⟨rfl, hSt⟩
            | none =>
              by_cases hKl : instKillsFlags i = true
              · have hFull : s1' = s2' := hKill hKl
                subst hFull
                exact ⟨rfl, ⟨rfl, rfl, rfl⟩⟩
              · have hKlF : instKillsFlags i = false := Bool.eq_false_iff.mpr hKl
                simp only [hRdF, hKlF, Bool.false_eq_true, ite_false] at hDead
                exact execSeq_flagsDead_equiv rest s1' s2' hSt hDead

private theorem execSeq_flagsKilled_full_eq :
    ∀ (cont : List Arm64Inst) (s1 s2 : Arm64State),
      StateEqIgnoreFlags s1 s2 →
      flagsKilledBeforeRead cont = true →
      (execSeq s1 cont).2 = none →
      execSeq s1 cont = execSeq s2 cont
  | [], _, _, _, hK, _ => by cases hK
  | i :: rest, s1, s2, hEq, hK, hFall => by
      simp only [flagsKilledBeforeRead] at hK
      by_cases hRd : instReadsFlags i = true
      · simp [hRd] at hK
      · have hRdF : instReadsFlags i = false := Bool.eq_false_iff.mpr hRd
        have ⟨hTgt, hSt, hKill⟩ := stepInst_ignoreFlags_eq s1 s2 i hEq hRdF
        simp only [execSeq] at hFall ⊢
        cases hS1 : stepInst s1 i with
        | mk s1' o1 =>
          cases hS2 : stepInst s2 i with
          | mk s2' o2 =>
            rw [hS1, hS2] at hTgt hSt hKill
            dsimp only at hTgt hSt hKill
            subst hTgt
            cases o1 with
            | some tgt =>
                rw [hS1] at hFall
                cases hFall
            | none =>
                rw [hS1] at hFall
                by_cases hKl : instKillsFlags i = true
                · have hFull : s1' = s2' := hKill hKl
                  subst hFull; rfl
                · have hKlF : instKillsFlags i = false := Bool.eq_false_iff.mpr hKl
                  simp only [hRdF, hKlF, Bool.false_eq_true, ite_false] at hK
                  exact execSeq_flagsKilled_full_eq rest s1' s2' hSt hK hFall

/-- **Part 2 Theorem 5 (`arm64_cmp_zero_beq_to_cbz_sound`)**:
    For any GPR `rn ≠ sp` (`rn.val < 31`) and any fall-through continuation `cont` where NZCV
    flags are dead (`flagsDeadIn cont = true`), fusing `cmp rn, #0; b.eq tgt` into `cbz rn, tgt`
    preserves exact branch outcomes and exact `(regs, sp, mem)` architectural state (and exact
    full `Arm64State` including `nzcv` once flags are overwritten). -/
theorem arm64_cmp_zero_beq_to_cbz_sound (st : Arm64State) (rn : Reg) (tgt : Nat)
    (cont : List Arm64Inst) (hNotSp : rn ≠ regSP) (hDead : flagsDeadIn cont = true) :
    (execSeq st (.cmpZero rn :: .bCond .eq tgt :: cont)).2 =
      (execSeq st (.cbz rn tgt :: cont)).2 ∧
    StateEqIgnoreFlags
      (execSeq st (.cmpZero rn :: .bCond .eq tgt :: cont)).1
      (execSeq st (.cbz rn tgt :: cont)).1 ∧
    (flagsKilledBeforeRead cont = true →
      (execSeq st (.cmpZero rn :: .bCond .eq tgt :: cont)).2 = none →
      execSeq st (.cmpZero rn :: .bCond .eq tgt :: cont) =
      execSeq st (.cbz rn tgt :: cont)) := by
  have hLt : rn.val < 31 := by
    have hValNe : rn.val ≠ 31 := fun hv => hNotSp (Fin.ext hv)
    omega
  have hReadEq : readRegSP st rn = readRegXZR st rn := by
    simp [readRegSP, readRegXZR, hLt]
  simp only [execSeq, stepInst, condHolds, cmpZeroFlags, hReadEq]
  by_cases hZero : (readRegXZR st rn == 0#64) = true
  · simp [hZero, StateEqIgnoreFlags]
  · simp only [hZero, Bool.false_eq_true, ite_false]
    let stCmp : Arm64State :=
      { st with nzcv := { n := (readRegXZR st rn).msb, z := false, c := true, v := false } }
    have hDeadEq := execSeq_flagsDead_equiv cont stCmp st ⟨rfl, rfl, rfl⟩ hDead
    refine ⟨hDeadEq.1, hDeadEq.2, ?_⟩
    intro hKill hFall
    exact execSeq_flagsKilled_full_eq cont stCmp st ⟨rfl, rfl, rfl⟩ hKill hFall

/--
info: 'ZedVerify.PgoInlineArm64Sound.arm64_cmp_zero_beq_to_cbz_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineArm64Sound.arm64_cmp_zero_beq_to_cbz_sound

/-- **Part 2 Theorem 5b (`arm64_cmp_zero_bne_to_cbnz_sound`)**:
    Companion soundness theorem for fusing `cmp rn, #0; b.ne tgt` into `cbnz rn, tgt`
    for `rn ≠ sp` under dead NZCV flags (`flagsDeadIn cont = true`). -/
theorem arm64_cmp_zero_bne_to_cbnz_sound (st : Arm64State) (rn : Reg) (tgt : Nat)
    (cont : List Arm64Inst) (hNotSp : rn ≠ regSP) (hDead : flagsDeadIn cont = true) :
    (execSeq st (.cmpZero rn :: .bCond .ne tgt :: cont)).2 =
      (execSeq st (.cbnz rn tgt :: cont)).2 ∧
    StateEqIgnoreFlags
      (execSeq st (.cmpZero rn :: .bCond .ne tgt :: cont)).1
      (execSeq st (.cbnz rn tgt :: cont)).1 ∧
    (flagsKilledBeforeRead cont = true →
      (execSeq st (.cmpZero rn :: .bCond .ne tgt :: cont)).2 = none →
      execSeq st (.cmpZero rn :: .bCond .ne tgt :: cont) =
      execSeq st (.cbnz rn tgt :: cont)) := by
  have hLt : rn.val < 31 := by
    have hValNe : rn.val ≠ 31 := fun hv => hNotSp (Fin.ext hv)
    omega
  have hReadEq : readRegSP st rn = readRegXZR st rn := by
    simp [readRegSP, readRegXZR, hLt]
  simp only [execSeq, stepInst, condHolds, cmpZeroFlags, hReadEq, bne]
  by_cases hZero : (readRegXZR st rn == 0#64) = true
  · simp only [hZero, Bool.not_true, Bool.false_eq_true, ite_false]
    let stCmp : Arm64State :=
      { st with nzcv := { n := (readRegXZR st rn).msb, z := true, c := true, v := false } }
    have hDeadEq := execSeq_flagsDead_equiv cont stCmp st ⟨rfl, rfl, rfl⟩ hDead
    refine ⟨hDeadEq.1, hDeadEq.2, ?_⟩
    intro hKill hFall
    exact execSeq_flagsKilled_full_eq cont stCmp st ⟨rfl, rfl, rfl⟩ hKill hFall
  · have hZeroF : (readRegXZR st rn == 0#64) = false := Bool.eq_false_iff.mpr hZero
    simp [hZeroF, StateEqIgnoreFlags]

/--
info: 'ZedVerify.PgoInlineArm64Sound.arm64_cmp_zero_bne_to_cbnz_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineArm64Sound.arm64_cmp_zero_bne_to_cbnz_sound

/-! ### Part 2 Negative Controls (Base-Clobber `LDP` & Live-Flags `CBZ`) -/

/-- **Negative Control 3 (`neg_ldp_base_clobber_unsound`)**:
    When `mem[x0] ≠ x0`, executing `ldr x0, [x0, #0]; ldr x1, [x0, #8]` clobbers the base register
    `x0` on the first load (`x0 := 0x2000`) and loads `x1 := mem[0x2008] = 0xBBBB`, strictly
    diverging from `ldp x0, x1, [x0, #0]` which loads `x1 := mem[0x1008] = 0xAAAA`.
    Our `baseClobber` guard rejects this pair. -/
theorem neg_ldp_base_clobber_unsound :
    let r0 : Reg := ⟨0, by decide⟩
    let r1 : Reg := ⟨1, by decide⟩
    let g0 : Fin 31 := ⟨0, by decide⟩
    let g1 : Fin 31 := ⟨1, by decide⟩
    let initMem : BitVec 64 → BitVec 64 := fun a =>
      if a == 0x1000#64 then 0x2000#64
      else if a == 0x1008#64 then 0xAAAA#64
      else if a == 0x2008#64 then 0xBBBB#64
      else 0#64
    let st0 : Arm64State :=
      { regs := fun r => if r == g0 then 0x1000#64 else 0#64
        sp   := 0x8000#64
        nzcv := { n := false, z := false, c := false, v := false }
        mem  := initMem }
    let stSeq := (execSeq st0 [.ldr r0 r0 0#64, .ldr r1 r0 8#64]).1
    let stLdp := (execSeq st0 [.ldp r0 r1 r0 0#64]).1
    baseClobber r0 r1 r0 = true ∧
    st0.mem (st0.regs g0) ≠ st0.regs g0 ∧
    stSeq.regs g1 = 0xBBBB#64 ∧
    stLdp.regs g1 = 0xAAAA#64 ∧
    stSeq.regs g1 ≠ stLdp.regs g1 := by
  decide

/--
info: 'ZedVerify.PgoInlineArm64Sound.neg_ldp_base_clobber_unsound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineArm64Sound.neg_ldp_base_clobber_unsound

/-- **Negative Control 4 (`neg_cbz_live_flags_unsound`)**:
    When `x0 = -1` (`0xFFFFFFFFFFFFFFFF#64`) and initial `nzcv = (0,0,0,0)`, replacing
    `cmp x0, #0; b.eq 99` with `cbz x0, 99` leaves `N = false` instead of setting `N = true`:
    1. A following `csel x3, x1, x2, lt` diverges (`x3 = 10` vs `x3 = 20`).
    2. A following `b.lt 77` diverges (`some 77` vs `none`).
    Both continuations are rejected by `flagsDeadIn = false`. -/
theorem neg_cbz_live_flags_unsound :
    let r0 : Reg := ⟨0, by decide⟩
    let r1 : Reg := ⟨1, by decide⟩
    let r2 : Reg := ⟨2, by decide⟩
    let r3 : Reg := ⟨3, by decide⟩
    let g0 : Fin 31 := ⟨0, by decide⟩
    let g1 : Fin 31 := ⟨1, by decide⟩
    let g2 : Fin 31 := ⟨2, by decide⟩
    let g3 : Fin 31 := ⟨3, by decide⟩
    let st0 : Arm64State :=
      { regs := fun r =>
          if r == g0 then 0xFFFFFFFFFFFFFFFF#64
          else if r == g1 then 10#64
          else if r == g2 then 20#64
          else 0#64
        sp   := 0x8000#64
        nzcv := { n := false, z := false, c := false, v := false }
        mem  := fun _ => 0#64 }
    let cselCont : List Arm64Inst := [.csel r3 r1 r2 .lt]
    let bltCont  : List Arm64Inst := [.bCond .lt 77]
    flagsDeadIn cselCont = false ∧
    flagsDeadIn bltCont = false ∧
    (execSeq st0 (.cmpZero r0 :: .bCond .eq 99 :: cselCont)).1.regs g3 = 10#64 ∧
    (execSeq st0 (.cbz r0 99 :: cselCont)).1.regs g3 = 20#64 ∧
    (execSeq st0 (.cmpZero r0 :: .bCond .eq 99 :: cselCont)).1.regs g3 ≠
      (execSeq st0 (.cbz r0 99 :: cselCont)).1.regs g3 ∧
    (execSeq st0 (.cmpZero r0 :: .bCond .eq 99 :: bltCont)).2 = some 77 ∧
    (execSeq st0 (.cbz r0 99 :: bltCont)).2 = none ∧
    (execSeq st0 (.cmpZero r0 :: .bCond .eq 99 :: bltCont)).2 ≠
      (execSeq st0 (.cbz r0 99 :: bltCont)).2 := by
  decide

/--
info: 'ZedVerify.PgoInlineArm64Sound.neg_cbz_live_flags_unsound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineArm64Sound.neg_cbz_live_flags_unsound


/-! ============================================================================
    Part 3: Exact-SSA 2-Wide NEON `f64x2` Strict-IEEE Vectorization Soundness
    (models `zed/backend/arm64_full/peephole_neon.zed`, Sections 3–4)
    ============================================================================ -/

/-- 2-wide NEON `f64x2` vector register parameterized over any abstract IEEE-754 carrier `α`. -/
structure Vec2 (α : Type) where
  l0 : α
  l1 : α
  deriving DecidableEq, Repr

/-- Lane-independent `fadd.2d` applying abstract `add_fp` to lanes 0 and 1. -/
def neonFadd2d {α : Type} (add_fp : α → α → α) (a b : Vec2 α) : Vec2 α :=
  ⟨add_fp a.l0 b.l0, add_fp a.l1 b.l1⟩

/-- Lane-independent `fmul.2d` applying abstract `mul_fp` to lanes 0 and 1. -/
def neonFmul2d {α : Type} (mul_fp : α → α → α) (a b : Vec2 α) : Vec2 α :=
  ⟨mul_fp a.l0 b.l0, mul_fp a.l1 b.l1⟩

/-- Fused `fmla.2d` (`strict_ieee = false` only): single-rounding `fma_fp` per lane. -/
def neonFmla2d {α : Type} (fma_fp : α → α → α → α) (acc a b : Vec2 α) : Vec2 α :=
  ⟨fma_fp a.l0 b.l0 acc.l0, fma_fp a.l1 b.l1 acc.l1⟩

/-- Horizontal pairwise reduction `faddp d, v.2d` (`strict_ieee = false` only). -/
def neonFaddpD {α : Type} (add_fp : α → α → α) (v : Vec2 α) : α :=
  add_fp v.l0 v.l1

/-- Scalar map loop computing `out[i] = op a[i] b[i]` for `i ∈ [start, start + len)`. -/
def scalarMapLoop {α : Type} (op : α → α → α) (a b : Nat → α) (start : Nat) : Nat → List α
  | 0 => []
  | k + 1 => op (a start) (b start) :: scalarMapLoop op a b (start + 1) k

/-- Vectorized `fadd.2d` main loop processing `pairs = n / 2` contiguous 2-element pairs. -/
def neonMapFaddPairs {α : Type} (add_fp : α → α → α) (a b : Nat → α) (start : Nat) :
    Nat → List α
  | 0 => []
  | p + 1 =>
      let v := neonFadd2d add_fp ⟨a start, a (start + 1)⟩ ⟨b start, b (start + 1)⟩
      v.l0 :: v.l1 :: neonMapFaddPairs add_fp a b (start + 2) p

/-- Complete 2-wide NEON `#mapAddF64` kernel (`n / 2` vector `fadd.2d` iterations + `n % 2` tail). -/
def neonMapFadd2d {α : Type} (add_fp : α → α → α) (a b : Nat → α) (n : Nat) : List α :=
  let pairs := n / 2
  let body := neonMapFaddPairs add_fp a b 0 pairs
  if n % 2 == 1 then body ++ [add_fp (a (2 * pairs)) (b (2 * pairs))] else body

/-- Vectorized `fmul.2d` main loop processing `pairs = n / 2` contiguous 2-element pairs. -/
def neonMapFmulPairs {α : Type} (mul_fp : α → α → α) (a b : Nat → α) (start : Nat) :
    Nat → List α
  | 0 => []
  | p + 1 =>
      let v := neonFmul2d mul_fp ⟨a start, a (start + 1)⟩ ⟨b start, b (start + 1)⟩
      v.l0 :: v.l1 :: neonMapFmulPairs mul_fp a b (start + 2) p

/-- Complete 2-wide NEON `#mapMulF64` kernel (`n / 2` vector `fmul.2d` iterations + `n % 2` tail). -/
def neonMapFmul2d {α : Type} (mul_fp : α → α → α) (a b : Nat → α) (n : Nat) : List α :=
  let pairs := n / 2
  let body := neonMapFmulPairs mul_fp a b 0 pairs
  if n % 2 == 1 then body ++ [mul_fp (a (2 * pairs)) (b (2 * pairs))] else body

/-- Strict scalar dot-product loop: `acc := add_fp acc (mul_fp a[i] b[i])`. -/
def scalarDotLoop {α : Type} (add_fp mul_fp : α → α → α)
    (acc : α) (a b : Nat → α) (start : Nat) : Nat → α
  | 0 => acc
  | k + 1 => scalarDotLoop add_fp mul_fp (add_fp acc (mul_fp (a start) (b start))) a b (start + 1) k

/-- Strict-IEEE 2-wide NEON `#dotF64` vector step matching `emit_kernel_words` (`strict = true`):
    `fmul v1.2d, v1.2d, v2.2d`; `fadd d0, d0, d1` (lane 0); `dup d2, v1.d[1]`; `fadd d0, d0, d2` (lane 1). -/
def neonStrictDotStep {α : Type} (add_fp mul_fp : α → α → α)
    (acc : α) (va vb : Vec2 α) : α :=
  let prod := neonFmul2d mul_fp va vb
  let acc1 := add_fp acc prod.l0
  let lane1 := prod.l1
  add_fp acc1 lane1

/-- Strict-IEEE 2-wide NEON `#dotF64` main vector loop (`pairs = n / 2` iterations). -/
def neonStrictDotPairs {α : Type} (add_fp mul_fp : α → α → α)
    (acc : α) (a b : Nat → α) (start : Nat) : Nat → α
  | 0 => acc
  | p + 1 =>
      let acc' := neonStrictDotStep add_fp mul_fp acc
        ⟨a start, a (start + 1)⟩ ⟨b start, b (start + 1)⟩
      neonStrictDotPairs add_fp mul_fp acc' a b (start + 2) p

/-- Complete strict-IEEE 2-wide NEON `#dotF64` kernel (`n / 2` vector iterations + `n % 2` tail). -/
def neonStrictDot2d {α : Type} (add_fp mul_fp : α → α → α)
    (acc : α) (a b : Nat → α) (n : Nat) : α :=
  let pairs := n / 2
  let afterVec := neonStrictDotPairs add_fp mul_fp acc a b 0 pairs
  if n % 2 == 1 then add_fp afterVec (mul_fp (a (2 * pairs)) (b (2 * pairs))) else afterVec

private theorem scalarMapLoop_add {α : Type} (op : α → α → α) (a b : Nat → α) :
    ∀ (m k start : Nat),
      scalarMapLoop op a b start (m + k) =
      scalarMapLoop op a b start m ++ scalarMapLoop op a b (start + m) k
  | 0, k, start => by simp [scalarMapLoop]
  | m + 1, k, start => by
      have hAssoc : (m + 1) + k = (m + k) + 1 := by omega
      rw [hAssoc]
      simp only [scalarMapLoop, List.cons_append]
      rw [scalarMapLoop_add op a b m k (start + 1)]
      have hIdx : start + 1 + m = start + (m + 1) := by omega
      rw [hIdx]

private theorem neonMapFaddPairs_eq_scalar {α : Type} (add_fp : α → α → α) (a b : Nat → α) :
    ∀ (pairs start : Nat),
      neonMapFaddPairs add_fp a b start pairs = scalarMapLoop add_fp a b start (2 * pairs)
  | 0, _ => rfl
  | p + 1, start => by
      have hTwo : 2 * (p + 1) = (2 * p + 1) + 1 := by omega
      rw [hTwo]
      simp only [neonMapFaddPairs, neonFadd2d, scalarMapLoop]
      rw [neonMapFaddPairs_eq_scalar add_fp a b p (start + 2)]

private theorem neonMapFmulPairs_eq_scalar {α : Type} (mul_fp : α → α → α) (a b : Nat → α) :
    ∀ (pairs start : Nat),
      neonMapFmulPairs mul_fp a b start pairs = scalarMapLoop mul_fp a b start (2 * pairs)
  | 0, _ => rfl
  | p + 1, start => by
      have hTwo : 2 * (p + 1) = (2 * p + 1) + 1 := by omega
      rw [hTwo]
      simp only [neonMapFmulPairs, neonFmul2d, scalarMapLoop]
      rw [neonMapFmulPairs_eq_scalar mul_fp a b p (start + 2)]

/-- **Part 3 Theorem 1 (`neon_map_fadd_2d_bit_exact`)**:
    For ALL abstract IEEE-754 operations `add_fp : α → α → α` (with zero algebraic assumptions)
    and ALL array lengths `n` (even or odd), the 2-wide NEON `fadd.2d` vector loop + odd scalar
    tail is bit-exact with the scalar loop `out[i] = add_fp a[i] b[i]`. -/
theorem neon_map_fadd_2d_bit_exact {α : Type} (add_fp : α → α → α)
    (a b : Nat → α) (n : Nat) :
    neonMapFadd2d add_fp a b n = scalarMapLoop add_fp a b 0 n := by
  unfold neonMapFadd2d
  have hDivMod : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  have hModLt : n % 2 < 2 := Nat.mod_lt n (by decide)
  generalize n / 2 = p at hDivMod ⊢
  by_cases hOdd : n % 2 = 1
  · simp only [hOdd, beq_self_eq_true, ite_true]
    rw [neonMapFaddPairs_eq_scalar]
    have hN : n = 2 * p + 1 := by omega
    rw [hN, scalarMapLoop_add]
    simp [scalarMapLoop]
  · have hEven : n % 2 = 0 := by omega
    simp only [hEven, show (0 == 1) = false from rfl, Bool.false_eq_true, ite_false]
    rw [neonMapFaddPairs_eq_scalar]
    have hN : n = 2 * p := by omega
    rw [hN]

/--
info: 'ZedVerify.PgoInlineArm64Sound.neon_map_fadd_2d_bit_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineArm64Sound.neon_map_fadd_2d_bit_exact

/-- **Part 3 Theorem 1b (`neon_map_fmul_2d_bit_exact`)**:
    Companion bit-exactness theorem for 2-wide NEON `fmul.2d` + odd scalar tail for all
    abstract `mul_fp : α → α → α` and all lengths `n`. -/
theorem neon_map_fmul_2d_bit_exact {α : Type} (mul_fp : α → α → α)
    (a b : Nat → α) (n : Nat) :
    neonMapFmul2d mul_fp a b n = scalarMapLoop mul_fp a b 0 n := by
  unfold neonMapFmul2d
  have hDivMod : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  have hModLt : n % 2 < 2 := Nat.mod_lt n (by decide)
  generalize n / 2 = p at hDivMod ⊢
  by_cases hOdd : n % 2 = 1
  · simp only [hOdd, beq_self_eq_true, ite_true]
    rw [neonMapFmulPairs_eq_scalar]
    have hN : n = 2 * p + 1 := by omega
    rw [hN, scalarMapLoop_add]
    simp [scalarMapLoop]
  · have hEven : n % 2 = 0 := by omega
    simp only [hEven, show (0 == 1) = false from rfl, Bool.false_eq_true, ite_false]
    rw [neonMapFmulPairs_eq_scalar]
    have hN : n = 2 * p := by omega
    rw [hN]

/--
info: 'ZedVerify.PgoInlineArm64Sound.neon_map_fmul_2d_bit_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineArm64Sound.neon_map_fmul_2d_bit_exact

private theorem scalarDotLoop_add {α : Type} (add_fp mul_fp : α → α → α) (a b : Nat → α) :
    ∀ (m k start : Nat) (acc : α),
      scalarDotLoop add_fp mul_fp acc a b start (m + k) =
      scalarDotLoop add_fp mul_fp (scalarDotLoop add_fp mul_fp acc a b start m) a b (start + m) k
  | 0, k, start, acc => by simp [scalarDotLoop]
  | m + 1, k, start, acc => by
      have hAssoc : (m + 1) + k = (m + k) + 1 := by omega
      rw [hAssoc]
      simp only [scalarDotLoop]
      rw [scalarDotLoop_add add_fp mul_fp a b m k (start + 1)]
      have hIdx : start + 1 + m = start + (m + 1) := by omega
      rw [hIdx]

private theorem neonStrictDotPairs_eq_scalar {α : Type} (add_fp mul_fp : α → α → α)
    (a b : Nat → α) :
    ∀ (pairs start : Nat) (acc : α),
      neonStrictDotPairs add_fp mul_fp acc a b start pairs =
      scalarDotLoop add_fp mul_fp acc a b start (2 * pairs)
  | 0, _, _ => rfl
  | p + 1, start, acc => by
      have hTwo : 2 * (p + 1) = (2 * p + 1) + 1 := by omega
      rw [hTwo]
      simp only [neonStrictDotPairs, neonStrictDotStep, neonFmul2d, scalarDotLoop]
      rw [neonStrictDotPairs_eq_scalar add_fp mul_fp a b p (start + 2)]

/-- **Part 3 Theorem 2 (`neon_strict_dot_2d_eq_scalar_loop`)**:
    For ALL abstract IEEE-754 operations `(add_fp, mul_fp)` WITHOUT assuming associativity,
    commutativity, or FMA equivalence, and for ALL lengths `n` (even or odd), the strict-IEEE
    2-wide NEON `#dotF64` kernel (`fmul.2d` + lane-0 `fadd` + lane-1 `dup`/`fadd` + scalar tail)
    produces the exact same result as the sequential scalar dot-product loop. -/
theorem neon_strict_dot_2d_eq_scalar_loop {α : Type}
    (add_fp mul_fp : α → α → α) (acc : α) (a b : Nat → α) (n : Nat) :
    neonStrictDot2d add_fp mul_fp acc a b n = scalarDotLoop add_fp mul_fp acc a b 0 n := by
  unfold neonStrictDot2d
  have hDivMod : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  have hModLt : n % 2 < 2 := Nat.mod_lt n (by decide)
  generalize n / 2 = p at hDivMod ⊢
  by_cases hOdd : n % 2 = 1
  · simp only [hOdd, beq_self_eq_true, ite_true]
    rw [neonStrictDotPairs_eq_scalar]
    have hN : n = 2 * p + 1 := by omega
    rw [hN, scalarDotLoop_add]
    simp [scalarDotLoop]
  · have hEven : n % 2 = 0 := by omega
    simp only [hEven, show (0 == 1) = false from rfl, Bool.false_eq_true, ite_false]
    rw [neonStrictDotPairs_eq_scalar]
    have hN : n = 2 * p := by omega
    rw [hN]

/--
info: 'ZedVerify.PgoInlineArm64Sound.neon_strict_dot_2d_eq_scalar_loop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineArm64Sound.neon_strict_dot_2d_eq_scalar_loop

/-! ### Part 3 Negative Control 5: Explicit Dyadic IEEE-754 Binary64 FMA Divergence Witness -/

/-- Exact dyadic rational `mant * 2^exp`. -/
structure Dyadic where
  mant : Int
  exp  : Int
  deriving DecidableEq, Repr

/-- Exact mathematical equality `x.mant * 2^x.exp = y.mant * 2^y.exp`. -/
def dyadicValEq (x y : Dyadic) : Prop :=
  if x.exp ≤ y.exp then
    x.mant = y.mant * ((2 : Int) ^ (y.exp - x.exp).toNat)
  else
    x.mant * ((2 : Int) ^ (x.exp - y.exp).toNat) = y.mant

instance (x y : Dyadic) : Decidable (dyadicValEq x y) := by
  unfold dyadicValEq
  infer_instance

/-- Exact dyadic multiplication `(m1 * 2^e1) * (m2 * 2^e2) = (m1 * m2) * 2^(e1 + e2)`. -/
def dyadicMul (x y : Dyadic) : Dyadic :=
  { mant := x.mant * y.mant, exp := x.exp + y.exp }

/-- Exact dyadic addition aligning to `min(x.exp, y.exp)`. -/
def dyadicAdd (x y : Dyadic) : Dyadic :=
  if x.exp ≤ y.exp then
    { mant := x.mant + y.mant * ((2 : Int) ^ (y.exp - x.exp).toNat), exp := x.exp }
  else
    { mant := x.mant * ((2 : Int) ^ (x.exp - y.exp).toNat) + y.mant, exp := y.exp }

/-- Binary significand bit-length (`0` for `0`; `k` iff `2^(k-1) ≤ n < 2^k`). -/
def bitLen (n : Nat) : Nat :=
  if n == 0 then 0 else Nat.log2 n + 1

/-- Exact IEEE-754 binary64 (53-bit significand) round-to-nearest-ties-to-even on normal dyadics. -/
def roundBinary64 (x : Dyadic) : Dyadic :=
  let mag := x.mant.natAbs
  let bl := bitLen mag
  if mag == 0 then
    { mant := 0, exp := 0 }
  else if bl ≤ 53 then
    x
  else
    let shift := bl - 53
    let denom := 2 ^ shift
    let half := 2 ^ (shift - 1)
    let q := mag / denom
    let r := mag % denom
    let q' := if r > half || (r == half && q % 2 == 1) then q + 1 else q
    let signedMant : Int := if x.mant < 0 then -(q' : Int) else (q' : Int)
    { mant := signedMant, exp := x.exp + (shift : Int) }

/-- IEEE-754 binary64 rounded addition `round(x + y)`. -/
def f64Add (x y : Dyadic) : Dyadic := roundBinary64 (dyadicAdd x y)

/-- IEEE-754 binary64 rounded multiplication `round(x * y)`. -/
def f64Mul (x y : Dyadic) : Dyadic := roundBinary64 (dyadicMul x y)

/-- IEEE-754 binary64 fused multiply-add `round(x * y + z)` (single rounding). -/
def f64Fma (x y z : Dyadic) : Dyadic := roundBinary64 (dyadicAdd (dyadicMul x y) z)

/-- **Negative Control 5 (`neg_fma_breaks_strict_ieee`)**:
    Explicit IEEE-754 binary64 (53-bit significand) exact-dyadic witness:
      `a = 1 + 2^-52`, `b = 1 - 2^-52`, `c = -1`
    All three operands are exact binary64 values (`bitLen ≤ 53`), yet:
      - Unfused strict IEEE: `round(round(a * b) + c) = round(1 + (-1)) = 0`
      - Fused `fmla.2d`:     `round(a * b + c) = round(-2^-104) = -2^-104 ≠ 0`
    Thus `fmla.2d` strictly diverges from strict IEEE-754 arithmetic and is unsound under
    `strict_ieee = true`. -/
theorem neg_fma_breaks_strict_ieee :
    let a : Dyadic := { mant := 2 ^ 52 + 1, exp := -52 }
    let b : Dyadic := { mant := 2 ^ 52 - 1, exp := -52 }
    let c : Dyadic := { mant := -1, exp := 0 }
    let unfused := f64Add (f64Mul a b) c
    let fused   := f64Fma a b c
    let vecFmla := (neonFmla2d f64Fma ⟨c, { mant := 0, exp := 0 }⟩
                                      ⟨a, { mant := 0, exp := 0 }⟩
                                      ⟨b, { mant := 0, exp := 0 }⟩).l0
    let vecStrict := neonStrictDotStep f64Add f64Mul c
                       ⟨a, { mant := 0, exp := 0 }⟩
                       ⟨b, { mant := 0, exp := 0 }⟩
    roundBinary64 a = a ∧
    roundBinary64 b = b ∧
    roundBinary64 c = c ∧
    unfused = { mant := 0, exp := 0 } ∧
    fused = { mant := -1, exp := -104 } ∧
    vecFmla = fused ∧
    vecStrict = unfused ∧
    ¬ dyadicValEq fused unfused ∧
    vecFmla ≠ vecStrict := by
  decide

/--
info: 'ZedVerify.PgoInlineArm64Sound.neg_fma_breaks_strict_ieee' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineArm64Sound.neg_fma_breaks_strict_ieee

/-- **Negative Control 5b (`neg_faddp_reassoc_breaks_strict_ieee`)**:
    Explicit IEEE-754 binary64 (53-bit) non-associativity witness proving that reassociated
    `faddp` reduction (`acc + (p0 + p1)`) diverges from strict sequential lane-0-then-lane-1
    accumulation (`(acc + p0) + p1`):
      `acc = 2^53`, `p0 = 1`, `p1 = 1`
      - Strict sequential: `round(round(2^53 + 1) + 1) = round(2^53 + 1) = 2^53` (ties to even!)
      - Reassociated `faddp`: `round(2^53 + round(1 + 1)) = round(2^53 + 2) = 2^53 + 2 ≠ 2^53`. -/
theorem neg_faddp_reassoc_breaks_strict_ieee :
    let acc : Dyadic := { mant := 2 ^ 52, exp := 1 }
    let p0  : Dyadic := { mant := 1, exp := 0 }
    let p1  : Dyadic := { mant := 1, exp := 0 }
    let strictSeq := f64Add (f64Add acc p0) p1
    let reassocFaddp := f64Add acc (neonFaddpD f64Add ⟨p0, p1⟩)
    roundBinary64 acc = acc ∧
    roundBinary64 p0 = p0 ∧
    roundBinary64 p1 = p1 ∧
    dyadicValEq strictSeq { mant := 2 ^ 53, exp := 0 } ∧
    dyadicValEq reassocFaddp { mant := 2 ^ 53 + 2, exp := 0 } ∧
    ¬ dyadicValEq strictSeq reassocFaddp := by
  decide

/--
info: 'ZedVerify.PgoInlineArm64Sound.neg_faddp_reassoc_breaks_strict_ieee' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.PgoInlineArm64Sound.neg_faddp_reassoc_breaks_strict_ieee

end ZedVerify.PgoInlineArm64Sound
