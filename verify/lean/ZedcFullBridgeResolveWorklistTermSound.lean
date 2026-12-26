/-
  CLAUDE E26/E27/E28 Complete-Compiler Dispatch, Local-Type/Lambda Resolution
  & Worklist Termination Soundness (`verify/lean/ZedcFullBridgeResolveWorklistTermSound.lean`).

  Pure Lean 4.36 core + `Init` (zero external imports, zero custom axioms, zero `sorry`):
  1. E26 (`pipeline_bridge_walk.zed`): local binding type annotations, lambda param/return
     type resolution, fail-closed rejection of unknown types, pre-binding scoping, and
     clean lexical shadowing without outer-scope corruption.
  2. E27 (`boot_main.zed`, `verified_dispatch_guard.zed`, `pipeline_wire.zed`): single-pass
     x86_64-linux alias normalization, default `stage1_driver` fallback with `FallbackLedger`,
     and strict `--verified-only` fail-closed dispatch with zero output written on error.
  3. E28 (`pipeline_bridge_walk.zed`, `workspace_link_walk.zed`, `ws_eval_expr.zed`):
     strict worklist step bound, exact structural measure decrease on unselected method calls,
     termination in `exprNodes root` steps, negative divergence counterexample for re-enqueuing
     unselected method calls, and universal step-bound termination for cyclic graphs.
  4. End-to-end E26 + E27 + E28 complete-compiler positive and negative soundness.
-/

namespace ZedcFullBridgeResolveWorklistTermSound

/-! ## Part 1: E26 — `pipeline_bridge_walk` Local-Type & Lambda Resolution -/

abbrev SymId := Nat
abbrev DefId := Nat

inductive TyExpr where
  | name (sym : SymId) | array (elem : TyExpr) | tuple (elems : List TyExpr)
  | orTy (alts : List TyExpr) | andTy (parts : List TyExpr) | notTy (inner : TyExpr)
  | arrow (params : List TyExpr) (ret : TyExpr)

inductive ResolveError where
  | errUnknownType (sym : SymId) | errUnboundName (sym : SymId)
  deriving DecidableEq

abbrev Scope := List (SymId × DefId)

def lookupScope : Scope → SymId → Option DefId
  | [], _ => none
  | (s, d) :: rest, sym => if s == sym then some d else lookupScope rest sym

def bindScope (sc : Scope) (sym : SymId) (d : DefId) : Scope := (sym, d) :: sc

structure ResAcc where
  nextDef : Nat
  topScope : Scope
  builtinTypes : List SymId
  builtinNames : List SymId
  typeRes : List (SymId × DefId)
  exprRes : List (SymId × DefId)
  errors : List ResolveError
  deriving DecidableEq

def allocDef (acc : ResAcc) : ResAcc × DefId := ({ acc with nextDef := acc.nextDef + 1 }, acc.nextDef)
def symMem (sym : SymId) (xs : List SymId) : Bool := xs.any (fun s => s == sym)

def ResAccInv (acc acc' : ResAcc) : Prop :=
  acc'.topScope = acc.topScope ∧ acc'.builtinTypes = acc.builtinTypes ∧
  acc'.builtinNames = acc.builtinNames ∧ acc.errors.length ≤ acc'.errors.length

theorem ResAccInv.refl (acc : ResAcc) : ResAccInv acc acc := ⟨rfl, rfl, rfl, Nat.le_refl _⟩
theorem ResAccInv.trans {a b c : ResAcc} (h1 : ResAccInv a b) (h2 : ResAccInv b c) :
    ResAccInv a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, Nat.le_trans h1.2.2.2 h2.2.2.2⟩

mutual
  def resolveTypeTree : TyExpr → ResAcc → ResAcc
    | .name sym, acc =>
      match lookupScope acc.topScope sym with
      | some d => { acc with typeRes := (sym, d) :: acc.typeRes }
      | none =>
        if symMem sym acc.builtinTypes then acc
        else { acc with errors := .errUnknownType sym :: acc.errors }
    | .array elem, acc => resolveTypeTree elem acc
    | .tuple elems, acc => resolveTypeList elems acc
    | .orTy alts, acc => resolveTypeList alts acc
    | .andTy parts, acc => resolveTypeList parts acc
    | .notTy inner, acc => resolveTypeTree inner acc
    | .arrow params ret, acc => resolveTypeTree ret (resolveTypeList params acc)

  def resolveTypeList : List TyExpr → ResAcc → ResAcc
    | [], acc => acc
    | t :: ts, acc => resolveTypeList ts (resolveTypeTree t acc)
end

def resolveOptTy : Option TyExpr → ResAcc → ResAcc
  | none, acc => acc
  | some ty, acc => resolveTypeTree ty acc

structure LambdaParam where
  name : SymId
  annTy : Option TyExpr

mutual
  inductive LocalBind where
    | mk (name : SymId) (annTy : Option TyExpr) (value : WalkExpr)

  inductive WalkExpr where
    | lit (v : Int)
    | varRef (sym : SymId)
    | block (binds : List LocalBind) (tail : WalkExpr)
    | lambda (params : List LambdaParam) (retTy : Option TyExpr) (body : WalkExpr)
    | call (callee : WalkExpr) (args : List WalkExpr)
    | methodCall (receiver : WalkExpr) (method : SymId) (args : List WalkExpr) (selected : Bool)
    | ifExpr (cond : WalkExpr) (thn : WalkExpr) (els : WalkExpr)
end

def bindLambdaParams : List LambdaParam → Scope → ResAcc → Scope × ResAcc
  | [], sc, acc => (sc, acc)
  | p :: ps, sc, acc =>
    let (acc2, did) := allocDef (resolveOptTy p.annTy acc)
    bindLambdaParams ps (bindScope sc p.name did) acc2

mutual
  def resolveExpr : WalkExpr → Scope → ResAcc → ResAcc
    | .lit _, _, acc => acc
    | .varRef sym, sc, acc =>
      match lookupScope sc sym with
      | some d => { acc with exprRes := (sym, d) :: acc.exprRes }
      | none =>
        if symMem sym acc.builtinNames then acc
        else { acc with errors := .errUnboundName sym :: acc.errors }
    | .block binds tail, sc, acc =>
      let (scEnd, acc1) := resolveBinds binds sc acc
      resolveExpr tail scEnd acc1
    | .lambda params retTy body, sc, acc =>
      let (bodySc, acc1) := bindLambdaParams params sc acc
      resolveExpr body bodySc (resolveOptTy retTy acc1)
    | .call callee args, sc, acc => resolveExprList args sc (resolveExpr callee sc acc)
    | .methodCall receiver _ args _, sc, acc => resolveExprList args sc (resolveExpr receiver sc acc)
    | .ifExpr cond thn els, sc, acc => resolveExpr els sc (resolveExpr thn sc (resolveExpr cond sc acc))

  def resolveBinds : List LocalBind → Scope → ResAcc → Scope × ResAcc
    | [], sc, acc => (sc, acc)
    | (.mk name annTy val) :: rest, sc, acc =>
      let (acc3, did) := allocDef (resolveOptTy annTy (resolveExpr val sc acc))
      resolveBinds rest (bindScope sc name did) acc3

  def resolveExprList : List WalkExpr → Scope → ResAcc → ResAcc
    | [], _, acc => acc
    | e :: es, sc, acc => resolveExprList es sc (resolveExpr e sc acc)
end

mutual
  /-- Theorem 1 (E26): `resolveTypeTree` preserves top-level tables and never drops errors. -/
  theorem resolveTypeTree_inv : ∀ (ty : TyExpr) (acc : ResAcc),
      ResAccInv acc (resolveTypeTree ty acc)
    | .name sym, acc => by
      unfold resolveTypeTree
      cases lookupScope acc.topScope sym with
      | some _ => exact ResAccInv.refl acc
      | none =>
        cases symMem sym acc.builtinTypes with
        | true => exact ResAccInv.refl acc
        | false => exact ⟨rfl, rfl, rfl, Nat.le_succ _⟩
    | .array elem, acc => resolveTypeTree_inv elem acc
    | .tuple elems, acc => resolveTypeList_inv elems acc
    | .orTy alts, acc => resolveTypeList_inv alts acc
    | .andTy parts, acc => resolveTypeList_inv parts acc
    | .notTy inner, acc => resolveTypeTree_inv inner acc
    | .arrow params ret, acc =>
      ResAccInv.trans (resolveTypeList_inv params acc)
        (resolveTypeTree_inv ret (resolveTypeList params acc))

  theorem resolveTypeList_inv : ∀ (ts : List TyExpr) (acc : ResAcc),
      ResAccInv acc (resolveTypeList ts acc)
    | [], acc => ResAccInv.refl acc
    | t :: ts, acc =>
      ResAccInv.trans (resolveTypeTree_inv t acc) (resolveTypeList_inv ts (resolveTypeTree t acc))
end

/-- Theorem 2 (E26): `resolveOptTy` preserves `ResAccInv`. -/
theorem resolveOptTy_inv (oty : Option TyExpr) (acc : ResAcc) :
    ResAccInv acc (resolveOptTy oty acc) := by
  cases oty with
  | none => exact ResAccInv.refl acc
  | some ty => exact resolveTypeTree_inv ty acc

/-- Theorem 3 (E26): `bindLambdaParams` preserves `ResAccInv` across all parameters. -/
theorem bindLambdaParams_inv (ps : List LambdaParam) (sc : Scope) (acc : ResAcc) :
    ResAccInv acc (bindLambdaParams ps sc acc).2 := by
  induction ps generalizing sc acc with
  | nil => exact ResAccInv.refl acc
  | cons p ps ih =>
    unfold bindLambdaParams
    exact ResAccInv.trans
      (ResAccInv.trans (resolveOptTy_inv p.annTy acc) (ResAccInv.refl _)) (ih _ _)

mutual
  /-- Theorem 4 (E26): `resolveExpr` preserves top-level tables and monotonically accumulates errors. -/
  theorem resolveExpr_inv : ∀ (e : WalkExpr) (sc : Scope) (acc : ResAcc),
      ResAccInv acc (resolveExpr e sc acc)
    | .lit _, _, acc => ResAccInv.refl acc
    | .varRef sym, sc, acc => by
      unfold resolveExpr
      cases lookupScope sc sym with
      | some _ => exact ResAccInv.refl acc
      | none =>
        cases symMem sym acc.builtinNames with
        | true => exact ResAccInv.refl acc
        | false => exact ⟨rfl, rfl, rfl, Nat.le_succ _⟩
    | .block binds tail, sc, acc =>
      let res := resolveBinds binds sc acc
      ResAccInv.trans (resolveBinds_inv binds sc acc) (resolveExpr_inv tail res.1 res.2)
    | .lambda params retTy body, sc, acc =>
      let res := bindLambdaParams params sc acc
      ResAccInv.trans
        (ResAccInv.trans (bindLambdaParams_inv params sc acc) (resolveOptTy_inv retTy res.2))
        (resolveExpr_inv body res.1 (resolveOptTy retTy res.2))
    | .call callee args, sc, acc =>
      ResAccInv.trans (resolveExpr_inv callee sc acc)
        (resolveExprList_inv args sc (resolveExpr callee sc acc))
    | .methodCall receiver _ args _, sc, acc =>
      ResAccInv.trans (resolveExpr_inv receiver sc acc)
        (resolveExprList_inv args sc (resolveExpr receiver sc acc))
    | .ifExpr cond thn els, sc, acc =>
      let acc1 := resolveExpr cond sc acc
      let acc2 := resolveExpr thn sc acc1
      ResAccInv.trans (ResAccInv.trans (resolveExpr_inv cond sc acc) (resolveExpr_inv thn sc acc1))
        (resolveExpr_inv els sc acc2)

  theorem resolveBinds_inv : ∀ (bs : List LocalBind) (sc : Scope) (acc : ResAcc),
      ResAccInv acc (resolveBinds bs sc acc).2
    | [], _, acc => ResAccInv.refl acc
    | (.mk name annTy val) :: rest, sc, acc =>
      let acc1 := resolveExpr val sc acc
      let acc2 := resolveOptTy annTy acc1
      let p := allocDef acc2
      ResAccInv.trans
        (ResAccInv.trans (ResAccInv.trans (resolveExpr_inv val sc acc) (resolveOptTy_inv annTy acc1))
          (ResAccInv.refl _))
        (resolveBinds_inv rest (bindScope sc name p.2) p.1)

  theorem resolveExprList_inv : ∀ (es : List WalkExpr) (sc : Scope) (acc : ResAcc),
      ResAccInv acc (resolveExprList es sc acc)
    | [], _, acc => ResAccInv.refl acc
    | e :: es, sc, acc =>
      ResAccInv.trans (resolveExpr_inv e sc acc) (resolveExprList_inv es sc (resolveExpr e sc acc))
end

/-- Theorem 5 (E26 — Negative): Unknown non-builtin atomic types fail closed with `errUnknownType`. -/
theorem resolveTypeTree_unknown_rejects (sym : SymId) (acc : ResAcc)
    (hTop : lookupScope acc.topScope sym = none) (hBuiltin : symMem sym acc.builtinTypes = false) :
    (resolveTypeTree (.name sym) acc).errors = .errUnknownType sym :: acc.errors := by
  simp [resolveTypeTree, hTop, hBuiltin]

/-- Theorem 6 (E26 — Positive): Known user types in `topScope` resolve with zero new errors. -/
theorem resolveTypeTree_known_user_resolves (sym : SymId) (d : DefId) (acc : ResAcc)
    (hTop : lookupScope acc.topScope sym = some d) :
    (resolveTypeTree (.name sym) acc).errors = acc.errors ∧
    (resolveTypeTree (.name sym) acc).typeRes = (sym, d) :: acc.typeRes := by
  simp [resolveTypeTree, hTop]

/-- Theorem 7 (E26 — Positive): Builtin types are accepted with zero new errors. -/
theorem resolveTypeTree_builtin_accepts (sym : SymId) (acc : ResAcc)
    (hTop : lookupScope acc.topScope sym = none) (hBuiltin : symMem sym acc.builtinTypes = true) :
    resolveTypeTree (.name sym) acc = acc := by
  simp [resolveTypeTree, hTop, hBuiltin]

/-- Theorem 8 (E26 — Negative Compound): Unknown arrow return types fail closed. -/
theorem resolveTypeTree_arrow_ret_unknown_rejects (params : List TyExpr) (sym : SymId)
    (acc : ResAcc) (hTop : lookupScope acc.topScope sym = none)
    (hBuiltin : symMem sym acc.builtinTypes = false) :
    acc.errors.length < (resolveTypeTree (.arrow params (.name sym)) acc).errors.length := by
  unfold resolveTypeTree
  have hinv := resolveTypeList_inv params acc
  have hErr := resolveTypeTree_unknown_rejects sym (resolveTypeList params acc)
    (by rw [hinv.1]; exact hTop) (by rw [hinv.2.1]; exact hBuiltin)
  rw [hErr]; have hle := hinv.2.2.2; simp only [List.length_cons]; omega

/-- Theorem 9 (E26 — Negative Local Binding): Unknown type annotation on a local binding
    is rejected fail-closed. -/
theorem resolveExpr_local_bind_unknown_ty_rejects (x u : SymId) (sc : Scope) (acc : ResAcc)
    (hTop : lookupScope acc.topScope u = none) (hBuiltin : symMem u acc.builtinTypes = false) :
    acc.errors.length <
      (resolveExpr (.block [.mk x (some (.name u)) (.lit 0)] (.varRef x)) sc acc).errors.length := by
  simp [resolveExpr, resolveBinds, resolveOptTy, resolveTypeTree, allocDef,
        bindScope, lookupScope, hTop, hBuiltin]

/-- Theorem 10 (E26 — Negative Self-Reference): Local binding RHS is resolved in pre-binding
    scope, rejecting `x = x` when `x` is unbound in the outer scope. -/
theorem resolveExpr_local_bind_no_self_leak (x : SymId) (sc : Scope) (acc : ResAcc)
    (hNotInSc : lookupScope sc x = none) (hNotBuiltin : symMem x acc.builtinNames = false) :
    acc.errors.length <
      (resolveExpr (.block [.mk x none (.varRef x)] (.lit 0)) sc acc).errors.length := by
  simp [resolveExpr, resolveBinds, resolveOptTy, allocDef, hNotInSc, hNotBuiltin]

/-- Theorem 11 (E26 — Positive Local Binding): A local binding with a known user type resolves
    both its type annotation and tail reference with zero new errors. -/
theorem resolveExpr_local_bind_visible_in_tail (x tySym : SymId) (dTy : DefId)
    (sc : Scope) (acc : ResAcc) (hTop : lookupScope acc.topScope tySym = some dTy) :
    (resolveExpr (.block [.mk x (some (.name tySym)) (.lit 1)] (.varRef x)) sc acc).errors =
      acc.errors ∧
    (resolveExpr (.block [.mk x (some (.name tySym)) (.lit 1)] (.varRef x)) sc acc).exprRes =
      (x, acc.nextDef) :: acc.exprRes := by
  simp [resolveExpr, resolveBinds, resolveOptTy, resolveTypeTree, allocDef,
        bindScope, lookupScope, hTop]

/-- Theorem 12 (E26 — Negative Lambda Param): Unknown parameter type annotation on a lambda
    is rejected fail-closed. -/
theorem resolveExpr_lambda_param_unknown_ty_rejects (p u : SymId) (sc : Scope) (acc : ResAcc)
    (hTop : lookupScope acc.topScope u = none) (hBuiltin : symMem u acc.builtinTypes = false) :
    acc.errors.length <
      (resolveExpr (.lambda [⟨p, some (.name u)⟩] none (.varRef p)) sc acc).errors.length := by
  simp [resolveExpr, bindLambdaParams, resolveOptTy, resolveTypeTree, allocDef,
        bindScope, lookupScope, hTop, hBuiltin]

/-- Theorem 13 (E26 — Negative Lambda Return): Unknown return type annotation on a lambda
    is rejected fail-closed. -/
theorem resolveExpr_lambda_ret_unknown_ty_rejects (p u : SymId) (sc : Scope) (acc : ResAcc)
    (hTop : lookupScope acc.topScope u = none) (hBuiltin : symMem u acc.builtinTypes = false) :
    acc.errors.length <
      (resolveExpr (.lambda [⟨p, none⟩] (some (.name u)) (.varRef p)) sc acc).errors.length := by
  simp [resolveExpr, bindLambdaParams, resolveOptTy, resolveTypeTree, allocDef,
        bindScope, lookupScope, hTop, hBuiltin]

/-- Theorem 14 (E26 — Positive Shadowing): A lambda parameter `x` shadows an outer `(x, dOuter)`
    inside the lambda body while leaving the outer scope intact for sibling arguments. -/
theorem resolveExpr_lambda_shadows_outer_cleanly (x : SymId) (dOuter : DefId)
    (sc : Scope) (acc : ResAcc) :
    let res := resolveExpr (.call (.lambda [⟨x, none⟩] none (.varRef x)) [.varRef x])
      (bindScope sc x dOuter) acc
    res.errors = acc.errors ∧ res.exprRes = (x, dOuter) :: (x, acc.nextDef) :: acc.exprRes := by
  simp [resolveExpr, bindLambdaParams, resolveOptTy, allocDef, resolveExprList, bindScope, lookupScope]

/-- Theorem 15 (E26 — Negative Lambda Body): An unbound free variable `z ≠ p` inside a lambda
    body fails closed with `errUnboundName z`. -/
theorem resolveExpr_lambda_unbound_body_rejects (p z : SymId) (sc : Scope) (acc : ResAcc)
    (hNe : p ≠ z) (hNotInSc : lookupScope sc z = none)
    (hNotBuiltin : symMem z acc.builtinNames = false) :
    (resolveExpr (.lambda [⟨p, none⟩] none (.varRef z)) sc acc).errors =
      .errUnboundName z :: acc.errors := by
  have hbeq : (p == z) = false := beq_false_of_ne hNe
  simp [resolveExpr, bindLambdaParams, resolveOptTy, allocDef, bindScope, lookupScope,
        hbeq, hNotInSc, hNotBuiltin]

/-! ## Part 2: E27 — Default `stage1_driver` Dispatch vs. `--verified-only` -/

inductive FullTarget where
  | x64LinuxElf | arm64LinuxElf | rv64LinuxElf | wasm32Wasip1 | x64MacOsMacho
  deriving DecidableEq

inductive VerifiedCmdKind where | vcmdBuild | vcmdEmitObj deriving DecidableEq
inductive VerifiedCapability where | verifiedAvailable | verifiedUnavailable deriving DecidableEq

def targetVerificationCapability : FullTarget → VerifiedCapability
  | .x64LinuxElf => .verifiedAvailable
  | _ => .verifiedUnavailable

inductive TargetToken where
  | tokImplicit | tokX8664Linux | tokX64 | tokCpu | tokX8664UnknownLinuxGnu
  | tokAarch64 | tokRiscv64 | tokWasm32 | tokMacOsX64 | tokUnknown
  deriving DecidableEq

def parseTargetToken : TargetToken → Option FullTarget
  | .tokImplicit | .tokX8664Linux | .tokX64 | .tokCpu | .tokX8664UnknownLinuxGnu => some .x64LinuxElf
  | .tokAarch64 => some .arm64LinuxElf
  | .tokRiscv64 => some .rv64LinuxElf
  | .tokWasm32 => some .wasm32Wasip1
  | .tokMacOsX64 => some .x64MacOsMacho
  | .tokUnknown => none

structure VerifiedFlagSet where
  verifiedOnly : Bool
  pipelineReport : Bool
  proofReport : Bool
  deriving DecidableEq

def verificationFlagsRequested (fl : VerifiedFlagSet) : Bool :=
  fl.verifiedOnly || fl.pipelineReport || fl.proofReport

inductive VerifiedRoute where | routeVerifiedPipeline | routeStandardCompile deriving DecidableEq
inductive VerifiedGuardError where
  | invalidTarget | unsupportedVerifiedTarget (target : FullTarget)
  deriving DecidableEq

structure VerifiedDispatchPlan where
  cmd : VerifiedCmdKind
  target : FullTarget
  route : VerifiedRoute
  flags : VerifiedFlagSet
  isCanonicalX64EmitObj : Bool
  deriving DecidableEq

def resolveVerifiedDispatch (cmd : VerifiedCmdKind) (tgtTok : TargetToken)
    (fl : VerifiedFlagSet) : Except VerifiedGuardError VerifiedDispatchPlan :=
  match parseTargetToken tgtTok with
  | none => .error .invalidTarget
  | some tgt =>
    if verificationFlagsRequested fl then
      match targetVerificationCapability tgt with
      | .verifiedAvailable =>
        .ok { cmd := cmd, target := tgt, route := .routeVerifiedPipeline, flags := fl,
              isCanonicalX64EmitObj := decide (cmd = .vcmdEmitObj ∧ tgt = .x64LinuxElf) }
      | .verifiedUnavailable => .error (.unsupportedVerifiedTarget tgt)
    else
      .ok { cmd := cmd, target := tgt, route := .routeStandardCompile, flags := fl,
            isCanonicalX64EmitObj := decide (cmd = .vcmdEmitObj ∧ tgt = .x64LinuxElf) }

inductive FrontendOutcome where
  | feVerifiedOk (bytes : Nat) | feUnloweredFallback (reason : Nat) | feHardErr (code : Nat)
  deriving DecidableEq

inductive Stage1Outcome where | s1Ok (bytes : Nat) | s1Err (code : Nat) deriving DecidableEq

inductive DispatchOutcome where
  | okVerified (bytes : Nat) (fallbackCount : Nat) (wroteOutput : Bool)
  | okStage1Fallback (bytes : Nat) (reason : Nat) (fallbackCount : Nat) (wroteOutput : Bool)
  | errGuard (err : VerifiedGuardError) (wroteOutput : Bool)
  | errFrontend (code : Nat) (wroteOutput : Bool)
  | errVerifiedOnlyRejected (reason : Nat) (fallbackCount : Nat) (wroteOutput : Bool)
  | errStage1Backend (code : Nat) (wroteOutput : Bool)
  deriving DecidableEq

def outcomeWroteOutput : DispatchOutcome → Bool
  | .okVerified _ _ w | .okStage1Fallback _ _ _ w | .errGuard _ w
  | .errFrontend _ w | .errVerifiedOnlyRejected _ _ w | .errStage1Backend _ w => w

def outcomeIsError : DispatchOutcome → Bool
  | .okVerified _ _ _ | .okStage1Fallback _ _ _ _ => false
  | .errGuard _ _ | .errFrontend _ _ | .errVerifiedOnlyRejected _ _ _ | .errStage1Backend _ _ => true

def dispatchCompiler (cmd : VerifiedCmdKind) (tgtTok : TargetToken) (fl : VerifiedFlagSet)
    (fe : FrontendOutcome) (s1 : Stage1Outcome) : DispatchOutcome :=
  match resolveVerifiedDispatch cmd tgtTok fl with
  | .error ge => .errGuard ge false
  | .ok plan =>
    match fe with
    | .feHardErr code => .errFrontend code false
    | .feVerifiedOk bytes => .okVerified bytes 0 true
    | .feUnloweredFallback reason =>
      if plan.flags.verifiedOnly then .errVerifiedOnlyRejected reason 1 false
      else match s1 with
        | .s1Ok bytes => .okStage1Fallback bytes reason 1 true
        | .s1Err code => .errStage1Backend code false

def isX64Alias : TargetToken → Prop
  | .tokImplicit | .tokX8664Linux | .tokX64 | .tokCpu | .tokX8664UnknownLinuxGnu => True
  | _ => False

/-- Theorem 16 (E27 — Alias Equivalence): Implicit default x64 and every explicit x64 alias
    yield identical dispatch plans and identical compiler outcomes. -/
theorem implicit_and_explicit_x64_aliases_equiv (cmd : VerifiedCmdKind) (tok : TargetToken)
    (hAlias : isX64Alias tok) (fl : VerifiedFlagSet)
    (fe : FrontendOutcome) (s1 : Stage1Outcome) :
    resolveVerifiedDispatch cmd tok fl = resolveVerifiedDispatch cmd .tokImplicit fl ∧
    dispatchCompiler cmd tok fl fe s1 = dispatchCompiler cmd .tokImplicit fl fe s1 := by
  cases tok <;> simp [isX64Alias] at hAlias
  all_goals simp [resolveVerifiedDispatch, dispatchCompiler, parseTargetToken]

/-- Theorem 17 (E27 — Negative Guard): Verification flags on any non-x64 target fail closed
    BEFORE compilation or output write (`wroteOutput = false`). -/
theorem verified_flags_unsupported_target_fails_closed (cmd : VerifiedCmdKind)
    (tok : TargetToken) (t : FullTarget) (fl : VerifiedFlagSet)
    (fe : FrontendOutcome) (s1 : Stage1Outcome)
    (hParse : parseTargetToken tok = some t) (hNe : t ≠ .x64LinuxElf)
    (hReq : verificationFlagsRequested fl = true) :
    dispatchCompiler cmd tok fl fe s1 = .errGuard (.unsupportedVerifiedTarget t) false := by
  have hCap : targetVerificationCapability t = .verifiedUnavailable := by
    cases t with
    | x64LinuxElf => exact absurd rfl hNe
    | arm64LinuxElf | rv64LinuxElf | wasm32Wasip1 | x64MacOsMacho => rfl
  simp [dispatchCompiler, resolveVerifiedDispatch, hParse, hReq, hCap]

/-- Theorem 18 (E27 — Negative `--verified-only`): Unlowered constructs under `--verified-only`
    fail closed with `.errVerifiedOnlyRejected`, never invoking `stage1_driver`. -/
theorem verified_only_rejects_unlowered_fallback (cmd : VerifiedCmdKind) (tok : TargetToken)
    (hAlias : isX64Alias tok) (fl : VerifiedFlagSet) (reason : Nat) (s1 : Stage1Outcome)
    (hVo : fl.verifiedOnly = true) :
    dispatchCompiler cmd tok fl (.feUnloweredFallback reason) s1 =
      .errVerifiedOnlyRejected reason 1 false := by
  have hParse : parseTargetToken tok = some .x64LinuxElf := by
    cases tok <;> simp [isX64Alias] at hAlias <;> rfl
  have hReq : verificationFlagsRequested fl = true := by simp [verificationFlagsRequested, hVo]
  simp [dispatchCompiler, resolveVerifiedDispatch, hParse, hReq, targetVerificationCapability, hVo]

/-- Theorem 19 (E27 — Positive Default Mode): With `verifiedOnly = false`, unlowered constructs
    dispatch to `stage1_driver` and record `fallbackCount = 1`. -/
theorem default_mode_dispatches_stage1_with_ledger (cmd : VerifiedCmdKind) (tok : TargetToken)
    (hAlias : isX64Alias tok) (fl : VerifiedFlagSet) (reason bytes : Nat)
    (hVo : fl.verifiedOnly = false) :
    dispatchCompiler cmd tok fl (.feUnloweredFallback reason) (.s1Ok bytes) =
      .okStage1Fallback bytes reason 1 true := by
  have hParse : parseTargetToken tok = some .x64LinuxElf := by
    cases tok <;> simp [isX64Alias] at hAlias <;> rfl
  cases hReq : verificationFlagsRequested fl <;>
    simp [dispatchCompiler, resolveVerifiedDispatch, hParse, hReq, targetVerificationCapability, hVo]

/-- Theorem 20 (E27 — Negative Hard Error): Hard frontend errors NEVER fall back to
    `stage1_driver` in either default or `--verified-only` mode. -/
theorem hard_frontend_error_never_falls_back (cmd : VerifiedCmdKind) (tok : TargetToken)
    (hAlias : isX64Alias tok) (fl : VerifiedFlagSet) (code : Nat) (s1 : Stage1Outcome) :
    dispatchCompiler cmd tok fl (.feHardErr code) s1 = .errFrontend code false := by
  have hParse : parseTargetToken tok = some .x64LinuxElf := by
    cases tok <;> simp [isX64Alias] at hAlias <;> rfl
  cases hReq : verificationFlagsRequested fl <;>
    simp [dispatchCompiler, resolveVerifiedDispatch, hParse, hReq, targetVerificationCapability]

/-- Theorem 21 (E27 — Positive Verified Success): Verified frontend success produces
    `.okVerified bytes 0 true` with zero fallback in both modes. -/
theorem verified_ok_zero_fallback_both_modes (cmd : VerifiedCmdKind) (tok : TargetToken)
    (hAlias : isX64Alias tok) (fl : VerifiedFlagSet) (bytes : Nat) (s1 : Stage1Outcome) :
    dispatchCompiler cmd tok fl (.feVerifiedOk bytes) s1 = .okVerified bytes 0 true := by
  have hParse : parseTargetToken tok = some .x64LinuxElf := by
    cases tok <;> simp [isX64Alias] at hAlias <;> rfl
  cases hReq : verificationFlagsRequested fl <;>
    simp [dispatchCompiler, resolveVerifiedDispatch, hParse, hReq, targetVerificationCapability]

/-- Theorem 22 (E27 — Universal `--verified-only` Safety): Under `verifiedOnly = true`,
    `dispatchCompiler` can NEVER return `.okStage1Fallback`. -/
theorem verified_only_never_returns_stage1_fallback (cmd : VerifiedCmdKind) (tok : TargetToken)
    (fl : VerifiedFlagSet) (fe : FrontendOutcome) (s1 : Stage1Outcome)
    (hVo : fl.verifiedOnly = true) (b r fc : Nat) (w : Bool) :
    dispatchCompiler cmd tok fl fe s1 ≠ .okStage1Fallback b r fc w := by
  unfold dispatchCompiler
  cases hRes : resolveVerifiedDispatch cmd tok fl with
  | error _ => simp
  | ok plan =>
    have hPlanVo : plan.flags.verifiedOnly = true := by
      unfold resolveVerifiedDispatch at hRes
      cases hP : parseTargetToken tok with
      | none => simp [hP] at hRes
      | some tgt =>
        simp only [hP] at hRes
        by_cases hR : verificationFlagsRequested fl = true
        · simp only [hR, ↓reduceIte] at hRes
          cases hC : targetVerificationCapability tgt with
          | verifiedUnavailable => simp [hC] at hRes
          | verifiedAvailable =>
            simp only [hC, Except.ok.injEq] at hRes; rw [← hRes]; exact hVo
        · simp [verificationFlagsRequested, hVo] at hR
    cases fe <;> simp [hPlanVo]

/-- Theorem 23 (E27 — Zero Output on Error): Every error outcome has `outcomeWroteOutput = false`. -/
theorem error_outcomes_never_write_output (cmd : VerifiedCmdKind) (tok : TargetToken)
    (fl : VerifiedFlagSet) (fe : FrontendOutcome) (s1 : Stage1Outcome)
    (hErr : outcomeIsError (dispatchCompiler cmd tok fl fe s1) = true) :
    outcomeWroteOutput (dispatchCompiler cmd tok fl fe s1) = false := by
  unfold dispatchCompiler at hErr ⊢
  cases hRes : resolveVerifiedDispatch cmd tok fl with
  | error _ => simp [outcomeWroteOutput]
  | ok plan =>
    simp only [hRes] at hErr ⊢
    cases fe with
    | feHardErr _ => rfl
    | feVerifiedOk _ => simp [outcomeIsError] at hErr
    | feUnloweredFallback _ =>
      cases hVo : plan.flags.verifiedOnly with
      | true => simp [outcomeWroteOutput]
      | false =>
        simp only [hVo, Bool.false_eq_true, ↓reduceIte] at hErr ⊢
        cases s1 with
        | s1Ok _ => simp [outcomeIsError] at hErr
        | s1Err _ => rfl

/-! ## Part 3: E28 — Strict Worklist Step Bound & Unselected Method Calls -/

mutual
  def exprNodes : WalkExpr → Nat
    | .lit _ | .varRef _ => 1
    | .block binds tail => 1 + bindListNodes binds + exprNodes tail
    | .lambda _ _ body => 1 + exprNodes body
    | .call callee args => 1 + exprNodes callee + exprListNodes args
    | .methodCall receiver _ args _ => 1 + exprNodes receiver + exprListNodes args
    | .ifExpr cond thn els => 1 + exprNodes cond + exprNodes thn + exprNodes els

  def bindListNodes : List LocalBind → Nat
    | [] => 0
    | (.mk _ _ val) :: rest => exprNodes val + bindListNodes rest

  def exprListNodes : List WalkExpr → Nat
    | [] => 0
    | e :: es => exprNodes e + exprListNodes es
end

def bindValues : List LocalBind → List WalkExpr
  | [] => []
  | (.mk _ _ val) :: rest => val :: bindValues rest

def directChildren : WalkExpr → List WalkExpr
  | .lit _ | .varRef _ => []
  | .block binds tail => bindValues binds ++ [tail]
  | .lambda _ _ body => [body]
  | .call callee args => callee :: args
  | .methodCall receiver _ args _ => receiver :: args
  | .ifExpr cond thn els => [cond, thn, els]

def wlMeasure : List WalkExpr → Nat
  | [] => 0
  | e :: es => exprNodes e + wlMeasure es

def worklistStep : List WalkExpr → Option (List WalkExpr)
  | [] => none
  | e :: rest => some (directChildren e ++ rest)

inductive WorklistResult where
  | done (stepsUsed : Nat)
  | stepBoundExceeded (remaining : List WalkExpr)

def runBoundedWorklist : Nat → List WalkExpr → WorklistResult
  | 0, [] => .done 0
  | 0, wl@(_ :: _) => .stepBoundExceeded wl
  | fuel + 1, wl =>
    match worklistStep wl with
    | none => .done 0
    | some wl' =>
      match runBoundedWorklist fuel wl' with
      | .done k => .done (k + 1)
      | .stepBoundExceeded rem => .stepBoundExceeded rem

/-- Buggy E28 worklist step that re-enqueues an unselected `#methodCall` (`selected = false`). -/
def buggyWorklistStep : List WalkExpr → Option (List WalkExpr)
  | [] => none
  | (.methodCall recv m args false) :: rest => some ((.methodCall recv m args false) :: rest)
  | e :: rest => some (directChildren e ++ rest)

def runBuggyWorklist : Nat → List WalkExpr → WorklistResult
  | 0, [] => .done 0
  | 0, wl@(_ :: _) => .stepBoundExceeded wl
  | fuel + 1, wl =>
    match buggyWorklistStep wl with
    | none => .done 0
    | some wl' =>
      match runBuggyWorklist fuel wl' with
      | .done k => .done (k + 1)
      | .stepBoundExceeded rem => .stepBoundExceeded rem

/-- Theorem 24 (E28): Every `WalkExpr` has strictly positive node count (`1 ≤ exprNodes e`). -/
theorem exprNodes_pos (e : WalkExpr) : 1 ≤ exprNodes e := by
  cases e <;> simp [exprNodes] <;> omega

/-- Theorem 25 (E28): `wlMeasure` is additive over list concatenation. -/
theorem wlMeasure_append (xs ys : List WalkExpr) :
    wlMeasure (xs ++ ys) = wlMeasure xs + wlMeasure ys := by
  induction xs with
  | nil => simp [wlMeasure]
  | cons x xs ih => simp [wlMeasure, ih, Nat.add_assoc]

theorem wlMeasure_eq_exprListNodes (es : List WalkExpr) : wlMeasure es = exprListNodes es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [wlMeasure, exprListNodes, ih]

theorem wlMeasure_bindValues (bs : List LocalBind) : wlMeasure (bindValues bs) = bindListNodes bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b with | mk _ _ val => simp [bindValues, wlMeasure, bindListNodes, ih]

/-- Theorem 26 (E28 — Exact Structural Measure Identity): For every `WalkExpr` (including
    unselected `#methodCall`), `wlMeasure (directChildren e) + 1 = exprNodes e`. -/
theorem directChildren_measure_exact (e : WalkExpr) :
    wlMeasure (directChildren e) + 1 = exprNodes e := by
  cases e with
  | lit _ | varRef _ => simp [directChildren, wlMeasure, exprNodes]
  | block binds tail =>
    simp [directChildren, wlMeasure_append, wlMeasure_bindValues, wlMeasure, exprNodes]; omega
  | lambda _ _ body => simp [directChildren, wlMeasure, exprNodes]; omega
  | call callee args => simp [directChildren, wlMeasure_eq_exprListNodes, exprListNodes, exprNodes]; omega
  | methodCall receiver _ args _ =>
    simp [directChildren, wlMeasure_eq_exprListNodes, exprListNodes, exprNodes]; omega
  | ifExpr cond thn els => simp [directChildren, wlMeasure, exprNodes]; omega

/-- Theorem 27 (E28 — Strict Per-Step Measure Decrease): Every `worklistStep` reduces
    `wlMeasure` by exactly 1. -/
theorem worklistStep_strict_decrease {wl wl' : List WalkExpr}
    (hStep : worklistStep wl = some wl') : wlMeasure wl' + 1 = wlMeasure wl := by
  cases wl with
  | nil => simp [worklistStep] at hStep
  | cons e rest =>
    simp only [worklistStep, Option.some.injEq] at hStep; subst hStep
    rw [wlMeasure_append, wlMeasure]; have hChild := directChildren_measure_exact e; omega

/-- Theorem 28 (E28 — Unselected Method Call Progress): Popping an unselected `#methodCall`
    enqueues only `recv :: args` and strictly decreases `wlMeasure` by 1. -/
theorem unselected_methodCall_step_decreases (recv : WalkExpr) (m : SymId)
    (args rest : List WalkExpr) :
    worklistStep (.methodCall recv m args false :: rest) = some (recv :: args ++ rest) ∧
    wlMeasure (recv :: args ++ rest) + 1 = wlMeasure (.methodCall recv m args false :: rest) :=
  ⟨rfl, worklistStep_strict_decrease (wl := .methodCall recv m args false :: rest) rfl⟩

/-- Theorem 29 (E28 — Exact Bounded Termination): Whenever `fuel ≥ wlMeasure wl`,
    `runBoundedWorklist fuel wl` terminates cleanly in exactly `wlMeasure wl` steps. -/
theorem bounded_worklist_terminates_exact (fuel : Nat) (wl : List WalkExpr)
    (hFuel : wlMeasure wl ≤ fuel) :
    runBoundedWorklist fuel wl = .done (wlMeasure wl) := by
  induction fuel generalizing wl with
  | zero =>
    cases wl with
    | nil => rfl
    | cons e rest => have hpos := exprNodes_pos e; simp only [wlMeasure] at hFuel; omega
  | succ fuel ih =>
    cases wl with
    | nil => simp [runBoundedWorklist, worklistStep, wlMeasure]
    | cons e rest =>
      have hDec : wlMeasure (directChildren e ++ rest) + 1 = wlMeasure (e :: rest) :=
        worklistStep_strict_decrease (wl := e :: rest) rfl
      have hRec := ih (directChildren e ++ rest) (by omega)
      simp only [runBoundedWorklist, worklistStep, hRec]
      exact congrArg WorklistResult.done hDec

/-- Theorem 30 (E28 — Root Termination): Starting from `[root]`, any `fuel ≥ exprNodes root`
    guarantees termination in exactly `exprNodes root` steps. -/
theorem bounded_worklist_from_root_terminates (root : WalkExpr) (fuel : Nat)
    (hFuel : exprNodes root ≤ fuel) :
    runBoundedWorklist fuel [root] = .done (exprNodes root) := by
  have hm : wlMeasure [root] = exprNodes root := by simp [wlMeasure]
  rw [← hm]; exact bounded_worklist_terminates_exact fuel [root] (by omega)

/-- Theorem 31 (E28 — Unselected Method Call Root Termination): Any unselected `#methodCall`
    terminates in `1 + exprNodes recv + exprListNodes args` steps under any sufficient bound. -/
theorem bounded_worklist_unselected_methodCall_terminates (recv : WalkExpr) (m : SymId)
    (args : List WalkExpr) (fuel : Nat)
    (hFuel : 1 + exprNodes recv + exprListNodes args ≤ fuel) :
    runBoundedWorklist fuel [.methodCall recv m args false] =
      .done (1 + exprNodes recv + exprListNodes args) := by
  have hN : exprNodes (.methodCall recv m args false) = 1 + exprNodes recv + exprListNodes args := rfl
  rw [← hN]; exact bounded_worklist_from_root_terminates (.methodCall recv m args false) fuel (by omega)

/-- Theorem 32 (E28 — Negative Strict Step Bound): If `fuel < wlMeasure wl`, the bounded
    worklist fails closed with `.stepBoundExceeded rem` (`rem ≠ []`). -/
theorem bounded_worklist_insufficient_fuel_fails_closed (fuel : Nat) (wl : List WalkExpr)
    (hLow : fuel < wlMeasure wl) :
    ∃ rem, rem ≠ [] ∧ runBoundedWorklist fuel wl = .stepBoundExceeded rem := by
  induction fuel generalizing wl with
  | zero =>
    cases wl with
    | nil => simp [wlMeasure] at hLow
    | cons e rest => exact ⟨e :: rest, List.cons_ne_nil e rest, rfl⟩
  | succ fuel ih =>
    cases wl with
    | nil => simp [wlMeasure] at hLow
    | cons e rest =>
      have hDec : wlMeasure (directChildren e ++ rest) + 1 = wlMeasure (e :: rest) :=
        worklistStep_strict_decrease (wl := e :: rest) rfl
      obtain ⟨rem, hNe, hRec⟩ := ih (directChildren e ++ rest) (by omega)
      exact ⟨rem, hNe, by simp [runBoundedWorklist, worklistStep, hRec]⟩

/-- Theorem 33 (E28 — Negative Divergence Counterexample): Re-enqueuing an unselected
    `#methodCall` exhausts EVERY finite `fuel : Nat` with `.stepBoundExceeded`. -/
theorem buggy_unselected_methodCall_diverges_every_fuel (fuel : Nat)
    (recv : WalkExpr) (m : SymId) (args : List WalkExpr) :
    runBuggyWorklist fuel [.methodCall recv m args false] =
      .stepBoundExceeded [.methodCall recv m args false] := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => simp [runBuggyWorklist, buggyWorklistStep, ih]

inductive GraphWorklistResult (α : Type) where
  | done (stepsUsed : Nat) | stepBoundExceeded (state : α)
  deriving DecidableEq

def runBoundedGraphWorklist {α : Type} : Nat → (α → Option α) → α → GraphWorklistResult α
  | 0, step, s => match step s with | none => .done 0 | some _ => .stepBoundExceeded s
  | fuel + 1, step, s =>
    match step s with
    | none => .done 0
    | some s' =>
      match runBoundedGraphWorklist fuel step s' with
      | .done k => .done (k + 1)
      | .stepBoundExceeded st => .stepBoundExceeded st

/-- Theorem 34 (E28 — Universal Step-Bound Guarantee): Any transition system `step` (including
    cyclic arenas) under `maxSteps` terminates in `k ≤ maxSteps` or fails closed. -/
theorem bounded_graph_worklist_always_bounded {α : Type} (maxSteps : Nat)
    (step : α → Option α) (s : α) :
    (∃ k, k ≤ maxSteps ∧ runBoundedGraphWorklist maxSteps step s = .done k) ∨
    (∃ st, runBoundedGraphWorklist maxSteps step s = .stepBoundExceeded st) := by
  induction maxSteps generalizing s with
  | zero =>
    cases h : step s with
    | none => exact Or.inl ⟨0, Nat.le_refl 0, by simp [runBoundedGraphWorklist, h]⟩
    | some _ => exact Or.inr ⟨s, by simp [runBoundedGraphWorklist, h]⟩
  | succ fuel ih =>
    cases h : step s with
    | none => exact Or.inl ⟨0, Nat.zero_le _, by simp [runBoundedGraphWorklist, h]⟩
    | some s' =>
      rcases ih s' with ⟨k, hk, hDone⟩ | ⟨st, hExc⟩
      · exact Or.inl ⟨k + 1, Nat.succ_le_succ hk, by simp [runBoundedGraphWorklist, h, hDone]⟩
      · exact Or.inr ⟨st, by simp [runBoundedGraphWorklist, h, hExc]⟩

/-! ## Part 4: End-to-End E26 + E27 + E28 Complete-Compiler Soundness -/

def frontendFromResolve (resAcc : ResAcc) (postResolveOutcome : FrontendOutcome) :
    FrontendOutcome :=
  if resAcc.errors.isEmpty then postResolveOutcome else .feHardErr resAcc.errors.length

/-- Theorem 35 (E26 + E27 + E28 End-to-End Positive Soundness): Cleanly resolved expressions
    terminate in `exprNodes root` steps and dispatch identically across all x64 aliases under
    `--verified-only` with zero `stage1_driver` fallback. -/
theorem e26_e27_e28_end_to_end_verified_only_soundness
    (root : WalkExpr) (sc : Scope) (acc : ResAcc) (cmd : VerifiedCmdKind)
    (tok : TargetToken) (hAlias : isX64Alias tok) (fl : VerifiedFlagSet)
    (hVo : fl.verifiedOnly = true) (bytes : Nat) (s1 : Stage1Outcome)
    (hResOk : (resolveExpr root sc acc).errors = []) :
    let fe := frontendFromResolve (resolveExpr root sc acc) (.feVerifiedOk bytes)
    runBoundedWorklist (exprNodes root) [root] = .done (exprNodes root) ∧
    dispatchCompiler cmd tok fl fe s1 = .okVerified bytes 0 true ∧
    dispatchCompiler cmd tok fl fe s1 = dispatchCompiler cmd .tokImplicit fl fe s1 := by
  have hTerm := bounded_worklist_from_root_terminates root (exprNodes root) (Nat.le_refl _)
  have hFe : frontendFromResolve (resolveExpr root sc acc) (.feVerifiedOk bytes) =
      .feVerifiedOk bytes := by simp [frontendFromResolve, hResOk]
  have hDisp := verified_ok_zero_fallback_both_modes cmd tok hAlias fl bytes s1
  have hEquiv := (implicit_and_explicit_x64_aliases_equiv cmd tok hAlias fl (.feVerifiedOk bytes) s1).2
  have _ := hVo
  exact ⟨hTerm, by rw [hFe]; exact hDisp, by rw [hFe]; exact hEquiv⟩

/-- Theorem 36 (E26 + E27 + E28 End-to-End Negative Soundness): Unknown types detected by
    `pipeline_bridge_walk` still terminate in `exprNodes root` steps and force fail-closed
    `.errFrontend` with `wroteOutput = false` in BOTH default and `--verified-only` modes. -/
theorem e26_e27_e28_unknown_type_blocks_stage1_fallback
    (root : WalkExpr) (sc : Scope) (acc : ResAcc) (cmd : VerifiedCmdKind)
    (tok : TargetToken) (hAlias : isX64Alias tok) (fl : VerifiedFlagSet)
    (postOutcome : FrontendOutcome) (s1 : Stage1Outcome)
    (hResErr : acc.errors.length < (resolveExpr root sc acc).errors.length) :
    let resAcc := resolveExpr root sc acc
    let fe := frontendFromResolve resAcc postOutcome
    runBoundedWorklist (exprNodes root) [root] = .done (exprNodes root) ∧
    dispatchCompiler cmd tok fl fe s1 = .errFrontend resAcc.errors.length false ∧
    outcomeWroteOutput (dispatchCompiler cmd tok fl fe s1) = false := by
  have hTerm := bounded_worklist_from_root_terminates root (exprNodes root) (Nat.le_refl _)
  have hNonEmpty : (resolveExpr root sc acc).errors.isEmpty = false := by
    cases hE : (resolveExpr root sc acc).errors with
    | nil => simp [hE] at hResErr
    | cons _ _ => rfl
  have hFe : frontendFromResolve (resolveExpr root sc acc) postOutcome =
      .feHardErr (resolveExpr root sc acc).errors.length := by
    simp [frontendFromResolve, hNonEmpty]
  have hDisp := hard_frontend_error_never_falls_back cmd tok hAlias fl
    (resolveExpr root sc acc).errors.length s1
  refine ⟨hTerm, ?_, ?_⟩
  · rw [hFe]; exact hDisp
  · rw [hFe, hDisp]; rfl

end ZedcFullBridgeResolveWorklistTermSound
