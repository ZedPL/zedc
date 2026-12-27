/-
  Zero-Trust Lean 4 Proof of `ElseHandle` Handler Parameter Indexing (`skip(1)`)
  in `ssa_theta_fast_loop` & `const_map_lower`.

  Matches:
  - `zed/selfhost/codegen/ssa_theta_fast_loop.zed` (models former scan_body_for_fast_arrays,
    record_param_aliases on NodeKind::ElseHandle body vs handler/default arms; helpers refactored)
  - `zed/selfhost/opt/const_map_lower_resolve.zed` (`resolve_const_map_bounded`) & `zed/selfhost/opt/const_map_lower.zed`
  - `zed/selfhost/opt/const_map_lower_key.zed` (`child_capture_regions` returning
    `param_skip = 0` for `body` and `param_skip = 1` for `arms`/`default_arm`)
  - `zed/selfhost/opt/const_map_lower_dead.zed` (`detach_dead_const_map_captures`) & `zed/selfhost/opt/const_map_lower_emit.zed`

  Check with:
    lake env lean --trust=0 -DwarningAsError=true verify/lean/ZedVerify/SsaThetaElseHandleSound.lean

  All proofs use Lean 4 core only and introduce zero `sorry` and zero custom axioms.
-/

namespace ZedVerify.SsaThetaElseHandleSound

/-! ## 1. Typed SSA Values, Environments, and `ElseHandle` Region Model -/

abbrev ValId := Nat

/-- Abstract ZIR value types distinguishing atom payloads, integers, arrays, maps, and unit. -/
inductive ZirTy where
  | tyUnit
  | tyInt
  | tyAtom
  | tyArray
  | tyMap
  deriving DecidableEq, Repr

/-- Abstract runtime values corresponding to `ZirTy`. -/
inductive Val where
  | vUnit
  | vInt (n : Int)
  | vAtom (tag : Nat) (payload : Int)
  | vArray (id : Nat)
  | vMap (id : Nat)
  deriving DecidableEq, Repr

/-- Runtime type tag of a value. -/
def valTy : Val -> ZirTy
  | .vUnit => .tyUnit
  | .vInt _ => .tyInt
  | .vAtom _ _ => .tyAtom
  | .vArray _ => .tyArray
  | .vMap _ => .tyMap

abbrev Env := ValId -> Val
abbrev TyEnv := ValId -> ZirTy
abbrev AliasMap := ValId -> ValId

/-- Functional environment update. -/
def envSet (env : Env) (x : ValId) (v : Val) : Env :=
  fun y => if y = x then v else env y

/-- Functional type-environment update. -/
def tySet (ty : TyEnv) (x : ValId) (t : ZirTy) : TyEnv :=
  fun y => if y = x then t else ty y

/-- Functional alias-map update. -/
def aliasSet (a : AliasMap) (x : ValId) (src : ValId) : AliasMap :=
  fun y => if y = x then src else a y

/-- Well-typedness of a runtime environment against a static type environment. -/
def EnvWellTyped (env : Env) (ty : TyEnv) : Prop :=
  forall x, valTy (env x) = ty x

/-- Bind a list of `(param, outerInput)` pairs from `srcEnv` into `baseEnv`. -/
def bindPairs (baseEnv srcEnv : Env) : List ValId -> List ValId -> Env
  | p :: ps, v :: vs => bindPairs (envSet baseEnv p (srcEnv v)) srcEnv ps vs
  | _, _ => baseEnv

/-- Type-level counterpart of `bindPairs`. -/
def bindPairsTy (baseTy srcTy : TyEnv) : List ValId -> List ValId -> TyEnv
  | p :: ps, v :: vs => bindPairsTy (tySet baseTy p (srcTy v)) srcTy ps vs
  | _, _ => baseTy

/-- Record SSA aliases `p -> src` in an `AliasMap` (modeling `record_param_aliases`). -/
def recordAliases (a : AliasMap) : List ValId -> List ValId -> AliasMap
  | p :: ps, v :: vs => recordAliases (aliasSet a p v) ps vs
  | _, _ => a

/-- Which child region of an `ElseHandle` node a `RegionParam` belongs to. -/
inductive ElseChild where
  | body
  | handler (armIdx : Nat)
  | defaultArm
  deriving DecidableEq, Repr

/-- Parameter skip offset matching `const_map_key::child_capture_regions`. -/
def elseParamSkip : ElseChild -> Nat
  | .body => 0
  | .handler _ => 1
  | .defaultArm => 1

/-- Origin lookup for a `RegionParam(child, paramIdx)` under `skip(1)` semantics
    (matching `zed/selfhost/opt/const_map_lower.zed`). -/
def resolveElseParamOrigin (inputs : List ValId) (child : ElseChild) (paramIdx : Nat) :
    Option ValId :=
  match child with
  | .body => inputs[paramIdx]?
  | .handler _ | .defaultArm =>
      match paramIdx with
      | 0 => none
      | k + 1 => inputs[k]?

/-- Buggy origin lookup that omits `skip(1)` (aliases `handler_params[0]` with `inputs[0]`). -/
def buggyResolveElseParamOrigin (inputs : List ValId) (_child : ElseChild) (paramIdx : Nat) :
    Option ValId :=
  inputs[paramIdx]?

/-- A handler/default arm region: `atomParam` is `handler_params[0]`,
    `capParams` are `handler_params[1..]`. -/
structure HandlerRegion where
  atomParam : ValId
  capParams : List ValId
  deriving DecidableEq, Repr

/-- Full parameter list `handler_params = atomParam :: capParams`. -/
def HandlerRegion.allParams (h : HandlerRegion) : List ValId :=
  h.atomParam :: h.capParams

/-- An `ElseHandle` node with outer captured `inputs`, `bodyParams`, and `handlers`. -/
structure ElseHandleNode where
  inputs : List ValId
  bodyParams : List ValId
  handlers : List HandlerRegion
  deriving DecidableEq, Repr

/-- Well-formedness of an `ElseHandle` node:
    - `bodyParams.length = inputs.length` and `bodyParams.Nodup`
    - Every handler has `capParams.length = inputs.length` and `(atomParam :: capParams).Nodup`. -/
def ElseHandleWF (n : ElseHandleNode) : Prop :=
  n.bodyParams.length = n.inputs.length ∧
  n.bodyParams.Nodup ∧
  forall h, h ∈ n.handlers ->
    h.capParams.length = n.inputs.length ∧
    h.allParams.Nodup

/-- Exact operational binding of a `HandlerRegion` on intercepted `atomVal` and outer `env`:
    `handler_params[0] := atomVal`, `handler_params[1 + i] := env (inputs[i])`. -/
def bindHandlerEnv (env : Env) (inputs : List ValId) (h : HandlerRegion) (atomVal : Val) : Env :=
  bindPairs (envSet env h.atomParam atomVal) env h.capParams inputs

/-- Exact type-environment binding of a `HandlerRegion` on intercepted `atomTy` and outer `ty`. -/
def bindHandlerTy (ty : TyEnv) (inputs : List ValId) (h : HandlerRegion) (atomTy : ZirTy) : TyEnv :=
  bindPairsTy (tySet ty h.atomParam atomTy) ty h.capParams inputs

/-- Exact operational binding of the `ElseHandle` body region (`skip = 0`). -/
def bindBodyEnv (env : Env) (n : ElseHandleNode) : Env :=
  bindPairs env env n.bodyParams n.inputs

/-- Correct `skip(1)` SSA alias registration for a handler region. -/
def recordHandlerAliasesSkip1 (a : AliasMap) (inputs : List ValId) (h : HandlerRegion) : AliasMap :=
  recordAliases a h.capParams inputs

/-- Buggy `skip(0)` SSA alias registration for a handler region (omits `skip(1)`). -/
def buggyRecordHandlerAliases (a : AliasMap) (inputs : List ValId) (h : HandlerRegion) : AliasMap :=
  recordAliases a h.allParams inputs

/-- Simple region expression language for proving exact SSA substitution and
    dead-capture detachment semantic equivalence. -/
inductive RegionExpr where
  | var (x : ValId)
  | litInt (k : Int)
  | litUnit
  | add (e1 e2 : RegionExpr)
  | atomPayload (e : RegionExpr)
  deriving DecidableEq, Repr

/-- Operational evaluation of `RegionExpr` under `env`. -/
def evalExpr (env : Env) : RegionExpr -> Val
  | .var x => env x
  | .litInt k => .vInt k
  | .litUnit => .vUnit
  | .add e1 e2 =>
      match evalExpr env e1, evalExpr env e2 with
      | .vInt a, .vInt b => .vInt (a + b)
      | _, _ => .vUnit
  | .atomPayload e =>
      match evalExpr env e with
      | .vAtom _ p => .vInt p
      | _ => .vUnit

/-- SSA alias substitution on `RegionExpr`. -/
def substExpr (a : AliasMap) : RegionExpr -> RegionExpr
  | .var x => .var (a x)
  | .litInt k => .litInt k
  | .litUnit => .litUnit
  | .add e1 e2 => .add (substExpr a e1) (substExpr a e2)
  | .atomPayload e => .atomPayload (substExpr a e)

/-- Set of `ValId`s referenced by a `RegionExpr`. -/
def exprUses : RegionExpr -> List ValId
  | .var x => [x]
  | .litInt _ => []
  | .litUnit => []
  | .add e1 e2 => exprUses e1 ++ exprUses e2
  | .atomPayload e => exprUses e

/-- Whether a capture slot `c` is live in a handler region given `used` parameter ids.
    Under `skip(1)`, capture `c` corresponds to `h.allParams[1 + c]? = h.capParams[c]?`. -/
def captureLiveInHandler (used : ValId -> Bool) (h : HandlerRegion) (c : Nat) : Bool :=
  match h.allParams[1 + c]? with
  | some p => used p
  | none => false

/-- Whether a capture slot `c` is live in the `ElseHandle` body (`skip = 0`). -/
def captureLiveInBody (used : ValId -> Bool) (n : ElseHandleNode) (c : Nat) : Bool :=
  match n.bodyParams[c]? with
  | some p => used p
  | none => false

/-- Whether capture slot `c` is live anywhere in `n` (body or any handler arm under `skip(1)`). -/
def captureLiveInElseHandle (used : ValId -> Bool) (n : ElseHandleNode) (c : Nat) : Bool :=
  captureLiveInBody used n c || n.handlers.any (fun h => captureLiveInHandler used h c)

/-- Dead-capture detachment on `inputs` (matching `detach_dead_const_map_captures`):
    replaces `inputs[c]` with `unitValId` whenever `captureLiveInElseHandle used n c = false`. -/
def detachDeadCaptures (used : ValId -> Bool) (n : ElseHandleNode) (unitValId : ValId) :
    List ValId :=
  (List.range n.inputs.length).map (fun c =>
    if captureLiveInElseHandle used n c then
      n.inputs.getD c unitValId
    else
      unitValId)

/-! ## 2. Helper Lemmas for `bindPairs`, `bindPairsTy`, and `recordAliases` -/

theorem bindPairs_not_mem (baseEnv srcEnv : Env) (ps vs : List ValId) (x : ValId)
    (hNotMem : x ∉ ps) :
    bindPairs baseEnv srcEnv ps vs x = baseEnv x := by
  induction ps generalizing baseEnv vs with
  | nil =>
      cases vs <;> rfl
  | cons p ps ih =>
      cases vs with
      | nil => rfl
      | cons v vs =>
          simp only [bindPairs]
          have hNe : x ≠ p := fun h => hNotMem (by simp [h])
          have hNotTail : x ∉ ps := fun h => hNotMem (by simp [h])
          rw [ih (envSet baseEnv p (srcEnv v)) vs hNotTail]
          simp [envSet, hNe]

theorem bindPairs_getElem (baseEnv srcEnv : Env) (ps vs : List ValId) (i : Nat)
    (hLen : ps.length = vs.length) (hNodup : ps.Nodup) (hLt : i < ps.length) :
    bindPairs baseEnv srcEnv ps vs ps[i] = srcEnv (vs[i]'(hLen ▸ hLt)) := by
  induction ps generalizing baseEnv vs i with
  | nil => simp at hLt
  | cons p ps ih =>
      cases vs with
      | nil => simp at hLen
      | cons v vs =>
          simp only [List.length_cons, Nat.succ.injEq] at hLen
          have ⟨hNotMem, hNodupTail⟩ := List.nodup_cons.mp hNodup
          cases i with
          | zero =>
              simp only [bindPairs, List.getElem_cons_zero]
              rw [bindPairs_not_mem (envSet baseEnv p (srcEnv v)) srcEnv ps vs p hNotMem]
              simp [envSet]
          | succ j =>
              simp only [bindPairs, List.getElem_cons_succ]
              have hLtJ : j < ps.length := Nat.lt_of_succ_lt_succ hLt
              exact ih (envSet baseEnv p (srcEnv v)) vs j hLen hNodupTail hLtJ

theorem bindPairsTy_not_mem (baseTy srcTy : TyEnv) (ps vs : List ValId) (x : ValId)
    (hNotMem : x ∉ ps) :
    bindPairsTy baseTy srcTy ps vs x = baseTy x := by
  induction ps generalizing baseTy vs with
  | nil =>
      cases vs <;> rfl
  | cons p ps ih =>
      cases vs with
      | nil => rfl
      | cons v vs =>
          simp only [bindPairsTy]
          have hNe : x ≠ p := fun h => hNotMem (by simp [h])
          have hNotTail : x ∉ ps := fun h => hNotMem (by simp [h])
          rw [ih (tySet baseTy p (srcTy v)) vs hNotTail]
          simp [tySet, hNe]

theorem bindPairsTy_getElem (baseTy srcTy : TyEnv) (ps vs : List ValId) (i : Nat)
    (hLen : ps.length = vs.length) (hNodup : ps.Nodup) (hLt : i < ps.length) :
    bindPairsTy baseTy srcTy ps vs ps[i] = srcTy (vs[i]'(hLen ▸ hLt)) := by
  induction ps generalizing baseTy vs i with
  | nil => simp at hLt
  | cons p ps ih =>
      cases vs with
      | nil => simp at hLen
      | cons v vs =>
          simp only [List.length_cons, Nat.succ.injEq] at hLen
          have ⟨hNotMem, hNodupTail⟩ := List.nodup_cons.mp hNodup
          cases i with
          | zero =>
              simp only [bindPairsTy, List.getElem_cons_zero]
              rw [bindPairsTy_not_mem (tySet baseTy p (srcTy v)) srcTy ps vs p hNotMem]
              simp [tySet]
          | succ j =>
              simp only [bindPairsTy, List.getElem_cons_succ]
              have hLtJ : j < ps.length := Nat.lt_of_succ_lt_succ hLt
              exact ih (tySet baseTy p (srcTy v)) vs j hLen hNodupTail hLtJ

theorem bindPairs_wellTyped (baseEnv srcEnv : Env) (baseTy srcTy : TyEnv) (ps vs : List ValId)
    (hBase : EnvWellTyped baseEnv baseTy) (hSrc : EnvWellTyped srcEnv srcTy) :
    EnvWellTyped (bindPairs baseEnv srcEnv ps vs) (bindPairsTy baseTy srcTy ps vs) := by
  induction ps generalizing baseEnv baseTy vs with
  | nil =>
      cases vs <;> exact hBase
  | cons p ps ih =>
      cases vs with
      | nil => exact hBase
      | cons v vs =>
          simp only [bindPairs, bindPairsTy]
          apply ih
          intro x
          by_cases hEq : x = p
          · simp [envSet, tySet, hEq, hSrc v]
          · simp [envSet, tySet, hEq, hBase x]

theorem recordAliases_not_mem (a : AliasMap) (ps vs : List ValId) (x : ValId)
    (hNotMem : x ∉ ps) :
    recordAliases a ps vs x = a x := by
  induction ps generalizing a vs with
  | nil =>
      cases vs <;> rfl
  | cons p ps ih =>
      cases vs with
      | nil => rfl
      | cons v vs =>
          simp only [recordAliases]
          have hNe : x ≠ p := fun h => hNotMem (by simp [h])
          have hNotTail : x ∉ ps := fun h => hNotMem (by simp [h])
          rw [ih (aliasSet a p v) vs hNotTail]
          simp [aliasSet, hNe]

theorem recordAliases_getElem (a : AliasMap) (ps vs : List ValId) (i : Nat)
    (hLen : ps.length = vs.length) (hNodup : ps.Nodup) (hLt : i < ps.length) :
    recordAliases a ps vs ps[i] = vs[i]'(hLen ▸ hLt) := by
  induction ps generalizing a vs i with
  | nil => simp at hLt
  | cons p ps ih =>
      cases vs with
      | nil => simp at hLen
      | cons v vs =>
          simp only [List.length_cons, Nat.succ.injEq] at hLen
          have ⟨hNotMem, hNodupTail⟩ := List.nodup_cons.mp hNodup
          cases i with
          | zero =>
              simp only [recordAliases, List.getElem_cons_zero]
              rw [recordAliases_not_mem (aliasSet a p v) ps vs p hNotMem]
              simp [aliasSet]
          | succ j =>
              simp only [recordAliases, List.getElem_cons_succ]
              have hLtJ : j < ps.length := Nat.lt_of_succ_lt_succ hLt
              exact ih (aliasSet a p v) vs j hLen hNodupTail hLtJ

/-! ## 3. Core `ElseHandle` `skip(1)` Binding, Origin, and Type Preservation Theorems -/

/-- Theorem 1: In any well-formed handler arm, `handler_params[0]` (`atomParam`) always
    evaluates to the intercepted `atomVal` and is never overwritten by captured `inputs`. -/
theorem handler_param0_carries_atom (env : Env) (inputs : List ValId) (h : HandlerRegion)
    (atomVal : Val) (hNodup : h.allParams.Nodup) :
    bindHandlerEnv env inputs h atomVal h.atomParam = atomVal := by
  have hNotMem : h.atomParam ∉ h.capParams := (List.nodup_cons.mp hNodup).1
  unfold bindHandlerEnv
  rw [bindPairs_not_mem (envSet env h.atomParam atomVal) env h.capParams inputs h.atomParam hNotMem]
  simp [envSet]

/-- Theorem 2: In any well-formed handler arm, `handler_params[1 + i]` (`capParams[i]`)
    binds the `i`-th captured outer value `env (inputs[i])`. -/
theorem handler_param_skip1_binds_input (env : Env) (inputs : List ValId) (h : HandlerRegion)
    (atomVal : Val) (i : Nat)
    (hLen : h.capParams.length = inputs.length)
    (hNodup : h.allParams.Nodup)
    (hLt : i < inputs.length) :
    bindHandlerEnv env inputs h atomVal (h.allParams[1 + i]'(by
      simp [HandlerRegion.allParams]; omega)) = env (inputs[i]'hLt) := by
  have hNodupCap : h.capParams.Nodup := (List.nodup_cons.mp hNodup).2
  have hLtCap : i < h.capParams.length := by omega
  have hIdx : (h.allParams[1 + i]'(by simp [HandlerRegion.allParams]; omega)) =
      h.capParams[i]'hLtCap := by
    simp [HandlerRegion.allParams, Nat.add_comm]
  rw [hIdx]
  unfold bindHandlerEnv
  exact bindPairs_getElem (envSet env h.atomParam atomVal) env h.capParams inputs i
    hLen hNodupCap hLtCap

/-- Theorem 3: `bindHandlerEnv` preserves environment well-typedness when `atomVal` has
    type `atomTy` and the outer environment is well-typed. -/
theorem handler_binding_preserves_typing (env : Env) (ty : TyEnv) (inputs : List ValId)
    (h : HandlerRegion) (atomVal : Val) (atomTy : ZirTy)
    (hEnv : EnvWellTyped env ty) (hAtom : valTy atomVal = atomTy) :
    EnvWellTyped (bindHandlerEnv env inputs h atomVal) (bindHandlerTy ty inputs h atomTy) := by
  unfold bindHandlerEnv bindHandlerTy
  apply bindPairs_wellTyped (envSet env h.atomParam atomVal) env (tySet ty h.atomParam atomTy) ty
  · intro x
    by_cases hEq : x = h.atomParam
    · simp [envSet, tySet, hEq, hAtom]
    · simp [envSet, tySet, hEq, hEnv x]
  · exact hEnv

/-- Theorem 4: Static type of `handler_params[0]` is `atomTy` and static type of
    `handler_params[1 + i]` is `ty (inputs[i])`. -/
theorem handler_param_types_exact (ty : TyEnv) (inputs : List ValId) (h : HandlerRegion)
    (atomTy : ZirTy) (i : Nat)
    (hLen : h.capParams.length = inputs.length)
    (hNodup : h.allParams.Nodup)
    (hLt : i < inputs.length) :
    bindHandlerTy ty inputs h atomTy h.atomParam = atomTy ∧
    bindHandlerTy ty inputs h atomTy (h.allParams[1 + i]'(by
      simp [HandlerRegion.allParams]; omega)) = ty (inputs[i]'hLt) := by
  have ⟨hNotMem, hNodupCap⟩ := List.nodup_cons.mp hNodup
  constructor
  · unfold bindHandlerTy
    rw [bindPairsTy_not_mem (tySet ty h.atomParam atomTy) ty h.capParams inputs h.atomParam hNotMem]
    simp [tySet]
  · have hLtCap : i < h.capParams.length := by omega
    have hIdx : (h.allParams[1 + i]'(by simp [HandlerRegion.allParams]; omega)) =
        h.capParams[i]'hLtCap := by
      simp [HandlerRegion.allParams, Nat.add_comm]
    rw [hIdx]
    unfold bindHandlerTy
    exact bindPairsTy_getElem (tySet ty h.atomParam atomTy) ty h.capParams inputs i
      hLen hNodupCap hLtCap

/-- Theorem 5: `resolveElseParamOrigin` returns `none` for `handler_params[0]` (atom payload,
    not an outer captured input) for both handler arms and default arms. -/
theorem resolve_handler_param0_is_none (inputs : List ValId) (armIdx : Nat) :
    resolveElseParamOrigin inputs (.handler armIdx) 0 = none ∧
    resolveElseParamOrigin inputs .defaultArm 0 = none := by
  constructor <;> rfl

/-- Theorem 6: `resolveElseParamOrigin` for `handler_params[1 + i]` resolves to `some inputs[i]`
    and matches the runtime binding of `bindHandlerEnv`. -/
theorem resolve_handler_param_skip1_sound (env : Env) (inputs : List ValId) (h : HandlerRegion)
    (atomVal : Val) (armIdx i : Nat)
    (hLen : h.capParams.length = inputs.length)
    (hNodup : h.allParams.Nodup)
    (hLt : i < inputs.length) :
    resolveElseParamOrigin inputs (.handler armIdx) (1 + i) = some (inputs[i]'hLt) ∧
    bindHandlerEnv env inputs h atomVal (h.allParams[1 + i]'(by
      simp [HandlerRegion.allParams]; omega)) = env (inputs[i]'hLt) := by
  constructor
  · simp [resolveElseParamOrigin, Nat.add_comm, List.getElem?_eq_getElem hLt]
  · exact handler_param_skip1_binds_input env inputs h atomVal i hLen hNodup hLt

/-- Theorem 7: `resolveElseParamOrigin` for the `body` region (`skip = 0`) resolves
    `body_params[i]` to `some inputs[i]` and matches `bindBodyEnv`. -/
theorem resolve_body_param_skip0_sound (env : Env) (n : ElseHandleNode) (i : Nat)
    (hWF : ElseHandleWF n) (hLt : i < n.inputs.length) :
    resolveElseParamOrigin n.inputs .body i = some (n.inputs[i]'hLt) ∧
    bindBodyEnv env n (n.bodyParams[i]'(by have := hWF.1; omega)) = env (n.inputs[i]'hLt) := by
  constructor
  · simp [resolveElseParamOrigin, List.getElem?_eq_getElem hLt]
  · unfold bindBodyEnv
    exact bindPairs_getElem env env n.bodyParams n.inputs i hWF.1 hWF.2.1 (by have := hWF.1; omega)

/-! ## 4. Capture-Liveness Preservation & Dead-Capture Detachment Soundness -/

/-- Theorem 8: Capture-liveness in a handler arm inspects `handler_params[1 + c]`, never
    `handler_params[0]`; thus marking `handler_params[1 + c]` used marks capture `c` live. -/
theorem capture_liveness_handler_skip1 (used : ValId -> Bool) (h : HandlerRegion) (c : Nat)
    (hLt : c < h.capParams.length) (hUsed : used (h.capParams[c]'hLt) = true) :
    captureLiveInHandler used h c = true := by
  unfold captureLiveInHandler
  have hGet : h.allParams[1 + c]? = some (h.capParams[c]'hLt) := by
    simp [HandlerRegion.allParams, Nat.add_comm, List.getElem?_eq_getElem hLt]
  rw [hGet]
  exact hUsed

/-- Theorem 9: Marking ONLY `handler_params[0]` (`atomParam`) used does NOT mark capture
    `inputs[0]` live in a handler arm (zero false-positive aliasing with `inputs[0]`). -/
theorem atom_param_use_does_not_force_capture0_live (h : HandlerRegion)
    (hNodup : h.allParams.Nodup) :
    captureLiveInHandler (fun x => decide (x = h.atomParam)) h 0 = false := by
  have hNotMem : h.atomParam ∉ h.capParams := (List.nodup_cons.mp hNodup).1
  unfold captureLiveInHandler
  cases hCap : h.capParams with
  | nil => simp [HandlerRegion.allParams, hCap]
  | cons c0 cs =>
      have hNe : c0 ≠ h.atomParam := fun hEq => hNotMem (by simp [hCap, hEq])
      simp [HandlerRegion.allParams, hCap, hNe]

/-- Theorem 10: If a handler arm `h ∈ n.handlers` uses capture parameter `h.capParams[c]`,
    then `captureLiveInElseHandle used n c = true` (capture-liveness preservation). -/
theorem capture_liveness_preserved_in_else_handle (used : ValId -> Bool) (n : ElseHandleNode)
    (h : HandlerRegion) (c : Nat)
    (hMem : h ∈ n.handlers) (hLt : c < h.capParams.length)
    (hUsed : used (h.capParams[c]'hLt) = true) :
    captureLiveInElseHandle used n c = true := by
  unfold captureLiveInElseHandle
  have hArm : captureLiveInHandler used h c = true :=
    capture_liveness_handler_skip1 used h c hLt hUsed
  have hAny : n.handlers.any (fun h' => captureLiveInHandler used h' c) = true :=
    List.any_eq_true.mpr ⟨h, hMem, hArm⟩
  simp [hAny]

/-- Theorem 11: `detachDeadCaptures` preserves the length of `n.inputs`. -/
theorem detach_dead_captures_length (used : ValId -> Bool) (n : ElseHandleNode) (u : ValId) :
    (detachDeadCaptures used n u).length = n.inputs.length := by
  simp [detachDeadCaptures]

/-- Theorem 12: For every live capture slot `c`, `detachDeadCaptures` preserves `n.inputs[c]`
    verbatim. -/
theorem detach_preserves_live_input (used : ValId -> Bool) (n : ElseHandleNode) (u : ValId)
    (c : Nat) (hLt : c < n.inputs.length)
    (hLive : captureLiveInElseHandle used n c = true) :
    (detachDeadCaptures used n u)[c]'(by rw [detach_dead_captures_length]; exact hLt) =
      n.inputs[c]'hLt := by
  simp [detachDeadCaptures, hLive, List.getElem?_eq_getElem hLt]

/-- Theorem 13: For every dead capture slot `c`, `detachDeadCaptures` replaces `n.inputs[c]`
    with `unitValId`. -/
theorem detach_replaces_dead_input_with_unit (used : ValId -> Bool) (n : ElseHandleNode)
    (u : ValId) (c : Nat) (hLt : c < n.inputs.length)
    (hDead : captureLiveInElseHandle used n c = false) :
    (detachDeadCaptures used n u)[c]'(by rw [detach_dead_captures_length]; exact hLt) = u := by
  simp [detachDeadCaptures, hDead]

/-- Helper: expression evaluation depends only on the values of variables in `exprUses`. -/
theorem evalExpr_congr (env1 env2 : Env) (e : RegionExpr)
    (hAgree : forall x, x ∈ exprUses e -> env1 x = env2 x) :
    evalExpr env1 e = evalExpr env2 e := by
  induction e with
  | var x =>
      exact hAgree x (by simp [exprUses])
  | litInt k => rfl
  | litUnit => rfl
  | add e1 e2 ih1 ih2 =>
      simp only [evalExpr]
      rw [ih1 (fun x hx => hAgree x (by simp [exprUses, hx])),
          ih2 (fun x hx => hAgree x (by simp [exprUses, hx]))]
  | atomPayload e ih =>
      simp only [evalExpr]
      rw [ih (fun x hx => hAgree x (by simp [exprUses, hx]))]

/-- Theorem 14 (Dead-Capture Detachment Soundness for Handlers):
    For any handler expression `e` whose referenced variables are marked in `used`,
    evaluating `e` under `bindHandlerEnv` with `detachDeadCaptures` produces the exact same
    runtime value as evaluating `e` with the original `n.inputs`. -/
theorem detach_dead_captures_handler_sound (env : Env) (used : ValId -> Bool)
    (n : ElseHandleNode) (h : HandlerRegion) (atomVal : Val) (u : ValId) (e : RegionExpr)
    (hWF : ElseHandleWF n) (hMem : h ∈ n.handlers)
    (hUsedComplete : forall x, x ∈ exprUses e -> used x = true) :
    evalExpr (bindHandlerEnv env (detachDeadCaptures used n u) h atomVal) e =
    evalExpr (bindHandlerEnv env n.inputs h atomVal) e := by
  have ⟨hCapLen, hAllNodup⟩ := hWF.2.2 h hMem
  have hDetLen : h.capParams.length = (detachDeadCaptures used n u).length := by
    rw [detach_dead_captures_length, hCapLen]
  have hCapNodup : h.capParams.Nodup := (List.nodup_cons.mp hAllNodup).2
  apply evalExpr_congr
  intro x hx
  by_cases hInCap : x ∈ h.capParams
  · obtain ⟨i, hLtCap, hEqX⟩ := List.getElem_of_mem hInCap
    have hLtIn : i < n.inputs.length := by omega
    have hUsedI : used (h.capParams[i]'hLtCap) = true := by
      rw [hEqX]; exact hUsedComplete x hx
    have hLive : captureLiveInElseHandle used n i = true :=
      capture_liveness_preserved_in_else_handle used n h i hMem hLtCap hUsedI
    subst hEqX
    unfold bindHandlerEnv
    rw [bindPairs_getElem (envSet env h.atomParam atomVal) env h.capParams
          (detachDeadCaptures used n u) i hDetLen hCapNodup hLtCap]
    rw [bindPairs_getElem (envSet env h.atomParam atomVal) env h.capParams
          n.inputs i hCapLen hCapNodup hLtCap]
    rw [detach_preserves_live_input used n u i hLtIn hLive]
  · unfold bindHandlerEnv
    rw [bindPairs_not_mem (envSet env h.atomParam atomVal) env h.capParams
          (detachDeadCaptures used n u) x hInCap]
    rw [bindPairs_not_mem (envSet env h.atomParam atomVal) env h.capParams
          n.inputs x hInCap]

/-- Theorem 15 (Dead-Capture Detachment Soundness for Body):
    Evaluating any body expression `e` whose referenced variables are marked in `used`
    under `detachDeadCaptures` produces the exact same value as under the original `n.inputs`. -/
theorem detach_dead_captures_body_sound (env : Env) (used : ValId -> Bool)
    (n : ElseHandleNode) (u : ValId) (e : RegionExpr)
    (hWF : ElseHandleWF n)
    (hUsedComplete : forall x, x ∈ exprUses e -> used x = true) :
    evalExpr (bindPairs env env n.bodyParams (detachDeadCaptures used n u)) e =
    evalExpr (bindBodyEnv env n) e := by
  have hDetLen : n.bodyParams.length = (detachDeadCaptures used n u).length := by
    rw [detach_dead_captures_length, hWF.1]
  apply evalExpr_congr
  intro x hx
  by_cases hInBody : x ∈ n.bodyParams
  · obtain ⟨i, hLtB, hEqX⟩ := List.getElem_of_mem hInBody
    have hLtIn : i < n.inputs.length := by have := hWF.1; omega
    have hLiveBody : captureLiveInBody used n i = true := by
      unfold captureLiveInBody
      rw [List.getElem?_eq_getElem hLtB, hEqX]
      exact hUsedComplete x hx
    have hLive : captureLiveInElseHandle used n i = true := by
      simp [captureLiveInElseHandle, hLiveBody]
    subst hEqX
    unfold bindBodyEnv
    rw [bindPairs_getElem env env n.bodyParams (detachDeadCaptures used n u) i hDetLen hWF.2.1 hLtB]
    rw [bindPairs_getElem env env n.bodyParams n.inputs i hWF.1 hWF.2.1 hLtB]
    rw [detach_preserves_live_input used n u i hLtIn hLive]
  · unfold bindBodyEnv
    rw [bindPairs_not_mem env env n.bodyParams (detachDeadCaptures used n u) x hInBody]
    rw [bindPairs_not_mem env env n.bodyParams n.inputs x hInBody]

/-! ## 5. Exact SSA Substitution Under `skip(1)` (`ssa_theta_fast_loop`) -/

/-- Theorem 16: Under `recordHandlerAliasesSkip1`, `handler_params[0]` (`atomParam`) is NOT
    aliased to any outer input (stays identity `atomParam -> atomParam`). -/
theorem skip1_alias_preserves_atom_param (inputs : List ValId) (h : HandlerRegion)
    (hNodup : h.allParams.Nodup) :
    recordHandlerAliasesSkip1 id inputs h h.atomParam = h.atomParam := by
  have hNotMem : h.atomParam ∉ h.capParams := (List.nodup_cons.mp hNodup).1
  unfold recordHandlerAliasesSkip1
  exact recordAliases_not_mem id h.capParams inputs h.atomParam hNotMem

/-- Theorem 17: Under `recordHandlerAliasesSkip1`, `handler_params[1 + i]` aliases exactly
    `inputs[i]`. -/
theorem skip1_alias_maps_capture_param (inputs : List ValId) (h : HandlerRegion) (i : Nat)
    (hLen : h.capParams.length = inputs.length)
    (hNodup : h.allParams.Nodup)
    (hLt : i < inputs.length) :
    recordHandlerAliasesSkip1 id inputs h (h.allParams[1 + i]'(by
      simp [HandlerRegion.allParams]; omega)) = inputs[i]'hLt := by
  have hNodupCap : h.capParams.Nodup := (List.nodup_cons.mp hNodup).2
  have hLtCap : i < h.capParams.length := by omega
  have hIdx : (h.allParams[1 + i]'(by simp [HandlerRegion.allParams]; omega)) =
      h.capParams[i]'hLtCap := by
    simp [HandlerRegion.allParams, Nat.add_comm]
  rw [hIdx]
  unfold recordHandlerAliasesSkip1
  exact recordAliases_getElem id h.capParams inputs i hLen hNodupCap hLtCap

/-- Theorem 18 (Exact SSA Substitution Soundness under `skip(1)`):
    When outer `inputs` are disjoint from `h.atomParam` (standard SSA freshness), substituting
    `recordHandlerAliasesSkip1 id inputs h` into any handler expression `e` and evaluating in
    the single-binding environment `envSet env h.atomParam atomVal` produces the EXACT same
    value as evaluating `e` in the full handler environment `bindHandlerEnv env inputs h atomVal`. -/
theorem skip1_ssa_subst_exact (env : Env) (inputs : List ValId) (h : HandlerRegion)
    (atomVal : Val) (e : RegionExpr)
    (hLen : h.capParams.length = inputs.length)
    (hNodup : h.allParams.Nodup)
    (hAtomFresh : h.atomParam ∉ inputs) :
    evalExpr (envSet env h.atomParam atomVal) (substExpr (recordHandlerAliasesSkip1 id inputs h) e) =
    evalExpr (bindHandlerEnv env inputs h atomVal) e := by
  have ⟨hAtomNotCap, hCapNodup⟩ := List.nodup_cons.mp hNodup
  induction e with
  | var x =>
      simp only [substExpr, evalExpr]
      by_cases hInCap : x ∈ h.capParams
      · obtain ⟨i, hLtCap, hEqX⟩ := List.getElem_of_mem hInCap
        have hLtIn : i < inputs.length := by omega
        subst hEqX
        unfold recordHandlerAliasesSkip1 bindHandlerEnv
        rw [recordAliases_getElem id h.capParams inputs i hLen hCapNodup hLtCap]
        rw [bindPairs_getElem (envSet env h.atomParam atomVal) env h.capParams inputs i
              hLen hCapNodup hLtCap]
        have hNe : inputs[i]'hLtIn ≠ h.atomParam := fun hEq =>
          hAtomFresh (hEq ▸ List.getElem_mem hLtIn)
        simp [envSet, hNe]
      · unfold recordHandlerAliasesSkip1 bindHandlerEnv
        rw [recordAliases_not_mem id h.capParams inputs x hInCap]
        rw [bindPairs_not_mem (envSet env h.atomParam atomVal) env h.capParams inputs x hInCap]
        rfl
  | litInt k => rfl
  | litUnit => rfl
  | add e1 e2 ih1 ih2 =>
      simp only [substExpr, evalExpr, ih1, ih2]
  | atomPayload e ih =>
      simp only [substExpr, evalExpr, ih]

/-- Theorem 19 (Uniform `elseParamSkip` Agreement):
    For every `ElseChild`, `elseParamSkip` is `0` on `.body` and `1` on `.handler` / `.defaultArm`,
    and `resolveElseParamOrigin inputs child (elseParamSkip child + i) = inputs[i]?`. -/
theorem elseParamSkip_origin_uniform (inputs : List ValId) (child : ElseChild) (i : Nat) :
    resolveElseParamOrigin inputs child (elseParamSkip child + i) = inputs[i]? := by
  cases child with
  | body => simp [elseParamSkip, resolveElseParamOrigin]
  | handler _ => simp [elseParamSkip, resolveElseParamOrigin, Nat.add_comm]
  | defaultArm => simp [elseParamSkip, resolveElseParamOrigin, Nat.add_comm]

/-! ## 6. Fail-Closed Negative Controls: Concrete Off-by-One Witnesses (Omitting `skip(1)`) -/

/-- Concrete witness node:
    - Outer captures: `inputs = [10, 11]` where `env 10 = vArray 42` (`tyArray`) and
      `env 11 = vInt 99` (`tyInt`).
    - Intercepted atom payload: `atomVal = vAtom 7 123` (`tyAtom`).
    - Handler params: `handler_params = [20, 21, 22]` (`atomParam = 20`, `capParams = [21, 22]`). -/
def witnessInputs : List ValId := [10, 11]
def witnessHandler : HandlerRegion := { atomParam := 20, capParams := [21, 22] }
def witnessNode : ElseHandleNode :=
  { inputs := witnessInputs, bodyParams := [30, 31], handlers := [witnessHandler] }
def witnessAtomVal : Val := .vAtom 7 123

def witnessEnv : Env
  | 10 => .vArray 42
  | 11 => .vInt 99
  | _ => .vUnit

def witnessTy : TyEnv
  | 10 => .tyArray
  | 11 => .tyInt
  | _ => .tyUnit

/-- Negative Control 1 (Type Preservation Violation):
    Omitting `skip(1)` aliases `handler_params[0]` (`20`, static type `tyAtom`) to `inputs[0]`
    (`10`, static type `tyArray`). Their types disagree: `tyArray ≠ tyAtom`. -/
theorem neg_omit_skip1_violates_type_preservation :
    let buggyAlias := buggyRecordHandlerAliases id witnessInputs witnessHandler
    let handlerTy := bindHandlerTy witnessTy witnessInputs witnessHandler .tyAtom
    witnessTy (buggyAlias witnessHandler.atomParam) ≠ handlerTy witnessHandler.atomParam := by
  decide

/-- Negative Control 2 (Value Preservation Violation on `handler_params[0]`):
    Omitting `skip(1)` evaluates `atomPayload (var 20)` to `vUnit` instead of `vInt 123`
    because `var 20` is wrongly rewritten to `var 10` (`vArray 42`). -/
theorem neg_omit_skip1_violates_atom_value_preservation :
    let e := RegionExpr.atomPayload (.var witnessHandler.atomParam)
    let buggyAlias := buggyRecordHandlerAliases id witnessInputs witnessHandler
    evalExpr (envSet witnessEnv witnessHandler.atomParam witnessAtomVal) (substExpr buggyAlias e) ≠
    evalExpr (bindHandlerEnv witnessEnv witnessInputs witnessHandler witnessAtomVal) e := by
  decide

/-- Negative Control 3 (Off-by-One Capture Shift on `handler_params[1]`):
    Omitting `skip(1)` aliases `handler_params[1]` (`21`, which holds `inputs[0] = vArray 42`)
    to `inputs[1]` (`11`, `vInt 99`), violating both type and value preservation on capture 0! -/
theorem neg_omit_skip1_shifts_capture0_to_input1 :
    let e := RegionExpr.var 21
    let buggyAlias := buggyRecordHandlerAliases id witnessInputs witnessHandler
    evalExpr (envSet witnessEnv witnessHandler.atomParam witnessAtomVal) (substExpr buggyAlias e) ≠
    evalExpr (bindHandlerEnv witnessEnv witnessInputs witnessHandler witnessAtomVal) e := by
  decide

/-- Negative Control 4 (Buggy Origin Lookup Aliases `handler_params[0]` to `inputs[0]`):
    `buggyResolveElseParamOrigin` returns `some 10` for `handler_params[0]`, whereas the
    sound `resolveElseParamOrigin` returns `none`. -/
theorem neg_buggy_origin_aliases_param0_to_input0 :
    buggyResolveElseParamOrigin witnessInputs (.handler 0) 0 ≠
    resolveElseParamOrigin witnessInputs (.handler 0) 0 := by
  decide

/-- Negative Control 5 (Buggy Dead-Capture Detachment Without `skip(1)`):
    If a handler uses ONLY `handler_params[1]` (`21`, i.e., `inputs[0]`), checking liveness at
    `handler_params[0]` instead of `handler_params[1]` falsely treats `inputs[0]` as dead and
    detaches it to `vUnit`, corrupting the handler's evaluation of `var 21` (`vUnit ≠ vArray 42`). -/
theorem neg_omit_skip1_breaks_dead_capture_detachment :
    let used : ValId -> Bool := fun x => decide (x = 21)
    let buggyLive0 : Bool :=
      match witnessHandler.allParams[0]? with
      | some p => used p
      | none => false
    let buggyInputs : List ValId :=
      match buggyLive0 with | true => witnessInputs | false => [999, 11]
    evalExpr (bindHandlerEnv witnessEnv buggyInputs witnessHandler witnessAtomVal) (.var 21) ≠
    evalExpr (bindHandlerEnv witnessEnv witnessInputs witnessHandler witnessAtomVal) (.var 21) := by
  decide

/-! ## 7. Zero-Trust Axiom Guards (1:1 for Every Theorem) -/

/-- info: 'ZedVerify.SsaThetaElseHandleSound.bindPairs_not_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.bindPairs_not_mem

/-- info: 'ZedVerify.SsaThetaElseHandleSound.bindPairs_getElem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.bindPairs_getElem

/-- info: 'ZedVerify.SsaThetaElseHandleSound.bindPairsTy_not_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.bindPairsTy_not_mem

/-- info: 'ZedVerify.SsaThetaElseHandleSound.bindPairsTy_getElem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.bindPairsTy_getElem

/-- info: 'ZedVerify.SsaThetaElseHandleSound.bindPairs_wellTyped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.bindPairs_wellTyped

/-- info: 'ZedVerify.SsaThetaElseHandleSound.recordAliases_not_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.recordAliases_not_mem

/-- info: 'ZedVerify.SsaThetaElseHandleSound.recordAliases_getElem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.recordAliases_getElem

/-- info: 'ZedVerify.SsaThetaElseHandleSound.handler_param0_carries_atom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.handler_param0_carries_atom

/-- info: 'ZedVerify.SsaThetaElseHandleSound.handler_param_skip1_binds_input' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.handler_param_skip1_binds_input

/-- info: 'ZedVerify.SsaThetaElseHandleSound.handler_binding_preserves_typing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.handler_binding_preserves_typing

/-- info: 'ZedVerify.SsaThetaElseHandleSound.handler_param_types_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.handler_param_types_exact

/-- info: 'ZedVerify.SsaThetaElseHandleSound.resolve_handler_param0_is_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.resolve_handler_param0_is_none

/-- info: 'ZedVerify.SsaThetaElseHandleSound.resolve_handler_param_skip1_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.resolve_handler_param_skip1_sound

/-- info: 'ZedVerify.SsaThetaElseHandleSound.resolve_body_param_skip0_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.resolve_body_param_skip0_sound

/-- info: 'ZedVerify.SsaThetaElseHandleSound.capture_liveness_handler_skip1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.capture_liveness_handler_skip1

/-- info: 'ZedVerify.SsaThetaElseHandleSound.atom_param_use_does_not_force_capture0_live' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.atom_param_use_does_not_force_capture0_live

/-- info: 'ZedVerify.SsaThetaElseHandleSound.capture_liveness_preserved_in_else_handle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.capture_liveness_preserved_in_else_handle

/-- info: 'ZedVerify.SsaThetaElseHandleSound.detach_dead_captures_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.detach_dead_captures_length

/-- info: 'ZedVerify.SsaThetaElseHandleSound.detach_preserves_live_input' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.detach_preserves_live_input

/-- info: 'ZedVerify.SsaThetaElseHandleSound.detach_replaces_dead_input_with_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.detach_replaces_dead_input_with_unit

/-- info: 'ZedVerify.SsaThetaElseHandleSound.evalExpr_congr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.evalExpr_congr

/--
info: 'ZedVerify.SsaThetaElseHandleSound.detach_dead_captures_handler_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.detach_dead_captures_handler_sound

/--
info: 'ZedVerify.SsaThetaElseHandleSound.detach_dead_captures_body_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.detach_dead_captures_body_sound

/-- info: 'ZedVerify.SsaThetaElseHandleSound.skip1_alias_preserves_atom_param' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.skip1_alias_preserves_atom_param

/-- info: 'ZedVerify.SsaThetaElseHandleSound.skip1_alias_maps_capture_param' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.skip1_alias_maps_capture_param

/-- info: 'ZedVerify.SsaThetaElseHandleSound.skip1_ssa_subst_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.skip1_ssa_subst_exact

/-- info: 'ZedVerify.SsaThetaElseHandleSound.elseParamSkip_origin_uniform' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.elseParamSkip_origin_uniform

/-- info: 'ZedVerify.SsaThetaElseHandleSound.neg_omit_skip1_violates_type_preservation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.neg_omit_skip1_violates_type_preservation

/-- info: 'ZedVerify.SsaThetaElseHandleSound.neg_omit_skip1_violates_atom_value_preservation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.neg_omit_skip1_violates_atom_value_preservation

/-- info: 'ZedVerify.SsaThetaElseHandleSound.neg_omit_skip1_shifts_capture0_to_input1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.neg_omit_skip1_shifts_capture0_to_input1

/-- info: 'ZedVerify.SsaThetaElseHandleSound.neg_buggy_origin_aliases_param0_to_input0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.neg_buggy_origin_aliases_param0_to_input0

/-- info: 'ZedVerify.SsaThetaElseHandleSound.neg_omit_skip1_breaks_dead_capture_detachment' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SsaThetaElseHandleSound.neg_omit_skip1_breaks_dead_capture_detachment

end ZedVerify.SsaThetaElseHandleSound
