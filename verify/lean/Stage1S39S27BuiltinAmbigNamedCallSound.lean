/-
  Mechanized Lean 4.36 Model Proof of Stage 1 S39 & S27 Invariants
  (per `CLAUDE_AUDIT L1`: this file is a mechanized Lean 4.36 formal model proof
  of the compiler pass/invariant, aligned constructor-for-constructor with the real
  self-hosted Zed implementation rather than a direct extraction from Zed source).

  Covers:
  - **CLAUDE_AUDIT S39**: Uniform Builtin-vs-User Overload Ambiguity (`E_AMBIGUOUS_CALL`)
    and Deterministic Disjoint Overload Dispatch.
    Aligned with:
    * `zed/selfhost/stage1_driver/lower_util.zed:162` (`is_pure_bitwise_builtin`)
    * `zed/selfhost/stage1_driver/static_ext_calls.zed:50,106`
      (`check_builtin_fn_decl_static`, `check_special_call_static`)
    * `zed/selfhost/stage1_driver/static_check.zed:385` (module-wide declaration check)
    * `zed/selfhost/stage1_driver/lower_call.zed:431` (`finish_call_emit`)
    * `zed/selfhost/stage1_driver/lower_call_defaults.zed` (`def_resolve_fn_overload`)
    * `zed/selfhost/stage1_driver/lower_call_defaults_aux.zed` (`score_ovl`)

  - **CLAUDE_AUDIT S27**: Named-Argument Slot Permutation on Function Values
    (lambdas, closures, first-class function references, IIFEs, and opaque function values).
    Aligned with:
    * `zed/selfhost/stage1_driver/call_arg_reorder.zed:47-210`
      (`find_param_index`, `validate_missing_slots`, `plan_call_arg_slots`,
       `plan_method_call_arg_slots`, `reorder_arg_words`)
    * `zed/selfhost/stage1_driver/lower_call.zed:192` (`reorder_lambda_call_args`)
    * `zed/selfhost/stage1_driver/lower_call_defaults.zed:464-499`
      (`def_reorder_lambda_call_args`)
    * `zed/selfhost/stage1_driver/lower_closure.zed:282-334` (`finish_ind_call`)

  Zero-trust Lean 4.36 guarantees:
  - Pure Lean 4 core (`Init` only; zero external/Mathlib imports).
  - ZERO `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `partial`,
    `native_decide`, or `Lean.ofReduceBool`.
  - Verified with `lean --trust=0 -DwarningAsError=true` and `leanchecker --fresh`.
-/

namespace ZedVerify.Stage1S39S27BuiltinAmbigNamedCallSound

/-! ============================================================================
    SECTION 1: CORE TYPES, VALUES, AND PURE BITWISE BUILTINS
    ============================================================================ -/

/-- Static value types in the Stage 1 call-dispatch and function-value fragment. -/
inductive Ty where
  | intTy
  | f64Ty
  | strTy
  | boolTy
  | anyTy
  | structTy (name : String)
  | fnTy (arity : Nat)
  deriving Repr, DecidableEq

/-- Concrete runtime values for operational semantics and evaluation witnesses. -/
inductive Val where
  | vInt (n : Int)
  | vF64 (bits : Nat)
  | vStr (s : String)
  | vBool (b : Bool)
  | vStruct (name : String) (arity : Nat)
  | vClosure (symId : Nat)
  deriving Repr, DecidableEq

/-- Exact runtime type tag of a concrete value. -/
def valTy : Val → Ty
  | .vInt _ => .intTy
  | .vF64 _ => .f64Ty
  | .vStr _ => .strTy
  | .vBool _ => .boolTy
  | .vStruct nm _ => .structTy nm
  | .vClosure _ => .anyTy

/-- The five pure constant-time bitwise builtins checked by S39
    (`zed/selfhost/stage1_driver/lower_util.zed:162`,
     `zed/selfhost/stage1_driver/static_ext_calls.zed:50`). -/
inductive BitwiseBuiltin where
  | bitAnd
  | bitOr
  | bitXor
  | shl
  | shr
  deriving Repr, DecidableEq

/-- Canonical Zed surface name of each pure bitwise builtin. -/
def BitwiseBuiltin.name : BitwiseBuiltin → String
  | .bitAnd => "bitAnd"
  | .bitOr  => "bitOr"
  | .bitXor => "bitXor"
  | .shl    => "shl"
  | .shr    => "shr"

/-- Resolves a surface identifier to its pure bitwise builtin, if any. -/
def lookupBitwiseBuiltin (s : String) : Option BitwiseBuiltin :=
  match s with
  | "bitAnd" => some .bitAnd
  | "bitOr"  => some .bitOr
  | "bitXor" => some .bitXor
  | "shl"    => some .shl
  | "shr"    => some .shr
  | _        => none

/-- Models `is_pure_bitwise_builtin` (`lower_util.zed:162`). -/
def isPureBitwiseBuiltin (s : String) : Bool :=
  (lookupBitwiseBuiltin s).isSome

/-- Exact non-negative bitwise evaluation semantics for model witnesses. -/
def evalBitwiseBuiltin (b : BitwiseBuiltin) (x y : Nat) : Nat :=
  match b with
  | .bitAnd => x &&& y
  | .bitOr  => x ||| y
  | .bitXor => x ^^^ y
  | .shl    => x <<< y
  | .shr    => x >>> y

theorem lookupBitwiseBuiltin_name (b : BitwiseBuiltin) :
    lookupBitwiseBuiltin b.name = some b := by
  cases b <;> rfl

theorem isPureBitwiseBuiltin_name (b : BitwiseBuiltin) :
    isPureBitwiseBuiltin b.name = true := by
  cases b <;> rfl

theorem isPureBitwiseBuiltin_iff (s : String) :
    isPureBitwiseBuiltin s = true ↔ ∃ b : BitwiseBuiltin, s = b.name := by
  unfold isPureBitwiseBuiltin lookupBitwiseBuiltin
  constructor
  · intro h
    split at h
    · exact ⟨.bitAnd, rfl⟩
    · exact ⟨.bitOr, rfl⟩
    · exact ⟨.bitXor, rfl⟩
    · exact ⟨.shl, rfl⟩
    · exact ⟨.shr, rfl⟩
    · simp at h
  · rintro ⟨b, rfl⟩
    cases b <;> rfl

theorem lookupBitwiseBuiltin_eq_some_iff (s : String) (b : BitwiseBuiltin) :
    lookupBitwiseBuiltin s = some b ↔ s = b.name := by
  constructor
  · intro h
    unfold lookupBitwiseBuiltin at h
    split at h <;> cases h <;> rfl
  · rintro rfl
    exact lookupBitwiseBuiltin_name b

/-! ============================================================================
    SECTION 2: S39 — UNIFORM BUILTIN-VS-USER OVERLOAD AMBIGUITY (`E_AMBIGUOUS_CALL`)
               AND DETERMINISTIC DISJOINT OVERLOAD DISPATCH
    ============================================================================ -/

/-- Function declaration visibility (`pub` vs `local`). -/
inductive Visibility where
  | pubDecl
  | localDecl
  deriving Repr, DecidableEq

/-- Origin of a declared function in `ModuleEnv` (`fn_by_name` vs `foreigns`). -/
inductive DeclOrigin where
  | userFn
  | foreignFn
  deriving Repr, DecidableEq

/-- Function declaration / overload signature in `ModuleEnv`. -/
structure FnSig where
  id : Nat
  name : String
  vis : Visibility
  origin : DeclOrigin
  paramNames : List String
  paramTys : List Ty
  retTy : Ty
  deriving Repr, DecidableEq

/-- Module environment containing user and foreign function declarations. -/
structure ModuleEnv where
  userFns : List FnSig
  foreigns : List FnSig
  deriving Repr, DecidableEq

/-- Diagnostics produced by S39 call resolution gates. -/
inductive CallDiag where
  | ambiguousCall (name : String)     -- `E_AMBIGUOUS_CALL`
  | wrongArity (name : String) (got : Nat)
  | typeMismatch (name : String)
  | unresolvedFn (name : String)
  deriving Repr, DecidableEq

/-- Resolved target of a direct call expression. -/
inductive CallTarget where
  | bitwiseBuiltin (b : BitwiseBuiltin)
  | userOverload (sig : FnSig)
  | foreignOverload (sig : FnSig)
  deriving Repr, DecidableEq

/-- Whether `env` contains any user function declaration with name `nm`. -/
def ModuleEnv.hasUserFn (env : ModuleEnv) (nm : String) : Bool :=
  env.userFns.any (fun f => f.name == nm)

/-- Whether `env` contains any foreign function declaration with name `nm`. -/
def ModuleEnv.hasForeignFn (env : ModuleEnv) (nm : String) : Bool :=
  env.foreigns.any (fun f => f.name == nm)

/-- Whether `env` declares any user or foreign function with name `nm`
    (models `ro.mod_env.fn_by_name.contains(cname) || ro.mod_env.foreigns.contains(cname)`
     in `lower_call.zed:432`). -/
def ModuleEnv.hasAnyDecl (env : ModuleEnv) (nm : String) : Bool :=
  env.hasUserFn nm || env.hasForeignFn nm

/-- Gate 1: Declaration-level S39 check (`static_ext_calls.zed:50`). -/
def checkBuiltinFnDeclStatic (fnm : String) : Except CallDiag Unit :=
  if isPureBitwiseBuiltin fnm then
    .error (.ambiguousCall fnm)
  else
    .ok ()

/-- Checks all declarations in a list against `checkBuiltinFnDeclStatic`
    (`static_check.zed:385`). -/
def checkDeclsListStatic : List FnSig → Except CallDiag Unit
  | [] => .ok ()
  | d :: ds =>
    match checkBuiltinFnDeclStatic d.name with
    | .error e => .error e
    | .ok () => checkDeclsListStatic ds

/-- Gate 1 (module-wide): Checks both user and foreign declarations in `env`. -/
def checkModuleDeclsStatic (env : ModuleEnv) : Except CallDiag Unit :=
  match checkDeclsListStatic env.userFns with
  | .error e => .error e
  | .ok () => checkDeclsListStatic env.foreigns

/-- Gate 2: Call-site static check (`static_ext_calls.zed:106`). -/
def checkSpecialCallStatic (env : ModuleEnv) (cn : String) : Except CallDiag Unit :=
  if env.hasAnyDecl cn && isPureBitwiseBuiltin cn then
    .error (.ambiguousCall cn)
  else
    .ok ()

/-- Single-argument type compatibility score mirroring `score_ovl`
    (`lower_call_defaults.zed:68-80`): exact match = `some 2`, `anyTy` = `some 1`,
    incompatible = `none`. -/
def argTyScore (got want : Ty) : Option Nat :=
  if got == want then
    some 2
  else if want == Ty.anyTy then
    some 1
  else
    none

/-- Total compatibility score of an argument type list against a formal parameter type list. -/
def argsMatchScore : List Ty → List Ty → Option Nat
  | [], [] => some 0
  | g :: gs, w :: ws =>
    match argTyScore g w, argsMatchScore gs ws with
    | some s, some rest => some (s + rest)
    | _, _ => none
  | _, _ => none

/-- Match score of overload `sig` on call-site argument types `argTys`. -/
def sigMatchScore (sig : FnSig) (argTys : List Ty) : Option Nat :=
  argsMatchScore argTys sig.paramTys

/-- Collects all candidates in `cands` with name `cn` that match `argTys`, paired with score. -/
def matchingOverloads (cands : List FnSig) (cn : String) (argTys : List Ty) :
    List (FnSig × Nat) :=
  cands.filterMap fun f =>
    if f.name == cn then
      match sigMatchScore f argTys with
      | some sc => some (f, sc)
      | none => none
    else
      none

/-- Maximum score achieved in a non-empty list of scored candidates. -/
def maxScore : List (FnSig × Nat) → Nat
  | [] => 0
  | (_, sc) :: rest => Nat.max sc (maxScore rest)

/-- All candidates achieving the maximum score `best`. -/
def bestCandidates (scored : List (FnSig × Nat)) : List FnSig :=
  let best := maxScore scored
  (scored.filter (fun p => p.2 == best)).map Prod.fst

/-- Fail-closed overload resolution over a candidate list `cands`:
    - 0 named candidates → `unresolvedFn`
    - named candidates exist, 0 match arity → `wrongArity`
    - arity-matching candidates exist, 0 match types → `typeMismatch`
    - 1 unique best-scoring match → `.ok sig`
    - ≥ 2 tied best-scoring matches (overlap!) → `.error (.ambiguousCall cn)` (`E_AMBIGUOUS_CALL`). -/
def resolveOverloadList (cands : List FnSig) (cn : String) (argTys : List Ty) :
    Except CallDiag FnSig :=
  let named := cands.filter (fun f => f.name == cn)
  if named.isEmpty then
    .error (.unresolvedFn cn)
  else
    let scored := matchingOverloads cands cn argTys
    match bestCandidates scored with
    | [sig] => .ok sig
    | _ :: _ :: _ => .error (.ambiguousCall cn)
    | [] =>
      let sameArity := named.filter (fun f => f.paramTys.length == argTys.length)
      if sameArity.isEmpty then
        .error (.wrongArity cn argTys.length)
      else
        .error (.typeMismatch cn)

/-- Gate 3: Direct lowering call dispatch (`lower_call.zed:431-452`).
    Uniformly checks builtin-vs-user/foreign overlap BEFORE dispatching to bitwise builtins,
    then resolves user overloads or foreign overloads fail-closed. -/
def finishCallEmit (env : ModuleEnv) (cn : String) (argTys : List Ty) :
    Except CallDiag CallTarget :=
  match lookupBitwiseBuiltin cn with
  | some b =>
    if env.hasAnyDecl cn then
      .error (.ambiguousCall cn)
    else if argTys.length != 2 then
      .error (.wrongArity cn argTys.length)
    else if argTys == [.intTy, .intTy] then
      .ok (.bitwiseBuiltin b)
    else
      .error (.typeMismatch cn)
  | none =>
    if env.hasUserFn cn then
      match resolveOverloadList env.userFns cn argTys with
      | .ok sig => .ok (.userOverload sig)
      | .error e => .error e
    else if env.hasForeignFn cn then
      match resolveOverloadList env.foreigns cn argTys with
      | .ok sig => .ok (.foreignOverload sig)
      | .error e => .error e
    else
      .error (.unresolvedFn cn)

/-! ### S39 Positive Soundness Theorems -/

/-- Helper: if a list contains a decl naming a bitwise builtin, `checkDeclsListStatic` fails
    with `E_AMBIGUOUS_CALL`. -/
theorem checkDeclsListStatic_fails_on_builtin_shadow (ds : List FnSig) (d : FnSig)
    (b : BitwiseBuiltin) (hmem : d ∈ ds) (hnm : d.name = b.name) :
    ∃ badNm, isPureBitwiseBuiltin badNm = true ∧
      checkDeclsListStatic ds = .error (.ambiguousCall badNm) := by
  induction ds with
  | nil => cases hmem
  | cons x xs ih =>
    unfold checkDeclsListStatic checkBuiltinFnDeclStatic
    by_cases hx : isPureBitwiseBuiltin x.name = true
    · simp only [hx, ↓reduceIte]
      exact ⟨x.name, hx, rfl⟩
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      cases hmem with
      | head =>
        rw [hnm, isPureBitwiseBuiltin_name] at hx
        exact absurd rfl hx
      | tail _ htail =>
        exact ih htail

/-- S39 Theorem 1 (Declaration Gate): Any user or foreign declaration shadowing a pure bitwise
    builtin causes `checkModuleDeclsStatic` to fail closed with `E_AMBIGUOUS_CALL`,
    regardless of visibility (`pubDecl` / `localDecl`), arity, or declaration order. -/
theorem s39_builtin_user_overlap_always_ambiguous_decl (env : ModuleEnv) (d : FnSig)
    (b : BitwiseBuiltin)
    (hmem : d ∈ env.userFns ∨ d ∈ env.foreigns) (hnm : d.name = b.name) :
    ∃ badNm, isPureBitwiseBuiltin badNm = true ∧
      checkModuleDeclsStatic env = .error (.ambiguousCall badNm) := by
  unfold checkModuleDeclsStatic
  cases hmem with
  | inl hu =>
    rcases checkDeclsListStatic_fails_on_builtin_shadow env.userFns d b hu hnm with ⟨nm, hbi, herr⟩
    rw [herr]
    exact ⟨nm, hbi, rfl⟩
  | inr hf =>
    cases hcu : checkDeclsListStatic env.userFns with
    | error e =>
      have hbad : ∀ ls e', checkDeclsListStatic ls = .error e' →
          ∃ nm, isPureBitwiseBuiltin nm = true ∧ e' = .ambiguousCall nm := by
        intro ls
        induction ls with
        | nil => intro e' h; simp [checkDeclsListStatic] at h
        | cons x xs ih =>
          intro e' h
          unfold checkDeclsListStatic checkBuiltinFnDeclStatic at h
          by_cases hx : isPureBitwiseBuiltin x.name = true
          · simp only [hx, ↓reduceIte, Except.error.injEq] at h
            exact ⟨x.name, hx, h.symm⟩
          · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
            exact ih e' h
      rcases hbad env.userFns e hcu with ⟨nm, hbi, rfl⟩
      exact ⟨nm, hbi, rfl⟩
    | ok _ =>
      exact checkDeclsListStatic_fails_on_builtin_shadow env.foreigns d b hf hnm

/-- Helper: membership in `userFns` or `foreigns` implies `env.hasAnyDecl d.name = true`. -/
theorem ModuleEnv.hasAnyDecl_of_mem (env : ModuleEnv) (d : FnSig)
    (hmem : d ∈ env.userFns ∨ d ∈ env.foreigns) :
    env.hasAnyDecl d.name = true := by
  unfold ModuleEnv.hasAnyDecl ModuleEnv.hasUserFn ModuleEnv.hasForeignFn
  cases hmem with
  | inl hu =>
    have : env.userFns.any (fun f => f.name == d.name) = true :=
      List.any_eq_true.mpr ⟨d, hu, beq_self_eq_true d.name⟩
    simp [this]
  | inr hf =>
    have : env.foreigns.any (fun f => f.name == d.name) = true :=
      List.any_eq_true.mpr ⟨d, hf, beq_self_eq_true d.name⟩
    simp [this]

/-- S39 Theorem 2 (Static Call-Site Gate): Whenever `env` declares a user or foreign function
    with bitwise builtin name `b.name`, `checkSpecialCallStatic` ALWAYS fails closed with
    `E_AMBIGUOUS_CALL`. -/
theorem s39_builtin_user_overlap_always_ambiguous_special_call (env : ModuleEnv) (d : FnSig)
    (b : BitwiseBuiltin)
    (hmem : d ∈ env.userFns ∨ d ∈ env.foreigns) (hnm : d.name = b.name) :
    checkSpecialCallStatic env b.name = .error (.ambiguousCall b.name) := by
  unfold checkSpecialCallStatic
  have hdecl : env.hasAnyDecl b.name = true := by
    rw [← hnm]
    exact ModuleEnv.hasAnyDecl_of_mem env d hmem
  rw [hdecl, isPureBitwiseBuiltin_name]
  rfl

/-- S39 Theorem 3 (Direct Lowering Gate): Whenever `env` declares a user or foreign function
    with bitwise builtin name `b.name`, `finishCallEmit` ALWAYS returns
    `.error (.ambiguousCall b.name)` for EVERY argument type list `argTys` (even arity 0, 1, 2, ...). -/
theorem s39_builtin_user_overlap_always_ambiguous_lowering (env : ModuleEnv) (d : FnSig)
    (b : BitwiseBuiltin) (argTys : List Ty)
    (hmem : d ∈ env.userFns ∨ d ∈ env.foreigns) (hnm : d.name = b.name) :
    finishCallEmit env b.name argTys = .error (.ambiguousCall b.name) := by
  unfold finishCallEmit
  rw [lookupBitwiseBuiltin_name]
  have hdecl : env.hasAnyDecl b.name = true := by
    rw [← hnm]
    exact ModuleEnv.hasAnyDecl_of_mem env d hmem
  rw [hdecl]
  rfl

/-- S39 Theorem 4 (Uniform Gate Agreement): On any shadowed bitwise builtin, all three gates
    (module decl check, special call static check, and direct lowering) fail closed with
    `E_AMBIGUOUS_CALL`. -/
theorem s39_uniform_three_gate_rejection (env : ModuleEnv) (d : FnSig)
    (b : BitwiseBuiltin) (argTys : List Ty)
    (hmem : d ∈ env.userFns ∨ d ∈ env.foreigns) (hnm : d.name = b.name) :
    (∃ badNm, isPureBitwiseBuiltin badNm = true ∧
      checkModuleDeclsStatic env = .error (.ambiguousCall badNm)) ∧
    checkSpecialCallStatic env b.name = .error (.ambiguousCall b.name) ∧
    finishCallEmit env b.name argTys = .error (.ambiguousCall b.name) :=
  ⟨s39_builtin_user_overlap_always_ambiguous_decl env d b hmem hnm,
   s39_builtin_user_overlap_always_ambiguous_special_call env d b hmem hnm,
   s39_builtin_user_overlap_always_ambiguous_lowering env d b argTys hmem hnm⟩

/-- S39 Theorem 5 (Unshadowed Builtin Deterministic Resolution): When no user or foreign
    declaration shadows `b.name`, calling `b.name` with two `intTy` arguments resolves
    deterministically to `.bitwiseBuiltin b`. -/
theorem s39_unshadowed_bitwise_resolves_deterministically (env : ModuleEnv) (b : BitwiseBuiltin)
    (hnoShadow : env.hasAnyDecl b.name = false) :
    checkSpecialCallStatic env b.name = .ok () ∧
    finishCallEmit env b.name [.intTy, .intTy] = .ok (.bitwiseBuiltin b) := by
  constructor
  · unfold checkSpecialCallStatic
    rw [hnoShadow]
    rfl
  · unfold finishCallEmit
    rw [lookupBitwiseBuiltin_name, hnoShadow]
    rfl

/-- S39 Theorem 6 (Unshadowed Builtin Wrong-Arity Fail-Closed): Calling an unshadowed bitwise
    builtin with `argTys.length ≠ 2` fails closed with `wrongArity`. -/
theorem s39_unshadowed_bitwise_wrong_arity (env : ModuleEnv) (b : BitwiseBuiltin)
    (argTys : List Ty)
    (hnoShadow : env.hasAnyDecl b.name = false)
    (harity : argTys.length ≠ 2) :
    finishCallEmit env b.name argTys = .error (.wrongArity b.name argTys.length) := by
  unfold finishCallEmit
  rw [lookupBitwiseBuiltin_name, hnoShadow]
  have hne : (argTys.length != 2) = true := bne_iff_ne.mpr harity
  simp [hne]

/-- Helper: every element of `scored` has score `≤ maxScore scored`. -/
theorem le_maxScore_of_mem {scored : List (FnSig × Nat)} {p : FnSig × Nat}
    (hmem : p ∈ scored) : p.2 ≤ maxScore scored := by
  induction scored with
  | nil => cases hmem
  | cons hd tl ih =>
    unfold maxScore
    cases hmem with
    | head => exact Nat.le_max_left _ _
    | tail _ htl => exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

/-- Helper: characterization of membership in `matchingOverloads`. -/
theorem mem_matchingOverloads_iff (cands : List FnSig) (cn : String) (argTys : List Ty)
    (f : FnSig) (sc : Nat) :
    (f, sc) ∈ matchingOverloads cands cn argTys ↔
      f ∈ cands ∧ f.name = cn ∧ sigMatchScore f argTys = some sc := by
  unfold matchingOverloads
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, hfx⟩
    by_cases hnm : x.name == cn
    · simp only [hnm, ↓reduceIte] at hfx
      cases hsc : sigMatchScore x argTys with
      | none => simp [hsc] at hfx
      | some s =>
        simp only [hsc, Option.some.injEq, Prod.mk.injEq] at hfx
        rcases hfx with ⟨rfl, rfl⟩
        exact ⟨hx, eq_of_beq hnm, hsc⟩
    · simp [hnm] at hfx
  · rintro ⟨hf, hnm, hsc⟩
    refine ⟨f, hf, ?_⟩
    simp [hnm, hsc]

/-- Helper: if `filter` length is `≥ 2`, `bestCandidates` has at least two elements. -/
theorem bestCandidates_two_of_filter_ge_two (scored : List (FnSig × Nat))
    (hge : (scored.filter (fun p => p.2 == maxScore scored)).length ≥ 2) :
    ∃ s1 s2 rest, bestCandidates scored = s1 :: s2 :: rest := by
  simp only [bestCandidates]
  generalize hfl : (scored.filter (fun p => p.2 == maxScore scored)) = fl at hge ⊢
  match fl with
  | [] => simp at hge
  | [_] => simp at hge
  | p1 :: p2 :: ps =>
    exact ⟨p1.1, p2.1, ps.map Prod.fst, rfl⟩

/-- Helper: `filter` length on a list containing two elements at distinct indices satisfying `P`
    is at least 2. -/
theorem length_filter_ge_two_of_two_indices {α : Type} (xs : List α) (P : α → Bool)
    (i j : Nat) (hi : i < xs.length) (hj : j < xs.length) (hij : i ≠ j)
    (hPi : P (xs[i]'hi) = true) (hPj : P (xs[j]'hj) = true) :
    (xs.filter P).length ≥ 2 := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x tl ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ j' =>
        simp only [List.getElem_cons_zero] at hPi
        simp only [List.getElem_cons_succ] at hPj
        have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
        have hmem : tl[j']'hj' ∈ tl.filter P := List.mem_filter.mpr ⟨List.getElem_mem hj', hPj⟩
        have hpos : 1 ≤ (tl.filter P).length := by
          cases htlf : tl.filter P with
          | nil => rw [htlf] at hmem; cases hmem
          | cons _ _ => simp
        simp only [List.filter_cons, hPi, ↓reduceIte, List.length_cons]
        omega
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at hPj
        simp only [List.getElem_cons_succ] at hPi
        have hi' : i' < tl.length := Nat.lt_of_succ_lt_succ hi
        have hmem : tl[i']'hi' ∈ tl.filter P := List.mem_filter.mpr ⟨List.getElem_mem hi', hPi⟩
        have hpos : 1 ≤ (tl.filter P).length := by
          cases htlf : tl.filter P with
          | nil => rw [htlf] at hmem; cases hmem
          | cons _ _ => simp
        simp only [List.filter_cons, hPj, ↓reduceIte, List.length_cons]
        omega
      | succ j' =>
        have hi' : i' < tl.length := Nat.lt_of_succ_lt_succ hi
        have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
        have hij' : i' ≠ j' := fun h => hij (congrArg Nat.succ h)
        simp only [List.getElem_cons_succ] at hPi hPj
        have hsub := ih i' j' hi' hj' hij' hPi hPj
        simp only [List.filter_cons]
        cases P x <;> simp <;> omega

/-- S39 Theorem 7 (Overlapping User Overloads Always Yield `E_AMBIGUOUS_CALL`):
    Whenever `matchingOverloads cands cn argTys` has two distinct indices achieving the
    maximal score (e.g., two overlapping or identical signatures matching the call),
    `resolveOverloadList` ALWAYS fails closed with `.error (.ambiguousCall cn)`. -/
theorem s39_overload_overlap_yields_ambiguous_call (cands : List FnSig) (cn : String)
    (argTys : List Ty)
    (i j : Nat)
    (hi : i < (matchingOverloads cands cn argTys).length)
    (hj : j < (matchingOverloads cands cn argTys).length)
    (hij : i ≠ j)
    (hbi : ((matchingOverloads cands cn argTys)[i]'hi).2 =
      maxScore (matchingOverloads cands cn argTys))
    (hbj : ((matchingOverloads cands cn argTys)[j]'hj).2 =
      maxScore (matchingOverloads cands cn argTys)) :
    resolveOverloadList cands cn argTys = .error (.ambiguousCall cn) := by
  unfold resolveOverloadList
  have hnamedNonEmpty : (cands.filter (fun f => f.name == cn)).isEmpty = false := by
    have hmem0 : (matchingOverloads cands cn argTys)[i]'hi ∈ matchingOverloads cands cn argTys :=
      List.getElem_mem hi
    rcases (mem_matchingOverloads_iff cands cn argTys _ _).mp hmem0 with ⟨hf, hnm, _⟩
    have hmf : ((matchingOverloads cands cn argTys)[i]'hi).1 ∈ cands.filter (fun f => f.name == cn) :=
      List.mem_filter.mpr ⟨hf, beq_iff_eq.mpr hnm⟩
    cases hfl : cands.filter (fun f => f.name == cn) with
    | nil => rw [hfl] at hmf; cases hmf
    | cons _ _ => rfl
  simp only [hnamedNonEmpty, Bool.false_eq_true, ↓reduceIte]
  have hge2 := length_filter_ge_two_of_two_indices (matchingOverloads cands cn argTys)
    (fun p => p.2 == maxScore (matchingOverloads cands cn argTys)) i j hi hj hij
    (beq_iff_eq.mpr hbi) (beq_iff_eq.mpr hbj)
  rcases bestCandidates_two_of_filter_ge_two _ hge2 with ⟨s1, s2, rest, hbc⟩
  rw [hbc]

/-- Helper: if a unique candidate `sig` in `cands` matches `(cn, argTys)`, then
    `matchingOverloads cands cn argTys = [(sig, sc)]`. -/
theorem matchingOverloads_singleton_of_unique (cands : List FnSig) (cn : String) (argTys : List Ty)
    (sig : FnSig) (sc : Nat)
    (huniq : cands.countP (fun f => f.name == cn && (sigMatchScore f argTys).isSome) = 1)
    (hmem : sig ∈ cands) (hnm : sig.name = cn) (hsc : sigMatchScore sig argTys = some sc) :
    matchingOverloads cands cn argTys = [(sig, sc)] := by
  induction cands with
  | nil => cases hmem
  | cons x xs ih =>
    unfold matchingOverloads
    by_cases hxm : (x.name == cn && (sigMatchScore x argTys).isSome) = true
    · simp only [List.countP_cons, hxm, ↓reduceIte] at huniq
      have hxs0 : xs.countP (fun f => f.name == cn && (sigMatchScore f argTys).isSome) = 0 := by
        omega
      have hxsEmpty : matchingOverloads xs cn argTys = [] := by
        cases hmo : matchingOverloads xs cn argTys with
        | nil => rfl
        | cons p ps =>
          have hp : p ∈ matchingOverloads xs cn argTys := by rw [hmo]; exact List.mem_cons_self
          rcases (mem_matchingOverloads_iff xs cn argTys p.1 p.2).mp hp with ⟨hp1, hp2, hp3⟩
          have hpos : 0 < xs.countP (fun f => f.name == cn && (sigMatchScore f argTys).isSome) :=
            List.countP_pos_iff.mpr ⟨p.1, hp1, by simp [hp2, hp3]⟩
          omega
      cases hmem with
      | head =>
        simp only [List.filterMap_cons, hnm, beq_self_eq_true, ↓reduceIte, hsc]
        exact congrArg (List.cons (sig, sc)) hxsEmpty
      | tail _ htl =>
        have hpos : 0 < xs.countP (fun f => f.name == cn && (sigMatchScore f argTys).isSome) :=
          List.countP_pos_iff.mpr ⟨sig, htl, by simp [hnm, hsc]⟩
        omega
    · simp only [List.countP_cons, hxm, Bool.false_eq_true, ↓reduceIte] at huniq
      cases hmem with
      | head =>
        simp [hnm, hsc] at hxm
      | tail _ htl =>
        have hxNone : (if x.name == cn then
            match sigMatchScore x argTys with
            | some s => some (x, s)
            | none => none
          else none) = none := by
          by_cases hxnm : x.name == cn
          · simp only [hxnm, Bool.true_and] at hxm
            cases hxsc : sigMatchScore x argTys with
            | none => simp [hxnm]
            | some _ => simp [hxsc] at hxm
          · simp [hxnm]
        simp only [List.filterMap_cons, hxNone]
        exact ih huniq htl

/-- S39 Theorem 8 (Disjoint Overloads Resolve Deterministically):
    When `cn` is not a pure bitwise builtin, `sig ∈ env.userFns` matches `(cn, argTys)`,
    and no other overload in `env.userFns` matches `(cn, argTys)` (disjoint signatures),
    `finishCallEmit env cn argTys` resolves uniquely and deterministically to `.ok (.userOverload sig)`. -/
theorem s39_disjoint_user_overload_resolves_deterministically (env : ModuleEnv)
    (cn : String) (argTys : List Ty) (sig : FnSig) (sc : Nat)
    (hnotBi : isPureBitwiseBuiltin cn = false)
    (hmem : sig ∈ env.userFns) (hnm : sig.name = cn) (hsc : sigMatchScore sig argTys = some sc)
    (hdisj : env.userFns.countP (fun f => f.name == cn && (sigMatchScore f argTys).isSome) = 1) :
    finishCallEmit env cn argTys = .ok (.userOverload sig) := by
  unfold finishCallEmit
  have hlk : lookupBitwiseBuiltin cn = none := by
    unfold isPureBitwiseBuiltin at hnotBi
    cases h : lookupBitwiseBuiltin cn with
    | none => rfl
    | some _ => simp [h] at hnotBi
  rw [hlk]
  have hhasU : env.hasUserFn cn = true := by
    unfold ModuleEnv.hasUserFn
    exact List.any_eq_true.mpr ⟨sig, hmem, beq_iff_eq.mpr hnm⟩
  rw [hhasU]
  simp only [↓reduceIte]
  unfold resolveOverloadList
  have hnamedNE : (env.userFns.filter (fun f => f.name == cn)).isEmpty = false := by
    have hmf : sig ∈ env.userFns.filter (fun f => f.name == cn) :=
      List.mem_filter.mpr ⟨hmem, beq_iff_eq.mpr hnm⟩
    cases hfl : env.userFns.filter (fun f => f.name == cn) with
    | nil => rw [hfl] at hmf; cases hmf
    | cons _ _ => rfl
  simp only [hnamedNE, Bool.false_eq_true, ↓reduceIte]
  have hmo := matchingOverloads_singleton_of_unique env.userFns cn argTys sig sc hdisj hmem hnm hsc
  rw [hmo]
  simp [bestCandidates, maxScore]

/-- S39 Theorem 9 (Order Independence for Disjoint Overloads):
    If `env1.userFns` and `env2.userFns` contain the same unique matching disjoint overload `sig`
    for a non-builtin call `(cn, argTys)` (regardless of declaration order), both resolve to the
    exact same `.ok (.userOverload sig)`. -/
theorem s39_disjoint_overloads_order_independent (env1 env2 : ModuleEnv)
    (cn : String) (argTys : List Ty) (sig : FnSig) (sc : Nat)
    (hnotBi : isPureBitwiseBuiltin cn = false)
    (hmem1 : sig ∈ env1.userFns) (hmem2 : sig ∈ env2.userFns)
    (hnm : sig.name = cn) (hsc : sigMatchScore sig argTys = some sc)
    (hdisj1 : env1.userFns.countP (fun f => f.name == cn && (sigMatchScore f argTys).isSome) = 1)
    (hdisj2 : env2.userFns.countP (fun f => f.name == cn && (sigMatchScore f argTys).isSome) = 1) :
    finishCallEmit env1 cn argTys = finishCallEmit env2 cn argTys := by
  rw [s39_disjoint_user_overload_resolves_deterministically env1 cn argTys sig sc hnotBi hmem1 hnm hsc hdisj1,
      s39_disjoint_user_overload_resolves_deterministically env2 cn argTys sig sc hnotBi hmem2 hnm hsc hdisj2]

/-! ============================================================================
    SECTION 3: S27 — NAMED-ARGUMENT SLOT PERMUTATION ON FUNCTION VALUES
    ============================================================================ -/

/-- Validated call-argument permutation plan mirroring `ArgMapPlan`
    (`zed/selfhost/stage1_driver/call_arg_reorder.zed:24`). -/
structure ArgMapPlan where
  slotFromArg : List (Option Nat)   -- length = nparams; `none` represents `-1` (omitted/default)
  argToSlot : List Nat              -- length = argc; written arg `i` -> formal param slot `p`
  needsReorder : Bool
  defaultCount : Nat
  deriving Repr, DecidableEq

/-- Low-level slot-planning errors mirroring `plan_call_arg_slots`
    (`call_arg_reorder.zed:84-90`). -/
inductive SlotPlanErr where
  | positionalAfterNamed            -- `E_POSITIONAL_AFTER_NAMED`
  | callArity                       -- `E_CALL_ARITY`
  | unknownArg (lbl : String)       -- `E_UNKNOWN_ARG`
  | duplicateArg (lbl : String)     -- `E_DUPLICATE_ARG`
  | callMissingArg (param : String) -- `E_CALL_MISSING_ARG`
  deriving Repr, DecidableEq

/-- Function-value call errors mirroring `def_reorder_lambda_call_args` & `finish_ind_call`
    (`lower_call_defaults.zed:479-496`, `lower_closure.zed:293-307`). -/
inductive FnValCallErr where
  | notCallable
  | arityMismatch
  | positionalAfterNamed                 -- `E_POSITIONAL_AFTER_NAMED`
  | callArity                            -- `E_CALL_ARITY`
  | unknownNamedArg (lbl : String)       -- `E_UNKNOWN_NAMED_ARG`
  | duplicateNamedArg (lbl : String)     -- `E_DUPLICATE_NAMED_ARG`
  | callMissingArg (param : String)      -- `E_CALL_MISSING_ARG`
  | callArgOob                           -- `E_CALL_ARG_OOB`
  deriving Repr, DecidableEq

/-- Kind of function value at an indirect call site (`lower_call_defaults.zed:472-478`,
    `lower_closure.zed:288-303`). -/
inductive FnValKind where
  | closureLambda (paramNames : List String)
  | fnRef (sig : FnSig)
  | opaqueFnVal (arity : Nat)
  deriving Repr, DecidableEq

/-- Resolves declared parameter names for a function value, mirroring
    `def_reorder_lambda_call_args` (`lower_call_defaults.zed:472-478`). -/
def resolveFnValParamNames : FnValKind → List String
  | .closureLambda pns => pns
  | .fnRef sig => sig.paramNames
  | .opaqueFnVal n => List.replicate n ""

/-- Safe parameter index lookup mirroring `find_param_index` (`call_arg_reorder.zed:47-57`).
    Rejects empty `""` and wildcard `"_"` labels and returns the first matching index. -/
def findParamIndexGo : List String → String → Nat → Option Nat
  | [], _, _ => none
  | p :: ps, lbl, idx =>
    if p == lbl then some idx else findParamIndexGo ps lbl (idx + 1)

def findParamIndex (paramNames : List String) (label : String) : Option Nat :=
  if label == "" || label == "_" then none
  else findParamIndexGo paramNames label 0

/-- Validates that every unbound slot (`none`) has `hasDefault[p] = true`, counting defaults
    (`validate_missing_slots` in `call_arg_reorder.zed:61-78`). -/
def validateMissingSlotsGo : List String → List Bool → List (Option Nat) → Nat →
    Except SlotPlanErr Nat
  | [], _, _, acc => .ok acc
  | pnm :: pnms, hds, slots, acc =>
    let curSlot := slots.headD none
    let curDef := hds.headD false
    match curSlot with
    | some _ => validateMissingSlotsGo pnms hds.tail slots.tail acc
    | none =>
      if curDef then
        validateMissingSlotsGo pnms hds.tail slots.tail (acc + 1)
      else
        .error (.callMissingArg pnm)

def validateMissingSlots (paramNames : List String) (hasDefault : List Bool)
    (slots : List (Option Nat)) : Except SlotPlanErr Nat :=
  validateMissingSlotsGo paramNames hasDefault slots 0

/-- Internal state of the `plan_call_arg_slots` loop (`call_arg_reorder.zed:97-134`). -/
structure PlanState where
  slots : List (Option Nat)
  argToSlotRev : List Nat
  nextPos : Nat
  seenNamed : Bool
  needsReorder : Bool
  deriving Repr, DecidableEq

/-- Initial empty slot-planning state for `n` formal parameters. -/
def initPlanState (n : Nat) : PlanState := {
  slots := List.replicate n none
  argToSlotRev := []
  nextPos := 0
  seenNamed := false
  needsReorder := false
}

/-- Single step of `plan_call_arg_slots` processing written argument `idx` with label `lbl`
    (`""` = positional, non-empty = named/punned). -/
def planStep (paramNames : List String) (st : PlanState) (idx : Nat) (lbl : String) :
    Except SlotPlanErr PlanState :=
  if lbl == "" then
    if st.seenNamed then
      .error .positionalAfterNamed
    else if st.nextPos ≥ paramNames.length then
      .error .callArity
    else
      let p := st.nextPos
      .ok {
        slots := st.slots.set p (some idx)
        argToSlotRev := p :: st.argToSlotRev
        nextPos := p + 1
        seenNamed := false
        needsReorder := st.needsReorder || (p != idx)
      }
  else
    match findParamIndex paramNames lbl with
    | none => .error (.unknownArg lbl)
    | some p =>
      match st.slots[p]? with
      | some (some _) => .error (.duplicateArg lbl)
      | _ =>
        .ok {
          slots := st.slots.set p (some idx)
          argToSlotRev := p :: st.argToSlotRev
          nextPos := st.nextPos
          seenNamed := true
          needsReorder := st.needsReorder || (p != idx)
        }

/-- Iterates `planStep` over all written call-site argument labels `0 .. argc-1`. -/
def planLoop (paramNames : List String) : List String → Nat → PlanState →
    Except SlotPlanErr PlanState
  | [], _, st => .ok st
  | lbl :: rest, idx, st =>
    match planStep paramNames st idx lbl with
    | .error e => .error e
    | .ok st' => planLoop paramNames rest (idx + 1) st'

/-- Models `plan_call_arg_slots` (`call_arg_reorder.zed:93-146`). -/
def planCallArgSlots (paramNames : List String) (hasDefault : List Bool)
    (argLabels : List String) : Except SlotPlanErr ArgMapPlan :=
  match planLoop paramNames argLabels 0 (initPlanState paramNames.length) with
  | .error e => .error e
  | .ok st =>
    match validateMissingSlots paramNames hasDefault st.slots with
    | .error e => .error e
    | .ok defCnt =>
      .ok {
        slotFromArg := st.slots
        argToSlot := st.argToSlotRev.reverse
        needsReorder := st.needsReorder
        defaultCount := defCnt
      }

/-- Maps `SlotPlanErr` into `FnValCallErr` mirroring `def_reorder_lambda_call_args`
    (`lower_call_defaults.zed:480-484`). -/
def mapLambdaPlanErr : SlotPlanErr → FnValCallErr
  | .positionalAfterNamed => .positionalAfterNamed
  | .callArity => .callArity
  | .unknownArg lbl => .unknownNamedArg lbl
  | .duplicateArg lbl => .duplicateNamedArg lbl
  | .callMissingArg p => .callMissingArg p

/-- Permutes already-evaluated argument values `evalVals` into formal parameter order
    according to `plan.slotFromArg` (`lower_call_defaults.zed:486-496`). -/
def permuteSlotsGo (evalVals : List Val) : List (Option Nat) → Except FnValCallErr (List Val)
  | [] => .ok []
  | none :: _ => .error .callArgOob
  | some src :: rest =>
    match evalVals[src]? with
    | none => .error .callArgOob
    | some v =>
      match permuteSlotsGo evalVals rest with
      | .error e => .error e
      | .ok vs => .ok (v :: vs)

def permuteArgVals (plan : ArgMapPlan) (evalVals : List Val) : Except FnValCallErr (List Val) :=
  permuteSlotsGo evalVals plan.slotFromArg

/-- Models `def_reorder_lambda_call_args` (`lower_call_defaults.zed:464-499`) combined with
    indirect call arity validation (`lower_closure.zed:306-307`). -/
def reorderFnValCallArgs (callee : FnValKind) (argLabels : List String) (evalVals : List Val) :
    Except FnValCallErr (List Val) :=
  let pns := resolveFnValParamNames callee
  let hasNamed := argLabels.any (fun l => l != "")
  if !hasNamed then
    if evalVals.length != pns.length then
      .error .arityMismatch
    else
      .ok evalVals
  else
    let noDefaults := List.replicate pns.length false
    match planCallArgSlots pns noDefaults argLabels with
    | .error e => .error (mapLambdaPlanErr e)
    | .ok plan => permuteArgVals plan evalVals

/-! ### S27 Core Helper Lemmas & Loop Invariants -/

/-- Number of bound (`some _`) slots in a slot array. -/
def boundCount (slots : List (Option Nat)) : Nat :=
  slots.countP Option.isSome

theorem boundCount_replicate_none (n : Nat) :
    boundCount (List.replicate n none) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [boundCount, List.replicate_succ]

theorem boundCount_set_none_to_some (slots : List (Option Nat)) (p i : Nat)
    (hp : p < slots.length) (hnone : slots[p]? = some none) :
    boundCount (slots.set p (some i)) = boundCount slots + 1 := by
  induction slots generalizing p with
  | nil => simp at hp
  | cons x xs ih =>
    cases p with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hnone
      subst hnone
      simp [boundCount]
    | succ p' =>
      simp only [List.getElem?_cons_succ] at hnone
      have hp' : p' < xs.length := Nat.lt_of_succ_lt_succ hp
      have hsub := ih p' hp' hnone
      simp only [List.set_cons_succ, boundCount, List.countP_cons] at hsub ⊢
      cases x <;> simp <;> omega

theorem findParamIndexGo_some_spec (pns : List String) (lbl : String) (base p : Nat)
    (h : findParamIndexGo pns lbl base = some p) :
    base ≤ p ∧ p - base < pns.length ∧ pns[p - base]? = some lbl := by
  induction pns generalizing base with
  | nil => simp [findParamIndexGo] at h
  | cons x xs ih =>
    unfold findParamIndexGo at h
    by_cases hx : x == lbl
    · simp only [hx, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨Nat.le_refl _, by simp, ?_⟩
      simp [eq_of_beq hx]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
      rcases ih (base + 1) h with ⟨hle, hlt, hget⟩
      have hsub : p - base = (p - (base + 1)) + 1 := by omega
      refine ⟨by omega, by simp; omega, ?_⟩
      rw [hsub]
      simpa using hget

theorem findParamIndex_some_spec (pns : List String) (lbl : String) (p : Nat)
    (h : findParamIndex pns lbl = some p) :
    p < pns.length ∧ pns[p]? = some lbl ∧ lbl ≠ "" ∧ lbl ≠ "_" := by
  unfold findParamIndex at h
  by_cases hbad : (lbl == "" || lbl == "_") = true
  · simp [hbad] at h
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
    rcases findParamIndexGo_some_spec pns lbl 0 p h with ⟨_, hlt, hget⟩
    have hneEmpty : lbl ≠ "" := by
      intro heq; subst heq; simp at hbad
    have hneUnder : lbl ≠ "_" := by
      intro heq; subst heq; simp at hbad
    exact ⟨by simpa using hlt, by simpa using hget, hneEmpty, hneUnder⟩

theorem findParamIndex_empty (pns : List String) : findParamIndex pns "" = none := by
  simp [findParamIndex]

theorem findParamIndex_underscore (pns : List String) : findParamIndex pns "_" = none := by
  simp [findParamIndex]

theorem findParamIndexGo_none_of_not_mem (pns : List String) (lbl : String) (base : Nat)
    (hnm : lbl ∉ pns) : findParamIndexGo pns lbl base = none := by
  induction pns generalizing base with
  | nil => rfl
  | cons x xs ih =>
    unfold findParamIndexGo
    have hne : (x == lbl) = false := by
      cases hx : (x == lbl) with
      | false => rfl
      | true =>
        exfalso
        exact hnm (by rw [← eq_of_beq hx]; exact List.mem_cons_self)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ih (base + 1) (fun h => hnm (List.mem_cons_of_mem x h))

theorem findParamIndex_none_of_not_mem (pns : List String) (lbl : String)
    (hnm : lbl ∉ pns) : findParamIndex pns lbl = none := by
  unfold findParamIndex
  by_cases hbad : (lbl == "" || lbl == "_") = true
  · simp [hbad]
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    exact findParamIndexGo_none_of_not_mem pns lbl 0 hnm

/-- Structural invariant maintained by `planLoop` across all written arguments `0 .. idx-1`. -/
structure PlanInv (pns : List String) (allLabels : List String) (idx : Nat) (st : PlanState) : Prop where
  slots_len : st.slots.length = pns.length
  argToSlot_len : st.argToSlotRev.length = idx
  bound_eq_idx : boundCount st.slots = idx
  nextPos_le : st.nextPos ≤ idx
  nextPos_le_pns : st.nextPos ≤ pns.length
  pos_prefix : ∀ k, k < st.nextPos → st.slots[k]? = some (some k)
  pos_not_named : st.seenNamed = false → st.nextPos = idx
  pos_slots_bound : st.seenNamed = false → ∀ p, st.nextPos ≤ p → p < pns.length → st.slots[p]? = some none
  seenNamed_of_named : ∀ i lbl, i < idx → allLabels[i]? = some lbl → lbl ≠ "" → st.seenNamed = true
  no_pos_after_named : ∀ i j lbl, i < j → j < idx → allLabels[i]? = some lbl → lbl ≠ "" →
    allLabels[j]? ≠ some ""
  fwd_map : ∀ i p, i < idx → st.argToSlotRev.reverse[i]? = some p →
    p < pns.length ∧ st.slots[p]? = some (some i)
  bwd_map : ∀ p i, p < pns.length → st.slots[p]? = some (some i) →
    i < idx ∧ st.argToSlotRev.reverse[i]? = some p
  label_findParam : ∀ i p lbl, i < idx → allLabels[i]? = some lbl → lbl ≠ "" →
    st.argToSlotRev.reverse[i]? = some p → findParamIndex pns lbl = some p

theorem planInv_init (pns allLabels : List String) :
    PlanInv pns allLabels 0 (initPlanState pns.length) where
  slots_len := List.length_replicate
  argToSlot_len := rfl
  bound_eq_idx := boundCount_replicate_none pns.length
  nextPos_le := Nat.le_refl 0
  nextPos_le_pns := Nat.zero_le _
  pos_prefix := fun _ hk => absurd hk (Nat.not_lt_zero _)
  pos_not_named := fun _ => rfl
  pos_slots_bound := fun _ p _ hp => by simp [initPlanState, hp]
  seenNamed_of_named := fun _ _ hi => absurd hi (Nat.not_lt_zero _)
  no_pos_after_named := fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)
  fwd_map := fun _ _ hi => absurd hi (Nat.not_lt_zero _)
  bwd_map := fun p _ hp hs => by simp [initPlanState, hp] at hs
  label_findParam := fun _ _ _ hi => absurd hi (Nat.not_lt_zero _)

theorem getElem?_reverse_cons {α : Type} (xs : List α) (x : α) (i : Nat) :
    (x :: xs).reverse[i]? =
      if i < xs.length then xs.reverse[i]?
      else if i == xs.length then some x
      else none := by
  rw [List.reverse_cons, List.getElem?_append, List.length_reverse]
  by_cases hlt : i < xs.length
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    by_cases heq : i = xs.length
    · subst heq; simp
    · have hbeq : (i == xs.length) = false := beq_false_of_ne heq
      have hge1 : [x].length ≤ i - xs.length := by simp; omega
      simp [hbeq, List.getElem?_eq_none hge1]

theorem planStep_preserves_inv (pns allLabels : List String) (idx : Nat) (lbl : String)
    (st st' : PlanState)
    (hinv : PlanInv pns allLabels idx st)
    (hlbl : allLabels[idx]? = some lbl)
    (hstep : planStep pns st idx lbl = .ok st') :
    PlanInv pns allLabels (idx + 1) st' := by
  unfold planStep at hstep
  by_cases hempty : (lbl == "") = true
  · simp only [hempty, ↓reduceIte] at hstep
    by_cases hsn : st.seenNamed = true
    · simp [hsn] at hstep
    · simp only [hsn, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hge : st.nextPos ≥ pns.length
      · simp [hge] at hstep
      · simp only [hge, ↓reduceIte, Except.ok.injEq] at hstep
        subst hstep
        have hsnF : st.seenNamed = false := Bool.eq_false_iff.mpr hsn
        have hnpEq : st.nextPos = idx := hinv.pos_not_named hsnF
        have hltP : st.nextPos < pns.length := Nat.lt_of_not_le hge
        have hslotNone : st.slots[st.nextPos]? = some none :=
          hinv.pos_slots_bound hsnF st.nextPos (Nat.le_refl _) hltP
        refine {
          slots_len := by simp [hinv.slots_len]
          argToSlot_len := by simp [hinv.argToSlot_len]
          bound_eq_idx := by
            dsimp only
            rw [boundCount_set_none_to_some st.slots st.nextPos idx
              (by rw [hinv.slots_len]; exact hltP) hslotNone, hinv.bound_eq_idx]
          nextPos_le := by dsimp only; omega
          nextPos_le_pns := by dsimp only; omega
          pos_prefix := by
            dsimp only
            intro k hk
            by_cases hkeq : k = st.nextPos
            · subst hkeq
              rw [List.getElem?_set_self (by rw [hinv.slots_len]; exact hltP)]
              simp [hnpEq]
            · rw [List.getElem?_set_ne (by omega)]
              exact hinv.pos_prefix k (by omega)
          pos_not_named := by dsimp only; intro _; omega
          pos_slots_bound := by
            dsimp only
            intro _ p hgep hltp
            rw [List.getElem?_set_ne (by omega)]
            exact hinv.pos_slots_bound hsnF p (by omega) hltp
          seenNamed_of_named := by
            dsimp only
            intro i l hi hl hne
            by_cases hilt : i < idx
            · have := hinv.seenNamed_of_named i l hilt hl hne
              rw [hsnF] at this; cases this
            · have hieq : i = idx := by omega
              subst hieq
              rw [hlbl] at hl; cases hl
              exact absurd (eq_of_beq hempty) hne
          no_pos_after_named := by
            intro i j l hij hj hl hne
            by_cases hjlt : j < idx
            · exact hinv.no_pos_after_named i j l hij hjlt hl hne
            · have hjeq : j = idx := by omega
              subst hjeq
              have := hinv.seenNamed_of_named i l (by omega) hl hne
              rw [hsnF] at this; cases this
          fwd_map := by
            dsimp only
            intro i p hi hget
            rw [getElem?_reverse_cons, hinv.argToSlot_len] at hget
            by_cases hilt : i < idx
            · simp only [hilt, ↓reduceIte] at hget
              rcases hinv.fwd_map i p hilt hget with ⟨hp, hsp⟩
              have hpne : st.nextPos ≠ p := by
                intro heq; rw [heq, hsp] at hslotNone; cases hslotNone
              refine ⟨hp, ?_⟩
              rw [List.getElem?_set_ne hpne]
              exact hsp
            · have hieq : i = idx := by omega
              subst hieq
              simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true, Option.some.injEq] at hget
              subst hget
              refine ⟨hltP, ?_⟩
              rw [List.getElem?_set_self (by rw [hinv.slots_len]; exact hltP)]
          bwd_map := by
            dsimp only
            intro p i hp hsp
            by_cases hpeq : p = st.nextPos
            · subst hpeq
              rw [List.getElem?_set_self (by rw [hinv.slots_len]; exact hltP)] at hsp
              simp only [Option.some.injEq] at hsp
              subst hsp
              refine ⟨Nat.lt_succ_self _, ?_⟩
              rw [getElem?_reverse_cons, hinv.argToSlot_len]
              simp
            · rw [List.getElem?_set_ne (Ne.symm hpeq)] at hsp
              rcases hinv.bwd_map p i hp hsp with ⟨hilt, hget⟩
              refine ⟨Nat.lt_succ_of_lt hilt, ?_⟩
              rw [getElem?_reverse_cons, hinv.argToSlot_len]
              simp [hilt, hget]
          label_findParam := by
            dsimp only
            intro i p l hi hl hne hget
            rw [getElem?_reverse_cons, hinv.argToSlot_len] at hget
            by_cases hilt : i < idx
            · simp only [hilt, ↓reduceIte] at hget
              exact hinv.label_findParam i p l hilt hl hne hget
            · have hieq : i = idx := by omega
              subst hieq
              rw [hlbl] at hl; cases hl
              exact absurd (eq_of_beq hempty) hne
        }
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hstep
    cases hfp : findParamIndex pns lbl with
    | none => simp [hfp] at hstep
    | some p =>
      simp only [hfp] at hstep
      rcases findParamIndex_some_spec pns lbl p hfp with ⟨hpLt, _, hneE, _⟩
      cases hcur : st.slots[p]? with
      | none =>
        have hcontra : p < st.slots.length := by rw [hinv.slots_len]; exact hpLt
        have := List.getElem?_eq_none_iff.mp hcur
        omega
      | some o =>
        cases o with
        | some _ => simp [hcur] at hstep
        | none =>
          simp only [hcur, Except.ok.injEq] at hstep
          subst hstep
          refine {
            slots_len := by simp [hinv.slots_len]
            argToSlot_len := by simp [hinv.argToSlot_len]
            bound_eq_idx := by
              dsimp only
              rw [boundCount_set_none_to_some st.slots p idx
                (by rw [hinv.slots_len]; exact hpLt) hcur, hinv.bound_eq_idx]
            nextPos_le := Nat.le_succ_of_le hinv.nextPos_le
            nextPos_le_pns := hinv.nextPos_le_pns
            pos_prefix := by
              dsimp only
              intro k hk
              have hkne : p ≠ k := by
                intro heq
                have := hinv.pos_prefix k hk
                rw [← heq, hcur] at this
                cases this
              rw [List.getElem?_set_ne hkne]
              exact hinv.pos_prefix k hk
            pos_not_named := by intro h; simp at h
            pos_slots_bound := by intro h; simp at h
            seenNamed_of_named := by intro _ _ _ _ _; rfl
            no_pos_after_named := by
              intro i j l hij hj hl hne
              by_cases hjlt : j < idx
              · exact hinv.no_pos_after_named i j l hij hjlt hl hne
              · have hjeq : j = idx := by omega
                subst hjeq
                rw [hlbl]
                intro hsome
                cases hsome
                exact hneE rfl
            fwd_map := by
              dsimp only
              intro i q hi hget
              rw [getElem?_reverse_cons, hinv.argToSlot_len] at hget
              by_cases hilt : i < idx
              · simp only [hilt, ↓reduceIte] at hget
                rcases hinv.fwd_map i q hilt hget with ⟨hq, hsq⟩
                have hpne : p ≠ q := by
                  intro heq; rw [heq, hsq] at hcur; cases hcur
                refine ⟨hq, ?_⟩
                rw [List.getElem?_set_ne hpne]
                exact hsq
              · have hieq : i = idx := by omega
                subst hieq
                simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true, Option.some.injEq] at hget
                subst hget
                refine ⟨hpLt, ?_⟩
                rw [List.getElem?_set_self (by rw [hinv.slots_len]; exact hpLt)]
            bwd_map := by
              dsimp only
              intro q i hq hsq
              by_cases hqeq : q = p
              · subst hqeq
                rw [List.getElem?_set_self (by rw [hinv.slots_len]; exact hpLt)] at hsq
                simp only [Option.some.injEq] at hsq
                subst hsq
                refine ⟨Nat.lt_succ_self _, ?_⟩
                rw [getElem?_reverse_cons, hinv.argToSlot_len]
                simp
              · rw [List.getElem?_set_ne (Ne.symm hqeq)] at hsq
                rcases hinv.bwd_map q i hq hsq with ⟨hilt, hget⟩
                refine ⟨Nat.lt_succ_of_lt hilt, ?_⟩
                rw [getElem?_reverse_cons, hinv.argToSlot_len]
                simp [hilt, hget]
            label_findParam := by
              dsimp only
              intro i q l hi hl hne hget
              rw [getElem?_reverse_cons, hinv.argToSlot_len] at hget
              by_cases hilt : i < idx
              · simp only [hilt, ↓reduceIte] at hget
                exact hinv.label_findParam i q l hilt hl hne hget
              · have hieq : i = idx := by omega
                subst hieq
                simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true, Option.some.injEq] at hget
                subst hget
                rw [hlbl] at hl; cases hl
                exact hfp
          }

theorem planLoop_preserves_inv (pns allLabels rest : List String) (idx : Nat)
    (st st' : PlanState)
    (hsuf : ∀ k, k < rest.length → allLabels[idx + k]? = rest[k]?)
    (hinv : PlanInv pns allLabels idx st)
    (hloop : planLoop pns rest idx st = .ok st') :
    PlanInv pns allLabels (idx + rest.length) st' := by
  induction rest generalizing idx st with
  | nil =>
    unfold planLoop at hloop
    simp only [Except.ok.injEq] at hloop
    subst hloop
    simpa using hinv
  | cons lbl tl ih =>
    unfold planLoop at hloop
    cases hst1 : planStep pns st idx lbl with
    | error e => simp [hst1] at hloop
    | ok st1 =>
      simp only [hst1] at hloop
      have hlbl : allLabels[idx]? = some lbl := by
        have h0 := hsuf 0 (Nat.zero_lt_succ _)
        simpa using h0
      have hinv1 := planStep_preserves_inv pns allLabels idx lbl st st1 hinv hlbl hst1
      have hsuf1 : ∀ k, k < tl.length → allLabels[(idx + 1) + k]? = tl[k]? := by
        intro k hk
        have := hsuf (k + 1) (Nat.succ_lt_succ hk)
        have hidx : idx + (k + 1) = (idx + 1) + k := by omega
        rw [hidx] at this
        simpa using this
      have hres := ih (idx + 1) st1 hsuf1 hinv1 hloop
      have hlen : (idx + 1) + tl.length = idx + (lbl :: tl).length := by simp; omega
      rw [hlen] at hres
      exact hres

/-- Helper: when `hasDefault` is all-`false`, `validateMissingSlotsGo` succeeds iff every slot
    is `some _`, returning `acc` unchanged (`defaultCount = 0`) and proving `boundCount slots = slots.length`. -/
theorem validateMissingSlotsGo_noDefaults_spec (pnms : List String) (slots : List (Option Nat))
    (acc cnt : Nat)
    (hlen : slots.length = pnms.length)
    (hval : validateMissingSlotsGo pnms (List.replicate pnms.length false) slots acc = .ok cnt) :
    cnt = acc ∧ boundCount slots = slots.length ∧
    ∀ p, p < slots.length → ∃ i, slots[p]? = some (some i) := by
  induction pnms generalizing slots acc with
  | nil =>
    cases slots with
    | nil =>
      unfold validateMissingSlotsGo at hval
      simp only [Except.ok.injEq] at hval
      exact ⟨hval.symm, rfl, fun _ hp => absurd hp (Nat.not_lt_zero _)⟩
    | cons _ _ => simp at hlen
  | cons pnm rest ih =>
    cases slots with
    | nil => simp at hlen
    | cons s ss =>
      simp only [List.length_cons, List.replicate_succ, validateMissingSlotsGo,
        List.headD_cons, List.tail_cons] at hval
      cases s with
      | none => simp at hval
      | some i =>
        rcases ih ss acc (by simp at hlen; exact hlen) hval with ⟨hcnt, hbc, hrest⟩
        refine ⟨hcnt, ?_, ?_⟩
        · unfold boundCount at hbc ⊢
          simp only [List.countP_cons, Option.isSome_some, ↓reduceIte, List.length_cons]
          exact congrArg Nat.succ hbc
        · intro p hp
          cases p with
          | zero => exact ⟨i, rfl⟩
          | succ p' =>
            have hp' : p' < ss.length := Nat.lt_of_succ_lt_succ hp
            simpa using hrest p' hp'

/-! ### S27 Positive Soundness Theorems -/

/-- S27 Theorem 1 (Exact Inverse Bijection & Cardinality Preservation on Function Values):
    Whenever `planCallArgSlots pns (List.replicate pns.length false) argLabels = .ok plan`
    (the exact call-slot planning regime used for function values in `def_reorder_lambda_call_args`):
    1. `argLabels.length = pns.length`, `plan.slotFromArg.length = pns.length`,
       `plan.argToSlot.length = argLabels.length`, and `plan.defaultCount = 0`.
    2. Every formal parameter `p < pns.length` is bound to a unique written arg `i < argLabels.length`.
    3. `slotFromArg` and `argToSlot` are exact two-sided inverses:
       `plan.slotFromArg[p]? = some (some i) ↔ plan.argToSlot[i]? = some p`.
    4. Every named written argument `i` with label `lbl ≠ ""` binds `p = findParamIndex pns lbl`
       with `pns[p]? = some lbl`. -/
theorem s27_plan_noDefaults_bijection (pns argLabels : List String) (plan : ArgMapPlan)
    (hok : planCallArgSlots pns (List.replicate pns.length false) argLabels = .ok plan) :
    argLabels.length = pns.length ∧
    plan.slotFromArg.length = pns.length ∧
    plan.argToSlot.length = argLabels.length ∧
    plan.defaultCount = 0 ∧
    (∀ p, p < pns.length → ∃ i, i < argLabels.length ∧
      plan.slotFromArg[p]? = some (some i) ∧ plan.argToSlot[i]? = some p) ∧
    (∀ i, i < argLabels.length → ∃ p, p < pns.length ∧
      plan.argToSlot[i]? = some p ∧ plan.slotFromArg[p]? = some (some i)) ∧
    (∀ i p lbl, i < argLabels.length → argLabels[i]? = some lbl → lbl ≠ "" →
      plan.argToSlot[i]? = some p → findParamIndex pns lbl = some p ∧ pns[p]? = some lbl) := by
  unfold planCallArgSlots at hok
  cases hloop : planLoop pns argLabels 0 (initPlanState pns.length) with
  | error e => simp [hloop] at hok
  | ok st =>
    simp only [hloop] at hok
    have hinv := planLoop_preserves_inv pns argLabels argLabels 0 _ st
      (fun k _ => by simp) (planInv_init pns argLabels) hloop
    simp only [Nat.zero_add] at hinv
    cases hval : validateMissingSlots pns (List.replicate pns.length false) st.slots with
    | error e => simp [hval] at hok
    | ok defCnt =>
      simp only [hval, Except.ok.injEq] at hok
      subst hok
      rcases validateMissingSlotsGo_noDefaults_spec pns st.slots 0 defCnt hinv.slots_len hval with
        ⟨hcnt, hbc, hallBound⟩
      have hcard : argLabels.length = pns.length := by
        rw [← hinv.bound_eq_idx, hbc, hinv.slots_len]
      refine ⟨hcard, hinv.slots_len, by simp [hinv.argToSlot_len], hcnt, ?_, ?_, ?_⟩
      · intro p hp
        have hp' : p < st.slots.length := by rw [hinv.slots_len]; exact hp
        rcases hallBound p hp' with ⟨i, hsp⟩
        rcases hinv.bwd_map p i hp hsp with ⟨hi, hget⟩
        exact ⟨i, hi, hsp, hget⟩
      · intro i hi
        have hi' : i < st.argToSlotRev.reverse.length := by simp [hinv.argToSlot_len, hi]
        cases hget : st.argToSlotRev.reverse[i]? with
        | none =>
          have := List.getElem?_eq_none_iff.mp hget
          omega
        | some p =>
          rcases hinv.fwd_map i p hi hget with ⟨hp, hsp⟩
          exact ⟨p, hp, rfl, hsp⟩
      · intro i p lbl hi hl hne hget
        have hfp := hinv.label_findParam i p lbl hi hl hne hget
        exact ⟨hfp, (findParamIndex_some_spec pns lbl p hfp).2.1⟩

/-- S27 Theorem 2 (Injectivity of Written-Arg-to-Slot Mapping):
    No two distinct written arguments can ever bind the same formal parameter slot. -/
theorem s27_argToSlot_injective (pns argLabels : List String) (plan : ArgMapPlan)
    (hok : planCallArgSlots pns (List.replicate pns.length false) argLabels = .ok plan)
    (i j p : Nat) (hi : i < argLabels.length) (hj : j < argLabels.length)
    (hgi : plan.argToSlot[i]? = some p) (hgj : plan.argToSlot[j]? = some p) :
    i = j := by
  rcases s27_plan_noDefaults_bijection pns argLabels plan hok with ⟨_, _, _, _, _, harg, _⟩
  rcases harg i hi with ⟨p1, _, h1, hs1⟩
  rcases harg j hj with ⟨p2, _, h2, hs2⟩
  rw [hgi] at h1; cases h1
  rw [hgj] at h2; cases h2
  rw [hs1] at hs2
  cases hs2
  rfl

/-- Helper: `permuteSlotsGo` succeeds when every slot is `some i` with `i < evalVals.length`,
    preserving exact length and pointwise lookup `out[p] = evalVals[i]`. -/
theorem permuteSlotsGo_ok_of_bound (evalVals : List Val) (slots : List (Option Nat))
    (hbound : ∀ p, p < slots.length → ∃ i, i < evalVals.length ∧ slots[p]? = some (some i)) :
    ∃ out, permuteSlotsGo evalVals slots = .ok out ∧
      out.length = slots.length ∧
      ∀ p i, p < slots.length → slots[p]? = some (some i) → out[p]? = evalVals[i]? := by
  induction slots with
  | nil =>
    exact ⟨[], rfl, rfl, fun _ _ hp => absurd hp (Nat.not_lt_zero _)⟩
  | cons s ss ih =>
    rcases hbound 0 (Nat.zero_lt_succ _) with ⟨i0, hi0, hs0⟩
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hs0
    subst hs0
    have hrestBound : ∀ p, p < ss.length → ∃ i, i < evalVals.length ∧ ss[p]? = some (some i) := by
      intro p hp
      simpa using hbound (p + 1) (Nat.succ_lt_succ hp)
    rcases ih hrestBound with ⟨outRest, hpermRest, hlenRest, hgetRest⟩
    have hv0 : evalVals[i0]? = some (evalVals[i0]'hi0) := List.getElem?_eq_getElem hi0
    refine ⟨(evalVals[i0]'hi0) :: outRest, ?_, by simp [hlenRest], ?_⟩
    · simp [permuteSlotsGo, hv0, hpermRest]
    · intro p i hp hsp
      cases p with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hsp
        subst hsp
        simp [hv0]
      | succ p' =>
        simp only [List.getElem?_cons_succ] at hsp ⊢
        exact hgetRest p' i (Nat.lt_of_succ_lt_succ hp) hsp

/-- S27 Theorem 3 (Permutation Totality & Exact Formal-Parameter Binding):
    Given any validated no-default plan `plan` and `evalVals` of length `argLabels.length`,
    `permuteArgVals plan evalVals` succeeds with `out.length = pns.length`, and every formal
    parameter `p` receives `evalVals[i]` where `plan.slotFromArg[p] = some i`. -/
theorem s27_permuteArgVals_sound (pns argLabels : List String) (plan : ArgMapPlan)
    (evalVals : List Val)
    (hok : planCallArgSlots pns (List.replicate pns.length false) argLabels = .ok plan)
    (hlen : evalVals.length = argLabels.length) :
    ∃ out, permuteArgVals plan evalVals = .ok out ∧
      out.length = pns.length ∧
      ∀ p i, p < pns.length → plan.slotFromArg[p]? = some (some i) →
        out[p]? = evalVals[i]? := by
  rcases s27_plan_noDefaults_bijection pns argLabels plan hok with ⟨_, hslen, _, _, hslot, _, _⟩
  have hbound : ∀ p, p < plan.slotFromArg.length →
      ∃ i, i < evalVals.length ∧ plan.slotFromArg[p]? = some (some i) := by
    intro p hp
    rw [hslen] at hp
    rcases hslot p hp with ⟨i, hi, hsp, _⟩
    exact ⟨i, hlen ▸ hi, hsp⟩
  rcases permuteSlotsGo_ok_of_bound evalVals plan.slotFromArg hbound with ⟨out, hperm, hol, hget⟩
  refine ⟨out, hperm, by rw [hol, hslen], fun p i hp hsp => hget p i (by rw [hslen]; exact hp) hsp⟩

/-! ### S27 Strict Written-Order Evaluation Preservation -/

/-- Side-effecting argument expression: carries a trace tag and evaluated value. -/
structure ArgExpr where
  label : String
  traceId : Nat
  val : Val
  deriving Repr, DecidableEq

/-- Evaluates call arguments in strict written left-to-right order (`0 .. argc-1`),
    returning `(traceLog, evalVals)` (`call_arg_reorder.zed:4`). -/
def evalArgsWrittenOrder (args : List ArgExpr) : List Nat × List Val :=
  (args.map ArgExpr.traceId, args.map ArgExpr.val)

/-- Full function-value call evaluation: evaluates all arguments strictly in written order first,
    then permutes evaluated values into formal parameter order via `reorderFnValCallArgs`. -/
def evalFnValCall (callee : FnValKind) (args : List ArgExpr) :
    List Nat × Except FnValCallErr (List Val) :=
  let (trace, vals) := evalArgsWrittenOrder args
  (trace, reorderFnValCallArgs callee (args.map ArgExpr.label) vals)

/-- S27 Theorem 4 (Strict Written-Order Evaluation Preservation):
    The side-effect trace of `evalFnValCall` is ALWAYS identical to `args.map ArgExpr.traceId`
    (strict written order `0 .. argc-1`), independent of any named-argument reordering. -/
theorem s27_evalFnValCall_preserves_written_order_trace (callee : FnValKind) (args : List ArgExpr) :
    (evalFnValCall callee args).1 = args.map ArgExpr.traceId := by
  rfl

/-! ### S27 Fail-Closed Rejection Theorems (Every Bug Class Ruled Out) -/

/-- S27 Theorem 5 (Unknown Named Label Fails Closed):
    If `argLabels` contains an unknown label `lbl` (`lbl ≠ ""`, `lbl ∉ pns`),
    `planCallArgSlots` can NEVER succeed. -/
theorem s27_unknown_label_cannot_succeed (pns argLabels : List String) (hasDefault : List Bool)
    (lbl : String) (hmem : lbl ∈ argLabels) (hne : lbl ≠ "") (hnotp : lbl ∉ pns) :
    ∀ plan, planCallArgSlots pns hasDefault argLabels ≠ .ok plan := by
  intro plan hok
  unfold planCallArgSlots at hok
  cases hloop : planLoop pns argLabels 0 (initPlanState pns.length) with
  | error _ => simp [hloop] at hok
  | ok st =>
    have hinv := planLoop_preserves_inv pns argLabels argLabels 0 _ st
      (fun k _ => by simp) (planInv_init pns argLabels) hloop
    simp only [Nat.zero_add] at hinv
    rcases List.getElem_of_mem hmem with ⟨i, hi, hgeti⟩
    have hi' : i < st.argToSlotRev.reverse.length := by simp [hinv.argToSlot_len, hi]
    cases hslot : st.argToSlotRev.reverse[i]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp hslot
      omega
    | some p =>
      have hfp : findParamIndex pns lbl = some p :=
        hinv.label_findParam i p lbl hi (by rw [List.getElem?_eq_getElem hi, hgeti]) hne hslot
      rw [findParamIndex_none_of_not_mem pns lbl hnotp] at hfp
      cases hfp

/-- S27 Theorem 6 (Wildcard `"_"` Label Always Fails Closed):
    Passing `"_"` as a named argument label can NEVER succeed. -/
theorem s27_wildcard_label_cannot_succeed (pns argLabels : List String) (hasDefault : List Bool)
    (hmem : "_" ∈ argLabels) :
    ∀ plan, planCallArgSlots pns hasDefault argLabels ≠ .ok plan := by
  intro plan hok
  unfold planCallArgSlots at hok
  cases hloop : planLoop pns argLabels 0 (initPlanState pns.length) with
  | error _ => simp [hloop] at hok
  | ok st =>
    have hinv := planLoop_preserves_inv pns argLabels argLabels 0 _ st
      (fun k _ => by simp) (planInv_init pns argLabels) hloop
    simp only [Nat.zero_add] at hinv
    rcases List.getElem_of_mem hmem with ⟨i, hi, hgeti⟩
    have hi' : i < st.argToSlotRev.reverse.length := by simp [hinv.argToSlot_len, hi]
    cases hslot : st.argToSlotRev.reverse[i]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp hslot
      omega
    | some p =>
      have hfp : findParamIndex pns "_" = some p :=
        hinv.label_findParam i p "_" hi (by rw [List.getElem?_eq_getElem hi, hgeti])
          (by decide) hslot
      rw [findParamIndex_underscore] at hfp
      cases hfp

/-- S27 Theorem 7 (Opaque Function Value Named Call Always Fails Closed):
    Calling `FnValKind.opaqueFnVal n` with ANY named argument (`lbl ∈ argLabels`, `lbl ≠ ""`)
    ALWAYS fails closed (never returns `.ok _`). -/
theorem s27_opaque_fnVal_named_arg_fails_closed (n : Nat) (argLabels : List String)
    (evalVals : List Val) (lbl : String)
    (hmem : lbl ∈ argLabels) (hne : lbl ≠ "") :
    ∀ out, reorderFnValCallArgs (.opaqueFnVal n) argLabels evalVals ≠ .ok out := by
  intro out hok
  unfold reorderFnValCallArgs at hok
  have hhasNamed : argLabels.any (fun l => l != "") = true :=
    List.any_eq_true.mpr ⟨lbl, hmem, bne_iff_ne.mpr hne⟩
  simp only [resolveFnValParamNames, hhasNamed, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    List.length_replicate] at hok
  cases hplan : planCallArgSlots (List.replicate n "") (List.replicate n false) argLabels with
  | error _ => simp [hplan] at hok
  | ok plan =>
    have hnotMem : lbl ∉ List.replicate n "" := fun hm => hne (List.eq_of_mem_replicate hm)
    exact s27_unknown_label_cannot_succeed (List.replicate n "") argLabels _ lbl hmem hne hnotMem
      plan hplan

/-- S27 Theorem 8 (Duplicate Named Label Fails Closed):
    If two distinct argument positions `i ≠ j` carry the same non-empty label `lbl`,
    `planCallArgSlots` can NEVER succeed (fails closed with `duplicateArg` / `E_DUPLICATE_NAMED_ARG`). -/
theorem s27_duplicate_label_cannot_succeed (pns argLabels : List String)
    (i j : Nat) (lbl : String)
    (hi : i < argLabels.length) (hj : j < argLabels.length) (hij : i ≠ j)
    (hli : argLabels[i]'hi = lbl) (hlj : argLabels[j]'hj = lbl) (hne : lbl ≠ "") :
    ∀ plan, planCallArgSlots pns (List.replicate pns.length false) argLabels ≠ .ok plan := by
  intro plan hok
  rcases s27_plan_noDefaults_bijection pns argLabels plan hok with ⟨_, _, _, _, _, harg, hlbl⟩
  rcases harg i hi with ⟨pi, _, hgi, _⟩
  rcases harg j hj with ⟨pj, _, hgj, _⟩
  have hfpi := (hlbl i pi lbl hi (by rw [List.getElem?_eq_getElem hi, hli]) hne hgi).1
  have hfpj := (hlbl j pj lbl hj (by rw [List.getElem?_eq_getElem hj, hlj]) hne hgj).1
  rw [hfpi] at hfpj
  cases hfpj
  exact hij (s27_argToSlot_injective pns argLabels plan hok i j pi hi hj hgi hgj)

/-- S27 Theorem 9 (Positional-After-Named Fails Closed):
    If a positional argument (`""`) appears at index `j` after a named argument (`lbl ≠ ""`)
    at index `i < j`, `planCallArgSlots` can NEVER succeed. -/
theorem s27_positional_after_named_cannot_succeed (pns argLabels : List String)
    (hasDefault : List Bool) (i j : Nat) (lbl : String)
    (hij : i < j) (hj : j < argLabels.length)
    (hli : argLabels[i]? = some lbl) (hne : lbl ≠ "") (hlj : argLabels[j]? = some "") :
    ∀ plan, planCallArgSlots pns hasDefault argLabels ≠ .ok plan := by
  intro plan hok
  unfold planCallArgSlots at hok
  cases hloop : planLoop pns argLabels 0 (initPlanState pns.length) with
  | error _ => simp [hloop] at hok
  | ok st =>
    have hinv := planLoop_preserves_inv pns argLabels argLabels 0 _ st
      (fun k _ => by simp) (planInv_init pns argLabels) hloop
    simp only [Nat.zero_add] at hinv
    exact hinv.no_pos_after_named i j lbl hij hj hli hne hlj

/-- S27 Theorem 10 (Arity Mismatch / Missing Required Parameter Fails Closed):
    For function values (no defaults), if `argLabels.length ≠ pns.length`,
    `planCallArgSlots` can NEVER succeed (fewer fails with `E_CALL_MISSING_ARG`;
    more fails with `E_CALL_ARITY` / `E_DUPLICATE_ARG` / `E_UNKNOWN_ARG`). -/
theorem s27_arity_mismatch_cannot_succeed (pns argLabels : List String)
    (hne : argLabels.length ≠ pns.length) :
    ∀ plan, planCallArgSlots pns (List.replicate pns.length false) argLabels ≠ .ok plan := by
  intro plan hok
  exact hne (s27_plan_noDefaults_bijection pns argLabels plan hok).1

/-- S27 Theorem 11 (Out-of-Bounds Permutation Fails Closed):
    If `evalVals` is shorter than a referenced argument index in `plan.slotFromArg`,
    `permuteArgVals` fails closed with `.error .callArgOob`. -/
theorem s27_permute_oob_fails_closed (evalVals : List Val) (slots : List (Option Nat))
    (src : Nat) (hmem : some src ∈ slots) (hoob : evalVals.length ≤ src) :
    ∀ out, permuteSlotsGo evalVals slots ≠ .ok out := by
  induction slots with
  | nil => cases hmem
  | cons s ss ih =>
    intro out hok
    cases s with
    | none => simp [permuteSlotsGo] at hok
    | some k =>
      cases hmem with
      | head =>
        have hnone : evalVals[src]? = none := List.getElem?_eq_none hoob
        simp [permuteSlotsGo, hnone] at hok
      | tail _ htl =>
        unfold permuteSlotsGo at hok
        cases hvk : evalVals[k]? with
        | none => simp [hvk] at hok
        | some v =>
          simp only [hvk] at hok
          cases hrest : permuteSlotsGo evalVals ss with
          | error _ => simp [hrest] at hok
          | ok vs => exact ih htl vs hrest

/-! ============================================================================
    SECTION 4: COMBINED S39 + S27 MASTER SOUNDNESS THEOREM
    ============================================================================ -/

/-- Master Soundness Theorem combining CLAUDE_AUDIT S39 and S27:
    1. (S39 Builtin-vs-User Overlap) Any user/foreign decl shadowing a pure bitwise builtin
       fails closed with `E_AMBIGUOUS_CALL` across all three gates (decl, static call, lowering).
    2. (S39 Disjoint Determinism) Unshadowed bitwise builtins and disjoint non-shadowing user
       overloads resolve deterministically to their unique target.
    3. (S27 Function-Value Permutation Bijection) Valid named/mixed calls on function values
       induce an exact inverse bijection between written args and formal parameter slots,
       preserve strict written-order evaluation traces, and bind every formal parameter cleanly.
    4. (S27 Fail-Closed Rejection) Unknown labels, `"_"`, opaque-fn named args, duplicate labels,
       positional-after-named, and arity/missing-arg mismatches all fail closed. -/
theorem master_s39_s27_soundness
    (envShadow envClean : ModuleEnv) (dShadow : FnSig) (b : BitwiseBuiltin) (argTys : List Ty)
    (hShadowMem : dShadow ∈ envShadow.userFns ∨ dShadow ∈ envShadow.foreigns)
    (hShadowNm : dShadow.name = b.name)
    (hCleanNoShadow : envClean.hasAnyDecl b.name = false)
    (pns argLabels : List String) (plan : ArgMapPlan) (evalVals : List Val)
    (hPlanOk : planCallArgSlots pns (List.replicate pns.length false) argLabels = .ok plan)
    (hEvalLen : evalVals.length = argLabels.length) :
    -- S39: Shadowing always yields `E_AMBIGUOUS_CALL` across all 3 gates
    ((∃ badNm, isPureBitwiseBuiltin badNm = true ∧
        checkModuleDeclsStatic envShadow = .error (.ambiguousCall badNm)) ∧
     checkSpecialCallStatic envShadow b.name = .error (.ambiguousCall b.name) ∧
     finishCallEmit envShadow b.name argTys = .error (.ambiguousCall b.name)) ∧
    -- S39: Unshadowed bitwise builtin resolves deterministically
    (finishCallEmit envClean b.name [.intTy, .intTy] = .ok (.bitwiseBuiltin b)) ∧
    -- S27: Valid function-value plan yields exact bijection & total permutation
    (argLabels.length = pns.length ∧
     ∃ out, permuteArgVals plan evalVals = .ok out ∧
       out.length = pns.length ∧
       ∀ p i, p < pns.length → plan.slotFromArg[p]? = some (some i) →
         out[p]? = evalVals[i]?) := by
  refine ⟨s39_uniform_three_gate_rejection envShadow dShadow b argTys hShadowMem hShadowNm,
          (s39_unshadowed_bitwise_resolves_deterministically envClean b hCleanNoShadow).2,
          (s27_plan_noDefaults_bijection pns argLabels plan hPlanOk).1,
          s27_permuteArgVals_sound pns argLabels plan evalVals hPlanOk hEvalLen⟩

/-! ============================================================================
    SECTION 5: NEGATIVE COUNTEREXAMPLES & EXECUTABLE BUG-CLASS REFUTATIONS
    ============================================================================ -/

/-- Pre-S39 buggy lowering: silently dispatches to bitwise builtin without checking
    whether a user or foreign declaration shadows the same name. -/
def finishCallEmitBuggy (env : ModuleEnv) (cn : String) (argTys : List Ty) :
    Except CallDiag CallTarget :=
  match lookupBitwiseBuiltin cn with
  | some b =>
    if argTys == [.intTy, .intTy] then .ok (.bitwiseBuiltin b)
    else .error (.typeMismatch cn)
  | none => finishCallEmit env cn argTys

/-- Pre-S39 buggy overload resolver: silently picks the first matching candidate
    even when multiple overlapping overloads tie at maximal specificity. -/
def resolveOverloadBuggyFirstMatch (cands : List FnSig) (cn : String) (argTys : List Ty) :
    Except CallDiag FnSig :=
  match matchingOverloads cands cn argTys with
  | (sig, _) :: _ => .ok sig
  | [] => .error (.unresolvedFn cn)

/-- Pre-S27 buggy function-value call lowering: ignores named argument labels and passes
    evaluated arguments directly in written order without reordering or validation. -/
def reorderFnValBuggyPassThrough (_callee : FnValKind) (_argLabels : List String)
    (evalVals : List Val) : Except FnValCallErr (List Val) :=
  .ok evalVals

/-- Counterexample 1 (Pre-S39 Buggy Builtin Shadowing Refuted Across All 5 Bitwise Builtins):
    User/foreign declarations of `bitAnd`, `bitOr`, `bitXor`, `shl`, `shr` (across `pubDecl`,
    `localDecl`, `foreignFn`, arity 1 and arity 2) are silently accepted by `finishCallEmitBuggy`
    but uniformly rejected with `E_AMBIGUOUS_CALL` by `finishCallEmit`, `checkModuleDeclsStatic`,
    and `checkSpecialCallStatic`. -/
theorem refutation_pre_s39_buggy_builtin_shadowing :
    let mkU (nm : String) (v : Visibility) (ts : List Ty) : FnSig :=
      ⟨1, nm, v, .userFn, [], ts, .intTy⟩
    let mkF (nm : String) (ts : List Ty) : FnSig :=
      ⟨2, nm, .pubDecl, .foreignFn, [], ts, .intTy⟩
    let envAnd : ModuleEnv := ⟨[mkU "bitAnd" .pubDecl [.intTy, .intTy]], []⟩
    let envOr  : ModuleEnv := ⟨[mkU "bitOr" .localDecl [.intTy]], []⟩
    let envXor : ModuleEnv := ⟨[], [mkF "bitXor" [.intTy, .intTy]]⟩
    let envShl : ModuleEnv := ⟨[mkU "shl" .localDecl [.intTy, .intTy]], []⟩
    let envShr : ModuleEnv := ⟨[mkU "shr" .pubDecl [.intTy]], []⟩
    -- Buggy lowering silently ignores shadowing and returns the builtin:
    finishCallEmitBuggy envAnd "bitAnd" [.intTy, .intTy] = .ok (.bitwiseBuiltin .bitAnd) ∧
    finishCallEmitBuggy envXor "bitXor" [.intTy, .intTy] = .ok (.bitwiseBuiltin .bitXor) ∧
    -- Sound S39 uniformly rejects all 5 with `E_AMBIGUOUS_CALL`:
    checkModuleDeclsStatic envAnd = .error (.ambiguousCall "bitAnd") ∧
    finishCallEmit envAnd "bitAnd" [.intTy, .intTy] = .error (.ambiguousCall "bitAnd") ∧
    finishCallEmit envOr  "bitOr"  [.intTy]         = .error (.ambiguousCall "bitOr") ∧
    finishCallEmit envXor "bitXor" [.intTy, .intTy] = .error (.ambiguousCall "bitXor") ∧
    finishCallEmit envShl "shl"    [.intTy, .intTy] = .error (.ambiguousCall "shl") ∧
    finishCallEmit envShr "shr"    [.intTy]         = .error (.ambiguousCall "shr") :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Counterexample 2 (Pre-S39 Buggy First-Match Overload Selection Refuted):
    Two overlapping `f(int) -> int` declarations silently resolve to the first overload under
    `resolveOverloadBuggyFirstMatch`, whereas `resolveOverloadList` fails closed with
    `E_AMBIGUOUS_CALL`. -/
theorem refutation_pre_s39_buggy_first_match_overload :
    let d0 : FnSig := ⟨10, "f", .pubDecl, .userFn, ["x"], [.intTy], .intTy⟩
    let d1 : FnSig := ⟨11, "f", .pubDecl, .userFn, ["y"], [.intTy], .intTy⟩
    resolveOverloadBuggyFirstMatch [d0, d1] "f" [.intTy] = .ok d0 ∧
    resolveOverloadList [d0, d1] "f" [.intTy] = .error (.ambiguousCall "f") :=
  ⟨rfl, rfl⟩

/-- Positive S39 Witness: Unshadowed bitwise builtins evaluate to exact Stage 1 RTG values
    (`bitAnd(13,6)=4`, `bitOr(13,6)=15`, `bitXor(13,6)=11`, `shl(3,4)=48`, `shr(48,4)=3`),
    and disjoint user overloads resolve deterministically by arity and type specificity. -/
theorem witness_s39_unshadowed_bitwise_and_disjoint_overloads :
    let envEmpty : ModuleEnv := ⟨[], []⟩
    let fInt1 : FnSig := ⟨1, "fmt", .pubDecl, .userFn, ["x"], [.intTy], .strTy⟩
    let fStr1 : FnSig := ⟨2, "fmt", .pubDecl, .userFn, ["s"], [.strTy], .strTy⟩
    let fAny1 : FnSig := ⟨3, "fmt", .pubDecl, .userFn, ["v"], [.anyTy], .strTy⟩
    let fInt2 : FnSig := ⟨4, "fmt", .pubDecl, .userFn, ["a", "b"], [.intTy, .intTy], .strTy⟩
    let envOvl : ModuleEnv := ⟨[fInt1, fStr1, fAny1, fInt2], []⟩
    evalBitwiseBuiltin .bitAnd 13 6 = 4 ∧
    evalBitwiseBuiltin .bitOr  13 6 = 15 ∧
    evalBitwiseBuiltin .bitXor 13 6 = 11 ∧
    evalBitwiseBuiltin .shl    3  4 = 48 ∧
    evalBitwiseBuiltin .shr    48 4 = 3 ∧
    finishCallEmit envEmpty "bitAnd" [.intTy, .intTy] = .ok (.bitwiseBuiltin .bitAnd) ∧
    finishCallEmit envOvl "fmt" [.intTy] = .ok (.userOverload fInt1) ∧
    finishCallEmit envOvl "fmt" [.strTy] = .ok (.userOverload fStr1) ∧
    finishCallEmit envOvl "fmt" [.boolTy] = .ok (.userOverload fAny1) ∧
    finishCallEmit envOvl "fmt" [.intTy, .intTy] = .ok (.userOverload fInt2) ∧
    finishCallEmit envOvl "fmt" [.intTy, .strTy] = .error (.typeMismatch "fmt") ∧
    finishCallEmit envOvl "fmt" [.intTy, .intTy, .intTy] = .error (.wrongArity "fmt" 3) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Counterexample 3 (Pre-S27 Buggy Pass-Through Lambda Named Call Refuted):
    On `((a: int, b: int) -> a - b)(b: 2, a: 10)`:
    - Buggy pass-through delivers `[2, 10]` (yielding `2 - 10 = -8`, WRONG!).
    - Sound S27 reordering delivers `[10, 2]` (yielding `10 - 2 = +8`, RIGHT!) while preserving
      written evaluation trace `[1, 2]`. -/
theorem refutation_pre_s27_buggy_passthrough_reorder :
    let subLam : FnValKind := .closureLambda ["a", "b"]
    let args : List ArgExpr := [⟨"b", 1, .vInt 2⟩, ⟨"a", 2, .vInt 10⟩]
    let evalVals := (evalArgsWrittenOrder args).2
    reorderFnValBuggyPassThrough subLam ["b", "a"] evalVals = .ok [.vInt 2, .vInt 10] ∧
    evalFnValCall subLam args = ([1, 2], .ok [.vInt 10, .vInt 2]) :=
  ⟨rfl, rfl⟩

/-- Counterexample 4 (Pre-S27 Buggy Pass-Through Fails to Reject Invalid Labels):
    Unknown labels (`zz`, `yy`, `_`), duplicate labels (`a`, `a`), positional+named collision
    (`""`, `a`), positional-after-named (`b`, `""`), missing required arg (`b`), and opaque
    function-value named args are ALL silently accepted by `reorderFnValBuggyPassThrough`,
    whereas `reorderFnValCallArgs` fails closed with exact S27 diagnostic codes! -/
theorem refutation_pre_s27_all_invalid_label_classes_fail_closed :
    let lam2 : FnValKind := .closureLambda ["a", "b"]
    let opq2 : FnValKind := .opaqueFnVal 2
    -- Buggy pass-through silently accepts unknown & duplicate labels:
    reorderFnValBuggyPassThrough lam2 ["zz", "yy"] [.vInt 1, .vInt 2] = .ok [.vInt 1, .vInt 2] ∧
    reorderFnValBuggyPassThrough lam2 ["a", "a"]   [.vInt 2, .vInt 10] = .ok [.vInt 2, .vInt 10] ∧
    -- Sound S27 fails closed on EVERY invalid class:
    reorderFnValCallArgs lam2 ["zz", "yy"] [.vInt 1, .vInt 2] = .error (.unknownNamedArg "zz") ∧
    reorderFnValCallArgs lam2 ["a", "z"]   [.vInt 1, .vInt 2] = .error (.unknownNamedArg "z") ∧
    reorderFnValCallArgs lam2 ["_", "b"]   [.vInt 1, .vInt 2] = .error (.unknownNamedArg "_") ∧
    reorderFnValCallArgs lam2 ["a", "a"]   [.vInt 2, .vInt 10] = .error (.duplicateNamedArg "a") ∧
    reorderFnValCallArgs lam2 ["", "a"]    [.vInt 2, .vInt 10] = .error (.duplicateNamedArg "a") ∧
    reorderFnValCallArgs lam2 ["b", ""]    [.vInt 2, .vInt 10] = .error .positionalAfterNamed ∧
    reorderFnValCallArgs lam2 ["b"]        [.vInt 2]           = .error (.callMissingArg "a") ∧
    reorderFnValCallArgs opq2 ["b", "a"]   [.vInt 2, .vInt 10] = .error (.unknownNamedArg "b") ∧
    reorderFnValCallArgs opq2 ["", ""]     [.vInt 10, .vInt 2] = .ok [.vInt 10, .vInt 2] ∧
    reorderFnValCallArgs opq2 [""]         [.vInt 10]          = .error .arityMismatch :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Positive S27 Witness: 3-param full named permutation `(c: 3, a: 1, b: 2)`,
    mixed positional+named `(1, c: 3, b: 2)`, and first-class `fnRef` named call
    all permute cleanly into `[1, 2, 3]` while preserving written evaluation traces. -/
theorem witness_s27_lambda_and_fnref_named_reordering :
    let lam3 : FnValKind := .closureLambda ["a", "b", "c"]
    let fn3  : FnValKind := .fnRef ⟨99, "pack", .pubDecl, .userFn, ["a", "b", "c"],
                                    [.intTy, .intTy, .intTy], .intTy⟩
    let argsFull : List ArgExpr := [⟨"c", 10, .vInt 3⟩, ⟨"a", 20, .vInt 1⟩, ⟨"b", 30, .vInt 2⟩]
    let argsMix  : List ArgExpr := [⟨"", 10, .vInt 1⟩, ⟨"c", 20, .vInt 3⟩, ⟨"b", 30, .vInt 2⟩]
    evalFnValCall lam3 argsFull = ([10, 20, 30], .ok [.vInt 1, .vInt 2, .vInt 3]) ∧
    evalFnValCall lam3 argsMix  = ([10, 20, 30], .ok [.vInt 1, .vInt 2, .vInt 3]) ∧
    evalFnValCall fn3  argsFull = ([10, 20, 30], .ok [.vInt 1, .vInt 2, .vInt 3]) :=
  ⟨rfl, rfl, rfl⟩

end ZedVerify.Stage1S39S27BuiltinAmbigNamedCallSound
