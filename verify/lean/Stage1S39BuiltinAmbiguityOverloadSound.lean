/-
  Wave 59 — Stage 1 S39 Uniform Builtin vs User-Declaration Ambiguity Checking
  and Overload Arity/Type Dispatch Soundness Proofs
  (`CLAUDE_AUDIT` S39: `zed/selfhost/stage1_driver/static_ext_calls.zed:48`,
  `zed/selfhost/stage1_driver/lower_call.zed:425`,
  `zed/selfhost/stage1_driver/lower_call_args.zed:478`).

  Formally models and proves:
  1. **Concrete AST / Type / Module Environment / Runtime Semantics**:
     - Interned symbol IDs (`SymId := Nat`, matching `StringInterner`), value types (`Ty`),
       runtime values (`Val`), pure bitwise builtins (`BitwiseBuiltin`: `bitAnd`, `bitOr`,
       `bitXor`, `shl`, `shr`), user & foreign function declarations (`FnDecl` with visibility,
       arity, parameter types, return type), and call sites (`CallSite`).
     - Total operational semantics for bitwise builtins and function calls
       (`evalBitwiseBuiltin`, `evalCall`).
  2. **Uniform Builtin vs User-Declaration Ambiguity Checking (`S39`)**:
     - Static declaration check (`checkModuleDeclsStatic`), static call-site check
       (`checkSpecialCallStatic`), and direct lowering dispatch (`finishCallEmit`) all
       uniformly reject any user or foreign declaration shadowing a pure bitwise builtin
       with `Diag.ambiguousCall`, regardless of visibility (`pubDecl` / `localDecl`),
       arity (`0`, `1`, `2`, ...), declaration order, or whether the static gate is run.
     - Unshadowed calls to any pure bitwise builtin with 2 `int` arguments resolve
       uniquely to `DispatchTarget.bitwiseBuiltin` and preserve exact integer semantics.
  3. **Overload Arity & Type Dispatch Soundness**:
     - Arity-and-type overload resolution (`resolveOverload`) with exact-match specificity
       over `Ty.anyTy` fallback, fail-closed ambiguity rejection (`Diag.ambiguousOverload`),
       arity-mismatch rejection (`Diag.wrongArity`), and type-mismatch rejection
       (`Diag.typeMismatch`).
     - Soundness, arity preservation, exact-match specificity, ambiguity rejection,
       totality/determinism, and end-to-end call type preservation & progress.
  4. **Executable Refutation & Counterexample Witnesses (`decide`)**:
     - Concrete refutations of pre-S39 buggy lowering (`finishCallEmitBuggy`) and naive
       first-match overload resolution (`resolveOverloadBuggyFirstMatch`), plus concrete
       witnesses covering all 5 bitwise builtins and overload dispatch regimes.

  Standalone zero-trust Lean 4.36 proof (zero external imports, zero custom axioms,
  zero `sorry`, `admit`, `unsafe`, `opaque`, `partial`, `native_decide`, or
  `Classical.choice`).
-/

namespace ZedVerify.Stage1S39BuiltinAmbiguityOverloadSound

/-! ============================================================================
    SECTION 1: CONCRETE TYPES, VALUES, BUILTINS, DECLARATIONS, AND CALL SITES
    ============================================================================ -/

/-- Interned symbol identifier (models `StringInterner` IDs in Stage 1). -/
abbrev SymId := Nat

/-- Reserved interned symbol IDs for the five pure bitwise builtins (`S39`). -/
def symBitAnd : SymId := 1
def symBitOr  : SymId := 2
def symBitXor : SymId := 3
def symShl    : SymId := 4
def symShr    : SymId := 5

/-- Static types in the Stage 1 call-dispatch fragment. -/
inductive Ty where
  | intTy
  | f64Ty
  | strTy
  | boolTy
  | anyTy
  | structTy (sym : SymId)
  deriving Repr, DecidableEq

/-- Runtime values tagged by their concrete representation. -/
inductive Val where
  | vInt (n : Int)
  | vF64 (bits : Nat)
  | vStr (tag : Nat)
  | vBool (b : Bool)
  | vStruct (sym : SymId) (arity : Nat)
  deriving Repr, DecidableEq

/-- Exact runtime type of a concrete value. -/
def valTy : Val → Ty
  | .vInt _ => .intTy
  | .vF64 _ => .f64Ty
  | .vStr _ => .strTy
  | .vBool _ => .boolTy
  | .vStruct s _ => .structTy s

/-- Value-to-static-type compatibility (`anyTy` accepts any runtime value). -/
def valHasTy (v : Val) (t : Ty) : Bool :=
  match t with
  | .anyTy => true
  | _ => valTy v == t

/-- Pointwise well-typing of runtime argument lists against static argument types. -/
def valsHaveTys : List Val → List Ty → Bool
  | [], [] => true
  | v :: vs, t :: ts => valHasTy v t && valsHaveTys vs ts
  | _, _ => false

/-- The five pure constant-time bitwise builtins checked by S39. -/
inductive BitwiseBuiltin where
  | bitAnd
  | bitOr
  | bitXor
  | shl
  | shr
  deriving Repr, DecidableEq

/-- Canonical interned symbol ID of each pure bitwise builtin. -/
def builtinSym : BitwiseBuiltin → SymId
  | .bitAnd => symBitAnd
  | .bitOr  => symBitOr
  | .bitXor => symBitXor
  | .shl    => symShl
  | .shr    => symShr

/-- Lookup from interned symbol ID to `BitwiseBuiltin`. -/
def lookupBitwiseBuiltin (sym : SymId) : Option BitwiseBuiltin :=
  if sym == symBitAnd then some .bitAnd
  else if sym == symBitOr then some .bitOr
  else if sym == symBitXor then some .bitXor
  else if sym == symShl then some .shl
  else if sym == symShr then some .shr
  else none

/-- Predicate matching `is_pure_bitwise_builtin` (`lower_util.zed:162`). -/
def isPureBitwiseBuiltin (sym : SymId) : Bool :=
  (lookupBitwiseBuiltin sym).isSome

/-- Concrete total operational semantics of pure bitwise builtins on `Nat`-backed `Int`s. -/
def evalBitwiseBuiltin (b : BitwiseBuiltin) (a c : Nat) : Nat :=
  match b with
  | .bitAnd => Nat.land a c
  | .bitOr  => Nat.lor a c
  | .bitXor => Nat.xor a c
  | .shl    => Nat.shiftLeft a c
  | .shr    => Nat.shiftRight a c

/-- Declaration visibility (`public` vs `local`). -/
inductive Visibility where
  | pubDecl
  | localDecl
  deriving Repr, DecidableEq

/-- Declaration origin: Zed function or foreign FFI function. -/
inductive DeclKind where
  | zedFn
  | foreignFn
  deriving Repr, DecidableEq

/-- Function signature declaration in a module environment. -/
structure FnDecl where
  fnId : Nat
  sym : SymId
  vis : Visibility
  kind : DeclKind
  paramTys : List Ty
  retTy : Ty
  deriving Repr, DecidableEq

/-- Module symbol environment containing user functions, foreigns, and structs. -/
structure ModuleEnv where
  userFns : List FnDecl
  foreigns : List FnDecl
  structs : List (SymId × Nat)
  deriving Repr, DecidableEq

/-- Call-site AST node entering static checking and lowering. -/
structure CallSite where
  callee : SymId
  isAtomCtor : Bool
  argTys : List Ty
  deriving Repr, DecidableEq

/-- Structured compiler diagnostics for S39 ambiguity and overload dispatch. -/
inductive Diag where
  | ambiguousCall (sym : SymId)
  | ambiguousOverload (sym : SymId)
  | wrongArity (sym : SymId) (got : Nat)
  | typeMismatch (sym : SymId)
  | unresolved (sym : SymId)
  deriving Repr, DecidableEq

/-- Result of a static check pass. -/
inductive CheckRes where
  | ok
  | err (d : Diag)
  deriving Repr, DecidableEq

/-- Resolved lowering target for a call expression. -/
inductive DispatchTarget where
  | atomCtor (sym : SymId)
  | bitwiseBuiltin (b : BitwiseBuiltin)
  | userFn (sig : FnDecl)
  | foreignFn (sig : FnDecl)
  | structCtor (sym : SymId) (arity : Nat)
  deriving Repr, DecidableEq

/-- Result of call lowering / dispatch. -/
inductive DispatchRes where
  | resolved (target : DispatchTarget)
  | rejected (d : Diag)
  deriving Repr, DecidableEq

/-- Result of overload resolution against a list of candidate declarations. -/
inductive OverloadRes where
  | selected (sig : FnDecl)
  | notFound
  | err (d : Diag)
  deriving Repr, DecidableEq

/-! ============================================================================
    SECTION 2: STATIC AMBIGUITY CHECKING (S39) & OVERLOAD DISPATCH SEMANTICS
    ============================================================================ -/

/-- Checks whether a declaration list contains any entry with symbol `sym`. -/
def hasDeclNamed (decls : List FnDecl) (sym : SymId) : Bool :=
  decls.any (fun d => d.sym == sym)

/-- Checks whether `env` declares `sym` as either a user function or foreign function. -/
def envDeclaresFn (env : ModuleEnv) (sym : SymId) : Bool :=
  hasDeclNamed env.userFns sym || hasDeclNamed env.foreigns sym

/-- Single-declaration builtin conflict check (`check_builtin_fn_decl_static`,
    `static_ext_calls.zed:48`). -/
def checkBuiltinFnDeclStatic (sym : SymId) : CheckRes :=
  if isPureBitwiseBuiltin sym then .err (.ambiguousCall sym) else .ok

/-- Module-wide static declaration check across a declaration list. -/
def checkDeclListStatic : List FnDecl → CheckRes
  | [] => .ok
  | d :: rest =>
      match checkBuiltinFnDeclStatic d.sym with
      | .err e => .err e
      | .ok => checkDeclListStatic rest

/-- Full module static check (checks both `userFns` and `foreigns`, called or uncalled). -/
def checkModuleDeclsStatic (env : ModuleEnv) : CheckRes :=
  match checkDeclListStatic env.userFns with
  | .err e => .err e
  | .ok => checkDeclListStatic env.foreigns

/-- Static call-site builtin ambiguity gate (`check_special_call_static`,
    `static_ext_calls.zed:96`). -/
def checkSpecialCallStatic (env : ModuleEnv) (call : CallSite) : CheckRes :=
  if !call.isAtomCtor && envDeclaresFn env call.callee && isPureBitwiseBuiltin call.callee then
    .err (.ambiguousCall call.callee)
  else
    .ok

/-- Static assignability of a single call argument type to a parameter type. -/
def tyAssignable (argTy paramTy : Ty) : Bool :=
  match paramTy with
  | .anyTy => true
  | _ => argTy == paramTy

/-- Exact static type equality (no `anyTy` widening). -/
def tyExact (argTy paramTy : Ty) : Bool :=
  argTy == paramTy

/-- Pointwise assignability across argument and parameter type lists (enforces arity). -/
def sigMatches : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, p :: ps => tyAssignable a p && sigMatches as ps
  | _, _ => false

/-- Pointwise exact type match across argument and parameter type lists (enforces arity). -/
def sigExactMatches : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, p :: ps => tyExact a p && sigExactMatches as ps
  | _, _ => false

/-- Arity-only match between call argument list and parameter list. -/
def arityMatches (argTys paramTys : List Ty) : Bool :=
  argTys.length == paramTys.length

/-- All declarations in `decls` having symbol `csym`. -/
def candsByName (decls : List FnDecl) (csym : SymId) : List FnDecl :=
  decls.filter (fun d => d.sym == csym)

/-- All declarations in `decls` having symbol `csym` and matching arity. -/
def candsByArity (decls : List FnDecl) (csym : SymId) (argTys : List Ty) : List FnDecl :=
  decls.filter (fun d => d.sym == csym && arityMatches argTys d.paramTys)

/-- All declarations in `decls` having symbol `csym` and exact parameter-type match. -/
def candsExact (decls : List FnDecl) (csym : SymId) (argTys : List Ty) : List FnDecl :=
  decls.filter (fun d => d.sym == csym && sigExactMatches argTys d.paramTys)

/-- All declarations in `decls` having symbol `csym` and assignable parameter-type match. -/
def candsAssignable (decls : List FnDecl) (csym : SymId) (argTys : List Ty) : List FnDecl :=
  decls.filter (fun d => d.sym == csym && sigMatches argTys d.paramTys)

/-- Sound overload resolution with exact-over-`any` specificity and fail-closed diagnostics. -/
def resolveOverload (decls : List FnDecl) (csym : SymId) (argTys : List Ty) : OverloadRes :=
  match candsByName decls csym with
  | [] => .notFound
  | _ =>
      match candsExact decls csym argTys with
      | [d] => .selected d
      | _ :: _ :: _ => .err (.ambiguousOverload csym)
      | [] =>
          match candsAssignable decls csym argTys with
          | [d] => .selected d
          | _ :: _ :: _ => .err (.ambiguousOverload csym)
          | [] =>
              match candsByArity decls csym argTys with
              | [] => .err (.wrongArity csym argTys.length)
              | _ :: _ => .err (.typeMismatch csym)

/-- Struct constructor lookup in `env.structs`. -/
def lookupStruct (structs : List (SymId × Nat)) (csym : SymId) : Option Nat :=
  match structs.find? (fun p => p.1 == csym) with
  | some (_, ar) => some ar
  | none => none

/-- Direct lowering call dispatch (`finish_call_emit`, `lower_call.zed:416`).
    Enforces S39 builtin ambiguity even if the static pass was bypassed, then performs
    overload arity/type dispatch across user functions, foreigns, and struct constructors. -/
def finishCallEmit (env : ModuleEnv) (call : CallSite) : DispatchRes :=
  if call.isAtomCtor then
    .resolved (.atomCtor call.callee)
  else
    match lookupBitwiseBuiltin call.callee with
    | some b =>
        if envDeclaresFn env call.callee then
          .rejected (.ambiguousCall call.callee)
        else if call.argTys.length != 2 then
          .rejected (.wrongArity call.callee call.argTys.length)
        else if sigMatches call.argTys [.intTy, .intTy] then
          .resolved (.bitwiseBuiltin b)
        else
          .rejected (.typeMismatch call.callee)
    | none =>
        match resolveOverload env.userFns call.callee call.argTys with
        | .selected sig => .resolved (.userFn sig)
        | .err d => .rejected d
        | .notFound =>
            match resolveOverload env.foreigns call.callee call.argTys with
            | .selected sig => .resolved (.foreignFn sig)
            | .err d => .rejected d
            | .notFound =>
                match lookupStruct env.structs call.callee with
                | some ar =>
                    if call.argTys.length == ar then
                      .resolved (.structCtor call.callee ar)
                    else
                      .rejected (.wrongArity call.callee call.argTys.length)
                | none => .rejected (.unresolved call.callee)

/-! ============================================================================
    SECTION 3: BUGGY PRE-S39 BASELINES (FOR REFUTATION / NEGATIVE CONTROLS)
    ============================================================================ -/

/-- Buggy pre-S39 lowering: dispatches pure bitwise builtins unconditionally without
    checking whether a user or foreign declaration shadows the builtin symbol. -/
def finishCallEmitBuggy (env : ModuleEnv) (call : CallSite) : DispatchRes :=
  if call.isAtomCtor then
    .resolved (.atomCtor call.callee)
  else
    match lookupBitwiseBuiltin call.callee with
    | some b =>
        if call.argTys.length == 2 && sigMatches call.argTys [.intTy, .intTy] then
          .resolved (.bitwiseBuiltin b)
        else
          .rejected (.wrongArity call.callee call.argTys.length)
    | none =>
        finishCallEmit env call

/-- Buggy naive first-match overload resolver: silently picks the first assignable
    candidate even when multiple overloads tie ambiguously. -/
def resolveOverloadBuggyFirstMatch (decls : List FnDecl) (csym : SymId) (argTys : List Ty) :
    OverloadRes :=
  match candsAssignable decls csym argTys with
  | d :: _ => .selected d
  | [] => .notFound

/-! ============================================================================
    SECTION 4: RUNTIME OPERATIONAL SEMANTICS & TYPE PRESERVATION
    ============================================================================ -/

/-- Runtime fault kinds if an unchecked call were ever executed with bad arity/types. -/
inductive EvalFault where
  | badArity
  | badArgType
  deriving Repr, DecidableEq

/-- Result of evaluating a dispatched call on concrete runtime values. -/
inductive EvalRes where
  | ok (v : Val)
  | fault (f : EvalFault)
  deriving Repr, DecidableEq

/-- Canonical default return value for a well-typed user/foreign function execution
    (models any total callee whose body respects its declared return type). -/
def canonicalValOfTy : Ty → Val
  | .intTy => .vInt 0
  | .f64Ty => .vF64 0
  | .strTy => .vStr 0
  | .boolTy => .vBool false
  | .anyTy => .vInt 0
  | .structTy s => .vStruct s 0

/-- Operational semantics of executing a dispatched call target on concrete runtime values. -/
def evalCall (target : DispatchTarget) (args : List Val) : EvalRes :=
  match target with
  | .atomCtor s => .ok (.vStruct s args.length)
  | .bitwiseBuiltin b =>
      match args with
      | [.vInt x, .vInt y] =>
          .ok (.vInt (Int.ofNat (evalBitwiseBuiltin b x.toNat y.toNat)))
      | [_, _] => .fault .badArgType
      | _ => .fault .badArity
  | .userFn sig =>
      if args.length != sig.paramTys.length then .fault .badArity
      else if valsHaveTys args sig.paramTys then .ok (canonicalValOfTy sig.retTy)
      else .fault .badArgType
  | .foreignFn sig =>
      if args.length != sig.paramTys.length then .fault .badArity
      else if valsHaveTys args sig.paramTys then .ok (canonicalValOfTy sig.retTy)
      else .fault .badArgType
  | .structCtor s ar =>
      if args.length == ar then .ok (.vStruct s ar) else .fault .badArity

/-! ============================================================================
    SECTION 5: PURE CONSTRUCTIVE LEMMAS (ZERO Classical.choice)
    ============================================================================ -/

theorem nat_beq_refl : ∀ n : Nat, (n == n) = true
  | 0 => rfl
  | n + 1 => nat_beq_refl n

theorem nat_beq_eq : ∀ {a b : Nat}, (a == b) = true → a = b
  | 0, 0, _ => rfl
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_beq_eq h)
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h

theorem nat_eq_beq {a b : Nat} (h : a = b) : (a == b) = true := by
  subst h
  exact nat_beq_refl a

theorem nat_bne_self (n : Nat) : (n != n) = false := by
  unfold bne
  rw [nat_beq_refl n]
  rfl

theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

theorem lookupBitwiseBuiltin_builtinSym (b : BitwiseBuiltin) :
    lookupBitwiseBuiltin (builtinSym b) = some b := by
  cases b <;> rfl

theorem isPureBitwiseBuiltin_builtinSym (b : BitwiseBuiltin) :
    isPureBitwiseBuiltin (builtinSym b) = true := by
  cases b <;> rfl

theorem isPureBitwiseBuiltin_iff_some (sym : SymId) :
    isPureBitwiseBuiltin sym = true ↔ ∃ b, lookupBitwiseBuiltin sym = some b := by
  unfold isPureBitwiseBuiltin
  cases h : lookupBitwiseBuiltin sym with
  | none =>
      constructor
      · intro h'
        cases h'
      · intro ⟨b, hb⟩
        cases hb
  | some b =>
      constructor
      · intro _
        exact ⟨b, rfl⟩
      · intro _
        rfl

theorem hasDeclNamed_of_mem {decls : List FnDecl} {d : FnDecl} (hmem : d ∈ decls) :
    hasDeclNamed decls d.sym = true := by
  induction decls with
  | nil => cases hmem
  | cons hd tl ih =>
      unfold hasDeclNamed
      rw [List.any_cons]
      cases hmem with
      | head =>
          rw [nat_beq_refl d.sym]
          rfl
      | tail _ htl =>
          have h := ih htl
          unfold hasDeclNamed at h
          rw [h]
          exact Bool.or_true _

theorem hasDeclNamed_append (xs ys : List FnDecl) (sym : SymId) :
    hasDeclNamed (xs ++ ys) sym = (hasDeclNamed xs sym || hasDeclNamed ys sym) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.cons_append, hasDeclNamed, List.any_cons]
      rw [show tl.any (fun d => d.sym == sym) = hasDeclNamed tl sym from rfl]
      rw [show ys.any (fun d => d.sym == sym) = hasDeclNamed ys sym from rfl]
      rw [show (tl ++ ys).any (fun d => d.sym == sym) = hasDeclNamed (tl ++ ys) sym from rfl]
      rw [ih, Bool.or_assoc]

theorem envDeclaresFn_of_user_mem {env : ModuleEnv} {d : FnDecl} (hmem : d ∈ env.userFns) :
    envDeclaresFn env d.sym = true := by
  unfold envDeclaresFn
  rw [hasDeclNamed_of_mem hmem]
  rfl

theorem envDeclaresFn_of_foreign_mem {env : ModuleEnv} {d : FnDecl} (hmem : d ∈ env.foreigns) :
    envDeclaresFn env d.sym = true := by
  unfold envDeclaresFn
  rw [hasDeclNamed_of_mem hmem]
  exact Bool.or_true _

theorem sigMatches_implies_length : ∀ {as ps : List Ty},
    sigMatches as ps = true → as.length = ps.length
  | [], [], _ => rfl
  | _ :: as, _ :: ps, h => by
      have ⟨_, h2⟩ := bool_and_elim h
      simp only [List.length_cons]
      exact congrArg Nat.succ (sigMatches_implies_length h2)
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem tyExact_implies_tyAssignable (a p : Ty) (h : tyExact a p = true) :
    tyAssignable a p = true := by
  unfold tyExact at h
  unfold tyAssignable
  cases p <;> first | exact h | rfl

theorem sigExactMatches_implies_sigMatches : ∀ {as ps : List Ty},
    sigExactMatches as ps = true → sigMatches as ps = true
  | [], [], _ => rfl
  | a :: as, p :: ps, h => by
      have ⟨h1, h2⟩ := bool_and_elim h
      unfold sigMatches
      rw [tyExact_implies_tyAssignable a p h1, sigExactMatches_implies_sigMatches h2]
      rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem ty_beq_refl (t : Ty) : (t == t) = true := by
  cases t with
  | intTy => rfl
  | f64Ty => rfl
  | strTy => rfl
  | boolTy => rfl
  | anyTy => rfl
  | structTy s =>
      show decide (Ty.structTy s = Ty.structTy s) = true
      rw [decide_eq_true rfl]

theorem valHasTy_trans {v : Val} {a p : Ty}
    (hv : valHasTy v a = true) (ha : tyAssignable a p = true) :
    valHasTy v p = true := by
  cases p with
  | anyTy => rfl
  | intTy =>
      cases a <;> first | exact hv | cases ha
  | f64Ty =>
      cases a <;> first | exact hv | cases ha
  | strTy =>
      cases a <;> first | exact hv | cases ha
  | boolTy =>
      cases a <;> first | exact hv | cases ha
  | structTy s =>
      cases a with
      | structTy s' =>
          have heq : Ty.structTy s' = Ty.structTy s := of_decide_eq_true ha
          cases heq
          exact hv
      | _ => cases ha

theorem valsHaveTys_of_sigMatches : ∀ {vs : List Val} {as ps : List Ty},
    valsHaveTys vs as = true → sigMatches as ps = true → valsHaveTys vs ps = true
  | [], [], [], _, _ => rfl
  | v :: vs, a :: as, p :: ps, hvs, hsig => by
      have ⟨hv1, hv2⟩ := bool_and_elim hvs
      have ⟨hs1, hs2⟩ := bool_and_elim hsig
      unfold valsHaveTys
      rw [valHasTy_trans hv1 hs1, valsHaveTys_of_sigMatches hv2 hs2]
      rfl
  | [], _ :: _, _, hvs, _ => by cases hvs
  | _ :: _, [], _, hvs, _ => by cases hvs
  | _, [], _ :: _, _, hsig => by cases hsig
  | _, _ :: _, [], _, hsig => by cases hsig

theorem valsHaveTys_implies_length : ∀ {vs : List Val} {ts : List Ty},
    valsHaveTys vs ts = true → vs.length = ts.length
  | [], [], _ => rfl
  | _ :: vs, _ :: ts, h => by
      have ⟨_, h2⟩ := bool_and_elim h
      simp only [List.length_cons]
      exact congrArg Nat.succ (valsHaveTys_implies_length h2)
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem canonicalValOfTy_hasTy (t : Ty) : valHasTy (canonicalValOfTy t) t = true := by
  cases t with
  | intTy => rfl
  | f64Ty => rfl
  | strTy => rfl
  | boolTy => rfl
  | anyTy => rfl
  | structTy s =>
      unfold canonicalValOfTy valHasTy valTy
      exact ty_beq_refl (.structTy s)

/-! ============================================================================
    SECTION 6: S39 UNIFORM BUILTIN AMBIGUITY SOUNDNESS THEOREMS
    ============================================================================ -/

/-- If any declaration in `decls` has a pure bitwise builtin symbol, `checkDeclListStatic`
    fails closed with `Diag.ambiguousCall`. -/
theorem checkDeclListStatic_rejects_builtin_shadow : ∀ {decls : List FnDecl} {d : FnDecl},
    d ∈ decls → isPureBitwiseBuiltin d.sym = true →
    ∃ s, isPureBitwiseBuiltin s = true ∧ checkDeclListStatic decls = .err (.ambiguousCall s)
  | [], _, hmem, _ => by cases hmem
  | hd :: tl, d, hmem, hb => by
      unfold checkDeclListStatic
      cases hhd : isPureBitwiseBuiltin hd.sym with
      | true =>
          refine ⟨hd.sym, hhd, ?_⟩
          simp [checkBuiltinFnDeclStatic, hhd]
      | false =>
          have hok : checkBuiltinFnDeclStatic hd.sym = .ok := by
            simp [checkBuiltinFnDeclStatic, hhd]
          rw [hok]
          cases hmem with
          | head =>
              rw [hb] at hhd
              cases hhd
          | tail _ htl =>
              exact checkDeclListStatic_rejects_builtin_shadow htl hb

/-- **S39 Theorem 1 (Static Declaration Gate):**
    Any user OR foreign declaration (public or local, any arity, called or uncalled)
    naming a pure bitwise builtin is rejected by `checkModuleDeclsStatic` with
    `Diag.ambiguousCall`. -/
theorem static_decl_rejects_builtin_shadow (env : ModuleEnv) (d : FnDecl)
    (hmem : d ∈ env.userFns ∨ d ∈ env.foreigns)
    (hb : isPureBitwiseBuiltin d.sym = true) :
    ∃ s, isPureBitwiseBuiltin s = true ∧
      checkModuleDeclsStatic env = .err (.ambiguousCall s) := by
  unfold checkModuleDeclsStatic
  cases hmem with
  | inl hu =>
      obtain ⟨s, hs, herr⟩ := checkDeclListStatic_rejects_builtin_shadow hu hb
      exact ⟨s, hs, by rw [herr]⟩
  | inr hf =>
      cases huser : checkDeclListStatic env.userFns with
      | ok =>
          exact checkDeclListStatic_rejects_builtin_shadow hf hb
      | err diag =>
          have hex : ∀ ds diag', checkDeclListStatic ds = .err diag' →
              ∃ s, isPureBitwiseBuiltin s = true ∧ diag' = .ambiguousCall s := by
            intro ds
            induction ds with
            | nil =>
                intro diag' h
                cases h
            | cons x xs ih =>
                intro diag' h
                unfold checkDeclListStatic at h
                cases hx : isPureBitwiseBuiltin x.sym with
                | true =>
                    simp [checkBuiltinFnDeclStatic, hx] at h
                    exact ⟨x.sym, hx, h.symm⟩
                | false =>
                    simp [checkBuiltinFnDeclStatic, hx] at h
                    exact ih diag' h
          obtain ⟨s, hs, rfl⟩ := hex env.userFns diag huser
          exact ⟨s, hs, rfl⟩

/-- **S39 Theorem 2 (Static Call-Site Gate):**
    Whenever `env` declares a pure bitwise builtin symbol (user or foreign), any non-atom
    call to that symbol is rejected by `checkSpecialCallStatic` with `Diag.ambiguousCall`. -/
theorem static_call_rejects_builtin_shadow (env : ModuleEnv) (call : CallSite)
    (hnotAtom : call.isAtomCtor = false)
    (hdecl : envDeclaresFn env call.callee = true)
    (hb : isPureBitwiseBuiltin call.callee = true) :
    checkSpecialCallStatic env call = .err (.ambiguousCall call.callee) := by
  simp [checkSpecialCallStatic, hnotAtom, hdecl, hb]

/-- **S39 Theorem 3 (Direct Lowering Gate without Static Pass):**
    Even when the static check pass is completely bypassed (`lower_no_static`),
    `finishCallEmit` rejects any non-atom call to a shadowed pure bitwise builtin
    with `Diag.ambiguousCall`. -/
theorem lower_rejects_builtin_shadow_without_static (env : ModuleEnv) (call : CallSite)
    (hnotAtom : call.isAtomCtor = false)
    (hdecl : envDeclaresFn env call.callee = true)
    (hb : isPureBitwiseBuiltin call.callee = true) :
    finishCallEmit env call = .rejected (.ambiguousCall call.callee) := by
  obtain ⟨b, hb_eq⟩ := (isPureBitwiseBuiltin_iff_some call.callee).mp hb
  simp [finishCallEmit, hnotAtom, hb_eq, hdecl]

/-- **S39 Theorem 4 (Uniform Static / Lowering Ambiguity Agreement):**
    For every pure bitwise builtin call, static call checking and direct lowering agree
    exactly on `Diag.ambiguousCall`. -/
theorem uniform_builtin_ambiguity_agreement (env : ModuleEnv) (call : CallSite)
    (hnotAtom : call.isAtomCtor = false)
    (hb : isPureBitwiseBuiltin call.callee = true) :
    checkSpecialCallStatic env call = .err (.ambiguousCall call.callee) ↔
      finishCallEmit env call = .rejected (.ambiguousCall call.callee) := by
  obtain ⟨b, hb_eq⟩ := (isPureBitwiseBuiltin_iff_some call.callee).mp hb
  cases hdecl : envDeclaresFn env call.callee with
  | true =>
      constructor
      · intro _
        simp [finishCallEmit, hnotAtom, hb_eq, hdecl]
      · intro _
        simp [checkSpecialCallStatic, hnotAtom, hb, hdecl]
  | false =>
      constructor
      · intro h
        simp [checkSpecialCallStatic, hnotAtom, hb, hdecl] at h
      · intro h
        simp only [finishCallEmit, hnotAtom, Bool.false_eq_true, ↓reduceIte, hb_eq, hdecl] at h
        cases hlen : (call.argTys.length != 2) with
        | true => simp [hlen] at h
        | false =>
            simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
            cases hsig : sigMatches call.argTys [.intTy, .intTy] <;> simp [hsig] at h

/-- **S39 Theorem 5 (Unshadowed Builtin Preservation):**
    When no user or foreign declaration shadows `builtinSym b`, a non-atom 2-arg
    `int` call passes static checking, resolves uniquely to `.bitwiseBuiltin b`,
    and evaluates to `Val.vInt (Int.ofNat (evalBitwiseBuiltin b x.toNat y.toNat))`. -/
theorem unshadowed_bitwise_dispatches_and_evals (env : ModuleEnv) (b : BitwiseBuiltin)
    (x y : Int)
    (hnoShadow : envDeclaresFn env (builtinSym b) = false) :
    let call : CallSite := { callee := builtinSym b, isAtomCtor := false, argTys := [.intTy, .intTy] }
    checkSpecialCallStatic env call = .ok ∧
    finishCallEmit env call = .resolved (.bitwiseBuiltin b) ∧
    evalCall (.bitwiseBuiltin b) [.vInt x, .vInt y] =
      .ok (.vInt (Int.ofNat (evalBitwiseBuiltin b x.toNat y.toNat))) := by
  refine ⟨?_, ?_, rfl⟩
  · unfold checkSpecialCallStatic
    simp only [hnoShadow, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · unfold finishCallEmit
    simp only [Bool.false_eq_true, ↓reduceIte, lookupBitwiseBuiltin_builtinSym, hnoShadow]
    rfl

/-- **S39 Theorem 6 (Visibility, Arity, and Order Invariance):**
    Shadowing a pure bitwise builtin triggers `Diag.ambiguousCall` regardless of
    visibility (`pubDecl` vs `localDecl`), parameter list / arity, or position in `userFns`. -/
theorem builtin_shadow_visibility_arity_order_invariant
    (pre post : List FnDecl) (foreigns : List FnDecl) (structs : List (SymId × Nat))
    (b : BitwiseBuiltin) (fid : Nat) (vis : Visibility) (params : List Ty) (ret : Ty)
    (callArgs : List Ty) :
    let d : FnDecl := {
      fnId := fid, sym := builtinSym b, vis := vis,
      kind := .zedFn, paramTys := params, retTy := ret
    }
    let env : ModuleEnv := { userFns := pre ++ d :: post, foreigns := foreigns, structs := structs }
    let call : CallSite := { callee := builtinSym b, isAtomCtor := false, argTys := callArgs }
    finishCallEmit env call = .rejected (.ambiguousCall (builtinSym b)) := by
  intro d env call
  have hmem : d ∈ env.userFns := List.mem_append.mpr (Or.inr (List.mem_cons_self))
  have hdecl : envDeclaresFn env (builtinSym b) = true := envDeclaresFn_of_user_mem hmem
  exact lower_rejects_builtin_shadow_without_static env call rfl hdecl
    (isPureBitwiseBuiltin_builtinSym b)

/-! ============================================================================
    SECTION 7: OVERLOAD ARITY & TYPE DISPATCH SOUNDNESS THEOREMS
    ============================================================================ -/

theorem mem_of_filter_eq_cons {α : Type} {p : α → Bool} {xs : List α} {y : α} {ys : List α}
    (h : xs.filter p = y :: ys) : y ∈ xs ∧ p y = true := by
  have hmem : y ∈ xs.filter p := by
    rw [h]
    exact List.mem_cons_self
  exact List.mem_filter.mp hmem

/-- **Overload Theorem 1 (Dispatch Soundness & Arity/Type Preservation):**
    Whenever `resolveOverload decls csym argTys` selects a declaration `d`,
    `d` is in `decls`, `d.sym = csym`, `d.paramTys.length = argTys.length`,
    and `sigMatches argTys d.paramTys = true`. -/
theorem resolveOverload_sound (decls : List FnDecl) (csym : SymId) (argTys : List Ty)
    (d : FnDecl) (h : resolveOverload decls csym argTys = .selected d) :
    d ∈ decls ∧ d.sym = csym ∧ argTys.length = d.paramTys.length ∧
      sigMatches argTys d.paramTys = true := by
  unfold resolveOverload at h
  cases hname : candsByName decls csym with
  | nil => rw [hname] at h; cases h
  | cons _ _ =>
      rw [hname] at h
      cases hex : candsExact decls csym argTys with
      | cons d1 rest1 =>
          rw [hex] at h
          cases rest1 with
          | nil =>
              cases h
              have ⟨hmem, hp⟩ := mem_of_filter_eq_cons hex
              have ⟨hsym, hexm⟩ := bool_and_elim hp
              have hsig := sigExactMatches_implies_sigMatches hexm
              exact ⟨hmem, nat_beq_eq hsym, sigMatches_implies_length hsig, hsig⟩
          | cons _ _ => cases h
      | nil =>
          rw [hex] at h
          cases hass : candsAssignable decls csym argTys with
          | cons d1 rest1 =>
              rw [hass] at h
              cases rest1 with
              | nil =>
                  cases h
                  have ⟨hmem, hp⟩ := mem_of_filter_eq_cons hass
                  have ⟨hsym, hsig⟩ := bool_and_elim hp
                  exact ⟨hmem, nat_beq_eq hsym, sigMatches_implies_length hsig, hsig⟩
              | cons _ _ => cases h
          | nil =>
              rw [hass] at h
              cases har : candsByArity decls csym argTys <;> simp [har] at h

/-- **Overload Theorem 2 (Exact-Over-`any` Specificity):**
    If `decls` has a unique exact match `[d]` for `(csym, argTys)`, then
    `resolveOverload` selects `d` even when arbitrary `anyTy` overloads also exist. -/
theorem resolveOverload_prefers_unique_exact (decls : List FnDecl) (csym : SymId)
    (argTys : List Ty) (d : FnDecl)
    (hex : candsExact decls csym argTys = [d]) :
    resolveOverload decls csym argTys = .selected d := by
  have ⟨hmem, hp⟩ := mem_of_filter_eq_cons hex
  have ⟨hsym, _⟩ := bool_and_elim hp
  have hnonempty : candsByName decls csym ≠ [] := by
    intro hnil
    have hmemName : d ∈ candsByName decls csym := by
      unfold candsByName
      exact List.mem_filter.mpr ⟨hmem, hsym⟩
    rw [hnil] at hmemName
    cases hmemName
  unfold resolveOverload
  cases hname : candsByName decls csym with
  | nil => exact False.elim (hnonempty hname)
  | cons _ _ =>
      rw [hex]

/-- **Overload Theorem 3 (Fail-Closed Ambiguity Rejection for Duplicate Exact Matches):**
    If `candsExact` has two or more candidates, `resolveOverload` rejects with
    `Diag.ambiguousOverload csym`. -/
theorem resolveOverload_rejects_ambiguous_exact (decls : List FnDecl) (csym : SymId)
    (argTys : List Ty) (d1 d2 : FnDecl) (rest : List FnDecl)
    (hex : candsExact decls csym argTys = d1 :: d2 :: rest) :
    resolveOverload decls csym argTys = .err (.ambiguousOverload csym) := by
  have ⟨hmem, hp⟩ := mem_of_filter_eq_cons hex
  have ⟨hsym, _⟩ := bool_and_elim hp
  have hnonempty : candsByName decls csym ≠ [] := by
    intro hnil
    have hmemName : d1 ∈ candsByName decls csym := by
      unfold candsByName
      exact List.mem_filter.mpr ⟨hmem, hsym⟩
    rw [hnil] at hmemName
    cases hmemName
  unfold resolveOverload
  cases hname : candsByName decls csym with
  | nil => exact False.elim (hnonempty hname)
  | cons _ _ =>
      rw [hex]

/-- **Overload Theorem 4 (Fail-Closed Wrong-Arity Rejection):**
    If at least one declaration has symbol `csym` but none matches `argTys.length`,
    then `resolveOverload` rejects with `Diag.wrongArity csym argTys.length`. -/
theorem resolveOverload_rejects_wrong_arity (decls : List FnDecl) (csym : SymId)
    (argTys : List Ty)
    (hhas : candsByName decls csym ≠ [])
    (hnoArity : candsByArity decls csym argTys = []) :
    resolveOverload decls csym argTys = .err (.wrongArity csym argTys.length) := by
  have hnoAss : candsAssignable decls csym argTys = [] := by
    cases hass : candsAssignable decls csym argTys with
    | nil => rfl
    | cons d rest =>
        have ⟨hmem, hp⟩ := mem_of_filter_eq_cons hass
        have ⟨hsym, hsig⟩ := bool_and_elim hp
        have hlen := sigMatches_implies_length hsig
        have har : arityMatches argTys d.paramTys = true := nat_eq_beq hlen
        have hmemAr : d ∈ candsByArity decls csym argTys := by
          unfold candsByArity
          exact List.mem_filter.mpr ⟨hmem, by rw [hsym, har]; rfl⟩
        rw [hnoArity] at hmemAr
        cases hmemAr
  have hnoEx : candsExact decls csym argTys = [] := by
    cases hex : candsExact decls csym argTys with
    | nil => rfl
    | cons d rest =>
        have ⟨hmem, hp⟩ := mem_of_filter_eq_cons hex
        have ⟨hsym, hexm⟩ := bool_and_elim hp
        have hsig := sigExactMatches_implies_sigMatches hexm
        have hmemAss : d ∈ candsAssignable decls csym argTys := by
          unfold candsAssignable
          exact List.mem_filter.mpr ⟨hmem, by rw [hsym, hsig]; rfl⟩
        rw [hnoAss] at hmemAss
        cases hmemAss
  unfold resolveOverload
  cases hname : candsByName decls csym with
  | nil => exact False.elim (hhas hname)
  | cons _ _ =>
      rw [hnoEx, hnoAss, hnoArity]

/-- **Overload Theorem 5 (Totality & Determinism):**
    Every call site resolves to a unique, deterministic `DispatchRes`. -/
theorem finishCallEmit_total_det (env : ModuleEnv) (call : CallSite) :
    ∃ r, finishCallEmit env call = r ∧ ∀ r', finishCallEmit env call = r' → r' = r :=
  ⟨finishCallEmit env call, rfl, fun _ h => h.symm⟩

/-! ============================================================================
    SECTION 8: END-TO-END DISPATCH → EVALUATION TYPE SOUNDNESS (PROGRESS + PRESERVATION)
    ============================================================================ -/

/-- Helper: two runtime values typed as `[.intTy, .intTy]` (via `sigMatches` from `argTys`)
    are both `Val.vInt`. -/
theorem two_int_vals_of_sigMatches {vs : List Val} {argTys : List Ty}
    (hvs : valsHaveTys vs argTys = true)
    (hsig : sigMatches argTys [.intTy, .intTy] = true) :
    ∃ x y : Int, vs = [.vInt x, .vInt y] := by
  have hvs' := valsHaveTys_of_sigMatches hvs hsig
  cases vs with
  | nil => cases hvs'
  | cons v0 rest0 =>
      cases rest0 with
      | nil =>
          have ⟨_, h2⟩ := bool_and_elim hvs'
          cases h2
      | cons v1 rest1 =>
          cases rest1 with
          | cons _ _ =>
              have ⟨_, h2⟩ := bool_and_elim hvs'
              have ⟨_, h3⟩ := bool_and_elim h2
              cases h3
          | nil =>
              have ⟨hv0, hrest⟩ := bool_and_elim hvs'
              have ⟨hv1, _⟩ := bool_and_elim hrest
              cases v0 with
              | vInt x =>
                  cases v1 with
                  | vInt y => exact ⟨x, y, rfl⟩
                  | vF64 _ => cases hv1
                  | vStr _ => cases hv1
                  | vBool _ => cases hv1
                  | vStruct _ _ => cases hv1
              | vF64 _ => cases hv0
              | vStr _ => cases hv0
              | vBool _ => cases hv0
              | vStruct _ _ => cases hv0

/-- Expected static return type of a resolved dispatch target. -/
def targetRetTy : DispatchTarget → Ty
  | .atomCtor s => .structTy s
  | .bitwiseBuiltin _ => .intTy
  | .userFn sig => sig.retTy
  | .foreignFn sig => sig.retTy
  | .structCtor s _ => .structTy s

/-- **Main End-to-End Soundness Theorem (Progress & Type Preservation):**
    If `finishCallEmit env call` resolves to `target` and runtime arguments `args` are
    well-typed at `call.argTys`, then `evalCall target args` NEVER faults with
    `badArity` or `badArgType` and produces a value `v` satisfying `valHasTy v (targetRetTy target)`. -/
theorem dispatch_eval_sound (env : ModuleEnv) (call : CallSite) (target : DispatchTarget)
    (args : List Val)
    (hdisp : finishCallEmit env call = .resolved target)
    (hargs : valsHaveTys args call.argTys = true) :
    ∃ v, evalCall target args = .ok v ∧ valHasTy v (targetRetTy target) = true := by
  have hlenArgs : args.length = call.argTys.length := valsHaveTys_implies_length hargs
  unfold finishCallEmit at hdisp
  cases hatom : call.isAtomCtor with
  | true =>
      simp only [hatom, ↓reduceIte, DispatchRes.resolved.injEq] at hdisp
      subst hdisp
      refine ⟨.vStruct call.callee args.length, rfl, ?_⟩
      unfold targetRetTy valHasTy valTy
      exact ty_beq_refl (.structTy call.callee)
  | false =>
      simp only [hatom, Bool.false_eq_true, ↓reduceIte] at hdisp
      cases hbit : lookupBitwiseBuiltin call.callee with
      | some b =>
          simp only [hbit] at hdisp
          cases hdecl : envDeclaresFn env call.callee with
          | true => simp [hdecl] at hdisp
          | false =>
              simp only [hdecl, Bool.false_eq_true, ↓reduceIte] at hdisp
              cases hlen : (call.argTys.length != 2) with
              | true => simp [hlen] at hdisp
              | false =>
                  simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hdisp
                  cases hsig : sigMatches call.argTys [.intTy, .intTy] with
                  | false => simp [hsig] at hdisp
                  | true =>
                      simp only [hsig, ↓reduceIte, DispatchRes.resolved.injEq] at hdisp
                      subst hdisp
                      obtain ⟨x, y, rfl⟩ := two_int_vals_of_sigMatches hargs hsig
                      refine ⟨.vInt (Int.ofNat (evalBitwiseBuiltin b x.toNat y.toNat)), rfl, ?_⟩
                      rfl
      | none =>
          simp only [hbit] at hdisp
          cases hu : resolveOverload env.userFns call.callee call.argTys with
          | selected sig =>
              simp only [hu, DispatchRes.resolved.injEq] at hdisp
              subst hdisp
              obtain ⟨_, _, hlenSig, hsig⟩ := resolveOverload_sound _ _ _ _ hu
              have hvals := valsHaveTys_of_sigMatches hargs hsig
              have hlenEq : args.length = sig.paramTys.length := hlenArgs.trans hlenSig
              have hne : (args.length != sig.paramTys.length) = false := by
                rw [hlenEq]
                exact nat_bne_self sig.paramTys.length
              refine ⟨canonicalValOfTy sig.retTy, ?_, canonicalValOfTy_hasTy sig.retTy⟩
              simp only [evalCall, hne, hvals, Bool.false_eq_true, ↓reduceIte]
          | err d => simp [hu] at hdisp
          | notFound =>
              simp only [hu] at hdisp
              cases hf : resolveOverload env.foreigns call.callee call.argTys with
              | selected sig =>
                  simp only [hf, DispatchRes.resolved.injEq] at hdisp
                  subst hdisp
                  obtain ⟨_, _, hlenSig, hsig⟩ := resolveOverload_sound _ _ _ _ hf
                  have hvals := valsHaveTys_of_sigMatches hargs hsig
                  have hlenEq : args.length = sig.paramTys.length := hlenArgs.trans hlenSig
                  have hne : (args.length != sig.paramTys.length) = false := by
                    rw [hlenEq]
                    exact nat_bne_self sig.paramTys.length
                  refine ⟨canonicalValOfTy sig.retTy, ?_, canonicalValOfTy_hasTy sig.retTy⟩
                  simp only [evalCall, hne, hvals, Bool.false_eq_true, ↓reduceIte]
              | err d => simp [hf] at hdisp
              | notFound =>
                  simp only [hf] at hdisp
                  cases hs : lookupStruct env.structs call.callee with
                  | none => simp [hs] at hdisp
                  | some ar =>
                      simp only [hs] at hdisp
                      cases har : (call.argTys.length == ar) with
                      | false => simp [har] at hdisp
                      | true =>
                          simp only [har, ↓reduceIte, DispatchRes.resolved.injEq] at hdisp
                          subst hdisp
                          have hargAr : (args.length == ar) = true := by
                            rw [hlenArgs]
                            exact har
                          refine ⟨.vStruct call.callee ar, ?_, ?_⟩
                          · simp only [evalCall, hargAr, ↓reduceIte]
                          · unfold targetRetTy valHasTy valTy
                            exact ty_beq_refl (.structTy call.callee)

/-! ============================================================================
    SECTION 9: EXECUTABLE COUNTEREXAMPLES, REFUTATIONS, & REGRESSION WITNESSES
    ============================================================================ -/

private def symFmt : SymId := 100
private def symF   : SymId := 101

private def mkUserFn (id : Nat) (s : SymId) (vis : Visibility) (ps : List Ty) (ret : Ty) : FnDecl :=
  { fnId := id, sym := s, vis := vis, kind := .zedFn, paramTys := ps, retTy := ret }

private def mkForeignFn (id : Nat) (s : SymId) (ps : List Ty) (ret : Ty) : FnDecl :=
  { fnId := id, sym := s, vis := .pubDecl, kind := .foreignFn, paramTys := ps, retTy := ret }

/-- Concrete refutation of pre-S39 buggy lowering:
    When a user defines `bitAnd(a: int, b: int) -> int`, `finishCallEmitBuggy` silently
    dispatches to the builtin (hiding the ambiguity!), whereas `finishCallEmit` fails
    closed with `Diag.ambiguousCall symBitAnd`. -/
theorem refutation_buggy_silent_builtin_shadow :
    let env : ModuleEnv := {
      userFns := [mkUserFn 0 symBitAnd .pubDecl [.intTy, .intTy] .intTy],
      foreigns := [],
      structs := []
    }
    let call : CallSite := { callee := symBitAnd, isAtomCtor := false, argTys := [.intTy, .intTy] }
    finishCallEmitBuggy env call = .resolved (.bitwiseBuiltin .bitAnd) ∧
    finishCallEmit env call = .rejected (.ambiguousCall symBitAnd) := by
  decide

/-- Concrete S39 regression witness across all 5 bitwise builtins (`bitAnd`, `bitOr`,
    `bitXor`, `shl`, `shr`), covering `pubDecl`, `localDecl`, `foreignFn`, and 1-arg arity. -/
theorem witness_s39_all_five_bitwise_builtins_rejected :
    let envPub (s : SymId) : ModuleEnv :=
      { userFns := [mkUserFn 0 s .pubDecl [.intTy, .intTy] .intTy], foreigns := [], structs := [] }
    let envLoc (s : SymId) : ModuleEnv :=
      { userFns := [mkUserFn 1 s .localDecl [.intTy] .intTy], foreigns := [], structs := [] }
    let envFfi (s : SymId) : ModuleEnv :=
      { userFns := [], foreigns := [mkForeignFn 2 s [.intTy, .intTy] .intTy], structs := [] }
    let call2 (s : SymId) : CallSite :=
      { callee := s, isAtomCtor := false, argTys := [.intTy, .intTy] }
    (checkModuleDeclsStatic (envPub symBitAnd) = .err (.ambiguousCall symBitAnd)) ∧
    (finishCallEmit (envPub symBitAnd) (call2 symBitAnd) = .rejected (.ambiguousCall symBitAnd)) ∧
    (finishCallEmit (envLoc symBitOr) (call2 symBitOr) = .rejected (.ambiguousCall symBitOr)) ∧
    (finishCallEmit (envFfi symBitXor) (call2 symBitXor) = .rejected (.ambiguousCall symBitXor)) ∧
    (finishCallEmit (envLoc symShl) (call2 symShl) = .rejected (.ambiguousCall symShl)) ∧
    (finishCallEmit (envPub symShr) (call2 symShr) = .rejected (.ambiguousCall symShr)) := by
  decide

/-- Concrete witness for unshadowed bitwise builtin evaluation matching Stage 1 RTG tests
    (`bitAnd(13, 6) == 4`, `bitOr(13, 6) == 15`, `bitXor(13, 6) == 11`,
     `shl(3, 4) == 48`, `shr(48, 4) == 3`). -/
theorem witness_s39_unshadowed_bitwise_runtime_exact :
    evalCall (.bitwiseBuiltin .bitAnd) [.vInt 13, .vInt 6] = .ok (.vInt 4) ∧
    evalCall (.bitwiseBuiltin .bitOr) [.vInt 13, .vInt 6] = .ok (.vInt 15) ∧
    evalCall (.bitwiseBuiltin .bitXor) [.vInt 13, .vInt 6] = .ok (.vInt 11) ∧
    evalCall (.bitwiseBuiltin .shl) [.vInt 3, .vInt 4] = .ok (.vInt 48) ∧
    evalCall (.bitwiseBuiltin .shr) [.vInt 48, .vInt 4] = .ok (.vInt 3) := by
  decide

/-- Concrete overload dispatch witness: arity dispatch, type dispatch, exact-over-`any`
    specificity, wrong-arity rejection, and type-mismatch rejection. -/
theorem witness_overload_arity_and_type_dispatch :
    let fInt1 := mkUserFn 10 symFmt .pubDecl [.intTy] .strTy
    let fStr1 := mkUserFn 11 symFmt .pubDecl [.strTy] .strTy
    let fAny1 := mkUserFn 12 symFmt .pubDecl [.anyTy] .strTy
    let fInt2 := mkUserFn 13 symFmt .pubDecl [.intTy, .intTy] .strTy
    let env : ModuleEnv := { userFns := [fInt1, fStr1, fAny1, fInt2], foreigns := [], structs := [] }
    finishCallEmit env { callee := symFmt, isAtomCtor := false, argTys := [.intTy] }
      = .resolved (.userFn fInt1) ∧
    finishCallEmit env { callee := symFmt, isAtomCtor := false, argTys := [.strTy] }
      = .resolved (.userFn fStr1) ∧
    finishCallEmit env { callee := symFmt, isAtomCtor := false, argTys := [.boolTy] }
      = .resolved (.userFn fAny1) ∧
    finishCallEmit env { callee := symFmt, isAtomCtor := false, argTys := [.intTy, .intTy] }
      = .resolved (.userFn fInt2) ∧
    finishCallEmit env { callee := symFmt, isAtomCtor := false, argTys := [.intTy, .strTy] }
      = .rejected (.typeMismatch symFmt) ∧
    finishCallEmit env { callee := symFmt, isAtomCtor := false, argTys := [.intTy, .intTy, .intTy] }
      = .rejected (.wrongArity symFmt 3) := by
  decide

/-- Concrete refutation of naive first-match overload dispatch:
    On two duplicate `f(int) -> int` declarations, `resolveOverloadBuggyFirstMatch`
    silently selects the first overload, whereas `resolveOverload` fails closed with
    `Diag.ambiguousOverload symF`. -/
theorem refutation_buggy_first_match_overload :
    let d0 := mkUserFn 20 symF .pubDecl [.intTy] .intTy
    let d1 := mkUserFn 21 symF .pubDecl [.intTy] .intTy
    resolveOverloadBuggyFirstMatch [d0, d1] symF [.intTy] = .selected d0 ∧
    resolveOverload [d0, d1] symF [.intTy] = .err (.ambiguousOverload symF) := by
  decide

end ZedVerify.Stage1S39BuiltinAmbiguityOverloadSound
