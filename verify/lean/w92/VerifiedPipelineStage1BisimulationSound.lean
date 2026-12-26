/-!
# Verified-Pipeline Cutover Bisimulation Soundness (`stage1_driver` vs. Verified Pipeline)

Mechanized zero-trust Lean 4 proof establishing observational bisimulation soundness
for ZedC's verified-pipeline cutover (`zed/selfhost/zedc_full/verified_dispatch_guard.zed`,
`zed/selfhost/zedc_full/verified_zir_to_lowzir.zed`,
`zed/selfhost/zedc_full/tests/stage1_retirement_cutover_parity_rtg_tests.zed`).

## Architecture & What Is Proved
1. **Fail-Closed Observable Outcomes & Bisimulation Algebra**:
   - Structured error taxonomy (`ErrKind`), observable execution events (`ObsEvent`),
     and fail-closed `Outcome V` carrying either a return value with its exact
     observable trace or a structured trap with the exact prefix trace emitted
     prior to trapping.
   - `OutcomeBisim` relation with reflexivity, symmetry, transitivity, monadic
     bind congruence, zero error swallowing, and zero spurious error introduction.
2. **Typed Surface Module Language & Executable Typechecker**:
   - Typed AST (`Ty`, `UnOp`, `BinOp`, `Expr`, `FnDecl`, `Mod`) featuring checked
     signed division (`sdiv` -> `ErrKind.divByZero`), lexical `letIn`, conditional
     branching `ifThenElse`, observable `emit` side-effects, and interprocedural
     calls (`call`) with explicit fuel/recursion depth.
   - Static typing judgment (`HasType`, `WellTypedMod`) paired with an executable
     typechecker (`inferExprTy`, `typeCheckMod`) proved sound (`typeCheckMod_sound`).
3. **Pipeline A — Legacy `stage1_driver` Stack-Machine Compilation & Execution**:
   - Compiles accepted modules directly into flat stack-based `S1Instr` sequences
     (`compileStage1`) and executes them on an explicit operand stack + lexical
     environment (`execS1Code`, `runStage1Driver`).
   - Proved observationally bisimilar to the reference source semantics
     (`stage1_driver_bisim_source`).
4. **Pipeline B — Multi-Stage Verified Cutover Pipeline**:
   - **Stage 1 (`elabMod`)**: Elaborates well-typed surface modules into `ZIR`
     (`ZirExpr`, `ZirFunc`, `ZirMod`), proved bisimilar (`zir_elab_bisim_source`).
   - **Stage 2 (`optZirMod`)**: Verified `ZIR` optimization pass performing
     constant folding (`add`, `sub`, `mul`, `neg`, `not`, `eq`, `lt`, checked
     non-zero `sdiv`) and constant-condition dead-branch elimination while
     strictly preserving `emit` traces, `branchTaken` events, and `divByZero`
     traps (`zir_opt_bisim`).
   - **Stage 3 (`verifyZirMod`)**: Fail-closed structural verifier checking
     non-empty function table and valid entry `FuncId` (mirroring
     `check_zir_module_header` in `verified_zir_to_lowzir.zed`).
   - **Stage 4 (`lowerZirMod` + `irValidateMod`)**: Lowers `ZIR` into
     three-address virtual-register `LowZirMod` with monotonic fresh-register
     allocation, validated by `irValidateMod`, and proved observationally
     bisimilar (`lowzir_bisim_zir`).
5. **Master Cutover Bisimulation & Dispatch Guard Soundness**:
   - `verified_pipeline_stage1_bisimulation_sound`: For every accepted well-typed
     module `m`, fuel budget `fuel`, and entry argument `arg`,
     `runVerifiedPipeline m fuel arg` is observationally bisimilar to
     `runStage1Driver m fuel arg` (exact value, error kind, and trace parity).
   - `cutover_x64_alias_bisim` & `cutover_non_x64_fails_closed`: Models
     `verified_dispatch_guard.zed` target normalization (`x86_64-linux` / `x64`
     / `cpu` / implicit default) and proves fail-closed rejection
     (`ErrKind.unsupportedTarget`) for non-x64 targets under `--verified-only`
     before any compilation occurs.
6. **Concrete Executable Witnesses (`rfl`/`decide`) & Negative Counterexamples**:
   - Positive witnesses for arithmetic/branch/emit, interprocedural recursion,
     constant-folding + dead-branch optimization, and fail-closed `divByZero`
     prefix-trace preservation.
   - Five negative counterexample theorems proving that (a) swallowing `divByZero`
     breaks bisimulation, (b) dropping observable `emit` in DCE breaks trace
     bisimulation, (c) ill-typed modules fail closed at typechecking, (d) out-of-bounds
     entry `FuncId` fails closed at `verifyZirMod`, and (e) non-x64 `--verified-only`
     dispatch fails closed without silently falling back to `stage1_driver`.

Pure core Lean 4 (`Init` only): zero imports, zero `sorry`, zero `admit`,
zero `axiom`, zero `unsafe`, zero `partial`, zero `native_decide`.
-/

namespace ZedVerify.W92.VerifiedPipelineStage1BisimulationSound

/-! ## Part 1: Fail-Closed Observable Outcomes & Bisimulation Algebra -/

/-- Structured fail-closed error taxonomy shared across `stage1_driver` and
the verified compilation pipeline. -/
inductive ErrKind where
  | divByZero
  | typeError
  | unboundVar
  | badFuncId
  | fuelExhausted
  | invalidIr
  | unsupportedZir
  | unsupportedTarget
  | stackUnderflow
  deriving DecidableEq, Repr

/-- Observable runtime events emitted during module execution. -/
inductive ObsEvent where
  | emitInt (v : Int)
  | emitBool (b : Bool)
  | branchTaken (cond : Bool)
  deriving DecidableEq, Repr

/-- Finite chronological trace of observable events. -/
abbrev Trace := List ObsEvent

/-- Fail-closed execution outcome: either a value with its exact trace, or a
structured error paired with the exact prefix trace emitted before trapping. -/
inductive Outcome (V : Type) where
  | ok (val : V) (trace : Trace)
  | err (kind : ErrKind) (trace : Trace)
  deriving DecidableEq, Repr

/-- Monadic bind for fail-closed outcomes that concatenates traces in order and
preserves the exact prefix trace on error without ever swallowing traps. -/
def Outcome.bind {α β : Type} (m : Outcome α) (f : α → Outcome β) : Outcome β :=
  match m with
  | .err k tr => .err k tr
  | .ok v tr1 =>
    match f v with
    | .ok w tr2 => .ok w (tr1 ++ tr2)
    | .err k tr2 => .err k (tr1 ++ tr2)

/-- Prepends a trace prefix to an outcome. -/
def Outcome.prependTrace {α : Type} (pre : Trace) : Outcome α → Outcome α
  | .ok v tr => .ok v (pre ++ tr)
  | .err k tr => .err k (pre ++ tr)

/-- Observational bisimulation relation on outcomes: requires exact equality of
values and traces on `ok`, and exact equality of error kinds and prefix traces
on `err`. -/
def OutcomeBisim {V : Type} (a b : Outcome V) : Prop :=
  a = b

theorem OutcomeBisim.refl {V : Type} (a : Outcome V) : OutcomeBisim a a := rfl

theorem OutcomeBisim.symm {V : Type} {a b : Outcome V} (h : OutcomeBisim a b) :
    OutcomeBisim b a := Eq.symm h

theorem OutcomeBisim.trans {V : Type} {a b c : Outcome V}
    (h1 : OutcomeBisim a b) (h2 : OutcomeBisim b c) : OutcomeBisim a c :=
  Eq.trans h1 h2

theorem OutcomeBisim.bind_congr {α β : Type} {m1 m2 : Outcome α}
    {f1 f2 : α → Outcome β}
    (hm : OutcomeBisim m1 m2) (hf : ∀ v, OutcomeBisim (f1 v) (f2 v)) :
    OutcomeBisim (Outcome.bind m1 f1) (Outcome.bind m2 f2) := by
  rw [OutcomeBisim] at hm ⊢
  subst hm
  cases m1 with
  | err k tr => rfl
  | ok v tr1 =>
    simp only [Outcome.bind]
    have hfv : f1 v = f2 v := hf v
    rw [hfv]

theorem OutcomeBisim.no_error_swallowing {V : Type} {k : ErrKind} {tr1 tr2 : Trace} {v : V}
    (h : OutcomeBisim (.err k tr1) (.ok v tr2)) : False := by
  cases h

theorem OutcomeBisim.no_spurious_error {V : Type} {k : ErrKind} {tr1 tr2 : Trace} {v : V}
    (h : OutcomeBisim (.ok v tr1) (.err k tr2)) : False := by
  cases h

theorem Outcome.prependTrace_nil {α : Type} (o : Outcome α) :
    Outcome.prependTrace [] o = o := by
  cases o <;> rfl

theorem Outcome.prependTrace_append {α : Type} (t1 t2 : Trace) (o : Outcome α) :
    Outcome.prependTrace t1 (Outcome.prependTrace t2 o) =
    Outcome.prependTrace (t1 ++ t2) o := by
  cases o <;> simp [Outcome.prependTrace, List.append_assoc]

theorem Outcome.bind_ok {α β : Type} (v : α) (tr : Trace) (f : α → Outcome β) :
    Outcome.bind (.ok v tr) f = Outcome.prependTrace tr (f v) := by
  cases h : f v <;> simp [Outcome.bind, Outcome.prependTrace, h]

theorem Outcome.bind_err {α β : Type} (k : ErrKind) (tr : Trace) (f : α → Outcome β) :
    Outcome.bind (.err k tr) f = .err k tr := rfl

theorem Outcome.prependTrace_bind {α β : Type} (pre : Trace) (m : Outcome α) (f : α → Outcome β) :
    Outcome.bind (Outcome.prependTrace pre m) f = Outcome.prependTrace pre (Outcome.bind m f) := by
  cases m with
  | err k tr => rfl
  | ok v tr1 =>
    cases h : f v <;> simp [Outcome.prependTrace, Outcome.bind, h, List.append_assoc]

/-! ## Part 2: Typed Surface Language, Values, and Static Typechecker -/

/-- Static types in the core ZedC cutover model. -/
inductive Ty where
  | int
  | bool
  deriving DecidableEq, Repr

/-- Runtime values. -/
inductive Val where
  | vInt (n : Int)
  | vBool (b : Bool)
  deriving DecidableEq, Repr

/-- Value typing predicate. -/
def Val.hasType : Val → Ty → Bool
  | .vInt _, .int => true
  | .vBool _, .bool => true
  | _, _ => false

/-- Unary operators. -/
inductive UnOp where
  | neg
  | not
  deriving DecidableEq, Repr

/-- Binary operators (with checked `sdiv`). -/
inductive BinOp where
  | add
  | sub
  | mul
  | sdiv
  | eq
  | lt
  deriving DecidableEq, Repr

/-- Surface AST expressions with De Bruijn local variable indices. -/
inductive Expr where
  | litInt (n : Int)
  | litBool (b : Bool)
  | var (idx : Nat)
  | unOp (op : UnOp) (e : Expr)
  | binOp (op : BinOp) (lhs rhs : Expr)
  | letIn (rhs body : Expr)
  | ifThenElse (cond tBr fBr : Expr)
  | emit (e : Expr)
  | call (fid : Nat) (arg : Expr)
  deriving DecidableEq, Repr

/-- Function signature `(paramTy -> retTy)`. -/
structure FnSig where
  paramTy : Ty
  retTy : Ty
  deriving DecidableEq, Repr

/-- Top-level function declaration. -/
structure FnDecl where
  paramTy : Ty
  retTy : Ty
  body : Expr
  deriving DecidableEq, Repr

/-- Surface module with function table and entry `FuncId`. -/
structure Mod where
  funcs : List FnDecl
  entry : Nat
  deriving DecidableEq, Repr

/-- Module signature table extracted from `Mod`. -/
def Mod.sigs (m : Mod) : List FnSig :=
  m.funcs.map (fun f => { paramTy := f.paramTy, retTy := f.retTy })

/-- Safe list indexing helper. -/
def getElemOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => getElemOpt xs n

theorem getElemOpt_map {α β : Type} (f : α → β) (xs : List α) (i : Nat) :
    getElemOpt (xs.map f) i = (getElemOpt xs i).map f := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k

/-- Executable type inference for `Expr`. -/
def inferExprTy (sigs : List FnSig) (env : List Ty) : Expr → Option Ty
  | .litInt _ => some .int
  | .litBool _ => some .bool
  | .var idx => getElemOpt env idx
  | .unOp op e =>
    match op, inferExprTy sigs env e with
    | .neg, some .int => some .int
    | .not, some .bool => some .bool
    | _, _ => none
  | .binOp op l r =>
    match op, inferExprTy sigs env l, inferExprTy sigs env r with
    | .add, some .int, some .int => some .int
    | .sub, some .int, some .int => some .int
    | .mul, some .int, some .int => some .int
    | .sdiv, some .int, some .int => some .int
    | .eq, some .int, some .int => some .bool
    | .lt, some .int, some .int => some .bool
    | _, _, _ => none
  | .letIn rhs body =>
    match inferExprTy sigs env rhs with
    | some tRhs => inferExprTy sigs (tRhs :: env) body
    | none => none
  | .ifThenElse c t f =>
    match inferExprTy sigs env c, inferExprTy sigs env t, inferExprTy sigs env f with
    | some .bool, some t1, some t2 => if t1 == t2 then some t1 else none
    | _, _, _ => none
  | .emit e => inferExprTy sigs env e
  | .call fid arg =>
    match getElemOpt sigs fid, inferExprTy sigs env arg with
    | some sig, some tArg => if tArg == sig.paramTy then some sig.retTy else none
    | _, _ => none

/-- Executable module typechecker (checks non-empty functions, valid entry ID,
and that every function body infers to its declared `retTy`). -/
def typeCheckMod (m : Mod) : Bool :=
  let sigs := m.sigs
  !m.funcs.isEmpty &&
  (m.entry < m.funcs.length) &&
  m.funcs.all (fun fn => inferExprTy sigs [fn.paramTy] fn.body == some fn.retTy)

/-- Inductive well-typedness judgment for expressions. -/
inductive HasType (sigs : List FnSig) : List Ty → Expr → Ty → Prop where
  | litInt {env n} : HasType sigs env (.litInt n) .int
  | litBool {env b} : HasType sigs env (.litBool b) .bool
  | var {env idx t} (h : getElemOpt env idx = some t) : HasType sigs env (.var idx) t
  | neg {env e} (he : HasType sigs env e .int) : HasType sigs env (.unOp .neg e) .int
  | not {env e} (he : HasType sigs env e .bool) : HasType sigs env (.unOp .not e) .bool
  | add {env l r} (hl : HasType sigs env l .int) (hr : HasType sigs env r .int) :
      HasType sigs env (.binOp .add l r) .int
  | sub {env l r} (hl : HasType sigs env l .int) (hr : HasType sigs env r .int) :
      HasType sigs env (.binOp .sub l r) .int
  | mul {env l r} (hl : HasType sigs env l .int) (hr : HasType sigs env r .int) :
      HasType sigs env (.binOp .mul l r) .int
  | sdiv {env l r} (hl : HasType sigs env l .int) (hr : HasType sigs env r .int) :
      HasType sigs env (.binOp .sdiv l r) .int
  | eq {env l r} (hl : HasType sigs env l .int) (hr : HasType sigs env r .int) :
      HasType sigs env (.binOp .eq l r) .bool
  | lt {env l r} (hl : HasType sigs env l .int) (hr : HasType sigs env r .int) :
      HasType sigs env (.binOp .lt l r) .bool
  | letIn {env rhs body t1 t2}
      (hr : HasType sigs env rhs t1) (hb : HasType sigs (t1 :: env) body t2) :
      HasType sigs env (.letIn rhs body) t2
  | ifThenElse {env c t f ty}
      (hc : HasType sigs env c .bool) (ht : HasType sigs env t ty) (hf : HasType sigs env f ty) :
      HasType sigs env (.ifThenElse c t f) ty
  | emit {env e ty} (he : HasType sigs env e ty) :
      HasType sigs env (.emit e) ty
  | call {env fid arg sig}
      (hf : getElemOpt sigs fid = some sig)
      (ha : HasType sigs env arg sig.paramTy) :
      HasType sigs env (.call fid arg) sig.retTy

/-- Well-typed module predicate. -/
structure WellTypedMod (m : Mod) : Prop where
  nonEmpty : m.funcs ≠ []
  entryValid : m.entry < m.funcs.length
  funcsTyped : ∀ fn ∈ m.funcs, HasType m.sigs [fn.paramTy] fn.body fn.retTy

/-- Soundness of executable expression type inference wrt `HasType`. -/
theorem inferExprTy_sound (sigs : List FnSig) (env : List Ty) (e : Expr) (ty : Ty)
    (h : inferExprTy sigs env e = some ty) : HasType sigs env e ty := by
  induction e generalizing env ty with
  | litInt n =>
    simp [inferExprTy] at h; subst h; exact .litInt
  | litBool b =>
    simp [inferExprTy] at h; subst h; exact .litBool
  | var idx =>
    simp [inferExprTy] at h; exact .var h
  | unOp op e ih =>
    cases op with
    | neg =>
      simp only [inferExprTy] at h
      cases he : inferExprTy sigs env e with
      | none => simp [he] at h
      | some t =>
        cases t with
        | int => simp [he] at h; subst h; exact .neg (ih env .int he)
        | bool => simp [he] at h
    | not =>
      simp only [inferExprTy] at h
      cases he : inferExprTy sigs env e with
      | none => simp [he] at h
      | some t =>
        cases t with
        | int => simp [he] at h
        | bool => simp [he] at h; subst h; exact .not (ih env .bool he)
  | binOp op l r ihl ihr =>
    simp only [inferExprTy] at h
    cases hl : inferExprTy sigs env l with
    | none => cases op <;> simp [hl] at h
    | some tl =>
      cases hr : inferExprTy sigs env r with
      | none => cases op <;> cases tl <;> simp [hl, hr] at h
      | some tr =>
        cases op <;> cases tl <;> cases tr <;> simp [hl, hr] at h <;> subst h
        · exact .add (ihl env .int hl) (ihr env .int hr)
        · exact .sub (ihl env .int hl) (ihr env .int hr)
        · exact .mul (ihl env .int hl) (ihr env .int hr)
        · exact .sdiv (ihl env .int hl) (ihr env .int hr)
        · exact .eq (ihl env .int hl) (ihr env .int hr)
        · exact .lt (ihl env .int hl) (ihr env .int hr)
  | letIn rhs body ihr ihb =>
    simp only [inferExprTy] at h
    cases hr : inferExprTy sigs env rhs with
    | none => simp [hr] at h
    | some t1 =>
      simp [hr] at h
      exact .letIn (ihr env t1 hr) (ihb (t1 :: env) ty h)
  | ifThenElse c t f ihc iht ihf =>
    simp only [inferExprTy] at h
    cases hc : inferExprTy sigs env c with
    | none => simp [hc] at h
    | some tc =>
      cases tc with
      | int => simp [hc] at h
      | bool =>
        cases ht : inferExprTy sigs env t with
        | none => simp [hc, ht] at h
        | some t1 =>
          cases hf : inferExprTy sigs env f with
          | none => simp [hc, ht, hf] at h
          | some t2 =>
            simp only [hc, ht, hf] at h
            by_cases heq : t1 = t2
            · subst heq
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
              subst h
              exact .ifThenElse (ihc env .bool hc) (iht env t1 ht) (ihf env t1 hf)
            · have hbeq : (t1 == t2) = false := beq_false_of_ne heq
              simp [hbeq] at h
  | emit e ih =>
    simp only [inferExprTy] at h
    exact .emit (ih env ty h)
  | call fid arg iha =>
    simp only [inferExprTy] at h
    cases hf : getElemOpt sigs fid with
    | none => simp [hf] at h
    | some sig =>
      cases ha : inferExprTy sigs env arg with
      | none => simp [hf, ha] at h
      | some tArg =>
        simp only [hf, ha] at h
        by_cases heq : tArg = sig.paramTy
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact .call hf (iha env sig.paramTy ha)
        · have hbeq : (tArg == sig.paramTy) = false := beq_false_of_ne heq
          simp [hbeq] at h

/-- Soundness of executable module typechecker `typeCheckMod`. -/
theorem typeCheckMod_sound (m : Mod) (h : typeCheckMod m = true) : WellTypedMod m := by
  unfold typeCheckMod at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
             beq_iff_eq] at h
  rcases h with ⟨⟨hne, hentry⟩, hall⟩
  refine ⟨?_, hentry, ?_⟩
  · intro hempty
    rw [hempty] at hne
    simp at hne
  · intro fn hmem
    exact inferExprTy_sound m.sigs [fn.paramTy] fn.body fn.retTy (hall fn hmem)

/-! ## Part 3: Reference Source Big-Step Semantics (100% Structurally Recursive) -/

/-- Evaluates a unary operator on a runtime value. -/
def evalUnOp (op : UnOp) (v : Val) : Outcome Val :=
  match op, v with
  | .neg, .vInt n => .ok (.vInt (-n)) []
  | .not, .vBool b => .ok (.vBool (!b)) []
  | _, _ => .err .typeError []

/-- Evaluates a binary operator on runtime values, failing closed with
`ErrKind.divByZero` on zero divisor. -/
def evalBinOp (op : BinOp) (v1 v2 : Val) : Outcome Val :=
  match op, v1, v2 with
  | .add, .vInt a, .vInt b => .ok (.vInt (a + b)) []
  | .sub, .vInt a, .vInt b => .ok (.vInt (a - b)) []
  | .mul, .vInt a, .vInt b => .ok (.vInt (a * b)) []
  | .sdiv, .vInt a, .vInt b =>
    if b == 0 then .err .divByZero [] else .ok (.vInt (a / b)) []
  | .eq, .vInt a, .vInt b => .ok (.vBool (a == b)) []
  | .lt, .vInt a, .vInt b => .ok (.vBool (decide (a < b))) []
  | _, _, _ => .err .typeError []

/-- Observable event emitted by `emit`. -/
def emitEventOfVal : Val → ObsEvent
  | .vInt n => .emitInt n
  | .vBool b => .emitBool b

/-- Single-fuel-layer structurally recursive evaluator for `Expr`. -/
def evalExprStep (callFn : Nat → Val → Outcome Val) : List Val → Expr → Outcome Val
  | _, .litInt n => .ok (.vInt n) []
  | _, .litBool b => .ok (.vBool b) []
  | env, .var idx =>
    match getElemOpt env idx with
    | some v => .ok v []
    | none => .err .unboundVar []
  | env, .unOp op e =>
    Outcome.bind (evalExprStep callFn env e) (evalUnOp op)
  | env, .binOp op l r =>
    Outcome.bind (evalExprStep callFn env l) fun v1 =>
      Outcome.bind (evalExprStep callFn env r) fun v2 =>
        evalBinOp op v1 v2
  | env, .letIn rhs body =>
    Outcome.bind (evalExprStep callFn env rhs) fun v =>
      evalExprStep callFn (v :: env) body
  | env, .ifThenElse c t f =>
    Outcome.bind (evalExprStep callFn env c) fun vc =>
      match vc with
      | .vBool true =>
        Outcome.prependTrace [.branchTaken true] (evalExprStep callFn env t)
      | .vBool false =>
        Outcome.prependTrace [.branchTaken false] (evalExprStep callFn env f)
      | _ => .err .typeError []
  | env, .emit e =>
    Outcome.bind (evalExprStep callFn env e) fun v =>
      .ok v [emitEventOfVal v]
  | env, .call fid arg =>
    Outcome.bind (evalExprStep callFn env arg) (callFn fid)

/-- Fuel-indexed big-step reference evaluator for `Expr` (structurally recursive on `fuel`). -/
def evalExpr (m : Mod) : Nat → List Val → Expr → Outcome Val
  | 0 => evalExprStep (fun _ _ => .err .fuelExhausted [])
  | fuel' + 1 =>
    evalExprStep (fun fid vArg =>
      match getElemOpt m.funcs fid with
      | some fn => evalExpr m fuel' [vArg] fn.body
      | none => .err .badFuncId [])

/-- Reference module evaluation starting at `m.entry`. -/
def evalMod (m : Mod) (fuel : Nat) (arg : Val) : Outcome Val :=
  match getElemOpt m.funcs m.entry with
  | some fn => evalExpr m fuel [arg] fn.body
  | none => .err .badFuncId []

/-! ## Part 4: Pipeline A — Legacy `stage1_driver` Stack-Machine Compiler & VM -/

/-- Stack-machine instructions emitted by `stage1_driver`. -/
inductive S1Instr where
  | pushInt (n : Int)
  | pushBool (b : Bool)
  | loadLocal (idx : Nat)
  | applyUn (op : UnOp)
  | applyBin (op : BinOp)
  | letScope (bodyCode : List S1Instr)
  | branch (tCode fCode : List S1Instr)
  | emitTop
  | callFn (fid : Nat)

/-- Compiled `stage1_driver` function. -/
structure S1Func where
  code : List S1Instr

/-- Compiled `stage1_driver` module. -/
structure S1Mod where
  funcs : List S1Func
  entry : Nat

/-- Direct AST-to-stack-bytecode lowering in `stage1_driver`. -/
def s1LowerExpr : Expr → List S1Instr
  | .litInt n => [.pushInt n]
  | .litBool b => [.pushBool b]
  | .var idx => [.loadLocal idx]
  | .unOp op e => s1LowerExpr e ++ [.applyUn op]
  | .binOp op l r => s1LowerExpr l ++ s1LowerExpr r ++ [.applyBin op]
  | .letIn rhs body => s1LowerExpr rhs ++ [.letScope (s1LowerExpr body)]
  | .ifThenElse c t f => s1LowerExpr c ++ [.branch (s1LowerExpr t) (s1LowerExpr f)]
  | .emit e => s1LowerExpr e ++ [.emitTop]
  | .call fid arg => s1LowerExpr arg ++ [.callFn fid]

/-- Compiles a surface module through `stage1_driver`. -/
def compileStage1 (m : Mod) : S1Mod :=
  { funcs := m.funcs.map (fun fn => { code := s1LowerExpr fn.body }), entry := m.entry }

/- Single-fuel-layer structurally recursive stack-machine interpreter. -/
mutual
def execS1InstrStep (callFn : Nat → Val → Outcome Val) (env stk : List Val) :
    S1Instr → Outcome (List Val)
  | .pushInt n => .ok (.vInt n :: stk) []
  | .pushBool b => .ok (.vBool b :: stk) []
  | .loadLocal idx =>
    match getElemOpt env idx with
    | some v => .ok (v :: stk) []
    | none => .err .unboundVar []
  | .applyUn op =>
    match stk with
    | v :: stk' => Outcome.bind (evalUnOp op v) (fun v' => .ok (v' :: stk') [])
    | [] => .err .stackUnderflow []
  | .applyBin op =>
    match stk with
    | v2 :: v1 :: stk' => Outcome.bind (evalBinOp op v1 v2) (fun v' => .ok (v' :: stk') [])
    | _ => .err .stackUnderflow []
  | .letScope bodyCode =>
    match stk with
    | v :: stk' =>
      Outcome.bind (execS1CodeStep callFn (v :: env) [] bodyCode) fun resStk =>
        match resStk with
        | [res] => .ok (res :: stk') []
        | _ => .err .stackUnderflow []
    | [] => .err .stackUnderflow []
  | .branch tCode fCode =>
    match stk with
    | .vBool true :: stk' =>
      Outcome.prependTrace [.branchTaken true]
        (Outcome.bind (execS1CodeStep callFn env [] tCode) fun resStk =>
          match resStk with
          | [res] => .ok (res :: stk') []
          | _ => .err .stackUnderflow [])
    | .vBool false :: stk' =>
      Outcome.prependTrace [.branchTaken false]
        (Outcome.bind (execS1CodeStep callFn env [] fCode) fun resStk =>
          match resStk with
          | [res] => .ok (res :: stk') []
          | _ => .err .stackUnderflow [])
    | _ :: _ => .err .typeError []
    | [] => .err .stackUnderflow []
  | .emitTop =>
    match stk with
    | v :: stk' => .ok (v :: stk') [emitEventOfVal v]
    | [] => .err .stackUnderflow []
  | .callFn fid =>
    match stk with
    | vArg :: stk' => Outcome.bind (callFn fid vArg) (fun res => .ok (res :: stk') [])
    | [] => .err .stackUnderflow []

def execS1CodeStep (callFn : Nat → Val → Outcome Val) (env stk : List Val) :
    List S1Instr → Outcome (List Val)
  | [] => .ok stk []
  | instr :: rest =>
    Outcome.bind (execS1InstrStep callFn env stk instr) (fun stk' => execS1CodeStep callFn env stk' rest)
end

/-- Fuel-indexed `stage1_driver` stack-machine execution (structurally recursive on `fuel`). -/
def execS1Code (sm : S1Mod) : Nat → List Val → List Val → List S1Instr → Outcome (List Val)
  | 0 => execS1CodeStep (fun _ _ => .err .fuelExhausted [])
  | fuel' + 1 =>
    execS1CodeStep (fun fid vArg =>
      match getElemOpt sm.funcs fid with
      | some fn =>
        Outcome.bind (execS1Code sm fuel' [vArg] [] fn.code) fun resStk =>
          match resStk with
          | [res] => .ok res []
          | _ => .err .stackUnderflow []
      | none => .err .badFuncId [])

/-- End-to-end `stage1_driver` execution of a surface module `m`. -/
def runStage1Driver (m : Mod) (fuel : Nat) (arg : Val) : Outcome Val :=
  let sm := compileStage1 m
  match getElemOpt sm.funcs sm.entry with
  | some fn =>
    Outcome.bind (execS1Code sm fuel [arg] [] fn.code) fun resStk =>
      match resStk with
      | [res] => .ok res []
      | _ => .err .stackUnderflow []
  | none => .err .badFuncId []

/-- Associativity of `Outcome.bind`. -/
theorem Outcome.bind_assoc {α β γ : Type} (m : Outcome α) (f : α → Outcome β) (g : β → Outcome γ) :
    Outcome.bind (Outcome.bind m f) g = Outcome.bind m (fun x => Outcome.bind (f x) g) := by
  cases m with
  | err k tr => rfl
  | ok v tr1 =>
    simp only [Outcome.bind_ok, Outcome.prependTrace_bind]

/-- Appending instruction sequences corresponds to sequential monadic bind. -/
theorem execS1CodeStep_append (callFn : Nat → Val → Outcome Val) (env stk : List Val)
    (c1 c2 : List S1Instr) :
    execS1CodeStep callFn env stk (c1 ++ c2) =
    Outcome.bind (execS1CodeStep callFn env stk c1) (fun stk' => execS1CodeStep callFn env stk' c2) := by
  induction c1 generalizing stk with
  | nil =>
    simp [execS1CodeStep, Outcome.bind_ok, Outcome.prependTrace_nil]
  | cons instr rest ih =>
    simp only [List.cons_append, execS1CodeStep, Outcome.bind_assoc]
    apply OutcomeBisim.bind_congr (OutcomeBisim.refl _)
    intro stk'
    exact ih stk'

/-- Single-fuel-layer simulation theorem for `s1LowerExpr`. -/
theorem s1LowerExpr_step_correct (callFn1 callFn2 : Nat → Val → Outcome Val)
    (hcall : ∀ fid v, callFn1 fid v = callFn2 fid v)
    (env stk : List Val) (e : Expr) :
    execS1CodeStep callFn1 env stk (s1LowerExpr e) =
    Outcome.bind (evalExprStep callFn2 env e) (fun v => .ok (v :: stk) []) := by
  induction e generalizing env stk with
  | litInt n => rfl
  | litBool b => rfl
  | var idx =>
    simp only [s1LowerExpr, evalExprStep, execS1CodeStep, execS1InstrStep]
    cases getElemOpt env idx <;> rfl
  | unOp op e ih =>
    simp only [s1LowerExpr, evalExprStep]
    rw [execS1CodeStep_append, ih]
    simp only [Outcome.bind_assoc]
    apply OutcomeBisim.bind_congr (OutcomeBisim.refl _)
    intro v
    simp only [Outcome.bind_ok, Outcome.prependTrace_nil, execS1CodeStep, execS1InstrStep]
    cases evalUnOp op v <;> simp [Outcome.bind, OutcomeBisim]
  | binOp op l r ihl ihr =>
    simp only [s1LowerExpr, evalExprStep]
    rw [execS1CodeStep_append, execS1CodeStep_append, ihl]
    simp only [Outcome.bind_assoc]
    apply OutcomeBisim.bind_congr (OutcomeBisim.refl _)
    intro v1
    simp only [Outcome.bind_ok, Outcome.prependTrace_nil]
    rw [ihr]
    simp only [Outcome.bind_assoc]
    apply OutcomeBisim.bind_congr (OutcomeBisim.refl _)
    intro v2
    simp only [Outcome.bind_ok, Outcome.prependTrace_nil, execS1CodeStep, execS1InstrStep]
    cases evalBinOp op v1 v2 <;> simp [Outcome.bind, OutcomeBisim]
  | letIn rhs body ihr ihb =>
    simp only [s1LowerExpr, evalExprStep]
    rw [execS1CodeStep_append, ihr]
    simp only [Outcome.bind_assoc]
    apply OutcomeBisim.bind_congr (OutcomeBisim.refl _)
    intro v
    simp only [Outcome.bind_ok, Outcome.prependTrace_nil, execS1CodeStep, execS1InstrStep]
    rw [ihb (v :: env) []]
    simp only [Outcome.bind_assoc]
    apply OutcomeBisim.bind_congr (OutcomeBisim.refl _)
    intro res
    simp [Outcome.bind_ok, Outcome.prependTrace_nil, OutcomeBisim]
  | ifThenElse c t f ihc iht ihf =>
    simp only [s1LowerExpr, evalExprStep]
    rw [execS1CodeStep_append, ihc]
    simp only [Outcome.bind_assoc]
    apply OutcomeBisim.bind_congr (OutcomeBisim.refl _)
    intro vc
    simp only [Outcome.bind_ok, Outcome.prependTrace_nil, execS1CodeStep, execS1InstrStep]
    cases vc with
    | vInt _ => rfl
    | vBool b =>
      cases b with
      | true =>
        rw [iht env [], Outcome.prependTrace_bind, Outcome.prependTrace_bind]
        simp only [Outcome.bind_assoc, OutcomeBisim]
        congr 1
      | false =>
        rw [ihf env [], Outcome.prependTrace_bind, Outcome.prependTrace_bind]
        simp only [Outcome.bind_assoc, OutcomeBisim]
        congr 1
  | emit e ih =>
    simp only [s1LowerExpr, evalExprStep]
    rw [execS1CodeStep_append, ih]
    simp only [Outcome.bind_assoc]
    apply OutcomeBisim.bind_congr (OutcomeBisim.refl _)
    intro v
    simp [Outcome.bind_ok, execS1CodeStep, execS1InstrStep, Outcome.prependTrace, OutcomeBisim]
  | call fid arg iha =>
    simp only [s1LowerExpr, evalExprStep]
    rw [execS1CodeStep_append, iha]
    simp only [Outcome.bind_assoc]
    apply OutcomeBisim.bind_congr (OutcomeBisim.refl _)
    intro vArg
    simp only [Outcome.bind_ok, Outcome.prependTrace_nil, execS1CodeStep, execS1InstrStep, hcall]
    cases callFn2 fid vArg <;> simp [Outcome.bind, OutcomeBisim]

/-- Full fuel-indexed simulation theorem for `stage1_driver`. -/
theorem s1LowerExpr_correct (m : Mod) (fuel : Nat) :
    ∀ (env stk : List Val) (e : Expr),
      execS1Code (compileStage1 m) fuel env stk (s1LowerExpr e) =
      Outcome.bind (evalExpr m fuel env e) (fun v => .ok (v :: stk) []) := by
  induction fuel with
  | zero =>
    intro env stk e
    exact s1LowerExpr_step_correct _ _ (fun _ _ => rfl) env stk e
  | succ fuel' ihFuel =>
    intro env stk e
    apply s1LowerExpr_step_correct
    intro fid vArg
    simp only [compileStage1, getElemOpt_map]
    cases getElemOpt m.funcs fid with
    | none => rfl
    | some fn =>
      simp only [Option.map_some]
      have h := ihFuel [vArg] [] fn.body
      unfold compileStage1 at h
      rw [h]
      cases evalExpr m fuel' [vArg] fn.body <;> simp [Outcome.bind]

/-- `stage1_driver` is observationally bisimilar to the reference source
semantics on every module, fuel budget, and argument. -/
theorem stage1_driver_bisim_source (m : Mod) (fuel : Nat) (arg : Val) :
    OutcomeBisim (runStage1Driver m fuel arg) (evalMod m fuel arg) := by
  unfold OutcomeBisim runStage1Driver evalMod compileStage1
  simp only [getElemOpt_map]
  cases getElemOpt m.funcs m.entry with
  | none => rfl
  | some fn =>
    simp only [Option.map_some]
    have h := s1LowerExpr_correct m fuel [arg] [] fn.body
    unfold compileStage1 at h
    rw [h]
    cases evalExpr m fuel [arg] fn.body <;> simp [Outcome.bind]

/-! ## Part 5: Pipeline B — Verified Pipeline (`ZIR` -> `optZir` -> `verifyZir` -> `LowZir`) -/

/-! ### Stage B1: `ZIR` Representation & Elaboration -/

/-- Verified RVSDG/ANF intermediate representation (`ZIR`). -/
inductive ZirExpr where
  | zConstInt (n : Int)
  | zConstBool (b : Bool)
  | zVar (idx : Nat)
  | zUnOp (op : UnOp) (e : ZirExpr)
  | zBinOp (op : BinOp) (lhs rhs : ZirExpr)
  | zLet (rhs body : ZirExpr)
  | zBranch (cond tBr fBr : ZirExpr)
  | zObsBranch (taken : Bool) (body : ZirExpr)
  | zEmit (e : ZirExpr)
  | zCall (fid : Nat) (arg : ZirExpr)
  deriving DecidableEq, Repr

/-- `ZIR` function declaration. -/
structure ZirFunc where
  paramTy : Ty
  retTy : Ty
  body : ZirExpr
  deriving DecidableEq, Repr

/-- `ZIR` module. -/
structure ZirMod where
  funcs : List ZirFunc
  entry : Nat
  deriving DecidableEq, Repr

/-- Elaborates a surface `Expr` into `ZirExpr`. -/
def elabExpr : Expr → ZirExpr
  | .litInt n => .zConstInt n
  | .litBool b => .zConstBool b
  | .var idx => .zVar idx
  | .unOp op e => .zUnOp op (elabExpr e)
  | .binOp op l r => .zBinOp op (elabExpr l) (elabExpr r)
  | .letIn rhs body => .zLet (elabExpr rhs) (elabExpr body)
  | .ifThenElse c t f => .zBranch (elabExpr c) (elabExpr t) (elabExpr f)
  | .emit e => .zEmit (elabExpr e)
  | .call fid arg => .zCall fid (elabExpr arg)

/-- Elaborates a surface `Mod` into `ZirMod`. -/
def elabMod (m : Mod) : ZirMod :=
  { funcs := m.funcs.map (fun fn => { paramTy := fn.paramTy, retTy := fn.retTy, body := elabExpr fn.body }),
    entry := m.entry }

/-- Single-fuel-layer structurally recursive evaluator for `ZirExpr`. -/
def evalZirExprStep (callFn : Nat → Val → Outcome Val) : List Val → ZirExpr → Outcome Val
  | _, .zConstInt n => .ok (.vInt n) []
  | _, .zConstBool b => .ok (.vBool b) []
  | env, .zVar idx =>
    match getElemOpt env idx with
    | some v => .ok v []
    | none => .err .unboundVar []
  | env, .zUnOp op e =>
    Outcome.bind (evalZirExprStep callFn env e) (evalUnOp op)
  | env, .zBinOp op l r =>
    Outcome.bind (evalZirExprStep callFn env l) fun v1 =>
      Outcome.bind (evalZirExprStep callFn env r) fun v2 =>
        evalBinOp op v1 v2
  | env, .zLet rhs body =>
    Outcome.bind (evalZirExprStep callFn env rhs) fun v =>
      evalZirExprStep callFn (v :: env) body
  | env, .zBranch c t f =>
    Outcome.bind (evalZirExprStep callFn env c) fun vc =>
      match vc with
      | .vBool true =>
        Outcome.prependTrace [.branchTaken true] (evalZirExprStep callFn env t)
      | .vBool false =>
        Outcome.prependTrace [.branchTaken false] (evalZirExprStep callFn env f)
      | _ => .err .typeError []
  | env, .zObsBranch taken body =>
    Outcome.prependTrace [.branchTaken taken] (evalZirExprStep callFn env body)
  | env, .zEmit e =>
    Outcome.bind (evalZirExprStep callFn env e) fun v =>
      .ok v [emitEventOfVal v]
  | env, .zCall fid arg =>
    Outcome.bind (evalZirExprStep callFn env arg) (callFn fid)

/-- Fuel-indexed big-step semantics of `ZirExpr` (structurally recursive on `fuel`). -/
def evalZirExpr (zm : ZirMod) : Nat → List Val → ZirExpr → Outcome Val
  | 0 => evalZirExprStep (fun _ _ => .err .fuelExhausted [])
  | fuel' + 1 =>
    evalZirExprStep (fun fid vArg =>
      match getElemOpt zm.funcs fid with
      | some fn => evalZirExpr zm fuel' [vArg] fn.body
      | none => .err .badFuncId [])

/-- Big-step semantics of `ZirMod`. -/
def evalZirMod (zm : ZirMod) (fuel : Nat) (arg : Val) : Outcome Val :=
  match getElemOpt zm.funcs zm.entry with
  | some fn => evalZirExpr zm fuel [arg] fn.body
  | none => .err .badFuncId []

/-- Single-fuel-layer bisimulation for `elabExpr`. -/
theorem elabExpr_step_bisim (callFn1 callFn2 : Nat → Val → Outcome Val)
    (hcall : ∀ fid v, callFn1 fid v = callFn2 fid v)
    (env : List Val) (e : Expr) :
    evalZirExprStep callFn1 env (elabExpr e) = evalExprStep callFn2 env e := by
  induction e generalizing env with
  | litInt _ => rfl
  | litBool _ => rfl
  | var _ => rfl
  | unOp op e ih => simp only [elabExpr, evalZirExprStep, evalExprStep, ih]
  | binOp op l r ihl ihr =>
    simp only [elabExpr, evalZirExprStep, evalExprStep, ihl]
    apply OutcomeBisim.bind_congr (OutcomeBisim.refl _)
    intro v1; rw [ihr]; rfl
  | letIn rhs body ihr ihb =>
    simp only [elabExpr, evalZirExprStep, evalExprStep, ihr]
    apply OutcomeBisim.bind_congr (OutcomeBisim.refl _)
    intro v; exact ihb (v :: env)
  | ifThenElse c t f ihc iht ihf =>
    simp only [elabExpr, evalZirExprStep, evalExprStep, ihc]
    apply OutcomeBisim.bind_congr (OutcomeBisim.refl _)
    intro vc
    cases vc with
    | vInt _ => rfl
    | vBool b => cases b <;> simp [iht, ihf] <;> rfl
  | emit e ih => simp only [elabExpr, evalZirExprStep, evalExprStep, ih]
  | call fid arg iha =>
    simp only [elabExpr, evalZirExprStep, evalExprStep, iha]
    apply OutcomeBisim.bind_congr (OutcomeBisim.refl _)
    intro vArg; exact hcall fid vArg

/-- `ZIR` elaboration preserves exact semantics for every expression and fuel budget. -/
theorem elabExpr_bisim (m : Mod) (fuel : Nat) :
    ∀ (env : List Val) (e : Expr),
      evalZirExpr (elabMod m) fuel env (elabExpr e) = evalExpr m fuel env e := by
  induction fuel with
  | zero =>
    intro env e
    exact elabExpr_step_bisim _ _ (fun _ _ => rfl) env e
  | succ fuel' ihFuel =>
    intro env e
    apply elabExpr_step_bisim
    intro fid vArg
    simp only [elabMod, getElemOpt_map]
    cases getElemOpt m.funcs fid with
    | none => rfl
    | some fn =>
      simp only [Option.map_some]
      exact ihFuel [vArg] fn.body

theorem zir_elab_bisim_source (m : Mod) (fuel : Nat) (arg : Val) :
    OutcomeBisim (evalZirMod (elabMod m) fuel arg) (evalMod m fuel arg) := by
  unfold OutcomeBisim evalZirMod evalMod elabMod
  simp only [getElemOpt_map]
  cases getElemOpt m.funcs m.entry with
  | none => rfl
  | some fn =>
    simp only [Option.map_some]
    exact elabExpr_bisim m fuel [arg] fn.body

/-! ### Stage B2: Verified `ZIR` Optimizer (`optZirExpr` / `optZirMod`) -/

/-- Verified constant-folding and dead-branch elimination pass on `ZIR`.
- Folds constant `neg`, `not`, `add`, `sub`, `mul`, `eq`, `lt`, and checked
  non-zero `sdiv` (strictly preserving `sdiv _ 0` as a fail-closed trap).
- Eliminates constant-condition branches while preserving the exact
  `ObsEvent.branchTaken` observation via `ZirExpr.zObsBranch`.
- Never drops observable `zEmit` nodes or traps. -/
def optZirExpr : ZirExpr → ZirExpr
  | .zConstInt n => .zConstInt n
  | .zConstBool b => .zConstBool b
  | .zVar idx => .zVar idx
  | .zUnOp op e =>
    let e' := optZirExpr e
    match op, e' with
    | .neg, .zConstInt n => .zConstInt (-n)
    | .not, .zConstBool b => .zConstBool (!b)
    | _, _ => .zUnOp op e'
  | .zBinOp op l r =>
    let l' := optZirExpr l
    let r' := optZirExpr r
    match op, l', r' with
    | .add, .zConstInt a, .zConstInt b => .zConstInt (a + b)
    | .sub, .zConstInt a, .zConstInt b => .zConstInt (a - b)
    | .mul, .zConstInt a, .zConstInt b => .zConstInt (a * b)
    | .sdiv, .zConstInt a, .zConstInt b =>
      if b == 0 then .zBinOp .sdiv (.zConstInt a) (.zConstInt 0)
      else .zConstInt (a / b)
    | .eq, .zConstInt a, .zConstInt b => .zConstBool (a == b)
    | .lt, .zConstInt a, .zConstInt b => .zConstBool (decide (a < b))
    | _, _, _ => .zBinOp op l' r'
  | .zLet rhs body => .zLet (optZirExpr rhs) (optZirExpr body)
  | .zBranch c t f =>
    let c' := optZirExpr c
    let t' := optZirExpr t
    let f' := optZirExpr f
    match c' with
    | .zConstBool true => .zObsBranch true t'
    | .zConstBool false => .zObsBranch false f'
    | _ => .zBranch c' t' f'
  | .zObsBranch taken body => .zObsBranch taken (optZirExpr body)
  | .zEmit e => .zEmit (optZirExpr e)
  | .zCall fid arg => .zCall fid (optZirExpr arg)

/-- Applies `optZirExpr` to every function in a `ZirMod`. -/
def optZirMod (zm : ZirMod) : ZirMod :=
  { funcs := zm.funcs.map (fun fn => { fn with body := optZirExpr fn.body }),
    entry := zm.entry }

/-- Local soundness of unary constant folding. -/
theorem optZirUnOp_sound (callFn : Nat → Val → Outcome Val) (env : List Val)
    (op : UnOp) (e' : ZirExpr) :
    evalZirExprStep callFn env
      (match op, e' with
       | .neg, .zConstInt n => .zConstInt (-n)
       | .not, .zConstBool b => .zConstBool (!b)
       | _, _ => .zUnOp op e') =
    Outcome.bind (evalZirExprStep callFn env e') (evalUnOp op) := by
  split <;> rfl

/-- Local soundness of binary constant folding (including fail-closed `sdiv _ 0`). -/
theorem optZirBinOp_sound (callFn : Nat → Val → Outcome Val) (env : List Val)
    (op : BinOp) (l' r' : ZirExpr) :
    evalZirExprStep callFn env
      (match op, l', r' with
       | .add, .zConstInt a, .zConstInt b => .zConstInt (a + b)
       | .sub, .zConstInt a, .zConstInt b => .zConstInt (a - b)
       | .mul, .zConstInt a, .zConstInt b => .zConstInt (a * b)
       | .sdiv, .zConstInt a, .zConstInt b =>
         if b == 0 then .zBinOp .sdiv (.zConstInt a) (.zConstInt 0)
         else .zConstInt (a / b)
       | .eq, .zConstInt a, .zConstInt b => .zConstBool (a == b)
       | .lt, .zConstInt a, .zConstInt b => .zConstBool (decide (a < b))
       | _, _, _ => .zBinOp op l' r') =
    Outcome.bind (evalZirExprStep callFn env l') (fun v1 =>
      Outcome.bind (evalZirExprStep callFn env r') (fun v2 => evalBinOp op v1 v2)) := by
  split
  · rfl
  · rfl
  · rfl
  · rename_i a b
    by_cases hb : (b == 0) = true <;> simp [hb, evalZirExprStep, evalBinOp, Outcome.bind]
  · rfl
  · rfl
  · rfl

/-- Local soundness of dead-branch elimination preserving `branchTaken`. -/
theorem optZirBranch_sound (callFn : Nat → Val → Outcome Val) (env : List Val)
    (c' t' f' : ZirExpr) :
    evalZirExprStep callFn env
      (match c' with
       | .zConstBool true => .zObsBranch true t'
       | .zConstBool false => .zObsBranch false f'
       | _ => .zBranch c' t' f') =
    Outcome.bind (evalZirExprStep callFn env c') (fun vc =>
      match vc with
      | .vBool true => Outcome.prependTrace [.branchTaken true] (evalZirExprStep callFn env t')
      | .vBool false => Outcome.prependTrace [.branchTaken false] (evalZirExprStep callFn env f')
      | _ => .err .typeError []) := by
  split
  · simp [evalZirExprStep, Outcome.bind_ok, Outcome.prependTrace_nil]
  · simp [evalZirExprStep, Outcome.bind_ok, Outcome.prependTrace_nil]
  · rfl

/-- Single-fuel-layer bisimulation for `optZirExpr`. -/
theorem optZirExpr_step_bisim (callFn1 callFn2 : Nat → Val → Outcome Val)
    (hcall : ∀ fid v, callFn1 fid v = callFn2 fid v)
    (env : List Val) (e : ZirExpr) :
    evalZirExprStep callFn1 env (optZirExpr e) = evalZirExprStep callFn2 env e := by
  induction e generalizing env with
  | zConstInt _ => rfl
  | zConstBool _ => rfl
  | zVar _ => rfl
  | zUnOp op e ih =>
    simp only [optZirExpr]
    rw [optZirUnOp_sound, ih]
    rfl
  | zBinOp op l r ihl ihr =>
    simp only [optZirExpr]
    rw [optZirBinOp_sound, ihl]
    simp only [evalZirExprStep]
    apply OutcomeBisim.bind_congr (OutcomeBisim.refl _)
    intro v1; rw [ihr]; rfl
  | zLet rhs body ihr ihb =>
    simp only [optZirExpr, evalZirExprStep, ihr]
    apply OutcomeBisim.bind_congr (OutcomeBisim.refl _)
    intro v; exact ihb (v :: env)
  | zBranch c t f ihc iht ihf =>
    simp only [optZirExpr]
    rw [optZirBranch_sound, ihc]
    simp only [evalZirExprStep]
    apply OutcomeBisim.bind_congr (OutcomeBisim.refl _)
    intro vc
    cases vc with
    | vInt _ => rfl
    | vBool b => cases b <;> simp [iht, ihf] <;> rfl
  | zObsBranch taken body ih =>
    simp only [optZirExpr, evalZirExprStep, ih]
  | zEmit e ih =>
    simp only [optZirExpr, evalZirExprStep, ih]
  | zCall fid arg iha =>
    simp only [optZirExpr, evalZirExprStep, iha]
    apply OutcomeBisim.bind_congr (OutcomeBisim.refl _)
    intro vArg; exact hcall fid vArg

/-- `optZirMod` preserves exact observable semantics for all `ZirExpr`s and fuel budgets. -/
theorem optZirExpr_bisim (zm : ZirMod) (fuel : Nat) :
    ∀ (env : List Val) (e : ZirExpr),
      evalZirExpr (optZirMod zm) fuel env (optZirExpr e) = evalZirExpr zm fuel env e := by
  induction fuel with
  | zero =>
    intro env e
    exact optZirExpr_step_bisim _ _ (fun _ _ => rfl) env e
  | succ fuel' ihFuel =>
    intro env e
    apply optZirExpr_step_bisim
    intro fid vArg
    simp only [optZirMod, getElemOpt_map]
    cases getElemOpt zm.funcs fid with
    | none => rfl
    | some fn =>
      simp only [Option.map_some]
      exact ihFuel [vArg] fn.body

theorem zir_opt_bisim (zm : ZirMod) (fuel : Nat) (arg : Val) :
    OutcomeBisim (evalZirMod (optZirMod zm) fuel arg) (evalZirMod zm fuel arg) := by
  unfold OutcomeBisim evalZirMod optZirMod
  simp only [getElemOpt_map]
  cases getElemOpt zm.funcs zm.entry with
  | none => rfl
  | some fn =>
    simp only [Option.map_some]
    exact optZirExpr_bisim zm fuel [arg] fn.body

/-! ### Stage B3: Fail-Closed `ZIR` Header & Structural Verifier (`verifyZirMod`) -/

/-- Structural verifier for `ZirMod` mirroring `check_zir_module_header` in
`zed/selfhost/zedc_full/verified_zir_to_lowzir.zed`. -/
def verifyZirMod (zm : ZirMod) : Bool :=
  !zm.funcs.isEmpty && (zm.entry < zm.funcs.length)

theorem verifyZirMod_of_wellTyped (m : Mod) (hwt : WellTypedMod m) :
    verifyZirMod (optZirMod (elabMod m)) = true := by
  unfold verifyZirMod optZirMod elabMod
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
             List.length_map, decide_eq_true_eq]
  refine ⟨?_, hwt.entryValid⟩
  intro h
  have : m.funcs = [] := by
    cases hmf : m.funcs with
    | nil => rfl
    | cons _ _ => rw [hmf] at h; simp at h
  exact hwt.nonEmpty this

/-! ### Stage B4: `verified_zir_to_lowzir` Three-Address Register Lowering & `irValidate` -/

/-- Register file mapping virtual registers (`Nat`) to runtime values. -/
abbrev RegFile := Nat → Option Val

def RegFile.empty : RegFile := fun _ => none

def RegFile.set (rf : RegFile) (r : Nat) (v : Val) : RegFile :=
  fun x => if x == r then some v else rf x

theorem RegFile.set_self (rf : RegFile) (r : Nat) (v : Val) :
    (rf.set r v) r = some v := by
  simp [RegFile.set]

theorem RegFile.set_ne (rf : RegFile) (r x : Nat) (v : Val) (hne : x ≠ r) :
    (rf.set r v) x = rf x := by
  simp [RegFile.set, beq_false_of_ne hne]

/-- Three-address virtual-register instructions (`LowZir`, modeling `x64_full.ir.IrFunc`). -/
inductive LowZirInstr where
  | loadInt (dst : Nat) (n : Int)
  | loadBool (dst : Nat) (b : Bool)
  | mov (dst src : Nat)
  | unOp (dst : Nat) (op : UnOp) (src : Nat)
  | binOp (dst : Nat) (op : BinOp) (src1 src2 : Nat)
  | branch (dst : Nat) (condReg : Nat) (tBlock fBlock : List LowZirInstr) (tRes fRes : Nat)
  | obsBranch (dst : Nat) (taken : Bool) (bodyBlock : List LowZirInstr) (bodyRes : Nat)
  | emitReg (dst src : Nat)
  | callReg (dst : Nat) (fid : Nat) (argReg : Nat)

/-- Lowered `LowZir` function with parameter register `0`, linear instruction
block, and designated return virtual register `retReg`. -/
structure LowZirFunc where
  instrs : List LowZirInstr
  retReg : Nat

/-- Lowered `LowZir` module. -/
structure LowZirMod where
  funcs : List LowZirFunc
  entry : Nat

/-- Output of lowering a `ZirExpr` into `LowZir` instructions:
emitted instruction list, destination register holding the result, and next
fresh virtual register watermark. -/
structure LowerOut where
  instrs : List LowZirInstr
  resReg : Nat
  nextReg : Nat

/-- Lowers a `ZirExpr` to three-address `LowZir` instructions using lexical
register map `envRegs` (mapping De Bruijn indices to allocated registers) and
fresh register watermark `nextReg`. -/
def lowerZirExpr (envRegs : List Nat) (nextReg : Nat) : ZirExpr → LowerOut
  | .zConstInt n =>
    { instrs := [.loadInt nextReg n], resReg := nextReg, nextReg := nextReg + 1 }
  | .zConstBool b =>
    { instrs := [.loadBool nextReg b], resReg := nextReg, nextReg := nextReg + 1 }
  | .zVar idx =>
    match getElemOpt envRegs idx with
    | some r => { instrs := [.mov nextReg r], resReg := nextReg, nextReg := nextReg + 1 }
    | none => { instrs := [.mov nextReg nextReg], resReg := nextReg, nextReg := nextReg + 1 }
  | .zUnOp op e =>
    let o1 := lowerZirExpr envRegs nextReg e
    { instrs := o1.instrs ++ [.unOp o1.nextReg op o1.resReg],
      resReg := o1.nextReg,
      nextReg := o1.nextReg + 1 }
  | .zBinOp op l r =>
    let o1 := lowerZirExpr envRegs nextReg l
    let o2 := lowerZirExpr envRegs o1.nextReg r
    { instrs := o1.instrs ++ o2.instrs ++ [.binOp o2.nextReg op o1.resReg o2.resReg],
      resReg := o2.nextReg,
      nextReg := o2.nextReg + 1 }
  | .zLet rhs body =>
    let o1 := lowerZirExpr envRegs nextReg rhs
    let o2 := lowerZirExpr (o1.resReg :: envRegs) o1.nextReg body
    { instrs := o1.instrs ++ o2.instrs,
      resReg := o2.resReg,
      nextReg := o2.nextReg }
  | .zBranch c t f =>
    let oc := lowerZirExpr envRegs nextReg c
    let ot := lowerZirExpr envRegs oc.nextReg t
    let of := lowerZirExpr envRegs ot.nextReg f
    { instrs := oc.instrs ++ [.branch of.nextReg oc.resReg ot.instrs of.instrs ot.resReg of.resReg],
      resReg := of.nextReg,
      nextReg := of.nextReg + 1 }
  | .zObsBranch taken body =>
    let ob := lowerZirExpr envRegs nextReg body
    { instrs := [.obsBranch ob.nextReg taken ob.instrs ob.resReg],
      resReg := ob.nextReg,
      nextReg := ob.nextReg + 1 }
  | .zEmit e =>
    let o1 := lowerZirExpr envRegs nextReg e
    { instrs := o1.instrs ++ [.emitReg o1.nextReg o1.resReg],
      resReg := o1.nextReg,
      nextReg := o1.nextReg + 1 }
  | .zCall fid arg =>
    let o1 := lowerZirExpr envRegs nextReg arg
    { instrs := o1.instrs ++ [.callReg o1.nextReg fid o1.resReg],
      resReg := o1.nextReg,
      nextReg := o1.nextReg + 1 }

/-- Lowers a `ZirFunc` (parameter bound to register `0`, fresh watermark `1`). -/
def lowerZirFunc (fn : ZirFunc) : LowZirFunc :=
  let o := lowerZirExpr [0] 1 fn.body
  { instrs := o.instrs, retReg := o.resReg }

/-- Lowers a `ZirMod` to `LowZirMod` (mirroring `lower_verified_zir_module_full`). -/
def lowerZirMod (zm : ZirMod) : LowZirMod :=
  { funcs := zm.funcs.map lowerZirFunc, entry := zm.entry }

/-- Structural `irValidate` gate on `LowZirMod` (mirroring `x64_full.ir_validate`). -/
def irValidateMod (lm : LowZirMod) : Bool :=
  !lm.funcs.isEmpty && (lm.entry < lm.funcs.length)

theorem irValidateMod_of_verifyZirMod (zm : ZirMod) (hv : verifyZirMod zm = true) :
    irValidateMod (lowerZirMod zm) = true := by
  unfold verifyZirMod at hv
  unfold irValidateMod lowerZirMod
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
             List.length_map, decide_eq_true_eq] at hv ⊢
  refine ⟨?_, hv.2⟩
  intro h
  cases hzf : zm.funcs with
  | nil => exact hv.1 hzf
  | cons _ _ => rw [hzf] at h; simp at h

/- Single-fuel-layer structurally recursive `LowZir` register-machine interpreter. -/
mutual
def execLowZirInstrStep (callFn : Nat → Val → Outcome Val) (rf : RegFile) :
    LowZirInstr → Outcome RegFile
  | .loadInt dst n => .ok (rf.set dst (.vInt n)) []
  | .loadBool dst b => .ok (rf.set dst (.vBool b)) []
  | .mov dst src =>
    match rf src with
    | some v => .ok (rf.set dst v) []
    | none => .err .unboundVar []
  | .unOp dst op src =>
    match rf src with
    | some v => Outcome.bind (evalUnOp op v) (fun v' => .ok (rf.set dst v') [])
    | none => .err .unboundVar []
  | .binOp dst op src1 src2 =>
    match rf src1, rf src2 with
    | some v1, some v2 => Outcome.bind (evalBinOp op v1 v2) (fun v' => .ok (rf.set dst v') [])
    | _, _ => .err .unboundVar []
  | .branch dst condReg tBlock fBlock tRes fRes =>
    match rf condReg with
    | some (.vBool true) =>
      Outcome.prependTrace [.branchTaken true]
        (Outcome.bind (execLowZirCodeStep callFn rf tBlock) fun rf' =>
          match rf' tRes with
          | some v => .ok (rf'.set dst v) []
          | none => .err .invalidIr [])
    | some (.vBool false) =>
      Outcome.prependTrace [.branchTaken false]
        (Outcome.bind (execLowZirCodeStep callFn rf fBlock) fun rf' =>
          match rf' fRes with
          | some v => .ok (rf'.set dst v) []
          | none => .err .invalidIr [])
    | some _ => .err .typeError []
    | none => .err .unboundVar []
  | .obsBranch dst taken bodyBlock bodyRes =>
    Outcome.prependTrace [.branchTaken taken]
      (Outcome.bind (execLowZirCodeStep callFn rf bodyBlock) fun rf' =>
        match rf' bodyRes with
        | some v => .ok (rf'.set dst v) []
        | none => .err .invalidIr [])
  | .emitReg dst src =>
    match rf src with
    | some v => .ok (rf.set dst v) [emitEventOfVal v]
    | none => .err .unboundVar []
  | .callReg dst fid argReg =>
    match rf argReg with
    | some vArg => Outcome.bind (callFn fid vArg) (fun vRet => .ok (rf.set dst vRet) [])
    | none => .err .unboundVar []

def execLowZirCodeStep (callFn : Nat → Val → Outcome Val) (rf : RegFile) :
    List LowZirInstr → Outcome RegFile
  | [] => .ok rf []
  | instr :: rest =>
    Outcome.bind (execLowZirInstrStep callFn rf instr) (fun rf' => execLowZirCodeStep callFn rf' rest)
end

/-- Fuel-indexed `LowZir` execution (structurally recursive on `fuel`). -/
def execLowZirCode (lm : LowZirMod) : Nat → RegFile → List LowZirInstr → Outcome RegFile
  | 0 => execLowZirCodeStep (fun _ _ => .err .fuelExhausted [])
  | fuel' + 1 =>
    execLowZirCodeStep (fun fid vArg =>
      match getElemOpt lm.funcs fid with
      | some fn =>
        Outcome.bind (execLowZirCode lm fuel' (RegFile.empty.set 0 vArg) fn.instrs) fun rfCallee =>
          match rfCallee fn.retReg with
          | some vRet => .ok vRet []
          | none => .err .invalidIr []
      | none => .err .badFuncId [])

/-- Executes a lowered `LowZirMod` at `lm.entry`. -/
def execLowZirMod (lm : LowZirMod) (fuel : Nat) (arg : Val) : Outcome Val :=
  match getElemOpt lm.funcs lm.entry with
  | some fn =>
    Outcome.bind (execLowZirCode lm fuel (RegFile.empty.set 0 arg) fn.instrs) fun rf' =>
      match rf' fn.retReg with
      | some v => .ok v []
      | none => .err .invalidIr []
  | none => .err .badFuncId []

/-- End-to-end verified compilation and execution pipeline:
`typeCheckMod` -> `elabMod` -> `optZirMod` -> `verifyZirMod` -> `lowerZirMod`
-> `irValidateMod` -> `execLowZirMod`. -/
def compileVerifiedPipeline (m : Mod) : Except ErrKind LowZirMod :=
  if !typeCheckMod m then
    .error .typeError
  else
    let zm := optZirMod (elabMod m)
    if !verifyZirMod zm then
      .error .unsupportedZir
    else
      let lm := lowerZirMod zm
      if !irValidateMod lm then
        .error .invalidIr
      else
        .ok lm

/-- Runs the full verified pipeline on module `m`. -/
def runVerifiedPipeline (m : Mod) (fuel : Nat) (arg : Val) : Outcome Val :=
  match compileVerifiedPipeline m with
  | .error k => .err k []
  | .ok lm => execLowZirMod lm fuel arg

/-! ### Proofs for `LowZir` Execution and Lowering Bisimulation -/

/-- Appending `LowZir` instruction blocks corresponds to monadic bind. -/
theorem execLowZirCodeStep_append (callFn : Nat → Val → Outcome Val) (rf : RegFile)
    (c1 c2 : List LowZirInstr) :
    execLowZirCodeStep callFn rf (c1 ++ c2) =
    Outcome.bind (execLowZirCodeStep callFn rf c1) (fun rf' => execLowZirCodeStep callFn rf' c2) := by
  induction c1 generalizing rf with
  | nil =>
    simp [execLowZirCodeStep, Outcome.bind_ok, Outcome.prependTrace_nil]
  | cons instr rest ih =>
    simp only [List.cons_append, execLowZirCodeStep, Outcome.bind_assoc]
    apply OutcomeBisim.bind_congr (OutcomeBisim.refl _)
    intro rf'
    exact ih rf'

/-- Watermark monotonicity & freshness for `lowerZirExpr`:
`nextReg ≤ resReg < out.nextReg`. -/
theorem lowerZirExpr_bounds (envRegs : List Nat) (nextReg : Nat) (e : ZirExpr) :
    nextReg ≤ (lowerZirExpr envRegs nextReg e).resReg ∧
    (lowerZirExpr envRegs nextReg e).resReg < (lowerZirExpr envRegs nextReg e).nextReg := by
  induction e generalizing envRegs nextReg with
  | zConstInt _ => simp [lowerZirExpr]
  | zConstBool _ => simp [lowerZirExpr]
  | zVar idx =>
    simp only [lowerZirExpr]
    cases getElemOpt envRegs idx <;> simp
  | zUnOp op e ih =>
    simp only [lowerZirExpr]
    have h1 := ih envRegs nextReg
    omega
  | zBinOp op l r ihl ihr =>
    simp only [lowerZirExpr]
    have h1 := ihl envRegs nextReg
    have h2 := ihr envRegs (lowerZirExpr envRegs nextReg l).nextReg
    omega
  | zLet rhs body ihr ihb =>
    simp only [lowerZirExpr]
    have h1 := ihr envRegs nextReg
    have h2 := ihb ((lowerZirExpr envRegs nextReg rhs).resReg :: envRegs)
                   (lowerZirExpr envRegs nextReg rhs).nextReg
    omega
  | zBranch c t f ihc iht ihf =>
    simp only [lowerZirExpr]
    have hc := ihc envRegs nextReg
    have ht := iht envRegs (lowerZirExpr envRegs nextReg c).nextReg
    have hf := ihf envRegs (lowerZirExpr envRegs (lowerZirExpr envRegs nextReg c).nextReg t).nextReg
    omega
  | zObsBranch taken body ih =>
    simp only [lowerZirExpr]
    have hb := ih envRegs nextReg
    omega
  | zEmit e ih =>
    simp only [lowerZirExpr]
    have h1 := ih envRegs nextReg
    omega
  | zCall fid arg iha =>
    simp only [lowerZirExpr]
    have h1 := iha envRegs nextReg
    omega

/-- Environment-to-register-file agreement invariant. -/
structure RegEnvRel (env : List Val) (envRegs : List Nat) (rf : RegFile) (nextReg : Nat) : Prop where
  lenEq : env.length = envRegs.length
  regsLt : ∀ r ∈ envRegs, r < nextReg
  unusedFresh : ∀ r, nextReg ≤ r → rf r = none
  valAgree : ∀ idx v r, getElemOpt env idx = some v → getElemOpt envRegs idx = some r → rf r = some v

theorem getElemOpt_some_iff_lt {α : Type} (xs : List α) (idx : Nat) :
    (∃ x, getElemOpt xs idx = some x) ↔ idx < xs.length := by
  induction xs generalizing idx with
  | nil =>
    cases idx <;> simp [getElemOpt]
  | cons a xs ih =>
    cases idx with
    | zero => simp [getElemOpt]
    | succ k =>
      simp only [getElemOpt, List.length_cons]
      constructor
      · intro h; have := (ih k).mp h; omega
      · intro h; exact (ih k).mpr (by omega)

theorem getElemOpt_mem {α : Type} {xs : List α} {idx : Nat} {x : α}
    (h : getElemOpt xs idx = some x) : x ∈ xs := by
  induction xs generalizing idx with
  | nil => cases idx <;> simp [getElemOpt] at h
  | cons a xs ih =>
    cases idx with
    | zero =>
      simp [getElemOpt] at h; subst h; simp
    | succ k =>
      simp [getElemOpt] at h
      exact List.mem_cons_of_mem a (ih h)

/-- Strengthening `RegEnvRel` when fresh registers at or above `nextReg` are
written without touching any register `< nextReg`. -/
theorem RegEnvRel.advance {env : List Val} {envRegs : List Nat} {rf rf' : RegFile}
    {nextReg nextReg' : Nat}
    (hrel : RegEnvRel env envRegs rf nextReg)
    (hle : nextReg ≤ nextReg')
    (hpres : ∀ r, r < nextReg → rf' r = rf r)
    (hfresh : ∀ r, nextReg' ≤ r → rf' r = none) :
    RegEnvRel env envRegs rf' nextReg' := by
  refine ⟨hrel.lenEq, ?_, hfresh, ?_⟩
  · intro r hr
    have := hrel.regsLt r hr
    omega
  · intro idx v r hv hr
    have hrlt : r < nextReg := hrel.regsLt r (getElemOpt_mem hr)
    rw [hpres r hrlt]
    exact hrel.valAgree idx v r hv hr

/-- Extending `RegEnvRel` with a newly bound `let` register `resReg` holding `v`. -/
theorem RegEnvRel.cons {env : List Val} {envRegs : List Nat} {rf rf' : RegFile}
    {nextReg nextReg' resReg : Nat} {v : Val}
    (hrel : RegEnvRel env envRegs rf nextReg)
    (hresLt : resReg < nextReg')
    (hle : nextReg ≤ nextReg')
    (hpres : ∀ r, r < nextReg → rf' r = rf r)
    (hfresh : ∀ r, nextReg' ≤ r → rf' r = none)
    (hval : rf' resReg = some v) :
    RegEnvRel (v :: env) (resReg :: envRegs) rf' nextReg' := by
  refine ⟨by simp [hrel.lenEq], ?_, hfresh, ?_⟩
  · intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hmem
    · exact hresLt
    · have := hrel.regsLt r hmem; omega
  · intro idx v' r hv hr
    cases idx with
    | zero =>
      simp [getElemOpt] at hv hr
      subst hv; subst hr; exact hval
    | succ k =>
      simp [getElemOpt] at hv hr
      have hrlt : r < nextReg := hrel.regsLt r (getElemOpt_mem hr)
      rw [hpres r hrlt]
      exact hrel.valAgree k v' r hv hr

/-- Main simulation invariant for `lowerZirExpr`. -/
def LowZirSimResult (o : LowerOut) (nextReg : Nat) (rf : RegFile)
    (resLow : Outcome RegFile) (resZir : Outcome Val) : Prop :=
  match resZir with
  | .err k tr => resLow = .err k tr
  | .ok v tr =>
    ∃ rf', resLow = .ok rf' tr ∧
      rf' o.resReg = some v ∧
      (∀ r, r < nextReg → rf' r = rf r) ∧
      (∀ r, o.nextReg ≤ r → rf' r = none)

/-- Single-fuel-layer simulation theorem for `lowerZirExpr`. -/
theorem lowerZirExpr_step_correct (callFn1 callFn2 : Nat → Val → Outcome Val)
    (hcall : ∀ fid v, callFn1 fid v = callFn2 fid v) :
    ∀ (env : List Val) (envRegs : List Nat) (rf : RegFile) (nextReg : Nat) (e : ZirExpr),
      RegEnvRel env envRegs rf nextReg →
      LowZirSimResult (lowerZirExpr envRegs nextReg e) nextReg rf
        (execLowZirCodeStep callFn1 rf (lowerZirExpr envRegs nextReg e).instrs)
        (evalZirExprStep callFn2 env e) := by
  intro env envRegs rf nextReg e hrel
  induction e generalizing env envRegs rf nextReg with
  | zConstInt n =>
    simp only [lowerZirExpr, evalZirExprStep, execLowZirCodeStep, execLowZirInstrStep,
               Outcome.bind, LowZirSimResult]
    refine ⟨rf.set nextReg (.vInt n), rfl, RegFile.set_self _ _ _, ?_, ?_⟩
    · intro r hr; exact RegFile.set_ne _ _ _ _ (by omega)
    · intro r hr
      rw [RegFile.set_ne _ _ _ _ (by omega)]
      exact hrel.unusedFresh r (by omega)
  | zConstBool b =>
    simp only [lowerZirExpr, evalZirExprStep, execLowZirCodeStep, execLowZirInstrStep,
               Outcome.bind, LowZirSimResult]
    refine ⟨rf.set nextReg (.vBool b), rfl, RegFile.set_self _ _ _, ?_, ?_⟩
    · intro r hr; exact RegFile.set_ne _ _ _ _ (by omega)
    · intro r hr
      rw [RegFile.set_ne _ _ _ _ (by omega)]
      exact hrel.unusedFresh r (by omega)
  | zVar idx =>
    simp only [lowerZirExpr, evalZirExprStep]
    cases hv : getElemOpt env idx with
    | none =>
      have hlt : ¬ idx < env.length := by
        intro h; rcases (getElemOpt_some_iff_lt env idx).mpr h with ⟨x, hx⟩
        rw [hv] at hx; cases hx
      have hnoneR : getElemOpt envRegs idx = none := by
        cases hr : getElemOpt envRegs idx with
        | none => rfl
        | some r =>
          have : idx < envRegs.length := (getElemOpt_some_iff_lt envRegs idx).mp ⟨r, hr⟩
          rw [← hrel.lenEq] at this
          exact absurd this hlt
      simp only [hnoneR, execLowZirCodeStep, execLowZirInstrStep, LowZirSimResult]
      rw [hrel.unusedFresh nextReg (Nat.le_refl _)]
      rfl
    | some v =>
      have hlt : idx < envRegs.length := by
        rw [← hrel.lenEq]
        exact (getElemOpt_some_iff_lt env idx).mp ⟨v, hv⟩
      rcases (getElemOpt_some_iff_lt envRegs idx).mpr hlt with ⟨r0, hr0⟩
      have hrf0 : rf r0 = some v := hrel.valAgree idx v r0 hv hr0
      simp only [hr0, execLowZirCodeStep, execLowZirInstrStep, hrf0, Outcome.bind, LowZirSimResult]
      refine ⟨rf.set nextReg v, rfl, RegFile.set_self _ _ _, ?_, ?_⟩
      · intro r hr; exact RegFile.set_ne _ _ _ _ (by omega)
      · intro r hr
        rw [RegFile.set_ne _ _ _ _ (by omega)]
        exact hrel.unusedFresh r (by omega)
  | zUnOp op e ih =>
    have h1 := ih env envRegs rf nextReg hrel
    have hb1 := lowerZirExpr_bounds envRegs nextReg e
    simp only [lowerZirExpr, evalZirExprStep, LowZirSimResult] at h1 ⊢
    rw [execLowZirCodeStep_append]
    cases he : evalZirExprStep callFn2 env e with
    | err k tr =>
      rw [he] at h1; rw [h1]; rfl
    | ok v tr1 =>
      rw [he] at h1
      rcases h1 with ⟨rf1, hrf1, hres1, hpres1, hfresh1⟩
      rw [hrf1]
      simp only [Outcome.bind_ok, execLowZirCodeStep, execLowZirInstrStep, hres1]
      cases hop : evalUnOp op v with
      | err k tr2 => simp [Outcome.bind, Outcome.prependTrace]
      | ok v' tr2 =>
        simp only [Outcome.bind, Outcome.prependTrace, List.append_nil]
        refine ⟨rf1.set (lowerZirExpr envRegs nextReg e).nextReg v', rfl,
                RegFile.set_self _ _ _, ?_, ?_⟩
        · intro r hr
          rw [RegFile.set_ne _ _ _ _ (by omega)]
          exact hpres1 r hr
        · intro r hr
          rw [RegFile.set_ne _ _ _ _ (by omega)]
          exact hfresh1 r (by omega)
  | zBinOp op l r ihl ihr =>
    have hl := ihl env envRegs rf nextReg hrel
    have hbl := lowerZirExpr_bounds envRegs nextReg l
    simp only [lowerZirExpr, evalZirExprStep, LowZirSimResult] at hl ⊢
    rw [execLowZirCodeStep_append, execLowZirCodeStep_append]
    cases hel : evalZirExprStep callFn2 env l with
    | err k tr =>
      rw [hel] at hl; rw [hl]; rfl
    | ok v1 tr1 =>
      rw [hel] at hl
      rcases hl with ⟨rf1, hrf1, hres1, hpres1, hfresh1⟩
      rw [hrf1]
      simp only [Outcome.bind_ok, Outcome.prependTrace_bind]
      have hrel1 : RegEnvRel env envRegs rf1 (lowerZirExpr envRegs nextReg l).nextReg :=
        hrel.advance (by omega) hpres1 hfresh1
      have hr := ihr env envRegs rf1 (lowerZirExpr envRegs nextReg l).nextReg hrel1
      have hbr := lowerZirExpr_bounds envRegs (lowerZirExpr envRegs nextReg l).nextReg r
      simp only [LowZirSimResult] at hr
      cases her : evalZirExprStep callFn2 env r with
      | err k tr2 =>
        rw [her] at hr; rw [hr]
        simp [Outcome.bind, Outcome.prependTrace]
      | ok v2 tr2 =>
        rw [her] at hr
        rcases hr with ⟨rf2, hrf2, hres2, hpres2, hfresh2⟩
        rw [hrf2]
        have hres1' : rf2 (lowerZirExpr envRegs nextReg l).resReg = some v1 := by
          rw [hpres2 _ hbl.2]; exact hres1
        simp only [Outcome.bind_ok, execLowZirCodeStep, execLowZirInstrStep, hres1', hres2]
        cases hop : evalBinOp op v1 v2 with
        | err k tr3 => simp [Outcome.bind, Outcome.prependTrace]
        | ok v' tr3 =>
          simp only [Outcome.bind, Outcome.prependTrace, List.append_nil]
          refine ⟨rf2.set (lowerZirExpr envRegs (lowerZirExpr envRegs nextReg l).nextReg r).nextReg v',
                  rfl, RegFile.set_self _ _ _, ?_, ?_⟩
          · intro reg hreg
            rw [RegFile.set_ne _ _ _ _ (by omega)]
            rw [hpres2 reg (by omega)]
            exact hpres1 reg hreg
          · intro reg hreg
            rw [RegFile.set_ne _ _ _ _ (by omega)]
            exact hfresh2 reg (by omega)
  | zLet rhs body ihr ihb =>
    have hr := ihr env envRegs rf nextReg hrel
    have hbr := lowerZirExpr_bounds envRegs nextReg rhs
    simp only [lowerZirExpr, evalZirExprStep, LowZirSimResult] at hr ⊢
    rw [execLowZirCodeStep_append]
    cases her : evalZirExprStep callFn2 env rhs with
    | err k tr =>
      rw [her] at hr; rw [hr]; rfl
    | ok v tr1 =>
      rw [her] at hr
      rcases hr with ⟨rf1, hrf1, hres1, hpres1, hfresh1⟩
      rw [hrf1]
      simp only [Outcome.bind_ok]
      have hrel1 := hrel.cons hbr.2 (by omega) hpres1 hfresh1 hres1
      have hb := ihb (v :: env) ((lowerZirExpr envRegs nextReg rhs).resReg :: envRegs)
                     rf1 (lowerZirExpr envRegs nextReg rhs).nextReg hrel1
      simp only [LowZirSimResult] at hb
      cases heb : evalZirExprStep callFn2 (v :: env) body with
      | err k tr2 =>
        rw [heb] at hb; rw [hb]; rfl
      | ok res tr2 =>
        rw [heb] at hb
        rcases hb with ⟨rf2, hrf2, hres2, hpres2, hfresh2⟩
        rw [hrf2]
        refine ⟨rf2, rfl, hres2, ?_, hfresh2⟩
        intro reg hreg
        rw [hpres2 reg (by omega)]
        exact hpres1 reg hreg
  | zBranch c t f ihc iht ihf =>
    have hc := ihc env envRegs rf nextReg hrel
    have hbc := lowerZirExpr_bounds envRegs nextReg c
    have hbt := lowerZirExpr_bounds envRegs (lowerZirExpr envRegs nextReg c).nextReg t
    have hbf := lowerZirExpr_bounds envRegs
      (lowerZirExpr envRegs (lowerZirExpr envRegs nextReg c).nextReg t).nextReg f
    simp only [lowerZirExpr, evalZirExprStep, LowZirSimResult] at hc ⊢
    rw [execLowZirCodeStep_append]
    cases hec : evalZirExprStep callFn2 env c with
    | err k tr =>
      rw [hec] at hc; rw [hc]; rfl
    | ok vc tr1 =>
      rw [hec] at hc
      rcases hc with ⟨rf1, hrf1, hres1, hpres1, hfresh1⟩
      rw [hrf1]
      simp only [Outcome.bind_ok, execLowZirCodeStep, execLowZirInstrStep, hres1]
      cases vc with
      | vInt _ => simp [Outcome.bind, Outcome.prependTrace]
      | vBool b =>
        cases b with
        | true =>
          have hrelT : RegEnvRel env envRegs rf1 (lowerZirExpr envRegs nextReg c).nextReg :=
            hrel.advance (by omega) hpres1 hfresh1
          have ht := iht env envRegs rf1 (lowerZirExpr envRegs nextReg c).nextReg hrelT
          simp only [LowZirSimResult] at ht
          cases het : evalZirExprStep callFn2 env t with
          | err k tr2 =>
            rw [het] at ht; rw [ht]
            simp [Outcome.bind, Outcome.prependTrace]
          | ok res tr2 =>
            rw [het] at ht
            rcases ht with ⟨rf2, hrf2, hres2, hpres2, hfresh2⟩
            rw [hrf2]
            simp only [Outcome.bind, Outcome.prependTrace, hres2, List.append_nil]
            refine ⟨rf2.set
              (lowerZirExpr envRegs
                (lowerZirExpr envRegs (lowerZirExpr envRegs nextReg c).nextReg t).nextReg f).nextReg
              res, rfl, RegFile.set_self _ _ _, ?_, ?_⟩
            · intro reg hreg
              rw [RegFile.set_ne _ _ _ _ (by omega)]
              rw [hpres2 reg (by omega)]
              exact hpres1 reg hreg
            · intro reg hreg
              rw [RegFile.set_ne _ _ _ _ (by omega)]
              exact hfresh2 reg (by omega)
        | false =>
          have hrelF : RegEnvRel env envRegs rf1
              (lowerZirExpr envRegs (lowerZirExpr envRegs nextReg c).nextReg t).nextReg :=
            hrel.advance (by omega) hpres1 (fun r hr => hfresh1 r (by omega))
          have hf := ihf env envRegs rf1
            (lowerZirExpr envRegs (lowerZirExpr envRegs nextReg c).nextReg t).nextReg hrelF
          simp only [LowZirSimResult] at hf
          cases hef : evalZirExprStep callFn2 env f with
          | err k tr2 =>
            rw [hef] at hf; rw [hf]
            simp [Outcome.bind, Outcome.prependTrace]
          | ok res tr2 =>
            rw [hef] at hf
            rcases hf with ⟨rf2, hrf2, hres2, hpres2, hfresh2⟩
            rw [hrf2]
            simp only [Outcome.bind, Outcome.prependTrace, hres2, List.append_nil]
            refine ⟨rf2.set
              (lowerZirExpr envRegs
                (lowerZirExpr envRegs (lowerZirExpr envRegs nextReg c).nextReg t).nextReg f).nextReg
              res, rfl, RegFile.set_self _ _ _, ?_, ?_⟩
            · intro reg hreg
              rw [RegFile.set_ne _ _ _ _ (by omega)]
              rw [hpres2 reg (by omega)]
              exact hpres1 reg hreg
            · intro reg hreg
              rw [RegFile.set_ne _ _ _ _ (by omega)]
              exact hfresh2 reg (by omega)
  | zObsBranch taken body ih =>
    have hb := ih env envRegs rf nextReg hrel
    have hbb := lowerZirExpr_bounds envRegs nextReg body
    simp only [lowerZirExpr, evalZirExprStep, execLowZirCodeStep, execLowZirInstrStep,
               LowZirSimResult] at hb ⊢
    cases heb : evalZirExprStep callFn2 env body with
    | err k tr =>
      rw [heb] at hb; rw [hb]
      simp [Outcome.bind, Outcome.prependTrace]
    | ok res tr =>
      rw [heb] at hb
      rcases hb with ⟨rf1, hrf1, hres1, hpres1, hfresh1⟩
      rw [hrf1]
      simp only [Outcome.bind, Outcome.prependTrace, hres1, List.append_nil]
      refine ⟨rf1.set (lowerZirExpr envRegs nextReg body).nextReg res, rfl,
              RegFile.set_self _ _ _, ?_, ?_⟩
      · intro reg hreg
        rw [RegFile.set_ne _ _ _ _ (by omega)]
        exact hpres1 reg hreg
      · intro reg hreg
        rw [RegFile.set_ne _ _ _ _ (by omega)]
        exact hfresh1 reg (by omega)
  | zEmit e ih =>
    have h1 := ih env envRegs rf nextReg hrel
    have hb1 := lowerZirExpr_bounds envRegs nextReg e
    simp only [lowerZirExpr, evalZirExprStep, LowZirSimResult] at h1 ⊢
    rw [execLowZirCodeStep_append]
    cases he : evalZirExprStep callFn2 env e with
    | err k tr =>
      rw [he] at h1; rw [h1]; rfl
    | ok v tr1 =>
      rw [he] at h1
      rcases h1 with ⟨rf1, hrf1, hres1, hpres1, hfresh1⟩
      rw [hrf1]
      simp only [execLowZirCodeStep, execLowZirInstrStep, hres1,
                 Outcome.bind, List.append_nil]
      refine ⟨rf1.set (lowerZirExpr envRegs nextReg e).nextReg v, rfl,
              RegFile.set_self _ _ _, ?_, ?_⟩
      · intro reg hreg
        rw [RegFile.set_ne _ _ _ _ (by omega)]
        exact hpres1 reg hreg
      · intro reg hreg
        rw [RegFile.set_ne _ _ _ _ (by omega)]
        exact hfresh1 reg (by omega)
  | zCall fid arg iha =>
    have h1 := iha env envRegs rf nextReg hrel
    have hb1 := lowerZirExpr_bounds envRegs nextReg arg
    simp only [lowerZirExpr, evalZirExprStep, LowZirSimResult] at h1 ⊢
    rw [execLowZirCodeStep_append]
    cases ha : evalZirExprStep callFn2 env arg with
    | err k tr =>
      rw [ha] at h1; rw [h1]; rfl
    | ok vArg tr1 =>
      rw [ha] at h1
      rcases h1 with ⟨rf1, hrf1, hres1, hpres1, hfresh1⟩
      rw [hrf1]
      simp only [Outcome.bind_ok, execLowZirCodeStep, execLowZirInstrStep, hres1, hcall]
      cases hcf : callFn2 fid vArg with
      | err k tr2 => simp [Outcome.bind, Outcome.prependTrace]
      | ok vRet tr2 =>
        simp only [Outcome.bind, Outcome.prependTrace, List.append_nil]
        refine ⟨rf1.set (lowerZirExpr envRegs nextReg arg).nextReg vRet, rfl,
                RegFile.set_self _ _ _, ?_, ?_⟩
        · intro reg hreg
          rw [RegFile.set_ne _ _ _ _ (by omega)]
          exact hpres1 reg hreg
        · intro reg hreg
          rw [RegFile.set_ne _ _ _ _ (by omega)]
          exact hfresh1 reg (by omega)

/-- Initial register-environment relation for a fresh function call with
argument `arg` in register `0` and watermark `1`. -/
theorem regEnvRel_init (arg : Val) :
    RegEnvRel [arg] [0] (RegFile.empty.set 0 arg) 1 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro r hr; simp at hr; omega
  · intro r hr; rw [RegFile.set_ne _ _ _ _ (by omega)]; rfl
  · intro idx v r hv hr
    cases idx with
    | zero =>
      simp [getElemOpt] at hv hr; subst hv; subst hr
      exact RegFile.set_self _ _ _
    | succ k => simp [getElemOpt] at hv

/-- Full fuel-indexed simulation theorem for `lowerZirExpr`. -/
theorem lowerZirExpr_correct (zm : ZirMod) (fuel : Nat) :
    ∀ (env : List Val) (envRegs : List Nat) (rf : RegFile) (nextReg : Nat) (e : ZirExpr),
      RegEnvRel env envRegs rf nextReg →
      LowZirSimResult (lowerZirExpr envRegs nextReg e) nextReg rf
        (execLowZirCode (lowerZirMod zm) fuel rf (lowerZirExpr envRegs nextReg e).instrs)
        (evalZirExpr zm fuel env e) := by
  induction fuel with
  | zero =>
    intro env envRegs rf nextReg e hrel
    exact lowerZirExpr_step_correct _ _ (fun _ _ => rfl) env envRegs rf nextReg e hrel
  | succ fuel' ihFuel =>
    intro env envRegs rf nextReg e hrel
    apply lowerZirExpr_step_correct _ _ _ env envRegs rf nextReg e hrel
    intro fid vArg
    simp only [lowerZirMod, getElemOpt_map]
    cases getElemOpt zm.funcs fid with
    | none => rfl
    | some fn =>
      simp only [Option.map_some, lowerZirFunc]
      have h := ihFuel [vArg] [0] (RegFile.empty.set 0 vArg) 1 fn.body (regEnvRel_init vArg)
      simp only [LowZirSimResult, lowerZirMod] at h
      cases he : evalZirExpr zm fuel' [vArg] fn.body with
      | err k tr => rw [he] at h; rw [h]; rfl
      | ok vRet tr =>
        rw [he] at h
        rcases h with ⟨rfC, hrfC, hresC, _, _⟩
        rw [hrfC]
        simp [Outcome.bind, hresC]

/-- `verified_zir_to_lowzir` lowering is observationally bisimilar to `ZIR`
semantics on every module, fuel budget, and argument. -/
theorem lowzir_bisim_zir (zm : ZirMod) (fuel : Nat) (arg : Val) :
    OutcomeBisim (execLowZirMod (lowerZirMod zm) fuel arg) (evalZirMod zm fuel arg) := by
  unfold OutcomeBisim execLowZirMod evalZirMod lowerZirMod
  simp only [getElemOpt_map]
  cases getElemOpt zm.funcs zm.entry with
  | none => rfl
  | some fn =>
    simp only [Option.map_some, lowerZirFunc]
    have h := lowerZirExpr_correct zm fuel [arg] [0] (RegFile.empty.set 0 arg) 1 fn.body (regEnvRel_init arg)
    simp only [LowZirSimResult, lowerZirMod] at h
    cases he : evalZirExpr zm fuel [arg] fn.body with
    | err k tr =>
      rw [he] at h; rw [h]; rfl
    | ok v tr =>
      rw [he] at h
      rcases h with ⟨rf', hrf', hres', _, _⟩
      rw [hrf']
      simp [Outcome.bind, hres']

/-! ## Part 6: Master Verified-Pipeline Cutover Bisimulation Theorem -/

/-- Any module accepted by `typeCheckMod` compiles cleanly through the entire
verified pipeline (`elabMod` -> `optZirMod` -> `verifyZirMod` -> `lowerZirMod`
-> `irValidateMod`) without failing closed. -/
theorem compileVerifiedPipeline_ok_of_typeCheck (m : Mod) (htc : typeCheckMod m = true) :
    compileVerifiedPipeline m = .ok (lowerZirMod (optZirMod (elabMod m))) := by
  have hwt : WellTypedMod m := typeCheckMod_sound m htc
  have hv : verifyZirMod (optZirMod (elabMod m)) = true := verifyZirMod_of_wellTyped m hwt
  have hir : irValidateMod (lowerZirMod (optZirMod (elabMod m))) = true :=
    irValidateMod_of_verifyZirMod _ hv
  unfold compileVerifiedPipeline
  simp [htc, hv, hir]

/-- **Main Bisimulation Soundness Theorem for Verified-Pipeline Cutover**:
For every accepted well-typed module `m` (`typeCheckMod m = true`), every fuel
budget `fuel : Nat`, and every runtime entry argument `arg : Val`, the verified
pipeline (`runVerifiedPipeline m fuel arg`) is observationally bisimilar to
`stage1_driver` (`runStage1Driver m fuel arg`) — producing the exact same return
value and observable event trace on termination, and the exact same `ErrKind`
and prefix trace on any runtime trap. -/
theorem verified_pipeline_stage1_bisimulation_sound
    (m : Mod) (htc : typeCheckMod m = true) (fuel : Nat) (arg : Val) :
    OutcomeBisim (runVerifiedPipeline m fuel arg) (runStage1Driver m fuel arg) := by
  have hcomp := compileVerifiedPipeline_ok_of_typeCheck m htc
  have hRun : runVerifiedPipeline m fuel arg =
      execLowZirMod (lowerZirMod (optZirMod (elabMod m))) fuel arg := by
    unfold runVerifiedPipeline
    rw [hcomp]
  have h1 : OutcomeBisim (runVerifiedPipeline m fuel arg)
      (evalZirMod (optZirMod (elabMod m)) fuel arg) := by
    rw [OutcomeBisim, hRun]
    exact lowzir_bisim_zir (optZirMod (elabMod m)) fuel arg
  have h2 : OutcomeBisim (evalZirMod (optZirMod (elabMod m)) fuel arg)
      (evalZirMod (elabMod m) fuel arg) :=
    zir_opt_bisim (elabMod m) fuel arg
  have h3 : OutcomeBisim (evalZirMod (elabMod m) fuel arg) (evalMod m fuel arg) :=
    zir_elab_bisim_source m fuel arg
  have h4 : OutcomeBisim (evalMod m fuel arg) (runStage1Driver m fuel arg) :=
    (stage1_driver_bisim_source m fuel arg).symm
  exact h1.trans (h2.trans (h3.trans h4))

/-! ## Part 7: Cutover Dispatch Guard & Target Normalization Soundness -/

/-- Target triples modeled after `zed/selfhost/zedc_full/verified_dispatch_guard.zed`. -/
inductive FullTarget where
  | x64LinuxElf
  | arm64LinuxElf
  | riscv64LinuxElf
  | wasm32Wasi
  | wasm32Standalone
  deriving DecidableEq, Repr

/-- Raw CLI target alias tokens. -/
inductive TargetAlias where
  | implicitDefault
  | explicitX86_64Linux
  | explicitX64
  | explicitCpu
  | explicitX86_64UnknownLinuxGnu
  | explicitArm64Linux
  | explicitRiscv64Linux
  | explicitWasm32Wasi
  | explicitWasm32Standalone
  deriving DecidableEq, Repr

/-- Single-pass target alias normalization. -/
def normalizeTargetAlias : TargetAlias → FullTarget
  | .implicitDefault => .x64LinuxElf
  | .explicitX86_64Linux => .x64LinuxElf
  | .explicitX64 => .x64LinuxElf
  | .explicitCpu => .x64LinuxElf
  | .explicitX86_64UnknownLinuxGnu => .x64LinuxElf
  | .explicitArm64Linux => .arm64LinuxElf
  | .explicitRiscv64Linux => .riscv64LinuxElf
  | .explicitWasm32Wasi => .wasm32Wasi
  | .explicitWasm32Standalone => .wasm32Standalone

/-- Target verification capability table (mirrors `target_verification_capability`). -/
def hasVerifiedPipeline : FullTarget → Bool
  | .x64LinuxElf => true
  | _ => false

/-- Selected compiler route after dispatch gating. -/
inductive CutoverRoute where
  | routeVerifiedPipeline
  | routeStage1Driver
  deriving DecidableEq, Repr

/-- Fail-closed dispatch guard deciding the compiler route before any
compilation occurs. -/
def resolveCutoverRoute (alias : TargetAlias) (verifiedOnly : Bool) :
    Except ErrKind CutoverRoute :=
  let tgt := normalizeTargetAlias alias
  if verifiedOnly then
    if hasVerifiedPipeline tgt then .ok .routeVerifiedPipeline
    else .error .unsupportedTarget
  else
    .ok .routeStage1Driver

/-- Executes a module according to the resolved cutover dispatch route. -/
def runDispatched (alias : TargetAlias) (verifiedOnly : Bool)
    (m : Mod) (fuel : Nat) (arg : Val) : Outcome Val :=
  match resolveCutoverRoute alias verifiedOnly with
  | .error k => .err k []
  | .ok .routeVerifiedPipeline => runVerifiedPipeline m fuel arg
  | .ok .routeStage1Driver => runStage1Driver m fuel arg

/-- All x64 target aliases normalize identically and select the verified pipeline
under `--verified-only`, yielding identical observable outcomes to
`stage1_driver` on every accepted well-typed module. -/
theorem cutover_x64_alias_bisim (alias : TargetAlias)
    (hx64 : normalizeTargetAlias alias = .x64LinuxElf)
    (m : Mod) (htc : typeCheckMod m = true) (fuel : Nat) (arg : Val) :
    OutcomeBisim
      (runDispatched alias true m fuel arg)
      (runDispatched alias false m fuel arg) := by
  unfold runDispatched resolveCutoverRoute
  simp only [hx64, hasVerifiedPipeline, ↓reduceIte]
  exact verified_pipeline_stage1_bisimulation_sound m htc fuel arg

/-- Non-x64 targets fail closed with `ErrKind.unsupportedTarget` under
`--verified-only` BEFORE any compilation or execution occurs. -/
theorem cutover_non_x64_fails_closed (alias : TargetAlias)
    (hnon : normalizeTargetAlias alias ≠ .x64LinuxElf)
    (m : Mod) (fuel : Nat) (arg : Val) :
    runDispatched alias true m fuel arg = .err .unsupportedTarget [] := by
  unfold runDispatched resolveCutoverRoute
  cases h : normalizeTargetAlias alias with
  | x64LinuxElf => exact absurd h hnon
  | arm64LinuxElf => rfl
  | riscv64LinuxElf => rfl
  | wasm32Wasi => rfl
  | wasm32Standalone => rfl

/-! ## Part 8: Concrete Executable Witnesses (`rfl` / `decide`) -/

/-- Witness 1: Arithmetic, `letIn`, `ifThenElse`, constant folding, and
observable `emit` trace parity between `stage1_driver` and verified pipeline. -/
def witnessModArithBranch : Mod :=
  { funcs := [
      { paramTy := .int, retTy := .int,
        body := .letIn (.binOp .add (.var 0) (.binOp .mul (.litInt 3) (.litInt 4)))
                  (.ifThenElse (.binOp .lt (.litInt 10) (.var 0))
                    (.emit (.binOp .sub (.var 0) (.litInt 2)))
                    (.emit (.binOp .add (.var 0) (.litInt 100)))) }
    ],
    entry := 0 }

theorem witness1_wellTyped : typeCheckMod witnessModArithBranch = true := by decide

theorem witness1_parity_true_branch :
    runVerifiedPipeline witnessModArithBranch 10 (.vInt 5) =
      .ok (.vInt 15) [.branchTaken true, .emitInt 15] ∧
    runStage1Driver witnessModArithBranch 10 (.vInt 5) =
      .ok (.vInt 15) [.branchTaken true, .emitInt 15] := by
  constructor <;> rfl

theorem witness1_parity_false_branch :
    runVerifiedPipeline witnessModArithBranch 10 (.vInt (-5)) =
      .ok (.vInt 107) [.branchTaken false, .emitInt 107] ∧
    runStage1Driver witnessModArithBranch 10 (.vInt (-5)) =
      .ok (.vInt 107) [.branchTaken false, .emitInt 107] := by
  constructor <;> rfl

/-- Witness 2: Interprocedural recursive triangle-sum `sumTo(n) = n + sumTo(n - 1)`
with observable `emit` at each call frame. -/
def witnessModRecursiveSum : Mod :=
  { funcs := [
      { paramTy := .int, retTy := .int,
        body := .ifThenElse (.binOp .lt (.var 0) (.litInt 1))
                  (.litInt 0)
                  (.binOp .add (.emit (.var 0))
                    (.call 0 (.binOp .sub (.var 0) (.litInt 1)))) }
    ],
    entry := 0 }

theorem witness2_wellTyped : typeCheckMod witnessModRecursiveSum = true := by decide

theorem witness2_recursive_parity :
    runVerifiedPipeline witnessModRecursiveSum 10 (.vInt 4) =
      .ok (.vInt 10)
        [.branchTaken false, .emitInt 4,
         .branchTaken false, .emitInt 3,
         .branchTaken false, .emitInt 2,
         .branchTaken false, .emitInt 1,
         .branchTaken true] ∧
    runStage1Driver witnessModRecursiveSum 10 (.vInt 4) =
      .ok (.vInt 10)
        [.branchTaken false, .emitInt 4,
         .branchTaken false, .emitInt 3,
         .branchTaken false, .emitInt 2,
         .branchTaken false, .emitInt 1,
         .branchTaken true] := by
  constructor <;> rfl

/-- Witness 3: Dead-branch elimination + constant folding actually simplifies
`ZIR` while preserving exact `branchTaken` and return value. -/
def witnessModConstBranch : Mod :=
  { funcs := [
      { paramTy := .int, retTy := .int,
        body := .ifThenElse (.binOp .eq (.binOp .add (.litInt 2) (.litInt 2)) (.litInt 4))
                  (.binOp .sdiv (.litInt 42) (.litInt 6))
                  (.binOp .sdiv (.litInt 1) (.litInt 0)) }
    ],
    entry := 0 }

theorem witness3_wellTyped : typeCheckMod witnessModConstBranch = true := by decide

theorem witness3_opt_folds_dead_branch :
    (optZirMod (elabMod witnessModConstBranch)).funcs =
      [{ paramTy := .int, retTy := .int,
         body := .zObsBranch true (.zConstInt 7) }] := rfl

theorem witness3_parity :
    runVerifiedPipeline witnessModConstBranch 5 (.vInt 0) =
      .ok (.vInt 7) [.branchTaken true] ∧
    runStage1Driver witnessModConstBranch 5 (.vInt 0) =
      .ok (.vInt 7) [.branchTaken true] := by
  constructor <;> rfl

/-- Witness 4: Fail-closed `divByZero` trap preserves exact prefix `emit` trace
in both `stage1_driver` and the verified pipeline. -/
def witnessModDivByZeroTrap : Mod :=
  { funcs := [
      { paramTy := .int, retTy := .int,
        body := .letIn (.emit (.var 0))
                  (.binOp .sdiv (.var 0) (.litInt 0)) }
    ],
    entry := 0 }

theorem witness4_wellTyped : typeCheckMod witnessModDivByZeroTrap = true := by decide

theorem witness4_trap_prefix_parity :
    runVerifiedPipeline witnessModDivByZeroTrap 5 (.vInt 99) =
      .err .divByZero [.emitInt 99] ∧
    runStage1Driver witnessModDivByZeroTrap 5 (.vInt 99) =
      .err .divByZero [.emitInt 99] := by
  constructor <;> rfl

/-! ## Part 9: Negative Counterexample Theorems -/

/-- Buggy optimizer 1: unsafely swallows constant `sdiv _ 0` into `0`. -/
def buggyOptSwallowDivZero : ZirExpr → ZirExpr
  | .zBinOp .sdiv (.zConstInt _) (.zConstInt 0) => .zConstInt 0
  | e => e

/-- Negative Counterexample 1: Swallowing `divByZero` breaks bisimulation with
`stage1_driver`. -/
theorem neg1_swallow_divzero_breaks_bisim :
    ∃ (m : Mod) (arg : Val),
      typeCheckMod m = true ∧
      ¬ OutcomeBisim
          (evalZirMod
            { funcs := (elabMod m).funcs.map (fun fn => { fn with body := buggyOptSwallowDivZero fn.body }),
              entry := m.entry } 5 arg)
          (runStage1Driver m 5 arg) := by
  refine ⟨{ funcs := [{ paramTy := .int, retTy := .int,
                        body := .binOp .sdiv (.litInt 7) (.litInt 0) }],
            entry := 0 }, .vInt 0, by decide, ?_⟩
  intro h
  cases h

/-- Buggy optimizer 2: unsafely drops an unused `zLet (zEmit _) body` during DCE. -/
def buggyOptDropEmitLet : ZirExpr → ZirExpr
  | .zLet (.zEmit _) body => body
  | e => e

/-- Negative Counterexample 2: Dropping an observable `emit` breaks trace
bisimulation with `stage1_driver`. -/
theorem neg2_drop_emit_breaks_trace_bisim :
    ∃ (m : Mod) (arg : Val),
      typeCheckMod m = true ∧
      ¬ OutcomeBisim
          (evalZirMod
            { funcs := (elabMod m).funcs.map (fun fn => { fn with body := buggyOptDropEmitLet fn.body }),
              entry := m.entry } 5 arg)
          (runStage1Driver m 5 arg) := by
  refine ⟨{ funcs := [{ paramTy := .int, retTy := .int,
                        body := .letIn (.emit (.litInt 42)) (.litInt 1) }],
            entry := 0 }, .vInt 0, by decide, ?_⟩
  intro h
  cases h

/-- Negative Counterexample 3: Ill-typed module (`1 + true`) is rejected fail-closed
by `typeCheckMod` and `compileVerifiedPipeline`. -/
def badIllTypedMod : Mod :=
  { funcs := [{ paramTy := .int, retTy := .int,
                body := .binOp .add (.litInt 1) (.litBool true) }],
    entry := 0 }

theorem neg3_ill_typed_module_fails_closed :
    typeCheckMod badIllTypedMod = false ∧
    (match compileVerifiedPipeline badIllTypedMod with
     | .error .typeError => true
     | _ => false) = true := by
  constructor <;> decide

/-- Negative Counterexample 4: Out-of-bounds entry `FuncId` fails closed at
`verifyZirMod` and `compileVerifiedPipeline`. -/
def badOutOfBoundsEntryMod : Mod :=
  { funcs := [{ paramTy := .int, retTy := .int, body := .litInt 0 }],
    entry := 3 }

theorem neg4_oob_entry_fails_closed :
    verifyZirMod (elabMod badOutOfBoundsEntryMod) = false ∧
    (match compileVerifiedPipeline badOutOfBoundsEntryMod with
     | .error .typeError => true
     | _ => false) = true := by
  constructor <;> decide

/-- Negative Counterexample 5: Requesting `--verified-only` on `arm64-linux`,
`riscv64-linux`, or `wasm32-wasi` fails closed with `ErrKind.unsupportedTarget`
instead of silently falling back to `stage1_driver`. -/
theorem neg5_non_x64_verified_only_rejects_before_compile :
    resolveCutoverRoute .explicitArm64Linux true = .error .unsupportedTarget ∧
    resolveCutoverRoute .explicitRiscv64Linux true = .error .unsupportedTarget ∧
    resolveCutoverRoute .explicitWasm32Wasi true = .error .unsupportedTarget ∧
    runDispatched .explicitArm64Linux true witnessModArithBranch 10 (.vInt 5) ≠
      runStage1Driver witnessModArithBranch 10 (.vInt 5) := by
  refine ⟨rfl, rfl, rfl, by decide⟩

/-! ## Part 10: Master Theorem Packaging All Cutover Guarantees -/

/-- Master theorem packaging all verified-pipeline cutover bisimulation,
fail-closed gating, and target-normalization guarantees. -/
theorem master_verified_pipeline_stage1_cutover_sound :
    -- (1) Executable typechecker soundness
    (∀ m, typeCheckMod m = true → WellTypedMod m) ∧
    -- (2) End-to-end bisimulation between verified pipeline and stage1_driver
    (∀ m, typeCheckMod m = true → ∀ fuel arg,
      OutcomeBisim (runVerifiedPipeline m fuel arg) (runStage1Driver m fuel arg)) ∧
    -- (3) x64 target-alias cutover equivalence
    (∀ alias, normalizeTargetAlias alias = .x64LinuxElf →
      ∀ m, typeCheckMod m = true → ∀ fuel arg,
        OutcomeBisim (runDispatched alias true m fuel arg)
                     (runDispatched alias false m fuel arg)) ∧
    -- (4) Non-x64 targets fail closed under --verified-only
    (∀ alias, normalizeTargetAlias alias ≠ .x64LinuxElf →
      ∀ m fuel arg, runDispatched alias true m fuel arg = .err .unsupportedTarget []) ∧
    -- (5) Negative controls: unsound opt & error swallowing break bisimulation
    (∃ m arg, typeCheckMod m = true ∧
      ¬ OutcomeBisim
          (evalZirMod
            { funcs := (elabMod m).funcs.map (fun fn => { fn with body := buggyOptSwallowDivZero fn.body }),
              entry := m.entry } 5 arg)
          (runStage1Driver m 5 arg)) :=
  ⟨typeCheckMod_sound,
   verified_pipeline_stage1_bisimulation_sound,
   cutover_x64_alias_bisim,
   cutover_non_x64_fails_closed,
   neg1_swallow_divzero_breaks_bisim⟩

end ZedVerify.W92.VerifiedPipelineStage1BisimulationSound

/-! ## Part 11: Kernel Axiom Audit (`#guard_msgs`) -/

/-- info: 'ZedVerify.W92.VerifiedPipelineStage1BisimulationSound.typeCheckMod_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.W92.VerifiedPipelineStage1BisimulationSound.typeCheckMod_sound

/--
info: 'ZedVerify.W92.VerifiedPipelineStage1BisimulationSound.verified_pipeline_stage1_bisimulation_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W92.VerifiedPipelineStage1BisimulationSound.verified_pipeline_stage1_bisimulation_sound

/--
info: 'ZedVerify.W92.VerifiedPipelineStage1BisimulationSound.cutover_x64_alias_bisim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W92.VerifiedPipelineStage1BisimulationSound.cutover_x64_alias_bisim

/--
info: 'ZedVerify.W92.VerifiedPipelineStage1BisimulationSound.cutover_non_x64_fails_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W92.VerifiedPipelineStage1BisimulationSound.cutover_non_x64_fails_closed

/--
info: 'ZedVerify.W92.VerifiedPipelineStage1BisimulationSound.neg1_swallow_divzero_breaks_bisim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W92.VerifiedPipelineStage1BisimulationSound.neg1_swallow_divzero_breaks_bisim

/--
info: 'ZedVerify.W92.VerifiedPipelineStage1BisimulationSound.master_verified_pipeline_stage1_cutover_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W92.VerifiedPipelineStage1BisimulationSound.master_verified_pipeline_stage1_cutover_sound
