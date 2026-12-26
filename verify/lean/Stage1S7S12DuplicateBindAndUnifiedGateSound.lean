/-
  Wave 64 — Stage 1 CLAUDE_AUDIT S7 & S12:
  Duplicate Same-Scope Binding Rejection (`m`/`m`, `m`/`.m`, `.m`/`m`, `.k`/`.k`
  -> `E_RES_DUPLICATE`, S7) and Unified Fail-Closed Static-Gate Completeness
  Across All Codegen Entrypoints (S12)
  (`verify/lean/Stage1S7S12DuplicateBindAndUnifiedGateSound.lean`).

  NOTE ON SCOPE (per `CLAUDE_AUDIT L1`):
  This file is a standalone, zero-trust Lean 4.36.0 formal soundness and
  completeness proof modeling the Zed Stage 1 compiler passes and invariants:

    1. S7 Duplicate Same-Scope Binding Rejection (`E_RES_DUPLICATE`):
       - Surface binding forms (`m = e`, `.m = e`, destructured `(a, b) = e`,
         record destructuring `{ x, y: x } = r`, unkeyed `initial .x = e` /
         `initial (a, b) = e`, `indexedDef`, ack-push target, loop step-var
         seed, `for` comprehension generators, function/method/lambda
         parameters, match/else pattern binders, and local nested functions).
       - Wildcard (`""`, `_`, `_name`) and loop-scoped primed next-state (`x'`)
         exemption rules, including proof that primed updates are exempted ONLY
         when `inLoop = true` and plain/dot-exposed bindings are NEVER exempted.
       - Dual-set block accumulator (`BlkEnv { vs, fs }`) capturing the exact
         asymmetry of `static_dup_bind.zed`: variable bindings collide with both
         `vs` and `fs`; local nested functions collide with `vs` but permit
         overloading within `fs`.
       - Recursive pattern checker (`checkPat`) including `orPat` alternative
         isolation (accepting `(#a(x) | #b(x))` while rejecting `((x, x) | #b(y))`
         and `((#a(x) | #b(x)), x)`).
       - Biconditional soundness and completeness (`checkExpr_ok_iff_dupFree`,
         `checkBlock_ok_iff_dupFree`) against the declarative specification
         `ExprDupFree` / `BlockDupFree`, covering dead branches, inner-block
         shadowing, sibling dot-exposed blocks, keyed `initial` boundaries, and
         arbitrary AST nesting.
       - Explicit stack worklist machine (`DupWork`, `runWorklist`) with a
         well-founded size measure (`workSize`) and exact bisimulation with the
         recursive checker, proving termination and zero dropped subexpressions.
       - Unit-level (`unwrapDecl`, `checkUnitDupBindings`) and multi-module
         workspace-level (`checkWorkspaceDupBindings`) lifting with dependency
         fault non-masking.

    2. S12 Unified Fail-Closed Static-Gate Completeness Across All Codegen
       Entrypoints:
       - Faithful 4-stage unified gate `runWorkspaceStaticChecks` modeling
         `compiler_static_gate.zed`:
           (Stage 1) `check_workspace_dup_bindings` (S7 -> `E_RES_DUPLICATE`),
           (Stage 2) `run_workspace_static_checks_ws` (topological cross-module
                     core/taint/pure/cryptosafe/shape/unit/cap checks),
           (Stage 3) `check_workspace_unhandled_div_mod` (S5),
           (Stage 4) `run_workspace_imported_range_checks` (S61).
       - Complete entrypoint matrix covering all 4 backend targets (`x64Elf64`,
         `arm64Elf64`, `wasm32Wasi`, `riscv64Elf64`), workspace and
         single-source wrappers (`compile_workspace_to_*`,
         `compile_source_to_*`), check entrypoints (`check_workspace`,
         `check_workspace_with_warnings`, `check_source`,
         `check_source_with_warnings`), benchmark wrappers, and CLI dispatch
         (`check`, `emit`, `build`, `run`).
       - Explicit pipeline execution trace (`PipelineTrace`) proving that on
         ANY static-gate failure, EVERY codegen entrypoint returns the exact
         gate error with `loweringRan = false`, `optRan = false`, and
         `backendEmitRan = false`.
       - Cross-target rejection parity, `check`-vs-codegen gate equivalence,
         multi-module imported-dependency rejection, end-to-end S7 + S12
         composition, and formal refutation of the pre-S12 legacy bypass.

    3. Executable Kernel-Verified Witnesses & Counterexamples (W1-W14):
       - All core S7 forms (`m`/`m`, `m`/`.m`, `.m`/`m`, `.k`/`.k`, dead branch),
         extended S7 forms (tuple/record destructure, `initial`, step-var, `for`,
         lambda, match pattern, fn/var & var/fn), positive controls (shadowing,
         wildcards, primed loop updates, sibling dot-blocks, or-patterns,
         overloaded local fns), S12 all-target and multi-module rejections, and
         the pre-S12 bypass witness verified directly in the Lean 4 kernel.

  Aligned with:
    - `zed/selfhost/stage1_driver/static_dup_bind.zed`
    - `zed/selfhost/stage1_driver/static_dup_bind_ext.zed`
    - `zed/selfhost/stage1_driver/compiler_static_gate.zed`
    - `zed/selfhost/stage1_driver/static_taint_pure_ws.zed`
    - `zed/selfhost/stage1_driver/compiler.zed`
    - `zed/selfhost/stage1_driver/main.zed`
    - `zed/selfhost/stage1_driver/tests/audit_claude_s7_s12_dup_bind_static_gate_rtg_tests.zed`

  Zero external dependencies (pure Lean 4.36 `Init` only; zero Mathlib).
  Zero trust assumptions: zero `sorry`, zero `admit`, zero `axiom`, zero
  `unsafe`, zero `partial`, zero `native_decide`. Verified under
  `lean --trust=0 -DwarningAsError=true` and `leanchecker`.
-/

namespace ZedVerify.Stage1S7S12DuplicateBindAndUnifiedGateSound

/-! ============================================================================
    SECTION 1: IDENTIFIERS, BINDING FORMS, EXEMPTIONS & DIAGNOSTICS
    ============================================================================ -/

/-- Interned symbol identifier (mirrors `SymId.raw`). -/
abbrev SymId := Nat

/-- Unit index in a topologically ordered `WorkspaceEnv.units` array. -/
abbrev UnitId := Nat

/-- Structured identifier descriptor mirroring the predicates in
    `stage1_driver.static_dup_bind_ext`:
    - `sym`: canonical interned symbol ID (identical for `m` and `.m` because
      dot exposure is tracked outside the symbol name in `DotBindMeta`).
    - `isWild`: `true` iff `dup_is_wild(nm)` (`nm == ""` or starts with `_`).
    - `isPrimed`: `true` iff `is_primed(nm)` (`nm.byte_len > 1` and ends with `'`). -/
structure IdentSpec where
  sym      : SymId
  isWild   : Bool
  isPrimed : Bool
  deriving DecidableEq, Repr

namespace IdentSpec

/-- Plain non-wildcard, non-primed identifier `m`. -/
def plain (s : SymId) : IdentSpec :=
  { sym := s, isWild := false, isPrimed := false }

/-- Wildcard identifier `_` or `_name` (exempt in every scope). -/
def wild (s : SymId) : IdentSpec :=
  { sym := s, isWild := true, isPrimed := false }

/-- Primed loop next-state identifier `x'` (exempt only when `inLoop = true`). -/
def primed (s : SymId) : IdentSpec :=
  { sym := s, isWild := false, isPrimed := true }

/-- Exemption predicate mirroring `dup_is_wild(nm) || lp && is_primed(nm)`
    in `static_dup_bind_ext.add_var`. -/
def isExempt (id : IdentSpec) (inLoop : Bool) : Bool :=
  id.isWild || (inLoop && id.isPrimed)

theorem isExempt_wild (s : SymId) (lp : Bool) :
    (IdentSpec.wild s).isExempt lp = true := rfl

theorem isExempt_plain (s : SymId) (lp : Bool) :
    (IdentSpec.plain s).isExempt lp = false := by
  cases lp <;> rfl

theorem isExempt_primed_inLoop (s : SymId) :
    (IdentSpec.primed s).isExempt true = true := rfl

theorem isExempt_primed_outsideLoop (s : SymId) :
    (IdentSpec.primed s).isExempt false = false := rfl

theorem isExempt_eq_false_iff (id : IdentSpec) (lp : Bool) :
    id.isExempt lp = false ↔ id.isWild = false ∧ (lp = false ∨ id.isPrimed = false) := by
  cases id with
  | mk s w p =>
    cases w <;> cases lp <;> cases p <;> simp [isExempt]

theorem isExempt_eq_true_iff (id : IdentSpec) (lp : Bool) :
    id.isExempt lp = true ↔ id.isWild = true ∨ (lp = true ∧ id.isPrimed = true) := by
  cases id with
  | mk s w p =>
    cases w <;> cases lp <;> cases p <;> simp [isExempt]

theorem isExempt_false_of_plain_nonWild (id : IdentSpec) (lp : Bool)
    (hw : id.isWild = false) (hp : id.isPrimed = false) :
    id.isExempt lp = false := by
  simp [isExempt, hw, hp]

theorem isExempt_outsideLoop_iff_wild (id : IdentSpec) :
    id.isExempt false = id.isWild := by
  cases id with
  | mk s w p => cases w <;> simp [isExempt]

end IdentSpec

/-- Surface syntactic form of a binding target in Zed.
    Crucially, `plainBind` (`m = e`) and `dotExposed` (`.m = e`) are distinct
    surface forms that both map into the SAME lexical block binding namespace
    `vs`, so `m`/`m`, `m`/`.m`, `.m`/`m`, and `.k`/`.k` all collide. -/
inductive SurfaceBindKind where
  | plainBind
  | dotExposed
  | destructured
  | initialBind
  | indexedBind
  | ackPushBind
  | loopStepBind
  | forGenBind
  | paramBind
  | patBind
  deriving DecidableEq, Repr

/-- Binding target in a `bind` statement or `for` generator, carrying its
    `SurfaceBindKind` metadata alongside `BindTarget` (`#wild` | `#name`). -/
inductive BindTarget where
  | wild
  | name (id : IdentSpec) (kind : SurfaceBindKind)
  deriving DecidableEq, Repr

namespace BindTarget

/-- Convenience constructor for plain `m = ...`. -/
def plain (s : SymId) : BindTarget :=
  .name (IdentSpec.plain s) .plainBind

/-- Convenience constructor for dot-exposed `.m = ...`. -/
def dot (s : SymId) : BindTarget :=
  .name (IdentSpec.plain s) .dotExposed

/-- Convenience constructor for primed loop update `x' = ...`. -/
def primed (s : SymId) : BindTarget :=
  .name (IdentSpec.primed s) .plainBind

/-- Convenience constructor for named wildcard `_unused = ...`. -/
def wildNamed (s : SymId) : BindTarget :=
  .name (IdentSpec.wild s) .plainBind

/-- Convenience constructor for destructured binding `(a, b) = ...`. -/
def destr (s : SymId) : BindTarget :=
  .name (IdentSpec.plain s) .destructured

/-- Extracts the non-exempt symbol recorded by a `BindTarget`, if any.
    Notice that `kind` (`plainBind` vs `dotExposed` vs `destructured`) is
    completely erased: `.m` and `m` yield the exact same `some m`. -/
def activeSym (t : BindTarget) (lp : Bool) : Option SymId :=
  match t with
  | .wild => none
  | .name id _ => if id.isExempt lp then none else some id.sym

theorem activeSym_plain (s : SymId) (lp : Bool) :
    (BindTarget.plain s).activeSym lp = some s := by
  simp [BindTarget.plain, IdentSpec.plain, activeSym, IdentSpec.isExempt]

theorem activeSym_dot (s : SymId) (lp : Bool) :
    (BindTarget.dot s).activeSym lp = some s := by
  simp [BindTarget.dot, IdentSpec.plain, activeSym, IdentSpec.isExempt]

theorem activeSym_plain_eq_dot (s : SymId) (lp : Bool) :
    (BindTarget.plain s).activeSym lp = (BindTarget.dot s).activeSym lp := by
  rw [activeSym_plain, activeSym_dot]

theorem activeSym_wild (lp : Bool) :
    BindTarget.wild.activeSym lp = none := rfl

theorem activeSym_wildNamed (s : SymId) (lp : Bool) :
    (BindTarget.wildNamed s).activeSym lp = none := rfl

theorem activeSym_primed_true (s : SymId) :
    (BindTarget.primed s).activeSym true = none := rfl

theorem activeSym_primed_false (s : SymId) :
    (BindTarget.primed s).activeSym false = some s := rfl

theorem activeSym_kind_irrel (id : IdentSpec) (k1 k2 : SurfaceBindKind) (lp : Bool) :
    (BindTarget.name id k1).activeSym lp = (BindTarget.name id k2).activeSym lp := rfl

/-- Collects all non-exempt symbols bound by a list of targets in order. -/
def collectActiveSyms (ts : List BindTarget) (lp : Bool) : List SymId :=
  ts.filterMap (fun t => t.activeSym lp)

theorem collectActiveSyms_nil (lp : Bool) :
    collectActiveSyms [] lp = [] := rfl

theorem collectActiveSyms_cons_none {t : BindTarget} {ts : List BindTarget} {lp : Bool}
    (h : t.activeSym lp = none) :
    collectActiveSyms (t :: ts) lp = collectActiveSyms ts lp := by
  simp [collectActiveSyms, h]

theorem collectActiveSyms_cons_some {t : BindTarget} {ts : List BindTarget} {lp : Bool}
    {s : SymId} (h : t.activeSym lp = some s) :
    collectActiveSyms (t :: ts) lp = s :: collectActiveSyms ts lp := by
  simp [collectActiveSyms, h]

theorem collectActiveSyms_append (ts1 ts2 : List BindTarget) (lp : Bool) :
    collectActiveSyms (ts1 ++ ts2) lp =
      collectActiveSyms ts1 lp ++ collectActiveSyms ts2 lp := by
  induction ts1 with
  | nil => rfl
  | cons t rest ih =>
    cases ht : t.activeSym lp with
    | none => simp [collectActiveSyms, ht]
    | some s => simp [collectActiveSyms, ht]

end BindTarget

/-- Canonical diagnostic codes enforced by Stage 1 static checking and
    compilation phases. -/
inductive DiagCode where
  | eResDuplicate
  | eTaintParamViolation
  | eBranchShapeMismatch
  | ePureViolation
  | eCryptoViolation
  | eUnhandledDivMod
  | eImportedRangeViolation
  | eParseError
  | eImportCycle
  | eLowerError
  | eBackendError
  deriving DecidableEq, Repr

/-- Structured compilation error carrying diagnostic code, originating unit, and
    offending symbol identifier. -/
structure CompileErr where
  code : DiagCode
  unit : UnitId
  sym  : SymId
  deriving DecidableEq, Repr

/-- Canonical `E_RES_DUPLICATE` error constructor mirroring `dup_err(owner, nm)`. -/
def dupErr (u : UnitId) (s : SymId) : CompileErr :=
  { code := .eResDuplicate, unit := u, sym := s }

/-- Fail-closed check result (`#ok` | `CompileErr`). -/
inductive CheckRes (α : Type) where
  | ok  (val : α)
  | err (e : CompileErr)
  deriving DecidableEq, Repr

namespace CheckRes

def isOk {α : Type} : CheckRes α → Bool
  | .ok _  => true
  | .err _ => false

def isErr {α : Type} : CheckRes α → Bool
  | .ok _  => false
  | .err _ => true

def bind {α β : Type} (r : CheckRes α) (f : α → CheckRes β) : CheckRes β :=
  match r with
  | .ok a  => f a
  | .err e => .err e

theorem bind_ok {α β : Type} (a : α) (f : α → CheckRes β) :
    CheckRes.bind (.ok a) f = f a := rfl

theorem bind_err {α β : Type} (e : CompileErr) (f : α → CheckRes β) :
    CheckRes.bind (.err e) f = .err e := rfl

theorem bind_assoc {α β γ : Type} (r : CheckRes α) (f : α → CheckRes β) (g : β → CheckRes γ) :
    CheckRes.bind (CheckRes.bind r f) g = CheckRes.bind r (fun a => CheckRes.bind (f a) g) := by
  cases r <;> rfl

theorem bind_eq_ok_iff {α β : Type} (r : CheckRes α) (f : α → CheckRes β) (b : β) :
    CheckRes.bind r f = .ok b ↔ ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r with
  | ok a => simp [bind]
  | err e => simp [bind]

theorem bind_eq_err_iff {α β : Type} (r : CheckRes α) (f : α → CheckRes β) (e : CompileErr) :
    CheckRes.bind r f = .err e ↔ r = .err e ∨ ∃ a, r = .ok a ∧ f a = .err e := by
  cases r with
  | ok a => simp [bind]
  | err e' =>
    simp only [bind]
    constructor
    · intro h; cases h; left; rfl
    · intro h
      rcases h with h1 | ⟨_, h2, _⟩
      · cases h1; rfl
      · cases h2

end CheckRes

/-! ============================================================================
    SECTION 2: LIST-SET HELPERS & DUAL-SET BLOCK ACCUMULATOR (`BlkEnv`)
    ============================================================================ -/

/-- Decidable list membership helper for `SymId`. -/
def symMem (s : SymId) (xs : List SymId) : Bool :=
  xs.any (fun x => decide (x = s))

theorem symMem_nil (s : SymId) : symMem s [] = false := rfl

theorem symMem_cons (s x : SymId) (xs : List SymId) :
    symMem s (x :: xs) = (decide (x = s) || symMem s xs) := rfl

theorem symMem_eq_true_iff (s : SymId) (xs : List SymId) :
    symMem s xs = true ↔ s ∈ xs := by
  induction xs with
  | nil => simp [symMem]
  | cons x rest ih =>
    rw [symMem_cons, Bool.or_eq_true, ih]
    simp [eq_comm]

theorem symMem_eq_false_iff (s : SymId) (xs : List SymId) :
    symMem s xs = false ↔ s ∉ xs := by
  constructor
  · intro h hmem
    have ht := (symMem_eq_true_iff s xs).mpr hmem
    rw [h] at ht
    cases ht
  · intro hnot
    cases hm : symMem s xs with
    | false => rfl
    | true => exact False.elim (hnot ((symMem_eq_true_iff s xs).mp hm))

theorem symMem_append (s : SymId) (xs ys : List SymId) :
    symMem s (xs ++ ys) = (symMem s xs || symMem s ys) := by
  induction xs with
  | nil => simp [symMem]
  | cons x rest ih =>
    simp [symMem_cons, ih, Bool.or_assoc]

/-- Set-union on `List SymId` (mirrors `mg.union(s1)` in `check_pat` `#or`). -/
def symUnion (xs ys : List SymId) : List SymId :=
  xs ++ ys

theorem mem_symUnion_iff (s : SymId) (xs ys : List SymId) :
    s ∈ symUnion xs ys ↔ s ∈ xs ∨ s ∈ ys := by
  simp [symUnion, List.mem_append]

/-- Predicate asserting a list of `SymId`s contains no duplicate elements. -/
inductive SymNodup : List SymId → Prop where
  | nil  : SymNodup []
  | cons : ∀ {x : SymId} {xs : List SymId}, x ∉ xs → SymNodup xs → SymNodup (x :: xs)

theorem symNodup_append_iff {xs ys : List SymId} :
    SymNodup (xs ++ ys) ↔
      SymNodup xs ∧ SymNodup ys ∧ ∀ s, s ∈ xs → s ∉ ys := by
  induction xs with
  | nil =>
    constructor
    · intro h; exact ⟨.nil, h, fun _ hm => by cases hm⟩
    · rintro ⟨_, hy, _⟩; exact hy
  | cons x rest ih =>
    constructor
    · intro h
      cases h with
      | cons hnot hrest =>
        have ⟨hr, hy, hdisj⟩ := ih.mp hrest
        have hxNotRest : x ∉ rest := fun hm => hnot (List.mem_append_left ys hm)
        have hxNotY : x ∉ ys := fun hm => hnot (List.mem_append_right rest hm)
        refine ⟨.cons hxNotRest hr, hy, ?_⟩
        intro s hs
        cases hs with
        | head => exact hxNotY
        | tail _ hsr => exact hdisj s hsr
    · rintro ⟨hx, hy, hdisj⟩
      cases hx with
      | cons hxNotRest hrest =>
        have hnotApp : x ∉ rest ++ ys := by
          intro hm
          rcases List.mem_append.mp hm with h1 | h2
          · exact hxNotRest h1
          · exact hdisj x (List.Mem.head rest) h2
        apply SymNodup.cons hnotApp
        apply ih.mpr
        refine ⟨hrest, hy, ?_⟩
        intro s hs
        exact hdisj s (List.Mem.tail x hs)

/-- Dual-set lexical block environment mirroring `BlkAcc { vs, fs }` in
    `zed/selfhost/stage1_driver/static_dup_bind.zed`:
    - `vs`: non-wildcard variable bindings declared so far in the current block
    - `fs`: non-wildcard local function names declared so far in the current block. -/
structure BlkEnv where
  vs : List SymId
  fs : List SymId
  deriving DecidableEq, Repr

namespace BlkEnv

/-- Empty block environment (used on inner-block entry with no seed). -/
def empty : BlkEnv := { vs := [], fs := [] }

/-- Seeded block environment mirroring `step_block`:
    `v0 = if dup_is_wild(seed) then Set() else Set().insert(seed)`. -/
def seeded (seed : Option IdentSpec) : BlkEnv :=
  match seed with
  | none => empty
  | some id =>
    if id.isWild then empty else { vs := [id.sym], fs := [] }

/-- Mirrors `static_dup_bind_ext.add_var(cx, vs, fs, nm, lp)`:
    - Exempt (`dup_is_wild nm || (lp && is_primed nm)`) -> unchanged `env`.
    - Collision (`nm ∈ vs || nm ∈ fs`) -> `E_RES_DUPLICATE`.
    - Fresh -> `vs := nm :: vs`, `fs` unchanged. -/
def addVar (u : UnitId) (env : BlkEnv) (id : IdentSpec) (lp : Bool) : CheckRes BlkEnv :=
  if id.isExempt lp then
    .ok env
  else if symMem id.sym env.vs || symMem id.sym env.fs then
    .err (dupErr u id.sym)
  else
    .ok { vs := id.sym :: env.vs, fs := env.fs }

/-- Mirrors the name-check portion of `static_dup_bind.step_nested_fn`:
    - Wildcard function name -> unchanged `env`.
    - Collision with variable in `vs` (`!dup_is_wild fnm && fnm ∈ vs`) -> `E_RES_DUPLICATE`.
    - Otherwise -> `fs := fnm :: fs` (NOTE: `fnm ∈ fs` is PERMITTED for overloaded
      local functions!). -/
def addLocalFn (u : UnitId) (env : BlkEnv) (id : IdentSpec) : CheckRes BlkEnv :=
  if id.isWild then
    .ok env
  else if symMem id.sym env.vs then
    .err (dupErr u id.sym)
  else
    .ok { vs := env.vs, fs := id.sym :: env.fs }

/-- Mirrors `static_dup_bind_ext.add_targets(cx, vs0, fs, ts, lp)`:
    sequentially records all `#name` targets, stopping at the first `E_RES_DUPLICATE`. -/
def addTargets (u : UnitId) (env : BlkEnv) (ts : List BindTarget) (lp : Bool) :
    CheckRes BlkEnv :=
  match ts with
  | [] => .ok env
  | .wild :: rest => addTargets u env rest lp
  | .name id _ :: rest =>
    CheckRes.bind (addVar u env id lp) (fun env' => addTargets u env' rest lp)

/-- Invariant: `vs` and `fs` are disjoint, and `vs` has no duplicates. -/
def WellFormed (env : BlkEnv) : Prop :=
  SymNodup env.vs ∧ ∀ s, s ∈ env.vs → s ∉ env.fs

theorem wellFormed_empty : WellFormed empty :=
  ⟨.nil, fun _ hm => by cases hm⟩

theorem wellFormed_seeded (seed : Option IdentSpec) : WellFormed (seeded seed) := by
  cases seed with
  | none => exact wellFormed_empty
  | some id =>
    cases hw : id.isWild with
    | true => simp [seeded, hw, wellFormed_empty]
    | false =>
      simp only [seeded, hw, Bool.false_eq_true, ↓reduceIte, WellFormed]
      exact ⟨SymNodup.cons (fun h => by cases h) .nil, fun _ _ h => by cases h⟩

theorem addVar_exempt {u : UnitId} {env : BlkEnv} {id : IdentSpec} {lp : Bool}
    (h : id.isExempt lp = true) :
    addVar u env id lp = .ok env := by
  simp [addVar, h]

theorem addVar_dup_vs {u : UnitId} {env : BlkEnv} {id : IdentSpec} {lp : Bool}
    (hne : id.isExempt lp = false) (hmem : id.sym ∈ env.vs) :
    addVar u env id lp = .err (dupErr u id.sym) := by
  have hm : symMem id.sym env.vs = true := (symMem_eq_true_iff _ _).mpr hmem
  simp [addVar, hne, hm]

theorem addVar_dup_fs {u : UnitId} {env : BlkEnv} {id : IdentSpec} {lp : Bool}
    (hne : id.isExempt lp = false) (hmem : id.sym ∈ env.fs) :
    addVar u env id lp = .err (dupErr u id.sym) := by
  have hm : symMem id.sym env.fs = true := (symMem_eq_true_iff _ _).mpr hmem
  simp [addVar, hne, hm]

theorem addVar_fresh {u : UnitId} {env : BlkEnv} {id : IdentSpec} {lp : Bool}
    (hne : id.isExempt lp = false) (hv : id.sym ∉ env.vs) (hf : id.sym ∉ env.fs) :
    addVar u env id lp = .ok { vs := id.sym :: env.vs, fs := env.fs } := by
  have hmv : symMem id.sym env.vs = false := (symMem_eq_false_iff _ _).mpr hv
  have hmf : symMem id.sym env.fs = false := (symMem_eq_false_iff _ _).mpr hf
  simp [addVar, hne, hmv, hmf]

theorem addVar_preserves_fs {u : UnitId} {env env' : BlkEnv} {id : IdentSpec} {lp : Bool}
    (h : addVar u env id lp = .ok env') :
    env'.fs = env.fs := by
  unfold addVar at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · cases h; rfl

theorem addVar_monotone_vs {u : UnitId} {env env' : BlkEnv} {id : IdentSpec} {lp : Bool}
    (h : addVar u env id lp = .ok env') :
    ∀ s, s ∈ env.vs → s ∈ env'.vs := by
  unfold addVar at h
  split at h
  · cases h; intro _ hm; exact hm
  · split at h
    · cases h
    · cases h; intro _ hm; exact List.Mem.tail _ hm

theorem addVar_preserves_wellFormed {u : UnitId} {env env' : BlkEnv} {id : IdentSpec} {lp : Bool}
    (hwf : WellFormed env) (h : addVar u env id lp = .ok env') :
    WellFormed env' := by
  unfold addVar at h
  split at h
  · cases h; exact hwf
  · split at h
    · cases h
    · rename_i hcol
      cases h
      have hnotOr : ¬(symMem id.sym env.vs = true ∨ symMem id.sym env.fs = true) := by
        intro hc
        apply hcol
        cases hc with
        | inl h1 => simp [h1]
        | inr h2 => simp [h2]
      have hnv : id.sym ∉ env.vs := by
        intro hm; exact hnotOr (Or.inl ((symMem_eq_true_iff _ _).mpr hm))
      have hnf : id.sym ∉ env.fs := by
        intro hm; exact hnotOr (Or.inr ((symMem_eq_true_iff _ _).mpr hm))
      refine ⟨SymNodup.cons hnv hwf.1, ?_⟩
      intro s hs
      cases hs with
      | head => exact hnf
      | tail _ hst => exact hwf.2 s hst

theorem addVar_ok_iff {u : UnitId} {env : BlkEnv} {id : IdentSpec} {lp : Bool} :
    (∃ env', addVar u env id lp = .ok env') ↔
      id.isExempt lp = true ∨ (id.sym ∉ env.vs ∧ id.sym ∉ env.fs) := by
  cases he : id.isExempt lp with
  | true =>
    simp [addVar_exempt he]
  | false =>
    cases hmv : symMem id.sym env.vs with
    | true =>
      have hv := (symMem_eq_true_iff _ _).mp hmv
      simp [addVar_dup_vs he hv, hv]
    | false =>
      have hnv := (symMem_eq_false_iff _ _).mp hmv
      cases hmf : symMem id.sym env.fs with
      | true =>
        have hf := (symMem_eq_true_iff _ _).mp hmf
        simp [addVar_dup_fs he hf, hf]
      | false =>
        have hnf := (symMem_eq_false_iff _ _).mp hmf
        simp [addVar_fresh he hnv hnf, hnv, hnf]

theorem addLocalFn_wild {u : UnitId} {env : BlkEnv} {id : IdentSpec} (hw : id.isWild = true) :
    addLocalFn u env id = .ok env := by
  simp [addLocalFn, hw]

theorem addLocalFn_collides_vs {u : UnitId} {env : BlkEnv} {id : IdentSpec}
    (hw : id.isWild = false) (hmem : id.sym ∈ env.vs) :
    addLocalFn u env id = .err (dupErr u id.sym) := by
  have hm := (symMem_eq_true_iff _ _).mpr hmem
  simp [addLocalFn, hw, hm]

theorem addLocalFn_permits_overload {u : UnitId} {env : BlkEnv} {id : IdentSpec}
    (hw : id.isWild = false) (hnv : id.sym ∉ env.vs) :
    addLocalFn u env id = .ok { vs := env.vs, fs := id.sym :: env.fs } := by
  have hmv := (symMem_eq_false_iff _ _).mpr hnv
  simp [addLocalFn, hw, hmv]

theorem addLocalFn_preserves_wellFormed {u : UnitId} {env env' : BlkEnv} {id : IdentSpec}
    (hwf : WellFormed env) (h : addLocalFn u env id = .ok env') :
    WellFormed env' := by
  unfold addLocalFn at h
  split at h
  · cases h; exact hwf
  · split at h
    · cases h
    · rename_i hmv
      cases h
      have hnv : id.sym ∉ env.vs := (symMem_eq_false_iff _ _).mp (by
        cases hm : symMem id.sym env.vs with
        | false => rfl
        | true => exact False.elim (hmv hm))
      refine ⟨hwf.1, ?_⟩
      intro s hs hf
      cases hf with
      | head => exact hnv hs
      | tail _ hft => exact hwf.2 s hs hft

theorem addTargets_nil (u : UnitId) (env : BlkEnv) (lp : Bool) :
    addTargets u env [] lp = .ok env := rfl

theorem addTargets_append (u : UnitId) (env : BlkEnv) (ts1 ts2 : List BindTarget) (lp : Bool) :
    addTargets u env (ts1 ++ ts2) lp =
      CheckRes.bind (addTargets u env ts1 lp) (fun env' => addTargets u env' ts2 lp) := by
  induction ts1 generalizing env with
  | nil => rfl
  | cons t rest ih =>
    cases t with
    | wild => exact ih env
    | name id k =>
      simp only [List.cons_append, addTargets]
      cases h : addVar u env id lp with
      | err e => rfl
      | ok env1 => exact ih env1

theorem addTargets_preserves_fs {u : UnitId} {env env' : BlkEnv}
    {ts : List BindTarget} {lp : Bool}
    (h : addTargets u env ts lp = .ok env') :
    env'.fs = env.fs := by
  induction ts generalizing env with
  | nil => cases h; rfl
  | cons t rest ih =>
    cases t with
    | wild => exact ih h
    | name id k =>
      simp only [addTargets] at h
      cases hv : addVar u env id lp with
      | err e => rw [hv] at h; cases h
      | ok env1 =>
        rw [hv] at h
        have hfs1 := addVar_preserves_fs hv
        exact (ih h).trans hfs1

theorem addTargets_preserves_wellFormed {u : UnitId} {env env' : BlkEnv}
    {ts : List BindTarget} {lp : Bool}
    (hwf : WellFormed env) (h : addTargets u env ts lp = .ok env') :
    WellFormed env' := by
  induction ts generalizing env with
  | nil => cases h; exact hwf
  | cons t rest ih =>
    cases t with
    | wild => exact ih hwf h
    | name id k =>
      simp only [addTargets] at h
      cases hv : addVar u env id lp with
      | err e => rw [hv] at h; cases h
      | ok env1 =>
        rw [hv] at h
        exact ih (addVar_preserves_wellFormed hwf hv) h

theorem addTargets_vs_exact {u : UnitId} {env env' : BlkEnv}
    {ts : List BindTarget} {lp : Bool}
    (h : addTargets u env ts lp = .ok env') :
    ∀ s, s ∈ env'.vs ↔ s ∈ BindTarget.collectActiveSyms ts lp ∨ s ∈ env.vs := by
  induction ts generalizing env with
  | nil =>
    cases h
    intro s
    simp [BindTarget.collectActiveSyms]
  | cons t rest ih =>
    cases t with
    | wild =>
      intro s
      have h1 := ih h s
      simpa [BindTarget.collectActiveSyms, BindTarget.activeSym] using h1
    | name id k =>
      simp only [addTargets] at h
      cases he : id.isExempt lp with
      | true =>
        have hv : addVar u env id lp = .ok env := addVar_exempt he
        rw [hv] at h
        intro s
        have h1 := ih h s
        simpa [BindTarget.collectActiveSyms, BindTarget.activeSym, he] using h1
      | false =>
        cases hv : addVar u env id lp with
        | err e => rw [hv] at h; cases h
        | ok env1 =>
          rw [hv] at h
          have hvs1 : env1.vs = id.sym :: env.vs := by
            unfold addVar at hv
            rw [he] at hv
            simp only [Bool.false_eq_true, ↓reduceIte] at hv
            split at hv
            · cases hv
            · cases hv; rfl
          intro s
          have h1 := ih h s
          rw [hvs1] at h1
          simp only [BindTarget.collectActiveSyms, List.filterMap_cons,
            BindTarget.activeSym, he, Bool.false_eq_true, ↓reduceIte,
            List.mem_cons] at h1 ⊢
          constructor
          · intro hm
            rcases h1.mp hm with hr | heq | hv0
            · exact Or.inl (Or.inr hr)
            · exact Or.inl (Or.inl heq)
            · exact Or.inr hv0
          · intro hm
            rcases hm with (heq | hr) | hv0
            · exact h1.mpr (Or.inr (Or.inl heq))
            · exact h1.mpr (Or.inl hr)
            · exact h1.mpr (Or.inr (Or.inr hv0))

/-- Biconditional soundness & completeness of `addTargets`:
    succeeds iff the collected non-exempt symbols have no internal duplicates
    (`SymNodup`) AND are disjoint from both `env.vs` and `env.fs`. -/
theorem addTargets_ok_iff (u : UnitId) (env : BlkEnv) (ts : List BindTarget) (lp : Bool) :
    (∃ env', addTargets u env ts lp = .ok env') ↔
      SymNodup (BindTarget.collectActiveSyms ts lp) ∧
      (∀ s, s ∈ BindTarget.collectActiveSyms ts lp → s ∉ env.vs ∧ s ∉ env.fs) := by
  induction ts generalizing env with
  | nil =>
    simp [addTargets, BindTarget.collectActiveSyms]
    exact SymNodup.nil
  | cons t rest ih =>
    cases t with
    | wild =>
      simpa [addTargets, BindTarget.collectActiveSyms, BindTarget.activeSym] using ih env
    | name id k =>
      cases he : id.isExempt lp with
      | true =>
        have hv : addVar u env id lp = .ok env := addVar_exempt he
        simpa [addTargets, hv, CheckRes.bind, BindTarget.collectActiveSyms,
               BindTarget.activeSym, he] using ih env
      | false =>
        simp only [addTargets, BindTarget.collectActiveSyms, List.filterMap_cons,
          BindTarget.activeSym, he, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro ⟨env', h⟩
          cases hv : addVar u env id lp with
          | err e => rw [hv] at h; cases h
          | ok env1 =>
            rw [hv] at h
            have ⟨hnv, hnf⟩ : id.sym ∉ env.vs ∧ id.sym ∉ env.fs := by
              have hok := (addVar_ok_iff.mp ⟨env1, hv⟩)
              rcases hok with h1 | h2
              · rw [he] at h1; cases h1
              · exact h2
            have hvs1 : env1 = { vs := id.sym :: env.vs, fs := env.fs } := by
              have hfr := addVar_fresh (u := u) he hnv hnf
              rw [hfr] at hv; cases hv; rfl
            rw [hvs1] at h
            have ⟨hndRest, hdisjRest⟩ := (ih { vs := id.sym :: env.vs, fs := env.fs }).mp ⟨env', h⟩
            have hnotInRest : id.sym ∉ BindTarget.collectActiveSyms rest lp := by
              intro hmem
              have ⟨hnotV1, _⟩ := hdisjRest id.sym hmem
              exact hnotV1 (List.Mem.head env.vs)
            refine ⟨SymNodup.cons hnotInRest hndRest, ?_⟩
            intro s hs
            cases hs with
            | head => exact ⟨hnv, hnf⟩
            | tail _ hsr =>
              have ⟨h1, h2⟩ := hdisjRest s hsr
              exact ⟨fun hm => h1 (List.Mem.tail id.sym hm), h2⟩
        · rintro ⟨hnd, hdisj⟩
          cases hnd with
          | cons hnotInRest hndRest =>
            have ⟨hnv, hnf⟩ := hdisj id.sym (List.Mem.head _)
            have hv := addVar_fresh (u := u) he hnv hnf
            rw [hv]
            simp only [CheckRes.bind]
            apply (ih { vs := id.sym :: env.vs, fs := env.fs }).mpr
            refine ⟨hndRest, ?_⟩
            intro s hsr
            have ⟨h1, h2⟩ := hdisj s (List.Mem.tail id.sym hsr)
            refine ⟨?_, h2⟩
            intro hmv1
            cases hmv1 with
            | head => exact hnotInRest hsr
            | tail _ hmv => exact h1 hmv

/-! ### Core S7 Same-Scope Four-Combination Rejection Theorems (`m`/`m`, `m`/`.m`, `.m`/`m`, `.k`/`.k`) -/

theorem s7_reject_any_same_sym_kinds (u : UnitId) (env : BlkEnv) (s : SymId)
    (k1 k2 : SurfaceBindKind) (lp : Bool)
    (hnv : s ∉ env.vs) (hnf : s ∉ env.fs) :
    addTargets u env [.name (IdentSpec.plain s) k1, .name (IdentSpec.plain s) k2] lp =
      .err (dupErr u s) := by
  have h1 : addVar u env (IdentSpec.plain s) lp = .ok { vs := s :: env.vs, fs := env.fs } :=
    addVar_fresh (u := u) (env := env) (IdentSpec.isExempt_plain s lp) hnv hnf
  have h2 : addVar u { vs := s :: env.vs, fs := env.fs } (IdentSpec.plain s) lp =
      .err (dupErr u s) :=
    addVar_dup_vs (u := u) (env := { vs := s :: env.vs, fs := env.fs })
      (IdentSpec.isExempt_plain s lp) (List.Mem.head env.vs)
  simp only [addTargets, h1, CheckRes.bind, h2]

theorem s7_reject_plain_plain (u : UnitId) (env : BlkEnv) (m : SymId) (lp : Bool)
    (hnv : m ∉ env.vs) (hnf : m ∉ env.fs) :
    addTargets u env [BindTarget.plain m, BindTarget.plain m] lp = .err (dupErr u m) :=
  s7_reject_any_same_sym_kinds u env m .plainBind .plainBind lp hnv hnf

theorem s7_reject_plain_dot (u : UnitId) (env : BlkEnv) (m : SymId) (lp : Bool)
    (hnv : m ∉ env.vs) (hnf : m ∉ env.fs) :
    addTargets u env [BindTarget.plain m, BindTarget.dot m] lp = .err (dupErr u m) :=
  s7_reject_any_same_sym_kinds u env m .plainBind .dotExposed lp hnv hnf

theorem s7_reject_dot_plain (u : UnitId) (env : BlkEnv) (m : SymId) (lp : Bool)
    (hnv : m ∉ env.vs) (hnf : m ∉ env.fs) :
    addTargets u env [BindTarget.dot m, BindTarget.plain m] lp = .err (dupErr u m) :=
  s7_reject_any_same_sym_kinds u env m .dotExposed .plainBind lp hnv hnf

theorem s7_reject_dot_dot (u : UnitId) (env : BlkEnv) (k : SymId) (lp : Bool)
    (hnv : k ∉ env.vs) (hnf : k ∉ env.fs) :
    addTargets u env [BindTarget.dot k, BindTarget.dot k] lp = .err (dupErr u k) :=
  s7_reject_any_same_sym_kinds u env k .dotExposed .dotExposed lp hnv hnf

end BlkEnv

/-! ============================================================================
    SECTION 3: PATTERN, PARAMETER, AND `for`-GENERATOR DUPLICATE CHECKING
    ============================================================================ -/

/-- Pattern AST mirroring `static_dup_bind_ext.check_pat` across all Zed
    pattern constructors:
    - `wild` (`_`)
    - `name` (`x` or `_x`)
    - `tuple` (`(p1, p2, ...)`)
    - `record` (`{ f, g: p }` — `none` shorthand binds field name `f`)
    - `ctor` (`Ctor(f, g: p)`)
    - `atom` (`#tag(p1, ..., f: q)`)
    - `list` (`[p1, p2, ..rest]`)
    - `isPat` (`is T as x`)
    - `orPat` (`(p1 | p2 | ...)` — alternatives checked from same base `seen`,
      and bound sets unioned into `mg` for outer context). -/
inductive Pat where
  | wild
  | name   (id : IdentSpec)
  | tuple  (ps : List Pat)
  | record (fs : List (IdentSpec × Option Pat))
  | ctor   (fs : List (IdentSpec × Option Pat))
  | atom   (ordered : List Pat) (fs : List (IdentSpec × Option Pat))
  | list   (items : List Pat) (rest : Option IdentSpec)
  | isPat  (binder : Option IdentSpec)
  | orPat  (alts : List Pat)
  deriving Repr

/-- Helper adding a single pattern/parameter binder (always `fs = []`, `lp = false`). -/
def addPatBinder (u : UnitId) (seen : List SymId) (id : IdentSpec) :
    CheckRes (List SymId) :=
  if id.isWild then
    .ok seen
  else if symMem id.sym seen then
    .err (dupErr u id.sym)
  else
    .ok (id.sym :: seen)

theorem addPatBinder_wild (u : UnitId) (seen : List SymId) (id : IdentSpec)
    (hw : id.isWild = true) :
    addPatBinder u seen id = .ok seen := by
  simp [addPatBinder, hw]

theorem addPatBinder_dup (u : UnitId) (seen : List SymId) (id : IdentSpec)
    (hw : id.isWild = false) (hm : id.sym ∈ seen) :
    addPatBinder u seen id = .err (dupErr u id.sym) := by
  have hmem := (symMem_eq_true_iff _ _).mpr hm
  simp [addPatBinder, hw, hmem]

theorem addPatBinder_fresh (u : UnitId) (seen : List SymId) (id : IdentSpec)
    (hw : id.isWild = false) (hn : id.sym ∉ seen) :
    addPatBinder u seen id = .ok (id.sym :: seen) := by
  have hf : symMem id.sym seen = false := (symMem_eq_false_iff _ _).mpr hn
  simp [addPatBinder, hw, hf]

theorem addPatBinder_monotone {u : UnitId} {seen seen' : List SymId} {id : IdentSpec}
    (h : addPatBinder u seen id = .ok seen') :
    ∀ s, s ∈ seen → s ∈ seen' := by
  unfold addPatBinder at h
  split at h
  · cases h; intro _ hm; exact hm
  · split at h
    · cases h
    · cases h; intro _ hm; exact List.Mem.tail _ hm

theorem addPatBinder_eq_addVar (u : UnitId) (seen : List SymId) (id : IdentSpec) :
    (BlkEnv.addVar u { vs := seen, fs := [] } id false) =
      match addPatBinder u seen id with
      | .ok s' => .ok { vs := s', fs := [] }
      | .err e => .err e := by
  unfold BlkEnv.addVar addPatBinder
  rw [IdentSpec.isExempt_outsideLoop_iff_wild]
  cases id.isWild with
  | true => rfl
  | false =>
    cases symMem id.sym seen <;> simp [symMem]

mutual
/-- Recursive pattern duplicate checker mirroring `static_dup_bind_ext.check_pat`. -/
def checkPat (u : UnitId) (p : Pat) (seen : List SymId) : CheckRes (List SymId) :=
  match p with
  | .wild => .ok seen
  | .name id => addPatBinder u seen id
  | .tuple ps => checkPatList u ps seen
  | .record fs => checkPatFields u fs seen
  | .ctor fs => checkPatFields u fs seen
  | .atom ord fs =>
    CheckRes.bind (checkPatList u ord seen) (fun s1 => checkPatFields u fs s1)
  | .list items rest =>
    CheckRes.bind (checkPatList u items seen) (fun s1 =>
      match rest with
      | none => .ok s1
      | some rid => addPatBinder u s1 rid)
  | .isPat binder =>
    match binder with
    | none => .ok seen
    | some bid => addPatBinder u seen bid
  | .orPat alts => checkPatOr u alts seen seen

def checkPatList (u : UnitId) (ps : List Pat) (seen : List SymId) : CheckRes (List SymId) :=
  match ps with
  | [] => .ok seen
  | p :: rest =>
    CheckRes.bind (checkPat u p seen) (fun s1 => checkPatList u rest s1)

def checkPatFields (u : UnitId) (fs : List (IdentSpec × Option Pat)) (seen : List SymId) :
    CheckRes (List SymId) :=
  match fs with
  | [] => .ok seen
  | (fname, none) :: rest =>
    CheckRes.bind (addPatBinder u seen fname) (fun s1 => checkPatFields u rest s1)
  | (_, some sub) :: rest =>
    CheckRes.bind (checkPat u sub seen) (fun s1 => checkPatFields u rest s1)

def checkPatOr (u : UnitId) (alts : List Pat) (baseSeen : List SymId) (mg : List SymId) :
    CheckRes (List SymId) :=
  match alts with
  | [] => .ok mg
  | a :: rest =>
    CheckRes.bind (checkPat u a baseSeen) (fun s1 =>
      checkPatOr u rest baseSeen (symUnion mg s1))
end

mutual
theorem checkPat_monotone (u : UnitId) (p : Pat) (seen seen' : List SymId)
    (h : checkPat u p seen = .ok seen') : ∀ s, s ∈ seen → s ∈ seen' := by
  cases p with
  | wild => cases h; intro _ hm; exact hm
  | name id => exact addPatBinder_monotone h
  | tuple ps => exact checkPatList_monotone u ps seen seen' h
  | record fs => exact checkPatFields_monotone u fs seen seen' h
  | ctor fs => exact checkPatFields_monotone u fs seen seen' h
  | atom ord fs =>
    simp only [checkPat] at h
    rcases (CheckRes.bind_eq_ok_iff _ _ _).mp h with ⟨s1, h1, h2⟩
    intro s hs
    exact checkPatFields_monotone u fs s1 seen' h2 s (checkPatList_monotone u ord seen s1 h1 s hs)
  | list items rest =>
    simp only [checkPat] at h
    rcases (CheckRes.bind_eq_ok_iff _ _ _).mp h with ⟨s1, h1, h2⟩
    intro s hs
    have hs1 := checkPatList_monotone u items seen s1 h1 s hs
    cases rest with
    | none => cases h2; exact hs1
    | some rid => exact addPatBinder_monotone h2 s hs1
  | isPat binder =>
    cases binder with
    | none => cases h; intro _ hm; exact hm
    | some bid => exact addPatBinder_monotone h
  | orPat alts =>
    exact checkPatOr_monotone u alts seen seen seen' h

theorem checkPatList_monotone (u : UnitId) (ps : List Pat) (seen seen' : List SymId)
    (h : checkPatList u ps seen = .ok seen') : ∀ s, s ∈ seen → s ∈ seen' := by
  cases ps with
  | nil => cases h; intro _ hm; exact hm
  | cons p rest =>
    simp only [checkPatList] at h
    rcases (CheckRes.bind_eq_ok_iff _ _ _).mp h with ⟨s1, h1, h2⟩
    intro s hs
    exact checkPatList_monotone u rest s1 seen' h2 s (checkPat_monotone u p seen s1 h1 s hs)

theorem checkPatFields_monotone (u : UnitId) (fs : List (IdentSpec × Option Pat))
    (seen seen' : List SymId)
    (h : checkPatFields u fs seen = .ok seen') : ∀ s, s ∈ seen → s ∈ seen' := by
  cases fs with
  | nil => cases h; intro _ hm; exact hm
  | cons f rest =>
    cases f with
    | mk fname op =>
      cases op with
      | none =>
        simp only [checkPatFields] at h
        rcases (CheckRes.bind_eq_ok_iff _ _ _).mp h with ⟨s1, h1, h2⟩
        intro s hs
        exact checkPatFields_monotone u rest s1 seen' h2 s (addPatBinder_monotone h1 s hs)
      | some sub =>
        simp only [checkPatFields] at h
        rcases (CheckRes.bind_eq_ok_iff _ _ _).mp h with ⟨s1, h1, h2⟩
        intro s hs
        exact checkPatFields_monotone u rest s1 seen' h2 s (checkPat_monotone u sub seen s1 h1 s hs)

theorem checkPatOr_monotone (u : UnitId) (alts : List Pat) (baseSeen mg seen' : List SymId)
    (h : checkPatOr u alts baseSeen mg = .ok seen') : ∀ s, s ∈ mg → s ∈ seen' := by
  cases alts with
  | nil => cases h; intro _ hm; exact hm
  | cons a rest =>
    simp only [checkPatOr] at h
    rcases (CheckRes.bind_eq_ok_iff _ _ _).mp h with ⟨s1, h1, h2⟩
    intro s hs
    exact checkPatOr_monotone u rest baseSeen (symUnion mg s1) seen' h2 s
      ((mem_symUnion_iff s mg s1).mpr (Or.inl hs))
end

/-- `orPat` propagates every binder from any alternative into the merged output set. -/
theorem checkPatOr_mem_alt (u : UnitId) (a : Pat) (rest : List Pat)
    (baseSeen mg s1 seen' : List SymId)
    (_h1 : checkPat u a baseSeen = .ok s1)
    (h2 : checkPatOr u rest baseSeen (symUnion mg s1) = .ok seen') :
    ∀ s, s ∈ s1 → s ∈ seen' := by
  intro s hs
  exact checkPatOr_monotone u rest baseSeen (symUnion mg s1) seen' h2 s
    ((mem_symUnion_iff s mg s1).mpr (Or.inr hs))

/-- Core pattern theorems mirroring `audit_claude_s7_s12_dup_bind_static_gate_rtg_tests.zed`. -/
theorem checkPat_tuple_dup_reject (u : UnitId) (x : SymId) :
    checkPat u (.tuple [.name (IdentSpec.plain x), .name (IdentSpec.plain x)]) [] =
      .err (dupErr u x) := by
  simp [checkPat, checkPatList, addPatBinder, IdentSpec.plain, symMem, CheckRes.bind]

theorem checkPat_record_dup_reject (u : UnitId) (x y : SymId) :
    checkPat u (.record [(IdentSpec.plain x, none), (IdentSpec.plain y, some (.name (IdentSpec.plain x)))]) [] =
      .err (dupErr u x) := by
  simp [checkPat, checkPatFields, checkPat, addPatBinder, IdentSpec.plain, symMem, CheckRes.bind]

theorem checkPat_list_rest_dup_reject (u : UnitId) (x : SymId) :
    checkPat u (.list [.name (IdentSpec.plain x)] (some (IdentSpec.plain x))) [] =
      .err (dupErr u x) := by
  simp [checkPat, checkPatList, addPatBinder, IdentSpec.plain, symMem, CheckRes.bind]

/-- Positive control: `(#a(x) | #b(x))` shares `x` across alternatives and is ACCEPTED. -/
theorem checkPat_or_shared_binder_ok (u : UnitId) (x : SymId) :
    checkPat u (.orPat [.atom [.name (IdentSpec.plain x)] [], .atom [.name (IdentSpec.plain x)] []]) [] =
      .ok [x, x] := by
  simp [checkPat, checkPatOr, checkPatList, checkPatFields, addPatBinder,
        IdentSpec.plain, symMem, symUnion, CheckRes.bind]

/-- Negative control: `((x, x) | #b(y))` has an intra-alternative duplicate and is REJECTED. -/
theorem checkPat_or_inner_dup_reject (u : UnitId) (x y : SymId) :
    checkPat u (.orPat [.tuple [.name (IdentSpec.plain x), .name (IdentSpec.plain x)],
                        .name (IdentSpec.plain y)]) [] =
      .err (dupErr u x) := by
  simp [checkPat, checkPatOr, checkPatList, addPatBinder, IdentSpec.plain, symMem, CheckRes.bind]

/-- Negative control: `((#a(x) | #b(x)), x)` collides with the merged `orPat` binder `x`. -/
theorem checkPat_or_outer_dup_reject (u : UnitId) (x : SymId) :
    checkPat u (.tuple [.orPat [.name (IdentSpec.plain x), .name (IdentSpec.plain x)],
                        .name (IdentSpec.plain x)]) [] =
      .err (dupErr u x) := by
  simp [checkPat, checkPatList, checkPatOr, addPatBinder, IdentSpec.plain,
        symMem, symUnion, CheckRes.bind]

/-- Mirrors `static_dup_bind_ext.check_param_dups(cx, ps)`. -/
def checkParamDupsAux (u : UnitId) (ps : List IdentSpec) (seen : List SymId) : CheckRes Unit :=
  match ps with
  | [] => .ok ()
  | p :: rest =>
    CheckRes.bind (addPatBinder u seen p) (fun seen' => checkParamDupsAux u rest seen')

def checkParamDups (u : UnitId) (ps : List IdentSpec) : CheckRes Unit :=
  checkParamDupsAux u ps []

/-- Non-wildcard parameter symbols collected in order. -/
def collectNonWildParams (ps : List IdentSpec) : List SymId :=
  ps.filterMap (fun p => if p.isWild then none else some p.sym)

theorem checkParamDupsAux_ok_iff (u : UnitId) (ps : List IdentSpec) (seen : List SymId) :
    checkParamDupsAux u ps seen = .ok () ↔
      SymNodup (collectNonWildParams ps) ∧
      (∀ s, s ∈ collectNonWildParams ps → s ∉ seen) := by
  induction ps generalizing seen with
  | nil =>
    simp [checkParamDupsAux, collectNonWildParams]
    exact SymNodup.nil
  | cons p rest ih =>
    cases hw : p.isWild with
    | true =>
      simpa [checkParamDupsAux, addPatBinder, hw, CheckRes.bind, collectNonWildParams] using ih seen
    | false =>
      simp only [checkParamDupsAux, collectNonWildParams, List.filterMap_cons, hw,
                 Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h
        cases hm : symMem p.sym seen with
        | true =>
          simp [addPatBinder, hw, hm, CheckRes.bind] at h
        | false =>
          have hnot : p.sym ∉ seen := (symMem_eq_false_iff _ _).mp hm
          simp [addPatBinder, hw, hm, CheckRes.bind] at h
          have ⟨hndR, hdisjR⟩ := (ih (p.sym :: seen)).mp h
          have hpNotR : p.sym ∉ collectNonWildParams rest := fun hmr =>
            hdisjR p.sym hmr (List.Mem.head seen)
          refine ⟨SymNodup.cons hpNotR hndR, ?_⟩
          intro s hs
          cases hs with
          | head => exact hnot
          | tail _ hsr => exact fun hms => hdisjR s hsr (List.Mem.tail p.sym hms)
      · rintro ⟨hnd, hdisj⟩
        cases hnd with
        | cons hpNotR hndR =>
          have hnot : p.sym ∉ seen := hdisj p.sym (List.Mem.head _)
          have hm : symMem p.sym seen = false := (symMem_eq_false_iff _ _).mpr hnot
          simp only [addPatBinder, hw, hm, Bool.false_eq_true, ↓reduceIte, CheckRes.bind]
          apply (ih (p.sym :: seen)).mpr
          refine ⟨hndR, ?_⟩
          intro s hsr hms
          cases hms with
          | head => exact hpNotR hsr
          | tail _ hms0 => exact hdisj s (List.Mem.tail p.sym hsr) hms0

/-- Exact biconditional soundness & completeness of `checkParamDups`. -/
theorem checkParamDups_ok_iff (u : UnitId) (ps : List IdentSpec) :
    checkParamDups u ps = .ok () ↔ SymNodup (collectNonWildParams ps) := by
  have h := checkParamDupsAux_ok_iff u ps []
  simp only [checkParamDups]
  constructor
  · intro hok; exact (h.mp hok).1
  · intro hnd; exact h.mpr ⟨hnd, fun _ _ hm => by cases hm⟩

/-- Mirrors `static_dup_bind_ext.check_for_dups(cx, gens)`: checks all generator
    binder lists sequentially with a shared `seen` environment (`lp = false`). -/
def checkForDupsAux (u : UnitId) (gens : List (List BindTarget)) (env : BlkEnv) : CheckRes Unit :=
  match gens with
  | [] => .ok ()
  | bs :: rest =>
    CheckRes.bind (BlkEnv.addTargets u env bs false) (fun env' => checkForDupsAux u rest env')

def checkForDups (u : UnitId) (gens : List (List BindTarget)) : CheckRes Unit :=
  checkForDupsAux u gens BlkEnv.empty

theorem checkForDupsAux_eq_flatten (u : UnitId) (gens : List (List BindTarget)) (env : BlkEnv) :
    checkForDupsAux u gens env =
      CheckRes.bind (BlkEnv.addTargets u env gens.flatten false) (fun _ => .ok ()) := by
  induction gens generalizing env with
  | nil => rfl
  | cons bs rest ih =>
    simp only [checkForDupsAux, List.flatten_cons, BlkEnv.addTargets_append]
    cases h : BlkEnv.addTargets u env bs false with
    | err e => rfl
    | ok env1 => exact ih env1

/-- Exact biconditional soundness & completeness of `checkForDups`:
    `for x in [1,2], x in [3,4]` is rejected iff the flattened non-wildcard
    generator binders contain a duplicate. -/
theorem checkForDups_ok_iff (u : UnitId) (gens : List (List BindTarget)) :
    checkForDups u gens = .ok () ↔
      SymNodup (BindTarget.collectActiveSyms gens.flatten false) := by
  rw [checkForDups, checkForDupsAux_eq_flatten]
  constructor
  · intro h
    rcases (CheckRes.bind_eq_ok_iff _ _ _).mp h with ⟨env', hadd, _⟩
    exact ((BlkEnv.addTargets_ok_iff u BlkEnv.empty gens.flatten false).mp ⟨env', hadd⟩).1
  · intro hnd
    have hex : ∃ env', BlkEnv.addTargets u BlkEnv.empty gens.flatten false = .ok env' :=
      (BlkEnv.addTargets_ok_iff u BlkEnv.empty gens.flatten false).mpr
        ⟨hnd, fun _ _ => ⟨(fun hm => by cases hm), (fun hm => by cases hm)⟩⟩
    rcases hex with ⟨env', hadd⟩
    rw [hadd]; rfl

/-! ============================================================================
    SECTION 4: STRUCTURED AST, RECURSIVE CHECKER & DECLARATIVE SPECIFICATION
    ============================================================================ -/

mutual
/-- Loop `initial` statement target mirroring `syntax.ast.gen_keys.InitTarget`:
    - `typed id exposed`: `initial .x: T = e` (binds `id` with `lp := false`)
    - `names ids`: `initial (.x, .y) = e` (binds each `id` with `lp := false`)
    - `indexed keys`: `initial a[0] = e` (keyed boundary — NO variable binding!)
    - `frameBoundary keys`: frame boundary initializer (NO variable binding!). -/
inductive InitTarget where
  | typed         (id : IdentSpec) (exposed : Bool)
  | names         (ids : List IdentSpec)
  | indexed       (keys : List Expr)
  | frameBoundary (keys : List Expr)
  deriving Repr

/-- Block statement AST mirroring `static_dup_bind.step_stmt` & `step_nested_decl`. -/
inductive Stmt where
  | bind       (targets : List BindTarget) (val : Expr)
  | initial    (tgt : InitTarget) (val : Expr)
  | indexedDef (name : IdentSpec) (keys : List Expr) (val : Expr)
  | ackPush    (ack : Option IdentSpec) (keys : List Expr) (val : Expr)
  | emit       (keys : List Expr) (val : Expr)
  | exprStmt   (e : Expr)
  | retStmt    (es : List Expr)
  | nestedFn   (name : IdentSpec) (params : List IdentSpec) (defaults : List Expr) (body : Expr)
  deriving Repr

/-- Expression AST mirroring `static_dup_bind.step_expr` & `step_expr_ctrl`. -/
inductive Expr where
  | lit
  | var       (s : SymId)
  | unary     (op : Expr)
  | binary    (lhs rhs : Expr)
  | call      (callee : Expr) (args : List Expr)
  | tuple     (es : List Expr)
  | block     (stmts : List Stmt) (tail : Option Expr)
  | loopExpr  (stepVar : Option IdentSpec) (body : Expr)
  | forExpr   (gens : List (List BindTarget × Expr)) (guard : Option Expr) (body : Expr)
  | lambda    (params : List IdentSpec) (defaults : List Expr) (body : Expr)
  | ifExpr    (cond thenB : Expr) (elseB : Option Expr)
  | matchExpr (scrut : Expr) (arms : List (Pat × Option Expr × Expr))
  | elseExpr  (base : Expr) (arms : List (Option Pat × Expr))
  deriving Repr
end

/-- Sequential helper for adding a list of `initial` names with `lp = false`. -/
def addInitNames (u : UnitId) (env : BlkEnv) (ids : List IdentSpec) : CheckRes BlkEnv :=
  match ids with
  | [] => .ok env
  | id :: rest =>
    CheckRes.bind (BlkEnv.addVar u env id false) (fun env' => addInitNames u env' rest)

theorem addInitNames_preserves_wellFormed {u : UnitId} {env env' : BlkEnv}
    {ids : List IdentSpec} (hwf : BlkEnv.WellFormed env)
    (h : addInitNames u env ids = .ok env') :
    BlkEnv.WellFormed env' := by
  induction ids generalizing env with
  | nil => cases h; exact hwf
  | cons id rest ih =>
    simp only [addInitNames] at h
    rcases (CheckRes.bind_eq_ok_iff _ _ _).mp h with ⟨env1, h1, h2⟩
    exact ih (BlkEnv.addVar_preserves_wellFormed hwf h1) h2

/-- Phase 1 of checking a statement inside a block: update `BlkEnv` and check
    local parameter lists, returning the updated `BlkEnv` (or `E_RES_DUPLICATE`). -/
def checkStmtEnv (u : UnitId) (env : BlkEnv) (st : Stmt) (lp : Bool) : CheckRes BlkEnv :=
  match st with
  | .bind ts _ => BlkEnv.addTargets u env ts lp
  | .initial tgt _ =>
    match tgt with
    | .typed id _ => BlkEnv.addVar u env id false
    | .names ids => addInitNames u env ids
    | .indexed _ => .ok env
    | .frameBoundary _ => .ok env
  | .indexedDef nm _ _ => BlkEnv.addVar u env nm lp
  | .ackPush ack _ _ =>
    match ack with
    | none => .ok env
    | some asym => BlkEnv.addVar u env asym lp
  | .emit _ _ => .ok env
  | .exprStmt _ => .ok env
  | .retStmt _ => .ok env
  | .nestedFn fnm ps _ _ =>
    CheckRes.bind (BlkEnv.addLocalFn u env fnm) (fun env' =>
      CheckRes.bind (checkParamDups u ps) (fun _ => .ok env'))

theorem checkStmtEnv_preserves_wellFormed {u : UnitId} {env env' : BlkEnv}
    {st : Stmt} {lp : Bool} (hwf : BlkEnv.WellFormed env)
    (h : checkStmtEnv u env st lp = .ok env') :
    BlkEnv.WellFormed env' := by
  cases st with
  | bind ts _ => exact BlkEnv.addTargets_preserves_wellFormed hwf h
  | initial tgt _ =>
    cases tgt with
    | typed id _ => exact BlkEnv.addVar_preserves_wellFormed hwf h
    | names ids => exact addInitNames_preserves_wellFormed hwf h
    | indexed _ => cases h; exact hwf
    | frameBoundary _ => cases h; exact hwf
  | indexedDef nm _ _ => exact BlkEnv.addVar_preserves_wellFormed hwf h
  | ackPush ack _ _ =>
    cases ack with
    | none => cases h; exact hwf
    | some asym => exact BlkEnv.addVar_preserves_wellFormed hwf h
  | emit _ _ => cases h; exact hwf
  | exprStmt _ => cases h; exact hwf
  | retStmt _ => cases h; exact hwf
  | nestedFn fnm ps _ _ =>
    simp only [checkStmtEnv] at h
    rcases (CheckRes.bind_eq_ok_iff _ _ _).mp h with ⟨env1, h1, h2⟩
    rcases (CheckRes.bind_eq_ok_iff _ _ _).mp h2 with ⟨_, _, h3⟩
    cases h3
    exact BlkEnv.addLocalFn_preserves_wellFormed hwf h1

/-- Phase 1 over an entire statement sequence in a block: accumulates `BlkEnv`
    across all statements in lexical order, stopping at the first `E_RES_DUPLICATE`. -/
def checkStmtsEnv (u : UnitId) (env : BlkEnv) (stmts : List Stmt) (lp : Bool) :
    CheckRes BlkEnv :=
  match stmts with
  | [] => .ok env
  | st :: rest =>
    CheckRes.bind (checkStmtEnv u env st lp) (fun env' => checkStmtsEnv u env' rest lp)

theorem checkStmtsEnv_append (u : UnitId) (env : BlkEnv) (s1 s2 : List Stmt) (lp : Bool) :
    checkStmtsEnv u env (s1 ++ s2) lp =
      CheckRes.bind (checkStmtsEnv u env s1 lp) (fun env' => checkStmtsEnv u env' s2 lp) := by
  induction s1 generalizing env with
  | nil => rfl
  | cons st rest ih =>
    simp only [List.cons_append, checkStmtsEnv]
    cases h : checkStmtEnv u env st lp with
    | err e => rfl
    | ok env1 => exact ih env1

theorem checkStmtsEnv_preserves_wellFormed {u : UnitId} {env env' : BlkEnv}
    {stmts : List Stmt} {lp : Bool} (hwf : BlkEnv.WellFormed env)
    (h : checkStmtsEnv u env stmts lp = .ok env') :
    BlkEnv.WellFormed env' := by
  induction stmts generalizing env with
  | nil => cases h; exact hwf
  | cons st rest ih =>
    simp only [checkStmtsEnv] at h
    rcases (CheckRes.bind_eq_ok_iff _ _ _).mp h with ⟨env1, h1, h2⟩
    exact ih (checkStmtEnv_preserves_wellFormed hwf h1) h2

/-- Extracts the direct child expressions (with their loop-context flag) of a
    single statement `st` under loop flag `lp`. Notice `nestedFn` defaults and
    body reset `lp := false`, exactly matching `p_fn_items` in `static_dup_bind_ext`. -/
def stmtChildExprs (st : Stmt) (lp : Bool) : List (Expr × Bool) :=
  match st with
  | .bind _ val => [(val, lp)]
  | .initial tgt val =>
    match tgt with
    | .typed _ _ => [(val, lp)]
    | .names _ => [(val, lp)]
    | .indexed ks => (val, lp) :: ks.map (fun k => (k, lp))
    | .frameBoundary ks => (val, lp) :: ks.map (fun k => (k, lp))
  | .indexedDef _ ks val => (val, lp) :: ks.map (fun k => (k, lp))
  | .ackPush _ ks val => (val, lp) :: ks.map (fun k => (k, lp))
  | .emit ks val => (val, lp) :: ks.map (fun k => (k, lp))
  | .exprStmt e => [(e, lp)]
  | .retStmt es => es.map (fun e => (e, lp))
  | .nestedFn _ _ defs body => defs.map (fun d => (d, false)) ++ [(body, false)]

mutual
/-- Recursive S7 duplicate-binding checker over expressions. -/
def checkExpr (u : UnitId) (e : Expr) (lp : Bool) : CheckRes Unit :=
  match e with
  | .lit => .ok ()
  | .var _ => .ok ()
  | .unary op => checkExpr u op lp
  | .binary l r =>
    CheckRes.bind (checkExpr u l lp) (fun _ => checkExpr u r lp)
  | .call fn args =>
    CheckRes.bind (checkExpr u fn lp) (fun _ => checkExprList u args lp)
  | .tuple es => checkExprList u es lp
  | .block stmts tail =>
    CheckRes.bind (checkStmtsEnv u (BlkEnv.seeded none) stmts lp) (fun _ =>
      CheckRes.bind (checkStmtChildrenList u stmts lp) (fun _ =>
        checkOptExpr u tail lp))
  | .loopExpr stepVar body =>
    match body with
    | .block stmts tail =>
      CheckRes.bind (checkStmtsEnv u (BlkEnv.seeded stepVar) stmts true) (fun _ =>
        CheckRes.bind (checkStmtChildrenList u stmts true) (fun _ =>
          checkOptExpr u tail true))
    | other => checkExpr u other true
  | .forExpr gens guard body =>
    CheckRes.bind (checkForDups u (gens.map Prod.fst)) (fun _ =>
      CheckRes.bind (checkForGenIters u gens lp) (fun _ =>
        CheckRes.bind (checkOptExpr u guard lp) (fun _ => checkExpr u body lp)))
  | .lambda ps defs body =>
    CheckRes.bind (checkParamDups u ps) (fun _ =>
      CheckRes.bind (checkExprList u defs false) (fun _ => checkExpr u body false))
  | .ifExpr c t el =>
    CheckRes.bind (checkExpr u c lp) (fun _ =>
      CheckRes.bind (checkExpr u t lp) (fun _ => checkOptExpr u el lp))
  | .matchExpr scr arms =>
    CheckRes.bind (checkExpr u scr lp) (fun _ => checkMatchArms u arms lp)
  | .elseExpr base arms =>
    CheckRes.bind (checkExpr u base lp) (fun _ => checkElseArms u arms lp)

def checkStmtChildren (u : UnitId) (st : Stmt) (lp : Bool) : CheckRes Unit :=
  match st with
  | .bind _ val => checkExpr u val lp
  | .initial tgt val =>
    CheckRes.bind (checkExpr u val lp) (fun _ =>
      match tgt with
      | .typed _ _ => .ok ()
      | .names _ => .ok ()
      | .indexed ks => checkExprList u ks lp
      | .frameBoundary ks => checkExprList u ks lp)
  | .indexedDef _ ks val =>
    CheckRes.bind (checkExpr u val lp) (fun _ => checkExprList u ks lp)
  | .ackPush _ ks val =>
    CheckRes.bind (checkExpr u val lp) (fun _ => checkExprList u ks lp)
  | .emit ks val =>
    CheckRes.bind (checkExpr u val lp) (fun _ => checkExprList u ks lp)
  | .exprStmt e => checkExpr u e lp
  | .retStmt es => checkExprList u es lp
  | .nestedFn _ _ defs body =>
    CheckRes.bind (checkExprList u defs false) (fun _ => checkExpr u body false)

def checkStmtChildrenList (u : UnitId) (stmts : List Stmt) (lp : Bool) : CheckRes Unit :=
  match stmts with
  | [] => .ok ()
  | st :: rest =>
    CheckRes.bind (checkStmtChildren u st lp) (fun _ => checkStmtChildrenList u rest lp)

def checkExprList (u : UnitId) (es : List Expr) (lp : Bool) : CheckRes Unit :=
  match es with
  | [] => .ok ()
  | e :: rest =>
    CheckRes.bind (checkExpr u e lp) (fun _ => checkExprList u rest lp)

def checkOptExpr (u : UnitId) (oe : Option Expr) (lp : Bool) : CheckRes Unit :=
  match oe with
  | none => .ok ()
  | some e => checkExpr u e lp

def checkForGenIters (u : UnitId) (gens : List (List BindTarget × Expr)) (lp : Bool) :
    CheckRes Unit :=
  match gens with
  | [] => .ok ()
  | (_, it) :: rest =>
    CheckRes.bind (checkExpr u it lp) (fun _ => checkForGenIters u rest lp)

def checkMatchArms (u : UnitId) (arms : List (Pat × Option Expr × Expr)) (lp : Bool) :
    CheckRes Unit :=
  match arms with
  | [] => .ok ()
  | (p, gd, bd) :: rest =>
    CheckRes.bind (checkPat u p []) (fun _ =>
      CheckRes.bind (checkOptExpr u gd lp) (fun _ =>
        CheckRes.bind (checkExpr u bd lp) (fun _ => checkMatchArms u rest lp)))

def checkElseArms (u : UnitId) (arms : List (Option Pat × Expr)) (lp : Bool) :
    CheckRes Unit :=
  match arms with
  | [] => .ok ()
  | (op, bd) :: rest =>
    let patRes : CheckRes Unit :=
      match op with
      | none => .ok ()
      | some p => CheckRes.bind (checkPat u p []) (fun _ => .ok ())
    CheckRes.bind patRes (fun _ =>
      CheckRes.bind (checkExpr u bd lp) (fun _ => checkElseArms u rest lp))
end

/-- Block-level S7 checker mirroring `static_dup_bind.step_block`. -/
def checkBlock (u : UnitId) (stmts : List Stmt) (tail : Option Expr)
    (seed : Option IdentSpec) (lp : Bool) : CheckRes Unit :=
  CheckRes.bind (checkStmtsEnv u (BlkEnv.seeded seed) stmts lp) (fun _ =>
    CheckRes.bind (checkStmtChildrenList u stmts lp) (fun _ =>
      checkOptExpr u tail lp))

theorem checkExpr_block_eq (u : UnitId) (stmts : List Stmt) (tail : Option Expr) (lp : Bool) :
    checkExpr u (.block stmts tail) lp = checkBlock u stmts tail none lp := rfl

theorem checkExpr_loop_block_eq (u : UnitId) (sv : Option IdentSpec)
    (stmts : List Stmt) (tail : Option Expr) (lp : Bool) :
    checkExpr u (.loopExpr sv (.block stmts tail)) lp = checkBlock u stmts tail sv true := rfl

/-! ### Declarative Duplicate-Free Specification (`ExprDupFree`) & Biconditional Soundness -/

mutual
/-- Declarative semantic specification of an expression being free of all
    same-scope duplicate bindings in every reachable scope (including dead
    branches, match guards, pattern binders, loop step vars, and local fns). -/
def ExprDupFree (u : UnitId) (e : Expr) (lp : Bool) : Prop :=
  match e with
  | .lit => True
  | .var _ => True
  | .unary op => ExprDupFree u op lp
  | .binary l r => ExprDupFree u l lp ∧ ExprDupFree u r lp
  | .call fn args => ExprDupFree u fn lp ∧ ExprListDupFree u args lp
  | .tuple es => ExprListDupFree u es lp
  | .block stmts tail =>
    (∃ env', checkStmtsEnv u (BlkEnv.seeded none) stmts lp = .ok env') ∧
    StmtChildrenListDupFree u stmts lp ∧
    OptExprDupFree u tail lp
  | .loopExpr stepVar body =>
    match body with
    | .block stmts tail =>
      (∃ env', checkStmtsEnv u (BlkEnv.seeded stepVar) stmts true = .ok env') ∧
      StmtChildrenListDupFree u stmts true ∧
      OptExprDupFree u tail true
    | other => ExprDupFree u other true
  | .forExpr gens guard body =>
    SymNodup (BindTarget.collectActiveSyms (gens.map Prod.fst).flatten false) ∧
    ForGenItersDupFree u gens lp ∧
    OptExprDupFree u guard lp ∧
    ExprDupFree u body lp
  | .lambda ps defs body =>
    SymNodup (collectNonWildParams ps) ∧
    ExprListDupFree u defs false ∧
    ExprDupFree u body false
  | .ifExpr c t el =>
    ExprDupFree u c lp ∧ ExprDupFree u t lp ∧ OptExprDupFree u el lp
  | .matchExpr scr arms =>
    ExprDupFree u scr lp ∧ MatchArmsDupFree u arms lp
  | .elseExpr base arms =>
    ExprDupFree u base lp ∧ ElseArmsDupFree u arms lp

def StmtChildrenDupFree (u : UnitId) (st : Stmt) (lp : Bool) : Prop :=
  match st with
  | .bind _ val => ExprDupFree u val lp
  | .initial tgt val =>
    ExprDupFree u val lp ∧
    match tgt with
    | .typed _ _ => True
    | .names _ => True
    | .indexed ks => ExprListDupFree u ks lp
    | .frameBoundary ks => ExprListDupFree u ks lp
  | .indexedDef _ ks val => ExprDupFree u val lp ∧ ExprListDupFree u ks lp
  | .ackPush _ ks val => ExprDupFree u val lp ∧ ExprListDupFree u ks lp
  | .emit ks val => ExprDupFree u val lp ∧ ExprListDupFree u ks lp
  | .exprStmt e => ExprDupFree u e lp
  | .retStmt es => ExprListDupFree u es lp
  | .nestedFn _ _ defs body => ExprListDupFree u defs false ∧ ExprDupFree u body false

def StmtChildrenListDupFree (u : UnitId) (stmts : List Stmt) (lp : Bool) : Prop :=
  match stmts with
  | [] => True
  | st :: rest => StmtChildrenDupFree u st lp ∧ StmtChildrenListDupFree u rest lp

def ExprListDupFree (u : UnitId) (es : List Expr) (lp : Bool) : Prop :=
  match es with
  | [] => True
  | e :: rest => ExprDupFree u e lp ∧ ExprListDupFree u rest lp

def OptExprDupFree (u : UnitId) (oe : Option Expr) (lp : Bool) : Prop :=
  match oe with
  | none => True
  | some e => ExprDupFree u e lp

def ForGenItersDupFree (u : UnitId) (gens : List (List BindTarget × Expr)) (lp : Bool) : Prop :=
  match gens with
  | [] => True
  | (_, it) :: rest => ExprDupFree u it lp ∧ ForGenItersDupFree u rest lp

def MatchArmsDupFree (u : UnitId) (arms : List (Pat × Option Expr × Expr)) (lp : Bool) : Prop :=
  match arms with
  | [] => True
  | (p, gd, bd) :: rest =>
    (∃ s', checkPat u p [] = .ok s') ∧
    OptExprDupFree u gd lp ∧
    ExprDupFree u bd lp ∧
    MatchArmsDupFree u rest lp

def ElseArmsDupFree (u : UnitId) (arms : List (Option Pat × Expr)) (lp : Bool) : Prop :=
  match arms with
  | [] => True
  | (op, bd) :: rest =>
    (match op with | none => True | some p => ∃ s', checkPat u p [] = .ok s') ∧
    ExprDupFree u bd lp ∧
    ElseArmsDupFree u rest lp
end

/-- Declarative duplicate-free specification for a lexical block. -/
def BlockDupFree (u : UnitId) (stmts : List Stmt) (tail : Option Expr)
    (seed : Option IdentSpec) (lp : Bool) : Prop :=
  (∃ env', checkStmtsEnv u (BlkEnv.seeded seed) stmts lp = .ok env') ∧
  StmtChildrenListDupFree u stmts lp ∧
  OptExprDupFree u tail lp

mutual
/-- Biconditional Soundness & Completeness of the recursive S7 checker:
    `checkExpr u e lp = .ok () ↔ ExprDupFree u e lp`. -/
theorem checkExpr_ok_iff_dupFree (u : UnitId) (e : Expr) (lp : Bool) :
    checkExpr u e lp = .ok () ↔ ExprDupFree u e lp := by
  cases e with
  | lit => simp [checkExpr, ExprDupFree]
  | var _ => simp [checkExpr, ExprDupFree]
  | unary op => exact checkExpr_ok_iff_dupFree u op lp
  | binary l r =>
    simp only [checkExpr, ExprDupFree, CheckRes.bind_eq_ok_iff]
    constructor
    · rintro ⟨⟨⟩, hl, hr⟩
      exact ⟨(checkExpr_ok_iff_dupFree u l lp).mp hl, (checkExpr_ok_iff_dupFree u r lp).mp hr⟩
    · rintro ⟨hl, hr⟩
      exact ⟨(), (checkExpr_ok_iff_dupFree u l lp).mpr hl, (checkExpr_ok_iff_dupFree u r lp).mpr hr⟩
  | call fn args =>
    simp only [checkExpr, ExprDupFree, CheckRes.bind_eq_ok_iff]
    constructor
    · rintro ⟨⟨⟩, hf, ha⟩
      exact ⟨(checkExpr_ok_iff_dupFree u fn lp).mp hf, (checkExprList_ok_iff_dupFree u args lp).mp ha⟩
    · rintro ⟨hf, ha⟩
      exact ⟨(), (checkExpr_ok_iff_dupFree u fn lp).mpr hf, (checkExprList_ok_iff_dupFree u args lp).mpr ha⟩
  | tuple es => exact checkExprList_ok_iff_dupFree u es lp
  | block stmts tail =>
    simp only [checkExpr, ExprDupFree, CheckRes.bind_eq_ok_iff]
    constructor
    · rintro ⟨env', henv, ⟨⟨⟩, hch, ht⟩⟩
      exact ⟨⟨env', henv⟩,
             (checkStmtChildrenList_ok_iff_dupFree u stmts lp).mp hch,
             (checkOptExpr_ok_iff_dupFree u tail lp).mp ht⟩
    · rintro ⟨⟨env', henv⟩, hch, ht⟩
      exact ⟨env', henv,
             ⟨(), (checkStmtChildrenList_ok_iff_dupFree u stmts lp).mpr hch,
              (checkOptExpr_ok_iff_dupFree u tail lp).mpr ht⟩⟩
  | loopExpr stepVar body =>
    cases body with
    | block stmts tail =>
      simp only [checkExpr, ExprDupFree, CheckRes.bind_eq_ok_iff]
      constructor
      · rintro ⟨env', henv, ⟨⟨⟩, hch, ht⟩⟩
        exact ⟨⟨env', henv⟩,
               (checkStmtChildrenList_ok_iff_dupFree u stmts true).mp hch,
               (checkOptExpr_ok_iff_dupFree u tail true).mp ht⟩
      · rintro ⟨⟨env', henv⟩, hch, ht⟩
        exact ⟨env', henv,
               ⟨(), (checkStmtChildrenList_ok_iff_dupFree u stmts true).mpr hch,
                (checkOptExpr_ok_iff_dupFree u tail true).mpr ht⟩⟩
    | lit => simp [checkExpr, ExprDupFree]
    | var _ => simp [checkExpr, ExprDupFree]
    | unary op => exact checkExpr_ok_iff_dupFree u (.unary op) true
    | binary l r => exact checkExpr_ok_iff_dupFree u (.binary l r) true
    | call fn args => exact checkExpr_ok_iff_dupFree u (.call fn args) true
    | tuple es => exact checkExpr_ok_iff_dupFree u (.tuple es) true
    | loopExpr sv b => exact checkExpr_ok_iff_dupFree u (.loopExpr sv b) true
    | forExpr gs gd b => exact checkExpr_ok_iff_dupFree u (.forExpr gs gd b) true
    | lambda ps ds b => exact checkExpr_ok_iff_dupFree u (.lambda ps ds b) true
    | ifExpr c t el => exact checkExpr_ok_iff_dupFree u (.ifExpr c t el) true
    | matchExpr s as => exact checkExpr_ok_iff_dupFree u (.matchExpr s as) true
    | elseExpr b as => exact checkExpr_ok_iff_dupFree u (.elseExpr b as) true
  | forExpr gens guard body =>
    simp only [checkExpr, ExprDupFree, CheckRes.bind_eq_ok_iff]
    constructor
    · rintro ⟨⟨⟩, hfg, ⟨⟨⟩, hi, ⟨⟨⟩, hg, hb⟩⟩⟩
      exact ⟨(checkForDups_ok_iff u _).mp hfg,
             (checkForGenIters_ok_iff_dupFree u gens lp).mp hi,
             (checkOptExpr_ok_iff_dupFree u guard lp).mp hg,
             (checkExpr_ok_iff_dupFree u body lp).mp hb⟩
    · rintro ⟨hfg, hi, hg, hb⟩
      exact ⟨(), (checkForDups_ok_iff u _).mpr hfg,
             ⟨(), (checkForGenIters_ok_iff_dupFree u gens lp).mpr hi,
              ⟨(), (checkOptExpr_ok_iff_dupFree u guard lp).mpr hg,
               (checkExpr_ok_iff_dupFree u body lp).mpr hb⟩⟩⟩
  | lambda ps defs body =>
    simp only [checkExpr, ExprDupFree, CheckRes.bind_eq_ok_iff]
    constructor
    · rintro ⟨⟨⟩, hp, ⟨⟨⟩, hd, hb⟩⟩
      exact ⟨(checkParamDups_ok_iff u ps).mp hp,
             (checkExprList_ok_iff_dupFree u defs false).mp hd,
             (checkExpr_ok_iff_dupFree u body false).mp hb⟩
    · rintro ⟨hp, hd, hb⟩
      exact ⟨(), (checkParamDups_ok_iff u ps).mpr hp,
             ⟨(), (checkExprList_ok_iff_dupFree u defs false).mpr hd,
              (checkExpr_ok_iff_dupFree u body false).mpr hb⟩⟩
  | ifExpr c t el =>
    simp only [checkExpr, ExprDupFree, CheckRes.bind_eq_ok_iff]
    constructor
    · rintro ⟨⟨⟩, hc, ⟨⟨⟩, ht, hel⟩⟩
      exact ⟨(checkExpr_ok_iff_dupFree u c lp).mp hc,
             (checkExpr_ok_iff_dupFree u t lp).mp ht,
             (checkOptExpr_ok_iff_dupFree u el lp).mp hel⟩
    · rintro ⟨hc, ht, hel⟩
      exact ⟨(), (checkExpr_ok_iff_dupFree u c lp).mpr hc,
             ⟨(), (checkExpr_ok_iff_dupFree u t lp).mpr ht,
              (checkOptExpr_ok_iff_dupFree u el lp).mpr hel⟩⟩
  | matchExpr scr arms =>
    simp only [checkExpr, ExprDupFree, CheckRes.bind_eq_ok_iff]
    constructor
    · rintro ⟨⟨⟩, hs, ha⟩
      exact ⟨(checkExpr_ok_iff_dupFree u scr lp).mp hs,
             (checkMatchArms_ok_iff_dupFree u arms lp).mp ha⟩
    · rintro ⟨hs, ha⟩
      exact ⟨(), (checkExpr_ok_iff_dupFree u scr lp).mpr hs,
             (checkMatchArms_ok_iff_dupFree u arms lp).mpr ha⟩
  | elseExpr base arms =>
    simp only [checkExpr, ExprDupFree, CheckRes.bind_eq_ok_iff]
    constructor
    · rintro ⟨⟨⟩, hb, ha⟩
      exact ⟨(checkExpr_ok_iff_dupFree u base lp).mp hb,
             (checkElseArms_ok_iff_dupFree u arms lp).mp ha⟩
    · rintro ⟨hb, ha⟩
      exact ⟨(), (checkExpr_ok_iff_dupFree u base lp).mpr hb,
             (checkElseArms_ok_iff_dupFree u arms lp).mpr ha⟩

theorem checkStmtChildren_ok_iff_dupFree (u : UnitId) (st : Stmt) (lp : Bool) :
    checkStmtChildren u st lp = .ok () ↔ StmtChildrenDupFree u st lp := by
  cases st with
  | bind _ val => exact checkExpr_ok_iff_dupFree u val lp
  | initial tgt val =>
    cases tgt with
    | typed _ _ =>
      simp only [checkStmtChildren, StmtChildrenDupFree, CheckRes.bind_eq_ok_iff]
      constructor
      · rintro ⟨⟨⟩, hv, _⟩; exact ⟨(checkExpr_ok_iff_dupFree u val lp).mp hv, trivial⟩
      · rintro ⟨hv, _⟩; exact ⟨(), (checkExpr_ok_iff_dupFree u val lp).mpr hv, trivial⟩
    | names _ =>
      simp only [checkStmtChildren, StmtChildrenDupFree, CheckRes.bind_eq_ok_iff]
      constructor
      · rintro ⟨⟨⟩, hv, _⟩; exact ⟨(checkExpr_ok_iff_dupFree u val lp).mp hv, trivial⟩
      · rintro ⟨hv, _⟩; exact ⟨(), (checkExpr_ok_iff_dupFree u val lp).mpr hv, trivial⟩
    | indexed ks =>
      simp only [checkStmtChildren, StmtChildrenDupFree, CheckRes.bind_eq_ok_iff]
      constructor
      · rintro ⟨⟨⟩, hv, hk⟩
        exact ⟨(checkExpr_ok_iff_dupFree u val lp).mp hv,
               (checkExprList_ok_iff_dupFree u ks lp).mp hk⟩
      · rintro ⟨hv, hk⟩
        exact ⟨(), (checkExpr_ok_iff_dupFree u val lp).mpr hv,
               (checkExprList_ok_iff_dupFree u ks lp).mpr hk⟩
    | frameBoundary ks =>
      simp only [checkStmtChildren, StmtChildrenDupFree, CheckRes.bind_eq_ok_iff]
      constructor
      · rintro ⟨⟨⟩, hv, hk⟩
        exact ⟨(checkExpr_ok_iff_dupFree u val lp).mp hv,
               (checkExprList_ok_iff_dupFree u ks lp).mp hk⟩
      · rintro ⟨hv, hk⟩
        exact ⟨(), (checkExpr_ok_iff_dupFree u val lp).mpr hv,
               (checkExprList_ok_iff_dupFree u ks lp).mpr hk⟩
  | indexedDef _ ks val =>
    simp only [checkStmtChildren, StmtChildrenDupFree, CheckRes.bind_eq_ok_iff]
    constructor
    · rintro ⟨⟨⟩, hv, hk⟩
      exact ⟨(checkExpr_ok_iff_dupFree u val lp).mp hv, (checkExprList_ok_iff_dupFree u ks lp).mp hk⟩
    · rintro ⟨hv, hk⟩
      exact ⟨(), (checkExpr_ok_iff_dupFree u val lp).mpr hv, (checkExprList_ok_iff_dupFree u ks lp).mpr hk⟩
  | ackPush _ ks val =>
    simp only [checkStmtChildren, StmtChildrenDupFree, CheckRes.bind_eq_ok_iff]
    constructor
    · rintro ⟨⟨⟩, hv, hk⟩
      exact ⟨(checkExpr_ok_iff_dupFree u val lp).mp hv, (checkExprList_ok_iff_dupFree u ks lp).mp hk⟩
    · rintro ⟨hv, hk⟩
      exact ⟨(), (checkExpr_ok_iff_dupFree u val lp).mpr hv, (checkExprList_ok_iff_dupFree u ks lp).mpr hk⟩
  | emit ks val =>
    simp only [checkStmtChildren, StmtChildrenDupFree, CheckRes.bind_eq_ok_iff]
    constructor
    · rintro ⟨⟨⟩, hv, hk⟩
      exact ⟨(checkExpr_ok_iff_dupFree u val lp).mp hv, (checkExprList_ok_iff_dupFree u ks lp).mp hk⟩
    · rintro ⟨hv, hk⟩
      exact ⟨(), (checkExpr_ok_iff_dupFree u val lp).mpr hv, (checkExprList_ok_iff_dupFree u ks lp).mpr hk⟩
  | exprStmt e => exact checkExpr_ok_iff_dupFree u e lp
  | retStmt es => exact checkExprList_ok_iff_dupFree u es lp
  | nestedFn _ _ defs body =>
    simp only [checkStmtChildren, StmtChildrenDupFree, CheckRes.bind_eq_ok_iff]
    constructor
    · rintro ⟨⟨⟩, hd, hb⟩
      exact ⟨(checkExprList_ok_iff_dupFree u defs false).mp hd,
             (checkExpr_ok_iff_dupFree u body false).mp hb⟩
    · rintro ⟨hd, hb⟩
      exact ⟨(), (checkExprList_ok_iff_dupFree u defs false).mpr hd,
             (checkExpr_ok_iff_dupFree u body false).mpr hb⟩

theorem checkStmtChildrenList_ok_iff_dupFree (u : UnitId) (stmts : List Stmt) (lp : Bool) :
    checkStmtChildrenList u stmts lp = .ok () ↔ StmtChildrenListDupFree u stmts lp := by
  cases stmts with
  | nil => simp [checkStmtChildrenList, StmtChildrenListDupFree]
  | cons st rest =>
    simp only [checkStmtChildrenList, StmtChildrenListDupFree, CheckRes.bind_eq_ok_iff]
    constructor
    · rintro ⟨⟨⟩, h1, h2⟩
      exact ⟨(checkStmtChildren_ok_iff_dupFree u st lp).mp h1,
             (checkStmtChildrenList_ok_iff_dupFree u rest lp).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(), (checkStmtChildren_ok_iff_dupFree u st lp).mpr h1,
             (checkStmtChildrenList_ok_iff_dupFree u rest lp).mpr h2⟩

theorem checkExprList_ok_iff_dupFree (u : UnitId) (es : List Expr) (lp : Bool) :
    checkExprList u es lp = .ok () ↔ ExprListDupFree u es lp := by
  cases es with
  | nil => simp [checkExprList, ExprListDupFree]
  | cons e rest =>
    simp only [checkExprList, ExprListDupFree, CheckRes.bind_eq_ok_iff]
    constructor
    · rintro ⟨⟨⟩, h1, h2⟩
      exact ⟨(checkExpr_ok_iff_dupFree u e lp).mp h1,
             (checkExprList_ok_iff_dupFree u rest lp).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(), (checkExpr_ok_iff_dupFree u e lp).mpr h1,
             (checkExprList_ok_iff_dupFree u rest lp).mpr h2⟩

theorem checkOptExpr_ok_iff_dupFree (u : UnitId) (oe : Option Expr) (lp : Bool) :
    checkOptExpr u oe lp = .ok () ↔ OptExprDupFree u oe lp := by
  cases oe with
  | none => simp [checkOptExpr, OptExprDupFree]
  | some e => exact checkExpr_ok_iff_dupFree u e lp

theorem checkForGenIters_ok_iff_dupFree (u : UnitId)
    (gens : List (List BindTarget × Expr)) (lp : Bool) :
    checkForGenIters u gens lp = .ok () ↔ ForGenItersDupFree u gens lp := by
  cases gens with
  | nil => simp [checkForGenIters, ForGenItersDupFree]
  | cons g rest =>
    cases g with
    | mk bs it =>
      simp only [checkForGenIters, ForGenItersDupFree, CheckRes.bind_eq_ok_iff]
      constructor
      · rintro ⟨⟨⟩, h1, h2⟩
        exact ⟨(checkExpr_ok_iff_dupFree u it lp).mp h1,
               (checkForGenIters_ok_iff_dupFree u rest lp).mp h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(), (checkExpr_ok_iff_dupFree u it lp).mpr h1,
               (checkForGenIters_ok_iff_dupFree u rest lp).mpr h2⟩

theorem checkMatchArms_ok_iff_dupFree (u : UnitId)
    (arms : List (Pat × Option Expr × Expr)) (lp : Bool) :
    checkMatchArms u arms lp = .ok () ↔ MatchArmsDupFree u arms lp := by
  cases arms with
  | nil => simp [checkMatchArms, MatchArmsDupFree]
  | cons arm rest =>
    cases arm with
    | mk p rest2 =>
      cases rest2 with
      | mk gd bd =>
        simp only [checkMatchArms, MatchArmsDupFree, CheckRes.bind_eq_ok_iff]
        constructor
        · rintro ⟨s', hp, ⟨⟨⟩, hgd, ⟨⟨⟩, hbd, hr⟩⟩⟩
          exact ⟨⟨s', hp⟩, (checkOptExpr_ok_iff_dupFree u gd lp).mp hgd,
                 (checkExpr_ok_iff_dupFree u bd lp).mp hbd,
                 (checkMatchArms_ok_iff_dupFree u rest lp).mp hr⟩
        · rintro ⟨⟨s', hp⟩, hgd, hbd, hr⟩
          exact ⟨s', hp, ⟨(), (checkOptExpr_ok_iff_dupFree u gd lp).mpr hgd,
                 ⟨(), (checkExpr_ok_iff_dupFree u bd lp).mpr hbd,
                  (checkMatchArms_ok_iff_dupFree u rest lp).mpr hr⟩⟩⟩

theorem checkElseArms_ok_iff_dupFree (u : UnitId)
    (arms : List (Option Pat × Expr)) (lp : Bool) :
    checkElseArms u arms lp = .ok () ↔ ElseArmsDupFree u arms lp := by
  cases arms with
  | nil => simp [checkElseArms, ElseArmsDupFree]
  | cons arm rest =>
    cases arm with
    | mk op bd =>
      cases op with
      | none =>
        simp only [checkElseArms, ElseArmsDupFree, CheckRes.bind_eq_ok_iff]
        constructor
        · rintro ⟨⟨⟩, _, ⟨⟨⟩, hbd, hr⟩⟩
          exact ⟨trivial, (checkExpr_ok_iff_dupFree u bd lp).mp hbd,
                 (checkElseArms_ok_iff_dupFree u rest lp).mp hr⟩
        · rintro ⟨_, hbd, hr⟩
          exact ⟨(), trivial, ⟨(), (checkExpr_ok_iff_dupFree u bd lp).mpr hbd,
                 (checkElseArms_ok_iff_dupFree u rest lp).mpr hr⟩⟩
      | some p =>
        simp only [checkElseArms, ElseArmsDupFree, CheckRes.bind_eq_ok_iff]
        constructor
        · rintro ⟨⟨⟩, ⟨s', hp, _⟩, ⟨⟨⟩, hbd, hr⟩⟩
          exact ⟨⟨s', hp⟩, (checkExpr_ok_iff_dupFree u bd lp).mp hbd,
                 (checkElseArms_ok_iff_dupFree u rest lp).mp hr⟩
        · rintro ⟨⟨s', hp⟩, hbd, hr⟩
          exact ⟨(), ⟨s', hp, trivial⟩, ⟨(), (checkExpr_ok_iff_dupFree u bd lp).mpr hbd,
                 (checkElseArms_ok_iff_dupFree u rest lp).mpr hr⟩⟩
end

theorem checkBlock_ok_iff_dupFree (u : UnitId) (stmts : List Stmt) (tail : Option Expr)
    (seed : Option IdentSpec) (lp : Bool) :
    checkBlock u stmts tail seed lp = .ok () ↔ BlockDupFree u stmts tail seed lp := by
  simp only [checkBlock, BlockDupFree, CheckRes.bind_eq_ok_iff]
  constructor
  · rintro ⟨env', henv, ⟨⟨⟩, hch, ht⟩⟩
    exact ⟨⟨env', henv⟩,
           (checkStmtChildrenList_ok_iff_dupFree u stmts lp).mp hch,
           (checkOptExpr_ok_iff_dupFree u tail lp).mp ht⟩
  · rintro ⟨⟨env', henv⟩, hch, ht⟩
    exact ⟨env', henv,
           ⟨(), (checkStmtChildrenList_ok_iff_dupFree u stmts lp).mpr hch,
            (checkOptExpr_ok_iff_dupFree u tail lp).mpr ht⟩⟩

/-! ### Universal S7 Semantic Corollaries -/

/-- Dead-branch completeness: even when `cond` is a constant (`lit`), a duplicate
    in `thenB` or `elseB` causes `checkExpr` to fail with `E_RES_DUPLICATE`. -/
theorem checkExpr_dead_branch_then_reject (u : UnitId) (c t : Expr) (el : Option Expr)
    (lp : Bool) (e : CompileErr)
    (hc : checkExpr u c lp = .ok ())
    (ht : checkExpr u t lp = .err e) :
    checkExpr u (.ifExpr c t el) lp = .err e := by
  simp [checkExpr, hc, ht, CheckRes.bind]

theorem checkExpr_dead_branch_else_reject (u : UnitId) (c t el : Expr)
    (lp : Bool) (e : CompileErr)
    (hc : checkExpr u c lp = .ok ())
    (ht : checkExpr u t lp = .ok ())
    (hel : checkExpr u el lp = .err e) :
    checkExpr u (.ifExpr c t (some el)) lp = .err e := by
  simp [checkExpr, hc, ht, checkOptExpr, hel, CheckRes.bind]

/-- Inner-block shadowing: defining `m` in an outer block and again in an inner
    `block` expression succeeds cleanly because inner blocks start with a fresh
    `BlkEnv.empty`. -/
theorem checkExpr_inner_block_shadowing_ok (u : UnitId) (m y : SymId) (hne : y ≠ m) (lp : Bool) :
    checkExpr u
      (.block
        [ .bind [BindTarget.plain m] .lit
        , .bind [BindTarget.plain y] (.block [.bind [BindTarget.plain m] .lit] (some (.var m))) ]
        (some (.var m))) lp = .ok () := by
  have hneq : decide (m = y) = false := by
    cases h : decide (m = y) with
    | false => rfl
    | true => exact False.elim (hne (of_decide_eq_true h).symm)
  simp [checkExpr, checkStmtsEnv, checkStmtEnv, BlkEnv.seeded, BlkEnv.empty,
        BlkEnv.addTargets, BlkEnv.addVar, BindTarget.plain, IdentSpec.plain, IdentSpec.isExempt,
        symMem, hneq, checkStmtChildrenList, checkStmtChildren, checkOptExpr, CheckRes.bind]

/-- Sibling dot-exposed blocks: `{ r1 = { .m = 1 }; r2 = { .m = 2 }; r1 }` succeeds
    because each sibling block has its own independent lexical scope. -/
theorem checkExpr_sibling_dot_blocks_ok (u : UnitId) (r1 r2 m : SymId) (hne : r2 ≠ r1) (lp : Bool) :
    checkExpr u
      (.block
        [ .bind [BindTarget.plain r1] (.block [.bind [BindTarget.dot m] .lit] none)
        , .bind [BindTarget.plain r2] (.block [.bind [BindTarget.dot m] .lit] none) ]
        (some (.var r1))) lp = .ok () := by
  have hneq : decide (r1 = r2) = false := by
    cases h : decide (r1 = r2) with
    | false => rfl
    | true => exact False.elim (hne (of_decide_eq_true h).symm)
  simp [checkExpr, checkStmtsEnv, checkStmtEnv, BlkEnv.seeded, BlkEnv.empty,
        BlkEnv.addTargets, BlkEnv.addVar, BindTarget.plain, BindTarget.dot,
        IdentSpec.plain, IdentSpec.isExempt, symMem, hneq,
        checkStmtChildrenList, checkStmtChildren, checkOptExpr, CheckRes.bind]

/-- Loop step-variable rebind rejection: `loop i { i = 5 }` fails with `E_RES_DUPLICATE`. -/
theorem checkExpr_loop_step_var_rebind_reject (u : UnitId) (i : SymId) (lp : Bool) :
    checkExpr u
      (.loopExpr (some (IdentSpec.plain i))
        (.block [.bind [BindTarget.plain i] .lit] none)) lp =
      .err (dupErr u i) := by
  simp [checkExpr, checkStmtsEnv, checkStmtEnv, BlkEnv.seeded,
        BlkEnv.addTargets, BlkEnv.addVar, BindTarget.plain, IdentSpec.plain,
        IdentSpec.isExempt, symMem, CheckRes.bind]

/-- Loop unkeyed `initial .x` followed by `x = 3` fails with `E_RES_DUPLICATE`. -/
theorem checkExpr_loop_initial_rebind_reject (u : UnitId) (x : SymId) (lp : Bool) :
    checkExpr u
      (.loopExpr none
        (.block
          [ .initial (.typed (IdentSpec.plain x) true) .lit
          , .bind [BindTarget.plain x] .lit ] none)) lp =
      .err (dupErr u x) := by
  simp [checkExpr, checkStmtsEnv, checkStmtEnv, BlkEnv.seeded, BlkEnv.empty,
        BlkEnv.addTargets, BlkEnv.addVar, BindTarget.plain, IdentSpec.plain,
        IdentSpec.isExempt, symMem, CheckRes.bind]

/-- Loop primed next-state updates (`x' = ...; x' = ...`) inside a loop (`lp = true`)
    are permitted by S7. -/
theorem checkExpr_loop_primed_updates_ok (u : UnitId) (x : SymId) (lp : Bool) :
    checkExpr u
      (.loopExpr none
        (.block
          [ .initial (.typed (IdentSpec.plain x) true) .lit
          , .bind [BindTarget.primed x] .lit
          , .bind [BindTarget.primed x] .lit ] none)) lp = .ok () := by
  simp [checkExpr, checkStmtsEnv, checkStmtEnv, BlkEnv.seeded, BlkEnv.empty,
        BlkEnv.addTargets, BlkEnv.addVar, BindTarget.primed, IdentSpec.plain, IdentSpec.primed,
        IdentSpec.isExempt, symMem, checkStmtChildrenList, checkStmtChildren, checkOptExpr,
        CheckRes.bind]

/-- Outside a loop (`lp = false`), primed names are NOT exempted: `x' = 1; x' = 2`
    is rejected with `E_RES_DUPLICATE`. -/
theorem checkExpr_outside_loop_primed_reject (u : UnitId) (x : SymId) :
    checkExpr u
      (.block
        [ .bind [BindTarget.primed x] .lit
        , .bind [BindTarget.primed x] .lit ] none) false = .err (dupErr u x) := by
  simp [checkExpr, checkStmtsEnv, checkStmtEnv, BlkEnv.seeded, BlkEnv.empty,
        BlkEnv.addTargets, BlkEnv.addVar, BindTarget.primed, IdentSpec.primed,
        IdentSpec.isExempt, symMem, CheckRes.bind]

/-- Keyed `initial` boundaries (`#indexed` / `#frameBoundary`) do NOT add variable
    bindings to `vs`, so multiple boundary initializers in the same loop block
    succeed cleanly. -/
theorem checkExpr_keyed_initial_boundaries_ok (u : UnitId) (lp : Bool) :
    checkExpr u
      (.loopExpr none
        (.block
          [ .initial (.indexed [.lit]) .lit
          , .initial (.frameBoundary [.lit]) .lit ] none)) lp = .ok () := by
  simp [checkExpr, checkStmtsEnv, checkStmtEnv, BlkEnv.seeded, BlkEnv.empty,
        checkStmtChildrenList, checkStmtChildren, checkExprList, checkOptExpr, CheckRes.bind]

/-- Local fn/var collision (`h(n) = n; h = 2`) and var/fn collision (`h = 2; h(n) = n`)
    are both rejected with `E_RES_DUPLICATE`, whereas overloaded local functions
    (`h(a) = a; h(a, b) = b`) are permitted. -/
theorem checkExpr_local_fn_var_reject (u : UnitId) (h n : SymId) (lp : Bool) :
    checkExpr u
      (.block
        [ .nestedFn (IdentSpec.plain h) [IdentSpec.plain n] [] .lit
        , .bind [BindTarget.plain h] .lit ] none) lp = .err (dupErr u h) := by
  simp [checkExpr, checkStmtsEnv, checkStmtEnv, BlkEnv.seeded, BlkEnv.empty,
        BlkEnv.addLocalFn, checkParamDups, checkParamDupsAux, addPatBinder,
        BlkEnv.addTargets, BlkEnv.addVar, BindTarget.plain, IdentSpec.plain,
        IdentSpec.isExempt, symMem, CheckRes.bind]

theorem checkExpr_local_var_fn_reject (u : UnitId) (h n : SymId) (lp : Bool) :
    checkExpr u
      (.block
        [ .bind [BindTarget.plain h] .lit
        , .nestedFn (IdentSpec.plain h) [IdentSpec.plain n] [] .lit ] none) lp = .err (dupErr u h) := by
  simp [checkExpr, checkStmtsEnv, checkStmtEnv, BlkEnv.seeded, BlkEnv.empty,
        BlkEnv.addLocalFn, BlkEnv.addTargets, BlkEnv.addVar, BindTarget.plain,
        IdentSpec.plain, IdentSpec.isExempt, symMem, CheckRes.bind]

theorem checkExpr_overloaded_local_fns_ok (u : UnitId) (h a b : SymId) (hne : b ≠ a) (lp : Bool) :
    checkExpr u
      (.block
        [ .nestedFn (IdentSpec.plain h) [IdentSpec.plain a] [] .lit
        , .nestedFn (IdentSpec.plain h) [IdentSpec.plain a, IdentSpec.plain b] [] .lit ] none) lp =
      .ok () := by
  simp [checkExpr, checkStmtsEnv, checkStmtEnv, BlkEnv.seeded, BlkEnv.empty,
        BlkEnv.addLocalFn, checkParamDups, checkParamDupsAux, addPatBinder,
        IdentSpec.plain, symMem, checkStmtChildrenList, checkStmtChildren,
        checkExprList, checkOptExpr, CheckRes.bind, hne.symm]

/-! ============================================================================
    SECTION 5: EXPLICIT STACK WORKLIST MACHINE (`DupWork`) & EXACT BISIMULATION
    ============================================================================ -/

/-- Explicit stack worklist item mirroring `type DupWork` in
    `zed/selfhost/stage1_driver/static_dup_bind_ext.zed`. -/
inductive DupWork where
  | expr  (e : Expr) (lp : Bool)
  | block (stmts : List Stmt) (tail : Option Expr) (seed : Option IdentSpec) (lp : Bool)
  deriving Repr

/-- Semantic oracle for a single `DupWork` item. -/
def checkWorkItem (u : UnitId) : DupWork → CheckRes Unit
  | .expr e lp => checkExpr u e lp
  | .block stmts tail seed lp => checkBlock u stmts tail seed lp

/-- Converts a list of expressions into `DupWork.expr` items with loop flag `lp`. -/
def pushExprs (es : List Expr) (lp : Bool) : List DupWork :=
  es.map (fun e => .expr e lp)

/-- Converts an optional expression into 0 or 1 `DupWork.expr` items. -/
def pushOptExpr (oe : Option Expr) (lp : Bool) : List DupWork :=
  match oe with
  | none => []
  | some e => [.expr e lp]

/-- Extracts all child `DupWork` items of a statement list (preserving `lp`,
    with `nestedFn` resetting `lp := false`). -/
def pushStmtsChildren (stmts : List Stmt) (lp : Bool) : List DupWork :=
  match stmts with
  | [] => []
  | st :: rest =>
    (stmtChildExprs st lp).map (fun p => .expr p.1 p.2) ++ pushStmtsChildren rest lp

/-- Checks all patterns in match arms and collects all guard + body work items. -/
def stepMatchArmsWork (u : UnitId) (arms : List (Pat × Option Expr × Expr)) (lp : Bool) :
    CheckRes (List DupWork) :=
  match arms with
  | [] => .ok []
  | (p, gd, bd) :: rest =>
    CheckRes.bind (checkPat u p []) (fun _ =>
      CheckRes.bind (stepMatchArmsWork u rest lp) (fun ws =>
        .ok (pushOptExpr gd lp ++ [.expr bd lp] ++ ws)))

/-- Checks all optional patterns in `else` arms and collects all body work items. -/
def stepElseArmsWork (u : UnitId) (arms : List (Option Pat × Expr)) (lp : Bool) :
    CheckRes (List DupWork) :=
  match arms with
  | [] => .ok []
  | (op, bd) :: rest =>
    let patRes : CheckRes Unit :=
      match op with
      | none => .ok ()
      | some p => CheckRes.bind (checkPat u p []) (fun _ => .ok ())
    CheckRes.bind patRes (fun _ =>
      CheckRes.bind (stepElseArmsWork u rest lp) (fun ws =>
        .ok (.expr bd lp :: ws)))

/-- One step of the explicit stack worklist machine mirroring `step_expr` and
    `step_block` in `static_dup_bind.zed`. Returns the new work items to push
    onto the stack, or fails closed with `E_RES_DUPLICATE`. -/
def stepWorkItem (u : UnitId) (w : DupWork) : CheckRes (List DupWork) :=
  match w with
  | .block stmts tail seed lp =>
    CheckRes.bind (checkStmtsEnv u (BlkEnv.seeded seed) stmts lp) (fun _ =>
      .ok (pushStmtsChildren stmts lp ++ pushOptExpr tail lp))
  | .expr e lp =>
    match e with
    | .lit => .ok []
    | .var _ => .ok []
    | .unary op => .ok [.expr op lp]
    | .binary l r => .ok [.expr l lp, .expr r lp]
    | .call fn args => .ok (.expr fn lp :: pushExprs args lp)
    | .tuple es => .ok (pushExprs es lp)
    | .block stmts tail => .ok [.block stmts tail none lp]
    | .loopExpr sv body =>
      match body with
      | .block stmts tail => .ok [.block stmts tail sv true]
      | other => .ok [.expr other true]
    | .forExpr gens guard body =>
      CheckRes.bind (checkForDups u (gens.map Prod.fst)) (fun _ =>
        .ok (pushExprs (gens.map Prod.snd) lp ++ pushOptExpr guard lp ++ [.expr body lp]))
    | .lambda ps defs body =>
      CheckRes.bind (checkParamDups u ps) (fun _ =>
        .ok (pushExprs defs false ++ [.expr body false]))
    | .ifExpr c t el =>
      .ok ([.expr c lp, .expr t lp] ++ pushOptExpr el lp)
    | .matchExpr scr arms =>
      CheckRes.bind (stepMatchArmsWork u arms lp) (fun ws =>
        .ok (.expr scr lp :: ws))
    | .elseExpr base arms =>
      CheckRes.bind (stepElseArmsWork u arms lp) (fun ws =>
        .ok (.expr base lp :: ws))

/-- Fuel-bounded explicit stack worklist loop mirroring `static_dup_bind.run_worklist`. -/
def runWorklist (u : UnitId) : Nat → List DupWork → CheckRes Unit
  | _, [] => .ok ()
  | 0, _ :: _ => .err { code := .eLowerError, unit := u, sym := 0 }
  | fuel + 1, w :: rest =>
    CheckRes.bind (stepWorkItem u w) (fun pushed =>
      runWorklist u fuel (pushed ++ rest))

/-- Declarative predicate: every work item on the stack is semantically valid. -/
def AllWorkOk (u : UnitId) (stk : List DupWork) : Prop :=
  ∀ w, w ∈ stk → checkWorkItem u w = .ok ()

theorem allWorkOk_nil (u : UnitId) : AllWorkOk u [] :=
  fun _ hm => by cases hm

theorem allWorkOk_cons_iff (u : UnitId) (w : DupWork) (rest : List DupWork) :
    AllWorkOk u (w :: rest) ↔ checkWorkItem u w = .ok () ∧ AllWorkOk u rest := by
  constructor
  · intro h
    exact ⟨h w (List.Mem.head rest), fun w' hm => h w' (List.Mem.tail w hm)⟩
  · rintro ⟨hw, hrest⟩ w' hm
    cases hm with
    | head => exact hw
    | tail _ hmr => exact hrest w' hmr

theorem allWorkOk_append_iff (u : UnitId) (s1 s2 : List DupWork) :
    AllWorkOk u (s1 ++ s2) ↔ AllWorkOk u s1 ∧ AllWorkOk u s2 := by
  constructor
  · intro h
    exact ⟨fun w hm => h w (List.mem_append_left s2 hm),
           fun w hm => h w (List.mem_append_right s1 hm)⟩
  · rintro ⟨h1, h2⟩ w hm
    rcases List.mem_append.mp hm with hm1 | hm2
    · exact h1 w hm1
    · exact h2 w hm2

theorem allWorkOk_pushExprs_iff (u : UnitId) (es : List Expr) (lp : Bool) :
    AllWorkOk u (pushExprs es lp) ↔ checkExprList u es lp = .ok () := by
  induction es with
  | nil =>
    simp [pushExprs, checkExprList, allWorkOk_nil]
  | cons e rest ih =>
    simp only [pushExprs, List.map_cons, allWorkOk_cons_iff, checkWorkItem,
               checkExprList, CheckRes.bind_eq_ok_iff]
    constructor
    · rintro ⟨he, hr⟩
      exact ⟨(), he, ih.mp hr⟩
    · rintro ⟨⟨⟩, he, hr⟩
      exact ⟨he, ih.mpr hr⟩

theorem allWorkOk_pushOptExpr_iff (u : UnitId) (oe : Option Expr) (lp : Bool) :
    AllWorkOk u (pushOptExpr oe lp) ↔ checkOptExpr u oe lp = .ok () := by
  cases oe with
  | none => simp [pushOptExpr, checkOptExpr, allWorkOk_nil]
  | some e =>
    simp [pushOptExpr, checkOptExpr, allWorkOk_cons_iff, checkWorkItem, allWorkOk_nil]

theorem allWorkOk_forGenIters_iff (u : UnitId) (gens : List (List BindTarget × Expr)) (lp : Bool) :
    AllWorkOk u (pushExprs (gens.map Prod.snd) lp) ↔ checkForGenIters u gens lp = .ok () := by
  induction gens with
  | nil => simp [pushExprs, checkForGenIters, allWorkOk_nil]
  | cons g rest ih =>
    cases g with
    | mk bs it =>
      simp only [List.map_cons, pushExprs, allWorkOk_cons_iff, checkWorkItem,
                 checkForGenIters, CheckRes.bind_eq_ok_iff]
      constructor
      · rintro ⟨hi, hr⟩
        exact ⟨(), hi, ih.mp hr⟩
      · rintro ⟨⟨⟩, hi, hr⟩
        exact ⟨hi, ih.mpr hr⟩

theorem allWorkOk_stmtChildren_iff (u : UnitId) (st : Stmt) (lp : Bool) :
    AllWorkOk u ((stmtChildExprs st lp).map (fun p => .expr p.1 p.2)) ↔
      checkStmtChildren u st lp = .ok () := by
  cases st with
  | bind _ val =>
    simp [stmtChildExprs, checkStmtChildren, allWorkOk_cons_iff, checkWorkItem, allWorkOk_nil]
  | initial tgt val =>
    cases tgt with
    | typed _ _ =>
      simp only [stmtChildExprs, List.map_cons, List.map_nil, allWorkOk_cons_iff, checkWorkItem,
                 allWorkOk_nil, and_true, checkStmtChildren, CheckRes.bind_eq_ok_iff]
      constructor
      · intro hv; exact ⟨(), hv⟩
      · rintro ⟨⟨⟩, hv⟩; exact hv
    | names _ =>
      simp only [stmtChildExprs, List.map_cons, List.map_nil, allWorkOk_cons_iff, checkWorkItem,
                 allWorkOk_nil, and_true, checkStmtChildren, CheckRes.bind_eq_ok_iff]
      constructor
      · intro hv; exact ⟨(), hv⟩
      · rintro ⟨⟨⟩, hv⟩; exact hv
    | indexed ks =>
      have hmap : (ks.map (fun k => (k, lp))).map (fun p => DupWork.expr p.1 p.2) =
          pushExprs ks lp := by
        induction ks with
        | nil => rfl
        | cons k r ih => simp [pushExprs, ih]
      simp only [stmtChildExprs, List.map_cons, hmap, allWorkOk_cons_iff, checkWorkItem,
                 allWorkOk_pushExprs_iff, checkStmtChildren, CheckRes.bind_eq_ok_iff]
      constructor
      · rintro ⟨hv, hk⟩; exact ⟨(), hv, hk⟩
      · rintro ⟨⟨⟩, hv, hk⟩; exact ⟨hv, hk⟩
    | frameBoundary ks =>
      have hmap : (ks.map (fun k => (k, lp))).map (fun p => DupWork.expr p.1 p.2) =
          pushExprs ks lp := by
        induction ks with
        | nil => rfl
        | cons k r ih => simp [pushExprs, ih]
      simp only [stmtChildExprs, List.map_cons, hmap, allWorkOk_cons_iff, checkWorkItem,
                 allWorkOk_pushExprs_iff, checkStmtChildren, CheckRes.bind_eq_ok_iff]
      constructor
      · rintro ⟨hv, hk⟩; exact ⟨(), hv, hk⟩
      · rintro ⟨⟨⟩, hv, hk⟩; exact ⟨hv, hk⟩
  | indexedDef _ ks val =>
    have hmap : (ks.map (fun k => (k, lp))).map (fun p => DupWork.expr p.1 p.2) =
        pushExprs ks lp := by
      induction ks with
      | nil => rfl
      | cons k r ih => simp [pushExprs, ih]
    simp only [stmtChildExprs, List.map_cons, hmap, allWorkOk_cons_iff, checkWorkItem,
               allWorkOk_pushExprs_iff, checkStmtChildren, CheckRes.bind_eq_ok_iff]
    constructor
    · rintro ⟨hv, hk⟩; exact ⟨(), hv, hk⟩
    · rintro ⟨⟨⟩, hv, hk⟩; exact ⟨hv, hk⟩
  | ackPush _ ks val =>
    have hmap : (ks.map (fun k => (k, lp))).map (fun p => DupWork.expr p.1 p.2) =
        pushExprs ks lp := by
      induction ks with
      | nil => rfl
      | cons k r ih => simp [pushExprs, ih]
    simp only [stmtChildExprs, List.map_cons, hmap, allWorkOk_cons_iff, checkWorkItem,
               allWorkOk_pushExprs_iff, checkStmtChildren, CheckRes.bind_eq_ok_iff]
    constructor
    · rintro ⟨hv, hk⟩; exact ⟨(), hv, hk⟩
    · rintro ⟨⟨⟩, hv, hk⟩; exact ⟨hv, hk⟩
  | emit ks val =>
    have hmap : (ks.map (fun k => (k, lp))).map (fun p => DupWork.expr p.1 p.2) =
        pushExprs ks lp := by
      induction ks with
      | nil => rfl
      | cons k r ih => simp [pushExprs, ih]
    simp only [stmtChildExprs, List.map_cons, hmap, allWorkOk_cons_iff, checkWorkItem,
               allWorkOk_pushExprs_iff, checkStmtChildren, CheckRes.bind_eq_ok_iff]
    constructor
    · rintro ⟨hv, hk⟩; exact ⟨(), hv, hk⟩
    · rintro ⟨⟨⟩, hv, hk⟩; exact ⟨hv, hk⟩
  | exprStmt e =>
    simp [stmtChildExprs, checkStmtChildren, allWorkOk_cons_iff, checkWorkItem, allWorkOk_nil]
  | retStmt es =>
    have hmap : (es.map (fun e => (e, lp))).map (fun p => DupWork.expr p.1 p.2) =
        pushExprs es lp := by
      induction es with
      | nil => rfl
      | cons e r ih => simp [pushExprs, ih]
    simp only [stmtChildExprs, hmap, allWorkOk_pushExprs_iff, checkStmtChildren]
  | nestedFn _ _ defs body =>
    have hmap : (defs.map (fun d => (d, false))).map (fun p => DupWork.expr p.1 p.2) =
        pushExprs defs false := by
      induction defs with
      | nil => rfl
      | cons d r ih => simp [pushExprs, ih]
    simp only [stmtChildExprs, List.map_append, hmap, List.map_cons, List.map_nil,
               allWorkOk_append_iff, allWorkOk_pushExprs_iff, allWorkOk_cons_iff,
               checkWorkItem, allWorkOk_nil, and_true, checkStmtChildren, CheckRes.bind_eq_ok_iff]
    constructor
    · rintro ⟨hd, hb⟩; exact ⟨(), hd, hb⟩
    · rintro ⟨⟨⟩, hd, hb⟩; exact ⟨hd, hb⟩

theorem allWorkOk_pushStmtsChildren_iff (u : UnitId) (stmts : List Stmt) (lp : Bool) :
    AllWorkOk u (pushStmtsChildren stmts lp) ↔ checkStmtChildrenList u stmts lp = .ok () := by
  induction stmts with
  | nil => simp [pushStmtsChildren, checkStmtChildrenList, allWorkOk_nil]
  | cons st rest ih =>
    simp only [pushStmtsChildren, allWorkOk_append_iff, allWorkOk_stmtChildren_iff,
               ih, checkStmtChildrenList, CheckRes.bind_eq_ok_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(), h1, h2⟩
    · rintro ⟨⟨⟩, h1, h2⟩; exact ⟨h1, h2⟩

theorem stepMatchArmsWork_ok_iff (u : UnitId) (arms : List (Pat × Option Expr × Expr)) (lp : Bool) :
    (∃ ws, stepMatchArmsWork u arms lp = .ok ws ∧ AllWorkOk u ws) ↔
      checkMatchArms u arms lp = .ok () := by
  induction arms with
  | nil =>
    simp [stepMatchArmsWork, checkMatchArms, allWorkOk_nil]
  | cons arm rest ih =>
    cases arm with
    | mk p rest2 =>
      cases rest2 with
      | mk gd bd =>
        simp only [stepMatchArmsWork, checkMatchArms, CheckRes.bind_eq_ok_iff]
        constructor
        · rintro ⟨ws, ⟨s', hp, ⟨ws', hrest, hEq⟩⟩, hAll⟩
          cases hEq
          have h1 := (allWorkOk_append_iff u _ _).mp hAll
          have h2 := (allWorkOk_append_iff u _ _).mp h1.1
          have hgd := (allWorkOk_pushOptExpr_iff u gd lp).mp h2.1
          have hbd : checkExpr u bd lp = .ok () := ((allWorkOk_cons_iff u _ _).mp h2.2).1
          have hr := ih.mp ⟨ws', hrest, h1.2⟩
          exact ⟨s', hp, ⟨(), hgd, ⟨(), hbd, hr⟩⟩⟩
        · rintro ⟨s', hp, ⟨⟨⟩, hgd, ⟨⟨⟩, hbd, hr⟩⟩⟩
          rcases ih.mpr hr with ⟨ws', hrest, hAllRest⟩
          refine ⟨pushOptExpr gd lp ++ [.expr bd lp] ++ ws',
                  ⟨s', hp, ⟨ws', hrest, rfl⟩⟩, ?_⟩
          apply (allWorkOk_append_iff u _ _).mpr
          refine ⟨?_, hAllRest⟩
          apply (allWorkOk_append_iff u _ _).mpr
          exact ⟨(allWorkOk_pushOptExpr_iff u gd lp).mpr hgd,
                 (allWorkOk_cons_iff u _ _).mpr ⟨hbd, allWorkOk_nil u⟩⟩

theorem stepElseArmsWork_ok_iff (u : UnitId) (arms : List (Option Pat × Expr)) (lp : Bool) :
    (∃ ws, stepElseArmsWork u arms lp = .ok ws ∧ AllWorkOk u ws) ↔
      checkElseArms u arms lp = .ok () := by
  induction arms with
  | nil =>
    simp [stepElseArmsWork, checkElseArms, allWorkOk_nil]
  | cons arm rest ih =>
    cases arm with
    | mk op bd =>
      cases op with
      | none =>
        simp only [stepElseArmsWork, checkElseArms, CheckRes.bind_eq_ok_iff]
        constructor
        · rintro ⟨ws, ⟨⟨⟩, _, ⟨ws', hrest, hEq⟩⟩, hAll⟩
          cases hEq
          have ⟨hbd, hAllRest⟩ := (allWorkOk_cons_iff u _ _).mp hAll
          exact ⟨(), trivial, ⟨(), hbd, ih.mp ⟨ws', hrest, hAllRest⟩⟩⟩
        · rintro ⟨⟨⟩, _, ⟨⟨⟩, hbd, hr⟩⟩
          rcases ih.mpr hr with ⟨ws', hrest, hAllRest⟩
          exact ⟨.expr bd lp :: ws', ⟨(), trivial, ⟨ws', hrest, rfl⟩⟩,
                 (allWorkOk_cons_iff u _ _).mpr ⟨hbd, hAllRest⟩⟩
      | some p =>
        simp only [stepElseArmsWork, checkElseArms, CheckRes.bind_eq_ok_iff]
        constructor
        · rintro ⟨ws, ⟨⟨⟩, ⟨s', hp, _⟩, ⟨ws', hrest, hEq⟩⟩, hAll⟩
          cases hEq
          have ⟨hbd, hAllRest⟩ := (allWorkOk_cons_iff u _ _).mp hAll
          exact ⟨(), ⟨s', hp, trivial⟩, ⟨(), hbd, ih.mp ⟨ws', hrest, hAllRest⟩⟩⟩
        · rintro ⟨⟨⟩, ⟨s', hp, _⟩, ⟨⟨⟩, hbd, hr⟩⟩
          rcases ih.mpr hr with ⟨ws', hrest, hAllRest⟩
          exact ⟨.expr bd lp :: ws', ⟨(), ⟨s', hp, trivial⟩, ⟨ws', hrest, rfl⟩⟩,
                 (allWorkOk_cons_iff u _ _).mpr ⟨hbd, hAllRest⟩⟩

/-- Exact single-step preservation: `stepWorkItem` succeeds with pushed items all
    valid iff the popped `DupWork` item itself passes `checkWorkItem`. -/
theorem stepWorkItem_ok_iff (u : UnitId) (w : DupWork) :
    (∃ pushed, stepWorkItem u w = .ok pushed ∧ AllWorkOk u pushed) ↔
      checkWorkItem u w = .ok () := by
  cases w with
  | block stmts tail seed lp =>
    simp only [stepWorkItem, checkWorkItem, checkBlock, CheckRes.bind_eq_ok_iff]
    constructor
    · rintro ⟨pushed, ⟨env', henv, hEq⟩, hAll⟩
      cases hEq
      have ⟨hch, ht⟩ := (allWorkOk_append_iff u _ _).mp hAll
      exact ⟨env', henv, ⟨(), (allWorkOk_pushStmtsChildren_iff u stmts lp).mp hch,
                          (allWorkOk_pushOptExpr_iff u tail lp).mp ht⟩⟩
    · rintro ⟨env', henv, ⟨⟨⟩, hch, ht⟩⟩
      refine ⟨pushStmtsChildren stmts lp ++ pushOptExpr tail lp, ⟨env', henv, rfl⟩, ?_⟩
      exact (allWorkOk_append_iff u _ _).mpr
        ⟨(allWorkOk_pushStmtsChildren_iff u stmts lp).mpr hch,
         (allWorkOk_pushOptExpr_iff u tail lp).mpr ht⟩
  | expr e lp =>
    cases e with
    | lit => simp [stepWorkItem, checkWorkItem, checkExpr, allWorkOk_nil]
    | var _ => simp [stepWorkItem, checkWorkItem, checkExpr, allWorkOk_nil]
    | unary op =>
      simp [stepWorkItem, checkWorkItem, checkExpr, allWorkOk_cons_iff, allWorkOk_nil]
    | binary l r =>
      simp only [stepWorkItem, checkWorkItem, checkExpr, CheckRes.bind_eq_ok_iff]
      constructor
      · rintro ⟨_, hEq, hAll⟩
        cases hEq
        have ⟨hl, hr⟩ := (allWorkOk_cons_iff u _ _).mp hAll
        have hr' := ((allWorkOk_cons_iff u _ _).mp hr).1
        exact ⟨(), hl, hr'⟩
      · rintro ⟨⟨⟩, hl, hr⟩
        exact ⟨[.expr l lp, .expr r lp], rfl,
               (allWorkOk_cons_iff u _ _).mpr ⟨hl, (allWorkOk_cons_iff u _ _).mpr ⟨hr, allWorkOk_nil u⟩⟩⟩
    | call fn args =>
      simp only [stepWorkItem, checkWorkItem, checkExpr, CheckRes.bind_eq_ok_iff]
      constructor
      · rintro ⟨_, hEq, hAll⟩
        cases hEq
        have ⟨hf, ha⟩ := (allWorkOk_cons_iff u _ _).mp hAll
        exact ⟨(), hf, (allWorkOk_pushExprs_iff u args lp).mp ha⟩
      · rintro ⟨⟨⟩, hf, ha⟩
        exact ⟨.expr fn lp :: pushExprs args lp, rfl,
               (allWorkOk_cons_iff u _ _).mpr ⟨hf, (allWorkOk_pushExprs_iff u args lp).mpr ha⟩⟩
    | tuple es =>
      simp [stepWorkItem, checkWorkItem, checkExpr, allWorkOk_pushExprs_iff]
    | block stmts tail =>
      simp [stepWorkItem, checkWorkItem, checkExpr_block_eq, allWorkOk_cons_iff, allWorkOk_nil]
    | loopExpr sv body =>
      cases body with
      | block stmts tail =>
        simp [stepWorkItem, checkWorkItem, checkExpr_loop_block_eq, allWorkOk_cons_iff, allWorkOk_nil]
      | lit => simp [stepWorkItem, checkWorkItem, checkExpr, allWorkOk_cons_iff, allWorkOk_nil]
      | var _ => simp [stepWorkItem, checkWorkItem, checkExpr, allWorkOk_cons_iff, allWorkOk_nil]
      | unary _ => simp [stepWorkItem, checkWorkItem, checkExpr, allWorkOk_cons_iff, allWorkOk_nil]
      | binary _ _ => simp [stepWorkItem, checkWorkItem, checkExpr, allWorkOk_cons_iff, allWorkOk_nil]
      | call _ _ => simp [stepWorkItem, checkWorkItem, checkExpr, allWorkOk_cons_iff, allWorkOk_nil]
      | tuple _ => simp [stepWorkItem, checkWorkItem, checkExpr, allWorkOk_cons_iff, allWorkOk_nil]
      | loopExpr _ _ => simp [stepWorkItem, checkWorkItem, checkExpr, allWorkOk_cons_iff, allWorkOk_nil]
      | forExpr _ _ _ => simp [stepWorkItem, checkWorkItem, checkExpr, allWorkOk_cons_iff, allWorkOk_nil]
      | lambda _ _ _ => simp [stepWorkItem, checkWorkItem, checkExpr, allWorkOk_cons_iff, allWorkOk_nil]
      | ifExpr _ _ _ => simp [stepWorkItem, checkWorkItem, checkExpr, allWorkOk_cons_iff, allWorkOk_nil]
      | matchExpr _ _ => simp [stepWorkItem, checkWorkItem, checkExpr, allWorkOk_cons_iff, allWorkOk_nil]
      | elseExpr _ _ => simp [stepWorkItem, checkWorkItem, checkExpr, allWorkOk_cons_iff, allWorkOk_nil]
    | forExpr gens guard body =>
      simp only [stepWorkItem, checkWorkItem, checkExpr, CheckRes.bind_eq_ok_iff]
      constructor
      · rintro ⟨pushed, ⟨⟨⟩, hfg, hEq⟩, hAll⟩
        cases hEq
        have h1 := (allWorkOk_append_iff u _ _).mp hAll
        have h2 := (allWorkOk_append_iff u _ _).mp h1.1
        have hi := (allWorkOk_forGenIters_iff u gens lp).mp h2.1
        have hg := (allWorkOk_pushOptExpr_iff u guard lp).mp h2.2
        have hb : checkExpr u body lp = .ok () := ((allWorkOk_cons_iff u _ _).mp h1.2).1
        exact ⟨(), hfg, ⟨(), hi, ⟨(), hg, hb⟩⟩⟩
      · rintro ⟨⟨⟩, hfg, ⟨⟨⟩, hi, ⟨⟨⟩, hg, hb⟩⟩⟩
        refine ⟨pushExprs (gens.map Prod.snd) lp ++ pushOptExpr guard lp ++ [.expr body lp],
                ⟨(), hfg, rfl⟩, ?_⟩
        apply (allWorkOk_append_iff u _ _).mpr
        refine ⟨?_, (allWorkOk_cons_iff u _ _).mpr ⟨hb, allWorkOk_nil u⟩⟩
        apply (allWorkOk_append_iff u _ _).mpr
        exact ⟨(allWorkOk_forGenIters_iff u gens lp).mpr hi,
               (allWorkOk_pushOptExpr_iff u guard lp).mpr hg⟩
    | lambda ps defs body =>
      simp only [stepWorkItem, checkWorkItem, checkExpr, CheckRes.bind_eq_ok_iff]
      constructor
      · rintro ⟨pushed, ⟨⟨⟩, hp, hEq⟩, hAll⟩
        cases hEq
        have h1 := (allWorkOk_append_iff u _ _).mp hAll
        have hd := (allWorkOk_pushExprs_iff u defs false).mp h1.1
        have hb : checkExpr u body false = .ok () := ((allWorkOk_cons_iff u _ _).mp h1.2).1
        exact ⟨(), hp, ⟨(), hd, hb⟩⟩
      · rintro ⟨⟨⟩, hp, ⟨⟨⟩, hd, hb⟩⟩
        refine ⟨pushExprs defs false ++ [.expr body false], ⟨(), hp, rfl⟩, ?_⟩
        exact (allWorkOk_append_iff u _ _).mpr
          ⟨(allWorkOk_pushExprs_iff u defs false).mpr hd,
           (allWorkOk_cons_iff u _ _).mpr ⟨hb, allWorkOk_nil u⟩⟩
    | ifExpr c t el =>
      simp only [stepWorkItem, checkWorkItem, checkExpr, CheckRes.bind_eq_ok_iff]
      constructor
      · rintro ⟨pushed, hEq, hAll⟩
        cases hEq
        have h1 := (allWorkOk_append_iff u _ _).mp hAll
        have hc := ((allWorkOk_cons_iff u _ _).mp h1.1).1
        have ht := ((allWorkOk_cons_iff u _ _).mp ((allWorkOk_cons_iff u _ _).mp h1.1).2).1
        have hel := (allWorkOk_pushOptExpr_iff u el lp).mp h1.2
        exact ⟨(), hc, ⟨(), ht, hel⟩⟩
      · rintro ⟨⟨⟩, hc, ⟨⟨⟩, ht, hel⟩⟩
        refine ⟨[.expr c lp, .expr t lp] ++ pushOptExpr el lp, rfl, ?_⟩
        apply (allWorkOk_append_iff u _ _).mpr
        exact ⟨(allWorkOk_cons_iff u _ _).mpr ⟨hc, (allWorkOk_cons_iff u _ _).mpr ⟨ht, allWorkOk_nil u⟩⟩,
               (allWorkOk_pushOptExpr_iff u el lp).mpr hel⟩
    | matchExpr scr arms =>
      simp only [stepWorkItem, checkWorkItem, checkExpr, CheckRes.bind_eq_ok_iff]
      constructor
      · rintro ⟨pushed, ⟨ws, hma, hEq⟩, hAll⟩
        cases hEq
        have ⟨hs, hws⟩ := (allWorkOk_cons_iff u _ _).mp hAll
        exact ⟨(), hs, (stepMatchArmsWork_ok_iff u arms lp).mp ⟨ws, hma, hws⟩⟩
      · rintro ⟨⟨⟩, hs, hma⟩
        rcases (stepMatchArmsWork_ok_iff u arms lp).mpr hma with ⟨ws, hstep, hws⟩
        exact ⟨.expr scr lp :: ws, ⟨ws, hstep, rfl⟩, (allWorkOk_cons_iff u _ _).mpr ⟨hs, hws⟩⟩
    | elseExpr base arms =>
      simp only [stepWorkItem, checkWorkItem, checkExpr, CheckRes.bind_eq_ok_iff]
      constructor
      · rintro ⟨pushed, ⟨ws, hea, hEq⟩, hAll⟩
        cases hEq
        have ⟨hb, hws⟩ := (allWorkOk_cons_iff u _ _).mp hAll
        exact ⟨(), hb, (stepElseArmsWork_ok_iff u arms lp).mp ⟨ws, hea, hws⟩⟩
      · rintro ⟨⟨⟩, hb, hea⟩
        rcases (stepElseArmsWork_ok_iff u arms lp).mpr hea with ⟨ws, hstep, hws⟩
        exact ⟨.expr base lp :: ws, ⟨ws, hstep, rfl⟩, (allWorkOk_cons_iff u _ _).mpr ⟨hb, hws⟩⟩

/-- Soundness of the explicit stack worklist machine (for ANY fuel):
    if `runWorklist u fuel stk = .ok ()`, then every work item in `stk` is valid. -/
theorem runWorklist_sound (u : UnitId) (fuel : Nat) (stk : List DupWork)
    (h : runWorklist u fuel stk = .ok ()) :
    AllWorkOk u stk := by
  induction fuel generalizing stk with
  | zero =>
    cases stk with
    | nil => exact allWorkOk_nil u
    | cons _ _ => simp [runWorklist] at h
  | succ f ih =>
    cases stk with
    | nil => exact allWorkOk_nil u
    | cons w rest =>
      simp only [runWorklist] at h
      rcases (CheckRes.bind_eq_ok_iff _ _ _).mp h with ⟨pushed, hstep, hrun⟩
      have hAll := ih (pushed ++ rest) hrun
      have ⟨hPushed, hRest⟩ := (allWorkOk_append_iff u pushed rest).mp hAll
      have hw := (stepWorkItem_ok_iff u w).mp ⟨pushed, hstep, hPushed⟩
      exact (allWorkOk_cons_iff u w rest).mpr ⟨hw, hRest⟩

/-- Contrapositive (No Dropped Subexpressions / Fail-Closed Worklist Completeness):
    if ANY work item in `stk` has a duplicate binding (so `checkWorkItem u w ≠ .ok ()`),
    then `runWorklist u fuel stk` can NEVER return `.ok ()` for ANY fuel. -/
theorem runWorklist_never_accepts_invalid (u : UnitId) (fuel : Nat)
    (stk : List DupWork) (w : DupWork) (hm : w ∈ stk)
    (hbad : checkWorkItem u w ≠ .ok ()) :
    runWorklist u fuel stk ≠ .ok () := by
  intro hok
  exact hbad (runWorklist_sound u fuel stk hok w hm)

/-! ============================================================================
    SECTION 6: TOP-LEVEL DECLARATIONS, UNIT & MULTI-MODULE WORKSPACE LIFTING
    ============================================================================ -/

/-- Top-level declaration AST mirroring `check_top_decl` & `unwrap_decl` in
    `zed/selfhost/stage1_driver/static_dup_bind.zed`. -/
inductive TopDecl where
  | fnDecl        (name : SymId) (params : List IdentSpec) (defaults : List Expr) (body : Expr)
  | methodDecl    (recv name : SymId) (params : List IdentSpec) (defaults : List Expr) (body : Expr)
  | bindDecl      (val : Expr)
  | indexedDecl   (name : SymId) (keys : List Expr) (val : Expr)
  | structDecl    (name : SymId) (fieldDefaults : List Expr)
  | lawDecl       (name : SymId) (body : Expr) (proofExpr : Option Expr)
  | proofDecl     (body : Expr)
  | pushDecl      (keys : List Expr) (val : Expr)
  | exprDecl      (e : Expr)
  | annotatedDecl (inner : TopDecl)
  deriving Repr

/-- Strips arbitrary outer `#annotated` wrappers, mirroring `unwrap_decl`. -/
def unwrapDecl : TopDecl → TopDecl
  | .annotatedDecl inner => unwrapDecl inner
  | d => d

theorem unwrapDecl_idempotent (d : TopDecl) :
    unwrapDecl (unwrapDecl d) = unwrapDecl d := by
  induction d with
  | annotatedDecl inner ih => exact ih
  | _ => rfl

/-- Mirrors `static_dup_bind.check_top_decl`. -/
def checkTopDecl (u : UnitId) (raw : TopDecl) : CheckRes Unit :=
  match unwrapDecl raw with
  | .fnDecl _ ps defs body =>
    CheckRes.bind (checkParamDups u ps) (fun _ =>
      CheckRes.bind (checkExprList u defs false) (fun _ => checkExpr u body false))
  | .methodDecl _ _ ps defs body =>
    CheckRes.bind (checkParamDups u ps) (fun _ =>
      CheckRes.bind (checkExprList u defs false) (fun _ => checkExpr u body false))
  | .bindDecl val => checkExpr u val false
  | .indexedDecl _ ks val =>
    CheckRes.bind (checkExprList u ks false) (fun _ => checkExpr u val false)
  | .structDecl _ fdefs => checkExprList u fdefs false
  | .lawDecl _ body prf =>
    CheckRes.bind (checkExpr u body false) (fun _ => checkOptExpr u prf false)
  | .proofDecl body => checkExpr u body false
  | .pushDecl ks val =>
    CheckRes.bind (checkExprList u ks false) (fun _ => checkExpr u val false)
  | .exprDecl e => checkExpr u e false
  | .annotatedDecl _ => .ok ()

/-- Mirrors `static_dup_bind.check_unit_dup_bindings`. -/
def checkUnitDupBindings (u : UnitId) (decls : List TopDecl) : CheckRes Unit :=
  match decls with
  | [] => .ok ()
  | d :: rest =>
    CheckRes.bind (checkTopDecl u d) (fun _ => checkUnitDupBindings u rest)

theorem checkUnitDupBindings_ok_iff (u : UnitId) (decls : List TopDecl) :
    checkUnitDupBindings u decls = .ok () ↔ ∀ d, d ∈ decls → checkTopDecl u d = .ok () := by
  induction decls with
  | nil =>
    simp [checkUnitDupBindings]
  | cons d rest ih =>
    simp only [checkUnitDupBindings, CheckRes.bind_eq_ok_iff]
    constructor
    · rintro ⟨⟨⟩, hd, hr⟩ d' hm
      cases hm with
      | head => exact hd
      | tail _ hmr => exact ih.mp hr d' hmr
    · intro h
      exact ⟨(), h d (List.Mem.head rest), ih.mpr (fun d' hm => h d' (List.Mem.tail d hm))⟩

/-- Parsed module unit inside `WorkspaceEnv`, carrying its top-level AST
    declarations plus abstract semantic summaries checked by Stage 2-4 of the
    unified static gate (`compiler_static_gate.zed`). -/
structure ParsedUnit where
  uid              : UnitId
  topDecls         : List TopDecl
  coreStaticErr    : Option CompileErr
  taintPureErr     : Option CompileErr
  unhandledDivErr  : Option CompileErr
  importedRangeErr : Option CompileErr
  deriving Repr

/-- Topologically ordered multi-module workspace mirroring `WorkspaceEnv`. -/
structure WorkspaceEnv where
  units : List ParsedUnit
  deriving Repr

/-- Mirrors `static_dup_bind.check_workspace_dup_bindings(ws)`. -/
def checkWorkspaceDupBindings (ws : WorkspaceEnv) : CheckRes Unit :=
  go ws.units
where
  go : List ParsedUnit → CheckRes Unit
    | [] => .ok ()
    | u :: rest =>
      CheckRes.bind (checkUnitDupBindings u.uid u.topDecls) (fun _ => go rest)

theorem checkWorkspaceDupBindings_go_ok_iff (us : List ParsedUnit) :
    checkWorkspaceDupBindings.go us = .ok () ↔
      ∀ u, u ∈ us → checkUnitDupBindings u.uid u.topDecls = .ok () := by
  induction us with
  | nil => simp [checkWorkspaceDupBindings.go]
  | cons u rest ih =>
    simp only [checkWorkspaceDupBindings.go, CheckRes.bind_eq_ok_iff]
    constructor
    · rintro ⟨⟨⟩, hu, hr⟩ u' hm
      cases hm with
      | head => exact hu
      | tail _ hmr => exact ih.mp hr u' hmr
    · intro h
      exact ⟨(), h u (List.Mem.head rest), ih.mpr (fun u' hm => h u' (List.Mem.tail u hm))⟩

/-- Biconditional workspace S7 soundness & completeness:
    `checkWorkspaceDupBindings ws = .ok ()` iff EVERY unit in `ws.units`
    (entry AND all transitive imported dependencies) has zero duplicate
    same-scope bindings. -/
theorem checkWorkspaceDupBindings_ok_iff (ws : WorkspaceEnv) :
    checkWorkspaceDupBindings ws = .ok () ↔
      ∀ u, u ∈ ws.units → ∀ d, d ∈ u.topDecls → checkTopDecl u.uid d = .ok () := by
  rw [checkWorkspaceDupBindings, checkWorkspaceDupBindings_go_ok_iff]
  constructor
  · intro h u hu d hd
    exact (checkUnitDupBindings_ok_iff u.uid u.topDecls).mp (h u hu) d hd
  · intro h u hu
    exact (checkUnitDupBindings_ok_iff u.uid u.topDecls).mpr (h u hu)

/-- Dependency fault non-masking: if ANY imported dependency `dep ∈ ws.units`
    contains a declaration `d` that fails `checkTopDecl`, then
    `checkWorkspaceDupBindings ws` MUST fail (even if the entry module is clean). -/
theorem checkWorkspaceDupBindings_rejects_dep_fault (ws : WorkspaceEnv)
    (dep : ParsedUnit) (hdep : dep ∈ ws.units)
    (d : TopDecl) (hd : d ∈ dep.topDecls) (e : CompileErr)
    (hbad : checkTopDecl dep.uid d = .err e) :
    ∃ e', checkWorkspaceDupBindings ws = .err e' := by
  cases h : checkWorkspaceDupBindings ws with
  | err e' => exact ⟨e', rfl⟩
  | ok _ =>
    have hok := (checkWorkspaceDupBindings_ok_iff ws).mp h dep hdep d hd
    rw [hbad] at hok
    cases hok

/-! ============================================================================
    SECTION 7: S12 UNIFIED 4-STAGE FAIL-CLOSED STATIC GATE (`compiler_static_gate`)
    ============================================================================ -/

/-- Stage 2 per-unit core + taint/pure/cryptosafe/shape check, mirroring
    `run_workspace_static_checks_ws` in `zed/selfhost/stage1_driver/static_taint_pure_ws.zed`
    iterating over `ws.units` in dependency-first topological order. -/
def runWorkspaceStaticChecksWs (ws : WorkspaceEnv) : CheckRes Unit :=
  go ws.units
where
  go : List ParsedUnit → CheckRes Unit
    | [] => .ok ()
    | u :: rest =>
      match u.coreStaticErr with
      | some e => .err e
      | none =>
        match u.taintPureErr with
        | some e => .err e
        | none => go rest

/-- Stage 3 workspace-wide unhandled `div`/`mod` check, mirroring
    `check_workspace_unhandled_div_mod` in `s5_div_check.zed`. -/
def checkWorkspaceUnhandledDivMod (ws : WorkspaceEnv) : CheckRes Unit :=
  go ws.units
where
  go : List ParsedUnit → CheckRes Unit
    | [] => .ok ()
    | u :: rest =>
      match u.unhandledDivErr with
      | some e => .err e
      | none => go rest

/-- Stage 4 workspace-wide imported range check, mirroring
    `run_workspace_imported_range_checks` in `static_ws_ranges.zed`. -/
def runWorkspaceImportedRangeChecks (ws : WorkspaceEnv) : CheckRes Unit :=
  go ws.units
where
  go : List ParsedUnit → CheckRes Unit
    | [] => .ok ()
    | u :: rest =>
      match u.importedRangeErr with
      | some e => .err e
      | none => go rest

/-- Unified 4-stage fail-closed static-check gate mirroring
    `run_workspace_static_checks(ws)` in
    `zed/selfhost/stage1_driver/compiler_static_gate.zed`:
      1. `checkWorkspaceDupBindings ws`      (S7: `E_RES_DUPLICATE`)
      2. `runWorkspaceStaticChecksWs ws`     (taint/pure/shape/crypto/units/caps)
      3. `checkWorkspaceUnhandledDivMod ws`  (S5: `E_UNHANDLED_DIV_MOD`)
      4. `runWorkspaceImportedRangeChecks ws` (S61: `E_IMPORTED_RANGE_VIOLATION`). -/
def runWorkspaceStaticChecks (ws : WorkspaceEnv) : CheckRes Unit :=
  CheckRes.bind (checkWorkspaceDupBindings ws) (fun _ =>
    CheckRes.bind (runWorkspaceStaticChecksWs ws) (fun _ =>
      CheckRes.bind (checkWorkspaceUnhandledDivMod ws) (fun _ =>
        runWorkspaceImportedRangeChecks ws)))

/-- Declarative static-gate acceptance predicate: all 4 static stages succeed
    on every unit in `ws.units`. -/
def StaticGateAccepted (ws : WorkspaceEnv) : Prop :=
  (∀ u, u ∈ ws.units → ∀ d, d ∈ u.topDecls → checkTopDecl u.uid d = .ok ()) ∧
  (∀ u, u ∈ ws.units → u.coreStaticErr = none ∧ u.taintPureErr = none) ∧
  (∀ u, u ∈ ws.units → u.unhandledDivErr = none) ∧
  (∀ u, u ∈ ws.units → u.importedRangeErr = none)

theorem runWorkspaceStaticChecksWs_go_ok_iff (us : List ParsedUnit) :
    runWorkspaceStaticChecksWs.go us = .ok () ↔
      ∀ u, u ∈ us → u.coreStaticErr = none ∧ u.taintPureErr = none := by
  induction us with
  | nil => simp [runWorkspaceStaticChecksWs.go]
  | cons u rest ih =>
    simp only [runWorkspaceStaticChecksWs.go]
    cases hc : u.coreStaticErr with
    | some e =>
      constructor
      · intro h; cases h
      · intro h; have h1 := (h u (List.Mem.head rest)).1; rw [hc] at h1; cases h1
    | none =>
      cases ht : u.taintPureErr with
      | some e =>
        constructor
        · intro h; cases h
        · intro h; have h2 := (h u (List.Mem.head rest)).2; rw [ht] at h2; cases h2
      | none =>
        constructor
        · intro h u' hm
          cases hm with
          | head => exact ⟨hc, ht⟩
          | tail _ hmr => exact ih.mp h u' hmr
        · intro h
          exact ih.mpr (fun u' hm => h u' (List.Mem.tail u hm))

theorem checkWorkspaceUnhandledDivMod_go_ok_iff (us : List ParsedUnit) :
    checkWorkspaceUnhandledDivMod.go us = .ok () ↔
      ∀ u, u ∈ us → u.unhandledDivErr = none := by
  induction us with
  | nil => simp [checkWorkspaceUnhandledDivMod.go]
  | cons u rest ih =>
    simp only [checkWorkspaceUnhandledDivMod.go]
    cases hd : u.unhandledDivErr with
    | some e =>
      constructor
      · intro h; cases h
      · intro h; have h1 := h u (List.Mem.head rest); rw [hd] at h1; cases h1
    | none =>
      constructor
      · intro h u' hm
        cases hm with
        | head => exact hd
        | tail _ hmr => exact ih.mp h u' hmr
      · intro h
        exact ih.mpr (fun u' hm => h u' (List.Mem.tail u hm))

theorem runWorkspaceImportedRangeChecks_go_ok_iff (us : List ParsedUnit) :
    runWorkspaceImportedRangeChecks.go us = .ok () ↔
      ∀ u, u ∈ us → u.importedRangeErr = none := by
  induction us with
  | nil => simp [runWorkspaceImportedRangeChecks.go]
  | cons u rest ih =>
    simp only [runWorkspaceImportedRangeChecks.go]
    cases hr : u.importedRangeErr with
    | some e =>
      constructor
      · intro h; cases h
      · intro h; have h1 := h u (List.Mem.head rest); rw [hr] at h1; cases h1
    | none =>
      constructor
      · intro h u' hm
        cases hm with
        | head => exact hr
        | tail _ hmr => exact ih.mp h u' hmr
      · intro h
        exact ih.mpr (fun u' hm => h u' (List.Mem.tail u hm))

/-- Biconditional soundness & completeness of the unified 4-stage static gate:
    `runWorkspaceStaticChecks ws = .ok () ↔ StaticGateAccepted ws`. -/
theorem runWorkspaceStaticChecks_ok_iff (ws : WorkspaceEnv) :
    runWorkspaceStaticChecks ws = .ok () ↔ StaticGateAccepted ws := by
  simp only [runWorkspaceStaticChecks, StaticGateAccepted, CheckRes.bind_eq_ok_iff]
  constructor
  · rintro ⟨⟨⟩, h1, ⟨⟨⟩, h2, ⟨⟨⟩, h3, h4⟩⟩⟩
    exact ⟨(checkWorkspaceDupBindings_ok_iff ws).mp h1,
           (runWorkspaceStaticChecksWs_go_ok_iff ws.units).mp h2,
           (checkWorkspaceUnhandledDivMod_go_ok_iff ws.units).mp h3,
           (runWorkspaceImportedRangeChecks_go_ok_iff ws.units).mp h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(), (checkWorkspaceDupBindings_ok_iff ws).mpr h1,
           ⟨(), (runWorkspaceStaticChecksWs_go_ok_iff ws.units).mpr h2,
            ⟨(), (checkWorkspaceUnhandledDivMod_go_ok_iff ws.units).mpr h3,
             (runWorkspaceImportedRangeChecks_go_ok_iff ws.units).mpr h4⟩⟩⟩

/-- Fail-closed stage precedence: if Stage 1 (`checkWorkspaceDupBindings`) fails,
    `runWorkspaceStaticChecks` short-circuits immediately with that exact error. -/
theorem runWorkspaceStaticChecks_stage1_shortcircuit (ws : WorkspaceEnv) (e : CompileErr)
    (h1 : checkWorkspaceDupBindings ws = .err e) :
    runWorkspaceStaticChecks ws = .err e := by
  simp [runWorkspaceStaticChecks, h1, CheckRes.bind]

theorem runWorkspaceStaticChecks_stage2_shortcircuit (ws : WorkspaceEnv) (e : CompileErr)
    (h1 : checkWorkspaceDupBindings ws = .ok ())
    (h2 : runWorkspaceStaticChecksWs ws = .err e) :
    runWorkspaceStaticChecks ws = .err e := by
  simp [runWorkspaceStaticChecks, h1, h2, CheckRes.bind]

theorem runWorkspaceStaticChecks_stage3_shortcircuit (ws : WorkspaceEnv) (e : CompileErr)
    (h1 : checkWorkspaceDupBindings ws = .ok ())
    (h2 : runWorkspaceStaticChecksWs ws = .ok ())
    (h3 : checkWorkspaceUnhandledDivMod ws = .err e) :
    runWorkspaceStaticChecks ws = .err e := by
  simp [runWorkspaceStaticChecks, h1, h2, h3, CheckRes.bind]

theorem runWorkspaceStaticChecks_stage4_shortcircuit (ws : WorkspaceEnv) (e : CompileErr)
    (h1 : checkWorkspaceDupBindings ws = .ok ())
    (h2 : runWorkspaceStaticChecksWs ws = .ok ())
    (h3 : checkWorkspaceUnhandledDivMod ws = .ok ())
    (h4 : runWorkspaceImportedRangeChecks ws = .err e) :
    runWorkspaceStaticChecks ws = .err e := by
  simp [runWorkspaceStaticChecks, h1, h2, h3, h4, CheckRes.bind]

/-! ============================================================================
    SECTION 8: COMPLETE CODEGEN & CHECK ENTRYPOINT MATRIX & TRACE NON-BYPASSABILITY
    ============================================================================ -/

/-- All four backend codegen targets routed through `compile_workspace_target`
    in `zed/selfhost/stage1_driver/compiler.zed` and `compile_for_arch` in `main.zed`. -/
inductive TargetMode where
  | x64Elf64     -- mode = 0: `compile_workspace_to_elf64_obj`
  | arm64Elf64   -- mode = 1: `compile_workspace_to_arm64_elf64_obj`
  | wasm32Wasi   -- mode = 2: `compile_workspace_to_wasm32_wasi`
  | riscv64Elf64 -- mode = 3: `compile_workspace_to_riscv64_elf64_obj`
  deriving DecidableEq, Repr

/-- Every public Stage 1 compiler & CLI entrypoint that consumes a workspace or
    single source module (`compiler.zed` + `main.zed`). -/
inductive CompilerEntrypoint where
  | compileWorkspace (mode : TargetMode)
  | compileSource    (mode : TargetMode)
  | checkWorkspaceWithWarnings
  | checkWorkspace
  | checkSourceWithWarnings
  | checkSource
  | benchCompileWorkspaceElfLen
  | benchCompileSourceElfLen
  | cliCheck
  | cliEmitObj       (mode : TargetMode)
  | cliBuild         (mode : TargetMode)
  | cliRun
  deriving DecidableEq, Repr

/-- Explicit pipeline execution trace witnessing exactly which compiler phases
    executed before returning. This makes non-bypassability an explicit
    observable property rather than an implicit assumption. -/
structure PipelineTrace where
  buildEnvRan    : Bool
  staticGateRan  : Bool
  loweringRan    : Bool
  optRan         : Bool
  backendEmitRan : Bool
  deriving DecidableEq, Repr

/-- Observable artifact produced on successful compilation or checking. -/
inductive OutputArtifact where
  | elf64Obj     (mode : TargetMode) (byteLen : Nat)
  | wasm32Module (byteLen : Nat)
  | checkSummary (unitCount : Nat) (warnCount : Nat)
  | benchLen     (byteLen : Nat)
  deriving DecidableEq, Repr

/-- Outcome of invoking any compiler entrypoint: exact `CheckRes` paired with
    its `PipelineTrace`. -/
structure RunOutcome where
  res   : CheckRes OutputArtifact
  trace : PipelineTrace
  deriving DecidableEq, Repr

/-- Abstract workspace input: either `build_workspace_env` fails (parse error or
    import cycle) or yields a parsed `WorkspaceEnv` plus abstract lowering/emit
    outcomes (used ONLY if the static gate succeeds). -/
structure WorkspaceInput where
  envRes    : CheckRes WorkspaceEnv
  lowerErr  : Option CompileErr
  emitErr   : TargetMode → Option CompileErr
  warnCount : Nat

/-- Helper constructing a single-module `WorkspaceInput` (`Map().set("__main", src)`). -/
def singletonInput (u : ParsedUnit) (lowerErr : Option CompileErr := none)
    (emitErr : TargetMode → Option CompileErr := fun _ => none)
    (warnCount : Nat := 0) : WorkspaceInput :=
  { envRes := .ok { units := [u] }
  , lowerErr := lowerErr
  , emitErr := emitErr
  , warnCount := warnCount }

/-- Helper executing the unified `compile_workspace_target(sources, entry, mode)`
    pipeline from `compiler.zed` lines 305-325, recording its exact `PipelineTrace`. -/
def execCompileWorkspaceTarget (inp : WorkspaceInput) (mode : TargetMode) : RunOutcome :=
  match inp.envRes with
  | .err e =>
    { res := .err e
    , trace := { buildEnvRan := true, staticGateRan := false,
                 loweringRan := false, optRan := false, backendEmitRan := false } }
  | .ok ws =>
    match runWorkspaceStaticChecks ws with
    | .err e =>
      { res := .err e
      , trace := { buildEnvRan := true, staticGateRan := true,
                   loweringRan := false, optRan := false, backendEmitRan := false } }
    | .ok () =>
      match inp.lowerErr with
      | some e =>
        { res := .err e
        , trace := { buildEnvRan := true, staticGateRan := true,
                     loweringRan := true, optRan := false, backendEmitRan := false } }
      | none =>
        match inp.emitErr mode with
        | some e =>
          { res := .err e
          , trace := { buildEnvRan := true, staticGateRan := true,
                       loweringRan := true, optRan := true, backendEmitRan := true } }
        | none =>
          let art :=
            match mode with
            | .wasm32Wasi => OutputArtifact.wasm32Module 512
            | m => OutputArtifact.elf64Obj m 512
          { res := .ok art
          , trace := { buildEnvRan := true, staticGateRan := true,
                       loweringRan := true, optRan := true, backendEmitRan := true } }

/-- Helper executing `check_workspace_with_warnings` (`compiler.zed` lines 405-421). -/
def execCheckWorkspace (inp : WorkspaceInput) (includeWarns : Bool) : RunOutcome :=
  match inp.envRes with
  | .err e =>
    { res := .err e
    , trace := { buildEnvRan := true, staticGateRan := false,
                 loweringRan := false, optRan := false, backendEmitRan := false } }
  | .ok ws =>
    match runWorkspaceStaticChecks ws with
    | .err e =>
      { res := .err e
      , trace := { buildEnvRan := true, staticGateRan := true,
                   loweringRan := false, optRan := false, backendEmitRan := false } }
    | .ok () =>
      match inp.lowerErr with
      | some e =>
        { res := .err e
        , trace := { buildEnvRan := true, staticGateRan := true,
                     loweringRan := true, optRan := false, backendEmitRan := false } }
      | none =>
        let wc := if includeWarns then inp.warnCount else 0
        { res := .ok (.checkSummary ws.units.length wc)
        , trace := { buildEnvRan := true, staticGateRan := true,
                     loweringRan := true, optRan := false, backendEmitRan := false } }

/-- Unified dispatcher modeling ALL 12 entrypoint families across `compiler.zed`
    and `main.zed`. -/
def runEntrypoint (ep : CompilerEntrypoint) (inp : WorkspaceInput) : RunOutcome :=
  match ep with
  | .compileWorkspace m => execCompileWorkspaceTarget inp m
  | .compileSource m => execCompileWorkspaceTarget inp m
  | .checkWorkspaceWithWarnings => execCheckWorkspace inp true
  | .checkWorkspace => execCheckWorkspace inp false
  | .checkSourceWithWarnings => execCheckWorkspace inp true
  | .checkSource => execCheckWorkspace inp false
  | .benchCompileWorkspaceElfLen =>
    let out := execCompileWorkspaceTarget inp .x64Elf64
    match out.res with
    | .err e => { res := .err e, trace := out.trace }
    | .ok _ => { res := .ok (.benchLen 512), trace := out.trace }
  | .benchCompileSourceElfLen =>
    let out := execCompileWorkspaceTarget inp .x64Elf64
    match out.res with
    | .err e => { res := .err e, trace := out.trace }
    | .ok _ => { res := .ok (.benchLen 512), trace := out.trace }
  | .cliCheck => execCheckWorkspace inp true
  | .cliEmitObj m => execCompileWorkspaceTarget inp m
  | .cliBuild m => execCompileWorkspaceTarget inp m
  | .cliRun => execCheckWorkspace inp false

/-! ### Master S12 Unified Static-Gate Completeness Theorems -/

/-- On ANY static-gate failure `runWorkspaceStaticChecks ws = .err e`,
    `execCompileWorkspaceTarget` for EVERY `TargetMode` returns `.err e`
    with `staticGateRan = true`, `loweringRan = false`, `optRan = false`,
    and `backendEmitRan = false`. -/
theorem execCompileWorkspaceTarget_blocks_on_gate_err
    (inp : WorkspaceInput) (ws : WorkspaceEnv) (mode : TargetMode) (e : CompileErr)
    (henv : inp.envRes = .ok ws)
    (hgate : runWorkspaceStaticChecks ws = .err e) :
    execCompileWorkspaceTarget inp mode =
      { res := .err e
      , trace := { buildEnvRan := true, staticGateRan := true,
                   loweringRan := false, optRan := false, backendEmitRan := false } } := by
  simp [execCompileWorkspaceTarget, henv, hgate]

theorem execCheckWorkspace_blocks_on_gate_err
    (inp : WorkspaceInput) (ws : WorkspaceEnv) (w : Bool) (e : CompileErr)
    (henv : inp.envRes = .ok ws)
    (hgate : runWorkspaceStaticChecks ws = .err e) :
    execCheckWorkspace inp w =
      { res := .err e
      , trace := { buildEnvRan := true, staticGateRan := true,
                   loweringRan := false, optRan := false, backendEmitRan := false } } := by
  simp [execCheckWorkspace, henv, hgate]

/-- MASTER S12 THEOREM (Unified Static-Gate Completeness Across ALL Entrypoints):
    For EVERY `ep : CompilerEntrypoint` (`compileWorkspace`/`compileSource`/
    `cliEmitObj`/`cliBuild` across all 4 targets x64/ARM64/Wasm32/RV64,
    `checkWorkspace*`/`checkSource*`/`cliCheck`/`cliRun`, and benchmark wrappers),
    if `runWorkspaceStaticChecks ws = .err e`, then:
      1. `(runEntrypoint ep inp).res = .err e` (exact diagnostic preservation),
      2. `(runEntrypoint ep inp).trace.staticGateRan = true`,
      3. `(runEntrypoint ep inp).trace.loweringRan = false`,
      4. `(runEntrypoint ep inp).trace.optRan = false`,
      5. `(runEntrypoint ep inp).trace.backendEmitRan = false`. -/
theorem all_entrypoints_gate_before_lowering
    (ep : CompilerEntrypoint) (inp : WorkspaceInput) (ws : WorkspaceEnv) (e : CompileErr)
    (henv : inp.envRes = .ok ws)
    (hgate : runWorkspaceStaticChecks ws = .err e) :
    (runEntrypoint ep inp).res = .err e ∧
    (runEntrypoint ep inp).trace.staticGateRan = true ∧
    (runEntrypoint ep inp).trace.loweringRan = false ∧
    (runEntrypoint ep inp).trace.optRan = false ∧
    (runEntrypoint ep inp).trace.backendEmitRan = false := by
  cases ep with
  | compileWorkspace m =>
    rw [runEntrypoint, execCompileWorkspaceTarget_blocks_on_gate_err inp ws m e henv hgate]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | compileSource m =>
    rw [runEntrypoint, execCompileWorkspaceTarget_blocks_on_gate_err inp ws m e henv hgate]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | checkWorkspaceWithWarnings =>
    rw [runEntrypoint, execCheckWorkspace_blocks_on_gate_err inp ws true e henv hgate]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | checkWorkspace =>
    rw [runEntrypoint, execCheckWorkspace_blocks_on_gate_err inp ws false e henv hgate]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | checkSourceWithWarnings =>
    rw [runEntrypoint, execCheckWorkspace_blocks_on_gate_err inp ws true e henv hgate]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | checkSource =>
    rw [runEntrypoint, execCheckWorkspace_blocks_on_gate_err inp ws false e henv hgate]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | benchCompileWorkspaceElfLen =>
    simp [runEntrypoint, execCompileWorkspaceTarget_blocks_on_gate_err inp ws .x64Elf64 e henv hgate]
  | benchCompileSourceElfLen =>
    simp [runEntrypoint, execCompileWorkspaceTarget_blocks_on_gate_err inp ws .x64Elf64 e henv hgate]
  | cliCheck =>
    rw [runEntrypoint, execCheckWorkspace_blocks_on_gate_err inp ws true e henv hgate]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cliEmitObj m =>
    rw [runEntrypoint, execCompileWorkspaceTarget_blocks_on_gate_err inp ws m e henv hgate]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cliBuild m =>
    rw [runEntrypoint, execCompileWorkspaceTarget_blocks_on_gate_err inp ws m e henv hgate]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cliRun =>
    rw [runEntrypoint, execCheckWorkspace_blocks_on_gate_err inp ws false e henv hgate]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Cross-entrypoint rejection parity: ANY two compiler entrypoints `ep1, ep2`
    produce the EXACT SAME `CompileErr` whenever the unified static gate rejects. -/
theorem cross_entrypoint_gate_rejection_parity
    (ep1 ep2 : CompilerEntrypoint) (inp : WorkspaceInput) (ws : WorkspaceEnv) (e : CompileErr)
    (henv : inp.envRes = .ok ws)
    (hgate : runWorkspaceStaticChecks ws = .err e) :
    (runEntrypoint ep1 inp).res = (runEntrypoint ep2 inp).res := by
  have h1 := (all_entrypoints_gate_before_lowering ep1 inp ws e henv hgate).1
  have h2 := (all_entrypoints_gate_before_lowering ep2 inp ws e henv hgate).1
  rw [h1, h2]

/-- Necessary condition for reaching lowering or code emission:
    if ANY entrypoint sets `loweringRan = true` or `backendEmitRan = true`,
    then `inp.envRes = .ok ws` for some `ws` satisfying `StaticGateAccepted ws`. -/
theorem lowering_implies_static_gate_accepted
    (ep : CompilerEntrypoint) (inp : WorkspaceInput)
    (hlow : (runEntrypoint ep inp).trace.loweringRan = true) :
    ∃ ws, inp.envRes = .ok ws ∧ StaticGateAccepted ws := by
  cases henv : inp.envRes with
  | err e =>
    cases ep <;> simp [runEntrypoint, execCompileWorkspaceTarget, execCheckWorkspace, henv] at hlow
  | ok ws =>
    cases hgate : runWorkspaceStaticChecks ws with
    | err e =>
      have hfalse := (all_entrypoints_gate_before_lowering ep inp ws e henv hgate).2.2.1
      rw [hfalse] at hlow
      cases hlow
    | ok _ =>
      exact ⟨ws, rfl, (runWorkspaceStaticChecks_ok_iff ws).mp hgate⟩

theorem backend_emit_implies_static_gate_accepted
    (ep : CompilerEntrypoint) (inp : WorkspaceInput)
    (hemit : (runEntrypoint ep inp).trace.backendEmitRan = true) :
    ∃ ws, inp.envRes = .ok ws ∧ StaticGateAccepted ws := by
  cases henv : inp.envRes with
  | err e =>
    cases ep <;> simp [runEntrypoint, execCompileWorkspaceTarget, execCheckWorkspace, henv] at hemit
  | ok ws =>
    cases hgate : runWorkspaceStaticChecks ws with
    | err e =>
      have hfalse := (all_entrypoints_gate_before_lowering ep inp ws e henv hgate).2.2.2.2
      rw [hfalse] at hemit
      cases hemit
    | ok _ =>
      exact ⟨ws, rfl, (runWorkspaceStaticChecks_ok_iff ws).mp hgate⟩

/-- Check-vs-codegen lowering-entry equivalence: `checkWorkspace` and
    `compileWorkspace m` reach lowering on the EXACT SAME set of workspaces! -/
theorem check_vs_codegen_lowering_entry_equiv (inp : WorkspaceInput) (mode : TargetMode) :
    (runEntrypoint .checkWorkspace inp).trace.loweringRan =
      (runEntrypoint (.compileWorkspace mode) inp).trace.loweringRan := by
  cases henv : inp.envRes with
  | err e =>
    simp [runEntrypoint, execCheckWorkspace, execCompileWorkspaceTarget, henv]
  | ok ws =>
    cases hgate : runWorkspaceStaticChecks ws with
    | err e =>
      simp [runEntrypoint, execCheckWorkspace, execCompileWorkspaceTarget, henv, hgate]
    | ok _ =>
      cases hl : inp.lowerErr with
      | some e =>
        simp [runEntrypoint, execCheckWorkspace, execCompileWorkspaceTarget, henv, hgate, hl]
      | none =>
        cases hem : inp.emitErr mode <;>
          simp [runEntrypoint, execCheckWorkspace, execCompileWorkspaceTarget, henv, hgate, hl, hem]

/-! ### Pre-S12 Legacy Bypass Refutation -/

/-- Model of the pre-S12 vulnerable `compile_workspace_target` that bypassed
    `run_workspace_static_checks` and went directly from `build_workspace_env`
    to lowering and backend codegen. -/
def legacyCompileWorkspaceTargetNoGate (inp : WorkspaceInput) (mode : TargetMode) : RunOutcome :=
  match inp.envRes with
  | .err e =>
    { res := .err e
    , trace := { buildEnvRan := true, staticGateRan := false,
                 loweringRan := false, optRan := false, backendEmitRan := false } }
  | .ok _ =>
    match inp.lowerErr with
    | some e =>
      { res := .err e
      , trace := { buildEnvRan := true, staticGateRan := false,
                   loweringRan := true, optRan := false, backendEmitRan := false } }
    | none =>
      match inp.emitErr mode with
      | some e =>
        { res := .err e
        , trace := { buildEnvRan := true, staticGateRan := false,
                     loweringRan := true, optRan := true, backendEmitRan := true } }
      | none =>
        let art :=
          match mode with
          | .wasm32Wasi => OutputArtifact.wasm32Module 512
          | m => OutputArtifact.elf64Obj m 512
        { res := .ok art
        , trace := { buildEnvRan := true, staticGateRan := false,
                     loweringRan := true, optRan := true, backendEmitRan := true } }

/-- Formal refutation of the pre-S12 legacy bypass: there exists an explicit
    taint-violating workspace where `checkWorkspace` rejects with
    `E_TAINT_PARAM_VIOLATION` AND S12 `compileWorkspaceTarget` rejects with
    `E_TAINT_PARAM_VIOLATION` before lowering, yet the legacy un-gated pipeline
    silently emitted machine code! -/
theorem pre_s12_legacy_bypass_refutation (mode : TargetMode) :
    ∃ inp : WorkspaceInput,
      (runEntrypoint .checkWorkspace inp).res =
        .err { code := .eTaintParamViolation, unit := 0, sym := 1 } ∧
      (runEntrypoint (.compileWorkspace mode) inp).res =
        .err { code := .eTaintParamViolation, unit := 0, sym := 1 } ∧
      (runEntrypoint (.compileWorkspace mode) inp).trace.backendEmitRan = false ∧
      (legacyCompileWorkspaceTargetNoGate inp mode).res.isOk = true ∧
      (legacyCompileWorkspaceTargetNoGate inp mode).trace.backendEmitRan = true := by
  let badUnit : ParsedUnit :=
    { uid := 0
    , topDecls := []
    , coreStaticErr := none
    , taintPureErr := some { code := .eTaintParamViolation, unit := 0, sym := 1 }
    , unhandledDivErr := none
    , importedRangeErr := none }
  let inp := singletonInput badUnit
  refine ⟨inp, rfl, rfl, rfl, ?_, rfl⟩
  cases mode <;> rfl

/-! ============================================================================
    SECTION 9: END-TO-END S7 + S12 COMPOSITION & NON-BYPASSABILITY
    ============================================================================ -/

/-- END-TO-END S7 + S12 COMPOSITION THEOREM:
    If ANY unit `dep ∈ ws.units` (entry module OR transitive imported dependency)
    contains ANY top-level declaration `d` that fails S7 duplicate-binding
    checking, then EVERY compiler entrypoint (`x64`/`arm64`/`wasm32`/`riscv64`
    codegen, single-source wrappers, `check*`, benchmark wrappers, and CLI
    commands) fails closed with `staticGateRan = true`, `loweringRan = false`,
    `optRan = false`, and `backendEmitRan = false`. -/
theorem s7_s12_end_to_end_dup_blocked_everywhere
    (ep : CompilerEntrypoint) (inp : WorkspaceInput) (ws : WorkspaceEnv)
    (dep : ParsedUnit) (hdep : dep ∈ ws.units)
    (d : TopDecl) (hd : d ∈ dep.topDecls) (e0 : CompileErr)
    (henv : inp.envRes = .ok ws)
    (hbad : checkTopDecl dep.uid d = .err e0) :
    ∃ e,
      (runEntrypoint ep inp).res = .err e ∧
      (runEntrypoint ep inp).trace.staticGateRan = true ∧
      (runEntrypoint ep inp).trace.loweringRan = false ∧
      (runEntrypoint ep inp).trace.optRan = false ∧
      (runEntrypoint ep inp).trace.backendEmitRan = false := by
  rcases checkWorkspaceDupBindings_rejects_dep_fault ws dep hdep d hd e0 hbad with ⟨e, hdup⟩
  have hgate := runWorkspaceStaticChecks_stage1_shortcircuit ws e hdup
  exact ⟨e, all_entrypoints_gate_before_lowering ep inp ws e henv hgate⟩

/-- End-to-end corollary: ANY workspace whose entry or dependency module has a
    function containing a duplicate `m`/`m`, `m`/`.m`, `.m`/`m`, or `.k`/`.k`
    binding in the same lexical block is rejected with `E_RES_DUPLICATE` across
    ALL 4 backend targets before lowering. -/
theorem s7_s12_four_forms_blocked_all_targets
    (mode : TargetMode) (u : UnitId) (m : SymId) (k1 k2 : SurfaceBindKind) :
    let badFn : TopDecl :=
      .fnDecl 0 [] []
        (.block
          [ .bind [.name (IdentSpec.plain m) k1] .lit
          , .bind [.name (IdentSpec.plain m) k2] .lit ]
          (some (.var m)))
    let unit : ParsedUnit :=
      { uid := u, topDecls := [badFn], coreStaticErr := none,
        taintPureErr := none, unhandledDivErr := none, importedRangeErr := none }
    let inp := singletonInput unit
    (runEntrypoint (.compileWorkspace mode) inp).res = .err (dupErr u m) ∧
    (runEntrypoint (.compileWorkspace mode) inp).trace.loweringRan = false ∧
    (runEntrypoint (.compileWorkspace mode) inp).trace.backendEmitRan = false := by
  have hbad :
      checkTopDecl u
        (.fnDecl 0 [] []
          (.block
            [ .bind [.name (IdentSpec.plain m) k1] .lit
            , .bind [.name (IdentSpec.plain m) k2] .lit ]
            (some (.var m)))) = .err (dupErr u m) := by
    simp [checkTopDecl, unwrapDecl, checkParamDups, checkParamDupsAux, checkExprList,
          checkExpr, checkStmtsEnv, checkStmtEnv, BlkEnv.seeded, BlkEnv.empty,
          BlkEnv.addTargets, BlkEnv.addVar, IdentSpec.plain, IdentSpec.isExempt,
          symMem, CheckRes.bind]
  dsimp only
  have hdup : checkWorkspaceDupBindings (WorkspaceEnv.mk
      [ParsedUnit.mk u
        [.fnDecl 0 [] []
          (.block
            [ .bind [.name (IdentSpec.plain m) k1] .lit
            , .bind [.name (IdentSpec.plain m) k2] .lit ]
            (some (.var m)))]
        none none none none]) = .err (dupErr u m) := by
    simp [checkWorkspaceDupBindings, checkWorkspaceDupBindings.go, checkUnitDupBindings,
          hbad, CheckRes.bind]
  have hgate := runWorkspaceStaticChecks_stage1_shortcircuit _ (dupErr u m) hdup
  let unit0 : ParsedUnit :=
    ParsedUnit.mk u
      [.fnDecl 0 [] []
        (.block
          [ .bind [.name (IdentSpec.plain m) k1] .lit
          , .bind [.name (IdentSpec.plain m) k2] .lit ]
          (some (.var m)))]
      none none none none
  have hall := all_entrypoints_gate_before_lowering
    (.compileWorkspace mode) (singletonInput unit0) (WorkspaceEnv.mk [unit0]) (dupErr u m) rfl hgate
  exact ⟨hall.1, hall.2.2.1, hall.2.2.2.2⟩

/-! ============================================================================
    SECTION 10: KERNEL-VERIFIED EXECUTABLE WITNESSES & COUNTEREXAMPLES (W1-W14)
    ============================================================================ -/

/-- Canonical symbol IDs for concrete witnesses. -/
def symM : SymId := 1
def symK : SymId := 2
def symA : SymId := 3
def symB : SymId := 4
def symX : SymId := 5
def symY : SymId := 6
def symI : SymId := 7
def symH : SymId := 8
def symR1 : SymId := 9
def symR2 : SymId := 10
def symWild : SymId := 11

/-- Helper building a clean `ParsedUnit` wrapping one `TopDecl`. -/
def mkUnit (uid : UnitId) (decls : List TopDecl) : ParsedUnit :=
  { uid := uid
  , topDecls := decls
  , coreStaticErr := none
  , taintPureErr := none
  , unhandledDivErr := none
  , importedRangeErr := none }

/-- Helper asserting ALL 4 backend targets + `checkWorkspace` reject with `err`. -/
def allTargetsRejectWith (inp : WorkspaceInput) (err : CompileErr) : Bool :=
  decide ((runEntrypoint .checkWorkspace inp).res = .err err) &&
  decide ((runEntrypoint (.compileWorkspace .x64Elf64) inp).res = .err err) &&
  decide ((runEntrypoint (.compileWorkspace .arm64Elf64) inp).res = .err err) &&
  decide ((runEntrypoint (.compileWorkspace .wasm32Wasi) inp).res = .err err) &&
  decide ((runEntrypoint (.compileWorkspace .riscv64Elf64) inp).res = .err err) &&
  decide ((runEntrypoint (.compileWorkspace .x64Elf64) inp).trace.backendEmitRan = false) &&
  decide ((runEntrypoint (.compileWorkspace .arm64Elf64) inp).trace.backendEmitRan = false) &&
  decide ((runEntrypoint (.compileWorkspace .wasm32Wasi) inp).trace.backendEmitRan = false) &&
  decide ((runEntrypoint (.compileWorkspace .riscv64Elf64) inp).trace.backendEmitRan = false)

/-- Helper asserting ALL 4 backend targets + `checkWorkspace` accept cleanly. -/
def allTargetsAccept (inp : WorkspaceInput) : Bool :=
  (runEntrypoint .checkWorkspace inp).res.isOk &&
  (runEntrypoint (.compileWorkspace .x64Elf64) inp).res.isOk &&
  (runEntrypoint (.compileWorkspace .arm64Elf64) inp).res.isOk &&
  (runEntrypoint (.compileWorkspace .wasm32Wasi) inp).res.isOk &&
  (runEntrypoint (.compileWorkspace .riscv64Elf64) inp).res.isOk

/-- W1: `m = 1; m = 2; m` rejected with `E_RES_DUPLICATE` across all 4 targets. -/
theorem witness_W1_plain_plain :
    allTargetsRejectWith
      (singletonInput (mkUnit 0 [.fnDecl 0 [] []
        (.block [.bind [BindTarget.plain symM] .lit,
                 .bind [BindTarget.plain symM] .lit] (some (.var symM)))]))
      (dupErr 0 symM) = true := rfl

/-- W2: `m = 1; .m = m + 1;` rejected with `E_RES_DUPLICATE` across all 4 targets. -/
theorem witness_W2_plain_dot :
    allTargetsRejectWith
      (singletonInput (mkUnit 0 [.fnDecl 0 [] []
        (.block [.bind [BindTarget.plain symM] .lit,
                 .bind [BindTarget.dot symM] (.var symM)] none)]))
      (dupErr 0 symM) = true := rfl

/-- W3: `.m = 1; m = 2;` rejected with `E_RES_DUPLICATE` across all 4 targets. -/
theorem witness_W3_dot_plain :
    allTargetsRejectWith
      (singletonInput (mkUnit 0 [.fnDecl 0 [] []
        (.block [.bind [BindTarget.dot symM] .lit,
                 .bind [BindTarget.plain symM] .lit] none)]))
      (dupErr 0 symM) = true := rfl

/-- W4: `.k = 1; .k = 2;` rejected with `E_RES_DUPLICATE` across all 4 targets. -/
theorem witness_W4_dot_dot :
    allTargetsRejectWith
      (singletonInput (mkUnit 0 [.fnDecl 0 [] []
        (.block [.bind [BindTarget.dot symK] .lit,
                 .bind [BindTarget.dot symK] .lit] none)]))
      (dupErr 0 symK) = true := rfl

/-- W5: Dead branch `if false { m = 1; m = 2; m } else { 7 }` rejected across all targets. -/
theorem witness_W5_dead_branch_dup :
    allTargetsRejectWith
      (singletonInput (mkUnit 0 [.fnDecl 0 [] []
        (.ifExpr .lit
          (.block [.bind [BindTarget.plain symM] .lit,
                   .bind [BindTarget.plain symM] .lit] (some (.var symM)))
          (some .lit))]))
      (dupErr 0 symM) = true := rfl

/-- W6: Destructured tuple `(a, a) = (1, 2)` and `a = 1; (a, b) = (2, 3)` rejected. -/
theorem witness_W6_destructure_dups :
    allTargetsRejectWith
      (singletonInput (mkUnit 0 [.fnDecl 0 [] []
        (.block [.bind [BindTarget.destr symA, BindTarget.destr symA] .lit] (some (.var symA)))]))
      (dupErr 0 symA) = true ∧
    allTargetsRejectWith
      (singletonInput (mkUnit 0 [.fnDecl 0 [] []
        (.block [.bind [BindTarget.plain symA] .lit,
                 .bind [BindTarget.destr symA, BindTarget.destr symB] .lit] (some (.var symA)))]))
      (dupErr 0 symA) = true := ⟨rfl, rfl⟩

/-- W7: Loop `initial .x = 0; initial .x = 1`, `initial .x = 0; x = 3`, and
    `loop i { i = 5 }` all rejected with `E_RES_DUPLICATE`. -/
theorem witness_W7_loop_initial_and_step_dups :
    allTargetsRejectWith
      (singletonInput (mkUnit 0 [.fnDecl 0 [] []
        (.loopExpr none (.block
          [.initial (.typed (IdentSpec.plain symX) true) .lit,
           .initial (.typed (IdentSpec.plain symX) true) .lit] none))]))
      (dupErr 0 symX) = true ∧
    allTargetsRejectWith
      (singletonInput (mkUnit 0 [.fnDecl 0 [] []
        (.loopExpr none (.block
          [.initial (.typed (IdentSpec.plain symX) true) .lit,
           .bind [BindTarget.plain symX] .lit] none))]))
      (dupErr 0 symX) = true ∧
    allTargetsRejectWith
      (singletonInput (mkUnit 0 [.fnDecl 0 [] []
        (.loopExpr (some (IdentSpec.plain symI)) (.block
          [.bind [BindTarget.plain symI] .lit] none))]))
      (dupErr 0 symI) = true := ⟨rfl, rfl, rfl⟩

/-- W8: `for x in [1,2], x in [3,4]`, lambda `(x, x) -> x`, and match `(x, x) -> x`
    all rejected with `E_RES_DUPLICATE`. -/
theorem witness_W8_for_lambda_match_dups :
    allTargetsRejectWith
      (singletonInput (mkUnit 0 [.fnDecl 0 [] []
        (.forExpr [([BindTarget.plain symX], .lit), ([BindTarget.plain symX], .lit)] none (.var symX))]))
      (dupErr 0 symX) = true ∧
    allTargetsRejectWith
      (singletonInput (mkUnit 0 [.fnDecl 0 [] []
        (.lambda [IdentSpec.plain symX, IdentSpec.plain symX] [] (.var symX))]))
      (dupErr 0 symX) = true ∧
    allTargetsRejectWith
      (singletonInput (mkUnit 0 [.fnDecl 0 [] []
        (.matchExpr .lit [(.tuple [.name (IdentSpec.plain symX), .name (IdentSpec.plain symX)],
                           none, .var symX)])]))
      (dupErr 0 symX) = true := ⟨rfl, rfl, rfl⟩

/-- W9: Local fn/var and var/fn collisions rejected; overloaded local fns accepted. -/
theorem witness_W9_local_fn_var_vs_overload :
    allTargetsRejectWith
      (singletonInput (mkUnit 0 [.fnDecl 0 [] []
        (.block [.nestedFn (IdentSpec.plain symH) [IdentSpec.plain symA] [] .lit,
                 .bind [BindTarget.plain symH] .lit] (some (.var symH)))]))
      (dupErr 0 symH) = true ∧
    allTargetsRejectWith
      (singletonInput (mkUnit 0 [.fnDecl 0 [] []
        (.block [.bind [BindTarget.plain symH] .lit,
                 .nestedFn (IdentSpec.plain symH) [IdentSpec.plain symA] [] .lit] (some (.var symH)))]))
      (dupErr 0 symH) = true ∧
    allTargetsAccept
      (singletonInput (mkUnit 0 [.fnDecl 0 [] []
        (.block [.nestedFn (IdentSpec.plain symH) [IdentSpec.plain symA] [] .lit,
                 .nestedFn (IdentSpec.plain symH) [IdentSpec.plain symA, IdentSpec.plain symB] [] .lit]
                (some .lit))])) = true := ⟨rfl, rfl, rfl⟩

/-- W10: Positive controls — inner-block shadowing, `_`/`_unused` wildcards,
    primed loop updates `x'`, sibling dot-exposed blocks, and or-pattern shared
    binders `(#a(x) | #b(x))` all compile cleanly across all 4 targets. -/
theorem witness_W10_positive_controls :
    allTargetsAccept
      (singletonInput (mkUnit 0 [.fnDecl 0 [IdentSpec.plain symM] []
        (.block
          [ .bind [BindTarget.plain symM] .lit
          , .bind [BindTarget.plain symY] (.block [.bind [BindTarget.plain symM] .lit] (some (.var symM)))
          , .bind [BindTarget.plain symR1] (.block [.bind [BindTarget.dot symM] .lit] none)
          , .bind [BindTarget.plain symR2] (.block [.bind [BindTarget.dot symM] .lit] none)
          , .bind [.wild] .lit
          , .bind [.wild] .lit
          , .bind [BindTarget.wildNamed symWild] .lit
          , .bind [BindTarget.wildNamed symWild] .lit ]
          (some (.var symM)))])) = true ∧
    allTargetsAccept
      (singletonInput (mkUnit 0 [.fnDecl 0 [] []
        (.loopExpr (some (IdentSpec.plain symI)) (.block
          [ .initial (.typed (IdentSpec.plain symX) true) .lit
          , .bind [BindTarget.primed symX] .lit
          , .bind [BindTarget.primed symX] .lit ] none))])) = true ∧
    allTargetsAccept
      (singletonInput (mkUnit 0 [.fnDecl 0 [] []
        (.matchExpr .lit [(.orPat [.atom [.name (IdentSpec.plain symX)] [],
                                   .atom [.name (IdentSpec.plain symX)] []],
                           none, .var symX)])])) = true := ⟨rfl, rfl, rfl⟩

/-- W11: S12 single-module rejection of `E_TAINT_PARAM_VIOLATION`,
    `E_BRANCH_SHAPE_MISMATCH`, `E_UNHANDLED_DIV_MOD`, and `E_IMPORTED_RANGE_VIOLATION`
    across ALL 4 backend targets before lowering. -/
theorem witness_W11_s12_all_stages_all_targets :
    let eTaint : CompileErr := { code := .eTaintParamViolation, unit := 0, sym := symX }
    let eShape : CompileErr := { code := .eBranchShapeMismatch, unit := 0, sym := symA }
    let eDiv   : CompileErr := { code := .eUnhandledDivMod, unit := 0, sym := symB }
    let eRange : CompileErr := { code := .eImportedRangeViolation, unit := 0, sym := symK }
    allTargetsRejectWith
      (singletonInput { (mkUnit 0 []) with taintPureErr := some eTaint }) eTaint = true ∧
    allTargetsRejectWith
      (singletonInput { (mkUnit 0 []) with coreStaticErr := some eShape }) eShape = true ∧
    allTargetsRejectWith
      (singletonInput { (mkUnit 0 []) with unhandledDivErr := some eDiv }) eDiv = true ∧
    allTargetsRejectWith
      (singletonInput { (mkUnit 0 []) with importedRangeErr := some eRange }) eRange = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- W12: S12 multi-module dependency fault rejection (`dep` = unit 0 fails with
    `E_RES_DUPLICATE` / `E_TAINT_PARAM_VIOLATION` / `E_BRANCH_SHAPE_MISMATCH`
    while `entry` = unit 1 is clean) across ALL 4 targets before lowering. -/
theorem witness_W12_s12_multi_module_dep_faults :
    let cleanEntry : ParsedUnit := mkUnit 1 [.fnDecl 10 [] [] .lit]
    let dupDep : ParsedUnit := mkUnit 0 [.fnDecl 0 [] []
      (.block [.bind [BindTarget.plain symM] .lit, .bind [BindTarget.dot symM] .lit] none)]
    let eTaint : CompileErr := { code := .eTaintParamViolation, unit := 0, sym := symX }
    let taintDep : ParsedUnit := { (mkUnit 0 []) with taintPureErr := some eTaint }
    let eShape : CompileErr := { code := .eBranchShapeMismatch, unit := 0, sym := symA }
    let shapeDep : ParsedUnit := { (mkUnit 0 []) with coreStaticErr := some eShape }
    let wsDup : WorkspaceInput :=
      { envRes := .ok { units := [dupDep, cleanEntry] }, lowerErr := none,
        emitErr := fun _ => none, warnCount := 0 }
    let wsTaint : WorkspaceInput :=
      { envRes := .ok { units := [taintDep, cleanEntry] }, lowerErr := none,
        emitErr := fun _ => none, warnCount := 0 }
    let wsShape : WorkspaceInput :=
      { envRes := .ok { units := [shapeDep, cleanEntry] }, lowerErr := none,
        emitErr := fun _ => none, warnCount := 0 }
    allTargetsRejectWith wsDup (dupErr 0 symM) = true ∧
    allTargetsRejectWith wsTaint eTaint = true ∧
    allTargetsRejectWith wsShape eShape = true := ⟨rfl, rfl, rfl⟩

/-- W13: Explicit stack worklist execution (`runWorklist`) agrees with recursive
    checker on both duplicate-rejection and clean-acceptance witnesses. -/
theorem witness_W13_worklist_exec :
    runWorklist 0 20 [.expr (.block [.bind [BindTarget.plain symM] .lit,
                                     .bind [BindTarget.dot symM] .lit] none) false] =
      .err (dupErr 0 symM) ∧
    runWorklist 0 20 [.expr (.block [.bind [BindTarget.plain symM] .lit,
                                     .bind [BindTarget.plain symY]
                                       (.block [.bind [BindTarget.plain symM] .lit] none)] none) false] =
      .ok () := ⟨rfl, rfl⟩

/-- W14: Multi-layered `#annotated` top-level declaration unwrapping (`unwrapDecl`)
    still catches duplicate bindings inside annotated functions. -/
theorem witness_W14_annotated_decl_unwrap :
    allTargetsRejectWith
      (singletonInput (mkUnit 0 [.annotatedDecl (.annotatedDecl (.fnDecl 0 [] []
        (.block [.bind [BindTarget.dot symK] .lit,
                 .bind [BindTarget.dot symK] .lit] none)))]))
      (dupErr 0 symK) = true := rfl

end ZedVerify.Stage1S7S12DuplicateBindAndUnifiedGateSound
