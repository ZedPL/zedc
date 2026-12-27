/-
  Wave 89 — Explicit `.acc` / `.acc'` Dot-Prefixed Block/Loop Field Binding Soundness
  (`verify/lean/ExplicitDotFieldLoopBindingSound.lean`).

  Standalone, zero-trust Lean 4.36.0 proof (pure `Init` only; no external libraries; zero escape hatches):
  - Mirrors Zed's `DotAssign` (`R9-04`) loop-exposed field semantics in:
      * `zed/selfhost/check/gen/dot_loop.zed` (`LoopGenExposure`, `collect_loop_gen_exposure`,
        `apply_dot_assign_polarity`, `carry_forward = true` for non-keyed generation accumulators),
      * `zed/selfhost/check/block_check/branches_loop.zed` (`collect_loop_exposed`,
        `finish_loop_uniform`) and `zed/selfhost/check/block_check/dot_diags.zed` (`E_BLOCK_BARE_WITH_EXPOSED`),
      * `zed/selfhost/stage1_driver/lower_loop_exposed.zed` (exposed final-frame record extraction).
  - Proves:
      1. Unambiguous resolution: every explicit dot-prefixed read (`.acc`) and write (`.acc'`) of
         a loop-exposed state field resolves deterministically to the loop's generation accumulator
         (`genAccumRead` / `genAccumWrite`) and NEVER to an outer lexical variable (`outerLocalSlot`)
         or intra-step local (`stepLocalSlot`).
      2. Non-shadowing & outer-environment invariance: outer local variables with identical names
         (e.g. `acc = 999` outside the loop) cannot hijack `.acc` / `.acc'` reads or writes, and
         multi-iteration loop execution strictly preserves `outer` unchanged.
      3. Mid-step generation isolation & carry-forward: writing `.acc' = e` updates only `genNext`
         (generation `t`), never clobbering `genPrev` (generation `t - 1`) mid-step; `commitGeneration`
         promotes written `genNext` entries and carries forward unwritten `genPrev` accumulators.
      4. End-to-end multi-iteration non-interference: for any dot-self-contained loop body and any
         number of iterations `n`, mutating or replacing `outer` arbitrarily leaves the accumulator
         state `genPrev` and final exposed record bit-for-bit identical.
      5. Exposed-record fidelity & four-form exclusivity: `extractExposedRecord` exposes exactly
         the dot-marked fields from `genPrev`, hiding private accumulators, step locals, and outer
         locals; mixing exposed fields with bare trailing expressions is statically rejected.
      6. Six concrete negative-control refutation theorems (`neg_ctrl_*`) proving buggy compiler
         variants (outer-first lookup, step-local-first lookup, outer-mutating write, in-place
         `genPrev` clobber, missing carry-forward, and permissive bare+exposed form mixing) fail.
      7. Eight executable `rfl`/`decide` witnesses validating concrete loop executions.
-/
namespace ExplicitDotFieldLoopBindingSound

/-! ## 1. Identifiers, Values, Association-List Environments & Basic Lemmas -/

abbrev Ident := String
abbrev Val := Int
abbrev Env := List (Ident × Val)

def envLookup : Env → Ident → Option Val
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else envLookup rest x

def envSet : Env → Ident → Val → Env
  | [], x, v => [(x, v)]
  | (k, cur) :: rest, x, v =>
      if k == x then (k, v) :: rest else (k, cur) :: envSet rest x v

def envHas (env : Env) (x : Ident) : Bool :=
  (envLookup env x).isSome

theorem envLookup_nil (x : Ident) : envLookup [] x = none := rfl

theorem envLookup_set_same (env : Env) (x : Ident) (v : Val) :
    envLookup (envSet env x v) x = some v := by
  induction env with
  | nil =>
      simp [envSet, envLookup]
  | cons hd tl ih =>
      rcases hd with ⟨k, cur⟩
      by_cases h : k = x
      · subst h
        simp [envSet, envLookup]
      · have hne : (k == x) = false := beq_false_of_ne h
        simp [envSet, envLookup, hne, ih]

theorem envLookup_set_other (env : Env) {x y : Ident} (hxy : x ≠ y) (v : Val) :
    envLookup (envSet env x v) y = envLookup env y := by
  induction env with
  | nil =>
      have hne : (x == y) = false := beq_false_of_ne hxy
      simp [envSet, envLookup, hne]
  | cons hd tl ih =>
      rcases hd with ⟨k, cur⟩
      by_cases hkx : k = x
      · subst hkx
        have hne : (k == y) = false := beq_false_of_ne hxy
        simp [envSet, envLookup, hne]
      · have hnekx : (k == x) = false := beq_false_of_ne hkx
        by_cases hky : k = y
        · subst hky
          simp [envSet, envLookup, hnekx]
        · have hneky : (k == y) = false := beq_false_of_ne hky
          simp [envSet, envLookup, hnekx, hneky, ih]

theorem envHas_set_same (env : Env) (x : Ident) (v : Val) :
    envHas (envSet env x v) x = true := by
  simp [envHas, envLookup_set_same]

theorem envHas_set_other (env : Env) {x y : Ident} (hxy : x ≠ y) (v : Val) :
    envHas (envSet env x v) y = envHas env y := by
  simp [envHas, envLookup_set_other env hxy v]

/-! ## 2. Loop Exposure Metadata, Syntactic References & Binding Targets -/

/-- Mirrors `LoopGenExposure` in `zed/selfhost/check/gen/dot_loop.zed`. -/
structure DotExposure where
  /-- All generation accumulators declared in the loop (`initial .acc` or `initial acc`). -/
  genVars : List Ident
  /-- Generation variables exposed via `initial .x = ...`. -/
  baseExposed : List Ident
  /-- Generation variables exposed via top-level `.x' = ...`. -/
  primedExposed : List Ident
  /-- Step-level dot-exposed bindings `.k = ...` (disjoint from generation accumulators). -/
  stepExposed : List Ident
  deriving Repr, DecidableEq

/-- Returns `true` iff `x` is a dot-exposed generation accumulator (via `initial .x` or `.x'`). -/
def isGenExposed (exp : DotExposure) (x : Ident) : Bool :=
  exp.baseExposed.contains x || exp.primedExposed.contains x

/-- Returns `true` iff `x` is any generation accumulator of the loop (exposed or private). -/
def isLoopGenVar (exp : DotExposure) (x : Ident) : Bool :=
  exp.genVars.contains x

/-- Structural well-formedness invariant enforced by `collect_loop_gen_exposure`:
    every dot-exposed generation field belongs to `genVars`, and `stepExposed` is disjoint
    from `genVars`. -/
structure WellFormedExposure (exp : DotExposure) : Prop where
  base_subset_gen : ∀ x, exp.baseExposed.contains x = true → exp.genVars.contains x = true
  primed_subset_gen : ∀ x, exp.primedExposed.contains x = true → exp.genVars.contains x = true
  step_disjoint_gen : ∀ x, exp.stepExposed.contains x = true → exp.genVars.contains x = false

theorem isGenExposed_implies_isLoopGenVar {exp : DotExposure} (hwf : WellFormedExposure exp)
    {x : Ident} (hexp : isGenExposed exp x = true) :
    isLoopGenVar exp x = true := by
  unfold isGenExposed at hexp
  cases hb : exp.baseExposed.contains x with
  | true =>
      exact hwf.base_subset_gen x hb
  | false =>
      simp only [hb, Bool.false_or] at hexp
      exact hwf.primed_subset_gen x hexp

/-- Syntactic variable/field read forms inside a loop body. -/
inductive FieldRef where
  | bareVar (x : Ident)     -- `x`
  | dotField (x : Ident)    -- `.x` (explicit generation `t - 1` accumulator read)
  | primedVar (x : Ident)   -- `x'` (generation `t` accumulator read)
  | dotPrimed (x : Ident)   -- `.x'` (explicit generation `t` accumulator read)
  deriving Repr, DecidableEq

/-- Syntactic LHS binding/update targets inside a loop body. -/
inductive WriteTarget where
  | localBind (x : Ident)       -- `x = e` (private step local)
  | dotStepBind (x : Ident)     -- `.x = e` (dot-exposed step local)
  | primedUpdate (x : Ident)    -- `x' = e` (generation `t` accumulator write)
  | dotPrimedUpdate (x : Ident) -- `.x' = e` (explicit dot-prefixed generation `t` write)
  deriving Repr, DecidableEq

/-- Semantic storage slot to which a read or write resolves. -/
inductive BindingTarget where
  | genAccumRead (x : Ident)    -- read from generation `t - 1` accumulator (`genPrev`)
  | genAccumWrite (x : Ident)   -- read/write generation `t` accumulator (`genNext`)
  | stepLocalSlot (x : Ident)   -- read/write intra-step local (`stepLocals`)
  | outerLocalSlot (x : Ident)  -- read-only capture from outer lexical scope (`outer`)
  | unboundError (x : Ident)    -- static resolution error
  deriving Repr, DecidableEq

/-- Canonical read resolution under Zed's `DotAssign` loop rules:
    - `.x` resolves EXCLUSIVELY to `genAccumRead x` when `isGenExposed exp x`, else error.
    - `.x'` resolves EXCLUSIVELY to `genAccumWrite x` when `isGenExposed exp x`, else error.
    - `x` resolves to `genAccumRead x` if `x` is a loop gen var, else `stepLocals`, else `outer`.
    - `x'` resolves to `genAccumWrite x` if `x` is a loop gen var, else error. -/
def resolveRead (exp : DotExposure) (stepLocals outerEnv : Env) : FieldRef → BindingTarget
  | .dotField x =>
      if isGenExposed exp x then .genAccumRead x else .unboundError x
  | .dotPrimed x =>
      if isGenExposed exp x then .genAccumWrite x else .unboundError x
  | .bareVar x =>
      if isLoopGenVar exp x then .genAccumRead x
      else if envHas stepLocals x then .stepLocalSlot x
      else if envHas outerEnv x then .outerLocalSlot x
      else .unboundError x
  | .primedVar x =>
      if isLoopGenVar exp x then .genAccumWrite x else .unboundError x

/-- Canonical write resolution under Zed's `DotAssign` loop rules:
    - `.x' = e` resolves EXCLUSIVELY to `genAccumWrite x` when `isGenExposed exp x`, else error.
    - `x' = e` resolves EXCLUSIVELY to `genAccumWrite x` when `isLoopGenVar exp x`, else error.
    - `x = e` and `.x = e` bind a step local ONLY when `x` is NOT a generation accumulator
      (forbidding accidental step-local shadowing of a generation accumulator). -/
def resolveWrite (exp : DotExposure) : WriteTarget → BindingTarget
  | .dotPrimedUpdate x =>
      if isGenExposed exp x then .genAccumWrite x else .unboundError x
  | .primedUpdate x =>
      if isLoopGenVar exp x then .genAccumWrite x else .unboundError x
  | .dotStepBind x =>
      if isLoopGenVar exp x then .unboundError x else .stepLocalSlot x
  | .localBind x =>
      if isLoopGenVar exp x then .unboundError x else .stepLocalSlot x

/-! ## 3. Core Unambiguous Resolution & Non-Shadowing Theorems -/

theorem resolveRead_dotField_unambiguous (exp : DotExposure) (sl outer : Env) (x : Ident)
    (h : isGenExposed exp x = true) :
    resolveRead exp sl outer (.dotField x) = .genAccumRead x := by
  simp [resolveRead, h]

theorem resolveRead_dotField_never_outer (exp : DotExposure) (sl outer : Env) (x y : Ident) :
    resolveRead exp sl outer (.dotField x) ≠ .outerLocalSlot y := by
  unfold resolveRead
  cases h : isGenExposed exp x <;> simp [h]

theorem resolveRead_dotField_never_stepLocal (exp : DotExposure) (sl outer : Env) (x y : Ident) :
    resolveRead exp sl outer (.dotField x) ≠ .stepLocalSlot y := by
  unfold resolveRead
  cases h : isGenExposed exp x <;> simp [h]

theorem resolveRead_dotPrimed_unambiguous (exp : DotExposure) (sl outer : Env) (x : Ident)
    (h : isGenExposed exp x = true) :
    resolveRead exp sl outer (.dotPrimed x) = .genAccumWrite x := by
  simp [resolveRead, h]

theorem resolveRead_dotPrimed_never_outer (exp : DotExposure) (sl outer : Env) (x y : Ident) :
    resolveRead exp sl outer (.dotPrimed x) ≠ .outerLocalSlot y := by
  unfold resolveRead
  cases h : isGenExposed exp x <;> simp [h]

theorem resolveRead_dotPrimed_never_stepLocal (exp : DotExposure) (sl outer : Env) (x y : Ident) :
    resolveRead exp sl outer (.dotPrimed x) ≠ .stepLocalSlot y := by
  unfold resolveRead
  cases h : isGenExposed exp x <;> simp [h]

theorem resolveRead_bare_genVar_dominates_outer (exp : DotExposure) (sl outer : Env) (x : Ident)
    (h : isLoopGenVar exp x = true) :
    resolveRead exp sl outer (.bareVar x) = .genAccumRead x := by
  simp [resolveRead, h]

theorem resolveRead_dotField_matches_bare_of_wf {exp : DotExposure} (hwf : WellFormedExposure exp)
    (sl outer : Env) {x : Ident} (h : isGenExposed exp x = true) :
    resolveRead exp sl outer (.dotField x) = resolveRead exp sl outer (.bareVar x) := by
  have hgen : isLoopGenVar exp x = true := isGenExposed_implies_isLoopGenVar hwf h
  simp [resolveRead, h, hgen]

theorem resolveRead_dotField_outer_invariance (exp : DotExposure) (sl outer1 outer2 : Env)
    (x : Ident) :
    resolveRead exp sl outer1 (.dotField x) = resolveRead exp sl outer2 (.dotField x) := by
  rfl

theorem resolveRead_dotPrimed_outer_invariance (exp : DotExposure) (sl outer1 outer2 : Env)
    (x : Ident) :
    resolveRead exp sl outer1 (.dotPrimed x) = resolveRead exp sl outer2 (.dotPrimed x) := by
  rfl

theorem resolveRead_dotField_stepLocal_invariance (exp : DotExposure) (sl1 sl2 outer : Env)
    (x : Ident) :
    resolveRead exp sl1 outer (.dotField x) = resolveRead exp sl2 outer (.dotField x) := by
  rfl

theorem resolveWrite_dotPrimed_unambiguous (exp : DotExposure) (x : Ident)
    (h : isGenExposed exp x = true) :
    resolveWrite exp (.dotPrimedUpdate x) = .genAccumWrite x := by
  simp [resolveWrite, h]

theorem resolveWrite_dotPrimed_never_outer (exp : DotExposure) (x y : Ident) :
    resolveWrite exp (.dotPrimedUpdate x) ≠ .outerLocalSlot y := by
  unfold resolveWrite
  cases h : isGenExposed exp x <;> simp [h]

theorem resolveWrite_dotPrimed_never_stepLocal (exp : DotExposure) (x y : Ident) :
    resolveWrite exp (.dotPrimedUpdate x) ≠ .stepLocalSlot y := by
  unfold resolveWrite
  cases h : isGenExposed exp x <;> simp [h]

theorem resolveWrite_never_outer (exp : DotExposure) (w : WriteTarget) (y : Ident) :
    resolveWrite exp w ≠ .outerLocalSlot y := by
  cases w with
  | localBind x => unfold resolveWrite; cases h : isLoopGenVar exp x <;> simp [h]
  | dotStepBind x => unfold resolveWrite; cases h : isLoopGenVar exp x <;> simp [h]
  | primedUpdate x => unfold resolveWrite; cases h : isLoopGenVar exp x <;> simp [h]
  | dotPrimedUpdate x => unfold resolveWrite; cases h : isGenExposed exp x <;> simp [h]

theorem resolveWrite_localBind_rejects_genVar (exp : DotExposure) (x : Ident)
    (h : isLoopGenVar exp x = true) :
    resolveWrite exp (.localBind x) = .unboundError x := by
  simp [resolveWrite, h]

theorem resolveWrite_dotStepBind_rejects_genVar (exp : DotExposure) (x : Ident)
    (h : isLoopGenVar exp x = true) :
    resolveWrite exp (.dotStepBind x) = .unboundError x := by
  simp [resolveWrite, h]

theorem resolveWrite_dotPrimed_matches_primed_of_wf {exp : DotExposure}
    (hwf : WellFormedExposure exp) {x : Ident} (h : isGenExposed exp x = true) :
    resolveWrite exp (.dotPrimedUpdate x) = resolveWrite exp (.primedUpdate x) := by
  have hgen : isLoopGenVar exp x = true := isGenExposed_implies_isLoopGenVar hwf h
  simp [resolveWrite, h, hgen]

/-! ## 4. Operational Semantics: Expressions, Statements, Generation Commit & Multi-Step Loops -/

inductive Expr where
  | lit (v : Val)
  | ref (r : FieldRef)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | ite (c t e : Expr)
  deriving Repr, DecidableEq

inductive LoopStmt where
  | bind (target : WriteTarget) (rhs : Expr)
  deriving Repr, DecidableEq

structure LoopState where
  outer : Env
  genPrev : Env
  genNext : Env
  stepLocals : Env
  deriving Repr, DecidableEq

def readSlot (st : LoopState) : BindingTarget → Option Val
  | .genAccumRead x => envLookup st.genPrev x
  | .genAccumWrite x => envLookup st.genNext x
  | .stepLocalSlot x => envLookup st.stepLocals x
  | .outerLocalSlot x => envLookup st.outer x
  | .unboundError _ => none

def evalExpr (exp : DotExposure) (st : LoopState) : Expr → Option Val
  | .lit v => some v
  | .ref r => readSlot st (resolveRead exp st.stepLocals st.outer r)
  | .add a b =>
      match evalExpr exp st a, evalExpr exp st b with
      | some va, some vb => some (va + vb)
      | _, _ => none
  | .sub a b =>
      match evalExpr exp st a, evalExpr exp st b with
      | some va, some vb => some (va - vb)
      | _, _ => none
  | .mul a b =>
      match evalExpr exp st a, evalExpr exp st b with
      | some va, some vb => some (va * vb)
      | _, _ => none
  | .ite c t e =>
      match evalExpr exp st c with
      | some vc => if vc != 0 then evalExpr exp st t else evalExpr exp st e
      | none => none

def execStmt (exp : DotExposure) (st : LoopState) : LoopStmt → Option LoopState
  | .bind target rhs =>
      match evalExpr exp st rhs with
      | none => none
      | some v =>
          match resolveWrite exp target with
          | .genAccumWrite x => some { st with genNext := envSet st.genNext x v }
          | .stepLocalSlot x => some { st with stepLocals := envSet st.stepLocals x v }
          | _ => none

def execBody (exp : DotExposure) (st : LoopState) : List LoopStmt → Option LoopState
  | [] => some st
  | s :: rest =>
      match execStmt exp st s with
      | none => none
      | some st1 => execBody exp st1 rest

/-- Commits generation `t` (`genNext`) into `genPrev` for all declared `genVars`, carrying forward
    any unwritten generation variable from `genPrev` (`carry_forward = true`), clearing `genNext`
    and `stepLocals`, and preserving `outer` verbatim. -/
def commitGenVars (genPrev genNext : Env) : List Ident → Env
  | [] => []
  | x :: xs =>
      let rest := commitGenVars genPrev genNext xs
      match envLookup genNext x with
      | some v => (x, v) :: rest
      | none =>
          match envLookup genPrev x with
          | some v => (x, v) :: rest
          | none => rest

def commitGeneration (exp : DotExposure) (st : LoopState) : LoopState :=
  { outer := st.outer
    genPrev := commitGenVars st.genPrev st.genNext exp.genVars
    genNext := []
    stepLocals := [] }

def runLoopSteps (exp : DotExposure) (body : List LoopStmt) : Nat → LoopState → Option LoopState
  | 0, st => some st
  | n + 1, st =>
      match execBody exp st body with
      | none => none
      | some st1 => runLoopSteps exp body n (commitGeneration exp st1)

/-- Extracts the final-frame exposed record from `st.genPrev`, containing ONLY the dot-exposed
    fields (`baseExposed ++ primedExposed`), never leaking private gen vars, step locals, or
    outer lexical bindings. -/
def extractFields (src : Env) : List Ident → Env
  | [] => []
  | x :: xs =>
      let rest := extractFields src xs
      match envLookup src x with
      | some v => (x, v) :: rest
      | none => rest

def extractExposedRecord (exp : DotExposure) (st : LoopState) : Env :=
  extractFields st.genPrev (exp.baseExposed ++ exp.primedExposed)

/-! ## 5. Operational Soundness, Mid-Step Isolation & Non-Interference Theorems -/

theorem evalExpr_dotField_eq_genPrev (exp : DotExposure) (st : LoopState) (x : Ident)
    (h : isGenExposed exp x = true) :
    evalExpr exp st (.ref (.dotField x)) = envLookup st.genPrev x := by
  simp [evalExpr, resolveRead, readSlot, h]

theorem evalExpr_dotPrimed_eq_genNext (exp : DotExposure) (st : LoopState) (x : Ident)
    (h : isGenExposed exp x = true) :
    evalExpr exp st (.ref (.dotPrimed x)) = envLookup st.genNext x := by
  simp [evalExpr, resolveRead, readSlot, h]

theorem execStmt_preserves_outer (exp : DotExposure) (st st' : LoopState) (s : LoopStmt)
    (h : execStmt exp st s = some st') :
    st'.outer = st.outer := by
  cases s with
  | bind target rhs =>
      simp only [execStmt] at h
      cases he : evalExpr exp st rhs with
      | none => simp [he] at h
      | some v =>
          simp only [he] at h
          cases hw : resolveWrite exp target <;> simp [hw] at h
          · subst h; rfl
          · subst h; rfl

theorem execStmt_dotPrimed_updates_genNext_only (exp : DotExposure) (st : LoopState)
    (x : Ident) (rhs : Expr) (v : Val)
    (hexp : isGenExposed exp x = true)
    (heval : evalExpr exp st rhs = some v) :
    execStmt exp st (.bind (.dotPrimedUpdate x) rhs) =
      some { st with genNext := envSet st.genNext x v } := by
  simp [execStmt, heval, resolveWrite, hexp]

theorem execStmt_dotPrimed_no_midstep_clobber (exp : DotExposure) (st st' : LoopState)
    (x : Ident) (rhs : Expr)
    (hexp : isGenExposed exp x = true)
    (h : execStmt exp st (.bind (.dotPrimedUpdate x) rhs) = some st') :
    st'.genPrev = st.genPrev ∧ st'.outer = st.outer ∧ st'.stepLocals = st.stepLocals := by
  simp only [execStmt, resolveWrite, hexp, ite_true] at h
  cases he : evalExpr exp st rhs with
  | none => simp [he] at h
  | some v =>
      simp only [he, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl, rfl⟩

theorem execBody_preserves_outer (exp : DotExposure) (body : List LoopStmt)
    (st st' : LoopState) (h : execBody exp st body = some st') :
    st'.outer = st.outer := by
  induction body generalizing st with
  | nil =>
      simp [execBody] at h
      subst h
      rfl
  | cons s rest ih =>
      simp only [execBody] at h
      cases hs : execStmt exp st s with
      | none => simp [hs] at h
      | some st1 =>
          simp only [hs] at h
          have h1 : st1.outer = st.outer := execStmt_preserves_outer exp st st1 s hs
          have h2 : st'.outer = st1.outer := ih st1 h
          exact h2.trans h1

theorem commitGeneration_preserves_outer (exp : DotExposure) (st : LoopState) :
    (commitGeneration exp st).outer = st.outer := rfl

theorem commitGeneration_clears_scratch (exp : DotExposure) (st : LoopState) :
    (commitGeneration exp st).genNext = [] ∧ (commitGeneration exp st).stepLocals = [] :=
  ⟨rfl, rfl⟩

theorem commitGenVars_lookup_of_mem (genPrev genNext : Env) (vars : List Ident) (x : Ident)
    (hmem : x ∈ vars) :
    envLookup (commitGenVars genPrev genNext vars) x =
      match envLookup genNext x with
      | some v => some v
      | none => envLookup genPrev x := by
  induction vars with
  | nil => cases hmem
  | cons y ys ih =>
      simp only [List.mem_cons] at hmem
      by_cases hxy : y = x
      · subst hxy
        simp only [commitGenVars]
        cases hn : envLookup genNext y with
        | some v =>
            simp [envLookup]
        | none =>
            cases hp : envLookup genPrev y with
            | some v => simp [envLookup]
            | none =>
                by_cases hmem2 : y ∈ ys
                · have hrec := ih hmem2
                  simp [hn, hp] at hrec
                  exact hrec
                · clear hmem ih
                  induction ys with
                  | nil => rfl
                  | cons z zs ihz =>
                      have hyz : y ≠ z := fun heq => hmem2 (by simp [heq])
                      have hyzs : y ∉ zs := fun hm => hmem2 (List.mem_cons_of_mem z hm)
                      have hne : (z == y) = false := beq_false_of_ne (Ne.symm hyz)
                      simp only [commitGenVars]
                      cases envLookup genNext z with
                      | some _ => simp [envLookup, hne, ihz hyzs]
                      | none =>
                          cases envLookup genPrev z with
                          | some _ => simp [envLookup, hne, ihz hyzs]
                          | none => exact ihz hyzs
      · have hmem' : x ∈ ys := by
          cases hmem with
          | inl h => exact absurd h.symm hxy
          | inr h => exact h
        have hne : (y == x) = false := beq_false_of_ne hxy
        simp only [commitGenVars]
        cases envLookup genNext y with
        | some _ => simp [envLookup, hne, ih hmem']
        | none =>
            cases envLookup genPrev y with
            | some _ => simp [envLookup, hne, ih hmem']
            | none => exact ih hmem'

theorem commitGeneration_written_wins (exp : DotExposure) (st : LoopState) (x : Ident) (v : Val)
    (hmem : x ∈ exp.genVars) (hw : envLookup st.genNext x = some v) :
    envLookup (commitGeneration exp st).genPrev x = some v := by
  simp only [commitGeneration]
  rw [commitGenVars_lookup_of_mem st.genPrev st.genNext exp.genVars x hmem, hw]

theorem commitGeneration_carry_forward (exp : DotExposure) (st : LoopState) (x : Ident)
    (hmem : x ∈ exp.genVars) (hnw : envLookup st.genNext x = none) :
    envLookup (commitGeneration exp st).genPrev x = envLookup st.genPrev x := by
  simp only [commitGeneration]
  rw [commitGenVars_lookup_of_mem st.genPrev st.genNext exp.genVars x hmem, hnw]

theorem runLoopSteps_preserves_outer (exp : DotExposure) (body : List LoopStmt) (n : Nat)
    (st st' : LoopState) (h : runLoopSteps exp body n st = some st') :
    st'.outer = st.outer := by
  induction n generalizing st with
  | zero =>
      simp [runLoopSteps] at h
      subst h
      rfl
  | succ k ih =>
      simp only [runLoopSteps] at h
      cases hb : execBody exp st body with
      | none => simp [hb] at h
      | some st1 =>
          simp only [hb] at h
          have h1 : st1.outer = st.outer := execBody_preserves_outer exp body st st1 hb
          have h2 : (commitGeneration exp st1).outer = st1.outer := rfl
          have h3 : st'.outer = (commitGeneration exp st1).outer := ih (commitGeneration exp st1) h
          exact h3.trans (h2.trans h1)

/-! ## 6. Outer-Variable Non-Interference for Dot-Self-Contained Loops -/

/-- Predicate asserting that every variable reference in `e` targets a loop generation variable
    (via `.x`, `.x'`, `x'`, or bare `x` with `isLoopGenVar exp x = true`), never reading `outer`. -/
def RefUsesOnlyGen (exp : DotExposure) : FieldRef → Prop
  | .dotField _ => True
  | .dotPrimed _ => True
  | .primedVar _ => True
  | .bareVar x => isLoopGenVar exp x = true

def ExprUsesOnlyGen (exp : DotExposure) : Expr → Prop
  | .lit _ => True
  | .ref r => RefUsesOnlyGen exp r
  | .add a b => ExprUsesOnlyGen exp a ∧ ExprUsesOnlyGen exp b
  | .sub a b => ExprUsesOnlyGen exp a ∧ ExprUsesOnlyGen exp b
  | .mul a b => ExprUsesOnlyGen exp a ∧ ExprUsesOnlyGen exp b
  | .ite c t e => ExprUsesOnlyGen exp c ∧ ExprUsesOnlyGen exp t ∧ ExprUsesOnlyGen exp e

def BodyUsesOnlyGen (exp : DotExposure) : List LoopStmt → Prop
  | [] => True
  | (.bind _ rhs) :: rest => ExprUsesOnlyGen exp rhs ∧ BodyUsesOnlyGen exp rest

theorem evalExpr_outer_noninterference (exp : DotExposure) (st : LoopState) (outer' : Env)
    (e : Expr) (hgen : ExprUsesOnlyGen exp e) :
    evalExpr exp { st with outer := outer' } e = evalExpr exp st e := by
  induction e with
  | lit v => rfl
  | ref r =>
      cases r with
      | dotField x =>
          simp only [evalExpr, resolveRead]
          cases isGenExposed exp x <;> rfl
      | dotPrimed x =>
          simp only [evalExpr, resolveRead]
          cases isGenExposed exp x <;> rfl
      | primedVar x =>
          simp only [evalExpr, resolveRead]
          cases isLoopGenVar exp x <;> rfl
      | bareVar x =>
          simp only [ExprUsesOnlyGen, RefUsesOnlyGen] at hgen
          simp [evalExpr, resolveRead, hgen, readSlot]
  | add a b iha ihb =>
      simp only [ExprUsesOnlyGen] at hgen
      simp [evalExpr, iha hgen.1, ihb hgen.2]
  | sub a b iha ihb =>
      simp only [ExprUsesOnlyGen] at hgen
      simp [evalExpr, iha hgen.1, ihb hgen.2]
  | mul a b iha ihb =>
      simp only [ExprUsesOnlyGen] at hgen
      simp [evalExpr, iha hgen.1, ihb hgen.2]
  | ite c t e ihc iht ihe =>
      simp only [ExprUsesOnlyGen] at hgen
      simp [evalExpr, ihc hgen.1, iht hgen.2.1, ihe hgen.2.2]

theorem execStmt_outer_noninterference (exp : DotExposure) (st : LoopState) (outer' : Env)
    (target : WriteTarget) (rhs : Expr) (hgen : ExprUsesOnlyGen exp rhs) :
    execStmt exp { st with outer := outer' } (.bind target rhs) =
      (execStmt exp st (.bind target rhs)).map (fun s => { s with outer := outer' }) := by
  simp only [execStmt]
  rw [evalExpr_outer_noninterference exp st outer' rhs hgen]
  cases evalExpr exp st rhs with
  | none => rfl
  | some v =>
      cases resolveWrite exp target <;> rfl

theorem execBody_outer_noninterference (exp : DotExposure) (body : List LoopStmt)
    (st : LoopState) (outer' : Env) (hgen : BodyUsesOnlyGen exp body) :
    execBody exp { st with outer := outer' } body =
      (execBody exp st body).map (fun s => { s with outer := outer' }) := by
  induction body generalizing st with
  | nil => rfl
  | cons s rest ih =>
      cases s with
      | bind target rhs =>
          simp only [BodyUsesOnlyGen] at hgen
          simp only [execBody]
          rw [execStmt_outer_noninterference exp st outer' target rhs hgen.1]
          cases execStmt exp st (.bind target rhs) with
          | none => rfl
          | some st1 =>
              simp only [Option.map_some]
              exact ih st1 hgen.2

theorem runLoopSteps_outer_noninterference (exp : DotExposure) (body : List LoopStmt)
    (n : Nat) (st : LoopState) (outer' : Env) (hgen : BodyUsesOnlyGen exp body) :
    runLoopSteps exp body n { st with outer := outer' } =
      (runLoopSteps exp body n st).map (fun s => { s with outer := outer' }) := by
  induction n generalizing st with
  | zero => rfl
  | succ k ih =>
      simp only [runLoopSteps]
      rw [execBody_outer_noninterference exp body st outer' hgen]
      cases execBody exp st body with
      | none => rfl
      | some st1 =>
          simp only [Option.map_some]
          have hcomm :
              commitGeneration exp { st1 with outer := outer' } =
                { commitGeneration exp st1 with outer := outer' } := rfl
          rw [hcomm]
          exact ih (commitGeneration exp st1)

/-! ## 7. Exposed-Record Extraction Fidelity & Four-Form Block Exclusivity -/

theorem extractFields_lookup_of_mem (src : Env) (fields : List Ident) (x : Ident)
    (hmem : x ∈ fields) :
    envLookup (extractFields src fields) x = envLookup src x := by
  induction fields with
  | nil => cases hmem
  | cons y ys ih =>
      simp only [List.mem_cons] at hmem
      by_cases hxy : y = x
      · subst hxy
        simp only [extractFields]
        cases hs : envLookup src y with
        | some v => simp [envLookup]
        | none =>
            by_cases hmem2 : y ∈ ys
            · have hrec := ih hmem2
              rw [hs] at hrec
              exact hrec
            · clear hmem ih
              induction ys with
              | nil => rfl
              | cons z zs ihz =>
                  have hyz : y ≠ z := fun heq => hmem2 (by simp [heq])
                  have hyzs : y ∉ zs := fun hm => hmem2 (List.mem_cons_of_mem z hm)
                  have hne : (z == y) = false := beq_false_of_ne (Ne.symm hyz)
                  simp only [extractFields]
                  cases envLookup src z with
                  | some _ => simp [envLookup, hne, ihz hyzs]
                  | none => exact ihz hyzs
      · have hmem' : x ∈ ys := by
          cases hmem with
          | inl h => exact absurd h.symm hxy
          | inr h => exact h
        have hne : (y == x) = false := beq_false_of_ne hxy
        simp only [extractFields]
        cases envLookup src y with
        | some _ => simp [envLookup, hne, ih hmem']
        | none => exact ih hmem'

theorem extractFields_lookup_of_not_mem (src : Env) (fields : List Ident) (x : Ident)
    (hnot : x ∉ fields) :
    envLookup (extractFields src fields) x = none := by
  induction fields with
  | nil => rfl
  | cons y ys ih =>
      have hxy : y ≠ x := fun heq => hnot (by simp [heq])
      have hxys : x ∉ ys := fun hm => hnot (List.mem_cons_of_mem y hm)
      have hne : (y == x) = false := beq_false_of_ne hxy
      simp only [extractFields]
      cases envLookup src y with
      | some _ => simp [envLookup, hne, ih hxys]
      | none => exact ih hxys

theorem extractExposedRecord_reads_genPrev (exp : DotExposure) (st : LoopState) (x : Ident)
    (hmem : x ∈ exp.baseExposed ∨ x ∈ exp.primedExposed) :
    envLookup (extractExposedRecord exp st) x = envLookup st.genPrev x := by
  unfold extractExposedRecord
  exact extractFields_lookup_of_mem st.genPrev (exp.baseExposed ++ exp.primedExposed) x
    (List.mem_append.mpr hmem)

theorem extractExposedRecord_hides_private (exp : DotExposure) (st : LoopState) (x : Ident)
    (hnb : x ∉ exp.baseExposed) (hnp : x ∉ exp.primedExposed) :
    envLookup (extractExposedRecord exp st) x = none := by
  unfold extractExposedRecord
  apply extractFields_lookup_of_not_mem
  intro hmem
  cases List.mem_append.mp hmem with
  | inl hb => exact hnb hb
  | inr hp => exact hnp hp

theorem extractExposedRecord_outer_invariance (exp : DotExposure) (st : LoopState) (outer' : Env) :
    extractExposedRecord exp { st with outer := outer' } = extractExposedRecord exp st := rfl

/-- Four-form block/loop classification mirroring `finish_loop_uniform` in
    `zed/selfhost/check/block_check/branches_loop.zed`. -/
inductive LoopBlockForm where
  | empty
  | bareExpr
  | exposedRecord
  | errorBareWithExposed
  deriving Repr, DecidableEq

def classifyLoopForm (exposedCount bareCount : Nat) : LoopBlockForm :=
  if exposedCount > 0 && bareCount > 0 then .errorBareWithExposed
  else if exposedCount > 0 then .exposedRecord
  else if bareCount > 0 then .bareExpr
  else .empty

theorem classifyLoopForm_bare_with_exposed_rejected (e b : Nat) (he : e > 0) (hb : b > 0) :
    classifyLoopForm e b = .errorBareWithExposed := by
  have he' : decide (e > 0) = true := decide_eq_true he
  have hb' : decide (b > 0) = true := decide_eq_true hb
  simp [classifyLoopForm, he', hb']

theorem classifyLoopForm_exposed_only (e : Nat) (he : e > 0) :
    classifyLoopForm e 0 = .exposedRecord := by
  have hne : e ≠ 0 := Nat.ne_of_gt he
  simp [classifyLoopForm, hne]

/-! ## 8. Master Soundness Theorem -/

/-- Master soundness theorem for explicit `.acc` / `.acc'` dot-prefixed loop field bindings:
    1. Every `.x` read and `.x'` write of a loop-exposed field resolves unambiguously to
       `genAccumRead x` / `genAccumWrite x` and never to `outerLocalSlot` or `stepLocalSlot`.
    2. Writing `.x' = rhs` updates `genNext` only, never clobbering `genPrev` mid-step.
    3. Multi-iteration execution preserves `outer` verbatim and is completely non-interferent
       with respect to arbitrary outer-environment substitutions.
    4. Final exposed-record extraction reads `genPrev` for every exposed field and hides all
       private fields, independently of `outer`. -/
theorem master_dot_acc_explicit_soundness
    (exp : DotExposure) (body : List LoopStmt) (n : Nat)
    (st st' : LoopState) (outer' : Env) (x : Ident)
    (hexp : isGenExposed exp x = true)
    (hgenBody : BodyUsesOnlyGen exp body)
    (hrun : runLoopSteps exp body n st = some st') :
    resolveRead exp st.stepLocals st.outer (.dotField x) = .genAccumRead x ∧
    resolveWrite exp (.dotPrimedUpdate x) = .genAccumWrite x ∧
    (∀ y, resolveRead exp st.stepLocals st.outer (.dotField x) ≠ .outerLocalSlot y) ∧
    (∀ y, resolveWrite exp (.dotPrimedUpdate x) ≠ .outerLocalSlot y) ∧
    st'.outer = st.outer ∧
    runLoopSteps exp body n { st with outer := outer' } = some { st' with outer := outer' } ∧
    extractExposedRecord exp { st' with outer := outer' } = extractExposedRecord exp st' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact resolveRead_dotField_unambiguous exp st.stepLocals st.outer x hexp
  · exact resolveWrite_dotPrimed_unambiguous exp x hexp
  · intro y; exact resolveRead_dotField_never_outer exp st.stepLocals st.outer x y
  · intro y; exact resolveWrite_dotPrimed_never_outer exp x y
  · exact runLoopSteps_preserves_outer exp body n st st' hrun
  · rw [runLoopSteps_outer_noninterference exp body n st outer' hgenBody, hrun]
    rfl
  · rfl

/-! ## 9. Concrete Negative-Control Refutation Theorems (`¬ ...`) -/

/-- Buggy variant 1: resolves `.x` by checking `outerEnv` BEFORE the generation accumulator. -/
def buggyResolveReadOuterFirst (exp : DotExposure) (stepLocals outerEnv : Env) :
    FieldRef → BindingTarget
  | .dotField x =>
      if envHas outerEnv x then .outerLocalSlot x
      else if isGenExposed exp x then .genAccumRead x
      else .unboundError x
  | r => resolveRead exp stepLocals outerEnv r

theorem neg_ctrl_buggy_outer_first_read :
    ¬ (∀ exp sl outer x, isGenExposed exp x = true →
        buggyResolveReadOuterFirst exp sl outer (.dotField x) = .genAccumRead x) := by
  intro hall
  let exp : DotExposure := ⟨["acc"], ["acc"], [], []⟩
  have h := hall exp [] [("acc", 999)] "acc" (by decide)
  simp [buggyResolveReadOuterFirst, envHas, envLookup] at h

/-- Buggy variant 2: resolves `.x` by checking `stepLocals` BEFORE the generation accumulator. -/
def buggyResolveReadStepFirst (exp : DotExposure) (stepLocals outerEnv : Env) :
    FieldRef → BindingTarget
  | .dotField x =>
      if envHas stepLocals x then .stepLocalSlot x
      else if isGenExposed exp x then .genAccumRead x
      else .unboundError x
  | r => resolveRead exp stepLocals outerEnv r

theorem neg_ctrl_buggy_step_local_shadows_dot :
    ¬ (∀ exp sl outer x, isGenExposed exp x = true →
        buggyResolveReadStepFirst exp sl outer (.dotField x) = .genAccumRead x) := by
  intro hall
  let exp : DotExposure := ⟨["acc"], ["acc"], [], []⟩
  have h := hall exp [("acc", 42)] [] "acc" (by decide)
  simp [buggyResolveReadStepFirst, envHas, envLookup] at h

/-- Buggy variant 3: writes `.x' = e` into `outer` whenever `x` exists in `outer`. -/
def buggyExecWriteOuter (exp : DotExposure) (st : LoopState) : LoopStmt → Option LoopState
  | .bind (.dotPrimedUpdate x) rhs =>
      match evalExpr exp st rhs with
      | none => none
      | some v =>
          if envHas st.outer x then
            some { st with outer := envSet st.outer x v }
          else if isGenExposed exp x then
            some { st with genNext := envSet st.genNext x v }
          else none
  | s => execStmt exp st s

theorem neg_ctrl_buggy_write_mutates_outer :
    ¬ (∀ exp st s st', buggyExecWriteOuter exp st s = some st' → st'.outer = st.outer) := by
  intro hall
  let exp : DotExposure := ⟨["acc"], ["acc"], [], []⟩
  let st : LoopState := ⟨[("acc", 999)], [("acc", 0)], [], []⟩
  let s : LoopStmt := .bind (.dotPrimedUpdate "acc") (.lit 10)
  have hrun : buggyExecWriteOuter exp st s = some ⟨[("acc", 10)], [("acc", 0)], [], []⟩ := by
    rfl
  have heq := hall exp st s ⟨[("acc", 10)], [("acc", 0)], [], []⟩ hrun
  simp [st] at heq

/-- Buggy variant 4: mutates `genPrev` in place on `.x' = e`, clobbering step `t - 1` mid-step. -/
def buggyExecInPlaceGenPrev (exp : DotExposure) (st : LoopState) : LoopStmt → Option LoopState
  | .bind (.dotPrimedUpdate x) rhs =>
      match evalExpr exp st rhs with
      | none => none
      | some v =>
          if isGenExposed exp x then
            some { st with genPrev := envSet st.genPrev x v }
          else none
  | s => execStmt exp st s

theorem neg_ctrl_buggy_inplace_clobbers_prev :
    ¬ (∀ exp st x rhs st', isGenExposed exp x = true →
        buggyExecInPlaceGenPrev exp st (.bind (.dotPrimedUpdate x) rhs) = some st' →
        st'.genPrev = st.genPrev) := by
  intro hall
  let exp : DotExposure := ⟨["acc"], ["acc"], [], []⟩
  let st : LoopState := ⟨[], [("acc", 0)], [], []⟩
  have hrun :
      buggyExecInPlaceGenPrev exp st (.bind (.dotPrimedUpdate "acc") (.lit 7)) =
        some ⟨[], [("acc", 7)], [], []⟩ := by
    rfl
  have heq := hall exp st "acc" (.lit 7) ⟨[], [("acc", 7)], [], []⟩ (by decide) hrun
  simp [st] at heq

/-- Buggy variant 5: drops unwritten generation variables on commit instead of carrying forward. -/
def buggyCommitNoCarry (st : LoopState) : LoopState :=
  { outer := st.outer, genPrev := st.genNext, genNext := [], stepLocals := [] }

theorem neg_ctrl_buggy_missing_carry_forward :
    ¬ (∀ (exp : DotExposure) st x, x ∈ exp.genVars → envLookup st.genNext x = none →
        envLookup (buggyCommitNoCarry st).genPrev x = envLookup st.genPrev x) := by
  intro hall
  let exp : DotExposure := ⟨["acc", "flag"], ["acc", "flag"], [], []⟩
  let st : LoopState := ⟨[], [("acc", 5), ("flag", 1)], [("acc", 10)], []⟩
  have h := hall exp st "flag" (by decide) (by rfl)
  simp [buggyCommitNoCarry, envLookup, st] at h

/-- Buggy variant 6: permits mixing dot-exposed fields with bare trailing expressions. -/
def buggyClassifyAllowMix (exposedCount bareCount : Nat) : LoopBlockForm :=
  if exposedCount > 0 then .exposedRecord
  else if bareCount > 0 then .bareExpr
  else .empty

theorem neg_ctrl_buggy_unrestricted_form_mix :
    ¬ (∀ e b, e > 0 → b > 0 → buggyClassifyAllowMix e b = .errorBareWithExposed) := by
  intro hall
  have h := hall 1 1 (by decide) (by decide)
  simp [buggyClassifyAllowMix] at h

/-! ## 10. Executable `rfl` / `decide` Witnesses -/

/-- Witness 1: 4 iterations of `initial .acc = 0; .acc' = .acc + 10` with outer `acc = 999`
    yields exposed record `[("acc", 40)]` and preserves outer `acc = 999`. -/
theorem witness_dot_acc_ignores_outer_999 :
    let exp : DotExposure := ⟨["acc"], ["acc"], [], []⟩
    let body : List LoopStmt :=
      [.bind (.dotPrimedUpdate "acc") (.add (.ref (.dotField "acc")) (.lit 10))]
    let initSt : LoopState := ⟨[("acc", 999)], [("acc", 0)], [], []⟩
    (runLoopSteps exp body 4 initSt).map (fun s => (extractExposedRecord exp s, s.outer)) =
      some ([("acc", 40)], [("acc", 999)]) := by
  rfl

/-- Witness 2: 6 iterations of Fibonacci (`prev' = curr; curr' = prev + curr`) with colliding
    outer variables `prev = 777, curr = 888` produces `(prev = 8, curr = 13)` with zero mid-step
    clobbering and outer variables preserved verbatim. -/
theorem witness_fib_no_midstep_clobber :
    let exp : DotExposure := ⟨["prev", "curr"], ["prev", "curr"], [], []⟩
    let body : List LoopStmt :=
      [ .bind (.dotPrimedUpdate "prev") (.ref (.dotField "curr")),
        .bind (.dotPrimedUpdate "curr") (.add (.ref (.dotField "prev")) (.ref (.dotField "curr"))) ]
    let initSt : LoopState :=
      ⟨[("prev", 777), ("curr", 888)], [("prev", 0), ("curr", 1)], [], []⟩
    (runLoopSteps exp body 6 initSt).map (fun s => (extractExposedRecord exp s, s.outer)) =
      some ([("prev", 8), ("curr", 13)], [("prev", 777), ("curr", 888)]) := by
  rfl

/-- Witness 3: Unwritten `.flag` carries forward unchanged across 3 iterations while `.acc` updates. -/
theorem witness_carry_forward_conditional :
    let exp : DotExposure := ⟨["acc", "flag"], ["acc", "flag"], [], []⟩
    let body : List LoopStmt :=
      [.bind (.dotPrimedUpdate "acc") (.add (.ref (.dotField "acc")) (.ref (.dotField "flag")))]
    let initSt : LoopState := ⟨[("flag", -99)], [("acc", 1), ("flag", 5)], [], []⟩
    (runLoopSteps exp body 3 initSt).map (fun s => extractExposedRecord exp s) =
      some [("acc", 16), ("flag", 5)] := by
  rfl

/-- Witness 4: Private generation accumulator `helper` is excluded from `extractExposedRecord`. -/
theorem witness_private_gen_hidden_from_record :
    let exp : DotExposure := ⟨["acc", "helper"], ["acc"], [], []⟩
    let body : List LoopStmt :=
      [ .bind (.primedUpdate "helper") (.add (.ref (.bareVar "helper")) (.lit 2)),
        .bind (.dotPrimedUpdate "acc") (.add (.ref (.dotField "acc")) (.ref (.bareVar "helper"))) ]
    let initSt : LoopState := ⟨[], [("acc", 0), ("helper", 1)], [], []⟩
    (runLoopSteps exp body 3 initSt).map
        (fun s => (envLookup (extractExposedRecord exp s) "acc",
                   envLookup (extractExposedRecord exp s) "helper")) =
      some (some 9, none) := by
  rfl

/-- Witness 5: Non-colliding outer local `scale = 5` remains readable via `bareVar "scale"`
    while colliding outer `acc = 999` is ignored by `.acc`. -/
theorem witness_outer_read_non_gen_var :
    let exp : DotExposure := ⟨["acc"], ["acc"], [], []⟩
    let body : List LoopStmt :=
      [.bind (.dotPrimedUpdate "acc") (.add (.ref (.dotField "acc")) (.ref (.bareVar "scale")))]
    let initSt : LoopState := ⟨[("acc", 999), ("scale", 5)], [("acc", 2)], [], []⟩
    (runLoopSteps exp body 4 initSt).map (fun s => extractExposedRecord exp s) =
      some [("acc", 22)] := by
  rfl

/-- Witness 6: Reading `.secret` when `"secret"` is not dot-exposed fails statically. -/
theorem witness_reject_unexposed_dot_field :
    resolveRead ⟨["acc"], ["acc"], [], []⟩ [] [("secret", 123)] (.dotField "secret") =
      .unboundError "secret" := by
  decide

/-- Witness 7: Writing `localBind "acc"` when `"acc"` is a loop gen var fails statically. -/
theorem witness_reject_local_bind_on_gen_var :
    resolveWrite ⟨["acc"], ["acc"], [], []⟩ (.localBind "acc") = .unboundError "acc" := by
  decide

/-- Witness 8: Mixing exposed fields and bare trailing expressions yields `errorBareWithExposed`. -/
theorem witness_bare_with_exposed_rejected :
    classifyLoopForm 1 1 = .errorBareWithExposed := by
  rfl

end ExplicitDotFieldLoopBindingSound
