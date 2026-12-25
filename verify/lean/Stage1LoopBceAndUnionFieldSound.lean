/-
  Wave 38 — Stage 1 Lexically Scoped Loop-Bound BCE (Audit S6c) &
  Tag-Dispatched Union Field Access (Audit S13) Soundness Proofs.

  Models:
  1. `zed/selfhost/stage1_driver/lower_bce.zed` + lexical scope restoration in
     `lower_steps_ctrl.zed` (`if`/`else`) and `lower_steps_loop.zed` (`loop`/`while`):
     - Proves `bcePropagateCond` and `bcePropagateOptCond` preserve the environment
       soundness invariant (`0 ≤ v` for nonneg entries, `0 ≤ v < arr.len` for BCE entries).
     - Proves any index `i` with `bceIsValProved env arr i = true` is guaranteed in-bounds
       (zero `#outOfBounds` possible) and unchecked indexing matches checked indexing.
     - Proves lexical scope isolation: facts proved inside an `if` condition or `loop`
       condition NEVER leak to `else`, post-`if`, or post-`loop` environments.
  2. `zed/selfhost/stage1_driver/lower_field.zed` (`lower_tagged_union_field`):
     - Proves union field projection `u.f` succeeds iff EVERY variant in `u`'s concrete
       union type defines field `f` (strict `E_UNKNOWN_FIELD` rejection otherwise).
     - Proves tag-dispatched load chains (`emit_dispatch_word` / `emit_dispatch_tagged`)
       and the `same_layout` direct-load fast path always read the exact byte offset
       (`fpos * 8`) or scalarized direct word for the active runtime variant.

  Standalone zero-trust Lean 4 proof (zero imports, zero custom axioms).
-/

namespace ZedVerify.Stage1LoopBceAndUnionFieldSound

/-! ============================================================================
    PART 1: STAGE 1 LEXICALLY SCOPED LOOP-BOUND BCE (`lower_bce.zed`, Audit S6c)
    ============================================================================ -/

/-- Interned variable identifier. -/
abbrev VarId := Nat

/-- SSA integer value register identifier. -/
abbrev VReg := Nat

/-- SSA array pointer value register identifier. -/
abbrev ArrPtr := Nat

/-- Lowered value representation matching `LowerVal` in `lower_frames.zed`. -/
inductive LowerVal where
  | intVal (vreg : VReg)
  | arrVal (ptr : ArrPtr)
  | other
  deriving DecidableEq, Repr

/-- Dynamic runtime state mapping SSA integer vregs to integers and array pointers to elements. -/
structure DynState where
  vregVal : VReg → Int
  arrElems : ArrPtr → List Int

/-- Runtime length of array `ap` in state `s`. -/
def DynState.arrLen (s : DynState) (ap : ArrPtr) : Nat :=
  (s.arrElems ap).length

/-- Lexical lowering environment matching `LowerSt.env` with `__s1_nonneg:` and `__s1_bce:` entries. -/
structure LowerEnv where
  vars : VarId → Option LowerVal
  nonneg : List VReg
  bce : List (ArrPtr × VReg)

/-- Soundness invariant linking lexical BCE/nonneg facts in `env` to dynamic state `s`. -/
def EnvSound (env : LowerEnv) (s : DynState) : Prop :=
  (∀ v, v ∈ env.nonneg → (0 : Int) ≤ s.vregVal v) ∧
  (∀ p, p ∈ env.bce → (0 : Int) ≤ s.vregVal p.2 ∧ s.vregVal p.2 < Int.ofNat (s.arrLen p.1))

/-- Condition AST subset inspected by `lower_bce.zed`. -/
inductive CondExpr where
  | geLit (x : VarId) (c : Int)
  | leLit (c : Int) (x : VarId)
  | gtLit (x : VarId) (c : Int)
  | ltLit (c : Int) (x : VarId)
  | ltArrLen (x : VarId) (arr : VarId)
  | gtArrLen (arr : VarId) (x : VarId)
  | and (lhs rhs : CondExpr)
  | other (b : Bool)
  deriving DecidableEq, Repr

/-- Lookup SSA integer vreg for variable `x` in `env` (models `name_int_vreg`). -/
def nameIntVreg (env : LowerEnv) (x : VarId) : Option VReg :=
  match env.vars x with
  | some (.intVal v) => some v
  | _ => none

/-- Lookup SSA array pointer vreg for `arr.len` in `env` (models `arr_len_vreg`). -/
def arrLenVreg (env : LowerEnv) (arr : VarId) : Option ArrPtr :=
  match env.vars arr with
  | some (.arrVal ap) => some ap
  | _ => none

/-- Dynamic boolean evaluation of a condition expression under `env` and runtime state `s`. -/
def evalCond (env : LowerEnv) (s : DynState) : CondExpr → Bool
  | .geLit x c =>
      match nameIntVreg env x with
      | some v => decide (s.vregVal v ≥ c)
      | none => false
  | .leLit c x =>
      match nameIntVreg env x with
      | some v => decide (c ≤ s.vregVal v)
      | none => false
  | .gtLit x c =>
      match nameIntVreg env x with
      | some v => decide (s.vregVal v > c)
      | none => false
  | .ltLit c x =>
      match nameIntVreg env x with
      | some v => decide (c < s.vregVal v)
      | none => false
  | .ltArrLen x arr =>
      match nameIntVreg env x, arrLenVreg env arr with
      | some iv, some ap => decide (s.vregVal iv < Int.ofNat (s.arrLen ap))
      | _, _ => false
  | .gtArrLen arr x =>
      match arrLenVreg env arr, nameIntVreg env x with
      | some ap, some iv => decide (Int.ofNat (s.arrLen ap) > s.vregVal iv)
      | _, _ => false
  | .and lhs rhs => evalCond env s lhs && evalCond env s rhs
  | .other b => b

/-- Flattens top-level `&&` conjunctions (models `collect_and_conjuncts` in `lower_bce.zed`). -/
def collectAndConjuncts : CondExpr → List CondExpr
  | .and lhs rhs => collectAndConjuncts lhs ++ collectAndConjuncts rhs
  | e => [e]

/-- Records a `loop k` step variable (guaranteed `k ≥ 0`) in `env.nonneg` (`bce_record_step_var`). -/
def bceRecordStepVar (env : LowerEnv) (stepVar : Option VarId) : LowerEnv :=
  match stepVar with
  | none => env
  | some x =>
      match nameIntVreg env x with
      | some iv => { env with nonneg := iv :: env.nonneg }
      | none => env

/-- Runtime guarantee for a `loop` step variable (`k` starts at 0 and increments monotonically). -/
def StepVarNonneg (env : LowerEnv) (s : DynState) (stepVar : Option VarId) : Prop :=
  match stepVar with
  | none => True
  | some x =>
      match nameIntVreg env x with
      | some iv => (0 : Int) ≤ s.vregVal iv
      | none => True

/-- Single conjunct step of Pass 1 (`lower_bce.zed` lines 133–157): extract `v ≥ 0` facts. -/
def bcePass1Step (cur : LowerEnv) (c : CondExpr) : LowerEnv :=
  let nv : Option VReg :=
    match c with
    | .geLit x k => if k ≥ 0 then nameIntVreg cur x else none
    | .leLit k x => if k ≥ 0 then nameIntVreg cur x else none
    | .gtLit x k => if k ≥ -1 then nameIntVreg cur x else none
    | .ltLit k x => if k ≥ -1 then nameIntVreg cur x else none
    | _ => none
  match nv with
  | some v => { cur with nonneg := v :: cur.nonneg }
  | none => cur

/-- Pass 1 over flattened conjuncts: accumulate proven non-negative vregs. -/
def bcePass1 (env : LowerEnv) (cs : List CondExpr) : LowerEnv :=
  cs.foldl bcePass1Step env

/-- Single conjunct step of Pass 2 (`lower_bce.zed` lines 162–174): extract `idx < arr.len` facts
    only when `idx` is already proven non-negative in `cur.nonneg`. -/
def bcePass2Step (cur : LowerEnv) (c : CondExpr) : LowerEnv :=
  let pair : Option (ArrPtr × VReg) :=
    match c with
    | .ltArrLen x arr =>
        match nameIntVreg cur x, arrLenVreg cur arr with
        | some iv, some ap => some (ap, iv)
        | _, _ => none
    | .gtArrLen arr x =>
        match nameIntVreg cur x, arrLenVreg cur arr with
        | some iv, some ap => some (ap, iv)
        | _, _ => none
    | _ => none
  match pair with
  | some (ap, iv) =>
      if iv ∈ cur.nonneg then { cur with bce := (ap, iv) :: cur.bce } else cur
  | none => cur

/-- Pass 2 over flattened conjuncts: accumulate proven in-bounds `(arr_ptr, idx_vreg)` pairs. -/
def bcePass2 (env : LowerEnv) (cs : List CondExpr) : LowerEnv :=
  cs.foldl bcePass2Step env

/-- Full condition BCE propagation (`bce_propagate_cond` in `lower_bce.zed`). -/
def bcePropagateCond (env : LowerEnv) (cond : CondExpr) (stepVar : Option VarId) : LowerEnv :=
  let e0 := bceRecordStepVar env stepVar
  let cs := collectAndConjuncts cond
  let e1 := bcePass1 e0 cs
  bcePass2 e1 cs

/-- Optional condition BCE propagation (`bce_propagate_opt_cond` in `lower_bce.zed`). -/
def bcePropagateOptCond (env : LowerEnv) (condOpt : Option CondExpr) (stepVar : Option VarId) :
    LowerEnv :=
  match condOpt with
  | none => bceRecordStepVar env stepVar
  | some wc => bcePropagateCond env wc stepVar

/-- Query whether indexing `recv` at `idxLv` is statically proven in-bounds (`bce_is_val_proved`). -/
def bceIsValProved (env : LowerEnv) (recv idxLv : LowerVal) : Bool :=
  match recv, idxLv with
  | .arrVal ap, .intVal iv => decide ((ap, iv) ∈ env.bce)
  | _, _ => false

/-- Result of an array indexing operation (either element value or `#outOfBounds`). -/
inductive IndexResult where
  | ok (val : Int)
  | outOfBounds
  deriving DecidableEq, Repr

/-- Checked array indexing semantics: returns `#outOfBounds` if `idx < 0` or `idx ≥ arr.len`. -/
private theorem int_toNat_lt_of_bounds (idx : Int) (n : Nat)
    (h0 : (0 : Int) ≤ idx) (hlt : idx < Int.ofNat n) : idx.toNat < n := by
  cases idx with
  | ofNat k => exact Int.ofNat_lt.mp hlt
  | negSucc k => exact False.elim (Int.not_le.mpr (Int.negSucc_lt_zero k) h0)

/-- Checked array indexing semantics: returns `#outOfBounds` if `idx < 0` or `idx ≥ arr.len`. -/
def checkedIndex (s : DynState) (ap : ArrPtr) (idx : Int) : IndexResult :=
  if h : (0 : Int) ≤ idx ∧ idx < Int.ofNat (s.arrLen ap) then
    have hlt : idx.toNat < (s.arrElems ap).length :=
      int_toNat_lt_of_bounds idx (s.arrElems ap).length h.1 h.2
    .ok ((s.arrElems ap)[idx.toNat]'hlt)
  else
    .outOfBounds

/-- Unchecked array load emitted when BCE proves `0 ≤ idx < arr.len` (with proof obligation). -/
def uncheckedIndex (s : DynState) (ap : ArrPtr) (idx : Int)
    (h : (0 : Int) ≤ idx ∧ idx < Int.ofNat (s.arrLen ap)) : Int :=
  have hlt : idx.toNat < (s.arrElems ap).length :=
    int_toNat_lt_of_bounds idx (s.arrElems ap).length h.1 h.2
  (s.arrElems ap)[idx.toNat]'hlt

/-- Stage 1 lowered indexing semantics: uses unchecked load when `bceIsValProved`, else checked. -/
def loweredIndex (env : LowerEnv) (s : DynState) (hSound : EnvSound env s)
    (ap : ArrPtr) (iv : VReg) : IndexResult :=
  if hBce : bceIsValProved env (.arrVal ap) (.intVal iv) = true then
    have hMem : (ap, iv) ∈ env.bce := by
      simp [bceIsValProved] at hBce
      exact hBce
    .ok (uncheckedIndex s ap (s.vregVal iv) (hSound.2 (ap, iv) hMem))
  else
    checkedIndex s ap (s.vregVal iv)

/-! ### Helper Lemmas for Part 1 -/

private theorem bceRecordStepVar_vars (env : LowerEnv) (stepVar : Option VarId) :
    (bceRecordStepVar env stepVar).vars = env.vars := by
  cases stepVar with
  | none => rfl
  | some x =>
      simp only [bceRecordStepVar]
      cases nameIntVreg env x <;> rfl

private theorem bcePass1Step_vars (env : LowerEnv) (c : CondExpr) :
    (bcePass1Step env c).vars = env.vars := by
  simp only [bcePass1Step]
  split <;> rfl

private theorem bcePass1_vars (env : LowerEnv) (cs : List CondExpr) :
    (bcePass1 env cs).vars = env.vars := by
  induction cs generalizing env with
  | nil => rfl
  | cons c rest ih =>
      unfold bcePass1
      simp only [List.foldl_cons]
      exact (ih (bcePass1Step env c)).trans (bcePass1Step_vars env c)

private theorem bcePass2Step_vars (env : LowerEnv) (c : CondExpr) :
    (bcePass2Step env c).vars = env.vars := by
  simp only [bcePass2Step]
  split
  · split <;> rfl
  · rfl

private theorem bcePass2_vars (env : LowerEnv) (cs : List CondExpr) :
    (bcePass2 env cs).vars = env.vars := by
  induction cs generalizing env with
  | nil => rfl
  | cons c rest ih =>
      unfold bcePass2
      simp only [List.foldl_cons]
      exact (ih (bcePass2Step env c)).trans (bcePass2Step_vars env c)

private theorem evalCond_vars_ext (e1 e2 : LowerEnv) (s : DynState) (c : CondExpr)
    (hVars : e1.vars = e2.vars) :
    evalCond e1 s c = evalCond e2 s c := by
  induction c with
  | geLit x k => simp [evalCond, nameIntVreg, hVars]
  | leLit k x => simp [evalCond, nameIntVreg, hVars]
  | gtLit x k => simp [evalCond, nameIntVreg, hVars]
  | ltLit k x => simp [evalCond, nameIntVreg, hVars]
  | ltArrLen x a => simp [evalCond, nameIntVreg, arrLenVreg, hVars]
  | gtArrLen a x => simp [evalCond, nameIntVreg, arrLenVreg, hVars]
  | and l r ihl ihr => simp [evalCond, ihl, ihr]
  | other b => rfl

/-- Flattening `&&` preserves truth: every conjunct in `collectAndConjuncts cond` evaluates to `true`. -/
theorem collectAndConjuncts_sound (env : LowerEnv) (s : DynState) (cond : CondExpr)
    (hTrue : evalCond env s cond = true) :
    ∀ c, c ∈ collectAndConjuncts cond → evalCond env s c = true := by
  induction cond with
  | and lhs rhs ihl ihr =>
      simp only [evalCond, Bool.and_eq_true] at hTrue
      intro c hc
      simp only [collectAndConjuncts, List.mem_append] at hc
      cases hc with
      | inl hl => exact ihl hTrue.1 c hl
      | inr hr => exact ihr hTrue.2 c hr
  | geLit _ _ | leLit _ _ | gtLit _ _ | ltLit _ _ | ltArrLen _ _ | gtArrLen _ _ | other _ =>
      intro c hc
      simp only [collectAndConjuncts, List.mem_singleton] at hc
      subst hc
      exact hTrue

/-- `bceRecordStepVar` preserves `EnvSound` when the step variable is non-negative. -/
theorem bceRecordStepVar_sound (env : LowerEnv) (s : DynState) (stepVar : Option VarId)
    (hSound : EnvSound env s) (hStep : StepVarNonneg env s stepVar) :
    EnvSound (bceRecordStepVar env stepVar) s := by
  cases stepVar with
  | none => exact hSound
  | some x =>
      simp only [bceRecordStepVar]
      simp only [StepVarNonneg] at hStep
      cases hLookup : nameIntVreg env x with
      | none => exact hSound
      | some iv =>
          rw [hLookup] at hStep
          refine ⟨?_, hSound.2⟩
          intro v hv
          simp only [List.mem_cons] at hv
          cases hv with
          | inl hEq => subst hEq; exact hStep
          | inr hOld => exact hSound.1 v hOld

private theorem addNonneg_sound (env : LowerEnv) (s : DynState) (v : VReg)
    (hSound : EnvSound env s) (hv : (0 : Int) ≤ s.vregVal v) :
    EnvSound { env with nonneg := v :: env.nonneg } s := by
  refine ⟨?_, hSound.2⟩
  intro w hw
  simp only [List.mem_cons] at hw
  cases hw with
  | inl hEq => subst hEq; exact hv
  | inr hOld => exact hSound.1 w hOld

private theorem bcePass1Step_sound (env : LowerEnv) (s : DynState) (c : CondExpr)
    (hSound : EnvSound env s) (hTrue : evalCond env s c = true) :
    EnvSound (bcePass1Step env c) s := by
  cases c with
  | geLit x k =>
      unfold bcePass1Step
      dsimp only
      by_cases hk : k ≥ 0
      · simp only [hk, ↓reduceIte]
        cases hL : nameIntVreg env x with
        | none => exact hSound
        | some v =>
            simp only [evalCond, hL, decide_eq_true_eq] at hTrue
            exact addNonneg_sound env s v hSound (by omega)
      · simp only [hk, ↓reduceIte]
        exact hSound
  | leLit k x =>
      unfold bcePass1Step
      dsimp only
      by_cases hk : k ≥ 0
      · simp only [hk, ↓reduceIte]
        cases hL : nameIntVreg env x with
        | none => exact hSound
        | some v =>
            simp only [evalCond, hL, decide_eq_true_eq] at hTrue
            exact addNonneg_sound env s v hSound (by omega)
      · simp only [hk, ↓reduceIte]
        exact hSound
  | gtLit x k =>
      unfold bcePass1Step
      dsimp only
      by_cases hk : k ≥ -1
      · simp only [hk, ↓reduceIte]
        cases hL : nameIntVreg env x with
        | none => exact hSound
        | some v =>
            simp only [evalCond, hL, decide_eq_true_eq] at hTrue
            exact addNonneg_sound env s v hSound (by omega)
      · simp only [hk, ↓reduceIte]
        exact hSound
  | ltLit k x =>
      unfold bcePass1Step
      dsimp only
      by_cases hk : k ≥ -1
      · simp only [hk, ↓reduceIte]
        cases hL : nameIntVreg env x with
        | none => exact hSound
        | some v =>
            simp only [evalCond, hL, decide_eq_true_eq] at hTrue
            exact addNonneg_sound env s v hSound (by omega)
      · simp only [hk, ↓reduceIte]
        exact hSound
  | ltArrLen _ _ | gtArrLen _ _ | and _ _ | other _ =>
      exact hSound

private theorem bcePass1_sound (env : LowerEnv) (s : DynState) (cs : List CondExpr)
    (hSound : EnvSound env s) (hAll : ∀ c, c ∈ cs → evalCond env s c = true) :
    EnvSound (bcePass1 env cs) s := by
  induction cs generalizing env with
  | nil => exact hSound
  | cons c rest ih =>
      simp only [bcePass1, List.foldl_cons]
      have hc : evalCond env s c = true := hAll c (List.mem_cons_self ..)
      have hNext := bcePass1Step_sound env s c hSound hc
      apply ih (bcePass1Step env c) hNext
      intro r hr
      rw [evalCond_vars_ext (bcePass1Step env c) env s r (bcePass1Step_vars env c)]
      exact hAll r (List.mem_cons_of_mem c hr)

private theorem bcePass2Step_sound (env : LowerEnv) (s : DynState) (c : CondExpr)
    (hSound : EnvSound env s) (hTrue : evalCond env s c = true) :
    EnvSound (bcePass2Step env c) s := by
  cases c with
  | ltArrLen x arr =>
      simp only [bcePass2Step]
      cases hIv : nameIntVreg env x with
      | none => exact hSound
      | some iv =>
          cases hAp : arrLenVreg env arr with
          | none => exact hSound
          | some ap =>
              dsimp only
              split
              · rename_i hNn
                simp only [evalCond, hIv, hAp, decide_eq_true_eq] at hTrue
                refine ⟨hSound.1, ?_⟩
                intro p hp
                simp only [List.mem_cons] at hp
                cases hp with
                | inl hEq =>
                    subst hEq
                    exact ⟨hSound.1 iv hNn, hTrue⟩
                | inr hOld => exact hSound.2 p hOld
              · exact hSound
  | gtArrLen arr x =>
      simp only [bcePass2Step]
      cases hIv : nameIntVreg env x with
      | none => exact hSound
      | some iv =>
          cases hAp : arrLenVreg env arr with
          | none => exact hSound
          | some ap =>
              dsimp only
              split
              · rename_i hNn
                simp only [evalCond, hAp, hIv, decide_eq_true_eq] at hTrue
                refine ⟨hSound.1, ?_⟩
                intro p hp
                simp only [List.mem_cons] at hp
                cases hp with
                | inl hEq =>
                    subst hEq
                    exact ⟨hSound.1 iv hNn, hTrue⟩
                | inr hOld => exact hSound.2 p hOld
              · exact hSound
  | geLit _ _ | leLit _ _ | gtLit _ _ | ltLit _ _ | and _ _ | other _ =>
      exact hSound

private theorem bcePass2_sound (env : LowerEnv) (s : DynState) (cs : List CondExpr)
    (hSound : EnvSound env s) (hAll : ∀ c, c ∈ cs → evalCond env s c = true) :
    EnvSound (bcePass2 env cs) s := by
  induction cs generalizing env with
  | nil => exact hSound
  | cons c rest ih =>
      simp only [bcePass2, List.foldl_cons]
      have hc : evalCond env s c = true := hAll c (List.mem_cons_self ..)
      have hNext := bcePass2Step_sound env s c hSound hc
      apply ih (bcePass2Step env c) hNext
      intro r hr
      rw [evalCond_vars_ext (bcePass2Step env c) env s r (bcePass2Step_vars env c)]
      exact hAll r (List.mem_cons_of_mem c hr)

/-! ### Main Theorems — Part 1 (Loop-Bound BCE & Lexical Scope Isolation) -/

/-- **Theorem 1 (`bce_propagate_cond_sound`)**:
    Propagating a true `while`/`if` condition (and optional non-negative `loop` step variable)
    via `bcePropagateCond` preserves `EnvSound`. -/
theorem bce_propagate_cond_sound (env : LowerEnv) (s : DynState)
    (cond : CondExpr) (stepVar : Option VarId)
    (hSound : EnvSound env s)
    (hStep : StepVarNonneg env s stepVar)
    (hCond : evalCond env s cond = true) :
    EnvSound (bcePropagateCond env cond stepVar) s := by
  unfold bcePropagateCond
  have hE0 : EnvSound (bceRecordStepVar env stepVar) s :=
    bceRecordStepVar_sound env s stepVar hSound hStep
  have hAll0 : ∀ c, c ∈ collectAndConjuncts cond →
      evalCond (bceRecordStepVar env stepVar) s c = true := by
    intro c hc
    rw [evalCond_vars_ext (bceRecordStepVar env stepVar) env s c (bceRecordStepVar_vars env stepVar)]
    exact collectAndConjuncts_sound env s cond hCond c hc
  have hE1 : EnvSound (bcePass1 (bceRecordStepVar env stepVar) (collectAndConjuncts cond)) s :=
    bcePass1_sound (bceRecordStepVar env stepVar) s (collectAndConjuncts cond) hE0 hAll0
  apply bcePass2_sound _ s (collectAndConjuncts cond) hE1
  intro c hc
  rw [evalCond_vars_ext _ (bceRecordStepVar env stepVar) s c (bcePass1_vars _ _)]
  exact hAll0 c hc

/--
info: 'ZedVerify.Stage1LoopBceAndUnionFieldSound.bce_propagate_cond_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1LoopBceAndUnionFieldSound.bce_propagate_cond_sound

/-- **Theorem 2 (`bce_propagate_opt_cond_sound`)**:
    `bcePropagateOptCond` preserves `EnvSound` whether a `while` condition is present or absent. -/
theorem bce_propagate_opt_cond_sound (env : LowerEnv) (s : DynState)
    (condOpt : Option CondExpr) (stepVar : Option VarId)
    (hSound : EnvSound env s)
    (hStep : StepVarNonneg env s stepVar)
    (hCond : ∀ wc, condOpt = some wc → evalCond env s wc = true) :
    EnvSound (bcePropagateOptCond env condOpt stepVar) s := by
  cases condOpt with
  | none => exact bceRecordStepVar_sound env s stepVar hSound hStep
  | some wc => exact bce_propagate_cond_sound env s wc stepVar hSound hStep (hCond wc rfl)

/--
info: 'ZedVerify.Stage1LoopBceAndUnionFieldSound.bce_propagate_opt_cond_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1LoopBceAndUnionFieldSound.bce_propagate_opt_cond_sound

/-- **Theorem 3 (`bce_proved_index_guaranteed_in_bounds_and_no_oob`)**:
    Any index `iv` proved in-bounds for `ap` in a sound lexical environment `env` satisfies:
    (1) `0 ≤ s.vregVal iv ∧ s.vregVal iv < s.arrLen ap`,
    (2) `checkedIndex s ap (s.vregVal iv) ≠ .outOfBounds` (zero `#outOfBounds` possible), and
    (3) `loweredIndex env s hSound ap iv = checkedIndex s ap (s.vregVal iv)` (exact semantic
        equivalence between elided unchecked load and checked load). -/
theorem bce_proved_index_guaranteed_in_bounds_and_no_oob
    (env : LowerEnv) (s : DynState) (hSound : EnvSound env s)
    (ap : ArrPtr) (iv : VReg)
    (hProved : bceIsValProved env (.arrVal ap) (.intVal iv) = true) :
    ((0 : Int) ≤ s.vregVal iv ∧ s.vregVal iv < Int.ofNat (s.arrLen ap)) ∧
    checkedIndex s ap (s.vregVal iv) ≠ .outOfBounds ∧
    loweredIndex env s hSound ap iv = checkedIndex s ap (s.vregVal iv) := by
  have hMem : (ap, iv) ∈ env.bce := by
    simp [bceIsValProved] at hProved
    exact hProved
  have hBounds : (0 : Int) ≤ s.vregVal iv ∧ s.vregVal iv < Int.ofNat (s.arrLen ap) :=
    hSound.2 (ap, iv) hMem
  refine ⟨hBounds, ?_, ?_⟩
  · unfold checkedIndex
    simp only [hBounds, and_self, ↓reduceDIte]
    intro hC
    cases hC
  · unfold loweredIndex checkedIndex uncheckedIndex
    simp only [hProved, hBounds, and_self, ↓reduceDIte]

/--
info: 'ZedVerify.Stage1LoopBceAndUnionFieldSound.bce_proved_index_guaranteed_in_bounds_and_no_oob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1LoopBceAndUnionFieldSound.bce_proved_index_guaranteed_in_bounds_and_no_oob

/-- **Theorem 4 (`bce_lowered_index_always_equiv_checked`)**:
    For ANY `(ap, iv)` (whether BCE fired or not), `loweredIndex` is semantically identical
    to `checkedIndex`. -/
theorem bce_lowered_index_always_equiv_checked
    (env : LowerEnv) (s : DynState) (hSound : EnvSound env s)
    (ap : ArrPtr) (iv : VReg) :
    loweredIndex env s hSound ap iv = checkedIndex s ap (s.vregVal iv) := by
  by_cases h : bceIsValProved env (.arrVal ap) (.intVal iv) = true
  · exact (bce_proved_index_guaranteed_in_bounds_and_no_oob env s hSound ap iv h).2.2
  · simp [loweredIndex, h]

/--
info: 'ZedVerify.Stage1LoopBceAndUnionFieldSound.bce_lowered_index_always_equiv_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1LoopBceAndUnionFieldSound.bce_lowered_index_always_equiv_checked

/-! ### Lexical Scope Isolation (`lower_steps_ctrl.zed` & `lower_steps_loop.zed`) -/

/-- Lexical scope frame for `if cond { then_branch } else { else_branch }` matching
    `IfThenFrame` in `lower_steps_ctrl.zed`:
    - `thenEnv` receives `bcePropagateCond baseEnv cond none`.
    - `elseEnv` restores `baseEnv` (zero `then`-branch BCE leakage).
    - `joinEnv` restores `baseEnv`'s `nonneg` and `bce` sets (zero post-`if` leakage). -/
structure IfScopeEnvs where
  thenEnv : LowerEnv
  elseEnv : LowerEnv
  joinEnv : LowerEnv

def lowerIfScope (baseEnv : LowerEnv) (cond : CondExpr)
    (joinVars : VarId → Option LowerVal) : IfScopeEnvs :=
  { thenEnv := bcePropagateCond baseEnv cond none
    elseEnv := baseEnv
    joinEnv := { vars := joinVars, nonneg := baseEnv.nonneg, bce := baseEnv.bce } }

/-- Lexical scope frame for `loop k { while cond; body }` matching `LoopInitFrame` /
    `LoopBodyFrame` in `lower_steps_loop.zed`:
    - `bodyEnv` receives `bcePropagateOptCond hdrEnv whileCond stepVar`.
    - `exitEnv` restores `outerEnv`'s `nonneg` and `bce` sets (zero post-`loop` leakage). -/
structure LoopScopeEnvs where
  bodyEnv : LowerEnv
  exitEnv : LowerEnv

def lowerLoopScope (outerEnv : LowerEnv) (hdrVars exitVars : VarId → Option LowerVal)
    (whileCond : Option CondExpr) (stepVar : Option VarId) : LoopScopeEnvs :=
  let hdrEnv : LowerEnv := { vars := hdrVars, nonneg := outerEnv.nonneg, bce := outerEnv.bce }
  { bodyEnv := bcePropagateOptCond hdrEnv whileCond stepVar
    exitEnv := { vars := exitVars, nonneg := outerEnv.nonneg, bce := outerEnv.bce } }

/-- **Theorem 5 (`bce_if_scope_no_leak`)**:
    Facts propagated into an `if` `then`-branch NEVER leak into the `else`-branch or
    into the post-`if` join environment: `else` and `join` prove a `(ap, iv)` pair iff
    `baseEnv` already proved it. -/
theorem bce_if_scope_no_leak (baseEnv : LowerEnv) (cond : CondExpr)
    (joinVars : VarId → Option LowerVal) (recv idxLv : LowerVal) :
    let sc := lowerIfScope baseEnv cond joinVars
    sc.elseEnv.bce = baseEnv.bce ∧
    sc.elseEnv.nonneg = baseEnv.nonneg ∧
    sc.joinEnv.bce = baseEnv.bce ∧
    sc.joinEnv.nonneg = baseEnv.nonneg ∧
    bceIsValProved sc.elseEnv recv idxLv = bceIsValProved baseEnv recv idxLv ∧
    bceIsValProved sc.joinEnv recv idxLv = bceIsValProved baseEnv recv idxLv := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  cases recv <;> cases idxLv <;> rfl

/--
info: 'ZedVerify.Stage1LoopBceAndUnionFieldSound.bce_if_scope_no_leak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1LoopBceAndUnionFieldSound.bce_if_scope_no_leak

/-- **Theorem 6 (`bce_loop_scope_no_leak`)**:
    Facts propagated into a `loop` body (both step-var nonneg and `while`-condition BCE)
    NEVER leak into the post-`loop` exit environment. -/
theorem bce_loop_scope_no_leak (outerEnv : LowerEnv)
    (hdrVars exitVars : VarId → Option LowerVal)
    (whileCond : Option CondExpr) (stepVar : Option VarId)
    (recv idxLv : LowerVal) :
    let sc := lowerLoopScope outerEnv hdrVars exitVars whileCond stepVar
    sc.exitEnv.bce = outerEnv.bce ∧
    sc.exitEnv.nonneg = outerEnv.nonneg ∧
    bceIsValProved sc.exitEnv recv idxLv = bceIsValProved outerEnv recv idxLv := by
  refine ⟨rfl, rfl, ?_⟩
  cases recv <;> cases idxLv <;> rfl

/--
info: 'ZedVerify.Stage1LoopBceAndUnionFieldSound.bce_loop_scope_no_leak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1LoopBceAndUnionFieldSound.bce_loop_scope_no_leak

/-- **Theorem 7 (`bce_nested_loop_if_no_leak`)**:
    Nesting an `if` inside a `loop` (or a `loop` inside an `if`) never leaks any inner
    bounds proofs to the enclosing outer scope after exit. -/
theorem bce_nested_loop_if_no_leak (outerEnv : LowerEnv)
    (hdrVars exitVars joinVars : VarId → Option LowerVal)
    (whileCond : Option CondExpr) (stepVar : Option VarId) (ifCond : CondExpr)
    (recv idxLv : LowerVal) :
    let loopSc := lowerLoopScope outerEnv hdrVars exitVars whileCond stepVar
    let innerIf := lowerIfScope loopSc.bodyEnv ifCond joinVars
    let outerIf := lowerIfScope outerEnv ifCond joinVars
    let innerLoop := lowerLoopScope outerIf.thenEnv hdrVars exitVars whileCond stepVar
    (innerIf.joinEnv.bce = loopSc.bodyEnv.bce ∧
     loopSc.exitEnv.bce = outerEnv.bce ∧
     bceIsValProved loopSc.exitEnv recv idxLv = bceIsValProved outerEnv recv idxLv) ∧
    (innerLoop.exitEnv.bce = outerIf.thenEnv.bce ∧
     outerIf.joinEnv.bce = outerEnv.bce ∧
     bceIsValProved outerIf.joinEnv recv idxLv = bceIsValProved outerEnv recv idxLv) := by
  refine ⟨⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩⟩ <;> (cases recv <;> cases idxLv <;> rfl)

/--
info: 'ZedVerify.Stage1LoopBceAndUnionFieldSound.bce_nested_loop_if_no_leak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1LoopBceAndUnionFieldSound.bce_nested_loop_if_no_leak

/-! ### Negative Controls — Part 1 (BCE) -/

/-- **Negative Control 1a (`neg_bce_upper_only_without_nonneg_rejected`)**:
    `i < arr.len` alone (without `i >= 0` or a `loop` step var) is NOT promoted to `env.bce`
    because negative `i = -1` satisfies `-1 < 4` yet causes `#outOfBounds`. -/
theorem neg_bce_upper_only_without_nonneg_rejected :
    let env0 : LowerEnv := {
      vars := fun x => if x == 0 then some (.intVal 10)
                       else if x == 1 then some (.arrVal 20)
                       else none
      nonneg := []
      bce := []
    }
    let sNeg : DynState := {
      vregVal := fun v => if v == 10 then (-1 : Int) else 0
      arrElems := fun ap => if ap == 20 then [100, 200, 300, 400] else []
    }
    let env1 := bcePropagateCond env0 (.ltArrLen 0 1) none
    evalCond env0 sNeg (.ltArrLen 0 1) = true ∧
    bceIsValProved env1 (.arrVal 20) (.intVal 10) = false ∧
    checkedIndex sNeg 20 (sNeg.vregVal 10) = .outOfBounds := by
  decide

/--
info: 'ZedVerify.Stage1LoopBceAndUnionFieldSound.neg_bce_upper_only_without_nonneg_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1LoopBceAndUnionFieldSound.neg_bce_upper_only_without_nonneg_rejected

/-- **Negative Control 1b (`neg_bce_ge_neg_one_not_nonneg`)**:
    `i >= -1 && i < arr.len` does NOT prove `i >= 0` (unlike `i > -1`), so `bcePropagateCond`
    refuses to elide the bounds check on `i = -1`. -/
theorem neg_bce_ge_neg_one_not_nonneg :
    let env0 : LowerEnv := {
      vars := fun x => if x == 0 then some (.intVal 10)
                       else if x == 1 then some (.arrVal 20)
                       else none
      nonneg := []
      bce := []
    }
    let envBad := bcePropagateCond env0 (.and (.geLit 0 (-1)) (.ltArrLen 0 1)) none
    let envGood := bcePropagateCond env0 (.and (.gtLit 0 (-1)) (.ltArrLen 0 1)) none
    bceIsValProved envBad (.arrVal 20) (.intVal 10) = false ∧
    bceIsValProved envGood (.arrVal 20) (.intVal 10) = true := by
  decide

/--
info: 'ZedVerify.Stage1LoopBceAndUnionFieldSound.neg_bce_ge_neg_one_not_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1LoopBceAndUnionFieldSound.neg_bce_ge_neg_one_not_nonneg

/-- **Negative Control 1c (`neg_bce_post_loop_exit_not_proved`)**:
    After exiting `loop k { while k < arr.len; ... }` at `k = arr.len = 3`, `k` is out of
    bounds (`checkedIndex = .outOfBounds`), and lexical scope restoration guarantees
    `bceIsValProved sc.exitEnv = false`. -/
theorem neg_bce_post_loop_exit_not_proved :
    let vars : VarId → Option LowerVal := fun x =>
      if x == 0 then some (.intVal 10)
      else if x == 1 then some (.arrVal 20)
      else none
    let outerEnv : LowerEnv := { vars := vars, nonneg := [], bce := [] }
    let sc := lowerLoopScope outerEnv vars vars (some (.ltArrLen 0 1)) (some 0)
    let sExit : DynState := {
      vregVal := fun v => if v == 10 then (3 : Int) else 0
      arrElems := fun ap => if ap == 20 then [7, 8, 9] else []
    }
    bceIsValProved sc.bodyEnv (.arrVal 20) (.intVal 10) = true ∧
    bceIsValProved sc.exitEnv (.arrVal 20) (.intVal 10) = false ∧
    checkedIndex sExit 20 (sExit.vregVal 10) = .outOfBounds := by
  decide

/--
info: 'ZedVerify.Stage1LoopBceAndUnionFieldSound.neg_bce_post_loop_exit_not_proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1LoopBceAndUnionFieldSound.neg_bce_post_loop_exit_not_proved


/-! ============================================================================
    PART 2: STAGE 1 TAG-DISPATCHED UNION FIELD ACCESS (`lower_field.zed`, Audit S13)
    ============================================================================ -/

/-- Interned field name identifier. -/
abbrev FieldId := Nat

/-- Concrete runtime union tag identifier (`s1_non_atom_tag_id` / `0`). -/
abbrev TagId := Nat

/-- Byte address / payload word. -/
abbrev Addr := Nat

/-- Machine word size in bytes (`RC_LAYOUT[#wordBytes] = 8`). -/
def WORD_BYTES : Nat := 8

/-- Simplified field word representation class (models `S1Type` + `s1_word_repr_eq`). -/
inductive FieldTy where
  | intTy
  | boolTy
  | ptrTy
  | taggedTy (id : Nat)
  deriving DecidableEq, Repr

/-- Concrete union variant layout (`#struct`, `#record`, or non-aggregate member). -/
structure VariantLayout where
  tagId : TagId
  isAggregate : Bool
  isDirectWord : Bool
  fields : List (FieldId × FieldTy)
  deriving DecidableEq, Repr

/-- Per-member resolved layout entry (`UnionFieldEntry` in `lower_field.zed`). -/
structure UnionFieldEntry where
  tagId : TagId
  isDirectWord : Bool
  fpos : Nat
  ft : FieldTy
  deriving DecidableEq, Repr

/-- Lookup field `f` in an ordered field list, returning `(position, fieldType)`. -/
def findFieldPos : List (FieldId × FieldTy) → FieldId → Nat → Option (Nat × FieldTy)
  | [], _, _ => none
  | (fid, fty) :: rest, f, idx =>
      if fid == f then some (idx, fty) else findFieldPos rest f (idx + 1)

/-- Resolves field `f` on one union variant `v`, or `none` (`#missing`) if absent or non-aggregate.
    Models `resolve_member_field` in `lower_field.zed` lines 43–67. -/
def resolveMemberField (v : VariantLayout) (f : FieldId) : Option UnionFieldEntry :=
  if !v.isAggregate then none
  else
    match findFieldPos v.fields f 0 with
    | none => none
    | some (fp, fty) => some { tagId := v.tagId, isDirectWord := v.isDirectWord, fpos := fp, ft := fty }

/-- Scans all variants in union `u` for field `f`. Returns `none` (`E_UNKNOWN_FIELD`) if `u` is
    empty or if ANY variant lacks field `f`. Models `lower_field.zed` lines 222–244. -/
def scanUnionFieldAux : List VariantLayout → FieldId → Option (List UnionFieldEntry)
  | [], _ => some []
  | v :: rest, f =>
      match resolveMemberField v f, scanUnionFieldAux rest f with
      | some ent, some ents => some (ent :: ents)
      | _, _ => none

def scanUnionField (u : List VariantLayout) (f : FieldId) : Option (List UnionFieldEntry) :=
  match u with
  | [] => none
  | _ => scanUnionFieldAux u f

/-- Checks whether every entry has the exact same `(fpos, isDirectWord, ft)` as the first entry.
    Models `scan.same_layout` in `lower_field.zed` lines 234–238. -/
def allSameLayout : List UnionFieldEntry → Bool
  | [] => false
  | e0 :: rest =>
      rest.all (fun e => e.fpos == e0.fpos && e.isDirectWord == e0.isDirectWord && e.ft == e0.ft)

/-- Byte-addressed heap memory model. -/
abbrev HeapMem := Addr → Int

/-- Loads one variant's field word from payload `ptr` according to `ent` (`load_entry_word`).
    If `ent.isDirectWord` (1-field scalarized struct), returns `ptr` directly;
    otherwise loads word at byte offset `ptr + ent.fpos * WORD_BYTES`. -/
def loadEntryWord (mem : HeapMem) (ptr : Addr) (ent : UnionFieldEntry) : Int :=
  if ent.isDirectWord then Int.ofNat ptr else mem (ptr + ent.fpos * WORD_BYTES)

/-- Operational semantics of the emitted tag-dispatch chain (`emit_dispatch_word` /
    `emit_dispatch_tagged` in `lower_field.zed` lines 79–195).
    Notice the last arm (`[last]`) falls through unconditionally (`is_last = k + 1 == entries.len`). -/
def execDispatchChain (mem : HeapMem) (tv : TagId) (ptr : Addr) :
    List UnionFieldEntry → Option Int
  | [] => none
  | [last] => some (loadEntryWord mem ptr last)
  | ent :: rest =>
      if tv == ent.tagId then some (loadEntryWord mem ptr ent)
      else execDispatchChain mem tv ptr rest

/-- Full Stage 1 tagged union field access lowering + execution (`lower_tagged_union_field`). -/
def lowerUnionFieldAccess (u : List VariantLayout) (f : FieldId)
    (mem : HeapMem) (tv : TagId) (ptr : Addr) : Option Int :=
  match scanUnionField u f with
  | none => none
  | some entries =>
      match entries with
      | [] => none
      | e0 :: _ =>
          if allSameLayout entries then
            some (loadEntryWord mem ptr e0)
          else
            execDispatchChain mem tv ptr entries

/-- Well-formedness: all variants in a concrete union carry pairwise distinct runtime tag IDs. -/
def DistinctTags : List VariantLayout → Prop
  | [] => True
  | v :: rest => (∀ w, w ∈ rest → w.tagId ≠ v.tagId) ∧ DistinctTags rest

/-! ### Helper Lemmas for Part 2 -/

private theorem scanUnionFieldAux_isSome_iff (u : List VariantLayout) (f : FieldId) :
    (scanUnionFieldAux u f).isSome ↔ ∀ v, v ∈ u → (resolveMemberField v f).isSome := by
  induction u with
  | nil => simp [scanUnionFieldAux]
  | cons v rest ih =>
      simp only [scanUnionFieldAux]
      cases hV : resolveMemberField v f with
      | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
          intro hAll
          have hv := hAll v (List.mem_cons_self ..)
          rw [hV] at hv
          simp at hv
      | some ent =>
          cases hR : scanUnionFieldAux rest f with
          | none =>
              simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
              intro hAll
              have hRest : ∀ w, w ∈ rest → (resolveMemberField w f).isSome :=
                fun w hw => hAll w (List.mem_cons_of_mem v hw)
              have hSome := ih.mpr hRest
              rw [hR] at hSome
              simp at hSome
          | some ents =>
              simp only [Option.isSome_some, true_iff]
              intro w hw
              simp only [List.mem_cons] at hw
              cases hw with
              | inl hEq => subst hEq; rw [hV]; rfl
              | inr hMem =>
                  have hSome : (scanUnionFieldAux rest f).isSome := by rw [hR]; rfl
                  exact ih.mp hSome w hMem

private theorem scanUnionFieldAux_mem (u : List VariantLayout) (f : FieldId)
    (entries : List UnionFieldEntry) (hScan : scanUnionFieldAux u f = some entries) :
    ∀ v, v ∈ u → ∃ ent, resolveMemberField v f = some ent ∧ ent ∈ entries := by
  induction u generalizing entries with
  | nil => intro v hv; cases hv
  | cons hd rest ih =>
      simp only [scanUnionFieldAux] at hScan
      cases hHd : resolveMemberField hd f with
      | none => rw [hHd] at hScan; cases hScan
      | some eHd =>
          rw [hHd] at hScan
          cases hR : scanUnionFieldAux rest f with
          | none => rw [hR] at hScan; cases hScan
          | some eRest =>
              rw [hR] at hScan
              cases hScan
              intro v hv
              simp only [List.mem_cons] at hv
              cases hv with
              | inl hEq =>
                  subst hEq
                  exact ⟨eHd, hHd, List.mem_cons_self ..⟩
              | inr hMem =>
                  obtain ⟨ent, hRes, hIn⟩ := ih eRest hR v hMem
                  exact ⟨ent, hRes, List.mem_cons_of_mem eHd hIn⟩

private theorem resolveMemberField_tagId (v : VariantLayout) (f : FieldId) (ent : UnionFieldEntry)
    (hRes : resolveMemberField v f = some ent) :
    ent.tagId = v.tagId := by
  unfold resolveMemberField at hRes
  split at hRes
  · cases hRes
  · cases hF : findFieldPos v.fields f 0 with
    | none => rw [hF] at hRes; cases hRes
    | some p =>
        rw [hF] at hRes
        cases hRes
        rfl

private theorem execDispatchChain_exact_aux (u : List VariantLayout) (f : FieldId)
    (entries : List UnionFieldEntry) (mem : HeapMem) (ptr : Addr)
    (hDist : DistinctTags u)
    (hScan : scanUnionFieldAux u f = some entries)
    (v : VariantLayout) (hv : v ∈ u) (ent : UnionFieldEntry)
    (hRes : resolveMemberField v f = some ent) :
    execDispatchChain mem v.tagId ptr entries = some (loadEntryWord mem ptr ent) := by
  induction u generalizing entries with
  | nil => cases hv
  | cons hd rest ih =>
      simp only [scanUnionFieldAux] at hScan
      cases hHd : resolveMemberField hd f with
      | none => rw [hHd] at hScan; cases hScan
      | some eHd =>
          rw [hHd] at hScan
          cases hR : scanUnionFieldAux rest f with
          | none => rw [hR] at hScan; cases hScan
          | some eRest =>
              rw [hR] at hScan
              cases hScan
              have hTagHd : eHd.tagId = hd.tagId := resolveMemberField_tagId hd f eHd hHd
              simp only [List.mem_cons] at hv
              cases rest with
              | nil =>
                  simp only [scanUnionFieldAux, Option.some.injEq] at hR
                  subst hR
                  cases hv with
                  | inl hEq =>
                      subst hEq
                      rw [hHd] at hRes
                      cases hRes
                      rfl
                  | inr hMem => cases hMem
              | cons r0 rTail =>
                  cases hErestNe : eRest with
                  | nil =>
                      simp only [scanUnionFieldAux] at hR
                      cases hR0 : resolveMemberField r0 f with
                      | none => rw [hR0] at hR; cases hR
                      | some _ =>
                          rw [hR0] at hR
                          cases hRT : scanUnionFieldAux rTail f with
                          | none => rw [hRT] at hR; cases hR
                          | some _ =>
                              rw [hRT] at hR
                              cases hR
                              cases hErestNe
                  | cons e1 eTail =>
                      rw [hErestNe] at hR
                      simp only [execDispatchChain]
                      cases hv with
                      | inl hEq =>
                          subst hEq
                          rw [hHd] at hRes
                          cases hRes
                          simp [hTagHd]
                      | inr hMem =>
                          have hNe : v.tagId ≠ hd.tagId := hDist.1 v hMem
                          have hBeqFalse : (v.tagId == eHd.tagId) = false := by
                            rw [hTagHd]
                            exact beq_false_of_ne hNe
                          rw [hBeqFalse]
                          simp only [Bool.false_eq_true, ↓reduceIte]
                          exact ih (e1 :: eTail) hDist.2 hR hMem

/-! ### Main Theorems — Part 2 (Union Field Projection & Tag Dispatch) -/

/-- **Theorem 8 (`union_field_succeeds_iff_every_variant_defines_field`)**:
    `scanUnionField u f` succeeds (`isSome`) if and only if `u` is non-empty AND EVERY
    variant `v ∈ u` defines field `f` (strict `E_UNKNOWN_FIELD` completeness). -/
theorem union_field_succeeds_iff_every_variant_defines_field
    (u : List VariantLayout) (f : FieldId) :
    (scanUnionField u f).isSome ↔ (u ≠ [] ∧ ∀ v, v ∈ u → (resolveMemberField v f).isSome) := by
  cases u with
  | nil => simp [scanUnionField]
  | cons hd rest =>
      simp only [scanUnionField, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      exact scanUnionFieldAux_isSome_iff (hd :: rest) f

/--
info: 'ZedVerify.Stage1LoopBceAndUnionFieldSound.union_field_succeeds_iff_every_variant_defines_field' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1LoopBceAndUnionFieldSound.union_field_succeeds_iff_every_variant_defines_field

/-- **Theorem 9 (`union_field_rejects_missing_variant`)**:
    If ANY variant `v ∈ u` does not define field `f` (or is non-aggregate), then both
    `scanUnionField u f` and `lowerUnionFieldAccess u f mem tv ptr` fail with `none`
    (`E_UNKNOWN_FIELD`). -/
theorem union_field_rejects_missing_variant
    (u : List VariantLayout) (f : FieldId) (mem : HeapMem) (tv : TagId) (ptr : Addr)
    (v : VariantLayout) (hv : v ∈ u) (hMissing : resolveMemberField v f = none) :
    scanUnionField u f = none ∧ lowerUnionFieldAccess u f mem tv ptr = none := by
  have hNotSome : ¬ (scanUnionField u f).isSome := by
    intro hSome
    have hAll := (union_field_succeeds_iff_every_variant_defines_field u f).mp hSome
    have hV := hAll.2 v hv
    rw [hMissing] at hV
    simp at hV
  cases hScan : scanUnionField u f with
  | none => exact ⟨rfl, by simp [lowerUnionFieldAccess, hScan]⟩
  | some _ => rw [hScan] at hNotSome; exact False.elim (hNotSome rfl)

/--
info: 'ZedVerify.Stage1LoopBceAndUnionFieldSound.union_field_rejects_missing_variant' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1LoopBceAndUnionFieldSound.union_field_rejects_missing_variant

/-- **Theorem 10 (`dispatch_chain_reads_exact_active_variant_offset`)**:
    When `u` has distinct variant tags and `scanUnionField u f = some entries`,
    executing the tag-dispatch chain on active variant `v ∈ u` with runtime tag `v.tagId`
    ALWAYS reads `loadEntryWord mem ptr ent` at `v`'s exact field offset `ent.fpos * 8`
    (or direct scalarized word). -/
theorem dispatch_chain_reads_exact_active_variant_offset
    (u : List VariantLayout) (f : FieldId) (entries : List UnionFieldEntry)
    (mem : HeapMem) (ptr : Addr)
    (hDist : DistinctTags u)
    (hScan : scanUnionField u f = some entries)
    (v : VariantLayout) (hv : v ∈ u) (ent : UnionFieldEntry)
    (hRes : resolveMemberField v f = some ent) :
    execDispatchChain mem v.tagId ptr entries = some (loadEntryWord mem ptr ent) := by
  cases u with
  | nil => cases hv
  | cons hd rest =>
      simp only [scanUnionField] at hScan
      exact execDispatchChain_exact_aux (hd :: rest) f entries mem ptr hDist hScan v hv ent hRes

/--
info: 'ZedVerify.Stage1LoopBceAndUnionFieldSound.dispatch_chain_reads_exact_active_variant_offset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1LoopBceAndUnionFieldSound.dispatch_chain_reads_exact_active_variant_offset

/-- **Theorem 11 (`same_layout_fast_path_reads_exact_offset`)**:
    When `allSameLayout (e0 :: rest) = true`, the direct-load fast path (`loadEntryWord mem ptr e0`)
    reads the EXACT same word (same `isDirectWord` and same byte offset `fpos * 8`) as every
    entry `ent ∈ e0 :: rest`. -/
theorem same_layout_fast_path_reads_exact_offset
    (e0 : UnionFieldEntry) (rest : List UnionFieldEntry)
    (mem : HeapMem) (ptr : Addr)
    (hSame : allSameLayout (e0 :: rest) = true)
    (ent : UnionFieldEntry) (hMem : ent ∈ e0 :: rest) :
    loadEntryWord mem ptr e0 = loadEntryWord mem ptr ent := by
  simp only [List.mem_cons] at hMem
  cases hMem with
  | inl hEq => subst hEq; rfl
  | inr hInRest =>
      simp only [allSameLayout, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hSame
      have hProps := hSame ent hInRest
      unfold loadEntryWord
      rw [hProps.1.1, hProps.1.2]

/--
info: 'ZedVerify.Stage1LoopBceAndUnionFieldSound.same_layout_fast_path_reads_exact_offset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1LoopBceAndUnionFieldSound.same_layout_fast_path_reads_exact_offset

/-- **Theorem 12 (`lower_union_field_sound`)**:
    End-to-end soundness of `lowerUnionFieldAccess` (both direct fast path and tag-dispatch chain):
    For any concrete union `u` with distinct tags, field `f`, and active variant `v ∈ u`:
    (1) If every variant in `u` defines `f` and `resolveMemberField v f = some ent`, then
        `lowerUnionFieldAccess u f mem v.tagId ptr = some (loadEntryWord mem ptr ent)`.
    (2) Conversely, if `lowerUnionFieldAccess u f mem v.tagId ptr = some w`, then EVERY variant
        in `u` defines `f` AND `∃ ent, resolveMemberField v f = some ent ∧ w = loadEntryWord mem ptr ent`. -/
theorem lower_union_field_sound
    (u : List VariantLayout) (f : FieldId) (mem : HeapMem) (ptr : Addr)
    (hDist : DistinctTags u) (v : VariantLayout) (hv : v ∈ u) :
    ((∀ w, w ∈ u → (resolveMemberField w f).isSome) →
      ∀ ent, resolveMemberField v f = some ent →
        lowerUnionFieldAccess u f mem v.tagId ptr = some (loadEntryWord mem ptr ent)) ∧
    (∀ val, lowerUnionFieldAccess u f mem v.tagId ptr = some val →
      (∀ w, w ∈ u → (resolveMemberField w f).isSome) ∧
      ∃ ent, resolveMemberField v f = some ent ∧ val = loadEntryWord mem ptr ent) := by
  have hNe : u ≠ [] := by intro h; subst h; cases hv
  constructor
  · intro hAll ent hRes
    have hIsSome : (scanUnionField u f).isSome :=
      (union_field_succeeds_iff_every_variant_defines_field u f).mpr ⟨hNe, hAll⟩
    cases hScan : scanUnionField u f with
    | none => rw [hScan] at hIsSome; simp at hIsSome
    | some entries =>
        have hAux : scanUnionFieldAux u f = some entries := by
          cases u with
          | nil => exact False.elim (hNe rfl)
          | cons _ _ => exact hScan
        obtain ⟨ent', hRes', hIn⟩ := scanUnionFieldAux_mem u f entries hAux v hv
        rw [hRes] at hRes'
        cases hRes'
        cases hEnts : entries with
        | nil => rw [hEnts] at hIn; cases hIn
        | cons e0 eRest =>
            rw [hEnts] at hScan hIn
            simp only [lowerUnionFieldAccess, hScan]
            by_cases hSame : allSameLayout (e0 :: eRest) = true
            · simp only [hSame, ↓reduceIte]
              exact congrArg some (same_layout_fast_path_reads_exact_offset e0 eRest mem ptr hSame ent hIn)
            · simp only [hSame, Bool.false_eq_true, ↓reduceIte]
              exact dispatch_chain_reads_exact_active_variant_offset u f (e0 :: eRest) mem ptr
                hDist hScan v hv ent hRes
  · intro val hLower
    cases hScan : scanUnionField u f with
    | none => simp [lowerUnionFieldAccess, hScan] at hLower
    | some entries =>
        have hIsSome : (scanUnionField u f).isSome := by rw [hScan]; rfl
        have hAll := ((union_field_succeeds_iff_every_variant_defines_field u f).mp hIsSome).2
        have hAux : scanUnionFieldAux u f = some entries := by
          cases u with
          | nil => exact False.elim (hNe rfl)
          | cons _ _ => exact hScan
        obtain ⟨ent, hRes, hIn⟩ := scanUnionFieldAux_mem u f entries hAux v hv
        refine ⟨hAll, ent, hRes, ?_⟩
        cases hEnts : entries with
        | nil => rw [hEnts] at hIn; cases hIn
        | cons e0 eRest =>
            rw [hEnts] at hScan hIn
            simp only [lowerUnionFieldAccess, hScan] at hLower
            by_cases hSame : allSameLayout (e0 :: eRest) = true
            · simp only [hSame, ↓reduceIte, Option.some.injEq] at hLower
              rw [← hLower]
              exact same_layout_fast_path_reads_exact_offset e0 eRest mem ptr hSame ent hIn
            · simp only [hSame, Bool.false_eq_true, ↓reduceIte] at hLower
              have hDisp := dispatch_chain_reads_exact_active_variant_offset u f (e0 :: eRest)
                mem ptr hDist hScan v hv ent hRes
              rw [hDisp] at hLower
              cases hLower
              rfl

/--
info: 'ZedVerify.Stage1LoopBceAndUnionFieldSound.lower_union_field_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1LoopBceAndUnionFieldSound.lower_union_field_sound

/-! ### Negative Controls — Part 2 (Union Field Access) -/

/-- **Negative Control 2a (`neg_partial_union_field_rejected`)**:
    A 2-variant union where variant 1 defines field `42` and variant 2 omits field `42`
    is strictly rejected (`E_UNKNOWN_FIELD`, returning `none`). -/
theorem neg_partial_union_field_rejected :
    let v1 : VariantLayout := { tagId := 1, isAggregate := true, isDirectWord := false,
                                fields := [(42, .intTy)] }
    let v2 : VariantLayout := { tagId := 2, isAggregate := true, isDirectWord := false,
                                fields := [(99, .intTy)] }
    let mem : HeapMem := fun a => Int.ofNat a
    scanUnionField [v1, v2] 42 = none ∧
    lowerUnionFieldAccess [v1, v2] 42 mem 1 1000 = none := by
  decide

/--
info: 'ZedVerify.Stage1LoopBceAndUnionFieldSound.neg_partial_union_field_rejected' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1LoopBceAndUnionFieldSound.neg_partial_union_field_rejected

/-- **Negative Control 2b (`neg_different_offsets_require_tag_dispatch`)**:
    When variant 1 stores field `42` at `fpos = 0` (byte offset 0) and variant 2 stores field `42`
    at `fpos = 2` (byte offset 16), a naive direct load at offset 0 reads the WRONG value (`111`)
    for variant 2, whereas `lowerUnionFieldAccess` dispatches on tag and reads the exact value (`333`). -/
theorem neg_different_offsets_require_tag_dispatch :
    let v1 : VariantLayout := { tagId := 1, isAggregate := true, isDirectWord := false,
                                fields := [(42, .intTy), (7, .boolTy)] }
    let v2 : VariantLayout := { tagId := 2, isAggregate := true, isDirectWord := false,
                                fields := [(8, .intTy), (9, .intTy), (42, .intTy)] }
    let mem : HeapMem := fun a =>
      if a == 1000 then 111
      else if a == 1008 then 222
      else if a == 1016 then 333
      else 0
    lowerUnionFieldAccess [v1, v2] 42 mem 1 1000 = some 111 ∧
    lowerUnionFieldAccess [v1, v2] 42 mem 2 1000 = some 333 ∧
    mem (1000 + 0 * WORD_BYTES) ≠ 333 := by
  decide

/--
info: 'ZedVerify.Stage1LoopBceAndUnionFieldSound.neg_different_offsets_require_tag_dispatch' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1LoopBceAndUnionFieldSound.neg_different_offsets_require_tag_dispatch

/-- **Negative Control 2c (`neg_scalarized_vs_heap_variant_dispatch`)**:
    When variant 1 is a 1-field scalarized struct (`isDirectWord = true`) and variant 2 is a
    2-field heap struct (`isDirectWord = false`, `fpos = 1`, byte offset 8), `lowerUnionFieldAccess`
    returns the direct payload word for tag 1 and `mem (ptr + 8)` for tag 2. -/
theorem neg_scalarized_vs_heap_variant_dispatch :
    let v1 : VariantLayout := { tagId := 1, isAggregate := true, isDirectWord := true,
                                fields := [(42, .intTy)] }
    let v2 : VariantLayout := { tagId := 2, isAggregate := true, isDirectWord := false,
                                fields := [(1, .intTy), (42, .intTy)] }
    let mem : HeapMem := fun a => if a == 2008 then 777 else 0
    lowerUnionFieldAccess [v1, v2] 42 mem 1 555 = some 555 ∧
    lowerUnionFieldAccess [v1, v2] 42 mem 2 2000 = some 777 := by
  decide

/--
info: 'ZedVerify.Stage1LoopBceAndUnionFieldSound.neg_scalarized_vs_heap_variant_dispatch' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1LoopBceAndUnionFieldSound.neg_scalarized_vs_heap_variant_dispatch

end ZedVerify.Stage1LoopBceAndUnionFieldSound
