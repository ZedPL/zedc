/-
  ZedPL v0.9.1 — Mandatory Dot-Prefixed Loop Field Unambiguity Formal Proof
  (`verify/lean/v091_dot_loop_unambig_proof.lean`).

  Self-contained, zero-trust Lean 4 formal proof (pure Lean 4 core / `Init` only;
  no Mathlib; zero unproven assumptions or escape hatches).

  Proves that ZedPL v0.9.1's mandatory dot-prefixed loop state syntax (`.acc` for
  reading the previous-generation loop-carried state and `.acc'` for writing the
  next-generation loop-carried state) completely eliminates shadowing ambiguity
  between outer lexical locals, intra-step locals, and loop-carried state fields:

    Section 1 — Stores, Association-List Lemmas & Carry-Forward Commit Merge
    Section 2 — Syntactic Namespace Partition & Zero-Shadowing Resolution Theorems
      - `bare_never_resolves_to_loop_state`
      - `dotRead_never_resolves_to_local`
      - `dotWrite_never_resolves_to_local`
      - `dot_resolution_invariant_under_local_shadowing`
      - `bare_resolution_invariant_under_loop_fields`
      - `same_name_coexistence_pairwise_distinct`
    Section 3 — Operational Semantics & Non-Interference Across Loop Iterations
      - `execStmt_preserves_outer`
      - `execStmt_preserves_prev`
      - `runIterations_preserves_outer`
      - `evalExpr_outer_independent_of_dot_only`
      - `execStmt_dot_only_outer_noninterference`
      - `runIterations_dot_only_outer_noninterference`
      - `loop_same_name_outer_offset_exact`
    Section 4 — Negative Control: Unprefixed Legacy Syntax Shadowing Ambiguity
      - `neg_legacy_unprefixed_syntax_ambiguous`
    Section 5 — Executable Witnesses (`rfl`)

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/v091_dot_loop_unambig_proof.lean
-/

namespace ZedVerify.V091DotLoopUnambig

/-! ## 1. Identifiers, Values, Stores & Carry-Forward Merge -/

abbrev Name := String
abbrev Val := Int
abbrev Store := List (Name × Val)

def storeGet : Store → Name → Option Val
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else storeGet rest x

def storeSet : Store → Name → Val → Store
  | [], x, v => [(x, v)]
  | (k, cur) :: rest, x, v =>
      if k == x then (k, v) :: rest else (k, cur) :: storeSet rest x v

/-- Promotes all entries written in `next` over `prev`, carrying forward any
    unwritten entries from `prev` (next-generation commit semantics). -/
def storeMerge (prev : Store) : Store → Store
  | [] => prev
  | (k, v) :: rest => storeMerge (storeSet prev k v) rest

theorem storeGet_nil (x : Name) : storeGet [] x = none := rfl

theorem storeGet_set_same (s : Store) (x : Name) (v : Val) :
    storeGet (storeSet s x v) x = some v := by
  induction s with
  | nil =>
      simp [storeSet, storeGet]
  | cons hd tl ih =>
      rcases hd with ⟨k, cur⟩
      by_cases h : k = x
      · subst h
        simp [storeSet, storeGet]
      · have hne : (k == x) = false := beq_false_of_ne h
        simp [storeSet, storeGet, hne, ih]

theorem storeGet_set_other (s : Store) {x y : Name} (hxy : x ≠ y) (v : Val) :
    storeGet (storeSet s x v) y = storeGet s y := by
  induction s with
  | nil =>
      have hne : (x == y) = false := beq_false_of_ne hxy
      simp [storeSet, storeGet, hne]
  | cons hd tl ih =>
      rcases hd with ⟨k, cur⟩
      by_cases hkx : k = x
      · subst hkx
        have hne : (k == y) = false := beq_false_of_ne hxy
        simp [storeSet, storeGet, hne]
      · have hnekx : (k == x) = false := beq_false_of_ne hkx
        by_cases hky : k = y
        · subst hky
          simp [storeSet, storeGet, hnekx]
        · have hneky : (k == y) = false := beq_false_of_ne hky
          simp [storeSet, storeGet, hnekx, hneky, ih]

theorem storeGet_merge_nil (prev : Store) (x : Name) :
    storeGet (storeMerge prev []) x = storeGet prev x := rfl

theorem storeGet_merge_not_written (prev next : Store) (x : Name)
    (hNone : storeGet next x = none) :
    storeGet (storeMerge prev next) x = storeGet prev x := by
  induction next generalizing prev with
  | nil =>
      rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      by_cases hkx : k = x
      · subst hkx
        simp [storeGet] at hNone
      · have hne : (k == x) = false := beq_false_of_ne hkx
        simp only [storeGet, hne, Bool.false_eq_true, ↓reduceIte] at hNone
        simp only [storeMerge]
        rw [ih (storeSet prev k v) hNone]
        exact storeGet_set_other prev hkx v

theorem storeGet_merge_single (prev : Store) (x : Name) (v : Val) :
    storeGet (storeMerge prev [(x, v)]) x = some v := by
  simp [storeMerge, storeGet_set_same]

/-! ## 2. Syntactic Namespace Partition & Zero-Shadowing Resolution -/

/-- Syntactic form of an identifier reference inside a ZedPL v0.9.1 loop body. -/
inductive RefKind where
  /-- Bare lexical identifier `x` (resolves strictly in lexical scopes). -/
  | bare (x : Name)
  /-- Mandatory dot-prefixed read `.x` (resolves strictly to loop state `prev`). -/
  | dotRead (x : Name)
  /-- Mandatory dot-prefixed next-state write `.x'` (resolves strictly to loop state `next`). -/
  | dotWrite (x : Name)
  deriving Repr, DecidableEq

/-- Semantic target produced by static name resolution inside a loop body. -/
inductive BindingTarget where
  | outerLocal (x : Name)
  | stepLocal (x : Name)
  | loopStatePrev (x : Name)
  | loopStateNext (x : Name)
  | unresolved (x : Name)
  deriving Repr, DecidableEq

/-- Static lexical and loop-field environment visible inside a loop body. -/
structure LoopScope where
  outerLocals : List Name
  stepLocals : List Name
  loopFields : List Name
  deriving Repr, DecidableEq

/-- ZedPL v0.9.1 static name resolver:
    - Bare identifiers search `stepLocals` then `outerLocals`, never `loopFields`.
    - Dot-prefixed reads `.x` and writes `.x'` search `loopFields` only, never locals. -/
def resolveRef (sc : LoopScope) : RefKind → BindingTarget
  | .bare x =>
      if sc.stepLocals.contains x then .stepLocal x
      else if sc.outerLocals.contains x then .outerLocal x
      else .unresolved x
  | .dotRead x =>
      if sc.loopFields.contains x then .loopStatePrev x
      else .unresolved x
  | .dotWrite x =>
      if sc.loopFields.contains x then .loopStateNext x
      else .unresolved x

/-- Theorem 1: A bare identifier `x` NEVER resolves to a loop-carried state field
    (neither `prev` nor `next`), even when `x` is also declared as a loop field. -/
theorem bare_never_resolves_to_loop_state (sc : LoopScope) (x y : Name) :
    resolveRef sc (.bare x) ≠ .loopStatePrev y ∧
    resolveRef sc (.bare x) ≠ .loopStateNext y := by
  simp only [resolveRef]
  cases h1 : sc.stepLocals.contains x
  · cases h2 : sc.outerLocals.contains x <;> simp
  · simp

/-- Theorem 2: A mandatory dot-prefixed read `.x` NEVER resolves to an outer local
    or intra-step local, even when `x` is present in `outerLocals` and `stepLocals`. -/
theorem dotRead_never_resolves_to_local (sc : LoopScope) (x y : Name) :
    resolveRef sc (.dotRead x) ≠ .outerLocal y ∧
    resolveRef sc (.dotRead x) ≠ .stepLocal y := by
  simp only [resolveRef]
  cases h : sc.loopFields.contains x <;> simp

/-- Theorem 3: A mandatory dot-prefixed write `.x'` NEVER resolves to an outer local
    or intra-step local, even when `x` is present in `outerLocals` and `stepLocals`. -/
theorem dotWrite_never_resolves_to_local (sc : LoopScope) (x y : Name) :
    resolveRef sc (.dotWrite x) ≠ .outerLocal y ∧
    resolveRef sc (.dotWrite x) ≠ .stepLocal y := by
  simp only [resolveRef]
  cases h : sc.loopFields.contains x <;> simp

/-- Theorem 4: Arbitrarily adding, removing, or replacing outer locals and step locals
    leaves the resolution of `.x` and `.x'` completely invariant. -/
theorem dot_resolution_invariant_under_local_shadowing
    (sc : LoopScope) (outer' step' : List Name) (x : Name) :
    resolveRef { sc with outerLocals := outer', stepLocals := step' } (.dotRead x) =
      resolveRef sc (.dotRead x) ∧
    resolveRef { sc with outerLocals := outer', stepLocals := step' } (.dotWrite x) =
      resolveRef sc (.dotWrite x) := by
  constructor <;> rfl

/-- Theorem 5: Arbitrarily adding, removing, or replacing loop-carried state fields
    leaves the resolution of bare identifiers `x` completely invariant. -/
theorem bare_resolution_invariant_under_loop_fields
    (sc : LoopScope) (fields' : List Name) (x : Name) :
    resolveRef { sc with loopFields := fields' } (.bare x) =
      resolveRef sc (.bare x) := rfl

/-- Theorem 6: Same-name coexistence without ambiguity. When `x` is simultaneously
    an outer local (not shadowed by a step local) and a loop-carried field, the three
    syntactic forms `x`, `.x`, and `.x'` resolve to three pairwise-distinct targets. -/
theorem same_name_coexistence_pairwise_distinct
    (sc : LoopScope) (x : Name)
    (hOuter : sc.outerLocals.contains x = true)
    (hNoStep : sc.stepLocals.contains x = false)
    (hField : sc.loopFields.contains x = true) :
    resolveRef sc (.bare x) = .outerLocal x ∧
    resolveRef sc (.dotRead x) = .loopStatePrev x ∧
    resolveRef sc (.dotWrite x) = .loopStateNext x ∧
    resolveRef sc (.bare x) ≠ resolveRef sc (.dotRead x) ∧
    resolveRef sc (.bare x) ≠ resolveRef sc (.dotWrite x) ∧
    resolveRef sc (.dotRead x) ≠ resolveRef sc (.dotWrite x) := by
  simp only [resolveRef, hOuter, hNoStep, hField, Bool.false_eq_true, ↓reduceIte]
  simp

/-! ## 3. Operational Semantics & Multi-Iteration Non-Interference -/

/-- Pure expressions inside a loop body distinguishing bare locals from `.field` reads. -/
inductive Expr where
  | lit (n : Val)
  | bareVar (x : Name)
  | dotField (x : Name)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  deriving Repr, DecidableEq

/-- Loop-body statements distinguishing step-local bindings from `.field' = e` updates. -/
inductive Stmt where
  | skip
  | letLocal (x : Name) (e : Expr)
  | setDotNext (x : Name) (e : Expr)
  | seq (s1 s2 : Stmt)
  deriving Repr, DecidableEq

/-- Runtime state during a loop iteration:
    - `outer`: read-only outer lexical environment
    - `stepLocals`: intra-step local bindings (reset at each iteration boundary)
    - `prev`: previous-generation loop-carried state (read via `.x`)
    - `next`: next-generation loop-carried state (written via `.x'`) -/
structure LoopState where
  outer : Store
  stepLocals : Store
  prev : Store
  next : Store
  deriving Repr, DecidableEq

def evalExpr (st : LoopState) : Expr → Option Val
  | .lit n => some n
  | .bareVar x =>
      match storeGet st.stepLocals x with
      | some v => some v
      | none => storeGet st.outer x
  | .dotField x => storeGet st.prev x
  | .add a b =>
      match evalExpr st a, evalExpr st b with
      | some va, some vb => some (va + vb)
      | _, _ => none
  | .sub a b =>
      match evalExpr st a, evalExpr st b with
      | some va, some vb => some (va - vb)
      | _, _ => none
  | .mul a b =>
      match evalExpr st a, evalExpr st b with
      | some va, some vb => some (va * vb)
      | _, _ => none

def execStmt (st : LoopState) : Stmt → Option LoopState
  | .skip => some st
  | .letLocal x e =>
      match evalExpr st e with
      | some v => some { st with stepLocals := storeSet st.stepLocals x v }
      | none => none
  | .setDotNext x e =>
      match evalExpr st e with
      | some v => some { st with next := storeSet st.next x v }
      | none => none
  | .seq s1 s2 =>
      match execStmt st s1 with
      | some st1 => execStmt st1 s2
      | none => none

/-- Generation boundary commit: merges `next` into `prev` (carrying forward unwritten
    fields), clears `next` and `stepLocals`, and leaves `outer` untouched. -/
def commitStep (st : LoopState) : LoopState :=
  { outer := st.outer
    stepLocals := []
    prev := storeMerge st.prev st.next
    next := [] }

/-- Executes `n` iterations of `body`, committing each iteration's `.field'` writes. -/
def runIterations : Nat → Stmt → LoopState → Option LoopState
  | 0, _, st => some st
  | n + 1, body, st =>
      match execStmt st body with
      | some st1 => runIterations n body (commitStep st1)
      | none => none

/-- Predicate asserting an expression references only literals and `.field` state reads
    (no bare local variables). -/
def Expr.isDotOnly : Expr → Bool
  | .lit _ => true
  | .bareVar _ => false
  | .dotField _ => true
  | .add a b => a.isDotOnly && b.isDotOnly
  | .sub a b => a.isDotOnly && b.isDotOnly
  | .mul a b => a.isDotOnly && b.isDotOnly

/-- Predicate asserting a statement's subexpressions are all dot-only. -/
def Stmt.isDotOnly : Stmt → Bool
  | .skip => true
  | .letLocal _ e => e.isDotOnly
  | .setDotNext _ e => e.isDotOnly
  | .seq s1 s2 => s1.isDotOnly && s2.isDotOnly

/-- Theorem 7: Executing any loop-body statement strictly preserves `outer`.
    No `.x'` write or step-local binding can ever mutate an outer local variable. -/
theorem execStmt_preserves_outer (s : Stmt) (st st' : LoopState)
    (h : execStmt st s = some st') :
    st'.outer = st.outer := by
  induction s generalizing st st' with
  | skip =>
      simp [execStmt] at h
      subst h
      rfl
  | letLocal x e =>
      simp only [execStmt] at h
      cases he : evalExpr st e with
      | none => simp [he] at h
      | some v =>
          simp [he] at h
          subst h
          rfl
  | setDotNext x e =>
      simp only [execStmt] at h
      cases he : evalExpr st e with
      | none => simp [he] at h
      | some v =>
          simp [he] at h
          subst h
          rfl
  | seq s1 s2 ih1 ih2 =>
      simp only [execStmt] at h
      cases h1 : execStmt st s1 with
      | none => simp [h1] at h
      | some st1 =>
          simp [h1] at h
          rw [ih2 st1 st' h, ih1 st st1 h1]

/-- Theorem 8: Executing any loop-body statement strictly preserves `prev` mid-step.
    Writing `.acc' = e` updates `next` without clobbering `.acc` reads in the same step. -/
theorem execStmt_preserves_prev (s : Stmt) (st st' : LoopState)
    (h : execStmt st s = some st') :
    st'.prev = st.prev := by
  induction s generalizing st st' with
  | skip =>
      simp [execStmt] at h
      subst h
      rfl
  | letLocal x e =>
      simp only [execStmt] at h
      cases he : evalExpr st e with
      | none => simp [he] at h
      | some v =>
          simp [he] at h
          subst h
          rfl
  | setDotNext x e =>
      simp only [execStmt] at h
      cases he : evalExpr st e with
      | none => simp [he] at h
      | some v =>
          simp [he] at h
          subst h
          rfl
  | seq s1 s2 ih1 ih2 =>
      simp only [execStmt] at h
      cases h1 : execStmt st s1 with
      | none => simp [h1] at h
      | some st1 =>
          simp [h1] at h
          rw [ih2 st1 st' h, ih1 st st1 h1]

/-- Theorem 9: Multi-iteration outer-environment preservation.
    Running any loop body for any `n` iterations leaves `outer` completely unchanged. -/
theorem runIterations_preserves_outer (n : Nat) (body : Stmt) (st st' : LoopState)
    (h : runIterations n body st = some st') :
    st'.outer = st.outer := by
  induction n generalizing st st' with
  | zero =>
      simp [runIterations] at h
      subst h
      rfl
  | succ k ih =>
      simp only [runIterations] at h
      cases hStep : execStmt st body with
      | none => simp [hStep] at h
      | some st1 =>
          simp [hStep] at h
          have hOut1 : st1.outer = st.outer := execStmt_preserves_outer body st st1 hStep
          have hOut2 : st'.outer = (commitStep st1).outer := ih (commitStep st1) st' h
          rw [hOut2]
          exact hOut1

/-- Theorem 10: Any dot-only expression evaluates identically regardless of arbitrary
    outer-local or step-local bindings (even with identically named shadowing locals). -/
theorem evalExpr_outer_independent_of_dot_only (e : Expr) (hDot : e.isDotOnly = true)
    (st1 st2 : LoopState) (hPrev : st1.prev = st2.prev) :
    evalExpr st1 e = evalExpr st2 e := by
  induction e with
  | lit n => rfl
  | bareVar x => simp [Expr.isDotOnly] at hDot
  | dotField x => simp [evalExpr, hPrev]
  | add a b iha ihb =>
      simp only [Expr.isDotOnly, Bool.and_eq_true] at hDot
      simp [evalExpr, iha hDot.1, ihb hDot.2]
  | sub a b iha ihb =>
      simp only [Expr.isDotOnly, Bool.and_eq_true] at hDot
      simp [evalExpr, iha hDot.1, ihb hDot.2]
  | mul a b iha ihb =>
      simp only [Expr.isDotOnly, Bool.and_eq_true] at hDot
      simp [evalExpr, iha hDot.1, ihb hDot.2]

/-- Theorem 11: Single-step non-interference for dot-only loop bodies.
    Replacing `outer` arbitrarily leaves `prev`, `next`, and `stepLocals` bit-for-bit
    identical after executing `s`. -/
theorem execStmt_dot_only_outer_noninterference (s : Stmt) (hDot : s.isDotOnly = true)
    (st1 st2 : LoopState)
    (hPrev : st1.prev = st2.prev)
    (hNext : st1.next = st2.next)
    (hStep : st1.stepLocals = st2.stepLocals) :
    match execStmt st1 s, execStmt st2 s with
    | some r1, some r2 => r1.prev = r2.prev ∧ r1.next = r2.next ∧ r1.stepLocals = r2.stepLocals
    | none, none => True
    | _, _ => False := by
  induction s generalizing st1 st2 with
  | skip =>
      simp [execStmt, hPrev, hNext, hStep]
  | letLocal x e =>
      simp only [Stmt.isDotOnly] at hDot
      have hEval := evalExpr_outer_independent_of_dot_only e hDot st1 st2 hPrev
      simp only [execStmt, hEval]
      cases evalExpr st2 e with
      | none => trivial
      | some v => simp [hPrev, hNext, hStep]
  | setDotNext x e =>
      simp only [Stmt.isDotOnly] at hDot
      have hEval := evalExpr_outer_independent_of_dot_only e hDot st1 st2 hPrev
      simp only [execStmt, hEval]
      cases evalExpr st2 e with
      | none => trivial
      | some v => simp [hPrev, hNext, hStep]
  | seq s1 s2 ih1 ih2 =>
      simp only [Stmt.isDotOnly, Bool.and_eq_true] at hDot
      have h1 := ih1 hDot.1 st1 st2 hPrev hNext hStep
      simp only [execStmt]
      cases he1 : execStmt st1 s1 <;> cases he2 : execStmt st2 s1
      · trivial
      · simp [he1, he2] at h1
      · simp [he1, he2] at h1
      · simp only [he1, he2] at h1
        exact ih2 hDot.2 _ _ h1.1 h1.2.1 h1.2.2

/-- Theorem 12: End-to-end multi-iteration non-interference.
    For any `n` iterations of a dot-only loop body, arbitrarily changing `outer`
    (for instance, introducing `acc = 999999` in `outer`) produces identical final
    loop-carried state `prev` and `next`. -/
theorem runIterations_dot_only_outer_noninterference (n : Nat) (body : Stmt)
    (hDot : body.isDotOnly = true)
    (st1 st2 : LoopState)
    (hPrev : st1.prev = st2.prev)
    (hNext : st1.next = st2.next)
    (hStep : st1.stepLocals = st2.stepLocals) :
    match runIterations n body st1, runIterations n body st2 with
    | some r1, some r2 => r1.prev = r2.prev ∧ r1.next = r2.next
    | none, none => True
    | _, _ => False := by
  induction n generalizing st1 st2 with
  | zero =>
      simp [runIterations, hPrev, hNext]
  | succ k ih =>
      have hExec := execStmt_dot_only_outer_noninterference body hDot st1 st2 hPrev hNext hStep
      simp only [runIterations]
      cases he1 : execStmt st1 body with
      | none =>
          cases he2 : execStmt st2 body with
          | none => trivial
          | some _ => simp [he1, he2] at hExec
      | some a1 =>
          cases he2 : execStmt st2 body with
          | none => simp [he1, he2] at hExec
          | some a2 =>
              simp only [he1, he2] at hExec
              have hCommitPrev : (commitStep a1).prev = (commitStep a2).prev := by
                simp [commitStep, hExec.1, hExec.2.1]
              exact ih (commitStep a1) (commitStep a2) hCommitPrev rfl rfl

/-- Canonical same-name loop body `.acc' = .acc + acc`: simultaneously reads loop-carried
    `.acc` and outer lexical `acc` on the same line with zero ambiguity. -/
def sameNameAccumBody : Stmt :=
  .setDotNext "acc" (.add (.dotField "acc") (.bareVar "acc"))

/-- Theorem 13: Exact closed-form induction for same-name outer/loop coexistence.
    Running `n` iterations of `.acc' = .acc + acc` with outer `acc = delta` and initial
    loop state `.acc = init` yields final `.acc = init + n * delta` while leaving outer
    `acc = delta` completely untouched. -/
theorem loop_same_name_outer_offset_exact
    (n : Nat) (init delta : Val) :
    ∃ finalSt : LoopState,
      runIterations n sameNameAccumBody
        { outer := [("acc", delta)]
          stepLocals := []
          prev := [("acc", init)]
          next := [] } = some finalSt ∧
      storeGet finalSt.prev "acc" = some (init + (n : Int) * delta) ∧
      storeGet finalSt.outer "acc" = some delta := by
  induction n generalizing init with
  | zero =>
      refine ⟨{ outer := [("acc", delta)], stepLocals := [], prev := [("acc", init)], next := [] },
              rfl, ?_, ?_⟩
      · simp [storeGet]
      · simp [storeGet]
  | succ k ih =>
      have hStep :
          execStmt
            { outer := [("acc", delta)], stepLocals := [], prev := [("acc", init)], next := [] }
            sameNameAccumBody =
          some { outer := [("acc", delta)]
                 stepLocals := []
                 prev := [("acc", init)]
                 next := [("acc", init + delta)] } := by
        rfl
      have hCommit :
          commitStep
            { outer := [("acc", delta)]
              stepLocals := []
              prev := [("acc", init)]
              next := [("acc", init + delta)] } =
          { outer := [("acc", delta)]
            stepLocals := []
            prev := [("acc", init + delta)]
            next := [] } := by
        rfl
      rcases ih (init + delta) with ⟨finalSt, hRun, hPrev, hOuter⟩
      refine ⟨finalSt, ?_, ?_, hOuter⟩
      · simp only [runIterations, hStep, hCommit]
        exact hRun
      · rw [hPrev]
        congr 1
        have hCast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.natCast_add k 1
        rw [hCast]
        have hDist : ((k : Int) + 1) * delta = (k : Int) * delta + 1 * delta :=
          Int.add_mul (k : Int) 1 delta
        rw [hDist, Int.one_mul, Int.add_assoc, Int.add_comm delta ((k : Int) * delta)]

/-! ## 4. Negative Control: Why Unprefixed Legacy Loop Syntax Is Ambiguous -/

/-- Hypothetical legacy resolver without mandatory `.` prefix that prefers outer locals first. -/
def legacyOuterFirstResolve (sc : LoopScope) (x : Name) : BindingTarget :=
  if sc.outerLocals.contains x then .outerLocal x
  else if sc.loopFields.contains x then .loopStatePrev x
  else .unresolved x

/-- Hypothetical legacy resolver without mandatory `.` prefix that prefers loop fields first. -/
def legacyLoopFirstResolve (sc : LoopScope) (x : Name) : BindingTarget :=
  if sc.loopFields.contains x then .loopStatePrev x
  else if sc.outerLocals.contains x then .outerLocal x
  else .unresolved x

/-- Theorem 14 (Negative Control): Without mandatory dot-prefixing, any name `x` that
    appears in both `outerLocals` and `loopFields` is genuinely ambiguous — outer-first
    and loop-first resolvers disagree on the same bare syntax — whereas v0.9.1's
    `resolveRef` cleanly separates `.bare x` (`outerLocal x`) from `.dotRead x`
    (`loopStatePrev x`). -/
theorem neg_legacy_unprefixed_syntax_ambiguous
    (sc : LoopScope) (x : Name)
    (hOuter : sc.outerLocals.contains x = true)
    (hNoStep : sc.stepLocals.contains x = false)
    (hField : sc.loopFields.contains x = true) :
    legacyOuterFirstResolve sc x ≠ legacyLoopFirstResolve sc x ∧
    resolveRef sc (.bare x) = .outerLocal x ∧
    resolveRef sc (.dotRead x) = .loopStatePrev x := by
  simp only [legacyOuterFirstResolve, legacyLoopFirstResolve, resolveRef,
             hOuter, hNoStep, hField, Bool.false_eq_true, ↓reduceIte]
  simp

/-! ## 5. Executable Witnesses (`rfl`) -/

private def sampleScope : LoopScope :=
  { outerLocals := ["acc", "limit"]
    stepLocals := ["tmp"]
    loopFields := ["acc", "count"] }

theorem witness_bare_acc_hits_outer :
    resolveRef sampleScope (.bare "acc") = .outerLocal "acc" := rfl

theorem witness_dot_acc_hits_loop_prev :
    resolveRef sampleScope (.dotRead "acc") = .loopStatePrev "acc" := rfl

theorem witness_dot_acc_prime_hits_loop_next :
    resolveRef sampleScope (.dotWrite "acc") = .loopStateNext "acc" := rfl

theorem witness_five_iterations_same_name_coexistence :
    (runIterations 5 sameNameAccumBody
      { outer := [("acc", 100)]
        stepLocals := []
        prev := [("acc", 0)]
        next := [] }).map (fun st => (storeGet st.prev "acc", storeGet st.outer "acc")) =
    some (some 500, some 100) := rfl

end ZedVerify.V091DotLoopUnambig
