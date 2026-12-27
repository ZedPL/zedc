/-!
# Lexical Scope Disambiguation: Explicit `.field` Loop Accumulators vs. Shadowed Local Binders

Task: `w104_31_lean_dot_field_scope` — Standalone zero-trust Lean 4.36.0 formalization
(`Init` only; zero `import`, zero unproven assumptions, zero warnings).
Verify: `lean --trust=0 -DwarningAsError=true verify/lean/W104DotFieldScopeSound.lean`

Formalizes lexical scope disambiguation in ZedPL between:
1. Explicit dotted loop accumulator references (`.field` reads and `.field = rhs` staged writes),
2. Lexically scoped, arbitrarily nested and shadowed local binders (`let x = ... in ...`,
   block-scoped `letLocal`, and inner lexical blocks).

Key mechanized results:
- Strict namespace separation between lexical scope stacks (`LexStack`) and accumulator stores
  (`AccStore`, current + staged), with simultaneous same-name coexistence.
- Free-local coincidence theorem (`evalExpr_lex_coincidence`) and arbitrary-depth shadowing
  immunity (`evalExpr_shadow_acc_name_irrelevant`).
- Block lexical restoration (`evalStmt_block_restores_lex`), within-iteration read-snapshot
  preservation (`evalStmt_preserves_acc`), and unwritten-field frame rule.
- Multi-iteration loop lexical hygiene (`runLoopN_shadow_local_invariant`).
- Alpha-renaming soundness for local binders even when the fresh local name collides with a
  live `.field` accumulator name (`evalExpr_alpha_rename_let`).
- Static elaborator totality and zero-capture soundness (`elabExpr_sound`).
- Constructive negative controls demonstrating silent shadowing capture when accumulator and
  local namespaces are not partitioned, plus concrete end-to-end multi-iteration loop and
  alpha-renaming witnesses.
-/

namespace ZedVerify.W104DotFieldScopeSound

/-! ## Section 1: Identifiers, Values, Accumulator Stores, and Lexical Scope Stacks -/

abbrev Name := Nat
abbrev Val := Int

/-- Functional store for loop accumulator fields (current snapshot or staged next-iteration). -/
abbrev AccStore := Name → Option Val

namespace AccStore

def empty : AccStore := fun _ => none

def set (s : AccStore) (k : Name) (v : Val) : AccStore :=
  fun x => if x == k then some v else s x

def merge (curr staged : AccStore) : AccStore :=
  fun f => match staged f with | some v => some v | none => curr f

def ofList : List (Name × Val) → AccStore
  | [] => empty
  | (k, v) :: rest => (ofList rest).set k v

theorem set_eq (s : AccStore) (k : Name) (v : Val) : (s.set k v) k = some v := by
  simp [set]

theorem set_ne (s : AccStore) {k x : Name} (h : x ≠ k) (v : Val) :
    (s.set k v) x = s x := by
  simp [set, beq_false_of_ne h]

theorem set_overwrite (s : AccStore) (k : Name) (v1 v2 : Val) :
    (s.set k v1).set k v2 = s.set k v2 := by
  funext x
  by_cases h : x = k
  · subst h; simp [set]
  · simp [set, beq_false_of_ne h]

theorem set_comm (s : AccStore) {k1 k2 : Name} (h : k1 ≠ k2) (v1 v2 : Val) :
    (s.set k1 v1).set k2 v2 = (s.set k2 v2).set k1 v1 := by
  funext x
  by_cases h2 : x = k2
  · subst h2; simp [set, beq_false_of_ne (Ne.symm h)]
  · by_cases h1 : x = k1
    · subst h1; simp [set, beq_false_of_ne h]
    · simp [set, beq_false_of_ne h1, beq_false_of_ne h2]

theorem merge_staged_some (curr staged : AccStore) (f : Name) (v : Val)
    (h : staged f = some v) : merge curr staged f = some v := by
  simp [merge, h]

theorem merge_staged_none (curr staged : AccStore) (f : Name)
    (h : staged f = none) : merge curr staged f = curr f := by
  simp [merge, h]

theorem merge_empty_right (curr : AccStore) : merge curr empty = curr := by
  funext f; simp [merge, empty]

end AccStore

/-- Lexical scope stack: head entries are innermost local binders and shadow outer entries. -/
abbrev LexStack := List (Name × Val)

namespace LexStack

def empty : LexStack := []

def push (stk : LexStack) (x : Name) (v : Val) : LexStack := (x, v) :: stk

def lookup : LexStack → Name → Option Val
  | [], _ => none
  | (k, v) :: rest, x => if x == k then some v else lookup rest x

theorem lookup_empty (x : Name) : lookup empty x = none := rfl

theorem lookup_push_eq (stk : LexStack) (x : Name) (v : Val) :
    lookup (push stk x v) x = some v := by
  simp [push, lookup]

theorem lookup_push_ne (stk : LexStack) {k x : Name} (h : x ≠ k) (v : Val) :
    lookup (push stk k v) x = lookup stk x := by
  simp [push, lookup, beq_false_of_ne h]

theorem lookup_append_of_some (ext stk : LexStack) (x : Name) (v : Val)
    (h : lookup ext x = some v) : lookup (ext ++ stk) x = some v := by
  induction ext with
  | nil => simp [lookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, val⟩
    simp only [List.cons_append, lookup] at h ⊢
    by_cases hxk : x = k
    · subst hxk; simp at h ⊢; exact h
    · simp [beq_false_of_ne hxk] at h ⊢; exact ih h

theorem lookup_append_of_none (ext stk : LexStack) (x : Name)
    (h : lookup ext x = none) : lookup (ext ++ stk) x = lookup stk x := by
  induction ext with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, val⟩
    simp only [List.cons_append, lookup] at h ⊢
    by_cases hxk : x = k
    · subst hxk; simp at h
    · simp [beq_false_of_ne hxk] at h ⊢; exact ih h

end LexStack

/-- Execution state separating lexical locals, current loop accumulators, and staged writes. -/
structure State where
  lex    : LexStack
  acc    : AccStore
  staged : AccStore

namespace State

def empty : State := ⟨LexStack.empty, AccStore.empty, AccStore.empty⟩

def pushLocal (st : State) (x : Name) (v : Val) : State :=
  { st with lex := st.lex.push x v }

def pushLocals (st : State) (ext : LexStack) : State :=
  { st with lex := ext ++ st.lex }

def withLex (st : State) (stk : LexStack) : State :=
  { st with lex := stk }

def setAcc (st : State) (f : Name) (v : Val) : State :=
  { st with acc := st.acc.set f v }

def stageAcc (st : State) (f : Name) (v : Val) : State :=
  { st with staged := st.staged.set f v }

def commitIter (outerLex : LexStack) (st : State) : State :=
  { lex := outerLex
    acc := AccStore.merge st.acc st.staged
    staged := AccStore.empty }

end State

/-- Explicit syntactic reference category in ZedPL's partitioned scope discipline. -/
inductive RefKind where
  | localIdent
  | dotField
  | dotStaged
  deriving DecidableEq, Repr

/-- Partitioned resolution: each syntactic reference kind queries strictly one namespace. -/
def resolve (st : State) : RefKind → Name → Option Val
  | .localIdent, x => st.lex.lookup x
  | .dotField,   f => st.acc f
  | .dotStaged,  f => st.staged f

/-- Legacy unpartitioned resolution (negative-control baseline): bare `x` checks locals first,
    then falls back to loop accumulators. -/
def resolveUnpartitioned (st : State) (x : Name) : Option Val :=
  match st.lex.lookup x with
  | some v => some v
  | none   => st.acc x

/-! ## Section 2: Core Namespace Partitioning & Shadowing Immunity -/

theorem refKind_pairwise_disjoint :
    RefKind.localIdent ≠ RefKind.dotField ∧
    RefKind.localIdent ≠ RefKind.dotStaged ∧
    RefKind.dotField ≠ RefKind.dotStaged :=
  ⟨by decide, by decide, by decide⟩

theorem pushLocal_preserves_dotField (st : State) (x f : Name) (v : Val) :
    resolve (st.pushLocal x v) .dotField f = resolve st .dotField f := rfl

theorem pushLocal_preserves_dotStaged (st : State) (x f : Name) (v : Val) :
    resolve (st.pushLocal x v) .dotStaged f = resolve st .dotStaged f := rfl

theorem pushLocals_preserves_dotField (st : State) (ext : LexStack) (f : Name) :
    resolve (st.pushLocals ext) .dotField f = resolve st .dotField f := rfl

theorem setAcc_preserves_local (st : State) (f x : Name) (v : Val) :
    resolve (st.setAcc f v) .localIdent x = resolve st .localIdent x := rfl

theorem stageAcc_preserves_local (st : State) (f x : Name) (v : Val) :
    resolve (st.stageAcc f v) .localIdent x = resolve st .localIdent x := rfl

theorem stageAcc_preserves_dotField (st : State) (f g : Name) (v : Val) :
    resolve (st.stageAcc f v) .dotField g = resolve st .dotField g := rfl

/-- Simultaneous same-name coexistence: a local binder, a current `.field` accumulator,
    and a staged `.field` update sharing the exact same identifier `k` resolve independently. -/
theorem same_name_triple_coexistence (st : State) (k : Name) (vLoc vAcc vStaged : Val) :
    let st' := ((st.pushLocal k vLoc).setAcc k vAcc).stageAcc k vStaged
    resolve st' .localIdent k = some vLoc ∧
    resolve st' .dotField k = some vAcc ∧
    resolve st' .dotStaged k = some vStaged := by
  simp [resolve, State.pushLocal, State.setAcc, State.stageAcc,
        LexStack.lookup_push_eq, AccStore.set_eq]

/-- Nested lexical shadowing: pushing an inner binder `x ↦ vInner` over `x ↦ vOuter`
    shadows the local inside the inner scope, restoring `vOuter` when popped, while
    `.x` remains completely unaffected at every depth. -/
theorem inner_shadow_restores_outer_and_preserves_dotField
    (st : State) (x : Name) (vOuter vInner vAcc : Val) :
    let stOuter := (st.setAcc x vAcc).pushLocal x vOuter
    let stInner := stOuter.pushLocal x vInner
    let stRestored := stInner.withLex stOuter.lex
    resolve stOuter .localIdent x = some vOuter ∧
    resolve stInner .localIdent x = some vInner ∧
    resolve stRestored .localIdent x = some vOuter ∧
    resolve stOuter .dotField x = some vAcc ∧
    resolve stInner .dotField x = some vAcc ∧
    resolve stRestored .dotField x = some vAcc := by
  simp [resolve, State.setAcc, State.pushLocal, State.withLex,
        LexStack.lookup_push_eq, AccStore.set_eq]

/-! ## Section 3: Expression Language, Free Locals & Lexical Coincidence -/

inductive BinOp where
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

def evalBinOp : BinOp → Val → Val → Val
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

inductive Expr where
  | lit      (n : Val)
  | localVar (x : Name)
  | dotField (f : Name)
  | bin      (op : BinOp) (lhs rhs : Expr)
  | letIn    (x : Name) (rhs body : Expr)
  | ifPos    (cond tBranch eBranch : Expr)
  deriving DecidableEq, Repr

/-- Big-step expression evaluator with explicit `.field` vs. lexical `localVar` separation. -/
def evalExpr (st : State) : Expr → Option Val
  | .lit n => some n
  | .localVar x => resolve st .localIdent x
  | .dotField f => resolve st .dotField f
  | .bin op a b =>
      match evalExpr st a, evalExpr st b with
      | some va, some vb => some (evalBinOp op va vb)
      | _, _ => none
  | .letIn x rhs body =>
      match evalExpr st rhs with
      | some vr => evalExpr (st.pushLocal x vr) body
      | none => none
  | .ifPos c t e =>
      match evalExpr st c with
      | some vc => if vc > 0 then evalExpr st t else evalExpr st e
      | none => none

/-- Free lexical local variables of an expression (`dotField` contributes NO free locals). -/
def Expr.freeLocals : Expr → List Name
  | .lit _ => []
  | .localVar x => [x]
  | .dotField _ => []
  | .bin _ a b => a.freeLocals ++ b.freeLocals
  | .letIn x rhs body => rhs.freeLocals ++ body.freeLocals.filter (fun y => y != x)
  | .ifPos c t e => c.freeLocals ++ t.freeLocals ++ e.freeLocals

/-- Referenced `.field` accumulators of an expression (`localVar` and `letIn` binders
    never bind or remove `.field` references). -/
def Expr.dotFields : Expr → List Name
  | .lit _ => []
  | .localVar _ => []
  | .dotField f => [f]
  | .bin _ a b => a.dotFields ++ b.dotFields
  | .letIn _ rhs body => rhs.dotFields ++ body.dotFields
  | .ifPos c t e => c.dotFields ++ t.dotFields ++ e.dotFields

/-- Free-local coincidence theorem: two states with the same accumulator store that agree
    on all free lexical variables of `e` evaluate `e` identically, regardless of arbitrarily
    many shadowed local binders (including binders sharing accumulator names). -/
theorem evalExpr_lex_coincidence (e : Expr) :
    ∀ (st1 st2 : State),
      st1.acc = st2.acc →
      (∀ x, x ∈ e.freeLocals → st1.lex.lookup x = st2.lex.lookup x) →
      evalExpr st1 e = evalExpr st2 e := by
  induction e with
  | lit _ =>
    intro st1 st2 _ _; rfl
  | localVar x =>
    intro st1 st2 _ hlex
    simp only [evalExpr, resolve]
    exact hlex x (by simp [Expr.freeLocals])
  | dotField f =>
    intro st1 st2 hacc _
    simp only [evalExpr, resolve, hacc]
  | bin op a b iha ihb =>
    intro st1 st2 hacc hlex
    have ha : evalExpr st1 a = evalExpr st2 a :=
      iha st1 st2 hacc (fun x hx => hlex x (List.mem_append_left _ hx))
    have hb : evalExpr st1 b = evalExpr st2 b :=
      ihb st1 st2 hacc (fun x hx => hlex x (List.mem_append_right _ hx))
    simp only [evalExpr, ha, hb]
  | letIn x rhs body ihr ihb =>
    intro st1 st2 hacc hlex
    have hr : evalExpr st1 rhs = evalExpr st2 rhs :=
      ihr st1 st2 hacc (fun y hy => hlex y (List.mem_append_left _ hy))
    simp only [evalExpr, hr]
    cases evalExpr st2 rhs with
    | none => rfl
    | some vr =>
      apply ihb (st1.pushLocal x vr) (st2.pushLocal x vr) hacc
      intro y hy
      by_cases hyx : y = x
      · subst hyx; simp [State.pushLocal, LexStack.lookup_push_eq]
      · simp only [State.pushLocal, LexStack.lookup_push_ne _ hyx]
        apply hlex y
        apply List.mem_append_right
        simp [List.mem_filter, hy, bne_iff_ne, hyx]
  | ifPos c t e ihc iht ihe =>
    intro st1 st2 hacc hlex
    have hc : evalExpr st1 c = evalExpr st2 c :=
      ihc st1 st2 hacc (fun x hx => hlex x (List.mem_append_left _ (List.mem_append_left _ hx)))
    have ht : evalExpr st1 t = evalExpr st2 t :=
      iht st1 st2 hacc (fun x hx => hlex x (List.mem_append_left _ (List.mem_append_right _ hx)))
    have he : evalExpr st1 e = evalExpr st2 e :=
      ihe st1 st2 hacc (fun x hx => hlex x (List.mem_append_right _ hx))
    simp only [evalExpr, hc, ht, he]

/-- Corollary: pushing a local binder `(f, v)` that is not free in `e` leaves `evalExpr`
    completely unchanged — even when `f` is an active `.field` accumulator read inside `e`. -/
theorem evalExpr_shadow_acc_name_irrelevant (st : State) (e : Expr) (f : Name) (v : Val)
    (hnotfree : f ∉ e.freeLocals) :
    evalExpr (st.pushLocal f v) e = evalExpr st e := by
  apply evalExpr_lex_coincidence e (st.pushLocal f v) st rfl
  intro x hx
  have hne : x ≠ f := fun heq => hnotfree (heq ▸ hx)
  exact LexStack.lookup_push_ne st.lex hne v

/-- Corollary: expressions with no free locals (e.g., pure `.field` arithmetic) are
    invariant under replacing the entire lexical scope stack. -/
theorem evalExpr_closed_lex_invariant (st : State) (e : Expr) (stk' : LexStack)
    (hclosed : e.freeLocals = []) :
    evalExpr (st.withLex stk') e = evalExpr st e := by
  apply evalExpr_lex_coincidence e (st.withLex stk') st rfl
  intro x hx; rw [hclosed] at hx; cases hx

/-- Staging a next-iteration accumulator update never affects expression evaluation in
    the current iteration. -/
theorem evalExpr_staged_irrelevant (st : State) (e : Expr) (staged' : AccStore) :
    evalExpr { st with staged := staged' } e = evalExpr st e := by
  apply evalExpr_lex_coincidence e { st with staged := staged' } st rfl
  intro _ _; rfl

/-! ## Section 4: Block-Scoped Statements, Frame Rules & Lexical Restoration -/

inductive Stmt where
  | skip
  | letLocal (x : Name) (rhs : Expr)
  | setDot   (f : Name) (rhs : Expr)
  | seq      (s1 s2 : Stmt)
  | block    (body : Stmt)
  | ifPos    (cond : Expr) (tBranch eBranch : Stmt)
  deriving DecidableEq, Repr

/-- Big-step statement semantics:
    - `letLocal` pushes onto `lex` without touching `acc` or `staged`,
    - `setDot` stages `.f = rhs` in `staged` without touching `lex` or `acc`,
    - `block` executes `body` and restores the enclosing `lex` stack on exit. -/
def evalStmt (st : State) : Stmt → Option State
  | .skip => some st
  | .letLocal x rhs =>
      match evalExpr st rhs with
      | some v => some (st.pushLocal x v)
      | none => none
  | .setDot f rhs =>
      match evalExpr st rhs with
      | some v => some (st.stageAcc f v)
      | none => none
  | .seq s1 s2 =>
      match evalStmt st s1 with
      | some st1 => evalStmt st1 s2
      | none => none
  | .block body =>
      match evalStmt st body with
      | some st1 => some (st1.withLex st.lex)
      | none => none
  | .ifPos c t e =>
      match evalExpr st c with
      | some vc => if vc > 0 then evalStmt st t else evalStmt st e
      | none => none

/-- Accumulator fields written by a statement. -/
def Stmt.writtenFields : Stmt → List Name
  | .skip => []
  | .letLocal _ _ => []
  | .setDot f _ => [f]
  | .seq s1 s2 => s1.writtenFields ++ s2.writtenFields
  | .block body => body.writtenFields
  | .ifPos _ t e => t.writtenFields ++ e.writtenFields

/-- Locals bound at the current block level (not inside nested `block` or branches). -/
def Stmt.boundLocals : Stmt → List Name
  | .skip => []
  | .letLocal x _ => [x]
  | .setDot _ _ => []
  | .seq s1 s2 => s1.boundLocals ++ s2.boundLocals
  | .block _ => []
  | .ifPos _ _ _ => []

/-- Free lexical locals read by a statement (accounting for sequential `letLocal` bindings). -/
def Stmt.freeLocals : Stmt → List Name
  | .skip => []
  | .letLocal _ rhs => rhs.freeLocals
  | .setDot _ rhs => rhs.freeLocals
  | .seq s1 s2 =>
      s1.freeLocals ++ s2.freeLocals.filter (fun y => !(s1.boundLocals.contains y))
  | .block body => body.freeLocals
  | .ifPos c t e => c.freeLocals ++ t.freeLocals ++ e.freeLocals

/-- Within a single iteration, executing any statement never mutates the current-iteration
    `.field` snapshot (`st.acc`). -/
theorem evalStmt_preserves_acc (s : Stmt) :
    ∀ (st st' : State), evalStmt st s = some st' → st'.acc = st.acc := by
  induction s with
  | skip =>
    intro st st' h; simp [evalStmt] at h; cases h; rfl
  | letLocal _ rhs =>
    intro st st' h
    simp only [evalStmt] at h
    cases he : evalExpr st rhs with
    | none => rw [he] at h; cases h
    | some v => rw [he] at h; cases h; rfl
  | setDot _ rhs =>
    intro st st' h
    simp only [evalStmt] at h
    cases he : evalExpr st rhs with
    | none => rw [he] at h; cases h
    | some v => rw [he] at h; cases h; rfl
  | seq s1 s2 ih1 ih2 =>
    intro st st' h
    simp only [evalStmt] at h
    cases h1 : evalStmt st s1 with
    | none => rw [h1] at h; cases h
    | some st1 =>
      rw [h1] at h
      exact Eq.trans (ih2 st1 st' h) (ih1 st st1 h1)
  | block body ih =>
    intro st st' h
    simp only [evalStmt] at h
    cases hb : evalStmt st body with
    | none => rw [hb] at h; cases h
    | some st1 =>
      rw [hb] at h; cases h
      exact ih st st1 hb
  | ifPos c t e iht ihe =>
    intro st st' h
    simp only [evalStmt] at h
    cases hc : evalExpr st c with
    | none => rw [hc] at h; cases h
    | some vc =>
      rw [hc] at h
      dsimp only at h
      split at h
      · exact iht st st' h
      · exact ihe st st' h

/-- Block lexical restoration: a `block` statement restores the exact enclosing lexical stack
    on exit, preventing shadowed locals from leaking out. -/
theorem evalStmt_block_restores_lex (st st' : State) (body : Stmt)
    (h : evalStmt st (.block body) = some st') : st'.lex = st.lex := by
  simp only [evalStmt] at h
  cases hb : evalStmt st body with
  | none => rw [hb] at h; cases h
  | some st1 => rw [hb] at h; cases h; rfl

/-- Unwritten-field frame rule: if `f ∉ s.writtenFields`, executing `s` leaves `staged f`
    completely untouched. -/
theorem evalStmt_unwritten_staged_preserved (s : Stmt) :
    ∀ (st st' : State) (f : Name),
      evalStmt st s = some st' →
      f ∉ s.writtenFields →
      st'.staged f = st.staged f := by
  induction s with
  | skip =>
    intro st st' f h _; simp [evalStmt] at h; cases h; rfl
  | letLocal _ rhs =>
    intro st st' f h _
    simp only [evalStmt] at h
    cases he : evalExpr st rhs with
    | none => rw [he] at h; cases h
    | some v => rw [he] at h; cases h; rfl
  | setDot g rhs =>
    intro st st' f h hnot
    simp only [evalStmt] at h
    have hne : f ≠ g := by
      intro heq; apply hnot; simp [Stmt.writtenFields, heq]
    cases he : evalExpr st rhs with
    | none => rw [he] at h; cases h
    | some v =>
      rw [he] at h; cases h
      exact AccStore.set_ne st.staged hne v
  | seq s1 s2 ih1 ih2 =>
    intro st st' f h hnot
    have hnot1 : f ∉ s1.writtenFields := fun hm => hnot (List.mem_append_left _ hm)
    have hnot2 : f ∉ s2.writtenFields := fun hm => hnot (List.mem_append_right _ hm)
    simp only [evalStmt] at h
    cases h1 : evalStmt st s1 with
    | none => rw [h1] at h; cases h
    | some st1 =>
      rw [h1] at h
      exact Eq.trans (ih2 st1 st' f h hnot2) (ih1 st st1 f h1 hnot1)
  | block body ih =>
    intro st st' f h hnot
    simp only [evalStmt] at h
    cases hb : evalStmt st body with
    | none => rw [hb] at h; cases h
    | some st1 =>
      rw [hb] at h; cases h
      exact ih st st1 f hb hnot
  | ifPos c t e iht ihe =>
    intro st st' f h hnot
    have hnotT : f ∉ t.writtenFields := fun hm => hnot (List.mem_append_left _ hm)
    have hnotE : f ∉ e.writtenFields := fun hm => hnot (List.mem_append_right _ hm)
    simp only [evalStmt] at h
    cases hc : evalExpr st c with
    | none => rw [hc] at h; cases h
    | some vc =>
      rw [hc] at h
      dsimp only at h
      split at h
      · exact iht st st' f h hnotT
      · exact ihe st st' f h hnotE

/-- Statement lexical-coincidence theorem: if two states have identical `acc` and `staged`
    stores and agree on all `x ∈ s.freeLocals`, then `evalStmt` either fails on both or
    succeeds with identical `acc` and `staged` stores and preserves agreement on all locals
    that are bound by `s` or previously agreed. -/
theorem evalStmt_lex_coincidence (s : Stmt) :
    ∀ (st1 st2 : State),
      st1.acc = st2.acc →
      st1.staged = st2.staged →
      (∀ x, x ∈ s.freeLocals → st1.lex.lookup x = st2.lex.lookup x) →
      match evalStmt st1 s, evalStmt st2 s with
      | none, none => True
      | some r1, some r2 =>
          r1.acc = r2.acc ∧
          r1.staged = r2.staged ∧
          (∀ x, x ∈ s.boundLocals → r1.lex.lookup x = r2.lex.lookup x) ∧
          (∀ x, st1.lex.lookup x = st2.lex.lookup x → r1.lex.lookup x = r2.lex.lookup x)
      | _, _ => False := by
  induction s with
  | skip =>
    intro st1 st2 hacc hstg _
    simp only [evalStmt]
    exact ⟨hacc, hstg, (by intro _ hx; cases hx), fun _ h => h⟩
  | letLocal x rhs =>
    intro st1 st2 hacc hstg hlex
    have hr : evalExpr st1 rhs = evalExpr st2 rhs :=
      evalExpr_lex_coincidence rhs st1 st2 hacc hlex
    simp only [evalStmt, hr]
    cases evalExpr st2 rhs with
    | none => trivial
    | some v =>
      refine ⟨hacc, hstg, ?_, ?_⟩
      · intro y hy
        simp only [Stmt.boundLocals, List.mem_singleton] at hy
        subst hy; simp [State.pushLocal, LexStack.lookup_push_eq]
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp [State.pushLocal, LexStack.lookup_push_eq]
        · simp [State.pushLocal, LexStack.lookup_push_ne _ hyx, hy]
  | setDot f rhs =>
    intro st1 st2 hacc hstg hlex
    have hr : evalExpr st1 rhs = evalExpr st2 rhs :=
      evalExpr_lex_coincidence rhs st1 st2 hacc hlex
    simp only [evalStmt, hr]
    cases evalExpr st2 rhs with
    | none => trivial
    | some v =>
      exact ⟨hacc, by simp [State.stageAcc, hstg], (by intro _ hx; cases hx), fun _ h => h⟩
  | seq s1 s2 ih1 ih2 =>
    intro st1 st2 hacc hstg hlex
    have h1 := ih1 st1 st2 hacc hstg (fun x hx => hlex x (List.mem_append_left _ hx))
    simp only [evalStmt]
    cases hs1 : evalStmt st1 s1 with
    | none =>
      cases hs2 : evalStmt st2 s1 with
      | none => trivial
      | some _ => rw [hs1, hs2] at h1; exact False.elim h1
    | some r1 =>
      cases hs2 : evalStmt st2 s1 with
      | none => rw [hs1, hs2] at h1; exact False.elim h1
      | some r2 =>
        rw [hs1, hs2] at h1
        dsimp only
        rcases h1 with ⟨hrAcc, hrStg, hrBound, hrPres⟩
        have hlex2 : ∀ x, x ∈ s2.freeLocals → r1.lex.lookup x = r2.lex.lookup x := by
          intro x hx
          by_cases hb : x ∈ s1.boundLocals
          · exact hrBound x hb
          · apply hrPres x
            apply hlex x
            apply List.mem_append_right
            simp only [List.mem_filter, hx, true_and, Bool.not_eq_true']
            cases hc : s1.boundLocals.contains x with
            | false => rfl
            | true => exact False.elim (hb (List.contains_iff_mem.mp hc))
        have h2 := ih2 r1 r2 hrAcc hrStg hlex2
        cases ht1 : evalStmt r1 s2 with
        | none =>
          cases ht2 : evalStmt r2 s2 with
          | none => trivial
          | some _ => rw [ht1, ht2] at h2; exact False.elim h2
        | some u1 =>
          cases ht2 : evalStmt r2 s2 with
          | none => rw [ht1, ht2] at h2; exact False.elim h2
          | some u2 =>
            rw [ht1, ht2] at h2
            rcases h2 with ⟨huAcc, huStg, huBound, huPres⟩
            refine ⟨huAcc, huStg, ?_, ?_⟩
            · intro x hx
              simp only [Stmt.boundLocals, List.mem_append] at hx
              rcases hx with hx1 | hx2
              · exact huPres x (hrBound x hx1)
              · exact huBound x hx2
            · intro x hx
              exact huPres x (hrPres x hx)
  | block body ih =>
    intro st1 st2 hacc hstg hlex
    have hb := ih st1 st2 hacc hstg hlex
    simp only [evalStmt]
    cases hs1 : evalStmt st1 body with
    | none =>
      cases hs2 : evalStmt st2 body with
      | none => trivial
      | some _ => rw [hs1, hs2] at hb; exact False.elim hb
    | some r1 =>
      cases hs2 : evalStmt st2 body with
      | none => rw [hs1, hs2] at hb; exact False.elim hb
      | some r2 =>
        rw [hs1, hs2] at hb
        dsimp only
        rcases hb with ⟨hrAcc, hrStg, _, _⟩
        exact ⟨hrAcc, hrStg, (by intro _ hx; cases hx), fun _ h => h⟩
  | ifPos c t e iht ihe =>
    intro st1 st2 hacc hstg hlex
    have hc : evalExpr st1 c = evalExpr st2 c :=
      evalExpr_lex_coincidence c st1 st2 hacc
        (fun x hx => hlex x (List.mem_append_left _ (List.mem_append_left _ hx)))
    simp only [evalStmt, hc]
    cases evalExpr st2 c with
    | none => trivial
    | some vc =>
      dsimp only
      by_cases hpos : vc > 0
      · simp only [hpos, ↓reduceIte]
        have ht := iht st1 st2 hacc hstg
          (fun x hx => hlex x (List.mem_append_left _ (List.mem_append_right _ hx)))
        cases hs1 : evalStmt st1 t with
        | none =>
          cases hs2 : evalStmt st2 t with
          | none => trivial
          | some _ => rw [hs1, hs2] at ht; exact False.elim ht
        | some r1 =>
          cases hs2 : evalStmt st2 t with
          | none => rw [hs1, hs2] at ht; exact False.elim ht
          | some r2 =>
            rw [hs1, hs2] at ht
            rcases ht with ⟨hrAcc, hrStg, _, hrPres⟩
            exact ⟨hrAcc, hrStg, (by intro _ hx; cases hx), hrPres⟩
      · simp only [hpos, ↓reduceIte]
        have he := ihe st1 st2 hacc hstg
          (fun x hx => hlex x (List.mem_append_right _ hx))
        cases hs1 : evalStmt st1 e with
        | none =>
          cases hs2 : evalStmt st2 e with
          | none => trivial
          | some _ => rw [hs1, hs2] at he; exact False.elim he
        | some r1 =>
          cases hs2 : evalStmt st2 e with
          | none => rw [hs1, hs2] at he; exact False.elim he
          | some r2 =>
            rw [hs1, hs2] at he
            rcases he with ⟨hrAcc, hrStg, _, hrPres⟩
            exact ⟨hrAcc, hrStg, (by intro _ hx; cases hx), hrPres⟩

/-! ## Section 5: Multi-Iteration Loop Semantics & Shadow-Injection Invariance -/

/-- Execute one loop iteration and commit staged `.field` updates while restoring `outerLex`. -/
def runLoopStep (outerLex : LexStack) (acc : AccStore) (body : Stmt) : Option AccStore :=
  match evalStmt { lex := outerLex, acc := acc, staged := AccStore.empty } body with
  | some st' => some (State.commitIter outerLex st').acc
  | none => none

/-- Execute `n` iterations of a loop body starting from `acc0`. -/
def runLoopN : Nat → LexStack → AccStore → Stmt → Option AccStore
  | 0, _, acc, _ => some acc
  | n + 1, outerLex, acc, body =>
      match runLoopStep outerLex acc body with
      | some acc1 => runLoopN n outerLex acc1 body
      | none => none

theorem commitIter_restores_outerLex (outerLex : LexStack) (st : State) :
    (State.commitIter outerLex st).lex = outerLex := rfl

theorem commitIter_clears_staged (outerLex : LexStack) (st : State) :
    (State.commitIter outerLex st).staged = AccStore.empty := rfl

/-- Single-step shadow-injection invariance: pushing a shadowing local binder `(f, v)` onto
    `outerLex` (even when `f` is a loop accumulator field!) does not alter `runLoopStep`
    whenever `f ∉ body.freeLocals`. -/
theorem runLoopStep_shadow_local_invariant
    (outerLex : LexStack) (acc : AccStore) (body : Stmt) (f : Name) (v : Val)
    (hnotfree : f ∉ body.freeLocals) :
    runLoopStep (outerLex.push f v) acc body = runLoopStep outerLex acc body := by
  have hcoinc := evalStmt_lex_coincidence body
    { lex := outerLex.push f v, acc := acc, staged := AccStore.empty }
    { lex := outerLex, acc := acc, staged := AccStore.empty }
    rfl rfl
    (fun x hx => LexStack.lookup_push_ne outerLex (by intro heq; subst heq; exact hnotfree hx) v)
  simp only [runLoopStep]
  cases h1 : evalStmt { lex := outerLex.push f v, acc := acc, staged := AccStore.empty } body with
  | none =>
    cases h2 : evalStmt { lex := outerLex, acc := acc, staged := AccStore.empty } body with
    | none => rfl
    | some _ => rw [h1, h2] at hcoinc; exact False.elim hcoinc
  | some r1 =>
    cases h2 : evalStmt { lex := outerLex, acc := acc, staged := AccStore.empty } body with
    | none => rw [h1, h2] at hcoinc; exact False.elim hcoinc
    | some r2 =>
      rw [h1, h2] at hcoinc
      rcases hcoinc with ⟨hacc, hstg, _, _⟩
      simp only [State.commitIter, hacc, hstg]

/-- Multi-iteration shadow-injection invariance: across any `n` iterations, an outer local
    binder sharing an accumulator name `f` (not free in `body`) leaves the final accumulator
    store bit-for-bit identical. -/
theorem runLoopN_shadow_local_invariant (n : Nat) :
    ∀ (outerLex : LexStack) (acc : AccStore) (body : Stmt) (f : Name) (v : Val),
      f ∉ body.freeLocals →
      runLoopN n (outerLex.push f v) acc body = runLoopN n outerLex acc body := by
  induction n with
  | zero =>
    intro _ _ _ _ _ _; rfl
  | succ k ih =>
    intro outerLex acc body f v hnotfree
    simp only [runLoopN, runLoopStep_shadow_local_invariant outerLex acc body f v hnotfree]
    cases runLoopStep outerLex acc body with
    | none => rfl
    | some acc1 => exact ih outerLex acc1 body f v hnotfree

/-! ## Section 6: Alpha-Renaming of Local Binders Preserves `.field` Semantics -/

/-- Rename free occurrences of local variable `old` to `fresh` in an expression.
    Crucially, `dotField f` is NEVER renamed, even when `f = old` or `f = fresh`. -/
def renameLocalExpr (old fresh : Name) : Expr → Expr
  | .lit n => .lit n
  | .localVar x => if x == old then .localVar fresh else .localVar x
  | .dotField f => .dotField f
  | .bin op a b => .bin op (renameLocalExpr old fresh a) (renameLocalExpr old fresh b)
  | .letIn x rhs body =>
      let rhs' := renameLocalExpr old fresh rhs
      if x == old then .letIn x rhs' body
      else .letIn x rhs' (renameLocalExpr old fresh body)
  | .ifPos c t e =>
      .ifPos (renameLocalExpr old fresh c)
             (renameLocalExpr old fresh t)
             (renameLocalExpr old fresh e)

theorem renameLocalExpr_preserves_dotFields (old fresh : Name) (e : Expr) :
    (renameLocalExpr old fresh e).dotFields = e.dotFields := by
  induction e with
  | lit _ => rfl
  | localVar x =>
    simp only [renameLocalExpr]
    split <;> rfl
  | dotField _ => rfl
  | bin _ a b iha ihb => simp [renameLocalExpr, Expr.dotFields, iha, ihb]
  | letIn x rhs body ihr ihb =>
    simp only [renameLocalExpr]
    split <;> simp [Expr.dotFields, ihr, ihb]
  | ifPos c t e ihc iht ihe => simp [renameLocalExpr, Expr.dotFields, ihc, iht, ihe]

/-- All lexical local names appearing anywhere in `e` (free or bound), excluding `.field`. -/
def Expr.allLocalNames : Expr → List Name
  | .lit _ => []
  | .localVar x => [x]
  | .dotField _ => []
  | .bin _ a b => a.allLocalNames ++ b.allLocalNames
  | .letIn x rhs body => x :: (rhs.allLocalNames ++ body.allLocalNames)
  | .ifPos c t e => c.allLocalNames ++ t.allLocalNames ++ e.allLocalNames

theorem Expr.freeLocals_subset_allLocalNames (e : Expr) :
    ∀ {z : Name}, z ∈ e.freeLocals → z ∈ e.allLocalNames := by
  induction e with
  | lit _ => intro _ h; cases h
  | localVar _ => intro _ h; exact h
  | dotField _ => intro _ h; cases h
  | bin _ a b iha ihb =>
    intro z hz
    simp only [Expr.freeLocals, List.mem_append] at hz
    rcases hz with hza | hzb
    · exact List.mem_append_left _ (iha hza)
    · exact List.mem_append_right _ (ihb hzb)
  | letIn _ r bd ihr ihbd =>
    intro z hz
    simp only [Expr.freeLocals, List.mem_append, List.mem_filter] at hz
    rcases hz with hzr | ⟨hzbd, _⟩
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ihr hzr))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihbd hzbd))
  | ifPos c t e ihc iht ihe =>
    intro z hz
    simp only [Expr.freeLocals, List.mem_append] at hz
    rcases hz with (hzc | hzt) | hze
    · exact List.mem_append_left _ (List.mem_append_left _ (ihc hzc))
    · exact List.mem_append_left _ (List.mem_append_right _ (iht hzt))
    · exact List.mem_append_right _ (ihe hze)

/-- Substitution/renaming lemma for `renameLocalExpr`: when `fresh` does not occur as a
    local name in `e` (it MAY freely collide with `.field` accumulators!), evaluating
    `renameLocalExpr old fresh e` under `st2` agrees with `evalExpr st1 e` whenever `st1`
    and `st2` have the same `acc`, `st2.lex.lookup fresh = st1.lex.lookup old`, and they
    agree on all other local names in `e`. -/
theorem evalExpr_renameLocal (e : Expr) (old fresh : Name) :
    ∀ (st1 st2 : State),
      st1.acc = st2.acc →
      fresh ∉ e.allLocalNames →
      st2.lex.lookup fresh = st1.lex.lookup old →
      (∀ z, z ∈ e.allLocalNames → z ≠ old → st2.lex.lookup z = st1.lex.lookup z) →
      evalExpr st2 (renameLocalExpr old fresh e) = evalExpr st1 e := by
  induction e with
  | lit _ =>
    intro _ _ _ _ _ _; rfl
  | localVar x =>
    intro st1 st2 _ _ hfresh hother
    simp only [renameLocalExpr]
    by_cases hxo : x = old
    · subst hxo; simp [evalExpr, resolve, hfresh]
    · simp only [beq_false_of_ne hxo, evalExpr, resolve]
      exact hother x (by simp [Expr.allLocalNames]) hxo
  | dotField f =>
    intro st1 st2 hacc _ _ _
    simp [renameLocalExpr, evalExpr, resolve, hacc]
  | bin op a b iha ihb =>
    intro st1 st2 hacc hnf hfresh hother
    have hnfA : fresh ∉ a.allLocalNames := fun hm => hnf (List.mem_append_left _ hm)
    have hnfB : fresh ∉ b.allLocalNames := fun hm => hnf (List.mem_append_right _ hm)
    have ha := iha st1 st2 hacc hnfA hfresh (fun z hz => hother z (List.mem_append_left _ hz))
    have hb := ihb st1 st2 hacc hnfB hfresh (fun z hz => hother z (List.mem_append_right _ hz))
    simp only [renameLocalExpr, evalExpr, ha, hb]
  | letIn x rhs body ihr ihb =>
    intro st1 st2 hacc hnf hfresh hother
    have hfx : fresh ≠ x := fun heq => hnf (by simp [Expr.allLocalNames, heq])
    have hnfR : fresh ∉ rhs.allLocalNames :=
      fun hm => hnf (List.mem_cons_of_mem x (List.mem_append_left _ hm))
    have hnfB : fresh ∉ body.allLocalNames :=
      fun hm => hnf (List.mem_cons_of_mem x (List.mem_append_right _ hm))
    have hr := ihr st1 st2 hacc hnfR hfresh
      (fun z hz => hother z (List.mem_cons_of_mem x (List.mem_append_left _ hz)))
    simp only [renameLocalExpr]
    by_cases hxo : x = old
    · subst hxo
      simp only [beq_self_eq_true, ↓reduceIte, evalExpr, hr]
      cases evalExpr st1 rhs with
      | none => rfl
      | some vr =>
        apply evalExpr_lex_coincidence body (st2.pushLocal x vr) (st1.pushLocal x vr) hacc.symm
        intro z hz
        by_cases hzx : z = x
        · subst hzx; simp [State.pushLocal, LexStack.lookup_push_eq]
        · simp only [State.pushLocal, LexStack.lookup_push_ne _ hzx]
          exact hother z (List.mem_cons_of_mem x
            (List.mem_append_right _ (Expr.freeLocals_subset_allLocalNames body hz))) hzx
    · simp only [beq_false_of_ne hxo, Bool.false_eq_true, ↓reduceIte, evalExpr, hr]
      cases evalExpr st1 rhs with
      | none => rfl
      | some vr =>
        apply ihb (st1.pushLocal x vr) (st2.pushLocal x vr) hacc hnfB
        · simp only [State.pushLocal, LexStack.lookup_push_ne _ hfx,
                     LexStack.lookup_push_ne _ (Ne.symm hxo), hfresh]
        · intro z hz hzo
          by_cases hzx : z = x
          · subst hzx; simp [State.pushLocal, LexStack.lookup_push_eq]
          · simp only [State.pushLocal, LexStack.lookup_push_ne _ hzx]
            exact hother z (List.mem_cons_of_mem x (List.mem_append_right _ hz)) hzo
  | ifPos c t e ihc iht ihe =>
    intro st1 st2 hacc hnf hfresh hother
    have hnfC : fresh ∉ c.allLocalNames :=
      fun hm => hnf (List.mem_append_left _ (List.mem_append_left _ hm))
    have hnfT : fresh ∉ t.allLocalNames :=
      fun hm => hnf (List.mem_append_left _ (List.mem_append_right _ hm))
    have hnfE : fresh ∉ e.allLocalNames :=
      fun hm => hnf (List.mem_append_right _ hm)
    have hc := ihc st1 st2 hacc hnfC hfresh
      (fun z hz => hother z (List.mem_append_left _ (List.mem_append_left _ hz)))
    have ht := iht st1 st2 hacc hnfT hfresh
      (fun z hz => hother z (List.mem_append_left _ (List.mem_append_right _ hz)))
    have he := ihe st1 st2 hacc hnfE hfresh
      (fun z hz => hother z (List.mem_append_right _ hz))
    simp only [renameLocalExpr, evalExpr, hc, ht, he]

/-- Alpha-equivalence of `let` binders under `.field` scope partitioning:
    renaming `let old = rhs in body` to `let fresh = rhs in renameLocalExpr old fresh body`
    preserves evaluation whenever `fresh` is not a local name in `body` — EVEN IF `fresh`
    is the exact name of an active `.field` accumulator read inside `body`! -/
theorem evalExpr_alpha_rename_let (st : State) (old fresh : Name) (rhs body : Expr)
    (hfresh : fresh ∉ body.allLocalNames) :
    evalExpr st (.letIn fresh rhs (renameLocalExpr old fresh body)) =
    evalExpr st (.letIn old rhs body) := by
  simp only [evalExpr]
  cases evalExpr st rhs with
  | none => rfl
  | some vr =>
    apply evalExpr_renameLocal body old fresh (st.pushLocal old vr) (st.pushLocal fresh vr)
      rfl hfresh
    · simp [State.pushLocal, LexStack.lookup_push_eq]
    · intro z hz hzo
      have hzf : z ≠ fresh := fun heq => hfresh (heq ▸ hz)
      simp [State.pushLocal, LexStack.lookup_push_ne _ hzf, LexStack.lookup_push_ne _ hzo]

/-! ## Section 7: Static Disambiguator / Elaborator Soundness -/

/-- Surface syntax before static scope disambiguation. -/
inductive SurfaceExpr where
  | lit     (n : Val)
  | bare    (x : Name)
  | dot     (f : Name)
  | bin     (op : BinOp) (lhs rhs : SurfaceExpr)
  | letIn   (x : Name) (rhs body : SurfaceExpr)
  | ifPos   (cond tBranch eBranch : SurfaceExpr)
  deriving DecidableEq, Repr

/-- Static scope elaborator:
    - Bare `x` MUST be declared in `lexLocals` (never falls back to `accFields`),
    - Dotted `.f` MUST be declared in `accFields` (never falls back to `lexLocals`),
    - `letIn x rhs body` adds `x` to `lexLocals` without modifying `accFields`. -/
def elabExpr (accFields lexLocals : List Name) : SurfaceExpr → Option Expr
  | .lit n => some (.lit n)
  | .bare x => if lexLocals.contains x then some (.localVar x) else none
  | .dot f => if accFields.contains f then some (.dotField f) else none
  | .bin op a b =>
      match elabExpr accFields lexLocals a, elabExpr accFields lexLocals b with
      | some ea, some eb => some (.bin op ea eb)
      | _, _ => none
  | .letIn x rhs body =>
      match elabExpr accFields lexLocals rhs, elabExpr accFields (x :: lexLocals) body with
      | some er, some eb => some (.letIn x er eb)
      | _, _ => none
  | .ifPos c t e =>
      match elabExpr accFields lexLocals c,
            elabExpr accFields lexLocals t,
            elabExpr accFields lexLocals e with
      | some ec, some et, some ee => some (.ifPos ec et ee)
      | _, _, _ => none

/-- Semantic well-formedness of a runtime state against declared accumulator and local lists. -/
def StateCovers (accFields lexLocals : List Name) (st : State) : Prop :=
  (∀ f, f ∈ accFields → ∃ v, st.acc f = some v) ∧
  (∀ x, x ∈ lexLocals → ∃ v, st.lex.lookup x = some v)

theorem StateCovers.pushLocal {accFields lexLocals : List Name} {st : State}
    (hcov : StateCovers accFields lexLocals st) (x : Name) (v : Val) :
    StateCovers accFields (x :: lexLocals) (st.pushLocal x v) := by
  refine ⟨hcov.1, ?_⟩
  intro y hy
  simp only [List.mem_cons] at hy
  rcases hy with rfl | hmem
  · exact ⟨v, LexStack.lookup_push_eq st.lex y v⟩
  · by_cases hyx : y = x
    · subst hyx; exact ⟨v, LexStack.lookup_push_eq st.lex y v⟩
    · simp only [State.pushLocal, LexStack.lookup_push_ne _ hyx]
      exact hcov.2 y hmem

/-- Static elaborator soundness (totality): every statically disambiguated surface expression
    evaluates to a concrete value (`some v`) under any covering state, with zero runtime
    resolution failures. -/
theorem elabExpr_sound (se : SurfaceExpr) :
    ∀ (accFields lexLocals : List Name) (e : Expr) (st : State),
      elabExpr accFields lexLocals se = some e →
      StateCovers accFields lexLocals st →
      ∃ v, evalExpr st e = some v := by
  induction se with
  | lit n =>
    intro _ _ e st helab _
    simp only [elabExpr] at helab; cases helab
    exact ⟨n, rfl⟩
  | bare x =>
    intro accFields lexLocals e st helab hcov
    simp only [elabExpr] at helab
    split at helab
    · rename_i hmem
      cases helab
      exact hcov.2 x (List.contains_iff_mem.mp hmem)
    · cases helab
  | dot f =>
    intro accFields lexLocals e st helab hcov
    simp only [elabExpr] at helab
    split at helab
    · rename_i hmem
      cases helab
      exact hcov.1 f (List.contains_iff_mem.mp hmem)
    · cases helab
  | bin op a b iha ihb =>
    intro accFields lexLocals e st helab hcov
    simp only [elabExpr] at helab
    cases ha : elabExpr accFields lexLocals a with
    | none => rw [ha] at helab; cases helab
    | some ea =>
      rw [ha] at helab
      cases hb : elabExpr accFields lexLocals b with
      | none => rw [hb] at helab; cases helab
      | some eb =>
        rw [hb] at helab; cases helab
        obtain ⟨va, hva⟩ := iha accFields lexLocals ea st ha hcov
        obtain ⟨vb, hvb⟩ := ihb accFields lexLocals eb st hb hcov
        exact ⟨evalBinOp op va vb, by simp [evalExpr, hva, hvb]⟩
  | letIn x rhs body ihr ihb =>
    intro accFields lexLocals e st helab hcov
    simp only [elabExpr] at helab
    cases hr : elabExpr accFields lexLocals rhs with
    | none => rw [hr] at helab; cases helab
    | some er =>
      rw [hr] at helab
      cases hb : elabExpr accFields (x :: lexLocals) body with
      | none => rw [hb] at helab; cases helab
      | some eb =>
        rw [hb] at helab; cases helab
        obtain ⟨vr, hvr⟩ := ihr accFields lexLocals er st hr hcov
        obtain ⟨vb, hvb⟩ := ihb accFields (x :: lexLocals) eb (st.pushLocal x vr) hb
          (hcov.pushLocal x vr)
        exact ⟨vb, by simp [evalExpr, hvr, hvb]⟩
  | ifPos c t f ihc iht ihf =>
    intro accFields lexLocals e st helab hcov
    simp only [elabExpr] at helab
    cases hc : elabExpr accFields lexLocals c with
    | none => rw [hc] at helab; cases helab
    | some ec =>
      rw [hc] at helab
      cases ht : elabExpr accFields lexLocals t with
      | none => rw [ht] at helab; cases helab
      | some et =>
        rw [ht] at helab
        cases hf : elabExpr accFields lexLocals f with
        | none => rw [hf] at helab; cases helab
        | some ef =>
          rw [hf] at helab; cases helab
          obtain ⟨vc, hvc⟩ := ihc accFields lexLocals ec st hc hcov
          obtain ⟨vt, hvt⟩ := iht accFields lexLocals et st ht hcov
          obtain ⟨vf, hvf⟩ := ihf accFields lexLocals ef st hf hcov
          by_cases hpos : vc > 0
          · exact ⟨vt, by simp [evalExpr, hvc, hpos, hvt]⟩
          · exact ⟨vf, by simp [evalExpr, hvc, hpos, hvf]⟩

/-- Bare reference to an accumulator field without a shadowing local is statically rejected
    by the elaborator (zero silent fallback). -/
theorem elabExpr_rejects_bare_acc_without_local (accFields lexLocals : List Name) (f : Name)
    (hnotloc : f ∉ lexLocals) :
    elabExpr accFields lexLocals (.bare f) = none := by
  simp [elabExpr, hnotloc]

/-- Dotted reference to a local variable that is not an accumulator field is statically
    rejected by the elaborator. -/
theorem elabExpr_rejects_dot_local_without_acc (accFields lexLocals : List Name) (x : Name)
    (hnotacc : x ∉ accFields) :
    elabExpr accFields lexLocals (.dot x) = none := by
  simp [elabExpr, hnotacc]

/-! ## Section 8: Negative Controls & Concrete Multi-Iteration Loop Witness -/

/-- Negative control 1: in unpartitioned legacy resolution, binding a local with the same
    name `sum` as a loop accumulator silently hijacks reads of `sum`. -/
theorem negative_control_unpartitioned_shadow_capture (k : Name) (vAcc vLoc : Val)
    (hne : vLoc ≠ vAcc) :
    let st0 := State.empty.setAcc k vAcc
    let st1 := st0.pushLocal k vLoc
    resolveUnpartitioned st0 k = some vAcc ∧
    resolveUnpartitioned st1 k = some vLoc ∧
    resolveUnpartitioned st1 k ≠ resolveUnpartitioned st0 k := by
  simp [resolveUnpartitioned, State.empty, State.setAcc, State.pushLocal,
        LexStack.empty, LexStack.lookup, LexStack.lookup_push_eq,
        AccStore.set_eq, hne]

/-- Positive control: under partitioned `.field` syntax, binding a local `sum = 999`
    over accumulator `.sum = 10` preserves `.sum = 10` while local `sum = 999`. -/
theorem positive_control_partitioned_same_name_disambig :
    let sumName : Name := 0
    let st := (State.empty.setAcc sumName 10).pushLocal sumName 999
    evalExpr st (.dotField sumName) = some 10 ∧
    evalExpr st (.localVar sumName) = some 999 ∧
    evalExpr st (.bin .add (.dotField sumName) (.localVar sumName)) = some 1009 := by
  decide

/-- End-to-end concrete witness: a 4-iteration loop with accumulator `.sum` (`Name = 0`),
    an outer local `step` (`Name = 1`) = 10, and an inner lexical block that shadows `sum`
    (`Name = 0`) with `-999` and computes a `let sum = -500 in .sum + step`.
    Proves that after 4 iterations `.sum = 40` with zero corruption from shadowed `sum`. -/
def witnessLoopBody : Stmt :=
  .seq
    (.block (.seq (.letLocal 0 (.lit (-999)))
                  (.setDot 0 (.letIn 0 (.lit (-500))
                                     (.bin .add (.dotField 0) (.localVar 1))))))
    (.letLocal 0 (.lit (-777)))

theorem witness_four_iterations_shadowed_sum_exact :
    let outerLex : LexStack := [(1, 10)]
    let acc0 : AccStore := AccStore.empty.set 0 0
    (match runLoopN 4 outerLex acc0 witnessLoopBody with
     | some accFinal => accFinal 0
     | none => none) = some 40 := by
  decide

/-- Concrete alpha-renaming witness where the fresh local name `0` collides with `.sum` (`0`):
    `let 2 = 7 in .0 + 2` alpha-renames to `let 0 = 7 in .0 + 0` and evaluates identically. -/
theorem witness_alpha_rename_to_acc_name_exact :
    let st := State.empty.setAcc 0 100
    evalExpr st (.letIn 0 (.lit 7) (renameLocalExpr 2 0 (.bin .add (.dotField 0) (.localVar 2)))) =
    evalExpr st (.letIn 2 (.lit 7) (.bin .add (.dotField 0) (.localVar 2))) ∧
    evalExpr st (.letIn 0 (.lit 7) (renameLocalExpr 2 0 (.bin .add (.dotField 0) (.localVar 2)))) =
    some 107 := by
  decide

end ZedVerify.W104DotFieldScopeSound
