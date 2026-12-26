/-
  Zero-Trust Lean 4.36.0 Formal Proof:
  Final `v0.9.1` Explicit `.acc`/`.acc'` Loop Field Syntax & Namespace Partitioning
  Module: verify/lean/zed_v091_dot_field_scope_disambig.lean
  Task:   w96_lean_10_v091_dot_scope

  Proves that partitioning the identifier namespace into lexical local bindings
  (`Ident`) vs. explicit dotted loop fields (`DotField` for `.acc` reads and
  `DotPrime` for `.acc'` writes) eliminates all local-vs-accumulator shadowing
  ambiguity, alpha-capture, and cross-namespace interference across expressions,
  statements, and multi-iteration loops.

  Pure Lean 4 `Init` (zero Mathlib, zero `sorry`, zero `admit`, zero `axiom`,
  zero `native_decide`, zero warnings).
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/zed_v091_dot_field_scope_disambig.lean
-/

namespace ZedVerify.V091DotFieldScopeDisambig

/-! ## Section 1: Partitioned Namespace (`Ident` vs `DotField` vs `DotPrime`) -/

abbrev Name := Nat

inductive NameRef where
  | ident    (x : Name)
  | dotField (f : Name)
  | dotPrime (f : Name)
  deriving DecidableEq, Repr

abbrev Store := Name → Option Int

namespace Store
def empty : Store := fun _ => none
def set (s : Store) (k : Name) (v : Int) : Store := fun x => if x == k then some v else s x
theorem set_eq (s : Store) (k : Name) (v : Int) : (s.set k v) k = some v := by simp [set]
theorem set_ne (s : Store) (k x : Name) (v : Int) (h : x ≠ k) : (s.set k v) x = s x := by
  simp [set, beq_false_of_ne h]
theorem set_overwrite (s : Store) (k : Name) (v1 v2 : Int) : (s.set k v1).set k v2 = s.set k v2 := by
  funext x; by_cases h : x = k
  · subst h; simp [set]
  · simp [set, beq_false_of_ne h]
theorem set_comm (s : Store) {k1 k2 : Name} (h : k1 ≠ k2) (v1 v2 : Int) :
    (s.set k1 v1).set k2 v2 = (s.set k2 v2).set k1 v1 := by
  funext x; by_cases h2 : x = k2
  · subst h2; simp [set, beq_false_of_ne (Ne.symm h)]
  · by_cases h1 : x = k1
    · subst h1; simp [set, beq_false_of_ne h]
    · simp [set, beq_false_of_ne h1, beq_false_of_ne h2]
end Store

structure SplitEnv where
  locals : Store
  fields : Store
  nexts  : Store

namespace SplitEnv
def empty : SplitEnv := ⟨Store.empty, Store.empty, Store.empty⟩
def setLocal (σ : SplitEnv) (x : Name) (v : Int) : SplitEnv := { σ with locals := σ.locals.set x v }
def setField (σ : SplitEnv) (f : Name) (v : Int) : SplitEnv := { σ with fields := σ.fields.set f v }
def setNext  (σ : SplitEnv) (f : Name) (v : Int) : SplitEnv := { σ with nexts  := σ.nexts.set f v }
def commitStep (outerLocals : Store) (σ : SplitEnv) : SplitEnv :=
  { locals := outerLocals
    fields := fun f => match σ.nexts f with | some v => some v | none => σ.fields f
    nexts  := Store.empty }
end SplitEnv

/-- `v0.9.1` partitioned resolution: zero fallback across namespaces. -/
def resolveV091 (σ : SplitEnv) : NameRef → Option Int
  | .ident x    => σ.locals x
  | .dotField f => σ.fields f
  | .dotPrime f => σ.nexts f

/-- Legacy unpartitioned resolution: bare `x` searches `locals` then `fields`. -/
def resolveLegacy (σ : SplitEnv) (x : Name) : Option Int :=
  match σ.locals x with | some v => some v | none => σ.fields x

/-! ## Section 2: Disjointness & Single-Step Non-Interference -/

theorem namespace_partition_disjoint (x f : Name) :
    NameRef.ident x ≠ NameRef.dotField f ∧
    NameRef.ident x ≠ NameRef.dotPrime f ∧
    NameRef.dotField x ≠ NameRef.dotPrime f := by
  refine ⟨?_, ?_, ?_⟩ <;> (intro h; cases h)

theorem local_bind_preserves_dotField_resolution (σ : SplitEnv) (x f : Name) (v : Int) :
    resolveV091 (σ.setLocal x v) (.dotField f) = resolveV091 σ (.dotField f) ∧
    resolveV091 (σ.setLocal x v) (.dotPrime f) = resolveV091 σ (.dotPrime f) :=
  ⟨rfl, rfl⟩

theorem dotPrime_write_preserves_local_and_read_resolution (σ : SplitEnv) (f x : Name) (v : Int) :
    resolveV091 (σ.setNext f v) (.ident x) = resolveV091 σ (.ident x) ∧
    resolveV091 (σ.setNext f v) (.dotField x) = resolveV091 σ (.dotField x) :=
  ⟨rfl, rfl⟩

theorem simultaneous_same_name_unambiguous (σ : SplitEnv) (k : Name) (vLoc vAcc : Int) :
    let σ' := (σ.setLocal k vLoc).setField k vAcc
    resolveV091 σ' (.ident k) = some vLoc ∧ resolveV091 σ' (.dotField k) = some vAcc :=
  ⟨Store.set_eq σ.locals k vLoc, Store.set_eq σ.fields k vAcc⟩

/-! ## Section 3: Partitioned AST, Big-Step Semantics & Static Checks -/

inductive BinOp where | add | sub deriving DecidableEq, Repr
def evalBinOp : BinOp → Int → Int → Int | .add, a, b => a + b | .sub, a, b => a - b

inductive Expr where
  | lit (n : Int) | localVar (x : Name) | dotRead (f : Name)
  | bin (op : BinOp) (a b : Expr) | letIn (x : Name) (rhs body : Expr)
  | ifPos (cond tBranch eBranch : Expr)
  deriving DecidableEq, Repr

inductive Stmt where
  | noop | bindLocal (x : Name) (rhs : Expr) | writeDotPrime (f : Name) (rhs : Expr)
  | seq (s1 s2 : Stmt) | ifStmt (cond : Expr) (tBranch eBranch : Stmt)
  deriving DecidableEq, Repr

def evalExpr (σ : SplitEnv) : Expr → Option Int
  | .lit n => some n
  | .localVar x => resolveV091 σ (.ident x)
  | .dotRead f => resolveV091 σ (.dotField f)
  | .bin op a b => match evalExpr σ a, evalExpr σ b with | some va, some vb => some (evalBinOp op va vb) | _, _ => none
  | .letIn x rhs body => match evalExpr σ rhs with | some v => evalExpr (σ.setLocal x v) body | none => none
  | .ifPos c t e => match evalExpr σ c with | some cv => if cv > 0 then evalExpr σ t else evalExpr σ e | none => none

def evalStmt (σ : SplitEnv) : Stmt → Option SplitEnv
  | .noop => some σ
  | .bindLocal x rhs => match evalExpr σ rhs with | some v => some (σ.setLocal x v) | none => none
  | .writeDotPrime f rhs => match evalExpr σ rhs with | some v => some (σ.setNext f v) | none => none
  | .seq s1 s2 => match evalStmt σ s1 with | some σ1 => evalStmt σ1 s2 | none => none
  | .ifStmt c t e => match evalExpr σ c with | some cv => if cv > 0 then evalStmt σ t else evalStmt σ e | none => none

def runLoop (outerLocals : Store) (body : Stmt) : Nat → SplitEnv → Option SplitEnv
  | 0, σ => some σ
  | n + 1, σ => match evalStmt σ body with
      | some σ1 => runLoop outerLocals body n (SplitEnv.commitStep outerLocals σ1) | none => none

def hasFreeLocal (x : Name) : Expr → Bool
  | .lit _ | .dotRead _ => false
  | .localVar y => y == x
  | .bin _ a b => hasFreeLocal x a || hasFreeLocal x b
  | .letIn y rhs body => hasFreeLocal x rhs || (if y == x then false else hasFreeLocal x body)
  | .ifPos c t e => hasFreeLocal x c || hasFreeLocal x t || hasFreeLocal x e

def usesDotField (f : Name) : Expr → Bool
  | .lit _ | .localVar _ => false
  | .dotRead g => g == f
  | .bin _ a b => usesDotField f a || usesDotField f b
  | .letIn _ rhs body => usesDotField f rhs || usesDotField f body
  | .ifPos c t e => usesDotField f c || usesDotField f t || usesDotField f e

def bindsLocal (x : Name) : Stmt → Bool
  | .noop | .writeDotPrime _ _ => false
  | .bindLocal y _ => y == x
  | .seq s1 s2 | .ifStmt _ s1 s2 => bindsLocal x s1 || bindsLocal x s2

def mustBindLocal (x : Name) : Stmt → Bool
  | .noop | .writeDotPrime _ _ => false
  | .bindLocal y _ => y == x
  | .seq s1 s2 => mustBindLocal x s1 || mustBindLocal x s2
  | .ifStmt _ t e => mustBindLocal x t && mustBindLocal x e

def writesDotPrime (f : Name) : Stmt → Bool
  | .noop | .bindLocal _ _ => false
  | .writeDotPrime g _ => g == f
  | .seq s1 s2 | .ifStmt _ s1 s2 => writesDotPrime f s1 || writesDotPrime f s2

def stmtReadsLocal (x : Name) : Stmt → Bool
  | .noop => false
  | .bindLocal _ rhs | .writeDotPrime _ rhs => hasFreeLocal x rhs
  | .seq s1 s2 => stmtReadsLocal x s1 || (if mustBindLocal x s1 then false else stmtReadsLocal x s2)
  | .ifStmt c t e => hasFreeLocal x c || stmtReadsLocal x t || stmtReadsLocal x e

def renameLocal (x y : Name) : Expr → Expr
  | .lit n => .lit n
  | .localVar z => if z == x then .localVar y else .localVar z
  | .dotRead f => .dotRead f
  | .bin op a b => .bin op (renameLocal x y a) (renameLocal x y b)
  | .letIn z rhs body => .letIn z (renameLocal x y rhs) (if z == x then body else renameLocal x y body)
  | .ifPos c t e => .ifPos (renameLocal x y c) (renameLocal x y t) (renameLocal x y e)

def mentionsLocal (y : Name) : Expr → Bool
  | .lit _ | .dotRead _ => false
  | .localVar z => z == y
  | .bin _ a b => mentionsLocal y a || mentionsLocal y b
  | .letIn z rhs body => (z == y) || mentionsLocal y rhs || mentionsLocal y body
  | .ifPos c t e => mentionsLocal y c || mentionsLocal y t || mentionsLocal y e

theorem hasFreeLocal_of_mentionsLocal_false (y : Name) :
    ∀ e, mentionsLocal y e = false → hasFreeLocal y e = false
  | .lit _, _ | .dotRead _, _ => rfl
  | .localVar _, h => h
  | .bin _ a b, h => by simp [mentionsLocal] at h; simp [hasFreeLocal, hasFreeLocal_of_mentionsLocal_false y a h.1, hasFreeLocal_of_mentionsLocal_false y b h.2]
  | .letIn _ r b, h => by simp [mentionsLocal] at h; simp [hasFreeLocal, hasFreeLocal_of_mentionsLocal_false y r h.1.2, hasFreeLocal_of_mentionsLocal_false y b h.2]
  | .ifPos c t e, h => by simp [mentionsLocal] at h; simp [hasFreeLocal, hasFreeLocal_of_mentionsLocal_false y c h.1.1, hasFreeLocal_of_mentionsLocal_false y t h.1.2, hasFreeLocal_of_mentionsLocal_false y e h.2]

/-! ## Section 4: Master Congruence, Non-Interference & Loop Shadow Immunity -/

/-- Master expression congruence: `evalExpr` depends ONLY on free `Ident`s in
    `locals` and referenced `DotField`s in `fields` (never on `nexts`, never on
    unreferenced locals even when same-named as a `.dotRead`, and vice versa). -/
theorem evalExpr_congr (e : Expr) :
    ∀ (a b : SplitEnv),
      (∀ x, hasFreeLocal x e = true → a.locals x = b.locals x) →
      (∀ f, usesDotField f e = true → a.fields f = b.fields f) →
      evalExpr a e = evalExpr b e := by
  induction e with
  | lit _ => intros; rfl
  | localVar z => intro a b hl _; exact hl z (by simp [hasFreeLocal])
  | dotRead g => intro a b _ hf; exact hf g (by simp [usesDotField])
  | bin op p q ihp ihq =>
      intro a b hl hf
      have hp := ihp a b (fun x hx => hl x (by simp [hasFreeLocal, hx])) (fun f h => hf f (by simp [usesDotField, h]))
      have hq := ihq a b (fun x hx => hl x (by simp [hasFreeLocal, hx])) (fun f h => hf f (by simp [usesDotField, h]))
      simp [evalExpr, hp, hq]
  | letIn z rhs body ihr ihb =>
      intro a b hl hf
      have hr := ihr a b (fun x hx => hl x (by simp [hasFreeLocal, hx])) (fun f h => hf f (by simp [usesDotField, h]))
      simp only [evalExpr, hr]; cases evalExpr b rhs with
      | none => rfl
      | some rv =>
          refine ihb (a.setLocal z rv) (b.setLocal z rv) (fun x hx => ?_) (fun f h => hf f (by simp [usesDotField, h]))
          by_cases hxz : x = z
          · subst hxz; simp [SplitEnv.setLocal, Store.set_eq]
          · simp [SplitEnv.setLocal, Store.set_ne _ _ _ _ hxz]; exact hl x (by simp [hasFreeLocal, beq_false_of_ne (Ne.symm hxz), hx])
  | ifPos c t el ihc iht ihe =>
      intro a b hl hf
      have hc := ihc a b (fun x hx => hl x (by simp [hasFreeLocal, hx])) (fun f h => hf f (by simp [usesDotField, h]))
      simp only [evalExpr, hc]; cases evalExpr b c with
      | none => rfl
      | some cv =>
          by_cases hpos : cv > 0
          · simp only [hpos, ↓reduceIte]; exact iht a b (fun x hx => hl x (by simp [hasFreeLocal, hx])) (fun f h => hf f (by simp [usesDotField, h]))
          · simp only [hpos, ↓reduceIte]; exact ihe a b (fun x hx => hl x (by simp [hasFreeLocal, hx])) (fun f h => hf f (by simp [usesDotField, h]))

theorem evalExpr_local_shadow_irrelevant (e : Expr) (σ : SplitEnv) (x : Name) (v : Int) (hfree : hasFreeLocal x e = false) :
    evalExpr (σ.setLocal x v) e = evalExpr σ e :=
  evalExpr_congr e (σ.setLocal x v) σ
    (fun k hk => Store.set_ne σ.locals x k v (by intro he; subst he; rw [hfree] at hk; cases hk)) (fun _ _ => rfl)

theorem evalExpr_dotField_irrelevant (e : Expr) (σ : SplitEnv) (f : Name) (v : Int) (huse : usesDotField f e = false) :
    evalExpr (σ.setField f v) e = evalExpr σ e :=
  evalExpr_congr e (σ.setField f v) σ
    (fun _ _ => rfl) (fun g hg => Store.set_ne σ.fields f g v (by intro he; subst he; rw [huse] at hg; cases hg))

theorem evalStmt_noninterference (s : Stmt) :
    ∀ {σ σ' : SplitEnv}, evalStmt σ s = some σ' →
      σ'.fields = σ.fields ∧
      (∀ x, bindsLocal x s = false → σ'.locals x = σ.locals x) ∧
      (∀ f, writesDotPrime f s = false → σ'.nexts f = σ.nexts f) := by
  induction s with
  | noop => intro σ σ' h; simp [evalStmt] at h; subst h; exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | bindLocal y rhs =>
      intro σ σ' h; simp only [evalStmt] at h; cases hev : evalExpr σ rhs with
      | none => simp [hev] at h
      | some v => simp [hev] at h; subst h; exact ⟨rfl, fun x hnb => Store.set_ne σ.locals y x v (by intro he; subst he; simp [bindsLocal] at hnb), fun _ _ => rfl⟩
  | writeDotPrime g rhs =>
      intro σ σ' h; simp only [evalStmt] at h; cases hev : evalExpr σ rhs with
      | none => simp [hev] at h
      | some v => simp [hev] at h; subst h; exact ⟨rfl, fun _ _ => rfl, fun f hnw => Store.set_ne σ.nexts g f v (by intro he; subst he; simp [writesDotPrime] at hnw)⟩
  | seq s1 s2 ih1 ih2 =>
      intro σ σ' h; simp only [evalStmt] at h; cases hs1 : evalStmt σ s1 with
      | none => simp [hs1] at h
      | some σ1 =>
          simp [hs1] at h; obtain ⟨hf1, hl1, hn1⟩ := ih1 hs1; obtain ⟨hf2, hl2, hn2⟩ := ih2 h
          exact ⟨by rw [hf2, hf1], fun x hnb => by simp [bindsLocal] at hnb; rw [hl2 x hnb.2, hl1 x hnb.1],
                 fun f hnw => by simp [writesDotPrime] at hnw; rw [hn2 f hnw.2, hn1 f hnw.1]⟩
  | ifStmt c t e iht ihe =>
      intro σ σ' h; simp only [evalStmt] at h; cases hc : evalExpr σ c with
      | none => simp [hc] at h
      | some cv =>
          simp [hc] at h; by_cases hpos : cv > 0
          · simp [hpos] at h; obtain ⟨hf, hl, hn⟩ := iht h
            exact ⟨hf, fun x hnb => by simp [bindsLocal] at hnb; exact hl x hnb.1, fun f hnw => by simp [writesDotPrime] at hnw; exact hn f hnw.1⟩
          · simp [hpos] at h; obtain ⟨hf, hl, hn⟩ := ihe h
            exact ⟨hf, fun x hnb => by simp [bindsLocal] at hnb; exact hl x hnb.2, fun f hnw => by simp [writesDotPrime] at hnw; exact hn f hnw.2⟩

theorem evalExpr_renameLocal_no_dot_capture (e : Expr) :
    ∀ (σ : SplitEnv) (x y : Name) (v : Int), mentionsLocal y e = false →
      evalExpr (σ.setLocal y v) (renameLocal x y e) = evalExpr (σ.setLocal x v) e := by
  induction e with
  | lit _ | dotRead _ => intros; rfl
  | localVar z =>
      intro σ x y v hmy; have hzy : z ≠ y := by intro he; subst he; simp [mentionsLocal] at hmy
      by_cases hzx : z = x
      · subst hzx; simp [renameLocal, evalExpr, resolveV091, SplitEnv.setLocal, Store.set_eq]
      · simp [renameLocal, beq_false_of_ne hzx, evalExpr, resolveV091, SplitEnv.setLocal, Store.set_ne _ _ _ _ hzy, Store.set_ne _ _ _ _ hzx]
  | bin op a b iha ihb => intro σ x y v hmy; simp [mentionsLocal] at hmy; simp [renameLocal, evalExpr, iha σ x y v hmy.1, ihb σ x y v hmy.2]
  | letIn z rhs body ihr ihb =>
      intro σ x y v hmy; simp only [mentionsLocal, Bool.or_eq_false_iff] at hmy
      have hzy : z ≠ y := by intro he; subst he; simp at hmy
      simp only [renameLocal, evalExpr, ihr σ x y v hmy.1.2]; cases evalExpr (σ.setLocal x v) rhs with
      | none => rfl
      | some rv =>
          dsimp only; have hcommY : (σ.setLocal y v).setLocal z rv = (σ.setLocal z rv).setLocal y v := by cases σ; simp [SplitEnv.setLocal, Store.set_comm _ (Ne.symm hzy)]
          by_cases hzx : z = x
          · subst hzx; have hstore : (σ.setLocal z v).setLocal z rv = σ.setLocal z rv := by cases σ; simp [SplitEnv.setLocal, Store.set_overwrite]
            simp only [beq_self_eq_true, ↓reduceIte]; rw [hcommY, hstore]
            exact evalExpr_local_shadow_irrelevant body (σ.setLocal z rv) y v (hasFreeLocal_of_mentionsLocal_false y body hmy.2)
          · have hcommX : (σ.setLocal x v).setLocal z rv = (σ.setLocal z rv).setLocal x v := by cases σ; simp [SplitEnv.setLocal, Store.set_comm _ (Ne.symm hzx)]
            simp only [beq_false_of_ne hzx, Bool.false_eq_true, ↓reduceIte]; rw [hcommY, hcommX]; exact ihb (σ.setLocal z rv) x y v hmy.2
  | ifPos c t el ihc iht ihe =>
      intro σ x y v hmy; simp [mentionsLocal] at hmy; simp only [renameLocal, evalExpr, ihc σ x y v hmy.1.1]
      cases evalExpr (σ.setLocal x v) c with
      | none => rfl | some cv => by_cases hc : cv > 0 <;> simp [hc, iht σ x y v hmy.1.2, ihe σ x y v hmy.2]

theorem letIn_alpha_equiv_dot_immune (σ : SplitEnv) (x y : Name) (rhs body : Expr) (hmy : mentionsLocal y body = false) :
    evalExpr σ (.letIn y rhs (renameLocal x y body)) = evalExpr σ (.letIn x rhs body) := by
  simp only [evalExpr]; cases evalExpr σ rhs with | none => rfl | some v => exact evalExpr_renameLocal_no_dot_capture body σ x y v hmy

theorem evalStmt_agree_except (st : Stmt) (x : Name) :
    ∀ (e1 e2 : SplitEnv), e1.fields = e2.fields → e1.nexts = e2.nexts →
      (∀ k, k ≠ x → e1.locals k = e2.locals k) → stmtReadsLocal x st = false →
      match evalStmt e1 st, evalStmt e2 st with
      | none, none => True
      | some r1, some r2 => r1.fields = r2.fields ∧ r1.nexts = r2.nexts ∧ (∀ k, (mustBindLocal x st = true ∨ k ≠ x) → r1.locals k = r2.locals k)
      | _, _ => False := by
  induction st with
  | noop => intro e1 e2 hf hn hl _; exact ⟨hf, hn, fun k hk => by cases hk with | inl h => cases h | inr hne => exact hl k hne⟩
  | bindLocal y rhs =>
      intro e1 e2 hf hn hl hnr; simp only [stmtReadsLocal] at hnr
      have hex := evalExpr_congr rhs e1 e2 (fun k hk => hl k (by intro he; subst he; rw [hnr] at hk; cases hk)) (fun f _ => congrFun hf f)
      simp only [evalStmt, hex]; cases evalExpr e2 rhs with
      | none => trivial
      | some rv =>
          refine ⟨hf, hn, fun k hk => ?_⟩; by_cases hky : k = y
          · subst hky; simp [SplitEnv.setLocal, Store.set_eq]
          · simp only [SplitEnv.setLocal, Store.set_ne _ _ _ _ hky]
            cases hk with | inl hb => have hyx : y = x := by simp [mustBindLocal] at hb; exact hb
                                      subst hyx; exact hl k hky | inr hne => exact hl k hne
  | writeDotPrime g rhs =>
      intro e1 e2 hf hn hl hnr; simp only [stmtReadsLocal] at hnr
      have hex := evalExpr_congr rhs e1 e2 (fun k hk => hl k (by intro he; subst he; rw [hnr] at hk; cases hk)) (fun f _ => congrFun hf f)
      simp only [evalStmt, hex]; cases evalExpr e2 rhs with
      | none => trivial
      | some rv => exact ⟨hf, by simp [SplitEnv.setNext, hn], fun k hk => by cases hk with | inl hb => simp [mustBindLocal] at hb | inr hne => exact hl k hne⟩
  | seq s1 s2 ih1 ih2 =>
      intro e1 e2 hf hn hl hnr; simp only [stmtReadsLocal, Bool.or_eq_false_iff] at hnr
      have h1 := ih1 e1 e2 hf hn hl hnr.1; simp only [evalStmt]
      cases hs1a : evalStmt e1 s1 with
      | none => cases hs1b : evalStmt e2 s1 with | none => trivial | some _ => simp [hs1a, hs1b] at h1
      | some r1 => cases hs1b : evalStmt e2 s1 with | none => simp [hs1a, hs1b] at h1 | some r2 =>
          dsimp only; simp [hs1a, hs1b] at h1; obtain ⟨hf1, hn1, hl1⟩ := h1
          by_cases hb1 : mustBindLocal x s1 = true
          · have heq : r1 = r2 := by cases r1; cases r2; simp at hf1 hn1; subst hf1; subst hn1; simp only [SplitEnv.mk.injEq, and_true]; funext k; exact hl1 k (Or.inl hb1)
            subst heq; cases evalStmt r1 s2 with | none => trivial | some _ => exact ⟨rfl, rfl, fun _ _ => rfl⟩
          · have hbf : mustBindLocal x s1 = false := by cases h : mustBindLocal x s1 <;> simp_all
            have h2 := ih2 r1 r2 hf1 hn1 (fun k hne => hl1 k (Or.inr hne)) (by simpa [hbf] using hnr.2)
            cases hs2a : evalStmt r1 s2 with
            | none => cases hs2b : evalStmt r2 s2 with | none => trivial | some _ => simp [hs2a, hs2b] at h2
            | some u1 => cases hs2b : evalStmt r2 s2 with | none => simp [hs2a, hs2b] at h2 | some u2 =>
                dsimp only; simp [hs2a, hs2b] at h2; obtain ⟨hf2, hn2, hl2⟩ := h2
                exact ⟨hf2, hn2, fun k hk => hl2 k (by cases hk with | inl hb => simp [mustBindLocal, hbf] at hb; exact Or.inl hb | inr hne => exact Or.inr hne)⟩
  | ifStmt c t e iht ihe =>
      intro e1 e2 hf hn hl hnr; simp only [stmtReadsLocal, Bool.or_eq_false_iff] at hnr
      have hc := evalExpr_congr c e1 e2 (fun k hk => hl k (by intro he; subst he; rw [hnr.1.1] at hk; cases hk)) (fun f _ => congrFun hf f)
      simp only [evalStmt, hc]; cases evalExpr e2 c with
      | none => trivial
      | some cv =>
          by_cases hpos : cv > 0
          · simp only [hpos, ↓reduceIte]; have ht := iht e1 e2 hf hn hl hnr.1.2
            cases hta : evalStmt e1 t with
            | none => cases htb : evalStmt e2 t with | none => trivial | some _ => simp [hta, htb] at ht
            | some u1 => cases htb : evalStmt e2 t with | none => simp [hta, htb] at ht | some u2 =>
                dsimp only; simp [hta, htb] at ht; obtain ⟨hf2, hn2, hl2⟩ := ht
                exact ⟨hf2, hn2, fun k hk => hl2 k (by cases hk with | inl hb => simp [mustBindLocal] at hb; exact Or.inl hb.1 | inr hne => exact Or.inr hne)⟩
          · simp only [hpos, ↓reduceIte]; have he := ihe e1 e2 hf hn hl hnr.2
            cases hea : evalStmt e1 e with
            | none => cases heb : evalStmt e2 e with | none => trivial | some _ => simp [hea, heb] at he
            | some u1 => cases heb : evalStmt e2 e with | none => simp [hea, heb] at he | some u2 =>
                dsimp only; simp [hea, heb] at he; obtain ⟨hf2, hn2, hl2⟩ := he
                exact ⟨hf2, hn2, fun k hk => hl2 k (by cases hk with | inl hb => simp [mustBindLocal] at hb; exact Or.inl hb.2 | inr hne => exact Or.inr hne)⟩

theorem runLoop_local_shadow_immune (outerLocals : Store) (f : Name) (localVal : Int) (body : Stmt)
    (hnr : stmtReadsLocal f body = false) :
    ∀ (n : Nat) (σ : SplitEnv),
      runLoop outerLocals (.seq (.bindLocal f (.lit localVal)) body) n σ = runLoop outerLocals body n σ := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ k ih =>
      intro σ; simp only [runLoop, evalStmt, evalExpr]
      have hrel := evalStmt_agree_except body f (σ.setLocal f localVal) σ rfl rfl (fun j hne => Store.set_ne σ.locals f j localVal hne) hnr
      cases h1 : evalStmt (σ.setLocal f localVal) body with
      | none => cases h2 : evalStmt σ body with | none => rfl | some _ => simp [h1, h2] at hrel
      | some σ1 => cases h2 : evalStmt σ body with | none => simp [h1, h2] at hrel | some σ2 =>
          dsimp only; simp [h1, h2] at hrel
          have hstep : SplitEnv.commitStep outerLocals σ1 = SplitEnv.commitStep outerLocals σ2 := by simp [SplitEnv.commitStep, hrel.1, hrel.2.1]
          rw [hstep]; exact ih (SplitEnv.commitStep outerLocals σ2)

/-! ## Section 5: Negative Controls & Positive Witnesses -/

def ACC : Name := 0

theorem neg_ctrl_legacy_local_shadows_accumulator :
    let σ := (SplitEnv.empty.setField ACC 10).setLocal ACC 99
    resolveLegacy σ ACC = some 99 ∧ resolveLegacy σ ACC ≠ σ.fields ACC := by
  refine ⟨rfl, ?_⟩; intro h; cases h

theorem pos_ctrl_v091_disambiguates_same_state :
    let σ := (SplitEnv.empty.setField ACC 10).setLocal ACC 99
    resolveV091 σ (.ident ACC) = some 99 ∧ resolveV091 σ (.dotField ACC) = some 10 :=
  ⟨rfl, rfl⟩

theorem pos_ctrl_loop_3_iters_with_same_name_local :
    let body := Stmt.seq (.bindLocal ACC (.lit 999)) (.writeDotPrime ACC (.bin .add (.dotRead ACC) (.lit 1)))
    (runLoop Store.empty body 3 (SplitEnv.empty.setField ACC 0)).bind (fun σ => resolveV091 σ (.dotField ACC)) = some 3 :=
  rfl

/-! ## Section 6: Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.V091DotFieldScopeDisambig.namespace_partition_disjoint' does not depend on any axioms -/
#guard_msgs in #print axioms namespace_partition_disjoint
/-- info: 'ZedVerify.V091DotFieldScopeDisambig.evalExpr_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evalExpr_congr
/-- info: 'ZedVerify.V091DotFieldScopeDisambig.evalExpr_local_shadow_irrelevant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms evalExpr_local_shadow_irrelevant
/-- info: 'ZedVerify.V091DotFieldScopeDisambig.evalExpr_dotField_irrelevant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms evalExpr_dotField_irrelevant
/-- info: 'ZedVerify.V091DotFieldScopeDisambig.evalStmt_noninterference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms evalStmt_noninterference
/-- info: 'ZedVerify.V091DotFieldScopeDisambig.letIn_alpha_equiv_dot_immune' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms letIn_alpha_equiv_dot_immune
/-- info: 'ZedVerify.V091DotFieldScopeDisambig.runLoop_local_shadow_immune' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms runLoop_local_shadow_immune
/-- info: 'ZedVerify.V091DotFieldScopeDisambig.neg_ctrl_legacy_local_shadows_accumulator' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_ctrl_legacy_local_shadows_accumulator

end ZedVerify.V091DotFieldScopeDisambig
