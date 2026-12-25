/-
  Wave 57 — Stage 1 Unignorable Failure-Atom Propagation & Handler Discharge Soundness
  (`verify/lean/Stage1FailureAtomPropagationSound.lean`).

  Models:
  1. Failure atoms (`#outOfBounds`, `#divByZero`, `#notFound`, `#err`), finite failure sets
     `FailSet`, base scalar types `BaseTy` (`Int`, `Bool`), and union expression types
     `ExprTy = Base | FailSet` with covariant failure-set subtyping.
  2. Fault-instrumented big-step (`eval`) and fuel-bounded (`evalFuel`) semantics
     distinguishing clean values (`Val.ok` / `Val.fail`) from explicit `SafetyFault`s
     (`failInPureUnaryOp`, `failInPureBinOp`, `failInPureCond`, `failInNonFailReturn`,
     `typeMismatch`, `unboundVar`).
  3. Stage 1 typing judgment `HasType` and computable type checker `inferTy` covering:
     - Pure scalar operators (`pureUn`, `pureBin`, `ifPure`) requiring `FailSet.empty`.
     - Failure-propagating operators (`propUn`, `propBin`) that bubble failure atoms safely.
     - Fallible primitives (`div` → `#divByZero`, `index` → `#outOfBounds`,
       `lookup` → `#notFound`, `raise` → arbitrary atom including `#err`).
     - Explicit discharge handlers: catch-all `else` (`handleElse`) and atom-specific
       `match` (`handleMatch`), plus function return boundary checking (`checkReturn`).
  4. Substantive proofs covering FailSet algebra, type-checker soundness, type preservation,
     progress/fault-freedom, pure-scalar and non-failure return safety, handler discharge,
     fuel-bounded termination, non-interference, semantic equivalences, and negative controls.

  Standalone zero-trust Lean 4.36 proof (zero external imports, standard core axioms only).
-/

namespace ZedVerify.Stage1FailureAtomPropagationSound

/-! === PART 1: FAILURE ATOMS, FAILURE SETS (`FailSet`), AND `Base | FailSet` TYPES === -/
/-- Unignorable Stage 1 runtime failure atoms. -/
inductive FailAtom where
  | outOfBounds | divByZero | notFound | err
  deriving DecidableEq, Repr

/-- Exact finite subset of `{#outOfBounds, #divByZero, #notFound, #err}`. -/
structure FailSet where
  hasOob      : Bool := false
  hasDivZero  : Bool := false
  hasNotFound : Bool := false
  hasErr      : Bool := false
  deriving DecidableEq, Repr

namespace FailSet

def empty : FailSet := {}
def all : FailSet := { hasOob := true, hasDivZero := true, hasNotFound := true, hasErr := true }
def singleton : FailAtom → FailSet
  | .outOfBounds => { hasOob := true }
  | .divByZero   => { hasDivZero := true }
  | .notFound    => { hasNotFound := true }
  | .err         => { hasErr := true }

def mem (a : FailAtom) (s : FailSet) : Bool :=
  match a with
  | .outOfBounds => s.hasOob | .divByZero => s.hasDivZero
  | .notFound => s.hasNotFound | .err => s.hasErr

def union (s1 s2 : FailSet) : FailSet :=
  { hasOob := s1.hasOob || s2.hasOob, hasDivZero := s1.hasDivZero || s2.hasDivZero
    hasNotFound := s1.hasNotFound || s2.hasNotFound, hasErr := s1.hasErr || s2.hasErr }

def remove (s : FailSet) (a : FailAtom) : FailSet :=
  match a with
  | .outOfBounds => { s with hasOob := false } | .divByZero => { s with hasDivZero := false }
  | .notFound => { s with hasNotFound := false } | .err => { s with hasErr := false }

def diff (s1 s2 : FailSet) : FailSet :=
  { hasOob := s1.hasOob && !s2.hasOob, hasDivZero := s1.hasDivZero && !s2.hasDivZero
    hasNotFound := s1.hasNotFound && !s2.hasNotFound, hasErr := s1.hasErr && !s2.hasErr }

def subset (s1 s2 : FailSet) : Prop := ∀ a : FailAtom, s1.mem a = true → s2.mem a = true
def isEmpty (s : FailSet) : Bool := !s.hasOob && !s.hasDivZero && !s.hasNotFound && !s.hasErr
def card (s : FailSet) : Nat :=
  (if s.hasOob then 1 else 0) + (if s.hasDivZero then 1 else 0) +
  (if s.hasNotFound then 1 else 0) + (if s.hasErr then 1 else 0)

theorem ext {s1 s2 : FailSet} (h : ∀ a, s1.mem a = s2.mem a) : s1 = s2 := by
  cases s1; cases s2
  have h1 := h .outOfBounds; have h2 := h .divByZero
  have h3 := h .notFound; have h4 := h .err
  simp only [mem] at h1 h2 h3 h4; subst h1; subst h2; subst h3; subst h4; rfl

theorem mem_empty (a : FailAtom) : empty.mem a = false := by cases a <;> rfl
theorem mem_singleton (a b : FailAtom) : (singleton a).mem b = decide (a = b) := by
  cases a <;> cases b <;> rfl
theorem mem_union (a : FailAtom) (s1 s2 : FailSet) :
    (union s1 s2).mem a = (s1.mem a || s2.mem a) := by cases a <;> rfl
theorem mem_remove (s : FailSet) (a b : FailAtom) :
    (s.remove a).mem b = (s.mem b && decide (a ≠ b)) := by cases a <;> cases b <;> simp [remove, mem]
theorem mem_diff (a : FailAtom) (s1 s2 : FailSet) :
    (diff s1 s2).mem a = (s1.mem a && !s2.mem a) := by cases a <;> rfl

theorem subset_trans {s1 s2 s3 : FailSet} (h12 : subset s1 s2) (h23 : subset s2 s3) :
    subset s1 s3 := fun a ha => h23 a (h12 a ha)

theorem union_subset_iff (s1 s2 s3 : FailSet) :
    subset (union s1 s2) s3 ↔ subset s1 s3 ∧ subset s2 s3 := by
  constructor
  · intro h; refine ⟨fun a ha => h a ?_, fun a ha => h a ?_⟩
    · rw [mem_union, ha]; rfl
    · rw [mem_union, ha, Bool.or_true]
  · rintro ⟨h1, h2⟩ a ha; rw [mem_union, Bool.or_eq_true] at ha; exact ha.elim (h1 a) (h2 a)

theorem remove_subset (s : FailSet) (a : FailAtom) : subset (s.remove a) s := by
  intro b hb; rw [mem_remove, Bool.and_eq_true] at hb; exact hb.1

theorem subset_empty_iff (s : FailSet) : subset s empty ↔ s = empty := by
  constructor
  · intro h; apply ext; intro a; rw [mem_empty]
    cases hma : s.mem a
    · rfl
    · have := h a hma; rw [mem_empty] at this; exact absurd this (by decide)
  · intro h; subst h; exact fun _ ha => ha

theorem isEmpty_iff_eq_empty (s : FailSet) : s.isEmpty = true ↔ s = empty := by
  cases s with | mk o d n e => cases o <;> cases d <;> cases n <;> cases e <;> simp [isEmpty, empty]

theorem union_comm (s1 s2 : FailSet) : union s1 s2 = union s2 s1 := by
  apply ext; intro a; rw [mem_union, mem_union, Bool.or_comm]

theorem union_assoc (s1 s2 s3 : FailSet) : union (union s1 s2) s3 = union s1 (union s2 s3) := by
  apply ext; intro a; simp only [mem_union, Bool.or_assoc]

theorem remove_comm (s : FailSet) (a b : FailAtom) :
    (s.remove a).remove b = (s.remove b).remove a := by
  apply ext; intro c; simp only [mem_remove, Bool.and_assoc]; rw [Bool.and_comm (decide (a ≠ c))]

theorem remove_all_four (s : FailSet) :
    ((((s.remove .outOfBounds).remove .divByZero).remove .notFound).remove .err) = empty := by
  cases s; rfl

theorem card_remove_lt (s : FailSet) (a : FailAtom) (h : s.mem a = true) :
    (s.remove a).card < s.card := by
  cases s with
  | mk o d n e => cases o <;> cases d <;> cases n <;> cases e <;> cases a <;> simp [mem, remove, card] at h ⊢
end FailSet

inductive BaseTy where | int | bool deriving DecidableEq, Repr
structure ExprTy where
  base : BaseTy
  fails : FailSet
  deriving DecidableEq, Repr

def ExprTy.pure (b : BaseTy) : ExprTy := { base := b, fails := FailSet.empty }
def ExprTy.sub (t1 t2 : ExprTy) : Prop := t1.base = t2.base ∧ FailSet.subset t1.fails t2.fails

theorem ExprTy.sub_trans {t1 t2 t3 : ExprTy} (h12 : t1.sub t2) (h23 : t2.sub t3) :
    t1.sub t3 := ⟨h12.1.trans h23.1, FailSet.subset_trans h12.2 h23.2⟩

theorem ExprTy.sub_pure_iff (t : ExprTy) (b : BaseTy) :
    t.sub (ExprTy.pure b) ↔ t = ExprTy.pure b := by
  constructor
  · rintro ⟨hb, hf⟩
    have he := (FailSet.subset_empty_iff t.fails).mp hf
    cases t; simp only [ExprTy.pure] at hb he ⊢; subst hb; subst he; rfl
  · intro h; subst h; exact ⟨rfl, fun _ ha => ha⟩

/-! === PART 2: RUNTIME VALUES, SAFETY FAULTS, AND VALUE TYPING === -/
inductive BaseVal where | int (n : Int) | bool (b : Bool) deriving DecidableEq, Repr
inductive Val where | ok (v : BaseVal) | fail (a : FailAtom) deriving DecidableEq, Repr
inductive SafetyFault where
  | failInPureUnaryOp (a : FailAtom) | failInPureBinOp (a : FailAtom)
  | failInPureCond (a : FailAtom)    | failInNonFailReturn (a : FailAtom)
  | typeMismatch                     | unboundVar
  deriving DecidableEq, Repr
inductive EvalResult where | val (v : Val) | fault (f : SafetyFault) deriving DecidableEq, Repr
def BaseValHasTy : BaseVal → BaseTy → Prop
  | .int _, .int => True | .bool _, .bool => True | _, _ => False
def ValHasTy : Val → ExprTy → Prop
  | .ok bv, t => BaseValHasTy bv t.base | .fail a, t => t.fails.mem a = true

theorem ValHasTy.weaken {v : Val} {t1 t2 : ExprTy}
    (hv : ValHasTy v t1) (hsub : t1.sub t2) : ValHasTy v t2 := by
  cases v with | ok _ => rw [ValHasTy, ← hsub.1]; exact hv | fail a => exact hsub.2 a hv

/-- No failure atom can inhabit a pure (non-failure) type `ExprTy.pure b`. -/
theorem ValHasTy.pure_no_fail {v : Val} {b : BaseTy}
    (hv : ValHasTy v (ExprTy.pure b)) : ∃ bv, v = Val.ok bv ∧ BaseValHasTy bv b := by
  cases v with
  | ok bv  => exact ⟨bv, rfl, hv⟩
  | fail a => simp only [ValHasTy, ExprTy.pure, FailSet.mem_empty] at hv; exact absurd hv (by decide)

/-! === PART 3: STAGE 1 SYNTAX, OPERATORS, HANDLERS, AND SEMANTICS === -/
inductive UnOp where | neg | not deriving DecidableEq, Repr
inductive BinOp where | add | sub | mul | eq | lt deriving DecidableEq, Repr
inductive FallibleOp where | div | index | lookup deriving DecidableEq, Repr
def UnOp.argTy : UnOp → BaseTy | .neg => .int | .not => .bool
def UnOp.retTy : UnOp → BaseTy | .neg => .int | .not => .bool
def BinOp.retTy : BinOp → BaseTy | .add | .sub | .mul => .int | .eq | .lt => .bool
def FallibleOp.lhsTy : FallibleOp → BaseTy | .div | .index => .int | .lookup => .bool
def FallibleOp.failAtom : FallibleOp → FailAtom
  | .div => .divByZero | .index => .outOfBounds | .lookup => .notFound

def applyUnOp (op : UnOp) (bv : BaseVal) : EvalResult :=
  match op, bv with
  | .neg, .int n => .val (.ok (.int (-n))) | .not, .bool b => .val (.ok (.bool (!b)))
  | _, _ => .fault .typeMismatch

def applyBinOp (op : BinOp) (bv1 bv2 : BaseVal) : EvalResult :=
  match op, bv1, bv2 with
  | .add, .int x, .int y => .val (.ok (.int (x + y)))
  | .sub, .int x, .int y => .val (.ok (.int (x - y)))
  | .mul, .int x, .int y => .val (.ok (.int (x * y)))
  | .eq,  .int x, .int y => .val (.ok (.bool (decide (x = y))))
  | .lt,  .int x, .int y => .val (.ok (.bool (decide (x < y))))
  | _, _, _ => .fault .typeMismatch

def applyFallibleOp (op : FallibleOp) (bv1 bv2 : BaseVal) : EvalResult :=
  match op, bv1, bv2 with
  | .div, .int x, .int y => if y = 0 then .val (.fail .divByZero) else .val (.ok (.int (x / y)))
  | .index, .int len, .int idx =>
    if idx < 0 || idx ≥ len then .val (.fail .outOfBounds) else .val (.ok (.int idx))
  | .lookup, .bool hit, .int v => if hit then .val (.ok (.int v)) else .val (.fail .notFound)
  | _, _, _ => .fault .typeMismatch

inductive Expr where
  | intLit (n : Int) | boolLit (b : Bool) | var (idx : Nat) | raise (a : FailAtom) (b : BaseTy)
  | pureUn (op : UnOp) (e : Expr) | pureBin (op : BinOp) (e1 e2 : Expr)
  | propUn (op : UnOp) (e : Expr) | propBin (op : BinOp) (e1 e2 : Expr)
  | fallible (op : FallibleOp) (e1 e2 : Expr)
  | ifPure (c t f : Expr) | letBind (e1 e2 : Expr)
  | handleElse (e fallback : Expr) | handleMatch (e : Expr) (a : FailAtom) (handler : Expr)
  deriving DecidableEq, Repr

def exprSize : Expr → Nat
  | .intLit _ | .boolLit _ | .var _ | .raise _ _ => 1
  | .pureUn _ e | .propUn _ e                    => 1 + exprSize e
  | .pureBin _ e1 e2 | .propBin _ e1 e2 | .fallible _ e1 e2
  | .letBind e1 e2 | .handleElse e1 e2 | .handleMatch e1 _ e2 => 1 + exprSize e1 + exprSize e2
  | .ifPure c t f => 1 + exprSize c + exprSize t + exprSize f

abbrev Env := List Val
abbrev TyEnv := List ExprTy
def bindPureUn (r : EvalResult) (op : UnOp) : EvalResult :=
  match r with
  | .fault f => .fault f | .val (.fail a) => .fault (.failInPureUnaryOp a) | .val (.ok bv) => applyUnOp op bv

def bindPropUn (r : EvalResult) (op : UnOp) : EvalResult :=
  match r with
  | .fault f => .fault f | .val (.fail a) => .val (.fail a) | .val (.ok bv) => applyUnOp op bv

def bindPureBin (r1 r2 : EvalResult) (op : BinOp) : EvalResult :=
  match r1 with
  | .fault f => .fault f | .val (.fail a) => .fault (.failInPureBinOp a)
  | .val (.ok bv1) =>
    match r2 with
    | .fault f => .fault f | .val (.fail a) => .fault (.failInPureBinOp a)
    | .val (.ok bv2) => applyBinOp op bv1 bv2

def bindPropBin (r1 r2 : EvalResult) (k : BaseVal → BaseVal → EvalResult) : EvalResult :=
  match r1 with
  | .fault f => .fault f | .val (.fail a) => .val (.fail a)
  | .val (.ok bv1) =>
    match r2 with
    | .fault f => .fault f | .val (.fail a) => .val (.fail a) | .val (.ok bv2) => k bv1 bv2

def eval (env : Env) : Expr → EvalResult
  | .intLit n          => .val (.ok (.int n))
  | .boolLit b         => .val (.ok (.bool b))
  | .var idx           => match env[idx]? with | some v => .val v | none => .fault .unboundVar
  | .raise a _         => .val (.fail a)
  | .pureUn op e       => bindPureUn (eval env e) op
  | .pureBin op e1 e2  => bindPureBin (eval env e1) (eval env e2) op
  | .propUn op e       => bindPropUn (eval env e) op
  | .propBin op e1 e2  => bindPropBin (eval env e1) (eval env e2) (applyBinOp op)
  | .fallible op e1 e2 => bindPropBin (eval env e1) (eval env e2) (applyFallibleOp op)
  | .ifPure c t f =>
    match eval env c with
    | .fault flt => .fault flt | .val (.fail a) => .fault (.failInPureCond a)
    | .val (.ok (.bool b)) => if b then eval env t else eval env f
    | .val (.ok (.int _)) => .fault .typeMismatch
  | .letBind e1 e2 =>
    match eval env e1 with | .fault f => .fault f | .val v1 => eval (v1 :: env) e2
  | .handleElse e fb =>
    match eval env e with | .fault f => .fault f | .val (.ok bv) => .val (.ok bv) | .val (.fail _) => eval env fb
  | .handleMatch e a h =>
    match eval env e with
    | .fault f => .fault f | .val (.ok bv) => .val (.ok bv)
    | .val (.fail a') => if a' = a then eval env h else .val (.fail a')

def checkReturn (retTy : ExprTy) (res : EvalResult) : EvalResult :=
  match res with
  | .fault f => .fault f | .val (.ok bv) => .val (.ok bv)
  | .val (.fail a) => if retTy.fails.mem a then .val (.fail a) else .fault (.failInNonFailReturn a)

/-! === PART 4: STAGE 1 STATIC TYPING & COMPUTABLE TYPE INFERENCE === -/
inductive EnvHasTy : Env → TyEnv → Prop where
  | nil  : EnvHasTy [] []
  | cons : ∀ {v t env ctx}, ValHasTy v t → EnvHasTy env ctx → EnvHasTy (v :: env) (t :: ctx)

theorem EnvHasTy.lookup {env : Env} {ctx : TyEnv} {idx : Nat} {t : ExprTy}
    (henv : EnvHasTy env ctx) (hget : ctx[idx]? = some t) :
    ∃ v, env[idx]? = some v ∧ ValHasTy v t := by
  induction henv generalizing idx with
  | nil => simp at hget
  | cons hv _ ih =>
    cases idx with
    | zero => simp only [List.getElem?_cons_zero] at hget ⊢; injection hget with ht; subst ht; exact ⟨_, rfl, hv⟩
    | succ _ => simp only [List.getElem?_cons_succ] at hget ⊢; exact ih hget

inductive HasType : TyEnv → Expr → ExprTy → Prop where
  | intLit      : ∀ ctx n, HasType ctx (.intLit n) (ExprTy.pure .int)
  | boolLit     : ∀ ctx b, HasType ctx (.boolLit b) (ExprTy.pure .bool)
  | var         : ∀ {ctx idx t}, ctx[idx]? = some t → HasType ctx (.var idx) t
  | raise       : ∀ ctx a b, HasType ctx (.raise a b) { base := b, fails := FailSet.singleton a }
  | pureUn      : ∀ {ctx op e}, HasType ctx e (ExprTy.pure op.argTy) → HasType ctx (.pureUn op e) (ExprTy.pure op.retTy)
  | pureBin     : ∀ {ctx op e1 e2}, HasType ctx e1 (ExprTy.pure .int) → HasType ctx e2 (ExprTy.pure .int) →
      HasType ctx (.pureBin op e1 e2) (ExprTy.pure op.retTy)
  | propUn      : ∀ {ctx op e f}, HasType ctx e { base := op.argTy, fails := f } →
      HasType ctx (.propUn op e) { base := op.retTy, fails := f }
  | propBin     : ∀ {ctx op e1 e2 f1 f2}, HasType ctx e1 { base := .int, fails := f1 } →
      HasType ctx e2 { base := .int, fails := f2 } →
      HasType ctx (.propBin op e1 e2) { base := op.retTy, fails := FailSet.union f1 f2 }
  | fallible    : ∀ {ctx op e1 e2 f1 f2}, HasType ctx e1 { base := op.lhsTy, fails := f1 } →
      HasType ctx e2 { base := .int, fails := f2 } →
      HasType ctx (.fallible op e1 e2)
        { base := .int, fails := FailSet.union (FailSet.union f1 f2) (FailSet.singleton op.failAtom) }
  | ifPure      : ∀ {ctx c t f b ft ff}, HasType ctx c (ExprTy.pure .bool) →
      HasType ctx t { base := b, fails := ft } → HasType ctx f { base := b, fails := ff } →
      HasType ctx (.ifPure c t f) { base := b, fails := FailSet.union ft ff }
  | letBind     : ∀ {ctx e1 e2 t1 t2}, HasType ctx e1 t1 → HasType (t1 :: ctx) e2 t2 → HasType ctx (.letBind e1 e2) t2
  | handleElse  : ∀ {ctx e fb b fe ffb}, HasType ctx e { base := b, fails := fe } →
      HasType ctx fb { base := b, fails := ffb } → HasType ctx (.handleElse e fb) { base := b, fails := ffb }
  | handleMatch : ∀ {ctx e a h b fe fh}, HasType ctx e { base := b, fails := fe } →
      HasType ctx h { base := b, fails := fh } →
      HasType ctx (.handleMatch e a h) { base := b, fails := FailSet.union (fe.remove a) fh }
  | sub         : ∀ {ctx e t1 t2}, HasType ctx e t1 → t1.sub t2 → HasType ctx e t2

def guardOpt (b : Bool) (x : ExprTy) : Option ExprTy := if b then some x else none
def bindOpt1 (o : Option ExprTy) (k : ExprTy → Option ExprTy) : Option ExprTy :=
  match o with | some t => k t | none => none
def bindOpt2 (o1 o2 : Option ExprTy) (k : ExprTy → ExprTy → Option ExprTy) : Option ExprTy :=
  match o1, o2 with | some t1, some t2 => k t1 t2 | _, _ => none

private theorem guardOpt_eq_some {b : Bool} {x t : ExprTy} (h : guardOpt b x = some t) : b = true ∧ x = t := by
  unfold guardOpt at h; cases b with | false => cases h | true => injection h with hx; exact ⟨rfl, hx⟩

private theorem bindOpt1_eq_some {o : Option ExprTy} {k : ExprTy → Option ExprTy} {t : ExprTy}
    (h : bindOpt1 o k = some t) : ∃ t1, o = some t1 ∧ k t1 = some t := by
  cases o with | none => cases h | some t1 => exact ⟨t1, rfl, h⟩

private theorem bindOpt2_eq_some {o1 o2 : Option ExprTy} {k : ExprTy → ExprTy → Option ExprTy} {t : ExprTy}
    (h : bindOpt2 o1 o2 k = some t) : ∃ t1 t2, o1 = some t1 ∧ o2 = some t2 ∧ k t1 t2 = some t := by
  cases o1 with | none => cases h | some t1 => cases o2 with | none => cases h | some t2 => exact ⟨t1, t2, rfl, rfl, h⟩

private theorem exprTy_eq_pure {t : ExprTy} {b : BaseTy} (hb : t.base = b) (he : t.fails.isEmpty = true) :
    t = ExprTy.pure b := by
  have hf := (FailSet.isEmpty_iff_eq_empty t.fails).mp he
  cases t; simp only [ExprTy.pure] at hb hf ⊢; subst hb; subst hf; rfl

private theorem exprTy_eq_base {t : ExprTy} {b : BaseTy} (hb : t.base = b) :
    t = { base := b, fails := t.fails } := by cases t; simp only at hb ⊢; subst hb; rfl

/-- Computable Stage 1 type inference algorithm. -/
def inferTy (ctx : TyEnv) : Expr → Option ExprTy
  | .intLit _  => some (ExprTy.pure .int)
  | .boolLit _ => some (ExprTy.pure .bool)
  | .var idx   => ctx[idx]?
  | .raise a b => some { base := b, fails := FailSet.singleton a }
  | .pureUn op e =>
    bindOpt1 (inferTy ctx e) fun t => guardOpt (decide (t.base = op.argTy) && t.fails.isEmpty) (ExprTy.pure op.retTy)
  | .pureBin op e1 e2 =>
    bindOpt2 (inferTy ctx e1) (inferTy ctx e2) fun t1 t2 =>
      guardOpt (decide (t1.base = .int) && t1.fails.isEmpty && decide (t2.base = .int) && t2.fails.isEmpty)
        (ExprTy.pure op.retTy)
  | .propUn op e =>
    bindOpt1 (inferTy ctx e) fun t => guardOpt (decide (t.base = op.argTy)) { base := op.retTy, fails := t.fails }
  | .propBin op e1 e2 =>
    bindOpt2 (inferTy ctx e1) (inferTy ctx e2) fun t1 t2 =>
      guardOpt (decide (t1.base = .int) && decide (t2.base = .int))
        { base := op.retTy, fails := FailSet.union t1.fails t2.fails }
  | .fallible op e1 e2 =>
    bindOpt2 (inferTy ctx e1) (inferTy ctx e2) fun t1 t2 =>
      guardOpt (decide (t1.base = op.lhsTy) && decide (t2.base = .int))
        { base := .int, fails := FailSet.union (FailSet.union t1.fails t2.fails) (FailSet.singleton op.failAtom) }
  | .ifPure c t f =>
    bindOpt1 (inferTy ctx c) fun tc =>
      bindOpt2 (inferTy ctx t) (inferTy ctx f) fun tt tf =>
        guardOpt (decide (tc.base = .bool) && tc.fails.isEmpty && decide (tt.base = tf.base))
          { base := tt.base, fails := FailSet.union tt.fails tf.fails }
  | .letBind e1 e2 => bindOpt1 (inferTy ctx e1) fun t1 => inferTy (t1 :: ctx) e2
  | .handleElse e fb =>
    bindOpt2 (inferTy ctx e) (inferTy ctx fb) fun te tfb => guardOpt (decide (te.base = tfb.base)) tfb
  | .handleMatch e a h =>
    bindOpt2 (inferTy ctx e) (inferTy ctx h) fun te th =>
      guardOpt (decide (te.base = th.base)) { base := te.base, fails := FailSet.union (te.fails.remove a) th.fails }

/-- Soundness of the computable Stage 1 type checker `inferTy` w.r.t. `HasType`. -/
theorem inferTy_sound {ctx : TyEnv} {e : Expr} {t : ExprTy}
    (h : inferTy ctx e = some t) : HasType ctx e t := by
  induction e generalizing ctx t with
  | intLit n  => simp only [inferTy, Option.some.injEq] at h; subst h; exact .intLit ctx n
  | boolLit b => simp only [inferTy, Option.some.injEq] at h; subst h; exact .boolLit ctx b
  | var _     => exact .var h
  | raise a b => simp only [inferTy, Option.some.injEq] at h; subst h; exact .raise ctx a b
  | pureUn _ _ ih =>
    rcases bindOpt1_eq_some h with ⟨te, h1, hg⟩; rcases guardOpt_eq_some hg with ⟨hc, rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact .pureUn (exprTy_eq_pure hc.1 hc.2 ▸ ih h1)
  | pureBin _ _ _ ih1 ih2 =>
    rcases bindOpt2_eq_some h with ⟨t1, t2, h1, h2, hg⟩; rcases guardOpt_eq_some hg with ⟨hc, rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact .pureBin (exprTy_eq_pure hc.1.1.1 hc.1.1.2 ▸ ih1 h1) (exprTy_eq_pure hc.1.2 hc.2 ▸ ih2 h2)
  | propUn _ _ ih =>
    rcases bindOpt1_eq_some h with ⟨te, h1, hg⟩; rcases guardOpt_eq_some hg with ⟨hc, rfl⟩
    simp only [decide_eq_true_eq] at hc; exact .propUn (exprTy_eq_base hc ▸ ih h1)
  | propBin _ _ _ ih1 ih2 =>
    rcases bindOpt2_eq_some h with ⟨t1, t2, h1, h2, hg⟩; rcases guardOpt_eq_some hg with ⟨hc, rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact .propBin (exprTy_eq_base hc.1 ▸ ih1 h1) (exprTy_eq_base hc.2 ▸ ih2 h2)
  | fallible _ _ _ ih1 ih2 =>
    rcases bindOpt2_eq_some h with ⟨t1, t2, h1, h2, hg⟩; rcases guardOpt_eq_some hg with ⟨hc, rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact .fallible (exprTy_eq_base hc.1 ▸ ih1 h1) (exprTy_eq_base hc.2 ▸ ih2 h2)
  | ifPure _ _ _ ihc iht ihf =>
    rcases bindOpt1_eq_some h with ⟨tc, hc1, hrest⟩
    rcases bindOpt2_eq_some hrest with ⟨tt, tf, ht1, hf1, hg⟩; rcases guardOpt_eq_some hg with ⟨hc, rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact .ifPure (exprTy_eq_pure hc.1.1 hc.1.2 ▸ ihc hc1) (iht ht1) (exprTy_eq_base hc.2.symm ▸ ihf hf1)
  | letBind _ _ ih1 ih2 =>
    rcases bindOpt1_eq_some h with ⟨t1, h1, h2⟩; exact .letBind (ih1 h1) (ih2 h2)
  | handleElse _ _ ihe ihfb =>
    rcases bindOpt2_eq_some h with ⟨te, tfb, h1, h2, hg⟩; rcases guardOpt_eq_some hg with ⟨hc, rfl⟩
    simp only [decide_eq_true_eq] at hc; exact .handleElse (exprTy_eq_base hc ▸ ihe h1) (ihfb h2)
  | handleMatch _ _ _ ihe ihm =>
    rcases bindOpt2_eq_some h with ⟨te, th, h1, h2, hg⟩; rcases guardOpt_eq_some hg with ⟨hc, rfl⟩
    simp only [decide_eq_true_eq] at hc; exact .handleMatch (ihe h1) (exprTy_eq_base hc.symm ▸ ihm h2)

/-! === PART 5: TYPE PRESERVATION, PROGRESS, AND PURE-SCALAR / RETURN SAFETY === -/
theorem applyUnOp_sound {op : UnOp} {bv : BaseVal} (hbv : BaseValHasTy bv op.argTy) :
    ∃ rv, applyUnOp op bv = .val (.ok rv) ∧ BaseValHasTy rv op.retTy := by
  cases op <;> cases bv <;> simp [UnOp.argTy, UnOp.retTy, BaseValHasTy, applyUnOp] at hbv ⊢

theorem applyBinOp_sound {op : BinOp} {bv1 bv2 : BaseVal}
    (h1 : BaseValHasTy bv1 .int) (h2 : BaseValHasTy bv2 .int) :
    ∃ rv, applyBinOp op bv1 bv2 = .val (.ok rv) ∧ BaseValHasTy rv op.retTy := by
  cases op <;> cases bv1 <;> cases bv2 <;> simp [BinOp.retTy, BaseValHasTy, applyBinOp] at h1 h2 ⊢

theorem applyFallibleOp_sound {op : FallibleOp} {bv1 bv2 : BaseVal}
    (h1 : BaseValHasTy bv1 op.lhsTy) (h2 : BaseValHasTy bv2 .int) :
    ∃ v, applyFallibleOp op bv1 bv2 = .val v ∧
         ValHasTy v { base := .int, fails := FailSet.singleton op.failAtom } := by
  cases op with
  | div =>
    cases bv1 with
    | bool _ => cases h1
    | int x =>
      cases bv2 with
      | bool _ => cases h2
      | int y =>
        by_cases hy : y = 0
        · exact ⟨.fail .divByZero, by simp [applyFallibleOp, hy],
                 by simp [ValHasTy, FailSet.mem_singleton, FallibleOp.failAtom]⟩
        · exact ⟨.ok (.int (x / y)), by simp [applyFallibleOp, hy], trivial⟩
  | index =>
    cases bv1 with
    | bool _ => cases h1
    | int len =>
      cases bv2 with
      | bool _ => cases h2
      | int idx =>
        by_cases hc : (decide (idx < 0) || decide (idx ≥ len)) = true
        · exact ⟨.fail .outOfBounds, by simp [applyFallibleOp, hc],
                 by simp [ValHasTy, FailSet.mem_singleton, FallibleOp.failAtom]⟩
        · have hcf : (decide (idx < 0) || decide (idx ≥ len)) = false := Bool.eq_false_iff.mpr hc
          exact ⟨.ok (.int idx), by simp [applyFallibleOp, hcf], trivial⟩
  | lookup =>
    cases bv1 with
    | int _ => cases h1
    | bool hit =>
      cases bv2 with
      | bool _ => cases h2
      | int v =>
        cases hit
        · exact ⟨.fail .notFound, rfl, by simp [ValHasTy, FailSet.mem_singleton, FallibleOp.failAtom]⟩
        · exact ⟨.ok (.int v), rfl, trivial⟩

theorem bindPropBin_sound {r1 r2 : EvalResult} {b1 b2 br : BaseTy} {f1 f2 fr : FailSet}
    {k : BaseVal → BaseVal → EvalResult}
    (hr1 : ∃ v1, r1 = .val v1 ∧ ValHasTy v1 { base := b1, fails := f1 })
    (hr2 : ∃ v2, r2 = .val v2 ∧ ValHasTy v2 { base := b2, fails := f2 })
    (hk : ∀ bv1 bv2, BaseValHasTy bv1 b1 → BaseValHasTy bv2 b2 →
          ∃ vr, k bv1 bv2 = .val vr ∧ ValHasTy vr { base := br, fails := fr }) :
    ∃ v, bindPropBin r1 r2 k = .val v ∧
         ValHasTy v { base := br, fails := FailSet.union (FailSet.union f1 f2) fr } := by
  rcases hr1 with ⟨v1, rfl, hv1⟩
  cases v1 with
  | fail a => simp only [ValHasTy] at hv1; exact ⟨.fail a, rfl, by simp [ValHasTy, FailSet.mem_union, hv1]⟩
  | ok bv1 =>
    rcases hr2 with ⟨v2, rfl, hv2⟩
    cases v2 with
    | fail a => simp only [ValHasTy] at hv2; exact ⟨.fail a, rfl, by simp [ValHasTy, FailSet.mem_union, hv2]⟩
    | ok bv2 =>
      rcases hk bv1 bv2 hv1 hv2 with ⟨vr, hkeq, hvr⟩
      refine ⟨vr, by simp [bindPropBin, hkeq], ?_⟩
      cases vr with
      | ok _   => exact hvr
      | fail a => simp only [ValHasTy] at hvr; simp [ValHasTy, FailSet.mem_union, hvr]

/-- Master Preservation & Progress Theorem: every well-typed Stage 1 expression evaluates
    without any `SafetyFault` to a value inhabiting its `Base | FailSet` type. -/
theorem eval_preservation_and_progress {ctx : TyEnv} {env : Env} {e : Expr} {t : ExprTy}
    (ht : HasType ctx e t) (henv : EnvHasTy env ctx) :
    ∃ v, eval env e = .val v ∧ ValHasTy v t := by
  induction ht generalizing env with
  | intLit _ n  => exact ⟨.ok (.int n), rfl, trivial⟩
  | boolLit _ b => exact ⟨.ok (.bool b), rfl, trivial⟩
  | var hget    => rcases henv.lookup hget with ⟨v, hl, hv⟩; exact ⟨v, by simp [eval, hl], hv⟩
  | raise _ a _ => exact ⟨.fail a, rfl, by simp [ValHasTy, FailSet.mem_singleton]⟩
  | pureUn _ ih =>
    rcases ih henv with ⟨v, hev, hv⟩; rcases ValHasTy.pure_no_fail hv with ⟨bv, rfl, hbv⟩
    rcases applyUnOp_sound hbv with ⟨rv, hop, hrv⟩
    exact ⟨.ok rv, by simp [eval, bindPureUn, hev, hop], hrv⟩
  | pureBin _ _ ih1 ih2 =>
    rcases ih1 henv with ⟨v1, hev1, hv1⟩; rcases ValHasTy.pure_no_fail hv1 with ⟨bv1, rfl, hbv1⟩
    rcases ih2 henv with ⟨v2, hev2, hv2⟩; rcases ValHasTy.pure_no_fail hv2 with ⟨bv2, rfl, hbv2⟩
    rcases applyBinOp_sound hbv1 hbv2 with ⟨rv, hop, hrv⟩
    exact ⟨.ok rv, by simp [eval, bindPureBin, hev1, hev2, hop], hrv⟩
  | propUn _ ih =>
    rcases ih henv with ⟨v, hev, hv⟩
    cases v with
    | fail a => exact ⟨.fail a, by simp [eval, bindPropUn, hev], hv⟩
    | ok bv  => rcases applyUnOp_sound hv with ⟨rv, hop, hrv⟩; exact ⟨.ok rv, by simp [eval, bindPropUn, hev, hop], hrv⟩
  | propBin _ _ ih1 ih2 =>
    rename_i op _ _ _ _ _ _
    have hstep : ∀ bv1 bv2, BaseValHasTy bv1 .int → BaseValHasTy bv2 .int →
        ∃ vr, applyBinOp op bv1 bv2 = .val vr ∧ ValHasTy vr (ExprTy.pure op.retTy) := by
      intro bv1 bv2 h1 h2; rcases applyBinOp_sound (op := op) h1 h2 with ⟨rv, hop, hrv⟩; exact ⟨.ok rv, hop, hrv⟩
    rcases bindPropBin_sound (ih1 henv) (ih2 henv) hstep with ⟨v, hev, hv⟩
    refine ⟨v, hev, hv.weaken ⟨rfl, fun a ha => ?_⟩⟩
    rw [FailSet.mem_union, FailSet.mem_empty, Bool.or_false] at ha; exact ha
  | fallible _ _ ih1 ih2 =>
    exact bindPropBin_sound (ih1 henv) (ih2 henv) (fun _ _ h1 h2 => applyFallibleOp_sound h1 h2)
  | ifPure _ _ _ ihc iht ihf =>
    rcases ihc henv with ⟨vc, hevc, hvc⟩; rcases ValHasTy.pure_no_fail hvc with ⟨bvc, rfl, hbvc⟩
    cases bvc with
    | int _ => cases hbvc
    | bool b =>
      cases b
      · rcases ihf henv with ⟨vf, hevf, hvf⟩
        refine ⟨vf, by simp [eval, hevc, hevf], ?_⟩
        cases vf with | ok _ => exact hvf | fail _ => simp only [ValHasTy] at hvf; simp [ValHasTy, FailSet.mem_union, hvf]
      · rcases iht henv with ⟨vt, hevt, hvt⟩
        refine ⟨vt, by simp [eval, hevc, hevt], ?_⟩
        cases vt with | ok _ => exact hvt | fail _ => simp only [ValHasTy] at hvt; simp [ValHasTy, FailSet.mem_union, hvt]
  | letBind _ _ ih1 ih2 =>
    rcases ih1 henv with ⟨v1, hev1, hv1⟩; rcases ih2 (.cons hv1 henv) with ⟨v2, hev2, hv2⟩
    exact ⟨v2, by simp [eval, hev1, hev2], hv2⟩
  | handleElse _ _ ihe ihfb =>
    rcases ihe henv with ⟨ve, heve, hve⟩
    cases ve with
    | ok bv  => exact ⟨.ok bv, by simp [eval, heve], hve⟩
    | fail _ => rcases ihfb henv with ⟨vfb, hevfb, hvfb⟩; exact ⟨vfb, by simp [eval, heve, hevfb], hvfb⟩
  | handleMatch _ _ ihe ihh =>
    rename_i a _ _ _ _ _ _
    rcases ihe henv with ⟨ve, heve, hve⟩
    cases ve with
    | ok bv => exact ⟨.ok bv, by simp [eval, heve], hve⟩
    | fail a' =>
      by_cases heq : a' = a
      · subst heq; rcases ihh henv with ⟨vh, hevh, hvh⟩
        refine ⟨vh, by simp [eval, heve, hevh], ?_⟩
        cases vh with | ok _ => exact hvh | fail _ => simp only [ValHasTy] at hvh; simp [ValHasTy, FailSet.mem_union, hvh]
      · refine ⟨.fail a', by simp [eval, heve, heq], ?_⟩
        have hne : decide (a ≠ a') = true := by simp only [decide_eq_true_eq]; exact fun h => heq h.symm
        simp only [ValHasTy] at hve; simp [ValHasTy, FailSet.mem_union, FailSet.mem_remove, hve, hne]
  | sub _ hsub ih => rcases ih henv with ⟨v, hev, hv⟩; exact ⟨v, hev, hv.weaken hsub⟩

theorem eval_never_faults {ctx : TyEnv} {env : Env} {e : Expr} {t : ExprTy}
    (ht : HasType ctx e t) (henv : EnvHasTy env ctx) (f : SafetyFault) :
    eval env e ≠ .fault f := by
  rcases eval_preservation_and_progress ht henv with ⟨_, hev, _⟩; rw [hev]; intro h; cases h

theorem inferTy_pure_scalar_safety {ctx : TyEnv} {env : Env} {e : Expr} {t : ExprTy}
    (hinf : inferTy ctx e = some t) (henv : EnvHasTy env ctx) (a : FailAtom) :
    eval env e ≠ .fault (.failInPureUnaryOp a) ∧
    eval env e ≠ .fault (.failInPureBinOp a) ∧
    eval env e ≠ .fault (.failInPureCond a) := by
  have ht := inferTy_sound hinf
  exact ⟨eval_never_faults ht henv _, eval_never_faults ht henv _, eval_never_faults ht henv _⟩

theorem return_preservation_safety {ctx : TyEnv} {env : Env} {e : Expr} {t retTy : ExprTy}
    (ht : HasType ctx e t) (hsub : t.sub retTy) (henv : EnvHasTy env ctx) :
    ∃ v, checkReturn retTy (eval env e) = .val v ∧ ValHasTy v retTy := by
  rcases eval_preservation_and_progress (HasType.sub ht hsub) henv with ⟨v, hev, hv⟩
  cases v with
  | ok bv  => exact ⟨.ok bv, by simp [checkReturn, hev], hv⟩
  | fail a => have hmem : retTy.fails.mem a = true := hv; exact ⟨.fail a, by simp [checkReturn, hev, hmem], hv⟩

theorem pure_return_never_leaks_fail {ctx : TyEnv} {env : Env} {e : Expr} {b : BaseTy}
    (ht : HasType ctx e (ExprTy.pure b)) (henv : EnvHasTy env ctx) :
    ∃ bv, checkReturn (ExprTy.pure b) (eval env e) = .val (.ok bv) ∧ BaseValHasTy bv b := by
  rcases return_preservation_safety ht ⟨rfl, fun _ ha => ha⟩ henv with ⟨v, hret, hv⟩
  rcases ValHasTy.pure_no_fail hv with ⟨bv, rfl, hbv⟩; exact ⟨bv, hret, hbv⟩

/-! === PART 6: HANDLER DISCHARGE SOUNDNESS (`else` & `match`) === -/
theorem handleElse_full_discharge {ctx : TyEnv} {env : Env} {e fb : Expr} {b : BaseTy} {fe : FailSet}
    (he : HasType ctx e { base := b, fails := fe }) (hfb : HasType ctx fb (ExprTy.pure b))
    (henv : EnvHasTy env ctx) :
    ∃ bv, eval env (.handleElse e fb) = .val (.ok bv) ∧ BaseValHasTy bv b := by
  rcases eval_preservation_and_progress (.handleElse he hfb) henv with ⟨v, hev, hv⟩
  rcases ValHasTy.pure_no_fail hv with ⟨bv, rfl, hbv⟩; exact ⟨bv, hev, hbv⟩

theorem handleMatch_discharges_atom {ctx : TyEnv} {env : Env} {e h : Expr}
    {b : BaseTy} {fe : FailSet} {a : FailAtom}
    (he : HasType ctx e { base := b, fails := fe }) (hh : HasType ctx h (ExprTy.pure b))
    (henv : EnvHasTy env ctx) :
    eval env (.handleMatch e a h) ≠ .val (.fail a) := by
  rcases eval_preservation_and_progress (.handleMatch he hh) henv with ⟨v, hev, hv⟩
  rw [hev]; intro hc; injection hc with hveq; subst hveq
  simp [ValHasTy, FailSet.mem_union, FailSet.mem_remove, FailSet.mem_empty] at hv

theorem handleMatch_propagates_unmatched {env : Env} {e h : Expr} {a a' : FailAtom}
    (hev : eval env e = .val (.fail a')) (hne : a' ≠ a) :
    eval env (.handleMatch e a h) = .val (.fail a') := by simp [eval, hev, hne]
def handleAllFour (e hOob hDiv hNf hErr : Expr) : Expr :=
  .handleMatch (.handleMatch (.handleMatch (.handleMatch e .outOfBounds hOob)
    .divByZero hDiv) .notFound hNf) .err hErr

theorem handleAllFour_pure_discharge {ctx : TyEnv} {env : Env}
    {e hOob hDiv hNf hErr : Expr} {b : BaseTy} {fe : FailSet}
    (he : HasType ctx e { base := b, fails := fe })
    (h1 : HasType ctx hOob (ExprTy.pure b)) (h2 : HasType ctx hDiv (ExprTy.pure b))
    (h3 : HasType ctx hNf  (ExprTy.pure b)) (h4 : HasType ctx hErr (ExprTy.pure b))
    (henv : EnvHasTy env ctx) :
    ∃ bv, eval env (handleAllFour e hOob hDiv hNf hErr) = .val (.ok bv) ∧ BaseValHasTy bv b := by
  have step : ∀ (a : FailAtom) {x hx : Expr} {fx : FailSet},
      HasType ctx x { base := b, fails := fx } → HasType ctx hx (ExprTy.pure b) →
      HasType ctx (.handleMatch x a hx) { base := b, fails := fx.remove a } := by
    intro a x hx fx htx hth; refine .sub (.handleMatch htx hth) ⟨rfl, fun c hc => ?_⟩
    rw [FailSet.mem_union, FailSet.mem_empty, Bool.or_false] at hc; exact hc
  have ht4 : HasType ctx (handleAllFour e hOob hDiv hNf hErr) (ExprTy.pure b) := by
    have h := step .err (step .notFound (step .divByZero (step .outOfBounds he h1) h2) h3) h4
    rw [FailSet.remove_all_four] at h; exact h
  rcases eval_preservation_and_progress ht4 henv with ⟨v, hev, hv⟩
  rcases ValHasTy.pure_no_fail hv with ⟨bv, rfl, hbv⟩; exact ⟨bv, hev, hbv⟩

/-! === PART 7: EXACT FUEL-BOUNDED TERMINATION === -/
def evalFuel : Nat → Env → Expr → Option EvalResult
  | 0,     _,   _ => none
  | _ + 1, _,   .intLit n  => some (.val (.ok (.int n)))
  | _ + 1, _,   .boolLit b => some (.val (.ok (.bool b)))
  | _ + 1, env, .var idx   => some (match env[idx]? with | some v => .val v | none => .fault .unboundVar)
  | _ + 1, _,   .raise a _ => some (.val (.fail a))
  | k + 1, env, .pureUn op e => (evalFuel k env e).map (fun r => bindPureUn r op)
  | k + 1, env, .propUn op e => (evalFuel k env e).map (fun r => bindPropUn r op)
  | k + 1, env, .pureBin op e1 e2 =>
    match evalFuel k env e1, evalFuel k env e2 with
    | some r1, some r2 => some (bindPureBin r1 r2 op) | _, _ => none
  | k + 1, env, .propBin op e1 e2 =>
    match evalFuel k env e1, evalFuel k env e2 with
    | some r1, some r2 => some (bindPropBin r1 r2 (applyBinOp op)) | _, _ => none
  | k + 1, env, .fallible op e1 e2 =>
    match evalFuel k env e1, evalFuel k env e2 with
    | some r1, some r2 => some (bindPropBin r1 r2 (applyFallibleOp op)) | _, _ => none
  | k + 1, env, .ifPure c t f =>
    match evalFuel k env c with
    | none => none | some (.fault flt) => some (.fault flt)
    | some (.val (.fail a)) => some (.fault (.failInPureCond a))
    | some (.val (.ok (.bool b))) => if b then evalFuel k env t else evalFuel k env f
    | some (.val (.ok (.int _))) => some (.fault .typeMismatch)
  | k + 1, env, .letBind e1 e2 =>
    match evalFuel k env e1 with
    | none => none | some (.fault f) => some (.fault f) | some (.val v1) => evalFuel k (v1 :: env) e2
  | k + 1, env, .handleElse e fb =>
    match evalFuel k env e with
    | none => none | some (.fault f) => some (.fault f)
    | some (.val (.ok bv)) => some (.val (.ok bv)) | some (.val (.fail _)) => evalFuel k env fb
  | k + 1, env, .handleMatch e a h =>
    match evalFuel k env e with
    | none => none | some (.fault f) => some (.fault f)
    | some (.val (.ok bv)) => some (.val (.ok bv))
    | some (.val (.fail a')) => if a' = a then evalFuel k env h else some (.val (.fail a'))

theorem evalFuel_terminates {e : Expr} {env : Env} {fuel : Nat}
    (hfuel : exprSize e ≤ fuel) : evalFuel fuel env e = some (eval env e) := by
  induction e generalizing env fuel with
  | intLit _ | boolLit _ | raise _ _ => cases fuel with | zero => simp [exprSize] at hfuel | succ _ => rfl
  | var idx => cases fuel with | zero => simp [exprSize] at hfuel | succ _ => simp [evalFuel, eval]
  | pureUn _ e ih | propUn _ e ih =>
    cases fuel with
    | zero => simp [exprSize] at hfuel
    | succ k => have hk : exprSize e ≤ k := by simp [exprSize] at hfuel; omega
                simp [evalFuel, eval, ih hk]
  | pureBin _ e1 e2 ih1 ih2 | propBin _ e1 e2 ih1 ih2 | fallible _ e1 e2 ih1 ih2 =>
    cases fuel with
    | zero => simp [exprSize] at hfuel
    | succ k => have hk1 : exprSize e1 ≤ k := by simp [exprSize] at hfuel; omega
                have hk2 : exprSize e2 ≤ k := by simp [exprSize] at hfuel; omega
                simp [evalFuel, eval, ih1 hk1, ih2 hk2]
  | ifPure c et ef ihc iht ihf =>
    cases fuel with
    | zero => simp [exprSize] at hfuel
    | succ k =>
      have hkc : exprSize c ≤ k := by simp [exprSize] at hfuel; omega
      have hkt : exprSize et ≤ k := by simp [exprSize] at hfuel; omega
      have hkf : exprSize ef ≤ k := by simp [exprSize] at hfuel; omega
      simp only [evalFuel, eval, ihc hkc]
      cases eval env c with
      | fault _ => rfl
      | val vc => cases vc with
        | fail _ => rfl | ok bvc => cases bvc with | int _ => rfl | bool b => cases b <;> simp [iht hkt, ihf hkf]
  | letBind e1 e2 ih1 ih2 =>
    cases fuel with
    | zero => simp [exprSize] at hfuel
    | succ k =>
      have hk1 : exprSize e1 ≤ k := by simp [exprSize] at hfuel; omega
      have hk2 : exprSize e2 ≤ k := by simp [exprSize] at hfuel; omega
      simp only [evalFuel, eval, ih1 hk1]; cases eval env e1 with | fault _ => rfl | val _ => exact ih2 hk2
  | handleElse e fb ihe ihfb =>
    cases fuel with
    | zero => simp [exprSize] at hfuel
    | succ k =>
      have hke : exprSize e ≤ k := by simp [exprSize] at hfuel; omega
      have hkfb : exprSize fb ≤ k := by simp [exprSize] at hfuel; omega
      simp only [evalFuel, eval, ihe hke]
      cases eval env e with | fault _ => rfl | val v => cases v with | ok _ => rfl | fail _ => exact ihfb hkfb
  | handleMatch e a h ihe ihh =>
    cases fuel with
    | zero => simp [exprSize] at hfuel
    | succ k =>
      have hke : exprSize e ≤ k := by simp [exprSize] at hfuel; omega
      have hkh : exprSize h ≤ k := by simp [exprSize] at hfuel; omega
      simp only [evalFuel, eval, ihe hke]
      cases eval env e with
      | fault _ => rfl
      | val v => cases v with
        | ok _ => rfl
        | fail a' => by_cases heq : a' = a
                     · simp [heq, ihh hkh]
                     · simp [heq]

/-! === PART 8: NON-INTERFERENCE THEOREMS === -/
theorem handleElse_clean_noninterference {env : Env} {e fb1 fb2 : Expr} {bv : BaseVal}
    (hev : eval env e = .val (.ok bv)) :
    eval env (.handleElse e fb1) = eval env (.handleElse e fb2) := by simp [eval, hev]

theorem handleMatch_clean_noninterference {env : Env} {e h1 h2 : Expr} {a : FailAtom} {bv : BaseVal}
    (hev : eval env e = .val (.ok bv)) :
    eval env (.handleMatch e a h1) = eval env (.handleMatch e a h2) := by simp [eval, hev]

theorem handleMatch_unmatched_noninterference {env : Env} {e h1 h2 : Expr} {a a' : FailAtom}
    (hev : eval env e = .val (.fail a')) (hne : a' ≠ a) :
    eval env (.handleMatch e a h1) = eval env (.handleMatch e a h2) := by simp [eval, hev, hne]

private theorem getElem?_append_left {α : Type} {xs ys : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : (xs ++ ys)[i]? = some x := by
  induction xs generalizing i with
  | nil => simp at h
  | cons _ _ ih => cases i with | zero => simpa using h | succ _ => simpa using ih (by simpa using h)

theorem eval_env_append_noninterference {ctx : TyEnv} {env extra : Env} {e : Expr} {t : ExprTy}
    (ht : HasType ctx e t) (henv : EnvHasTy env ctx) :
    eval (env ++ extra) e = eval env e := by
  induction ht generalizing env with
  | intLit _ _ | boolLit _ _ | raise _ _ _ => rfl
  | var hget => rcases henv.lookup hget with ⟨v, hl, _⟩; simp [eval, hl, getElem?_append_left hl]
  | pureUn _ ih | propUn _ ih => simp [eval, ih henv]
  | pureBin _ _ ih1 ih2 | propBin _ _ ih1 ih2 | fallible _ _ ih1 ih2
  | handleElse _ _ ih1 ih2 | handleMatch _ _ ih1 ih2 => simp [eval, ih1 henv, ih2 henv]
  | ifPure _ _ _ ihc iht ihf => simp [eval, ihc henv, iht henv, ihf henv]
  | letBind h1 _ ih1 ih2 =>
    rcases eval_preservation_and_progress h1 henv with ⟨v1, hev1, hv1⟩
    simp only [eval, ih1 henv, hev1]; exact ih2 (.cons hv1 henv)
  | sub _ _ ih => exact ih henv

/-! === PART 9: SEMANTIC EQUIVALENCES (LOWERING & HANDLER OPTIMIZATION) === -/
theorem propUn_equiv_pureUn_when_pure {ctx : TyEnv} {env : Env} {op : UnOp} {e : Expr}
    (ht : HasType ctx e (ExprTy.pure op.argTy)) (henv : EnvHasTy env ctx) :
    eval env (.propUn op e) = eval env (.pureUn op e) := by
  rcases eval_preservation_and_progress ht henv with ⟨v, hev, hv⟩
  rcases ValHasTy.pure_no_fail hv with ⟨bv, rfl, _⟩; simp [eval, bindPropUn, bindPureUn, hev]

theorem propBin_equiv_pureBin_when_pure {ctx : TyEnv} {env : Env} {op : BinOp} {e1 e2 : Expr}
    (ht1 : HasType ctx e1 (ExprTy.pure .int)) (ht2 : HasType ctx e2 (ExprTy.pure .int))
    (henv : EnvHasTy env ctx) :
    eval env (.propBin op e1 e2) = eval env (.pureBin op e1 e2) := by
  rcases eval_preservation_and_progress ht1 henv with ⟨v1, hev1, hv1⟩
  rcases ValHasTy.pure_no_fail hv1 with ⟨bv1, rfl, _⟩
  rcases eval_preservation_and_progress ht2 henv with ⟨v2, hev2, hv2⟩
  rcases ValHasTy.pure_no_fail hv2 with ⟨bv2, rfl, _⟩
  simp [eval, bindPropBin, bindPureBin, hev1, hev2]

theorem handleElse_dead_elim {ctx : TyEnv} {env : Env} {e fb : Expr} {b : BaseTy}
    (ht : HasType ctx e (ExprTy.pure b)) (henv : EnvHasTy env ctx) :
    eval env (.handleElse e fb) = eval env e := by
  rcases eval_preservation_and_progress ht henv with ⟨v, hev, hv⟩
  rcases ValHasTy.pure_no_fail hv with ⟨bv, rfl, _⟩; simp [eval, hev]

theorem handleMatch_dead_elim {ctx : TyEnv} {env : Env} {e h : Expr} {t : ExprTy} {a : FailAtom}
    (ht : HasType ctx e t) (habs : t.fails.mem a = false) (henv : EnvHasTy env ctx) :
    eval env (.handleMatch e a h) = eval env e := by
  rcases eval_preservation_and_progress ht henv with ⟨v, hev, hv⟩
  cases v with
  | ok _ => simp [eval, hev]
  | fail a' =>
    have hne : a' ≠ a := by intro heq; subst heq; rw [ValHasTy] at hv; rw [habs] at hv; cases hv
    simp [eval, hev, hne]

theorem handleMatch_comm_equiv {ctx : TyEnv} {env : Env} {e h1 h2 : Expr}
    {b : BaseTy} {a1 a2 : FailAtom} (hne : a1 ≠ a2)
    (hh1 : HasType ctx h1 (ExprTy.pure b)) (hh2 : HasType ctx h2 (ExprTy.pure b))
    (henv : EnvHasTy env ctx) :
    eval env (.handleMatch (.handleMatch e a1 h1) a2 h2) =
    eval env (.handleMatch (.handleMatch e a2 h2) a1 h1) := by
  cases hev : eval env e with
  | fault _ => simp [eval, hev]
  | val v =>
    cases v with
    | ok _ => simp [eval, hev]
    | fail a' =>
      by_cases h1eq : a' = a1
      · subst h1eq; rcases eval_preservation_and_progress hh1 henv with ⟨v1, hev1, hv1⟩
        rcases ValHasTy.pure_no_fail hv1 with ⟨bv1, rfl, _⟩; simp [eval, hev, hne, hev1]
      · by_cases h2eq : a' = a2
        · subst h2eq; rcases eval_preservation_and_progress hh2 henv with ⟨v2, hev2, hv2⟩
          rcases ValHasTy.pure_no_fail hv2 with ⟨bv2, rfl, _⟩; simp [eval, hev, h1eq, hev2]
        · simp [eval, hev, h1eq, h2eq]

/-! === PART 10: CONSTRUCTIVE NEGATIVE CONTROLS === -/
theorem neg_ctrl_divByZero_in_pureBin :
    let e := Expr.pureBin .add (.fallible .div (.intLit 10) (.intLit 0)) (.intLit 1)
    eval [] e = .fault (.failInPureBinOp .divByZero) ∧ inferTy [] e = none := by
  constructor <;> decide

theorem neg_ctrl_outOfBounds_return_vs_discharged :
    let raw  := Expr.fallible .index (.intLit 3) (.intLit 5)
    let safe := Expr.handleMatch raw .outOfBounds (.intLit (-1))
    checkReturn (ExprTy.pure .int) (eval [] raw) = .fault (.failInNonFailReturn .outOfBounds) ∧
    checkReturn (ExprTy.pure .int) (eval [] safe) = .val (.ok (.int (-1))) ∧
    inferTy [] safe = some (ExprTy.pure .int) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem neg_ctrl_mismatched_handler_still_leaks :
    let e := Expr.handleMatch (.raise .notFound .int) .divByZero (.intLit 0)
    checkReturn (ExprTy.pure .int) (eval [] e) = .fault (.failInNonFailReturn .notFound) ∧
    inferTy [] e = some { base := .int, fails := FailSet.singleton .notFound } := by
  constructor <;> decide

end ZedVerify.Stage1FailureAtomPropagationSound
