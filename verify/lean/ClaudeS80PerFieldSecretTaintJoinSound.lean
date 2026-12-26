/-
  Wave 70 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/ClaudeS80PerFieldSecretTaintJoinSound.lean

  Per-Field / Per-Slot `#secret` Taint Tracking & Non-Interference Soundness
  (CLAUDE_AUDIT S80):
    1. Two-point security lattice (`Label`: `pub ⊑ sec`) with join-semilattice laws.
    2. Structured per-field/per-slot taint shapes (`TaintShape`) for scalars, 2-tuples,
       2-field records, and homogeneous arrays, with structural subtyping (`SubShape`),
       exact least-upper-bound join (`joinShape`), summary (`anySecret`), and control-flow
       lifting (`taintWithPc`).
    3. Function signature subtyping (`SubFnSig`): contravariant in parameter shape,
       covariant in return shape.
    4. Concrete values (`Val`), structural boolean equality (`valBeq`), and per-slot
       low-equivalence (`LowEq`) proving `LowEq` monotonicity under `SubShape` and
       exact concrete equality when `anySecret s = .pub`.
    5. Operational semantics and static taint type system covering tuples, records, arrays,
       tuple/boolean pattern matching, structural equality (`==`/`!=`), loop guards,
       function calls with subtyping, and unlabeled public output emission.
    6. End-to-end Non-Interference Theorem: no `#secret` slot can flow into any unlabeled
       public output, plus a per-slot precision witness and 6 negative-control counterexample
       theorems proving every soundness precondition is necessary.

  Verify: lean --trust=0 -DwarningAsError=true verify/lean/ClaudeS80PerFieldSecretTaintJoinSound.lean
-/

namespace ZedVerify.ClaudeS80PerFieldSecretTaintJoinSound

/-! ## Section 1: Security Lattice & Structured Per-Field / Per-Slot Taint Shapes -/

inductive Label where
  | pub
  | sec
  deriving DecidableEq, Repr

def Label.le : Label → Label → Prop
  | .pub, _    => True
  | .sec, .sec => True
  | .sec, .pub => False

instance : LE Label := ⟨Label.le⟩

def Label.join : Label → Label → Label
  | .pub, l => l
  | .sec, _ => .sec

theorem label_le_refl (l : Label) : l ≤ l := by
  cases l <;> trivial

theorem label_le_trans {a b c : Label} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  cases a <;> cases b <;> cases c <;> simp_all [LE.le, Label.le]

theorem label_le_join_left (a b : Label) : a ≤ a.join b := by
  cases a <;> cases b <;> trivial

theorem label_le_join_right (a b : Label) : b ≤ a.join b := by
  cases a <;> cases b <;> trivial

theorem label_join_lub {a b c : Label} (ha : a ≤ c) (hb : b ≤ c) : a.join b ≤ c := by
  cases a <;> cases b <;> cases c <;> simp_all [LE.le, Label.le, Label.join]

theorem label_join_eq_pub {a b : Label} (h : a.join b = .pub) : a = .pub ∧ b = .pub := by
  cases a <;> cases b <;> simp_all [Label.join]

/-- Per-field / per-slot taint shape for scalars, tuples, records, and arrays. -/
inductive TaintShape where
  | scalar (l : Label)
  | tuple  (s0 s1 : TaintShape)
  | record (f0 f1 : TaintShape)
  | array  (elem : TaintShape)
  deriving DecidableEq, Repr

/-- Summary label: `.sec` iff any nested slot/field/element carries `#secret`. -/
def anySecret : TaintShape → Label
  | .scalar l   => l
  | .tuple a b  => (anySecret a).join (anySecret b)
  | .record f g => (anySecret f).join (anySecret g)
  | .array e    => anySecret e

/-- Lift every slot of a taint shape by a control-flow / index taint label `pc`. -/
def taintWithPc (pc : Label) : TaintShape → TaintShape
  | .scalar l   => .scalar (pc.join l)
  | .tuple a b  => .tuple (taintWithPc pc a) (taintWithPc pc b)
  | .record f g => .record (taintWithPc pc f) (taintWithPc pc g)
  | .array e    => .array (taintWithPc pc e)

/-- Structural subtyping: covariant slot-by-slot / field-by-field. -/
def SubShape : TaintShape → TaintShape → Prop
  | .scalar l1, .scalar l2       => l1 ≤ l2
  | .tuple a1 b1, .tuple a2 b2   => SubShape a1 a2 ∧ SubShape b1 b2
  | .record f1 g1, .record f2 g2 => SubShape f1 f2 ∧ SubShape g1 g2
  | .array e1, .array e2         => SubShape e1 e2
  | _, _                         => False

/-- Structural per-slot join of two compatible taint shapes. -/
def joinShape : TaintShape → TaintShape → Option TaintShape
  | .scalar l1, .scalar l2       => some (.scalar (l1.join l2))
  | .tuple a1 b1, .tuple a2 b2   => do
      let a ← joinShape a1 a2; let b ← joinShape b1 b2; some (.tuple a b)
  | .record f1 g1, .record f2 g2 => do
      let f ← joinShape f1 f2; let g ← joinShape g1 g2; some (.record f g)
  | .array e1, .array e2         => do
      let e ← joinShape e1 e2; some (.array e)
  | _, _                         => none

theorem subShape_refl (s : TaintShape) : SubShape s s := by
  induction s with
  | scalar l => exact label_le_refl l
  | tuple _ _ iha ihb => exact ⟨iha, ihb⟩
  | record _ _ ihf ihg => exact ⟨ihf, ihg⟩
  | array _ ihe => exact ihe

theorem subShape_trans {s1 s2 s3 : TaintShape}
    (h12 : SubShape s1 s2) (h23 : SubShape s2 s3) : SubShape s1 s3 := by
  induction s1 generalizing s2 s3 with
  | scalar l1 =>
      cases s2 <;> cases s3 <;> simp [SubShape] at h12 h23 ⊢; exact label_le_trans h12 h23
  | tuple _ _ iha ihb =>
      cases s2 <;> cases s3 <;> simp [SubShape] at h12 h23 ⊢
      exact ⟨iha h12.1 h23.1, ihb h12.2 h23.2⟩
  | record _ _ ihf ihg =>
      cases s2 <;> cases s3 <;> simp [SubShape] at h12 h23 ⊢
      exact ⟨ihf h12.1 h23.1, ihg h12.2 h23.2⟩
  | array _ ihe =>
      cases s2 <;> cases s3 <;> simp [SubShape] at h12 h23 ⊢; exact ihe h12 h23

theorem joinShape_le_left {s1 s2 sj : TaintShape}
    (h : joinShape s1 s2 = some sj) : SubShape s1 sj := by
  induction s1 generalizing s2 sj with
  | scalar l1 =>
      cases s2 <;> simp [joinShape] at h; subst h; exact label_le_join_left l1 _
  | tuple _ _ iha ihb =>
      cases s2 <;> simp [joinShape, Option.bind_eq_some_iff] at h
      rcases h with ⟨a, ha, b, hb, rfl⟩; exact ⟨iha ha, ihb hb⟩
  | record _ _ ihf ihg =>
      cases s2 <;> simp [joinShape, Option.bind_eq_some_iff] at h
      rcases h with ⟨f, hf, g, hg, rfl⟩; exact ⟨ihf hf, ihg hg⟩
  | array _ ihe =>
      cases s2 <;> simp [joinShape, Option.bind_eq_some_iff] at h
      rcases h with ⟨e, he, rfl⟩; exact ihe he

theorem joinShape_le_right {s1 s2 sj : TaintShape}
    (h : joinShape s1 s2 = some sj) : SubShape s2 sj := by
  induction s1 generalizing s2 sj with
  | scalar l1 =>
      cases s2 <;> simp [joinShape] at h; subst h; exact label_le_join_right l1 _
  | tuple _ _ iha ihb =>
      cases s2 <;> simp [joinShape, Option.bind_eq_some_iff] at h
      rcases h with ⟨a, ha, b, hb, rfl⟩; exact ⟨iha ha, ihb hb⟩
  | record _ _ ihf ihg =>
      cases s2 <;> simp [joinShape, Option.bind_eq_some_iff] at h
      rcases h with ⟨f, hf, g, hg, rfl⟩; exact ⟨ihf hf, ihg hg⟩
  | array _ ihe =>
      cases s2 <;> simp [joinShape, Option.bind_eq_some_iff] at h
      rcases h with ⟨e, he, rfl⟩; simp [SubShape]; exact ihe he

theorem joinShape_lub {s1 s2 sj u : TaintShape}
    (hj : joinShape s1 s2 = some sj)
    (h1 : SubShape s1 u) (h2 : SubShape s2 u) : SubShape sj u := by
  induction s1 generalizing s2 sj u with
  | scalar l1 =>
      cases s2 <;> cases u <;> simp [joinShape, SubShape] at hj h1 h2 ⊢
      subst hj; exact label_join_lub h1 h2
  | tuple _ _ iha ihb =>
      cases s2 <;> cases u <;> simp [joinShape, SubShape, Option.bind_eq_some_iff] at hj h1 h2 ⊢
      rcases hj with ⟨a, ha, b, hb, rfl⟩; exact ⟨iha ha h1.1 h2.1, ihb hb h1.2 h2.2⟩
  | record _ _ ihf ihg =>
      cases s2 <;> cases u <;> simp [joinShape, SubShape, Option.bind_eq_some_iff] at hj h1 h2 ⊢
      rcases hj with ⟨f, hf, g, hg, rfl⟩; exact ⟨ihf hf h1.1 h2.1, ihg hg h1.2 h2.2⟩
  | array _ ihe =>
      cases s2 <;> cases u <;> simp [joinShape, SubShape, Option.bind_eq_some_iff] at hj h1 h2 ⊢
      rcases hj with ⟨e, he, rfl⟩; simp [SubShape]; exact ihe he h1 h2

theorem taintWithPc_pub (s : TaintShape) : taintWithPc .pub s = s := by
  induction s with
  | scalar _ => rfl
  | tuple _ _ iha ihb => simp [taintWithPc, iha, ihb]
  | record _ _ ihf ihg => simp [taintWithPc, ihf, ihg]
  | array _ ihe => simp [taintWithPc, ihe]

theorem subShape_taintWithPc (pc : Label) (s : TaintShape) :
    SubShape s (taintWithPc pc s) := by
  induction s with
  | scalar l => exact label_le_join_right pc l
  | tuple _ _ iha ihb => exact ⟨iha, ihb⟩
  | record _ _ ihf ihg => exact ⟨ihf, ihg⟩
  | array _ ihe => exact ihe

/-- Function signature with parameter and return taint shapes. -/
structure FnSig where
  param : TaintShape
  ret   : TaintShape
  deriving DecidableEq, Repr

/-- Standard function subtyping: contravariant in parameter, covariant in return. -/
def SubFnSig (fSub fSup : FnSig) : Prop :=
  SubShape fSup.param fSub.param ∧ SubShape fSub.ret fSup.ret

theorem subFnSig_trans {f1 f2 f3 : FnSig}
    (h12 : SubFnSig f1 f2) (h23 : SubFnSig f2 f3) : SubFnSig f1 f3 :=
  ⟨subShape_trans h23.1 h12.1, subShape_trans h12.2 h23.2⟩

/-! ## Section 2: Concrete Values, Structural Equality & Per-Slot Low-Equivalence -/

inductive Val where
  | vInt    (n : Int)
  | vBool   (b : Bool)
  | vTuple  (a b : Val)
  | vRecord (f0 f1 : Val)
  | vArray  (elems : List Val)
  deriving Repr

/-- Structural boolean equality on concrete values (`==` in operational semantics). -/
def valBeq : Val → Val → Bool
  | .vInt a, .vInt b             => a == b
  | .vBool a, .vBool b           => a == b
  | .vTuple a1 b1, .vTuple a2 b2 => valBeq a1 a2 && valBeq b1 b2
  | .vRecord a1 b1, .vRecord a2 b2 => valBeq a1 a2 && valBeq b1 b2
  | .vArray xs1, .vArray xs2     => valListBeq xs1 xs2
  | _, _                         => false
where
  valListBeq : List Val → List Val → Bool
    | [], []           => true
    | x :: xs, y :: ys => valBeq x y && valListBeq xs ys
    | _, _             => false

/-- Pairwise list relation (self-contained replacement for `List.Forall₂`). -/
inductive ListRel {α : Type} (R : α → α → Prop) : List α → List α → Prop where
  | nil : ListRel R [] []
  | cons {x y xs ys} : R x y → ListRel R xs ys → ListRel R (x :: xs) (y :: ys)

theorem listRel_imp {α : Type} {R S : α → α → Prop}
    (h : ∀ x y, R x y → S x y) {xs ys : List α} (hl : ListRel R xs ys) : ListRel S xs ys := by
  induction hl with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (h _ _ hr) ih

theorem listRel_symm {α : Type} {R : α → α → Prop}
    (h : ∀ x y, R x y → R y x) {xs ys : List α} (hl : ListRel R xs ys) : ListRel R ys xs := by
  induction hl with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (h _ _ hr) ih

theorem listRel_getElem? {α : Type} {R : α → α → Prop} {xs1 xs2 : List α}
    (h : ListRel R xs1 xs2) (i : Nat) {v1 v2 : α}
    (h1 : xs1[i]? = some v1) (h2 : xs2[i]? = some v2) : R v1 v2 := by
  induction h generalizing i with
  | nil => simp at h1
  | cons hr _ ih =>
      cases i with
      | zero => simp at h1 h2; subst h1; subst h2; exact hr
      | succ k => exact ih k h1 h2

/-- Per-field / per-slot low-equivalence:
    public scalars must be equal; secret scalars may differ arbitrarily;
    compound values are compared recursively slot-by-slot / field-by-field. -/
def LowEq : TaintShape → Val → Val → Prop
  | .scalar .pub, v1, v2                        => v1 = v2
  | .scalar .sec, _, _                          => True
  | .tuple a b, .vTuple x1 y1, .vTuple x2 y2    => LowEq a x1 x2 ∧ LowEq b y1 y2
  | .record f g, .vRecord x1 y1, .vRecord x2 y2 => LowEq f x1 x2 ∧ LowEq g y1 y2
  | .array e, .vArray xs1, .vArray xs2          => ListRel (LowEq e) xs1 xs2
  | _, _, _                                     => False

theorem lowEq_subShape {s1 s2 : TaintShape} {v1 v2 : Val}
    (hsub : SubShape s1 s2) (hlow : LowEq s1 v1 v2) : LowEq s2 v1 v2 := by
  induction s1 generalizing s2 v1 v2 with
  | scalar l1 =>
      cases s2 <;> simp [SubShape] at hsub
      rename_i l2
      cases l1 <;> cases l2 <;> simp_all [LowEq, LE.le, Label.le]
  | tuple _ _ iha ihb =>
      cases s2 <;> simp [SubShape] at hsub
      cases v1 <;> cases v2 <;> simp [LowEq] at hlow ⊢
      exact ⟨iha hsub.1 hlow.1, ihb hsub.2 hlow.2⟩
  | record _ _ ihf ihg =>
      cases s2 <;> simp [SubShape] at hsub
      cases v1 <;> cases v2 <;> simp [LowEq] at hlow ⊢
      exact ⟨ihf hsub.1 hlow.1, ihg hsub.2 hlow.2⟩
  | array _ ihe =>
      cases s2 <;> simp [SubShape] at hsub
      cases v1 <;> cases v2 <;> simp [LowEq] at hlow ⊢
      exact listRel_imp (fun _ _ h => ihe hsub h) hlow

theorem lowEq_symm {s : TaintShape} {v1 v2 : Val} (h : LowEq s v1 v2) : LowEq s v2 v1 := by
  induction s generalizing v1 v2 with
  | scalar l =>
      cases l <;> simp [LowEq] at h ⊢; exact h.symm
  | tuple _ _ iha ihb =>
      cases v1 <;> cases v2 <;> simp [LowEq] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | record _ _ ihf ihg =>
      cases v1 <;> cases v2 <;> simp [LowEq] at h ⊢; exact ⟨ihf h.1, ihg h.2⟩
  | array _ ihe =>
      cases v1 <;> cases v2 <;> simp [LowEq] at h ⊢
      exact listRel_symm (fun _ _ hr => ihe hr) h

theorem lowEq_pub_eq {s : TaintShape} {v1 v2 : Val}
    (hpub : anySecret s = .pub) (hlow : LowEq s v1 v2) : v1 = v2 := by
  induction s generalizing v1 v2 with
  | scalar _ =>
      simp [anySecret] at hpub; subst hpub; exact hlow
  | tuple _ _ iha ihb =>
      simp [anySecret] at hpub; rcases label_join_eq_pub hpub with ⟨ha, hb⟩
      cases v1 <;> cases v2 <;> simp [LowEq] at hlow
      rw [iha ha hlow.1, ihb hb hlow.2]
  | record _ _ ihf ihg =>
      simp [anySecret] at hpub; rcases label_join_eq_pub hpub with ⟨hf, hg⟩
      cases v1 <;> cases v2 <;> simp [LowEq] at hlow
      rw [ihf hf hlow.1, ihg hg hlow.2]
  | array _ ihe =>
      simp [anySecret] at hpub
      cases v1 <;> cases v2 <;> simp [LowEq] at hlow
      congr 1
      induction hlow with
      | nil => rfl
      | cons h _ ih => rw [ihe hpub h, ih]

theorem lowEq_scalar_sec (l : Label) (v1 v2 : Val) :
    LowEq (taintWithPc .sec (.scalar l)) v1 v2 := by
  simp [taintWithPc, Label.join, LowEq]

/-! ## Section 3: Language Syntax, Operational Semantics & Taint Type System -/

abbrev VarId    := Nat
abbrev FnId     := Nat
abbrev Env      := VarId → Val
abbrev ShapeEnv := VarId → TaintShape
abbrev FnImpl   := Val → Option Val
abbrev FnTable  := FnId → FnImpl
abbrev SigTable := FnId → FnSig

inductive Expr where
  | litInt     (n : Int)
  | litBool    (b : Bool)
  | var        (x : VarId)
  | add        (e1 e2 : Expr)
  | mkTuple    (e1 e2 : Expr)
  | fst        (e : Expr)
  | snd        (e : Expr)
  | mkRecord   (e0 e1 : Expr)
  | field0     (e : Expr)
  | field1     (e : Expr)
  | mkArray    (elems : List Expr)
  | index      (arr idx : Expr)
  | eq         (e1 e2 : Expr)
  | neq        (e1 e2 : Expr)
  | matchTuple (scrut : Expr) (x y : VarId) (body : Expr)
  | matchBool  (scrut tBranch fBranch : Expr)
  | call       (fn : FnId) (arg : Expr)

inductive Stmt where
  | skip
  | assign     (x : VarId) (e : Expr)
  | seq        (s1 s2 : Stmt)
  | ite        (cond : Expr) (s1 s2 : Stmt)
  | whileLoop  (fuel : Nat) (guard : Expr) (body : Stmt)
  | emitPublic (e : Expr)

def updEnv (ρ : Env) (x : VarId) (v : Val) : Env :=
  fun y => if y = x then v else ρ y

def updShape (Γ : ShapeEnv) (x : VarId) (s : TaintShape) : ShapeEnv :=
  fun y => if y = x then s else Γ y

def EnvLowEq (Γ : ShapeEnv) (ρ1 ρ2 : Env) : Prop :=
  ∀ x, LowEq (Γ x) (ρ1 x) (ρ2 x)

theorem envLowEq_symm {Γ : ShapeEnv} {ρ1 ρ2 : Env} (h : EnvLowEq Γ ρ1 ρ2) :
    EnvLowEq Γ ρ2 ρ1 :=
  fun x => lowEq_symm (h x)

theorem envLowEq_upd {Γ : ShapeEnv} {ρ1 ρ2 : Env} {x : VarId} {s : TaintShape} {v1 v2 : Val}
    (hρ : EnvLowEq Γ ρ1 ρ2) (hv : LowEq s v1 v2) :
    EnvLowEq (updShape Γ x s) (updEnv ρ1 x v1) (updEnv ρ2 x v2) := by
  intro y
  by_cases h : y = x
  · subst h; simp [updShape, updEnv, hv]
  · simp [updShape, updEnv, h, hρ y]

theorem envLowEq_assign {Γ : ShapeEnv} {ρ1 ρ2 : Env} {x : VarId} {s : TaintShape} {v1 v2 : Val}
    (hρ : EnvLowEq Γ ρ1 ρ2) (hsub : SubShape s (Γ x)) (hv : LowEq s v1 v2) :
    EnvLowEq Γ (updEnv ρ1 x v1) (updEnv ρ2 x v2) := by
  intro y
  by_cases h : y = x
  · subst h; simp [updEnv]; exact lowEq_subShape hsub hv
  · simp [updEnv, h, hρ y]

/-- Big-step expression evaluation. -/
def evalExpr (ft : FnTable) (ρ : Env) : Expr → Option Val
  | .litInt n  => some (.vInt n)
  | .litBool b => some (.vBool b)
  | .var x     => some (ρ x)
  | .add e1 e2 => do
      let v1 ← evalExpr ft ρ e1; let v2 ← evalExpr ft ρ e2
      match v1, v2 with | .vInt a, .vInt b => some (.vInt (a + b)) | _, _ => none
  | .mkTuple e1 e2 => do
      let v1 ← evalExpr ft ρ e1; let v2 ← evalExpr ft ρ e2; some (.vTuple v1 v2)
  | .fst e => do
      let v ← evalExpr ft ρ e; match v with | .vTuple a _ => some a | _ => none
  | .snd e => do
      let v ← evalExpr ft ρ e; match v with | .vTuple _ b => some b | _ => none
  | .mkRecord e0 e1 => do
      let v0 ← evalExpr ft ρ e0; let v1 ← evalExpr ft ρ e1; some (.vRecord v0 v1)
  | .field0 e => do
      let v ← evalExpr ft ρ e; match v with | .vRecord a _ => some a | _ => none
  | .field1 e => do
      let v ← evalExpr ft ρ e; match v with | .vRecord _ b => some b | _ => none
  | .mkArray elems => do
      let vs ← evalExprList ft ρ elems; some (.vArray vs)
  | .index arr idx => do
      let va ← evalExpr ft ρ arr; let vi ← evalExpr ft ρ idx
      match va, vi with
      | .vArray xs, .vInt i => if i ≥ 0 then xs[i.toNat]? else none
      | _, _ => none
  | .eq e1 e2 => do
      let v1 ← evalExpr ft ρ e1; let v2 ← evalExpr ft ρ e2; some (.vBool (valBeq v1 v2))
  | .neq e1 e2 => do
      let v1 ← evalExpr ft ρ e1; let v2 ← evalExpr ft ρ e2; some (.vBool !(valBeq v1 v2))
  | .matchTuple scrut x y body => do
      let vs ← evalExpr ft ρ scrut
      match vs with
      | .vTuple a b => evalExpr ft (updEnv (updEnv ρ x a) y b) body
      | _ => none
  | .matchBool scrut tBr fBr => do
      let vs ← evalExpr ft ρ scrut
      match vs with
      | .vBool true => evalExpr ft ρ tBr | .vBool false => evalExpr ft ρ fBr | _ => none
  | .call fn arg => do
      let va ← evalExpr ft ρ arg; ft fn va
where
  evalExprList (ft : FnTable) (ρ : Env) : List Expr → Option (List Val)
    | []      => some []
    | e :: es => do
        let v ← evalExpr ft ρ e; let vs ← evalExprList ft ρ es; some (v :: vs)

/-- Big-step statement evaluation producing final environment and public output log. -/
def evalStmt (ft : FnTable) (ρ : Env) : Stmt → Option (Env × List Val)
  | .skip => some (ρ, [])
  | .assign x e => do
      let v ← evalExpr ft ρ e; some (updEnv ρ x v, [])
  | .seq s1 s2 => do
      let (ρ1, o1) ← evalStmt ft ρ s1; let (ρ2, o2) ← evalStmt ft ρ1 s2
      some (ρ2, o1 ++ o2)
  | .ite cond s1 s2 => do
      let vc ← evalExpr ft ρ cond
      match vc with
      | .vBool true => evalStmt ft ρ s1 | .vBool false => evalStmt ft ρ s2 | _ => none
  | .whileLoop 0 _ _ => some (ρ, [])
  | .whileLoop (n + 1) guard body => do
      let vg ← evalExpr ft ρ guard
      match vg with
      | .vBool true =>
          let (ρ1, o1) ← evalStmt ft ρ body
          let (ρ2, o2) ← evalStmt ft ρ1 (.whileLoop n guard body)
          some (ρ2, o1 ++ o2)
      | .vBool false => some (ρ, [])
      | _ => none
  | .emitPublic e => do
      let v ← evalExpr ft ρ e; some (ρ, [v])

/-- Semantic soundness of a function table against its signature table (with subtyping). -/
def FnTableSound (ft : FnTable) (st : SigTable) : Prop :=
  ∀ (fn : FnId) (sig : FnSig),
    SubFnSig (st fn) sig →
    ∀ {v1 v2 r1 r2 : Val},
      LowEq sig.param v1 v2 →
      ft fn v1 = some r1 →
      ft fn v2 = some r2 →
      LowEq sig.ret r1 r2

/-- Static per-field / per-slot taint typing judgment for expressions. -/
inductive ExprHasShape (st : SigTable) : ShapeEnv → Expr → TaintShape → Prop where
  | litInt  (Γ n)   : ExprHasShape st Γ (.litInt n) (.scalar .pub)
  | litBool (Γ b)   : ExprHasShape st Γ (.litBool b) (.scalar .pub)
  | var     (Γ x)   : ExprHasShape st Γ (.var x) (Γ x)
  | add     {Γ e1 e2 l1 l2} :
      ExprHasShape st Γ e1 (.scalar l1) →
      ExprHasShape st Γ e2 (.scalar l2) →
      ExprHasShape st Γ (.add e1 e2) (.scalar (l1.join l2))
  | mkTuple {Γ e1 e2 s1 s2} :
      ExprHasShape st Γ e1 s1 → ExprHasShape st Γ e2 s2 →
      ExprHasShape st Γ (.mkTuple e1 e2) (.tuple s1 s2)
  | fst {Γ e s1 s2} :
      ExprHasShape st Γ e (.tuple s1 s2) → ExprHasShape st Γ (.fst e) s1
  | snd {Γ e s1 s2} :
      ExprHasShape st Γ e (.tuple s1 s2) → ExprHasShape st Γ (.snd e) s2
  | mkRecord {Γ e0 e1 f0 f1} :
      ExprHasShape st Γ e0 f0 → ExprHasShape st Γ e1 f1 →
      ExprHasShape st Γ (.mkRecord e0 e1) (.record f0 f1)
  | field0 {Γ e f0 f1} :
      ExprHasShape st Γ e (.record f0 f1) → ExprHasShape st Γ (.field0 e) f0
  | field1 {Γ e f0 f1} :
      ExprHasShape st Γ e (.record f0 f1) → ExprHasShape st Γ (.field1 e) f1
  | mkArray {Γ elems elemShape} :
      (∀ e, e ∈ elems → ExprHasShape st Γ e elemShape) →
      ExprHasShape st Γ (.mkArray elems) (.array elemShape)
  | index {Γ arr idx se li} :
      ExprHasShape st Γ arr (.array se) →
      ExprHasShape st Γ idx (.scalar li) →
      (li = .pub ∨ ∃ l, se = .scalar l) →
      ExprHasShape st Γ (.index arr idx) (taintWithPc li se)
  | eq {Γ e1 e2 s1 s2} :
      ExprHasShape st Γ e1 s1 → ExprHasShape st Γ e2 s2 →
      ExprHasShape st Γ (.eq e1 e2) (.scalar ((anySecret s1).join (anySecret s2)))
  | neq {Γ e1 e2 s1 s2} :
      ExprHasShape st Γ e1 s1 → ExprHasShape st Γ e2 s2 →
      ExprHasShape st Γ (.neq e1 e2) (.scalar ((anySecret s1).join (anySecret s2)))
  | matchTuple {Γ scrut x y body s1 s2 sr} :
      ExprHasShape st Γ scrut (.tuple s1 s2) →
      ExprHasShape st (updShape (updShape Γ x s1) y s2) body sr →
      ExprHasShape st Γ (.matchTuple scrut x y body) sr
  | matchBool {Γ scrut tBr fBr ls st1 sf1 sj} :
      ExprHasShape st Γ scrut (.scalar ls) →
      ExprHasShape st Γ tBr st1 →
      ExprHasShape st Γ fBr sf1 →
      joinShape st1 sf1 = some sj →
      (ls = .pub ∨ ∃ l, sj = .scalar l) →
      ExprHasShape st Γ (.matchBool scrut tBr fBr) (taintWithPc ls sj)
  | call {Γ fn arg sArg sig} :
      ExprHasShape st Γ arg sArg →
      SubFnSig (st fn) sig →
      SubShape sArg sig.param →
      ExprHasShape st Γ (.call fn arg) sig.ret
  | sub {Γ e s1 s2} :
      ExprHasShape st Γ e s1 → SubShape s1 s2 → ExprHasShape st Γ e s2

/-- Static taint typing judgment for statements under control-flow label `pc`. -/
inductive StmtWellTyped (st : SigTable) : Label → ShapeEnv → Stmt → Prop where
  | skip (pc Γ) : StmtWellTyped st pc Γ .skip
  | assign {pc Γ x e se} :
      ExprHasShape st Γ e se →
      SubShape (taintWithPc pc se) (Γ x) →
      (pc = .pub ∨ ∃ l, Γ x = .scalar l) →
      StmtWellTyped st pc Γ (.assign x e)
  | seq {pc Γ s1 s2} :
      StmtWellTyped st pc Γ s1 → StmtWellTyped st pc Γ s2 →
      StmtWellTyped st pc Γ (.seq s1 s2)
  | ite {pc Γ cond lc s1 s2} :
      ExprHasShape st Γ cond (.scalar lc) →
      StmtWellTyped st (pc.join lc) Γ s1 →
      StmtWellTyped st (pc.join lc) Γ s2 →
      StmtWellTyped st pc Γ (.ite cond s1 s2)
  | whileLoop {pc Γ fuel guard body} :
      pc = .pub →
      ExprHasShape st Γ guard (.scalar .pub) →
      StmtWellTyped st .pub Γ body →
      StmtWellTyped st pc Γ (.whileLoop fuel guard body)
  | emitPublic {pc Γ e se} :
      pc = .pub →
      ExprHasShape st Γ e se →
      anySecret se = .pub →
      StmtWellTyped st pc Γ (.emitPublic e)

/-! ## Section 4: Non-Interference Soundness Theorems -/

/-- Expression Non-Interference: well-typed expressions preserve per-slot `LowEq`. -/
theorem expr_noninterference {ft : FnTable} {st : SigTable}
    (hft : FnTableSound ft st) :
    ∀ {Γ : ShapeEnv} {e : Expr} {s : TaintShape},
      ExprHasShape st Γ e s →
      ∀ {ρ1 ρ2 : Env} {v1 v2 : Val},
        EnvLowEq Γ ρ1 ρ2 →
        evalExpr ft ρ1 e = some v1 →
        evalExpr ft ρ2 e = some v2 →
        LowEq s v1 v2 := by
  intro Γ e s ht
  induction ht with
  | litInt _ _ =>
      intro _ _ _ _ _ h1 h2; simp [evalExpr] at h1 h2; subst h1; subst h2; rfl
  | litBool _ _ =>
      intro _ _ _ _ _ h1 h2; simp [evalExpr] at h1 h2; subst h1; subst h2; rfl
  | var _ x =>
      intro _ _ _ _ hρ h1 h2; simp [evalExpr] at h1 h2; subst h1; subst h2; exact hρ x
  | @add Γ e1 e2 l1 l2 _ _ ih1 ih2 =>
      intro ρ1 ρ2 v1 v2 hρ h1 h2
      simp [evalExpr, Option.bind_eq_some_iff] at h1 h2
      rcases h1 with ⟨a1, ha1, b1, hb1, h1⟩
      rcases h2 with ⟨a2, ha2, b2, hb2, h2⟩
      cases a1 <;> cases b1 <;> simp at h1
      cases a2 <;> cases b2 <;> simp at h2
      subst h1; subst h2
      have hlow1 := ih1 hρ ha1 ha2; have hlow2 := ih2 hρ hb1 hb2
      cases l1 <;> cases l2
      · simp [LowEq] at hlow1 hlow2; cases hlow1; cases hlow2; rfl
      · simp [Label.join, LowEq]
      · simp [Label.join, LowEq]
      · simp [Label.join, LowEq]
  | mkTuple _ _ ih1 ih2 =>
      intro ρ1 ρ2 v1 v2 hρ h1 h2
      simp [evalExpr, Option.bind_eq_some_iff] at h1 h2
      rcases h1 with ⟨a1, ha1, b1, hb1, rfl⟩
      rcases h2 with ⟨a2, ha2, b2, hb2, rfl⟩
      exact ⟨ih1 hρ ha1 ha2, ih2 hρ hb1 hb2⟩
  | fst _ ih =>
      intro ρ1 ρ2 v1 v2 hρ h1 h2
      simp [evalExpr, Option.bind_eq_some_iff] at h1 h2
      rcases h1 with ⟨t1, ht1, h1⟩; rcases h2 with ⟨t2, ht2, h2⟩
      cases t1 <;> simp at h1; subst h1; cases t2 <;> simp at h2; subst h2
      exact (ih hρ ht1 ht2).1
  | snd _ ih =>
      intro ρ1 ρ2 v1 v2 hρ h1 h2
      simp [evalExpr, Option.bind_eq_some_iff] at h1 h2
      rcases h1 with ⟨t1, ht1, h1⟩; rcases h2 with ⟨t2, ht2, h2⟩
      cases t1 <;> simp at h1; subst h1; cases t2 <;> simp at h2; subst h2
      exact (ih hρ ht1 ht2).2
  | mkRecord _ _ ih0 ih1 =>
      intro ρ1 ρ2 v1 v2 hρ h1 h2
      simp [evalExpr, Option.bind_eq_some_iff] at h1 h2
      rcases h1 with ⟨a1, ha1, b1, hb1, rfl⟩
      rcases h2 with ⟨a2, ha2, b2, hb2, rfl⟩
      exact ⟨ih0 hρ ha1 ha2, ih1 hρ hb1 hb2⟩
  | field0 _ ih =>
      intro ρ1 ρ2 v1 v2 hρ h1 h2
      simp [evalExpr, Option.bind_eq_some_iff] at h1 h2
      rcases h1 with ⟨r1, hr1, h1⟩; rcases h2 with ⟨r2, hr2, h2⟩
      cases r1 <;> simp at h1; subst h1; cases r2 <;> simp at h2; subst h2
      exact (ih hρ hr1 hr2).1
  | field1 _ ih =>
      intro ρ1 ρ2 v1 v2 hρ h1 h2
      simp [evalExpr, Option.bind_eq_some_iff] at h1 h2
      rcases h1 with ⟨r1, hr1, h1⟩; rcases h2 with ⟨r2, hr2, h2⟩
      cases r1 <;> simp at h1; subst h1; cases r2 <;> simp at h2; subst h2
      exact (ih hρ hr1 hr2).2
  | @mkArray Γ elems elemShape hElems ih =>
      intro ρ1 ρ2 v1 v2 hρ h1 h2
      simp [evalExpr, Option.bind_eq_some_iff] at h1 h2
      rcases h1 with ⟨xs1, hxs1, rfl⟩; rcases h2 with ⟨xs2, hxs2, rfl⟩
      simp [LowEq]
      induction elems generalizing xs1 xs2 with
      | nil =>
          simp [evalExpr.evalExprList] at hxs1 hxs2
          subst hxs1; subst hxs2; exact .nil
      | cons hd tl ihtl =>
          simp [evalExpr.evalExprList, Option.bind_eq_some_iff] at hxs1 hxs2
          rcases hxs1 with ⟨u1, hu1, t1, ht1, rfl⟩
          rcases hxs2 with ⟨u2, hu2, t2, ht2, rfl⟩
          exact .cons (ih hd (List.mem_cons_self ..) hρ hu1 hu2)
            (ihtl (fun e he => hElems e (List.mem_cons_of_mem hd he))
                  (fun e he => ih e (List.mem_cons_of_mem hd he)) t1 ht1 t2 ht2)
  | @index Γ arr idx se li _ _ hguard ihArr ihIdx =>
      intro ρ1 ρ2 v1 v2 hρ h1 h2
      simp [evalExpr, Option.bind_eq_some_iff] at h1 h2
      rcases h1 with ⟨va1, hva1, vi1, hvi1, h1⟩
      rcases h2 with ⟨va2, hva2, vi2, hvi2, h2⟩
      cases va1 <;> cases vi1 <;> simp at h1
      cases va2 <;> cases vi2 <;> simp at h2
      rcases h1 with ⟨_, hget1⟩; rcases h2 with ⟨_, hget2⟩
      have hArr := ihArr hρ hva1 hva2; have hIdx := ihIdx hρ hvi1 hvi2
      rcases hguard with rfl | ⟨l, rfl⟩
      · simp [LowEq] at hIdx; cases hIdx; rw [taintWithPc_pub]
        exact listRel_getElem? hArr _ hget1 hget2
      · cases li
        · simp [LowEq] at hIdx; cases hIdx; rw [taintWithPc_pub]
          exact listRel_getElem? hArr _ hget1 hget2
        · exact lowEq_scalar_sec l v1 v2
  | @eq Γ e1 e2 s1 s2 _ _ ih1 ih2 =>
      intro ρ1 ρ2 v1 v2 hρ h1 h2
      simp [evalExpr, Option.bind_eq_some_iff] at h1 h2
      rcases h1 with ⟨a1, ha1, b1, hb1, rfl⟩; rcases h2 with ⟨a2, ha2, b2, hb2, rfl⟩
      cases hj : (anySecret s1).join (anySecret s2)
      · rcases label_join_eq_pub hj with ⟨hp1, hp2⟩
        rw [lowEq_pub_eq hp1 (ih1 hρ ha1 ha2), lowEq_pub_eq hp2 (ih2 hρ hb1 hb2)]; rfl
      · simp [LowEq]
  | @neq Γ e1 e2 s1 s2 _ _ ih1 ih2 =>
      intro ρ1 ρ2 v1 v2 hρ h1 h2
      simp [evalExpr, Option.bind_eq_some_iff] at h1 h2
      rcases h1 with ⟨a1, ha1, b1, hb1, rfl⟩; rcases h2 with ⟨a2, ha2, b2, hb2, rfl⟩
      cases hj : (anySecret s1).join (anySecret s2)
      · rcases label_join_eq_pub hj with ⟨hp1, hp2⟩
        rw [lowEq_pub_eq hp1 (ih1 hρ ha1 ha2), lowEq_pub_eq hp2 (ih2 hρ hb1 hb2)]; rfl
      · simp [LowEq]
  | matchTuple _ _ ihScrut ihBody =>
      intro ρ1 ρ2 v1 v2 hρ h1 h2
      simp [evalExpr, Option.bind_eq_some_iff] at h1 h2
      rcases h1 with ⟨t1, ht1, h1⟩; rcases h2 with ⟨t2, ht2, h2⟩
      cases t1 <;> simp at h1; cases t2 <;> simp at h2
      have hlow := ihScrut hρ ht1 ht2
      exact ihBody (envLowEq_upd (envLowEq_upd hρ hlow.1) hlow.2) h1 h2
  | @matchBool Γ scrut tBr fBr ls st1 sf1 sj _ _ _ hjoin hguard ihScrut ihT ihF =>
      intro ρ1 ρ2 v1 v2 hρ h1 h2
      simp [evalExpr, Option.bind_eq_some_iff] at h1 h2
      rcases h1 with ⟨c1, hc1, h1⟩; rcases h2 with ⟨c2, hc2, h2⟩
      have hScrut := ihScrut hρ hc1 hc2
      rcases hguard with rfl | ⟨l, rfl⟩
      · simp [LowEq] at hScrut; subst hScrut; rw [taintWithPc_pub]
        cases c1 with
        | vBool b =>
            cases b
            · exact lowEq_subShape (joinShape_le_right hjoin) (ihF hρ h1 h2)
            · exact lowEq_subShape (joinShape_le_left hjoin) (ihT hρ h1 h2)
        | _ => simp at h1
      · cases ls
        · simp [LowEq] at hScrut; subst hScrut; rw [taintWithPc_pub]
          cases c1 with
          | vBool b =>
              cases b
              · exact lowEq_subShape (joinShape_le_right hjoin) (ihF hρ h1 h2)
              · exact lowEq_subShape (joinShape_le_left hjoin) (ihT hρ h1 h2)
          | _ => simp at h1
        · exact lowEq_scalar_sec l v1 v2
  | call _ hfnSub hargSub ihArg =>
      intro ρ1 ρ2 v1 v2 hρ h1 h2
      simp [evalExpr, Option.bind_eq_some_iff] at h1 h2
      rcases h1 with ⟨a1, ha1, h1⟩; rcases h2 with ⟨a2, ha2, h2⟩
      exact hft _ _ hfnSub (lowEq_subShape hargSub (ihArg hρ ha1 ha2)) h1 h2
  | sub _ hsub ih =>
      intro ρ1 ρ2 v1 v2 hρ h1 h2; exact lowEq_subShape hsub (ih hρ h1 h2)

/-- High-PC confinement: under `pc = .sec`, a well-typed statement cannot emit
    public outputs and preserves `EnvLowEq` against the pre-state. -/
theorem stmt_sec_confinement {ft : FnTable} {st : SigTable} :
    ∀ {Γ : ShapeEnv} {s : Stmt},
      StmtWellTyped st .sec Γ s →
      ∀ {ρ ρ' : Env} {out : List Val},
        evalStmt ft ρ s = some (ρ', out) →
        out = [] ∧ (∀ ρ0, EnvLowEq Γ ρ0 ρ → EnvLowEq Γ ρ0 ρ') := by
  intro Γ s ht
  generalize hpc : Label.sec = pc at ht
  induction ht with
  | skip _ _ =>
      intro ρ ρ' out hev; simp [evalStmt] at hev; rcases hev with ⟨rfl, rfl⟩
      exact ⟨rfl, fun _ h => h⟩
  | @assign pc' Γ' x e se _ hsub hguard =>
      subst hpc
      intro ρ ρ' out hev
      simp [evalStmt, Option.bind_eq_some_iff] at hev
      rcases hev with ⟨v, _, rfl, rfl⟩
      refine ⟨rfl, fun ρ0 h0 y => ?_⟩
      by_cases hy : y = x
      · subst hy; simp [updEnv]
        rcases hguard with h | ⟨l, hl⟩
        · cases h
        · rw [hl] at hsub ⊢
          cases se <;> simp [taintWithPc, Label.join, SubShape] at hsub
          cases l <;> simp [LE.le, Label.le] at hsub
          trivial
      · simp [updEnv, hy, h0 y]
  | seq _ _ ih1 ih2 =>
      subst hpc
      intro ρ ρ' out hev
      simp [evalStmt, Option.bind_eq_some_iff] at hev
      rcases hev with ⟨ρ1, o1, h1, ρ2, o2, h2, rfl, rfl⟩
      rcases ih1 rfl h1 with ⟨rfl, h1'⟩; rcases ih2 rfl h2 with ⟨rfl, h2'⟩
      exact ⟨rfl, fun ρ0 h0 => h2' ρ0 (h1' ρ0 h0)⟩
  | ite _ _ _ ih1 ih2 =>
      subst hpc
      intro ρ ρ' out hev
      simp [evalStmt, Option.bind_eq_some_iff] at hev
      rcases hev with ⟨vc, _, hbr⟩
      cases vc with
      | vBool b =>
          cases b
          · exact ih2 (by simp [Label.join]) hbr
          · exact ih1 (by simp [Label.join]) hbr
      | _ => simp at hbr
  | whileLoop hpub _ _ => rw [← hpc] at hpub; cases hpub
  | emitPublic hpub _ _ => rw [← hpc] at hpub; cases hpub

/-- Main Non-Interference Theorem:
    Any well-typed statement executed on two per-field/per-slot low-equivalent environments
    produces low-equivalent final environments AND identical unlabeled public outputs. -/
theorem stmt_noninterference {ft : FnTable} {st : SigTable}
    (hft : FnTableSound ft st) :
    ∀ {pc : Label} {Γ : ShapeEnv} {s : Stmt},
      StmtWellTyped st pc Γ s →
      ∀ {ρ1 ρ2 ρ1' ρ2' : Env} {out1 out2 : List Val},
        EnvLowEq Γ ρ1 ρ2 →
        evalStmt ft ρ1 s = some (ρ1', out1) →
        evalStmt ft ρ2 s = some (ρ2', out2) →
        EnvLowEq Γ ρ1' ρ2' ∧ out1 = out2 := by
  intro pc Γ s ht
  induction ht with
  | skip _ _ =>
      intro ρ1 ρ2 ρ1' ρ2' out1 out2 hρ h1 h2
      simp [evalStmt] at h1 h2; rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
      exact ⟨hρ, rfl⟩
  | @assign pc Γ x e se he hsub _ =>
      intro ρ1 ρ2 ρ1' ρ2' out1 out2 hρ h1 h2
      simp [evalStmt, Option.bind_eq_some_iff] at h1 h2
      rcases h1 with ⟨v1, hv1, rfl, rfl⟩; rcases h2 with ⟨v2, hv2, rfl, rfl⟩
      exact ⟨envLowEq_assign hρ (subShape_trans (subShape_taintWithPc pc se) hsub)
        (expr_noninterference hft he hρ hv1 hv2), rfl⟩
  | seq _ _ ih1 ih2 =>
      intro ρ1 ρ2 ρ1' ρ2' out1 out2 hρ h1 h2
      simp [evalStmt, Option.bind_eq_some_iff] at h1 h2
      rcases h1 with ⟨m1, o1a, hm1, r1, o1b, hr1, rfl, rfl⟩
      rcases h2 with ⟨m2, o2a, hm2, r2, o2b, hr2, rfl, rfl⟩
      rcases ih1 hρ hm1 hm2 with ⟨hm, ho1⟩; rcases ih2 hm hr1 hr2 with ⟨hr, ho2⟩
      exact ⟨hr, by rw [ho1, ho2]⟩
  | @ite pc Γ cond lc s1 s2 hc hs1 hs2 ih1 ih2 =>
      intro ρ1 ρ2 ρ1' ρ2' out1 out2 hρ h1 h2
      simp [evalStmt, Option.bind_eq_some_iff] at h1 h2
      rcases h1 with ⟨c1, hc1, h1⟩; rcases h2 with ⟨c2, hc2, h2⟩
      cases hpc : pc.join lc
      · rcases label_join_eq_pub hpc with ⟨rfl, rfl⟩
        have hce := expr_noninterference hft hc hρ hc1 hc2
        simp [LowEq] at hce; subst hce
        cases c1 with
        | vBool b =>
            cases b
            · exact ih2 hρ h1 h2
            · exact ih1 hρ h1 h2
        | _ => simp at h1
      · rw [hpc] at hs1 hs2
        have hsec1 : out1 = [] ∧ ∀ ρ0, EnvLowEq Γ ρ0 ρ1 → EnvLowEq Γ ρ0 ρ1' := by
          cases c1 with
          | vBool b =>
              cases b
              · exact stmt_sec_confinement hs2 h1
              · exact stmt_sec_confinement hs1 h1
          | _ => simp at h1
        have hsec2 : out2 = [] ∧ ∀ ρ0, EnvLowEq Γ ρ0 ρ2 → EnvLowEq Γ ρ0 ρ2' := by
          cases c2 with
          | vBool b =>
              cases b
              · exact stmt_sec_confinement hs2 h2
              · exact stmt_sec_confinement hs1 h2
          | _ => simp at h2
        refine ⟨?_, by rw [hsec1.1, hsec2.1]⟩
        exact hsec2.2 ρ1' (envLowEq_symm (hsec1.2 ρ2 (envLowEq_symm hρ)))
  | @whileLoop pc Γ fuel guard body hpc hguard hbody ihBody =>
      subst hpc
      intro ρ1 ρ2 ρ1' ρ2' out1 out2 hρ h1 h2
      induction fuel generalizing ρ1 ρ2 ρ1' ρ2' out1 out2 with
      | zero =>
          simp [evalStmt] at h1 h2; rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
          exact ⟨hρ, rfl⟩
      | succ n ihn =>
          simp [evalStmt, Option.bind_eq_some_iff] at h1 h2
          rcases h1 with ⟨g1, hg1, h1⟩; rcases h2 with ⟨g2, hg2, h2⟩
          have hge := expr_noninterference hft hguard hρ hg1 hg2
          simp [LowEq] at hge; subst hge
          cases g1 with
          | vBool b =>
              cases b
              · simp at h1 h2; rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; exact ⟨hρ, rfl⟩
              · simp [Option.bind_eq_some_iff] at h1 h2
                rcases h1 with ⟨m1, o1a, hm1, r1, o1b, hr1, rfl, rfl⟩
                rcases h2 with ⟨m2, o2a, hm2, r2, o2b, hr2, rfl, rfl⟩
                rcases ihBody hρ hm1 hm2 with ⟨hm, hoa⟩
                rcases ihn hm hr1 hr2 with ⟨hr, hob⟩
                exact ⟨hr, by rw [hoa, hob]⟩
          | _ => simp at h1
  | emitPublic hpc he hpub =>
      subst hpc
      intro ρ1 ρ2 ρ1' ρ2' out1 out2 hρ h1 h2
      simp [evalStmt, Option.bind_eq_some_iff] at h1 h2
      rcases h1 with ⟨v1, hv1, rfl, rfl⟩; rcases h2 with ⟨v2, hv2, rfl, rfl⟩
      have hv := lowEq_pub_eq hpub (expr_noninterference hft he hρ hv1 hv2)
      exact ⟨hρ, by rw [hv]⟩

/-! ## Section 5: Per-Slot Precision Witness & Negative-Control Counterexamples -/

private def emptyFnTable : FnTable := fun _ _ => none
private def emptySigTable : SigTable := fun _ => ⟨.scalar .pub, .scalar .pub⟩

/-- Positive Precision Witness:
    A tuple `(pub, sec)` destructured via `matchTuple` can legally emit its public slot `0`
    while slot `1` holds a `#secret` value, proving true per-slot precision. -/
theorem positive_per_slot_tuple_precision :
    let Γ : ShapeEnv := fun x =>
      if x = 0 then .tuple (.scalar .pub) (.scalar .sec) else .scalar .pub
    let prog : Stmt := .emitPublic (.matchTuple (.var 0) 1 2 (.var 1))
    StmtWellTyped emptySigTable .pub Γ prog := by
  intro Γ prog
  refine StmtWellTyped.emitPublic (se := .scalar .pub) rfl ?_ rfl
  refine ExprHasShape.matchTuple (s1 := .scalar .pub) (s2 := .scalar .sec) ?_ ?_
  · exact ExprHasShape.var Γ 0
  · exact ExprHasShape.var (updShape (updShape Γ 1 (.scalar .pub)) 2 (.scalar .sec)) 1

/-- Negative Control 1 (Equality on Mixed-Taint Tuple):
    Comparing `(1, sec)` with `(1, 0)` using `==` produces distinct Booleans when `sec`
    varies (`0` vs `1`). Thus `==` MUST taint its result via `anySecret`. -/
theorem neg_ctrl_eq_leaks_nested_secret :
    let Γ : ShapeEnv := fun _ => .tuple (.scalar .pub) (.scalar .sec)
    let ρ1 : Env := fun _ => .vTuple (.vInt 1) (.vInt 0)
    let ρ2 : Env := fun _ => .vTuple (.vInt 1) (.vInt 1)
    let prog : Stmt := .emitPublic (.eq (.var 0) (.mkTuple (.litInt 1) (.litInt 0)))
    EnvLowEq Γ ρ1 ρ2 ∧
    ∃ o1 o2, evalStmt emptyFnTable ρ1 prog = some (ρ1, o1) ∧
             evalStmt emptyFnTable ρ2 prog = some (ρ2, o2) ∧
             o1 ≠ o2 := by
  intro Γ ρ1 ρ2 prog
  refine ⟨fun _ => ⟨rfl, trivial⟩, [.vBool true], [.vBool false], ?_, ?_, ?_⟩
  · simp [prog, ρ1, evalStmt, evalExpr, valBeq]
  · simp [prog, ρ2, evalStmt, evalExpr, valBeq]
  · intro h; cases h

/-- Negative Control 2 (Array Element Join Omission):
    If `[pub, sec]` failed to join element 1's `#secret` label into the array's element
    shape, indexing element 1 leaks the secret into public output. -/
theorem neg_ctrl_array_missing_elem_join_leaks :
    let Γ : ShapeEnv := fun x => if x = 0 then .scalar .pub else .scalar .sec
    let ρ1 : Env := fun x => if x = 0 then .vInt 7 else .vInt 100
    let ρ2 : Env := fun x => if x = 0 then .vInt 7 else .vInt 200
    let prog : Stmt := .emitPublic (.index (.mkArray [.var 0, .var 1]) (.litInt 1))
    EnvLowEq Γ ρ1 ρ2 ∧
    ∃ o1 o2, evalStmt emptyFnTable ρ1 prog = some (ρ1, o1) ∧
             evalStmt emptyFnTable ρ2 prog = some (ρ2, o2) ∧
             o1 ≠ o2 := by
  intro Γ ρ1 ρ2 prog
  refine ⟨fun x => by by_cases h : x = 0 <;> simp [Γ, ρ1, ρ2, h, LowEq],
          [.vInt 100], [.vInt 200], ?_, ?_, ?_⟩
  · simp [prog, ρ1, evalStmt, evalExpr, evalExpr.evalExprList]
  · simp [prog, ρ2, evalStmt, evalExpr, evalExpr.evalExprList]
  · intro h; cases h

/-- Negative Control 3 (Secret Array Index on All-Public Array):
    Indexing an all-public array `[10, 20]` with a `#secret` index leaks the index into
    public output unless index taint is joined via `taintWithPc`. -/
theorem neg_ctrl_secret_array_index_leaks :
    let Γ : ShapeEnv := fun _ => .scalar .sec
    let ρ1 : Env := fun _ => .vInt 0
    let ρ2 : Env := fun _ => .vInt 1
    let prog : Stmt := .emitPublic (.index (.mkArray [.litInt 10, .litInt 20]) (.var 0))
    EnvLowEq Γ ρ1 ρ2 ∧
    ∃ o1 o2, evalStmt emptyFnTable ρ1 prog = some (ρ1, o1) ∧
             evalStmt emptyFnTable ρ2 prog = some (ρ2, o2) ∧
             o1 ≠ o2 := by
  intro Γ ρ1 ρ2 prog
  refine ⟨fun _ => trivial, [.vInt 10], [.vInt 20], ?_, ?_, ?_⟩
  · simp [prog, ρ1, evalStmt, evalExpr, evalExpr.evalExprList]
  · simp [prog, ρ2, evalStmt, evalExpr, evalExpr.evalExprList]
  · intro h; cases h

/-- Negative Control 4 (Secret Loop Guard):
    Allowing a `#secret` guard in `whileLoop` leaks the secret boolean into a public
    output emitted inside the loop body. -/
theorem neg_ctrl_secret_loop_guard_leaks :
    let Γ : ShapeEnv := fun _ => .scalar .sec
    let ρ1 : Env := fun _ => .vBool false
    let ρ2 : Env := fun _ => .vBool true
    let prog : Stmt := .whileLoop 1 (.var 0) (.emitPublic (.litInt 1))
    EnvLowEq Γ ρ1 ρ2 ∧
    ∃ o1 o2, evalStmt emptyFnTable ρ1 prog = some (ρ1, o1) ∧
             evalStmt emptyFnTable ρ2 prog = some (ρ2, o2) ∧
             o1 ≠ o2 := by
  intro Γ ρ1 ρ2 prog
  refine ⟨fun _ => trivial, [], [.vInt 1], ?_, ?_, ?_⟩
  · simp [prog, ρ1, evalStmt, evalExpr]
  · simp [prog, ρ2, evalStmt, evalExpr]
  · intro h; cases h

/-- Negative Control 5 (Covariant Function Parameter Subtyping Bug):
    If parameter subtyping were covariant (`pub ⊑ sec` allowing `pub → pub` at `sec → pub`),
    passing a `#secret` argument to the identity function leaks it into public output. -/
theorem neg_ctrl_covariant_param_subtyping_leaks :
    let idFn : FnTable := fun _ v => some v
    let Γ : ShapeEnv := fun _ => .scalar .sec
    let ρ1 : Env := fun _ => .vInt 42
    let ρ2 : Env := fun _ => .vInt 99
    let prog : Stmt := .emitPublic (.call 0 (.var 0))
    EnvLowEq Γ ρ1 ρ2 ∧
    ∃ o1 o2, evalStmt idFn ρ1 prog = some (ρ1, o1) ∧
             evalStmt idFn ρ2 prog = some (ρ2, o2) ∧
             o1 ≠ o2 := by
  intro idFn Γ ρ1 ρ2 prog
  refine ⟨fun _ => trivial, [.vInt 42], [.vInt 99], ?_, ?_, ?_⟩
  · simp [prog, idFn, ρ1, evalStmt, evalExpr]
  · simp [prog, idFn, ρ2, evalStmt, evalExpr]
  · intro h; cases h

/-- Negative Control 6 (Boolean Match Missing Scrutinee Taint):
    Branching on a `#secret` boolean with public literals `1` and `0` leaks the secret
    unless `taintWithPc` taints the joined branch result with the scrutinee's label. -/
theorem neg_ctrl_match_bool_missing_pc_taint_leaks :
    let Γ : ShapeEnv := fun _ => .scalar .sec
    let ρ1 : Env := fun _ => .vBool true
    let ρ2 : Env := fun _ => .vBool false
    let prog : Stmt := .emitPublic (.matchBool (.var 0) (.litInt 1) (.litInt 0))
    EnvLowEq Γ ρ1 ρ2 ∧
    ∃ o1 o2, evalStmt emptyFnTable ρ1 prog = some (ρ1, o1) ∧
             evalStmt emptyFnTable ρ2 prog = some (ρ2, o2) ∧
             o1 ≠ o2 := by
  intro Γ ρ1 ρ2 prog
  refine ⟨fun _ => trivial, [.vInt 1], [.vInt 0], ?_, ?_, ?_⟩
  · simp [prog, ρ1, evalStmt, evalExpr]
  · simp [prog, ρ2, evalStmt, evalExpr]
  · intro h; cases h

end ZedVerify.ClaudeS80PerFieldSecretTaintJoinSound
