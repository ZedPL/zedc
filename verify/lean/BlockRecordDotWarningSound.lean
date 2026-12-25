/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Block Trailing Record-Literal to Dot-Field Statement Rewrite (`{ f1: e1, f2: e2 }` -> `.f1 = e1; .f2 = e2;`)
  Across Block, `for`, `loop`, and `if` Expressions, Shadowing & Control-Flow Preconditions,
  and Perceus RC-Balance / Memory Safety Conservation
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BlockRecordDotWarningSound.lean
  Mirrors:
    - zed/selfhost/syntax/ast/dot_assign.zed
        (`da_diag_bare_with_exposed`, `da_diag_branch_exposed_mismatch`,
         `da_diag_branch_shape_mismatch`, `da_diag_empty_block_value`, `da_diag_dup_def`)
    - zed/selfhost/check/block_check/analyze_forms.zed
        (Form 1 bare-tail vs Form 2 dot-exposed closed-record synthesis)
    - zed/selfhost/check/block_check/dot_assign.zed
        (dot-exposed statement collection and block form checking)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Core Identifiers, Values, Records, Lexical Environments & Perceus RC Heap
      - `VarId`, `FieldId`, `Addr`, `EffectTag`, `Val` (scalars, heap pointers, records, unit)
      - Recursive pointer-weight accounting `valPtrWeight`, `recPtrWeight`, `Env.ptrCount`
      - Lexical environments (`Env.lookup`, `Env.bind`, `Env.AgreeOn`) with shadowing lemmas
      - Perceus `HeapObj` & `Heap` (`alloc`, `rcDup`, `rcDrop`, `emitEffect`, `dropVal`)
      - Exact Perceus heap well-formedness (`rc + drops = 1 + dups`, `live = true ↔ rc > 0`),
        no-dangling-pointers, and exact reference-count balance (`RcExactBalance`)

    Part 2 — Surface Language AST, Free-Variable Analysis, Block Forms & Rewrite Gate
      - `Expr`, `Stmt`, `Block` with `forExpr`, `loopExpr`, `ifExpr`, `blockExpr`,
        `recordLit`, `fieldProj`, `alloc`, `effect`, `localBind`, `dotField`,
        `breakIf`, and `returnIf`
      - Total structural free-variable analysis (`freeVarsExpr`, `freeVarsStmt`, `freeVarsBlock`)
      - Four-form Zed block classification (`BlockForm`: `empty`, `bare`, `exposed`, `mixed`)
      - Soundness gate `canRewriteBlockRecordToDot` enforcing:
        (1) trailing record literal, (2) non-empty field list, (3) no prefix dot-fields,
        (4) distinct field names, (5) no cross-field shadowing (`fi ∉ freeVars(ej)` for `i < j`),
        and (6) no unguarded control flow inside field expressions
      - `rewriteBlockRecordToDot` and structural recursive `rewriteExpr` / `rewriteBlockDeep`

    Part 3 — Inductive Operational Semantics & Environment-Agreement Theorem
      - `EvalOutcome` (`val`, `brk`, `ret`, `err`), `FieldsOutcome`, `StmtsOutcome`
      - Total structural big-step evaluators (`evalExpr`, `evalFields`, `evalStmts`, `evalBlock`,
        `runForLoop`, `runLoopIter`)
      - Inductive environment-agreement theorem (`evalExpr_env_agree`, `evalFields_env_agree`,
        `evalStmts_env_agree`, `evalBlock_env_agree`) proving evaluation depends solely on
        bindings of free variables

    Part 4 — Semantic Equivalence Theorems: Block, `for`, `loop`, `if` & Side-Effect Traces
      - Inductive dot-statement accumulation lemma (`evalStmts_fieldsToDotStmts_eq_evalFields`)
      - Main block rewrite soundness (`rewriteBlockRecordToDot_sound` and explicit
        `block_trailing_record_to_dot_equiv`)
      - Block-form preservation (`rewriteBlockRecordToDot_form`)
      - Exact `for`-loop body rewrite equivalence (`forExpr_body_rewrite_sound`)
      - Exact `loop`-expression body rewrite equivalence (`loopExpr_body_rewrite_sound`)
      - Two-branch `if`-expression equivalence & form consistency (`ifExpr_rewrite_sound`)
      - Bit-identical observable side-effect trace preservation (`rewriteBlockRecordToDot_preserves_trace`)
      - Deep structural rewrite soundness (`rewriteExpr_sound`, `rewriteBlockDeep_sound`)

    Part 5 — Perceus RC-Balance & Memory Safety Conservation
      - Exact heap well-formedness & Perceus RC conservation across `alloc`, `rcDup`,
        `rcDrop`, `emitEffect`, and `dropVal`
      - Record-literal vs. dot-field accumulation RC conservation (`dotField_rc_conservation`)
      - Abnormal-exit (`break` / `return`) unwinding RC safety (`unwind_exposed_restores_rc_balance`)
      - Master combined soundness theorem (`block_record_dot_rewrite_master_sound`)

    Part 6 — Negative-Control Counterexample Theorems (`¬ ...`)
      - 9 concrete counterexamples proving that dropping any single precondition
        (shadowing, `for`-loop induction variable shadowing, `loop` state shadowing,
        empty record literal, duplicate field names, prefix dot-fields, unguarded mid-record
        control flow / RC leak, one-sided `if`-branch rewrite, or field-order permutation)
        breaks semantic equivalence, block-form validity, or Perceus RC balance

    Part 7 — Kernel-Checked Executable Positive Witnesses & Zero-Trust Axiom Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/BlockRecordDotWarningSound.lean
-/

namespace ZedVerify.BlockRecordDotWarningSound

/-! ============================================================================
    Part 1: Core Identifiers, Values, Records, Lexical Environments & Perceus RC Heap
    ============================================================================ -/

/-- Variable identifier (also shared with field names for Zed dot-exposed bindings). -/
abbrev VarId := Nat

/-- Record field identifier (in Zed, `.f = e;` binds local variable `f` and exposes field `f`). -/
abbrev FieldId := Nat

/-- Heap object address (0-indexed into the Perceus heap store). -/
abbrev Addr := Nat

/-- Observable side-effect event tag recorded in the heap execution trace. -/
abbrev EffectTag := Nat

/-- Runtime values: unboxed integers, booleans, Perceus heap pointers, closed records, and unit. -/
inductive Val where
  | vInt (n : Int)
  | vBool (b : Bool)
  | vPtr (a : Addr)
  | vRec (fields : List (FieldId × Val))
  | vUnit
  deriving Repr

-- Structural boolean equality for `Val` and record field lists.
mutual
  /-- Boolean equality on `Val`. -/
  def Val.beqVal : Val → Val → Bool
    | .vInt n1, .vInt n2 => n1 == n2
    | .vBool b1, .vBool b2 => b1 == b2
    | .vPtr a1, .vPtr a2 => a1 == a2
    | .vRec fs1, .vRec fs2 => Val.beqFields fs1 fs2
    | .vUnit, .vUnit => true
    | _, _ => false

  /-- Boolean equality on record field lists. -/
  def Val.beqFields : List (FieldId × Val) → List (FieldId × Val) → Bool
    | [], [] => true
    | (f1, v1) :: r1, (f2, v2) :: r2 => (f1 == f2) && Val.beqVal v1 v2 && Val.beqFields r1 r2
    | _, _ => false
end

mutual
  theorem Val.beqVal_eq_true_iff : ∀ v1 v2 : Val, Val.beqVal v1 v2 = true ↔ v1 = v2
    | .vInt n1, .vInt n2 => by simp [Val.beqVal]
    | .vBool b1, .vBool b2 => by simp [Val.beqVal]
    | .vPtr a1, .vPtr a2 => by simp [Val.beqVal]
    | .vUnit, .vUnit => by simp [Val.beqVal]
    | .vRec fs1, .vRec fs2 => by
        simp only [Val.beqVal, Val.vRec.injEq]
        exact Val.beqFields_eq_true_iff fs1 fs2
    | .vInt _, .vBool _ | .vInt _, .vPtr _ | .vInt _, .vRec _ | .vInt _, .vUnit
    | .vBool _, .vInt _ | .vBool _, .vPtr _ | .vBool _, .vRec _ | .vBool _, .vUnit
    | .vPtr _, .vInt _ | .vPtr _, .vBool _ | .vPtr _, .vRec _ | .vPtr _, .vUnit
    | .vRec _, .vInt _ | .vRec _, .vBool _ | .vRec _, .vPtr _ | .vRec _, .vUnit
    | .vUnit, .vInt _ | .vUnit, .vBool _ | .vUnit, .vPtr _ | .vUnit, .vRec _ => by
        simp [Val.beqVal]

  theorem Val.beqFields_eq_true_iff :
      ∀ fs1 fs2 : List (FieldId × Val), Val.beqFields fs1 fs2 = true ↔ fs1 = fs2
    | [], [] => by simp [Val.beqFields]
    | [], _ :: _ => by simp [Val.beqFields]
    | _ :: _, [] => by simp [Val.beqFields]
    | (f1, v1) :: r1, (f2, v2) :: r2 => by
        simp only [Val.beqFields, Bool.and_eq_true, beq_iff_eq, List.cons.injEq, Prod.mk.injEq]
        rw [Val.beqVal_eq_true_iff v1 v2, Val.beqFields_eq_true_iff r1 r2]
end

instance : DecidableEq Val := fun v1 v2 =>
  match h : Val.beqVal v1 v2 with
  | true => isTrue ((Val.beqVal_eq_true_iff v1 v2).mp h)
  | false => isFalse (fun heq => by
      have ht := (Val.beqVal_eq_true_iff v1 v2).mpr heq
      rw [ht] at h
      exact Bool.noConfusion h)

-- Recursive Perceus pointer multiplicity of address `a` inside a runtime value or record.
mutual
  /-- Pointer multiplicity of `a` in `v`. -/
  def valPtrWeight (a : Addr) : Val → Nat
    | .vPtr b => if b == a then 1 else 0
    | .vRec fs => recPtrWeight a fs
    | _ => 0

  /-- Pointer multiplicity of `a` across record fields `fs`. -/
  def recPtrWeight (a : Addr) : List (FieldId × Val) → Nat
    | [] => 0
    | (_, v) :: rest => valPtrWeight a v + recPtrWeight a rest
end

theorem valPtrWeight_vInt (a : Addr) (n : Int) : valPtrWeight a (.vInt n) = 0 := rfl
theorem valPtrWeight_vBool (a : Addr) (b : Bool) : valPtrWeight a (.vBool b) = 0 := rfl
theorem valPtrWeight_vUnit (a : Addr) : valPtrWeight a .vUnit = 0 := rfl
theorem valPtrWeight_vPtr_same (a : Addr) : valPtrWeight a (.vPtr a) = 1 := by
  simp [valPtrWeight]
theorem valPtrWeight_vPtr_ne (a b : Addr) (h : b ≠ a) : valPtrWeight a (.vPtr b) = 0 := by
  simp [valPtrWeight, h]
theorem valPtrWeight_vRec (a : Addr) (fs : List (FieldId × Val)) :
    valPtrWeight a (.vRec fs) = recPtrWeight a fs := rfl

theorem recPtrWeight_append (a : Addr) (fs1 fs2 : List (FieldId × Val)) :
    recPtrWeight a (fs1 ++ fs2) = recPtrWeight a fs1 + recPtrWeight a fs2 := by
  induction fs1 with
  | nil => simp [recPtrWeight]
  | cons hd tl ih =>
      simp [recPtrWeight, ih, Nat.add_assoc]

-- Checks that every heap pointer inside a value/record has address strictly below `bound`.
mutual
  /-- Returns `true` iff every heap pointer inside `v` is `< bound`. -/
  def valAddrsLt (bound : Nat) : Val → Bool
    | .vPtr a => decide (a < bound)
    | .vRec fs => recAddrsLt bound fs
    | _ => true

  /-- Returns `true` iff every heap pointer inside `fs` is `< bound`. -/
  def recAddrsLt (bound : Nat) : List (FieldId × Val) → Bool
    | [] => true
    | (_, v) :: rest => valAddrsLt bound v && recAddrsLt bound rest
end

mutual
  theorem valAddrsLt_mono (b1 b2 : Nat) (hle : b1 ≤ b2) :
      ∀ v : Val, valAddrsLt b1 v = true → valAddrsLt b2 v = true
    | .vInt _, _ => rfl
    | .vBool _, _ => rfl
    | .vUnit, _ => rfl
    | .vPtr a, h => by
        simp only [valAddrsLt, decide_eq_true_eq] at h ⊢
        exact Nat.lt_of_lt_of_le h hle
    | .vRec fs, h => recAddrsLt_mono b1 b2 hle fs h

  theorem recAddrsLt_mono (b1 b2 : Nat) (hle : b1 ≤ b2) :
      ∀ fs : List (FieldId × Val), recAddrsLt b1 fs = true → recAddrsLt b2 fs = true
    | [], _ => rfl
    | (_, v) :: rest, h => by
        simp only [recAddrsLt, Bool.and_eq_true] at h ⊢
        exact ⟨valAddrsLt_mono b1 b2 hle v h.1, recAddrsLt_mono b1 b2 hle rest h.2⟩
end

mutual
  theorem valPtrWeight_eq_zero_of_addrsLt (bound a : Nat) (hge : bound ≤ a) :
      ∀ v : Val, valAddrsLt bound v = true → valPtrWeight a v = 0
    | .vInt _, _ => rfl
    | .vBool _, _ => rfl
    | .vUnit, _ => rfl
    | .vPtr b, h => by
        simp only [valAddrsLt, decide_eq_true_eq] at h
        have hlt : b < a := Nat.lt_of_lt_of_le h hge
        exact valPtrWeight_vPtr_ne a b (Nat.ne_of_lt hlt)
    | .vRec fs, h => recPtrWeight_eq_zero_of_addrsLt bound a hge fs h

  theorem recPtrWeight_eq_zero_of_addrsLt (bound a : Nat) (hge : bound ≤ a) :
      ∀ fs : List (FieldId × Val), recAddrsLt bound fs = true → recPtrWeight a fs = 0
    | [], _ => rfl
    | (_, v) :: rest, h => by
        simp only [recAddrsLt, Bool.and_eq_true] at h
        simp only [recPtrWeight]
        rw [valPtrWeight_eq_zero_of_addrsLt bound a hge v h.1,
            recPtrWeight_eq_zero_of_addrsLt bound a hge rest h.2]
end

/-- Lexical environment mapping variable identifiers to runtime values (head = innermost scope). -/
abbrev Env := List (VarId × Val)

/-- Lexically scoped lookup: returns the most recent (innermost) binding for `x`. -/
def Env.lookup : Env → VarId → Option Val
  | [], _ => none
  | (y, v) :: rest, x => if y == x then some v else Env.lookup rest x

/-- Extends an environment with a new lexical binding `x ↦ v` (shadowing outer bindings of `x`). -/
def Env.bind (env : Env) (x : VarId) (v : Val) : Env := (x, v) :: env

theorem Env.lookup_bind_same (env : Env) (x : VarId) (v : Val) :
    (env.bind x v).lookup x = some v := by
  simp [Env.bind, Env.lookup]

theorem Env.lookup_bind_ne (env : Env) (x y : VarId) (v : Val) (hne : x ≠ y) :
    (env.bind x v).lookup y = env.lookup y := by
  simp [Env.bind, Env.lookup, hne]

/-- Two environments agree on a list of variable identifiers. -/
def Env.AgreeOn (xs : List VarId) (env1 env2 : Env) : Prop :=
  ∀ x, x ∈ xs → env1.lookup x = env2.lookup x

theorem Env.agreeOn_refl (xs : List VarId) (env : Env) : Env.AgreeOn xs env env :=
  fun _ _ => rfl

theorem Env.agreeOn_symm {xs : List VarId} {env1 env2 : Env}
    (h : Env.AgreeOn xs env1 env2) : Env.AgreeOn xs env2 env1 :=
  fun x hx => (h x hx).symm

theorem Env.agreeOn_subset {xs ys : List VarId} {env1 env2 : Env}
    (hsub : ∀ x, x ∈ xs → x ∈ ys) (h : Env.AgreeOn ys env1 env2) :
    Env.AgreeOn xs env1 env2 :=
  fun x hx => h x (hsub x hx)

theorem Env.agreeOn_append_left {xs ys : List VarId} {env1 env2 : Env}
    (h : Env.AgreeOn (xs ++ ys) env1 env2) : Env.AgreeOn xs env1 env2 :=
  Env.agreeOn_subset (fun _ hx => List.mem_append_left ys hx) h

theorem Env.agreeOn_append_right {xs ys : List VarId} {env1 env2 : Env}
    (h : Env.AgreeOn (xs ++ ys) env1 env2) : Env.AgreeOn ys env1 env2 :=
  Env.agreeOn_subset (fun _ hx => List.mem_append_right xs hx) h

theorem Env.agreeOn_bind_same {xs : List VarId} {env1 env2 : Env} (x : VarId) (v : Val)
    (h : Env.AgreeOn (xs.filter (fun y => y != x)) env1 env2) :
    Env.AgreeOn xs (env1.bind x v) (env2.bind x v) := by
  intro y hy
  by_cases heq : x = y
  · subst heq; simp [Env.lookup_bind_same]
  · rw [Env.lookup_bind_ne env1 x y v heq, Env.lookup_bind_ne env2 x y v heq]
    apply h y
    simp only [List.mem_filter, bne_iff_ne]
    exact ⟨hy, Ne.symm heq⟩

theorem Env.agreeOn_bind_unused {xs : List VarId} {env : Env} (x : VarId) (v : Val)
    (hnot : x ∉ xs) : Env.AgreeOn xs (env.bind x v) env := by
  intro y hy
  have hne : x ≠ y := fun heq => hnot (heq ▸ hy)
  exact Env.lookup_bind_ne env x y v hne

/-- Total pointer count of address `a` across all bindings in `env`. -/
def Env.ptrCount (a : Addr) : Env → Nat
  | [] => 0
  | (_, v) :: rest => valPtrWeight a v + Env.ptrCount a rest

theorem Env.ptrCount_bind (a : Addr) (env : Env) (x : VarId) (v : Val) :
    (env.bind x v).ptrCount a = valPtrWeight a v + env.ptrCount a := rfl

theorem Env.ptrCount_append (a : Addr) (e1 e2 : Env) :
    (e1 ++ e2).ptrCount a = e1.ptrCount a + e2.ptrCount a := by
  induction e1 with
  | nil => simp [Env.ptrCount]
  | cons hd tl ih => simp [Env.ptrCount, ih, Nat.add_assoc]

/-- Record field lookup by `FieldId`. -/
def recLookup : List (FieldId × Val) → FieldId → Option Val
  | [], _ => none
  | (f, v) :: rest, target => if f == target then some v else recLookup rest target

/-- Returns `true` iff all field names in a field list are pairwise distinct. -/
def fieldsDistinct {α : Type} : List (FieldId × α) → Bool
  | [] => true
  | (f, _) :: rest => !(rest.any (fun p => p.1 == f)) && fieldsDistinct rest

/-- Perceus RC-managed heap object. -/
structure HeapObj where
  rc : Nat
  live : Bool
  payload : Int
  dups : Nat
  drops : Nat
  deriving DecidableEq, Repr

/-- Fresh heap object allocated with `rc = 1`, `live = true`, `dups = 0`, `drops = 0`. -/
def HeapObj.fresh (payload : Int) : HeapObj :=
  { rc := 1, live := true, payload := payload, dups := 0, drops := 0 }

/-- Perceus RC heap plus chronological observable side-effect trace. -/
structure Heap where
  objs : List HeapObj
  trace : List EffectTag
  deriving DecidableEq, Repr

def Heap.empty : Heap := { objs := [], trace := [] }

def Heap.get? (h : Heap) (a : Addr) : Option HeapObj := h.objs[a]?

def Heap.rcAt (h : Heap) (a : Addr) : Nat :=
  match h.get? a with
  | some obj => obj.rc
  | none => 0

def Heap.set (h : Heap) (a : Addr) (obj : HeapObj) : Heap :=
  { h with objs := h.objs.set a obj }

/-- Allocates a fresh Perceus object at address `h.objs.length` with `rc = 1`. -/
def Heap.alloc (h : Heap) (payload : Int) : Addr × Heap :=
  (h.objs.length, { h with objs := h.objs ++ [HeapObj.fresh payload] })

/-- Appends an observable side-effect tag to the heap's execution trace. -/
def Heap.emitEffect (h : Heap) (tag : EffectTag) : Heap :=
  { h with trace := h.trace ++ [tag] }

/-- Perceus `rc_dup`: increments `rc` and `dups` on a live heap object. -/
def Heap.rcDup (h : Heap) (a : Addr) : Option Heap :=
  match h.get? a with
  | some obj =>
      if obj.live && obj.rc > 0 then
        some (h.set a { obj with rc := obj.rc + 1, dups := obj.dups + 1 })
      else none
  | none => none

/-- Perceus `rc_drop`: decrements `rc`, increments `drops`, and marks dead if `rc` reaches `0`. -/
def Heap.rcDrop (h : Heap) (a : Addr) : Option Heap :=
  match h.get? a with
  | some obj =>
      if obj.live && obj.rc > 0 then
        let newRc := obj.rc - 1
        some (h.set a { obj with rc := newRc, live := decide (newRc > 0), drops := obj.drops + 1 })
      else none
  | none => none

-- Recursively drops all Perceus heap references owned by a runtime value or record.
mutual
  /-- Recursively drops all Perceus heap references owned by `v`. -/
  def heapDropVal (h : Heap) : Val → Option Heap
    | .vPtr a => h.rcDrop a
    | .vRec fs => heapDropRec h fs
    | _ => some h

  /-- Recursively drops all Perceus heap references owned by record fields `fs`. -/
  def heapDropRec (h : Heap) : List (FieldId × Val) → Option Heap
    | [] => some h
    | (_, v) :: rest =>
        match heapDropVal h v with
        | some h' => heapDropRec h' rest
        | none => none
end

/-- Exact Perceus per-object conservation law: `rc + drops = 1 + dups` and `live ↔ rc > 0`. -/
def ObjWellFormed (obj : HeapObj) : Prop :=
  obj.rc + obj.drops = 1 + obj.dups ∧ (obj.live = true ↔ obj.rc > 0)

/-- Every object in the Perceus heap satisfies `ObjWellFormed`. -/
def HeapWellFormed (h : Heap) : Prop :=
  ∀ a obj, h.get? a = some obj → ObjWellFormed obj

/-- No dangling pointers in a value `v` relative to heap `h`. -/
def NoDanglingVal (h : Heap) (v : Val) : Prop :=
  ∀ a, valPtrWeight a v > 0 → ∃ obj, h.get? a = some obj ∧ obj.live = true

/-- Total pointer count of address `a` across a list of values. -/
def valListPtrCount (a : Addr) : List Val → Nat
  | [] => 0
  | v :: vs => valPtrWeight a v + valListPtrCount a vs

/-- Exact global Perceus RC balance: heap is well-formed, no dangling pointers, and every
    address's reference count equals the exact number of live references in `env` and `roots`. -/
def RcExactBalance (h : Heap) (env : Env) (roots : List Val) : Prop :=
  HeapWellFormed h ∧
  (∀ a, env.ptrCount a + valListPtrCount a roots > 0 →
    ∃ obj, h.get? a = some obj ∧ obj.live = true) ∧
  (∀ a obj, h.get? a = some obj → obj.rc = env.ptrCount a + valListPtrCount a roots)

theorem HeapObj.fresh_wf (payload : Int) : ObjWellFormed (HeapObj.fresh payload) := by
  simp [ObjWellFormed, HeapObj.fresh]

theorem Heap.empty_wf : HeapWellFormed Heap.empty := by
  intro a obj hget
  simp [Heap.empty, Heap.get?] at hget

theorem Heap.get?_set_same (h : Heap) (a : Addr) (obj : HeapObj) (ha : a < h.objs.length) :
    (h.set a obj).get? a = some obj := by
  simp [Heap.set, Heap.get?, List.getElem?_set_self ha]

theorem Heap.get?_set_ne (h : Heap) (a1 a2 : Addr) (obj : HeapObj) (hne : a1 ≠ a2) :
    (h.set a1 obj).get? a2 = h.get? a2 := by
  simp [Heap.set, Heap.get?, List.getElem?_set_ne hne]

theorem Heap.get?_some_lt (h : Heap) (a : Addr) (obj : HeapObj) (hget : h.get? a = some obj) :
    a < h.objs.length := by
  simp only [Heap.get?] at hget
  exact (List.getElem?_eq_some_iff.mp hget).1

theorem Heap.get?_alloc_same (h : Heap) (payload : Int) :
    (h.alloc payload).2.get? h.objs.length = some (HeapObj.fresh payload) := by
  simp [Heap.alloc, Heap.get?]

theorem Heap.get?_alloc_lt (h : Heap) (payload : Int) (a : Addr) (ha : a < h.objs.length) :
    (h.alloc payload).2.get? a = h.get? a := by
  simp [Heap.alloc, Heap.get?, List.getElem?_append_left ha]

theorem Heap.emitEffect_get? (h : Heap) (tag : EffectTag) (a : Addr) :
    (h.emitEffect tag).get? a = h.get? a := rfl

theorem Heap.emitEffect_preserves_wf (h : Heap) (tag : EffectTag)
    (hwf : HeapWellFormed h) : HeapWellFormed (h.emitEffect tag) := hwf

theorem Heap.alloc_preserves_wf (h : Heap) (payload : Int)
    (hwf : HeapWellFormed h) : HeapWellFormed (h.alloc payload).2 := by
  intro a obj hget
  by_cases hlt : a < h.objs.length
  · rw [Heap.get?_alloc_lt h payload a hlt] at hget
    exact hwf a obj hget
  · have hlen : a < (h.alloc payload).2.objs.length :=
      Heap.get?_some_lt (h.alloc payload).2 a obj hget
    simp only [Heap.alloc, List.length_append, List.length_singleton] at hlen
    have hge : h.objs.length ≤ a := Nat.le_of_not_lt hlt
    have hle : a ≤ h.objs.length := Nat.le_of_lt_succ hlen
    have heq : a = h.objs.length := Nat.le_antisymm hle hge
    subst heq
    rw [Heap.get?_alloc_same] at hget
    cases hget
    exact HeapObj.fresh_wf payload

theorem Heap.rcDup_preserves_wf (h h' : Heap) (a : Addr)
    (hwf : HeapWellFormed h) (hdup : h.rcDup a = some h') : HeapWellFormed h' := by
  unfold Heap.rcDup at hdup
  cases hget : h.get? a with
  | none => rw [hget] at hdup; simp at hdup
  | some obj =>
      rw [hget] at hdup
      by_cases hlive : (obj.live && decide (obj.rc > 0)) = true
      · simp only [hlive, ↓reduceIte, Option.some.injEq] at hdup
        subst hdup
        have hwfObj := hwf a obj hget
        have ha : a < h.objs.length := Heap.get?_some_lt h a obj hget
        intro b obj' hb
        by_cases hab : a = b
        · subst hab
          rw [Heap.get?_set_same h a _ ha] at hb
          cases hb
          simp only [ObjWellFormed] at hwfObj ⊢
          constructor
          · omega
          · constructor
            · intro _; omega
            · intro _; exact ((Bool.and_eq_true _ _).mp hlive).1
        · rw [Heap.get?_set_ne h a b _ hab] at hb
          exact hwf b obj' hb
      · simp only [hlive, Bool.false_eq_true, ↓reduceIte] at hdup
        simp at hdup

theorem Heap.rcDrop_preserves_wf (h h' : Heap) (a : Addr)
    (hwf : HeapWellFormed h) (hdrop : h.rcDrop a = some h') : HeapWellFormed h' := by
  unfold Heap.rcDrop at hdrop
  cases hget : h.get? a with
  | none => rw [hget] at hdrop; simp at hdrop
  | some obj =>
      rw [hget] at hdrop
      by_cases hlive : (obj.live && decide (obj.rc > 0)) = true
      · simp only [hlive, ↓reduceIte, Option.some.injEq] at hdrop
        subst hdrop
        have hwfObj := hwf a obj hget
        have ha : a < h.objs.length := Heap.get?_some_lt h a obj hget
        have hpos : obj.rc > 0 := by
          have := (Bool.and_eq_true _ _).mp hlive
          exact of_decide_eq_true this.2
        intro b obj' hb
        by_cases hab : a = b
        · subst hab
          rw [Heap.get?_set_same h a _ ha] at hb
          cases hb
          simp only [ObjWellFormed, decide_eq_true_eq] at hwfObj ⊢
          exact ⟨by omega, trivial⟩
        · rw [Heap.get?_set_ne h a b _ hab] at hb
          exact hwf b obj' hb
      · simp only [hlive, Bool.false_eq_true, ↓reduceIte] at hdrop
        simp at hdrop

/-! ============================================================================
    Part 2: Surface Language AST, Free-Variable Analysis, Block Forms & Rewrite Gate
    ============================================================================ -/

-- Surface AST: expressions, statements, and blocks.
mutual
  /-- Surface expressions supporting records, blocks, conditionals, `for`, `loop`, and Perceus `alloc`. -/
  inductive Expr where
    | litInt (n : Int)
    | litBool (b : Bool)
    | unit
    | var (x : VarId)
    | add (e1 e2 : Expr)
    | sub (e1 e2 : Expr)
    | eq (e1 e2 : Expr)
    | lt (e1 e2 : Expr)
    | alloc (payload : Int)
    | effect (tag : EffectTag) (e : Expr)
    | recordLit (fields : List (FieldId × Expr))
    | fieldProj (e : Expr) (f : FieldId)
    | ifExpr (cond : Expr) (thn els : Block)
    | blockExpr (b : Block)
    | forExpr (iterVar : VarId) (count : Nat) (body : Block)
    | loopExpr (stateVar : VarId) (initExpr : Expr) (maxIters : Nat) (body : Block)
    deriving Repr

  /-- Statements inside a Zed block (default-local `x = e;`, dot-exposed `.f = e;`, effects, control flow). -/
  inductive Stmt where
    | localBind (x : VarId) (rhs : Expr)
    | dotField (f : FieldId) (rhs : Expr)
    | effectStmt (tag : EffectTag) (rhs : Expr)
    | breakIf (cond : Expr) (val : Expr)
    | returnIf (cond : Expr) (val : Expr)
    deriving Repr

  /-- A Zed block: sequence of statements plus optional bare trailing expression. -/
  inductive Block where
    | mk (stmts : List Stmt) (tail : Option Expr)
    deriving Repr
end

def Block.stmts : Block → List Stmt
  | .mk ss _ => ss

def Block.tail : Block → Option Expr
  | .mk _ t => t

/-- Four-form Zed block classification (`zed/selfhost/check/block_check/analyze_forms.zed`). -/
inductive BlockForm where
  | empty     -- No dot-exposed fields and no bare tail (`vUnit` / `E_EMPTY_BLOCK_VALUE`)
  | bare      -- Form 1: no dot-exposed fields, bare tail expression `some e`
  | exposed   -- Form 2: one or more dot-exposed `.f = e;` statements, `tail = none`
  | mixed     -- Invalid (`E_BLOCK_BARE_WITH_EXPOSED`): both dot-exposed fields and bare tail
  deriving DecidableEq, Repr

/-- Returns `true` iff any statement in `stmts` is a dot-exposed `.f = e;` binding. -/
def hasDotField : List Stmt → Bool
  | [] => false
  | .dotField _ _ :: _ => true
  | _ :: rest => hasDotField rest

/-- Classifies a Zed block into one of the four canonical block forms. -/
def classifyBlock (b : Block) : BlockForm :=
  match hasDotField b.stmts, b.tail with
  | false, none => .empty
  | false, some _ => .bare
  | true, none => .exposed
  | true, some _ => .mixed

-- Free variables of expressions, field lists, statements, statement sequences, and blocks.
mutual
  /-- Free variables of an expression. -/
  def freeVarsExpr : Expr → List VarId
    | .litInt _ => []
    | .litBool _ => []
    | .unit => []
    | .var x => [x]
    | .add e1 e2 => freeVarsExpr e1 ++ freeVarsExpr e2
    | .sub e1 e2 => freeVarsExpr e1 ++ freeVarsExpr e2
    | .eq e1 e2 => freeVarsExpr e1 ++ freeVarsExpr e2
    | .lt e1 e2 => freeVarsExpr e1 ++ freeVarsExpr e2
    | .alloc _ => []
    | .effect _ e => freeVarsExpr e
    | .recordLit fs => freeVarsFields fs
    | .fieldProj e _ => freeVarsExpr e
    | .ifExpr c t e => freeVarsExpr c ++ freeVarsBlock t ++ freeVarsBlock e
    | .blockExpr b => freeVarsBlock b
    | .forExpr iv _ body => (freeVarsBlock body).filter (fun y => y != iv)
    | .loopExpr sv init _ body =>
        freeVarsExpr init ++ (freeVarsBlock body).filter (fun y => y != sv)

  /-- Free variables of a record-literal field list. -/
  def freeVarsFields : List (FieldId × Expr) → List VarId
    | [] => []
    | (_, e) :: rest => freeVarsExpr e ++ freeVarsFields rest

  /-- Free variables of a statement sequence given the free variables of the trailing expression. -/
  def freeVarsStmts (tailFv : List VarId) : List Stmt → List VarId
    | [] => tailFv
    | .localBind x rhs :: rest =>
        freeVarsExpr rhs ++ (freeVarsStmts tailFv rest).filter (fun y => y != x)
    | .dotField f rhs :: rest =>
        freeVarsExpr rhs ++ (freeVarsStmts tailFv rest).filter (fun y => y != f)
    | .effectStmt _ rhs :: rest =>
        freeVarsExpr rhs ++ freeVarsStmts tailFv rest
    | .breakIf c v :: rest =>
        freeVarsExpr c ++ freeVarsExpr v ++ freeVarsStmts tailFv rest
    | .returnIf c v :: rest =>
        freeVarsExpr c ++ freeVarsExpr v ++ freeVarsStmts tailFv rest

  /-- Free variables of a block. -/
  def freeVarsBlock : Block → List VarId
    | .mk ss none => freeVarsStmts [] ss
    | .mk ss (some t) => freeVarsStmts (freeVarsExpr t) ss
end

-- Checks whether an expression/statement/block contains any `breakIf` or `returnIf` control flow.
mutual
  /-- Returns `true` iff `e` contains any `breakIf` or `returnIf` control-flow statement. -/
  def exprHasControlFlow : Expr → Bool
    | .litInt _ => false
    | .litBool _ => false
    | .unit => false
    | .var _ => false
    | .add e1 e2 => exprHasControlFlow e1 || exprHasControlFlow e2
    | .sub e1 e2 => exprHasControlFlow e1 || exprHasControlFlow e2
    | .eq e1 e2 => exprHasControlFlow e1 || exprHasControlFlow e2
    | .lt e1 e2 => exprHasControlFlow e1 || exprHasControlFlow e2
    | .alloc _ => false
    | .effect _ e => exprHasControlFlow e
    | .recordLit fs => fieldsHaveControlFlow fs
    | .fieldProj e _ => exprHasControlFlow e
    | .ifExpr c t e => exprHasControlFlow c || blockHasControlFlow t || blockHasControlFlow e
    | .blockExpr b => blockHasControlFlow b
    | .forExpr _ _ body => blockHasControlFlow body
    | .loopExpr _ init _ body => exprHasControlFlow init || blockHasControlFlow body

  /-- Returns `true` iff any field expression in `fs` contains control flow. -/
  def fieldsHaveControlFlow : List (FieldId × Expr) → Bool
    | [] => false
    | (_, e) :: rest => exprHasControlFlow e || fieldsHaveControlFlow rest

  /-- Returns `true` iff statement `s` is or contains control flow. -/
  def stmtHasControlFlow : Stmt → Bool
    | .localBind _ rhs => exprHasControlFlow rhs
    | .dotField _ rhs => exprHasControlFlow rhs
    | .effectStmt _ rhs => exprHasControlFlow rhs
    | .breakIf _ _ => true
    | .returnIf _ _ => true

  /-- Returns `true` iff any statement in `ss` has control flow. -/
  def stmtsHaveControlFlow : List Stmt → Bool
    | [] => false
    | s :: rest => stmtHasControlFlow s || stmtsHaveControlFlow rest

  /-- Returns `true` iff block `b` contains control flow. -/
  def blockHasControlFlow : Block → Bool
    | .mk ss none => stmtsHaveControlFlow ss
    | .mk ss (some t) => stmtsHaveControlFlow ss || exprHasControlFlow t
end

/-- Shadowing safety check for `{ f1: e1, ..., fk: ek }` -> `.f1 = e1; ...; .fk = ek;`:
    returns `true` iff no earlier field name `fi` occurs free in any later field expression `ej` (`i < j`). -/
def noFieldShadowing : List (FieldId × Expr) → Bool
  | [] => true
  | (f, _) :: rest => !(freeVarsFields rest).contains f && noFieldShadowing rest

/-- Complete soundness gate for rewriting a block's trailing record literal into dot-field statements.
    Mirrors Zed's `W_BLOCK_RECORD_DOT` diagnostic / autofix preconditions:
      1. Trailing expression is a record literal `{ f1: e1, ... }`.
      2. Field list is non-empty (prevents `E_EMPTY_BLOCK_VALUE`).
      3. Prefix statements contain no existing dot-field bindings (prevents `E_BLOCK_BARE_WITH_EXPOSED`).
      4. Field names are pairwise distinct (prevents `E_DUPLICATE_DEF`).
      5. No earlier field name shadows a free variable in a later field expression (`noFieldShadowing`).
      6. No field expression contains unguarded `break`/`return` control flow. -/
def canRewriteBlockRecordToDot (b : Block) : Bool :=
  match b with
  | .mk ss (some (.recordLit fs)) =>
      !(fs.isEmpty) &&
      !(hasDotField ss) &&
      fieldsDistinct fs &&
      noFieldShadowing fs &&
      !(fieldsHaveControlFlow fs)
  | _ => false

/-- Converts record literal fields `[(f1, e1), ..., (fk, ek)]` into dot-field statements
    `[.dotField f1 e1, ..., .dotField fk ek]`. -/
def fieldsToDotStmts : List (FieldId × Expr) → List Stmt
  | [] => []
  | (f, e) :: rest => .dotField f e :: fieldsToDotStmts rest

/-- Sound block-level rewrite: replaces a verified trailing record literal with dot-field statements. -/
def rewriteBlockRecordToDot (b : Block) : Block :=
  if canRewriteBlockRecordToDot b then
    match b with
    | .mk ss (some (.recordLit fs)) => .mk (ss ++ fieldsToDotStmts fs) none
    | _ => b
  else b

theorem hasDotField_append (s1 s2 : List Stmt) :
    hasDotField (s1 ++ s2) = (hasDotField s1 || hasDotField s2) := by
  induction s1 with
  | nil => simp [hasDotField]
  | cons hd tl ih =>
      cases hd <;> simp [hasDotField, ih]

theorem hasDotField_fieldsToDotStmts_of_nonempty (fs : List (FieldId × Expr))
    (hne : fs.isEmpty = false) :
    hasDotField (fieldsToDotStmts fs) = true := by
  cases fs with
  | nil => simp at hne
  | cons p rest =>
      cases p
      simp [fieldsToDotStmts, hasDotField]

/-- Soundness of block-form transition: any eligible block transitions cleanly from
    Form 1 (`bare`) to Form 2 (`exposed`), never producing `empty` or `mixed`. -/
theorem rewriteBlockRecordToDot_form (b : Block)
    (hok : canRewriteBlockRecordToDot b = true) :
    classifyBlock b = .bare ∧ classifyBlock (rewriteBlockRecordToDot b) = .exposed := by
  cases b with
  | mk ss tail =>
      cases tail with
      | none => simp [canRewriteBlockRecordToDot] at hok
      | some t =>
          cases t with
          | recordLit fs =>
              simp only [canRewriteBlockRecordToDot, Bool.and_eq_true, Bool.not_eq_true'] at hok
              rcases hok with ⟨⟨⟨⟨hne, hnodot⟩, _hdist⟩, _hnoshad⟩, _hnocf⟩
              constructor
              · simp [classifyBlock, Block.stmts, Block.tail, hnodot]
              · have hrew : rewriteBlockRecordToDot (.mk ss (some (.recordLit fs))) =
                    .mk (ss ++ fieldsToDotStmts fs) none := by
                  simp [rewriteBlockRecordToDot, canRewriteBlockRecordToDot,
                        hne, hnodot, _hdist, _hnoshad, _hnocf]
                rw [hrew]
                simp [classifyBlock, Block.stmts, Block.tail, hasDotField_append,
                      hnodot, hasDotField_fieldsToDotStmts_of_nonempty fs hne]
          | litInt _ | litBool _ | unit | var _ | add _ _ | sub _ _ | eq _ _ | lt _ _
          | alloc _ | effect _ _ | fieldProj _ _ | ifExpr _ _ _ | blockExpr _
          | forExpr _ _ _ | loopExpr _ _ _ _ =>
              simp [canRewriteBlockRecordToDot] at hok

/-! ============================================================================
    Part 3: Inductive Operational Semantics & Environment-Agreement Theorem
    ============================================================================ -/

/-- Evaluation outcome: normal value, early `break`, early `return`, or dynamic error. -/
inductive EvalOutcome where
  | val (v : Val)
  | brk (v : Val)
  | ret (v : Val)
  | err
  deriving DecidableEq, Repr

/-- Outcome of evaluating a record-literal field list. -/
inductive FieldsOutcome where
  | ok (vals : List (FieldId × Val)) (h : Heap)
  | exit (out : EvalOutcome) (h : Heap)
  deriving DecidableEq, Repr

/-- Outcome of executing a statement list inside a block. -/
inductive StmtsOutcome where
  | ok (env : Env) (exposed : List (FieldId × Val)) (h : Heap)
  | exit (out : EvalOutcome) (h : Heap)
  deriving DecidableEq, Repr

/-- Executes a bounded `for iterVar in idx..(idx + remaining)` loop, collecting each iteration's
    value into an indexed record (or exiting early on `break` / `return`). -/
def runForLoop (iterVar : VarId) (evalBody : Env → Heap → EvalOutcome × Heap)
    (idx : Nat) : Nat → Env → Heap → List (FieldId × Val) → EvalOutcome × Heap
  | 0, _, h, acc => (.val (.vRec acc), h)
  | n + 1, env, h, acc =>
      match evalBody (env.bind iterVar (.vInt (Int.ofNat idx))) h with
      | (.val v, h') => runForLoop iterVar evalBody (idx + 1) n env h' (acc ++ [(idx, v)])
      | (.brk v, h') => (.val v, h')
      | (.ret v, h') => (.ret v, h')
      | (.err, h') => (.err, h')

/-- Executes a bounded `loop { initial stateVar = stateVal; body }` expression up to `itersLeft`
    iterations, carrying `stateVal` across iterations and exiting on `break` / `return`. -/
def runLoopIter (stateVar : VarId) (evalBody : Env → Heap → EvalOutcome × Heap) :
    Nat → Val → Env → Heap → EvalOutcome × Heap
  | 0, stateVal, _, h => (.val stateVal, h)
  | n + 1, stateVal, env, h =>
      match evalBody (env.bind stateVar stateVal) h with
      | (.val nextVal, h') => runLoopIter stateVar evalBody n nextVal env h'
      | (.brk v, h') => (.val v, h')
      | (.ret v, h') => (.ret v, h')
      | (.err, h') => (.err, h')

theorem runForLoop_congr (iterVar : VarId)
    (f1 f2 : Env → Heap → EvalOutcome × Heap)
    (idx n : Nat) (env1 env2 : Env) (h : Heap) (acc : List (FieldId × Val))
    (hagree : ∀ k hCur,
      f1 (env1.bind iterVar (.vInt (Int.ofNat k))) hCur =
      f2 (env2.bind iterVar (.vInt (Int.ofNat k))) hCur) :
    runForLoop iterVar f1 idx n env1 h acc = runForLoop iterVar f2 idx n env2 h acc := by
  induction n generalizing idx h acc with
  | zero => rfl
  | succ m ih =>
      simp only [runForLoop]
      rw [hagree idx h]
      cases f2 (env2.bind iterVar (.vInt (Int.ofNat idx))) h with
      | mk out h' =>
          cases out with
          | val v => exact ih (idx + 1) h' (acc ++ [(idx, v)])
          | brk v => rfl
          | ret v => rfl
          | err => rfl

theorem runLoopIter_congr (stateVar : VarId)
    (f1 f2 : Env → Heap → EvalOutcome × Heap)
    (n : Nat) (sv : Val) (env1 env2 : Env) (h : Heap)
    (hagree : ∀ v hCur, f1 (env1.bind stateVar v) hCur = f2 (env2.bind stateVar v) hCur) :
    runLoopIter stateVar f1 n sv env1 h = runLoopIter stateVar f2 n sv env2 h := by
  induction n generalizing sv h with
  | zero => rfl
  | succ m ih =>
      simp only [runLoopIter]
      rw [hagree sv h]
      cases f2 (env2.bind stateVar sv) h with
      | mk out h' =>
          cases out with
          | val nextVal => exact ih nextVal h'
          | brk v => rfl
          | ret v => rfl
          | err => rfl

-- Total structural big-step operational semantics for expressions, fields, statements, and blocks.
mutual
  /-- Evaluates an expression `e` in lexical environment `env` and Perceus heap `h`. -/
  def evalExpr (env : Env) (h : Heap) : Expr → EvalOutcome × Heap
    | .litInt n => (.val (.vInt n), h)
    | .litBool b => (.val (.vBool b), h)
    | .unit => (.val .vUnit, h)
    | .var x =>
        match env.lookup x with
        | some v => (.val v, h)
        | none => (.err, h)
    | .add e1 e2 =>
        match evalExpr env h e1 with
        | (.val (.vInt n1), h1) =>
            match evalExpr env h1 e2 with
            | (.val (.vInt n2), h2) => (.val (.vInt (n1 + n2)), h2)
            | (.val _, h2) => (.err, h2)
            | (out, h2) => (out, h2)
        | (.val _, h1) => (.err, h1)
        | (out, h1) => (out, h1)
    | .sub e1 e2 =>
        match evalExpr env h e1 with
        | (.val (.vInt n1), h1) =>
            match evalExpr env h1 e2 with
            | (.val (.vInt n2), h2) => (.val (.vInt (n1 - n2)), h2)
            | (.val _, h2) => (.err, h2)
            | (out, h2) => (out, h2)
        | (.val _, h1) => (.err, h1)
        | (out, h1) => (out, h1)
    | .eq e1 e2 =>
        match evalExpr env h e1 with
        | (.val v1, h1) =>
            match evalExpr env h1 e2 with
            | (.val v2, h2) => (.val (.vBool (decide (v1 = v2))), h2)
            | (out, h2) => (out, h2)
        | (out, h1) => (out, h1)
    | .lt e1 e2 =>
        match evalExpr env h e1 with
        | (.val (.vInt n1), h1) =>
            match evalExpr env h1 e2 with
            | (.val (.vInt n2), h2) => (.val (.vBool (decide (n1 < n2))), h2)
            | (.val _, h2) => (.err, h2)
            | (out, h2) => (out, h2)
        | (.val _, h1) => (.err, h1)
        | (out, h1) => (out, h1)
    | .alloc payload =>
        let (a, h') := h.alloc payload
        (.val (.vPtr a), h')
    | .effect tag e =>
        evalExpr env (h.emitEffect tag) e
    | .recordLit fs =>
        match evalFields env h fs with
        | .ok vs h' => (.val (.vRec vs), h')
        | .exit out h' => (out, h')
    | .fieldProj e f =>
        match evalExpr env h e with
        | (.val (.vRec fs), h1) =>
            match recLookup fs f with
            | some v => (.val v, h1)
            | none => (.err, h1)
        | (.val _, h1) => (.err, h1)
        | (out, h1) => (out, h1)
    | .ifExpr cond thn els =>
        match evalExpr env h cond with
        | (.val (.vBool true), h1) => evalBlock env h1 thn
        | (.val (.vBool false), h1) => evalBlock env h1 els
        | (.val _, h1) => (.err, h1)
        | (out, h1) => (out, h1)
    | .blockExpr b => evalBlock env h b
    | .forExpr iv count body =>
        runForLoop iv (fun eCur hCur => evalBlock eCur hCur body) 0 count env h []
    | .loopExpr sv init maxIters body =>
        match evalExpr env h init with
        | (.val v0, h1) =>
            runLoopIter sv (fun eCur hCur => evalBlock eCur hCur body) maxIters v0 env h1
        | (out, h1) => (out, h1)
  termination_by e => sizeOf e

  /-- Evaluates record-literal fields left-to-right in a fixed lexical environment `env`. -/
  def evalFields (env : Env) (h : Heap) : List (FieldId × Expr) → FieldsOutcome
    | [] => .ok [] h
    | (f, e) :: rest =>
        match evalExpr env h e with
        | (.val v, h1) =>
            match evalFields env h1 rest with
            | .ok vs h2 => .ok ((f, v) :: vs) h2
            | .exit out h2 => .exit out h2
        | (out, h1) => .exit out h1
  termination_by fs => sizeOf fs

  /-- Executes block statements left-to-right, updating lexical scope and exposed dot fields. -/
  def evalStmts (env : Env) (exposed : List (FieldId × Val)) (h : Heap) :
      List Stmt → StmtsOutcome
    | [] => .ok env exposed h
    | .localBind x rhs :: rest =>
        match evalExpr env h rhs with
        | (.val v, h1) => evalStmts (env.bind x v) exposed h1 rest
        | (out, h1) => .exit out h1
    | .dotField f rhs :: rest =>
        match evalExpr env h rhs with
        | (.val v, h1) => evalStmts (env.bind f v) (exposed ++ [(f, v)]) h1 rest
        | (out, h1) => .exit out h1
    | .effectStmt tag rhs :: rest =>
        match evalExpr env h rhs with
        | (.val _, h1) => evalStmts env exposed (h1.emitEffect tag) rest
        | (out, h1) => .exit out h1
    | .breakIf cond val :: rest =>
        match evalExpr env h cond with
        | (.val (.vBool true), h1) =>
            match evalExpr env h1 val with
            | (.val v, h2) => .exit (.brk v) h2
            | (out, h2) => .exit out h2
        | (.val (.vBool false), h1) => evalStmts env exposed h1 rest
        | (.val _, h1) => .exit .err h1
        | (out, h1) => .exit out h1
    | .returnIf cond val :: rest =>
        match evalExpr env h cond with
        | (.val (.vBool true), h1) =>
            match evalExpr env h1 val with
            | (.val v, h2) => .exit (.ret v) h2
            | (out, h2) => .exit out h2
        | (.val (.vBool false), h1) => evalStmts env exposed h1 rest
        | (.val _, h1) => .exit .err h1
        | (out, h1) => .exit out h1
  termination_by ss => sizeOf ss

  /-- Evaluates a Zed block (Form 0 empty, Form 1 bare tail, or Form 2 dot-exposed record). -/
  def evalBlock (env : Env) (h : Heap) : Block → EvalOutcome × Heap
    | .mk ss tail =>
        match evalStmts env [] h ss with
        | .exit out h1 => (out, h1)
        | .ok env1 exposed h1 =>
            match tail with
            | some t => evalExpr env1 h1 t
            | none =>
                if exposed.isEmpty then (.val .vUnit, h1)
                else (.val (.vRec exposed), h1)
  termination_by b => sizeOf b
end

theorem evalBlock_eq (env : Env) (h : Heap) (ss : List Stmt) (tail : Option Expr) :
    evalBlock env h (.mk ss tail) =
      match evalStmts env [] h ss with
      | .exit out h1 => (out, h1)
      | .ok env1 exposed h1 =>
          match tail with
          | some t => evalExpr env1 h1 t
          | none =>
              if exposed.isEmpty then (.val .vUnit, h1)
              else (.val (.vRec exposed), h1) := by
  rw [evalBlock]

/-- Sequential composition of statement execution across `s1 ++ s2`. -/
theorem evalStmts_append (env : Env) (exposed : List (FieldId × Val)) (h : Heap)
    (s1 s2 : List Stmt) :
    evalStmts env exposed h (s1 ++ s2) =
      match evalStmts env exposed h s1 with
      | .ok env1 exp1 h1 => evalStmts env1 exp1 h1 s2
      | .exit out h1 => .exit out h1 := by
  induction s1 generalizing env exposed h with
  | nil => simp [evalStmts]
  | cons s rest ih =>
      cases s with
      | localBind x rhs =>
          simp only [List.cons_append, evalStmts]
          cases evalExpr env h rhs with
          | mk out h1 =>
              cases out with
              | val v => exact ih (env.bind x v) exposed h1
              | brk _ | ret _ | err => rfl
      | dotField f rhs =>
          simp only [List.cons_append, evalStmts]
          cases evalExpr env h rhs with
          | mk out h1 =>
              cases out with
              | val v => exact ih (env.bind f v) (exposed ++ [(f, v)]) h1
              | brk _ | ret _ | err => rfl
      | effectStmt tag rhs =>
          simp only [List.cons_append, evalStmts]
          cases evalExpr env h rhs with
          | mk out h1 =>
              cases out with
              | val _ => exact ih env exposed (h1.emitEffect tag)
              | brk _ | ret _ | err => rfl
      | breakIf cond val =>
          simp only [List.cons_append, evalStmts]
          cases evalExpr env h cond with
          | mk out h1 =>
              cases out with
              | val v =>
                  cases v with
                  | vBool b =>
                      cases b with
                      | true =>
                          dsimp only
                          cases evalExpr env h1 val with
                          | mk out2 h2 =>
                              cases out2 <;> rfl
                      | false => exact ih env exposed h1
                  | vInt _ | vPtr _ | vRec _ | vUnit => rfl
              | brk _ | ret _ | err => rfl
      | returnIf cond val =>
          simp only [List.cons_append, evalStmts]
          cases evalExpr env h cond with
          | mk out h1 =>
              cases out with
              | val v =>
                  cases v with
                  | vBool b =>
                      cases b with
                      | true =>
                          dsimp only
                          cases evalExpr env h1 val with
                          | mk out2 h2 =>
                              cases out2 <;> rfl
                      | false => exact ih env exposed h1
                  | vInt _ | vPtr _ | vRec _ | vUnit => rfl
              | brk _ | ret _ | err => rfl

/-- Executing a statement list with no `.dotField` statements leaves `exposed` unchanged. -/
theorem evalStmts_noDotField_exposed_eq (env : Env) (exposed : List (FieldId × Val)) (h : Heap)
    (ss : List Stmt) (hnodot : hasDotField ss = false)
    {env1 : Env} {exp1 : List (FieldId × Val)} {h1 : Heap}
    (heval : evalStmts env exposed h ss = .ok env1 exp1 h1) :
    exp1 = exposed := by
  induction ss generalizing env exposed h with
  | nil =>
      simp only [evalStmts, StmtsOutcome.ok.injEq] at heval
      exact heval.2.1.symm
  | cons s rest ih =>
      cases s with
      | dotField f rhs =>
          simp [hasDotField] at hnodot
      | localBind x rhs =>
          simp only [hasDotField] at hnodot
          simp only [evalStmts] at heval
          cases hres : evalExpr env h rhs with
          | mk out h' =>
              rw [hres] at heval
              cases out with
              | val v => exact ih (env.bind x v) exposed h' hnodot heval
              | brk _ | ret _ | err => simp at heval
      | effectStmt tag rhs =>
          simp only [hasDotField] at hnodot
          simp only [evalStmts] at heval
          cases hres : evalExpr env h rhs with
          | mk out h' =>
              rw [hres] at heval
              cases out with
              | val _ => exact ih env exposed (h'.emitEffect tag) hnodot heval
              | brk _ | ret _ | err => simp at heval
      | breakIf cond val =>
          simp only [hasDotField] at hnodot
          simp only [evalStmts] at heval
          cases hres : evalExpr env h cond with
          | mk out h' =>
              rw [hres] at heval
              cases out with
              | val v =>
                  cases v with
                  | vBool b =>
                      cases b with
                      | true =>
                          dsimp only at heval
                          cases hval : evalExpr env h' val with
                          | mk out2 h2 =>
                              rw [hval] at heval
                              cases out2 <;> simp at heval
                      | false => exact ih env exposed h' hnodot heval
                  | vInt _ | vPtr _ | vRec _ | vUnit => simp at heval
              | brk _ | ret _ | err => simp at heval
      | returnIf cond val =>
          simp only [hasDotField] at hnodot
          simp only [evalStmts] at heval
          cases hres : evalExpr env h cond with
          | mk out h' =>
              rw [hres] at heval
              cases out with
              | val v =>
                  cases v with
                  | vBool b =>
                      cases b with
                      | true =>
                          dsimp only at heval
                          cases hval : evalExpr env h' val with
                          | mk out2 h2 =>
                              rw [hval] at heval
                              cases out2 <;> simp at heval
                      | false => exact ih env exposed h' hnodot heval
                  | vInt _ | vPtr _ | vRec _ | vUnit => simp at heval
              | brk _ | ret _ | err => simp at heval

-- Inductive Environment-Agreement Theorem: evaluation depends solely on free-variable bindings.
mutual
  /-- If `env1` and `env2` agree on `freeVarsExpr e`, then `evalExpr env1 h e = evalExpr env2 h e`. -/
  theorem evalExpr_env_agree :
      ∀ (e : Expr) (env1 env2 : Env) (h : Heap),
        Env.AgreeOn (freeVarsExpr e) env1 env2 →
        evalExpr env1 h e = evalExpr env2 h e
    | .litInt _, _, _, _, _ => by simp [evalExpr]
    | .litBool _, _, _, _, _ => by simp [evalExpr]
    | .unit, _, _, _, _ => by simp [evalExpr]
    | .var x, env1, env2, h, hag => by
        simp only [evalExpr]
        have hx : env1.lookup x = env2.lookup x := hag x (by simp [freeVarsExpr])
        rw [hx]
    | .add e1 e2, env1, env2, h, hag => by
        simp only [freeVarsExpr] at hag
        simp only [evalExpr]
        rw [evalExpr_env_agree e1 env1 env2 h (Env.agreeOn_append_left hag)]
        cases evalExpr env2 h e1 with
        | mk out h1 =>
            cases out with
            | val v =>
                cases v with
                | vInt n1 =>
                    dsimp only
                    rw [evalExpr_env_agree e2 env1 env2 h1 (Env.agreeOn_append_right hag)]
                | vBool _ | vPtr _ | vRec _ | vUnit => rfl
            | brk _ | ret _ | err => rfl
    | .sub e1 e2, env1, env2, h, hag => by
        simp only [freeVarsExpr] at hag
        simp only [evalExpr]
        rw [evalExpr_env_agree e1 env1 env2 h (Env.agreeOn_append_left hag)]
        cases evalExpr env2 h e1 with
        | mk out h1 =>
            cases out with
            | val v =>
                cases v with
                | vInt n1 =>
                    dsimp only
                    rw [evalExpr_env_agree e2 env1 env2 h1 (Env.agreeOn_append_right hag)]
                | vBool _ | vPtr _ | vRec _ | vUnit => rfl
            | brk _ | ret _ | err => rfl
    | .eq e1 e2, env1, env2, h, hag => by
        simp only [freeVarsExpr] at hag
        simp only [evalExpr]
        rw [evalExpr_env_agree e1 env1 env2 h (Env.agreeOn_append_left hag)]
        cases evalExpr env2 h e1 with
        | mk out h1 =>
            cases out with
            | val v1 =>
                dsimp only
                rw [evalExpr_env_agree e2 env1 env2 h1 (Env.agreeOn_append_right hag)]
            | brk _ | ret _ | err => rfl
    | .lt e1 e2, env1, env2, h, hag => by
        simp only [freeVarsExpr] at hag
        simp only [evalExpr]
        rw [evalExpr_env_agree e1 env1 env2 h (Env.agreeOn_append_left hag)]
        cases evalExpr env2 h e1 with
        | mk out h1 =>
            cases out with
            | val v =>
                cases v with
                | vInt n1 =>
                    dsimp only
                    rw [evalExpr_env_agree e2 env1 env2 h1 (Env.agreeOn_append_right hag)]
                | vBool _ | vPtr _ | vRec _ | vUnit => rfl
            | brk _ | ret _ | err => rfl
    | .alloc _, _, _, _, _ => by simp [evalExpr]
    | .effect tag e, env1, env2, h, hag => by
        simp only [freeVarsExpr] at hag
        simp only [evalExpr]
        exact evalExpr_env_agree e env1 env2 (h.emitEffect tag) hag
    | .recordLit fs, env1, env2, h, hag => by
        simp only [freeVarsExpr] at hag
        simp only [evalExpr]
        rw [evalFields_env_agree fs env1 env2 h hag]
    | .fieldProj e f, env1, env2, h, hag => by
        simp only [freeVarsExpr] at hag
        simp only [evalExpr]
        rw [evalExpr_env_agree e env1 env2 h hag]
    | .ifExpr cond thn els, env1, env2, h, hag => by
        simp only [freeVarsExpr] at hag
        have hagC : Env.AgreeOn (freeVarsExpr cond) env1 env2 :=
          Env.agreeOn_append_left (Env.agreeOn_append_left hag)
        have hagT : Env.AgreeOn (freeVarsBlock thn) env1 env2 :=
          Env.agreeOn_append_right (Env.agreeOn_append_left hag)
        have hagE : Env.AgreeOn (freeVarsBlock els) env1 env2 :=
          Env.agreeOn_append_right hag
        simp only [evalExpr]
        rw [evalExpr_env_agree cond env1 env2 h hagC]
        cases evalExpr env2 h cond with
        | mk out h1 =>
            cases out with
            | val v =>
                cases v with
                | vBool b =>
                    cases b with
                    | true => exact evalBlock_env_agree thn env1 env2 h1 hagT
                    | false => exact evalBlock_env_agree els env1 env2 h1 hagE
                | vInt _ | vPtr _ | vRec _ | vUnit => rfl
            | brk _ | ret _ | err => rfl
    | .blockExpr b, env1, env2, h, hag => by
        simp only [freeVarsExpr] at hag
        simp only [evalExpr]
        exact evalBlock_env_agree b env1 env2 h hag
    | .forExpr iv count body, env1, env2, h, hag => by
        simp only [freeVarsExpr] at hag
        simp only [evalExpr]
        apply runForLoop_congr
        intro k hCur
        exact evalBlock_env_agree body (env1.bind iv (.vInt (Int.ofNat k)))
          (env2.bind iv (.vInt (Int.ofNat k))) hCur (Env.agreeOn_bind_same iv _ hag)
    | .loopExpr sv init maxIters body, env1, env2, h, hag => by
        simp only [freeVarsExpr] at hag
        simp only [evalExpr]
        rw [evalExpr_env_agree init env1 env2 h (Env.agreeOn_append_left hag)]
        cases evalExpr env2 h init with
        | mk out h1 =>
            cases out with
            | val v0 =>
                apply runLoopIter_congr
                intro v hCur
                exact evalBlock_env_agree body (env1.bind sv v) (env2.bind sv v) hCur
                  (Env.agreeOn_bind_same sv v (Env.agreeOn_append_right hag))
            | brk _ | ret _ | err => rfl
  termination_by e _ _ _ _ => sizeOf e

  /-- Environment agreement for record-literal field evaluation. -/
  theorem evalFields_env_agree :
      ∀ (fs : List (FieldId × Expr)) (env1 env2 : Env) (h : Heap),
        Env.AgreeOn (freeVarsFields fs) env1 env2 →
        evalFields env1 h fs = evalFields env2 h fs
    | [], _, _, _, _ => by simp [evalFields]
    | (f, e) :: rest, env1, env2, h, hag => by
        simp only [freeVarsFields] at hag
        simp only [evalFields]
        rw [evalExpr_env_agree e env1 env2 h (Env.agreeOn_append_left hag)]
        cases evalExpr env2 h e with
        | mk out h1 =>
            cases out with
            | val v =>
                dsimp only
                rw [evalFields_env_agree rest env1 env2 h1 (Env.agreeOn_append_right hag)]
            | brk _ | ret _ | err => rfl
  termination_by fs _ _ _ _ => sizeOf fs

  /-- Environment agreement for block evaluation. -/
  theorem evalBlock_env_agree :
      ∀ (b : Block) (env1 env2 : Env) (h : Heap),
        Env.AgreeOn (freeVarsBlock b) env1 env2 →
        evalBlock env1 h b = evalBlock env2 h b
    | .mk ss none, env1, env2, h, hag => by
        simp only [freeVarsBlock] at hag
        simp only [evalBlock_eq]
        exact evalBlockTail_env_agree ss none env1 env2 [] h hag
    | .mk ss (some t), env1, env2, h, hag => by
        simp only [freeVarsBlock] at hag
        simp only [evalBlock_eq]
        exact evalBlockTail_env_agree ss (some t) env1 env2 [] h hag
  termination_by b _ _ _ _ => sizeOf b

  /-- Helper: environment agreement for executing `ss` followed by optional `tail`. -/
  theorem evalBlockTail_env_agree :
      ∀ (ss : List Stmt) (tail : Option Expr) (env1 env2 : Env)
        (exposed : List (FieldId × Val)) (h : Heap),
        Env.AgreeOn (freeVarsStmts (match tail with | none => [] | some t => freeVarsExpr t) ss)
          env1 env2 →
        (match evalStmts env1 exposed h ss with
         | .exit out h1 => (out, h1)
         | .ok env1' exp1 h1 =>
             match tail with
             | some t => evalExpr env1' h1 t
             | none => if exp1.isEmpty then (.val .vUnit, h1) else (.val (.vRec exp1), h1)) =
        (match evalStmts env2 exposed h ss with
         | .exit out h1 => (out, h1)
         | .ok env2' exp2 h1 =>
             match tail with
             | some t => evalExpr env2' h1 t
             | none => if exp2.isEmpty then (.val .vUnit, h1) else (.val (.vRec exp2), h1))
    | [], none, _, _, _, _, _ => by simp [evalStmts]
    | [], some t, env1, env2, _, h, hag => by
        simp only [freeVarsStmts] at hag
        simp only [evalStmts]
        exact evalExpr_env_agree t env1 env2 h hag
    | .localBind x rhs :: rest, tail, env1, env2, exposed, h, hag => by
        simp only [freeVarsStmts] at hag
        simp only [evalStmts]
        rw [evalExpr_env_agree rhs env1 env2 h (Env.agreeOn_append_left hag)]
        cases evalExpr env2 h rhs with
        | mk out h1 =>
            cases out with
            | val v =>
                exact evalBlockTail_env_agree rest tail (env1.bind x v) (env2.bind x v) exposed h1
                  (Env.agreeOn_bind_same x v (Env.agreeOn_append_right hag))
            | brk _ | ret _ | err => rfl
    | .dotField f rhs :: rest, tail, env1, env2, exposed, h, hag => by
        simp only [freeVarsStmts] at hag
        simp only [evalStmts]
        rw [evalExpr_env_agree rhs env1 env2 h (Env.agreeOn_append_left hag)]
        cases evalExpr env2 h rhs with
        | mk out h1 =>
            cases out with
            | val v =>
                exact evalBlockTail_env_agree rest tail (env1.bind f v) (env2.bind f v)
                  (exposed ++ [(f, v)]) h1
                  (Env.agreeOn_bind_same f v (Env.agreeOn_append_right hag))
            | brk _ | ret _ | err => rfl
    | .effectStmt tag rhs :: rest, tail, env1, env2, exposed, h, hag => by
        simp only [freeVarsStmts] at hag
        simp only [evalStmts]
        rw [evalExpr_env_agree rhs env1 env2 h (Env.agreeOn_append_left hag)]
        cases evalExpr env2 h rhs with
        | mk out h1 =>
            cases out with
            | val _ =>
                exact evalBlockTail_env_agree rest tail env1 env2 exposed (h1.emitEffect tag)
                  (Env.agreeOn_append_right hag)
            | brk _ | ret _ | err => rfl
    | .breakIf cond val :: rest, tail, env1, env2, exposed, h, hag => by
        simp only [freeVarsStmts] at hag
        have hagC : Env.AgreeOn (freeVarsExpr cond) env1 env2 :=
          Env.agreeOn_append_left (Env.agreeOn_append_left hag)
        have hagV : Env.AgreeOn (freeVarsExpr val) env1 env2 :=
          Env.agreeOn_append_right (Env.agreeOn_append_left hag)
        have hagR := Env.agreeOn_append_right hag
        simp only [evalStmts]
        rw [evalExpr_env_agree cond env1 env2 h hagC]
        cases evalExpr env2 h cond with
        | mk out h1 =>
            cases out with
            | val v =>
                cases v with
                | vBool b =>
                    cases b with
                    | true =>
                        dsimp only
                        rw [evalExpr_env_agree val env1 env2 h1 hagV]
                    | false => exact evalBlockTail_env_agree rest tail env1 env2 exposed h1 hagR
                | vInt _ | vPtr _ | vRec _ | vUnit => rfl
            | brk _ | ret _ | err => rfl
    | .returnIf cond val :: rest, tail, env1, env2, exposed, h, hag => by
        simp only [freeVarsStmts] at hag
        have hagC : Env.AgreeOn (freeVarsExpr cond) env1 env2 :=
          Env.agreeOn_append_left (Env.agreeOn_append_left hag)
        have hagV : Env.AgreeOn (freeVarsExpr val) env1 env2 :=
          Env.agreeOn_append_right (Env.agreeOn_append_left hag)
        have hagR := Env.agreeOn_append_right hag
        simp only [evalStmts]
        rw [evalExpr_env_agree cond env1 env2 h hagC]
        cases evalExpr env2 h cond with
        | mk out h1 =>
            cases out with
            | val v =>
                cases v with
                | vBool b =>
                    cases b with
                    | true =>
                        dsimp only
                        rw [evalExpr_env_agree val env1 env2 h1 hagV]
                    | false => exact evalBlockTail_env_agree rest tail env1 env2 exposed h1 hagR
                | vInt _ | vPtr _ | vRec _ | vUnit => rfl
            | brk _ | ret _ | err => rfl
  termination_by ss tail _ _ _ _ _ => sizeOf ss + sizeOf tail
end

/-! ============================================================================
    Part 4: Semantic Equivalence Theorems: Block, `for`, `loop`, `if` & Traces
    ============================================================================ -/

/-- Exact length preservation: successful `evalFields` produces one value per field. -/
theorem evalFields_ok_length (env : Env) (h : Heap) (fs : List (FieldId × Expr))
    {vs : List (FieldId × Val)} {h' : Heap}
    (hok : evalFields env h fs = .ok vs h') : vs.length = fs.length := by
  induction fs generalizing h vs h' with
  | nil =>
      simp only [evalFields, FieldsOutcome.ok.injEq] at hok
      rw [← hok.1]
      rfl
  | cons p rest ih =>
      rcases p with ⟨f, e⟩
      simp only [evalFields] at hok
      cases hres : evalExpr env h e with
      | mk out h1 =>
          rw [hres] at hok
          cases out with
          | val v =>
              dsimp only at hok
              cases hrest : evalFields env h1 rest with
              | ok vsRest h2 =>
                  rw [hrest] at hok
                  simp only [FieldsOutcome.ok.injEq] at hok
                  rw [← hok.1]
                  have hh := hok.2
                  subst hh
                  simp [ih h1 hrest]
              | exit _ _ => rw [hrest] at hok; simp at hok
          | brk _ | ret _ | err => simp at hok

/-- Core Inductive Dot-Statement Accumulation Lemma:
    Under `noFieldShadowing fs = true`, executing `fieldsToDotStmts fs` from `(env, exposed, h)`
    produces the exact same result, field values `exposed ++ vs`, and Perceus heap `h'`
    (including bit-identical observable side-effect traces) as `evalFields env h fs`. -/
theorem evalStmts_fieldsToDotStmts_eq_evalFields
    (fs : List (FieldId × Expr)) (hnoshad : noFieldShadowing fs = true) :
    ∀ (env : Env) (exposed : List (FieldId × Val)) (h : Heap),
      (match evalStmts env exposed h (fieldsToDotStmts fs) with
       | .ok _ exp' h' => FieldsOutcome.ok exp' h'
       | .exit out h' => FieldsOutcome.exit out h') =
      (match evalFields env h fs with
       | .ok vs h' => FieldsOutcome.ok (exposed ++ vs) h'
       | .exit out h' => FieldsOutcome.exit out h') := by
  induction fs with
  | nil =>
      intro env exposed h
      simp [fieldsToDotStmts, evalStmts, evalFields]
  | cons p rest ih =>
      rcases p with ⟨f, e⟩
      simp only [noFieldShadowing, Bool.and_eq_true, Bool.not_eq_true'] at hnoshad
      rcases hnoshad with ⟨hnotContains, hrestShad⟩
      have hnotMem : f ∉ freeVarsFields rest := by
        intro hmem
        have hc : (freeVarsFields rest).contains f = true := List.elem_iff.mpr hmem
        rw [hc] at hnotContains
        exact Bool.noConfusion hnotContains
      intro env exposed h
      simp only [fieldsToDotStmts, evalStmts, evalFields]
      cases hres : evalExpr env h e with
      | mk out h1 =>
          cases out with
          | val v =>
              have hstep := ih hrestShad (env.bind f v) (exposed ++ [(f, v)]) h1
              rw [hstep]
              dsimp only
              have hag : Env.AgreeOn (freeVarsFields rest) (env.bind f v) env :=
                Env.agreeOn_bind_unused f v hnotMem
              rw [evalFields_env_agree rest (env.bind f v) env h1 hag]
              cases evalFields env h1 rest with
              | ok vs h2 => simp [List.append_assoc]
              | exit out2 h2 => rfl
          | brk _ | ret _ | err => rfl

/-- Explicit Conditional Block Rewrite Equivalence Theorem:
    Rewriting `{ ss; { f1: e1, ..., fk: ek } }` into `{ ss; .f1 = e1; ...; .fk = ek; }`
    yields bit-identical outcomes and Perceus heaps (including side-effect traces)
    whenever `fs` is non-empty, `ss` has no prior dot fields, and `noFieldShadowing fs = true`. -/
theorem block_trailing_record_to_dot_equiv
    (ss : List Stmt) (fs : List (FieldId × Expr))
    (hne : fs.isEmpty = false)
    (hnodot : hasDotField ss = false)
    (hnoshad : noFieldShadowing fs = true)
    (env : Env) (h : Heap) :
    evalBlock env h (.mk (ss ++ fieldsToDotStmts fs) none) =
      evalBlock env h (.mk ss (some (.recordLit fs))) := by
  simp only [evalBlock_eq]
  rw [evalStmts_append env [] h ss (fieldsToDotStmts fs)]
  cases hss : evalStmts env [] h ss with
  | exit out h1 => rfl
  | ok env1 exp1 h1 =>
      have hexp : exp1 = [] := evalStmts_noDotField_exposed_eq env [] h ss hnodot hss
      subst hexp
      simp only [evalExpr]
      have hdot := evalStmts_fieldsToDotStmts_eq_evalFields fs hnoshad env1 [] h1
      cases hst : evalStmts env1 [] h1 (fieldsToDotStmts fs) with
      | exit out h2 =>
          rw [hst] at hdot
          cases hf : evalFields env1 h1 fs with
          | ok vs h3 => rw [hf] at hdot; simp at hdot
          | exit out3 h3 =>
              rw [hf] at hdot
              simp only [FieldsOutcome.exit.injEq] at hdot
              exact Prod.ext hdot.1 hdot.2
      | ok env2 exp2 h2 =>
          rw [hst] at hdot
          cases hf : evalFields env1 h1 fs with
          | exit out3 h3 => rw [hf] at hdot; simp at hdot
          | ok vs h3 =>
              rw [hf] at hdot
              simp only [List.nil_append, FieldsOutcome.ok.injEq] at hdot
              rcases hdot with ⟨hexpEq, hhEq⟩
              subst hexpEq
              subst hhEq
              have hlen : exp2.length = fs.length := evalFields_ok_length env1 h1 fs hf
              have hexpNe : exp2.isEmpty = false := by
                cases exp2 with
                | nil =>
                    cases fs with
                    | nil => simp at hne
                    | cons _ _ => simp at hlen
                | cons _ _ => rfl
              simp [hexpNe]

/-- Unconditional Block Rewrite Soundness Theorem:
    For EVERY block `b`, environment `env`, and Perceus heap `h`,
    `evalBlock env h (rewriteBlockRecordToDot b) = evalBlock env h b`. -/
theorem rewriteBlockRecordToDot_sound (b : Block) (env : Env) (h : Heap) :
    evalBlock env h (rewriteBlockRecordToDot b) = evalBlock env h b := by
  unfold rewriteBlockRecordToDot
  cases hcan : canRewriteBlockRecordToDot b with
  | false => simp
  | true =>
      simp only [↓reduceIte]
      cases b with
      | mk ss tail =>
          cases tail with
          | none => simp [canRewriteBlockRecordToDot] at hcan
          | some t =>
              cases t with
              | recordLit fs =>
                  simp only [canRewriteBlockRecordToDot, Bool.and_eq_true, Bool.not_eq_true'] at hcan
                  rcases hcan with ⟨⟨⟨⟨hne, hnodot⟩, _hdist⟩, hnoshad⟩, _hnocf⟩
                  exact block_trailing_record_to_dot_equiv ss fs hne hnodot hnoshad env h
              | litInt _ | litBool _ | unit | var _ | add _ _ | sub _ _ | eq _ _ | lt _ _
              | alloc _ | effect _ _ | fieldProj _ _ | ifExpr _ _ _ | blockExpr _
              | forExpr _ _ _ | loopExpr _ _ _ _ =>
                  simp [canRewriteBlockRecordToDot] at hcan

/-- Corollary: `rewriteBlockRecordToDot` preserves observable side-effect traces bit-for-bit. -/
theorem rewriteBlockRecordToDot_preserves_trace (b : Block) (env : Env) (h : Heap) :
    (evalBlock env h (rewriteBlockRecordToDot b)).2.trace = (evalBlock env h b).2.trace := by
  rw [rewriteBlockRecordToDot_sound]

/-- `for`-Loop Body Rewrite Equivalence Theorem:
    Rewriting a trailing record literal inside a `for iterVar in 0..count { body }` expression
    preserves exact evaluation, heap state, and observable trace across all `count` iterations. -/
theorem forExpr_body_rewrite_sound (iv : VarId) (count : Nat) (body : Block)
    (env : Env) (h : Heap) :
    evalExpr env h (.forExpr iv count (rewriteBlockRecordToDot body)) =
      evalExpr env h (.forExpr iv count body) := by
  simp only [evalExpr]
  apply runForLoop_congr
  intro k hCur
  exact rewriteBlockRecordToDot_sound body (env.bind iv (.vInt (Int.ofNat k))) hCur

/-- `loop`-Expression Body Rewrite Equivalence Theorem:
    Rewriting a trailing record literal inside a `loop { initial stateVar = initExpr; body }`
    preserves exact evaluation, carried state, early `break` outcomes, and Perceus heap state
    across arbitrary iterations `maxIters`. -/
theorem loopExpr_body_rewrite_sound (sv : VarId) (init : Expr) (maxIters : Nat) (body : Block)
    (env : Env) (h : Heap) :
    evalExpr env h (.loopExpr sv init maxIters (rewriteBlockRecordToDot body)) =
      evalExpr env h (.loopExpr sv init maxIters body) := by
  simp only [evalExpr]
  cases evalExpr env h init with
  | mk out h1 =>
      cases out with
      | val v0 =>
          apply runLoopIter_congr
          intro v hCur
          exact rewriteBlockRecordToDot_sound body (env.bind sv v) hCur
      | brk _ | ret _ | err => rfl

/-- Form-synchronized two-branch `if` rewrite: rewrites both branches iff both are eligible
    (preventing `E_BRANCH_SHAPE_MISMATCH`), otherwise leaves both branches unchanged. -/
def rewriteIfBranches (thn els : Block) : Block × Block :=
  if canRewriteBlockRecordToDot thn && canRewriteBlockRecordToDot els then
    (rewriteBlockRecordToDot thn, rewriteBlockRecordToDot els)
  else
    (thn, els)

/-- Two-Branch `if`-Expression Equivalence & Form-Consistency Theorem:
    `rewriteIfBranches` preserves exact semantics for any condition, and when triggered,
    ensures both branches share identical Form 2 (`exposed`) classification. -/
theorem ifExpr_rewrite_sound (cond : Expr) (thn els : Block) (env : Env) (h : Heap) :
    evalExpr env h (.ifExpr cond (rewriteIfBranches thn els).1 (rewriteIfBranches thn els).2) =
      evalExpr env h (.ifExpr cond thn els) ∧
    (canRewriteBlockRecordToDot thn = true →
      canRewriteBlockRecordToDot els = true →
      classifyBlock (rewriteIfBranches thn els).1 = .exposed ∧
      classifyBlock (rewriteIfBranches thn els).2 = .exposed) := by
  unfold rewriteIfBranches
  cases ht : canRewriteBlockRecordToDot thn with
  | false => simp
  | true =>
      cases he : canRewriteBlockRecordToDot els with
      | false => simp
      | true =>
          simp only [Bool.and_self, ↓reduceIte]
          constructor
          · simp only [evalExpr]
            cases evalExpr env h cond with
            | mk out h1 =>
                cases out with
                | val v =>
                    cases v with
                    | vBool b =>
                        cases b with
                        | true => exact rewriteBlockRecordToDot_sound thn env h1
                        | false => exact rewriteBlockRecordToDot_sound els env h1
                    | vInt _ | vPtr _ | vRec _ | vUnit => rfl
                | brk _ | ret _ | err => rfl
          · intro _ _
            exact ⟨(rewriteBlockRecordToDot_form thn ht).2,
                   (rewriteBlockRecordToDot_form els he).2⟩

-- Deep recursive AST rewrite across all nested blocks, `for`, `loop`, and `if` expressions.
mutual
  /-- Recursively rewrites eligible trailing record literals inside any nested `Expr`. -/
  def rewriteExpr : Expr → Expr
    | .litInt n => .litInt n
    | .litBool b => .litBool b
    | .unit => .unit
    | .var x => .var x
    | .add e1 e2 => .add (rewriteExpr e1) (rewriteExpr e2)
    | .sub e1 e2 => .sub (rewriteExpr e1) (rewriteExpr e2)
    | .eq e1 e2 => .eq (rewriteExpr e1) (rewriteExpr e2)
    | .lt e1 e2 => .lt (rewriteExpr e1) (rewriteExpr e2)
    | .alloc p => .alloc p
    | .effect tag e => .effect tag (rewriteExpr e)
    | .recordLit fs => .recordLit (rewriteFields fs)
    | .fieldProj e f => .fieldProj (rewriteExpr e) f
    | .ifExpr c t e =>
        let (t', e') := rewriteIfBranches (rewriteBlockDeep t) (rewriteBlockDeep e)
        .ifExpr (rewriteExpr c) t' e'
    | .blockExpr b => .blockExpr (rewriteBlockRecordToDot (rewriteBlockDeep b))
    | .forExpr iv cnt body => .forExpr iv cnt (rewriteBlockRecordToDot (rewriteBlockDeep body))
    | .loopExpr sv init maxIters body =>
        .loopExpr sv (rewriteExpr init) maxIters (rewriteBlockRecordToDot (rewriteBlockDeep body))

  /-- Recursively rewrites field expressions in a record literal. -/
  def rewriteFields : List (FieldId × Expr) → List (FieldId × Expr)
    | [] => []
    | (f, e) :: rest => (f, rewriteExpr e) :: rewriteFields rest

  /-- Recursively rewrites expressions inside a statement. -/
  def rewriteStmt : Stmt → Stmt
    | .localBind x rhs => .localBind x (rewriteExpr rhs)
    | .dotField f rhs => .dotField f (rewriteExpr rhs)
    | .effectStmt tag rhs => .effectStmt tag (rewriteExpr rhs)
    | .breakIf c v => .breakIf (rewriteExpr c) (rewriteExpr v)
    | .returnIf c v => .returnIf (rewriteExpr c) (rewriteExpr v)

  /-- Recursively rewrites expressions inside a statement list. -/
  def rewriteStmts : List Stmt → List Stmt
    | [] => []
    | s :: rest => rewriteStmt s :: rewriteStmts rest

  /-- Recursively rewrites inner sub-expressions of a block without altering its own outer form. -/
  def rewriteBlockDeep : Block → Block
    | .mk ss none => .mk (rewriteStmts ss) none
    | .mk ss (some t) => .mk (rewriteStmts ss) (some (rewriteExpr t))
end

-- End-to-End Deep Recursive Rewrite Soundness Theorem.
mutual
  /-- Deep structural soundness: `rewriteExpr e` is semantically equivalent to `e` for all `env`, `h`. -/
  theorem rewriteExpr_sound :
      ∀ (e : Expr) (env : Env) (h : Heap),
        evalExpr env h (rewriteExpr e) = evalExpr env h e
    | .litInt _, _, _ => by simp [rewriteExpr, evalExpr]
    | .litBool _, _, _ => by simp [rewriteExpr, evalExpr]
    | .unit, _, _ => by simp [rewriteExpr, evalExpr]
    | .var _, _, _ => by simp [rewriteExpr, evalExpr]
    | .add e1 e2, env, h => by
        simp only [rewriteExpr, evalExpr]
        rw [rewriteExpr_sound e1 env h]
        cases evalExpr env h e1 with
        | mk out h1 =>
            cases out with
            | val v =>
                cases v with
                | vInt _ => dsimp only; rw [rewriteExpr_sound e2 env h1]
                | vBool _ | vPtr _ | vRec _ | vUnit => rfl
            | brk _ | ret _ | err => rfl
    | .sub e1 e2, env, h => by
        simp only [rewriteExpr, evalExpr]
        rw [rewriteExpr_sound e1 env h]
        cases evalExpr env h e1 with
        | mk out h1 =>
            cases out with
            | val v =>
                cases v with
                | vInt _ => dsimp only; rw [rewriteExpr_sound e2 env h1]
                | vBool _ | vPtr _ | vRec _ | vUnit => rfl
            | brk _ | ret _ | err => rfl
    | .eq e1 e2, env, h => by
        simp only [rewriteExpr, evalExpr]
        rw [rewriteExpr_sound e1 env h]
        cases evalExpr env h e1 with
        | mk out h1 =>
            cases out with
            | val _ => dsimp only; rw [rewriteExpr_sound e2 env h1]
            | brk _ | ret _ | err => rfl
    | .lt e1 e2, env, h => by
        simp only [rewriteExpr, evalExpr]
        rw [rewriteExpr_sound e1 env h]
        cases evalExpr env h e1 with
        | mk out h1 =>
            cases out with
            | val v =>
                cases v with
                | vInt _ => dsimp only; rw [rewriteExpr_sound e2 env h1]
                | vBool _ | vPtr _ | vRec _ | vUnit => rfl
            | brk _ | ret _ | err => rfl
    | .alloc _, _, _ => by simp [rewriteExpr, evalExpr]
    | .effect tag e, env, h => by
        simp only [rewriteExpr, evalExpr]
        exact rewriteExpr_sound e env (h.emitEffect tag)
    | .recordLit fs, env, h => by
        simp only [rewriteExpr, evalExpr]
        rw [rewriteFields_sound fs env h]
    | .fieldProj e f, env, h => by
        simp only [rewriteExpr, evalExpr]
        rw [rewriteExpr_sound e env h]
    | .ifExpr cond thn els, env, h => by
        simp only [rewriteExpr]
        have hif := (ifExpr_rewrite_sound (rewriteExpr cond)
          (rewriteBlockDeep thn) (rewriteBlockDeep els) env h).1
        rw [hif]
        simp only [evalExpr]
        rw [rewriteExpr_sound cond env h]
        cases evalExpr env h cond with
        | mk out h1 =>
            cases out with
            | val v =>
                cases v with
                | vBool b =>
                    cases b with
                    | true => exact rewriteBlockDeep_sound thn env h1
                    | false => exact rewriteBlockDeep_sound els env h1
                | vInt _ | vPtr _ | vRec _ | vUnit => rfl
            | brk _ | ret _ | err => rfl
    | .blockExpr b, env, h => by
        simp only [rewriteExpr, evalExpr]
        rw [rewriteBlockRecordToDot_sound (rewriteBlockDeep b) env h]
        exact rewriteBlockDeep_sound b env h
    | .forExpr iv cnt body, env, h => by
        simp only [rewriteExpr]
        rw [forExpr_body_rewrite_sound iv cnt (rewriteBlockDeep body) env h]
        simp only [evalExpr]
        apply runForLoop_congr
        intro k hCur
        exact rewriteBlockDeep_sound body (env.bind iv (.vInt (Int.ofNat k))) hCur
    | .loopExpr sv init maxIters body, env, h => by
        simp only [rewriteExpr]
        rw [loopExpr_body_rewrite_sound sv (rewriteExpr init) maxIters (rewriteBlockDeep body) env h]
        simp only [evalExpr]
        rw [rewriteExpr_sound init env h]
        cases evalExpr env h init with
        | mk out h1 =>
            cases out with
            | val v0 =>
                apply runLoopIter_congr
                intro v hCur
                exact rewriteBlockDeep_sound body (env.bind sv v) hCur
            | brk _ | ret _ | err => rfl

  /-- Deep structural soundness for record-literal field lists. -/
  theorem rewriteFields_sound :
      ∀ (fs : List (FieldId × Expr)) (env : Env) (h : Heap),
        evalFields env h (rewriteFields fs) = evalFields env h fs
    | [], _, _ => by simp [rewriteFields, evalFields]
    | (f, e) :: rest, env, h => by
        simp only [rewriteFields, evalFields]
        rw [rewriteExpr_sound e env h]
        cases evalExpr env h e with
        | mk out h1 =>
            cases out with
            | val _ => dsimp only; rw [rewriteFields_sound rest env h1]
            | brk _ | ret _ | err => rfl

  /-- Deep structural soundness for statement sequences. -/
  theorem rewriteStmts_sound :
      ∀ (ss : List Stmt) (env : Env) (exposed : List (FieldId × Val)) (h : Heap),
        evalStmts env exposed h (rewriteStmts ss) = evalStmts env exposed h ss
    | [], _, _, _ => by simp [rewriteStmts, evalStmts]
    | .localBind x rhs :: rest, env, exposed, h => by
        simp only [rewriteStmts, rewriteStmt, evalStmts]
        rw [rewriteExpr_sound rhs env h]
        cases evalExpr env h rhs with
        | mk out h1 =>
            cases out with
            | val v => exact rewriteStmts_sound rest (env.bind x v) exposed h1
            | brk _ | ret _ | err => rfl
    | .dotField f rhs :: rest, env, exposed, h => by
        simp only [rewriteStmts, rewriteStmt, evalStmts]
        rw [rewriteExpr_sound rhs env h]
        cases evalExpr env h rhs with
        | mk out h1 =>
            cases out with
            | val v => exact rewriteStmts_sound rest (env.bind f v) (exposed ++ [(f, v)]) h1
            | brk _ | ret _ | err => rfl
    | .effectStmt tag rhs :: rest, env, exposed, h => by
        simp only [rewriteStmts, rewriteStmt, evalStmts]
        rw [rewriteExpr_sound rhs env h]
        cases evalExpr env h rhs with
        | mk out h1 =>
            cases out with
            | val _ => exact rewriteStmts_sound rest env exposed (h1.emitEffect tag)
            | brk _ | ret _ | err => rfl
    | .breakIf cond val :: rest, env, exposed, h => by
        simp only [rewriteStmts, rewriteStmt, evalStmts]
        rw [rewriteExpr_sound cond env h]
        cases evalExpr env h cond with
        | mk out h1 =>
            cases out with
            | val v =>
                cases v with
                | vBool b =>
                    cases b with
                    | true =>
                        dsimp only
                        rw [rewriteExpr_sound val env h1]
                    | false => exact rewriteStmts_sound rest env exposed h1
                | vInt _ | vPtr _ | vRec _ | vUnit => rfl
            | brk _ | ret _ | err => rfl
    | .returnIf cond val :: rest, env, exposed, h => by
        simp only [rewriteStmts, rewriteStmt, evalStmts]
        rw [rewriteExpr_sound cond env h]
        cases evalExpr env h cond with
        | mk out h1 =>
            cases out with
            | val v =>
                cases v with
                | vBool b =>
                    cases b with
                    | true =>
                        dsimp only
                        rw [rewriteExpr_sound val env h1]
                    | false => exact rewriteStmts_sound rest env exposed h1
                | vInt _ | vPtr _ | vRec _ | vUnit => rfl
            | brk _ | ret _ | err => rfl

  /-- Deep structural soundness for blocks. -/
  theorem rewriteBlockDeep_sound :
      ∀ (b : Block) (env : Env) (h : Heap),
        evalBlock env h (rewriteBlockDeep b) = evalBlock env h b
    | .mk ss none, env, h => by
        simp only [rewriteBlockDeep, evalBlock_eq]
        rw [rewriteStmts_sound ss env [] h]
    | .mk ss (some t), env, h => by
        simp only [rewriteBlockDeep, evalBlock_eq]
        rw [rewriteStmts_sound ss env [] h]
        cases evalStmts env [] h ss with
        | exit _ _ => rfl
        | ok env1 _ h1 => exact rewriteExpr_sound t env1 h1
end


/-! ============================================================================
    Part 5: Perceus RC-Balance & Memory Safety Conservation
    ============================================================================ -/

/-- Total Perceus `rc_dup` count across all objects in heap `h`. -/
def Heap.totalDups (h : Heap) : Nat :=
  h.objs.foldr (fun obj acc => obj.dups + acc) 0

/-- Total Perceus `rc_drop` count across all objects in heap `h`. -/
def Heap.totalDrops (h : Heap) : Nat :=
  h.objs.foldr (fun obj acc => obj.drops + acc) 0

theorem recPtrWeight_eq_valListPtrCount_map_snd (a : Addr) (fs : List (FieldId × Val)) :
    recPtrWeight a fs = valListPtrCount a (fs.map Prod.snd) := by
  induction fs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨f, v⟩
      simp [recPtrWeight, valListPtrCount, ih]

theorem valListPtrCount_append (a : Addr) (vs1 vs2 : List Val) :
    valListPtrCount a (vs1 ++ vs2) = valListPtrCount a vs1 + valListPtrCount a vs2 := by
  induction vs1 with
  | nil => simp [valListPtrCount]
  | cons v rest ih => simp [valListPtrCount, ih, Nat.add_assoc]

/-- Helper: under `RcExactBalance h env roots`, no live pointer in `env` or `roots` can point
    to the fresh allocation address `h.objs.length`. -/
theorem rcExactBalance_fresh_count_zero {h : Heap} {env : Env} {roots : List Val}
    (hbal : RcExactBalance h env roots) :
    env.ptrCount h.objs.length + valListPtrCount h.objs.length roots = 0 := by
  rcases hbal with ⟨_, hnd, _⟩
  cases hsum : env.ptrCount h.objs.length + valListPtrCount h.objs.length roots with
  | zero => rfl
  | succ k =>
      have hpos : env.ptrCount h.objs.length + valListPtrCount h.objs.length roots > 0 := by
        omega
      rcases hnd h.objs.length hpos with ⟨obj, hget, _⟩
      have hlt : h.objs.length < h.objs.length := Heap.get?_some_lt h h.objs.length obj hget
      exact absurd hlt (Nat.lt_irrefl _)

/-- Perceus allocation preserves exact global RC balance when the fresh pointer is added to roots. -/
theorem Heap.alloc_preserves_rcExactBalance {h : Heap} {env : Env} {roots : List Val}
    (payload : Int) (hbal : RcExactBalance h env roots) :
    RcExactBalance (h.alloc payload).2 env (.vPtr (h.alloc payload).1 :: roots) := by
  have hzero := rcExactBalance_fresh_count_zero hbal
  rcases hbal with ⟨hwf, hnd, hrc⟩
  refine ⟨Heap.alloc_preserves_wf h payload hwf, ?_, ?_⟩
  · intro a hpos
    by_cases heq : a = h.objs.length
    · subst heq
      exact ⟨HeapObj.fresh payload, Heap.get?_alloc_same h payload, rfl⟩
    · have hw : valPtrWeight a (.vPtr (h.alloc payload).1) = 0 := by
        simp only [Heap.alloc]
        exact valPtrWeight_vPtr_ne a h.objs.length (Ne.symm heq)
      simp only [valListPtrCount, hw, Nat.zero_add] at hpos
      rcases hnd a hpos with ⟨obj, hget, hlive⟩
      have hlt : a < h.objs.length := Heap.get?_some_lt h a obj hget
      exact ⟨obj, by rw [Heap.get?_alloc_lt h payload a hlt]; exact hget, hlive⟩
  · intro a obj hget
    by_cases hlt : a < h.objs.length
    · rw [Heap.get?_alloc_lt h payload a hlt] at hget
      have hne : h.objs.length ≠ a := Nat.ne_of_gt hlt
      have hw : valPtrWeight a (.vPtr (h.alloc payload).1) = 0 := by
        simp only [Heap.alloc]
        exact valPtrWeight_vPtr_ne a h.objs.length hne
      simp only [valListPtrCount, hw, Nat.zero_add]
      exact hrc a obj hget
    · have hlen : a < (h.alloc payload).2.objs.length :=
        Heap.get?_some_lt (h.alloc payload).2 a obj hget
      simp only [Heap.alloc, List.length_append, List.length_singleton] at hlen
      have heq : a = h.objs.length := Nat.le_antisymm (Nat.le_of_lt_succ hlen) (Nat.le_of_not_lt hlt)
      subst heq
      rw [Heap.get?_alloc_same] at hget
      cases hget
      simp only [HeapObj.fresh, valListPtrCount, Heap.alloc, valPtrWeight_vPtr_same]
      omega

/-- Perceus `rc_dup` preserves exact global RC balance when the duplicated pointer is added to roots. -/
theorem Heap.rcDup_preserves_rcExactBalance {h h' : Heap} {env : Env} {roots : List Val}
    (a : Addr) (hbal : RcExactBalance h env roots) (hdup : h.rcDup a = some h') :
    RcExactBalance h' env (.vPtr a :: roots) := by
  rcases hbal with ⟨hwf, hnd, hrc⟩
  have hwf' : HeapWellFormed h' := Heap.rcDup_preserves_wf h h' a hwf hdup
  unfold Heap.rcDup at hdup
  cases hget : h.get? a with
  | none => rw [hget] at hdup; simp at hdup
  | some obj =>
      rw [hget] at hdup
      by_cases hlive : (obj.live && decide (obj.rc > 0)) = true
      · simp only [hlive, ↓reduceIte, Option.some.injEq] at hdup
        subst hdup
        have ha : a < h.objs.length := Heap.get?_some_lt h a obj hget
        have hobjLive : obj.live = true := ((Bool.and_eq_true _ _).mp hlive).1
        refine ⟨hwf', ?_, ?_⟩
        · intro b hpos
          by_cases hab : a = b
          · subst hab
            exact ⟨{ obj with rc := obj.rc + 1, dups := obj.dups + 1 },
                   Heap.get?_set_same h a _ ha, hobjLive⟩
          · have hw : valPtrWeight b (.vPtr a) = 0 := valPtrWeight_vPtr_ne b a hab
            simp only [valListPtrCount, hw, Nat.zero_add] at hpos
            rcases hnd b hpos with ⟨objB, hgetB, hliveB⟩
            exact ⟨objB, by rw [Heap.get?_set_ne h a b _ hab]; exact hgetB, hliveB⟩
        · intro b objB hgetB
          by_cases hab : a = b
          · subst hab
            rw [Heap.get?_set_same h a _ ha] at hgetB
            cases hgetB
            have hrcA := hrc a obj hget
            simp only [valListPtrCount, valPtrWeight_vPtr_same]
            omega
          · rw [Heap.get?_set_ne h a b _ hab] at hgetB
            have hw : valPtrWeight b (.vPtr a) = 0 := valPtrWeight_vPtr_ne b a hab
            simp only [valListPtrCount, hw, Nat.zero_add]
            exact hrc b objB hgetB
      · simp only [hlive, Bool.false_eq_true, ↓reduceIte] at hdup
        simp at hdup

/-- Perceus `rc_drop` preserves exact global RC balance when the dropped pointer is removed from roots. -/
theorem Heap.rcDrop_preserves_rcExactBalance {h h' : Heap} {env : Env} {roots : List Val}
    (a : Addr) (hbal : RcExactBalance h env (.vPtr a :: roots)) (hdrop : h.rcDrop a = some h') :
    RcExactBalance h' env roots := by
  rcases hbal with ⟨hwf, hnd, hrc⟩
  have hwf' : HeapWellFormed h' := Heap.rcDrop_preserves_wf h h' a hwf hdrop
  unfold Heap.rcDrop at hdrop
  cases hget : h.get? a with
  | none => rw [hget] at hdrop; simp at hdrop
  | some obj =>
      rw [hget] at hdrop
      by_cases hlive : (obj.live && decide (obj.rc > 0)) = true
      · simp only [hlive, ↓reduceIte, Option.some.injEq] at hdrop
        subst hdrop
        have ha : a < h.objs.length := Heap.get?_some_lt h a obj hget
        have hrcA := hrc a obj hget
        simp only [valListPtrCount, valPtrWeight_vPtr_same] at hrcA
        refine ⟨hwf', ?_, ?_⟩
        · intro b hpos
          by_cases hab : a = b
          · subst hab
            have hnewPos : obj.rc - 1 > 0 := by omega
            exact ⟨{ obj with rc := obj.rc - 1, live := decide (obj.rc - 1 > 0), drops := obj.drops + 1 },
                   Heap.get?_set_same h a _ ha, decide_eq_true hnewPos⟩
          · have hpos' : env.ptrCount b + valListPtrCount b (.vPtr a :: roots) > 0 := by
              simp only [valListPtrCount]
              omega
            rcases hnd b hpos' with ⟨objB, hgetB, hliveB⟩
            exact ⟨objB, by rw [Heap.get?_set_ne h a b _ hab]; exact hgetB, hliveB⟩
        · intro b objB hgetB
          by_cases hab : a = b
          · subst hab
            rw [Heap.get?_set_same h a _ ha] at hgetB
            cases hgetB
            dsimp only
            omega
          · rw [Heap.get?_set_ne h a b _ hab] at hgetB
            have hrcB := hrc b objB hgetB
            have hw : valPtrWeight b (.vPtr a) = 0 := valPtrWeight_vPtr_ne b a hab
            simp only [valListPtrCount, hw, Nat.zero_add] at hrcB
            exact hrcB
      · simp only [hlive, Bool.false_eq_true, ↓reduceIte] at hdrop
        simp at hdrop

/-- Observable side-effect emission preserves exact Perceus RC balance. -/
theorem Heap.emitEffect_preserves_rcExactBalance {h : Heap} {env : Env} {roots : List Val}
    (tag : EffectTag) (hbal : RcExactBalance h env roots) :
    RcExactBalance (h.emitEffect tag) env roots := hbal

/-- Record-Packing RC Conservation Theorem:
    Packing individually evaluated field values `fs = [(f1, v1), ..., (fk, vk)]` (whether
    collected by a trailing record literal or by dot-field statements `.fi = ei;`) into a
    single closed record value `Val.vRec fs` preserves exact Perceus RC balance with ZERO
    extra `rc_dup` or `rc_drop` operations. -/
theorem rcExactBalance_pack_record {h : Heap} {env : Env} {roots : List Val}
    (fs : List (FieldId × Val))
    (hbal : RcExactBalance h env (fs.map Prod.snd ++ roots)) :
    RcExactBalance h env (.vRec fs :: roots) := by
  have heq : ∀ a, valListPtrCount a (.vRec fs :: roots) =
      valListPtrCount a (fs.map Prod.snd ++ roots) := by
    intro a
    rw [valListPtrCount_append, ← recPtrWeight_eq_valListPtrCount_map_snd]
    rfl
  rcases hbal with ⟨hwf, hnd, hrc⟩
  refine ⟨hwf, ?_, ?_⟩
  · intro a hpos
    rw [heq a] at hpos
    exact hnd a hpos
  · intro a obj hget
    rw [heq a]
    exact hrc a obj hget

/-- Unpacking a closed record value into its constituent field roots preserves `RcExactBalance`. -/
theorem rcExactBalance_unpack_record {h : Heap} {env : Env} {roots : List Val}
    (fs : List (FieldId × Val))
    (hbal : RcExactBalance h env (.vRec fs :: roots)) :
    RcExactBalance h env (fs.map Prod.snd ++ roots) := by
  have heq : ∀ a, valListPtrCount a (.vRec fs :: roots) =
      valListPtrCount a (fs.map Prod.snd ++ roots) := by
    intro a
    rw [valListPtrCount_append, ← recPtrWeight_eq_valListPtrCount_map_snd]
    rfl
  rcases hbal with ⟨hwf, hnd, hrc⟩
  refine ⟨hwf, ?_, ?_⟩
  · intro a hpos
    rw [← heq a] at hpos
    exact hnd a hpos
  · intro a obj hget
    rw [← heq a]
    exact hrc a obj hget

-- Recursive `heapDropVal` / `heapDropRec` preserves exact Perceus RC balance (abnormal-exit unwinding).
mutual
  /-- Dropping a single value `v` from `roots` via `heapDropVal` preserves `RcExactBalance`. -/
  theorem heapDropVal_preserves_rcExactBalance :
      ∀ (v : Val) (h h' : Heap) (env : Env) (roots : List Val),
        RcExactBalance h env (v :: roots) →
        heapDropVal h v = some h' →
        RcExactBalance h' env roots
    | .vInt _, h, h', env, roots, hbal, hdrop => by
        simp only [heapDropVal, Option.some.injEq] at hdrop
        subst hdrop
        simpa [RcExactBalance, valListPtrCount, valPtrWeight_vInt] using hbal
    | .vBool _, h, h', env, roots, hbal, hdrop => by
        simp only [heapDropVal, Option.some.injEq] at hdrop
        subst hdrop
        simpa [RcExactBalance, valListPtrCount, valPtrWeight_vBool] using hbal
    | .vUnit, h, h', env, roots, hbal, hdrop => by
        simp only [heapDropVal, Option.some.injEq] at hdrop
        subst hdrop
        simpa [RcExactBalance, valListPtrCount, valPtrWeight_vUnit] using hbal
    | .vPtr a, h, h', env, roots, hbal, hdrop => by
        simp only [heapDropVal] at hdrop
        exact Heap.rcDrop_preserves_rcExactBalance a hbal hdrop
    | .vRec fs, h, h', env, roots, hbal, hdrop => by
        simp only [heapDropVal] at hdrop
        exact heapDropRec_preserves_rcExactBalance fs h h' env roots
          (rcExactBalance_unpack_record fs hbal) hdrop
  termination_by v _ _ _ _ _ _ => sizeOf v

  /-- Unwinding an accumulated dot-exposed field list `fs` on abnormal exit (`break`/`return`)
      restores exact Perceus RC balance for the remaining outer roots. -/
  theorem heapDropRec_preserves_rcExactBalance :
      ∀ (fs : List (FieldId × Val)) (h h' : Heap) (env : Env) (roots : List Val),
        RcExactBalance h env (fs.map Prod.snd ++ roots) →
        heapDropRec h fs = some h' →
        RcExactBalance h' env roots
    | [], h, h', env, roots, hbal, hdrop => by
        simp only [heapDropRec, Option.some.injEq] at hdrop
        subst hdrop
        simpa using hbal
    | (_, v) :: rest, h, h', env, roots, hbal, hdrop => by
        simp only [heapDropRec] at hdrop
        cases h1 : heapDropVal h v with
        | none => rw [h1] at hdrop; simp at hdrop
        | some hMid =>
            rw [h1] at hdrop
            have hbalMid : RcExactBalance hMid env (rest.map Prod.snd ++ roots) :=
              heapDropVal_preserves_rcExactBalance v h hMid env (rest.map Prod.snd ++ roots)
                (by simpa [List.map_cons, List.cons_append] using hbal) h1
            exact heapDropRec_preserves_rcExactBalance rest hMid h' env roots hbalMid hdrop
  termination_by fs _ _ _ _ _ _ => sizeOf fs
end

/-- `runForLoop` preserves `HeapWellFormed` whenever its loop body does. -/
theorem runForLoop_preserves_wf (iv : VarId) (evalBody : Env → Heap → EvalOutcome × Heap)
    (hbodyWf : ∀ env h, HeapWellFormed h → HeapWellFormed (evalBody env h).2)
    (idx n : Nat) (env : Env) (h : Heap) (acc : List (FieldId × Val))
    (hwf : HeapWellFormed h) :
    HeapWellFormed (runForLoop iv evalBody idx n env h acc).2 := by
  induction n generalizing idx h acc with
  | zero => exact hwf
  | succ m ih =>
      simp only [runForLoop]
      have hwf1 : HeapWellFormed (evalBody (env.bind iv (.vInt (Int.ofNat idx))) h).2 :=
        hbodyWf (env.bind iv (.vInt (Int.ofNat idx))) h hwf
      cases hres : evalBody (env.bind iv (.vInt (Int.ofNat idx))) h with
      | mk out h' =>
          rw [hres] at hwf1
          cases out with
          | val v => exact ih (idx + 1) h' (acc ++ [(idx, v)]) hwf1
          | brk _ | ret _ | err => exact hwf1

/-- `runLoopIter` preserves `HeapWellFormed` whenever its loop body does. -/
theorem runLoopIter_preserves_wf (sv : VarId) (evalBody : Env → Heap → EvalOutcome × Heap)
    (hbodyWf : ∀ env h, HeapWellFormed h → HeapWellFormed (evalBody env h).2)
    (n : Nat) (svVal : Val) (env : Env) (h : Heap) (hwf : HeapWellFormed h) :
    HeapWellFormed (runLoopIter sv evalBody n svVal env h).2 := by
  induction n generalizing svVal h with
  | zero => exact hwf
  | succ m ih =>
      simp only [runLoopIter]
      have hwf1 : HeapWellFormed (evalBody (env.bind sv svVal) h).2 :=
        hbodyWf (env.bind sv svVal) h hwf
      cases hres : evalBody (env.bind sv svVal) h with
      | mk out h' =>
          rw [hres] at hwf1
          cases out with
          | val nextVal => exact ih nextVal h' hwf1
          | brk _ | ret _ | err => exact hwf1

-- Full Operational Semantics Heap-Well-Formedness Preservation Theorem.
mutual
  /-- Every expression evaluation preserves `HeapWellFormed`. -/
  theorem evalExpr_preserves_wf :
      ∀ (e : Expr) (env : Env) (h : Heap),
        HeapWellFormed h → HeapWellFormed (evalExpr env h e).2
    | .litInt _, _, _, hwf => by simp [evalExpr]; exact hwf
    | .litBool _, _, _, hwf => by simp [evalExpr]; exact hwf
    | .unit, _, _, hwf => by simp [evalExpr]; exact hwf
    | .var x, env, h, hwf => by
        simp only [evalExpr]
        cases env.lookup x <;> exact hwf
    | .add e1 e2, env, h, hwf => by
        simp only [evalExpr]
        have hwf1 := evalExpr_preserves_wf e1 env h hwf
        cases h1 : evalExpr env h e1 with
        | mk out h' =>
            rw [h1] at hwf1
            cases out with
            | val v =>
                cases v with
                | vInt _ =>
                    dsimp only
                    have hwf2 := evalExpr_preserves_wf e2 env h' hwf1
                    cases h2 : evalExpr env h' e2 with
                    | mk out2 h'' =>
                        rw [h2] at hwf2
                        cases out2 with
                        | val v2 => cases v2 <;> exact hwf2
                        | brk _ | ret _ | err => exact hwf2
                | vBool _ | vPtr _ | vRec _ | vUnit => exact hwf1
            | brk _ | ret _ | err => exact hwf1
    | .sub e1 e2, env, h, hwf => by
        simp only [evalExpr]
        have hwf1 := evalExpr_preserves_wf e1 env h hwf
        cases h1 : evalExpr env h e1 with
        | mk out h' =>
            rw [h1] at hwf1
            cases out with
            | val v =>
                cases v with
                | vInt _ =>
                    dsimp only
                    have hwf2 := evalExpr_preserves_wf e2 env h' hwf1
                    cases h2 : evalExpr env h' e2 with
                    | mk out2 h'' =>
                        rw [h2] at hwf2
                        cases out2 with
                        | val v2 => cases v2 <;> exact hwf2
                        | brk _ | ret _ | err => exact hwf2
                | vBool _ | vPtr _ | vRec _ | vUnit => exact hwf1
            | brk _ | ret _ | err => exact hwf1
    | .eq e1 e2, env, h, hwf => by
        simp only [evalExpr]
        have hwf1 := evalExpr_preserves_wf e1 env h hwf
        cases h1 : evalExpr env h e1 with
        | mk out h' =>
            rw [h1] at hwf1
            cases out with
            | val _ =>
                dsimp only
                have hwf2 := evalExpr_preserves_wf e2 env h' hwf1
                cases h2 : evalExpr env h' e2 with
                | mk out2 h'' =>
                    rw [h2] at hwf2
                    cases out2 <;> exact hwf2
            | brk _ | ret _ | err => exact hwf1
    | .lt e1 e2, env, h, hwf => by
        simp only [evalExpr]
        have hwf1 := evalExpr_preserves_wf e1 env h hwf
        cases h1 : evalExpr env h e1 with
        | mk out h' =>
            rw [h1] at hwf1
            cases out with
            | val v =>
                cases v with
                | vInt _ =>
                    dsimp only
                    have hwf2 := evalExpr_preserves_wf e2 env h' hwf1
                    cases h2 : evalExpr env h' e2 with
                    | mk out2 h'' =>
                        rw [h2] at hwf2
                        cases out2 with
                        | val v2 => cases v2 <;> exact hwf2
                        | brk _ | ret _ | err => exact hwf2
                | vBool _ | vPtr _ | vRec _ | vUnit => exact hwf1
            | brk _ | ret _ | err => exact hwf1
    | .alloc payload, _, h, hwf => by
        simp only [evalExpr]
        exact Heap.alloc_preserves_wf h payload hwf
    | .effect tag e, env, h, hwf => by
        simp only [evalExpr]
        exact evalExpr_preserves_wf e env (h.emitEffect tag) (Heap.emitEffect_preserves_wf h tag hwf)
    | .recordLit fs, env, h, hwf => by
        simp only [evalExpr]
        have hf := evalFields_preserves_wf fs env h hwf
        cases hres : evalFields env h fs with
        | ok _ _ => rw [hres] at hf; exact hf
        | exit _ _ => rw [hres] at hf; exact hf
    | .fieldProj e f, env, h, hwf => by
        simp only [evalExpr]
        have hwf1 := evalExpr_preserves_wf e env h hwf
        cases h1 : evalExpr env h e with
        | mk out h' =>
            rw [h1] at hwf1
            cases out with
            | val v =>
                cases v with
                | vRec fs =>
                    dsimp only
                    cases recLookup fs f <;> exact hwf1
                | vInt _ | vBool _ | vPtr _ | vUnit => exact hwf1
            | brk _ | ret _ | err => exact hwf1
    | .ifExpr cond thn els, env, h, hwf => by
        simp only [evalExpr]
        have hwf1 := evalExpr_preserves_wf cond env h hwf
        cases h1 : evalExpr env h cond with
        | mk out h' =>
            rw [h1] at hwf1
            cases out with
            | val v =>
                cases v with
                | vBool b =>
                    cases b with
                    | true => exact evalBlock_preserves_wf thn env h' hwf1
                    | false => exact evalBlock_preserves_wf els env h' hwf1
                | vInt _ | vPtr _ | vRec _ | vUnit => exact hwf1
            | brk _ | ret _ | err => exact hwf1
    | .blockExpr b, env, h, hwf => by
        simp only [evalExpr]
        exact evalBlock_preserves_wf b env h hwf
    | .forExpr iv cnt body, env, h, hwf => by
        simp only [evalExpr]
        exact runForLoop_preserves_wf iv (fun eCur hCur => evalBlock eCur hCur body)
          (fun eCur hCur hwfCur => evalBlock_preserves_wf body eCur hCur hwfCur)
          0 cnt env h [] hwf
    | .loopExpr sv init maxIters body, env, h, hwf => by
        simp only [evalExpr]
        have hwf1 := evalExpr_preserves_wf init env h hwf
        cases h1 : evalExpr env h init with
        | mk out h' =>
            rw [h1] at hwf1
            cases out with
            | val v0 =>
                exact runLoopIter_preserves_wf sv (fun eCur hCur => evalBlock eCur hCur body)
                  (fun eCur hCur hwfCur => evalBlock_preserves_wf body eCur hCur hwfCur)
                  maxIters v0 env h' hwf1
            | brk _ | ret _ | err => exact hwf1
  termination_by e _ _ _ => sizeOf e

  /-- Every record-field evaluation preserves `HeapWellFormed`. -/
  theorem evalFields_preserves_wf :
      ∀ (fs : List (FieldId × Expr)) (env : Env) (h : Heap),
        HeapWellFormed h →
        match evalFields env h fs with
        | .ok _ h' => HeapWellFormed h'
        | .exit _ h' => HeapWellFormed h'
    | [], _, _, hwf => by simp [evalFields]; exact hwf
    | (_, e) :: rest, env, h, hwf => by
        simp only [evalFields]
        have hwf1 := evalExpr_preserves_wf e env h hwf
        cases h1 : evalExpr env h e with
        | mk out h' =>
            rw [h1] at hwf1
            cases out with
            | val _ =>
                dsimp only
                have hwf2 := evalFields_preserves_wf rest env h' hwf1
                cases h2 : evalFields env h' rest with
                | ok _ _ => rw [h2] at hwf2; exact hwf2
                | exit _ _ => rw [h2] at hwf2; exact hwf2
            | brk _ | ret _ | err => exact hwf1
  termination_by fs _ _ _ => sizeOf fs

  /-- Every statement-sequence execution preserves `HeapWellFormed`. -/
  theorem evalStmts_preserves_wf :
      ∀ (ss : List Stmt) (env : Env) (exposed : List (FieldId × Val)) (h : Heap),
        HeapWellFormed h →
        match evalStmts env exposed h ss with
        | .ok _ _ h' => HeapWellFormed h'
        | .exit _ h' => HeapWellFormed h'
    | [], _, _, _, hwf => by simp [evalStmts]; exact hwf
    | .localBind x rhs :: rest, env, exposed, h, hwf => by
        simp only [evalStmts]
        have hwf1 := evalExpr_preserves_wf rhs env h hwf
        cases h1 : evalExpr env h rhs with
        | mk out h' =>
            rw [h1] at hwf1
            cases out with
            | val v => exact evalStmts_preserves_wf rest (env.bind x v) exposed h' hwf1
            | brk _ | ret _ | err => exact hwf1
    | .dotField f rhs :: rest, env, exposed, h, hwf => by
        simp only [evalStmts]
        have hwf1 := evalExpr_preserves_wf rhs env h hwf
        cases h1 : evalExpr env h rhs with
        | mk out h' =>
            rw [h1] at hwf1
            cases out with
            | val v =>
                exact evalStmts_preserves_wf rest (env.bind f v) (exposed ++ [(f, v)]) h' hwf1
            | brk _ | ret _ | err => exact hwf1
    | .effectStmt tag rhs :: rest, env, exposed, h, hwf => by
        simp only [evalStmts]
        have hwf1 := evalExpr_preserves_wf rhs env h hwf
        cases h1 : evalExpr env h rhs with
        | mk out h' =>
            rw [h1] at hwf1
            cases out with
            | val _ =>
                exact evalStmts_preserves_wf rest env exposed (h'.emitEffect tag)
                  (Heap.emitEffect_preserves_wf h' tag hwf1)
            | brk _ | ret _ | err => exact hwf1
    | .breakIf cond val :: rest, env, exposed, h, hwf => by
        simp only [evalStmts]
        have hwf1 := evalExpr_preserves_wf cond env h hwf
        cases h1 : evalExpr env h cond with
        | mk out h' =>
            rw [h1] at hwf1
            cases out with
            | val v =>
                cases v with
                | vBool b =>
                    cases b with
                    | true =>
                        dsimp only
                        have hwf2 := evalExpr_preserves_wf val env h' hwf1
                        cases h2 : evalExpr env h' val with
                        | mk out2 h'' =>
                            rw [h2] at hwf2
                            cases out2 <;> exact hwf2
                    | false => exact evalStmts_preserves_wf rest env exposed h' hwf1
                | vInt _ | vPtr _ | vRec _ | vUnit => exact hwf1
            | brk _ | ret _ | err => exact hwf1
    | .returnIf cond val :: rest, env, exposed, h, hwf => by
        simp only [evalStmts]
        have hwf1 := evalExpr_preserves_wf cond env h hwf
        cases h1 : evalExpr env h cond with
        | mk out h' =>
            rw [h1] at hwf1
            cases out with
            | val v =>
                cases v with
                | vBool b =>
                    cases b with
                    | true =>
                        dsimp only
                        have hwf2 := evalExpr_preserves_wf val env h' hwf1
                        cases h2 : evalExpr env h' val with
                        | mk out2 h'' =>
                            rw [h2] at hwf2
                            cases out2 <;> exact hwf2
                    | false => exact evalStmts_preserves_wf rest env exposed h' hwf1
                | vInt _ | vPtr _ | vRec _ | vUnit => exact hwf1
            | brk _ | ret _ | err => exact hwf1
  termination_by ss _ _ _ _ => sizeOf ss

  /-- Every block evaluation preserves `HeapWellFormed`. -/
  theorem evalBlock_preserves_wf :
      ∀ (b : Block) (env : Env) (h : Heap),
        HeapWellFormed h → HeapWellFormed (evalBlock env h b).2
    | .mk ss tail, env, h, hwf => by
        rw [evalBlock_eq]
        have hss := evalStmts_preserves_wf ss env [] h hwf
        cases hres : evalStmts env [] h ss with
        | exit _ _ => rw [hres] at hss; exact hss
        | ok env1 exp1 h1 =>
            rw [hres] at hss
            cases tail with
            | some t => exact evalExpr_preserves_wf t env1 h1 hss
            | none =>
                dsimp only
                cases exp1.isEmpty <;> exact hss
  termination_by b _ _ _ => sizeOf b
end

/-- Master Combined Soundness Theorem (`W_BLOCK_RECORD_DOT` / Block Record-to-Dot Rewrite):
    For any block `b`, environment `env`, and well-formed Perceus heap `h`:
      1. Exact semantic equivalence: `evalBlock env h (rewriteBlockRecordToDot b) = evalBlock env h b`.
      2. Bit-identical observable side-effect traces and Perceus heap metrics (`totalDups`, `totalDrops`).
      3. Preserved Perceus heap well-formedness (`HeapWellFormed`).
      4. Clean block-form transition (`bare` -> `exposed`) whenever `canRewriteBlockRecordToDot b = true`.
      5. Exact preservation inside both `for` and `loop` expressions. -/
theorem block_record_dot_rewrite_master_sound
    (b : Block) (env : Env) (h : Heap) (hwf : HeapWellFormed h)
    (iv sv : VarId) (count maxIters : Nat) (init : Expr) :
    evalBlock env h (rewriteBlockRecordToDot b) = evalBlock env h b ∧
    (evalBlock env h (rewriteBlockRecordToDot b)).2.trace = (evalBlock env h b).2.trace ∧
    (evalBlock env h (rewriteBlockRecordToDot b)).2.totalDups = (evalBlock env h b).2.totalDups ∧
    (evalBlock env h (rewriteBlockRecordToDot b)).2.totalDrops = (evalBlock env h b).2.totalDrops ∧
    HeapWellFormed (evalBlock env h (rewriteBlockRecordToDot b)).2 ∧
    (canRewriteBlockRecordToDot b = true →
      classifyBlock b = .bare ∧ classifyBlock (rewriteBlockRecordToDot b) = .exposed) ∧
    evalExpr env h (.forExpr iv count (rewriteBlockRecordToDot b)) =
      evalExpr env h (.forExpr iv count b) ∧
    evalExpr env h (.loopExpr sv init maxIters (rewriteBlockRecordToDot b)) =
      evalExpr env h (.loopExpr sv init maxIters b) := by
  have heq := rewriteBlockRecordToDot_sound b env h
  refine ⟨heq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq]
  · rw [heq]
  · rw [heq]
  · rw [heq]; exact evalBlock_preserves_wf b env h hwf
  · exact rewriteBlockRecordToDot_form b
  · exact forExpr_body_rewrite_sound iv count b env h
  · exact loopExpr_body_rewrite_sound sv init maxIters b env h

/-! ============================================================================
    Part 6: Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Counterexample 1 (Cross-Field Shadowing Hazard):
    In outer environment `env = [(1, 10)]`, the trailing record literal
      `{ f1: 99, f2: f1 + 1 }`
    evaluates to `{ f1: 99, f2: 11 }`, whereas naive dot-field rewriting
      `.f1 = 99; .f2 = f1 + 1;`
    shadows `f1` in scope and evaluates to `{ f1: 99, f2: 100 }`.
    The soundness gate rejects this rewrite (`canRewriteBlockRecordToDot = false`). -/
theorem counterexample_shadowing_breaks_equiv :
    let fs : List (FieldId × Expr) := [(1, .litInt 99), (2, .add (.var 1) (.litInt 1))]
    let orig : Block := .mk [] (some (.recordLit fs))
    let naive : Block := .mk (fieldsToDotStmts fs) none
    let env : Env := [(1, .vInt 10)]
    evalBlock env Heap.empty naive ≠ evalBlock env Heap.empty orig ∧
    canRewriteBlockRecordToDot orig = false := by
  constructor
  · simp [evalBlock_eq, evalStmts, evalExpr, evalFields, fieldsToDotStmts, Env.bind, Env.lookup]
  · decide

/-- Counterexample 2 (`for`-Loop Induction Variable Shadowing Hazard):
    Inside `for i in 0..3 { { i: 100, doubled: i + i } }`, naive rewriting into
    `for i in 0..3 { .i = 100; .doubled = i + i; }` shadows the loop induction variable `i`
    before evaluating `doubled`, changing `doubled` on every iteration (`0, 2, 4` vs `200, 200, 200`). -/
theorem counterexample_for_loop_iter_shadowing_breaks_equiv :
    let fs : List (FieldId × Expr) := [(0, .litInt 100), (1, .add (.var 0) (.var 0))]
    let origBody : Block := .mk [] (some (.recordLit fs))
    let naiveBody : Block := .mk (fieldsToDotStmts fs) none
    evalExpr [] Heap.empty (.forExpr 0 3 naiveBody) ≠
      evalExpr [] Heap.empty (.forExpr 0 3 origBody) ∧
    canRewriteBlockRecordToDot origBody = false := by
  constructor
  · simp [evalExpr, runForLoop, evalBlock_eq, evalStmts, evalFields, fieldsToDotStmts,
          Env.bind, Env.lookup]
  · decide

/-- Counterexample 3 (`loop` State-Carry Shadowing Hazard):
    Inside `loop { initial s = 0; { s: s + 1, prev: s } }`, naive rewriting into
    `.s = s + 1; .prev = s;` shadows `s`, causing `prev` to observe the updated value `1`
    instead of the pre-update state `0`. -/
theorem counterexample_loop_state_shadowing_breaks_equiv :
    let fs : List (FieldId × Expr) := [(0, .add (.var 0) (.litInt 1)), (1, .var 0)]
    let origBody : Block := .mk [] (some (.recordLit fs))
    let naiveBody : Block := .mk (fieldsToDotStmts fs) none
    evalExpr [] Heap.empty (.loopExpr 0 (.litInt 0) 1 naiveBody) ≠
      evalExpr [] Heap.empty (.loopExpr 0 (.litInt 0) 1 origBody) ∧
    canRewriteBlockRecordToDot origBody = false := by
  constructor
  · simp [evalExpr, runLoopIter, evalBlock_eq, evalStmts, evalFields, fieldsToDotStmts,
          Env.bind, Env.lookup]
  · decide

/-- Counterexample 4 (Empty Record Literal -> `E_EMPTY_BLOCK_VALUE` Hazard):
    Rewriting an empty trailing record literal `{}` into zero dot-field statements
    turns `vRec []` into `vUnit`, breaking semantic equivalence. -/
theorem counterexample_empty_record_breaks_equiv :
    let orig : Block := .mk [] (some (.recordLit []))
    let naive : Block := .mk (fieldsToDotStmts []) none
    evalBlock [] Heap.empty naive ≠ evalBlock [] Heap.empty orig ∧
    canRewriteBlockRecordToDot orig = false := by
  constructor
  · simp [evalBlock_eq, evalStmts, evalExpr, evalFields, fieldsToDotStmts]
  · decide

/-- Counterexample 5 (Duplicate Field Name -> `E_DUPLICATE_DEF` Hazard):
    A trailing record literal `{ f1: 1, f1: 2 }` with duplicate field identifiers violates
    `fieldsDistinct` and is rejected by `canRewriteBlockRecordToDot`. -/
theorem counterexample_duplicate_field_rejected :
    let fs : List (FieldId × Expr) := [(1, .litInt 1), (1, .litInt 2)]
    let orig : Block := .mk [] (some (.recordLit fs))
    fieldsDistinct fs = false ∧ canRewriteBlockRecordToDot orig = false := by
  decide

/-- Counterexample 6 (Existing Prefix Dot-Field -> `E_BLOCK_BARE_WITH_EXPOSED` Hazard):
    When prefix statements already contain `.f0 = 7;`, naive rewriting of a trailing `{ f1: 8 }`
    merges `.f0` into the output record `{ f0: 7, f1: 8 }` instead of `{ f1: 8 }`. -/
theorem counterexample_prefix_dot_field_breaks_equiv :
    let ss : List Stmt := [.dotField 0 (.litInt 7)]
    let fs : List (FieldId × Expr) := [(1, .litInt 8)]
    let orig : Block := .mk ss (some (.recordLit fs))
    let naive : Block := .mk (ss ++ fieldsToDotStmts fs) none
    evalBlock [] Heap.empty naive ≠ evalBlock [] Heap.empty orig ∧
    canRewriteBlockRecordToDot orig = false := by
  constructor
  · simp [evalBlock_eq, evalStmts, evalExpr, evalFields, fieldsToDotStmts]
  · decide

/-- Counterexample 7 (Unguarded Mid-Record Control Flow -> Perceus RC Leak):
    In `.f1 = alloc 42; .f2 = { returnIf true 0 };`, `f2` exits abnormally with `ret 0`
    after `f1` has allocated heap address `0` (`rc = 1, live = true`). Without unwinding
    the already-exposed `.f1` binding, `RcExactBalance` is violated (address `0` leaks with
    `rc = 1` despite `0` live references in `env = []` and return root `[vInt 0]`).
    The soundness gate rejects any field expression containing control flow. -/
theorem counterexample_mid_record_control_flow_rc_leak :
    let abortExpr : Expr := .blockExpr (.mk [.returnIf (.litBool true) (.litInt 0)] none)
    let fs : List (FieldId × Expr) := [(1, .alloc 42), (2, abortExpr)]
    let orig : Block := .mk [] (some (.recordLit fs))
    let naive : Block := .mk (fieldsToDotStmts fs) none
    let res := evalBlock [] Heap.empty naive
    res.1 = .ret (.vInt 0) ∧
    ¬ RcExactBalance res.2 [] [.vInt 0] ∧
    canRewriteBlockRecordToDot orig = false := by
  refine ⟨?_, ?_, by decide⟩
  · simp [evalBlock_eq, evalStmts, evalExpr, fieldsToDotStmts, Heap.empty, Heap.alloc]
  · intro hbal
    rcases hbal with ⟨_, _, hrc⟩
    have hobj : (evalBlock [] Heap.empty
        (.mk (fieldsToDotStmts [(1, .alloc 42),
          (2, .blockExpr (.mk [.returnIf (.litBool true) (.litInt 0)] none))]) none)).2.get? 0 =
        some (HeapObj.fresh 42) := by
      simp [evalBlock_eq, evalStmts, evalExpr, fieldsToDotStmts, Heap.empty, Heap.alloc, Heap.get?]
    have h1 := hrc 0 (HeapObj.fresh 42) hobj
    simp [HeapObj.fresh, Env.ptrCount, valListPtrCount, valPtrWeight] at h1

/-- Counterexample 8 (One-Sided `if`-Branch Rewrite -> `E_BRANCH_SHAPE_MISMATCH`):
    Rewriting only the `then` branch of `if c { { f1: 1 } } else { { f1: 2 } }` without
    rewriting the `else` branch produces mismatched block forms (`exposed ≠ bare`). -/
theorem counterexample_one_branch_if_shape_mismatch :
    let thn : Block := .mk [] (some (.recordLit [(1, .litInt 1)]))
    let els : Block := .mk [] (some (.recordLit [(1, .litInt 2)]))
    classifyBlock (rewriteBlockRecordToDot thn) ≠ classifyBlock els := by
  decide

/-- Counterexample 9 (Field-Order Permutation Breaks Observable Side-Effect Trace):
    Reordering `{ f1: effect 1 10, f2: effect 2 20 }` into `.f2 = effect 2 20; .f1 = effect 1 10;`
    reverses the observable side-effect trace (`[2, 1] ≠ [1, 2]`). -/
theorem counterexample_reordering_fields_breaks_trace :
    let orig : Block := .mk [] (some (.recordLit
      [(1, .effect 1 (.litInt 10)), (2, .effect 2 (.litInt 20))]))
    let swapped : Block := .mk
      [.dotField 2 (.effect 2 (.litInt 20)), .dotField 1 (.effect 1 (.litInt 10))] none
    (evalBlock [] Heap.empty swapped).2.trace ≠ (evalBlock [] Heap.empty orig).2.trace := by
  simp [evalBlock_eq, evalStmts, evalExpr, evalFields, Heap.empty, Heap.emitEffect]

/-! ============================================================================
    Part 7: Kernel-Checked Executable Positive Witnesses & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- Positive Witness 1: Block with local binding + trailing `{ f1: e1, f2: e2 }` rewritten to
    `.f1 = e1; .f2 = e2;` with identical value, trace, and Form 1 -> Form 2 transition. -/
theorem witness_block_local_and_trailing_record :
    let b : Block := .mk
      [.localBind 10 (.add (.var 0) (.litInt 5))]
      (some (.recordLit [(1, .effect 7 (.var 10)), (2, .effect 8 (.add (.var 10) (.litInt 1)))]))
    let env : Env := [(0, .vInt 20)]
    canRewriteBlockRecordToDot b = true ∧
    classifyBlock b = .bare ∧
    classifyBlock (rewriteBlockRecordToDot b) = .exposed ∧
    evalBlock env Heap.empty (rewriteBlockRecordToDot b) = evalBlock env Heap.empty b ∧
    (evalBlock env Heap.empty (rewriteBlockRecordToDot b)).2.trace = [7, 8] := by
  refine ⟨by decide, by decide, by decide, rewriteBlockRecordToDot_sound _ _ _, ?_⟩
  simp [rewriteBlockRecordToDot, canRewriteBlockRecordToDot, hasDotField, fieldsDistinct,
        noFieldShadowing, freeVarsFields, freeVarsExpr, fieldsHaveControlFlow, exprHasControlFlow,
        fieldsToDotStmts, evalBlock_eq, evalStmts, evalExpr, Env.bind, Env.lookup,
        Heap.empty, Heap.emitEffect]

/-- Positive Witness 2: `for`-loop body trailing record literal rewritten to dot-field statements
    across 4 iterations with bit-identical results and side-effect trace. -/
theorem witness_for_loop_trailing_record_rewrite :
    let body : Block := .mk
      [.localBind 10 (.add (.var 0) (.litInt 1))]
      (some (.recordLit [(1, .var 0), (2, .add (.var 10) (.var 10))]))
    canRewriteBlockRecordToDot body = true ∧
    evalExpr [] Heap.empty (.forExpr 0 4 (rewriteBlockRecordToDot body)) =
      evalExpr [] Heap.empty (.forExpr 0 4 body) := by
  exact ⟨by decide, forExpr_body_rewrite_sound _ _ _ _ _⟩

/-- Positive Witness 3: `loop` expression with conditional early `breakIf` in prefix + trailing
    record literal rewritten to dot-field statements. -/
theorem witness_loop_with_prefix_break_rewrite :
    let body : Block := .mk
      [.breakIf (.eq (.var 0) (.litInt 2)) (.litInt 999)]
      (some (.recordLit [(1, .var 0), (2, .add (.var 0) (.litInt 1))]))
    canRewriteBlockRecordToDot body = true ∧
    evalExpr [] Heap.empty (.loopExpr 0 (.litInt 2) 5 (rewriteBlockRecordToDot body)) =
      (.val (.vInt 999), Heap.empty) ∧
    evalExpr [] Heap.empty (.loopExpr 0 (.litInt 2) 5 (rewriteBlockRecordToDot body)) =
      evalExpr [] Heap.empty (.loopExpr 0 (.litInt 2) 5 body) := by
  refine ⟨by decide, ?_, loopExpr_body_rewrite_sound _ _ _ _ _ _⟩
  rw [loopExpr_body_rewrite_sound]
  simp [evalExpr, runLoopIter, evalBlock_eq, evalStmts, Env.bind, Env.lookup]

/-- Positive Witness 4: Perceus heap-allocating trailing record `{ f1: alloc 10, f2: alloc 20 }`
    rewritten to `.f1 = alloc 10; .f2 = alloc 20;` with identical heap objects and RC counts. -/
theorem witness_perceus_alloc_record_rewrite :
    let b : Block := .mk [] (some (.recordLit [(1, .alloc 10), (2, .alloc 20)]))
    canRewriteBlockRecordToDot b = true ∧
    evalBlock [] Heap.empty (rewriteBlockRecordToDot b) = evalBlock [] Heap.empty b ∧
    (evalBlock [] Heap.empty (rewriteBlockRecordToDot b)).2.objs.length = 2 := by
  refine ⟨by decide, rewriteBlockRecordToDot_sound _ _ _, ?_⟩
  rw [rewriteBlockRecordToDot_sound]
  simp [evalBlock_eq, evalStmts, evalExpr, evalFields, Heap.empty, Heap.alloc]

end ZedVerify.BlockRecordDotWarningSound

-- Zero-Trust Axiom Audit (`#guard_msgs` verifies only standard Lean core axioms, zero `sorryAx`)

/--
info: 'ZedVerify.BlockRecordDotWarningSound.rewriteBlockRecordToDot_form' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BlockRecordDotWarningSound.rewriteBlockRecordToDot_form

/--
info: 'ZedVerify.BlockRecordDotWarningSound.evalExpr_env_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BlockRecordDotWarningSound.evalExpr_env_agree

/--
info: 'ZedVerify.BlockRecordDotWarningSound.block_trailing_record_to_dot_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BlockRecordDotWarningSound.block_trailing_record_to_dot_equiv

/--
info: 'ZedVerify.BlockRecordDotWarningSound.rewriteBlockRecordToDot_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BlockRecordDotWarningSound.rewriteBlockRecordToDot_sound

/--
info: 'ZedVerify.BlockRecordDotWarningSound.forExpr_body_rewrite_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BlockRecordDotWarningSound.forExpr_body_rewrite_sound

/--
info: 'ZedVerify.BlockRecordDotWarningSound.loopExpr_body_rewrite_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BlockRecordDotWarningSound.loopExpr_body_rewrite_sound

/--
info: 'ZedVerify.BlockRecordDotWarningSound.rewriteExpr_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BlockRecordDotWarningSound.rewriteExpr_sound

/--
info: 'ZedVerify.BlockRecordDotWarningSound.Heap.alloc_preserves_rcExactBalance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BlockRecordDotWarningSound.Heap.alloc_preserves_rcExactBalance

/--
info: 'ZedVerify.BlockRecordDotWarningSound.heapDropVal_preserves_rcExactBalance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BlockRecordDotWarningSound.heapDropVal_preserves_rcExactBalance

/--
info: 'ZedVerify.BlockRecordDotWarningSound.block_record_dot_rewrite_master_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BlockRecordDotWarningSound.block_record_dot_rewrite_master_sound

/--
info: 'ZedVerify.BlockRecordDotWarningSound.counterexample_shadowing_breaks_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BlockRecordDotWarningSound.counterexample_shadowing_breaks_equiv

/--
info: 'ZedVerify.BlockRecordDotWarningSound.counterexample_mid_record_control_flow_rc_leak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BlockRecordDotWarningSound.counterexample_mid_record_control_flow_rc_leak
