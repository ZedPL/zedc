/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Immutable Zero-Aliasing LICM & Array-Length / Data-Pointer Hoisting
  (`w95_lean_07_zero_alias_licm`)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ZeroAliasLicmHoistSound.lean

  Formalizes Zed's immutable value-semantic zero-aliasing model and proves that
  hoisting pure loop-invariant expressions — including flat-array length
  (`arrLen`), data pointer (`arrDataPtr`), object tag (`arrTag`), P0 #1 safe
  effective length (`arrEffLen`), and lowered direct pointer loads (`ptrLoad`) —
  out of ANY loop (0-trip, 1-trip, arbitrary N-trip, trapping, or fuel-bounded)
  preserves the exact observable execution trace, heap, termination outcome, and
  final value of every program variable.

  Architecture:
    Section 1 — Immutable Zero-Aliasing Heap, Flat-Array Headers & Monotonicity
    Section 2 — Environment, Pure / Potentially-Trapping Expressions, & Core
                Zero-Aliasing Frame Invariance (`evalExpr_mono_frame`)
    Section 3 — Structured Loop IR with Observable Traces, Side-Effect Semantics,
                and Statement/Loop Monotonicity & Frame Preservation
    Section 4 — General Pure-Invariant LICM Pass (`hoistLoop`) & Bisimulation
                Proving Exact Trace and Result Preservation
    Section 5 — Specialization to Array-Length (`arrLen`), Data-Pointer
                (`arrDataPtr`), P0 #1 Effective-Length (`arrEffLen`), Hoisted
                Direct Pointer Load Lowering (`ptrLoad`), and Combined
                Length+Pointer Dual Hoisting
    Section 6 — Constructive Negative-Control Counterexamples (5 Guard Necessity
                Proofs: Mutable Aliasing, Loop-Variant Variable, Zero-Trip Trap,
                Non-Fresh Hoist Variable Clobber, PVecRoot Tag Mismatch)
    Section 7 — Executable Kernel Witnesses, Master Soundness Theorem, and
                Zero-Trust Axiom Audit (`#guard_msgs`)

  Verification:
    lean --trust=0 -DwarningAsError=true verify/lean/ZeroAliasLicmHoistSound.lean
-/

namespace ZedVerify.ZeroAliasLicmHoistSound

/-! ============================================================================
    Section 1: Immutable Zero-Aliasing Heap, Flat-Array Headers & Monotonicity
    ============================================================================ -/

/-- SSA / local variable identifier. -/
abbrev Var := Nat

/-- Immutable heap object identifier (index into the append-only heap). -/
abbrev ObjId := Nat

/-- 8-byte aligned byte address of a flat-array payload buffer. -/
abbrev Addr := Nat

/-- Runtime heap `ObjTag` discriminant (mirrors `rt.heap_tags` in ZedC). -/
abbrev ObjTag := Nat

/-- `ObjTag::FlatI64` (`20` in `ssa_flat_licm.zed`). -/
def tagFlatI64 : ObjTag := 20

/-- `ObjTag::FlatF64` (`21` in `ssa_flat_licm.zed`). -/
def tagFlatF64 : ObjTag := 21

/-- `ObjTag::PVecRoot` (`30` — persistent vector after `RC > 1` promotion). -/
def tagPVecRoot : ObjTag := 30

/-- Runtime value domain. -/
inductive Val where
  | intVal  (n : Int)
  | boolVal (b : Bool)
  | arrRef  (oid : ObjId)
  | ptrVal  (addr : Addr)
  | lenVal  (n : Nat)
  deriving DecidableEq, Repr

/-- Immutable flat-array heap object header and payload elements. -/
structure ArrObj where
  objTag  : ObjTag
  dataPtr : Addr
  len     : Nat
  elems   : List Int
  deriving DecidableEq, Repr

/-- Well-formedness of an array object: header length matches payload length
    and payload base pointer is 8-byte aligned. -/
def ArrObj.wf (o : ArrObj) : Prop :=
  o.len = o.elems.length ∧ o.dataPtr % 8 = 0

/-- Append-only immutable heap: existing object IDs are never mutated in place. -/
abbrev Heap := List ArrObj

/-- Monotonicity relation between heaps: every object allocated in `h₁` persists
    verbatim at the same `ObjId` in `h₂`. This is the semantic formalization of
    Zed's immutable zero-aliasing guarantee. -/
def HeapMonotone (h₁ h₂ : Heap) : Prop :=
  ∀ (oid : ObjId) (obj : ArrObj), h₁[oid]? = some obj → h₂[oid]? = some obj

theorem heapMonotone_refl (h : Heap) : HeapMonotone h h :=
  fun _ _ hget => hget

theorem heapMonotone_trans {h₁ h₂ h₃ : Heap}
    (h12 : HeapMonotone h₁ h₂) (h23 : HeapMonotone h₂ h₃) :
    HeapMonotone h₁ h₃ :=
  fun oid obj hget => h23 oid obj (h12 oid obj hget)

/-- Appending a newly allocated immutable object strictly preserves all existing
    objects in the heap. -/
theorem heapMonotone_append (h : Heap) (obj : ArrObj) :
    HeapMonotone h (h ++ [obj]) := by
  intro oid o hget
  have hlt : oid < h.length := by
    cases hcmp : Nat.decLt oid h.length with
    | isTrue hlt => exact hlt
    | isFalse hge =>
      have hge' : h.length ≤ oid := Nat.le_of_not_lt hge
      rw [List.getElem?_eq_none hge'] at hget
      cases hget
  rw [List.getElem?_append_left hlt]
  exact hget

/-- Computes a strictly fresh, 8-byte aligned data pointer above all existing
    array payload pointers in `h`. -/
def maxDataPtr : Heap → Addr
  | [] => 0
  | o :: rest => Nat.max o.dataPtr (maxDataPtr rest)

def freshDataPtr (h : Heap) : Addr :=
  ((maxDataPtr h / 8) + 1) * 8

theorem maxDataPtr_ge_of_mem {h : Heap} {o : ArrObj} (hmem : o ∈ h) :
    o.dataPtr ≤ maxDataPtr h := by
  induction h with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [maxDataPtr]
    cases hmem with
    | head => exact Nat.le_max_left _ _
    | tail _ htl => exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

theorem freshDataPtr_gt_max (h : Heap) : maxDataPtr h < freshDataPtr h := by
  unfold freshDataPtr
  let m : Nat := maxDataPtr h
  have hdiv : 8 * (m / 8) + m % 8 = m := Nat.div_add_mod m 8
  have hmod : m % 8 < 8 := Nat.mod_lt m (by decide)
  change m < ((m / 8) + 1) * 8
  omega

theorem freshDataPtr_gt_of_mem {h : Heap} {o : ArrObj} (hmem : o ∈ h) :
    o.dataPtr < freshDataPtr h :=
  Nat.lt_of_le_of_lt (maxDataPtr_ge_of_mem hmem) (freshDataPtr_gt_max h)

theorem freshDataPtr_aligned (h : Heap) : freshDataPtr h % 8 = 0 := by
  unfold freshDataPtr
  exact Nat.mul_mod_left ((maxDataPtr h / 8) + 1) 8

/-- Allocates a new immutable array object in `h` at a fresh `ObjId` and fresh
    8-byte aligned `dataPtr`, returning `(newOid, newHeap)`. -/
def allocArr (h : Heap) (tag : ObjTag) (elems : List Int) : ObjId × Heap :=
  let obj : ArrObj := {
    objTag  := tag
    dataPtr := freshDataPtr h
    len     := elems.length
    elems   := elems
  }
  (h.length, h ++ [obj])

theorem allocArr_heapMono (h : Heap) (tag : ObjTag) (elems : List Int) :
    HeapMonotone h (allocArr h tag elems).2 :=
  heapMonotone_append h _

/-- Lookup an array object by its raw payload `dataPtr` (models flat-memory
    dereference from a hoisted base pointer). -/
def findByDataPtr (h : Heap) (addr : Addr) : Option ArrObj :=
  h.find? (fun o => o.dataPtr == addr)

/-- `findByDataPtr` is monotone under `h ++ [obj]`: any previously resolvable
    pointer continues to resolve to the exact same immutable array object. -/
theorem findByDataPtr_append (h : Heap) (newObj : ArrObj) (addr : Addr) (o : ArrObj)
    (hfind : findByDataPtr h addr = some o) :
    findByDataPtr (h ++ [newObj]) addr = some o := by
  unfold findByDataPtr at *
  rw [List.find?_append, hfind]
  rfl

/-- Heap pointer injectivity: distinct `ObjId`s have distinct `dataPtr`s. -/
def HeapPtrInjective (h : Heap) : Prop :=
  ∀ (i j : ObjId) (o₁ o₂ : ArrObj), h[i]? = some o₁ → h[j]? = some o₂ → o₁.dataPtr = o₂.dataPtr → i = j

theorem heapPtrInjective_empty : HeapPtrInjective [] := by
  intro i _ _ _ hi
  cases hi

/-- Helper: if `h[i]? = some o`, then `o ∈ h`. -/
theorem mem_of_getElem?_eq_some {α : Type} {l : List α} {i : Nat} {a : α}
    (h : l[i]? = some a) : a ∈ l := by
  induction l generalizing i with
  | nil => cases h
  | cons hd tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero] at h
      injection h with heq
      rw [heq]
      exact List.Mem.head _
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      exact List.Mem.tail _ (ih h)

/-- Helper: if `l.find? p = some o`, then `p o = true` and `o ∈ l`. -/
theorem find?_eq_some_iff_mem_and_pred {α : Type} {l : List α} {p : α → Bool} {a : α}
    (h : l.find? p = some a) : a ∈ l ∧ p a = true := by
  induction l with
  | nil => cases h
  | cons hd tl ih =>
    simp only [List.find?_cons] at h
    cases hp : p hd with
    | true =>
      rw [hp] at h
      injection h with heq
      subst heq
      exact ⟨List.Mem.head _, hp⟩
    | false =>
      rw [hp] at h
      have ⟨hmem, hpa⟩ := ih h
      exact ⟨List.Mem.tail _ hmem, hpa⟩

/-- Helper: if `o ∈ l`, then there exists `i` with `l[i]? = some o`. -/
theorem exists_getElem?_of_mem {α : Type} {l : List α} {a : α}
    (h : a ∈ l) : ∃ (i : Nat), l[i]? = some a := by
  induction l with
  | nil => cases h
  | cons hd tl ih =>
    cases h with
    | head => exact ⟨0, rfl⟩
    | tail _ htl =>
      have ⟨k, hk⟩ := ih htl
      exact ⟨k + 1, hk⟩

/-- Under `HeapPtrInjective h`, resolving `obj.dataPtr` via `findByDataPtr`
    returns the exact immutable `ArrObj` stored at `oid`. -/
theorem findByDataPtr_of_getElem? {h : Heap} (hinj : HeapPtrInjective h)
    {oid : ObjId} {obj : ArrObj} (hget : h[oid]? = some obj) :
    findByDataPtr h obj.dataPtr = some obj := by
  unfold findByDataPtr
  have hmem : obj ∈ h := mem_of_getElem?_eq_some hget
  have hne : h.find? (fun o => o.dataPtr == obj.dataPtr) ≠ none := by
    intro hnone
    have hfalse := List.find?_eq_none.mp hnone obj hmem
    simp at hfalse
  cases hres : h.find? (fun o => o.dataPtr == obj.dataPtr) with
  | none => exact absurd hres hne
  | some found =>
    have ⟨hfmem, hfp⟩ := find?_eq_some_iff_mem_and_pred hres
    have heqPtr : found.dataPtr = obj.dataPtr := by
      simp at hfp
      exact hfp
    have ⟨j, hj⟩ := exists_getElem?_of_mem hfmem
    have hij : j = oid := hinj j oid found obj hj hget heqPtr
    subst hij
    rw [hget] at hj
    injection hj with hobj
    rw [hobj]

/-- `allocArr` preserves `HeapPtrInjective` because `freshDataPtr h` is strictly
    greater than every existing `dataPtr` in `h`. -/
theorem allocArr_preserves_ptrInjective {h : Heap} (hinj : HeapPtrInjective h)
    (tag : ObjTag) (elems : List Int) :
    HeapPtrInjective (allocArr h tag elems).2 := by
  intro i j o₁ o₂ hi hj hptr
  simp only [allocArr] at hi hj
  by_cases hlt1 : i < h.length
  · rw [List.getElem?_append_left hlt1] at hi
    by_cases hlt2 : j < h.length
    · rw [List.getElem?_append_left hlt2] at hj
      exact hinj i j o₁ o₂ hi hj hptr
    · have hge2 : h.length ≤ j := Nat.le_of_not_lt hlt2
      rw [List.getElem?_append_right hge2] at hj
      cases hjdiff : j - h.length with
      | zero =>
        rw [hjdiff] at hj
        simp at hj
        subst hj
        have hlt := freshDataPtr_gt_of_mem (mem_of_getElem?_eq_some hi)
        exact absurd hptr (Nat.ne_of_lt hlt)
      | succ k =>
        rw [hjdiff] at hj
        simp at hj
  · have hge1 : h.length ≤ i := Nat.le_of_not_lt hlt1
    rw [List.getElem?_append_right hge1] at hi
    cases hidiff : i - h.length with
    | zero =>
      rw [hidiff] at hi
      simp at hi
      subst hi
      by_cases hlt2 : j < h.length
      · rw [List.getElem?_append_left hlt2] at hj
        have hlt := freshDataPtr_gt_of_mem (mem_of_getElem?_eq_some hj)
        exact absurd hptr.symm (Nat.ne_of_lt hlt)
      · have hge2 : h.length ≤ j := Nat.le_of_not_lt hlt2
        rw [List.getElem?_append_right hge2] at hj
        cases hjdiff : j - h.length with
        | zero =>
          have hiEq : i = h.length := Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp hidiff) hge1
          have hjEq : j = h.length := Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp hjdiff) hge2
          exact hiEq.trans hjEq.symm
        | succ k =>
          rw [hjdiff] at hj
          simp at hj
    | succ k =>
      rw [hidiff] at hi
      simp at hi

/-- Stronger heap monotonicity relation that also preserves `findByDataPtr`
    resolutions (automatically satisfied by every append-only `allocArr` step). -/
def HeapExtends (h₁ h₂ : Heap) : Prop :=
  HeapMonotone h₁ h₂ ∧
  (∀ addr o, findByDataPtr h₁ addr = some o → findByDataPtr h₂ addr = some o)

theorem heapExtends_refl (h : Heap) : HeapExtends h h :=
  ⟨heapMonotone_refl h, fun _ _ hf => hf⟩

theorem heapExtends_trans {h₁ h₂ h₃ : Heap}
    (h12 : HeapExtends h₁ h₂) (h23 : HeapExtends h₂ h₃) :
    HeapExtends h₁ h₃ :=
  ⟨heapMonotone_trans h12.1 h23.1, fun addr o hf => h23.2 addr o (h12.2 addr o hf)⟩

theorem heapExtends_append (h : Heap) (obj : ArrObj) :
    HeapExtends h (h ++ [obj]) :=
  ⟨heapMonotone_append h obj, fun addr o hf => findByDataPtr_append h obj addr o hf⟩

theorem allocArr_heapExtends (h : Heap) (tag : ObjTag) (elems : List Int) :
    HeapExtends h (allocArr h tag elems).2 :=
  heapExtends_append h _

/-! ============================================================================
    Section 2: Environment, Pure Expressions & Zero-Aliasing Frame Invariance
    ============================================================================ -/

/-- Computable variable environment as a finite association list. -/
abbrev Env := List (Var × Val)

/-- Variable lookup in `Env`. -/
def envGet : Env → Var → Option Val
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else envGet rest x

/-- Variable binding update in `Env`. -/
def envSet (env : Env) (x : Var) (v : Val) : Env :=
  (x, v) :: env

theorem envGet_envSet_self (env : Env) (x : Var) (v : Val) :
    envGet (envSet env x v) x = some v := by
  simp [envSet, envGet]

theorem envGet_envSet_ne (env : Env) {x y : Var} (hne : x ≠ y) (v : Val) :
    envGet (envSet env x v) y = envGet env y := by
  simp [envSet, envGet, beq_false_of_ne hne]

/-- Two environments agree on all variables in `vars`. -/
def EnvAgreeOn (vars : List Var) (e₁ e₂ : Env) : Prop :=
  ∀ x, x ∈ vars → envGet e₁ x = envGet e₂ x

/-- Two environments agree on every variable except possibly `hoistVar`. -/
def EnvAgreeExcept (hoistVar : Var) (e₁ e₂ : Env) : Prop :=
  ∀ x, x ≠ hoistVar → envGet e₁ x = envGet e₂ x

theorem envAgreeExcept_refl (hoistVar : Var) (e : Env) :
    EnvAgreeExcept hoistVar e e :=
  fun _ _ => rfl

theorem envAgreeExcept_envSet_hoistVar (hoistVar : Var) (e : Env) (v : Val) :
    EnvAgreeExcept hoistVar e (envSet e hoistVar v) := by
  intro x hne
  rw [envGet_envSet_ne e (Ne.symm hne)]

theorem envAgreeExcept_envSet_other {hoistVar dst : Var} {e₁ e₂ : Env}
    (hagree : EnvAgreeExcept hoistVar e₁ e₂) (_hne : dst ≠ hoistVar) (v : Val) :
    EnvAgreeExcept hoistVar (envSet e₁ dst v) (envSet e₂ dst v) := by
  intro x hx
  by_cases hdx : dst = x
  · subst hdx
    rw [envGet_envSet_self, envGet_envSet_self]
  · rw [envGet_envSet_ne _ hdx, envGet_envSet_ne _ hdx]
    exact hagree x hx

/-- Pure and potentially-trapping expression AST covering scalar ALU,
    flat-array header queries (`arrLen`, `arrDataPtr`, `arrTag`, `arrEffLen`),
    checked element loads (`arrGet`), hoisted pointer loads (`ptrLoad`), and
    potentially-trapping integer division (`divUnsafe`). -/
inductive Expr where
  | constInt   (n : Int)
  | constBool  (b : Bool)
  | var        (x : Var)
  | add        (e₁ e₂ : Expr)
  | sub        (e₁ e₂ : Expr)
  | mul        (e₁ e₂ : Expr)
  | lt         (e₁ e₂ : Expr)
  | eq         (e₁ e₂ : Expr)
  | arrLen     (a : Var)
  | arrDataPtr (a : Var)
  | arrTag     (a : Var)
  | arrEffLen  (a : Var) (wantTag : ObjTag)
  | arrGet     (a : Var) (idx : Expr)
  | ptrLoad    (ptrExpr : Expr) (idx : Expr)
  | divUnsafe  (e₁ e₂ : Expr)
  deriving DecidableEq, Repr

/-- Free variables read by an expression. -/
def exprVars : Expr → List Var
  | .constInt _      => []
  | .constBool _     => []
  | .var x           => [x]
  | .add e₁ e₂       => exprVars e₁ ++ exprVars e₂
  | .sub e₁ e₂       => exprVars e₁ ++ exprVars e₂
  | .mul e₁ e₂       => exprVars e₁ ++ exprVars e₂
  | .lt e₁ e₂        => exprVars e₁ ++ exprVars e₂
  | .eq e₁ e₂        => exprVars e₁ ++ exprVars e₂
  | .arrLen a        => [a]
  | .arrDataPtr a    => [a]
  | .arrTag a        => [a]
  | .arrEffLen a _   => [a]
  | .arrGet a idx    => a :: exprVars idx
  | .ptrLoad p idx   => exprVars p ++ exprVars idx
  | .divUnsafe e₁ e₂ => exprVars e₁ ++ exprVars e₂

/-- Pure expression evaluator returning `none` on trap (division by zero,
    out-of-bounds access, unbound variable, or type mismatch). -/
def evalExpr (env : Env) (h : Heap) : Expr → Option Val
  | .constInt n  => some (.intVal n)
  | .constBool b => some (.boolVal b)
  | .var x       => envGet env x
  | .add e₁ e₂   =>
      match evalExpr env h e₁, evalExpr env h e₂ with
      | some (.intVal a), some (.intVal b) => some (.intVal (a + b))
      | _, _ => none
  | .sub e₁ e₂   =>
      match evalExpr env h e₁, evalExpr env h e₂ with
      | some (.intVal a), some (.intVal b) => some (.intVal (a - b))
      | _, _ => none
  | .mul e₁ e₂   =>
      match evalExpr env h e₁, evalExpr env h e₂ with
      | some (.intVal a), some (.intVal b) => some (.intVal (a * b))
      | _, _ => none
  | .lt e₁ e₂    =>
      match evalExpr env h e₁, evalExpr env h e₂ with
      | some (.intVal a), some (.intVal b) => some (.boolVal (decide (a < b)))
      | some (.intVal a), some (.lenVal b) => some (.boolVal (decide (a < Int.ofNat b)))
      | _, _ => none
  | .eq e₁ e₂    =>
      match evalExpr env h e₁, evalExpr env h e₂ with
      | some v₁, some v₂ => some (.boolVal (v₁ == v₂))
      | _, _ => none
  | .arrLen a    =>
      match envGet env a with
      | some (.arrRef oid) =>
          match h[oid]? with
          | some obj => some (.lenVal obj.len)
          | none => none
      | _ => none
  | .arrDataPtr a =>
      match envGet env a with
      | some (.arrRef oid) =>
          match h[oid]? with
          | some obj => some (.ptrVal obj.dataPtr)
          | none => none
      | _ => none
  | .arrTag a =>
      match envGet env a with
      | some (.arrRef oid) =>
          match h[oid]? with
          | some obj => some (.intVal (Int.ofNat obj.objTag))
          | none => none
      | _ => none
  | .arrEffLen a wantTag =>
      match envGet env a with
      | some (.arrRef oid) =>
          match h[oid]? with
          | some obj =>
              if obj.objTag == wantTag then some (.lenVal obj.len)
              else some (.lenVal 0)
          | none => none
      | _ => none
  | .arrGet a idx =>
      match envGet env a, evalExpr env h idx with
      | some (.arrRef oid), some (.intVal i) =>
          if 0 ≤ i then
            let k := i.toNat
            match h[oid]? with
            | some obj =>
                if k < obj.len then
                  match obj.elems[k]? with
                  | some v => some (.intVal v)
                  | none => none
                else none
            | none => none
          else none
      | _, _ => none
  | .ptrLoad ptrExpr idx =>
      match evalExpr env h ptrExpr, evalExpr env h idx with
      | some (.ptrVal addr), some (.intVal i) =>
          if 0 ≤ i then
            let k := i.toNat
            match findByDataPtr h addr with
            | some obj =>
                if k < obj.len then
                  match obj.elems[k]? with
                  | some v => some (.intVal v)
                  | none => none
                else none
            | none => none
          else none
      | _, _ => none
  | .divUnsafe e₁ e₂ =>
      match evalExpr env h e₁, evalExpr env h e₂ with
      | some (.intVal a), some (.intVal b) =>
          if b == 0 then none else some (.intVal (a / b))
      | _, _ => none

/-- **Core Zero-Aliasing & Frame Invariance Theorem**:
    If `evalExpr env₁ h₁ e = some v`, `h₂` monotonically extends `h₁`
    (`HeapExtends h₁ h₂`), and `env₁` agrees with `env₂` on all variables read
    by `e`, then `evalExpr env₂ h₂ e = some v`. -/
theorem evalExpr_mono_frame {env₁ env₂ : Env} {h₁ h₂ : Heap} {e : Expr} {v : Val}
    (hext : HeapExtends h₁ h₂)
    (hagree : EnvAgreeOn (exprVars e) env₁ env₂)
    (heval : evalExpr env₁ h₁ e = some v) :
    evalExpr env₂ h₂ e = some v := by
  induction e generalizing v with
  | constInt n => exact heval
  | constBool b => exact heval
  | var x =>
    simp only [evalExpr] at heval ⊢
    rw [← hagree x (List.Mem.head _)]
    exact heval
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [evalExpr] at heval ⊢
    have ha₁ : EnvAgreeOn (exprVars e₁) env₁ env₂ :=
      fun x hx => hagree x (List.mem_append_left _ hx)
    have ha₂ : EnvAgreeOn (exprVars e₂) env₁ env₂ :=
      fun x hx => hagree x (List.mem_append_right _ hx)
    cases h1 : evalExpr env₁ h₁ e₁ with
    | none => rw [h1] at heval; cases heval
    | some v₁ =>
      rw [h1] at heval
      cases v₁ with
      | intVal a =>
        cases h2 : evalExpr env₁ h₁ e₂ with
        | none => rw [h2] at heval; cases heval
        | some v₂ =>
          rw [h2] at heval
          cases v₂ with
          | intVal b =>
            rw [ih₁ ha₁ h1, ih₂ ha₂ h2]
            exact heval
          | _ => cases heval
      | _ => cases heval
  | sub e₁ e₂ ih₁ ih₂ =>
    simp only [evalExpr] at heval ⊢
    have ha₁ : EnvAgreeOn (exprVars e₁) env₁ env₂ :=
      fun x hx => hagree x (List.mem_append_left _ hx)
    have ha₂ : EnvAgreeOn (exprVars e₂) env₁ env₂ :=
      fun x hx => hagree x (List.mem_append_right _ hx)
    cases h1 : evalExpr env₁ h₁ e₁ with
    | none => rw [h1] at heval; cases heval
    | some v₁ =>
      rw [h1] at heval
      cases v₁ with
      | intVal a =>
        cases h2 : evalExpr env₁ h₁ e₂ with
        | none => rw [h2] at heval; cases heval
        | some v₂ =>
          rw [h2] at heval
          cases v₂ with
          | intVal b =>
            rw [ih₁ ha₁ h1, ih₂ ha₂ h2]
            exact heval
          | _ => cases heval
      | _ => cases heval
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [evalExpr] at heval ⊢
    have ha₁ : EnvAgreeOn (exprVars e₁) env₁ env₂ :=
      fun x hx => hagree x (List.mem_append_left _ hx)
    have ha₂ : EnvAgreeOn (exprVars e₂) env₁ env₂ :=
      fun x hx => hagree x (List.mem_append_right _ hx)
    cases h1 : evalExpr env₁ h₁ e₁ with
    | none => rw [h1] at heval; cases heval
    | some v₁ =>
      rw [h1] at heval
      cases v₁ with
      | intVal a =>
        cases h2 : evalExpr env₁ h₁ e₂ with
        | none => rw [h2] at heval; cases heval
        | some v₂ =>
          rw [h2] at heval
          cases v₂ with
          | intVal b =>
            rw [ih₁ ha₁ h1, ih₂ ha₂ h2]
            exact heval
          | _ => cases heval
      | _ => cases heval
  | lt e₁ e₂ ih₁ ih₂ =>
    simp only [evalExpr] at heval ⊢
    have ha₁ : EnvAgreeOn (exprVars e₁) env₁ env₂ :=
      fun x hx => hagree x (List.mem_append_left _ hx)
    have ha₂ : EnvAgreeOn (exprVars e₂) env₁ env₂ :=
      fun x hx => hagree x (List.mem_append_right _ hx)
    cases h1 : evalExpr env₁ h₁ e₁ with
    | none => rw [h1] at heval; cases heval
    | some v₁ =>
      rw [h1] at heval
      cases v₁ with
      | intVal a =>
        cases h2 : evalExpr env₁ h₁ e₂ with
        | none => rw [h2] at heval; cases heval
        | some v₂ =>
          rw [h2] at heval
          cases v₂ with
          | intVal b =>
            rw [ih₁ ha₁ h1, ih₂ ha₂ h2]
            exact heval
          | lenVal b =>
            rw [ih₁ ha₁ h1, ih₂ ha₂ h2]
            exact heval
          | _ => cases heval
      | _ => cases heval
  | eq e₁ e₂ ih₁ ih₂ =>
    simp only [evalExpr] at heval ⊢
    have ha₁ : EnvAgreeOn (exprVars e₁) env₁ env₂ :=
      fun x hx => hagree x (List.mem_append_left _ hx)
    have ha₂ : EnvAgreeOn (exprVars e₂) env₁ env₂ :=
      fun x hx => hagree x (List.mem_append_right _ hx)
    cases h1 : evalExpr env₁ h₁ e₁ with
    | none => rw [h1] at heval; cases heval
    | some v₁ =>
      rw [h1] at heval
      cases h2 : evalExpr env₁ h₁ e₂ with
      | none => rw [h2] at heval; cases heval
      | some v₂ =>
        rw [h2] at heval
        rw [ih₁ ha₁ h1, ih₂ ha₂ h2]
        exact heval
  | arrLen a =>
    simp only [evalExpr] at heval ⊢
    rw [← hagree a (List.Mem.head _)]
    cases ha : envGet env₁ a with
    | none => rw [ha] at heval; cases heval
    | some va =>
      rw [ha] at heval
      cases va with
      | arrRef oid =>
        dsimp only at heval ⊢
        cases ho : h₁[oid]? with
        | none => rw [ho] at heval; cases heval
        | some obj =>
          rw [ho] at heval
          rw [hext.1 oid obj ho]
          exact heval
      | _ => cases heval
  | arrDataPtr a =>
    simp only [evalExpr] at heval ⊢
    rw [← hagree a (List.Mem.head _)]
    cases ha : envGet env₁ a with
    | none => rw [ha] at heval; cases heval
    | some va =>
      rw [ha] at heval
      cases va with
      | arrRef oid =>
        dsimp only at heval ⊢
        cases ho : h₁[oid]? with
        | none => rw [ho] at heval; cases heval
        | some obj =>
          rw [ho] at heval
          rw [hext.1 oid obj ho]
          exact heval
      | _ => cases heval
  | arrTag a =>
    simp only [evalExpr] at heval ⊢
    rw [← hagree a (List.Mem.head _)]
    cases ha : envGet env₁ a with
    | none => rw [ha] at heval; cases heval
    | some va =>
      rw [ha] at heval
      cases va with
      | arrRef oid =>
        dsimp only at heval ⊢
        cases ho : h₁[oid]? with
        | none => rw [ho] at heval; cases heval
        | some obj =>
          rw [ho] at heval
          rw [hext.1 oid obj ho]
          exact heval
      | _ => cases heval
  | arrEffLen a wantTag =>
    simp only [evalExpr] at heval ⊢
    rw [← hagree a (List.Mem.head _)]
    cases ha : envGet env₁ a with
    | none => rw [ha] at heval; cases heval
    | some va =>
      rw [ha] at heval
      cases va with
      | arrRef oid =>
        dsimp only at heval ⊢
        cases ho : h₁[oid]? with
        | none => rw [ho] at heval; cases heval
        | some obj =>
          rw [ho] at heval
          rw [hext.1 oid obj ho]
          exact heval
      | _ => cases heval
  | arrGet a idx ih =>
    simp only [evalExpr] at heval ⊢
    rw [← hagree a (List.Mem.head _)]
    have haIdx : EnvAgreeOn (exprVars idx) env₁ env₂ :=
      fun x hx => hagree x (List.Mem.tail _ hx)
    cases ha : envGet env₁ a with
    | none => rw [ha] at heval; cases heval
    | some va =>
      rw [ha] at heval
      cases va with
      | arrRef oid =>
        cases hi : evalExpr env₁ h₁ idx with
        | none => rw [hi] at heval; cases heval
        | some vi =>
          rw [hi] at heval
          cases vi with
          | intVal i =>
            rw [ih haIdx hi]
            by_cases hnn : 0 ≤ i
            · simp only [hnn, ↓reduceIte] at heval ⊢
              cases ho : h₁[oid]? with
              | none => rw [ho] at heval; cases heval
              | some obj =>
                rw [ho] at heval
                rw [hext.1 oid obj ho]
                exact heval
            · simp only [hnn, ↓reduceIte] at heval
              cases heval
          | _ => cases heval
      | _ => cases heval
  | ptrLoad p idx ihp ihi =>
    simp only [evalExpr] at heval ⊢
    have hap : EnvAgreeOn (exprVars p) env₁ env₂ :=
      fun x hx => hagree x (List.mem_append_left _ hx)
    have hai : EnvAgreeOn (exprVars idx) env₁ env₂ :=
      fun x hx => hagree x (List.mem_append_right _ hx)
    cases hp : evalExpr env₁ h₁ p with
    | none => rw [hp] at heval; cases heval
    | some vp =>
      rw [hp] at heval
      cases vp with
      | ptrVal addr =>
        cases hi : evalExpr env₁ h₁ idx with
        | none => rw [hi] at heval; cases heval
        | some vi =>
          rw [hi] at heval
          cases vi with
          | intVal i =>
            rw [ihp hap hp, ihi hai hi]
            by_cases hnn : 0 ≤ i
            · simp only [hnn, ↓reduceIte] at heval ⊢
              cases hf : findByDataPtr h₁ addr with
              | none => rw [hf] at heval; cases heval
              | some obj =>
                rw [hf] at heval
                rw [hext.2 addr obj hf]
                exact heval
            · simp only [hnn, ↓reduceIte] at heval
              cases heval
          | _ => cases heval
      | _ => cases heval
  | divUnsafe e₁ e₂ ih₁ ih₂ =>
    simp only [evalExpr] at heval ⊢
    have ha₁ : EnvAgreeOn (exprVars e₁) env₁ env₂ :=
      fun x hx => hagree x (List.mem_append_left _ hx)
    have ha₂ : EnvAgreeOn (exprVars e₂) env₁ env₂ :=
      fun x hx => hagree x (List.mem_append_right _ hx)
    cases h1 : evalExpr env₁ h₁ e₁ with
    | none => rw [h1] at heval; cases heval
    | some v₁ =>
      rw [h1] at heval
      cases v₁ with
      | intVal a =>
        cases h2 : evalExpr env₁ h₁ e₂ with
        | none => rw [h2] at heval; cases heval
        | some v₂ =>
          rw [h2] at heval
          cases v₂ with
          | intVal b =>
            rw [ih₁ ha₁ h1, ih₂ ha₂ h2]
            exact heval
          | _ => cases heval
      | _ => cases heval

/-! ============================================================================
    Section 3: Structured Loop IR, Observable Traces & Frame Preservation
    ============================================================================ -/

/-- Observable trace event emitted during program execution. -/
inductive TraceEvent where
  | emitVal (v : Val)
  deriving DecidableEq, Repr

/-- Machine state: variable environment, immutable heap, and observable trace. -/
structure State where
  env   : Env
  heap  : Heap
  trace : List TraceEvent
  deriving DecidableEq, Repr

/-- Execution outcome distinguishing normal termination, runtime trap, and
    fuel exhaustion (modeling arbitrary / non-terminating loops with exact
    prefix traces). -/
inductive Outcome where
  | ok        (st : State)
  | trapped   (trace : List TraceEvent)
  | outOfFuel (trace : List TraceEvent)
  deriving DecidableEq, Repr

/-- Imperative / structured `Theta`-body statement IR. -/
inductive Stmt where
  | skip
  | assign     (dst : Var) (rhs : Expr)
  | arrSetBind (dst : Var) (srcArr : Var) (idx : Expr) (val : Expr)
  | emit       (e : Expr)
  | seq        (s₁ s₂ : Stmt)
  | ite        (cond : Expr) (tBranch fBranch : Stmt)
  deriving DecidableEq, Repr

/-- Variables written (bound) by a statement. -/
def writtenVars : Stmt → List Var
  | .skip                   => []
  | .assign dst _           => [dst]
  | .arrSetBind dst _ _ _   => [dst]
  | .emit _                 => []
  | .seq s₁ s₂              => writtenVars s₁ ++ writtenVars s₂
  | .ite _ t f              => writtenVars t ++ writtenVars f

/-- Variables read by a statement. -/
def stmtReadVars : Stmt → List Var
  | .skip                      => []
  | .assign _ rhs              => exprVars rhs
  | .arrSetBind _ src idx val  => src :: (exprVars idx ++ exprVars val)
  | .emit e                    => exprVars e
  | .seq s₁ s₂                 => stmtReadVars s₁ ++ stmtReadVars s₂
  | .ite c t f                 => exprVars c ++ stmtReadVars t ++ stmtReadVars f

/-- Functional list element update for immutable copy-on-write array set. -/
def listSet : List Int → Nat → Int → List Int
  | [], _, _ => []
  | _ :: tl, 0, v => v :: tl
  | hd :: tl, k + 1, v => hd :: listSet tl k v

/-- Big-step statement semantics preserving immutable zero-aliasing:
    `arrSetBind` allocates a fresh `ArrObj` in `heap` and binds `dst` to it
    without mutating any existing `ObjId`. -/
def execStmt (s : Stmt) (st : State) : Outcome :=
  match s with
  | .skip => .ok st
  | .assign dst rhs =>
      match evalExpr st.env st.heap rhs with
      | some v => .ok { st with env := envSet st.env dst v }
      | none   => .trapped st.trace
  | .arrSetBind dst srcArr idx val =>
      match envGet st.env srcArr, evalExpr st.env st.heap idx, evalExpr st.env st.heap val with
      | some (.arrRef oid), some (.intVal i), some (.intVal v) =>
          if 0 ≤ i then
            let k := i.toNat
            match st.heap[oid]? with
            | some obj =>
                if k < obj.len then
                  let newElems := listSet obj.elems k v
                  let (newOid, newHeap) := allocArr st.heap obj.objTag newElems
                  .ok { st with env := envSet st.env dst (.arrRef newOid), heap := newHeap }
                else .trapped st.trace
            | none => .trapped st.trace
          else .trapped st.trace
      | _, _, _ => .trapped st.trace
  | .emit e =>
      match evalExpr st.env st.heap e with
      | some v => .ok { st with trace := st.trace ++ [.emitVal v] }
      | none   => .trapped st.trace
  | .seq s₁ s₂ =>
      match execStmt s₁ st with
      | .ok st₁        => execStmt s₂ st₁
      | .trapped tr    => .trapped tr
      | .outOfFuel tr  => .outOfFuel tr
  | .ite cond tBranch fBranch =>
      match evalExpr st.env st.heap cond with
      | some (.boolVal true)  => execStmt tBranch st
      | some (.boolVal false) => execStmt fBranch st
      | _                     => .trapped st.trace

/-- Arbitrary-iteration structured loop semantics (`while cond do body`),
    indexed by `fuel : Nat` so both terminating (0-trip, 1-trip, N-trip) and
    non-terminating loops are handled with exact observable traces. -/
def execLoop : Nat → Expr → Stmt → State → Outcome
  | 0, _, _, st => .outOfFuel st.trace
  | fuel + 1, cond, body, st =>
      match evalExpr st.env st.heap cond with
      | some (.boolVal false) => .ok st
      | some (.boolVal true)  =>
          match execStmt body st with
          | .ok st'       => execLoop fuel cond body st'
          | .trapped tr   => .trapped tr
          | .outOfFuel tr => .outOfFuel tr
      | _ => .trapped st.trace

/-- Every statement execution monotonically extends the heap (`HeapExtends`),
    preserves `HeapPtrInjective`, and leaves every unwritten variable untouched. -/
theorem execStmt_invariants (s : Stmt) (st st' : State)
    (hok : execStmt s st = .ok st') :
    HeapExtends st.heap st'.heap ∧
    (HeapPtrInjective st.heap → HeapPtrInjective st'.heap) ∧
    (∀ x, x ∉ writtenVars s → envGet st'.env x = envGet st.env x) := by
  induction s generalizing st st' with
  | skip =>
    simp only [execStmt] at hok
    injection hok with heq
    subst heq
    exact ⟨heapExtends_refl _, id, fun _ _ => rfl⟩
  | assign dst rhs =>
    simp only [execStmt] at hok
    cases hr : evalExpr st.env st.heap rhs with
    | none => rw [hr] at hok; cases hok
    | some v =>
      rw [hr] at hok
      injection hok with heq
      subst heq
      refine ⟨heapExtends_refl _, id, ?_⟩
      intro x hx
      have hne : dst ≠ x := fun h => hx (h ▸ List.Mem.head _)
      exact envGet_envSet_ne st.env hne v
  | arrSetBind dst srcArr idx val =>
    simp only [execStmt] at hok
    cases hs : envGet st.env srcArr with
    | none => rw [hs] at hok; cases hok
    | some vs =>
      rw [hs] at hok
      cases vs with
      | arrRef oid =>
        cases hi : evalExpr st.env st.heap idx with
        | none => rw [hi] at hok; cases hok
        | some vi =>
          rw [hi] at hok
          cases vi with
          | intVal i =>
            cases hv : evalExpr st.env st.heap val with
            | none => rw [hv] at hok; cases hok
            | some vv =>
              rw [hv] at hok
              cases vv with
              | intVal v =>
                by_cases hnn : 0 ≤ i
                · simp only [hnn, ↓reduceIte] at hok
                  cases ho : st.heap[oid]? with
                  | none => rw [ho] at hok; cases hok
                  | some obj =>
                    rw [ho] at hok
                    by_cases hlt : i.toNat < obj.len
                    · simp only [hlt, ↓reduceIte] at hok
                      injection hok with heq
                      subst heq
                      refine ⟨allocArr_heapExtends _ _ _,
                              fun hinj => allocArr_preserves_ptrInjective hinj _ _, ?_⟩
                      intro x hx
                      have hne : dst ≠ x := fun h => hx (h ▸ List.Mem.head _)
                      exact envGet_envSet_ne st.env hne _
                    · simp only [hlt, ↓reduceIte] at hok; cases hok
                · simp only [hnn, ↓reduceIte] at hok; cases hok
              | _ => cases hok
          | _ => cases hok
      | _ => cases hok
  | emit e =>
    simp only [execStmt] at hok
    cases he : evalExpr st.env st.heap e with
    | none => rw [he] at hok; cases hok
    | some v =>
      rw [he] at hok
      injection hok with heq
      subst heq
      exact ⟨heapExtends_refl _, id, fun _ _ => rfl⟩
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [execStmt] at hok
    cases h1 : execStmt s₁ st with
    | ok st₁ =>
      rw [h1] at hok
      have ⟨hext1, hinj1, hunw1⟩ := ih₁ st st₁ h1
      have ⟨hext2, hinj2, hunw2⟩ := ih₂ st₁ st' hok
      refine ⟨heapExtends_trans hext1 hext2, fun h => hinj2 (hinj1 h), ?_⟩
      intro x hx
      have hx1 : x ∉ writtenVars s₁ := fun h => hx (List.mem_append_left _ h)
      have hx2 : x ∉ writtenVars s₂ := fun h => hx (List.mem_append_right _ h)
      rw [hunw2 x hx2, hunw1 x hx1]
    | trapped _ => rw [h1] at hok; cases hok
    | outOfFuel _ => rw [h1] at hok; cases hok
  | ite cond t f iht ihf =>
    simp only [execStmt] at hok
    cases hc : evalExpr st.env st.heap cond with
    | none => rw [hc] at hok; cases hok
    | some vc =>
      rw [hc] at hok
      cases vc with
      | boolVal b =>
        cases b with
        | true =>
          have ⟨hext, hinj, hunw⟩ := iht st st' hok
          exact ⟨hext, hinj, fun x hx => hunw x (fun h => hx (List.mem_append_left _ h))⟩
        | false =>
          have ⟨hext, hinj, hunw⟩ := ihf st st' hok
          exact ⟨hext, hinj, fun x hx => hunw x (fun h => hx (List.mem_append_right _ h))⟩
      | _ => cases hok

/-- **Loop-Level Zero-Aliasing Invariance**:
    If `target` only reads variables not written by `body`, and `target` evaluates
    to `v` before a body step, then after executing `body` it still evaluates to
    the exact same `v`. -/
theorem invariant_expr_preserved_by_stmt {target : Expr} {body : Stmt}
    {st st' : State} {v : Val}
    (hinv : ∀ x, x ∈ exprVars target → x ∉ writtenVars body)
    (heval : evalExpr st.env st.heap target = some v)
    (hok : execStmt body st = .ok st') :
    evalExpr st'.env st'.heap target = some v := by
  have ⟨hext, _, hunw⟩ := execStmt_invariants body st st' hok
  have hagree : EnvAgreeOn (exprVars target) st.env st'.env :=
    fun x hx => (hunw x (hinv x hx)).symm
  exact evalExpr_mono_frame hext hagree heval

/-! ============================================================================
    Section 4: General Pure-Invariant LICM Pass & Trace/Result Bisimulation
    ============================================================================ -/

/-- Replaces every subexpression syntactically equal to `target` with
    `Expr.var hoistVar`. -/
def replaceExpr (target : Expr) (hoistVar : Var) (e : Expr) : Expr :=
  if e == target then .var hoistVar
  else match e with
    | .constInt n      => .constInt n
    | .constBool b     => .constBool b
    | .var x           => .var x
    | .add e₁ e₂       => .add (replaceExpr target hoistVar e₁) (replaceExpr target hoistVar e₂)
    | .sub e₁ e₂       => .sub (replaceExpr target hoistVar e₁) (replaceExpr target hoistVar e₂)
    | .mul e₁ e₂       => .mul (replaceExpr target hoistVar e₁) (replaceExpr target hoistVar e₂)
    | .lt e₁ e₂        => .lt (replaceExpr target hoistVar e₁) (replaceExpr target hoistVar e₂)
    | .eq e₁ e₂        => .eq (replaceExpr target hoistVar e₁) (replaceExpr target hoistVar e₂)
    | .arrLen a        => .arrLen a
    | .arrDataPtr a    => .arrDataPtr a
    | .arrTag a        => .arrTag a
    | .arrEffLen a t   => .arrEffLen a t
    | .arrGet a idx    => .arrGet a (replaceExpr target hoistVar idx)
    | .ptrLoad p idx   => .ptrLoad (replaceExpr target hoistVar p) (replaceExpr target hoistVar idx)
    | .divUnsafe e₁ e₂ => .divUnsafe (replaceExpr target hoistVar e₁) (replaceExpr target hoistVar e₂)

/-- Rewrites every occurrence of `target` inside a statement `s` to read
    `Expr.var hoistVar`. -/
def replaceInStmt (target : Expr) (hoistVar : Var) : Stmt → Stmt
  | .skip                     => .skip
  | .assign dst rhs           => .assign dst (replaceExpr target hoistVar rhs)
  | .arrSetBind dst src i v   =>
      .arrSetBind dst src (replaceExpr target hoistVar i) (replaceExpr target hoistVar v)
  | .emit e                   => .emit (replaceExpr target hoistVar e)
  | .seq s₁ s₂                => .seq (replaceInStmt target hoistVar s₁) (replaceInStmt target hoistVar s₂)
  | .ite c t f                =>
      .ite (replaceExpr target hoistVar c)
           (replaceInStmt target hoistVar t)
           (replaceInStmt target hoistVar f)

/-- Hoisted loop execution: evaluates `target` once in the loop preheader
    (`assign hoistVar target`), then executes the rewritten loop. -/
def execHoistedLoop (fuel : Nat) (target : Expr) (hoistVar : Var)
    (cond : Expr) (body : Stmt) (st : State) : Outcome :=
  match execStmt (.assign hoistVar target) st with
  | .ok stPre     => execLoop fuel (replaceExpr target hoistVar cond) (replaceInStmt target hoistVar body) stPre
  | .trapped tr   => .trapped tr
  | .outOfFuel tr => .outOfFuel tr

/-- Outcome equivalence up to the fresh hoisted variable `hoistVar`:
    - Exact identical termination status (`ok` / `trapped` / `outOfFuel`)
    - Exact identical observable trace (`trace`)
    - Exact identical final heap (`heap`)
    - Exact identical final value of EVERY program variable `x ≠ hoistVar`. -/
def OutcomeEquivExcept (hoistVar : Var) : Outcome → Outcome → Prop
  | .ok st₁, .ok st₂ =>
      st₁.trace = st₂.trace ∧
      st₁.heap = st₂.heap ∧
      EnvAgreeExcept hoistVar st₁.env st₂.env
  | .trapped tr₁, .trapped tr₂ => tr₁ = tr₂
  | .outOfFuel tr₁, .outOfFuel tr₂ => tr₁ = tr₂
  | _, _ => False

theorem outcomeEquivExcept_refl (hoistVar : Var) (o : Outcome) :
    OutcomeEquivExcept hoistVar o o := by
  cases o with
  | ok st => exact ⟨rfl, rfl, envAgreeExcept_refl hoistVar st.env⟩
  | trapped _ => rfl
  | outOfFuel _ => rfl

/-- Fail-closed static LICM safety predicate `CanHoist`:
    1. `hoistVar` is fresh (not written or read by `body` or `cond`).
    2. `target` is loop-invariant (none of its free variables are written by `body`).
    3. `target` is non-trapping at the preheader state `st₀` (evaluates to `some v`). -/
structure CanHoist (target : Expr) (hoistVar : Var) (cond : Expr) (body : Stmt) (st₀ : State) : Prop where
  freshNotWritten : hoistVar ∉ writtenVars body
  freshNotReadBody : hoistVar ∉ stmtReadVars body
  freshNotReadCond : hoistVar ∉ exprVars cond
  invariant : ∀ x, x ∈ exprVars target → x ∉ writtenVars body
  preheaderPure : ∃ v, evalExpr st₀.env st₀.heap target = some v

/-- Expression-level bisimulation: if `envH` agrees with `env` everywhere except
    `hoistVar`, `envH[hoistVar] = some hv = evalExpr env h target`, and `hoistVar`
    does not appear in `e`, then `replaceExpr target hoistVar e` evaluates
    identically to `e`. -/
theorem evalExpr_replaceExpr_eq {target e : Expr} {hoistVar : Var}
    {env envH : Env} {h : Heap} {hv : Val}
    (hagree : EnvAgreeExcept hoistVar env envH)
    (hhoist : envGet envH hoistVar = some hv)
    (htarget : evalExpr env h target = some hv)
    (hfresh : hoistVar ∉ exprVars e) :
    evalExpr envH h (replaceExpr target hoistVar e) = evalExpr env h e := by
  induction e with
  | constInt n =>
    unfold replaceExpr
    split
    · rename_i heq
      have h' : Expr.constInt n = target := beq_iff_eq.mp heq
      rw [← h'] at htarget
      change envGet envH hoistVar = _
      rw [hhoist, htarget]
    · rfl
  | constBool b =>
    unfold replaceExpr
    split
    · rename_i heq
      have h' : Expr.constBool b = target := beq_iff_eq.mp heq
      rw [← h'] at htarget
      change envGet envH hoistVar = _
      rw [hhoist, htarget]
    · rfl
  | var x =>
    unfold replaceExpr
    split
    · rename_i heq
      have h' : Expr.var x = target := beq_iff_eq.mp heq
      rw [← h'] at htarget
      change envGet envH hoistVar = _
      rw [hhoist, htarget]
    · simp only [evalExpr]
      have hne : x ≠ hoistVar := fun heq => hfresh (heq ▸ List.Mem.head _)
      exact (hagree x hne).symm
  | add e₁ e₂ ih₁ ih₂ =>
    unfold replaceExpr
    split
    · rename_i heq
      have h' : Expr.add e₁ e₂ = target := beq_iff_eq.mp heq
      rw [← h'] at htarget
      change envGet envH hoistVar = _
      rw [hhoist, htarget]
    · simp only [evalExpr]
      have hf1 : hoistVar ∉ exprVars e₁ := fun hm => hfresh (List.mem_append_left _ hm)
      have hf2 : hoistVar ∉ exprVars e₂ := fun hm => hfresh (List.mem_append_right _ hm)
      rw [ih₁ hf1, ih₂ hf2]
  | sub e₁ e₂ ih₁ ih₂ =>
    unfold replaceExpr
    split
    · rename_i heq
      have h' : Expr.sub e₁ e₂ = target := beq_iff_eq.mp heq
      rw [← h'] at htarget
      change envGet envH hoistVar = _
      rw [hhoist, htarget]
    · simp only [evalExpr]
      have hf1 : hoistVar ∉ exprVars e₁ := fun hm => hfresh (List.mem_append_left _ hm)
      have hf2 : hoistVar ∉ exprVars e₂ := fun hm => hfresh (List.mem_append_right _ hm)
      rw [ih₁ hf1, ih₂ hf2]
  | mul e₁ e₂ ih₁ ih₂ =>
    unfold replaceExpr
    split
    · rename_i heq
      have h' : Expr.mul e₁ e₂ = target := beq_iff_eq.mp heq
      rw [← h'] at htarget
      change envGet envH hoistVar = _
      rw [hhoist, htarget]
    · simp only [evalExpr]
      have hf1 : hoistVar ∉ exprVars e₁ := fun hm => hfresh (List.mem_append_left _ hm)
      have hf2 : hoistVar ∉ exprVars e₂ := fun hm => hfresh (List.mem_append_right _ hm)
      rw [ih₁ hf1, ih₂ hf2]
  | lt e₁ e₂ ih₁ ih₂ =>
    unfold replaceExpr
    split
    · rename_i heq
      have h' : Expr.lt e₁ e₂ = target := beq_iff_eq.mp heq
      rw [← h'] at htarget
      change envGet envH hoistVar = _
      rw [hhoist, htarget]
    · simp only [evalExpr]
      have hf1 : hoistVar ∉ exprVars e₁ := fun hm => hfresh (List.mem_append_left _ hm)
      have hf2 : hoistVar ∉ exprVars e₂ := fun hm => hfresh (List.mem_append_right _ hm)
      rw [ih₁ hf1, ih₂ hf2]
  | eq e₁ e₂ ih₁ ih₂ =>
    unfold replaceExpr
    split
    · rename_i heq
      have h' : Expr.eq e₁ e₂ = target := beq_iff_eq.mp heq
      rw [← h'] at htarget
      change envGet envH hoistVar = _
      rw [hhoist, htarget]
    · simp only [evalExpr]
      have hf1 : hoistVar ∉ exprVars e₁ := fun hm => hfresh (List.mem_append_left _ hm)
      have hf2 : hoistVar ∉ exprVars e₂ := fun hm => hfresh (List.mem_append_right _ hm)
      rw [ih₁ hf1, ih₂ hf2]
  | arrLen a =>
    unfold replaceExpr
    split
    · rename_i heq
      have h' : Expr.arrLen a = target := beq_iff_eq.mp heq
      rw [← h'] at htarget
      change envGet envH hoistVar = _
      rw [hhoist, htarget]
    · simp only [evalExpr]
      have hne : a ≠ hoistVar := fun heq => hfresh (heq ▸ List.Mem.head _)
      rw [(hagree a hne).symm]
  | arrDataPtr a =>
    unfold replaceExpr
    split
    · rename_i heq
      have h' : Expr.arrDataPtr a = target := beq_iff_eq.mp heq
      rw [← h'] at htarget
      change envGet envH hoistVar = _
      rw [hhoist, htarget]
    · simp only [evalExpr]
      have hne : a ≠ hoistVar := fun heq => hfresh (heq ▸ List.Mem.head _)
      rw [(hagree a hne).symm]
  | arrTag a =>
    unfold replaceExpr
    split
    · rename_i heq
      have h' : Expr.arrTag a = target := beq_iff_eq.mp heq
      rw [← h'] at htarget
      change envGet envH hoistVar = _
      rw [hhoist, htarget]
    · simp only [evalExpr]
      have hne : a ≠ hoistVar := fun heq => hfresh (heq ▸ List.Mem.head _)
      rw [(hagree a hne).symm]
  | arrEffLen a wantTag =>
    unfold replaceExpr
    split
    · rename_i heq
      have h' : Expr.arrEffLen a wantTag = target := beq_iff_eq.mp heq
      rw [← h'] at htarget
      change envGet envH hoistVar = _
      rw [hhoist, htarget]
    · simp only [evalExpr]
      have hne : a ≠ hoistVar := fun heq => hfresh (heq ▸ List.Mem.head _)
      rw [(hagree a hne).symm]
  | arrGet a idx ih =>
    unfold replaceExpr
    split
    · rename_i heq
      have h' : Expr.arrGet a idx = target := beq_iff_eq.mp heq
      rw [← h'] at htarget
      change envGet envH hoistVar = _
      rw [hhoist, htarget]
    · simp only [evalExpr]
      have hne : a ≠ hoistVar := fun heq => hfresh (heq ▸ List.Mem.head _)
      have hfi : hoistVar ∉ exprVars idx := fun hm => hfresh (List.Mem.tail _ hm)
      rw [(hagree a hne).symm, ih hfi]
  | ptrLoad p idx ihp ihi =>
    unfold replaceExpr
    split
    · rename_i heq
      have h' : Expr.ptrLoad p idx = target := beq_iff_eq.mp heq
      rw [← h'] at htarget
      change envGet envH hoistVar = _
      rw [hhoist, htarget]
    · simp only [evalExpr]
      have hfp : hoistVar ∉ exprVars p := fun hm => hfresh (List.mem_append_left _ hm)
      have hfi : hoistVar ∉ exprVars idx := fun hm => hfresh (List.mem_append_right _ hm)
      rw [ihp hfp, ihi hfi]
  | divUnsafe e₁ e₂ ih₁ ih₂ =>
    unfold replaceExpr
    split
    · rename_i heq
      have h' : Expr.divUnsafe e₁ e₂ = target := beq_iff_eq.mp heq
      rw [← h'] at htarget
      change envGet envH hoistVar = _
      rw [hhoist, htarget]
    · simp only [evalExpr]
      have hf1 : hoistVar ∉ exprVars e₁ := fun hm => hfresh (List.mem_append_left _ hm)
      have hf2 : hoistVar ∉ exprVars e₂ := fun hm => hfresh (List.mem_append_right _ hm)
      rw [ih₁ hf1, ih₂ hf2]

/-- Loop-body bisimulation invariant between original state `st` and hoisted
    state `stH`. -/
structure BisimRel (target : Expr) (hoistVar : Var) (hv : Val) (st stH : State) : Prop where
  traceEq  : st.trace = stH.trace
  heapEq   : st.heap = stH.heap
  envAgree : EnvAgreeExcept hoistVar st.env stH.env
  hoistVal : envGet stH.env hoistVar = some hv
  targetEq : evalExpr st.env st.heap target = some hv

/-- **Statement-Level Hoisting Bisimulation**:
    Executing `replaceInStmt target hoistVar s` from a bisimilar state `stH`
    produces the exact same outcome (and bisimilar successor state if `.ok`)
    as executing `s` from `st`. -/
theorem execStmt_hoist_bisim {target : Expr} {hoistVar : Var} {hv : Val}
    (s : Stmt) {st stH : State}
    (hbisim : BisimRel target hoistVar hv st stH)
    (hfreshW : hoistVar ∉ writtenVars s)
    (hfreshR : hoistVar ∉ stmtReadVars s)
    (hinv : ∀ x, x ∈ exprVars target → x ∉ writtenVars s) :
    match execStmt s st, execStmt (replaceInStmt target hoistVar s) stH with
    | .ok st', .ok stH' => BisimRel target hoistVar hv st' stH'
    | .trapped tr₁, .trapped tr₂ => tr₁ = tr₂
    | .outOfFuel tr₁, .outOfFuel tr₂ => tr₁ = tr₂
    | _, _ => False := by
  induction s generalizing st stH with
  | skip =>
    simp only [replaceInStmt, execStmt]
    exact hbisim
  | assign dst rhs =>
    simp only [replaceInStmt, execStmt]
    have hev : evalExpr stH.env stH.heap (replaceExpr target hoistVar rhs) =
        evalExpr st.env st.heap rhs := by
      rw [← hbisim.heapEq]
      exact evalExpr_replaceExpr_eq hbisim.envAgree hbisim.hoistVal hbisim.targetEq hfreshR
    rw [hev]
    cases hr : evalExpr st.env st.heap rhs with
    | none => exact hbisim.traceEq
    | some v =>
      have hne : dst ≠ hoistVar := fun heq => hfreshW (heq ▸ List.Mem.head _)
      refine {
        traceEq  := hbisim.traceEq
        heapEq   := hbisim.heapEq
        envAgree := envAgreeExcept_envSet_other hbisim.envAgree hne v
        hoistVal := by rw [envGet_envSet_ne _ hne]; exact hbisim.hoistVal
        targetEq := invariant_expr_preserved_by_stmt hinv hbisim.targetEq (by simp [execStmt, hr])
      }
  | arrSetBind dst srcArr idx val =>
    simp only [replaceInStmt, execStmt]
    have hsrcNe : srcArr ≠ hoistVar := fun heq => hfreshR (heq ▸ List.Mem.head _)
    have hfIdx : hoistVar ∉ exprVars idx :=
      fun hm => hfreshR (List.Mem.tail _ (List.mem_append_left _ hm))
    have hfVal : hoistVar ∉ exprVars val :=
      fun hm => hfreshR (List.Mem.tail _ (List.mem_append_right _ hm))
    have hsrcEq : envGet stH.env srcArr = envGet st.env srcArr := (hbisim.envAgree srcArr hsrcNe).symm
    have hidxEq : evalExpr stH.env stH.heap (replaceExpr target hoistVar idx) =
        evalExpr st.env st.heap idx := by
      rw [← hbisim.heapEq]
      exact evalExpr_replaceExpr_eq hbisim.envAgree hbisim.hoistVal hbisim.targetEq hfIdx
    have hvalEq : evalExpr stH.env stH.heap (replaceExpr target hoistVar val) =
        evalExpr st.env st.heap val := by
      rw [← hbisim.heapEq]
      exact evalExpr_replaceExpr_eq hbisim.envAgree hbisim.hoistVal hbisim.targetEq hfVal
    rw [hsrcEq, hidxEq, hvalEq, ← hbisim.heapEq]
    cases hs : envGet st.env srcArr with
    | none => exact hbisim.traceEq
    | some vs =>
      cases vs with
      | arrRef oid =>
        cases hi : evalExpr st.env st.heap idx with
        | none => exact hbisim.traceEq
        | some vi =>
          cases vi with
          | intVal i =>
            cases hvE : evalExpr st.env st.heap val with
            | none => exact hbisim.traceEq
            | some vv =>
              cases vv with
              | intVal v =>
                by_cases hnn : 0 ≤ i
                · simp only [hnn, ↓reduceIte]
                  cases ho : st.heap[oid]? with
                  | none => exact hbisim.traceEq
                  | some obj =>
                    by_cases hlt : i.toNat < obj.len
                    · simp only [hlt, ↓reduceIte]
                      have hne : dst ≠ hoistVar := fun heq => hfreshW (heq ▸ List.Mem.head _)
                      have hok : execStmt (.arrSetBind dst srcArr idx val) st =
                          .ok { st with
                                env := envSet st.env dst (.arrRef (allocArr st.heap obj.objTag (listSet obj.elems i.toNat v)).1),
                                heap := (allocArr st.heap obj.objTag (listSet obj.elems i.toNat v)).2 } := by
                        simp [execStmt, hs, hi, hvE, hnn, ho, hlt]
                      refine {
                        traceEq  := hbisim.traceEq
                        heapEq   := rfl
                        envAgree := envAgreeExcept_envSet_other hbisim.envAgree hne _
                        hoistVal := by rw [envGet_envSet_ne _ hne]; exact hbisim.hoistVal
                        targetEq := invariant_expr_preserved_by_stmt hinv hbisim.targetEq hok
                      }
                    · simp only [hlt, ↓reduceIte]
                      exact hbisim.traceEq
                · simp only [hnn, ↓reduceIte]
                  exact hbisim.traceEq
              | _ => exact hbisim.traceEq
          | _ => exact hbisim.traceEq
      | _ => exact hbisim.traceEq
  | emit e =>
    simp only [replaceInStmt, execStmt]
    have hev : evalExpr stH.env stH.heap (replaceExpr target hoistVar e) =
        evalExpr st.env st.heap e := by
      rw [← hbisim.heapEq]
      exact evalExpr_replaceExpr_eq hbisim.envAgree hbisim.hoistVal hbisim.targetEq hfreshR
    rw [hev]
    cases he : evalExpr st.env st.heap e with
    | none => exact hbisim.traceEq
    | some v =>
      refine {
        traceEq  := by simp [hbisim.traceEq]
        heapEq   := hbisim.heapEq
        envAgree := hbisim.envAgree
        hoistVal := hbisim.hoistVal
        targetEq := hbisim.targetEq
      }
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [replaceInStmt, execStmt]
    have hw1 : hoistVar ∉ writtenVars s₁ := fun hm => hfreshW (List.mem_append_left _ hm)
    have hw2 : hoistVar ∉ writtenVars s₂ := fun hm => hfreshW (List.mem_append_right _ hm)
    have hr1 : hoistVar ∉ stmtReadVars s₁ := fun hm => hfreshR (List.mem_append_left _ hm)
    have hr2 : hoistVar ∉ stmtReadVars s₂ := fun hm => hfreshR (List.mem_append_right _ hm)
    have hi1 : ∀ x, x ∈ exprVars target → x ∉ writtenVars s₁ :=
      fun x hx hm => hinv x hx (List.mem_append_left _ hm)
    have hi2 : ∀ x, x ∈ exprVars target → x ∉ writtenVars s₂ :=
      fun x hx hm => hinv x hx (List.mem_append_right _ hm)
    have hstep1 := ih₁ hbisim hw1 hr1 hi1
    cases h1 : execStmt s₁ st <;> cases h1H : execStmt (replaceInStmt target hoistVar s₁) stH <;>
      simp only [h1, h1H] at hstep1
    all_goals first | exact ih₂ hstep1 hw2 hr2 hi2 | exact hstep1 | exact False.elim hstep1
  | ite cond t f iht ihf =>
    simp only [replaceInStmt, execStmt]
    have hrc : hoistVar ∉ exprVars cond :=
      fun hm => hfreshR (List.mem_append_left _ (List.mem_append_left _ hm))
    have hrt : hoistVar ∉ stmtReadVars t :=
      fun hm => hfreshR (List.mem_append_left _ (List.mem_append_right _ hm))
    have hrf : hoistVar ∉ stmtReadVars f :=
      fun hm => hfreshR (List.mem_append_right _ hm)
    have hwt : hoistVar ∉ writtenVars t := fun hm => hfreshW (List.mem_append_left _ hm)
    have hwf : hoistVar ∉ writtenVars f := fun hm => hfreshW (List.mem_append_right _ hm)
    have hit : ∀ x, x ∈ exprVars target → x ∉ writtenVars t :=
      fun x hx hm => hinv x hx (List.mem_append_left _ hm)
    have hif : ∀ x, x ∈ exprVars target → x ∉ writtenVars f :=
      fun x hx hm => hinv x hx (List.mem_append_right _ hm)
    have hcev : evalExpr stH.env stH.heap (replaceExpr target hoistVar cond) =
        evalExpr st.env st.heap cond := by
      rw [← hbisim.heapEq]
      exact evalExpr_replaceExpr_eq hbisim.envAgree hbisim.hoistVal hbisim.targetEq hrc
    rw [hcev]
    cases hc : evalExpr st.env st.heap cond with
    | none => exact hbisim.traceEq
    | some vc =>
      cases vc with
      | boolVal b =>
        cases b with
        | true  => exact iht hbisim hwt hrt hit
        | false => exact ihf hbisim hwf hrf hif
      | _ => exact hbisim.traceEq

/-- **Arbitrary-Loop Bisimulation Induction (0-trip, 1-trip, N-trip, Trapping, Fuel-Exhausted)**:
    For any fuel `n : Nat`, running the hoisted loop from a bisimilar state `stH`
    produces an outcome equivalent up to `hoistVar` to running the original loop
    from `st`. -/
theorem execLoop_hoist_bisim (fuel : Nat) {target cond : Expr} {hoistVar : Var}
    {body : Stmt} {hv : Val} {st stH : State}
    (hbisim : BisimRel target hoistVar hv st stH)
    (hfreshW : hoistVar ∉ writtenVars body)
    (hfreshRB : hoistVar ∉ stmtReadVars body)
    (hfreshRC : hoistVar ∉ exprVars cond)
    (hinv : ∀ x, x ∈ exprVars target → x ∉ writtenVars body) :
    OutcomeEquivExcept hoistVar
      (execLoop fuel cond body st)
      (execLoop fuel (replaceExpr target hoistVar cond) (replaceInStmt target hoistVar body) stH) := by
  induction fuel generalizing st stH with
  | zero =>
    simp only [execLoop, OutcomeEquivExcept]
    exact hbisim.traceEq
  | succ k ih =>
    simp only [execLoop]
    have hcev : evalExpr stH.env stH.heap (replaceExpr target hoistVar cond) =
        evalExpr st.env st.heap cond := by
      rw [← hbisim.heapEq]
      exact evalExpr_replaceExpr_eq hbisim.envAgree hbisim.hoistVal hbisim.targetEq hfreshRC
    rw [hcev]
    cases hc : evalExpr st.env st.heap cond with
    | none => exact hbisim.traceEq
    | some vc =>
      cases vc with
      | boolVal b =>
        cases b with
        | false =>
          exact ⟨hbisim.traceEq, hbisim.heapEq, hbisim.envAgree⟩
        | true =>
          have hstep := execStmt_hoist_bisim body hbisim hfreshW hfreshRB hinv
          cases hb : execStmt body st <;>
            cases hbH : execStmt (replaceInStmt target hoistVar body) stH <;>
            simp only [hb, hbH] at hstep
          all_goals first | exact ih hstep | exact hstep | exact False.elim hstep
      | _ => exact hbisim.traceEq

/-- **Main General LICM Soundness Theorem (`hoistLoop_preserves_trace_and_result`)**:
    Under Zed's immutable zero-aliasing semantics, hoisting any pure loop-invariant
    expression `target` into a fresh preheader variable `hoistVar` out of ANY loop
    (`fuel`, `cond`, `body`) preserves:
      - Exact observable trace (`trace`)
      - Exact termination / trap / out-of-fuel status
      - Exact final heap (`heap`)
      - Exact final value of every program variable `x ≠ hoistVar`. -/
theorem hoistLoop_preserves_trace_and_result
    (fuel : Nat) (target cond : Expr) (hoistVar : Var) (body : Stmt) (st₀ : State)
    (hcan : CanHoist target hoistVar cond body st₀) :
    OutcomeEquivExcept hoistVar
      (execLoop fuel cond body st₀)
      (execHoistedLoop fuel target hoistVar cond body st₀) := by
  have ⟨hv, hpre⟩ := hcan.preheaderPure
  unfold execHoistedLoop
  simp only [execStmt, hpre]
  have hbisim0 : BisimRel target hoistVar hv st₀ { st₀ with env := envSet st₀.env hoistVar hv } := {
    traceEq  := rfl
    heapEq   := rfl
    envAgree := envAgreeExcept_envSet_hoistVar hoistVar st₀.env hv
    hoistVal := envGet_envSet_self st₀.env hoistVar hv
    targetEq := hpre
  }
  exact execLoop_hoist_bisim fuel hbisim0 hcan.freshNotWritten hcan.freshNotReadBody
    hcan.freshNotReadCond hcan.invariant

/-! ============================================================================
    Section 5: Array-Length, Data-Pointer, Effective-Length & Dual Hoisting
    ============================================================================ -/

/-- Predicate certifying that variable `a` holds a live array reference in `st₀`. -/
def LiveArrayVar (st₀ : State) (a : Var) : Prop :=
  ∃ oid obj, envGet st₀.env a = some (.arrRef oid) ∧ st₀.heap[oid]? = some obj

/-- **Theorem 5.1 (Zero-Aliasing Array-Length Hoisting Soundness)**:
    Hoisting `arrLen a` out of any loop where `a ∉ writtenVars body` preserves
    the exact trace, heap, outcome, and final values of all program variables —
    even when `body` performs arbitrary `arrSetBind` updates to other arrays or
    immutable copies of `a`. -/
theorem hoistArrLen_sound
    (fuel : Nat) (a hoistVar : Var) (cond : Expr) (body : Stmt) (st₀ : State)
    (hlive : LiveArrayVar st₀ a)
    (hinvA : a ∉ writtenVars body)
    (hfreshW : hoistVar ∉ writtenVars body)
    (hfreshRB : hoistVar ∉ stmtReadVars body)
    (hfreshRC : hoistVar ∉ exprVars cond) :
    OutcomeEquivExcept hoistVar
      (execLoop fuel cond body st₀)
      (execHoistedLoop fuel (.arrLen a) hoistVar cond body st₀) := by
  have ⟨oid, obj, hget, hheap⟩ := hlive
  refine hoistLoop_preserves_trace_and_result fuel (.arrLen a) cond hoistVar body st₀ ?_
  refine {
    freshNotWritten  := hfreshW
    freshNotReadBody := hfreshRB
    freshNotReadCond := hfreshRC
    invariant := by
      intro x hx
      simp only [exprVars, List.mem_singleton] at hx
      subst hx
      exact hinvA
    preheaderPure := ⟨.lenVal obj.len, by simp [evalExpr, hget, hheap]⟩
  }

/-- **Theorem 5.2 (Zero-Aliasing Array Data-Pointer Hoisting Soundness)**:
    Hoisting `arrDataPtr a` out of any loop where `a ∉ writtenVars body`
    preserves exact trace and result. -/
theorem hoistArrDataPtr_sound
    (fuel : Nat) (a hoistVar : Var) (cond : Expr) (body : Stmt) (st₀ : State)
    (hlive : LiveArrayVar st₀ a)
    (hinvA : a ∉ writtenVars body)
    (hfreshW : hoistVar ∉ writtenVars body)
    (hfreshRB : hoistVar ∉ stmtReadVars body)
    (hfreshRC : hoistVar ∉ exprVars cond) :
    OutcomeEquivExcept hoistVar
      (execLoop fuel cond body st₀)
      (execHoistedLoop fuel (.arrDataPtr a) hoistVar cond body st₀) := by
  have ⟨oid, obj, hget, hheap⟩ := hlive
  refine hoistLoop_preserves_trace_and_result fuel (.arrDataPtr a) cond hoistVar body st₀ ?_
  refine {
    freshNotWritten  := hfreshW
    freshNotReadBody := hfreshRB
    freshNotReadCond := hfreshRC
    invariant := by
      intro x hx
      simp only [exprVars, List.mem_singleton] at hx
      subst hx
      exact hinvA
    preheaderPure := ⟨.ptrVal obj.dataPtr, by simp [evalExpr, hget, hheap]⟩
  }

/-- **Theorem 5.3 (P0 #1 Safe Effective-Length Hoisting Soundness)**:
    Hoisting Zed's `arrEffLen a wantTag` out of any loop preserves trace and
    result, AND guarantees that whenever `effLen > 0`, the array's runtime
    `objTag` equals `wantTag` (ruling out `PVecRoot` tag confusion). -/
theorem hoistArrEffLen_sound
    (fuel : Nat) (a hoistVar : Var) (wantTag : ObjTag) (cond : Expr) (body : Stmt) (st₀ : State)
    (hlive : LiveArrayVar st₀ a)
    (hinvA : a ∉ writtenVars body)
    (hfreshW : hoistVar ∉ writtenVars body)
    (hfreshRB : hoistVar ∉ stmtReadVars body)
    (hfreshRC : hoistVar ∉ exprVars cond) :
    OutcomeEquivExcept hoistVar
      (execLoop fuel cond body st₀)
      (execHoistedLoop fuel (.arrEffLen a wantTag) hoistVar cond body st₀) := by
  have ⟨oid, obj, hget, hheap⟩ := hlive
  refine hoistLoop_preserves_trace_and_result fuel (.arrEffLen a wantTag) cond hoistVar body st₀ ?_
  refine {
    freshNotWritten  := hfreshW
    freshNotReadBody := hfreshRB
    freshNotReadCond := hfreshRC
    invariant := by
      intro x hx
      simp only [exprVars, List.mem_singleton] at hx
      subst hx
      exact hinvA
    preheaderPure := by
      by_cases htag : obj.objTag == wantTag
      · exact ⟨.lenVal obj.len, by simp [evalExpr, hget, hheap, htag]⟩
      · exact ⟨.lenVal 0, by simp [evalExpr, hget, hheap, htag]⟩
  }

/-- P0 #1 Tag-Safety Guarantee: a strictly positive `arrEffLen` strictly implies
    that the array carries `wantTag` and has logical length `n`. -/
theorem arrEffLen_pos_implies_tag_match {env : Env} {h : Heap} {a : Var}
    {wantTag : ObjTag} {n : Nat}
    (heval : evalExpr env h (.arrEffLen a wantTag) = some (.lenVal n))
    (hpos : 0 < n) :
    ∃ oid obj, envGet env a = some (.arrRef oid) ∧ h[oid]? = some obj ∧
      obj.objTag = wantTag ∧ obj.len = n := by
  simp only [evalExpr] at heval
  cases hg : envGet env a with
  | none => rw [hg] at heval; cases heval
  | some va =>
    rw [hg] at heval
    cases va with
    | arrRef oid =>
      dsimp only at heval
      cases ho : h[oid]? with
      | none => rw [ho] at heval; cases heval
      | some obj =>
        rw [ho] at heval
        by_cases htag : obj.objTag == wantTag
        · simp only [htag, ↓reduceIte] at heval
          injection heval with hval
          injection hval with hlen
          exact ⟨oid, obj, rfl, ho, beq_iff_eq.mp htag, hlen⟩
        · have htf : (obj.objTag == wantTag) = false := Bool.eq_false_iff.mpr htag
          simp only [htf, Bool.false_eq_true, ↓reduceIte] at heval
          injection heval with hval
          injection hval with hzero
          omega
    | _ => cases heval

/-! ### Hoisted Direct Pointer Load Lowering (`arrGet a idx` ↦ `ptrLoad (var pVar) idx`) -/

/-- Lowers every `arrGet arrVar idx` to `ptrLoad (var ptrVar) idx` using the
    hoisted data pointer `ptrVar`. -/
def lowerArrGetExpr (arrVar ptrVar : Var) : Expr → Expr
  | .constInt n      => .constInt n
  | .constBool b     => .constBool b
  | .var x           => .var x
  | .add e₁ e₂       => .add (lowerArrGetExpr arrVar ptrVar e₁) (lowerArrGetExpr arrVar ptrVar e₂)
  | .sub e₁ e₂       => .sub (lowerArrGetExpr arrVar ptrVar e₁) (lowerArrGetExpr arrVar ptrVar e₂)
  | .mul e₁ e₂       => .mul (lowerArrGetExpr arrVar ptrVar e₁) (lowerArrGetExpr arrVar ptrVar e₂)
  | .lt e₁ e₂        => .lt (lowerArrGetExpr arrVar ptrVar e₁) (lowerArrGetExpr arrVar ptrVar e₂)
  | .eq e₁ e₂        => .eq (lowerArrGetExpr arrVar ptrVar e₁) (lowerArrGetExpr arrVar ptrVar e₂)
  | .arrLen a        => .arrLen a
  | .arrDataPtr a    => .arrDataPtr a
  | .arrTag a        => .arrTag a
  | .arrEffLen a t   => .arrEffLen a t
  | .arrGet a idx    =>
      let idx' := lowerArrGetExpr arrVar ptrVar idx
      if a == arrVar then .ptrLoad (.var ptrVar) idx' else .arrGet a idx'
  | .ptrLoad p idx   =>
      .ptrLoad (lowerArrGetExpr arrVar ptrVar p) (lowerArrGetExpr arrVar ptrVar idx)
  | .divUnsafe e₁ e₂ =>
      .divUnsafe (lowerArrGetExpr arrVar ptrVar e₁) (lowerArrGetExpr arrVar ptrVar e₂)

def lowerArrGetStmt (arrVar ptrVar : Var) : Stmt → Stmt
  | .skip                   => .skip
  | .assign dst rhs         => .assign dst (lowerArrGetExpr arrVar ptrVar rhs)
  | .arrSetBind dst s i v   =>
      .arrSetBind dst s (lowerArrGetExpr arrVar ptrVar i) (lowerArrGetExpr arrVar ptrVar v)
  | .emit e                 => .emit (lowerArrGetExpr arrVar ptrVar e)
  | .seq s₁ s₂              => .seq (lowerArrGetStmt arrVar ptrVar s₁) (lowerArrGetStmt arrVar ptrVar s₂)
  | .ite c t f              =>
      .ite (lowerArrGetExpr arrVar ptrVar c)
           (lowerArrGetStmt arrVar ptrVar t)
           (lowerArrGetStmt arrVar ptrVar f)

def execPtrHoistedLoop (fuel : Nat) (arrVar ptrVar : Var)
    (cond : Expr) (body : Stmt) (st : State) : Outcome :=
  match execStmt (.assign ptrVar (.arrDataPtr arrVar)) st with
  | .ok stPre =>
      execLoop fuel (lowerArrGetExpr arrVar ptrVar cond) (lowerArrGetStmt arrVar ptrVar body) stPre
  | .trapped tr   => .trapped tr
  | .outOfFuel tr => .outOfFuel tr

/-- Pointer-hoisting bisimulation relation carrying `HeapPtrInjective`. -/
structure PtrBisimRel (arrVar ptrVar : Var) (oid : ObjId) (obj : ArrObj) (st stH : State) : Prop where
  traceEq  : st.trace = stH.trace
  heapEq   : st.heap = stH.heap
  ptrInj   : HeapPtrInjective st.heap
  envAgree : EnvAgreeExcept ptrVar st.env stH.env
  arrBind  : envGet st.env arrVar = some (.arrRef oid)
  arrHeap  : st.heap[oid]? = some obj
  ptrBind  : envGet stH.env ptrVar = some (.ptrVal obj.dataPtr)

theorem evalExpr_lowerArrGet_eq {arrVar ptrVar : Var} {oid : ObjId} {obj : ArrObj}
    {st stH : State} (e : Expr)
    (hbisim : PtrBisimRel arrVar ptrVar oid obj st stH)
    (hfresh : ptrVar ∉ exprVars e) :
    evalExpr stH.env stH.heap (lowerArrGetExpr arrVar ptrVar e) = evalExpr st.env st.heap e := by
  induction e with
  | constInt _ => rfl
  | constBool _ => rfl
  | var x =>
    simp only [lowerArrGetExpr, evalExpr]
    have hne : x ≠ ptrVar := fun h => hfresh (h ▸ List.Mem.head _)
    exact (hbisim.envAgree x hne).symm
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [lowerArrGetExpr, evalExpr]
    rw [ih₁ (fun h => hfresh (List.mem_append_left _ h)),
        ih₂ (fun h => hfresh (List.mem_append_right _ h))]
  | sub e₁ e₂ ih₁ ih₂ =>
    simp only [lowerArrGetExpr, evalExpr]
    rw [ih₁ (fun h => hfresh (List.mem_append_left _ h)),
        ih₂ (fun h => hfresh (List.mem_append_right _ h))]
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [lowerArrGetExpr, evalExpr]
    rw [ih₁ (fun h => hfresh (List.mem_append_left _ h)),
        ih₂ (fun h => hfresh (List.mem_append_right _ h))]
  | lt e₁ e₂ ih₁ ih₂ =>
    simp only [lowerArrGetExpr, evalExpr]
    rw [ih₁ (fun h => hfresh (List.mem_append_left _ h)),
        ih₂ (fun h => hfresh (List.mem_append_right _ h))]
  | eq e₁ e₂ ih₁ ih₂ =>
    simp only [lowerArrGetExpr, evalExpr]
    rw [ih₁ (fun h => hfresh (List.mem_append_left _ h)),
        ih₂ (fun h => hfresh (List.mem_append_right _ h))]
  | arrLen a =>
    simp only [lowerArrGetExpr, evalExpr]
    have hne : a ≠ ptrVar := fun h => hfresh (h ▸ List.Mem.head _)
    rw [(hbisim.envAgree a hne).symm, ← hbisim.heapEq]
  | arrDataPtr a =>
    simp only [lowerArrGetExpr, evalExpr]
    have hne : a ≠ ptrVar := fun h => hfresh (h ▸ List.Mem.head _)
    rw [(hbisim.envAgree a hne).symm, ← hbisim.heapEq]
  | arrTag a =>
    simp only [lowerArrGetExpr, evalExpr]
    have hne : a ≠ ptrVar := fun h => hfresh (h ▸ List.Mem.head _)
    rw [(hbisim.envAgree a hne).symm, ← hbisim.heapEq]
  | arrEffLen a t =>
    simp only [lowerArrGetExpr, evalExpr]
    have hne : a ≠ ptrVar := fun h => hfresh (h ▸ List.Mem.head _)
    rw [(hbisim.envAgree a hne).symm, ← hbisim.heapEq]
  | arrGet a idx ih =>
    simp only [lowerArrGetExpr]
    have hfi : ptrVar ∉ exprVars idx := fun h => hfresh (List.Mem.tail _ h)
    by_cases ha : a == arrVar
    · simp only [ha, ↓reduceIte, evalExpr]
      have haEq : a = arrVar := beq_iff_eq.mp ha
      subst haEq
      rw [hbisim.ptrBind, hbisim.arrBind, ih hfi, ← hbisim.heapEq]
      cases evalExpr st.env st.heap idx with
      | none => rfl
      | some vi =>
        cases vi with
        | intVal i =>
          by_cases hnn : 0 ≤ i
          · simp only [hnn, ↓reduceIte]
            rw [findByDataPtr_of_getElem? hbisim.ptrInj hbisim.arrHeap, hbisim.arrHeap]
          · simp only [hnn, ↓reduceIte]
        | _ => rfl
    · have haf : (a == arrVar) = false := Bool.eq_false_iff.mpr ha
      simp only [haf, Bool.false_eq_true, ↓reduceIte, evalExpr]
      have hne : a ≠ ptrVar := fun h => hfresh (h ▸ List.Mem.head _)
      rw [(hbisim.envAgree a hne).symm, ih hfi, ← hbisim.heapEq]
  | ptrLoad p idx ihp ihi =>
    simp only [lowerArrGetExpr, evalExpr]
    rw [ihp (fun h => hfresh (List.mem_append_left _ h)),
        ihi (fun h => hfresh (List.mem_append_right _ h)), ← hbisim.heapEq]
  | divUnsafe e₁ e₂ ih₁ ih₂ =>
    simp only [lowerArrGetExpr, evalExpr]
    rw [ih₁ (fun h => hfresh (List.mem_append_left _ h)),
        ih₂ (fun h => hfresh (List.mem_append_right _ h))]

theorem execStmt_ptrHoist_bisim {arrVar ptrVar : Var} {oid : ObjId} {obj : ArrObj}
    (s : Stmt) {st stH : State}
    (hbisim : PtrBisimRel arrVar ptrVar oid obj st stH)
    (hinvA : arrVar ∉ writtenVars s)
    (hfreshW : ptrVar ∉ writtenVars s)
    (hfreshR : ptrVar ∉ stmtReadVars s) :
    match execStmt s st, execStmt (lowerArrGetStmt arrVar ptrVar s) stH with
    | .ok st', .ok stH' => PtrBisimRel arrVar ptrVar oid obj st' stH'
    | .trapped tr₁, .trapped tr₂ => tr₁ = tr₂
    | .outOfFuel tr₁, .outOfFuel tr₂ => tr₁ = tr₂
    | _, _ => False := by
  induction s generalizing st stH with
  | skip =>
    simp only [lowerArrGetStmt, execStmt]
    exact hbisim
  | assign dst rhs =>
    simp only [lowerArrGetStmt, execStmt]
    rw [evalExpr_lowerArrGet_eq rhs hbisim hfreshR]
    cases hr : evalExpr st.env st.heap rhs with
    | none => exact hbisim.traceEq
    | some v =>
      have hneP : dst ≠ ptrVar := fun h => hfreshW (h ▸ List.Mem.head _)
      have hneA : dst ≠ arrVar := fun h => hinvA (h ▸ List.Mem.head _)
      exact {
        traceEq  := hbisim.traceEq
        heapEq   := hbisim.heapEq
        ptrInj   := hbisim.ptrInj
        envAgree := envAgreeExcept_envSet_other hbisim.envAgree hneP v
        arrBind  := by rw [envGet_envSet_ne _ hneA]; exact hbisim.arrBind
        arrHeap  := hbisim.arrHeap
        ptrBind  := by rw [envGet_envSet_ne _ hneP]; exact hbisim.ptrBind
      }
  | arrSetBind dst srcArr idx val =>
    simp only [lowerArrGetStmt, execStmt]
    have hsrcNe : srcArr ≠ ptrVar := fun h => hfreshR (h ▸ List.Mem.head _)
    have hfIdx : ptrVar ∉ exprVars idx :=
      fun h => hfreshR (List.Mem.tail _ (List.mem_append_left _ h))
    have hfVal : ptrVar ∉ exprVars val :=
      fun h => hfreshR (List.Mem.tail _ (List.mem_append_right _ h))
    rw [(hbisim.envAgree srcArr hsrcNe).symm,
        evalExpr_lowerArrGet_eq idx hbisim hfIdx,
        evalExpr_lowerArrGet_eq val hbisim hfVal,
        ← hbisim.heapEq]
    cases hs : envGet st.env srcArr with
    | none => exact hbisim.traceEq
    | some vs =>
      cases vs with
      | arrRef oidS =>
        cases hi : evalExpr st.env st.heap idx with
        | none => exact hbisim.traceEq
        | some vi =>
          cases vi with
          | intVal i =>
            cases hv : evalExpr st.env st.heap val with
            | none => exact hbisim.traceEq
            | some vv =>
              cases vv with
              | intVal v =>
                by_cases hnn : 0 ≤ i
                · simp only [hnn, ↓reduceIte]
                  cases ho : st.heap[oidS]? with
                  | none => exact hbisim.traceEq
                  | some objS =>
                    by_cases hlt : i.toNat < objS.len
                    · simp only [hlt, ↓reduceIte]
                      have hneP : dst ≠ ptrVar := fun h => hfreshW (h ▸ List.Mem.head _)
                      have hneA : dst ≠ arrVar := fun h => hinvA (h ▸ List.Mem.head _)
                      exact {
                        traceEq  := hbisim.traceEq
                        heapEq   := rfl
                        ptrInj   := allocArr_preserves_ptrInjective hbisim.ptrInj _ _
                        envAgree := envAgreeExcept_envSet_other hbisim.envAgree hneP _
                        arrBind  := by rw [envGet_envSet_ne _ hneA]; exact hbisim.arrBind
                        arrHeap  := (allocArr_heapExtends st.heap _ _).1 oid obj hbisim.arrHeap
                        ptrBind  := by rw [envGet_envSet_ne _ hneP]; exact hbisim.ptrBind
                      }
                    · simp only [hlt, ↓reduceIte]; exact hbisim.traceEq
                · simp only [hnn, ↓reduceIte]; exact hbisim.traceEq
              | _ => exact hbisim.traceEq
          | _ => exact hbisim.traceEq
      | _ => exact hbisim.traceEq
  | emit e =>
    simp only [lowerArrGetStmt, execStmt]
    rw [evalExpr_lowerArrGet_eq e hbisim hfreshR]
    cases evalExpr st.env st.heap e with
    | none => exact hbisim.traceEq
    | some v =>
      exact {
        traceEq  := by simp [hbisim.traceEq]
        heapEq   := hbisim.heapEq
        ptrInj   := hbisim.ptrInj
        envAgree := hbisim.envAgree
        arrBind  := hbisim.arrBind
        arrHeap  := hbisim.arrHeap
        ptrBind  := hbisim.ptrBind
      }
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [lowerArrGetStmt, execStmt]
    have ha1 : arrVar ∉ writtenVars s₁ := fun h => hinvA (List.mem_append_left _ h)
    have ha2 : arrVar ∉ writtenVars s₂ := fun h => hinvA (List.mem_append_right _ h)
    have hw1 : ptrVar ∉ writtenVars s₁ := fun h => hfreshW (List.mem_append_left _ h)
    have hw2 : ptrVar ∉ writtenVars s₂ := fun h => hfreshW (List.mem_append_right _ h)
    have hr1 : ptrVar ∉ stmtReadVars s₁ := fun h => hfreshR (List.mem_append_left _ h)
    have hr2 : ptrVar ∉ stmtReadVars s₂ := fun h => hfreshR (List.mem_append_right _ h)
    have hstep1 := ih₁ hbisim ha1 hw1 hr1
    cases h1 : execStmt s₁ st <;> cases h1H : execStmt (lowerArrGetStmt arrVar ptrVar s₁) stH <;>
      simp only [h1, h1H] at hstep1
    all_goals first | exact ih₂ hstep1 ha2 hw2 hr2 | exact hstep1 | exact False.elim hstep1
  | ite cond t f iht ihf =>
    simp only [lowerArrGetStmt, execStmt]
    have hrc : ptrVar ∉ exprVars cond :=
      fun h => hfreshR (List.mem_append_left _ (List.mem_append_left _ h))
    have hrt : ptrVar ∉ stmtReadVars t :=
      fun h => hfreshR (List.mem_append_left _ (List.mem_append_right _ h))
    have hrf : ptrVar ∉ stmtReadVars f :=
      fun h => hfreshR (List.mem_append_right _ h)
    rw [evalExpr_lowerArrGet_eq cond hbisim hrc]
    cases evalExpr st.env st.heap cond with
    | none => exact hbisim.traceEq
    | some vc =>
      cases vc with
      | boolVal b =>
        cases b with
        | true =>
          exact iht hbisim
            (fun h => hinvA (List.mem_append_left _ h))
            (fun h => hfreshW (List.mem_append_left _ h)) hrt
        | false =>
          exact ihf hbisim
            (fun h => hinvA (List.mem_append_right _ h))
            (fun h => hfreshW (List.mem_append_right _ h)) hrf
      | _ => exact hbisim.traceEq

theorem execLoop_ptrHoist_bisim (fuel : Nat) {arrVar ptrVar : Var} {oid : ObjId} {obj : ArrObj}
    {cond : Expr} {body : Stmt} {st stH : State}
    (hbisim : PtrBisimRel arrVar ptrVar oid obj st stH)
    (hinvA : arrVar ∉ writtenVars body)
    (hfreshW : ptrVar ∉ writtenVars body)
    (hfreshRB : ptrVar ∉ stmtReadVars body)
    (hfreshRC : ptrVar ∉ exprVars cond) :
    OutcomeEquivExcept ptrVar
      (execLoop fuel cond body st)
      (execLoop fuel (lowerArrGetExpr arrVar ptrVar cond) (lowerArrGetStmt arrVar ptrVar body) stH) := by
  induction fuel generalizing st stH with
  | zero =>
    simp only [execLoop, OutcomeEquivExcept]
    exact hbisim.traceEq
  | succ k ih =>
    simp only [execLoop]
    rw [evalExpr_lowerArrGet_eq cond hbisim hfreshRC]
    cases evalExpr st.env st.heap cond with
    | none => exact hbisim.traceEq
    | some vc =>
      cases vc with
      | boolVal b =>
        cases b with
        | false => exact ⟨hbisim.traceEq, hbisim.heapEq, hbisim.envAgree⟩
        | true =>
          have hstep := execStmt_ptrHoist_bisim body hbisim hinvA hfreshW hfreshRB
          cases hb : execStmt body st <;>
            cases hbH : execStmt (lowerArrGetStmt arrVar ptrVar body) stH <;>
            simp only [hb, hbH] at hstep
          all_goals first | exact ih hstep | exact hstep | exact False.elim hstep
      | _ => exact hbisim.traceEq

/-- **Theorem 5.4 (Hoisted Array Pointer Lowering Soundness)**:
    Hoisting `arrDataPtr arrVar` into a fresh `ptrVar` AND lowering every
    in-loop `arrGet arrVar idx` to a direct hoisted pointer load
    `ptrLoad (var ptrVar) idx` preserves exact trace, heap, outcome, and final
    variable values for ANY loop. -/
theorem lowerArrGetToPtrLoad_preserves_trace_and_result
    (fuel : Nat) (arrVar ptrVar : Var) (cond : Expr) (body : Stmt) (st₀ : State)
    (hinj : HeapPtrInjective st₀.heap)
    (hlive : LiveArrayVar st₀ arrVar)
    (hinvA : arrVar ∉ writtenVars body)
    (hfreshW : ptrVar ∉ writtenVars body)
    (hfreshRB : ptrVar ∉ stmtReadVars body)
    (hfreshRC : ptrVar ∉ exprVars cond) :
    OutcomeEquivExcept ptrVar
      (execLoop fuel cond body st₀)
      (execPtrHoistedLoop fuel arrVar ptrVar cond body st₀) := by
  have ⟨oid, obj, hget, hheap⟩ := hlive
  unfold execPtrHoistedLoop
  simp only [execStmt, evalExpr, hget, hheap]
  have hbisim0 : PtrBisimRel arrVar ptrVar oid obj st₀
      { st₀ with env := envSet st₀.env ptrVar (.ptrVal obj.dataPtr) } := {
    traceEq  := rfl
    heapEq   := rfl
    ptrInj   := hinj
    envAgree := envAgreeExcept_envSet_hoistVar ptrVar st₀.env _
    arrBind  := hget
    arrHeap  := hheap
    ptrBind  := envGet_envSet_self st₀.env ptrVar _
  }
  exact execLoop_ptrHoist_bisim fuel hbisim0 hinvA hfreshW hfreshRB hfreshRC

/-! ### Combined Length + Data-Pointer Dual Hoisting -/

/-- Agreement outside a list of fresh hoisted preheader variables. -/
def OutcomeEquivExceptList (hoistVars : List Var) : Outcome → Outcome → Prop
  | .ok st₁, .ok st₂ =>
      st₁.trace = st₂.trace ∧
      st₁.heap = st₂.heap ∧
      (∀ x, x ∉ hoistVars → envGet st₁.env x = envGet st₂.env x)
  | .trapped tr₁, .trapped tr₂ => tr₁ = tr₂
  | .outOfFuel tr₁, .outOfFuel tr₂ => tr₁ = tr₂
  | _, _ => False

theorem outcomeEquivExcept_weaken {hv : Var} {hvs : List Var} {o₁ o₂ : Outcome}
    (hmem : hv ∈ hvs) (heq : OutcomeEquivExcept hv o₁ o₂) :
    OutcomeEquivExceptList hvs o₁ o₂ := by
  cases o₁ <;> cases o₂ <;> simp only [OutcomeEquivExcept, OutcomeEquivExceptList] at heq ⊢
  · refine ⟨heq.1, heq.2.1, fun x hx => heq.2.2 x (fun h => hx (h ▸ hmem))⟩
  · exact heq
  · exact heq

theorem outcomeEquivExceptList_trans {hvs : List Var} {o₁ o₂ o₃ : Outcome}
    (h12 : OutcomeEquivExceptList hvs o₁ o₂)
    (h23 : OutcomeEquivExceptList hvs o₂ o₃) :
    OutcomeEquivExceptList hvs o₁ o₃ := by
  cases o₁ <;> cases o₂ <;> cases o₃ <;>
    simp only [OutcomeEquivExceptList] at h12 h23 ⊢
  · exact ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1,
           fun x hx => (h12.2.2 x hx).trans (h23.2.2 x hx)⟩
  · exact h12.trans h23
  · exact h12.trans h23

/-- Combined execution: hoist `arrLen a` into `lenVar` AND `arrDataPtr a` into
    `ptrVar` (lowering `arrGet a idx` to `ptrLoad (var ptrVar) idx`). -/
def execLenAndPtrHoistedLoop (fuel : Nat) (a lenVar ptrVar : Var)
    (cond : Expr) (body : Stmt) (st₀ : State) : Outcome :=
  match execStmt (.assign lenVar (.arrLen a)) st₀ with
  | .ok st₁ =>
      execPtrHoistedLoop fuel a ptrVar
        (replaceExpr (.arrLen a) lenVar cond)
        (replaceInStmt (.arrLen a) lenVar body) st₁
  | .trapped tr   => .trapped tr
  | .outOfFuel tr => .outOfFuel tr

/-- **Theorem 5.5 (Combined Array-Length + Data-Pointer Dual Hoisting Soundness)**:
    Simultaneously hoisting `arrLen a` into `lenVar` AND `arrDataPtr a` into
    `ptrVar` (with `arrGet a idx` lowered to `ptrLoad (var ptrVar) idx`)
    preserves exact trace, heap, outcome, and all program variables outside
    `[lenVar, ptrVar]`. -/
theorem hoistLenAndPtr_combined_sound
    (fuel : Nat) (a lenVar ptrVar : Var) (cond : Expr) (body : Stmt) (st₀ : State)
    (hinj : HeapPtrInjective st₀.heap)
    (hlive : LiveArrayVar st₀ a)
    (hdistinct : lenVar ≠ ptrVar)
    (hlenNeA : lenVar ≠ a)
    (hinvA : a ∉ writtenVars body)
    (hfreshLW : lenVar ∉ writtenVars body)
    (hfreshLRB : lenVar ∉ stmtReadVars body)
    (hfreshLRC : lenVar ∉ exprVars cond)
    (hfreshPW : ptrVar ∉ writtenVars body)
    (hfreshPRB : ptrVar ∉ stmtReadVars body)
    (hfreshPRC : ptrVar ∉ exprVars cond) :
    OutcomeEquivExceptList [lenVar, ptrVar]
      (execLoop fuel cond body st₀)
      (execLenAndPtrHoistedLoop fuel a lenVar ptrVar cond body st₀) := by
  have ⟨oid, obj, hget, hheap⟩ := hlive
  have hpre : execStmt (.assign lenVar (.arrLen a)) st₀ =
      .ok { st₀ with env := envSet st₀.env lenVar (.lenVal obj.len) } := by
    simp [execStmt, evalExpr, hget, hheap]
  unfold execLenAndPtrHoistedLoop
  rw [hpre]
  -- Step 1: hoist arrLen a into lenVar
  have hstep1 := hoistArrLen_sound fuel a lenVar cond body st₀ ⟨oid, obj, hget, hheap⟩
    hinvA hfreshLW hfreshLRB hfreshLRC
  unfold execHoistedLoop at hstep1
  rw [hpre] at hstep1
  have hstep1' : OutcomeEquivExceptList [lenVar, ptrVar]
      (execLoop fuel cond body st₀)
      (execLoop fuel (replaceExpr (.arrLen a) lenVar cond)
                     (replaceInStmt (.arrLen a) lenVar body)
                     { st₀ with env := envSet st₀.env lenVar (.lenVal obj.len) }) :=
    outcomeEquivExcept_weaken (List.Mem.head _) hstep1
  -- Helper: replaceInStmt preserves writtenVars
  have hwrEq : ∀ s, writtenVars (replaceInStmt (.arrLen a) lenVar s) = writtenVars s := by
    intro s
    induction s with
    | skip => rfl
    | assign _ _ => rfl
    | arrSetBind _ _ _ _ => rfl
    | emit _ => rfl
    | seq _ _ ih1 ih2 => simp [replaceInStmt, writtenVars, ih1, ih2]
    | ite _ _ _ ih1 ih2 => simp [replaceInStmt, writtenVars, ih1, ih2]
  -- Helper: replaceExpr does not introduce ptrVar (since ptrVar ≠ lenVar)
  have hreadExpr : ∀ e, ptrVar ∉ exprVars e →
      ptrVar ∉ exprVars (replaceExpr (.arrLen a) lenVar e) := by
    intro e hf
    induction e with
    | constInt _ =>
      unfold replaceExpr; split
      · simp [exprVars, Ne.symm hdistinct]
      · exact hf
    | constBool _ =>
      unfold replaceExpr; split
      · simp [exprVars, Ne.symm hdistinct]
      · exact hf
    | var _ =>
      unfold replaceExpr; split
      · simp [exprVars, Ne.symm hdistinct]
      · exact hf
    | add e₁ e₂ ih1 ih2 =>
      unfold replaceExpr; split
      · simp [exprVars, Ne.symm hdistinct]
      · intro hm
        cases List.mem_append.mp hm with
        | inl h1 => exact ih1 (fun h => hf (List.mem_append_left _ h)) h1
        | inr h2 => exact ih2 (fun h => hf (List.mem_append_right _ h)) h2
    | sub e₁ e₂ ih1 ih2 =>
      unfold replaceExpr; split
      · simp [exprVars, Ne.symm hdistinct]
      · intro hm
        cases List.mem_append.mp hm with
        | inl h1 => exact ih1 (fun h => hf (List.mem_append_left _ h)) h1
        | inr h2 => exact ih2 (fun h => hf (List.mem_append_right _ h)) h2
    | mul e₁ e₂ ih1 ih2 =>
      unfold replaceExpr; split
      · simp [exprVars, Ne.symm hdistinct]
      · intro hm
        cases List.mem_append.mp hm with
        | inl h1 => exact ih1 (fun h => hf (List.mem_append_left _ h)) h1
        | inr h2 => exact ih2 (fun h => hf (List.mem_append_right _ h)) h2
    | lt e₁ e₂ ih1 ih2 =>
      unfold replaceExpr; split
      · simp [exprVars, Ne.symm hdistinct]
      · intro hm
        cases List.mem_append.mp hm with
        | inl h1 => exact ih1 (fun h => hf (List.mem_append_left _ h)) h1
        | inr h2 => exact ih2 (fun h => hf (List.mem_append_right _ h)) h2
    | eq e₁ e₂ ih1 ih2 =>
      unfold replaceExpr; split
      · simp [exprVars, Ne.symm hdistinct]
      · intro hm
        cases List.mem_append.mp hm with
        | inl h1 => exact ih1 (fun h => hf (List.mem_append_left _ h)) h1
        | inr h2 => exact ih2 (fun h => hf (List.mem_append_right _ h)) h2
    | arrLen _ =>
      unfold replaceExpr; split
      · simp [exprVars, Ne.symm hdistinct]
      · exact hf
    | arrDataPtr _ =>
      unfold replaceExpr; split
      · simp [exprVars, Ne.symm hdistinct]
      · exact hf
    | arrTag _ =>
      unfold replaceExpr; split
      · simp [exprVars, Ne.symm hdistinct]
      · exact hf
    | arrEffLen _ _ =>
      unfold replaceExpr; split
      · simp [exprVars, Ne.symm hdistinct]
      · exact hf
    | arrGet x idx ih =>
      unfold replaceExpr; split
      · simp [exprVars, Ne.symm hdistinct]
      · intro hm
        cases hm with
        | head => exact hf (List.Mem.head _)
        | tail _ ht => exact ih (fun h => hf (List.Mem.tail _ h)) ht
    | ptrLoad p idx ih1 ih2 =>
      unfold replaceExpr; split
      · simp [exprVars, Ne.symm hdistinct]
      · intro hm
        cases List.mem_append.mp hm with
        | inl h1 => exact ih1 (fun h => hf (List.mem_append_left _ h)) h1
        | inr h2 => exact ih2 (fun h => hf (List.mem_append_right _ h)) h2
    | divUnsafe e₁ e₂ ih1 ih2 =>
      unfold replaceExpr; split
      · simp [exprVars, Ne.symm hdistinct]
      · intro hm
        cases List.mem_append.mp hm with
        | inl h1 => exact ih1 (fun h => hf (List.mem_append_left _ h)) h1
        | inr h2 => exact ih2 (fun h => hf (List.mem_append_right _ h)) h2
  have hreadStmt : ∀ s, ptrVar ∉ stmtReadVars s →
      ptrVar ∉ stmtReadVars (replaceInStmt (.arrLen a) lenVar s) := by
    intro s hf
    induction s with
    | skip => exact hf
    | assign _ rhs => exact hreadExpr rhs hf
    | arrSetBind _ src idx val =>
      intro hm
      cases hm with
      | head => exact hf (List.Mem.head _)
      | tail _ ht =>
        cases List.mem_append.mp ht with
        | inl h1 => exact hreadExpr idx (fun h => hf (List.Mem.tail _ (List.mem_append_left _ h))) h1
        | inr h2 => exact hreadExpr val (fun h => hf (List.Mem.tail _ (List.mem_append_right _ h))) h2
    | emit e => exact hreadExpr e hf
    | seq s₁ s₂ ih1 ih2 =>
      intro hm
      cases List.mem_append.mp hm with
      | inl h1 => exact ih1 (fun h => hf (List.mem_append_left _ h)) h1
      | inr h2 => exact ih2 (fun h => hf (List.mem_append_right _ h)) h2
    | ite c t f ih1 ih2 =>
      intro hm
      cases List.mem_append.mp hm with
      | inl h1 =>
        cases List.mem_append.mp h1 with
        | inl hc => exact hreadExpr c (fun h => hf (List.mem_append_left _ (List.mem_append_left _ h))) hc
        | inr ht => exact ih1 (fun h => hf (List.mem_append_left _ (List.mem_append_right _ h))) ht
      | inr hf' => exact ih2 (fun h => hf (List.mem_append_right _ h)) hf'
  -- Step 2: hoist arrDataPtr a into ptrVar and lower arrGet
  have hlive1 : LiveArrayVar { st₀ with env := envSet st₀.env lenVar (.lenVal obj.len) } a :=
    ⟨oid, obj, by rw [envGet_envSet_ne _ hlenNeA]; exact hget, hheap⟩
  have hstep2 := lowerArrGetToPtrLoad_preserves_trace_and_result
    fuel a ptrVar (replaceExpr (.arrLen a) lenVar cond) (replaceInStmt (.arrLen a) lenVar body)
    { st₀ with env := envSet st₀.env lenVar (.lenVal obj.len) }
    hinj hlive1
    (by rw [hwrEq]; exact hinvA)
    (by rw [hwrEq]; exact hfreshPW)
    (hreadStmt body hfreshPRB)
    (hreadExpr cond hfreshPRC)
  have hstep2' : OutcomeEquivExceptList [lenVar, ptrVar]
      (execLoop fuel (replaceExpr (.arrLen a) lenVar cond)
                     (replaceInStmt (.arrLen a) lenVar body)
                     { st₀ with env := envSet st₀.env lenVar (.lenVal obj.len) })
      (execPtrHoistedLoop fuel a ptrVar
        (replaceExpr (.arrLen a) lenVar cond)
        (replaceInStmt (.arrLen a) lenVar body)
        { st₀ with env := envSet st₀.env lenVar (.lenVal obj.len) }) :=
    outcomeEquivExcept_weaken (List.Mem.tail _ (List.Mem.head _)) hstep2
  exact outcomeEquivExceptList_trans hstep1' hstep2'

/-! ============================================================================
    Section 6: Constructive Negative-Control Counterexamples (5 Guard Proofs)
    ============================================================================ -/

/-! ### Negative Control 1: Mutable Aliasing Breaks `arrLen` LICM -/

/-- Minimal mutable-aliasing heap update (models C/Java/unsafe aliasing where
    pushing to an alias `b` mutates the shared `ObjId` in-place, changing `len`). -/
def heapPushMut : Heap → ObjId → Int → Heap
  | [], _, _ => []
  | obj :: rest, 0, v =>
      { obj with len := obj.len + 1, elems := obj.elems ++ [v] } :: rest
  | obj :: rest, k + 1, v =>
      obj :: heapPushMut rest k v

/-- A loop step under mutable aliasing: emits `arrLen a`, pushes to alias `b`
    (which shares `oid = 0` with `a`), and increments `i`. -/
def execMutableLoopStep (a b i : Var) (st : State) : State :=
  let tr1 := match evalExpr st.env st.heap (.arrLen a) with
             | some v => st.trace ++ [.emitVal v]
             | none   => st.trace
  let h1 := match envGet st.env b with
            | some (.arrRef oid) => heapPushMut st.heap oid 99
            | _ => st.heap
  let env1 := match envGet st.env i with
              | some (.intVal k) => envSet st.env i (.intVal (k + 1))
              | _ => st.env
  { env := env1, heap := h1, trace := tr1 }

/-- Same loop with `arrLen a` hoisted into `lenVar` before the loop. -/
def execMutableHoistedStep (lenVar b i : Var) (st : State) : State :=
  let tr1 := match envGet st.env lenVar with
             | some v => st.trace ++ [.emitVal v]
             | none   => st.trace
  let h1 := match envGet st.env b with
            | some (.arrRef oid) => heapPushMut st.heap oid 99
            | _ => st.heap
  let env1 := match envGet st.env i with
              | some (.intVal k) => envSet st.env i (.intVal (k + 1))
              | _ => st.env
  { env := env1, heap := h1, trace := tr1 }

/-- **Negative Control 1 (`neg_ctrl_1_mutable_aliasing_breaks_licm`)**:
    When `a` (var 0) and `b` (var 1) alias `oid = 0` in a mutable-aliasing heap,
    `a` is NEVER written by the loop (`0 ∉ [1, 2]`), yet hoisting `arrLen a`
    produces trace `[lenVal 2, lenVal 2]` instead of the true trace
    `[lenVal 2, lenVal 3]`. This proves Zed's immutable zero-aliasing invariant
    is strictly necessary for `arrLen` LICM soundness. -/
theorem neg_ctrl_1_mutable_aliasing_breaks_licm :
    let arr0 : ArrObj := { objTag := tagFlatI64, dataPtr := 64, len := 2, elems := [10, 20] }
    let st₀ : State := {
      env   := [(0, .arrRef 0), (1, .arrRef 0), (2, .intVal 0)]
      heap  := [arr0]
      trace := []
    }
    -- Unhoisted 2-iteration trace: observes length 2, then length 3 after alias push
    let stOrig := execMutableLoopStep 0 1 2 (execMutableLoopStep 0 1 2 st₀)
    -- Hoisted 2-iteration trace: observes stale hoisted length 2 twice!
    let stPre  := { st₀ with env := envSet st₀.env 9 (.lenVal 2) }
    let stHoist := execMutableHoistedStep 9 1 2 (execMutableHoistedStep 9 1 2 stPre)
    stOrig.trace ≠ stHoist.trace := by
  decide

/-- **Negative Control 2 (`neg_ctrl_2_loop_variant_var_breaks_licm`)**:
    When `a` (var 0) IS written inside the loop body (`a ∈ writtenVars body`),
    hoisting `arrGet 0 (constInt 0)` (or `var 0`) produces a different trace
    and result from the unhoisted loop. Proves `invariant` guard is mandatory. -/
theorem neg_ctrl_2_loop_variant_var_breaks_licm :
    let arr0 : ArrObj := { objTag := tagFlatI64, dataPtr := 64, len := 2, elems := [10, 20] }
    let st₀ : State := {
      env   := [(0, .arrRef 0), (1, .intVal 0)]
      heap  := [arr0]
      trace := []
    }
    let cond : Expr := .lt (.var 1) (.constInt 2)
    -- Loop emits a[0], then rebinds a = arrSet(a, 0, 99) and i = i + 1
    let body : Stmt :=
      .seq (.emit (.arrGet 0 (.constInt 0)))
        (.seq (.arrSetBind 0 0 (.constInt 0) (.constInt 99))
              (.assign 1 (.add (.var 1) (.constInt 1))))
    -- Original trace: [10, 99]; Hoisted trace: [10, 10]
    execLoop 5 cond body st₀ ≠ execHoistedLoop 5 (.arrGet 0 (.constInt 0)) 9 cond body st₀ ∧
    ¬ OutcomeEquivExcept 9 (execLoop 5 cond body st₀)
        (execHoistedLoop 5 (.arrGet 0 (.constInt 0)) 9 cond body st₀) := by
  constructor
  · decide
  · intro heq
    simp only [execLoop, execHoistedLoop, execStmt, replaceExpr, replaceInStmt,
               evalExpr, envGet, envSet, allocArr, freshDataPtr,
               OutcomeEquivExcept] at heq
    have htr := heq.1
    cases htr

/-- **Negative Control 3 (`neg_ctrl_3_zero_trip_trap_breaks_licm`)**:
    Hoisting a potentially-trapping expression (`divUnsafe 1 0`) out of a
    0-trip loop (`cond = constBool false`) turns a cleanly terminating `.ok`
    execution into a preheader `.trapped` fault. Proves `preheaderPure` guard
    is mandatory. -/
theorem neg_ctrl_3_zero_trip_trap_breaks_licm :
    let st₀ : State := { env := [(0, .intVal 42)], heap := [], trace := [] }
    let cond : Expr := .constBool false
    let target : Expr := .divUnsafe (.constInt 1) (.constInt 0)
    let body : Stmt := .emit target
    ¬ OutcomeEquivExcept 9 (execLoop 5 cond body st₀)
        (execHoistedLoop 5 target 9 cond body st₀) := by
  dsimp only
  intro heq
  exact heq

/-- **Negative Control 4 (`neg_ctrl_4_nonfresh_hoistVar_clobbers_live_var`)**:
    Choosing a `hoistVar` (var 1) that collides with a live loop variable
    corrupts the observable trace and result. Proves freshness guards are mandatory. -/
theorem neg_ctrl_4_nonfresh_hoistVar_clobbers_live_var :
    let arr0 : ArrObj := { objTag := tagFlatI64, dataPtr := 64, len := 3, elems := [5, 6, 7] }
    let st₀ : State := {
      env   := [(0, .arrRef 0), (1, .intVal 0)]
      heap  := [arr0]
      trace := []
    }
    let cond : Expr := .lt (.var 1) (.arrLen 0)
    let body : Stmt :=
      .seq (.emit (.var 1))
           (.assign 1 (.add (.var 1) (.constInt 1)))
    -- Hoisting `arrLen 0` into `hoistVar = 1` clobbers the induction variable `1`!
    -- Original terminates with trace [0, 1, 2]; hoisted traps immediately because var 1 becomes lenVal 3!
    (match execLoop 10 cond body st₀, execHoistedLoop 10 (.arrLen 0) 1 cond body st₀ with
     | .ok st₁, .trapped _ => st₁.trace == [.emitVal (.intVal 0), .emitVal (.intVal 1), .emitVal (.intVal 2)]
     | _, _ => false) = true := by
  decide

/-- **Negative Control 5 (`neg_ctrl_5_pvec_root_effLen_zero_guard`)**:
    An array promoted to `PVecRoot` (`tagPVecRoot = 30`) with `len = 48` evaluates
    `arrEffLen a tagFlatI64` to `lenVal 0` (fail-closed!), whereas `arrLen a`
    returns `lenVal 48`. Confirms P0 #1 safe effective-length hoisting prevents
    flat-buffer misreads on promoted persistent vectors. -/
theorem neg_ctrl_5_pvec_root_effLen_zero_guard :
    let pvec : ArrObj := { objTag := tagPVecRoot, dataPtr := 128, len := 48, elems := [] }
    let env : Env := [(0, .arrRef 0)]
    let h : Heap := [pvec]
    evalExpr env h (.arrEffLen 0 tagFlatI64) = some (.lenVal 0) ∧
    evalExpr env h (.arrLen 0) = some (.lenVal 48) := by
  decide

/-! ============================================================================
    Section 7: Executable Kernel Witnesses, Master Soundness & Axiom Audit
    ============================================================================ -/

/-- **Executable Witness 1**:
    3-iteration loop reading `arrLen a`, `arrGet a i`, emitting `a[i]`, while
    mutating another array `b` via immutable `arrSetBind b a i 999` on every
    iteration. Combined length + data-pointer hoisting produces the exact same
    trace `[10, 20, 30]` and identical final heap and program variables. -/
theorem witness_1_len_and_ptr_hoist_with_cow_updates :
    let arrA : ArrObj := { objTag := tagFlatI64, dataPtr := 64, len := 3, elems := [10, 20, 30] }
    let st₀ : State := {
      env   := [(0, .arrRef 0), (1, .arrRef 0), (2, .intVal 0)]
      heap  := [arrA]
      trace := []
    }
    -- Loop: while i < arrLen(a) { emit(arrGet(a, i)); b = arrSet(a, i, 999); i = i + 1 }
    let cond : Expr := .lt (.var 2) (.arrLen 0)
    let body : Stmt :=
      .seq (.emit (.arrGet 0 (.var 2)))
        (.seq (.arrSetBind 1 0 (.var 2) (.constInt 999))
              (.assign 2 (.add (.var 2) (.constInt 1))))
    (match execLoop 10 cond body st₀, execLenAndPtrHoistedLoop 10 0 10 11 cond body st₀ with
    | .ok stOrig, .ok stHoist =>
        stOrig.trace == [.emitVal (.intVal 10), .emitVal (.intVal 20), .emitVal (.intVal 30)] &&
        stOrig.trace == stHoist.trace &&
        stOrig.heap == stHoist.heap &&
        envGet stOrig.env 0 == envGet stHoist.env 0 &&
        envGet stOrig.env 1 == envGet stHoist.env 1 &&
        envGet stOrig.env 2 == envGet stHoist.env 2
    | _, _ => false) = true := by
  decide

/-- **Executable Witness 2**:
    0-trip loop (`i = 5`, `i < arrLen a` is false immediately): hoisting
    `arrLen a` and `arrDataPtr a` preserves empty trace `[]` and untouched heap. -/
theorem witness_2_zero_trip_loop_hoist_exact :
    let arrA : ArrObj := { objTag := tagFlatI64, dataPtr := 64, len := 3, elems := [10, 20, 30] }
    let st₀ : State := {
      env   := [(0, .arrRef 0), (2, .intVal 5)]
      heap  := [arrA]
      trace := []
    }
    let cond : Expr := .lt (.var 2) (.arrLen 0)
    let body : Stmt := .emit (.arrGet 0 (.var 2))
    (match execLoop 10 cond body st₀, execLenAndPtrHoistedLoop 10 0 10 11 cond body st₀ with
    | .ok stOrig, .ok stHoist =>
        stOrig.trace == [] &&
        stOrig.trace == stHoist.trace &&
        stOrig.heap == stHoist.heap &&
        envGet stOrig.env 0 == envGet stHoist.env 0 &&
        envGet stOrig.env 2 == envGet stHoist.env 2
    | _, _ => false) = true := by
  decide

/-- **Master End-to-End Soundness Theorem (`zero_alias_licm_master_soundness`)**:
    Consolidates all four pillars of Zed's immutable zero-aliasing LICM:
      (1) General pure loop-invariant expression hoisting (`hoistLoop_preserves_trace_and_result`),
      (2) Array-length hoisting (`hoistArrLen_sound`),
      (3) Array data-pointer hoisting + `arrGet` → `ptrLoad` lowering
          (`lowerArrGetToPtrLoad_preserves_trace_and_result`), and
      (4) Combined dual length + data-pointer hoisting (`hoistLenAndPtr_combined_sound`). -/
theorem zero_alias_licm_master_soundness
    (fuel : Nat) (a lenVar ptrVar : Var) (cond : Expr) (body : Stmt) (st₀ : State)
    (hinj : HeapPtrInjective st₀.heap)
    (hlive : LiveArrayVar st₀ a)
    (hdistinct : lenVar ≠ ptrVar)
    (hlenNeA : lenVar ≠ a)
    (hinvA : a ∉ writtenVars body)
    (hfreshLW : lenVar ∉ writtenVars body)
    (hfreshLRB : lenVar ∉ stmtReadVars body)
    (hfreshLRC : lenVar ∉ exprVars cond)
    (hfreshPW : ptrVar ∉ writtenVars body)
    (hfreshPRB : ptrVar ∉ stmtReadVars body)
    (hfreshPRC : ptrVar ∉ exprVars cond) :
    OutcomeEquivExcept lenVar
      (execLoop fuel cond body st₀)
      (execHoistedLoop fuel (.arrLen a) lenVar cond body st₀) ∧
    OutcomeEquivExcept ptrVar
      (execLoop fuel cond body st₀)
      (execHoistedLoop fuel (.arrDataPtr a) ptrVar cond body st₀) ∧
    OutcomeEquivExcept ptrVar
      (execLoop fuel cond body st₀)
      (execPtrHoistedLoop fuel a ptrVar cond body st₀) ∧
    OutcomeEquivExceptList [lenVar, ptrVar]
      (execLoop fuel cond body st₀)
      (execLenAndPtrHoistedLoop fuel a lenVar ptrVar cond body st₀) :=
  ⟨hoistArrLen_sound fuel a lenVar cond body st₀ hlive hinvA hfreshLW hfreshLRB hfreshLRC,
   hoistArrDataPtr_sound fuel a ptrVar cond body st₀ hlive hinvA hfreshPW hfreshPRB hfreshPRC,
   lowerArrGetToPtrLoad_preserves_trace_and_result fuel a ptrVar cond body st₀
     hinj hlive hinvA hfreshPW hfreshPRB hfreshPRC,
   hoistLenAndPtr_combined_sound fuel a lenVar ptrVar cond body st₀
     hinj hlive hdistinct hlenNeA hinvA hfreshLW hfreshLRB hfreshLRC
     hfreshPW hfreshPRB hfreshPRC⟩

end ZedVerify.ZeroAliasLicmHoistSound

/-! ### Zero-Trust Axiom Audit -/

/-- info: 'ZedVerify.ZeroAliasLicmHoistSound.hoistLoop_preserves_trace_and_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZeroAliasLicmHoistSound.hoistLoop_preserves_trace_and_result

/-- info: 'ZedVerify.ZeroAliasLicmHoistSound.lowerArrGetToPtrLoad_preserves_trace_and_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZeroAliasLicmHoistSound.lowerArrGetToPtrLoad_preserves_trace_and_result

/-- info: 'ZedVerify.ZeroAliasLicmHoistSound.zero_alias_licm_master_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZeroAliasLicmHoistSound.zero_alias_licm_master_soundness

/-- info: 'ZedVerify.ZeroAliasLicmHoistSound.neg_ctrl_1_mutable_aliasing_breaks_licm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZeroAliasLicmHoistSound.neg_ctrl_1_mutable_aliasing_breaks_licm
