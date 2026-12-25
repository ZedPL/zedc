/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Zero-Capture Lambda Environment & Closure-Box Elimination (`lower_closure.zed`)
  Direct Function-Pointer Lowering, Evaluation Equivalence, and Perceus RC Balance
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ZeroCaptureClosureElideSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing that:

    1. Under Perceus owned-by-default reference counting, every heap object (data
       records `.kData`, closure environments `.kEnv`, and boxed closure pairs
       `.kClosure`) maintains exact per-object RC conservation
       (`rc + drops = 1 + dups`, `live ↔ rc > 0`) across allocation, read, copy-on-write
       mutation (`cowWriteData`), `s1_rc_dup`, and cascading `s1_rc_drop`.
    2. Free-variable analysis (`freeVars`, `exprUsesThis`, mirroring
       `elab/lower_closure.zed::compute_lambda_captures` and
       `stage1_driver/closure_fv.zed::collect_free_vars`) is sound with respect to
       big-step operational semantics: two environments agreeing on `freeVars e`
       (and `this` when `exprUsesThis e`) produce identical evaluation outcomes and
       identical heap transitions.
    3. When a lifted lambda or local function satisfies the zero-capture elision
       guard (`canElideClosure`: empty capture list, every free variable of the body
       bound by parameters, no `this` receiver reference, and `.directElidable` ABI),
       lowering it directly to an unboxed function pointer `.vFnPtr fid` instead of
       allocating a heap closure pair `s1_box_pair(cp, 0)` establishes an address-
       bijection bisimulation (`HeapSim`) with boxed-closure execution:
         - Every data object and every non-elided closure maintains identical `rc`,
           `dups`, `drops`, `live`, and `payload`, yielding identical COW in-place vs.
           clone decisions.
         - Observable scalar results (`vInt`, `vBool`, `vUnit`) are bit-identical.
         - Every elided zero-capture instantiation saves 1 heap allocation and all
           associated closure `s1_rc_dup`/`s1_rc_drop` operations (exact `k`-iteration
           savings proven inductively).
         - Contiguous local-function run reordering (`order_local_fn_run`) preserves
           zero-capture partitioning and scoping invariants.
    4. Concrete negative-control counterexample theorems (`¬ ...`) prove that dropping
       any safety guard (non-empty captures, undeclared free variable in body, `this`
       capture, raw closure pointer-identity inspection, heterogeneous boxed/FFI/
       `@cryptosafe` ABI mismatch, missing transitive environment drop on capturing
       closures, or unbalanced RC drop) breaks semantic equivalence or RC balance.

  Structure:
    Part 1 — Core Types, Values, Environments & Perceus RC Heap Model
    Part 2 — Source Lambda IR, Free-Variable Analysis & Operational Semantics
    Part 3 — Zero-Capture Elision Guard, Lowering Modes & Free-Variable Soundness
    Part 4 — Address-Bijection Bisimulation (`HeapSim`, `ValSim`, `EnvSim`)
    Part 5 — End-to-End Soundness, Preservation, Exact Allocation/RC Savings & Local-Fn Ordering
    Part 6 — Negative-Control Counterexample Theorems (`¬ ...`)
    Part 7 — Kernel-Checked Executable Witnesses (`decide`) & Zero-Trust Axiom Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/ZeroCaptureClosureElideSound.lean
-/

namespace ZedVerify.ZeroCaptureClosureElideSound

/-! ============================================================================
    Part 1: Core Types, Values, Environments & Perceus RC Heap Model
    ============================================================================ -/

/-- Variable identifier (0-indexed). -/
abbrev VarId := Nat

/-- Function / lifted-closure symbol identifier (0-indexed into `Program.funcs`). -/
abbrev FuncId := Nat

/-- Perceus heap object address (0-indexed into `Heap.objs`). -/
abbrev Addr := Nat

/-- Classification of Perceus heap objects in `lower_closure.zed`. -/
inductive ObjKind where
  | kData    -- User data / boxed record / array payload
  | kEnv     -- Heap-allocated closure capture environment (`emit_alloc_words_rc`)
  | kClosure -- Boxed closure pair `(code_ptr, env_ptr)` (`s1_box_pair`)
  deriving DecidableEq, Repr

/-- Returns `true` iff the object kind is closure runtime overhead (`.kEnv` or `.kClosure`). -/
def ObjKind.isClosureOverhead : ObjKind → Bool
  | .kData => false
  | .kEnv => true
  | .kClosure => true

/-- Runtime values in the closure-lowering machine. -/
inductive Val where
  | vInt (n : Int)
  | vBool (b : Bool)
  | vUnit
  | vPtr (a : Addr)     -- Perceus RC-managed heap pointer
  | vFnPtr (fid : FuncId) -- Unboxed static function pointer (zero heap allocation, non-RC)
  deriving DecidableEq, Repr

/-- Returns `true` iff `v` is an observable scalar value (non-pointer, non-closure). -/
def Val.isScalar : Val → Bool
  | .vInt _ => true
  | .vBool _ => true
  | .vUnit => true
  | .vPtr _ => false
  | .vFnPtr _ => false

/-- Extracts a heap address if `v` is a Perceus heap pointer. -/
def Val.asPtr? : Val → Option Addr
  | .vPtr a => some a
  | _ => none

/-- Association-list lexical environment mapping `VarId` to `Val`. -/
abbrev Env := List (VarId × Val)

/-- Looks up variable `x` in lexical environment `env` (most recent binding wins). -/
def Env.lookup (env : Env) (x : VarId) : Option Val :=
  match env with
  | [] => none
  | (k, v) :: rest => if k == x then some v else Env.lookup rest x

/-- Extends `env` with binding `x ↦ v`. -/
def Env.bind (env : Env) (x : VarId) (v : Val) : Env :=
  (x, v) :: env

/-- Binds a list of variable names to a list of values (head-first into `base`). -/
def Env.bindMany : List VarId → List Val → Env → Env
  | [], _, base => base
  | _, [], base => base
  | x :: xs, v :: vs, base => Env.bindMany xs vs ((x, v) :: base)

theorem Env.lookup_bind_same (env : Env) (x : VarId) (v : Val) :
    Env.lookup (Env.bind env x v) x = some v := by
  simp [Env.bind, Env.lookup]

theorem Env.lookup_bind_ne (env : Env) (x y : VarId) (v : Val) (hne : x ≠ y) :
    Env.lookup (Env.bind env x v) y = Env.lookup env y := by
  simp [Env.bind, Env.lookup, hne]

/-- A single Perceus-managed heap object with exact RC accounting counters. -/
structure HeapObj where
  kind : ObjKind
  rc : Nat
  dups : Nat
  drops : Nat
  live : Bool
  payload : Int
  envVals : List Val
  cloFunc : FuncId
  cloEnv : Option Addr
  deriving DecidableEq, Repr

/-- Per-object Perceus accounting and liveness well-formedness invariant:
    `rc + drops = 1 + dups` and `live = true ↔ rc > 0`. -/
def HeapObj.wf (obj : HeapObj) : Prop :=
  obj.rc + obj.drops = 1 + obj.dups ∧ (obj.live = true ↔ obj.rc > 0)

/-- Perceus heap store with explicit closure-overhead counters. -/
structure Heap where
  objs : List HeapObj
  cloAllocs : Nat
  cloRcOps : Nat
  deriving DecidableEq, Repr

/-- Empty initial Perceus heap. -/
def Heap.empty : Heap :=
  { objs := [], cloAllocs := 0, cloRcOps := 0 }

/-- Safe lookup of heap object at address `a`. -/
def Heap.get? (h : Heap) (a : Addr) : Option HeapObj :=
  h.objs[a]?

/-- Reference count of address `a` (`0` if out of bounds). -/
def Heap.rcOf (h : Heap) (a : Addr) : Nat :=
  match h.get? a with
  | some obj => obj.rc
  | none => 0

/-- Returns `true` iff address `a` is in bounds and live. -/
def Heap.isLive (h : Heap) (a : Addr) : Bool :=
  match h.get? a with
  | some obj => obj.live
  | none => false

/-- Whole-heap Perceus well-formedness: every allocated object satisfies `HeapObj.wf`. -/
def Heap.wf (h : Heap) : Prop :=
  ∀ a obj, h.get? a = some obj → obj.wf

/-- Allocates a fresh `.kData` object with `rc = 1`, `live = true`. -/
def Heap.allocData (h : Heap) (payload : Int) : Addr × Heap :=
  let a := h.objs.length
  let obj : HeapObj :=
    { kind := .kData, rc := 1, dups := 0, drops := 0, live := true,
      payload := payload, envVals := [], cloFunc := 0, cloEnv := none }
  (a, { h with objs := h.objs ++ [obj] })

/-- Allocates a fresh `.kEnv` capture-environment object with `rc = 1`, `live = true`. -/
def Heap.allocEnv (h : Heap) (vals : List Val) : Addr × Heap :=
  let a := h.objs.length
  let obj : HeapObj :=
    { kind := .kEnv, rc := 1, dups := 0, drops := 0, live := true,
      payload := 0, envVals := vals, cloFunc := 0, cloEnv := none }
  (a, { objs := h.objs ++ [obj], cloAllocs := h.cloAllocs + 1, cloRcOps := h.cloRcOps })

/-- Allocates a fresh `.kClosure` boxed pair `(fid, envOpt)` (`s1_box_pair`) with `rc = 1`. -/
def Heap.allocClosure (h : Heap) (fid : FuncId) (envOpt : Option Addr) : Addr × Heap :=
  let a := h.objs.length
  let obj : HeapObj :=
    { kind := .kClosure, rc := 1, dups := 0, drops := 0, live := true,
      payload := 0, envVals := [], cloFunc := fid, cloEnv := envOpt }
  (a, { objs := h.objs ++ [obj], cloAllocs := h.cloAllocs + 1, cloRcOps := h.cloRcOps })

/-- Reads integer payload of a live `.kData` object. -/
def Heap.readData (h : Heap) (a : Addr) : Option Int :=
  match h.get? a with
  | some obj => if obj.live && obj.kind == .kData then some obj.payload else none
  | none => none

/-- Reads captured value list of a live `.kEnv` object. -/
def Heap.readEnv (h : Heap) (a : Addr) : Option (List Val) :=
  match h.get? a with
  | some obj => if obj.live && obj.kind == .kEnv then some obj.envVals else none
  | none => none

/-- Reads `(cloFunc, cloEnv)` of a live `.kClosure` object. -/
def Heap.readClosure (h : Heap) (a : Addr) : Option (FuncId × Option Addr) :=
  match h.get? a with
  | some obj => if obj.live && obj.kind == .kClosure then some (obj.cloFunc, obj.cloEnv) else none
  | none => none

/-- Single-object `s1_rc_dup` on address `a` (no-op if dead or out of bounds). -/
def Heap.rcDupRaw (h : Heap) (a : Addr) : Heap :=
  match h.get? a with
  | some obj =>
    if obj.live then
      let obj' := { obj with rc := obj.rc + 1, dups := obj.dups + 1, live := true }
      let ops' := if obj.kind.isClosureOverhead then h.cloRcOps + 1 else h.cloRcOps
      { h with objs := List.set h.objs a obj', cloRcOps := ops' }
    else h
  | none => h

/-- Single-object `s1_rc_drop` on address `a` (no-op if dead or `rc = 0` or OOB). -/
def Heap.rcDropRaw (h : Heap) (a : Addr) : Heap :=
  match h.get? a with
  | some obj =>
    if obj.live && obj.rc > 0 then
      let newRc := obj.rc - 1
      let obj' := { obj with rc := newRc, drops := obj.drops + 1, live := decide (newRc > 0) }
      let ops' := if obj.kind.isClosureOverhead then h.cloRcOps + 1 else h.cloRcOps
      { h with objs := List.set h.objs a obj', cloRcOps := ops' }
    else h
  | none => h

/-- Value-level `s1_rc_dup`: increments RC for heap pointers; no-op for scalars and `.vFnPtr`. -/
def Heap.rcDupVal (h : Heap) (v : Val) : Heap :=
  match v with
  | .vPtr a => h.rcDupRaw a
  | _ => h

/-- Duplicates all pointer values in a capture list (called when building a `.kEnv`). -/
def Heap.rcDupVals (h : Heap) : List Val → Heap
  | [] => h
  | v :: rest => (h.rcDupVal v).rcDupVals rest

/-- Drops all pointer values in a list via `rcDropRaw` (used when freeing a `.kEnv`). -/
def Heap.rcDropRawVals (h : Heap) : List Val → Heap
  | [] => h
  | v :: rest =>
    let h1 := match v with | .vPtr a => h.rcDropRaw a | _ => h
    h1.rcDropRawVals rest

/-- Value-level cascading Perceus `s1_rc_drop`:
    - For `.vPtr a`: decrements `a`. If `a` was a `.kClosure` reaching `rc = 0` with
      `cloEnv = some ea`, transitively drops `ea`; if `ea` reaches `rc = 0`, drops all
      captured pointers in `ea.envVals`.
    - For scalars and unboxed `.vFnPtr`: strict no-op (zero RC traffic). -/
def Heap.rcDropVal (h : Heap) (v : Val) : Heap :=
  match v with
  | .vPtr a =>
    match h.get? a with
    | some obj =>
      if obj.live && obj.rc > 0 then
        let h1 := h.rcDropRaw a
        if obj.rc == 1 && obj.kind == .kClosure then
          match obj.cloEnv with
          | none => h1
          | some ea =>
            match h1.get? ea with
            | some eobj =>
              if eobj.live && eobj.rc > 0 then
                let h2 := h1.rcDropRaw ea
                if eobj.rc == 1 && eobj.kind == .kEnv then
                  h2.rcDropRawVals eobj.envVals
                else h2
              else h1
            | none => h1
        else h1
      else h
    | none => h
  | _ => h

/-- Perceus Copy-on-Write (`cowWriteData`) on a live `.kData` object:
    - If `rc = 1`: mutates `payload` in-place at `a`.
    - If `rc > 1`: drops `a` (`rcDropRaw`) and allocates a fresh `.kData` clone.
    - Otherwise: traps (`none`). -/
def Heap.cowWriteData (h : Heap) (a : Addr) (newPayload : Int) : Option (Addr × Heap) :=
  match h.get? a with
  | some obj =>
    if obj.live && obj.kind == .kData then
      if obj.rc == 1 then
        some (a, { h with objs := List.set h.objs a { obj with payload := newPayload } })
      else if obj.rc > 1 then
        let hDropped := h.rcDropRaw a
        some (hDropped.allocData newPayload)
      else none
    else none
  | none => none

/-! ### Part 1B: Heap Lookup, Length & Perceus Well-Formedness Proofs -/

theorem Heap.get?_eq (h : Heap) (a : Addr) : h.get? a = h.objs[a]? := rfl

theorem Heap.lt_of_get?_some {h : Heap} {a : Addr} {obj : HeapObj}
    (hget : h.get? a = some obj) : a < h.objs.length := by
  by_cases hlt : a < h.objs.length
  · exact hlt
  · have hnone : h.objs[a]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
    rw [Heap.get?_eq, hnone] at hget
    cases hget

theorem Heap.empty_wf : Heap.empty.wf := by
  intro a obj hget
  simp [Heap.empty, Heap.get?] at hget

theorem Heap.get?_allocData_same (h : Heap) (p : Int) :
    (h.allocData p).2.get? (h.allocData p).1 =
      some { kind := .kData, rc := 1, dups := 0, drops := 0, live := true,
             payload := p, envVals := [], cloFunc := 0, cloEnv := none } := by
  simp [Heap.allocData, Heap.get?]

theorem Heap.get?_allocData_old (h : Heap) (p : Int) {a : Addr} (hlt : a < h.objs.length) :
    (h.allocData p).2.get? a = h.get? a := by
  simp [Heap.allocData, Heap.get?, List.getElem?_append_left hlt]

theorem Heap.get?_allocEnv_same (h : Heap) (vs : List Val) :
    (h.allocEnv vs).2.get? (h.allocEnv vs).1 =
      some { kind := .kEnv, rc := 1, dups := 0, drops := 0, live := true,
             payload := 0, envVals := vs, cloFunc := 0, cloEnv := none } := by
  simp [Heap.allocEnv, Heap.get?]

theorem Heap.get?_allocEnv_old (h : Heap) (vs : List Val) {a : Addr} (hlt : a < h.objs.length) :
    (h.allocEnv vs).2.get? a = h.get? a := by
  simp [Heap.allocEnv, Heap.get?, List.getElem?_append_left hlt]

theorem Heap.get?_allocClosure_same (h : Heap) (fid : FuncId) (eo : Option Addr) :
    (h.allocClosure fid eo).2.get? (h.allocClosure fid eo).1 =
      some { kind := .kClosure, rc := 1, dups := 0, drops := 0, live := true,
             payload := 0, envVals := [], cloFunc := fid, cloEnv := eo } := by
  simp [Heap.allocClosure, Heap.get?]

theorem Heap.get?_allocClosure_old (h : Heap) (fid : FuncId) (eo : Option Addr)
    {a : Addr} (hlt : a < h.objs.length) :
    (h.allocClosure fid eo).2.get? a = h.get? a := by
  simp [Heap.allocClosure, Heap.get?, List.getElem?_append_left hlt]

theorem Heap.length_rcDupRaw (h : Heap) (a : Addr) :
    (h.rcDupRaw a).objs.length = h.objs.length := by
  unfold Heap.rcDupRaw
  cases h.get? a with
  | none => rfl
  | some obj =>
    dsimp only
    split <;> simp

theorem Heap.length_rcDropRaw (h : Heap) (a : Addr) :
    (h.rcDropRaw a).objs.length = h.objs.length := by
  unfold Heap.rcDropRaw
  cases h.get? a with
  | none => rfl
  | some obj =>
    dsimp only
    split <;> simp

theorem Heap.length_rcDupVal (h : Heap) (v : Val) :
    (h.rcDupVal v).objs.length = h.objs.length := by
  cases v with
  | vPtr a => exact h.length_rcDupRaw a
  | _ => rfl

theorem Heap.length_rcDupVals (h : Heap) (vs : List Val) :
    (h.rcDupVals vs).objs.length = h.objs.length := by
  induction vs generalizing h with
  | nil => rfl
  | cons v rest ih =>
    simp only [Heap.rcDupVals]
    rw [ih, Heap.length_rcDupVal]

theorem Heap.length_rcDropRawVals (h : Heap) (vs : List Val) :
    (h.rcDropRawVals vs).objs.length = h.objs.length := by
  induction vs generalizing h with
  | nil => rfl
  | cons v rest ih =>
    simp only [Heap.rcDropRawVals]
    rw [ih]
    cases v with
    | vPtr a => exact h.length_rcDropRaw a
    | _ => rfl

theorem Heap.length_rcDropVal (h : Heap) (v : Val) :
    (h.rcDropVal v).objs.length = h.objs.length := by
  cases v with
  | vPtr a =>
    simp only [Heap.rcDropVal]
    split
    · split
      · split
        · split
          · exact h.length_rcDropRaw a
          · split
            · split
              · split
                · rw [Heap.length_rcDropRawVals, Heap.length_rcDropRaw, Heap.length_rcDropRaw]
                · rw [Heap.length_rcDropRaw, Heap.length_rcDropRaw]
              · exact h.length_rcDropRaw a
            · exact h.length_rcDropRaw a
        · exact h.length_rcDropRaw a
      · rfl
    · rfl
  | _ => rfl

theorem Heap.get?_rcDupRaw_ne (h : Heap) (a b : Addr) (hne : a ≠ b) :
    (h.rcDupRaw a).get? b = h.get? b := by
  unfold Heap.rcDupRaw
  cases h.get? a with
  | none => rfl
  | some obj =>
    dsimp only
    split
    · simp [Heap.get?, List.getElem?_set_ne hne]
    · rfl

theorem Heap.get?_rcDropRaw_ne (h : Heap) (a b : Addr) (hne : a ≠ b) :
    (h.rcDropRaw a).get? b = h.get? b := by
  unfold Heap.rcDropRaw
  cases h.get? a with
  | none => rfl
  | some obj =>
    dsimp only
    split
    · simp [Heap.get?, List.getElem?_set_ne hne]
    · rfl

theorem Heap.allocData_wf {h : Heap} (hwf : h.wf) (p : Int) :
    (h.allocData p).2.wf := by
  intro a obj hget
  unfold Heap.allocData at hget
  simp only [Heap.get?] at hget
  by_cases hlt : a < h.objs.length
  · rw [List.getElem?_append_left hlt] at hget
    exact hwf a obj hget
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hget
    have heq : a - h.objs.length = 0 := by
      cases hdiff : a - h.objs.length with
      | zero => rfl
      | succ n =>
        rw [hdiff] at hget
        simp at hget
    rw [heq] at hget
    simp at hget
    subst hget
    constructor <;> simp

theorem Heap.allocEnv_wf {h : Heap} (hwf : h.wf) (vs : List Val) :
    (h.allocEnv vs).2.wf := by
  intro a obj hget
  unfold Heap.allocEnv at hget
  simp only [Heap.get?] at hget
  by_cases hlt : a < h.objs.length
  · rw [List.getElem?_append_left hlt] at hget
    exact hwf a obj hget
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hget
    have heq : a - h.objs.length = 0 := by
      cases hdiff : a - h.objs.length with
      | zero => rfl
      | succ n =>
        rw [hdiff] at hget
        simp at hget
    rw [heq] at hget
    simp at hget
    subst hget
    constructor <;> simp

theorem Heap.allocClosure_wf {h : Heap} (hwf : h.wf) (fid : FuncId) (eo : Option Addr) :
    (h.allocClosure fid eo).2.wf := by
  intro a obj hget
  unfold Heap.allocClosure at hget
  simp only [Heap.get?] at hget
  by_cases hlt : a < h.objs.length
  · rw [List.getElem?_append_left hlt] at hget
    exact hwf a obj hget
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hget
    have heq : a - h.objs.length = 0 := by
      cases hdiff : a - h.objs.length with
      | zero => rfl
      | succ n =>
        rw [hdiff] at hget
        simp at hget
    rw [heq] at hget
    simp at hget
    subst hget
    constructor <;> simp

theorem Heap.rcDupRaw_wf {h : Heap} (hwf : h.wf) (a : Addr) :
    (h.rcDupRaw a).wf := by
  intro b obj hget
  unfold Heap.rcDupRaw at hget
  cases hga : h.get? a with
  | none =>
    rw [hga] at hget
    exact hwf b obj hget
  | some orig =>
    rw [hga] at hget
    dsimp only at hget
    split at hget
    · by_cases hab : a = b
      · subst hab
        have hlt := Heap.lt_of_get?_some hga
        simp only [Heap.get?, List.getElem?_set_self hlt] at hget
        cases hget
        have ⟨hcons, _⟩ := hwf a orig hga
        constructor
        · dsimp only; omega
        · simp
      · simp only [Heap.get?, List.getElem?_set_ne hab] at hget
        exact hwf b obj hget
    · exact hwf b obj hget

theorem Heap.rcDropRaw_wf {h : Heap} (hwf : h.wf) (a : Addr) :
    (h.rcDropRaw a).wf := by
  intro b obj hget
  unfold Heap.rcDropRaw at hget
  cases hga : h.get? a with
  | none =>
    rw [hga] at hget
    exact hwf b obj hget
  | some orig =>
    rw [hga] at hget
    dsimp only at hget
    split at hget
    · rename_i hcond
      have hpos : orig.rc > 0 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hcond.2
      by_cases hab : a = b
      · subst hab
        have hlt := Heap.lt_of_get?_some hga
        simp only [Heap.get?, List.getElem?_set_self hlt] at hget
        cases hget
        have ⟨hcons, _⟩ := hwf a orig hga
        constructor
        · dsimp only; omega
        · simp
      · simp only [Heap.get?, List.getElem?_set_ne hab] at hget
        exact hwf b obj hget
    · exact hwf b obj hget

theorem Heap.rcDupVal_wf {h : Heap} (hwf : h.wf) (v : Val) :
    (h.rcDupVal v).wf := by
  cases v with
  | vPtr a => exact Heap.rcDupRaw_wf hwf a
  | _ => exact hwf

theorem Heap.rcDupVals_wf {h : Heap} (hwf : h.wf) (vs : List Val) :
    (h.rcDupVals vs).wf := by
  induction vs generalizing h with
  | nil => exact hwf
  | cons v rest ih =>
    simp only [Heap.rcDupVals]
    exact ih (Heap.rcDupVal_wf hwf v)

theorem Heap.rcDropRawVals_wf {h : Heap} (hwf : h.wf) (vs : List Val) :
    (h.rcDropRawVals vs).wf := by
  induction vs generalizing h with
  | nil => exact hwf
  | cons v rest ih =>
    simp only [Heap.rcDropRawVals]
    apply ih
    cases v with
    | vPtr a => exact Heap.rcDropRaw_wf hwf a
    | _ => exact hwf

theorem Heap.rcDropVal_wf {h : Heap} (hwf : h.wf) (v : Val) :
    (h.rcDropVal v).wf := by
  cases v with
  | vPtr a =>
    simp only [Heap.rcDropVal]
    split
    · split
      · split
        · split
          · exact Heap.rcDropRaw_wf hwf a
          · split
            · split
              · split
                · exact Heap.rcDropRawVals_wf (Heap.rcDropRaw_wf (Heap.rcDropRaw_wf hwf a) _) _
                · exact Heap.rcDropRaw_wf (Heap.rcDropRaw_wf hwf a) _
              · exact Heap.rcDropRaw_wf hwf a
            · exact Heap.rcDropRaw_wf hwf a
        · exact Heap.rcDropRaw_wf hwf a
      · exact hwf
    · exact hwf
  | _ => exact hwf

theorem Heap.cowWriteData_wf {h : Heap} (hwf : h.wf) {a : Addr} {p : Int}
    {a' : Addr} {h' : Heap} (hcow : h.cowWriteData a p = some (a', h')) :
    h'.wf := by
  unfold Heap.cowWriteData at hcow
  cases hga : h.get? a with
  | none => rw [hga] at hcow; cases hcow
  | some orig =>
    rw [hga] at hcow
    dsimp only at hcow
    split at hcow
    · split at hcow
      · cases hcow
        intro b obj hget
        by_cases hab : a = b
        · subst hab
          have hlt := Heap.lt_of_get?_some hga
          simp only [Heap.get?, List.getElem?_set_self hlt] at hget
          cases hget
          have horig := hwf a orig hga
          exact horig
        · simp only [Heap.get?, List.getElem?_set_ne hab] at hget
          exact hwf b obj hget
      · split at hcow
        · cases hcow
          exact Heap.allocData_wf (Heap.rcDropRaw_wf hwf a) p
        · cases hcow
    · cases hcow

/-- Exact Perceus RC conservation corollary for any well-formed heap. -/
theorem Heap.wf_rc_conservation {h : Heap} (hwf : h.wf) {a : Addr} {obj : HeapObj}
    (hget : h.get? a = some obj) :
    obj.rc + obj.drops = 1 + obj.dups ∧ (obj.live = true ↔ obj.rc > 0) :=
  hwf a obj hget

/-! ============================================================================
    Part 2: Source Lambda IR, Free-Variable Analysis & Operational Semantics
    ============================================================================ -/

/-- Calling-convention / ABI boundary classification for a lifted closure or local function. -/
inductive ClosureAbi where
  | directElidable -- Internal call sites support unboxed direct function pointers
  | uniformBoxed   -- Escapes into heterogeneous closure array / boxed-pair indirect call
  | exportedFfi    -- Crosses exported C / FFI boundary requiring uniform closure ABI
  | cryptoSafe     -- Inside `@cryptosafe` isolation boundary (no representation change)
  deriving DecidableEq, Repr

/-- Core expression IR covering data heap ops, Perceus RC ops, lambdas, indirect calls,
    direct calls, `this` references, and raw pointer-identity comparison. -/
inductive Expr where
  | eInt (n : Int)
  | eBool (b : Bool)
  | eUnit
  | eVar (x : VarId)
  | eThis
  | eAdd (lhs rhs : Expr)
  | eSub (lhs rhs : Expr)
  | eEq (lhs rhs : Expr)
  | ePtrEq (lhs rhs : Expr) -- Raw pointer-address identity check (obstructs closure elision)
  | eLet (x : VarId) (rhs body : Expr)
  | eIf (cond thn els : Expr)
  | eAllocData (payload : Expr)
  | eReadData (ptr : Expr)
  | eCowWrite (ptr val : Expr)
  | eDup (target : Expr) (body : Expr)  -- Explicit `s1_rc_dup(target); body`
  | eDrop (target : Expr) (body : Expr) -- Explicit `s1_rc_drop(target); body`
  | eMakeClosure (fid : FuncId) (capVars : List VarId) (usesThis : Bool) (abi : ClosureAbi)
  | eCallClo (callee : Expr) (args : List Expr)
  | eCallCloBoxedOnly (callee : Expr) (args : List Expr) -- Strict boxed-pair ABI call (`s1_box_pair`)
  | eCallDirect (fid : FuncId) (args : List Expr)

/-- Function / lifted-closure body definition in a program's function table. -/
structure FuncDef where
  params : List VarId
  captures : List VarId
  body : Expr
  usesThis : Bool
  abi : ClosureAbi

/-- Whole-program closure-lowering unit (table of lifted functions + entry expression). -/
structure Program where
  funcs : List FuncDef
  entry : Expr

/-- Looks up function definition `fid` in `prog`. -/
def Program.getFunc? (prog : Program) (fid : FuncId) : Option FuncDef :=
  prog.funcs[fid]?

/-- Lowering execution mode:
    - `.boxed`: baseline `lower_closure.zed` (`s1_box_pair(cp, ep)` for every lambda).
    - `.elided`: zero-capture elision (direct `.vFnPtr fid` when `canElideClosure`). -/
inductive LowerMode where
  | boxed
  | elided
  deriving DecidableEq, Repr

/-- Runtime fault classification for operational semantics. -/
inductive EvalErr where
  | outOfFuel
  | unboundVar (x : VarId)
  | missingThis
  | unknownFunc (fid : FuncId)
  | typeError
  | useAfterFree (a : Addr)
  | arityMismatch
  | abiMismatch
  deriving DecidableEq, Repr

/-- Result monad for big-step operational evaluation. -/
inductive EvalRes (α : Type) where
  | ok (val : α)
  | err (e : EvalErr)
  deriving DecidableEq, Repr

/-! ### Free-Variable & Guard Analyzers (Mirroring `elab/lower_closure.zed`) -/

/-- Removes all occurrences of `x` from a variable list. -/
def removeVar (x : VarId) (vs : List VarId) : List VarId :=
  vs.filter (fun v => v != x)

theorem mem_removeVar_iff (x y : VarId) (vs : List VarId) :
    y ∈ removeVar x vs ↔ y ∈ vs ∧ y ≠ x := by
  simp [removeVar]

mutual
  /-- Exact free variables of an expression (mirrors `compute_lambda_captures`). -/
  def freeVars : Expr → List VarId
    | .eInt _ => []
    | .eBool _ => []
    | .eUnit => []
    | .eVar x => [x]
    | .eThis => []
    | .eAdd a b => freeVars a ++ freeVars b
    | .eSub a b => freeVars a ++ freeVars b
    | .eEq a b => freeVars a ++ freeVars b
    | .ePtrEq a b => freeVars a ++ freeVars b
    | .eLet x rhs body => freeVars rhs ++ removeVar x (freeVars body)
    | .eIf c t e => freeVars c ++ freeVars t ++ freeVars e
    | .eAllocData p => freeVars p
    | .eReadData p => freeVars p
    | .eCowWrite p v => freeVars p ++ freeVars v
    | .eDup t b => freeVars t ++ freeVars b
    | .eDrop t b => freeVars t ++ freeVars b
    | .eMakeClosure _ caps _ _ => caps
    | .eCallClo callee args => freeVars callee ++ freeVarsList args
    | .eCallCloBoxedOnly callee args => freeVars callee ++ freeVarsList args
    | .eCallDirect _ args => freeVarsList args

  /-- Free variables across an argument expression list. -/
  def freeVarsList : List Expr → List VarId
    | [] => []
    | e :: es => freeVars e ++ freeVarsList es
end

mutual
  /-- Returns `true` iff `e` (or a nested closure creation) references `this`. -/
  def exprUsesThis : Expr → Bool
    | .eInt _ => false
    | .eBool _ => false
    | .eUnit => false
    | .eVar _ => false
    | .eThis => true
    | .eAdd a b => exprUsesThis a || exprUsesThis b
    | .eSub a b => exprUsesThis a || exprUsesThis b
    | .eEq a b => exprUsesThis a || exprUsesThis b
    | .ePtrEq a b => exprUsesThis a || exprUsesThis b
    | .eLet _ rhs body => exprUsesThis rhs || exprUsesThis body
    | .eIf c t e => exprUsesThis c || exprUsesThis t || exprUsesThis e
    | .eAllocData p => exprUsesThis p
    | .eReadData p => exprUsesThis p
    | .eCowWrite p v => exprUsesThis p || exprUsesThis v
    | .eDup t b => exprUsesThis t || exprUsesThis b
    | .eDrop t b => exprUsesThis t || exprUsesThis b
    | .eMakeClosure _ _ usesThis _ => usesThis
    | .eCallClo callee args => exprUsesThis callee || exprUsesThisList args
    | .eCallCloBoxedOnly callee args => exprUsesThis callee || exprUsesThisList args
    | .eCallDirect _ args => exprUsesThisList args

  def exprUsesThisList : List Expr → Bool
    | [] => false
    | e :: es => exprUsesThis e || exprUsesThisList es
end

mutual
  /-- Returns `true` iff `e` contains NO raw pointer-identity comparison (`ePtrEq`)
      and NO strict boxed-only call (`eCallCloBoxedOnly`) on potentially elided closures. -/
  def exprElideSafe : Expr → Bool
    | .eInt _ => true
    | .eBool _ => true
    | .eUnit => true
    | .eVar _ => true
    | .eThis => true
    | .eAdd a b => exprElideSafe a && exprElideSafe b
    | .eSub a b => exprElideSafe a && exprElideSafe b
    | .eEq a b => exprElideSafe a && exprElideSafe b
    | .ePtrEq _ _ => false
    | .eLet _ rhs body => exprElideSafe rhs && exprElideSafe body
    | .eIf c t e => exprElideSafe c && exprElideSafe t && exprElideSafe e
    | .eAllocData p => exprElideSafe p
    | .eReadData p => exprElideSafe p
    | .eCowWrite p v => exprElideSafe p && exprElideSafe v
    | .eDup t b => exprElideSafe t && exprElideSafe b
    | .eDrop t b => exprElideSafe t && exprElideSafe b
    | .eMakeClosure _ _ _ _ => true
    | .eCallClo callee args => exprElideSafe callee && exprElideSafeList args
    | .eCallCloBoxedOnly _ _ => false
    | .eCallDirect _ args => exprElideSafeList args

  def exprElideSafeList : List Expr → Bool
    | [] => true
    | e :: es => exprElideSafe e && exprElideSafeList es
end

/-- Mandatory 4-part zero-capture elision guard for a lifted function `f`:
    1. `f.captures.isEmpty` — zero declared capture variables.
    2. `(freeVars f.body).all (fun v => f.params.contains v)` — every free variable of
       `f.body` is bound by `f.params` (exact zero-capture static analysis).
    3. `!f.usesThis && !exprUsesThis f.body` — no `this` receiver capture.
    4. `f.abi == .directElidable` — ABI permits direct function-pointer lowering
       (not `.uniformBoxed`, `.exportedFfi`, or `.cryptoSafe`). -/
def canElideClosure (f : FuncDef) : Bool :=
  f.captures.isEmpty &&
  (freeVars f.body).all (fun v => f.params.contains v) &&
  !f.usesThis &&
  !exprUsesThis f.body &&
  (f.abi == .directElidable)

/-- Program-level check whether function `fid` is eligible for zero-capture elision. -/
def Program.canElideFunc (prog : Program) (fid : FuncId) : Bool :=
  match prog.getFunc? fid with
  | some f => canElideClosure f
  | none => false

/-- Well-formedness of a `eMakeClosure` site relative to its target `FuncDef` in `prog`:
    the call-site capture list, `usesThis`, and `abi` match the lifted function's signature. -/
def Program.makeSiteMatches (prog : Program) (fid : FuncId) (capVars : List VarId)
    (usesThis : Bool) (abi : ClosureAbi) : Bool :=
  match prog.getFunc? fid with
  | some f => (f.captures == capVars) && (f.usesThis == usesThis) && (f.abi == abi)
  | none => false

mutual
  /-- Every `eMakeClosure` inside `e` matches its lifted `FuncDef` in `prog`. -/
  def exprMakeSitesWF (prog : Program) : Expr → Bool
    | .eInt _ => true
    | .eBool _ => true
    | .eUnit => true
    | .eVar _ => true
    | .eThis => true
    | .eAdd a b => exprMakeSitesWF prog a && exprMakeSitesWF prog b
    | .eSub a b => exprMakeSitesWF prog a && exprMakeSitesWF prog b
    | .eEq a b => exprMakeSitesWF prog a && exprMakeSitesWF prog b
    | .ePtrEq a b => exprMakeSitesWF prog a && exprMakeSitesWF prog b
    | .eLet _ rhs body => exprMakeSitesWF prog rhs && exprMakeSitesWF prog body
    | .eIf c t e => exprMakeSitesWF prog c && exprMakeSitesWF prog t && exprMakeSitesWF prog e
    | .eAllocData p => exprMakeSitesWF prog p
    | .eReadData p => exprMakeSitesWF prog p
    | .eCowWrite p v => exprMakeSitesWF prog p && exprMakeSitesWF prog v
    | .eDup t b => exprMakeSitesWF prog t && exprMakeSitesWF prog b
    | .eDrop t b => exprMakeSitesWF prog t && exprMakeSitesWF prog b
    | .eMakeClosure fid caps uThis abi => prog.makeSiteMatches fid caps uThis abi
    | .eCallClo callee args => exprMakeSitesWF prog callee && exprMakeSitesWFList prog args
    | .eCallCloBoxedOnly callee args => exprMakeSitesWF prog callee && exprMakeSitesWFList prog args
    | .eCallDirect _ args => exprMakeSitesWFList prog args

  def exprMakeSitesWFList (prog : Program) : List Expr → Bool
    | [] => true
    | e :: es => exprMakeSitesWF prog e && exprMakeSitesWFList prog es
end

/-- Whole-program elision safety invariant: every function body and entry expression is
    elision-safe and has well-formed closure-creation sites. -/
def Program.wfElide (prog : Program) : Prop :=
  exprElideSafe prog.entry = true ∧
  exprMakeSitesWF prog prog.entry = true ∧
  (∀ fid f, prog.getFunc? fid = some f →
    exprElideSafe f.body = true ∧ exprMakeSitesWF prog f.body = true)

/-! ### Big-Step Fuel-Indexed Operational Semantics -/

/-- Evaluates a list of capture variable names from `env`. -/
def evalCapVars (env : Env) : List VarId → EvalRes (List Val)
  | [] => .ok []
  | x :: xs =>
    match Env.lookup env x with
    | none => .err (.unboundVar x)
    | some v =>
      match evalCapVars env xs with
      | .err e => .err e
      | .ok vs => .ok (v :: vs)

mutual
  /-- Fuel-indexed big-step operational semantics parameterized by `LowerMode`
      (`.boxed` vs. `.elided`). -/
  def evalExpr (mode : LowerMode) (prog : Program) :
      Nat → Env → Option Val → Heap → Expr → EvalRes (Val × Heap)
    | 0, _, _, _, _ => .err .outOfFuel
    | fuel + 1, env, thisOpt, h, e =>
      match e with
      | .eInt n => .ok (.vInt n, h)
      | .eBool b => .ok (.vBool b, h)
      | .eUnit => .ok (.vUnit, h)
      | .eVar x =>
        match Env.lookup env x with
        | some v => .ok (v, h)
        | none => .err (.unboundVar x)
      | .eThis =>
        match thisOpt with
        | some v => .ok (v, h)
        | none => .err .missingThis
      | .eAdd lhs rhs =>
        match evalExpr mode prog fuel env thisOpt h lhs with
        | .err er => .err er
        | .ok (.vInt n1, h1) =>
          match evalExpr mode prog fuel env thisOpt h1 rhs with
          | .err er => .err er
          | .ok (.vInt n2, h2) => .ok (.vInt (n1 + n2), h2)
          | .ok _ => .err .typeError
        | .ok _ => .err .typeError
      | .eSub lhs rhs =>
        match evalExpr mode prog fuel env thisOpt h lhs with
        | .err er => .err er
        | .ok (.vInt n1, h1) =>
          match evalExpr mode prog fuel env thisOpt h1 rhs with
          | .err er => .err er
          | .ok (.vInt n2, h2) => .ok (.vInt (n1 - n2), h2)
          | .ok _ => .err .typeError
        | .ok _ => .err .typeError
      | .eEq lhs rhs =>
        match evalExpr mode prog fuel env thisOpt h lhs with
        | .err er => .err er
        | .ok (v1, h1) =>
          match evalExpr mode prog fuel env thisOpt h1 rhs with
          | .err er => .err er
          | .ok (v2, h2) =>
            match v1, v2 with
            | .vInt n1, .vInt n2 => .ok (.vBool (n1 == n2), h2)
            | .vBool b1, .vBool b2 => .ok (.vBool (b1 == b2), h2)
            | .vUnit, .vUnit => .ok (.vBool true, h2)
            | _, _ => .err .typeError
      | .ePtrEq lhs rhs =>
        match evalExpr mode prog fuel env thisOpt h lhs with
        | .err er => .err er
        | .ok (v1, h1) =>
          match evalExpr mode prog fuel env thisOpt h1 rhs with
          | .err er => .err er
          | .ok (v2, h2) => .ok (.vBool (v1 == v2), h2)
      | .eLet x rhs body =>
        match evalExpr mode prog fuel env thisOpt h rhs with
        | .err er => .err er
        | .ok (vr, h1) =>
          evalExpr mode prog fuel (Env.bind env x vr) thisOpt h1 body
      | .eIf cond thn els =>
        match evalExpr mode prog fuel env thisOpt h cond with
        | .err er => .err er
        | .ok (.vBool b, h1) =>
          if b then evalExpr mode prog fuel env thisOpt h1 thn
          else evalExpr mode prog fuel env thisOpt h1 els
        | .ok _ => .err .typeError
      | .eAllocData payloadExpr =>
        match evalExpr mode prog fuel env thisOpt h payloadExpr with
        | .err er => .err er
        | .ok (.vInt n, h1) =>
          let (a, h2) := h1.allocData n
          .ok (.vPtr a, h2)
        | .ok _ => .err .typeError
      | .eReadData ptrExpr =>
        match evalExpr mode prog fuel env thisOpt h ptrExpr with
        | .err er => .err er
        | .ok (.vPtr a, h1) =>
          match h1.readData a with
          | some n => .ok (.vInt n, h1)
          | none => .err (.useAfterFree a)
        | .ok _ => .err .typeError
      | .eCowWrite ptrExpr valExpr =>
        match evalExpr mode prog fuel env thisOpt h ptrExpr with
        | .err er => .err er
        | .ok (.vPtr a, h1) =>
          match evalExpr mode prog fuel env thisOpt h1 valExpr with
          | .err er => .err er
          | .ok (.vInt n, h2) =>
            match h2.cowWriteData a n with
            | some (a', h3) => .ok (.vPtr a', h3)
            | none => .err (.useAfterFree a)
          | .ok _ => .err .typeError
        | .ok _ => .err .typeError
      | .eDup targetExpr body =>
        match evalExpr mode prog fuel env thisOpt h targetExpr with
        | .err er => .err er
        | .ok (vt, h1) =>
          let h2 := h1.rcDupVal vt
          evalExpr mode prog fuel env thisOpt h2 body
      | .eDrop targetExpr body =>
        match evalExpr mode prog fuel env thisOpt h targetExpr with
        | .err er => .err er
        | .ok (vt, h1) =>
          let h2 := h1.rcDropVal vt
          evalExpr mode prog fuel env thisOpt h2 body
      | .eMakeClosure fid capVars usesThis _abi =>
        match prog.getFunc? fid with
        | none => .err (.unknownFunc fid)
        | some f =>
          if mode == .elided && canElideClosure f then
            -- Zero-capture direct function-pointer lowering: 0 heap allocs, 0 RC ops
            .ok (.vFnPtr fid, h)
          else
            -- Standard boxed-closure lowering (`lift_clo` in `lower_closure.zed`)
            if capVars.isEmpty && !usesThis then
              -- Null environment (`ep = 0`), boxed `s1_box_pair(cp, 0)`
              let (ca, h1) := h.allocClosure fid none
              .ok (.vPtr ca, h1)
            else
              match evalCapVars env capVars with
              | .err er => .err er
              | .ok capVals =>
                let envList :=
                  if usesThis then
                    match thisOpt with
                    | some tv => tv :: capVals
                    | none => capVals
                  else capVals
                if usesThis && thisOpt.isNone then
                  .err .missingThis
                else
                  let hDup := h.rcDupVals envList
                  let (ea, hEnv) := hDup.allocEnv envList
                  let (ca, hClo) := hEnv.allocClosure fid (some ea)
                  .ok (.vPtr ca, hClo)
      | .eCallClo calleeExpr argExprs =>
        match evalExpr mode prog fuel env thisOpt h calleeExpr with
        | .err er => .err er
        | .ok (calleeVal, h1) =>
          match evalExprList mode prog fuel env thisOpt h1 argExprs with
          | .err er => .err er
          | .ok (argVals, h2) =>
            match calleeVal with
            | .vFnPtr fid =>
              match prog.getFunc? fid with
              | none => .err (.unknownFunc fid)
              | some f =>
                if f.params.length != argVals.length then
                  .err .arityMismatch
                else
                  let callEnv := Env.bindMany f.params argVals []
                  evalExpr mode prog fuel callEnv none h2 f.body
            | .vPtr ca =>
              match h2.readClosure ca with
              | none => .err (.useAfterFree ca)
              | some (fid, envOpt) =>
                match prog.getFunc? fid with
                | none => .err (.unknownFunc fid)
                | some f =>
                  if f.params.length != argVals.length then
                    .err .arityMismatch
                  else
                    match envOpt with
                    | none =>
                      let callEnv := Env.bindMany f.params argVals []
                      evalExpr mode prog fuel callEnv none h2 f.body
                    | some ea =>
                      match h2.readEnv ea with
                      | none => .err (.useAfterFree ea)
                      | some capVals =>
                        if f.usesThis then
                          match capVals with
                          | tv :: restCaps =>
                            let baseEnv := Env.bindMany f.captures restCaps []
                            let callEnv := Env.bindMany f.params argVals baseEnv
                            evalExpr mode prog fuel callEnv (some tv) h2 f.body
                          | [] => .err .missingThis
                        else
                          let baseEnv := Env.bindMany f.captures capVals []
                          let callEnv := Env.bindMany f.params argVals baseEnv
                          evalExpr mode prog fuel callEnv none h2 f.body
            | _ => .err .typeError
      | .eCallCloBoxedOnly calleeExpr argExprs =>
        -- Strict boxed-closure ABI call: requires `.vPtr ca` (faults on `.vFnPtr`)
        match evalExpr mode prog fuel env thisOpt h calleeExpr with
        | .err er => .err er
        | .ok (calleeVal, h1) =>
          match evalExprList mode prog fuel env thisOpt h1 argExprs with
          | .err er => .err er
          | .ok (argVals, h2) =>
            match calleeVal with
            | .vPtr ca =>
              match h2.readClosure ca with
              | none => .err (.useAfterFree ca)
              | some (fid, envOpt) =>
                match prog.getFunc? fid with
                | none => .err (.unknownFunc fid)
                | some f =>
                  if f.params.length != argVals.length then
                    .err .arityMismatch
                  else
                    match envOpt with
                    | none =>
                      let callEnv := Env.bindMany f.params argVals []
                      evalExpr mode prog fuel callEnv none h2 f.body
                    | some ea =>
                      match h2.readEnv ea with
                      | none => .err (.useAfterFree ea)
                      | some capVals =>
                        let baseEnv := Env.bindMany f.captures capVals []
                        let callEnv := Env.bindMany f.params argVals baseEnv
                        evalExpr mode prog fuel callEnv none h2 f.body
            | .vFnPtr _ => .err .abiMismatch
            | _ => .err .typeError
      | .eCallDirect fid argExprs =>
        match evalExprList mode prog fuel env thisOpt h argExprs with
        | .err er => .err er
        | .ok (argVals, h1) =>
          match prog.getFunc? fid with
          | none => .err (.unknownFunc fid)
          | some f =>
            if f.params.length != argVals.length then
              .err .arityMismatch
            else
              let callEnv := Env.bindMany f.params argVals []
              evalExpr mode prog fuel callEnv none h1 f.body

  /-- Left-to-right evaluation of an argument expression list. -/
  def evalExprList (mode : LowerMode) (prog : Program) :
      Nat → Env → Option Val → Heap → List Expr → EvalRes (List Val × Heap)
    | 0, _, _, _, _ => .err .outOfFuel
    | _ + 1, _, _, h, [] => .ok ([], h)
    | fuel + 1, env, thisOpt, h, e :: es =>
      match evalExpr mode prog fuel env thisOpt h e with
      | .err er => .err er
      | .ok (v, h1) =>
        match evalExprList mode prog fuel env thisOpt h1 es with
        | .err er => .err er
        | .ok (vs, h2) => .ok (v :: vs, h2)
end

/-- Evaluates a whole program from empty environment and empty Perceus heap. -/
def evalProgram (mode : LowerMode) (prog : Program) (fuel : Nat) : EvalRes (Val × Heap) :=
  evalExpr mode prog fuel [] none Heap.empty prog.entry

/-! ============================================================================
    Part 3: Operational Preservation, Free-Variable Soundness & Guard Properties
    ============================================================================ -/

/-! ### Part 3A: Zero-Capture Guard Decomposition Lemmas -/

theorem canElideClosure_captures_empty {f : FuncDef} (h : canElideClosure f = true) :
    f.captures = [] := by
  unfold canElideClosure at h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  exact h.1.1.1.1

theorem canElideClosure_fv_subset_params {f : FuncDef} (h : canElideClosure f = true) :
    ∀ x ∈ freeVars f.body, x ∈ f.params := by
  unfold canElideClosure at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact h.1.1.1.2

theorem canElideClosure_no_this {f : FuncDef} (h : canElideClosure f = true) :
    f.usesThis = false ∧ exprUsesThis f.body = false := by
  unfold canElideClosure at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.2, h.1.2⟩

theorem canElideClosure_abi_direct {f : FuncDef} (h : canElideClosure f = true) :
    f.abi = .directElidable := by
  unfold canElideClosure at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

theorem canElideClosure_false_of_nonempty_captures {f : FuncDef} (h : f.captures ≠ []) :
    canElideClosure f = false := by
  cases hc : canElideClosure f with
  | false => rfl
  | true => exact absurd (canElideClosure_captures_empty hc) h

theorem canElideClosure_false_of_usesThis {f : FuncDef}
    (h : f.usesThis = true ∨ exprUsesThis f.body = true) :
    canElideClosure f = false := by
  cases hc : canElideClosure f with
  | false => rfl
  | true =>
    have ⟨h1, h2⟩ := canElideClosure_no_this hc
    cases h with
    | inl ht => rw [h1] at ht; cases ht
    | inr ht => rw [h2] at ht; cases ht

theorem canElideClosure_false_of_non_direct_abi {f : FuncDef} (h : f.abi ≠ .directElidable) :
    canElideClosure f = false := by
  cases hc : canElideClosure f with
  | false => rfl
  | true => exact absurd (canElideClosure_abi_direct hc) h

/-! ### Part 3B: Operational Preservation of Perceus Heap Well-Formedness -/

theorem evalExpr_and_list_preserves_wf (mode : LowerMode) (prog : Program) (fuel : Nat) :
    (∀ env thisOpt h e v h',
      h.wf → evalExpr mode prog fuel env thisOpt h e = .ok (v, h') → h'.wf) ∧
    (∀ env thisOpt h es vs h',
      h.wf → evalExprList mode prog fuel env thisOpt h es = .ok (vs, h') → h'.wf) := by
  induction fuel with
  | zero =>
    constructor
    · intro _ _ _ _ _ _ _ hev; cases hev
    · intro _ _ _ _ _ _ _ hev; cases hev
  | succ k ih =>
    obtain ⟨ihE, ihL⟩ := ih
    constructor
    · intro env thisOpt h e v h' hwf hev
      cases e with
      | eInt _ | eBool _ | eUnit =>
        simp only [evalExpr] at hev; cases hev; exact hwf
      | eVar x =>
        simp only [evalExpr] at hev
        cases hlu : Env.lookup env x <;> rw [hlu] at hev <;> cases hev
        exact hwf
      | eThis =>
        simp only [evalExpr] at hev
        cases thisOpt <;> cases hev
        exact hwf
      | eAdd a b | eSub a b =>
        simp only [evalExpr] at hev
        cases ha : evalExpr mode prog k env thisOpt h a with
        | err _ => rw [ha] at hev; cases hev
        | ok r1 =>
          obtain ⟨v1, h1⟩ := r1; rw [ha] at hev
          cases v1 with
          | vInt n1 =>
            dsimp only at hev
            cases hb : evalExpr mode prog k env thisOpt h1 b with
            | err _ => rw [hb] at hev; cases hev
            | ok r2 =>
              obtain ⟨v2, h2⟩ := r2; rw [hb] at hev
              cases v2 with
              | vInt n2 =>
                cases hev
                exact ihE _ _ _ _ _ _ (ihE _ _ _ _ _ _ hwf ha) hb
              | _ => cases hev
          | _ => cases hev
      | eEq a b =>
        simp only [evalExpr] at hev
        cases ha : evalExpr mode prog k env thisOpt h a with
        | err _ => rw [ha] at hev; cases hev
        | ok r1 =>
          obtain ⟨v1, h1⟩ := r1; rw [ha] at hev; dsimp only at hev
          cases hb : evalExpr mode prog k env thisOpt h1 b with
          | err _ => rw [hb] at hev; cases hev
          | ok r2 =>
            obtain ⟨v2, h2⟩ := r2; rw [hb] at hev
            have hwf2 := ihE _ _ _ _ _ _ (ihE _ _ _ _ _ _ hwf ha) hb
            cases v1 <;> cases v2 <;> cases hev <;> exact hwf2
      | ePtrEq a b =>
        simp only [evalExpr] at hev
        cases ha : evalExpr mode prog k env thisOpt h a with
        | err _ => rw [ha] at hev; cases hev
        | ok r1 =>
          obtain ⟨v1, h1⟩ := r1; rw [ha] at hev; dsimp only at hev
          cases hb : evalExpr mode prog k env thisOpt h1 b with
          | err _ => rw [hb] at hev; cases hev
          | ok r2 =>
            obtain ⟨v2, h2⟩ := r2; rw [hb] at hev
            cases hev
            exact ihE _ _ _ _ _ _ (ihE _ _ _ _ _ _ hwf ha) hb
      | eLet x rhs body =>
        simp only [evalExpr] at hev
        cases hr : evalExpr mode prog k env thisOpt h rhs with
        | err _ => rw [hr] at hev; cases hev
        | ok r1 =>
          obtain ⟨vr, h1⟩ := r1; rw [hr] at hev; dsimp only at hev
          exact ihE _ _ _ _ _ _ (ihE _ _ _ _ _ _ hwf hr) hev
      | eIf c t f =>
        simp only [evalExpr] at hev
        cases hc : evalExpr mode prog k env thisOpt h c with
        | err _ => rw [hc] at hev; cases hev
        | ok r1 =>
          obtain ⟨vc, h1⟩ := r1; rw [hc] at hev
          cases vc with
          | vBool b =>
            dsimp only at hev
            have hwf1 := ihE _ _ _ _ _ _ hwf hc
            cases b with
            | true => simp only [↓reduceIte] at hev; exact ihE _ _ _ _ _ _ hwf1 hev
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at hev; exact ihE _ _ _ _ _ _ hwf1 hev
          | _ => cases hev
      | eAllocData p =>
        simp only [evalExpr] at hev
        cases hp : evalExpr mode prog k env thisOpt h p with
        | err _ => rw [hp] at hev; cases hev
        | ok r1 =>
          obtain ⟨vp, h1⟩ := r1; rw [hp] at hev
          cases vp with
          | vInt n =>
            dsimp only at hev
            cases hev
            exact Heap.allocData_wf (ihE _ _ _ _ _ _ hwf hp) n
          | _ => cases hev
      | eReadData p =>
        simp only [evalExpr] at hev
        cases hp : evalExpr mode prog k env thisOpt h p with
        | err _ => rw [hp] at hev; cases hev
        | ok r1 =>
          obtain ⟨vp, h1⟩ := r1; rw [hp] at hev
          cases vp with
          | vPtr a =>
            dsimp only at hev
            cases hr : h1.readData a with
            | none => rw [hr] at hev; cases hev
            | some n => rw [hr] at hev; cases hev; exact ihE _ _ _ _ _ _ hwf hp
          | _ => cases hev
      | eCowWrite p ve =>
        simp only [evalExpr] at hev
        cases hp : evalExpr mode prog k env thisOpt h p with
        | err _ => rw [hp] at hev; cases hev
        | ok r1 =>
          obtain ⟨vp, h1⟩ := r1; rw [hp] at hev
          cases vp with
          | vPtr a =>
            dsimp only at hev
            cases hve : evalExpr mode prog k env thisOpt h1 ve with
            | err _ => rw [hve] at hev; cases hev
            | ok r2 =>
              obtain ⟨vv, h2⟩ := r2; rw [hve] at hev
              cases vv with
              | vInt n =>
                dsimp only at hev
                cases hcow : h2.cowWriteData a n with
                | none => rw [hcow] at hev; cases hev
                | some r3 =>
                  rw [hcow] at hev; obtain ⟨a', h3⟩ := r3; cases hev
                  exact Heap.cowWriteData_wf (ihE _ _ _ _ _ _ (ihE _ _ _ _ _ _ hwf hp) hve) hcow
              | _ => cases hev
          | _ => cases hev
      | eDup t body =>
        simp only [evalExpr] at hev
        cases ht : evalExpr mode prog k env thisOpt h t with
        | err _ => rw [ht] at hev; cases hev
        | ok r1 =>
          obtain ⟨vt, h1⟩ := r1; rw [ht] at hev; dsimp only at hev
          exact ihE _ _ _ _ _ _ (Heap.rcDupVal_wf (ihE _ _ _ _ _ _ hwf ht) vt) hev
      | eDrop t body =>
        simp only [evalExpr] at hev
        cases ht : evalExpr mode prog k env thisOpt h t with
        | err _ => rw [ht] at hev; cases hev
        | ok r1 =>
          obtain ⟨vt, h1⟩ := r1; rw [ht] at hev; dsimp only at hev
          exact ihE _ _ _ _ _ _ (Heap.rcDropVal_wf (ihE _ _ _ _ _ _ hwf ht) vt) hev
      | eMakeClosure fid caps uThis abi =>
        simp only [evalExpr] at hev
        cases hgf : prog.getFunc? fid with
        | none => rw [hgf] at hev; cases hev
        | some fn =>
          rw [hgf] at hev; dsimp only at hev
          split at hev
          · cases hev; exact hwf
          · split at hev
            · cases hev; exact Heap.allocClosure_wf hwf fid none
            · cases hcv : evalCapVars env caps with
              | err _ => rw [hcv] at hev; cases hev
              | ok cvals =>
                rw [hcv] at hev; dsimp only at hev
                split at hev
                · cases hev
                · cases hev
                  exact Heap.allocClosure_wf (Heap.allocEnv_wf (Heap.rcDupVals_wf hwf _) _) _ _
      | eCallClo callee args =>
        simp only [evalExpr] at hev
        cases hc : evalExpr mode prog k env thisOpt h callee with
        | err _ => rw [hc] at hev; cases hev
        | ok r1 =>
          obtain ⟨vc, h1⟩ := r1; rw [hc] at hev; dsimp only at hev
          cases ha : evalExprList mode prog k env thisOpt h1 args with
          | err _ => rw [ha] at hev; cases hev
          | ok r2 =>
            obtain ⟨avals, h2⟩ := r2; rw [ha] at hev; dsimp only at hev
            have hwf2 := ihL _ _ _ _ _ _ (ihE _ _ _ _ _ _ hwf hc) ha
            cases vc with
            | vFnPtr fid =>
              dsimp only at hev
              cases hgf : prog.getFunc? fid with
              | none => rw [hgf] at hev; cases hev
              | some fn =>
                rw [hgf] at hev; dsimp only at hev
                split at hev
                · cases hev
                · exact ihE _ _ _ _ _ _ hwf2 hev
            | vPtr ca =>
              dsimp only at hev
              cases hrc : h2.readClosure ca with
              | none => rw [hrc] at hev; cases hev
              | some rc =>
                obtain ⟨fid, envOpt⟩ := rc; rw [hrc] at hev; dsimp only at hev
                cases hgf : prog.getFunc? fid with
                | none => rw [hgf] at hev; cases hev
                | some fn =>
                  rw [hgf] at hev; dsimp only at hev
                  split at hev
                  · cases hev
                  · cases envOpt with
                    | none => exact ihE _ _ _ _ _ _ hwf2 hev
                    | some ea =>
                      dsimp only at hev
                      cases hre : h2.readEnv ea with
                      | none => rw [hre] at hev; cases hev
                      | some cvals =>
                        rw [hre] at hev; dsimp only at hev
                        split at hev
                        · cases cvals with
                          | nil => cases hev
                          | cons tv rest => exact ihE _ _ _ _ _ _ hwf2 hev
                        · exact ihE _ _ _ _ _ _ hwf2 hev
            | _ => cases hev
      | eCallCloBoxedOnly callee args =>
        simp only [evalExpr] at hev
        cases hc : evalExpr mode prog k env thisOpt h callee with
        | err _ => rw [hc] at hev; cases hev
        | ok r1 =>
          obtain ⟨vc, h1⟩ := r1; rw [hc] at hev; dsimp only at hev
          cases ha : evalExprList mode prog k env thisOpt h1 args with
          | err _ => rw [ha] at hev; cases hev
          | ok r2 =>
            obtain ⟨avals, h2⟩ := r2; rw [ha] at hev; dsimp only at hev
            have hwf2 := ihL _ _ _ _ _ _ (ihE _ _ _ _ _ _ hwf hc) ha
            cases vc with
            | vPtr ca =>
              dsimp only at hev
              cases hrc : h2.readClosure ca with
              | none => rw [hrc] at hev; cases hev
              | some rc =>
                obtain ⟨fid, envOpt⟩ := rc; rw [hrc] at hev; dsimp only at hev
                cases hgf : prog.getFunc? fid with
                | none => rw [hgf] at hev; cases hev
                | some fn =>
                  rw [hgf] at hev; dsimp only at hev
                  split at hev
                  · cases hev
                  · cases envOpt with
                    | none => exact ihE _ _ _ _ _ _ hwf2 hev
                    | some ea =>
                      dsimp only at hev
                      cases hre : h2.readEnv ea with
                      | none => rw [hre] at hev; cases hev
                      | some cvals => rw [hre] at hev; exact ihE _ _ _ _ _ _ hwf2 hev
            | _ => cases hev
      | eCallDirect fid args =>
        simp only [evalExpr] at hev
        cases ha : evalExprList mode prog k env thisOpt h args with
        | err _ => rw [ha] at hev; cases hev
        | ok r1 =>
          obtain ⟨avals, h1⟩ := r1; rw [ha] at hev; dsimp only at hev
          have hwf1 := ihL _ _ _ _ _ _ hwf ha
          cases hgf : prog.getFunc? fid with
          | none => rw [hgf] at hev; cases hev
          | some fn =>
            rw [hgf] at hev; dsimp only at hev
            split at hev
            · cases hev
            · exact ihE _ _ _ _ _ _ hwf1 hev
    · intro env thisOpt h es vs h' hwf hev
      cases es with
      | nil => simp only [evalExprList] at hev; cases hev; exact hwf
      | cons e rest =>
        simp only [evalExprList] at hev
        cases he1 : evalExpr mode prog k env thisOpt h e with
        | err _ => rw [he1] at hev; cases hev
        | ok r1 =>
          obtain ⟨v1, h1⟩ := r1; rw [he1] at hev; dsimp only at hev
          cases he2 : evalExprList mode prog k env thisOpt h1 rest with
          | err _ => rw [he2] at hev; cases hev
          | ok r2 =>
            obtain ⟨vs2, h2⟩ := r2; rw [he2] at hev; dsimp only at hev
            cases hev
            exact ihL _ _ _ _ _ _ (ihE _ _ _ _ _ _ hwf he1) he2

/-- Whole-expression Perceus heap well-formedness preservation. -/
theorem evalExpr_preserves_wf {mode : LowerMode} {prog : Program} {fuel : Nat}
    {env : Env} {thisOpt : Option Val} {h : Heap} {e : Expr} {v : Val} {h' : Heap}
    (hwf : h.wf) (hev : evalExpr mode prog fuel env thisOpt h e = .ok (v, h')) :
    h'.wf :=
  (evalExpr_and_list_preserves_wf mode prog fuel).1 env thisOpt h e v h' hwf hev

/-! ### Part 3C: Free-Variable Soundness & Zero-Capture Environment Irrelevance -/

theorem evalCapVars_agree {env1 env2 : Env} {caps : List VarId}
    (hagree : ∀ x ∈ caps, Env.lookup env1 x = Env.lookup env2 x) :
    evalCapVars env1 caps = evalCapVars env2 caps := by
  induction caps with
  | nil => rfl
  | cons x xs ih =>
    simp only [evalCapVars]
    rw [hagree x (List.mem_cons_self ..)]
    cases Env.lookup env2 x with
    | none => rfl
    | some v =>
      rw [ih (fun y hy => hagree y (List.mem_cons_of_mem x hy))]

theorem evalExpr_and_list_env_agree_on_fv (mode : LowerMode) (prog : Program) (fuel : Nat) :
    (∀ env1 env2 this1 this2 h e,
      (∀ x ∈ freeVars e, Env.lookup env1 x = Env.lookup env2 x) →
      (exprUsesThis e = true → this1 = this2) →
      evalExpr mode prog fuel env1 this1 h e = evalExpr mode prog fuel env2 this2 h e) ∧
    (∀ env1 env2 this1 this2 h es,
      (∀ x ∈ freeVarsList es, Env.lookup env1 x = Env.lookup env2 x) →
      (exprUsesThisList es = true → this1 = this2) →
      evalExprList mode prog fuel env1 this1 h es = evalExprList mode prog fuel env2 this2 h es) := by
  induction fuel with
  | zero =>
    constructor <;> (intro _ _ _ _ _ _ _ _; rfl)
  | succ k ih =>
    obtain ⟨ihE, ihL⟩ := ih
    constructor
    · intro env1 env2 this1 this2 h e hfv hthis
      cases e with
      | eInt _ | eBool _ | eUnit => rfl
      | eVar x =>
        simp only [evalExpr]
        rw [hfv x (by simp [freeVars])]
      | eThis =>
        simp only [evalExpr]
        rw [hthis (by simp [exprUsesThis])]
      | eAdd a b | eSub a b | eEq a b | ePtrEq a b =>
        simp only [evalExpr]
        have ha : evalExpr mode prog k env1 this1 h a = evalExpr mode prog k env2 this2 h a :=
          ihE _ _ _ _ _ _
            (fun x hx => hfv x (by simp [freeVars, hx]))
            (fun ht => hthis (by simp [exprUsesThis, ht]))
        rw [ha]
        cases evalExpr mode prog k env2 this2 h a with
        | err _ => rfl
        | ok r1 =>
          obtain ⟨v1, h1⟩ := r1
          have hb : evalExpr mode prog k env1 this1 h1 b = evalExpr mode prog k env2 this2 h1 b :=
            ihE _ _ _ _ _ _
              (fun x hx => hfv x (by simp [freeVars, hx]))
              (fun ht => hthis (by simp [exprUsesThis, ht]))
          first | (cases v1 <;> simp only [hb]) | rw [hb]
      | eLet x rhs body =>
        simp only [evalExpr]
        have hr : evalExpr mode prog k env1 this1 h rhs = evalExpr mode prog k env2 this2 h rhs :=
          ihE _ _ _ _ _ _
            (fun y hy => hfv y (by simp [freeVars, hy]))
            (fun ht => hthis (by simp [exprUsesThis, ht]))
        rw [hr]
        cases evalExpr mode prog k env2 this2 h rhs with
        | err _ => rfl
        | ok r1 =>
          obtain ⟨vr, h1⟩ := r1
          apply ihE
          · intro y hy
            by_cases hxy : x = y
            · subst hxy; simp [Env.lookup_bind_same]
            · rw [Env.lookup_bind_ne _ _ _ _ hxy, Env.lookup_bind_ne _ _ _ _ hxy]
              apply hfv y
              simp [freeVars, mem_removeVar_iff, hy, Ne.symm hxy]
          · intro ht; exact hthis (by simp [exprUsesThis, ht])
      | eIf c t f =>
        simp only [evalExpr]
        have hc : evalExpr mode prog k env1 this1 h c = evalExpr mode prog k env2 this2 h c :=
          ihE _ _ _ _ _ _
            (fun x hx => hfv x (by simp [freeVars, hx]))
            (fun ht => hthis (by simp [exprUsesThis, ht]))
        rw [hc]
        cases evalExpr mode prog k env2 this2 h c with
        | err _ => rfl
        | ok r1 =>
          obtain ⟨vc, h1⟩ := r1
          cases vc with
          | vBool b =>
            cases b with
            | true =>
              simp only [↓reduceIte]
              exact ihE _ _ _ _ _ _
                (fun x hx => hfv x (by simp [freeVars, hx]))
                (fun ht => hthis (by simp [exprUsesThis, ht]))
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ihE _ _ _ _ _ _
                (fun x hx => hfv x (by simp [freeVars, hx]))
                (fun ht => hthis (by simp [exprUsesThis, ht]))
          | _ => rfl
      | eAllocData p | eReadData p =>
        simp only [evalExpr]
        have hp : evalExpr mode prog k env1 this1 h p = evalExpr mode prog k env2 this2 h p :=
          ihE _ _ _ _ _ _
            (fun x hx => hfv x (by simp [freeVars, hx]))
            (fun ht => hthis (by simp [exprUsesThis, ht]))
        rw [hp]
      | eCowWrite p ve =>
        simp only [evalExpr]
        have hp : evalExpr mode prog k env1 this1 h p = evalExpr mode prog k env2 this2 h p :=
          ihE _ _ _ _ _ _
            (fun x hx => hfv x (by simp [freeVars, hx]))
            (fun ht => hthis (by simp [exprUsesThis, ht]))
        rw [hp]
        cases evalExpr mode prog k env2 this2 h p with
        | err _ => rfl
        | ok r1 =>
          obtain ⟨vp, h1⟩ := r1
          cases vp with
          | vPtr a =>
            dsimp only
            have hve : evalExpr mode prog k env1 this1 h1 ve = evalExpr mode prog k env2 this2 h1 ve :=
              ihE _ _ _ _ _ _
                (fun x hx => hfv x (by simp [freeVars, hx]))
                (fun ht => hthis (by simp [exprUsesThis, ht]))
            rw [hve]
          | _ => rfl
      | eDup t body | eDrop t body =>
        simp only [evalExpr]
        have ht : evalExpr mode prog k env1 this1 h t = evalExpr mode prog k env2 this2 h t :=
          ihE _ _ _ _ _ _
            (fun x hx => hfv x (by simp [freeVars, hx]))
            (fun htu => hthis (by simp [exprUsesThis, htu]))
        rw [ht]
        cases evalExpr mode prog k env2 this2 h t with
        | err _ => rfl
        | ok r1 =>
          obtain ⟨vt, h1⟩ := r1
          exact ihE _ _ _ _ _ _
            (fun x hx => hfv x (by simp [freeVars, hx]))
            (fun hbu => hthis (by simp [exprUsesThis, hbu]))
      | eMakeClosure fid caps uThis abi =>
        simp only [evalExpr]
        cases prog.getFunc? fid with
        | none => rfl
        | some fn =>
          dsimp only
          split
          · rfl
          · split
            · rfl
            · have hcv : evalCapVars env1 caps = evalCapVars env2 caps :=
                evalCapVars_agree (fun x hx => hfv x (by simp [freeVars, hx]))
              rw [hcv]
              cases evalCapVars env2 caps with
              | err _ => rfl
              | ok cvals =>
                dsimp only
                cases uThis with
                | false => rfl
                | true =>
                  have hteq : this1 = this2 := hthis (by simp [exprUsesThis])
                  rw [hteq]
      | eCallClo callee args | eCallCloBoxedOnly callee args =>
        simp only [evalExpr]
        have hc : evalExpr mode prog k env1 this1 h callee = evalExpr mode prog k env2 this2 h callee :=
          ihE _ _ _ _ _ _
            (fun x hx => hfv x (by simp [freeVars, hx]))
            (fun ht => hthis (by simp [exprUsesThis, ht]))
        rw [hc]
        cases evalExpr mode prog k env2 this2 h callee with
        | err _ => rfl
        | ok r1 =>
          obtain ⟨vc, h1⟩ := r1
          dsimp only
          have ha : evalExprList mode prog k env1 this1 h1 args = evalExprList mode prog k env2 this2 h1 args :=
            ihL _ _ _ _ _ _
              (fun x hx => hfv x (by simp [freeVars, hx]))
              (fun ht => hthis (by simp [exprUsesThis, ht]))
          rw [ha]
      | eCallDirect fid args =>
        simp only [evalExpr]
        have ha : evalExprList mode prog k env1 this1 h args = evalExprList mode prog k env2 this2 h args :=
          ihL _ _ _ _ _ _
            (fun x hx => hfv x (by simp [freeVars, hx]))
            (fun ht => hthis (by simp [exprUsesThis, ht]))
        rw [ha]
    · intro env1 env2 this1 this2 h es hfv hthis
      cases es with
      | nil => rfl
      | cons e rest =>
        simp only [evalExprList]
        have he : evalExpr mode prog k env1 this1 h e = evalExpr mode prog k env2 this2 h e :=
          ihE _ _ _ _ _ _
            (fun x hx => hfv x (by simp [freeVarsList, hx]))
            (fun ht => hthis (by simp [exprUsesThisList, ht]))
        rw [he]
        cases evalExpr mode prog k env2 this2 h e with
        | err _ => rfl
        | ok r1 =>
          obtain ⟨v1, h1⟩ := r1
          dsimp only
          have hrest : evalExprList mode prog k env1 this1 h1 rest = evalExprList mode prog k env2 this2 h1 rest :=
            ihL _ _ _ _ _ _
              (fun x hx => hfv x (by simp [freeVarsList, hx]))
              (fun ht => hthis (by simp [exprUsesThisList, ht]))
          rw [hrest]

/-- Lookup agreement on `Env.bindMany` for any variable in `params` when `params.length = vals.length`. -/
theorem Env.lookup_bindMany_mem {params : List VarId} {vals : List Val}
    (hlen : params.length = vals.length) (base1 base2 : Env) {x : VarId} (hmem : x ∈ params) :
    Env.lookup (Env.bindMany params vals base1) x = Env.lookup (Env.bindMany params vals base2) x := by
  induction params generalizing vals base1 base2 with
  | nil => cases hmem
  | cons p ps ih =>
    cases vals with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [Env.bindMany]
      by_cases hmemPs : x ∈ ps
      · exact ih hlen ((p, v) :: base1) ((p, v) :: base2) hmemPs
      · have hxp : x = p := by
          cases hmem with
          | head => rfl
          | tail _ h => exact absurd h hmemPs
        subst hxp
        clear hmem
        -- `x` is not in `ps`, so binding `ps` does not shadow `(x, v)`
        have hnot : ∀ (l1 : List VarId) (l2 : List Val) (b : Env),
            x ∉ l1 → Env.lookup (Env.bindMany l1 l2 b) x = Env.lookup b x := by
          intro l1
          induction l1 with
          | nil => intro l2 b _; cases l2 <;> rfl
          | cons q qs ihq =>
            intro l2 b hq
            cases l2 with
            | nil => rfl
            | cons w ws =>
              simp only [Env.bindMany]
              rw [ihq ws ((q, w) :: b) (fun hm => hq (List.mem_cons_of_mem q hm))]
              have hqx : q ≠ x := fun heq => hq (heq ▸ List.mem_cons_self ..)
              simp [Env.lookup, hqx]
        rw [hnot ps vs ((x, v) :: base1) hmemPs, hnot ps vs ((x, v) :: base2) hmemPs]
        simp [Env.lookup]

/-- **Zero-Capture Environment Irrelevance Theorem**:
    If `canElideClosure f = true` and `f.params.length = argVals.length`, then evaluating
    `f.body` is completely independent of any outer captured environment `outerEnv` or
    outer `this` receiver `outerThis`. -/
theorem zeroCapture_env_irrelevant (mode : LowerMode) (prog : Program) (fuel : Nat)
    {f : FuncDef} (hcan : canElideClosure f = true) {argVals : List Val}
    (hlen : f.params.length = argVals.length) (outerEnv : Env) (outerThis : Option Val) (h : Heap) :
    evalExpr mode prog fuel (Env.bindMany f.params argVals outerEnv) outerThis h f.body =
    evalExpr mode prog fuel (Env.bindMany f.params argVals []) none h f.body := by
  apply (evalExpr_and_list_env_agree_on_fv mode prog fuel).1
  · intro x hx
    exact Env.lookup_bindMany_mem hlen outerEnv [] (canElideClosure_fv_subset_params hcan x hx)
  · intro ht
    have ⟨_, hno⟩ := canElideClosure_no_this hcan
    rw [hno] at ht
    cases ht

/-! ============================================================================
    Part 4: Address-Bijection Bisimulation (`AddrMap`, `ValSim`, `ObjSim`, `HeapSim`)
    ============================================================================ -/

/-- Partial injective map from boxed-mode heap addresses (`h1`) to elided-mode heap addresses (`h2`).
    Elided zero-capture closures in `h1` are intentionally unmapped (`ρ a1 = none`). -/
abbrev AddrMap := Addr → Option Addr

/-- Empty address map (corresponds to `Heap.empty` vs. `Heap.empty`). -/
def AddrMap.empty : AddrMap := fun _ => none

/-- Extends address map `ρ` with a fresh pair `(a1, a2)`. -/
def AddrMap.extend (ρ : AddrMap) (a1 a2 : Addr) : AddrMap :=
  fun x => if x == a1 then some a2 else ρ x

/-- Monotonicity: `ρ'` preserves all existing mappings of `ρ`. -/
def MapExtends (ρ ρ' : AddrMap) : Prop :=
  ∀ a1 a2, ρ a1 = some a2 → ρ' a1 = some a2

/-- Freshness-preserving extension: `ρ'` extends `ρ` without mapping any previously
    allocated unmapped address `a1 < n1` (i.e., elided closures remain unmapped). -/
def FreshExtend (ρ ρ' : AddrMap) (n1 : Nat) : Prop :=
  MapExtends ρ ρ' ∧ (∀ a1, a1 < n1 → ρ a1 = none → ρ' a1 = none)

theorem FreshExtend.refl (ρ : AddrMap) (n1 : Nat) : FreshExtend ρ ρ n1 :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem FreshExtend.trans {ρ1 ρ2 ρ3 : AddrMap} {n1 n2 : Nat}
    (h12 : FreshExtend ρ1 ρ2 n1) (h23 : FreshExtend ρ2 ρ3 n2) (hle : n1 ≤ n2) :
    FreshExtend ρ1 ρ3 n1 :=
  ⟨fun a1 a2 h => h23.1 a1 a2 (h12.1 a1 a2 h),
   fun a1 hlt hnone => h23.2 a1 (Nat.lt_of_lt_of_le hlt hle) (h12.2 a1 hlt hnone)⟩

/-- Immutable-elided-closure preservation across heap transitions in `h1`. -/
def HeapExtendsElided (h1 h1' : Heap) : Prop :=
  h1.objs.length ≤ h1'.objs.length ∧
  ∀ a obj, h1.get? a = some obj → obj.kind = .kClosure → obj.cloEnv = none →
    ∃ obj', h1'.get? a = some obj' ∧ obj'.kind = .kClosure ∧
      obj'.cloFunc = obj.cloFunc ∧ obj'.cloEnv = none

theorem HeapExtendsElided.refl (h : Heap) : HeapExtendsElided h h :=
  ⟨Nat.le_refl _, fun _ obj hget hk he => ⟨obj, hget, hk, rfl, he⟩⟩

theorem HeapExtendsElided.trans {h1 h2 h3 : Heap}
    (h12 : HeapExtendsElided h1 h2) (h23 : HeapExtendsElided h2 h3) :
    HeapExtendsElided h1 h3 := by
  refine ⟨Nat.le_trans h12.1 h23.1, fun a obj hget hk he => ?_⟩
  obtain ⟨obj2, hget2, hk2, hf2, he2⟩ := h12.2 a obj hget hk he
  obtain ⟨obj3, hget3, hk3, hf3, he3⟩ := h23.2 a obj2 hget2 hk2 he2
  exact ⟨obj3, hget3, hk3, hf3.trans hf2, he3⟩

theorem HeapExtendsElided.allocData (h : Heap) (p : Int) :
    HeapExtendsElided h (h.allocData p).2 := by
  refine ⟨by simp [Heap.allocData], fun a obj hget hk he => ?_⟩
  have hlt := Heap.lt_of_get?_some hget
  exact ⟨obj, by rw [Heap.get?_allocData_old h p hlt]; exact hget, hk, rfl, he⟩

theorem HeapExtendsElided.allocEnv (h : Heap) (vs : List Val) :
    HeapExtendsElided h (h.allocEnv vs).2 := by
  refine ⟨by simp [Heap.allocEnv], fun a obj hget hk he => ?_⟩
  have hlt := Heap.lt_of_get?_some hget
  exact ⟨obj, by rw [Heap.get?_allocEnv_old h vs hlt]; exact hget, hk, rfl, he⟩

theorem HeapExtendsElided.allocClosure (h : Heap) (fid : FuncId) (eo : Option Addr) :
    HeapExtendsElided h (h.allocClosure fid eo).2 := by
  refine ⟨by simp [Heap.allocClosure], fun a obj hget hk he => ?_⟩
  have hlt := Heap.lt_of_get?_some hget
  exact ⟨obj, by rw [Heap.get?_allocClosure_old h fid eo hlt]; exact hget, hk, rfl, he⟩

theorem HeapExtendsElided.rcDupRaw (h : Heap) (a : Addr) :
    HeapExtendsElided h (h.rcDupRaw a) := by
  refine ⟨by rw [Heap.length_rcDupRaw]; exact Nat.le_refl _, fun b obj hget hk he => ?_⟩
  by_cases hab : a = b
  · subst hab
    unfold Heap.rcDupRaw
    rw [hget]; dsimp only
    split
    · have hlt := Heap.lt_of_get?_some hget
      refine ⟨{ obj with rc := obj.rc + 1, dups := obj.dups + 1, live := true }, ?_, hk, rfl, he⟩
      simp [Heap.get?, List.getElem?_set_self hlt]
    · exact ⟨obj, hget, hk, rfl, he⟩
  · exact ⟨obj, by rw [Heap.get?_rcDupRaw_ne h a b hab]; exact hget, hk, rfl, he⟩

theorem HeapExtendsElided.rcDropRaw (h : Heap) (a : Addr) :
    HeapExtendsElided h (h.rcDropRaw a) := by
  refine ⟨by rw [Heap.length_rcDropRaw]; exact Nat.le_refl _, fun b obj hget hk he => ?_⟩
  by_cases hab : a = b
  · subst hab
    unfold Heap.rcDropRaw
    rw [hget]; dsimp only
    split
    · have hlt := Heap.lt_of_get?_some hget
      refine ⟨{ obj with rc := obj.rc - 1, drops := obj.drops + 1, live := decide (obj.rc - 1 > 0) },
              ?_, hk, rfl, he⟩
      simp [Heap.get?, List.getElem?_set_self hlt]
    · exact ⟨obj, hget, hk, rfl, he⟩
  · exact ⟨obj, by rw [Heap.get?_rcDropRaw_ne h a b hab]; exact hget, hk, rfl, he⟩

theorem HeapExtendsElided.rcDupVal (h : Heap) (v : Val) :
    HeapExtendsElided h (h.rcDupVal v) := by
  cases v with
  | vPtr a => exact HeapExtendsElided.rcDupRaw h a
  | _ => exact HeapExtendsElided.refl h

theorem HeapExtendsElided.rcDupVals (h : Heap) (vs : List Val) :
    HeapExtendsElided h (h.rcDupVals vs) := by
  induction vs generalizing h with
  | nil => exact HeapExtendsElided.refl h
  | cons v rest ih =>
    simp only [Heap.rcDupVals]
    exact HeapExtendsElided.trans (HeapExtendsElided.rcDupVal h v) (ih _)

theorem HeapExtendsElided.rcDropRawVals (h : Heap) (vs : List Val) :
    HeapExtendsElided h (h.rcDropRawVals vs) := by
  induction vs generalizing h with
  | nil => exact HeapExtendsElided.refl h
  | cons v rest ih =>
    simp only [Heap.rcDropRawVals]
    cases v with
    | vPtr a => exact HeapExtendsElided.trans (HeapExtendsElided.rcDropRaw h a) (ih _)
    | _ => exact ih h

theorem HeapExtendsElided.rcDropVal (h : Heap) (v : Val) :
    HeapExtendsElided h (h.rcDropVal v) := by
  cases v with
  | vPtr a =>
    simp only [Heap.rcDropVal]
    split
    · split
      · split
        · split
          · exact HeapExtendsElided.rcDropRaw h a
          · split
            · split
              · split
                · exact HeapExtendsElided.trans (HeapExtendsElided.rcDropRaw h a)
                    (HeapExtendsElided.trans (HeapExtendsElided.rcDropRaw _ _)
                      (HeapExtendsElided.rcDropRawVals _ _))
                · exact HeapExtendsElided.trans (HeapExtendsElided.rcDropRaw h a)
                    (HeapExtendsElided.rcDropRaw _ _)
              · exact HeapExtendsElided.rcDropRaw h a
            · exact HeapExtendsElided.rcDropRaw h a
        · exact HeapExtendsElided.rcDropRaw h a
      · exact HeapExtendsElided.refl h
    · exact HeapExtendsElided.refl h
  | _ => exact HeapExtendsElided.refl h

theorem HeapExtendsElided.cowWriteData {h : Heap} {a a' : Addr} {p : Int} {h' : Heap}
    (hcow : h.cowWriteData a p = some (a', h')) :
    HeapExtendsElided h h' := by
  unfold Heap.cowWriteData at hcow
  cases hga : h.get? a with
  | none => rw [hga] at hcow; cases hcow
  | some orig =>
    rw [hga] at hcow; dsimp only at hcow
    split at hcow
    · rename_i hcond
      have hkdata : orig.kind = .kData := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact hcond.2
      split at hcow
      · cases hcow
        refine ⟨by simp, fun b obj hget hk he => ?_⟩
        by_cases hab : a = b
        · subst hab
          rw [hga] at hget; cases hget
          rw [hkdata] at hk; cases hk
        · exact ⟨obj, by simp only [Heap.get?, List.getElem?_set_ne hab]; exact hget, hk, rfl, he⟩
      · split at hcow
        · cases hcow
          exact HeapExtendsElided.trans (HeapExtendsElided.rcDropRaw h a)
            (HeapExtendsElided.allocData _ p)
        · cases hcow
    · cases hcow

/-- Pairwise list relation (standalone zero-import equivalent of `ListRel`). -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

theorem ListRel.length_eq {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : ListRel R as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Value correspondence between boxed-closure execution (`v1`, `h1`) and
    zero-capture-elided execution (`v2`, `h2`) under address map `ρ`.
    Crucially, a boxed zero-capture closure pointer `.vPtr a1` in `h1` (unmapped by `ρ`)
    corresponds directly to the unboxed function pointer `.vFnPtr fid` in `h2`! -/
inductive ValSim (prog : Program) (ρ : AddrMap) (h1 : Heap) : Val → Val → Prop where
  | simInt (n : Int) : ValSim prog ρ h1 (.vInt n) (.vInt n)
  | simBool (b : Bool) : ValSim prog ρ h1 (.vBool b) (.vBool b)
  | simUnit : ValSim prog ρ h1 .vUnit .vUnit
  | simFnPtr (fid : FuncId) : ValSim prog ρ h1 (.vFnPtr fid) (.vFnPtr fid)
  | simPtr {a1 a2 : Addr} (hmap : ρ a1 = some a2) :
      ValSim prog ρ h1 (.vPtr a1) (.vPtr a2)
  | simElidedClo {a1 : Addr} {fid : FuncId} {obj : HeapObj}
      (hunmapped : ρ a1 = none)
      (hget : h1.get? a1 = some obj)
      (hkind : obj.kind = .kClosure)
      (hfunc : obj.cloFunc = fid)
      (henv : obj.cloEnv = none)
      (hcan : prog.canElideFunc fid = true) :
      ValSim prog ρ h1 (.vPtr a1) (.vFnPtr fid)

/-- Observable scalars related by `ValSim` are bit-for-bit identical! -/
theorem ValSim.scalar_eq {prog : Program} {ρ : AddrMap} {h1 : Heap} {v1 v2 : Val}
    (hsim : ValSim prog ρ h1 v1 v2) (hsc : v1.isScalar = true) : v1 = v2 := by
  cases hsim with
  | simInt _ | simBool _ | simUnit => rfl
  | simFnPtr _ | simPtr _ | simElidedClo _ _ _ _ _ _ => simp [Val.isScalar] at hsc

/-- Monotonicity of `ValSim` under freshness-preserving map extensions and elided-closure-preserving
    heap transitions. -/
theorem ValSim.mono {prog : Program} {ρ ρ' : AddrMap} {h1 h1' : Heap} {v1 v2 : Val}
    (hsim : ValSim prog ρ h1 v1 v2)
    (hfe : FreshExtend ρ ρ' h1.objs.length)
    (hext : HeapExtendsElided h1 h1') :
    ValSim prog ρ' h1' v1 v2 := by
  cases hsim with
  | simInt n => exact .simInt n
  | simBool b => exact .simBool b
  | simUnit => exact .simUnit
  | simFnPtr fid => exact .simFnPtr fid
  | simPtr hmap => exact .simPtr (hfe.1 _ _ hmap)
  | simElidedClo hunmapped hget hkind hfunc henv hcan =>
    have hlt := Heap.lt_of_get?_some hget
    obtain ⟨obj', hget', hkind', hfunc', henv'⟩ := hext.2 _ _ hget hkind henv
    exact .simElidedClo (hfe.2 _ hlt hunmapped) hget' hkind' (hfunc'.trans hfunc) henv' hcan

/-- Monotonicity of `ListRel (ValSim ...)`. -/
theorem ValSim.list_mono {prog : Program} {ρ ρ' : AddrMap} {h1 h1' : Heap}
    {vs1 vs2 : List Val}
    (hsim : ListRel (ValSim prog ρ h1) vs1 vs2)
    (hfe : FreshExtend ρ ρ' h1.objs.length)
    (hext : HeapExtendsElided h1 h1') :
    ListRel (ValSim prog ρ' h1') vs1 vs2 := by
  induction hsim with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (hv.mono hfe hext) ih

/-- Optional value relation lifted from `ValSim`. -/
def OptValSim (prog : Program) (ρ : AddrMap) (h1 : Heap) : Option Val → Option Val → Prop
  | none, none => True
  | some v1, some v2 => ValSim prog ρ h1 v1 v2
  | _, _ => False

theorem OptValSim.mono {prog : Program} {ρ ρ' : AddrMap} {h1 h1' : Heap}
    {o1 o2 : Option Val}
    (hsim : OptValSim prog ρ h1 o1 o2)
    (hfe : FreshExtend ρ ρ' h1.objs.length)
    (hext : HeapExtendsElided h1 h1') :
    OptValSim prog ρ' h1' o1 o2 := by
  cases o1 <;> cases o2
  · trivial
  · exact hsim
  · exact hsim
  · exact ValSim.mono hsim hfe hext

/-- Environment simulation: every variable lookup is related by `OptValSim`. -/
def EnvSim (prog : Program) (ρ : AddrMap) (h1 : Heap) (env1 env2 : Env) : Prop :=
  ∀ x, OptValSim prog ρ h1 (Env.lookup env1 x) (Env.lookup env2 x)

theorem EnvSim.empty (prog : Program) (ρ : AddrMap) (h1 : Heap) :
    EnvSim prog ρ h1 [] [] :=
  fun _ => trivial

theorem EnvSim.mono {prog : Program} {ρ ρ' : AddrMap} {h1 h1' : Heap} {env1 env2 : Env}
    (henv : EnvSim prog ρ h1 env1 env2)
    (hfe : FreshExtend ρ ρ' h1.objs.length)
    (hext : HeapExtendsElided h1 h1') :
    EnvSim prog ρ' h1' env1 env2 :=
  fun x => (henv x).mono hfe hext

theorem EnvSim.bind {prog : Program} {ρ : AddrMap} {h1 : Heap} {env1 env2 : Env}
    (henv : EnvSim prog ρ h1 env1 env2) (x : VarId) {v1 v2 : Val}
    (hv : ValSim prog ρ h1 v1 v2) :
    EnvSim prog ρ h1 (Env.bind env1 x v1) (Env.bind env2 x v2) := by
  intro y
  by_cases hxy : x = y
  · subst hxy; simp [Env.lookup_bind_same, OptValSim]; exact hv
  · rw [Env.lookup_bind_ne _ _ _ _ hxy, Env.lookup_bind_ne _ _ _ _ hxy]
    exact henv y

theorem EnvSim.bindMany {prog : Program} {ρ : AddrMap} {h1 : Heap}
    {xs : List VarId} {vs1 vs2 : List Val} {b1 b2 : Env}
    (hvs : ListRel (ValSim prog ρ h1) vs1 vs2)
    (hb : EnvSim prog ρ h1 b1 b2) :
    EnvSim prog ρ h1 (Env.bindMany xs vs1 b1) (Env.bindMany xs vs2 b2) := by
  induction xs generalizing vs1 vs2 b1 b2 with
  | nil => exact hb
  | cons x rest ih =>
    cases hvs with
    | nil => exact hb
    | cons hv hrest =>
      exact ih hrest (hb.bind x hv)

/-- Optional environment address correspondence under `ρ`. -/
def OptAddrSim (ρ : AddrMap) : Option Addr → Option Addr → Prop
  | none, none => True
  | some a1, some a2 => ρ a1 = some a2
  | _, _ => False

theorem OptAddrSim.mono {ρ ρ' : AddrMap} {o1 o2 : Option Addr}
    (h : OptAddrSim ρ o1 o2) (hm : MapExtends ρ ρ') : OptAddrSim ρ' o1 o2 := by
  cases o1 <;> cases o2
  · trivial
  · exact h
  · exact h
  · exact hm _ _ h

/-- Heap object correspondence: identical kind, exact RC counters (`rc`, `dups`, `drops`, `live`),
    identical data payload, and related capture/env references. -/
structure ObjSim (prog : Program) (ρ : AddrMap) (h1 : Heap) (o1 o2 : HeapObj) : Prop where
  kindEq : o1.kind = o2.kind
  rcEq : o1.rc = o2.rc
  dupsEq : o1.dups = o2.dups
  dropsEq : o1.drops = o2.drops
  liveEq : o1.live = o2.live
  payloadEq : o1.payload = o2.payload
  envValsSim : ListRel (ValSim prog ρ h1) o1.envVals o2.envVals
  cloFuncEq : o1.cloFunc = o2.cloFunc
  cloEnvSim : OptAddrSim ρ o1.cloEnv o2.cloEnv

theorem ObjSim.mono {prog : Program} {ρ ρ' : AddrMap} {h1 h1' : Heap} {o1 o2 : HeapObj}
    (ho : ObjSim prog ρ h1 o1 o2)
    (hfe : FreshExtend ρ ρ' h1.objs.length)
    (hext : HeapExtendsElided h1 h1') :
    ObjSim prog ρ' h1' o1 o2 :=
  { kindEq := ho.kindEq
    rcEq := ho.rcEq
    dupsEq := ho.dupsEq
    dropsEq := ho.dropsEq
    liveEq := ho.liveEq
    payloadEq := ho.payloadEq
    envValsSim := ValSim.list_mono ho.envValsSim hfe hext
    cloFuncEq := ho.cloFuncEq
    cloEnvSim := ho.cloEnvSim.mono hfe.1 }

/-- Full Perceus heap bisimulation between boxed-closure heap `h1` and elided heap `h2`. -/
structure HeapSim (prog : Program) (ρ : AddrMap) (h1 h2 : Heap) : Prop where
  dom : ∀ a1 a2, ρ a1 = some a2 → a1 < h1.objs.length ∧ a2 < h2.objs.length
  inj : ∀ a1 a1' a2, ρ a1 = some a2 → ρ a1' = some a2 → a1 = a1'
  surj : ∀ a2, a2 < h2.objs.length → ∃ a1, ρ a1 = some a2
  objRel : ∀ a1 a2 o1 o2,
    ρ a1 = some a2 → h1.get? a1 = some o1 → h2.get? a2 = some o2 → ObjSim prog ρ h1 o1 o2
  lenLe : h2.objs.length ≤ h1.objs.length
  cloAllocsLe : h2.cloAllocs ≤ h1.cloAllocs
  cloRcOpsLe : h2.cloRcOps ≤ h1.cloRcOps

theorem HeapSim.empty (prog : Program) :
    HeapSim prog AddrMap.empty Heap.empty Heap.empty :=
  { dom := fun _ _ h => by cases h
    inj := fun _ _ _ h => by cases h
    surj := fun _ h => by simp [Heap.empty] at h
    objRel := fun _ _ _ _ h => by cases h
    lenLe := Nat.le_refl 0
    cloAllocsLe := Nat.le_refl 0
    cloRcOpsLe := Nat.le_refl 0 }

theorem HeapSim.unmapped_fresh {prog : Program} {ρ : AddrMap} {h1 h2 : Heap}
    (hs : HeapSim prog ρ h1 h2) : ρ h1.objs.length = none := by
  cases h : ρ h1.objs.length with
  | none => rfl
  | some a2 =>
    have ⟨hlt, _⟩ := hs.dom h1.objs.length a2 h
    exact absurd hlt (Nat.lt_irrefl _)

theorem FreshExtend.extend_fresh {prog : Program} {ρ : AddrMap} {h1 h2 : Heap}
    (hs : HeapSim prog ρ h1 h2) (a2 : Addr) :
    FreshExtend ρ (ρ.extend h1.objs.length a2) h1.objs.length := by
  constructor
  · intro a1 b h
    unfold AddrMap.extend
    have hne : a1 ≠ h1.objs.length := Nat.ne_of_lt (hs.dom a1 b h).1
    simp [hne, h]
  · intro a1 hlt hnone
    unfold AddrMap.extend
    have hne : a1 ≠ h1.objs.length := Nat.ne_of_lt hlt
    simp [hne, hnone]

/-! ### Part 4B: Heap-Operation Bisimulation Lemmas -/

/-- Allocating a `.kData` object in both heaps extends `ρ` cleanly with `(a1, a2)`. -/
theorem HeapSim.allocData_both {prog : Program} {ρ : AddrMap} {h1 h2 : Heap}
    (hs : HeapSim prog ρ h1 h2) (p : Int) :
    let (a1, h1') := h1.allocData p
    let (a2, h2') := h2.allocData p
    let ρ' := ρ.extend a1 a2
    FreshExtend ρ ρ' h1.objs.length ∧
    HeapExtendsElided h1 h1' ∧
    ρ' a1 = some a2 ∧
    HeapSim prog ρ' h1' h2' := by
  have hfe : FreshExtend ρ (ρ.extend h1.objs.length h2.objs.length) h1.objs.length :=
    FreshExtend.extend_fresh hs h2.objs.length
  have hext : HeapExtendsElided h1 (h1.allocData p).2 := HeapExtendsElided.allocData h1 p
  have hmapNew : (ρ.extend h1.objs.length h2.objs.length) h1.objs.length = some h2.objs.length := by
    simp [AddrMap.extend]
  refine ⟨hfe, hext, hmapNew, ?_⟩
  refine {
    dom := ?_, inj := ?_, surj := ?_, objRel := ?_,
    lenLe := by dsimp only; simp only [List.length_append, List.length_singleton]; have := hs.lenLe; omega,
    cloAllocsLe := hs.cloAllocsLe,
    cloRcOpsLe := hs.cloRcOpsLe
  }
  · intro x y hxy
    unfold AddrMap.extend at hxy
    by_cases hxa : x = h1.objs.length
    · subst hxa; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hxy; subst hxy
      dsimp only; simp only [List.length_append, List.length_singleton]
      exact ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩
    · simp only [beq_iff_eq, hxa, ↓reduceIte] at hxy
      have ⟨hx1, hy2⟩ := hs.dom x y hxy
      dsimp only; simp only [List.length_append, List.length_singleton]
      exact ⟨Nat.lt_succ_of_lt hx1, Nat.lt_succ_of_lt hy2⟩
  · intro x x' y hxy hx'y
    unfold AddrMap.extend at hxy hx'y
    by_cases hx : x = h1.objs.length <;> by_cases hx' : x' = h1.objs.length
    · rw [hx, hx']
    · subst hx; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hxy
      simp only [beq_iff_eq, hx', ↓reduceIte] at hx'y
      have ⟨_, hlt2⟩ := hs.dom x' y hx'y; subst hxy; exact absurd hlt2 (Nat.lt_irrefl _)
    · subst hx'; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hx'y
      simp only [beq_iff_eq, hx, ↓reduceIte] at hxy
      have ⟨_, hlt2⟩ := hs.dom x y hxy; subst hx'y; exact absurd hlt2 (Nat.lt_irrefl _)
    · simp only [beq_iff_eq, hx, ↓reduceIte] at hxy
      simp only [beq_iff_eq, hx', ↓reduceIte] at hx'y
      exact hs.inj x x' y hxy hx'y
  · intro y hy
    simp only [List.length_append, List.length_singleton] at hy
    by_cases hya : y = h2.objs.length
    · subst hya; exact ⟨h1.objs.length, hmapNew⟩
    · have hlt2 : y < h2.objs.length := by omega
      obtain ⟨x, hxy⟩ := hs.surj y hlt2
      exact ⟨x, hfe.1 x y hxy⟩
  · intro x y o1 o2 hxy hg1 hg2
    unfold AddrMap.extend at hxy
    by_cases hxa : x = h1.objs.length
    · subst hxa; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hxy; subst hxy
      simp only [Heap.get?, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                 List.getElem?_cons_zero, Option.some.injEq] at hg1 hg2
      subst hg1; subst hg2
      exact { kindEq := rfl, rcEq := rfl, dupsEq := rfl, dropsEq := rfl, liveEq := rfl,
              payloadEq := rfl, envValsSim := .nil, cloFuncEq := rfl, cloEnvSim := trivial }
    · simp only [beq_iff_eq, hxa, ↓reduceIte] at hxy
      have ⟨hlt1, hlt2⟩ := hs.dom x y hxy
      simp only [Heap.get?, List.getElem?_append_left hlt1] at hg1
      simp only [Heap.get?, List.getElem?_append_left hlt2] at hg2
      exact (hs.objRel x y o1 o2 hxy hg1 hg2).mono hfe hext

/-- Allocating a `.kEnv` object in both heaps with related capture lists extends `ρ`. -/
theorem HeapSim.allocEnv_both {prog : Program} {ρ : AddrMap} {h1 h2 : Heap}
    (hs : HeapSim prog ρ h1 h2) {vs1 vs2 : List Val}
    (hvs : ListRel (ValSim prog ρ h1) vs1 vs2) :
    let (a1, h1') := h1.allocEnv vs1
    let (a2, h2') := h2.allocEnv vs2
    let ρ' := ρ.extend a1 a2
    FreshExtend ρ ρ' h1.objs.length ∧
    HeapExtendsElided h1 h1' ∧
    ρ' a1 = some a2 ∧
    HeapSim prog ρ' h1' h2' := by
  have hfe : FreshExtend ρ (ρ.extend h1.objs.length h2.objs.length) h1.objs.length :=
    FreshExtend.extend_fresh hs h2.objs.length
  have hext : HeapExtendsElided h1 (h1.allocEnv vs1).2 := HeapExtendsElided.allocEnv h1 vs1
  have hmapNew : (ρ.extend h1.objs.length h2.objs.length) h1.objs.length = some h2.objs.length := by
    simp [AddrMap.extend]
  refine ⟨hfe, hext, hmapNew, ?_⟩
  refine {
    dom := ?_, inj := ?_, surj := ?_, objRel := ?_,
    lenLe := by dsimp only; simp only [List.length_append, List.length_singleton]; have := hs.lenLe; omega,
    cloAllocsLe := by dsimp only; have := hs.cloAllocsLe; omega,
    cloRcOpsLe := hs.cloRcOpsLe
  }
  · intro x y hxy
    unfold AddrMap.extend at hxy
    by_cases hxa : x = h1.objs.length
    · subst hxa; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hxy; subst hxy
      dsimp only; simp only [List.length_append, List.length_singleton]
      exact ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩
    · simp only [beq_iff_eq, hxa, ↓reduceIte] at hxy
      have ⟨hx1, hy2⟩ := hs.dom x y hxy
      dsimp only; simp only [List.length_append, List.length_singleton]
      exact ⟨Nat.lt_succ_of_lt hx1, Nat.lt_succ_of_lt hy2⟩
  · intro x x' y hxy hx'y
    unfold AddrMap.extend at hxy hx'y
    by_cases hx : x = h1.objs.length <;> by_cases hx' : x' = h1.objs.length
    · rw [hx, hx']
    · subst hx; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hxy
      simp only [beq_iff_eq, hx', ↓reduceIte] at hx'y
      have ⟨_, hlt2⟩ := hs.dom x' y hx'y; subst hxy; exact absurd hlt2 (Nat.lt_irrefl _)
    · subst hx'; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hx'y
      simp only [beq_iff_eq, hx, ↓reduceIte] at hxy
      have ⟨_, hlt2⟩ := hs.dom x y hxy; subst hx'y; exact absurd hlt2 (Nat.lt_irrefl _)
    · simp only [beq_iff_eq, hx, ↓reduceIte] at hxy
      simp only [beq_iff_eq, hx', ↓reduceIte] at hx'y
      exact hs.inj x x' y hxy hx'y
  · intro y hy
    simp only [List.length_append, List.length_singleton] at hy
    by_cases hya : y = h2.objs.length
    · subst hya; exact ⟨h1.objs.length, hmapNew⟩
    · have hlt2 : y < h2.objs.length := by omega
      obtain ⟨x, hxy⟩ := hs.surj y hlt2
      exact ⟨x, hfe.1 x y hxy⟩
  · intro x y o1 o2 hxy hg1 hg2
    unfold AddrMap.extend at hxy
    by_cases hxa : x = h1.objs.length
    · subst hxa; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hxy; subst hxy
      simp only [Heap.get?, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                 List.getElem?_cons_zero, Option.some.injEq] at hg1 hg2
      subst hg1; subst hg2
      exact { kindEq := rfl, rcEq := rfl, dupsEq := rfl, dropsEq := rfl, liveEq := rfl,
              payloadEq := rfl, envValsSim := ValSim.list_mono hvs hfe hext,
              cloFuncEq := rfl, cloEnvSim := trivial }
    · simp only [beq_iff_eq, hxa, ↓reduceIte] at hxy
      have ⟨hlt1, hlt2⟩ := hs.dom x y hxy
      simp only [Heap.get?, List.getElem?_append_left hlt1] at hg1
      simp only [Heap.get?, List.getElem?_append_left hlt2] at hg2
      exact (hs.objRel x y o1 o2 hxy hg1 hg2).mono hfe hext

/-- Allocating a non-elided `.kClosure` in both heaps with related env pointers extends `ρ`. -/
theorem HeapSim.allocClosure_both {prog : Program} {ρ : AddrMap} {h1 h2 : Heap}
    (hs : HeapSim prog ρ h1 h2) (fid : FuncId) {eo1 eo2 : Option Addr}
    (heo : OptAddrSim ρ eo1 eo2) :
    let (a1, h1') := h1.allocClosure fid eo1
    let (a2, h2') := h2.allocClosure fid eo2
    let ρ' := ρ.extend a1 a2
    FreshExtend ρ ρ' h1.objs.length ∧
    HeapExtendsElided h1 h1' ∧
    ρ' a1 = some a2 ∧
    HeapSim prog ρ' h1' h2' := by
  have hfe : FreshExtend ρ (ρ.extend h1.objs.length h2.objs.length) h1.objs.length :=
    FreshExtend.extend_fresh hs h2.objs.length
  have hext : HeapExtendsElided h1 (h1.allocClosure fid eo1).2 :=
    HeapExtendsElided.allocClosure h1 fid eo1
  have hmapNew : (ρ.extend h1.objs.length h2.objs.length) h1.objs.length = some h2.objs.length := by
    simp [AddrMap.extend]
  refine ⟨hfe, hext, hmapNew, ?_⟩
  refine {
    dom := ?_, inj := ?_, surj := ?_, objRel := ?_,
    lenLe := by dsimp only; simp only [List.length_append, List.length_singleton]; have := hs.lenLe; omega,
    cloAllocsLe := by dsimp only; have := hs.cloAllocsLe; omega,
    cloRcOpsLe := hs.cloRcOpsLe
  }
  · intro x y hxy
    unfold AddrMap.extend at hxy
    by_cases hxa : x = h1.objs.length
    · subst hxa; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hxy; subst hxy
      dsimp only; simp only [List.length_append, List.length_singleton]
      exact ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩
    · simp only [beq_iff_eq, hxa, ↓reduceIte] at hxy
      have ⟨hx1, hy2⟩ := hs.dom x y hxy
      dsimp only; simp only [List.length_append, List.length_singleton]
      exact ⟨Nat.lt_succ_of_lt hx1, Nat.lt_succ_of_lt hy2⟩
  · intro x x' y hxy hx'y
    unfold AddrMap.extend at hxy hx'y
    by_cases hx : x = h1.objs.length <;> by_cases hx' : x' = h1.objs.length
    · rw [hx, hx']
    · subst hx; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hxy
      simp only [beq_iff_eq, hx', ↓reduceIte] at hx'y
      have ⟨_, hlt2⟩ := hs.dom x' y hx'y; subst hxy; exact absurd hlt2 (Nat.lt_irrefl _)
    · subst hx'; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hx'y
      simp only [beq_iff_eq, hx, ↓reduceIte] at hxy
      have ⟨_, hlt2⟩ := hs.dom x y hxy; subst hx'y; exact absurd hlt2 (Nat.lt_irrefl _)
    · simp only [beq_iff_eq, hx, ↓reduceIte] at hxy
      simp only [beq_iff_eq, hx', ↓reduceIte] at hx'y
      exact hs.inj x x' y hxy hx'y
  · intro y hy
    simp only [List.length_append, List.length_singleton] at hy
    by_cases hya : y = h2.objs.length
    · subst hya; exact ⟨h1.objs.length, hmapNew⟩
    · have hlt2 : y < h2.objs.length := by omega
      obtain ⟨x, hxy⟩ := hs.surj y hlt2
      exact ⟨x, hfe.1 x y hxy⟩
  · intro x y o1 o2 hxy hg1 hg2
    unfold AddrMap.extend at hxy
    by_cases hxa : x = h1.objs.length
    · subst hxa; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hxy; subst hxy
      simp only [Heap.get?, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                 List.getElem?_cons_zero, Option.some.injEq] at hg1 hg2
      subst hg1; subst hg2
      exact { kindEq := rfl, rcEq := rfl, dupsEq := rfl, dropsEq := rfl, liveEq := rfl,
              payloadEq := rfl, envValsSim := .nil, cloFuncEq := rfl,
              cloEnvSim := heo.mono hfe.1 }
    · simp only [beq_iff_eq, hxa, ↓reduceIte] at hxy
      have ⟨hlt1, hlt2⟩ := hs.dom x y hxy
      simp only [Heap.get?, List.getElem?_append_left hlt1] at hg1
      simp only [Heap.get?, List.getElem?_append_left hlt2] at hg2
      exact (hs.objRel x y o1 o2 hxy hg1 hg2).mono hfe hext

/-- **Key Zero-Capture Elision Allocation Lemma**:
    When boxed mode allocates a zero-capture closure `(fid, none)` on `h1` while elided mode
    allocates NOTHING on `h2`, `HeapSim` is preserved with the SAME address map `ρ`,
    `ValSim` relates `.vPtr a1` to `.vFnPtr fid`, and `h2.cloAllocs < h1'.cloAllocs`! -/
theorem HeapSim.allocClosure_elided_left {prog : Program} {ρ : AddrMap} {h1 h2 : Heap}
    (hs : HeapSim prog ρ h1 h2) (fid : FuncId) (hcan : prog.canElideFunc fid = true) :
    let (a1, h1') := h1.allocClosure fid none
    FreshExtend ρ ρ h1.objs.length ∧
    HeapExtendsElided h1 h1' ∧
    ValSim prog ρ h1' (.vPtr a1) (.vFnPtr fid) ∧
    HeapSim prog ρ h1' h2 ∧
    h2.cloAllocs < h1'.cloAllocs := by
  have hfe : FreshExtend ρ ρ h1.objs.length := FreshExtend.refl ρ h1.objs.length
  have hext : HeapExtendsElided h1 (h1.allocClosure fid none).2 :=
    HeapExtendsElided.allocClosure h1 fid none
  have hunmap : ρ h1.objs.length = none := hs.unmapped_fresh
  have hgetNew := Heap.get?_allocClosure_same h1 fid none
  have hvsim : ValSim prog ρ (h1.allocClosure fid none).2 (.vPtr (h1.allocClosure fid none).1) (.vFnPtr fid) :=
    .simElidedClo hunmap hgetNew rfl rfl rfl hcan
  have hltClo : h2.cloAllocs < h1.cloAllocs + 1 := by
    have := hs.cloAllocsLe; omega
  refine ⟨hfe, hext, hvsim, ?_, hltClo⟩
  refine {
    dom := fun x y hxy => by
      have ⟨h1l, h2l⟩ := hs.dom x y hxy
      exact ⟨by dsimp only; simp only [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt h1l, h2l⟩,
    inj := hs.inj,
    surj := hs.surj,
    objRel := fun x y o1 o2 hxy hg1 hg2 => by
      have ⟨hlt1, _⟩ := hs.dom x y hxy
      simp only [Heap.get?, List.getElem?_append_left hlt1] at hg1
      exact (hs.objRel x y o1 o2 hxy hg1 hg2).mono hfe hext,
    lenLe := by dsimp only; simp only [List.length_append, List.length_singleton]; have := hs.lenLe; omega,
    cloAllocsLe := by dsimp only; have := hs.cloAllocsLe; omega,
    cloRcOpsLe := hs.cloRcOpsLe
  }

/-- `rcDupRaw` on an unmapped (elided closure) address in `h1` leaves `h2` untouched and
    preserves `HeapSim`! -/
theorem HeapSim.rcDupRaw_unmapped_left {prog : Program} {ρ : AddrMap} {h1 h2 : Heap}
    (hs : HeapSim prog ρ h1 h2) {a1 : Addr} (hunmap : ρ a1 = none) :
    HeapSim prog ρ (h1.rcDupRaw a1) h2 := by
  have hext := HeapExtendsElided.rcDupRaw h1 a1
  have hfe := FreshExtend.refl ρ h1.objs.length
  refine {
    dom := fun x y hxy => by
      rw [Heap.length_rcDupRaw]; exact hs.dom x y hxy,
    inj := hs.inj,
    surj := hs.surj,
    objRel := fun x y o1 o2 hxy hg1 hg2 => by
      have hne : a1 ≠ x := by
        intro heq; subst heq; rw [hunmap] at hxy; cases hxy
      rw [Heap.get?_rcDupRaw_ne h1 a1 x hne] at hg1
      exact (hs.objRel x y o1 o2 hxy hg1 hg2).mono hfe hext,
    lenLe := by rw [Heap.length_rcDupRaw]; exact hs.lenLe,
    cloAllocsLe := by
      unfold Heap.rcDupRaw
      cases h1.get? a1 with
      | none => exact hs.cloAllocsLe
      | some obj => dsimp only; split <;> exact hs.cloAllocsLe,
    cloRcOpsLe := by
      unfold Heap.rcDupRaw
      cases h1.get? a1 with
      | none => exact hs.cloRcOpsLe
      | some obj =>
        dsimp only; split
        · dsimp only; split <;> (have := hs.cloRcOpsLe; omega)
        · exact hs.cloRcOpsLe
  }

/-- `rcDropRaw` on an unmapped (elided closure) address in `h1` leaves `h2` untouched and
    preserves `HeapSim`! -/
theorem HeapSim.rcDropRaw_unmapped_left {prog : Program} {ρ : AddrMap} {h1 h2 : Heap}
    (hs : HeapSim prog ρ h1 h2) {a1 : Addr} (hunmap : ρ a1 = none) :
    HeapSim prog ρ (h1.rcDropRaw a1) h2 := by
  have hext := HeapExtendsElided.rcDropRaw h1 a1
  have hfe := FreshExtend.refl ρ h1.objs.length
  refine {
    dom := fun x y hxy => by
      rw [Heap.length_rcDropRaw]; exact hs.dom x y hxy,
    inj := hs.inj,
    surj := hs.surj,
    objRel := fun x y o1 o2 hxy hg1 hg2 => by
      have hne : a1 ≠ x := by
        intro heq; subst heq; rw [hunmap] at hxy; cases hxy
      rw [Heap.get?_rcDropRaw_ne h1 a1 x hne] at hg1
      exact (hs.objRel x y o1 o2 hxy hg1 hg2).mono hfe hext,
    lenLe := by rw [Heap.length_rcDropRaw]; exact hs.lenLe,
    cloAllocsLe := by
      unfold Heap.rcDropRaw
      cases h1.get? a1 with
      | none => exact hs.cloAllocsLe
      | some obj => dsimp only; split <;> exact hs.cloAllocsLe,
    cloRcOpsLe := by
      unfold Heap.rcDropRaw
      cases h1.get? a1 with
      | none => exact hs.cloRcOpsLe
      | some obj =>
        dsimp only; split
        · dsimp only; split <;> (have := hs.cloRcOpsLe; omega)
        · exact hs.cloRcOpsLe
  }

/-- `rcDupRaw` on a mapped pair `ρ a1 = some a2` preserves `HeapSim` in lockstep. -/
theorem HeapSim.rcDupRaw_both {prog : Program} {ρ : AddrMap} {h1 h2 : Heap}
    (hs : HeapSim prog ρ h1 h2) {a1 a2 : Addr} (hmap : ρ a1 = some a2) :
    HeapSim prog ρ (h1.rcDupRaw a1) (h2.rcDupRaw a2) := by
  have ⟨hlt1, hlt2⟩ := hs.dom a1 a2 hmap
  have hext := HeapExtendsElided.rcDupRaw h1 a1
  have hfe := FreshExtend.refl ρ h1.objs.length
  have hg1 : ∃ o1, h1.get? a1 = some o1 := by
    simp only [Heap.get?]; exact ⟨h1.objs[a1], List.getElem?_eq_getElem hlt1⟩
  have hg2 : ∃ o2, h2.get? a2 = some o2 := by
    simp only [Heap.get?]; exact ⟨h2.objs[a2], List.getElem?_eq_getElem hlt2⟩
  obtain ⟨o1, ho1⟩ := hg1
  obtain ⟨o2, ho2⟩ := hg2
  have hoSim := hs.objRel a1 a2 o1 o2 hmap ho1 ho2
  refine {
    dom := fun x y hxy => by
      rw [Heap.length_rcDupRaw, Heap.length_rcDupRaw]; exact hs.dom x y hxy,
    inj := hs.inj,
    surj := fun y hy => by rw [Heap.length_rcDupRaw] at hy; exact hs.surj y hy,
    objRel := fun x y ox oy hxy hgx hgy => by
      by_cases hxa : a1 = x
      · subst hxa
        rw [hmap] at hxy; cases hxy
        unfold Heap.rcDupRaw at hgx hgy
        rw [ho1] at hgx; rw [ho2] at hgy
        dsimp only at hgx hgy
        rw [← hoSim.liveEq] at hgy
        split at hgx <;> split at hgy
        · simp only [Heap.get?, List.getElem?_set_self hlt1] at hgx
          simp only [Heap.get?, List.getElem?_set_self hlt2] at hgy
          cases hgx; cases hgy
          exact { kindEq := hoSim.kindEq,
                  rcEq := by dsimp only; have := hoSim.rcEq; omega,
                  dupsEq := by dsimp only; have := hoSim.dupsEq; omega,
                  dropsEq := hoSim.dropsEq,
                  liveEq := rfl,
                  payloadEq := hoSim.payloadEq,
                  envValsSim := ValSim.list_mono hoSim.envValsSim hfe hext,
                  cloFuncEq := hoSim.cloFuncEq,
                  cloEnvSim := hoSim.cloEnvSim }
        · contradiction
        · contradiction
        · rw [ho1] at hgx; rw [ho2] at hgy; cases hgx; cases hgy
          exact hoSim.mono hfe hext
      · have hyb : a2 ≠ y := by
          intro heq; subst heq; exact hxa (hs.inj a1 x a2 hmap hxy)
        rw [Heap.get?_rcDupRaw_ne h1 a1 x hxa] at hgx
        rw [Heap.get?_rcDupRaw_ne h2 a2 y hyb] at hgy
        exact (hs.objRel x y ox oy hxy hgx hgy).mono hfe hext,
    lenLe := by rw [Heap.length_rcDupRaw, Heap.length_rcDupRaw]; exact hs.lenLe,
    cloAllocsLe := by
      unfold Heap.rcDupRaw; rw [ho1, ho2]; dsimp only
      rw [← hoSim.liveEq]
      split <;> exact hs.cloAllocsLe,
    cloRcOpsLe := by
      unfold Heap.rcDupRaw; rw [ho1, ho2]; dsimp only
      rw [← hoSim.liveEq, ← hoSim.kindEq]
      split
      · dsimp only; split <;> (have := hs.cloRcOpsLe; omega)
      · exact hs.cloRcOpsLe
  }

/-- `rcDropRaw` on a mapped pair `ρ a1 = some a2` preserves `HeapSim` in lockstep. -/
theorem HeapSim.rcDropRaw_both {prog : Program} {ρ : AddrMap} {h1 h2 : Heap}
    (hs : HeapSim prog ρ h1 h2) {a1 a2 : Addr} (hmap : ρ a1 = some a2) :
    HeapSim prog ρ (h1.rcDropRaw a1) (h2.rcDropRaw a2) := by
  have ⟨hlt1, hlt2⟩ := hs.dom a1 a2 hmap
  have hext := HeapExtendsElided.rcDropRaw h1 a1
  have hfe := FreshExtend.refl ρ h1.objs.length
  have hg1 : ∃ o1, h1.get? a1 = some o1 := by
    simp only [Heap.get?]; exact ⟨h1.objs[a1], List.getElem?_eq_getElem hlt1⟩
  have hg2 : ∃ o2, h2.get? a2 = some o2 := by
    simp only [Heap.get?]; exact ⟨h2.objs[a2], List.getElem?_eq_getElem hlt2⟩
  obtain ⟨o1, ho1⟩ := hg1
  obtain ⟨o2, ho2⟩ := hg2
  have hoSim := hs.objRel a1 a2 o1 o2 hmap ho1 ho2
  refine {
    dom := fun x y hxy => by
      rw [Heap.length_rcDropRaw, Heap.length_rcDropRaw]; exact hs.dom x y hxy,
    inj := hs.inj,
    surj := fun y hy => by rw [Heap.length_rcDropRaw] at hy; exact hs.surj y hy,
    objRel := fun x y ox oy hxy hgx hgy => by
      by_cases hxa : a1 = x
      · subst hxa
        rw [hmap] at hxy; cases hxy
        unfold Heap.rcDropRaw at hgx hgy
        rw [ho1] at hgx; rw [ho2] at hgy
        dsimp only at hgx hgy
        rw [← hoSim.liveEq, ← hoSim.rcEq] at hgy
        split at hgx <;> split at hgy
        · simp only [Heap.get?, List.getElem?_set_self hlt1] at hgx
          simp only [Heap.get?, List.getElem?_set_self hlt2] at hgy
          cases hgx; cases hgy
          exact { kindEq := hoSim.kindEq,
                  rcEq := rfl,
                  dupsEq := hoSim.dupsEq,
                  dropsEq := by dsimp only; have := hoSim.dropsEq; omega,
                  liveEq := rfl,
                  payloadEq := hoSim.payloadEq,
                  envValsSim := ValSim.list_mono hoSim.envValsSim hfe hext,
                  cloFuncEq := hoSim.cloFuncEq,
                  cloEnvSim := hoSim.cloEnvSim }
        · contradiction
        · contradiction
        · rw [ho1] at hgx; rw [ho2] at hgy; cases hgx; cases hgy
          exact hoSim.mono hfe hext
      · have hyb : a2 ≠ y := by
          intro heq; subst heq; exact hxa (hs.inj a1 x a2 hmap hxy)
        rw [Heap.get?_rcDropRaw_ne h1 a1 x hxa] at hgx
        rw [Heap.get?_rcDropRaw_ne h2 a2 y hyb] at hgy
        exact (hs.objRel x y ox oy hxy hgx hgy).mono hfe hext,
    lenLe := by rw [Heap.length_rcDropRaw, Heap.length_rcDropRaw]; exact hs.lenLe,
    cloAllocsLe := by
      unfold Heap.rcDropRaw; rw [ho1, ho2]; dsimp only
      rw [← hoSim.liveEq, ← hoSim.rcEq]
      split <;> exact hs.cloAllocsLe,
    cloRcOpsLe := by
      unfold Heap.rcDropRaw; rw [ho1, ho2]; dsimp only
      rw [← hoSim.liveEq, ← hoSim.rcEq, ← hoSim.kindEq]
      split
      · dsimp only; split <;> (have := hs.cloRcOpsLe; omega)
      · exact hs.cloRcOpsLe
  }

/-- Value-level `rcDupVal` preserves `HeapSim` for ANY pair of `ValSim`-related values
    (including `.vPtr a1` ~ `.vFnPtr fid` where `h2` performs zero RC work!). -/
theorem HeapSim.rcDupVal_both {prog : Program} {ρ : AddrMap} {h1 h2 : Heap}
    (hs : HeapSim prog ρ h1 h2) {v1 v2 : Val} (hv : ValSim prog ρ h1 v1 v2) :
    HeapSim prog ρ (h1.rcDupVal v1) (h2.rcDupVal v2) := by
  cases hv with
  | simInt _ | simBool _ | simUnit | simFnPtr _ => exact hs
  | simPtr hmap => exact hs.rcDupRaw_both hmap
  | simElidedClo hunmap _ _ _ _ _ => exact hs.rcDupRaw_unmapped_left hunmap

/-- List-level `rcDupVals` preserves `HeapSim` and `HeapExtendsElided`. -/
theorem HeapSim.rcDupVals_both {prog : Program} {ρ : AddrMap} {h1 h2 : Heap}
    (hs : HeapSim prog ρ h1 h2) {vs1 vs2 : List Val}
    (hvs : ListRel (ValSim prog ρ h1) vs1 vs2) :
    HeapSim prog ρ (h1.rcDupVals vs1) (h2.rcDupVals vs2) := by
  induction vs1 generalizing vs2 h1 h2 with
  | nil => cases hvs; exact hs
  | cons v1 r1 ih =>
    cases hvs with
    | cons hv hrest =>
      simp only [Heap.rcDupVals]
      have hs1 := hs.rcDupVal_both hv
      have hext := HeapExtendsElided.rcDupVal h1 v1
      have hfe := FreshExtend.refl ρ h1.objs.length
      exact ih hs1 (ValSim.list_mono hrest hfe hext)

/-- List-level `rcDropRawVals` preserves `HeapSim`. -/
theorem HeapSim.rcDropRawVals_both {prog : Program} {ρ : AddrMap} {h1 h2 : Heap}
    (hs : HeapSim prog ρ h1 h2) {vs1 vs2 : List Val}
    (hvs : ListRel (ValSim prog ρ h1) vs1 vs2) :
    HeapSim prog ρ (h1.rcDropRawVals vs1) (h2.rcDropRawVals vs2) := by
  induction vs1 generalizing vs2 h1 h2 with
  | nil => cases hvs; exact hs
  | cons v1 r1 ih =>
    cases hvs with
    | cons hv hrest =>
      simp only [Heap.rcDropRawVals]
      cases hv with
      | simInt _ | simBool _ | simUnit | simFnPtr _ => exact ih hs hrest
      | @simPtr a1 a2 hmap =>
        have hs1 := hs.rcDropRaw_both hmap
        have hext := HeapExtendsElided.rcDropRaw h1 a1
        have hfe := FreshExtend.refl ρ h1.objs.length
        exact ih hs1 (ValSim.list_mono hrest hfe hext)
      | @simElidedClo a1 _ _ hunmap _ _ _ _ _ =>
        have hs1 := hs.rcDropRaw_unmapped_left hunmap
        have hext := HeapExtendsElided.rcDropRaw h1 a1
        have hfe := FreshExtend.refl ρ h1.objs.length
        exact ih hs1 (ValSim.list_mono hrest hfe hext)

/-- **Value-Level Cascading `rcDropVal` Bisimulation**:
    - For mapped `.vPtr a1 ~ .vPtr a2`: both perform identical cascading drops.
    - For elided closure `.vPtr a1 ~ .vFnPtr fid`: `h1` drops `a1` (which has `cloEnv = none`,
      so zero child drops occur!) while `h2` performs a strict no-op (zero RC ops!). -/
theorem HeapSim.rcDropVal_both {prog : Program} {ρ : AddrMap} {h1 h2 : Heap}
    (hs : HeapSim prog ρ h1 h2) {v1 v2 : Val} (hv : ValSim prog ρ h1 v1 v2) :
    HeapSim prog ρ (h1.rcDropVal v1) (h2.rcDropVal v2) := by
  cases hv with
  | simInt _ | simBool _ | simUnit | simFnPtr _ => exact hs
  | simElidedClo hunmap hget hkind _ henv _ =>
    simp only [Heap.rcDropVal, hget]
    split
    · split
      · rw [henv]; exact hs.rcDropRaw_unmapped_left hunmap
      · exact hs.rcDropRaw_unmapped_left hunmap
    · exact hs
  | @simPtr a1 a2 hmap =>
    have ⟨hlt1, hlt2⟩ := hs.dom a1 a2 hmap
    have hg1 : ∃ o1, h1.get? a1 = some o1 :=
      ⟨h1.objs[a1], List.getElem?_eq_getElem hlt1⟩
    have hg2 : ∃ o2, h2.get? a2 = some o2 :=
      ⟨h2.objs[a2], List.getElem?_eq_getElem hlt2⟩
    obtain ⟨o1, ho1⟩ := hg1
    obtain ⟨o2, ho2⟩ := hg2
    have hoSim := hs.objRel a1 a2 o1 o2 hmap ho1 ho2
    simp only [Heap.rcDropVal, ho1, ho2]
    rw [← hoSim.liveEq, ← hoSim.rcEq, ← hoSim.kindEq]
    split
    · have hs1 := hs.rcDropRaw_both hmap
      split
      · cases he1 : o1.cloEnv with
        | none =>
          have he2 : o2.cloEnv = none := by
            have hce := hoSim.cloEnvSim; rw [he1] at hce
            cases he2' : o2.cloEnv with
            | none => rfl
            | some _ => rw [he2'] at hce; cases hce
          rw [he2]; exact hs1
        | some ea1 =>
          have hce := hoSim.cloEnvSim; rw [he1] at hce
          cases he2 : o2.cloEnv with
          | none => rw [he2] at hce; cases hce
          | some ea2 =>
            rw [he2] at hce
            have ⟨helt1, helt2⟩ := hs1.dom ea1 ea2 hce
            have hge1 : ∃ eo1, (h1.rcDropRaw a1).get? ea1 = some eo1 :=
              ⟨(h1.rcDropRaw a1).objs[ea1], List.getElem?_eq_getElem helt1⟩
            have hge2 : ∃ eo2, (h2.rcDropRaw a2).get? ea2 = some eo2 :=
              ⟨(h2.rcDropRaw a2).objs[ea2], List.getElem?_eq_getElem helt2⟩
            obtain ⟨eo1, heo1⟩ := hge1
            obtain ⟨eo2, heo2⟩ := hge2
            have heoSim := hs1.objRel ea1 ea2 eo1 eo2 hce heo1 heo2
            dsimp only
            rw [heo1, heo2]; dsimp only
            rw [← heoSim.liveEq, ← heoSim.rcEq, ← heoSim.kindEq]
            split
            · have hs2 := hs1.rcDropRaw_both hce
              split
              · have hext2 := HeapExtendsElided.rcDropRaw (h1.rcDropRaw a1) ea1
                have hfe2 := FreshExtend.refl ρ (h1.rcDropRaw a1).objs.length
                exact hs2.rcDropRawVals_both (ValSim.list_mono heoSim.envValsSim hfe2 hext2)
              · exact hs2
            · exact hs1
      · exact hs1
    · exact hs

/-- `readData` agrees on any mapped `.kData` pair. -/
theorem HeapSim.readData_both {prog : Program} {ρ : AddrMap} {h1 h2 : Heap}
    (hs : HeapSim prog ρ h1 h2) {a1 a2 : Addr} (hmap : ρ a1 = some a2) :
    h1.readData a1 = h2.readData a2 := by
  have ⟨hlt1, hlt2⟩ := hs.dom a1 a2 hmap
  have ho1 : h1.get? a1 = some h1.objs[a1] := List.getElem?_eq_getElem hlt1
  have ho2 : h2.get? a2 = some h2.objs[a2] := List.getElem?_eq_getElem hlt2
  have hoSim := hs.objRel a1 a2 _ _ hmap ho1 ho2
  unfold Heap.readData
  rw [ho1, ho2]; dsimp only
  rw [hoSim.liveEq, hoSim.kindEq, hoSim.payloadEq]

/-- `cowWriteData` takes the EXACT same in-place vs. clone branch in `h1` and `h2`
    because mapped `.kData` objects have identical `rc` and `live`! -/
theorem HeapSim.cowWriteData_both {prog : Program} {ρ : AddrMap} {h1 h2 : Heap}
    (hs : HeapSim prog ρ h1 h2) {a1 a2 : Addr} (hmap : ρ a1 = some a2)
    {p : Int} {a1' : Addr} {h1' : Heap}
    (hcow1 : h1.cowWriteData a1 p = some (a1', h1')) :
    ∃ ρ' a2' h2',
      h2.cowWriteData a2 p = some (a2', h2') ∧
      FreshExtend ρ ρ' h1.objs.length ∧
      HeapExtendsElided h1 h1' ∧
      ρ' a1' = some a2' ∧
      HeapSim prog ρ' h1' h2' := by
  have ⟨hlt1, hlt2⟩ := hs.dom a1 a2 hmap
  have ho1 : h1.get? a1 = some h1.objs[a1] := List.getElem?_eq_getElem hlt1
  have ho2 : h2.get? a2 = some h2.objs[a2] := List.getElem?_eq_getElem hlt2
  have hoSim := hs.objRel a1 a2 _ _ hmap ho1 ho2
  have hext := HeapExtendsElided.cowWriteData hcow1
  unfold Heap.cowWriteData at hcow1 ⊢
  rw [ho1] at hcow1; rw [ho2]
  dsimp only at hcow1 ⊢
  rw [← hoSim.liveEq, ← hoSim.kindEq, ← hoSim.rcEq]
  split at hcow1
  · rename_i hcond
    simp only [hcond, ↓reduceIte]
    split at hcow1
    · rename_i hrc1
      simp only [hrc1, ↓reduceIte]
      cases hcow1
      have hfe := FreshExtend.refl ρ h1.objs.length
      refine ⟨ρ, a2, _, rfl, hfe, hext, hmap, ?_⟩
      refine {
        dom := fun x y hxy => by simp; exact hs.dom x y hxy,
        inj := hs.inj,
        surj := fun y hy => by simp at hy; exact hs.surj y hy,
        objRel := fun x y ox oy hxy hgx hgy => by
          by_cases hxa : a1 = x
          · subst hxa; rw [hmap] at hxy; cases hxy
            simp only [Heap.get?, List.getElem?_set_self hlt1] at hgx
            simp only [Heap.get?, List.getElem?_set_self hlt2] at hgy
            cases hgx; cases hgy
            exact { kindEq := rfl, rcEq := rfl, dupsEq := hoSim.dupsEq,
                    dropsEq := hoSim.dropsEq, liveEq := rfl, payloadEq := rfl,
                    envValsSim := ValSim.list_mono hoSim.envValsSim hfe hext,
                    cloFuncEq := hoSim.cloFuncEq, cloEnvSim := hoSim.cloEnvSim }
          · have hyb : a2 ≠ y := fun heq => hxa (hs.inj a1 x a2 hmap (heq ▸ hxy))
            simp only [Heap.get?, List.getElem?_set_ne hxa] at hgx
            simp only [Heap.get?, List.getElem?_set_ne hyb] at hgy
            exact (hs.objRel x y ox oy hxy hgx hgy).mono hfe hext,
        lenLe := by simp; exact hs.lenLe,
        cloAllocsLe := hs.cloAllocsLe,
        cloRcOpsLe := hs.cloRcOpsLe
      }
    · rename_i hrcNe1
      simp only [hrcNe1]
      split at hcow1
      · rename_i hrcGt1
        simp only [hrcGt1, ↓reduceIte]
        cases hcow1
        have hsDrop := hs.rcDropRaw_both hmap
        have hAlloc := hsDrop.allocData_both p
        obtain ⟨hfe2, _, hmapNew, hsFinal⟩ := hAlloc
        have hlenDrop : (h1.rcDropRaw a1).objs.length = h1.objs.length := Heap.length_rcDropRaw h1 a1
        have hfe2' : FreshExtend ρ (ρ.extend (h1.rcDropRaw a1).objs.length (h2.rcDropRaw a2).objs.length) h1.objs.length := by
          rw [← hlenDrop]; exact hfe2
        exact ⟨_, _, _, rfl, hfe2', hext, hmapNew, hsFinal⟩
      · cases hcow1
  · cases hcow1

/-! ============================================================================
    Part 5: End-to-End Soundness, Preservation, Exact Allocation/RC Savings
            & Local-Function Run Partitioning (`order_local_fn_run`)
    ============================================================================ -/

/-- Helper: `evalCapVars` under `EnvSim` yields `ListRel (ValSim ...)`. -/
theorem evalCapVars_sim {prog : Program} {ρ : AddrMap} {h1 : Heap}
    {env1 env2 : Env} (henv : EnvSim prog ρ h1 env1 env2)
    {caps : List VarId} {vs1 : List Val}
    (hcv1 : evalCapVars env1 caps = .ok vs1) :
    ∃ vs2, evalCapVars env2 caps = .ok vs2 ∧ ListRel (ValSim prog ρ h1) vs1 vs2 := by
  induction caps generalizing vs1 with
  | nil =>
    simp only [evalCapVars] at hcv1 ⊢
    cases hcv1
    exact ⟨[], rfl, .nil⟩
  | cons x xs ih =>
    simp only [evalCapVars] at hcv1 ⊢
    have hlux := henv x
    cases h1x : Env.lookup env1 x with
    | none => rw [h1x] at hcv1; cases hcv1
    | some v1 =>
      rw [h1x] at hcv1 hlux
      cases h2x : Env.lookup env2 x with
      | none => rw [h2x] at hlux; cases hlux
      | some v2 =>
        rw [h2x] at hlux
        dsimp only at hcv1 ⊢
        cases hrest1 : evalCapVars env1 xs with
        | err _ => rw [hrest1] at hcv1; cases hcv1
        | ok r1 =>
          rw [hrest1] at hcv1; cases hcv1
          obtain ⟨r2, hrest2, hrel⟩ := ih hrest1
          rw [hrest2]
          exact ⟨v2 :: r2, rfl, .cons hlux hrel⟩

/-- **Main Compositional Bisimulation Theorem**:
    For any well-formed program `prog.wfElide`, fuel `fuel`, elision-safe expression `e`,
    related lexical environments `EnvSim`, related `this` values `OptValSim`, and related
    Perceus heaps `HeapSim`:
    every successful boxed-closure evaluation in `.boxed` mode is simulated in lockstep by
    zero-capture-elided evaluation in `.elided` mode, preserving `ValSim`, `HeapSim`,
    `FreshExtend`, and `HeapExtendsElided`! -/
theorem evalExpr_and_list_zeroCapture_elide_sim (prog : Program) (hprog : prog.wfElide) (fuel : Nat) :
    (∀ ρ env1 env2 this1 this2 h1 h2 e v1 h1',
      exprElideSafe e = true →
      exprMakeSitesWF prog e = true →
      EnvSim prog ρ h1 env1 env2 →
      OptValSim prog ρ h1 this1 this2 →
      HeapSim prog ρ h1 h2 →
      evalExpr .boxed prog fuel env1 this1 h1 e = .ok (v1, h1') →
      ∃ ρ' v2 h2',
        evalExpr .elided prog fuel env2 this2 h2 e = .ok (v2, h2') ∧
        FreshExtend ρ ρ' h1.objs.length ∧
        HeapExtendsElided h1 h1' ∧
        ValSim prog ρ' h1' v1 v2 ∧
        HeapSim prog ρ' h1' h2') ∧
    (∀ ρ env1 env2 this1 this2 h1 h2 es vs1 h1',
      exprElideSafeList es = true →
      exprMakeSitesWFList prog es = true →
      EnvSim prog ρ h1 env1 env2 →
      OptValSim prog ρ h1 this1 this2 →
      HeapSim prog ρ h1 h2 →
      evalExprList .boxed prog fuel env1 this1 h1 es = .ok (vs1, h1') →
      ∃ ρ' vs2 h2',
        evalExprList .elided prog fuel env2 this2 h2 es = .ok (vs2, h2') ∧
        FreshExtend ρ ρ' h1.objs.length ∧
        HeapExtendsElided h1 h1' ∧
        ListRel (ValSim prog ρ' h1') vs1 vs2 ∧
        HeapSim prog ρ' h1' h2') := by
  induction fuel with
  | zero =>
    constructor
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hev; cases hev
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hev; cases hev
  | succ k ih =>
    obtain ⟨ihE, ihL⟩ := ih
    constructor
    · intro ρ env1 env2 this1 this2 h1 h2 e v1 h1' hsafe hms henv hthis hs hev
      cases e with
      | eInt n =>
        simp only [evalExpr] at hev ⊢; cases hev
        exact ⟨ρ, .vInt n, h2, rfl, FreshExtend.refl ρ _, HeapExtendsElided.refl _, .simInt n, hs⟩
      | eBool b =>
        simp only [evalExpr] at hev ⊢; cases hev
        exact ⟨ρ, .vBool b, h2, rfl, FreshExtend.refl ρ _, HeapExtendsElided.refl _, .simBool b, hs⟩
      | eUnit =>
        simp only [evalExpr] at hev ⊢; cases hev
        exact ⟨ρ, .vUnit, h2, rfl, FreshExtend.refl ρ _, HeapExtendsElided.refl _, .simUnit, hs⟩
      | eVar x =>
        simp only [evalExpr] at hev ⊢
        have hlux := henv x
        cases h1x : Env.lookup env1 x with
        | none => rw [h1x] at hev; cases hev
        | some vx1 =>
          rw [h1x] at hev hlux; cases hev
          cases h2x : Env.lookup env2 x with
          | none => rw [h2x] at hlux; cases hlux
          | some vx2 =>
            rw [h2x] at hlux
            exact ⟨ρ, vx2, h2, rfl, FreshExtend.refl ρ _, HeapExtendsElided.refl _, hlux, hs⟩
      | eThis =>
        simp only [evalExpr] at hev ⊢
        cases this1 with
        | none => cases hev
        | some tv1 =>
          cases hev
          cases this2 with
          | none => cases hthis
          | some tv2 =>
            exact ⟨ρ, tv2, h2, rfl, FreshExtend.refl ρ _, HeapExtendsElided.refl _, hthis, hs⟩
      | eAdd a b =>
        simp only [exprElideSafe, Bool.and_eq_true] at hsafe
        simp only [exprMakeSitesWF, Bool.and_eq_true] at hms
        simp only [evalExpr] at hev ⊢
        cases ha1 : evalExpr .boxed prog k env1 this1 h1 a with
        | err _ => rw [ha1] at hev; cases hev
        | ok r1 =>
          obtain ⟨va1, ha1h⟩ := r1; rw [ha1] at hev
          cases va1 with
          | vInt n1 =>
            dsimp only at hev
            obtain ⟨ρ1, va2, ha2h, ha2, hfe1, hext1, hva, hs1⟩ :=
              ihE ρ env1 env2 this1 this2 h1 h2 a (.vInt n1) ha1h hsafe.1 hms.1 henv hthis hs ha1
            cases hva
            rw [ha2]; dsimp only
            cases hb1 : evalExpr .boxed prog k env1 this1 ha1h b with
            | err _ => rw [hb1] at hev; cases hev
            | ok r2 =>
              obtain ⟨vb1, hb1h⟩ := r2; rw [hb1] at hev
              cases vb1 with
              | vInt n2 =>
                dsimp only at hev
                obtain ⟨ρ2, vb2, hb2h, hb2, hfe2, hext2, hvb, hs2⟩ :=
                  ihE ρ1 env1 env2 this1 this2 ha1h ha2h b (.vInt n2) hb1h hsafe.2 hms.2
                    (henv.mono hfe1 hext1) (hthis.mono hfe1 hext1) hs1 hb1
                cases hvb; cases hev
                rw [hb2]; dsimp only
                exact ⟨ρ2, .vInt (n1 + n2), hb2h, rfl,
                       hfe1.trans hfe2 hext1.1, hext1.trans hext2, .simInt _, hs2⟩
              | _ => cases hev
          | _ => cases hev
      | eSub a b =>
        simp only [exprElideSafe, Bool.and_eq_true] at hsafe
        simp only [exprMakeSitesWF, Bool.and_eq_true] at hms
        simp only [evalExpr] at hev ⊢
        cases ha1 : evalExpr .boxed prog k env1 this1 h1 a with
        | err _ => rw [ha1] at hev; cases hev
        | ok r1 =>
          obtain ⟨va1, ha1h⟩ := r1; rw [ha1] at hev
          cases va1 with
          | vInt n1 =>
            dsimp only at hev
            obtain ⟨ρ1, va2, ha2h, ha2, hfe1, hext1, hva, hs1⟩ :=
              ihE ρ env1 env2 this1 this2 h1 h2 a (.vInt n1) ha1h hsafe.1 hms.1 henv hthis hs ha1
            cases hva
            rw [ha2]; dsimp only
            cases hb1 : evalExpr .boxed prog k env1 this1 ha1h b with
            | err _ => rw [hb1] at hev; cases hev
            | ok r2 =>
              obtain ⟨vb1, hb1h⟩ := r2; rw [hb1] at hev
              cases vb1 with
              | vInt n2 =>
                dsimp only at hev
                obtain ⟨ρ2, vb2, hb2h, hb2, hfe2, hext2, hvb, hs2⟩ :=
                  ihE ρ1 env1 env2 this1 this2 ha1h ha2h b (.vInt n2) hb1h hsafe.2 hms.2
                    (henv.mono hfe1 hext1) (hthis.mono hfe1 hext1) hs1 hb1
                cases hvb; cases hev
                rw [hb2]; dsimp only
                exact ⟨ρ2, .vInt (n1 - n2), hb2h, rfl,
                       hfe1.trans hfe2 hext1.1, hext1.trans hext2, .simInt _, hs2⟩
              | _ => cases hev
          | _ => cases hev
      | eEq a b =>
        simp only [exprElideSafe, Bool.and_eq_true] at hsafe
        simp only [exprMakeSitesWF, Bool.and_eq_true] at hms
        simp only [evalExpr] at hev ⊢
        cases ha1 : evalExpr .boxed prog k env1 this1 h1 a with
        | err _ => rw [ha1] at hev; cases hev
        | ok r1 =>
          obtain ⟨va1, ha1h⟩ := r1; rw [ha1] at hev; dsimp only at hev
          obtain ⟨ρ1, va2, ha2h, ha2, hfe1, hext1, hva, hs1⟩ :=
            ihE ρ env1 env2 this1 this2 h1 h2 a va1 ha1h hsafe.1 hms.1 henv hthis hs ha1
          rw [ha2]; dsimp only
          cases hb1 : evalExpr .boxed prog k env1 this1 ha1h b with
          | err _ => rw [hb1] at hev; cases hev
          | ok r2 =>
            obtain ⟨vb1, hb1h⟩ := r2; rw [hb1] at hev; dsimp only at hev
            obtain ⟨ρ2, vb2, hb2h, hb2, hfe2, hext2, hvb, hs2⟩ :=
              ihE ρ1 env1 env2 this1 this2 ha1h ha2h b vb1 hb1h hsafe.2 hms.2
                (henv.mono hfe1 hext1) (hthis.mono hfe1 hext1) hs1 hb1
            rw [hb2]; dsimp only
            cases va1 <;> cases vb1 <;> cases hev
            · cases hva; cases hvb
              exact ⟨ρ2, _, hb2h, rfl, hfe1.trans hfe2 hext1.1, hext1.trans hext2, .simBool _, hs2⟩
            · cases hva; cases hvb
              exact ⟨ρ2, _, hb2h, rfl, hfe1.trans hfe2 hext1.1, hext1.trans hext2, .simBool _, hs2⟩
            · cases hva; cases hvb
              exact ⟨ρ2, _, hb2h, rfl, hfe1.trans hfe2 hext1.1, hext1.trans hext2, .simBool _, hs2⟩
      | ePtrEq _ _ =>
        simp only [exprElideSafe] at hsafe; cases hsafe
      | eLet x rhs body =>
        simp only [exprElideSafe, Bool.and_eq_true] at hsafe
        simp only [exprMakeSitesWF, Bool.and_eq_true] at hms
        simp only [evalExpr] at hev ⊢
        cases hr1 : evalExpr .boxed prog k env1 this1 h1 rhs with
        | err _ => rw [hr1] at hev; cases hev
        | ok r1 =>
          obtain ⟨vr1, hr1h⟩ := r1; rw [hr1] at hev; dsimp only at hev
          obtain ⟨ρ1, vr2, hr2h, hr2, hfe1, hext1, hvr, hs1⟩ :=
            ihE ρ env1 env2 this1 this2 h1 h2 rhs vr1 hr1h hsafe.1 hms.1 henv hthis hs hr1
          rw [hr2]; dsimp only
          obtain ⟨ρ2, vb2, hb2h, hb2, hfe2, hext2, hvb, hs2⟩ :=
            ihE ρ1 (Env.bind env1 x vr1) (Env.bind env2 x vr2) this1 this2 hr1h hr2h body v1 h1'
              hsafe.2 hms.2 ((henv.mono hfe1 hext1).bind x hvr) (hthis.mono hfe1 hext1) hs1 hev
          exact ⟨ρ2, vb2, hb2h, hb2, hfe1.trans hfe2 hext1.1, hext1.trans hext2, hvb, hs2⟩
      | eIf c t f =>
        simp only [exprElideSafe, Bool.and_eq_true] at hsafe
        simp only [exprMakeSitesWF, Bool.and_eq_true] at hms
        simp only [evalExpr] at hev ⊢
        cases hc1 : evalExpr .boxed prog k env1 this1 h1 c with
        | err _ => rw [hc1] at hev; cases hev
        | ok r1 =>
          obtain ⟨vc1, hc1h⟩ := r1; rw [hc1] at hev
          cases vc1 with
          | vBool b =>
            dsimp only at hev
            obtain ⟨ρ1, vc2, hc2h, hc2, hfe1, hext1, hvc, hs1⟩ :=
              ihE ρ env1 env2 this1 this2 h1 h2 c (.vBool b) hc1h hsafe.1.1 hms.1.1 henv hthis hs hc1
            cases hvc
            rw [hc2]; dsimp only
            cases b with
            | true =>
              simp only [↓reduceIte] at hev ⊢
              obtain ⟨ρ2, vt2, ht2h, ht2, hfe2, hext2, hvt, hs2⟩ :=
                ihE ρ1 env1 env2 this1 this2 hc1h hc2h t v1 h1'
                  hsafe.1.2 hms.1.2 (henv.mono hfe1 hext1) (hthis.mono hfe1 hext1) hs1 hev
              exact ⟨ρ2, vt2, ht2h, ht2, hfe1.trans hfe2 hext1.1, hext1.trans hext2, hvt, hs2⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hev ⊢
              obtain ⟨ρ2, vf2, hf2h, hf2, hfe2, hext2, hvf, hs2⟩ :=
                ihE ρ1 env1 env2 this1 this2 hc1h hc2h f v1 h1'
                  hsafe.2 hms.2 (henv.mono hfe1 hext1) (hthis.mono hfe1 hext1) hs1 hev
              exact ⟨ρ2, vf2, hf2h, hf2, hfe1.trans hfe2 hext1.1, hext1.trans hext2, hvf, hs2⟩
          | _ => cases hev
      | eAllocData p =>
        simp only [exprElideSafe] at hsafe
        simp only [exprMakeSitesWF] at hms
        simp only [evalExpr] at hev ⊢
        cases hp1 : evalExpr .boxed prog k env1 this1 h1 p with
        | err _ => rw [hp1] at hev; cases hev
        | ok r1 =>
          obtain ⟨vp1, hp1h⟩ := r1; rw [hp1] at hev
          cases vp1 with
          | vInt n =>
            dsimp only at hev; cases hev
            obtain ⟨ρ1, vp2, hp2h, hp2, hfe1, hext1, hvp, hs1⟩ :=
              ihE ρ env1 env2 this1 this2 h1 h2 p (.vInt n) hp1h hsafe hms henv hthis hs hp1
            cases hvp
            rw [hp2]; dsimp only
            have halloc := hs1.allocData_both n
            obtain ⟨hfe2, hext2, hmapNew, hs2⟩ := halloc
            exact ⟨_, .vPtr (hp2h.allocData n).1, (hp2h.allocData n).2, rfl,
                   hfe1.trans hfe2 hext1.1, hext1.trans hext2, .simPtr hmapNew, hs2⟩
          | _ => cases hev
      | eReadData p =>
        simp only [exprElideSafe] at hsafe
        simp only [exprMakeSitesWF] at hms
        simp only [evalExpr] at hev ⊢
        cases hp1 : evalExpr .boxed prog k env1 this1 h1 p with
        | err _ => rw [hp1] at hev; cases hev
        | ok r1 =>
          obtain ⟨vp1, hp1h⟩ := r1; rw [hp1] at hev
          cases vp1 with
          | vPtr a1 =>
            dsimp only at hev
            obtain ⟨ρ1, vp2, hp2h, hp2, hfe1, hext1, hvp, hs1⟩ :=
              ihE ρ env1 env2 this1 this2 h1 h2 p (.vPtr a1) hp1h hsafe hms henv hthis hs hp1
            cases hvp with
            | simPtr hmap =>
              rw [hp2]; dsimp only
              rw [← hs1.readData_both hmap]
              cases hrd : hp1h.readData a1 with
              | none => rw [hrd] at hev; cases hev
              | some n =>
                rw [hrd] at hev; cases hev
                exact ⟨ρ1, .vInt n, hp2h, rfl, hfe1, hext1, .simInt n, hs1⟩
            | simElidedClo _ hget hkind _ _ _ =>
              -- An elided closure has kind `.kClosure`, never `.kData`, so `readData` is `none`!
              have hnone : hp1h.readData a1 = none := by
                simp [Heap.readData, hget, hkind]
              rw [hnone] at hev; cases hev
          | _ => cases hev
      | eCowWrite p ve =>
        simp only [exprElideSafe, Bool.and_eq_true] at hsafe
        simp only [exprMakeSitesWF, Bool.and_eq_true] at hms
        simp only [evalExpr] at hev ⊢
        cases hp1 : evalExpr .boxed prog k env1 this1 h1 p with
        | err _ => rw [hp1] at hev; cases hev
        | ok r1 =>
          obtain ⟨vp1, hp1h⟩ := r1; rw [hp1] at hev
          cases vp1 with
          | vPtr a1 =>
            dsimp only at hev
            obtain ⟨ρ1, vp2, hp2h, hp2, hfe1, hext1, hvp, hs1⟩ :=
              ihE ρ env1 env2 this1 this2 h1 h2 p (.vPtr a1) hp1h hsafe.1 hms.1 henv hthis hs hp1
            cases hve1 : evalExpr .boxed prog k env1 this1 hp1h ve with
            | err _ => rw [hve1] at hev; cases hev
            | ok r2 =>
              obtain ⟨vv1, hve1h⟩ := r2; rw [hve1] at hev
              cases vv1 with
              | vInt n =>
                dsimp only at hev
                obtain ⟨ρ2, vv2, hve2h, hve2, hfe2, hext2, hvv, hs2⟩ :=
                  ihE ρ1 env1 env2 this1 this2 hp1h hp2h ve (.vInt n) hve1h hsafe.2 hms.2
                    (henv.mono hfe1 hext1) (hthis.mono hfe1 hext1) hs1 hve1
                cases hvv
                have hvp2 := hvp.mono hfe2 hext2
                cases hvp2 with
                | simPtr hmap =>
                  rw [hp2]; dsimp only; rw [hve2]; dsimp only
                  cases hcow1 : hve1h.cowWriteData a1 n with
                  | none => rw [hcow1] at hev; cases hev
                  | some rcow =>
                    obtain ⟨a1', hc1h⟩ := rcow; rw [hcow1] at hev; cases hev
                    obtain ⟨ρ3, a2', hc2h, hcow2, hfe3, hext3, hmap3, hs3⟩ :=
                      hs2.cowWriteData_both hmap hcow1
                    rw [hcow2]
                    exact ⟨ρ3, .vPtr a2', hc2h, rfl,
                           (hfe1.trans hfe2 hext1.1).trans hfe3 (hext1.trans hext2).1,
                           (hext1.trans hext2).trans hext3, .simPtr hmap3, hs3⟩
                | simElidedClo _ hget hkind _ _ _ =>
                  have hnone : hve1h.cowWriteData a1 n = none := by
                    simp [Heap.cowWriteData, hget, hkind]
                  rw [hnone] at hev; cases hev
              | _ => cases hev
          | _ => cases hev
      | eDup t body =>
        simp only [exprElideSafe, Bool.and_eq_true] at hsafe
        simp only [exprMakeSitesWF, Bool.and_eq_true] at hms
        simp only [evalExpr] at hev ⊢
        cases ht1 : evalExpr .boxed prog k env1 this1 h1 t with
        | err _ => rw [ht1] at hev; cases hev
        | ok r1 =>
          obtain ⟨vt1, ht1h⟩ := r1; rw [ht1] at hev; dsimp only at hev
          obtain ⟨ρ1, vt2, ht2h, ht2, hfe1, hext1, hvt, hs1⟩ :=
            ihE ρ env1 env2 this1 this2 h1 h2 t vt1 ht1h hsafe.1 hms.1 henv hthis hs ht1
          rw [ht2]; dsimp only
          have hsDup := hs1.rcDupVal_both hvt
          have hextDup := HeapExtendsElided.rcDupVal ht1h vt1
          have hfeDup := FreshExtend.refl ρ1 ht1h.objs.length
          obtain ⟨ρ2, vb2, hb2h, hb2, hfe2, hext2, hvb, hs2⟩ :=
            ihE ρ1 env1 env2 this1 this2 (ht1h.rcDupVal vt1) (ht2h.rcDupVal vt2) body v1 h1'
              hsafe.2 hms.2
              ((henv.mono hfe1 hext1).mono hfeDup hextDup)
              ((hthis.mono hfe1 hext1).mono hfeDup hextDup) hsDup hev
          have hlenDup : (ht1h.rcDupVal vt1).objs.length = ht1h.objs.length :=
            Heap.length_rcDupVal ht1h vt1
          rw [hlenDup] at hfe2
          exact ⟨ρ2, vb2, hb2h, hb2,
                 hfe1.trans hfe2 hext1.1, (hext1.trans hextDup).trans hext2, hvb, hs2⟩
      | eDrop t body =>
        simp only [exprElideSafe, Bool.and_eq_true] at hsafe
        simp only [exprMakeSitesWF, Bool.and_eq_true] at hms
        simp only [evalExpr] at hev ⊢
        cases ht1 : evalExpr .boxed prog k env1 this1 h1 t with
        | err _ => rw [ht1] at hev; cases hev
        | ok r1 =>
          obtain ⟨vt1, ht1h⟩ := r1; rw [ht1] at hev; dsimp only at hev
          obtain ⟨ρ1, vt2, ht2h, ht2, hfe1, hext1, hvt, hs1⟩ :=
            ihE ρ env1 env2 this1 this2 h1 h2 t vt1 ht1h hsafe.1 hms.1 henv hthis hs ht1
          rw [ht2]; dsimp only
          have hsDrop := hs1.rcDropVal_both hvt
          have hextDrop := HeapExtendsElided.rcDropVal ht1h vt1
          have hfeDrop := FreshExtend.refl ρ1 ht1h.objs.length
          obtain ⟨ρ2, vb2, hb2h, hb2, hfe2, hext2, hvb, hs2⟩ :=
            ihE ρ1 env1 env2 this1 this2 (ht1h.rcDropVal vt1) (ht2h.rcDropVal vt2) body v1 h1'
              hsafe.2 hms.2
              ((henv.mono hfe1 hext1).mono hfeDrop hextDrop)
              ((hthis.mono hfe1 hext1).mono hfeDrop hextDrop) hsDrop hev
          have hlenDrop : (ht1h.rcDropVal vt1).objs.length = ht1h.objs.length :=
            Heap.length_rcDropVal ht1h vt1
          rw [hlenDrop] at hfe2
          exact ⟨ρ2, vb2, hb2h, hb2,
                 hfe1.trans hfe2 hext1.1, (hext1.trans hextDrop).trans hext2, hvb, hs2⟩
      | eMakeClosure fid caps uThis abi =>
        simp only [exprMakeSitesWF, Program.makeSiteMatches] at hms
        simp only [evalExpr] at hev ⊢
        cases hgf : prog.getFunc? fid with
        | none => rw [hgf] at hev; cases hev
        | some fn =>
          rw [hgf] at hev hms; dsimp only at hev ⊢
          simp only [Bool.and_eq_true, beq_iff_eq] at hms
          obtain ⟨⟨hcapEq, hthisEq⟩, _⟩ := hms
          -- In `.boxed` mode, `mode == .elided` is `false`
          have hModeFalse : (LowerMode.boxed == LowerMode.elided) = false := rfl
          simp only [hModeFalse, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hev
          cases hcan : canElideClosure fn with
          | true =>
            -- Elided zero-capture branch!
            simp only [beq_self_eq_true]
            have hcapEmpty : fn.captures = [] := canElideClosure_captures_empty hcan
            have hnoThis : fn.usesThis = false := (canElideClosure_no_this hcan).1
            have hcapsNil : caps = [] := by rw [← hcapEq, hcapEmpty]
            have huThisFalse : uThis = false := by rw [← hthisEq, hnoThis]
            subst hcapsNil; subst huThisFalse
            simp only [List.isEmpty_nil, Bool.not_false, Bool.and_self, ↓reduceIte] at hev
            cases hev
            have hprogCan : prog.canElideFunc fid = true := by
              simp [Program.canElideFunc, hgf, hcan]
            obtain ⟨hfe, hext, hvsim, hs', _⟩ := hs.allocClosure_elided_left fid hprogCan
            exact ⟨ρ, .vFnPtr fid, h2, rfl, hfe, hext, hvsim, hs'⟩
          | false =>
            -- Non-elided branch: both `.boxed` and `.elided` allocate identically!
            simp only [beq_self_eq_true]
            split at hev
            · rename_i hEmpty
              simp only [hEmpty, ↓reduceIte]
              cases hev
              obtain ⟨hfe, hext, hmapNew, hs'⟩ := hs.allocClosure_both fid (eo1 := none) (eo2 := none) trivial
              exact ⟨_, .vPtr (h2.allocClosure fid none).1, (h2.allocClosure fid none).2, rfl,
                     hfe, hext, .simPtr hmapNew, hs'⟩
            · rename_i hNonEmpty
              simp only [hNonEmpty]
              cases hcv1 : evalCapVars env1 caps with
              | err _ => rw [hcv1] at hev; cases hev
              | ok cvals1 =>
                rw [hcv1] at hev; dsimp only at hev
                obtain ⟨cvals2, hcv2, hcRel⟩ := evalCapVars_sim henv hcv1
                rw [hcv2]; dsimp only
                have hthisNoneIff : this1.isNone = this2.isNone := by
                  cases this1 <;> cases this2 <;> simp_all [OptValSim]
                rw [← hthisNoneIff]
                split at hev
                · cases hev
                · rename_i hThisOk
                  simp only [hThisOk]
                  cases hev
                  -- Construct `ListRel (ValSim ...)` for `envList1` and `envList2`
                  let envL1 := if uThis then match (generalizing := false) this1 with | some tv => tv :: cvals1 | none => cvals1 else cvals1
                  let envL2 := if uThis then match (generalizing := false) this2 with | some tv => tv :: cvals2 | none => cvals2 else cvals2
                  have hEnvListRel : ListRel (ValSim prog ρ h1) envL1 envL2 := by
                    dsimp only [envL1, envL2]
                    cases uThis with
                    | false => exact hcRel
                    | true =>
                      cases this1 <;> cases this2
                      · exact hcRel
                      · cases hthis
                      · cases hthis
                      · exact .cons hthis hcRel
                  have hsDup := hs.rcDupVals_both hEnvListRel
                  have hextDup := HeapExtendsElided.rcDupVals h1 envL1
                  have hfeDup := FreshExtend.refl ρ h1.objs.length
                  have hEnvListRel' := ValSim.list_mono hEnvListRel hfeDup hextDup
                  obtain ⟨hfeEnv, hextEnv, hmapEnv, hsEnv⟩ := hsDup.allocEnv_both hEnvListRel'
                  obtain ⟨hfeClo, hextClo, hmapClo, hsClo⟩ :=
                    hsEnv.allocClosure_both fid (eo1 := some _) (eo2 := some _) hmapEnv
                  have hlenDup : (h1.rcDupVals envL1).objs.length = h1.objs.length :=
                    Heap.length_rcDupVals h1 envL1
                  have hfeEnv' : FreshExtend ρ (ρ.extend (h1.rcDupVals envL1).objs.length (h2.rcDupVals envL2).objs.length) h1.objs.length :=
                    ⟨hfeEnv.1, fun a ha => hfeEnv.2 a (by omega)⟩
                  have hlenEnv : h1.objs.length ≤ ((h1.rcDupVals envL1).allocEnv envL1).2.objs.length := by
                    simp only [Heap.allocEnv, List.length_append, List.length_singleton, hlenDup]; omega
                  exact ⟨_, _, _, rfl,
                         hfeEnv'.trans hfeClo hlenEnv,
                         (hextDup.trans hextEnv).trans hextClo,
                         .simPtr hmapClo, hsClo⟩
      | eCallClo callee args =>
        simp only [exprElideSafe, Bool.and_eq_true] at hsafe
        simp only [exprMakeSitesWF, Bool.and_eq_true] at hms
        simp only [evalExpr] at hev ⊢
        cases hc1 : evalExpr .boxed prog k env1 this1 h1 callee with
        | err _ => rw [hc1] at hev; cases hev
        | ok r1 =>
          obtain ⟨vc1, hc1h⟩ := r1; rw [hc1] at hev; dsimp only at hev
          obtain ⟨ρ1, vc2, hc2h, hc2, hfe1, hext1, hvc, hs1⟩ :=
            ihE ρ env1 env2 this1 this2 h1 h2 callee vc1 hc1h hsafe.1 hms.1 henv hthis hs hc1
          rw [hc2]; dsimp only
          cases ha1 : evalExprList .boxed prog k env1 this1 hc1h args with
          | err _ => rw [ha1] at hev; cases hev
          | ok r2 =>
            obtain ⟨avals1, ha1h⟩ := r2; rw [ha1] at hev; dsimp only at hev
            obtain ⟨ρ2, avals2, ha2h, ha2, hfe2, hext2, havals, hs2⟩ :=
              ihL ρ1 env1 env2 this1 this2 hc1h hc2h args avals1 ha1h hsafe.2 hms.2
                (henv.mono hfe1 hext1) (hthis.mono hfe1 hext1) hs1 ha1
            rw [ha2]; dsimp only
            have hvc2 := hvc.mono hfe2 hext2
            have hlenArgs : avals1.length = avals2.length := havals.length_eq
            cases hvc2 with
            | simFnPtr fid =>
              dsimp only at hev ⊢
              cases hgf : prog.getFunc? fid with
              | none => rw [hgf] at hev; cases hev
              | some fn =>
                rw [hgf] at hev; dsimp only at hev ⊢
                rw [← hlenArgs]
                cases hAr : (fn.params.length != avals1.length) with
                | true => rw [hAr] at hev; cases hev
                | false =>
                  rw [hAr] at hev; simp only [Bool.false_eq_true, ↓reduceIte] at hev ⊢
                  have ⟨hfbSafe, hfbMs⟩ := hprog.2.2 fid fn hgf
                  obtain ⟨ρ3, rv2, hr2h, hr2, hfe3, hext3, hrv, hs3⟩ :=
                    ihE ρ2 (Env.bindMany fn.params avals1 []) (Env.bindMany fn.params avals2 [])
                      none none ha1h ha2h fn.body v1 h1' hfbSafe hfbMs
                      (EnvSim.bindMany havals (EnvSim.empty prog ρ2 ha1h)) trivial hs2 hev
                  exact ⟨ρ3, rv2, hr2h, hr2,
                         (hfe1.trans hfe2 hext1.1).trans hfe3 (hext1.trans hext2).1,
                         (hext1.trans hext2).trans hext3, hrv, hs3⟩
            | @simElidedClo ca1 fid obj _ hget hkind hfunc henvNone _ =>
              -- THE CORE ZERO-CAPTURE DISPATCH CASE:
              -- `.boxed` dereferences boxed pair `(fid, none)` at `ca1`,
              -- `.elided` invokes `.vFnPtr fid` directly with zero heap reads!
              dsimp only at hev ⊢
              cases hrc : ha1h.readClosure ca1 with
              | none => rw [hrc] at hev; cases hev
              | some rc =>
                obtain ⟨fid', envOpt'⟩ := rc; rw [hrc] at hev; dsimp only at hev
                have hpair : fid' = fid ∧ envOpt' = none := by
                  unfold Heap.readClosure at hrc
                  rw [hget] at hrc; dsimp only at hrc
                  split at hrc
                  · cases hrc; exact ⟨hfunc, henvNone⟩
                  · cases hrc
                obtain ⟨rfl, rfl⟩ := hpair
                cases hgf : prog.getFunc? fid' with
                | none => rw [hgf] at hev; cases hev
                | some fn =>
                  rw [hgf] at hev; dsimp only at hev ⊢
                  rw [← hlenArgs]
                  cases hAr : (fn.params.length != avals1.length) with
                  | true => rw [hAr] at hev; cases hev
                  | false =>
                    rw [hAr] at hev; simp only [Bool.false_eq_true, ↓reduceIte] at hev ⊢
                    have ⟨hfbSafe, hfbMs⟩ := hprog.2.2 fid' fn hgf
                    obtain ⟨ρ3, rv2, hr2h, hr2, hfe3, hext3, hrv, hs3⟩ :=
                      ihE ρ2 (Env.bindMany fn.params avals1 []) (Env.bindMany fn.params avals2 [])
                        none none ha1h ha2h fn.body v1 h1' hfbSafe hfbMs
                        (EnvSim.bindMany havals (EnvSim.empty prog ρ2 ha1h)) trivial hs2 hev
                    exact ⟨ρ3, rv2, hr2h, hr2,
                           (hfe1.trans hfe2 hext1.1).trans hfe3 (hext1.trans hext2).1,
                           (hext1.trans hext2).trans hext3, hrv, hs3⟩
            | @simPtr ca1 ca2 hmapCa =>
              -- Non-elided boxed closure call in both modes
              dsimp only at hev ⊢
              have ⟨hclt1, hclt2⟩ := hs2.dom ca1 ca2 hmapCa
              have hco1 : ha1h.get? ca1 = some ha1h.objs[ca1] := List.getElem?_eq_getElem hclt1
              have hco2 : ha2h.get? ca2 = some ha2h.objs[ca2] := List.getElem?_eq_getElem hclt2
              have hcoSim := hs2.objRel ca1 ca2 _ _ hmapCa hco1 hco2
              unfold Heap.readClosure at hev ⊢
              rw [hco1] at hev; rw [hco2]; dsimp only at hev ⊢
              rw [← hcoSim.liveEq, ← hcoSim.kindEq]
              cases hCloOk : (ha1h.objs[ca1].live && (ha1h.objs[ca1].kind == ObjKind.kClosure)) with
              | false => rw [hCloOk] at hev; simp only [Bool.false_eq_true, ↓reduceIte] at hev; cases hev
              | true =>
                rw [hCloOk] at hev; simp only [↓reduceIte] at hev ⊢
                rw [← hcoSim.cloFuncEq]
                cases hgf : prog.getFunc? ha1h.objs[ca1].cloFunc with
                | none => rw [hgf] at hev; cases hev
                | some fn =>
                  rw [hgf] at hev; dsimp only at hev ⊢
                  rw [← hlenArgs]
                  cases hAr : (fn.params.length != avals1.length) with
                  | true => rw [hAr] at hev; cases hev
                  | false =>
                    rw [hAr] at hev; simp only [Bool.false_eq_true, ↓reduceIte] at hev ⊢
                    have ⟨hfbSafe, hfbMs⟩ := hprog.2.2 _ fn hgf
                    have hce := hcoSim.cloEnvSim
                    cases heo1 : ha1h.objs[ca1].cloEnv with
                    | none =>
                      rw [heo1] at hev hce
                      cases heo2 : ha2h.objs[ca2].cloEnv with
                      | some _ => rw [heo2] at hce; cases hce
                      | none =>
                        dsimp only at hev ⊢
                        obtain ⟨ρ3, rv2, hr2h, hr2, hfe3, hext3, hrv, hs3⟩ :=
                          ihE ρ2 (Env.bindMany fn.params avals1 []) (Env.bindMany fn.params avals2 [])
                            none none ha1h ha2h fn.body v1 h1' hfbSafe hfbMs
                            (EnvSim.bindMany havals (EnvSim.empty prog ρ2 ha1h)) trivial hs2 hev
                        exact ⟨ρ3, rv2, hr2h, hr2,
                               (hfe1.trans hfe2 hext1.1).trans hfe3 (hext1.trans hext2).1,
                               (hext1.trans hext2).trans hext3, hrv, hs3⟩
                    | some ea1 =>
                      rw [heo1] at hev hce
                      cases heo2 : ha2h.objs[ca2].cloEnv with
                      | none => rw [heo2] at hce; cases hce
                      | some ea2 =>
                        rw [heo2] at hce; dsimp only at hev ⊢
                        have ⟨helt1, helt2⟩ := hs2.dom ea1 ea2 hce
                        have heo1g : ha1h.get? ea1 = some ha1h.objs[ea1] := List.getElem?_eq_getElem helt1
                        have heo2g : ha2h.get? ea2 = some ha2h.objs[ea2] := List.getElem?_eq_getElem helt2
                        have heoSim := hs2.objRel ea1 ea2 _ _ hce heo1g heo2g
                        unfold Heap.readEnv at hev ⊢
                        rw [heo1g] at hev; rw [heo2g]; dsimp only at hev ⊢
                        rw [← heoSim.liveEq, ← heoSim.kindEq]
                        cases hEnvOk : (ha1h.objs[ea1].live && (ha1h.objs[ea1].kind == ObjKind.kEnv)) with
                        | false => rw [hEnvOk] at hev; simp only [Bool.false_eq_true, ↓reduceIte] at hev; cases hev
                        | true =>
                          rw [hEnvOk] at hev; simp only [↓reduceIte] at hev ⊢
                          split at hev
                          · rename_i hUThis
                            simp only [hUThis, ↓reduceIte]
                            cases hEv1 : ha1h.objs[ea1].envVals with
                            | nil => rw [hEv1] at hev; dsimp only at hev; cases hev
                            | cons tv1 rc1 =>
                              have hRel := heoSim.envValsSim
                              rw [hEv1] at hRel hev
                              cases hEv2 : ha2h.objs[ea2].envVals with
                              | nil => rw [hEv2] at hRel; cases hRel
                              | cons tv2 rc2 =>
                                rw [hEv2] at hRel; dsimp only at hev ⊢
                                cases hRel with
                                | cons htv hrestCaps =>
                                  have hbaseSim := EnvSim.bindMany (xs := fn.captures) hrestCaps (EnvSim.empty prog ρ2 ha1h)
                                  have hcallSim := EnvSim.bindMany (xs := fn.params) havals hbaseSim
                                  obtain ⟨ρ3, rv2, hr2h, hr2, hfe3, hext3, hrv, hs3⟩ :=
                                    ihE ρ2 _ _ (some tv1) (some tv2) ha1h ha2h fn.body v1 h1'
                                      hfbSafe hfbMs hcallSim htv hs2 hev
                                  exact ⟨ρ3, rv2, hr2h, hr2,
                                         (hfe1.trans hfe2 hext1.1).trans hfe3 (hext1.trans hext2).1,
                                         (hext1.trans hext2).trans hext3, hrv, hs3⟩
                          · rename_i hNoThis
                            simp only [hNoThis]
                            have hbaseSim := EnvSim.bindMany (xs := fn.captures) heoSim.envValsSim (EnvSim.empty prog ρ2 ha1h)
                            have hcallSim := EnvSim.bindMany (xs := fn.params) havals hbaseSim
                            obtain ⟨ρ3, rv2, hr2h, hr2, hfe3, hext3, hrv, hs3⟩ :=
                              ihE ρ2 _ _ none none ha1h ha2h fn.body v1 h1'
                                hfbSafe hfbMs hcallSim trivial hs2 hev
                            exact ⟨ρ3, rv2, hr2h, hr2,
                                   (hfe1.trans hfe2 hext1.1).trans hfe3 (hext1.trans hext2).1,
                                   (hext1.trans hext2).trans hext3, hrv, hs3⟩
            | simInt _ | simBool _ | simUnit => cases hev
      | eCallCloBoxedOnly _ _ =>
        simp only [exprElideSafe] at hsafe; cases hsafe
      | eCallDirect fid args =>
        simp only [exprElideSafe] at hsafe
        simp only [exprMakeSitesWF] at hms
        simp only [evalExpr] at hev ⊢
        cases ha1 : evalExprList .boxed prog k env1 this1 h1 args with
        | err _ => rw [ha1] at hev; cases hev
        | ok r1 =>
          obtain ⟨avals1, ha1h⟩ := r1; rw [ha1] at hev; dsimp only at hev
          obtain ⟨ρ1, avals2, ha2h, ha2, hfe1, hext1, havals, hs1⟩ :=
            ihL ρ env1 env2 this1 this2 h1 h2 args avals1 ha1h hsafe hms henv hthis hs ha1
          rw [ha2]; dsimp only
          have hlenArgs : avals1.length = avals2.length := havals.length_eq
          cases hgf : prog.getFunc? fid with
          | none => rw [hgf] at hev; cases hev
          | some fn =>
            rw [hgf] at hev; dsimp only at hev ⊢
            rw [← hlenArgs]
            cases hAr : (fn.params.length != avals1.length) with
            | true => rw [hAr] at hev; cases hev
            | false =>
              rw [hAr] at hev; simp only [Bool.false_eq_true, ↓reduceIte] at hev ⊢
              have ⟨hfbSafe, hfbMs⟩ := hprog.2.2 fid fn hgf
              obtain ⟨ρ2, rv2, hr2h, hr2, hfe2, hext2, hrv, hs2⟩ :=
                ihE ρ1 (Env.bindMany fn.params avals1 []) (Env.bindMany fn.params avals2 [])
                  none none ha1h ha2h fn.body v1 h1' hfbSafe hfbMs
                  (EnvSim.bindMany havals (EnvSim.empty prog ρ1 ha1h)) trivial hs1 hev
              exact ⟨ρ2, rv2, hr2h, hr2,
                     hfe1.trans hfe2 hext1.1, hext1.trans hext2, hrv, hs2⟩
    · intro ρ env1 env2 this1 this2 h1 h2 es vs1 h1' hsafe hms henv hthis hs hev
      cases es with
      | nil =>
        simp only [evalExprList] at hev ⊢; cases hev
        exact ⟨ρ, [], h2, rfl, FreshExtend.refl ρ _, HeapExtendsElided.refl _, .nil, hs⟩
      | cons e rest =>
        simp only [exprElideSafeList, Bool.and_eq_true] at hsafe
        simp only [exprMakeSitesWFList, Bool.and_eq_true] at hms
        simp only [evalExprList] at hev ⊢
        cases he1 : evalExpr .boxed prog k env1 this1 h1 e with
        | err _ => rw [he1] at hev; cases hev
        | ok r1 =>
          obtain ⟨v1, he1h⟩ := r1; rw [he1] at hev; dsimp only at hev
          obtain ⟨ρ1, v2, he2h, he2, hfe1, hext1, hv, hs1⟩ :=
            ihE ρ env1 env2 this1 this2 h1 h2 e v1 he1h hsafe.1 hms.1 henv hthis hs he1
          rw [he2]; dsimp only
          cases hr1 : evalExprList .boxed prog k env1 this1 he1h rest with
          | err _ => rw [hr1] at hev; cases hev
          | ok r2 =>
            obtain ⟨vs1', hr1h⟩ := r2; rw [hr1] at hev; dsimp only at hev
            obtain ⟨ρ2, vs2', hr2h, hr2, hfe2, hext2, hvs, hs2⟩ :=
              ihL ρ1 env1 env2 this1 this2 he1h he2h rest vs1' hr1h hsafe.2 hms.2
                (henv.mono hfe1 hext1) (hthis.mono hfe1 hext1) hs1 hr1
            cases hev
            rw [hr2]; dsimp only
            exact ⟨ρ2, v2 :: vs2', hr2h, rfl,
                   hfe1.trans hfe2 hext1.1, hext1.trans hext2,
                   .cons (hv.mono hfe2 hext2) hvs, hs2⟩

/-- **End-to-End Whole-Program Soundness & RC Balance Theorem**:
    For any well-formed program `prog.wfElide`, whenever baseline boxed-closure execution
    succeeds with `(v1, h1')`:
    1. Zero-capture-elided execution succeeds with `(v2, h2')`.
    2. Both final heaps satisfy exact Perceus RC conservation (`rc + drops = 1 + dups`,
       `live ↔ rc > 0`).
    3. Every observable scalar result (`vInt`, `vBool`, `vUnit`) is bit-identical (`v2 = v1`).
    4. Closure heap allocations and closure RC operations are monotonically reduced
       (`h2'.cloAllocs ≤ h1'.cloAllocs`, `h2'.cloRcOps ≤ h1'.cloRcOps`).
    5. Every mapped `.kData` object maintains identical payload, refcount, and liveness. -/
theorem zeroCaptureClosureElide_sound {prog : Program} (hprog : prog.wfElide) {fuel : Nat}
    {v1 : Val} {h1' : Heap}
    (hev1 : evalProgram .boxed prog fuel = .ok (v1, h1')) :
    ∃ ρ' v2 h2',
      evalProgram .elided prog fuel = .ok (v2, h2') ∧
      h1'.wf ∧ h2'.wf ∧
      (v1.isScalar = true → v2 = v1) ∧
      h2'.objs.length ≤ h1'.objs.length ∧
      h2'.cloAllocs ≤ h1'.cloAllocs ∧
      h2'.cloRcOps ≤ h1'.cloRcOps ∧
      HeapSim prog ρ' h1' h2' := by
  unfold evalProgram at hev1 ⊢
  obtain ⟨ρ', v2, h2', hev2, _, _, hvsim, hs'⟩ :=
    (evalExpr_and_list_zeroCapture_elide_sim prog hprog fuel).1
      AddrMap.empty [] [] none none Heap.empty Heap.empty prog.entry v1 h1'
      hprog.1 hprog.2.1 (EnvSim.empty prog AddrMap.empty Heap.empty) trivial
      (HeapSim.empty prog) hev1
  have hwf1 := evalExpr_preserves_wf Heap.empty_wf hev1
  have hwf2 := evalExpr_preserves_wf Heap.empty_wf hev2
  exact ⟨ρ', v2, h2', hev2, hwf1, hwf2,
         fun hsc => (hvsim.scalar_eq hsc).symm,
         hs'.lenLe, hs'.cloAllocsLe, hs'.cloRcOpsLe, hs'⟩

/-! ### Part 5B: Exact Allocation & RC-Operation Savings Theorems -/

/-- **Exact Single-Instantiation Zero-Allocation & Zero-RC Theorem**:
    Instantiating an eligible zero-capture lambda in `.elided` mode performs 0 heap
    allocations and 0 RC ops (returning the exact same heap `h`), while `.boxed` mode
    allocates 1 `.kClosure` object (`cloAllocs + 1`). -/
theorem zeroCapture_make_zero_alloc_zero_rc {prog : Program} {fid : FuncId} {f : FuncDef}
    (hgf : prog.getFunc? fid = some f) (hcan : canElideClosure f = true)
    (fuel : Nat) (env : Env) (thisOpt : Option Val) (h : Heap) :
    evalExpr .elided prog (fuel + 1) env thisOpt h (.eMakeClosure fid [] false .directElidable) =
      .ok (.vFnPtr fid, h) ∧
    evalExpr .boxed prog (fuel + 1) env thisOpt h (.eMakeClosure fid [] false .directElidable) =
      .ok (.vPtr (h.allocClosure fid none).1, (h.allocClosure fid none).2) ∧
    (h.allocClosure fid none).2.cloAllocs = h.cloAllocs + 1 := by
  refine ⟨?_, ?_, rfl⟩
  · simp [evalExpr, hgf, hcan]
  · simp [evalExpr, hgf]

/-- Helper expression: `k` sequential instantiations and drops of zero-capture closure `fid`. -/
def repeatMakeDrop (fid : FuncId) : Nat → Expr
  | 0 => .eUnit
  | n + 1 =>
    .eLet 0 (.eMakeClosure fid [] false .directElidable)
      (.eDrop (.eVar 0) (repeatMakeDrop fid n))

/-- Exact `.elided` zero-overhead execution of `repeatMakeDrop fid k`: heap is literally unchanged! -/
theorem zeroCapture_repeatMakeDrop_elided_noop {prog : Program} {fid : FuncId} {f : FuncDef}
    (hgf : prog.getFunc? fid = some f) (hcan : canElideClosure f = true) :
    ∀ k env thisOpt h,
      evalExpr .elided prog (2 * k + 1) env thisOpt h (repeatMakeDrop fid k) = .ok (.vUnit, h) := by
  intro k
  induction k with
  | zero => intro env thisOpt h; rfl
  | succ n ih =>
    intro env thisOpt h
    have hfuel : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by omega
    rw [hfuel]
    simp only [repeatMakeDrop, evalExpr, hgf, hcan, beq_self_eq_true, Bool.and_self, ↓reduceIte,
               Env.lookup_bind_same, Heap.rcDropVal]
    exact ih (Env.bind env 0 (.vFnPtr fid)) thisOpt h

/-- Exact `.boxed` overhead of `repeatMakeDrop fid k`: allocates exactly `k` closures and performs
    exactly `k` closure RC drops! -/
theorem zeroCapture_repeatMakeDrop_boxed_cost {prog : Program} {fid : FuncId} {f : FuncDef}
    (hgf : prog.getFunc? fid = some f) :
    ∀ k env thisOpt h,
      ∃ h',
        evalExpr .boxed prog (2 * k + 1) env thisOpt h (repeatMakeDrop fid k) = .ok (.vUnit, h') ∧
        h'.cloAllocs = h.cloAllocs + k ∧
        h'.cloRcOps = h.cloRcOps + k := by
  intro k
  induction k with
  | zero =>
    intro env thisOpt h
    exact ⟨h, rfl, by omega, by omega⟩
  | succ n ih =>
    intro env thisOpt h
    have hfuel : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by omega
    rw [hfuel]
    have hgetNew := Heap.get?_allocClosure_same h fid none
    have hdropEq :
        (h.allocClosure fid none).2.rcDropVal (.vPtr (h.allocClosure fid none).1) =
        (h.allocClosure fid none).2.rcDropRaw (h.allocClosure fid none).1 := by
      simp only [Heap.rcDropVal, Heap.allocClosure] at hgetNew ⊢
      rw [hgetNew]; rfl
    have hca :
        ((h.allocClosure fid none).2.rcDropVal (.vPtr (h.allocClosure fid none).1)).cloAllocs =
        h.cloAllocs + 1 := by
      rw [hdropEq]
      simp only [Heap.rcDropRaw, Heap.allocClosure] at hgetNew ⊢
      rw [hgetNew]; rfl
    have hcr :
        ((h.allocClosure fid none).2.rcDropVal (.vPtr (h.allocClosure fid none).1)).cloRcOps =
        h.cloRcOps + 1 := by
      rw [hdropEq]
      simp only [Heap.rcDropRaw, Heap.allocClosure] at hgetNew ⊢
      rw [hgetNew]
      rfl
    obtain ⟨h', hev', hca', hcr'⟩ :=
      ih (Env.bind env 0 (.vPtr (h.allocClosure fid none).1)) thisOpt
         ((h.allocClosure fid none).2.rcDropVal (.vPtr (h.allocClosure fid none).1))
    refine ⟨h', ?_, by omega, by omega⟩
    have hModeFalse : (LowerMode.boxed == LowerMode.elided) = false := rfl
    simp only [repeatMakeDrop, evalExpr, hgf, hModeFalse, Bool.false_and, Bool.false_eq_true,
               ↓reduceIte, List.isEmpty_nil, Bool.not_false, Bool.and_self, Env.lookup_bind_same]
    exact hev'

/-- **Exact `k`-Iteration Allocation & RC-Drop Savings Theorem**:
    Instantiating and dropping an eligible zero-capture closure `k` times saves
    EXACTLY `k` heap allocations and EXACTLY `k` closure RC drops, while returning
    identical `.vUnit` and keeping the elided heap completely unchanged! -/
theorem zeroCapture_k_instantiations_exact_savings {prog : Program} {fid : FuncId} {f : FuncDef}
    (hgf : prog.getFunc? fid = some f) (hcan : canElideClosure f = true) :
    ∀ k env thisOpt h1 h2,
      h1.cloAllocs = h2.cloAllocs →
      h1.cloRcOps = h2.cloRcOps →
      ∃ h1',
        evalExpr .boxed prog (2 * k + 1) env thisOpt h1 (repeatMakeDrop fid k) = .ok (.vUnit, h1') ∧
        evalExpr .elided prog (2 * k + 1) env thisOpt h2 (repeatMakeDrop fid k) = .ok (.vUnit, h2) ∧
        h1'.cloAllocs = h2.cloAllocs + k ∧
        h1'.cloRcOps = h2.cloRcOps + k := by
  intro k env thisOpt h1 h2 ha hr
  obtain ⟨h1', hbox, hca, hcr⟩ := zeroCapture_repeatMakeDrop_boxed_cost hgf k env thisOpt h1
  have hel := zeroCapture_repeatMakeDrop_elided_noop hgf hcan k env thisOpt h2
  exact ⟨h1', hbox, hel, by omega, by omega⟩

/-! ### Part 5C: Contiguous Local-Function Run Partitioning (`order_local_fn_run`) -/

/-- A local function declaration item in a contiguous run (mirrors `order_local_fn_run`
    in `zed/selfhost/stage1_driver/lower_closure.zed`). -/
structure LocalFnItem where
  stmtId : Nat
  isZeroCap : Bool
  deriving DecidableEq, Repr

/-- Stable partition placing zero-capture local functions (`isZeroCap = true`) before
    capturing local functions (`isZeroCap = false`) in a contiguous run. -/
def orderLocalFnRun (items : List LocalFnItem) : List LocalFnItem :=
  items.filter (fun x => x.isZeroCap) ++ items.filter (fun x => !x.isZeroCap)

theorem orderLocalFnRun_mem_iff (items : List LocalFnItem) (x : LocalFnItem) :
    x ∈ orderLocalFnRun items ↔ x ∈ items := by
  unfold orderLocalFnRun
  simp only [List.mem_append, List.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    cases hz : x.isZeroCap with
    | true => exact Or.inl ⟨h, rfl⟩
    | false => exact Or.inr ⟨h, rfl⟩

theorem orderLocalFnRun_length (items : List LocalFnItem) :
    (orderLocalFnRun items).length = items.length := by
  unfold orderLocalFnRun
  rw [List.length_append]
  induction items with
  | nil => rfl
  | cons a rest ih =>
    cases hz : a.isZeroCap with
    | true => simp [hz]; omega
    | false => simp [hz]; omega

/-- Partition ordering guarantee: no capturing local function precedes a zero-capture
    local function in `orderLocalFnRun items`. -/
theorem orderLocalFnRun_zeroCap_before_capturing (items : List LocalFnItem)
    {i j : Nat} (hi : i < (orderLocalFnRun items).length)
    (hj : j < (orderLocalFnRun items).length) (hij : i < j)
    (hCap : (orderLocalFnRun items)[i].isZeroCap = false) :
    (orderLocalFnRun items)[j].isZeroCap = false := by
  unfold orderLocalFnRun at hi hj hCap ⊢
  let lo := items.filter (fun x => x.isZeroCap)
  let hiL := items.filter (fun x => !x.isZeroCap)
  change (lo ++ hiL)[j].isZeroCap = false
  change (lo ++ hiL)[i].isZeroCap = false at hCap
  change j < (lo ++ hiL).length at hj
  have hge : lo.length ≤ i := by
    cases Nat.lt_or_ge i lo.length with
    | inr h => exact h
    | inl hlt' =>
      rw [List.getElem_append_left hlt'] at hCap
      have hmem : lo[i] ∈ lo := List.getElem_mem hlt'
      have htrue : lo[i].isZeroCap = true := (List.mem_filter.mp hmem).2
      rw [htrue] at hCap; cases hCap
  have hgeJ : lo.length ≤ j := Nat.le_trans hge (Nat.le_of_lt hij)
  have hjBound : j - lo.length < hiL.length := by rw [List.length_append] at hj; omega
  rw [List.getElem_append_right hgeJ]
  have hmemJ : hiL[j - lo.length]'hjBound ∈ hiL := List.getElem_mem hjBound
  have hnot := (List.mem_filter.mp hmemJ).2
  cases h : (hiL[j - lo.length]'hjBound).isZeroCap with
  | false => rfl
  | true => rw [h] at hnot; cases hnot

/-!
================================================================================
PART 6: NEGATIVE-CONTROL COUNTEREXAMPLE THEOREMS (STRICT GUARD NECESSITY)
================================================================================
Each theorem below constructs a concrete counterexample proving that dropping
or weakening ANY individual guard in `canElideClosure`, `exprElideSafe`, or
Perceus cascading RC drop breaks semantic equivalence, memory safety, or RC
balance.
-/

/-- Helper: an unsound evaluator that forcibly lowers a closure creation site to
    a bare `.vFnPtr fid` WITHOUT checking `canElideClosure`. Used in negative
    controls to witness exact semantic divergence when guards are omitted. -/
def forceElideCall (prog : Program) (fuel : Nat) (fid : FuncId) (args : List Expr)
    (env : Env) (thisOpt : Option Val) (h : Heap) : EvalRes (Val × Heap) :=
  match evalExprList .boxed prog fuel env thisOpt h args with
  | .err e => .err e
  | .ok (avals, h1) =>
    match prog.getFunc? fid with
    | none => .err (.unknownFunc fid)
    | some f =>
      if f.params.length != avals.length then .err .arityMismatch
      else evalExpr .boxed prog fuel (Env.bindMany f.params avals []) none h1 f.body

/-- **Negative Control 1 (`captures.isEmpty` is strictly necessary)**:
    For a capturing lambda `fun y => x + y` (`captures = [0]`, `params = [1]`),
    boxed evaluation under `x = 10`, `y = 5` returns `.ok (.vInt 15, ...)`, whereas
    forcibly lowering it to a bare `.vFnPtr` without an environment faults with
    `.err (.unboundVar 0)`. Therefore, eliding a non-zero-capture closure is unsound. -/
theorem neg_ctrl_nonzero_capture_elide_diverges :
    let f : FuncDef := {
      params := [1]
      captures := [0]
      usesThis := false
      abi := .directElidable
      body := .eAdd (.eVar 0) (.eVar 1)
    }
    let prog : Program := {
      funcs := [f]
      entry := .eLet 0 (.eInt 10)
                (.eCallClo (.eMakeClosure 0 [0] false .directElidable) [.eInt 5])
    }
    canElideClosure f = false ∧
    (∃ h1', evalProgram .boxed prog 10 = .ok (.vInt 15, h1')) ∧
    forceElideCall prog 10 0 [.eInt 5] [(0, .vInt 10)] none Heap.empty = .err (.unboundVar 0) := by
  refine ⟨by decide, ?_, by decide⟩
  refine ⟨(evalProgram .boxed
    { funcs := [{ params := [1], captures := [0], usesThis := false, abi := .directElidable,
                  body := .eAdd (.eVar 0) (.eVar 1) }],
      entry := .eLet 0 (.eInt 10)
                (.eCallClo (.eMakeClosure 0 [0] false .directElidable) [.eInt 5]) } 10 |> fun r =>
      match r with | .ok (_, h) => h | .err _ => Heap.empty), by decide⟩

/-- **Negative Control 2 (`freeVars f.body ⊆ f.params` is strictly necessary)**:
    Even if a function falsely claims `captures = []`, `usesThis = false`, and
    `abi = .directElidable`, if its body still references a hidden free variable
    `x = 99` (`99 ∉ params`), then `canElideClosure f = false` rejects it, and
    invoking it as a zero-capture `.vFnPtr` faults with `.err (.unboundVar 99)`
    despite `x = 99` being bound in the enclosing environment. -/
theorem neg_ctrl_hidden_free_var_in_body_diverges :
    let fBad : FuncDef := {
      params := [1]
      captures := []
      usesThis := false
      abi := .directElidable
      body := .eAdd (.eVar 99) (.eVar 1)
    }
    let prog : Program := {
      funcs := [fBad]
      entry := .eLet 99 (.eInt 40)
                (.eCallClo (.eMakeClosure 0 [] false .directElidable) [.eInt 2])
    }
    canElideClosure fBad = false ∧
    evalExpr .boxed prog 10 [(99, .vInt 40), (1, .vInt 2)] none Heap.empty fBad.body =
      .ok (.vInt 42, Heap.empty) ∧
    forceElideCall prog 10 0 [.eInt 2] [(99, .vInt 40)] none Heap.empty =
      .err (.unboundVar 99) := by
  decide

/-- **Negative Control 3 (`usesThis = false` and `exprUsesThis body = false` are strictly necessary)**:
    A method closure with `captures = []` that references `this` (`eThis`) succeeds
    under `.boxed` mode with `this = some (.vInt 42)` and returns `.vInt 42`,
    whereas forcibly eliding it to a bare `.vFnPtr` drops `this` and faults with
    `.err .missingThis`. -/
theorem neg_ctrl_this_capture_elide_diverges :
    let fThis : FuncDef := {
      params := []
      captures := []
      usesThis := true
      abi := .directElidable
      body := .eThis
    }
    let prog : Program := {
      funcs := [fThis]
      entry := .eCallClo (.eMakeClosure 0 [] true .directElidable) []
    }
    canElideClosure fThis = false ∧
    (∃ h1', evalExpr .boxed prog 10 [] (some (.vInt 42)) Heap.empty prog.entry =
      .ok (.vInt 42, h1')) ∧
    forceElideCall prog 10 0 [] [] (some (.vInt 42)) Heap.empty = .err .missingThis := by
  refine ⟨by decide, ?_, by decide⟩
  refine ⟨(evalExpr .boxed
    { funcs := [{ params := [], captures := [], usesThis := true, abi := .directElidable,
                  body := .eThis }],
      entry := .eCallClo (.eMakeClosure 0 [] true .directElidable) [] }
    10 [] (some (.vInt 42)) Heap.empty
    (.eCallClo (.eMakeClosure 0 [] true .directElidable) []) |> fun r =>
      match r with | .ok (_, h) => h | .err _ => Heap.empty), by decide⟩

/-- **Negative Control 4 (`exprElideSafe` forbidding `ePtrEq` is strictly necessary)**:
    Comparing two fresh instantiations of the SAME zero-capture closure with raw
    pointer equality (`ePtrEq`) yields `.vBool false` under `.boxed` (two distinct
    heap addresses `0 ≠ 1`), but yields `.vBool true` under `.elided` (both lower
    to the identical function pointer `.vFnPtr 0`). Thus `exprElideSafe` MUST
    reject `ePtrEq` on elidable closures. -/
theorem neg_ctrl_closure_ptr_identity_diverges :
    let fZero : FuncDef := {
      params := [0]
      captures := []
      usesThis := false
      abi := .directElidable
      body := .eVar 0
    }
    let prog : Program := {
      funcs := [fZero]
      entry := .ePtrEq
                (.eMakeClosure 0 [] false .directElidable)
                (.eMakeClosure 0 [] false .directElidable)
    }
    canElideClosure fZero = true ∧
    exprElideSafe prog.entry = false ∧
    (∃ h1', evalProgram .boxed prog 10 = .ok (.vBool false, h1')) ∧
    evalProgram .elided prog 10 = .ok (.vBool true, Heap.empty) := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  refine ⟨(evalProgram .boxed
    { funcs := [{ params := [0], captures := [], usesThis := false, abi := .directElidable,
                  body := .eVar 0 }],
      entry := .ePtrEq
                (.eMakeClosure 0 [] false .directElidable)
                (.eMakeClosure 0 [] false .directElidable) } 10 |> fun r =>
      match r with | .ok (_, h) => h | .err _ => Heap.empty), by decide⟩

/-- **Negative Control 5 (`abi == .directElidable` and `eCallCloBoxedOnly` guard are strictly necessary)**:
    When a zero-capture closure escapes to a strict boxed-pair consumer (`eCallCloBoxedOnly`,
    modeling FFI or uniform boxed indirect-call ABI), `.boxed` succeeds with `.vInt 7`,
    whereas `.elided` faults with `.err .abiMismatch`. -/
theorem neg_ctrl_escaping_boxed_abi_faults :
    let fZero : FuncDef := {
      params := [0]
      captures := []
      usesThis := false
      abi := .directElidable
      body := .eAdd (.eVar 0) (.eInt 1)
    }
    let prog : Program := {
      funcs := [fZero]
      entry := .eCallCloBoxedOnly (.eMakeClosure 0 [] false .directElidable) [.eInt 6]
    }
    exprElideSafe prog.entry = false ∧
    (∃ h1', evalProgram .boxed prog 10 = .ok (.vInt 7, h1')) ∧
    evalProgram .elided prog 10 = .err .abiMismatch := by
  refine ⟨by decide, ?_, by decide⟩
  refine ⟨(evalProgram .boxed
    { funcs := [{ params := [0], captures := [], usesThis := false, abi := .directElidable,
                  body := .eAdd (.eVar 0) (.eInt 1) }],
      entry := .eCallCloBoxedOnly (.eMakeClosure 0 [] false .directElidable) [.eInt 6] } 10 |> fun r =>
      match r with | .ok (_, h) => h | .err _ => Heap.empty), by decide⟩

/-- **Negative Control 6 (Perceus cascading drop is strictly necessary for capturing closures)**:
    Allocate a `.kData` object at `aData = 0` (`rc = 1`), capture it into a `.kEnv` at `aEnv = 1`
    (dupping `aData` to `rc = 2`) and wrap in a `.kClosure` at `aClo = 2`.
    - Dropping `aClo` with full Perceus `rcDropVal` cascades to `aEnv` (`live = false`) and
      decrements `aData` back to `rc = 1` (unique, CoW-ready).
    - Dropping `aClo` with shallow `rcDropRaw` (omitting cascade) leaks `aData` at `rc = 2`
      and leaves `aEnv` live (`rc = 1`). -/
theorem neg_ctrl_capturing_env_rc_leak_without_cascade :
    let (aData, h1) := Heap.empty.allocData 100
    let h2 := h1.rcDupVal (.vPtr aData)
    let (aEnv, h3) := h2.allocEnv [.vPtr aData]
    let (aClo, h4) := h3.allocClosure 0 (some aEnv)
    let hCascade := h4.rcDropVal (.vPtr aClo)
    let hShallow := h4.rcDropRaw aClo
    (hCascade.get? aData).map HeapObj.rc = some 1 ∧
    (hCascade.get? aEnv).map HeapObj.live = some false ∧
    (hShallow.get? aData).map HeapObj.rc = some 2 ∧
    (hShallow.get? aEnv).map HeapObj.live = some true := by
  decide

/-- **Negative Control 7 (RC balance is strictly necessary — unbalanced extra drop causes UAF)**:
    Dropping a live boxed closure once reduces its refcount from `1` to `0` (`live = false`),
    causing a subsequent `eCallClo` on the dangling pointer to fault with `.err (.useAfterFree 0)`. -/
theorem neg_ctrl_unbalanced_extra_drop_uaf :
    let fZero : FuncDef := {
      params := []
      captures := []
      usesThis := false
      abi := .uniformBoxed
      body := .eInt 77
    }
    let prog : Program := {
      funcs := [fZero]
      entry := .eLet 0 (.eMakeClosure 0 [] false .uniformBoxed)
                (.eDrop (.eVar 0) (.eCallClo (.eVar 0) []))
    }
    evalProgram .boxed prog 10 = .err (.useAfterFree 0) := by
  decide

/-!
================================================================================
PART 7: KERNEL-CHECKED EXECUTABLE WITNESSES (`decide`) & ZERO-TRUST AUDIT
================================================================================
All 4 witnesses below are evaluated directly inside the Lean 4 kernel by `decide`
(zero external FFI, zero unverified computation), confirming exact behavioral
equivalence and concrete closure-allocation savings on realistic programs.
-/

/-- **Witness 1 (Direct Zero-Capture Lambda Call)**:
    `let f = fun x => x + 1 in f(41)` returns `.vInt 42` in both `.boxed` and
    `.elided`, while `.elided` reduces `cloAllocs` from `1` to `0`. -/
theorem witness_zero_capture_direct_call_equiv :
    let fInc : FuncDef := {
      params := [0]
      captures := []
      usesThis := false
      abi := .directElidable
      body := .eAdd (.eVar 0) (.eInt 1)
    }
    let prog : Program := {
      funcs := [fInc]
      entry := .eLet 1 (.eMakeClosure 0 [] false .directElidable)
                 (.eCallClo (.eVar 1) [.eInt 41])
    }
    canElideClosure fInc = true ∧
    exprElideSafe prog.entry = true ∧
    exprMakeSitesWF prog prog.entry = true ∧
    (match evalProgram .boxed prog 12, evalProgram .elided prog 12 with
     | .ok (.vInt v1, h1), .ok (.vInt v2, h2) =>
       (v1 == 42) && (v2 == 42) && (h1.cloAllocs == 1) && (h2.cloAllocs == 0)
     | _, _ => false) = true := by
  decide

/-- **Witness 2 (Higher-Order Function Receiving Zero-Capture Callback)**:
    `apply2(f, x) = f(f(x))` invoked with zero-capture `add3(n) = n + 3` and `x = 10`
    returns `.vInt 16` in both modes, saving the callback's heap closure allocation
    (`h1.cloAllocs = 1`, `h2.cloAllocs = 0`). -/
theorem witness_higher_order_zero_capture_equiv :
    let fAdd3 : FuncDef := {
      params := [0]
      captures := []
      usesThis := false
      abi := .directElidable
      body := .eAdd (.eVar 0) (.eInt 3)
    }
    let fApply2 : FuncDef := {
      params := [1, 2]
      captures := []
      usesThis := false
      abi := .directElidable
      body := .eCallClo (.eVar 1) [.eCallClo (.eVar 1) [.eVar 2]]
    }
    let prog : Program := {
      funcs := [fAdd3, fApply2]
      entry := .eCallDirect 1 [.eMakeClosure 0 [] false .directElidable, .eInt 10]
    }
    canElideClosure fAdd3 = true ∧
    canElideClosure fApply2 = true ∧
    (match evalProgram .boxed prog 16, evalProgram .elided prog 16 with
     | .ok (.vInt v1, h1), .ok (.vInt v2, h2) =>
       (v1 == 16) && (v2 == 16) && (h1.cloAllocs == 1) && (h2.cloAllocs == 0)
     | _, _ => false) = true := by
  decide

/-- **Witness 3 (Mixed Capturing Closure + CoW Data + Zero-Capture Helper)**:
    Allocates a `.kData` cell (`10`), creates a capturing closure that reads it,
    creates a zero-capture helper `double(x) = x + x`, calls both, drops the
    capturing closure (cascading RC back to `1`), performs an in-place CoW write
    (`50`), and reads back `50 + 20 = 70`. Both modes return `.vInt 70`, while
    `.elided` saves the zero-capture closure allocation and its closure RC drop. -/
theorem witness_mixed_capturing_and_zero_capture_cow :
    let fCapRead : FuncDef := {
      params := []
      captures := [0]
      usesThis := false
      abi := .directElidable
      body := .eReadData (.eVar 0)
    }
    let fDouble : FuncDef := {
      params := [1]
      captures := []
      usesThis := false
      abi := .directElidable
      body := .eAdd (.eVar 1) (.eVar 1)
    }
    let prog : Program := {
      funcs := [fCapRead, fDouble]
      entry :=
        .eLet 0 (.eAllocData (.eInt 10))
          (.eLet 2 (.eMakeClosure 0 [0] false .directElidable)
            (.eLet 3 (.eMakeClosure 1 [] false .directElidable)
              (.eLet 4 (.eCallClo (.eVar 3) [.eCallClo (.eVar 2) []])
                (.eDrop (.eVar 2)
                  (.eDrop (.eVar 3)
                    (.eLet 5 (.eCowWrite (.eVar 0) (.eInt 50))
                      (.eAdd (.eReadData (.eVar 5)) (.eVar 4))))))))
    }
    canElideClosure fCapRead = false ∧
    canElideClosure fDouble = true ∧
    (match evalProgram .boxed prog 20, evalProgram .elided prog 20 with
     | .ok (.vInt v1, h1), .ok (.vInt v2, h2) =>
       (v1 == 70) && (v2 == 70) && (h2.cloAllocs < h1.cloAllocs) && (h2.cloRcOps < h1.cloRcOps)
     | _, _ => false) = true := by
  decide

/-- **Witness 4 (Nested Zero-Capture Lambda Inside Capturing Outer Closure)**:
    Outer capturing closure `outer(y)` captures `k = 5`, constructs an inner
    zero-capture lambda `inner(z) = z + 10`, calls `inner(y)` and adds `k`.
    With `y = 7`, returns `22` in both modes while eliminating the inner
    zero-capture closure allocation (`h1.cloAllocs = 3`, `h2.cloAllocs = 2`). -/
theorem witness_nested_zero_capture_inside_capturing :
    let fInner : FuncDef := {
      params := [2]
      captures := []
      usesThis := false
      abi := .directElidable
      body := .eAdd (.eVar 2) (.eInt 10)
    }
    let fOuter : FuncDef := {
      params := [1]
      captures := [0]
      usesThis := false
      abi := .directElidable
      body :=
        .eLet 3 (.eMakeClosure 0 [] false .directElidable)
          (.eAdd (.eVar 0) (.eCallClo (.eVar 3) [.eVar 1]))
    }
    let prog : Program := {
      funcs := [fInner, fOuter]
      entry :=
        .eLet 0 (.eInt 5)
          (.eLet 4 (.eMakeClosure 1 [0] false .directElidable)
            (.eCallClo (.eVar 4) [.eInt 7]))
    }
    canElideClosure fInner = true ∧
    canElideClosure fOuter = false ∧
    (match evalProgram .boxed prog 20, evalProgram .elided prog 20 with
     | .ok (.vInt v1, h1), .ok (.vInt v2, h2) =>
       (v1 == 22) && (v2 == 22) && (h1.cloAllocs == 3) && (h2.cloAllocs == 2)
     | _, _ => false) = true := by
  decide

/-!
### Zero-Trust Kernel Audit (`#print axioms`)
Verify that every main soundness, RC-conservation, allocation-savings,
partitioning, negative-control, and witness theorem depends strictly on
standard Lean 4 foundations (`propext`, `Classical.choice`, `Quot.sound`)
with ZERO extra declarations or unverified shortcuts.
-/

/--
info: 'ZedVerify.ZeroCaptureClosureElideSound.evalExpr_preserves_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms evalExpr_preserves_wf

/--
info: 'ZedVerify.ZeroCaptureClosureElideSound.zeroCapture_env_irrelevant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms zeroCapture_env_irrelevant

/--
info: 'ZedVerify.ZeroCaptureClosureElideSound.zeroCaptureClosureElide_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms zeroCaptureClosureElide_sound

/--
info: 'ZedVerify.ZeroCaptureClosureElideSound.zeroCapture_k_instantiations_exact_savings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms zeroCapture_k_instantiations_exact_savings

/--
info: 'ZedVerify.ZeroCaptureClosureElideSound.orderLocalFnRun_zeroCap_before_capturing' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in #print axioms orderLocalFnRun_zeroCap_before_capturing

/--
info: 'ZedVerify.ZeroCaptureClosureElideSound.neg_ctrl_nonzero_capture_elide_diverges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms neg_ctrl_nonzero_capture_elide_diverges

/--
info: 'ZedVerify.ZeroCaptureClosureElideSound.neg_ctrl_closure_ptr_identity_diverges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms neg_ctrl_closure_ptr_identity_diverges

/--
info: 'ZedVerify.ZeroCaptureClosureElideSound.witness_zero_capture_direct_call_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms witness_zero_capture_direct_call_equiv

/--
info: 'ZedVerify.ZeroCaptureClosureElideSound.witness_mixed_capturing_and_zero_capture_cow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms witness_mixed_capturing_and_zero_capture_cow

end ZedVerify.ZeroCaptureClosureElideSound
