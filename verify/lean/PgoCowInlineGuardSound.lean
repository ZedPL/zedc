/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  PGO COW Inline Guard (`verify/lean/PgoCowInlineGuardSound.lean`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/PgoCowInlineGuardSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) establishing that:

    Refusing to inline callees with `≥ 2` COW array-mutating calls (`push`/`set`)
    into callers holding live array-bearing structs prevents extra Perceus `rc_dup`
    edges and preserves unique-owner `O(1)` in-place `push`/`set` execution.

  Structure:
    Part 1 — Type Layouts, Recursive Array-Bearing Structs, Perceus Heap & Cost Algebra
    Part 2 — Concrete COW `push`/`set` Semantics, `rc_dup`/`rc_drop`, and `O(1)` vs `O(n)` Theorems
    Part 3 — Callee IR, Caller Liveness of Array-Bearing Structs & PGO COW Inline Guard
    Part 4 — Out-of-Line vs. Inlined Execution Semantics under Perceus RC Insertion
    Part 5 — End-to-End Soundness: Zero Extra Dup Edges, Unique-Owner `O(1)` Preservation,
             Functional Value Equivalence, and Multi-Iteration Loop Bounds
    Part 6 — Concrete Executable/Decidable Negative-Control Counterexamples (`¬ ...`)
    Part 7 — Kernel-Checked Executable Boundary Witnesses (`decide`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/PgoCowInlineGuardSound.lean
-/

namespace ZedVerify.PgoCowInlineGuardSound

/-! ============================================================================
    Part 1: Type Layouts, Recursive Array-Bearing Structs, Perceus Heap & Cost Algebra
    ============================================================================ -/

/-- Value types relevant to Perceus ownership and COW array alias analysis.
    Structs may nest arbitrarily via `.structTy fields`. -/
inductive ValType where
  | scalar
  | arr
  | structTy (fields : List ValType)

mutual
  /-- Returns `true` iff `ty` is an array type or recursively contains an array field. -/
  def ValType.containsArr : ValType → Bool
    | .scalar => false
    | .arr => true
    | .structTy fields => ValType.listContainsArr fields

  /-- Helper over struct field lists for kernel-reducible structural recursion. -/
  def ValType.listContainsArr : List ValType → Bool
    | [] => false
    | f :: fs => ValType.containsArr f || ValType.listContainsArr fs
end

/-- Returns `true` iff `ty` is a direct array type `.arr`. -/
def ValType.isArr : ValType → Bool
  | .arr => true
  | _ => false

/-- Returns `true` iff `ty` is a struct type (as opposed to a bare scalar or bare array). -/
def ValType.isStruct : ValType → Bool
  | .structTy _ => true
  | _ => false

/-- Returns `true` iff `ty` is an array-bearing struct (a struct recursively containing an array). -/
def ValType.isArrBearingStruct (ty : ValType) : Bool :=
  ty.isStruct && ty.containsArr

theorem ValType.containsArr_scalar : ValType.containsArr .scalar = false := rfl
theorem ValType.containsArr_arr : ValType.containsArr .arr = true := rfl
theorem ValType.isArrBearingStruct_scalar : ValType.isArrBearingStruct .scalar = false := rfl
theorem ValType.isArrBearingStruct_arr : ValType.isArrBearingStruct .arr = false := rfl
theorem ValType.listContainsArr_nil : ValType.listContainsArr [] = false := rfl
theorem ValType.listContainsArr_cons (f : ValType) (fs : List ValType) :
    ValType.listContainsArr (f :: fs) = (f.containsArr || ValType.listContainsArr fs) := rfl

theorem ValType.listContainsArr_eq_true_iff (fs : List ValType) :
    ValType.listContainsArr fs = true ↔ ∃ f ∈ fs, f.containsArr = true := by
  induction fs with
  | nil => simp [ValType.listContainsArr_nil]
  | cons x xs ih =>
    simp only [ValType.listContainsArr_cons, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · intro h
      cases h with
      | inl hx => exact ⟨x, Or.inl rfl, hx⟩
      | inr hxs =>
        rcases hxs with ⟨f, hmem, hf⟩
        exact ⟨f, Or.inr hmem, hf⟩
    · rintro ⟨f, hmem, hf⟩
      cases hmem with
      | inl heq => subst heq; exact Or.inl hf
      | inr hmem' => exact Or.inr ⟨f, hmem', hf⟩

theorem ValType.struct_containsArr_iff (fs : List ValType) :
    (ValType.structTy fs).containsArr = true ↔ ∃ f ∈ fs, f.containsArr = true := by
  simpa [ValType.containsArr] using ValType.listContainsArr_eq_true_iff fs

theorem ValType.isArrBearingStruct_struct_iff (fs : List ValType) :
    (ValType.structTy fs).isArrBearingStruct = true ↔ ∃ f ∈ fs, f.containsArr = true := by
  simp [ValType.isArrBearingStruct, ValType.isStruct, ValType.struct_containsArr_iff]

theorem ValType.isArrBearingStruct_of_mem {fs : List ValType} {f : ValType}
    (hmem : f ∈ fs) (harr : f.containsArr = true) :
    (ValType.structTy fs).isArrBearingStruct = true :=
  (ValType.isArrBearingStruct_struct_iff fs).mpr ⟨f, hmem, harr⟩

theorem ValType.isArrBearingStruct_nested {outer inner : List ValType}
    (hmem : ValType.structTy inner ∈ outer)
    (hinner : (ValType.structTy inner).containsArr = true) :
    (ValType.structTy outer).isArrBearingStruct = true :=
  ValType.isArrBearingStruct_of_mem hmem hinner

/-- Heap-allocated flat array object matching `S1Arr` in `rt_shim.c`. -/
structure ArrObj where
  rc : Nat
  elems : List Int
  cap : Nat
  deriving DecidableEq, Repr

/-- Live array-bearing struct value held in a caller frame, tracking the array IDs in its fields. -/
structure StructObj where
  arrFields : List Nat
  deriving DecidableEq, Repr

/-- Functional heap mapping array IDs to optional `ArrObj`s plus a monotonic allocator cursor. -/
structure ArrHeap where
  arrs : Nat → Option ArrObj
  nextArr : Nat

/-- Pointwise update on an array heap. -/
def ArrHeap.update (h : ArrHeap) (p : Nat) (v : Option ArrObj) : ArrHeap where
  arrs := fun q => if q = p then v else h.arrs q
  nextArr := h.nextArr

/-- Allocate a fresh array object at `h.nextArr` and advance `nextArr`. -/
def ArrHeap.alloc (h : ArrHeap) (obj : ArrObj) : ArrHeap where
  arrs := fun q => if q = h.nextArr then some obj else h.arrs q
  nextArr := h.nextArr + 1

/-- Effective reference count of array `p` (`0` if absent/freed). -/
def arrRcOf (h : ArrHeap) (p : Nat) : Nat :=
  match h.arrs p with
  | some obj => obj.rc
  | none => 0

theorem ArrHeap.update_eq (h : ArrHeap) (p : Nat) (v : Option ArrObj) :
    (h.update p v).arrs p = v := by simp [ArrHeap.update]

theorem ArrHeap.update_ne (h : ArrHeap) {p q : Nat} (v : Option ArrObj) (hne : q ≠ p) :
    (h.update p v).arrs q = h.arrs q := by simp [ArrHeap.update, hne]

theorem ArrHeap.alloc_eq (h : ArrHeap) (obj : ArrObj) :
    (h.alloc obj).arrs h.nextArr = some obj := by simp [ArrHeap.alloc]

theorem ArrHeap.alloc_ne (h : ArrHeap) (obj : ArrObj) {q : Nat} (hne : q ≠ h.nextArr) :
    (h.alloc obj).arrs q = h.arrs q := by simp [ArrHeap.alloc, hne]

theorem arrRcOf_update_some_eq (h : ArrHeap) (p : Nat) (obj : ArrObj) :
    arrRcOf (h.update p (some obj)) p = obj.rc := by simp [arrRcOf, ArrHeap.update]

theorem arrRcOf_update_none_eq (h : ArrHeap) (p : Nat) :
    arrRcOf (h.update p none) p = 0 := by simp [arrRcOf, ArrHeap.update]

theorem arrRcOf_update_ne (h : ArrHeap) {p q : Nat} (v : Option ArrObj) (hne : q ≠ p) :
    arrRcOf (h.update p v) q = arrRcOf h q := by simp [arrRcOf, ArrHeap.update, hne]

theorem arrRcOf_alloc_eq (h : ArrHeap) (obj : ArrObj) :
    arrRcOf (h.alloc obj) h.nextArr = obj.rc := by simp [arrRcOf, ArrHeap.alloc]

theorem arrRcOf_alloc_ne (h : ArrHeap) (obj : ArrObj) {q : Nat} (hne : q ≠ h.nextArr) :
    arrRcOf (h.alloc obj) q = arrRcOf h q := by simp [arrRcOf, ArrHeap.alloc, hne]

/-- Exact runtime cost telemetry for Perceus RC and COW array mutations. -/
structure CostMetrics where
  dupEdges : Nat
  cowInPlace : Nat
  cowClones : Nat
  copyWork : Nat
  deriving DecidableEq, Repr

/-- Zero cost identity. -/
def CostMetrics.zero : CostMetrics :=
  { dupEdges := 0, cowInPlace := 0, cowClones := 0, copyWork := 0 }

/-- Componentwise cost accumulation. -/
def CostMetrics.add (a b : CostMetrics) : CostMetrics where
  dupEdges := a.dupEdges + b.dupEdges
  cowInPlace := a.cowInPlace + b.cowInPlace
  cowClones := a.cowClones + b.cowClones
  copyWork := a.copyWork + b.copyWork

theorem CostMetrics.add_zero (a : CostMetrics) : a.add .zero = a := by
  cases a; simp [CostMetrics.add, CostMetrics.zero]

theorem CostMetrics.zero_add (a : CostMetrics) : CostMetrics.zero.add a = a := by
  cases a; simp [CostMetrics.add, CostMetrics.zero]

theorem CostMetrics.add_assoc (a b c : CostMetrics) :
    (a.add b).add c = a.add (b.add c) := by
  cases a; cases b; cases c; simp [CostMetrics.add, Nat.add_assoc]

/-- Environment of SSA array slots (`some p` holds an owned reference to array `p`). -/
abbrev SlotEnv := List (Option Nat)

/-- Look up slot `x` in `env`. -/
def slotGet : SlotEnv → Nat → Option Nat
  | [], _ => none
  | v :: _, 0 => v
  | _ :: xs, n + 1 => slotGet xs n

/-- Update slot `x` in `env` (no-op if out of bounds). -/
def slotSet : SlotEnv → Nat → Option Nat → SlotEnv
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | y :: xs, n + 1, v => y :: slotSet xs n v

/-- Indicator `1` iff `o = some p`, else `0`. -/
def optRef (o : Option Nat) (p : Nat) : Nat :=
  if o = some p then 1 else 0

/-- Count of references to array `p` in an SSA slot environment. -/
def envRefs : SlotEnv → Nat → Nat
  | [], _ => 0
  | o :: xs, p => optRef o p + envRefs xs p

/-- Count of occurrences of array `p` in a single list of array field IDs. -/
def fieldRefs : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, p => (if x = p then 1 else 0) + fieldRefs xs p

/-- Count of references to array `p` across all live caller structs. -/
def structListRefs : List StructObj → Nat → Nat
  | [], _ => 0
  | s :: ss, p => fieldRefs s.arrFields p + structListRefs ss p

theorem slotSet_length (env : SlotEnv) (idx : Nat) (v : Option Nat) :
    (slotSet env idx v).length = env.length := by
  induction env generalizing idx with
  | nil => rfl
  | cons x xs ih =>
    cases idx with
    | zero => rfl
    | succ k => simp [slotSet, ih]

theorem slotGet_slotSet_eq (env : SlotEnv) (idx : Nat) (v : Option Nat)
    (hlt : idx < env.length) :
    slotGet (slotSet env idx v) idx = v := by
  induction env generalizing idx with
  | nil => simp at hlt
  | cons x xs ih =>
    cases idx with
    | zero => rfl
    | succ k =>
      simp only [slotSet, slotGet]
      exact ih k (Nat.lt_of_succ_lt_succ hlt)

theorem slotGet_slotSet_ne (env : SlotEnv) {idx j : Nat} (v : Option Nat)
    (hne : j ≠ idx) :
    slotGet (slotSet env idx v) j = slotGet env j := by
  induction env generalizing idx j with
  | nil => rfl
  | cons x xs ih =>
    cases idx with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ k => rfl
    | succ m =>
      cases j with
      | zero => rfl
      | succ k =>
        simp only [slotSet, slotGet]
        exact ih (fun h => hne (congrArg Nat.succ h))

theorem envRefs_slotSet (env : SlotEnv) (idx : Nat) (v : Option Nat) (p : Nat)
    (hlt : idx < env.length) :
    envRefs (slotSet env idx v) p + optRef (slotGet env idx) p =
      envRefs env p + optRef v p := by
  induction env generalizing idx with
  | nil => simp at hlt
  | cons x xs ih =>
    cases idx with
    | zero => simp only [slotSet, slotGet, envRefs]; omega
    | succ k =>
      simp only [slotSet, slotGet, envRefs]
      have h := ih k (Nat.lt_of_succ_lt_succ hlt)
      omega

theorem envRefs_ge_optRef_slotGet (env : SlotEnv) (idx : Nat) (p : Nat) :
    optRef (slotGet env idx) p ≤ envRefs env p := by
  induction env generalizing idx with
  | nil => simp [slotGet, optRef, envRefs]
  | cons x xs ih =>
    cases idx with
    | zero => simp only [slotGet, envRefs]; omega
    | succ k =>
      simp only [slotGet, envRefs]
      have h := ih k
      omega

theorem envRefs_pos_of_slotGet {env : SlotEnv} {idx p : Nat}
    (h : slotGet env idx = some p) :
    1 ≤ envRefs env p := by
  have hle := envRefs_ge_optRef_slotGet env idx p
  rw [h] at hle
  simpa [optRef] using hle

/-- Concrete Perceus machine state combining array heap, SSA slot environment,
    live caller array-bearing structs, and exact cost metrics. -/
structure PerceusState where
  heap : ArrHeap
  env : SlotEnv
  liveStructs : List StructObj
  metrics : CostMetrics

/-- Total incoming Perceus references to array `p` from SSA slots and live structs. -/
def totalArrRefs (st : PerceusState) (p : Nat) : Nat :=
  envRefs st.env p + structListRefs st.liveStructs p

/-- Perceus heap and reference-counting well-formedness invariant. -/
structure WellFormed (st : PerceusState) : Prop where
  fresh : ∀ p, p ≥ st.heap.nextArr → st.heap.arrs p = none
  rcPos : ∀ p obj, st.heap.arrs p = some obj → obj.rc > 0
  rcExact : ∀ p, arrRcOf st.heap p = totalArrRefs st p
  capValid : ∀ p obj, st.heap.arrs p = some obj → obj.elems.length ≤ obj.cap

theorem WellFormed.arr_lt_nextArr {st : PerceusState} (hwf : WellFormed st)
    {p : Nat} {obj : ArrObj} (h : st.heap.arrs p = some obj) :
    p < st.heap.nextArr := by
  match Nat.lt_or_ge p st.heap.nextArr with
  | Or.inl hlt => exact hlt
  | Or.inr hge =>
    have hnone := hwf.fresh p hge
    rw [h] at hnone
    cases hnone

theorem WellFormed.totalArrRefs_nextArr_zero {st : PerceusState} (hwf : WellFormed st) :
    totalArrRefs st st.heap.nextArr = 0 := by
  have hrc := hwf.rcExact st.heap.nextArr
  have hnone := hwf.fresh st.heap.nextArr (Nat.le_refl _)
  simp [arrRcOf, hnone] at hrc
  exact hrc.symm

theorem WellFormed.slotGet_lt_len {env : SlotEnv} {idx p : Nat}
    (h : slotGet env idx = some p) :
    idx < env.length := by
  induction env generalizing idx with
  | nil => simp [slotGet] at h
  | cons x xs ih =>
    cases idx with
    | zero => simp
    | succ k =>
      simp only [List.length_cons]
      exact Nat.succ_lt_succ (ih h)

/-! ============================================================================
    Part 2: Concrete COW `push`/`set` Semantics, `rc_dup`/`rc_drop`, and O(1) vs O(n)
    ============================================================================ -/

/-- Capacity growth function matching `rt_shim.c` (`growCap oldCap newLen ≥ newLen`). -/
def growCap (oldCap newLen : Nat) : Nat :=
  let doubled := if oldCap > 0 then oldCap * 2 else 4
  if doubled < newLen then newLen else doubled

theorem growCap_ge_newLen (oldCap newLen : Nat) : newLen ≤ growCap oldCap newLen := by
  unfold growCap
  dsimp only
  split <;> split <;> omega

/-- COW array-mutating operations (`push` and `set`). -/
inductive CowOp where
  | push (val : Int)
  | set (idx : Nat) (val : Int)
  deriving DecidableEq, Repr

/-- Pure mathematical list specification of a single COW array mutation. -/
def applyListOp (xs : List Int) : CowOp → List Int
  | .push v => xs ++ [v]
  | .set idx v => xs.set idx v

/-- Sequential pure specification of a list of COW operations. -/
def applyListOps (xs : List Int) : List CowOp → List Int
  | [] => xs
  | op :: ops => applyListOps (applyListOp xs op) ops

theorem applyListOps_nil (xs : List Int) : applyListOps xs [] = xs := rfl

theorem applyListOps_cons (xs : List Int) (op : CowOp) (ops : List CowOp) :
    applyListOps xs (op :: ops) = applyListOps (applyListOp xs op) ops := rfl

theorem applyListOps_append (xs : List Int) (ops1 ops2 : List CowOp) :
    applyListOps xs (ops1 ++ ops2) = applyListOps (applyListOps xs ops1) ops2 := by
  induction ops1 generalizing xs with
  | nil => rfl
  | cons op rest ih => simp [List.cons_append, applyListOps_cons, ih]

/-- Concrete operational step for a COW array mutation (`push` or `set`) on `slot`:
    - If `rc == 1` (unique owner): mutates in-place in `O(1)` (`cowInPlace + 1`, `copyWork + 0`).
    - If `rc > 1` (shared owner): clones the array in `O(n)` (`cowClones + 1`, `copyWork + len`). -/
def evalCowStep (st : PerceusState) (slot : Nat) (op : CowOp) : PerceusState :=
  match slotGet st.env slot with
  | none => st
  | some p =>
    match st.heap.arrs p with
    | none => st
    | some obj =>
      let newElems := applyListOp obj.elems op
      let newCap := if newElems.length ≤ obj.cap then obj.cap else growCap obj.cap newElems.length
      if obj.rc == 1 then
        let obj' : ArrObj := { rc := 1, elems := newElems, cap := newCap }
        { st with
          heap := st.heap.update p (some obj')
          metrics := { st.metrics with cowInPlace := st.metrics.cowInPlace + 1 } }
      else
        let oldObj' : ArrObj := { obj with rc := obj.rc - 1 }
        let h1 := st.heap.update p (some oldObj')
        let freshId := h1.nextArr
        let newObj : ArrObj := { rc := 1, elems := newElems, cap := newCap }
        let h2 := h1.alloc newObj
        { st with
          heap := h2
          env := slotSet st.env slot (some freshId)
          metrics :=
            { st.metrics with
              cowClones := st.metrics.cowClones + 1
              copyWork := st.metrics.copyWork + obj.elems.length } }

/-- Concrete operational step for inserting a Perceus `rc_dup` edge:
    copies the array handle from `srcSlot` into `dupSlot`, increments `rc` by 1,
    and records `dupEdges + 1`. Requires `dupSlot` to be empty (`none`) and in bounds. -/
def evalDupEdge (st : PerceusState) (srcSlot dupSlot : Nat) : PerceusState :=
  match slotGet st.env srcSlot, slotGet st.env dupSlot with
  | some p, none =>
    if dupSlot < st.env.length then
      match st.heap.arrs p with
      | none => st
      | some obj =>
        let obj' : ArrObj := { obj with rc := obj.rc + 1 }
        { st with
          heap := st.heap.update p (some obj')
          env := slotSet st.env dupSlot (some p)
          metrics := { st.metrics with dupEdges := st.metrics.dupEdges + 1 } }
    else st
  | _, _ => st

/-- Concrete operational step for a Perceus `rc_drop` on `dropSlot`:
    clears `dropSlot` to `none` and decrements `rc` by 1 (freeing if `rc` reaches `0`). -/
def evalDropEdge (st : PerceusState) (dropSlot : Nat) : PerceusState :=
  match slotGet st.env dropSlot with
  | none => st
  | some p =>
    match st.heap.arrs p with
    | none => st
    | some obj =>
      let h' :=
        if obj.rc ≤ 1 then st.heap.update p none
        else st.heap.update p (some { obj with rc := obj.rc - 1 })
      { st with
        heap := h'
        env := slotSet st.env dropSlot none }

/-- Lookup helper for the logical elements of the array in `slot`. -/
def slotElems (st : PerceusState) (slot : Nat) : Option (List Int) :=
  match slotGet st.env slot with
  | none => none
  | some p =>
    match st.heap.arrs p with
    | none => none
    | some obj => some obj.elems

/-- Predicate asserting that `slot` holds a uniquely owned array (`rc = 1`). -/
def UniqueOwnerAt (st : PerceusState) (slot : Nat) : Prop :=
  ∃ p obj, slotGet st.env slot = some p ∧ st.heap.arrs p = some obj ∧ obj.rc = 1

/-- Predicate asserting that `slot` holds a shared array (`rc ≥ 2`). -/
def SharedOwnerAt (st : PerceusState) (slot : Nat) : Prop :=
  ∃ p obj, slotGet st.env slot = some p ∧ st.heap.arrs p = some obj ∧ obj.rc ≥ 2

/-- Theorem 2.1: Unique-owner `O(1)` in-place COW mutation characterization. -/
theorem evalCowStep_unique_inPlace
    (st : PerceusState) (slot p : Nat) (obj : ArrObj) (op : CowOp)
    (hslot : slotGet st.env slot = some p)
    (harr : st.heap.arrs p = some obj)
    (huniq : obj.rc = 1) :
    let st' := evalCowStep st slot op
    slotGet st'.env slot = some p ∧
    (∃ obj', st'.heap.arrs p = some obj' ∧ obj'.rc = 1 ∧ obj'.elems = applyListOp obj.elems op) ∧
    st'.metrics.dupEdges = st.metrics.dupEdges ∧
    st'.metrics.cowInPlace = st.metrics.cowInPlace + 1 ∧
    st'.metrics.cowClones = st.metrics.cowClones ∧
    st'.metrics.copyWork = st.metrics.copyWork := by
  have hst' : evalCowStep st slot op =
      { st with
        heap := st.heap.update p (some
          { rc := 1,
            elems := applyListOp obj.elems op,
            cap := if (applyListOp obj.elems op).length ≤ obj.cap then obj.cap
                   else growCap obj.cap (applyListOp obj.elems op).length })
        metrics := { st.metrics with cowInPlace := st.metrics.cowInPlace + 1 } } := by
    simp [evalCowStep, hslot, harr, huniq]
  dsimp only
  rw [hst']
  refine ⟨hslot, ?_, rfl, rfl, rfl, rfl⟩
  exact ⟨_, ArrHeap.update_eq _ _ _, rfl, rfl⟩

/-- Theorem 2.2: Unique-owner `evalCowStep` preserves `WellFormed`. -/
theorem evalCowStep_unique_preserves_wf
    {st : PerceusState} (hwf : WellFormed st)
    {slot p : Nat} {obj : ArrObj} (op : CowOp)
    (hslot : slotGet st.env slot = some p)
    (harr : st.heap.arrs p = some obj)
    (huniq : obj.rc = 1) :
    WellFormed (evalCowStep st slot op) := by
  have hp_lt : p < st.heap.nextArr := hwf.arr_lt_nextArr harr
  have hst' : evalCowStep st slot op =
      { st with
        heap := st.heap.update p (some
          { rc := 1,
            elems := applyListOp obj.elems op,
            cap := if (applyListOp obj.elems op).length ≤ obj.cap then obj.cap
                   else growCap obj.cap (applyListOp obj.elems op).length })
        metrics := { st.metrics with cowInPlace := st.metrics.cowInPlace + 1 } } := by
    simp [evalCowStep, hslot, harr, huniq]
  rw [hst']
  constructor
  · intro q hq
    dsimp only [ArrHeap.update] at hq ⊢
    have hne : q ≠ p := by omega
    simp only [hne, ↓reduceIte]
    exact hwf.fresh q hq
  · intro q o hqo
    dsimp only at hqo
    by_cases hqp : q = p
    · subst hqp
      rw [ArrHeap.update_eq] at hqo
      cases hqo; dsimp only; omega
    · rw [ArrHeap.update_ne _ _ hqp] at hqo
      exact hwf.rcPos q o hqo
  · intro q
    dsimp only [totalArrRefs]
    by_cases hqp : q = p
    · subst hqp
      rw [arrRcOf_update_some_eq]
      have hrc := hwf.rcExact q
      simp only [arrRcOf, harr, huniq, totalArrRefs] at hrc
      exact hrc
    · rw [arrRcOf_update_ne _ _ hqp]
      exact hwf.rcExact q
  · intro q o hqo
    dsimp only at hqo
    by_cases hqp : q = p
    · subst hqp
      rw [ArrHeap.update_eq] at hqo
      cases hqo
      dsimp only
      split
      · assumption
      · exact growCap_ge_newLen _ _
    · rw [ArrHeap.update_ne _ _ hqp] at hqo
      exact hwf.capValid q o hqo

/-- Theorem 2.3: Shared-owner `O(n)` clone characterization. -/
theorem evalCowStep_shared_clones
    (st : PerceusState) (slot p : Nat) (obj : ArrObj) (op : CowOp)
    (hslot : slotGet st.env slot = some p)
    (harr : st.heap.arrs p = some obj)
    (hshared : obj.rc ≥ 2) :
    let st' := evalCowStep st slot op
    let freshId := st.heap.nextArr
    slotGet st'.env slot = some freshId ∧
    (∃ obj', st'.heap.arrs freshId = some obj' ∧ obj'.rc = 1 ∧ obj'.elems = applyListOp obj.elems op) ∧
    st'.metrics.dupEdges = st.metrics.dupEdges ∧
    st'.metrics.cowInPlace = st.metrics.cowInPlace ∧
    st'.metrics.cowClones = st.metrics.cowClones + 1 ∧
    st'.metrics.copyWork = st.metrics.copyWork + obj.elems.length := by
  have hne1 : (obj.rc == 1) = false := by
    cases h : (obj.rc == 1)
    · rfl
    · have : obj.rc = 1 := eq_of_beq h; omega
  have hlt : slot < st.env.length := WellFormed.slotGet_lt_len hslot
  have hst' : evalCowStep st slot op =
      { st with
        heap := (st.heap.update p (some { obj with rc := obj.rc - 1 })).alloc
          { rc := 1,
            elems := applyListOp obj.elems op,
            cap := if (applyListOp obj.elems op).length ≤ obj.cap then obj.cap
                   else growCap obj.cap (applyListOp obj.elems op).length }
        env := slotSet st.env slot (some st.heap.nextArr)
        metrics :=
          { st.metrics with
            cowClones := st.metrics.cowClones + 1
            copyWork := st.metrics.copyWork + obj.elems.length } } := by
    simp [evalCowStep, hslot, harr, hne1, ArrHeap.update]
  dsimp only
  rw [hst']
  refine ⟨slotGet_slotSet_eq st.env slot (some st.heap.nextArr) hlt, ?_, rfl, rfl, rfl, rfl⟩
  refine ⟨{ rc := 1,
            elems := applyListOp obj.elems op,
            cap := if (applyListOp obj.elems op).length ≤ obj.cap then obj.cap
                   else growCap obj.cap (applyListOp obj.elems op).length },
          by simp [ArrHeap.alloc, ArrHeap.update], rfl, rfl⟩

/-- Theorem 2.4: Shared-owner `evalCowStep` preserves `WellFormed`. -/
theorem evalCowStep_shared_preserves_wf
    {st : PerceusState} (hwf : WellFormed st)
    {slot p : Nat} {obj : ArrObj} (op : CowOp)
    (hslot : slotGet st.env slot = some p)
    (harr : st.heap.arrs p = some obj)
    (hshared : obj.rc ≥ 2) :
    WellFormed (evalCowStep st slot op) := by
  have hne1 : (obj.rc == 1) = false := by
    cases h : (obj.rc == 1)
    · rfl
    · have : obj.rc = 1 := eq_of_beq h; omega
  have hp_lt : p < st.heap.nextArr := hwf.arr_lt_nextArr harr
  have hlt : slot < st.env.length := WellFormed.slotGet_lt_len hslot
  have hnext_zero : totalArrRefs st st.heap.nextArr = 0 := hwf.totalArrRefs_nextArr_zero
  have hst' : evalCowStep st slot op =
      { st with
        heap := (st.heap.update p (some { obj with rc := obj.rc - 1 })).alloc
          { rc := 1,
            elems := applyListOp obj.elems op,
            cap := if (applyListOp obj.elems op).length ≤ obj.cap then obj.cap
                   else growCap obj.cap (applyListOp obj.elems op).length }
        env := slotSet st.env slot (some st.heap.nextArr)
        metrics :=
          { st.metrics with
            cowClones := st.metrics.cowClones + 1
            copyWork := st.metrics.copyWork + obj.elems.length } } := by
    simp [evalCowStep, hslot, harr, hne1, ArrHeap.update]
  rw [hst']
  constructor
  · intro q hq
    dsimp only [ArrHeap.alloc, ArrHeap.update] at hq ⊢
    have hq_ne_next : q ≠ st.heap.nextArr := by omega
    have hq_ne_p : q ≠ p := by omega
    simp only [hq_ne_next, hq_ne_p, ↓reduceIte]
    exact hwf.fresh q (by omega)
  · intro q o hqo
    dsimp only [ArrHeap.alloc, ArrHeap.update] at hqo
    by_cases hqn : q = st.heap.nextArr
    · subst hqn
      simp only [↓reduceIte] at hqo
      cases hqo; dsimp only; omega
    · simp only [hqn, ↓reduceIte] at hqo
      by_cases hqp : q = p
      · subst hqp
        simp only [↓reduceIte] at hqo
        cases hqo; dsimp only; omega
      · simp only [hqp, ↓reduceIte] at hqo
        exact hwf.rcPos q o hqo
  · intro q
    dsimp only [totalArrRefs]
    have hrefs := envRefs_slotSet st.env slot (some st.heap.nextArr) q hlt
    rw [hslot] at hrefs
    by_cases hqn : q = st.heap.nextArr
    · subst hqn
      have hrc_lhs : arrRcOf ((st.heap.update p (some { obj with rc := obj.rc - 1 })).alloc
          { rc := 1,
            elems := applyListOp obj.elems op,
            cap := if (applyListOp obj.elems op).length ≤ obj.cap then obj.cap
                   else growCap obj.cap (applyListOp obj.elems op).length })
          st.heap.nextArr = 1 := by simp [arrRcOf, ArrHeap.alloc, ArrHeap.update]
      rw [hrc_lhs]
      unfold totalArrRefs at hnext_zero
      have hopt1 : optRef (some p) st.heap.nextArr = 0 := by
        have hne : p ≠ st.heap.nextArr := by omega
        simp [optRef, hne]
      have hopt2 : optRef (some st.heap.nextArr) st.heap.nextArr = 1 := by simp [optRef]
      rw [hopt1, hopt2] at hrefs
      omega
    · by_cases hqp : q = p
      · subst hqp
        have hrc_lhs : arrRcOf ((st.heap.update q (some { obj with rc := obj.rc - 1 })).alloc
            { rc := 1,
              elems := applyListOp obj.elems op,
              cap := if (applyListOp obj.elems op).length ≤ obj.cap then obj.cap
                     else growCap obj.cap (applyListOp obj.elems op).length })
            q = obj.rc - 1 := by simp [arrRcOf, ArrHeap.alloc, ArrHeap.update, hqn]
        rw [hrc_lhs]
        have hrc_old := hwf.rcExact q
        simp only [arrRcOf, harr, totalArrRefs] at hrc_old
        have hopt1 : optRef (some q) q = 1 := by simp [optRef]
        have hopt2 : optRef (some st.heap.nextArr) q = 0 := by simp [optRef, Ne.symm hqn]
        rw [hopt1, hopt2] at hrefs
        omega
      · have hrc_lhs : arrRcOf ((st.heap.update p (some { obj with rc := obj.rc - 1 })).alloc
            { rc := 1,
              elems := applyListOp obj.elems op,
              cap := if (applyListOp obj.elems op).length ≤ obj.cap then obj.cap
                     else growCap obj.cap (applyListOp obj.elems op).length })
            q = arrRcOf st.heap q := by simp [arrRcOf, ArrHeap.alloc, ArrHeap.update, hqn, hqp]
        rw [hrc_lhs]
        have hrc_old := hwf.rcExact q
        unfold totalArrRefs at hrc_old
        have hopt1 : optRef (some p) q = 0 := by simp [optRef, Ne.symm hqp]
        have hopt2 : optRef (some st.heap.nextArr) q = 0 := by simp [optRef, Ne.symm hqn]
        rw [hopt1, hopt2] at hrefs
        omega
  · intro q o hqo
    dsimp only [ArrHeap.alloc, ArrHeap.update] at hqo
    by_cases hqn : q = st.heap.nextArr
    · subst hqn
      simp only [↓reduceIte] at hqo
      cases hqo
      dsimp only
      split
      · assumption
      · exact growCap_ge_newLen _ _
    · simp only [hqn, ↓reduceIte] at hqo
      by_cases hqp : q = p
      · subst hqp
        simp only [↓reduceIte] at hqo
        cases hqo
        exact hwf.capValid q obj harr
      · simp only [hqp, ↓reduceIte] at hqo
        exact hwf.capValid q o hqo

/-- Theorem 2.5: `evalCowStep` preserves `WellFormed` unconditionally. -/
theorem evalCowStep_preserves_wf {st : PerceusState} (hwf : WellFormed st)
    (slot : Nat) (op : CowOp) :
    WellFormed (evalCowStep st slot op) := by
  cases hslot : slotGet st.env slot with
  | none => simpa [evalCowStep, hslot] using hwf
  | some p =>
    cases harr : st.heap.arrs p with
    | none => simpa [evalCowStep, hslot, harr] using hwf
    | some obj =>
      have hpos : obj.rc > 0 := hwf.rcPos p obj harr
      by_cases h1 : obj.rc = 1
      · exact evalCowStep_unique_preserves_wf hwf op hslot harr h1
      · exact evalCowStep_shared_preserves_wf hwf op hslot harr (by omega)

/-- Theorem 2.6: Functional value soundness of `evalCowStep` regardless of unique vs shared path. -/
theorem evalCowStep_slotElems_sound
    {st : PerceusState} (hwf : WellFormed st)
    {slot p : Nat} {obj : ArrObj} (op : CowOp)
    (hslot : slotGet st.env slot = some p)
    (harr : st.heap.arrs p = some obj) :
    slotElems (evalCowStep st slot op) slot = some (applyListOp obj.elems op) := by
  have hpos : obj.rc > 0 := hwf.rcPos p obj harr
  by_cases h1 : obj.rc = 1
  · have h := evalCowStep_unique_inPlace st slot p obj op hslot harr h1
    rcases h with ⟨hslot', ⟨obj', harr', _, helems⟩, _⟩
    simp [slotElems, hslot', harr', helems]
  · have h := evalCowStep_shared_clones st slot p obj op hslot harr (by omega)
    rcases h with ⟨hslot', ⟨obj', harr', _, helems⟩, _⟩
    simp [slotElems, hslot', harr', helems]

/-- Theorem 2.7: Inserting a Perceus `rc_dup` edge increments `rc(p)` by 1, increments
    `dupEdges` by 1, preserves `WellFormed`, and turns a unique owner (`rc = 1`) into
    a shared owner (`rc = 2`). -/
theorem evalDupEdge_spec
    {st : PerceusState} (hwf : WellFormed st)
    {srcSlot dupSlot p : Nat} {obj : ArrObj}
    (hsrc : slotGet st.env srcSlot = some p)
    (hdup : slotGet st.env dupSlot = none)
    (hlt : dupSlot < st.env.length)
    (harr : st.heap.arrs p = some obj) :
    let st' := evalDupEdge st srcSlot dupSlot
    WellFormed st' ∧
    slotGet st'.env srcSlot = some p ∧
    slotGet st'.env dupSlot = some p ∧
    (∃ obj', st'.heap.arrs p = some obj' ∧ obj'.rc = obj.rc + 1 ∧ obj'.elems = obj.elems) ∧
    st'.metrics.dupEdges = st.metrics.dupEdges + 1 ∧
    st'.metrics.cowInPlace = st.metrics.cowInPlace ∧
    st'.metrics.cowClones = st.metrics.cowClones ∧
    st'.metrics.copyWork = st.metrics.copyWork := by
  have hne_slots : srcSlot ≠ dupSlot := by
    intro heq; subst heq; rw [hsrc] at hdup; cases hdup
  have hp_lt : p < st.heap.nextArr := hwf.arr_lt_nextArr harr
  have hst' : evalDupEdge st srcSlot dupSlot =
      { st with
        heap := st.heap.update p (some { obj with rc := obj.rc + 1 })
        env := slotSet st.env dupSlot (some p)
        metrics := { st.metrics with dupEdges := st.metrics.dupEdges + 1 } } := by
    simp [evalDupEdge, hsrc, hdup, hlt, harr]
  dsimp only
  rw [hst']
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · constructor
    · intro q hq
      dsimp only [ArrHeap.update] at hq ⊢
      have hne : q ≠ p := by omega
      simp only [hne, ↓reduceIte]
      exact hwf.fresh q hq
    · intro q o hqo
      dsimp only at hqo
      by_cases hqp : q = p
      · subst hqp
        rw [ArrHeap.update_eq] at hqo
        cases hqo; dsimp only; omega
      · rw [ArrHeap.update_ne _ _ hqp] at hqo
        exact hwf.rcPos q o hqo
    · intro q
      dsimp only [totalArrRefs]
      have hrefs := envRefs_slotSet st.env dupSlot (some p) q hlt
      rw [hdup] at hrefs
      by_cases hqp : q = p
      · subst hqp
        rw [arrRcOf_update_some_eq]
        dsimp only
        have hrc_old := hwf.rcExact q
        simp only [arrRcOf, harr, totalArrRefs] at hrc_old
        have hopt1 : optRef none q = 0 := by simp [optRef]
        have hopt2 : optRef (some q) q = 1 := by simp [optRef]
        rw [hopt1, hopt2] at hrefs
        omega
      · rw [arrRcOf_update_ne _ _ hqp]
        have hrc_old := hwf.rcExact q
        unfold totalArrRefs at hrc_old
        have hopt1 : optRef none q = 0 := by simp [optRef]
        have hopt2 : optRef (some p) q = 0 := by simp [optRef, Ne.symm hqp]
        rw [hopt1, hopt2] at hrefs
        omega
    · intro q o hqo
      dsimp only at hqo
      by_cases hqp : q = p
      · subst hqp
        rw [ArrHeap.update_eq] at hqo
        cases hqo
        exact hwf.capValid q obj harr
      · rw [ArrHeap.update_ne _ _ hqp] at hqo
        exact hwf.capValid q o hqo
  · dsimp only
    rw [slotGet_slotSet_ne st.env (some p) hne_slots]
    exact hsrc
  · dsimp only
    exact slotGet_slotSet_eq st.env dupSlot (some p) hlt
  · exact ⟨{ obj with rc := obj.rc + 1 }, ArrHeap.update_eq _ _ _, rfl, rfl⟩

/-- Theorem 2.8: `evalDropEdge` preserves `WellFormed`. -/
theorem evalDropEdge_preserves_wf
    {st : PerceusState} (hwf : WellFormed st) (dropSlot : Nat) :
    WellFormed (evalDropEdge st dropSlot) := by
  cases hslot : slotGet st.env dropSlot with
  | none => simpa [evalDropEdge, hslot] using hwf
  | some p =>
    cases harr : st.heap.arrs p with
    | none => simpa [evalDropEdge, hslot, harr] using hwf
    | some obj =>
      have hpos : obj.rc > 0 := hwf.rcPos p obj harr
      have hp_lt : p < st.heap.nextArr := hwf.arr_lt_nextArr harr
      have hlt : dropSlot < st.env.length := WellFormed.slotGet_lt_len hslot
      by_cases hle1 : obj.rc ≤ 1
      · have hst' : evalDropEdge st dropSlot =
            { st with heap := st.heap.update p none, env := slotSet st.env dropSlot none } := by
          simp [evalDropEdge, hslot, harr, hle1]
        rw [hst']
        constructor
        · intro q hq
          dsimp only [ArrHeap.update] at hq ⊢
          have hne : q ≠ p := by omega
          simp only [hne, ↓reduceIte]
          exact hwf.fresh q hq
        · intro q o hqo
          dsimp only at hqo
          by_cases hqp : q = p
          · subst hqp; rw [ArrHeap.update_eq] at hqo; cases hqo
          · rw [ArrHeap.update_ne _ _ hqp] at hqo; exact hwf.rcPos q o hqo
        · intro q
          dsimp only [totalArrRefs]
          have hrefs := envRefs_slotSet st.env dropSlot none q hlt
          rw [hslot] at hrefs
          by_cases hqp : q = p
          · subst hqp
            rw [arrRcOf_update_none_eq]
            have hrc_old := hwf.rcExact q
            simp only [arrRcOf, harr, totalArrRefs] at hrc_old
            have hopt1 : optRef (some q) q = 1 := by simp [optRef]
            have hopt2 : optRef none q = 0 := by simp [optRef]
            rw [hopt1, hopt2] at hrefs
            omega
          · rw [arrRcOf_update_ne _ _ hqp]
            have hrc_old := hwf.rcExact q
            unfold totalArrRefs at hrc_old
            have hopt1 : optRef (some p) q = 0 := by simp [optRef, Ne.symm hqp]
            have hopt2 : optRef none q = 0 := by simp [optRef]
            rw [hopt1, hopt2] at hrefs
            omega
        · intro q o hqo
          dsimp only at hqo
          by_cases hqp : q = p
          · subst hqp; rw [ArrHeap.update_eq] at hqo; cases hqo
          · rw [ArrHeap.update_ne _ _ hqp] at hqo; exact hwf.capValid q o hqo
      · have hst' : evalDropEdge st dropSlot =
            { st with
              heap := st.heap.update p (some { obj with rc := obj.rc - 1 })
              env := slotSet st.env dropSlot none } := by
          simp [evalDropEdge, hslot, harr, hle1]
        rw [hst']
        constructor
        · intro q hq
          dsimp only [ArrHeap.update] at hq ⊢
          have hne : q ≠ p := by omega
          simp only [hne, ↓reduceIte]
          exact hwf.fresh q hq
        · intro q o hqo
          dsimp only at hqo
          by_cases hqp : q = p
          · subst hqp; rw [ArrHeap.update_eq] at hqo; cases hqo; dsimp only; omega
          · rw [ArrHeap.update_ne _ _ hqp] at hqo; exact hwf.rcPos q o hqo
        · intro q
          dsimp only [totalArrRefs]
          have hrefs := envRefs_slotSet st.env dropSlot none q hlt
          rw [hslot] at hrefs
          by_cases hqp : q = p
          · subst hqp
            rw [arrRcOf_update_some_eq]
            dsimp only
            have hrc_old := hwf.rcExact q
            simp only [arrRcOf, harr, totalArrRefs] at hrc_old
            have hopt1 : optRef (some q) q = 1 := by simp [optRef]
            have hopt2 : optRef none q = 0 := by simp [optRef]
            rw [hopt1, hopt2] at hrefs
            omega
          · rw [arrRcOf_update_ne _ _ hqp]
            have hrc_old := hwf.rcExact q
            unfold totalArrRefs at hrc_old
            have hopt1 : optRef (some p) q = 0 := by simp [optRef, Ne.symm hqp]
            have hopt2 : optRef none q = 0 := by simp [optRef]
            rw [hopt1, hopt2] at hrefs
            omega
        · intro q o hqo
          dsimp only at hqo
          by_cases hqp : q = p
          · subst hqp; rw [ArrHeap.update_eq] at hqo; cases hqo; exact hwf.capValid q obj harr
          · rw [ArrHeap.update_ne _ _ hqp] at hqo; exact hwf.capValid q o hqo

/-- Corollary 2.9: An extra `rc_dup` edge on a uniquely owned array (`rc = 1`) immediately
    breaks uniqueness and forces the very next COW mutation onto the `O(n)` clone path. -/
theorem dup_then_cow_forces_clone
    {st : PerceusState} (hwf : WellFormed st)
    {srcSlot dupSlot p : Nat} {obj : ArrObj} (op : CowOp)
    (hsrc : slotGet st.env srcSlot = some p)
    (hdup : slotGet st.env dupSlot = none)
    (hlt : dupSlot < st.env.length)
    (harr : st.heap.arrs p = some obj)
    (huniq : obj.rc = 1) :
    let st1 := evalDupEdge st srcSlot dupSlot
    let st2 := evalCowStep st1 srcSlot op
    st2.metrics.dupEdges = st.metrics.dupEdges + 1 ∧
    st2.metrics.cowClones = st.metrics.cowClones + 1 ∧
    st2.metrics.cowInPlace = st.metrics.cowInPlace ∧
    st2.metrics.copyWork = st.metrics.copyWork + obj.elems.length := by
  have hd := evalDupEdge_spec hwf hsrc hdup hlt harr
  rcases hd with ⟨_, hsrc1, _, ⟨obj1, harr1, hrc1, helems1⟩, hdup1, hinp1, hcl1, hcw1⟩
  have hshared : obj1.rc ≥ 2 := by omega
  have hc := evalCowStep_shared_clones (evalDupEdge st srcSlot dupSlot) srcSlot p obj1 op
    hsrc1 harr1 hshared
  rcases hc with ⟨_, _, hdup2, hinp2, hcl2, hcw2⟩
  rw [helems1] at hcw2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-! ============================================================================
    Part 3: Callee IR, Caller Liveness of Array-Bearing Structs & PGO COW Inline Guard
    ============================================================================ -/

/-- Minimum number of COW array-mutating calls in a callee that triggers the PGO COW
    inline guard when the caller holds a live array-bearing struct. -/
def COW_INLINE_GUARD_THRESHOLD : Nat := 2

/-- Abstract Low-ZIR instruction classification in a callee body. -/
inductive CalleeOp where
  | pureOp
  | cow (op : CowOp)
  | otherCall
  deriving DecidableEq, Repr

/-- Returns `true` iff `op` is a COW array-mutating call (`s1_arr_push` / `s1_arr_set`). -/
def CalleeOp.isCowMut : CalleeOp → Bool
  | .cow _ => true
  | _ => false

/-- Number of COW array-mutating calls in a callee instruction list. -/
def cowMutCount : List CalleeOp → Nat
  | [] => 0
  | .cow _ :: rest => 1 + cowMutCount rest
  | _ :: rest => cowMutCount rest

/-- Extract the pure sequence of `CowOp`s from a callee body. -/
def extractCowOps : List CalleeOp → List CowOp
  | [] => []
  | .cow op :: rest => op :: extractCowOps rest
  | _ :: rest => extractCowOps rest

theorem cowMutCount_eq_extract_length (ops : List CalleeOp) :
    cowMutCount ops = (extractCowOps ops).length := by
  induction ops with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [cowMutCount, extractCowOps, ih] <;> omega

theorem cowMutCount_append (a b : List CalleeOp) :
    cowMutCount (a ++ b) = cowMutCount a + cowMutCount b := by
  induction a with
  | nil => simp [cowMutCount]
  | cons x xs ih =>
    cases x <;> simp [cowMutCount, ih] <;> omega

/-- Abstract callee IR summary inspected by the PGO inliner (`ir_opt_pgo_inline.zed`). -/
structure CalleeIR where
  ops : List CalleeOp
  isCryptoSafe : Bool
  isRecursive : Bool
  isCold : Bool
  effectiveCost : Nat
  budgetLimit : Nat
  deriving DecidableEq, Repr

/-- One SSA binding visible in the caller at a callsite. -/
structure LiveBinding where
  varId : Nat
  ty : ValType
  isLiveAcrossCall : Bool

/-- Caller callsite context for PGO inlining. -/
structure CallerCallsite where
  liveBindings : List LiveBinding
  isCryptoSafe : Bool
  isColdCall : Bool

/-- Returns `true` iff the caller holds at least one live-across-call array-bearing struct. -/
def hasLiveArrStruct (cs : CallerCallsite) : Bool :=
  cs.liveBindings.any (fun b => b.isLiveAcrossCall && b.ty.isArrBearingStruct)

theorem hasLiveArrStruct_iff (cs : CallerCallsite) :
    hasLiveArrStruct cs = true ↔
      ∃ b ∈ cs.liveBindings, b.isLiveAcrossCall = true ∧ b.ty.isArrBearingStruct = true := by
  simp [hasLiveArrStruct, List.any_eq_true]

/-- Fail-closed PGO callsite inlining decision with the COW struct guard. -/
inductive PgoInlineDecision where
  | inlineApproved
  | denyCryptoSafe
  | denyRecursive
  | denyColdCallsite
  | denyCowStructGuard
  | denyBudget
  deriving DecidableEq, Repr

/-- Parameterized PGO inlining decision with configurable COW threshold `thresh`.
    The production guard uses `thresh = COW_INLINE_GUARD_THRESHOLD = 2`. -/
def decidePgoInlineWithThreshold (thresh : Nat) (cs : CallerCallsite) (g : CalleeIR) :
    PgoInlineDecision :=
  if cs.isCryptoSafe || g.isCryptoSafe then .denyCryptoSafe
  else if g.isRecursive then .denyRecursive
  else if cs.isColdCall || g.isCold then .denyColdCallsite
  else if cowMutCount g.ops ≥ thresh && hasLiveArrStruct cs then .denyCowStructGuard
  else if g.budgetLimit == 0 || g.effectiveCost > g.budgetLimit then .denyBudget
  else .inlineApproved

/-- Production PGO inlining decision enforcing the `≥ 2` COW array-mutating call guard
    when the caller holds a live array-bearing struct. -/
def decidePgoInlineWithGuard (cs : CallerCallsite) (g : CalleeIR) : PgoInlineDecision :=
  decidePgoInlineWithThreshold COW_INLINE_GUARD_THRESHOLD cs g

/-- Baseline PGO inlining decision *without* the COW struct guard (for comparison and
    negative-control counterexamples). -/
def decidePgoInlineUnguarded (cs : CallerCallsite) (g : CalleeIR) : PgoInlineDecision :=
  if cs.isCryptoSafe || g.isCryptoSafe then .denyCryptoSafe
  else if g.isRecursive then .denyRecursive
  else if cs.isColdCall || g.isCold then .denyColdCallsite
  else if g.budgetLimit == 0 || g.effectiveCost > g.budgetLimit then .denyBudget
  else .inlineApproved

/-- Predicate asserting that all baseline PGO gates (crypto, recursion, cold, budget) pass. -/
def BasePgoGatesPass (cs : CallerCallsite) (g : CalleeIR) : Prop :=
  cs.isCryptoSafe = false ∧
  g.isCryptoSafe = false ∧
  g.isRecursive = false ∧
  cs.isColdCall = false ∧
  g.isCold = false ∧
  g.budgetLimit > 0 ∧
  g.effectiveCost ≤ g.budgetLimit

/-- Theorem 3.1: The guard denies every callee with `≥ 2` COW array-mutating calls when the
    caller holds a live array-bearing struct (provided earlier fail-closed gates passed). -/
theorem guard_denies_ge2_cow_with_live_struct
    (cs : CallerCallsite) (g : CalleeIR)
    (hnc : cs.isCryptoSafe = false ∧ g.isCryptoSafe = false)
    (hnr : g.isRecursive = false)
    (hncold : cs.isColdCall = false ∧ g.isCold = false)
    (hcow : cowMutCount g.ops ≥ 2)
    (hlive : hasLiveArrStruct cs = true) :
    decidePgoInlineWithGuard cs g = .denyCowStructGuard := by
  simp [decidePgoInlineWithGuard, decidePgoInlineWithThreshold, COW_INLINE_GUARD_THRESHOLD,
    hnc.1, hnc.2, hnr, hncold.1, hncold.2, hcow, hlive]

/-- Theorem 3.2: Soundness invariant of approval — `decidePgoInlineWithGuard` NEVER approves
    inlining a callee with `≥ 2` COW mutations into a caller with a live array-bearing struct. -/
theorem guard_never_approves_unsafe_pair
    {cs : CallerCallsite} {g : CalleeIR}
    (h : decidePgoInlineWithGuard cs g = .inlineApproved) :
    cowMutCount g.ops < 2 ∨ hasLiveArrStruct cs = false := by
  unfold decidePgoInlineWithGuard decidePgoInlineWithThreshold COW_INLINE_GUARD_THRESHOLD at h
  by_cases h1 : (cs.isCryptoSafe || g.isCryptoSafe) = true
  · simp [h1] at h
  · simp only [h1] at h
    by_cases h2 : g.isRecursive = true
    · simp [h2] at h
    · simp only [h2] at h
      by_cases h3 : (cs.isColdCall || g.isCold) = true
      · simp [h3] at h
      · simp only [h3] at h
        by_cases h4 : (decide (cowMutCount g.ops ≥ 2) && hasLiveArrStruct cs) = true
        · simp [h4] at h
        · cases hl : hasLiveArrStruct cs with
          | false => exact Or.inr rfl
          | true =>
            left
            simp only [hl, Bool.and_true, decide_eq_true_eq] at h4
            omega

/-- Theorem 3.3: Precision — the guard does NOT block callees with `< 2` COW mutations
    even when the caller holds a live array-bearing struct. -/
theorem guard_allows_lt2_cow_with_live_struct
    (cs : CallerCallsite) (g : CalleeIR)
    (hbase : BasePgoGatesPass cs g)
    (hcow : cowMutCount g.ops < 2) :
    decidePgoInlineWithGuard cs g = .inlineApproved := by
  rcases hbase with ⟨hc1, hc2, hr, hco1, hco2, hbl, heff⟩
  have hge : ¬ (cowMutCount g.ops ≥ 2) := by omega
  have hbl0 : (g.budgetLimit == 0) = false := by
    cases h : (g.budgetLimit == 0)
    · rfl
    · have : g.budgetLimit = 0 := eq_of_beq h; omega
  have hgt : ¬ (g.effectiveCost > g.budgetLimit) := by omega
  simp [decidePgoInlineWithGuard, decidePgoInlineWithThreshold, COW_INLINE_GUARD_THRESHOLD,
    hc1, hc2, hr, hco1, hco2, hge, hbl0, hgt]

/-- Theorem 3.4: Precision — the guard does NOT block callees with `≥ 2` COW mutations
    when the caller holds no live array-bearing struct. -/
theorem guard_allows_multi_cow_without_live_struct
    (cs : CallerCallsite) (g : CalleeIR)
    (hbase : BasePgoGatesPass cs g)
    (hnlive : hasLiveArrStruct cs = false) :
    decidePgoInlineWithGuard cs g = .inlineApproved := by
  rcases hbase with ⟨hc1, hc2, hr, hco1, hco2, hbl, heff⟩
  have hbl0 : (g.budgetLimit == 0) = false := by
    cases h : (g.budgetLimit == 0)
    · rfl
    · have : g.budgetLimit = 0 := eq_of_beq h; omega
  have hgt : ¬ (g.effectiveCost > g.budgetLimit) := by omega
  simp [decidePgoInlineWithGuard, decidePgoInlineWithThreshold, COW_INLINE_GUARD_THRESHOLD,
    hc1, hc2, hr, hco1, hco2, hnlive, hbl0, hgt]

/-- Theorem 3.5: Fail-closed refinement — every callsite approved by `decidePgoInlineWithGuard`
    is also approved by `decidePgoInlineUnguarded`. -/
theorem guard_refines_unguarded
    {cs : CallerCallsite} {g : CalleeIR}
    (h : decidePgoInlineWithGuard cs g = .inlineApproved) :
    decidePgoInlineUnguarded cs g = .inlineApproved := by
  unfold decidePgoInlineWithGuard decidePgoInlineWithThreshold COW_INLINE_GUARD_THRESHOLD at h
  unfold decidePgoInlineUnguarded
  by_cases h1 : (cs.isCryptoSafe || g.isCryptoSafe) = true
  · simp [h1] at h
  · simp only [h1] at h ⊢
    by_cases h2 : g.isRecursive = true
    · simp [h2] at h
    · simp only [h2] at h ⊢
      by_cases h3 : (cs.isColdCall || g.isCold) = true
      · simp [h3] at h
      · simp only [h3] at h ⊢
        by_cases h4 : (decide (cowMutCount g.ops ≥ 2) && hasLiveArrStruct cs) = true
        · simp [h4] at h
        · simp only [h4] at h
          exact h

/-! ============================================================================
    Part 4: Out-of-Line vs. Inlined Execution Semantics under Perceus RC Insertion
    ============================================================================ -/

/-- Execute a callee body out-of-line: the call boundary isolates any live caller struct
    so no extra `rc_dup` edge is inserted into the callee's COW mutation sequence. -/
def execOutOfLine (st : PerceusState) (arrSlot : Nat) : List CalleeOp → PerceusState
  | [] => st
  | .pureOp :: rest => execOutOfLine st arrSlot rest
  | .otherCall :: rest => execOutOfLine st arrSlot rest
  | .cow op :: rest => execOutOfLine (evalCowStep st arrSlot op) arrSlot rest

/-- Execute a callee body inlined into a caller at `arrSlot`:
    - When `hasLiveStruct = true` and `cowMutCount ops ≥ 2`, splicing the callee's
      multi-COW sequence into the caller's live-struct CFG causes Perceus RC insertion
      to emit an extra `rc_dup` edge (into `dupSlot`) before the COW sequence and a
      matching `rc_drop` at the end of the inlined region.
    - When `hasLiveStruct = false` or `cowMutCount ops < 2`, Perceus field-steal /
      unique-transfer elides the dup edge, executing identically to `execOutOfLine`. -/
def execInlined (st : PerceusState) (arrSlot dupSlot : Nat)
    (hasLiveStruct : Bool) (ops : List CalleeOp) : PerceusState :=
  if hasLiveStruct && cowMutCount ops ≥ 2 then
    let stDup := evalDupEdge st arrSlot dupSlot
    let stBody := execOutOfLine stDup arrSlot ops
    evalDropEdge stBody dupSlot
  else
    execOutOfLine st arrSlot ops

/-- End-to-end execution under the **guarded** PGO inliner. -/
def execGuarded (cs : CallerCallsite) (g : CalleeIR)
    (st : PerceusState) (arrSlot dupSlot : Nat) : PerceusState :=
  match decidePgoInlineWithGuard cs g with
  | .inlineApproved => execInlined st arrSlot dupSlot (hasLiveArrStruct cs) g.ops
  | _ => execOutOfLine st arrSlot g.ops

/-- End-to-end execution under the **unguarded** PGO inliner. -/
def execUnguarded (cs : CallerCallsite) (g : CalleeIR)
    (st : PerceusState) (arrSlot dupSlot : Nat) : PerceusState :=
  match decidePgoInlineUnguarded cs g with
  | .inlineApproved => execInlined st arrSlot dupSlot (hasLiveArrStruct cs) g.ops
  | _ => execOutOfLine st arrSlot g.ops

/-- End-to-end execution under a parameterized-threshold PGO inliner. -/
def execWithThreshold (thresh : Nat) (cs : CallerCallsite) (g : CalleeIR)
    (st : PerceusState) (arrSlot dupSlot : Nat) : PerceusState :=
  match decidePgoInlineWithThreshold thresh cs g with
  | .inlineApproved => execInlined st arrSlot dupSlot (hasLiveArrStruct cs) g.ops
  | _ => execOutOfLine st arrSlot g.ops

/-- Helper: `execOutOfLine` preserves `WellFormed` for arbitrary callee instruction lists. -/
theorem execOutOfLine_preserves_wf {st : PerceusState} (hwf : WellFormed st)
    (arrSlot : Nat) (ops : List CalleeOp) :
    WellFormed (execOutOfLine st arrSlot ops) := by
  induction ops generalizing st with
  | nil => exact hwf
  | cons x xs ih =>
    cases x with
    | pureOp => exact ih hwf
    | otherCall => exact ih hwf
    | cow op => exact ih (evalCowStep_preserves_wf hwf arrSlot op)

/-- Helper: `evalCowStep` never changes `st.env.length`. -/
theorem evalCowStep_env_length (st : PerceusState) (slot : Nat) (op : CowOp) :
    (evalCowStep st slot op).env.length = st.env.length := by
  cases hslot : slotGet st.env slot with
  | none => simp [evalCowStep, hslot]
  | some p =>
    cases harr : st.heap.arrs p with
    | none => simp [evalCowStep, hslot, harr]
    | some obj =>
      by_cases h1 : (obj.rc == 1) = true
      · simp [evalCowStep, hslot, harr, h1]
      · simp [evalCowStep, hslot, harr, h1, slotSet_length]

/-- Helper: `evalCowStep` on `arrSlot` does not disturb any other slot `otherSlot ≠ arrSlot`. -/
theorem evalCowStep_other_slot (st : PerceusState) {arrSlot otherSlot : Nat} (op : CowOp)
    (hne : otherSlot ≠ arrSlot) :
    slotGet (evalCowStep st arrSlot op).env otherSlot = slotGet st.env otherSlot := by
  cases hslot : slotGet st.env arrSlot with
  | none => simp [evalCowStep, hslot]
  | some p =>
    cases harr : st.heap.arrs p with
    | none => simp [evalCowStep, hslot, harr]
    | some obj =>
      by_cases h1 : (obj.rc == 1) = true
      · simp [evalCowStep, hslot, harr, h1]
      · simp [evalCowStep, hslot, harr, h1, slotGet_slotSet_ne st.env _ hne]

/-- Helper: `execOutOfLine` preserves any other slot `otherSlot ≠ arrSlot`. -/
theorem execOutOfLine_other_slot (st : PerceusState) {arrSlot otherSlot : Nat}
    (ops : List CalleeOp) (hne : otherSlot ≠ arrSlot) :
    slotGet (execOutOfLine st arrSlot ops).env otherSlot = slotGet st.env otherSlot := by
  induction ops generalizing st with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | pureOp => exact ih st
    | otherCall => exact ih st
    | cow op =>
      simp only [execOutOfLine]
      rw [ih (evalCowStep st arrSlot op)]
      exact evalCowStep_other_slot st op hne

/-- Helper: `execOutOfLine` preserves `env.length`. -/
theorem execOutOfLine_env_length (st : PerceusState) (arrSlot : Nat) (ops : List CalleeOp) :
    (execOutOfLine st arrSlot ops).env.length = st.env.length := by
  induction ops generalizing st with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | pureOp => exact ih st
    | otherCall => exact ih st
    | cow op =>
      simp only [execOutOfLine]
      rw [ih (evalCowStep st arrSlot op)]
      exact evalCowStep_env_length st arrSlot op

/-- Helper: `evalCowStep` never decreases any cost metric. -/
theorem evalCowStep_metrics_mono (st : PerceusState) (arrSlot : Nat) (op : CowOp) :
    st.metrics.dupEdges ≤ (evalCowStep st arrSlot op).metrics.dupEdges ∧
    st.metrics.cowClones ≤ (evalCowStep st arrSlot op).metrics.cowClones ∧
    st.metrics.copyWork ≤ (evalCowStep st arrSlot op).metrics.copyWork ∧
    st.metrics.cowInPlace ≤ (evalCowStep st arrSlot op).metrics.cowInPlace := by
  cases hslot : slotGet st.env arrSlot with
  | none => simp [evalCowStep, hslot]
  | some p =>
    cases harr : st.heap.arrs p with
    | none => simp [evalCowStep, hslot, harr]
    | some obj =>
      by_cases h1 : (obj.rc == 1) = true
      · simp [evalCowStep, hslot, harr, h1]
      · simp [evalCowStep, hslot, harr, h1]

/-- Helper: `execOutOfLine` never decreases any cost metric. -/
theorem execOutOfLine_metrics_mono (st : PerceusState) (arrSlot : Nat) (ops : List CalleeOp) :
    st.metrics.dupEdges ≤ (execOutOfLine st arrSlot ops).metrics.dupEdges ∧
    st.metrics.cowClones ≤ (execOutOfLine st arrSlot ops).metrics.cowClones ∧
    st.metrics.copyWork ≤ (execOutOfLine st arrSlot ops).metrics.copyWork ∧
    st.metrics.cowInPlace ≤ (execOutOfLine st arrSlot ops).metrics.cowInPlace := by
  induction ops generalizing st with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | cons x xs ih =>
    cases x with
    | pureOp => exact ih st
    | otherCall => exact ih st
    | cow op =>
      simp only [execOutOfLine]
      have hstep := evalCowStep_metrics_mono st arrSlot op
      have hrest := ih (evalCowStep st arrSlot op)
      omega

/-- Helper: `evalDropEdge` preserves `metrics` verbatim. -/
theorem evalDropEdge_metrics (st : PerceusState) (dropSlot : Nat) :
    (evalDropEdge st dropSlot).metrics = st.metrics := by
  cases hslot : slotGet st.env dropSlot with
  | none => simp [evalDropEdge, hslot]
  | some p =>
    cases harr : st.heap.arrs p with
    | none => simp [evalDropEdge, hslot, harr]
    | some obj => simp [evalDropEdge, hslot, harr]

/-- Helper: `evalDropEdge` on `dupSlot` does not change `slotElems` at `arrSlot ≠ dupSlot`. -/
theorem evalDropEdge_slotElems_ne
    {st : PerceusState} (hwf : WellFormed st)
    {arrSlot dupSlot p : Nat} {obj : ArrObj}
    (hne : arrSlot ≠ dupSlot)
    (harrSlot : slotGet st.env arrSlot = some p)
    (harr : st.heap.arrs p = some obj) :
    slotElems (evalDropEdge st dupSlot) arrSlot = some obj.elems := by
  cases hdup : slotGet st.env dupSlot with
  | none => simp [evalDropEdge, hdup, slotElems, harrSlot, harr]
  | some q =>
    cases hq : st.heap.arrs q with
    | none => simp [evalDropEdge, hdup, hq, slotElems, harrSlot, harr]
    | some qobj =>
      have hslot_after : slotGet (slotSet st.env dupSlot none) arrSlot = some p := by
        rw [slotGet_slotSet_ne st.env none hne, harrSlot]
      by_cases hqp : p = q
      · subst hqp
        rw [harr] at hq
        cases hq
        have hrc_ge2 : 2 ≤ obj.rc := by
          have hrc_eq := hwf.rcExact p
          simp only [arrRcOf, harr, totalArrRefs] at hrc_eq
          have hlt_dup : dupSlot < st.env.length := WellFormed.slotGet_lt_len hdup
          have hrefs_set := envRefs_slotSet st.env dupSlot none p hlt_dup
          rw [hdup] at hrefs_set
          have hge1 : 1 ≤ envRefs (slotSet st.env dupSlot none) p :=
            envRefs_pos_of_slotGet hslot_after
          have hopt1 : optRef (some p) p = 1 := by simp [optRef]
          have hopt2 : optRef none p = 0 := by simp [optRef]
          rw [hopt1, hopt2] at hrefs_set
          omega
        have hnotle1 : ¬ (obj.rc ≤ 1) := by omega
        simp [evalDropEdge, hdup, harr, hnotle1, slotElems, hslot_after, ArrHeap.update]
      · by_cases hle1 : qobj.rc ≤ 1
        · simp [evalDropEdge, hdup, hq, hle1, slotElems, hslot_after, ArrHeap.update, hqp, harr]
        · simp [evalDropEdge, hdup, hq, hle1, slotElems, hslot_after, ArrHeap.update, hqp, harr]

/-! ============================================================================
    Part 5: End-to-End Soundness — Zero Extra Dup Edges, Unique-Owner O(1)
            Preservation, Functional Equivalence & Loop-Amortized Linear Bound
    ============================================================================ -/

/-- Theorem 5.1: Out-of-line execution on a uniquely owned array (`rc = 1`) preserves
    `WellFormed`, unique ownership (`rc = 1`), zero extra dup edges, zero COW clones,
    zero copy work, exact `cowMutCount ops` in-place `O(1)` mutations, and exact
    functional array contents. -/
theorem execOutOfLine_unique_sound
    {st : PerceusState} (hwf : WellFormed st)
    {arrSlot p : Nat} {obj : ArrObj} (ops : List CalleeOp)
    (hslot : slotGet st.env arrSlot = some p)
    (harr : st.heap.arrs p = some obj)
    (huniq : obj.rc = 1) :
    let st' := execOutOfLine st arrSlot ops
    WellFormed st' ∧
    slotGet st'.env arrSlot = some p ∧
    (∃ obj', st'.heap.arrs p = some obj' ∧
      obj'.rc = 1 ∧
      obj'.elems = applyListOps obj.elems (extractCowOps ops)) ∧
    st'.metrics.dupEdges = st.metrics.dupEdges ∧
    st'.metrics.cowInPlace = st.metrics.cowInPlace + cowMutCount ops ∧
    st'.metrics.cowClones = st.metrics.cowClones ∧
    st'.metrics.copyWork = st.metrics.copyWork := by
  induction ops generalizing st obj with
  | nil =>
    refine ⟨hwf, hslot, ⟨obj, harr, huniq, rfl⟩, rfl, ?_, rfl, rfl⟩
    simp [execOutOfLine, cowMutCount]
  | cons x xs ih =>
    cases x with
    | pureOp =>
      simpa [execOutOfLine, cowMutCount, extractCowOps] using ih hwf hslot harr huniq
    | otherCall =>
      simpa [execOutOfLine, cowMutCount, extractCowOps] using ih hwf hslot harr huniq
    | cow op =>
      have hwf1 : WellFormed (evalCowStep st arrSlot op) :=
        evalCowStep_unique_preserves_wf hwf op hslot harr huniq
      have hstep := evalCowStep_unique_inPlace st arrSlot p obj op hslot harr huniq
      rcases hstep with ⟨hslot1, ⟨obj1, harr1, huniq1, helems1⟩, hdup1, hinp1, hcl1, hcw1⟩
      have hrest := ih hwf1 hslot1 harr1 huniq1
      rcases hrest with ⟨hwf2, hslot2, ⟨obj2, harr2, huniq2, helems2⟩, hdup2, hinp2, hcl2, hcw2⟩
      simp only [execOutOfLine, cowMutCount, extractCowOps, applyListOps_cons]
      refine ⟨hwf2, hslot2, ⟨obj2, harr2, huniq2, ?_⟩, ?_, ?_, ?_, ?_⟩
      · rw [helems2, helems1]
      · omega
      · omega
      · omega
      · omega

/-- Theorem 5.2: General functional value soundness of `execOutOfLine` (both unique and shared). -/
theorem execOutOfLine_slotElems_sound
    {st : PerceusState} (hwf : WellFormed st)
    {arrSlot p : Nat} {obj : ArrObj} (ops : List CalleeOp)
    (hslot : slotGet st.env arrSlot = some p)
    (harr : st.heap.arrs p = some obj) :
    slotElems (execOutOfLine st arrSlot ops) arrSlot =
      some (applyListOps obj.elems (extractCowOps ops)) := by
  induction ops generalizing st p obj with
  | nil => simp [execOutOfLine, extractCowOps, applyListOps, slotElems, hslot, harr]
  | cons x xs ih =>
    cases x with
    | pureOp => simpa [execOutOfLine, extractCowOps] using ih hwf hslot harr
    | otherCall => simpa [execOutOfLine, extractCowOps] using ih hwf hslot harr
    | cow op =>
      have hwf1 := evalCowStep_preserves_wf hwf arrSlot op
      have helems1 := evalCowStep_slotElems_sound hwf op hslot harr
      unfold slotElems at helems1
      cases hslot1 : slotGet (evalCowStep st arrSlot op).env arrSlot with
      | none => simp [hslot1] at helems1
      | some p1 =>
        cases harr1 : (evalCowStep st arrSlot op).heap.arrs p1 with
        | none => simp [hslot1, harr1] at helems1
        | some obj1 =>
          simp [hslot1, harr1] at helems1
          have hrest := ih hwf1 hslot1 harr1
          simpa [execOutOfLine, extractCowOps, applyListOps_cons, helems1] using hrest

/-- Theorem 5.3 (MAIN SOUNDNESS THEOREM):
    Under `decidePgoInlineWithGuard`, for ANY caller callsite `cs`, ANY callee `g`,
    and ANY well-formed Perceus state `st` where `arrSlot` is uniquely owned (`rc = 1`):
      1. `WellFormed` is preserved.
      2. **Zero extra `rc_dup` edges** are inserted (`dupEdges` unchanged).
      3. **Zero `O(n)` COW clones** occur (`cowClones` unchanged).
      4. **Zero copy work** is incurred (`copyWork` unchanged).
      5. **Every** COW `push`/`set` in `g` executes on the `O(1)` in-place fast path
         (`cowInPlace` increases by exactly `cowMutCount g.ops`).
      6. Unique ownership (`rc = 1` at `arrSlot`) and exact functional array contents
         `applyListOps obj.elems (extractCowOps g.ops)` are preserved! -/
theorem pgo_cow_inline_guard_sound
    (cs : CallerCallsite) (g : CalleeIR)
    {st : PerceusState} (hwf : WellFormed st)
    {arrSlot dupSlot p : Nat} {obj : ArrObj}
    (hslot : slotGet st.env arrSlot = some p)
    (harr : st.heap.arrs p = some obj)
    (huniq : obj.rc = 1) :
    let st' := execGuarded cs g st arrSlot dupSlot
    WellFormed st' ∧
    slotGet st'.env arrSlot = some p ∧
    (∃ obj', st'.heap.arrs p = some obj' ∧
      obj'.rc = 1 ∧
      obj'.elems = applyListOps obj.elems (extractCowOps g.ops)) ∧
    st'.metrics.dupEdges = st.metrics.dupEdges ∧
    st'.metrics.cowInPlace = st.metrics.cowInPlace + cowMutCount g.ops ∧
    st'.metrics.cowClones = st.metrics.cowClones ∧
    st'.metrics.copyWork = st.metrics.copyWork := by
  dsimp only [execGuarded]
  cases hdec : decidePgoInlineWithGuard cs g with
  | inlineApproved =>
    have hsafe := guard_never_approves_unsafe_pair hdec
    have hcond : (hasLiveArrStruct cs && decide (cowMutCount g.ops ≥ 2)) = false := by
      cases hsafe with
      | inl hlt =>
        have hnotge : ¬ (cowMutCount g.ops ≥ 2) := by omega
        simp [hnotge]
      | inr hnlive => simp [hnlive]
    simp only [execInlined, hcond, Bool.false_eq_true, ↓reduceIte]
    exact execOutOfLine_unique_sound hwf g.ops hslot harr huniq
  | denyCryptoSafe => exact execOutOfLine_unique_sound hwf g.ops hslot harr huniq
  | denyRecursive => exact execOutOfLine_unique_sound hwf g.ops hslot harr huniq
  | denyColdCallsite => exact execOutOfLine_unique_sound hwf g.ops hslot harr huniq
  | denyCowStructGuard => exact execOutOfLine_unique_sound hwf g.ops hslot harr huniq
  | denyBudget => exact execOutOfLine_unique_sound hwf g.ops hslot harr huniq

/-- Theorem 5.4: Functional equivalence between guarded and unguarded PGO inlining.
    The COW inline guard NEVER alters the observable array value computed by the program. -/
theorem pgo_cow_inline_guard_value_equivalence
    (cs : CallerCallsite) (g : CalleeIR)
    {st : PerceusState} (hwf : WellFormed st)
    {arrSlot dupSlot p : Nat} {obj : ArrObj}
    (hslot : slotGet st.env arrSlot = some p)
    (hdup : slotGet st.env dupSlot = none)
    (hlt : dupSlot < st.env.length)
    (harr : st.heap.arrs p = some obj) :
    slotElems (execGuarded cs g st arrSlot dupSlot) arrSlot =
      slotElems (execUnguarded cs g st arrSlot dupSlot) arrSlot := by
  have hne : arrSlot ≠ dupSlot := by
    intro heq; subst heq; rw [hslot] at hdup; cases hdup
  have hguard_elems :
      slotElems (execGuarded cs g st arrSlot dupSlot) arrSlot =
        some (applyListOps obj.elems (extractCowOps g.ops)) := by
    unfold execGuarded
    cases hdec : decidePgoInlineWithGuard cs g with
    | inlineApproved =>
      have hsafe := guard_never_approves_unsafe_pair hdec
      have hcond : (hasLiveArrStruct cs && decide (cowMutCount g.ops ≥ 2)) = false := by
        cases hsafe with
        | inl hlt2 =>
          have hnotge : ¬ (cowMutCount g.ops ≥ 2) := by omega
          simp [hnotge]
        | inr hnlive => simp [hnlive]
      simp only [execInlined, hcond, Bool.false_eq_true, ↓reduceIte]
      exact execOutOfLine_slotElems_sound hwf g.ops hslot harr
    | denyCryptoSafe => exact execOutOfLine_slotElems_sound hwf g.ops hslot harr
    | denyRecursive => exact execOutOfLine_slotElems_sound hwf g.ops hslot harr
    | denyColdCallsite => exact execOutOfLine_slotElems_sound hwf g.ops hslot harr
    | denyCowStructGuard => exact execOutOfLine_slotElems_sound hwf g.ops hslot harr
    | denyBudget => exact execOutOfLine_slotElems_sound hwf g.ops hslot harr
  have hunguard_elems :
      slotElems (execUnguarded cs g st arrSlot dupSlot) arrSlot =
        some (applyListOps obj.elems (extractCowOps g.ops)) := by
    unfold execUnguarded
    cases decidePgoInlineUnguarded cs g with
    | inlineApproved =>
      unfold execInlined
      by_cases hcond : (hasLiveArrStruct cs && decide (cowMutCount g.ops ≥ 2)) = true
      · simp only [hcond, ↓reduceIte]
        have hd := evalDupEdge_spec hwf hslot hdup hlt harr
        rcases hd with ⟨hwf1, hslot1, _, ⟨obj1, harr1, _, helems1⟩, _⟩
        have hwf2 := execOutOfLine_preserves_wf hwf1 arrSlot g.ops
        have hbody := execOutOfLine_slotElems_sound hwf1 g.ops hslot1 harr1
        unfold slotElems at hbody
        cases hs2 : slotGet (execOutOfLine (evalDupEdge st arrSlot dupSlot) arrSlot g.ops).env arrSlot with
        | none => simp [hs2] at hbody
        | some p2 =>
          cases ha2 : (execOutOfLine (evalDupEdge st arrSlot dupSlot) arrSlot g.ops).heap.arrs p2 with
          | none => simp [hs2, ha2] at hbody
          | some obj2 =>
            simp [hs2, ha2] at hbody
            have hdrop := evalDropEdge_slotElems_ne hwf2 hne hs2 ha2
            rw [hdrop, hbody, helems1]
      · simp only [hcond]
        exact execOutOfLine_slotElems_sound hwf g.ops hslot harr
    | denyCryptoSafe => exact execOutOfLine_slotElems_sound hwf g.ops hslot harr
    | denyRecursive => exact execOutOfLine_slotElems_sound hwf g.ops hslot harr
    | denyColdCallsite => exact execOutOfLine_slotElems_sound hwf g.ops hslot harr
    | denyCowStructGuard => exact execOutOfLine_slotElems_sound hwf g.ops hslot harr
    | denyBudget => exact execOutOfLine_slotElems_sound hwf g.ops hslot harr
  rw [hguard_elems, hunguard_elems]

/-- Theorem 5.5: Lower bound on the damage caused by unguarded inlining when a callee
    with `≥ 2` COW mutations is inlined into a caller holding a live array-bearing struct. -/
theorem unguarded_inline_causes_dup_and_clone
    (cs : CallerCallsite) (g : CalleeIR)
    {st : PerceusState} (hwf : WellFormed st)
    {arrSlot dupSlot p : Nat} {obj : ArrObj}
    (hbase : BasePgoGatesPass cs g)
    (hcow : cowMutCount g.ops ≥ 2)
    (hlive : hasLiveArrStruct cs = true)
    (hslot : slotGet st.env arrSlot = some p)
    (hdup : slotGet st.env dupSlot = none)
    (hlt : dupSlot < st.env.length)
    (harr : st.heap.arrs p = some obj)
    (huniq : obj.rc = 1) :
    let st' := execUnguarded cs g st arrSlot dupSlot
    st'.metrics.dupEdges ≥ st.metrics.dupEdges + 1 ∧
    st'.metrics.cowClones ≥ st.metrics.cowClones + 1 ∧
    st'.metrics.copyWork ≥ st.metrics.copyWork + obj.elems.length := by
  have aux : ∀ (ops : List CalleeOp) (s : PerceusState) (o : ArrObj),
      cowMutCount ops ≥ 1 →
      slotGet s.env arrSlot = some p →
      s.heap.arrs p = some o →
      o.rc ≥ 2 →
      (execOutOfLine s arrSlot ops).metrics.cowClones ≥ s.metrics.cowClones + 1 ∧
      (execOutOfLine s arrSlot ops).metrics.copyWork ≥ s.metrics.copyWork + o.elems.length := by
    intro ops
    induction ops with
    | nil =>
      intro s o hcnt _ _ _
      simp [cowMutCount] at hcnt
    | cons x xs ih =>
      intro s o hcnt hs ha hsh
      cases x with
      | pureOp => simpa [execOutOfLine, cowMutCount] using ih s o hcnt hs ha hsh
      | otherCall => simpa [execOutOfLine, cowMutCount] using ih s o hcnt hs ha hsh
      | cow op =>
        simp only [execOutOfLine]
        have hc := evalCowStep_shared_clones s arrSlot p o op hs ha hsh
        rcases hc with ⟨_, _, _, _, hcl1, hcw1⟩
        have hmono := execOutOfLine_metrics_mono (evalCowStep s arrSlot op) arrSlot xs
        omega
  rcases hbase with ⟨hc1, hc2, hr, hco1, hco2, hbl, heff⟩
  have hbl0 : (g.budgetLimit == 0) = false := by
    cases h : (g.budgetLimit == 0)
    · rfl
    · have : g.budgetLimit = 0 := eq_of_beq h; omega
  have hgt : ¬ (g.effectiveCost > g.budgetLimit) := by omega
  have hdec : decidePgoInlineUnguarded cs g = .inlineApproved := by
    simp [decidePgoInlineUnguarded, hc1, hc2, hr, hco1, hco2, hbl0, hgt]
  dsimp only
  simp only [execUnguarded, hdec, execInlined, hlive, hcow, decide_true, Bool.and_self, ↓reduceIte]
  rw [evalDropEdge_metrics]
  have hd := evalDupEdge_spec hwf hslot hdup hlt harr
  rcases hd with ⟨_, hslot1, _, ⟨obj1, harr1, hrc1, helems1⟩, hdup1, _, hcl1, hcw1⟩
  have hsh1 : obj1.rc ≥ 2 := by omega
  have hmono := execOutOfLine_metrics_mono (evalDupEdge st arrSlot dupSlot) arrSlot g.ops
  have hcl_cw := aux g.ops (evalDupEdge st arrSlot dupSlot) obj1 (by omega) hslot1 harr1 hsh1
  rw [helems1] at hcl_cw
  omega

/-- Repeatedly execute `execGuarded` for `T` loop iterations on `arrSlot`. -/
def execGuardedLoop (T : Nat) (cs : CallerCallsite) (g : CalleeIR)
    (st : PerceusState) (arrSlot dupSlot : Nat) : PerceusState :=
  match T with
  | 0 => st
  | k + 1 => execGuardedLoop k cs g (execGuarded cs g st arrSlot dupSlot) arrSlot dupSlot

/-- Repeatedly execute `execUnguarded` for `T` loop iterations on `arrSlot`. -/
def execUnguardedLoop (T : Nat) (cs : CallerCallsite) (g : CalleeIR)
    (st : PerceusState) (arrSlot dupSlot : Nat) : PerceusState :=
  match T with
  | 0 => st
  | k + 1 => execUnguardedLoop k cs g (execUnguarded cs g st arrSlot dupSlot) arrSlot dupSlot

/-- Theorem 5.6 (Multi-Iteration Loop-Amortized `O(1)` Bound):
    Over `T` loop iterations, `execGuardedLoop` preserves `WellFormed` and unique ownership,
    inserts `0` extra dup edges, performs `0` COW clones, incurs `0` copy work, and executes
    all `T * cowMutCount g.ops` mutations in-place in `O(1)`! -/
theorem pgo_cow_inline_guard_loop_sound
    (T : Nat) (cs : CallerCallsite) (g : CalleeIR)
    {st : PerceusState} (hwf : WellFormed st)
    {arrSlot dupSlot p : Nat} {obj : ArrObj}
    (hslot : slotGet st.env arrSlot = some p)
    (harr : st.heap.arrs p = some obj)
    (huniq : obj.rc = 1) :
    let st' := execGuardedLoop T cs g st arrSlot dupSlot
    WellFormed st' ∧
    slotGet st'.env arrSlot = some p ∧
    (∃ obj', st'.heap.arrs p = some obj' ∧ obj'.rc = 1) ∧
    st'.metrics.dupEdges = st.metrics.dupEdges ∧
    st'.metrics.cowInPlace = st.metrics.cowInPlace + T * cowMutCount g.ops ∧
    st'.metrics.cowClones = st.metrics.cowClones ∧
    st'.metrics.copyWork = st.metrics.copyWork := by
  induction T generalizing st obj with
  | zero =>
    refine ⟨hwf, hslot, ⟨obj, harr, huniq⟩, rfl, ?_, rfl, rfl⟩
    simp [execGuardedLoop]
  | succ k ih =>
    simp only [execGuardedLoop]
    have h1 := pgo_cow_inline_guard_sound cs g hwf hslot harr huniq (dupSlot := dupSlot)
    rcases h1 with ⟨hwf1, hslot1, ⟨obj1, harr1, huniq1, _⟩, hdup1, hinp1, hcl1, hcw1⟩
    have h2 := ih hwf1 hslot1 harr1 huniq1
    rcases h2 with ⟨hwf2, hslot2, ⟨obj2, harr2, huniq2⟩, hdup2, hinp2, hcl2, hcw2⟩
    refine ⟨hwf2, hslot2, ⟨obj2, harr2, huniq2⟩, ?_, ?_, ?_, ?_⟩
    · omega
    · rw [Nat.succ_mul]; omega
    · omega
    · omega

/-! ============================================================================
    Part 6: Concrete Executable / Decidable Negative-Control Counterexamples (`¬ ...`)
    ============================================================================ -/

/-- Helper to construct a concrete 1-array well-formed state with `arrSlot = 0`,
    empty `dupSlot = 1`, initial elements `xs`, and `rc = 1`. -/
def mkUniqueState (xs : List Int) : PerceusState where
  heap :=
    { arrs := fun p => if p = 0 then some { rc := 1, elems := xs, cap := xs.length + 4 } else none
      nextArr := 1 }
  env := [some 0, none]
  liveStructs := []
  metrics := CostMetrics.zero

/-- Helper to construct a concrete 1-array well-formed state where the array is ALREADY
    shared (`rc = 2`, held in both `slot 0` and a live struct field). -/
def mkSharedState (xs : List Int) : PerceusState where
  heap :=
    { arrs := fun p => if p = 0 then some { rc := 2, elems := xs, cap := xs.length + 4 } else none
      nextArr := 1 }
  env := [some 0, none]
  liveStructs := [{ arrFields := [0] }]
  metrics := CostMetrics.zero

theorem mkUniqueState_wf (xs : List Int) : WellFormed (mkUniqueState xs) := by
  constructor
  · intro p hp
    dsimp only [mkUniqueState] at hp ⊢
    have hne : p ≠ 0 := by omega
    simp [hne]
  · intro p obj h
    dsimp only [mkUniqueState] at h
    by_cases hp : p = 0
    · subst hp; simp only [↓reduceIte] at h; cases h; dsimp only; omega
    · simp only [hp, ↓reduceIte] at h; cases h
  · intro p
    by_cases hp : p = 0
    · subst hp; simp [mkUniqueState, arrRcOf, totalArrRefs, envRefs, optRef, structListRefs]
    · simp [mkUniqueState, arrRcOf, totalArrRefs, envRefs, optRef, structListRefs, hp, Ne.symm hp]
  · intro p obj h
    dsimp only [mkUniqueState] at h
    by_cases hp : p = 0
    · subst hp; simp only [↓reduceIte] at h; cases h; dsimp only; omega
    · simp only [hp, ↓reduceIte] at h; cases h

theorem mkSharedState_wf (xs : List Int) : WellFormed (mkSharedState xs) := by
  constructor
  · intro p hp
    dsimp only [mkSharedState] at hp ⊢
    have hne : p ≠ 0 := by omega
    simp [hne]
  · intro p obj h
    dsimp only [mkSharedState] at h
    by_cases hp : p = 0
    · subst hp; simp only [↓reduceIte] at h; cases h; dsimp only; omega
    · simp only [hp, ↓reduceIte] at h; cases h
  · intro p
    by_cases hp : p = 0
    · subst hp
      simp [mkSharedState, arrRcOf, totalArrRefs, envRefs, optRef, structListRefs, fieldRefs]
    · simp [mkSharedState, arrRcOf, totalArrRefs, envRefs, optRef, structListRefs, fieldRefs,
        hp, Ne.symm hp]
  · intro p obj h
    dsimp only [mkSharedState] at h
    by_cases hp : p = 0
    · subst hp; simp only [↓reduceIte] at h; cases h; dsimp only; omega
    · simp only [hp, ↓reduceIte] at h; cases h

/-- Concrete caller holding a live array-bearing struct `{ header: scalar, buf: [int] }`. -/
def sampleLiveStructCaller : CallerCallsite where
  liveBindings :=
    [ { varId := 1, ty := .scalar, isLiveAcrossCall := true }
    , { varId := 2, ty := .structTy [.scalar, .arr], isLiveAcrossCall := true } ]
  isCryptoSafe := false
  isColdCall := false

/-- Concrete caller holding a *nested* live array-bearing struct `Outer { inner: Inner { buf: [int] } }`. -/
def sampleNestedStructCaller : CallerCallsite where
  liveBindings :=
    [ { varId := 10, ty := .structTy [.scalar, .structTy [.arr]], isLiveAcrossCall := true } ]
  isCryptoSafe := false
  isColdCall := false

/-- Concrete caller holding an array-bearing struct that is DEAD across the callsite. -/
def sampleDeadStructCaller : CallerCallsite where
  liveBindings :=
    [ { varId := 2, ty := .structTy [.scalar, .arr], isLiveAcrossCall := false } ]
  isCryptoSafe := false
  isColdCall := false

/-- Concrete callee with 2 COW array-mutating calls (`push 99`, `set 0 42`). -/
def sampleTwoCowCallee : CalleeIR where
  ops := [.pureOp, .cow (.push 99), .pureOp, .cow (.set 0 42)]
  isCryptoSafe := false
  isRecursive := false
  isCold := false
  effectiveCost := 12
  budgetLimit := 64

/-- Concrete callee with 1 COW array-mutating call (`push 99`). -/
def sampleOneCowCallee : CalleeIR where
  ops := [.pureOp, .cow (.push 99)]
  isCryptoSafe := false
  isRecursive := false
  isCold := false
  effectiveCost := 8
  budgetLimit := 64

/-- Concrete initial 4-element array `[10, 20, 30, 40]`. -/
def sampleArr4 : List Int := [10, 20, 30, 40]

/-- Negative Control 1: Dropping the COW inline guard breaks zero-dup and zero-clone soundness. -/
theorem neg_ctrl_drop_guard_breaks_zero_dup_and_clone :
    ¬ (∀ cs g st arrSlot dupSlot,
        WellFormed st →
        UniqueOwnerAt st arrSlot →
        (execUnguarded cs g st arrSlot dupSlot).metrics.dupEdges = st.metrics.dupEdges ∧
        (execUnguarded cs g st arrSlot dupSlot).metrics.cowClones = st.metrics.cowClones ∧
        (execUnguarded cs g st arrSlot dupSlot).metrics.copyWork = st.metrics.copyWork) := by
  intro hall
  have hwf : WellFormed (mkUniqueState sampleArr4) := mkUniqueState_wf sampleArr4
  have huniq : UniqueOwnerAt (mkUniqueState sampleArr4) 0 :=
    ⟨0, { rc := 1, elems := sampleArr4, cap := sampleArr4.length + 4 }, rfl, rfl, rfl⟩
  have hbad := hall sampleLiveStructCaller sampleTwoCowCallee (mkUniqueState sampleArr4) 0 1 hwf huniq
  have hactual : (execUnguarded sampleLiveStructCaller sampleTwoCowCallee
      (mkUniqueState sampleArr4) 0 1).metrics.dupEdges = 1 := by decide
  have hzero : (mkUniqueState sampleArr4).metrics.dupEdges = 0 := rfl
  omega

/-- Concrete metrics witness for Negative Control 1: unguarded inlining incurs `dupEdges = 1`,
    `cowClones = 1`, `copyWork = 4`, and only `1` in-place op out of `2`. -/
theorem neg_ctrl_drop_guard_exact_metrics :
    (execUnguarded sampleLiveStructCaller sampleTwoCowCallee
      (mkUniqueState sampleArr4) 0 1).metrics =
      { dupEdges := 1, cowInPlace := 1, cowClones := 1, copyWork := 4 } := by
  decide

/-- Positive control on the exact same input: guarded execution has `dupEdges = 0`,
    `cowClones = 0`, `copyWork = 0`, and all `2` COW ops execute in-place in `O(1)`. -/
theorem pos_ctrl_guarded_exact_metrics :
    (execGuarded sampleLiveStructCaller sampleTwoCowCallee
      (mkUniqueState sampleArr4) 0 1).metrics =
      { dupEdges := 0, cowInPlace := 2, cowClones := 0, copyWork := 0 } := by
  decide

/-- Negative Control 2: Weakening the COW threshold from `≥ 2` to `≥ 3` breaks soundness. -/
theorem neg_ctrl_threshold_3_breaks_soundness :
    ¬ (∀ cs g st arrSlot dupSlot,
        WellFormed st →
        UniqueOwnerAt st arrSlot →
        (execWithThreshold 3 cs g st arrSlot dupSlot).metrics.cowClones = st.metrics.cowClones) := by
  intro hall
  have hwf : WellFormed (mkUniqueState sampleArr4) := mkUniqueState_wf sampleArr4
  have huniq : UniqueOwnerAt (mkUniqueState sampleArr4) 0 :=
    ⟨0, { rc := 1, elems := sampleArr4, cap := sampleArr4.length + 4 }, rfl, rfl, rfl⟩
  have hbad := hall sampleLiveStructCaller sampleTwoCowCallee (mkUniqueState sampleArr4) 0 1 hwf huniq
  have hactual : (execWithThreshold 3 sampleLiveStructCaller sampleTwoCowCallee
      (mkUniqueState sampleArr4) 0 1).metrics.cowClones = 1 := by decide
  have hzero : (mkUniqueState sampleArr4).metrics.cowClones = 0 := rfl
  omega

/-- Negative Control 3: Replacing recursive `containsArr` with a shallow (1-level) field check
    misses nested array-bearing structs (`Outer { inner: Inner { buf: [int] } }`). -/
def shallowHasArrField : ValType → Bool
  | .structTy fields => fields.any ValType.isArr
  | _ => false

def shallowLiveArrStruct (cs : CallerCallsite) : Bool :=
  cs.liveBindings.any (fun b => b.isLiveAcrossCall && shallowHasArrField b.ty)

def decideShallowGuard (cs : CallerCallsite) (g : CalleeIR) : PgoInlineDecision :=
  if cs.isCryptoSafe || g.isCryptoSafe then .denyCryptoSafe
  else if g.isRecursive then .denyRecursive
  else if cs.isColdCall || g.isCold then .denyColdCallsite
  else if cowMutCount g.ops ≥ 2 && shallowLiveArrStruct cs then .denyCowStructGuard
  else if g.budgetLimit == 0 || g.effectiveCost > g.budgetLimit then .denyBudget
  else .inlineApproved

def execShallowGuard (cs : CallerCallsite) (g : CalleeIR)
    (st : PerceusState) (arrSlot dupSlot : Nat) : PerceusState :=
  match decideShallowGuard cs g with
  | .inlineApproved => execInlined st arrSlot dupSlot (hasLiveArrStruct cs) g.ops
  | _ => execOutOfLine st arrSlot g.ops

theorem neg_ctrl_shallow_struct_check_misses_nested :
    decideShallowGuard sampleNestedStructCaller sampleTwoCowCallee = .inlineApproved ∧
    decidePgoInlineWithGuard sampleNestedStructCaller sampleTwoCowCallee = .denyCowStructGuard ∧
    (execShallowGuard sampleNestedStructCaller sampleTwoCowCallee
      (mkUniqueState sampleArr4) 0 1).metrics.cowClones = 1 ∧
    (execGuarded sampleNestedStructCaller sampleTwoCowCallee
      (mkUniqueState sampleArr4) 0 1).metrics.cowClones = 0 := by
  decide

theorem neg_ctrl_shallow_struct_check_breaks_soundness :
    ¬ (∀ cs g st arrSlot dupSlot,
        WellFormed st →
        UniqueOwnerAt st arrSlot →
        (execShallowGuard cs g st arrSlot dupSlot).metrics.dupEdges = st.metrics.dupEdges) := by
  intro hall
  have hwf : WellFormed (mkUniqueState sampleArr4) := mkUniqueState_wf sampleArr4
  have huniq : UniqueOwnerAt (mkUniqueState sampleArr4) 0 :=
    ⟨0, { rc := 1, elems := sampleArr4, cap := sampleArr4.length + 4 }, rfl, rfl, rfl⟩
  have hbad := hall sampleNestedStructCaller sampleTwoCowCallee (mkUniqueState sampleArr4) 0 1 hwf huniq
  have hactual : (execShallowGuard sampleNestedStructCaller sampleTwoCowCallee
      (mkUniqueState sampleArr4) 0 1).metrics.dupEdges = 1 := by decide
  have hzero : (mkUniqueState sampleArr4).metrics.dupEdges = 0 := rfl
  omega

/-- Negative Control 4: Dropping the `UniqueOwnerAt` (`rc = 1`) precondition breaks zero-clone
    preservation even when the COW inline guard is active. -/
theorem neg_ctrl_shared_initial_rc_breaks_zero_clone :
    ¬ (∀ cs g st arrSlot dupSlot,
        WellFormed st →
        (execGuarded cs g st arrSlot dupSlot).metrics.cowClones = st.metrics.cowClones) := by
  intro hall
  have hwf : WellFormed (mkSharedState sampleArr4) := mkSharedState_wf sampleArr4
  have hbad := hall sampleLiveStructCaller sampleTwoCowCallee (mkSharedState sampleArr4) 0 1 hwf
  have hactual : (execGuarded sampleLiveStructCaller sampleTwoCowCallee
      (mkSharedState sampleArr4) 0 1).metrics.cowClones = 1 := by decide
  have hzero : (mkSharedState sampleArr4).metrics.cowClones = 0 := rfl
  omega

/-- Negative Control 5: Liveness precision — a dead array-bearing struct does NOT trigger
    `.denyCowStructGuard`, whereas marking it live-across-call flips the guard to deny. -/
theorem neg_ctrl_liveness_flag_controls_guard :
    decidePgoInlineWithGuard sampleDeadStructCaller sampleTwoCowCallee = .inlineApproved ∧
    decidePgoInlineWithGuard sampleLiveStructCaller sampleTwoCowCallee = .denyCowStructGuard ∧
    (execGuarded sampleDeadStructCaller sampleTwoCowCallee
      (mkUniqueState sampleArr4) 0 1).metrics =
      { dupEdges := 0, cowInPlace := 2, cowClones := 0, copyWork := 0 } := by
  decide

/-- Negative Control 6: Multi-iteration loop blowup without the guard (`T = 5` iterations).
    Guarded loop: `0` dups, `0` clones, `0` copy work, `10` in-place `O(1)` mutations.
    Unguarded loop: `5` extra dups, `5` `O(n)` clones, `30` element copies (`4+5+6+7+8 = 30`). -/
theorem neg_ctrl_unguarded_loop_5_blowup :
    (execGuardedLoop 5 sampleLiveStructCaller sampleTwoCowCallee
      (mkUniqueState sampleArr4) 0 1).metrics =
      { dupEdges := 0, cowInPlace := 10, cowClones := 0, copyWork := 0 } ∧
    (execUnguardedLoop 5 sampleLiveStructCaller sampleTwoCowCallee
      (mkUniqueState sampleArr4) 0 1).metrics =
      { dupEdges := 5, cowInPlace := 5, cowClones := 5, copyWork := 30 } := by
  decide

theorem neg_ctrl_unguarded_loop_breaks_zero_copy_work :
    ¬ (∀ T cs g st arrSlot dupSlot,
        WellFormed st →
        UniqueOwnerAt st arrSlot →
        (execUnguardedLoop T cs g st arrSlot dupSlot).metrics.copyWork = st.metrics.copyWork) := by
  intro hall
  have hwf : WellFormed (mkUniqueState sampleArr4) := mkUniqueState_wf sampleArr4
  have huniq : UniqueOwnerAt (mkUniqueState sampleArr4) 0 :=
    ⟨0, { rc := 1, elems := sampleArr4, cap := sampleArr4.length + 4 }, rfl, rfl, rfl⟩
  have hbad := hall 5 sampleLiveStructCaller sampleTwoCowCallee (mkUniqueState sampleArr4) 0 1 hwf huniq
  have hactual : (execUnguardedLoop 5 sampleLiveStructCaller sampleTwoCowCallee
      (mkUniqueState sampleArr4) 0 1).metrics.copyWork = 30 := by decide
  have hzero : (mkUniqueState sampleArr4).metrics.copyWork = 0 := rfl
  omega

/-! ============================================================================
    Part 7: Kernel-Checked Executable Boundary Witnesses (`decide`)
    ============================================================================ -/

/-- Witness 7.1: All six `PgoInlineDecision` outcomes are reachable and decidable. -/
theorem witness_all_six_decisions :
    decidePgoInlineWithGuard sampleLiveStructCaller sampleOneCowCallee = .inlineApproved ∧
    decidePgoInlineWithGuard sampleLiveStructCaller sampleTwoCowCallee = .denyCowStructGuard ∧
    decidePgoInlineWithGuard { sampleLiveStructCaller with isCryptoSafe := true } sampleOneCowCallee =
      .denyCryptoSafe ∧
    decidePgoInlineWithGuard sampleLiveStructCaller { sampleOneCowCallee with isRecursive := true } =
      .denyRecursive ∧
    decidePgoInlineWithGuard sampleLiveStructCaller { sampleOneCowCallee with isCold := true } =
      .denyColdCallsite ∧
    decidePgoInlineWithGuard sampleLiveStructCaller
      { sampleOneCowCallee with effectiveCost := 100, budgetLimit := 64 } = .denyBudget := by
  decide

/-- Witness 7.2: Guarded and unguarded execution compute identical final array elements
    `[42, 20, 30, 40, 99]` on `sampleArr4`, while guarded avoids all dup/clone overhead. -/
theorem witness_guarded_vs_unguarded_same_elems :
    slotElems (execGuarded sampleLiveStructCaller sampleTwoCowCallee
      (mkUniqueState sampleArr4) 0 1) 0 = some [42, 20, 30, 40, 99] ∧
    slotElems (execUnguarded sampleLiveStructCaller sampleTwoCowCallee
      (mkUniqueState sampleArr4) 0 1) 0 = some [42, 20, 30, 40, 99] := by
  decide

/-- Witness 7.3: Threshold boundary sweep (`cowMutCount = 0, 1, 2, 3`) with a live struct. -/
theorem witness_threshold_boundary_sweep :
    decidePgoInlineWithGuard sampleLiveStructCaller { sampleOneCowCallee with ops := [.pureOp] } =
      .inlineApproved ∧
    decidePgoInlineWithGuard sampleLiveStructCaller sampleOneCowCallee = .inlineApproved ∧
    decidePgoInlineWithGuard sampleLiveStructCaller sampleTwoCowCallee = .denyCowStructGuard ∧
    decidePgoInlineWithGuard sampleLiveStructCaller
      { sampleTwoCowCallee with ops := [.cow (.push 1), .cow (.push 2), .cow (.set 0 3)] } =
      .denyCowStructGuard := by
  decide

/-- Witness 7.4: Deeply nested 3-level array-bearing struct detection. -/
theorem witness_deep_nested_struct_containsArr :
    (ValType.structTy [.scalar, .structTy [.scalar, .structTy [.arr]]]).isArrBearingStruct = true ∧
    (ValType.structTy [.scalar, .structTy [.scalar, .structTy [.scalar]]]).isArrBearingStruct = false := by
  decide

end ZedVerify.PgoCowInlineGuardSound
