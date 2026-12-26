/-
  Wave 75 — Formal Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/OptWithChainRecordFusionSound.lean

  Chained `with` Record Update Fusion Soundness:
    `(r with { f1 = v1 }) with { f2 = v2 }`  ==>  single fused record build

  Formalizes and machine-proves that fusing consecutive record `with` updates
  into a single record build (respecting right-wins override when `f1 == f2`)
  yields an identical record value, preserves observable traces and live-out
  registers, and strictly eliminates the intermediate heap allocation:

    1. Record Value Algebra & Right-Wins Update Semantics:
       - `FieldId`, `Val`, `RecordVal`, `FieldUpdate`, `setFieldAt`
       - `applySingleUpdate`, `applyMultiUpdate`, `fuseUpdatePair`, `fuseUpdateList`
       - Exact right-wins override (`setFieldAt_same`,
         `applySingleUpdate_twice_same_field_right_wins`)
       - Disjoint commutation (`setFieldAt_comm`)
       - Pair and arbitrary N-step chain fusion value equivalence
         (`applySingleUpdate_twice_eq_fusePair`, `applyMultiUpdate_fuseUpdateList_eq`)
       - Length monotonicity, duplicate-freedom, and idempotence of `fuseUpdateList`.

    2. SSA IR Operational Semantics with Explicit Heap & Allocation Counter:
       - Pure & effectful expressions (`Expr`: `const`, `var`, `add`, `readField`, `effectOp`)
       - SSA instructions (`Instr`: `allocRec`, `recWith`, `loadField`, `aliasCheck`)
       - Append-only heap state (`ExecState`) with explicit `allocCount`, `trace`, `trapped`
       - Heap pointer well-formedness invariant (`StateWF`) preserved by `execInstr`/`execBlock`
       - Pointer-agnostic observational equivalence (`DerefVal`, `derefVal`, `ObsEquiv`).

    3. Static Fusion Eligibility Gate & Compiler Pass:
       - Decidable eligibility gate `canFuseWithPair` checking:
         chain linkage (`base2 == t1`), no data dependence (`!exprUsesReg t1 e2`),
         dead intermediate (`t2 == t1 || !regUsedInBlock t1 rest`),
         right-wins purity (`f1 != f2 || exprIsPure e1`), and pointer-identity opacity.
       - Pair fusion rewrite `fusePairExprs` and block-level pass `fuseBlockOnce`.

    4. Main Soundness & Allocation-Elimination Theorems:
       - `with_chain_pair_fusion_sound`: exact record parity, trace parity, trap parity,
         live-out register parity, and exact allocation reduction (`alloc + 1` vs `alloc + 2`).
       - `execInstr_obsEquiv_congr` & `execBlock_obsEquiv_dead_reg`: pointer-agnostic
         observational congruence and allocation-difference preservation over continuations.
       - `fuseBlockOnce_head_sound`: end-to-end block-level soundness and allocation elimination.
       - `with_chain_n_fusion_sound`: N-step pure chain fusion reduces `n` allocations to `1`
         while producing the bit-exact same record.

    5. Executable Kernel-Checked Positive Witnesses & Negative-Control Counterexamples:
       - 4 positive witnesses (disjoint fields, right-wins same-field override,
         register-reusing chain with downstream field loads, 4-step multi-override chain).
       - 5 negative-control counterexamples proving why dropping each precondition
         (dead intermediate, no data dependence in `e2`, purity of overwritten `e1`,
         right-wins ordering, pointer-identity opacity) breaks soundness.

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/OptWithChainRecordFusionSound.lean
-/

namespace ZedVerify.OptWithChainRecordFusionSound

/-! ## Section 1: Record Value Algebra & Right-Wins Update Semantics -/

/-- Zero-based field index inside a record layout. -/
abbrev FieldId := Nat

/-- Scalar machine word stored in record fields and scalar registers. -/
abbrev Val := Int

/-- SSA virtual register identifier. -/
abbrev RegId := Nat

/-- Heap object index in the append-only record heap. -/
abbrev HeapAddr := Nat

/-- Nominal record type tag. -/
abbrev TypeTag := Nat

/-- Runtime record value: type tag plus dense positional field array. -/
structure RecordVal where
  tag    : TypeTag
  fields : List Val
  deriving DecidableEq, Repr

/-- A single evaluated field update `{ field = value }`. -/
structure FieldUpdate where
  field : FieldId
  value : Val
  deriving DecidableEq, Repr

/-- Total, length-preserving positional update on a field list. -/
def setFieldAt : List Val → Nat → Val → List Val
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: setFieldAt xs n v

theorem setFieldAt_length (xs : List Val) (i : Nat) (v : Val) :
    (setFieldAt xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k => simp [setFieldAt, ih]

theorem setFieldAt_getElem?_eq (xs : List Val) (i : Nat) (v : Val) (h : i < xs.length) :
    (setFieldAt xs i v)[i]? = some v := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [setFieldAt, List.getElem?_cons_succ]
      apply ih
      simp only [List.length_cons] at h
      omega

theorem setFieldAt_getElem?_ne (xs : List Val) (i j : Nat) (v : Val) (hne : j ≠ i) :
    (setFieldAt xs i v)[j]? = xs[j]? := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ k => rfl
    | succ m =>
      cases j with
      | zero => rfl
      | succ k =>
        simp only [setFieldAt, List.getElem?_cons_succ]
        apply ih
        omega

/-- Right-wins override law: overwriting the same index twice keeps the second value. -/
theorem setFieldAt_same (xs : List Val) (i : Nat) (v1 v2 : Val) :
    setFieldAt (setFieldAt xs i v1) i v2 = setFieldAt xs i v2 := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k => simp [setFieldAt, ih]

/-- Disjoint commutation law: updates to distinct indices commute. -/
theorem setFieldAt_comm (xs : List Val) (i j : Nat) (v1 v2 : Val) (hne : i ≠ j) :
    setFieldAt (setFieldAt xs i v1) j v2 = setFieldAt (setFieldAt xs j v2) i v1 := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ k => rfl
    | succ m =>
      cases j with
      | zero => rfl
      | succ k =>
        simp only [setFieldAt]
        congr 1
        apply ih
        omega

/-- Apply one field update to a record value. -/
def applySingleUpdate (r : RecordVal) (u : FieldUpdate) : RecordVal :=
  { r with fields := setFieldAt r.fields u.field u.value }

/-- Apply a list of field updates left-to-right (later updates override earlier ones). -/
def applyMultiUpdate (r : RecordVal) (us : List FieldUpdate) : RecordVal :=
  us.foldl applySingleUpdate r

@[simp] theorem applyMultiUpdate_nil (r : RecordVal) :
    applyMultiUpdate r [] = r := rfl

@[simp] theorem applyMultiUpdate_cons (r : RecordVal) (u : FieldUpdate) (us : List FieldUpdate) :
    applyMultiUpdate r (u :: us) = applyMultiUpdate (applySingleUpdate r u) us := rfl

theorem applyMultiUpdate_append (r : RecordVal) (us1 us2 : List FieldUpdate) :
    applyMultiUpdate r (us1 ++ us2) = applyMultiUpdate (applyMultiUpdate r us1) us2 := by
  induction us1 generalizing r with
  | nil => rfl
  | cons u us ih =>
    simp only [List.cons_append, applyMultiUpdate_cons]
    exact ih (applySingleUpdate r u)

theorem applySingleUpdate_fields_length (r : RecordVal) (u : FieldUpdate) :
    (applySingleUpdate r u).fields.length = r.fields.length :=
  setFieldAt_length r.fields u.field u.value

theorem applyMultiUpdate_fields_length (r : RecordVal) (us : List FieldUpdate) :
    (applyMultiUpdate r us).fields.length = r.fields.length := by
  induction us generalizing r with
  | nil => rfl
  | cons u us ih =>
    simp only [applyMultiUpdate_cons]
    rw [ih, applySingleUpdate_fields_length]

/-- Fuse two consecutive field updates respecting right-wins override when `u1.field == u2.field`. -/
def fuseUpdatePair (u1 u2 : FieldUpdate) : List FieldUpdate :=
  if u1.field == u2.field then [u2] else [u1, u2]

/-- Core pair-fusion value identity: `(r with { f1 = v1 }) with { f2 = v2 }` equals
    `r with fuseUpdatePair u1 u2`. -/
theorem applySingleUpdate_twice_eq_fusePair (r : RecordVal) (u1 u2 : FieldUpdate) :
    applySingleUpdate (applySingleUpdate r u1) u2 =
      applyMultiUpdate r (fuseUpdatePair u1 u2) := by
  unfold fuseUpdatePair
  by_cases h : u1.field = u2.field
  · simp only [beq_iff_eq, h, ↓reduceIte, applyMultiUpdate_cons, applyMultiUpdate_nil]
    unfold applySingleUpdate
    simp only [h, setFieldAt_same]
  · simp only [beq_iff_eq, h, ↓reduceIte, applyMultiUpdate_cons, applyMultiUpdate_nil]

/-- Explicit right-wins override corollary when `u1.field = u2.field`. -/
theorem applySingleUpdate_twice_same_field_right_wins
    (r : RecordVal) (u1 u2 : FieldUpdate) (h : u1.field = u2.field) :
    applySingleUpdate (applySingleUpdate r u1) u2 = applySingleUpdate r u2 := by
  rw [applySingleUpdate_twice_eq_fusePair]
  simp [fuseUpdatePair, h]

/-- Predicate checking whether a field index occurs in an update list. -/
def hasField (f : FieldId) : List FieldUpdate → Bool
  | [] => false
  | u :: us => (u.field == f) || hasField f us

/-- Predicate checking that all field indices in an update list are pairwise distinct. -/
def noDupFields : List FieldUpdate → Bool
  | [] => true
  | u :: us => !hasField u.field us && noDupFields us

/-- Right-wins deduplication of an arbitrary update chain: drops any update overridden
    by a later update to the same field. -/
def fuseUpdateList : List FieldUpdate → List FieldUpdate
  | [] => []
  | u :: us =>
    let rest := fuseUpdateList us
    if hasField u.field rest then rest else u :: rest

theorem hasField_fuseUpdateList (f : FieldId) (us : List FieldUpdate) :
    hasField f (fuseUpdateList us) = hasField f us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [fuseUpdateList]
    by_cases h : hasField u.field (fuseUpdateList us) = true
    · simp only [h, ↓reduceIte, hasField]
      by_cases hf : u.field = f
      · subst hf
        simp [h]
      · simp [hf, ih]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, hasField, ih]

theorem applySingleUpdate_comm_of_not_hasField
    (r : RecordVal) (u : FieldUpdate) (us : List FieldUpdate)
    (h : hasField u.field us = false) :
    applyMultiUpdate (applySingleUpdate r u) us =
      applySingleUpdate (applyMultiUpdate r us) u := by
  induction us generalizing r with
  | nil => rfl
  | cons u' us ih =>
    simp only [hasField, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    rcases h with ⟨hne, hrest⟩
    simp only [applyMultiUpdate_cons]
    have hcomm : applySingleUpdate (applySingleUpdate r u) u' =
        applySingleUpdate (applySingleUpdate r u') u := by
      unfold applySingleUpdate
      simp only [setFieldAt_comm r.fields u.field u'.field u.value u'.value (Ne.symm hne)]
    rw [hcomm]
    exact ih (applySingleUpdate r u') hrest

theorem applySingleUpdate_absorbed_of_hasField
    (r : RecordVal) (u : FieldUpdate) (us : List FieldUpdate)
    (h : hasField u.field us = true) :
    applyMultiUpdate (applySingleUpdate r u) us = applyMultiUpdate r us := by
  induction us generalizing r with
  | nil => simp [hasField] at h
  | cons u' us ih =>
    simp only [hasField, Bool.or_eq_true, beq_iff_eq] at h
    simp only [applyMultiUpdate_cons]
    rcases h with heq | hrest
    · have hsame : applySingleUpdate (applySingleUpdate r u) u' = applySingleUpdate r u' :=
        applySingleUpdate_twice_same_field_right_wins r u u' (Eq.symm heq)
      rw [hsame]
    · by_cases heq : u'.field = u.field
      · have hsame : applySingleUpdate (applySingleUpdate r u) u' = applySingleUpdate r u' :=
          applySingleUpdate_twice_same_field_right_wins r u u' (Eq.symm heq)
        rw [hsame]
      · have hcomm : applySingleUpdate (applySingleUpdate r u) u' =
            applySingleUpdate (applySingleUpdate r u') u := by
          unfold applySingleUpdate
          simp only [setFieldAt_comm r.fields u.field u'.field u.value u'.value (Ne.symm heq)]
        rw [hcomm]
        exact ih (applySingleUpdate r u') hrest

/-- Arbitrary-length chain fusion preserves exact record value semantics. -/
theorem applyMultiUpdate_fuseUpdateList_eq (r : RecordVal) (us : List FieldUpdate) :
    applyMultiUpdate r (fuseUpdateList us) = applyMultiUpdate r us := by
  induction us generalizing r with
  | nil => rfl
  | cons u us ih =>
    simp only [fuseUpdateList, applyMultiUpdate_cons]
    by_cases h : hasField u.field (fuseUpdateList us) = true
    · simp only [h, ↓reduceIte]
      rw [ih r]
      have hus : hasField u.field us = true := by
        rw [← hasField_fuseUpdateList]; exact h
      exact (applySingleUpdate_absorbed_of_hasField r u us hus).symm
    · simp only [h, Bool.false_eq_true, ↓reduceIte, applyMultiUpdate_cons]
      exact ih (applySingleUpdate r u)

theorem fuseUpdateList_length_le (us : List FieldUpdate) :
    (fuseUpdateList us).length ≤ us.length := by
  induction us with
  | nil => simp [fuseUpdateList]
  | cons u us ih =>
    simp only [fuseUpdateList, List.length_cons]
    by_cases h : hasField u.field (fuseUpdateList us) = true
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega

theorem fuseUpdateList_noDup (us : List FieldUpdate) :
    noDupFields (fuseUpdateList us) = true := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [fuseUpdateList]
    by_cases h : hasField u.field (fuseUpdateList us) = true
    · simp only [h, ↓reduceIte]; exact ih
    · have hf : hasField u.field (fuseUpdateList us) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte, noDupFields, Bool.not_false, Bool.true_and]
      exact ih

theorem fuseUpdateList_of_noDup (us : List FieldUpdate) (h : noDupFields us = true) :
    fuseUpdateList us = us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [noDupFields, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨hnot, hrest⟩
    have hih := ih hrest
    simp only [fuseUpdateList, hih, hnot, Bool.false_eq_true, ↓reduceIte]

theorem fuseUpdateList_idempotent (us : List FieldUpdate) :
    fuseUpdateList (fuseUpdateList us) = fuseUpdateList us :=
  fuseUpdateList_of_noDup (fuseUpdateList us) (fuseUpdateList_noDup us)

/-! ## Section 2: SSA IR & Heap-Allocating Operational Semantics -/

/-- Expression language for record field initializers and update RHSs. -/
inductive Expr where
  | const (n : Val)
  | var (r : RegId)
  | add (a b : Expr)
  | readField (recReg : RegId) (field : FieldId)
  | effectOp (tag : Nat) (arg : Expr)
  deriving DecidableEq, Repr

/-- SSA instructions operating on scalar values and heap-allocated records. -/
inductive Instr where
  | allocRec (dst : RegId) (tag : TypeTag) (initFields : List Expr)
  | recWith (dst : RegId) (base : RegId) (updates : List (FieldId × Expr))
  | loadField (dst : RegId) (recReg : RegId) (field : FieldId)
  | aliasCheck (dst : RegId) (r1 r2 : RegId)
  deriving DecidableEq, Repr

/-- Runtime register value: either a scalar word or a heap pointer to a record. -/
inductive RuntimeVal where
  | vInt (n : Val)
  | vRec (addr : HeapAddr)
  deriving DecidableEq, Repr

/-- Pointer-agnostic dereferenced value used for observational equivalence. -/
inductive DerefVal where
  | dInt (n : Val)
  | dRec (r : RecordVal)
  deriving DecidableEq, Repr

/-- Concrete execution state with register file, append-only heap, effect trace,
    explicit heap allocation counter, and trap flag. -/
structure ExecState where
  regs       : List (RegId × RuntimeVal)
  heap       : List RecordVal
  trace      : List (Nat × Val)
  allocCount : Nat
  trapped    : Bool
  deriving DecidableEq, Repr

/-- Initial empty execution state. -/
def ExecState.empty : ExecState :=
  { regs := [], heap := [], trace := [], allocCount := 0, trapped := false }

/-- Look up the most recent binding of register `r`. -/
def lookupReg (env : List (RegId × RuntimeVal)) (r : RegId) : Option RuntimeVal :=
  match env with
  | [] => none
  | (k, v) :: rest => if k == r then some v else lookupReg rest r

/-- Bind register `r` to `v` (functional shadowing at head). -/
def setReg (st : ExecState) (r : RegId) (v : RuntimeVal) : ExecState :=
  { st with regs := (r, v) :: st.regs }

/-- Well-formedness invariant: every heap pointer in the register file is in bounds. -/
def StateWF (st : ExecState) : Prop :=
  ∀ r a, lookupReg st.regs r = some (.vRec a) → a < st.heap.length

theorem StateWF_empty : StateWF ExecState.empty := by
  intro r a h
  simp [ExecState.empty, lookupReg] at h

/-- Dereference a register value into its pointer-agnostic observable value. -/
def derefVal (st : ExecState) (r : RegId) : Option DerefVal :=
  match lookupReg st.regs r with
  | none => none
  | some (.vInt n) => some (.dInt n)
  | some (.vRec a) => (st.heap[a]?).map DerefVal.dRec

/-- Allocate a fresh record on the append-only heap and increment `allocCount` by 1. -/
def heapAlloc (st : ExecState) (recVal : RecordVal) : ExecState × HeapAddr :=
  let addr := st.heap.length
  ({ st with
      heap := st.heap ++ [recVal]
      allocCount := st.allocCount + 1 }, addr)

/-- Mark execution state as trapped. -/
def trapState (st : ExecState) : ExecState :=
  { st with trapped := true }

/-- Evaluate an expression against the current state, returning `(nextState, Option Val)`. -/
def evalExpr (st : ExecState) : Expr → ExecState × Option Val
  | .const n => (st, some n)
  | .var r =>
    match lookupReg st.regs r with
    | some (.vInt n) => (st, some n)
    | _ => (trapState st, none)
  | .add a b =>
    let (st1, va) := evalExpr st a
    match va with
    | none => (st1, none)
    | some na =>
      let (st2, vb) := evalExpr st1 b
      match vb with
      | none => (st2, none)
      | some nb => (st2, some (na + nb))
  | .readField recReg field =>
    match lookupReg st.regs recReg with
    | some (.vRec addr) =>
      match st.heap[addr]? with
      | some recVal =>
        match recVal.fields[field]? with
        | some v => (st, some v)
        | none => (trapState st, none)
      | none => (trapState st, none)
    | _ => (trapState st, none)
  | .effectOp tag arg =>
    let (st1, v) := evalExpr st arg
    match v with
    | none => (st1, none)
    | some n => ({ st1 with trace := st1.trace ++ [(tag, n)] }, some n)

/-- Evaluate a list of expressions left-to-right. -/
def evalExprList (st : ExecState) : List Expr → ExecState × Option (List Val)
  | [] => (st, some [])
  | e :: es =>
    let (st1, v) := evalExpr st e
    match v with
    | none => (st1, none)
    | some n =>
      let (st2, rest) := evalExprList st1 es
      match rest with
      | none => (st2, none)
      | some ns => (st2, some (n :: ns))

/-- Evaluate a list of `(FieldId × Expr)` updates left-to-right. -/
def evalUpdateExprs (st : ExecState) :
    List (FieldId × Expr) → ExecState × Option (List FieldUpdate)
  | [] => (st, some [])
  | (f, e) :: rest =>
    let (st1, v) := evalExpr st e
    match v with
    | none => (st1, none)
    | some n =>
      let (st2, us) := evalUpdateExprs st1 rest
      match us with
      | none => (st2, none)
      | some us' => (st2, some ({ field := f, value := n } :: us'))

/-- Check that all field indices in an update list are within `[0, fieldCount)`. -/
def allFieldsInBounds (fieldCount : Nat) : List FieldUpdate → Bool
  | [] => true
  | u :: us => decide (u.field < fieldCount) && allFieldsInBounds fieldCount us

theorem allFieldsInBounds_fuseUpdateList (fieldCount : Nat) (us : List FieldUpdate)
    (h : allFieldsInBounds fieldCount us = true) :
    allFieldsInBounds fieldCount (fuseUpdateList us) = true := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [allFieldsInBounds, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hu, hrest⟩
    simp only [fuseUpdateList]
    by_cases hf : hasField u.field (fuseUpdateList us) = true
    · simp only [hf, ↓reduceIte]
      exact ih hrest
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, allFieldsInBounds,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hu, ih hrest⟩

/-- Execute a single SSA instruction. -/
def execInstr (st : ExecState) (ins : Instr) : ExecState :=
  if st.trapped then st
  else
    match ins with
    | .allocRec dst tag initExprs =>
      let (st1, vals) := evalExprList st initExprs
      match vals with
      | none => trapState st1
      | some vs =>
        let (st2, addr) := heapAlloc st1 { tag := tag, fields := vs }
        setReg st2 dst (.vRec addr)
    | .recWith dst base updates =>
      let (st1, evald) := evalUpdateExprs st updates
      match evald with
      | none => trapState st1
      | some us =>
        match lookupReg st1.regs base with
        | some (.vRec addr) =>
          match st1.heap[addr]? with
          | some baseRec =>
            if allFieldsInBounds baseRec.fields.length us then
              let newRec := applyMultiUpdate baseRec us
              let (st2, addr') := heapAlloc st1 newRec
              setReg st2 dst (.vRec addr')
            else
              trapState st1
          | none => trapState st1
        | _ => trapState st1
    | .loadField dst recReg field =>
      match lookupReg st.regs recReg with
      | some (.vRec addr) =>
        match st.heap[addr]? with
        | some recVal =>
          match recVal.fields[field]? with
          | some v => setReg st dst (.vInt v)
          | none => trapState st
        | none => trapState st
      | _ => trapState st
    | .aliasCheck dst r1 r2 =>
      match lookupReg st.regs r1, lookupReg st.regs r2 with
      | some (.vRec a1), some (.vRec a2) =>
        setReg st dst (.vInt (if a1 == a2 then 1 else 0))
      | _, _ => trapState st

/-- Execute a block (list) of SSA instructions sequentially. -/
def execBlock (st : ExecState) : List Instr → ExecState
  | [] => st
  | i :: is => execBlock (execInstr st i) is

@[simp] theorem execBlock_nil (st : ExecState) : execBlock st [] = st := rfl

@[simp] theorem execBlock_cons (st : ExecState) (i : Instr) (is : List Instr) :
    execBlock st (i :: is) = execBlock (execInstr st i) is := rfl

theorem execBlock_trapped (st : ExecState) (is : List Instr) (ht : st.trapped = true) :
    execBlock st is = st := by
  induction is with
  | nil => rfl
  | cons i rest ih =>
    simp only [execBlock_cons, execInstr, ht, ↓reduceIte]
    exact ih

/-! ## Section 3: Static Analysis Predicates, Eligibility Gate & Fusion Pass -/

/-- Does expression `e` mention register `r`? -/
def exprUsesReg (r : RegId) : Expr → Bool
  | .const _ => false
  | .var x => x == r
  | .add a b => exprUsesReg r a || exprUsesReg r b
  | .readField recReg _ => recReg == r
  | .effectOp _ arg => exprUsesReg r arg

/-- Is expression `e` side-effect-free (no `effectOp`)? -/
def exprIsPure : Expr → Bool
  | .const _ => true
  | .var _ => true
  | .add a b => exprIsPure a && exprIsPure b
  | .readField _ _ => true
  | .effectOp _ _ => false

/-- Does instruction `ins` read register `r`? -/
def instrUsesReg (r : RegId) : Instr → Bool
  | .allocRec _ _ initExprs => initExprs.any (exprUsesReg r)
  | .recWith _ base updates => (base == r) || updates.any (fun p => exprUsesReg r p.2)
  | .loadField _ recReg _ => recReg == r
  | .aliasCheck _ r1 r2 => (r1 == r) || (r2 == r)

/-- Destination register written by instruction `ins`. -/
def instrDst : Instr → RegId
  | .allocRec dst _ _ => dst
  | .recWith dst _ _ => dst
  | .loadField dst _ _ => dst
  | .aliasCheck dst _ _ => dst

/-- Is register `r` read anywhere in block `is` before being overwritten? -/
def regUsedInBlock (r : RegId) : List Instr → Bool
  | [] => false
  | i :: is =>
    if instrUsesReg r i then true
    else if instrDst i == r then false
    else regUsedInBlock r is

/-- Does a single instruction avoid pointer-identity inspection (`aliasCheck`)? -/
def instrPointerOpaque : Instr → Bool
  | .aliasCheck _ _ _ => false
  | _ => true

/-- Does a block avoid pointer-identity inspection (`aliasCheck`)? -/
def blockPointerOpaque : List Instr → Bool
  | [] => true
  | i :: rest => instrPointerOpaque i && blockPointerOpaque rest

/-- Fuse a pair of single-field update expressions with right-wins override when `f1 == f2`. -/
def fusePairExprs (f1 : FieldId) (e1 : Expr) (f2 : FieldId) (e2 : Expr) :
    List (FieldId × Expr) :=
  if f1 == f2 then [(f2, e2)] else [(f1, e1), (f2, e2)]

/-- Decidable fail-closed static eligibility gate for fusing adjacent single-field `recWith`
    instructions:
      `t1 = base1 with { f1 = e1 }`
      `t2 = base2 with { f2 = e2 }`
    followed by `rest`. -/
def canFuseWithPair
    (t1 : RegId) (f1 : FieldId) (e1 : Expr)
    (t2 base2 : RegId) (f2 : FieldId) (e2 : Expr)
    (rest : List Instr) : Bool :=
  (base2 == t1) &&
  !exprUsesReg t1 e2 &&
  ((t2 == t1) || !regUsedInBlock t1 rest) &&
  ((f1 != f2) || exprIsPure e1) &&
  blockPointerOpaque rest

/-- Exact logical characterization of `canFuseWithPair`. -/
theorem canFuseWithPair_iff
    (t1 : RegId) (f1 : FieldId) (e1 : Expr)
    (t2 base2 : RegId) (f2 : FieldId) (e2 : Expr)
    (rest : List Instr) :
    canFuseWithPair t1 f1 e1 t2 base2 f2 e2 rest = true ↔
      base2 = t1 ∧
      exprUsesReg t1 e2 = false ∧
      (t2 = t1 ∨ regUsedInBlock t1 rest = false) ∧
      (f1 ≠ f2 ∨ exprIsPure e1 = true) ∧
      blockPointerOpaque rest = true := by
  unfold canFuseWithPair
  simp [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, and_assoc]

/-- Single-site peephole pass fusing the first eligible chained `recWith` pair in a block. -/
def fuseBlockOnce : List Instr → List Instr
  | .recWith t1 base1 [(f1, e1)] :: .recWith t2 base2 [(f2, e2)] :: rest =>
    if canFuseWithPair t1 f1 e1 t2 base2 f2 e2 rest then
      .recWith t2 base1 (fusePairExprs f1 e1 f2 e2) :: rest
    else
      .recWith t1 base1 [(f1, e1)] ::
        fuseBlockOnce (.recWith t2 base2 [(f2, e2)] :: rest)
  | i :: rest => i :: fuseBlockOnce rest
  | [] => []

/-! ## Section 4: Heap, StateWF, and Observational Equivalence Lemmas -/

theorem lookupReg_setReg_eq (st : ExecState) (r : RegId) (v : RuntimeVal) :
    lookupReg (setReg st r v).regs r = some v := by
  simp [setReg, lookupReg]

theorem lookupReg_setReg_ne (st : ExecState) (r k : RegId) (v : RuntimeVal) (hne : k ≠ r) :
    lookupReg (setReg st r v).regs k = lookupReg st.regs k := by
  simp [setReg, lookupReg, Ne.symm hne]

theorem heapAlloc_getElem?_old (st : ExecState) (recVal : RecordVal) (a : HeapAddr)
    (h : a < st.heap.length) :
    (heapAlloc st recVal).1.heap[a]? = st.heap[a]? := by
  simp only [heapAlloc]
  rw [List.getElem?_append_left h]

theorem heapAlloc_getElem?_new (st : ExecState) (recVal : RecordVal) :
    (heapAlloc st recVal).1.heap[(heapAlloc st recVal).2]? = some recVal := by
  simp [heapAlloc]

theorem StateWF_setReg_vInt (st : ExecState) (r : RegId) (n : Val) (hwf : StateWF st) :
    StateWF (setReg st r (.vInt n)) := by
  intro k a hlu
  by_cases heq : k = r
  · subst heq; rw [lookupReg_setReg_eq] at hlu; cases hlu
  · rw [lookupReg_setReg_ne _ r k _ heq] at hlu
    exact hwf k a hlu

theorem StateWF_heapAlloc_setReg (st : ExecState) (recVal : RecordVal) (dst : RegId)
    (hwf : StateWF st) :
    StateWF (setReg (heapAlloc st recVal).1 dst (.vRec (heapAlloc st recVal).2)) := by
  intro k a hlu
  by_cases heq : k = dst
  · subst heq
    rw [lookupReg_setReg_eq] at hlu
    cases hlu
    change st.heap.length < (st.heap ++ [recVal]).length
    simp only [List.length_append, List.length_singleton]
    omega
  · rw [lookupReg_setReg_ne _ dst k _ heq] at hlu
    have hlt : a < st.heap.length := hwf k a hlu
    change a < (st.heap ++ [recVal]).length
    simp only [List.length_append, List.length_singleton]
    exact Nat.lt_succ_of_lt hlt

/-- Pure expression evaluation that succeeds leaves the entire execution state unchanged. -/
theorem evalExpr_pure_preserves_state (st st' : ExecState) (e : Expr) (v : Val)
    (hpure : exprIsPure e = true)
    (heval : evalExpr st e = (st', some v)) :
    st' = st := by
  induction e generalizing st st' v with
  | const n =>
    simp [evalExpr] at heval
    exact heval.1.symm
  | var r =>
    simp [evalExpr] at heval
    cases hreg : lookupReg st.regs r with
    | none => simp [hreg] at heval
    | some rv =>
      cases rv with
      | vInt n =>
        simp [hreg] at heval
        exact heval.1.symm
      | vRec a => simp [hreg] at heval
  | add a b iha ihb =>
    simp only [exprIsPure, Bool.and_eq_true] at hpure
    simp only [evalExpr] at heval
    cases ha : evalExpr st a with
    | mk st1 va =>
      rw [ha] at heval
      cases va with
      | none => simp at heval
      | some na =>
        cases hb : evalExpr st1 b with
        | mk st2 vb =>
          rw [hb] at heval
          cases vb with
          | none => simp at heval
          | some nb =>
            simp at heval
            have h1 : st1 = st := iha st st1 na hpure.1 ha
            have h2 : st2 = st1 := ihb st1 st2 nb hpure.2 hb
            rw [← heval.1, h2, h1]
  | readField recReg field =>
    simp only [evalExpr] at heval
    cases hreg : lookupReg st.regs recReg with
    | none => simp [hreg] at heval
    | some rv =>
      cases rv with
      | vInt _ => simp [hreg] at heval
      | vRec a =>
        cases hrec : st.heap[a]? with
        | none => simp [hreg, hrec] at heval
        | some recVal =>
          cases hf : recVal.fields[field]? with
          | none => simp [hreg, hrec, hf] at heval
          | some fv =>
            simp [hreg, hrec, hf] at heval
            exact heval.1.symm
  | effectOp _ _ =>
    simp [exprIsPure] at hpure

/-- Expression evaluation never modifies `regs`, `heap`, or `allocCount`. -/
theorem evalExpr_preserves_regs_heap_alloc (st : ExecState) (e : Expr) :
    let (st', _) := evalExpr st e
    st'.regs = st.regs ∧ st'.heap = st.heap ∧ st'.allocCount = st.allocCount := by
  induction e generalizing st with
  | const n => simp [evalExpr]
  | var r =>
    simp only [evalExpr]
    cases h : lookupReg st.regs r with
    | none => simp [trapState]
    | some rv =>
      cases rv with
      | vInt _ => simp
      | vRec _ => simp [trapState]
  | add a b iha ihb =>
    simp only [evalExpr]
    have ha := iha st
    cases hea : evalExpr st a with
    | mk st1 va =>
      rw [hea] at ha
      cases va with
      | none => exact ha
      | some na =>
        have hb := ihb st1
        cases heb : evalExpr st1 b with
        | mk st2 vb =>
          rw [heb] at hb
          cases vb with
          | none => exact ⟨hb.1.trans ha.1, hb.2.1.trans ha.2.1, hb.2.2.trans ha.2.2⟩
          | some nb => exact ⟨hb.1.trans ha.1, hb.2.1.trans ha.2.1, hb.2.2.trans ha.2.2⟩
  | readField recReg field =>
    simp only [evalExpr]
    cases hreg : lookupReg st.regs recReg with
    | none => simp [trapState]
    | some rv =>
      cases rv with
      | vInt _ => simp [trapState]
      | vRec a =>
        cases ha : st.heap[a]? with
        | none => simp [ha, trapState]
        | some recVal =>
          cases hf : recVal.fields[field]? with
          | none => simp [ha, hf, trapState]
          | some _ => simp [ha, hf]
  | effectOp tag arg ih =>
    simp only [evalExpr]
    have ha := ih st
    cases hea : evalExpr st arg with
    | mk st1 va =>
      rw [hea] at ha
      cases va with
      | none => exact ha
      | some na => exact ha

theorem evalExpr_preserves_trapped_when_some (st st' : ExecState) (e : Expr) (v : Val)
    (heval : evalExpr st e = (st', some v)) :
    st'.trapped = st.trapped := by
  induction e generalizing st st' v with
  | const n => simp [evalExpr] at heval; rw [← heval.1]
  | var r =>
    simp only [evalExpr] at heval
    cases hreg : lookupReg st.regs r with
    | none => simp [hreg] at heval
    | some rv =>
      cases rv with
      | vInt _ => simp [hreg] at heval; rw [← heval.1]
      | vRec _ => simp [hreg] at heval
  | add a b iha ihb =>
    simp only [evalExpr] at heval
    cases ha : evalExpr st a with
    | mk st1 va =>
      rw [ha] at heval
      cases va with
      | none => simp at heval
      | some na =>
        cases hb : evalExpr st1 b with
        | mk st2 vb =>
          rw [hb] at heval
          cases vb with
          | none => simp at heval
          | some nb =>
            simp at heval
            rw [← heval.1]
            exact (ihb st1 st2 nb hb).trans (iha st st1 na ha)
  | readField recReg field =>
    simp only [evalExpr] at heval
    cases hreg : lookupReg st.regs recReg with
    | none => simp [hreg] at heval
    | some rv =>
      cases rv with
      | vInt _ => simp [hreg] at heval
      | vRec a =>
        cases hrec : st.heap[a]? with
        | none => simp [hreg, hrec] at heval
        | some recVal =>
          cases hf : recVal.fields[field]? with
          | none => simp [hreg, hrec, hf] at heval
          | some fv => simp [hreg, hrec, hf] at heval; rw [← heval.1]
  | effectOp tag arg ih =>
    simp only [evalExpr] at heval
    cases ha : evalExpr st arg with
    | mk st1 va =>
      rw [ha] at heval
      cases va with
      | none => simp at heval
      | some na =>
        simp at heval
        rw [← heval.1]
        exact ih st st1 na ha

theorem evalExprList_preserves_regs_heap_alloc (st : ExecState) (es : List Expr) :
    let (st', _) := evalExprList st es
    st'.regs = st.regs ∧ st'.heap = st.heap ∧ st'.allocCount = st.allocCount := by
  induction es generalizing st with
  | nil => simp [evalExprList]
  | cons e es ih =>
    simp only [evalExprList]
    have h1 := evalExpr_preserves_regs_heap_alloc st e
    cases he : evalExpr st e with
    | mk st1 v =>
      rw [he] at h1
      cases v with
      | none => exact h1
      | some n =>
        have h2 := ih st1
        cases hes : evalExprList st1 es with
        | mk st2 vs =>
          rw [hes] at h2
          cases vs with
          | none => exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
          | some ns => exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem evalUpdateExprs_preserves_regs_heap_alloc (st : ExecState) (us : List (FieldId × Expr)) :
    let (st', _) := evalUpdateExprs st us
    st'.regs = st.regs ∧ st'.heap = st.heap ∧ st'.allocCount = st.allocCount := by
  induction us generalizing st with
  | nil => simp [evalUpdateExprs]
  | cons p rest ih =>
    rcases p with ⟨f, e⟩
    simp only [evalUpdateExprs]
    have h1 := evalExpr_preserves_regs_heap_alloc st e
    cases he : evalExpr st e with
    | mk st1 v =>
      rw [he] at h1
      cases v with
      | none => exact h1
      | some n =>
        have h2 := ih st1
        cases hrest : evalUpdateExprs st1 rest with
        | mk st2 us' =>
          rw [hrest] at h2
          cases us' with
          | none => exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
          | some _ => exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem StateWF_of_same_regs_heap (s1 s2 : ExecState)
    (hr : s1.regs = s2.regs) (hh : s1.heap = s2.heap) (hwf : StateWF s2) :
    StateWF s1 := by
  intro r a hlu
  rw [hr] at hlu
  rw [hh]
  exact hwf r a hlu

theorem execInstr_preserves_StateWF (st : ExecState) (ins : Instr) (hwf : StateWF st) :
    StateWF (execInstr st ins) := by
  unfold execInstr
  by_cases ht : st.trapped = true
  · simp [ht, hwf]
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    cases ins with
    | allocRec dst tag initExprs =>
      simp only []
      have hp := evalExprList_preserves_regs_heap_alloc st initExprs
      cases he : evalExprList st initExprs with
      | mk st1 vals =>
        rw [he] at hp
        simp only []
        have hwf1 : StateWF st1 := StateWF_of_same_regs_heap st1 st hp.1 hp.2.1 hwf
        cases vals with
        | none => exact StateWF_of_same_regs_heap (trapState st1) st1 rfl rfl hwf1
        | some vs => exact StateWF_heapAlloc_setReg st1 { tag := tag, fields := vs } dst hwf1
    | recWith dst base updates =>
      simp only []
      have hp := evalUpdateExprs_preserves_regs_heap_alloc st updates
      cases he : evalUpdateExprs st updates with
      | mk st1 evald =>
        rw [he] at hp
        simp only []
        have hwf1 : StateWF st1 := StateWF_of_same_regs_heap st1 st hp.1 hp.2.1 hwf
        cases evald with
        | none => exact StateWF_of_same_regs_heap (trapState st1) st1 rfl rfl hwf1
        | some us =>
          cases hlu : lookupReg st1.regs base with
          | none => exact StateWF_of_same_regs_heap (trapState st1) st1 rfl rfl hwf1
          | some rv =>
            cases rv with
            | vInt _ => exact StateWF_of_same_regs_heap (trapState st1) st1 rfl rfl hwf1
            | vRec addr =>
              cases hh : st1.heap[addr]? with
              | none =>
                simp only [hh]
                exact StateWF_of_same_regs_heap (trapState st1) st1 rfl rfl hwf1
              | some baseRec =>
                simp only [hh]
                by_cases hb : allFieldsInBounds baseRec.fields.length us = true
                · simp only [hb, ↓reduceIte]
                  exact StateWF_heapAlloc_setReg st1 (applyMultiUpdate baseRec us) dst hwf1
                · simp only [hb, Bool.false_eq_true, ↓reduceIte]
                  exact StateWF_of_same_regs_heap (trapState st1) st1 rfl rfl hwf1
    | loadField dst recReg field =>
      simp only []
      cases hlu : lookupReg st.regs recReg with
      | none => exact StateWF_of_same_regs_heap (trapState st) st rfl rfl hwf
      | some rv =>
        cases rv with
        | vInt _ => exact StateWF_of_same_regs_heap (trapState st) st rfl rfl hwf
        | vRec addr =>
          cases hh : st.heap[addr]? with
          | none =>
            simp only [hh]
            exact StateWF_of_same_regs_heap (trapState st) st rfl rfl hwf
          | some recVal =>
            simp only [hh]
            cases recVal.fields[field]? with
            | none =>
              exact StateWF_of_same_regs_heap (trapState st) st rfl rfl hwf
            | some v =>
              exact StateWF_setReg_vInt st dst v hwf
    | aliasCheck dst r1 r2 =>
      simp only []
      cases hlu1 : lookupReg st.regs r1 with
      | none => exact StateWF_of_same_regs_heap (trapState st) st rfl rfl hwf
      | some rv1 =>
        cases rv1 with
        | vInt _ => exact StateWF_of_same_regs_heap (trapState st) st rfl rfl hwf
        | vRec a1 =>
          cases hlu2 : lookupReg st.regs r2 with
          | none => exact StateWF_of_same_regs_heap (trapState st) st rfl rfl hwf
          | some rv2 =>
            cases rv2 with
            | vInt _ => exact StateWF_of_same_regs_heap (trapState st) st rfl rfl hwf
            | vRec a2 => exact StateWF_setReg_vInt st dst (if a1 == a2 then 1 else 0) hwf

/-- Pointer-agnostic observational equivalence between two states on a register predicate `P`. -/
def ObsEquiv (P : RegId → Prop) (s1 s2 : ExecState) : Prop :=
  s1.trapped = s2.trapped ∧
  s1.trace = s2.trace ∧
  (s1.trapped = false → ∀ r, P r → derefVal s1 r = derefVal s2 r)

/-- Expression evaluation depends only on `derefVal` of registers used by `e` and `trace`. -/
theorem evalExpr_obsEquiv (s1 s2 : ExecState) (e : Expr)
    (htr : s1.trace = s2.trace)
    (htrap : s1.trapped = s2.trapped)
    (hregs : ∀ r, exprUsesReg r e = true → derefVal s1 r = derefVal s2 r) :
    let (s1', v1) := evalExpr s1 e
    let (s2', v2) := evalExpr s2 e
    v1 = v2 ∧ s1'.trace = s2'.trace ∧ s1'.trapped = s2'.trapped ∧
    s1'.regs = s1.regs ∧ s1'.heap = s1.heap ∧ s1'.allocCount = s1.allocCount ∧
    s2'.regs = s2.regs ∧ s2'.heap = s2.heap ∧ s2'.allocCount = s2.allocCount := by
  induction e generalizing s1 s2 with
  | const n =>
    simp [evalExpr, htr, htrap]
  | var r =>
    have hr : derefVal s1 r = derefVal s2 r := hregs r (by simp [exprUsesReg])
    simp only [evalExpr]
    unfold derefVal at hr
    cases h1 : lookupReg s1.regs r with
    | none =>
      rw [h1] at hr
      cases h2 : lookupReg s2.regs r with
      | none => simp [trapState, htr]
      | some rv2 =>
        cases rv2 with
        | vInt _ => simp [h2] at hr
        | vRec a2 => simp [trapState, htr]
    | some rv1 =>
      rw [h1] at hr
      cases rv1 with
      | vInt n1 =>
        cases h2 : lookupReg s2.regs r with
        | none => simp [h2] at hr
        | some rv2 =>
          cases rv2 with
          | vInt n2 =>
            simp [h2] at hr
            subst hr
            simp [htr, htrap]
          | vRec a2 =>
            simp [h2] at hr
            cases ha2 : s2.heap[a2]? <;> simp [ha2] at hr
      | vRec a1 =>
        cases h2 : lookupReg s2.regs r with
        | none => simp [trapState, htr]
        | some rv2 =>
          cases rv2 with
          | vInt n2 =>
            cases ha1 : s1.heap[a1]? <;> simp [h2, ha1] at hr
          | vRec a2 => simp [trapState, htr]
  | add a b iha ihb =>
    have ha := iha s1 s2 htr htrap (fun r hr => hregs r (by simp [exprUsesReg, hr]))
    simp only [evalExpr]
    cases hea1 : evalExpr s1 a with
    | mk s1a va1 =>
      cases hea2 : evalExpr s2 a with
      | mk s2a va2 =>
        rw [hea1, hea2] at ha
        rcases ha with ⟨hva, htra, htrapa, hr1a, hh1a, ha1a, hr2a, hh2a, ha2a⟩
        subst hva
        cases va1 with
        | none =>
          simp [htra, htrapa, hr1a, hh1a, ha1a, hr2a, hh2a, ha2a]
        | some na =>
          have hderef_a : ∀ r, exprUsesReg r b = true → derefVal s1a r = derefVal s2a r := by
            intro r hr
            have h0 := hregs r (by simp [exprUsesReg, hr])
            simpa [derefVal, hr1a, hh1a, hr2a, hh2a] using h0
          have hb := ihb s1a s2a htra htrapa hderef_a
          cases heb1 : evalExpr s1a b with
          | mk s1b vb1 =>
            cases heb2 : evalExpr s2a b with
            | mk s2b vb2 =>
              rw [heb1, heb2] at hb
              rcases hb with ⟨hvb, htrb, htrapb, hr1b, hh1b, ha1b, hr2b, hh2b, ha2b⟩
              subst hvb
              cases vb1 with
              | none =>
                simp [htrb, htrapb, hr1b.trans hr1a, hh1b.trans hh1a, ha1b.trans ha1a,
                  hr2b.trans hr2a, hh2b.trans hh2a, ha2b.trans ha2a]
              | some nb =>
                simp [htrb, htrapb, hr1b.trans hr1a, hh1b.trans hh1a, ha1b.trans ha1a,
                  hr2b.trans hr2a, hh2b.trans hh2a, ha2b.trans ha2a]
  | readField recReg field =>
    have hr : derefVal s1 recReg = derefVal s2 recReg := hregs recReg (by simp [exprUsesReg])
    simp only [evalExpr]
    unfold derefVal at hr
    cases h1 : lookupReg s1.regs recReg with
    | none =>
      rw [h1] at hr
      cases h2 : lookupReg s2.regs recReg with
      | none => simp [trapState, htr]
      | some rv2 =>
        cases rv2 with
        | vInt _ => simp [h2] at hr
        | vRec a2 =>
          simp [h2] at hr
          cases ha2 : s2.heap[a2]? with
          | none => simp [ha2, trapState, htr]
          | some _ => simp [ha2] at hr
    | some rv1 =>
      rw [h1] at hr
      cases rv1 with
      | vInt n1 =>
        cases h2 : lookupReg s2.regs recReg with
        | none => simp [h2] at hr
        | some rv2 =>
          cases rv2 with
          | vInt n2 => simp [trapState, htr]
          | vRec a2 =>
            simp [h2] at hr
            cases ha2 : s2.heap[a2]? <;> simp [ha2] at hr
      | vRec a1 =>
        cases ha1 : s1.heap[a1]? with
        | none =>
          simp [ha1] at hr
          cases h2 : lookupReg s2.regs recReg with
          | none => simp [ha1, trapState, htr]
          | some rv2 =>
            cases rv2 with
            | vInt _ => simp [h2] at hr
            | vRec a2 =>
              simp [h2] at hr
              cases ha2 : s2.heap[a2]? with
              | none => simp [ha1, ha2, trapState, htr]
              | some _ => simp [ha2] at hr
        | some rec1 =>
          simp [ha1] at hr
          cases h2 : lookupReg s2.regs recReg with
          | none => simp [h2] at hr
          | some rv2 =>
            cases rv2 with
            | vInt _ => simp [h2] at hr
            | vRec a2 =>
              simp [h2] at hr
              cases ha2 : s2.heap[a2]? with
              | none => simp [ha2] at hr
              | some rec2 =>
                simp [ha2] at hr
                subst hr
                cases hf : rec1.fields[field]? with
                | none => simp [ha1, ha2, hf, trapState, htr]
                | some fv => simp [ha1, ha2, hf, htr, htrap]
  | effectOp tag arg ih =>
    have ha := ih s1 s2 htr htrap (fun r hr => hregs r (by simp [exprUsesReg, hr]))
    simp only [evalExpr]
    cases hea1 : evalExpr s1 arg with
    | mk s1a va1 =>
      cases hea2 : evalExpr s2 arg with
      | mk s2a va2 =>
        rw [hea1, hea2] at ha
        rcases ha with ⟨hva, htra, htrapa, hr1a, hh1a, ha1a, hr2a, hh2a, ha2a⟩
        subst hva
        cases va1 with
        | none => simp [htra, htrapa, hr1a, hh1a, ha1a, hr2a, hh2a, ha2a]
        | some na => simp [htra, htrapa, hr1a, hh1a, ha1a, hr2a, hh2a, ha2a]

theorem evalExprList_obsEquiv (s1 s2 : ExecState) (es : List Expr)
    (htr : s1.trace = s2.trace)
    (htrap : s1.trapped = s2.trapped)
    (hregs : ∀ r, es.any (exprUsesReg r) = true → derefVal s1 r = derefVal s2 r) :
    let (s1', v1) := evalExprList s1 es
    let (s2', v2) := evalExprList s2 es
    v1 = v2 ∧ s1'.trace = s2'.trace ∧ s1'.trapped = s2'.trapped ∧
    s1'.regs = s1.regs ∧ s1'.heap = s1.heap ∧ s1'.allocCount = s1.allocCount ∧
    s2'.regs = s2.regs ∧ s2'.heap = s2.heap ∧ s2'.allocCount = s2.allocCount := by
  induction es generalizing s1 s2 with
  | nil => simp [evalExprList, htr, htrap]
  | cons e es ih =>
    have he := evalExpr_obsEquiv s1 s2 e htr htrap
      (fun r hr => hregs r (by simp [List.any_cons, hr]))
    simp only [evalExprList]
    cases he1 : evalExpr s1 e with
    | mk s1a va1 =>
      cases he2 : evalExpr s2 e with
      | mk s2a va2 =>
        rw [he1, he2] at he
        rcases he with ⟨hva, htra, htrapa, hr1a, hh1a, ha1a, hr2a, hh2a, ha2a⟩
        subst hva
        cases va1 with
        | none => simp [htra, htrapa, hr1a, hh1a, ha1a, hr2a, hh2a, ha2a]
        | some n =>
          have hderef : ∀ r, es.any (exprUsesReg r) = true → derefVal s1a r = derefVal s2a r := by
            intro r hr
            have h0 := hregs r (by simp [List.any_cons, hr])
            simpa [derefVal, hr1a, hh1a, hr2a, hh2a] using h0
          have hrest := ih s1a s2a htra htrapa hderef
          cases hes1 : evalExprList s1a es with
          | mk s1b vs1 =>
            cases hes2 : evalExprList s2a es with
            | mk s2b vs2 =>
              rw [hes1, hes2] at hrest
              rcases hrest with ⟨hvs, htrb, htrapb, hr1b, hh1b, ha1b, hr2b, hh2b, ha2b⟩
              subst hvs
              cases vs1 with
              | none =>
                simp [htrb, htrapb, hr1b.trans hr1a, hh1b.trans hh1a, ha1b.trans ha1a,
                  hr2b.trans hr2a, hh2b.trans hh2a, ha2b.trans ha2a]
              | some ns =>
                simp [htrb, htrapb, hr1b.trans hr1a, hh1b.trans hh1a, ha1b.trans ha1a,
                  hr2b.trans hr2a, hh2b.trans hh2a, ha2b.trans ha2a]

theorem evalUpdateExprs_obsEquiv (s1 s2 : ExecState) (us : List (FieldId × Expr))
    (htr : s1.trace = s2.trace)
    (htrap : s1.trapped = s2.trapped)
    (hregs : ∀ r, us.any (fun p => exprUsesReg r p.2) = true → derefVal s1 r = derefVal s2 r) :
    let (s1', v1) := evalUpdateExprs s1 us
    let (s2', v2) := evalUpdateExprs s2 us
    v1 = v2 ∧ s1'.trace = s2'.trace ∧ s1'.trapped = s2'.trapped ∧
    s1'.regs = s1.regs ∧ s1'.heap = s1.heap ∧ s1'.allocCount = s1.allocCount ∧
    s2'.regs = s2.regs ∧ s2'.heap = s2.heap ∧ s2'.allocCount = s2.allocCount := by
  induction us generalizing s1 s2 with
  | nil => simp [evalUpdateExprs, htr, htrap]
  | cons p rest ih =>
    rcases p with ⟨f, e⟩
    have he := evalExpr_obsEquiv s1 s2 e htr htrap
      (fun r hr => hregs r (by simp [List.any_cons, hr]))
    simp only [evalUpdateExprs]
    cases he1 : evalExpr s1 e with
    | mk s1a va1 =>
      cases he2 : evalExpr s2 e with
      | mk s2a va2 =>
        rw [he1, he2] at he
        rcases he with ⟨hva, htra, htrapa, hr1a, hh1a, ha1a, hr2a, hh2a, ha2a⟩
        subst hva
        cases va1 with
        | none => simp [htra, htrapa, hr1a, hh1a, ha1a, hr2a, hh2a, ha2a]
        | some n =>
          have hderef : ∀ r, rest.any (fun p => exprUsesReg r p.2) = true →
              derefVal s1a r = derefVal s2a r := by
            intro r hr
            have h0 := hregs r (by simp [List.any_cons, hr])
            simpa [derefVal, hr1a, hh1a, hr2a, hh2a] using h0
          have hrest := ih s1a s2a htra htrapa hderef
          cases hru1 : evalUpdateExprs s1a rest with
          | mk s1b vs1 =>
            cases hru2 : evalUpdateExprs s2a rest with
            | mk s2b vs2 =>
              rw [hru1, hru2] at hrest
              rcases hrest with ⟨hvs, htrb, htrapb, hr1b, hh1b, ha1b, hr2b, hh2b, ha2b⟩
              subst hvs
              cases vs1 with
              | none =>
                simp [htrb, htrapb, hr1b.trans hr1a, hh1b.trans hh1a, ha1b.trans ha1a,
                  hr2b.trans hr2a, hh2b.trans hh2a, ha2b.trans ha2a]
              | some us' =>
                simp [htrb, htrapb, hr1b.trans hr1a, hh1b.trans hh1a, ha1b.trans ha1a,
                  hr2b.trans hr2a, hh2b.trans hh2a, ha2b.trans ha2a]

/-- Allocating a record and binding `t1` preserves `derefVal` for every other register `r ≠ t1`
    in a well-formed state. -/
theorem derefVal_heapAlloc_setReg_ne
    (st : ExecState) (recVal : RecordVal) (t1 r : RegId)
    (hwf : StateWF st) (hne : r ≠ t1) :
    derefVal (setReg (heapAlloc st recVal).1 t1 (.vRec (heapAlloc st recVal).2)) r =
      derefVal st r := by
  unfold derefVal
  rw [lookupReg_setReg_ne _ t1 r _ hne]
  have hregs : (heapAlloc st recVal).1.regs = st.regs := rfl
  rw [hregs]
  cases hlu : lookupReg st.regs r with
  | none => rfl
  | some rv =>
    cases rv with
    | vInt _ => rfl
    | vRec a =>
      have hlt : a < st.heap.length := hwf r a hlu
      simp only [setReg]
      rw [heapAlloc_getElem?_old st recVal a hlt]

theorem derefVal_heapAlloc_setReg_eq
    (st : ExecState) (recVal : RecordVal) (t1 : RegId) :
    derefVal (setReg (heapAlloc st recVal).1 t1 (.vRec (heapAlloc st recVal).2)) t1 =
      some (.dRec recVal) := by
  unfold derefVal
  rw [lookupReg_setReg_eq]
  simp [setReg, heapAlloc]

theorem derefVal_setReg_vInt_eq (st : ExecState) (dst : RegId) (v : Val) :
    derefVal (setReg st dst (.vInt v)) dst = some (.dInt v) := by
  unfold derefVal
  rw [lookupReg_setReg_eq]

theorem derefVal_setReg_vInt_ne (st : ExecState) (dst r : RegId) (v : Val) (hne : r ≠ dst) :
    derefVal (setReg st dst (.vInt v)) r = derefVal st r := by
  unfold derefVal
  rw [lookupReg_setReg_ne _ dst r _ hne]
  rfl

/-- Evaluating `e2` after an intermediate `heapAlloc + setReg t1` produces the exact same
    value and trace as evaluating `e2` directly on `st`, provided `t1` is unused by `e2`. -/
theorem evalExpr_after_alloc_unused
    (st : ExecState) (recVal : RecordVal) (t1 : RegId) (e2 : Expr)
    (hwf : StateWF st) (hunused : exprUsesReg t1 e2 = false) :
    let st_mid := setReg (heapAlloc st recVal).1 t1 (.vRec (heapAlloc st recVal).2)
    let (s1', v1) := evalExpr st_mid e2
    let (s2', v2) := evalExpr st e2
    v1 = v2 ∧ s1'.trace = s2'.trace ∧ s1'.trapped = s2'.trapped ∧
    s1'.regs = st_mid.regs ∧ s1'.heap = st_mid.heap ∧ s1'.allocCount = st_mid.allocCount ∧
    s2'.regs = st.regs ∧ s2'.heap = st.heap ∧ s2'.allocCount = st.allocCount := by
  apply evalExpr_obsEquiv
  · rfl
  · rfl
  · intro r hr
    have hne : r ≠ t1 := by
      intro heq; subst heq; rw [hr] at hunused; cases hunused
    exact derefVal_heapAlloc_setReg_ne st recVal t1 r hwf hne

/-! ## Section 5: Main Soundness & Allocation-Elimination Theorems -/

/-- Main Pair-Fusion Soundness & Allocation-Elimination Theorem:
    Under well-formed state `st` (non-trapped), with `base` pointing to a valid record `baseRec`,
    `f1 < baseRec.fields.length`, `e1` succeeding with `v1`, `e2` not referencing `t1`,
    and `e1` pure whenever `f1 = f2`:
      1. Both the unfused 2-instruction chain
           `[recWith t1 base [(f1, e1)], recWith t2 t1 [(f2, e2)]]`
         and the fused 1-instruction build
           `[recWith t2 base (fusePairExprs f1 e1 f2 e2)]`
         satisfy `ObsEquiv (fun r => r ≠ t1 ∨ r = t2)` — identical `trapped` status,
         identical observable `trace`, and identical pointer-agnostic `derefVal` for every
         register `r ≠ t1 ∨ r = t2` (in particular, `t2` holds the exact same `RecordVal`
         with right-wins override when `f1 = f2`).
      2. Whenever execution does not trap, the fused build strictly eliminates the
         intermediate heap allocation:
           `s_fused.allocCount = st.allocCount + 1`
           `s_unfused.allocCount = st.allocCount + 2`
           `s_fused.allocCount + 1 = s_unfused.allocCount`. -/
theorem with_chain_pair_fusion_sound
    (st : ExecState) (hwf : StateWF st) (hnt : st.trapped = false)
    (t1 t2 base : RegId) (f1 f2 : FieldId) (e1 e2 : Expr)
    (baseAddr : HeapAddr) (baseRec : RecordVal) (st1 : ExecState) (v1 : Val)
    (hbase_reg : lookupReg st.regs base = some (.vRec baseAddr))
    (hbase_rec : st.heap[baseAddr]? = some baseRec)
    (hf1_bounds : f1 < baseRec.fields.length)
    (he1 : evalExpr st e1 = (st1, some v1))
    (hunused : exprUsesReg t1 e2 = false)
    (hpure_if_eq : f1 = f2 → exprIsPure e1 = true) :
    let s_unfused :=
      execBlock st [.recWith t1 base [(f1, e1)], .recWith t2 t1 [(f2, e2)]]
    let s_fused :=
      execBlock st [.recWith t2 base (fusePairExprs f1 e1 f2 e2)]
    ObsEquiv (fun r => r ≠ t1 ∨ r = t2) s_fused s_unfused ∧
    (s_unfused.trapped = false →
      s_fused.allocCount = st.allocCount + 1 ∧
      s_unfused.allocCount = st.allocCount + 2 ∧
      s_fused.allocCount + 1 = s_unfused.allocCount) := by
  have hp1 := evalExpr_preserves_regs_heap_alloc st e1
  rw [he1] at hp1
  rcases hp1 with ⟨hr1, hh1, ha1⟩
  have hnt1 : st1.trapped = false := by
    rw [evalExpr_preserves_trapped_when_some st st1 e1 v1 he1, hnt]
  have hwf1 : StateWF st1 := StateWF_of_same_regs_heap st1 st hr1 hh1 hwf
  let r1 : RecordVal := applySingleUpdate baseRec { field := f1, value := v1 }
  have hr1_len : r1.fields.length = baseRec.fields.length :=
    applySingleUpdate_fields_length baseRec { field := f1, value := v1 }
  let st_mid := setReg (heapAlloc st1 r1).1 t1 (.vRec (heapAlloc st1 r1).2)
  have hwf_mid : StateWF st_mid := StateWF_heapAlloc_setReg st1 r1 t1 hwf1
  have hstep1 : execInstr st (.recWith t1 base [(f1, e1)]) = st_mid := by
    unfold execInstr
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, evalUpdateExprs, he1,
      hr1, hbase_reg, hh1, hbase_rec, allFieldsInBounds, hf1_bounds, decide_true,
      Bool.and_self, applyMultiUpdate_cons, applyMultiUpdate_nil]
    rfl
  have he2_rel := evalExpr_after_alloc_unused st1 r1 t1 e2 hwf1 hunused
  cases he2_mid : evalExpr st_mid e2 with
  | mk s_u2 v2_u =>
    cases he2_st1 : evalExpr st1 e2 with
    | mk s_f2 v2_f =>
      dsimp only at he2_rel
      have he2_mid' : evalExpr (setReg (heapAlloc st1 r1).1 t1 (.vRec (heapAlloc st1 r1).2)) e2 = (s_u2, v2_u) := he2_mid
      rw [he2_mid', he2_st1] at he2_rel
      dsimp only at he2_rel
      rcases he2_rel with ⟨hv2eq, htr2, htrap2, hr_u2, hh_u2, ha_u2, hr_f2, hh_f2, ha_f2⟩
      subst hv2eq
      have hnt_mid : st_mid.trapped = false := hnt1
      have hwf_u2 : StateWF s_u2 := StateWF_of_same_regs_heap s_u2 st_mid hr_u2 hh_u2 hwf_mid
      have hwf_f2 : StateWF s_f2 := StateWF_of_same_regs_heap s_f2 st1 hr_f2 hh_f2 hwf1
      have hu_step2 :
          execBlock st [.recWith t1 base [(f1, e1)], .recWith t2 t1 [(f2, e2)]] =
          execInstr st_mid (.recWith t2 t1 [(f2, e2)]) := by
        simp only [execBlock_cons, execBlock_nil, hstep1]
      have h_eval_fused :
          evalUpdateExprs st (fusePairExprs f1 e1 f2 e2) =
          match v2_u with
          | none => (s_f2, none)
          | some v2 =>
            (s_f2, some (fuseUpdatePair { field := f1, value := v1 } { field := f2, value := v2 })) := by
        unfold fusePairExprs fuseUpdatePair
        by_cases hfeq : f1 = f2
        · have hpure1 : exprIsPure e1 = true := hpure_if_eq hfeq
          have hst1_eq : st1 = st := evalExpr_pure_preserves_state st st1 e1 v1 hpure1 he1
          subst hst1_eq
          simp only [beq_iff_eq, hfeq, ↓reduceIte, evalUpdateExprs, he2_st1]
          cases v2_u <;> rfl
        · simp only [beq_iff_eq, hfeq, ↓reduceIte, evalUpdateExprs, he1, he2_st1]
          cases v2_u <;> rfl
      cases v2_u with
      | none =>
        have hu_eq : execBlock st [.recWith t1 base [(f1, e1)], .recWith t2 t1 [(f2, e2)]] =
            trapState s_u2 := by
          rw [hu_step2]
          unfold execInstr
          simp only [hnt_mid, Bool.false_eq_true, ↓reduceIte, evalUpdateExprs, he2_mid]
        have hf_eq : execBlock st [.recWith t2 base (fusePairExprs f1 e1 f2 e2)] =
            trapState s_f2 := by
          simp only [execBlock_cons, execBlock_nil]
          unfold execInstr
          simp only [hnt, Bool.false_eq_true, ↓reduceIte, h_eval_fused]
        rw [hu_eq, hf_eq]
        refine ⟨⟨rfl, htr2.symm, ?_⟩, ?_⟩
        · intro hfalse; simp [trapState] at hfalse
        · intro hfalse; simp [trapState] at hfalse
      | some v2 =>
        have hnt_u2 : s_u2.trapped = false := by
          rw [evalExpr_preserves_trapped_when_some st_mid s_u2 e2 v2 he2_mid]
          exact hnt1
        have hnt_f2 : s_f2.trapped = false := by
          rw [evalExpr_preserves_trapped_when_some st1 s_f2 e2 v2 he2_st1]
          exact hnt1
        have h_u2_t1 : lookupReg s_u2.regs t1 = some (.vRec (heapAlloc st1 r1).2) := by
          rw [hr_u2]; exact lookupReg_setReg_eq (heapAlloc st1 r1).1 t1 (.vRec (heapAlloc st1 r1).2)
        have h_u2_heap : s_u2.heap[(heapAlloc st1 r1).2]? = some r1 := by
          rw [hh_u2]; exact heapAlloc_getElem?_new st1 r1
        have h_f2_base : lookupReg s_f2.regs base = some (.vRec baseAddr) := by
          rw [hr_f2, hr1]; exact hbase_reg
        have h_f2_heap : s_f2.heap[baseAddr]? = some baseRec := by
          rw [hh_f2, hh1]; exact hbase_rec
        by_cases hf2_bounds : f2 < baseRec.fields.length
        · let r_final : RecordVal :=
            applyMultiUpdate baseRec
              (fuseUpdatePair { field := f1, value := v1 } { field := f2, value := v2 })
          have hr_final_eq : applySingleUpdate r1 { field := f2, value := v2 } = r_final :=
            applySingleUpdate_twice_eq_fusePair baseRec
              { field := f1, value := v1 } { field := f2, value := v2 }
          have hall_fused :
              allFieldsInBounds baseRec.fields.length
                (fuseUpdatePair { field := f1, value := v1 } { field := f2, value := v2 }) = true := by
            unfold fuseUpdatePair
            by_cases hfeq : f1 = f2
            · simp [hfeq, allFieldsInBounds, hf2_bounds]
            · simp [hfeq, allFieldsInBounds, hf1_bounds, hf2_bounds]
          have hu_eq :
              execBlock st [.recWith t1 base [(f1, e1)], .recWith t2 t1 [(f2, e2)]] =
              setReg (heapAlloc s_u2 r_final).1 t2 (.vRec (heapAlloc s_u2 r_final).2) := by
            rw [hu_step2]
            unfold execInstr
            simp only [hnt_mid, Bool.false_eq_true, ↓reduceIte,
              evalUpdateExprs, he2_mid, h_u2_t1, h_u2_heap, allFieldsInBounds,
              hr1_len, hf2_bounds, decide_true, Bool.and_self,
              applyMultiUpdate_cons, applyMultiUpdate_nil, hr_final_eq]
          have hf_eq :
              execBlock st [.recWith t2 base (fusePairExprs f1 e1 f2 e2)] =
              setReg (heapAlloc s_f2 r_final).1 t2 (.vRec (heapAlloc s_f2 r_final).2) := by
            simp only [execBlock_cons, execBlock_nil]
            unfold execInstr
            simp only [hnt, Bool.false_eq_true, ↓reduceIte, h_eval_fused,
              h_f2_base, h_f2_heap, hall_fused]
            rfl
          rw [hu_eq, hf_eq]
          refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
          · simp [setReg, heapAlloc, hnt_f2, hnt_u2]
          · simp [setReg, heapAlloc, htr2]
          · intro _ r hr
            by_cases hrt2 : r = t2
            · subst hrt2
              rw [derefVal_heapAlloc_setReg_eq, derefVal_heapAlloc_setReg_eq]
            · have hrt1 : r ≠ t1 := by
                rcases hr with h1 | h2
                · exact h1
                · exact False.elim (hrt2 h2)
              rw [derefVal_heapAlloc_setReg_ne s_f2 r_final t2 r hwf_f2 hrt2]
              rw [derefVal_heapAlloc_setReg_ne s_u2 r_final t2 r hwf_u2 hrt2]
              have hd1 : derefVal s_f2 r = derefVal st1 r := by
                simp [derefVal, hr_f2, hh_f2]
              have hd2 : derefVal s_u2 r = derefVal st_mid r := by
                simp [derefVal, hr_u2, hh_u2]; rfl
              rw [hd1, hd2]
              exact (derefVal_heapAlloc_setReg_ne st1 r1 t1 r hwf1 hrt1).symm
          · intro _
            have h_af : (setReg (heapAlloc s_f2 r_final).1 t2 (.vRec (heapAlloc s_f2 r_final).2)).allocCount
                = st.allocCount + 1 := by
              simp [setReg, heapAlloc, ha_f2, ha1]
            have h_au : (setReg (heapAlloc s_u2 r_final).1 t2 (.vRec (heapAlloc s_u2 r_final).2)).allocCount
                = st.allocCount + 2 := by
              simp [setReg, heapAlloc, ha_u2, ha1]
            exact ⟨h_af, h_au, by omega⟩
        · have hall_fused_false :
              allFieldsInBounds baseRec.fields.length
                (fuseUpdatePair { field := f1, value := v1 } { field := f2, value := v2 }) = false := by
            unfold fuseUpdatePair
            by_cases hfeq : f1 = f2
            · simp [hfeq, allFieldsInBounds, hf2_bounds]
            · simp [hfeq, allFieldsInBounds, hf1_bounds, hf2_bounds]
          have hu_eq :
              execBlock st [.recWith t1 base [(f1, e1)], .recWith t2 t1 [(f2, e2)]] =
              trapState s_u2 := by
            rw [hu_step2]
            unfold execInstr
            simp only [hnt_mid, Bool.false_eq_true, ↓reduceIte,
              evalUpdateExprs, he2_mid, h_u2_t1, h_u2_heap, allFieldsInBounds,
              hr1_len, hf2_bounds, decide_false, Bool.false_and]
          have hf_eq :
              execBlock st [.recWith t2 base (fusePairExprs f1 e1 f2 e2)] =
              trapState s_f2 := by
            simp only [execBlock_cons, execBlock_nil]
            unfold execInstr
            simp only [hnt, Bool.false_eq_true, ↓reduceIte, h_eval_fused,
              h_f2_base, h_f2_heap, hall_fused_false, Bool.false_eq_true]
          rw [hu_eq, hf_eq]
          refine ⟨⟨rfl, htr2.symm, ?_⟩, ?_⟩
          · intro hfalse; simp [trapState] at hfalse
          · intro hfalse; simp [trapState] at hfalse

/-- Single-instruction pointer-agnostic congruence: if `s1` and `s2` are `ObsEquiv` on all
    registers read by `ins` (and `ins` is pointer-opaque), then executing `ins` preserves
    `ObsEquiv` (adding `instrDst ins` to the agreeing set) and preserves any constant
    allocation-count offset `k` on non-trapping runs. -/
theorem execInstr_obsEquiv_congr
    (P : RegId → Prop) (s1 s2 : ExecState) (ins : Instr) (k : Nat)
    (hwf1 : StateWF s1) (hwf2 : StateWF s2)
    (hopaque : instrPointerOpaque ins = true)
    (hreads : ∀ r, instrUsesReg r ins = true → P r)
    (heq : ObsEquiv P s1 s2)
    (halloc : s1.trapped = false → s1.allocCount + k = s2.allocCount) :
    ObsEquiv (fun r => P r ∨ r = instrDst ins) (execInstr s1 ins) (execInstr s2 ins) ∧
    ((execInstr s1 ins).trapped = false →
      (execInstr s1 ins).allocCount + k = (execInstr s2 ins).allocCount) := by
  rcases heq with ⟨htrap, htrace, hderef⟩
  by_cases ht : s1.trapped = true
  · have ht2 : s2.trapped = true := by rw [← htrap, ht]
    simp only [execInstr, ht, ht2, ↓reduceIte]
    refine ⟨⟨htrap, htrace, ?_⟩, ?_⟩
    · intro hfalse; rw [ht] at hfalse; cases hfalse
    · intro hfalse; cases hfalse
  · have ht1 : s1.trapped = false := Bool.eq_false_iff.mpr ht
    have ht2 : s2.trapped = false := by rw [← htrap, ht1]
    have hd : ∀ r, P r → derefVal s1 r = derefVal s2 r := hderef ht1
    have ha0 : s1.allocCount + k = s2.allocCount := halloc ht1
    cases ins with
    | aliasCheck _ _ _ => simp [instrPointerOpaque] at hopaque
    | allocRec dst tag initExprs =>
      have hel := evalExprList_obsEquiv s1 s2 initExprs htrace htrap
        (fun r hr => hd r (hreads r (by simp [instrUsesReg, hr])))
      unfold execInstr
      simp only [ht1, ht2, Bool.false_eq_true, ↓reduceIte]
      cases h1 : evalExprList s1 initExprs with
      | mk s1a vs1 =>
        cases h2 : evalExprList s2 initExprs with
        | mk s2a vs2 =>
          rw [h1, h2] at hel
          rcases hel with ⟨hvs, htra, htrapa, hr1a, hh1a, ha1a, hr2a, hh2a, ha2a⟩
          subst hvs
          simp only []
          cases vs1 with
          | none =>
            refine ⟨⟨rfl, htra, fun hf => by simp [trapState] at hf⟩,
              fun hf => by simp [trapState] at hf⟩
          | some vs =>
            have hwf1a : StateWF s1a := StateWF_of_same_regs_heap s1a s1 hr1a hh1a hwf1
            have hwf2a : StateWF s2a := StateWF_of_same_regs_heap s2a s2 hr2a hh2a hwf2
            refine ⟨⟨htrapa, htra, ?_⟩, ?_⟩
            · intro _ r hr
              by_cases hdst : r = dst
              · subst hdst
                rw [derefVal_heapAlloc_setReg_eq, derefVal_heapAlloc_setReg_eq]
              · have hpr : P r := by
                  rcases hr with hp | hEq
                  · exact hp
                  · exact False.elim (hdst hEq)
                rw [derefVal_heapAlloc_setReg_ne s1a _ dst r hwf1a hdst]
                rw [derefVal_heapAlloc_setReg_ne s2a _ dst r hwf2a hdst]
                simpa [derefVal, hr1a, hh1a, hr2a, hh2a] using hd r hpr
            · intro _
              simp only [setReg, heapAlloc, ha1a, ha2a]
              omega
    | recWith dst base updates =>
      have heu := evalUpdateExprs_obsEquiv s1 s2 updates htrace htrap
        (fun r hr => hd r (hreads r (by simp [instrUsesReg, hr])))
      have hbase_eq : derefVal s1 base = derefVal s2 base :=
        hd base (hreads base (by simp [instrUsesReg]))
      unfold execInstr
      simp only [ht1, ht2, Bool.false_eq_true, ↓reduceIte]
      cases h1 : evalUpdateExprs s1 updates with
      | mk s1a us1 =>
        cases h2 : evalUpdateExprs s2 updates with
        | mk s2a us2 =>
          rw [h1, h2] at heu
          rcases heu with ⟨hus, htra, htrapa, hr1a, hh1a, ha1a, hr2a, hh2a, ha2a⟩
          subst hus
          simp only []
          cases us1 with
          | none =>
            refine ⟨⟨rfl, htra, fun hf => by simp [trapState] at hf⟩,
              fun hf => by simp [trapState] at hf⟩
          | some us =>
            have hwf1a : StateWF s1a := StateWF_of_same_regs_heap s1a s1 hr1a hh1a hwf1
            have hwf2a : StateWF s2a := StateWF_of_same_regs_heap s2a s2 hr2a hh2a hwf2
            have hbase_a : derefVal s1a base = derefVal s2a base := by
              simpa [derefVal, hr1a, hh1a, hr2a, hh2a] using hbase_eq
            unfold derefVal at hbase_a
            cases hb1 : lookupReg s1a.regs base with
            | none =>
              rw [hb1] at hbase_a
              cases hb2 : lookupReg s2a.regs base with
              | none =>
                refine ⟨⟨rfl, htra, fun hf => by simp [trapState] at hf⟩,
                  fun hf => by simp [trapState] at hf⟩
              | some rv2 =>
                cases rv2 with
                | vInt _ => simp [hb2] at hbase_a
                | vRec a2 =>
                  simp [hb2] at hbase_a
                  cases hh2b : s2a.heap[a2]? with
                  | none =>
                    simp only [hh2b]
                    refine ⟨⟨rfl, htra, fun hf => by simp [trapState] at hf⟩,
                      fun hf => by simp [trapState] at hf⟩
                  | some _ => simp [hh2b] at hbase_a
            | some rv1 =>
              rw [hb1] at hbase_a
              cases rv1 with
              | vInt _ =>
                cases hb2 : lookupReg s2a.regs base with
                | none => simp [hb2] at hbase_a
                | some rv2 =>
                  cases rv2 with
                  | vInt _ =>
                    refine ⟨⟨rfl, htra, fun hf => by simp [trapState] at hf⟩,
                      fun hf => by simp [trapState] at hf⟩
                  | vRec a2 =>
                    simp [hb2] at hbase_a
                    cases hh2b : s2a.heap[a2]? <;> simp [hh2b] at hbase_a
              | vRec a1 =>
                cases hh1b : s1a.heap[a1]? with
                | none =>
                  simp [hh1b] at hbase_a
                  cases hb2 : lookupReg s2a.regs base with
                  | none =>
                    simp only [hh1b]
                    refine ⟨⟨rfl, htra, fun hf => by simp [trapState] at hf⟩,
                      fun hf => by simp [trapState] at hf⟩
                  | some rv2 =>
                    cases rv2 with
                    | vInt _ => simp [hb2] at hbase_a
                    | vRec a2 =>
                      simp [hb2] at hbase_a
                      cases hh2b : s2a.heap[a2]? with
                      | none =>
                        simp only [hh1b, hh2b]
                        refine ⟨⟨rfl, htra, fun hf => by simp [trapState] at hf⟩,
                          fun hf => by simp [trapState] at hf⟩
                      | some _ => simp [hh2b] at hbase_a
                | some baseRec1 =>
                  simp [hh1b] at hbase_a
                  cases hb2 : lookupReg s2a.regs base with
                  | none => simp [hb2] at hbase_a
                  | some rv2 =>
                    cases rv2 with
                    | vInt _ => simp [hb2] at hbase_a
                    | vRec a2 =>
                      simp [hb2] at hbase_a
                      cases hh2b : s2a.heap[a2]? with
                      | none => simp [hh2b] at hbase_a
                      | some baseRec2 =>
                        simp [hh2b] at hbase_a
                        subst hbase_a
                        simp only [hh1b, hh2b]
                        by_cases hbd : allFieldsInBounds baseRec1.fields.length us = true
                        · simp only [hbd, ↓reduceIte]
                          refine ⟨⟨htrapa, htra, ?_⟩, ?_⟩
                          · intro _ r hr
                            by_cases hdst : r = dst
                            · subst hdst
                              rw [derefVal_heapAlloc_setReg_eq, derefVal_heapAlloc_setReg_eq]
                            · have hpr : P r := by
                                rcases hr with hp | hEq
                                · exact hp
                                · exact False.elim (hdst hEq)
                              rw [derefVal_heapAlloc_setReg_ne s1a _ dst r hwf1a hdst]
                              rw [derefVal_heapAlloc_setReg_ne s2a _ dst r hwf2a hdst]
                              simpa [derefVal, hr1a, hh1a, hr2a, hh2a] using hd r hpr
                          · intro _
                            simp only [setReg, heapAlloc, ha1a, ha2a]
                            omega
                        · simp only [hbd, Bool.false_eq_true, ↓reduceIte]
                          refine ⟨⟨rfl, htra, fun hf => by simp [trapState] at hf⟩,
                            fun hf => by simp [trapState] at hf⟩
    | loadField dst recReg field =>
      have hrec_eq : derefVal s1 recReg = derefVal s2 recReg :=
        hd recReg (hreads recReg (by simp [instrUsesReg]))
      unfold execInstr
      simp only [ht1, ht2, Bool.false_eq_true, ↓reduceIte]
      unfold derefVal at hrec_eq
      cases hb1 : lookupReg s1.regs recReg with
      | none =>
        rw [hb1] at hrec_eq
        cases hb2 : lookupReg s2.regs recReg with
        | none =>
          refine ⟨⟨rfl, htrace, fun hf => by simp [trapState] at hf⟩,
            fun hf => by simp [trapState] at hf⟩
        | some rv2 =>
          cases rv2 with
          | vInt _ => simp [hb2] at hrec_eq
          | vRec a2 =>
            simp [hb2] at hrec_eq
            cases hh2b : s2.heap[a2]? with
            | none =>
              simp only [hh2b]
              refine ⟨⟨rfl, htrace, fun hf => by simp [trapState] at hf⟩,
                fun hf => by simp [trapState] at hf⟩
            | some _ => simp [hh2b] at hrec_eq
      | some rv1 =>
        rw [hb1] at hrec_eq
        cases rv1 with
        | vInt _ =>
          cases hb2 : lookupReg s2.regs recReg with
          | none => simp [hb2] at hrec_eq
          | some rv2 =>
            cases rv2 with
            | vInt _ =>
              refine ⟨⟨rfl, htrace, fun hf => by simp [trapState] at hf⟩,
                fun hf => by simp [trapState] at hf⟩
            | vRec a2 =>
              simp [hb2] at hrec_eq
              cases hh2b : s2.heap[a2]? <;> simp [hh2b] at hrec_eq
        | vRec a1 =>
          cases hh1b : s1.heap[a1]? with
          | none =>
            simp [hh1b] at hrec_eq
            cases hb2 : lookupReg s2.regs recReg with
            | none =>
              simp only [hh1b]
              refine ⟨⟨rfl, htrace, fun hf => by simp [trapState] at hf⟩,
                fun hf => by simp [trapState] at hf⟩
            | some rv2 =>
              cases rv2 with
              | vInt _ => simp [hb2] at hrec_eq
              | vRec a2 =>
                simp [hb2] at hrec_eq
                cases hh2b : s2.heap[a2]? with
                | none =>
                  simp only [hh1b, hh2b]
                  refine ⟨⟨rfl, htrace, fun hf => by simp [trapState] at hf⟩,
                    fun hf => by simp [trapState] at hf⟩
                | some _ => simp [hh2b] at hrec_eq
          | some rec1 =>
            simp [hh1b] at hrec_eq
            cases hb2 : lookupReg s2.regs recReg with
            | none => simp [hb2] at hrec_eq
            | some rv2 =>
              cases rv2 with
              | vInt _ => simp [hb2] at hrec_eq
              | vRec a2 =>
                simp [hb2] at hrec_eq
                cases hh2b : s2.heap[a2]? with
                | none => simp [hh2b] at hrec_eq
                | some rec2 =>
                  simp [hh2b] at hrec_eq
                  subst hrec_eq
                  simp only [hh1b, hh2b]
                  cases hf : rec1.fields[field]? with
                  | none =>
                    refine ⟨⟨rfl, htrace, fun hff => by simp [trapState] at hff⟩,
                      fun hff => by simp [trapState] at hff⟩
                  | some fv =>
                    refine ⟨⟨htrap, htrace, ?_⟩, ?_⟩
                    · intro _ r hr
                      by_cases hdst : r = dst
                      · subst hdst
                        rw [derefVal_setReg_vInt_eq, derefVal_setReg_vInt_eq]
                      · have hpr : P r := by
                          rcases hr with hp | hEq
                          · exact hp
                          · exact False.elim (hdst hEq)
                        rw [derefVal_setReg_vInt_ne s1 dst r fv hdst]
                        rw [derefVal_setReg_vInt_ne s2 dst r fv hdst]
                        exact hd r hpr
                    · intro _
                      simp only [setReg]
                      exact ha0

/-- Helper: executing any pointer-opaque block on two states that agree on ALL registers
    preserves full `ObsEquiv` and any allocation-count offset `k`. -/
theorem execBlock_obsEquiv_all
    (ts : List Instr) (a b : ExecState) (k : Nat)
    (ha : StateWF a) (hb : StateWF b)
    (hop : blockPointerOpaque ts = true)
    (h1 : ObsEquiv (fun _ => True) a b)
    (h2 : a.trapped = false → a.allocCount + k = b.allocCount) :
    ObsEquiv (fun _ => True) (execBlock a ts) (execBlock b ts) ∧
    ((execBlock a ts).trapped = false →
      (execBlock a ts).allocCount + k = (execBlock b ts).allocCount) := by
  induction ts generalizing a b with
  | nil => exact ⟨h1, h2⟩
  | cons j jt ihj =>
    simp only [blockPointerOpaque, Bool.and_eq_true] at hop
    have hjs := execInstr_obsEquiv_congr (fun _ => True) a b j k ha hb hop.1
      (fun _ _ => trivial) h1 h2
    have h1' : ObsEquiv (fun _ => True) (execInstr a j) (execInstr b j) :=
      ⟨hjs.1.1, hjs.1.2.1, fun hnt r _ => hjs.1.2.2 hnt r (Or.inl trivial)⟩
    exact ihj (execInstr a j) (execInstr b j)
      (execInstr_preserves_StateWF a j ha)
      (execInstr_preserves_StateWF b j hb)
      hop.2 h1' hjs.2

/-- Block-level congruence: if `s1` and `s2` agree on all registers except possibly a dead
    register `t1` (not read in `rest` before being overwritten), and `rest` is pointer-opaque,
    then executing `rest` preserves observational equivalence on all registers `≠ t1`
    and preserves the allocation-count delta `k`. -/
theorem execBlock_obsEquiv_dead_reg
    (t1 : RegId) (rest : List Instr) (s1 s2 : ExecState) (k : Nat)
    (hwf1 : StateWF s1) (hwf2 : StateWF s2)
    (hdead : regUsedInBlock t1 rest = false)
    (hopaque : blockPointerOpaque rest = true)
    (heq : ObsEquiv (fun r => r ≠ t1) s1 s2)
    (halloc : s1.trapped = false → s1.allocCount + k = s2.allocCount) :
    ObsEquiv (fun r => r ≠ t1) (execBlock s1 rest) (execBlock s2 rest) ∧
    ((execBlock s1 rest).trapped = false →
      (execBlock s1 rest).allocCount + k = (execBlock s2 rest).allocCount) := by
  induction rest generalizing s1 s2 with
  | nil => exact ⟨heq, halloc⟩
  | cons ins tail ih =>
    simp only [regUsedInBlock] at hdead
    simp only [blockPointerOpaque, Bool.and_eq_true] at hopaque
    have hnotuse : instrUsesReg t1 ins = false := by
      cases hu : instrUsesReg t1 ins with
      | false => rfl
      | true => rw [hu] at hdead; simp at hdead
    rw [hnotuse] at hdead
    simp only [Bool.false_eq_true, ↓reduceIte] at hdead
    have hreads : ∀ r, instrUsesReg r ins = true → r ≠ t1 := by
      intro r hr heq_r
      subst heq_r
      rw [hr] at hnotuse
      cases hnotuse
    have hstep := execInstr_obsEquiv_congr (fun r => r ≠ t1) s1 s2 ins k
      hwf1 hwf2 hopaque.1 hreads heq halloc
    have hwf1' := execInstr_preserves_StateWF s1 ins hwf1
    have hwf2' := execInstr_preserves_StateWF s2 ins hwf2
    by_cases hdst : instrDst ins = t1
    · have heq_all : ObsEquiv (fun _ => True) (execInstr s1 ins) (execInstr s2 ins) := by
        rcases hstep.1 with ⟨ht, htr, hd⟩
        refine ⟨ht, htr, fun hnt r _ => hd hnt r ?_⟩
        by_cases hrt : r = t1
        · exact Or.inr (hrt.trans hdst.symm)
        · exact Or.inl hrt
      have hres := execBlock_obsEquiv_all tail (execInstr s1 ins) (execInstr s2 ins) k
        hwf1' hwf2' hopaque.2 heq_all hstep.2
      exact ⟨⟨hres.1.1, hres.1.2.1, fun hnt r _ => hres.1.2.2 hnt r trivial⟩, hres.2⟩
    · have hdst_false : (instrDst ins == t1) = false := beq_false_of_ne hdst
      rw [hdst_false] at hdead
      simp only [Bool.false_eq_true, ↓reduceIte] at hdead
      have heq' : ObsEquiv (fun r => r ≠ t1) (execInstr s1 ins) (execInstr s2 ins) :=
        ⟨hstep.1.1, hstep.1.2.1, fun hnt r hr => hstep.1.2.2 hnt r (Or.inl hr)⟩
      exact ih (execInstr s1 ins) (execInstr s2 ins) hwf1' hwf2' hdead hopaque.2 heq' hstep.2

/-- End-to-End Block-Level Fusion Soundness Theorem:
    When `canFuseWithPair` approves fusing the head pair of a block
      `recWith t1 base [(f1, e1)] :: recWith t2 base2 [(f2, e2)] :: rest`,
    executing the fused block produces the exact same `trapped` status, `trace`,
    and live-out dereferenced register values (for all `r ≠ t1`) as the unfused block,
    while strictly eliminating 1 heap allocation on every non-trapping run. -/
theorem fuseBlockOnce_head_sound
    (st : ExecState) (hwf : StateWF st) (hnt : st.trapped = false)
    (t1 t2 base base2 : RegId) (f1 f2 : FieldId) (e1 e2 : Expr)
    (rest : List Instr)
    (baseAddr : HeapAddr) (baseRec : RecordVal) (st1 : ExecState) (v1 : Val)
    (hgate : canFuseWithPair t1 f1 e1 t2 base2 f2 e2 rest = true)
    (hbase_reg : lookupReg st.regs base = some (.vRec baseAddr))
    (hbase_rec : st.heap[baseAddr]? = some baseRec)
    (hf1_bounds : f1 < baseRec.fields.length)
    (he1 : evalExpr st e1 = (st1, some v1)) :
    let prog_unfused :=
      .recWith t1 base [(f1, e1)] :: .recWith t2 base2 [(f2, e2)] :: rest
    let prog_fused := fuseBlockOnce prog_unfused
    let s_unfused := execBlock st prog_unfused
    let s_fused := execBlock st prog_fused
    ObsEquiv (fun r => r ≠ t1) s_fused s_unfused ∧
    (s_unfused.trapped = false → s_fused.allocCount + 1 = s_unfused.allocCount) := by
  have hconds := (canFuseWithPair_iff t1 f1 e1 t2 base2 f2 e2 rest).mp hgate
  rcases hconds with ⟨hbase2_eq, hunused, hdead_or_eq, hpure_or_ne, hopaque⟩
  subst base2
  have hpure_if_eq : f1 = f2 → exprIsPure e1 = true := by
    intro hfeq
    rcases hpure_or_ne with hne | hp
    · exact False.elim (hne hfeq)
    · exact hp
  have hpair := with_chain_pair_fusion_sound st hwf hnt t1 t2 base f1 f2 e1 e2
    baseAddr baseRec st1 v1 hbase_reg hbase_rec hf1_bounds he1 hunused hpure_if_eq
  have hwf_u : StateWF (execBlock st [.recWith t1 base [(f1, e1)], .recWith t2 t1 [(f2, e2)]]) :=
    execInstr_preserves_StateWF _ _ (execInstr_preserves_StateWF st _ hwf)
  have hwf_f : StateWF (execBlock st [.recWith t2 base (fusePairExprs f1 e1 f2 e2)]) :=
    execInstr_preserves_StateWF st _ hwf
  have hfuse_def :
      fuseBlockOnce (.recWith t1 base [(f1, e1)] :: .recWith t2 t1 [(f2, e2)] :: rest) =
      .recWith t2 base (fusePairExprs f1 e1 f2 e2) :: rest := by
    simp [fuseBlockOnce, hgate]
  have hsplit_u :
      execBlock st (.recWith t1 base [(f1, e1)] :: .recWith t2 t1 [(f2, e2)] :: rest) =
      execBlock (execBlock st [.recWith t1 base [(f1, e1)], .recWith t2 t1 [(f2, e2)]]) rest := rfl
  have hsplit_f :
      execBlock st (.recWith t2 base (fusePairExprs f1 e1 f2 e2) :: rest) =
      execBlock (execBlock st [.recWith t2 base (fusePairExprs f1 e1 f2 e2)]) rest := rfl
  simp only [hfuse_def, hsplit_u, hsplit_f]
  have halloc_mid :
      (execBlock st [.recWith t2 base (fusePairExprs f1 e1 f2 e2)]).trapped = false →
      (execBlock st [.recWith t2 base (fusePairExprs f1 e1 f2 e2)]).allocCount + 1 =
      (execBlock st [.recWith t1 base [(f1, e1)], .recWith t2 t1 [(f2, e2)]]).allocCount := by
    intro hnt_f
    have hnt_u : (execBlock st [.recWith t1 base [(f1, e1)], .recWith t2 t1 [(f2, e2)]]).trapped = false := by
      rw [← hpair.1.1, hnt_f]
    exact (hpair.2 hnt_u).2.2
  rcases hdead_or_eq with ht2_eq | hdead
  · have heq_all : ObsEquiv (fun _ => True)
        (execBlock st [.recWith t2 base (fusePairExprs f1 e1 f2 e2)])
        (execBlock st [.recWith t1 base [(f1, e1)], .recWith t2 t1 [(f2, e2)]]) := by
      refine ⟨hpair.1.1, hpair.1.2.1, fun hnt_f r _ => hpair.1.2.2 hnt_f r ?_⟩
      by_cases hrt : r = t1
      · exact Or.inr (hrt.trans ht2_eq.symm)
      · exact Or.inl hrt
    have hres := execBlock_obsEquiv_all rest _ _ 1 hwf_f hwf_u hopaque heq_all halloc_mid
    refine ⟨⟨hres.1.1, hres.1.2.1, fun hnt_f r _ => hres.1.2.2 hnt_f r trivial⟩, ?_⟩
    intro hnt_u
    exact hres.2 (by rw [hres.1.1, hnt_u])
  · have heq_ne : ObsEquiv (fun r => r ≠ t1)
        (execBlock st [.recWith t2 base (fusePairExprs f1 e1 f2 e2)])
        (execBlock st [.recWith t1 base [(f1, e1)], .recWith t2 t1 [(f2, e2)]]) :=
      ⟨hpair.1.1, hpair.1.2.1, fun hnt_f r hr => hpair.1.2.2 hnt_f r (Or.inl hr)⟩
    have hres := execBlock_obsEquiv_dead_reg t1 rest _ _ 1 hwf_f hwf_u hdead hopaque heq_ne halloc_mid
    refine ⟨hres.1, ?_⟩
    intro hnt_u
    exact hres.2 (by rw [hres.1.1, hnt_u])

/-! ## Section 6: N-Step Pure Chain Fusion Soundness & Allocation Reduction -/

/-- Build an unfused N-step chain of single-field constant `recWith` instructions
    starting from register `cur` and updating register `cur` via SSA chain. -/
def buildUnfusedChain (cur : RegId) : List FieldUpdate → List Instr
  | [] => []
  | u :: us => .recWith cur cur [(u.field, .const u.value)] :: buildUnfusedChain cur us

/-- Build a single fused `recWith` instruction for a list of constant field updates,
    deduplicated with right-wins override via `fuseUpdateList`. -/
def buildFusedChainInstr (dst base : RegId) (us : List FieldUpdate) : Instr :=
  .recWith dst base ((fuseUpdateList us).map (fun u => (u.field, .const u.value)))

theorem evalUpdateExprs_const_map (st : ExecState) (us : List FieldUpdate) :
    evalUpdateExprs st (us.map (fun u => (u.field, .const u.value))) = (st, some us) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp [evalUpdateExprs, evalExpr, ih]

/-- Executing `buildUnfusedChain cur us` on a valid record performs `us.length` heap
    allocations and ends with `cur` holding `applyMultiUpdate baseRec us`. -/
theorem execBlock_buildUnfusedChain
    (st : ExecState) (hnt : st.trapped = false)
    (cur : RegId) (baseAddr : HeapAddr) (baseRec : RecordVal)
    (us : List FieldUpdate)
    (hreg : lookupReg st.regs cur = some (.vRec baseAddr))
    (hrec : st.heap[baseAddr]? = some baseRec)
    (hbounds : allFieldsInBounds baseRec.fields.length us = true) :
    let s_end := execBlock st (buildUnfusedChain cur us)
    s_end.trapped = false ∧
    s_end.trace = st.trace ∧
    s_end.allocCount = st.allocCount + us.length ∧
    derefVal s_end cur = some (.dRec (applyMultiUpdate baseRec us)) := by
  induction us generalizing st baseAddr baseRec with
  | nil =>
    simp only [buildUnfusedChain, execBlock_nil, List.length_nil, Nat.add_zero,
      applyMultiUpdate_nil, hnt, true_and]
    simp only [derefVal, hreg, hrec]
    rfl
  | cons u us ih =>
    simp only [allFieldsInBounds, Bool.and_eq_true, decide_eq_true_eq] at hbounds
    rcases hbounds with ⟨hu, hrest⟩
    let r1 := applySingleUpdate baseRec u
    have hr1_len : r1.fields.length = baseRec.fields.length :=
      applySingleUpdate_fields_length baseRec u
    let st1 := setReg (heapAlloc st r1).1 cur (.vRec (heapAlloc st r1).2)
    have hstep : execInstr st (.recWith cur cur [(u.field, .const u.value)]) = st1 := by
      unfold execInstr
      simp only [hnt, Bool.false_eq_true, ↓reduceIte, evalUpdateExprs, evalExpr,
        hreg, hrec, allFieldsInBounds, hu, decide_true, Bool.and_self,
        applyMultiUpdate_cons, applyMultiUpdate_nil]
      rfl
    simp only [buildUnfusedChain, execBlock_cons, hstep]
    have hnt1 : st1.trapped = false := by simp [st1, setReg, heapAlloc, hnt]
    have hreg1 : lookupReg st1.regs cur = some (.vRec (heapAlloc st r1).2) :=
      lookupReg_setReg_eq _ cur _
    have hrec1 : st1.heap[(heapAlloc st r1).2]? = some r1 :=
      heapAlloc_getElem?_new st r1
    have hrest' : allFieldsInBounds r1.fields.length us = true := by
      rw [hr1_len]; exact hrest
    have hih := ih st1 hnt1 (heapAlloc st r1).2 r1 hreg1 hrec1 hrest'
    rcases hih with ⟨ht_end, htr_end, ha_end, hd_end⟩
    refine ⟨ht_end, ?_, ?_, hd_end⟩
    · simp only [st1, setReg, heapAlloc] at htr_end; exact htr_end
    · rw [ha_end]
      simp only [st1, setReg, heapAlloc, List.length_cons]
      omega

/-- N-Step Chain Fusion Theorem:
    Fusing any non-empty N-step chain of pure `with` updates `us` into a single
    right-wins deduplicated `recWith` instruction yields the exact same final `RecordVal`,
    identical trace/non-trapped status, and strictly reduces heap allocations from
    `us.length` to `1` (eliminating `us.length - 1` intermediate allocations). -/
theorem with_chain_n_fusion_sound
    (st : ExecState) (hnt : st.trapped = false)
    (cur : RegId) (baseAddr : HeapAddr) (baseRec : RecordVal)
    (us : List FieldUpdate)
    (hne : 1 ≤ us.length)
    (hreg : lookupReg st.regs cur = some (.vRec baseAddr))
    (hrec : st.heap[baseAddr]? = some baseRec)
    (hbounds : allFieldsInBounds baseRec.fields.length us = true) :
    let s_unfused := execBlock st (buildUnfusedChain cur us)
    let s_fused := execBlock st [buildFusedChainInstr cur cur us]
    s_fused.trapped = false ∧
    s_unfused.trapped = false ∧
    s_fused.trace = s_unfused.trace ∧
    derefVal s_fused cur = derefVal s_unfused cur ∧
    s_fused.allocCount = st.allocCount + 1 ∧
    s_unfused.allocCount = st.allocCount + us.length ∧
    s_fused.allocCount + (us.length - 1) = s_unfused.allocCount := by
  have hu := execBlock_buildUnfusedChain st hnt cur baseAddr baseRec us hreg hrec hbounds
  have hbf : allFieldsInBounds baseRec.fields.length (fuseUpdateList us) = true :=
    allFieldsInBounds_fuseUpdateList baseRec.fields.length us hbounds
  have hf_eq :
      execBlock st [buildFusedChainInstr cur cur us] =
      setReg (heapAlloc st (applyMultiUpdate baseRec (fuseUpdateList us))).1 cur
        (.vRec (heapAlloc st (applyMultiUpdate baseRec (fuseUpdateList us))).2) := by
    simp only [execBlock_cons, execBlock_nil, buildFusedChainInstr]
    unfold execInstr
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, evalUpdateExprs_const_map,
      hreg, hrec, hbf]
  rw [hf_eq]
  rcases hu with ⟨hu_nt, hu_tr, hu_alloc, hu_deref⟩
  refine ⟨?_, hu_nt, ?_, ?_, ?_, hu_alloc, ?_⟩
  · simp [setReg, heapAlloc, hnt]
  · simp [setReg, heapAlloc, hu_tr]
  · rw [derefVal_heapAlloc_setReg_eq, hu_deref, applyMultiUpdate_fuseUpdateList_eq]
  · simp [setReg, heapAlloc]
  · simp only [setReg, heapAlloc]
    omega

/-! ## Section 7: Concrete Executable Positive Witnesses (Kernel-Checked) -/

/-- Positive Witness 1: Disjoint-field chain `(r with { f0 = 10 }) with { f2 = 30 }`
    on 3-field record `[1, 2, 3]` fuses cleanly to `[10, 2, 30]` and reduces total
    allocations from 3 (1 init + 2 updates) to 2 (1 init + 1 fused update). -/
theorem witness_pos1_disjoint_pair_fusion :
    let init : List Instr :=
      [ .allocRec 0 1 [.const 1, .const 2, .const 3] ]
    let chain : List Instr :=
      [ .recWith 1 0 [(0, .const 10)]
      , .recWith 2 1 [(2, .const 30)]
      , .loadField 3 2 0
      , .loadField 4 2 1
      , .loadField 5 2 2 ]
    let unfused := execBlock ExecState.empty (init ++ chain)
    let fused := execBlock ExecState.empty (init ++ fuseBlockOnce chain)
    canFuseWithPair 1 0 (.const 10) 2 1 2 (.const 30)
      [.loadField 3 2 0, .loadField 4 2 1, .loadField 5 2 2] = true ∧
    unfused.trapped = false ∧
    fused.trapped = false ∧
    derefVal unfused 2 = some (.dRec { tag := 1, fields := [10, 2, 30] }) ∧
    derefVal fused 2 = derefVal unfused 2 ∧
    derefVal fused 3 = some (.dInt 10) ∧
    derefVal fused 4 = some (.dInt 2) ∧
    derefVal fused 5 = some (.dInt 30) ∧
    unfused.allocCount = 3 ∧
    fused.allocCount = 2 := by
  decide

/-- Positive Witness 2: Same-field right-wins override `(r with { f1 = 100 }) with { f1 = 200 }`
    on `[1, 2, 3]` drops the pure overwritten `100` write, yields `[1, 200, 3]`, and eliminates
    the intermediate allocation (`allocCount` drops from 3 to 2). -/
theorem witness_pos2_same_field_right_wins :
    let init : List Instr :=
      [ .allocRec 0 7 [.const 1, .const 2, .const 3] ]
    let chain : List Instr :=
      [ .recWith 1 0 [(1, .const 100)]
      , .recWith 2 1 [(1, .const 200)] ]
    let unfused := execBlock ExecState.empty (init ++ chain)
    let fused := execBlock ExecState.empty (init ++ fuseBlockOnce chain)
    fuseBlockOnce chain = [ .recWith 2 0 [(1, .const 200)] ] ∧
    unfused.trapped = false ∧
    fused.trapped = false ∧
    derefVal unfused 2 = some (.dRec { tag := 7, fields := [1, 200, 3] }) ∧
    derefVal fused 2 = derefVal unfused 2 ∧
    unfused.allocCount = 3 ∧
    fused.allocCount = 2 := by
  decide

/-- Positive Witness 3: Register-reusing chain (`t2 == t1`) with live downstream reads of `t1`
    is legal to fuse because `t2` immediately overwrites `t1`; both versions agree on all
    downstream field loads and save 1 allocation. -/
theorem witness_pos3_register_reuse_with_downstream_reads :
    let prog : List Instr :=
      [ .allocRec 0 2 [.const 5, .const 6, .const 7]
      , .recWith 1 0 [(0, .const 50)]
      , .recWith 1 1 [(2, .add (.readField 0 1) (.const 10))]
      , .loadField 2 1 0
      , .loadField 3 1 2 ]
    let unfused := execBlock ExecState.empty prog
    let fused := execBlock ExecState.empty (fuseBlockOnce prog)
    unfused.trapped = false ∧
    fused.trapped = false ∧
    derefVal fused 1 = some (.dRec { tag := 2, fields := [50, 6, 16] }) ∧
    derefVal fused 1 = derefVal unfused 1 ∧
    derefVal fused 2 = some (.dInt 50) ∧
    derefVal fused 3 = some (.dInt 16) ∧
    unfused.allocCount = 3 ∧
    fused.allocCount = 2 := by
  decide

/-- Positive Witness 4: 4-step chain with duplicate overrides reduces 4 update allocations to 1
    while deduplicating `[(0,1), (1,2), (0,9), (2,3)]` to `[(1,2), (0,9), (2,3)]`. -/
theorem witness_pos4_four_step_chain_fusion :
    let st0 := execInstr ExecState.empty (.allocRec 0 3 [.const 0, .const 0, .const 0])
    let us : List FieldUpdate :=
      [ { field := 0, value := 1 }
      , { field := 1, value := 2 }
      , { field := 0, value := 9 }
      , { field := 2, value := 3 } ]
    let unfused := execBlock st0 (buildUnfusedChain 0 us)
    let fused := execBlock st0 [buildFusedChainInstr 0 0 us]
    fuseUpdateList us =
      [ { field := 1, value := 2 }
      , { field := 0, value := 9 }
      , { field := 2, value := 3 } ] ∧
    derefVal unfused 0 = some (.dRec { tag := 3, fields := [9, 2, 3] }) ∧
    derefVal fused 0 = derefVal unfused 0 ∧
    unfused.allocCount = 5 ∧
    fused.allocCount = 2 := by
  decide

/-! ## Section 8: Negative-Control Counterexample Theorems (Precondition Necessity) -/

/-- Negative Control 1 (Live Intermediate `t1` Observed in `rest`):
    Dropping `!regUsedInBlock t1 rest` breaks soundness: `loadField 3 1 0` reads the
    intermediate record `t1` in the unfused program (returning `10`), whereas forcefully
    fusing removes `t1` and causes `loadField 3 1 0` to trap.
    `canFuseWithPair` rejects this case (`false`). -/
theorem ce1_live_intermediate_rejected_and_unsound_if_forced :
    let rest : List Instr := [ .loadField 3 1 0 ]
    let init : List Instr := [ .allocRec 0 1 [.const 1, .const 2] ]
    let unfused_prog := init ++ [ .recWith 1 0 [(0, .const 10)], .recWith 2 1 [(1, .const 20)] ] ++ rest
    let forced_fused := init ++ [ .recWith 2 0 [(0, .const 10), (1, .const 20)] ] ++ rest
    let s_u := execBlock ExecState.empty unfused_prog
    let s_f := execBlock ExecState.empty forced_fused
    canFuseWithPair 1 0 (.const 10) 2 1 1 (.const 20) rest = false ∧
    s_u.trapped = false ∧
    derefVal s_u 3 = some (.dInt 10) ∧
    s_f.trapped = true ∧
    s_u.trapped ≠ s_f.trapped := by
  decide

/-- Negative Control 2 (Data Dependence: `e2` Reads Intermediate Record `t1`):
    Dropping `!exprUsesReg t1 e2` breaks soundness: in `(r with { f0 = 10 }) with { f1 = t1.f0 + 1 }`,
    the unfused chain yields `[10, 11]`, whereas forcefully fusing causes `e2` to trap on
    missing `t1` (or read stale `r` if `t1` were rewritten to `r`).
    `canFuseWithPair` rejects this case (`false`). -/
theorem ce2_e2_depends_on_t1_rejected_and_unsound_if_forced :
    let e2 := Expr.add (.readField 1 0) (.const 1)
    let init : List Instr := [ .allocRec 0 1 [.const 1, .const 2] ]
    let unfused_prog := init ++ [ .recWith 1 0 [(0, .const 10)], .recWith 2 1 [(1, e2)] ]
    let forced_fused := init ++ [ .recWith 2 0 [(0, .const 10), (1, e2)] ]
    let s_u := execBlock ExecState.empty unfused_prog
    let s_f := execBlock ExecState.empty forced_fused
    canFuseWithPair 1 0 (.const 10) 2 1 1 e2 [] = false ∧
    s_u.trapped = false ∧
    derefVal s_u 2 = some (.dRec { tag := 1, fields := [10, 11] }) ∧
    s_f.trapped = true ∧
    s_u.trapped ≠ s_f.trapped := by
  decide

/-- Negative Control 3 (Impure Overwritten `e1` When `f1 == f2`):
    Dropping `exprIsPure e1` when `f1 == f2` breaks trace soundness: in
    `(r with { f0 = effectOp 7 10 }) with { f0 = 20 }`, unfused emits trace `[(7, 10)]`
    whereas right-wins fusion drops `e1` and emits `[]`.
    `canFuseWithPair` rejects this case (`false`). -/
theorem ce3_impure_overwritten_e1_rejected_and_drops_trace :
    let e1 := Expr.effectOp 7 (.const 10)
    let init : List Instr := [ .allocRec 0 1 [.const 1, .const 2] ]
    let unfused_prog := init ++ [ .recWith 1 0 [(0, e1)], .recWith 2 1 [(0, .const 20)] ]
    let forced_fused := init ++ [ .recWith 2 0 [(0, .const 20)] ]
    let s_u := execBlock ExecState.empty unfused_prog
    let s_f := execBlock ExecState.empty forced_fused
    canFuseWithPair 1 0 e1 2 1 0 (.const 20) [] = false ∧
    s_u.trace = [(7, 10)] ∧
    s_f.trace = [] ∧
    s_u.trace ≠ s_f.trace := by
  decide

/-- Negative Control 4 (Wrong Override Order — Left-Wins Instead of Right-Wins):
    If fusion kept `u1` instead of `u2` when `f1 == f2`, the resulting record would
    hold `100` instead of `200`, violating `(r with { f1 = 100 }) with { f1 = 200 }` semantics. -/
theorem ce4_left_wins_override_breaks_record_value :
    let r : RecordVal := { tag := 1, fields := [1, 2, 3] }
    let u1 : FieldUpdate := { field := 1, value := 100 }
    let u2 : FieldUpdate := { field := 1, value := 200 }
    let actual := applySingleUpdate (applySingleUpdate r u1) u2
    let wrong_left_wins := applySingleUpdate r u1
    actual = { tag := 1, fields := [1, 200, 3] } ∧
    wrong_left_wins = { tag := 1, fields := [1, 100, 3] } ∧
    actual ≠ wrong_left_wins := by
  decide

/-- Negative Control 5 (Pointer-Identity Observation via `aliasCheck`):
    Dropping `blockPointerOpaque rest` breaks whole-program equivalence when `rest`
    inspects raw heap addresses via `aliasCheck`. `canFuseWithPair` rejects any
    continuation containing `aliasCheck` (`false`). -/
theorem ce5_pointer_identity_check_rejected_by_gate :
    let rest : List Instr := [ .aliasCheck 3 0 2 ]
    canFuseWithPair 1 0 (.const 10) 2 1 1 (.const 20) rest = false ∧
    blockPointerOpaque rest = false := by
  decide

end ZedVerify.OptWithChainRecordFusionSound
