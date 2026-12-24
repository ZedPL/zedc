/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Flat-Array Perceus COW Invariants (`zed/selfhost/stage1_driver/rt_shim.c`)
  - Unique `rc == 1` in-place `set`/`push` observational purity
  - Shared `rc > 1` flat cloning and `len > 512` two-step hysteresis trie promotion
  - Exact element RC count conservation under all unique, clone, and promotion paths

  Repository: ZedPL/zedc
  Module: verify/lean/FlatArrUniqueCowSound.lean

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/FlatArrUniqueCowSound.lean
-/

namespace ZedVerify.FlatArrUniqueCowSound

/-! ============================================================================
    Part 1: Two-Tier Perceus Heap Model & WellFormed State Invariants
    ============================================================================ -/

/-- Promotion threshold from `rt_shim.c` (`len > 512` triggers `S1_ARR_AUX_SHARED_COW`). -/
def COW_PROMOTE_THRESHOLD : Nat := 512

/-- Concrete array representation in `rt_shim.c`:
    either a contiguous flat buffer (`S1_ARR_AUX_FLAT`) with allocated capacity `cap`
    and hysteresis flag `sharedCow` (`S1_ARR_AUX_SHARED_COW`), or a persistent 8-way trie. -/
inductive ArrRepr where
  | flat (cap : Nat) (sharedCow : Bool)
  | trie
  deriving DecidableEq, Repr

/-- Heap-allocated array object (`S1Arr`) holding RC-tracked element pointers. -/
structure ArrObj where
  rc : Nat
  repr : ArrRepr
  elems : List Nat
  deriving DecidableEq, Repr

/-- Heap-allocated RC-tracked element object (boxed value with `elem_rc = 1`). -/
structure ElemObj where
  rc : Nat
  payload : Int
  deriving DecidableEq, Repr

abbrev ArrHeap := Nat → Option ArrObj
abbrev ElemHeap := Nat → Option ElemObj
abbrev PtrEnv := List (Option Nat)

/-- Concrete two-tier Perceus machine state. -/
structure MachineState where
  arrHeap : ArrHeap
  elemHeap : ElemHeap
  arrEnv : PtrEnv
  elemEnv : PtrEnv
  nextArrId : Nat
  nextElemId : Nat

/-- Pointwise update on an array heap. -/
def arrHeapUpdate (h : ArrHeap) (p : Nat) (v : Option ArrObj) : ArrHeap :=
  fun q => if q = p then v else h q

/-- Pointwise update on an element heap. -/
def elemHeapUpdate (h : ElemHeap) (e : Nat) (v : Option ElemObj) : ElemHeap :=
  fun q => if q = e then v else h q

/-- Look up slot `x` in an option-list environment. -/
def slotGet {α : Type} : List (Option α) → Nat → Option α
  | [], _ => none
  | v :: _, 0 => v
  | _ :: xs, n + 1 => slotGet xs n

/-- Update slot `x` in an option-list environment (no-op if out of bounds). -/
def slotSet {α : Type} : List (Option α) → Nat → Option α → List (Option α)
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | y :: xs, n + 1, v => y :: slotSet xs n v

/-- Indicator `1` if `o = some p`, else `0`. -/
def optEq (o : Option Nat) (p : Nat) : Nat :=
  if o = some p then 1 else 0

/-- Count of root references to `p` in an environment `env`. -/
def rootRefs : PtrEnv → Nat → Nat
  | [], _ => 0
  | o :: xs, p => optEq o p + rootRefs xs p

/-- Count of occurrences of element pointer `e` in a list of element pointers. -/
def listCount : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, e => (if x = e then 1 else 0) + listCount xs e

/-- Count of occurrences of `e` in `xs` excluding index `skipIdx`. -/
def listCountExcept : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | _ :: xs, 0, e => listCount xs e
  | x :: xs, k + 1, e => (if x = e then 1 else 0) + listCountExcept xs k e

/-- Sum of occurrences of element pointer `e` across all live arrays with id `< bound`. -/
def arrHeapElemRefsUpTo (ah : ArrHeap) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, e =>
    arrHeapElemRefsUpTo ah n e +
      match ah n with
      | some obj => listCount obj.elems e
      | none => 0

/-- Total incoming references to element `e` from `elemEnv` roots and live arrays. -/
def totalElemRefs (st : MachineState) (e : Nat) : Nat :=
  rootRefs st.elemEnv e + arrHeapElemRefsUpTo st.arrHeap st.nextArrId e

/-- Effective reference count of array `p` (`0` if freed/absent). -/
def arrRcOf (ah : ArrHeap) (p : Nat) : Nat :=
  match ah p with
  | some obj => obj.rc
  | none => 0

/-- Effective reference count of element `e` (`0` if freed/absent). -/
def elemRcOf (eh : ElemHeap) (e : Nat) : Nat :=
  match eh e with
  | some obj => obj.rc
  | none => 0

/-- Capacity growth helper matching `s1_arr_next_cap` (ensuring `cap ≥ req` and `cap ≥ 4`). -/
def nextCap (req : Nat) : Nat :=
  if req ≤ 4 then 4 else req

/-- Grow capacity on unique flat push (`old_cap > 0 ? old_cap * 2 : 4`, clamped to `≥ len + 1`). -/
def growCap (oldCap len : Nat) : Nat :=
  let doubled := if oldCap > 0 then oldCap * 2 else 4
  if doubled ≤ len then len + 1 else doubled

/-- Generalized Perceus well-formedness invariant permitting at most one in-flight owned
    array pointer `ownedArr` and one in-flight owned element pointer `ownedElem`
    (matching the `a_ptr OWNED, val OWNED` calling convention in `rt_shim.c`). -/
structure WellFormedOwned (st : MachineState)
    (ownedArr : Option Nat) (ownedElem : Option Nat) : Prop where
  arrFresh : ∀ p, p ≥ st.nextArrId → st.arrHeap p = none
  elemFresh : ∀ e, e ≥ st.nextElemId → st.elemHeap e = none
  arrRcPos : ∀ p obj, st.arrHeap p = some obj → obj.rc > 0
  elemRcPos : ∀ e obj, st.elemHeap e = some obj → obj.rc > 0
  arrRcExact : ∀ p, arrRcOf st.arrHeap p = rootRefs st.arrEnv p + optEq ownedArr p
  elemRcExact : ∀ e, elemRcOf st.elemHeap e = totalElemRefs st e + optEq ownedElem e
  flatCapValid : ∀ p obj cap sc,
    st.arrHeap p = some obj → obj.repr = .flat cap sc → obj.elems.length ≤ cap

/-- Top-level quiescent well-formedness invariant (`ownedArr = none`, `ownedElem = none`). -/
def WellFormed (st : MachineState) : Prop :=
  WellFormedOwned st none none

/-- Initial empty machine state with `nArr` array slots and `nElem` element slots. -/
def emptyState (nArr nElem : Nat) : MachineState where
  arrHeap := fun _ => none
  elemHeap := fun _ => none
  arrEnv := List.replicate nArr none
  elemEnv := List.replicate nElem none
  nextArrId := 0
  nextElemId := 0

/-! ### Basic Helper Lemmas -/

theorem optEq_self (p : Nat) : optEq (some p) p = 1 := by
  simp [optEq]

theorem optEq_none (p : Nat) : optEq none p = 0 := by
  simp [optEq]

theorem optEq_ne {p q : Nat} (h : p ≠ q) : optEq (some p) q = 0 := by
  simp [optEq, h]

theorem nextCap_ge (req : Nat) : req ≤ nextCap req := by
  unfold nextCap; split <;> omega

theorem growCap_ge (oldCap len : Nat) : len + 1 ≤ growCap oldCap len := by
  unfold growCap
  dsimp only
  split
  · split <;> omega
  · split <;> omega

theorem rootRefs_replicate_none (n p : Nat) :
    rootRefs (List.replicate n none) p = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate, rootRefs, optEq, ih]

theorem slotGet_slotSet_self {α : Type} (env : List (Option α)) (x : Nat) (v : Option α)
    (hx : x < env.length) :
    slotGet (slotSet env x v) x = v := by
  induction env generalizing x with
  | nil => simp at hx
  | cons y ys ih =>
    cases x with
    | zero => rfl
    | succ k =>
      simp only [slotSet, slotGet]
      exact ih k (by simpa using hx)

theorem slotGet_slotSet_ne {α : Type} (env : List (Option α)) (x y : Nat) (v : Option α)
    (hxy : y ≠ x) :
    slotGet (slotSet env x v) y = slotGet env y := by
  induction env generalizing x y with
  | nil => rfl
  | cons a ys ih =>
    cases x with
    | zero =>
      cases y with
      | zero => exact False.elim (hxy rfl)
      | succ j => rfl
    | succ k =>
      cases y with
      | zero => rfl
      | succ j =>
        simp only [slotSet, slotGet]
        exact ih k j (fun h => hxy (congrArg Nat.succ h))

theorem slotSet_length {α : Type} (env : List (Option α)) (x : Nat) (v : Option α) :
    (slotSet env x v).length = env.length := by
  induction env generalizing x with
  | nil => rfl
  | cons a ys ih =>
    cases x with
    | zero => rfl
    | succ k => simp [slotSet, ih]

theorem rootRefs_ge_optEq (env : PtrEnv) (x p : Nat) :
    optEq (slotGet env x) p ≤ rootRefs env p := by
  induction env generalizing x with
  | nil => simp [slotGet, optEq, rootRefs]
  | cons a ys ih =>
    cases x with
    | zero =>
      simp only [slotGet, rootRefs]
      omega
    | succ k =>
      simp only [slotGet, rootRefs]
      have h := ih k
      omega

theorem rootRefs_slotSet (env : PtrEnv) (x : Nat) (v : Option Nat) (p : Nat)
    (hx : x < env.length) :
    rootRefs (slotSet env x v) p + optEq (slotGet env x) p =
      rootRefs env p + optEq v p := by
  induction env generalizing x with
  | nil => simp at hx
  | cons a ys ih =>
    cases x with
    | zero =>
      simp only [slotSet, slotGet, rootRefs]
      omega
    | succ k =>
      simp only [slotSet, slotGet, rootRefs]
      have h := ih k (by simpa using hx)
      omega

theorem rootRefs_unique_owner (env : PtrEnv) (x y p : Nat)
    (hxy : y ≠ x) (hx : slotGet env x = some p) (h1 : rootRefs env p = 1) :
    slotGet env y ≠ some p := by
  induction env generalizing x y with
  | nil => simp [slotGet] at hx
  | cons a ys ih =>
    cases x with
    | zero =>
      simp only [slotGet] at hx
      subst hx
      simp only [rootRefs, optEq_self] at h1
      have hrest : rootRefs ys p = 0 := by omega
      cases y with
      | zero => exact False.elim (hxy rfl)
      | succ j =>
        simp only [slotGet]
        intro hy
        have hle := rootRefs_ge_optEq ys j p
        rw [hy, optEq_self] at hle
        omega
    | succ k =>
      simp only [slotGet] at hx
      cases y with
      | zero =>
        simp only [slotGet]
        intro hy
        subst hy
        simp only [rootRefs, optEq_self] at h1
        have hle := rootRefs_ge_optEq ys k p
        rw [hx, optEq_self] at hle
        omega
      | succ j =>
        simp only [slotGet]
        simp only [rootRefs] at h1
        have hle := rootRefs_ge_optEq ys k p
        rw [hx, optEq_self] at hle
        have hrest : rootRefs ys p = 1 := by omega
        exact ih k j (fun h => hxy (congrArg Nat.succ h)) hx hrest

theorem listCount_append (xs ys : List Nat) (e : Nat) :
    listCount (xs ++ ys) e = listCount xs e + listCount ys e := by
  induction xs with
  | nil => simp [listCount]
  | cons a as ih =>
    simp only [List.cons_append, listCount, ih]
    omega

theorem listCount_singleton (x e : Nat) :
    listCount [x] e = if x = e then 1 else 0 := by
  simp [listCount]

theorem listCount_getElem_pos (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    listCount xs xs[i] ≥ 1 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => simp [listCount]
    | succ k =>
      simp only [List.getElem_cons_succ, listCount]
      have h := ih k (by simpa using hi)
      omega

theorem listCountExcept_add (xs : List Nat) (i : Nat) (e : Nat) (hi : i < xs.length) :
    listCountExcept xs i e + (if xs[i] = e then 1 else 0) = listCount xs e := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero =>
      simp only [listCountExcept, List.getElem_cons_zero, listCount]
      omega
    | succ k =>
      simp only [listCountExcept, List.getElem_cons_succ, listCount]
      have h := ih k (by simpa using hi)
      omega

theorem listCount_set (xs : List Nat) (i : Nat) (v e : Nat) (hi : i < xs.length) :
    listCount (xs.set i v) e + (if xs[i] = e then 1 else 0) =
      listCount xs e + (if v = e then 1 else 0) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero =>
      simp only [List.set, List.getElem_cons_zero, listCount]
      omega
    | succ k =>
      simp only [List.set, List.getElem_cons_succ, listCount]
      have h := ih k (by simpa using hi)
      omega

theorem listCount_set_eq_except (xs : List Nat) (i : Nat) (v e : Nat) (hi : i < xs.length) :
    listCount (xs.set i v) e = listCountExcept xs i e + (if v = e then 1 else 0) := by
  have h1 := listCount_set xs i v e hi
  have h2 := listCountExcept_add xs i e hi
  omega

theorem arrHeapElemRefsUpTo_update_ge (ah : ArrHeap) (bound p : Nat) (v : Option ArrObj) (e : Nat)
    (hp : bound ≤ p) :
    arrHeapElemRefsUpTo (arrHeapUpdate ah p v) bound e =
      arrHeapElemRefsUpTo ah bound e := by
  induction bound with
  | zero => rfl
  | succ k ih =>
    simp only [arrHeapElemRefsUpTo]
    have hne : k ≠ p := by omega
    simp only [arrHeapUpdate, hne, ite_false]
    rw [ih (by omega)]

theorem arrHeapElemRefsUpTo_update_lt (ah : ArrHeap) (bound p : Nat) (v : Option ArrObj) (e : Nat)
    (hp : p < bound) :
    arrHeapElemRefsUpTo (arrHeapUpdate ah p v) bound e +
      (match ah p with | some o => listCount o.elems e | none => 0) =
    arrHeapElemRefsUpTo ah bound e +
      (match v with | some o => listCount o.elems e | none => 0) := by
  induction bound with
  | zero => omega
  | succ k ih =>
    simp only [arrHeapElemRefsUpTo]
    by_cases hpk : p = k
    · subst hpk
      rw [arrHeapElemRefsUpTo_update_ge ah p p v e (Nat.le_refl p)]
      simp only [arrHeapUpdate, ite_true]
      omega
    · have hlt : p < k := by omega
      have hne : k ≠ p := fun h => hpk h.symm
      simp only [arrHeapUpdate, hne, ite_false]
      have h := ih hlt
      omega

theorem arrHeapElemRefsUpTo_ge_slot (ah : ArrHeap) (bound p : Nat) (obj : ArrObj) (e : Nat)
    (hp : p < bound) (hobj : ah p = some obj) :
    listCount obj.elems e ≤ arrHeapElemRefsUpTo ah bound e := by
  induction bound with
  | zero => omega
  | succ k ih =>
    simp only [arrHeapElemRefsUpTo]
    by_cases hpk : p = k
    · subst hpk
      simp only [hobj]
      omega
    · have hlt : p < k := by omega
      have h := ih hlt
      omega

theorem arrHeapElemRefsUpTo_ext {ah1 ah2 : ArrHeap} {bound e : Nat}
    (h : ∀ p, p < bound → ah1 p = ah2 p) :
    arrHeapElemRefsUpTo ah1 bound e = arrHeapElemRefsUpTo ah2 bound e := by
  induction bound with
  | zero => rfl
  | succ k ih =>
    simp only [arrHeapElemRefsUpTo]
    rw [ih (fun p hp => h p (by omega)), h k (by omega)]

/-! ### Immediate Safety & Ownership Corollaries of `WellFormed` -/

theorem emptyState_wellFormed (nArr nElem : Nat) :
    WellFormed (emptyState nArr nElem) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _; rfl
  · intro e _; rfl
  · intro p obj h; simp [emptyState] at h
  · intro e obj h; simp [emptyState] at h
  · intro p
    simp [emptyState, arrRcOf, rootRefs_replicate_none, optEq]
  · intro e
    simp [emptyState, elemRcOf, totalElemRefs, rootRefs_replicate_none,
      arrHeapElemRefsUpTo, optEq]
  · intro p obj cap sc h _; simp [emptyState] at h

theorem wellFormedOwned_arr_lt {st : MachineState} {oa oe : Option Nat}
    (hwf : WellFormedOwned st oa oe) {p : Nat} {a : ArrObj}
    (ha : st.arrHeap p = some a) : p < st.nextArrId := by
  match Nat.lt_or_ge p st.nextArrId with
  | Or.inl h => exact h
  | Or.inr h =>
    have hnone := hwf.arrFresh p h
    rw [ha] at hnone
    cases hnone

theorem wellFormedOwned_elem_lt {st : MachineState} {oa oe : Option Nat}
    (hwf : WellFormedOwned st oa oe) {e : Nat} {eo : ElemObj}
    (he : st.elemHeap e = some eo) : e < st.nextElemId := by
  match Nat.lt_or_ge e st.nextElemId with
  | Or.inl h => exact h
  | Or.inr h =>
    have hnone := hwf.elemFresh e h
    rw [he] at hnone
    cases hnone

theorem wellFormed_no_arr_uaf {st : MachineState} (hwf : WellFormed st)
    {x p : Nat} (hx : slotGet st.arrEnv x = some p) :
    ∃ obj, st.arrHeap p = some obj ∧ obj.rc ≥ 1 := by
  have hge := rootRefs_ge_optEq st.arrEnv x p
  rw [hx, optEq_self] at hge
  have hrc := hwf.arrRcExact p
  rw [optEq_none] at hrc
  cases h : st.arrHeap p with
  | none =>
    simp [arrRcOf, h] at hrc
    omega
  | some obj =>
    simp [arrRcOf, h] at hrc
    exact ⟨obj, rfl, by omega⟩

theorem wellFormed_no_elem_root_uaf {st : MachineState} (hwf : WellFormed st)
    {x e : Nat} (hx : slotGet st.elemEnv x = some e) :
    ∃ obj, st.elemHeap e = some obj ∧ obj.rc ≥ 1 := by
  have hge := rootRefs_ge_optEq st.elemEnv x e
  rw [hx, optEq_self] at hge
  have hrc := hwf.elemRcExact e
  rw [optEq_none] at hrc
  unfold totalElemRefs at hrc
  cases h : st.elemHeap e with
  | none =>
    simp [elemRcOf, h] at hrc
    omega
  | some obj =>
    simp [elemRcOf, h] at hrc
    exact ⟨obj, rfl, by omega⟩

theorem wellFormed_no_arr_elem_uaf {st : MachineState} {oa oe : Option Nat}
    (hwf : WellFormedOwned st oa oe) {p : Nat} {a : ArrObj}
    (ha : st.arrHeap p = some a) {i : Nat} (hi : i < a.elems.length) :
    ∃ eo, st.elemHeap a.elems[i] = some eo ∧ eo.rc ≥ 1 := by
  have hlt := wellFormedOwned_arr_lt hwf ha
  have hcnt := listCount_getElem_pos a.elems i hi
  have hslot := arrHeapElemRefsUpTo_ge_slot st.arrHeap st.nextArrId p a a.elems[i] hlt ha
  have hrc := hwf.elemRcExact a.elems[i]
  unfold totalElemRefs at hrc
  cases h : st.elemHeap a.elems[i] with
  | none =>
    simp [elemRcOf, h] at hrc
    omega
  | some eo =>
    simp [elemRcOf, h] at hrc
    exact ⟨eo, rfl, by omega⟩

theorem wellFormed_no_arr_leaks {st : MachineState} (hwf : WellFormed st)
    {p : Nat} {a : ArrObj} (ha : st.arrHeap p = some a) :
    rootRefs st.arrEnv p ≥ 1 := by
  have hpos := hwf.arrRcPos p a ha
  have hrc := hwf.arrRcExact p
  simp [arrRcOf, ha, optEq] at hrc
  omega

theorem wellFormed_no_elem_leaks {st : MachineState} (hwf : WellFormed st)
    {e : Nat} {eo : ElemObj} (he : st.elemHeap e = some eo) :
    totalElemRefs st e ≥ 1 := by
  have hpos := hwf.elemRcPos e eo he
  have hrc := hwf.elemRcExact e
  simp [elemRcOf, he, optEq] at hrc
  omega

theorem wellFormed_rc1_unique_arr_owner {st : MachineState} (hwf : WellFormed st)
    {x y p : Nat} {a : ArrObj} (hxy : y ≠ x)
    (hx : slotGet st.arrEnv x = some p)
    (ha : st.arrHeap p = some a) (hrc1 : a.rc = 1) :
    slotGet st.arrEnv y ≠ some p := by
  have hrc := hwf.arrRcExact p
  simp [arrRcOf, ha, hrc1, optEq] at hrc
  exact rootRefs_unique_owner st.arrEnv x y p hxy hx hrc.symm

/-! ============================================================================
    Part 2: Element-Heap RC Operations & Exact Conservation Algebra
    ============================================================================ -/

/-- Increment reference count of live element `e` (`s1_rc_dup` on element). -/
def dupElem (eh : ElemHeap) (e : Nat) : ElemHeap :=
  match eh e with
  | some obj => elemHeapUpdate eh e (some { obj with rc := obj.rc + 1 })
  | none => eh

/-- Decrement reference count of element `e`, freeing it when `rc == 1` (`s1_rc_drop`). -/
def dropElem (eh : ElemHeap) (e : Nat) : ElemHeap :=
  match eh e with
  | some obj =>
    if obj.rc ≤ 1 then elemHeapUpdate eh e none
    else elemHeapUpdate eh e (some { obj with rc := obj.rc - 1 })
  | none => eh

/-- Duplicate every element in `es` (`for i in 0..len: s1_rc_dup(data[i])`). -/
def dupElems (eh : ElemHeap) : List Nat → ElemHeap
  | [] => eh
  | x :: xs => dupElems (dupElem eh x) xs

/-- Drop every element in `es` (called when freeing a dead array). -/
def dropElems (eh : ElemHeap) : List Nat → ElemHeap
  | [] => eh
  | x :: xs => dropElems (dropElem eh x) xs

/-- Duplicate every element in `es` except index `skipIdx`
    (exact match to `rt_shim.c` lines 2588-2590 on shared flat `set`). -/
def dupElemsExcept (eh : ElemHeap) : List Nat → Nat → ElemHeap
  | [], _ => eh
  | _ :: xs, 0 => dupElems eh xs
  | x :: xs, k + 1 => dupElemsExcept (dupElem eh x) xs k

/-- Live-element liveness predicate for a list of element pointers. -/
def allLive (eh : ElemHeap) (es : List Nat) : Prop :=
  ∀ e, listCount es e > 0 → ∃ obj, eh e = some obj ∧ obj.rc > 0

theorem wellFormedOwned_allLive {st : MachineState} {oa oe : Option Nat}
    (hwf : WellFormedOwned st oa oe) {p : Nat} {a : ArrObj}
    (ha : st.arrHeap p = some a) :
    allLive st.elemHeap a.elems := by
  intro e hcnt
  have hlt := wellFormedOwned_arr_lt hwf ha
  have hslot := arrHeapElemRefsUpTo_ge_slot st.arrHeap st.nextArrId p a e hlt ha
  have hrc := hwf.elemRcExact e
  unfold totalElemRefs at hrc
  cases he : st.elemHeap e with
  | none =>
    simp [elemRcOf, he] at hrc
    omega
  | some eo =>
    simp [elemRcOf, he] at hrc
    exact ⟨eo, rfl, by omega⟩

theorem elemRcOf_dupElem {eh : ElemHeap} {x e : Nat}
    (hlive : ∃ obj, eh x = some obj ∧ obj.rc > 0) :
    elemRcOf (dupElem eh x) e = elemRcOf eh e + (if x = e then 1 else 0) := by
  rcases hlive with ⟨obj, hobj, _⟩
  unfold dupElem
  rw [hobj]
  by_cases hxe : x = e
  · subst hxe
    simp [elemRcOf, elemHeapUpdate, hobj]
  · have hne : e ≠ x := fun h => hxe h.symm
    simp [elemRcOf, elemHeapUpdate, hne, hxe]

theorem dupElem_preserves_fresh {eh : ElemHeap} {bound x : Nat}
    (hf : ∀ e, e ≥ bound → eh e = none) :
    ∀ e, e ≥ bound → dupElem eh x e = none := by
  intro e he
  unfold dupElem
  cases hx : eh x with
  | none => exact hf e he
  | some obj =>
    by_cases hex : e = x
    · subst hex
      rw [hf e he] at hx
      cases hx
    · simp [elemHeapUpdate, hex, hf e he]

theorem dupElem_preserves_rcPos {eh : ElemHeap} {x : Nat}
    (hp : ∀ e obj, eh e = some obj → obj.rc > 0) :
    ∀ e obj, dupElem eh x e = some obj → obj.rc > 0 := by
  intro e obj h
  unfold dupElem at h
  cases hx : eh x with
  | none =>
    rw [hx] at h
    exact hp e obj h
  | some xobj =>
    rw [hx] at h
    by_cases hex : e = x
    · subst hex
      simp [elemHeapUpdate] at h
      subst h
      simp only [Nat.succ_pos]
    · simp [elemHeapUpdate, hex] at h
      exact hp e obj h

theorem dupElem_preserves_payload {eh : ElemHeap} {x e : Nat} {obj : ElemObj}
    (he : eh e = some obj) :
    ∃ obj', dupElem eh x e = some obj' ∧ obj'.payload = obj.payload ∧ obj'.rc ≥ obj.rc := by
  unfold dupElem
  cases hx : eh x with
  | none => exact ⟨obj, he, rfl, Nat.le_refl _⟩
  | some xobj =>
    by_cases hex : e = x
    · subst hex
      rw [he] at hx
      injection hx with hx'
      subst hx'
      exact ⟨{ obj with rc := obj.rc + 1 }, by simp [elemHeapUpdate], rfl, Nat.le_succ _⟩
    · exact ⟨obj, by simp [elemHeapUpdate, hex, he], rfl, Nat.le_refl _⟩

theorem elemRcOf_dropElem {eh : ElemHeap} {x e : Nat}
    (hpos : ∀ q obj, eh q = some obj → obj.rc > 0) :
    elemRcOf (dropElem eh x) e = elemRcOf eh e - (if x = e then 1 else 0) := by
  unfold dropElem
  cases hx : eh x with
  | none =>
    by_cases hxe : x = e
    · subst hxe; simp [elemRcOf, hx]
    · simp [hxe]
  | some xobj =>
    have hxpos := hpos x xobj hx
    dsimp only
    by_cases h1 : xobj.rc ≤ 1
    · simp only [h1, ite_true]
      by_cases hxe : x = e
      · subst hxe
        simp [elemRcOf, elemHeapUpdate, hx]
        omega
      · have hne : e ≠ x := fun h => hxe h.symm
        simp [elemRcOf, elemHeapUpdate, hne, hxe]
    · simp only [h1, ite_false]
      by_cases hxe : x = e
      · subst hxe
        simp [elemRcOf, elemHeapUpdate, hx]
      · have hne : e ≠ x := fun h => hxe h.symm
        simp [elemRcOf, elemHeapUpdate, hne, hxe]

theorem dropElem_preserves_fresh {eh : ElemHeap} {bound x : Nat}
    (hf : ∀ e, e ≥ bound → eh e = none) :
    ∀ e, e ≥ bound → dropElem eh x e = none := by
  intro e he
  unfold dropElem
  cases hx : eh x with
  | none => exact hf e he
  | some xobj =>
    dsimp only
    by_cases h1 : xobj.rc ≤ 1
    · simp only [h1, ite_true]
      by_cases hex : e = x
      · simp [elemHeapUpdate, hex]
      · simp [elemHeapUpdate, hex, hf e he]
    · simp only [h1, ite_false]
      by_cases hex : e = x
      · subst hex
        rw [hf e he] at hx
        cases hx
      · simp [elemHeapUpdate, hex, hf e he]

theorem dropElem_preserves_rcPos {eh : ElemHeap} {x : Nat}
    (hp : ∀ e obj, eh e = some obj → obj.rc > 0) :
    ∀ e obj, dropElem eh x e = some obj → obj.rc > 0 := by
  intro e obj h
  unfold dropElem at h
  cases hx : eh x with
  | none =>
    rw [hx] at h
    exact hp e obj h
  | some xobj =>
    rw [hx] at h
    dsimp only at h
    by_cases h1 : xobj.rc ≤ 1
    · simp only [h1, ite_true] at h
      by_cases hex : e = x
      · simp [elemHeapUpdate, hex] at h
      · simp [elemHeapUpdate, hex] at h
        exact hp e obj h
    · simp only [h1, ite_false] at h
      by_cases hex : e = x
      · subst hex
        simp [elemHeapUpdate] at h
        subst h
        dsimp only
        omega
      · simp [elemHeapUpdate, hex] at h
        exact hp e obj h

theorem dropElem_preserves_payload {eh : ElemHeap} {x e : Nat} {obj' : ElemObj}
    (h : dropElem eh x e = some obj') :
    ∃ obj, eh e = some obj ∧ obj'.payload = obj.payload := by
  unfold dropElem at h
  cases hx : eh x with
  | none =>
    rw [hx] at h
    exact ⟨obj', h, rfl⟩
  | some xobj =>
    rw [hx] at h
    dsimp only at h
    by_cases h1 : xobj.rc ≤ 1
    · simp only [h1, ite_true] at h
      by_cases hex : e = x
      · simp [elemHeapUpdate, hex] at h
      · simp [elemHeapUpdate, hex] at h
        exact ⟨obj', h, rfl⟩
    · simp only [h1, ite_false] at h
      by_cases hex : e = x
      · subst hex
        simp [elemHeapUpdate] at h
        subst h
        exact ⟨xobj, hx, rfl⟩
      · simp [elemHeapUpdate, hex] at h
        exact ⟨obj', h, rfl⟩

theorem allLive_dupElem {eh : ElemHeap} {x : Nat} {es : List Nat}
    (hl : allLive eh es) :
    allLive (dupElem eh x) es := by
  intro e hcnt
  rcases hl e hcnt with ⟨obj, hobj, hpos⟩
  rcases dupElem_preserves_payload (x := x) hobj with ⟨obj', hobj', _, hge⟩
  exact ⟨obj', hobj', by omega⟩

theorem elemRcOf_dupElems (eh : ElemHeap) (es : List Nat)
    (hl : allLive eh es) :
    ∀ e, elemRcOf (dupElems eh es) e = elemRcOf eh e + listCount es e := by
  induction es generalizing eh with
  | nil =>
    intro e; simp [dupElems, listCount]
  | cons x xs ih =>
    intro e
    have hxLive : ∃ obj, eh x = some obj ∧ obj.rc > 0 :=
      hl x (by simp [listCount]; omega)
    have hxsLive : allLive eh xs := by
      intro q hq
      exact hl q (by simp [listCount]; omega)
    have hxsLive' : allLive (dupElem eh x) xs := allLive_dupElem hxsLive
    simp only [dupElems, listCount]
    rw [ih (dupElem eh x) hxsLive' e, elemRcOf_dupElem hxLive]
    omega

theorem dupElems_preserves_fresh (eh : ElemHeap) (es : List Nat) (bound : Nat)
    (hf : ∀ e, e ≥ bound → eh e = none) :
    ∀ e, e ≥ bound → dupElems eh es e = none := by
  induction es generalizing eh with
  | nil => exact hf
  | cons x xs ih =>
    exact ih (dupElem eh x) (dupElem_preserves_fresh hf)

theorem dupElems_preserves_rcPos (eh : ElemHeap) (es : List Nat)
    (hp : ∀ e obj, eh e = some obj → obj.rc > 0) :
    ∀ e obj, dupElems eh es e = some obj → obj.rc > 0 := by
  induction es generalizing eh with
  | nil => exact hp
  | cons x xs ih =>
    exact ih (dupElem eh x) (dupElem_preserves_rcPos hp)

theorem dupElems_preserves_payload (eh : ElemHeap) (es : List Nat) (e : Nat) (obj : ElemObj)
    (he : eh e = some obj) :
    ∃ obj', dupElems eh es e = some obj' ∧ obj'.payload = obj.payload ∧ obj'.rc ≥ obj.rc := by
  induction es generalizing eh obj with
  | nil => exact ⟨obj, he, rfl, Nat.le_refl _⟩
  | cons x xs ih =>
    rcases dupElem_preserves_payload (x := x) he with ⟨obj1, h1, hp1, hge1⟩
    rcases ih (dupElem eh x) obj1 h1 with ⟨obj2, h2, hp2, hge2⟩
    exact ⟨obj2, h2, hp2.trans hp1, Nat.le_trans hge1 hge2⟩

theorem elemRcOf_dupElemsExcept (eh : ElemHeap) (es : List Nat) (skipIdx : Nat)
    (hl : allLive eh es) :
    ∀ e, elemRcOf (dupElemsExcept eh es skipIdx) e = elemRcOf eh e + listCountExcept es skipIdx e := by
  induction es generalizing eh skipIdx with
  | nil =>
    intro e; simp [dupElemsExcept, listCountExcept]
  | cons x xs ih =>
    cases skipIdx with
    | zero =>
      intro e
      simp only [dupElemsExcept, listCountExcept]
      have hxsLive : allLive eh xs := fun q hq => hl q (by simp [listCount]; omega)
      exact elemRcOf_dupElems eh xs hxsLive e
    | succ k =>
      intro e
      have hxLive : ∃ obj, eh x = some obj ∧ obj.rc > 0 :=
        hl x (by simp [listCount]; omega)
      have hxsLive : allLive (dupElem eh x) xs :=
        allLive_dupElem (fun q hq => hl q (by simp [listCount]; omega))
      simp only [dupElemsExcept, listCountExcept]
      rw [ih (dupElem eh x) k hxsLive e, elemRcOf_dupElem hxLive]
      omega

theorem dupElemsExcept_preserves_fresh (eh : ElemHeap) (es : List Nat) (skipIdx bound : Nat)
    (hf : ∀ e, e ≥ bound → eh e = none) :
    ∀ e, e ≥ bound → dupElemsExcept eh es skipIdx e = none := by
  induction es generalizing eh skipIdx with
  | nil => exact hf
  | cons x xs ih =>
    cases skipIdx with
    | zero => exact dupElems_preserves_fresh eh xs bound hf
    | succ k => exact ih (dupElem eh x) k (dupElem_preserves_fresh hf)

theorem dupElemsExcept_preserves_rcPos (eh : ElemHeap) (es : List Nat) (skipIdx : Nat)
    (hp : ∀ e obj, eh e = some obj → obj.rc > 0) :
    ∀ e obj, dupElemsExcept eh es skipIdx e = some obj → obj.rc > 0 := by
  induction es generalizing eh skipIdx with
  | nil => exact hp
  | cons x xs ih =>
    cases skipIdx with
    | zero => exact dupElems_preserves_rcPos eh xs hp
    | succ k => exact ih (dupElem eh x) k (dupElem_preserves_rcPos hp)

theorem dupElemsExcept_preserves_payload (eh : ElemHeap) (es : List Nat) (skipIdx e : Nat)
    (obj : ElemObj) (he : eh e = some obj) :
    ∃ obj', dupElemsExcept eh es skipIdx e = some obj' ∧ obj'.payload = obj.payload ∧ obj'.rc ≥ obj.rc := by
  induction es generalizing eh skipIdx obj with
  | nil => exact ⟨obj, he, rfl, Nat.le_refl _⟩
  | cons x xs ih =>
    cases skipIdx with
    | zero => exact dupElems_preserves_payload eh xs e obj he
    | succ k =>
      rcases dupElem_preserves_payload (x := x) he with ⟨obj1, h1, hp1, hge1⟩
      rcases ih (dupElem eh x) k obj1 h1 with ⟨obj2, h2, hp2, hge2⟩
      exact ⟨obj2, h2, hp2.trans hp1, Nat.le_trans hge1 hge2⟩

theorem elemRcOf_dropElems (eh : ElemHeap) (es : List Nat)
    (hp : ∀ e obj, eh e = some obj → obj.rc > 0) :
    ∀ e, elemRcOf (dropElems eh es) e = elemRcOf eh e - listCount es e := by
  induction es generalizing eh with
  | nil =>
    intro e; simp [dropElems, listCount]
  | cons x xs ih =>
    intro e
    simp only [dropElems, listCount]
    rw [ih (dropElem eh x) (dropElem_preserves_rcPos hp) e, elemRcOf_dropElem hp]
    omega

theorem dropElems_preserves_fresh (eh : ElemHeap) (es : List Nat) (bound : Nat)
    (hf : ∀ e, e ≥ bound → eh e = none) :
    ∀ e, e ≥ bound → dropElems eh es e = none := by
  induction es generalizing eh with
  | nil => exact hf
  | cons x xs ih =>
    exact ih (dropElem eh x) (dropElem_preserves_fresh hf)

theorem dropElems_preserves_rcPos (eh : ElemHeap) (es : List Nat)
    (hp : ∀ e obj, eh e = some obj → obj.rc > 0) :
    ∀ e obj, dropElems eh es e = some obj → obj.rc > 0 := by
  induction es generalizing eh with
  | nil => exact hp
  | cons x xs ih =>
    exact ih (dropElem eh x) (dropElem_preserves_rcPos hp)

theorem dropElems_preserves_payload (eh : ElemHeap) (es : List Nat) (e : Nat) (obj' : ElemObj)
    (h : dropElems eh es e = some obj') :
    ∃ obj, eh e = some obj ∧ obj'.payload = obj.payload := by
  induction es generalizing eh with
  | nil => exact ⟨obj', h, rfl⟩
  | cons x xs ih =>
    rcases ih (dropElem eh x) h with ⟨obj1, h1, hp1⟩
    rcases dropElem_preserves_payload h1 with ⟨obj0, h0, hp0⟩
    exact ⟨obj0, h0, hp1.trans hp0⟩

/-- Algebraic equivalence of element RC counts between:
    1. Shared flat clone (`dupElemsExcept eh es idx`, `rt_shim.c:2588-2590`)
    2. Shared `len > 512` trie promotion + unique `set` (`dropElem (dupElems eh es) es[idx]`, `rt_shim.c:2574-2640`). -/
theorem elemRc_promote_eq_clone_except (eh : ElemHeap) (es : List Nat) (idx : Nat)
    (hi : idx < es.length) (hp : ∀ e obj, eh e = some obj → obj.rc > 0)
    (hl : allLive eh es) (e : Nat) :
    elemRcOf (dropElem (dupElems eh es) es[idx]) e =
      elemRcOf (dupElemsExcept eh es idx) e := by
  rw [elemRcOf_dropElem (dupElems_preserves_rcPos eh es hp)]
  rw [elemRcOf_dupElems eh es hl e]
  rw [elemRcOf_dupElemsExcept eh es idx hl e]
  have hadd := listCountExcept_add es idx e hi
  omega

/-! ============================================================================
    Part 3: Concrete Operational Semantics (`rt_shim.c`) & WellFormed Preservation
    ============================================================================ -/

/-- Drop one reference to array pointer `p` in `st`:
    if `rc ≤ 1`, frees `p` and drops all its elements; else decrements `rc` by 1. -/
def dropArrPtr (st : MachineState) (p : Nat) : MachineState :=
  match st.arrHeap p with
  | some a =>
    if a.rc ≤ 1 then
      { st with
        arrHeap := arrHeapUpdate st.arrHeap p none
        elemHeap := dropElems st.elemHeap a.elems }
    else
      { st with
        arrHeap := arrHeapUpdate st.arrHeap p (some { a with rc := a.rc - 1 }) }
  | none => st

/-- Clear array slot `slot` (dropping any reference currently stored there). -/
def clearArrSlot (st : MachineState) (slot : Nat) : MachineState :=
  if slot < st.arrEnv.length then
    match slotGet st.arrEnv slot with
    | some p =>
      let st1 := { st with arrEnv := slotSet st.arrEnv slot none }
      dropArrPtr st1 p
    | none => st
  else st

/-- Clear element slot `slot` (dropping any reference currently stored there). -/
def clearElemSlot (st : MachineState) (slot : Nat) : MachineState :=
  if slot < st.elemEnv.length then
    match slotGet st.elemEnv slot with
    | some e =>
      { st with
        elemEnv := slotSet st.elemEnv slot none
        elemHeap := dropElem st.elemHeap e }
    | none => st
  else st

/-- Core `s1_arr_push_rc` / `s1_arr_push_rc_slow` (`rt_shim.c:2279-2463`):
    Takes OWNED array pointer `p` and OWNED element pointer `v`;
    returns updated state and OWNED result array pointer. -/
def corePush (st : MachineState) (p : Nat) (v : Nat) : MachineState × Option Nat :=
  match st.arrHeap p with
  | none => (st, none)
  | some a =>
    if a.rc = 1 then
      -- Unique `rc == 1` in-place push (`rt_shim.c:2300-2329`, `2449-2459`)
      match a.repr with
      | .flat cap sc =>
        let newCap := if a.elems.length < cap then cap else growCap cap a.elems.length
        let a' : ArrObj := { a with repr := .flat newCap sc, elems := a.elems ++ [v] }
        ({ st with arrHeap := arrHeapUpdate st.arrHeap p (some a') }, some p)
      | .trie =>
        let a' : ArrObj := { a with elems := a.elems ++ [v] }
        ({ st with arrHeap := arrHeapUpdate st.arrHeap p (some a') }, some p)
    else
      -- Shared `rc > 1` COW push (`rt_shim.c:2330-2359`)
      let len := a.elems.length
      let newId := st.nextArrId
      match a.repr with
      | .flat cap sc =>
        if len > COW_PROMOTE_THRESHOLD ∧ sc = true then
          -- Promote to persistent trie (`s1_arr_flat_to_trie` + `s1_rc_drop(a)` + push on unique trie)
          let eh' := dupElems st.elemHeap a.elems
          let a' : ArrObj := { a with rc := a.rc - 1 }
          let tr : ArrObj := { rc := 1, repr := .trie, elems := a.elems ++ [v] }
          let ah' := arrHeapUpdate (arrHeapUpdate st.arrHeap p (some a')) newId (some tr)
          ({ st with arrHeap := ah', elemHeap := eh', nextArrId := newId + 1 }, some newId)
        else
          -- Clone flat buffer + set `S1_ARR_AUX_SHARED_COW` hysteresis bit if `len > 512`
          let extra := decide (len > COW_PROMOTE_THRESHOLD)
          let a' : ArrObj := { a with rc := a.rc - 1, repr := .flat cap (sc || extra) }
          let na : ArrObj :=
            { rc := 1, repr := .flat (nextCap (len + 1)) extra, elems := a.elems ++ [v] }
          let eh' := dupElems st.elemHeap a.elems
          let ah' := arrHeapUpdate (arrHeapUpdate st.arrHeap p (some a')) newId (some na)
          ({ st with arrHeap := ah', elemHeap := eh', nextArrId := newId + 1 }, some newId)
      | .trie =>
        let eh' := dupElems st.elemHeap a.elems
        let a' : ArrObj := { a with rc := a.rc - 1 }
        let na : ArrObj := { rc := 1, repr := .trie, elems := a.elems ++ [v] }
        let ah' := arrHeapUpdate (arrHeapUpdate st.arrHeap p (some a')) newId (some na)
        ({ st with arrHeap := ah', elemHeap := eh', nextArrId := newId + 1 }, some newId)

/-- Core `s1_arr_set_checked_rc` / `s1_arr_set_checked_rc_slow` (`rt_shim.c:2538-2700`):
    Takes OWNED array pointer `p` and OWNED element pointer `v`;
    returns updated state and OWNED result array pointer (or `none` on OOB). -/
def coreSet (st : MachineState) (p : Nat) (idx : Nat) (v : Nat) : MachineState × Option Nat :=
  match st.arrHeap p with
  | none => (st, none)
  | some a =>
    if hidx : idx < a.elems.length then
      let old := a.elems[idx]
      if old = v then
        -- Same-value fast path (`rt_shim.c:2558-2562`): drop extra owned `val`, return `a` unchanged
        ({ st with elemHeap := dropElem st.elemHeap v }, some p)
      else if a.rc = 1 then
        -- Unique `rc == 1` in-place set (`rt_shim.c:2563-2570`, `2688-2695`)
        let eh' := dropElem st.elemHeap old
        let a' : ArrObj := { a with elems := a.elems.set idx v }
        ({ st with arrHeap := arrHeapUpdate st.arrHeap p (some a'), elemHeap := eh' }, some p)
      else
        -- Shared `rc > 1` COW set (`rt_shim.c:2571-2604`)
        let len := a.elems.length
        let newId := st.nextArrId
        match a.repr with
        | .flat cap sc =>
          if len > COW_PROMOTE_THRESHOLD ∧ sc = true then
            -- Promote to trie (`s1_arr_flat_to_trie` dups all elems, drops `a`, unique trie set drops `old`)
            let eh1 := dupElems st.elemHeap a.elems
            let eh2 := dropElem eh1 old
            let a' : ArrObj := { a with rc := a.rc - 1 }
            let tr : ArrObj := { rc := 1, repr := .trie, elems := a.elems.set idx v }
            let ah' := arrHeapUpdate (arrHeapUpdate st.arrHeap p (some a')) newId (some tr)
            ({ st with arrHeap := ah', elemHeap := eh2, nextArrId := newId + 1 }, some newId)
          else
            -- Clone flat buffer (`dupElemsExcept` dups `i ≠ idx`) + hysteresis mark if `len > 512`
            let extra := decide (len > COW_PROMOTE_THRESHOLD)
            let a' : ArrObj := { a with rc := a.rc - 1, repr := .flat cap (sc || extra) }
            let newCap := if cap ≥ len then cap else nextCap len
            let na : ArrObj :=
              { rc := 1, repr := .flat newCap extra, elems := a.elems.set idx v }
            let eh' := dupElemsExcept st.elemHeap a.elems idx
            let ah' := arrHeapUpdate (arrHeapUpdate st.arrHeap p (some a')) newId (some na)
            ({ st with arrHeap := ah', elemHeap := eh', nextArrId := newId + 1 }, some newId)
        | .trie =>
          let a' : ArrObj := { a with rc := a.rc - 1 }
          let na : ArrObj := { rc := 1, repr := .trie, elems := a.elems.set idx v }
          let eh' := dupElemsExcept st.elemHeap a.elems idx
          let ah' := arrHeapUpdate (arrHeapUpdate st.arrHeap p (some a')) newId (some na)
          ({ st with arrHeap := ah', elemHeap := eh', nextArrId := newId + 1 }, some newId)
    else
      -- Out-of-bounds (`rt_shim.c:2550-2555`): drop `a` and drop `v`, return `none`
      let st1 := dropArrPtr st p
      ({ st1 with elemHeap := dropElem st1.elemHeap v }, none)

/-- Machine instructions exercising flat-array Perceus COW and element RC lifecycle. -/
inductive Instr where
  | allocElem (payload : Int) (dst : Nat)
  | dupElem (src dst : Nat)
  | dropElem (slot : Nat)
  | allocArr (dst : Nat)
  | dupArr (src dst : Nat)
  | dropArr (slot : Nat)
  | push (arrSlot valSlot dstSlot : Nat)
  | set (arrSlot idx valSlot dstSlot : Nat)
  deriving DecidableEq, Repr

/-- Allocate a fresh RC-tracked element with `rc = 1` into `dst`. -/
def opAllocElem (st : MachineState) (payload : Int) (dst : Nat) : MachineState :=
  if dst < st.elemEnv.length then
    let st1 := clearElemSlot st dst
    let id := st1.nextElemId
    { st1 with
      elemHeap := elemHeapUpdate st1.elemHeap id (some { rc := 1, payload := payload })
      elemEnv := slotSet st1.elemEnv dst (some id)
      nextElemId := id + 1 }
  else st

/-- Duplicate element reference from `src` into `dst`. -/
def opDupElem (st : MachineState) (src dst : Nat) : MachineState :=
  if src < st.elemEnv.length ∧ dst < st.elemEnv.length then
    match slotGet st.elemEnv src with
    | some e =>
      let st1 := { st with elemHeap := dupElem st.elemHeap e }
      let st2 := clearElemSlot st1 dst
      { st2 with elemEnv := slotSet st2.elemEnv dst (some e) }
    | none => clearElemSlot st dst
  else st

/-- Allocate a fresh empty flat array (`cap = 4, sharedCow = false, rc = 1`) into `dst`. -/
def opAllocArr (st : MachineState) (dst : Nat) : MachineState :=
  if dst < st.arrEnv.length then
    let st1 := clearArrSlot st dst
    let id := st1.nextArrId
    let obj : ArrObj := { rc := 1, repr := .flat 4 false, elems := [] }
    { st1 with
      arrHeap := arrHeapUpdate st1.arrHeap id (some obj)
      arrEnv := slotSet st1.arrEnv dst (some id)
      nextArrId := id + 1 }
  else st

/-- Duplicate array reference from `src` into `dst` (increments array `rc`, leaves elements untouched). -/
def opDupArr (st : MachineState) (src dst : Nat) : MachineState :=
  if src < st.arrEnv.length ∧ dst < st.arrEnv.length then
    match slotGet st.arrEnv src with
    | some p =>
      match st.arrHeap p with
      | some a =>
        let st1 := { st with arrHeap := arrHeapUpdate st.arrHeap p (some { a with rc := a.rc + 1 }) }
        let st2 := clearArrSlot st1 dst
        { st2 with arrEnv := slotSet st2.arrEnv dst (some p) }
      | none => st
    | none => clearArrSlot st dst
  else st

/-- Execute Perceus `push(arrSlot, valSlot) -> dstSlot` (consuming owned `arrSlot` and `valSlot`). -/
def opPush (st : MachineState) (arrSlot valSlot dstSlot : Nat) : MachineState :=
  if arrSlot < st.arrEnv.length ∧ valSlot < st.elemEnv.length ∧ dstSlot < st.arrEnv.length then
    match slotGet st.arrEnv arrSlot, slotGet st.elemEnv valSlot with
    | some p, some v =>
      let st1 := { st with
        arrEnv := slotSet st.arrEnv arrSlot none
        elemEnv := slotSet st.elemEnv valSlot none }
      let (st2, resOpt) := corePush st1 p v
      let st3 := clearArrSlot st2 dstSlot
      { st3 with arrEnv := slotSet st3.arrEnv dstSlot resOpt }
    | _, _ => st
  else st

/-- Execute Perceus `set(arrSlot, idx, valSlot) -> dstSlot` (consuming owned `arrSlot` and `valSlot`). -/
def opSet (st : MachineState) (arrSlot idx valSlot dstSlot : Nat) : MachineState :=
  if arrSlot < st.arrEnv.length ∧ valSlot < st.elemEnv.length ∧ dstSlot < st.arrEnv.length then
    match slotGet st.arrEnv arrSlot, slotGet st.elemEnv valSlot with
    | some p, some v =>
      let st1 := { st with
        arrEnv := slotSet st.arrEnv arrSlot none
        elemEnv := slotSet st.elemEnv valSlot none }
      let (st2, resOpt) := coreSet st1 p idx v
      let st3 := clearArrSlot st2 dstSlot
      { st3 with arrEnv := slotSet st3.arrEnv dstSlot resOpt }
    | _, _ => st
  else st

/-- Single-step concrete interpreter. -/
def step (st : MachineState) : Instr → MachineState
  | .allocElem payload dst => opAllocElem st payload dst
  | .dupElem src dst => opDupElem st src dst
  | .dropElem slot => clearElemSlot st slot
  | .allocArr dst => opAllocArr st dst
  | .dupArr src dst => opDupArr st src dst
  | .dropArr slot => clearArrSlot st slot
  | .push arrSlot valSlot dstSlot => opPush st arrSlot valSlot dstSlot
  | .set arrSlot idx valSlot dstSlot => opSet st arrSlot idx valSlot dstSlot

/-- Multi-step concrete execution. -/
def exec (st : MachineState) (prog : List Instr) : MachineState :=
  prog.foldl step st

/-! ### Preservation of `WellFormedOwned` & `WellFormed` -/

theorem clearArrSlot_wellFormed {st : MachineState} {oa oe : Option Nat}
    (hwf : WellFormedOwned st oa oe) (slot : Nat) :
    WellFormedOwned (clearArrSlot st slot) oa oe := by
  unfold clearArrSlot
  by_cases hslot : slot < st.arrEnv.length
  · simp only [hslot, ite_true]
    cases hget : slotGet st.arrEnv slot with
    | none => exact hwf
    | some p =>
      dsimp only
      unfold dropArrPtr
      cases ha : st.arrHeap p with
      | none =>
        have hge := rootRefs_ge_optEq st.arrEnv slot p
        rw [hget, optEq_self] at hge
        have hrc := hwf.arrRcExact p
        simp [arrRcOf, ha] at hrc
        omega
      | some a =>
        have hplt := wellFormedOwned_arr_lt hwf ha
        have hpos := hwf.arrRcPos p a ha
        dsimp only
        by_cases hrc1 : a.rc ≤ 1
        · simp only [hrc1, ite_true]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro q hq
            dsimp only at hq ⊢
            by_cases hqp : q = p
            · subst q; simp [arrHeapUpdate]
            · simp [arrHeapUpdate, hqp, hwf.arrFresh q hq]
          · exact dropElems_preserves_fresh st.elemHeap a.elems st.nextElemId hwf.elemFresh
          · intro q obj hq
            dsimp only at hq
            by_cases hqp : q = p
            · subst q; simp [arrHeapUpdate] at hq
            · simp [arrHeapUpdate, hqp] at hq; exact hwf.arrRcPos q obj hq
          · exact dropElems_preserves_rcPos st.elemHeap a.elems hwf.elemRcPos
          · intro q
            have hr := rootRefs_slotSet st.arrEnv slot none q hslot
            rw [hget, optEq_none] at hr
            have hrcq := hwf.arrRcExact q
            by_cases hqp : q = p
            · subst q
              rw [optEq_self] at hr
              simp [arrRcOf, arrHeapUpdate, ha] at hrcq ⊢
              omega
            · have hne : p ≠ q := fun h => hqp h.symm
              rw [optEq_ne hne] at hr
              simp [arrRcOf, arrHeapUpdate, hqp] at hrcq ⊢
              omega
          · intro e
            dsimp only
            rw [elemRcOf_dropElems st.elemHeap a.elems hwf.elemRcPos e]
            have hup := arrHeapElemRefsUpTo_update_lt st.arrHeap st.nextArrId p none e hplt
            simp only [ha] at hup
            have heq := hwf.elemRcExact e
            unfold totalElemRefs at heq ⊢
            dsimp only
            omega
          · intro q obj cap sc hq hrepr
            dsimp only at hq
            by_cases hqp : q = p
            · subst q; simp [arrHeapUpdate] at hq
            · simp [arrHeapUpdate, hqp] at hq
              exact hwf.flatCapValid q obj cap sc hq hrepr
        · simp only [hrc1, ite_false]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro q hq
            dsimp only at hq ⊢
            have hqp : q ≠ p := by omega
            simp [arrHeapUpdate, hqp, hwf.arrFresh q hq]
          · exact hwf.elemFresh
          · intro q obj hq
            dsimp only at hq
            by_cases hqp : q = p
            · subst q
              simp [arrHeapUpdate] at hq
              subst hq
              dsimp only
              omega
            · simp [arrHeapUpdate, hqp] at hq
              exact hwf.arrRcPos q obj hq
          · exact hwf.elemRcPos
          · intro q
            have hr := rootRefs_slotSet st.arrEnv slot none q hslot
            rw [hget, optEq_none] at hr
            have hrcq := hwf.arrRcExact q
            by_cases hqp : q = p
            · subst q
              rw [optEq_self] at hr
              simp [arrRcOf, arrHeapUpdate, ha] at hrcq ⊢
              omega
            · have hne : p ≠ q := fun h => hqp h.symm
              rw [optEq_ne hne] at hr
              simp [arrRcOf, arrHeapUpdate, hqp] at hrcq ⊢
              omega
          · intro e
            have hup := arrHeapElemRefsUpTo_update_lt st.arrHeap st.nextArrId p
              (some { a with rc := a.rc - 1 }) e hplt
            simp only [ha] at hup
            have heq := hwf.elemRcExact e
            unfold totalElemRefs at heq ⊢
            dsimp only
            omega
          · intro q obj cap sc hq hrepr
            dsimp only at hq
            by_cases hqp : q = p
            · subst q
              simp [arrHeapUpdate] at hq
              subst hq
              exact hwf.flatCapValid p a cap sc ha hrepr
            · simp [arrHeapUpdate, hqp] at hq
              exact hwf.flatCapValid q obj cap sc hq hrepr
  · simp only [hslot, ite_false]; exact hwf

theorem clearArrSlot_length (st : MachineState) (slot : Nat) :
    (clearArrSlot st slot).arrEnv.length = st.arrEnv.length := by
  unfold clearArrSlot
  split
  · cases slotGet st.arrEnv slot with
    | none => rfl
    | some p =>
      dsimp only
      unfold dropArrPtr
      cases st.arrHeap p with
      | none => exact slotSet_length st.arrEnv slot none
      | some a =>
        dsimp only
        split <;> exact slotSet_length st.arrEnv slot none
  · rfl

theorem clearArrSlot_slotGet_self (st : MachineState) (slot : Nat)
    (hslot : slot < st.arrEnv.length) :
    slotGet (clearArrSlot st slot).arrEnv slot = none := by
  unfold clearArrSlot
  simp only [hslot, ite_true]
  cases hget : slotGet st.arrEnv slot with
  | none => exact hget
  | some p =>
    dsimp only
    unfold dropArrPtr
    cases st.arrHeap p with
    | none => exact slotGet_slotSet_self st.arrEnv slot none hslot
    | some a =>
      dsimp only
      split <;> exact slotGet_slotSet_self st.arrEnv slot none hslot

theorem clearElemSlot_wellFormed {st : MachineState} {oa oe : Option Nat}
    (hwf : WellFormedOwned st oa oe) (slot : Nat) :
    WellFormedOwned (clearElemSlot st slot) oa oe := by
  unfold clearElemSlot
  by_cases hslot : slot < st.elemEnv.length
  · simp only [hslot, ite_true]
    cases hget : slotGet st.elemEnv slot with
    | none => exact hwf
    | some e =>
      refine ⟨hwf.arrFresh, ?_, hwf.arrRcPos, ?_, hwf.arrRcExact, ?_, hwf.flatCapValid⟩
      · exact dropElem_preserves_fresh hwf.elemFresh
      · exact dropElem_preserves_rcPos hwf.elemRcPos
      · intro q
        dsimp only
        rw [elemRcOf_dropElem hwf.elemRcPos]
        have hr := rootRefs_slotSet st.elemEnv slot none q hslot
        rw [hget, optEq_none] at hr
        have hrcq := hwf.elemRcExact q
        unfold totalElemRefs at hrcq ⊢
        dsimp only
        by_cases heq : e = q
        · subst q
          rw [optEq_self] at hr
          simp only [ite_true]
          omega
        · rw [optEq_ne heq] at hr
          simp only [heq, ite_false]
          omega
  · simp only [hslot, ite_false]; exact hwf

theorem clearElemSlot_length (st : MachineState) (slot : Nat) :
    (clearElemSlot st slot).elemEnv.length = st.elemEnv.length := by
  unfold clearElemSlot
  split
  · cases slotGet st.elemEnv slot with
    | none => rfl
    | some e => exact slotSet_length st.elemEnv slot none
  · rfl

theorem clearElemSlot_slotGet_self (st : MachineState) (slot : Nat)
    (hslot : slot < st.elemEnv.length) :
    slotGet (clearElemSlot st slot).elemEnv slot = none := by
  unfold clearElemSlot
  simp only [hslot, ite_true]
  cases hget : slotGet st.elemEnv slot with
  | none => exact hget
  | some e => exact slotGet_slotSet_self st.elemEnv slot none hslot

/-- Shared helper for all `rc > 1` COW allocations (flat clone, `len > 512` trie promotion,
    and persistent trie COW): decrements `a.rc` at `p`, allocates fresh `newObj` with `rc = 1`
    at `st.nextArrId`, and updates `elemHeap` to `eh'`. -/
private theorem sharedCowAlloc_wellFormed
    {st : MachineState} {p v : Nat} {a : ArrObj}
    (hwf : WellFormedOwned st (some p) (some v))
    (ha : st.arrHeap p = some a) (haGt1 : a.rc > 1)
    (aRepr' : ArrRepr) (newRepr : ArrRepr) (newElems : List Nat) (eh' : ElemHeap)
    (hEhFresh : ∀ e, e ≥ st.nextElemId → eh' e = none)
    (hEhPos : ∀ e obj, eh' e = some obj → obj.rc > 0)
    (hEhRc : ∀ e, elemRcOf eh' e + optEq (some v) e = elemRcOf st.elemHeap e + listCount newElems e)
    (hCapOld : ∀ cap sc, aRepr' = .flat cap sc → a.elems.length ≤ cap)
    (hCapNew : ∀ cap sc, newRepr = .flat cap sc → newElems.length ≤ cap) :
    WellFormedOwned
      { st with
        arrHeap := arrHeapUpdate (arrHeapUpdate st.arrHeap p (some { a with rc := a.rc - 1, repr := aRepr' }))
                     st.nextArrId (some { rc := 1, repr := newRepr, elems := newElems })
        elemHeap := eh'
        nextArrId := st.nextArrId + 1 }
      (some st.nextArrId) none := by
  have hplt := wellFormedOwned_arr_lt hwf ha
  refine ⟨?_, hEhFresh, ?_, hEhPos, ?_, ?_, ?_⟩
  · intro q hq
    dsimp only at hq ⊢
    have hqn : q ≠ st.nextArrId := by omega
    have hqp : q ≠ p := by omega
    simp [arrHeapUpdate, hqn, hqp, hwf.arrFresh q (by omega)]
  · intro q obj hq
    dsimp only at hq
    by_cases hqn : q = st.nextArrId
    · subst q; simp [arrHeapUpdate] at hq; subst hq; dsimp only; omega
    · simp [arrHeapUpdate, hqn] at hq
      by_cases hqp : q = p
      · subst q; simp at hq; subst hq; dsimp only; omega
      · simp [hqp] at hq; exact hwf.arrRcPos q obj hq
  · intro q
    dsimp only
    have hrcq := hwf.arrRcExact q
    by_cases hqn : q = st.nextArrId
    · subst q
      have hne : p ≠ st.nextArrId := by omega
      have hfresh := hwf.arrFresh st.nextArrId (Nat.le_refl _)
      simp [arrRcOf, arrHeapUpdate, hfresh, optEq_self, optEq_ne hne] at hrcq ⊢
      omega
    · by_cases hqp : q = p
      · subst q
        have hne : st.nextArrId ≠ p := fun h => hqn h.symm
        simp [arrRcOf, arrHeapUpdate, hqn, ha, optEq_self, optEq_ne hne] at hrcq ⊢
        omega
      · have hne1 : p ≠ q := fun h => hqp h.symm
        have hne2 : st.nextArrId ≠ q := fun h => hqn h.symm
        simp [arrRcOf, arrHeapUpdate, hqn, hqp, optEq_ne hne1, optEq_ne hne2] at hrcq ⊢
        exact hrcq
  · intro e
    dsimp only
    rw [optEq_none]
    have hrc := hEhRc e
    have heq := hwf.elemRcExact e
    unfold totalElemRefs at heq ⊢
    dsimp only
    simp only [arrHeapElemRefsUpTo, arrHeapUpdate, ite_true]
    rw [arrHeapElemRefsUpTo_update_ge _ st.nextArrId st.nextArrId _ e (Nat.le_refl _)]
    have hup := arrHeapElemRefsUpTo_update_lt st.arrHeap st.nextArrId p
      (some { a with rc := a.rc - 1, repr := aRepr' }) e hplt
    simp only [ha] at hup
    omega
  · intro q obj cap sc hq hrepr
    dsimp only at hq
    by_cases hqn : q = st.nextArrId
    · subst q; simp [arrHeapUpdate] at hq; subst hq; exact hCapNew cap sc hrepr
    · simp [arrHeapUpdate, hqn] at hq
      by_cases hqp : q = p
      · subst q; simp at hq; subst hq; exact hCapOld cap sc hrepr
      · simp [hqp] at hq; exact hwf.flatCapValid q obj cap sc hq hrepr

theorem corePush_wellFormed {st : MachineState} {p v : Nat}
    (hwf : WellFormedOwned st (some p) (some v)) :
    WellFormedOwned (corePush st p v).1 (corePush st p v).2 none := by
  unfold corePush
  cases ha : st.arrHeap p with
  | none =>
    have hrc := hwf.arrRcExact p
    simp [arrRcOf, ha, optEq_self] at hrc
  | some a =>
    have hplt := wellFormedOwned_arr_lt hwf ha
    have hpos := hwf.arrRcPos p a ha
    have hallLive := wellFormedOwned_allLive hwf ha
    dsimp only
    by_cases hrc1 : a.rc = 1
    · simp only [hrc1, ite_true]
      cases hrepr : a.repr with
      | flat cap sc =>
        dsimp only
        have hcap := hwf.flatCapValid p a cap sc ha hrepr
        refine ⟨?_, hwf.elemFresh, ?_, hwf.elemRcPos, ?_, ?_, ?_⟩
        · intro q hq
          dsimp only at hq ⊢
          have hqp : q ≠ p := by omega
          simp [arrHeapUpdate, hqp, hwf.arrFresh q hq]
        · intro q obj hq
          dsimp only at hq
          by_cases hqp : q = p
          · subst q; simp [arrHeapUpdate] at hq; subst hq; dsimp only; omega
          · simp [arrHeapUpdate, hqp] at hq; exact hwf.arrRcPos q obj hq
        · intro q
          have hrcq := hwf.arrRcExact q
          by_cases hqp : q = p
          · subst q; simp [arrRcOf, arrHeapUpdate, ha, hrc1] at hrcq ⊢; exact hrcq
          · simp [arrRcOf, arrHeapUpdate, hqp] at hrcq ⊢; exact hrcq
        · intro e
          have hup := arrHeapElemRefsUpTo_update_lt st.arrHeap st.nextArrId p
            (some { a with rc := 1, repr := .flat (if a.elems.length < cap then cap else growCap cap a.elems.length) sc,
                           elems := a.elems ++ [v] }) e hplt
          simp only [ha, listCount_append, listCount_singleton] at hup
          have heq := hwf.elemRcExact e
          unfold totalElemRefs at heq ⊢
          dsimp only
          rw [optEq_none]
          by_cases hve : v = e
          · subst e; rw [optEq_self] at heq; simp only [ite_true] at hup; omega
          · rw [optEq_ne hve] at heq; simp only [hve, ite_false] at hup; omega
        · intro q obj cap' sc' hq hrepr'
          dsimp only at hq
          by_cases hqp : q = p
          · subst q
            simp [arrHeapUpdate] at hq
            subst hq
            dsimp only at hrepr'
            injection hrepr' with hcap' _
            subst hcap'
            simp only [List.length_append, List.length_singleton]
            by_cases hlt : a.elems.length < cap
            · simp only [hlt, ite_true]; omega
            · simp only [hlt, ite_false]; exact growCap_ge cap a.elems.length
          · simp [arrHeapUpdate, hqp] at hq
            exact hwf.flatCapValid q obj cap' sc' hq hrepr'
      | trie =>
        dsimp only
        refine ⟨?_, hwf.elemFresh, ?_, hwf.elemRcPos, ?_, ?_, ?_⟩
        · intro q hq
          dsimp only at hq ⊢
          have hqp : q ≠ p := by omega
          simp [arrHeapUpdate, hqp, hwf.arrFresh q hq]
        · intro q obj hq
          dsimp only at hq
          by_cases hqp : q = p
          · subst q; simp [arrHeapUpdate] at hq; subst hq; dsimp only; omega
          · simp [arrHeapUpdate, hqp] at hq; exact hwf.arrRcPos q obj hq
        · intro q
          have hrcq := hwf.arrRcExact q
          by_cases hqp : q = p
          · subst q; simp [arrRcOf, arrHeapUpdate, ha, hrc1] at hrcq ⊢; exact hrcq
          · simp [arrRcOf, arrHeapUpdate, hqp] at hrcq ⊢; exact hrcq
        · intro e
          have hup := arrHeapElemRefsUpTo_update_lt st.arrHeap st.nextArrId p
            (some { a with rc := 1, repr := .trie, elems := a.elems ++ [v] }) e hplt
          simp only [ha, listCount_append, listCount_singleton] at hup
          have heq := hwf.elemRcExact e
          unfold totalElemRefs at heq ⊢
          dsimp only
          rw [optEq_none]
          by_cases hve : v = e
          · subst e; rw [optEq_self] at heq; simp only [ite_true] at hup; omega
          · rw [optEq_ne hve] at heq; simp only [hve, ite_false] at hup; omega
        · intro q obj cap' sc' hq hrepr'
          dsimp only at hq
          by_cases hqp : q = p
          · subst q; simp [arrHeapUpdate] at hq; subst hq; cases hrepr'
          · simp [arrHeapUpdate, hqp] at hq
            exact hwf.flatCapValid q obj cap' sc' hq hrepr'
    · -- Shared `rc > 1` COW push
      simp only [hrc1, ite_false]
      have haGt1 : a.rc > 1 := by omega
      have hEhRcPush : ∀ e,
          elemRcOf (dupElems st.elemHeap a.elems) e + optEq (some v) e =
            elemRcOf st.elemHeap e + listCount (a.elems ++ [v]) e := by
        intro e
        rw [elemRcOf_dupElems st.elemHeap a.elems hallLive e, listCount_append, listCount_singleton]
        by_cases hve : v = e
        · subst e; simp [optEq_self]; omega
        · simp [optEq_ne hve, hve]
      cases hrepr : a.repr with
      | flat cap sc =>
        dsimp only
        have hcap := hwf.flatCapValid p a cap sc ha hrepr
        by_cases hprom : a.elems.length > COW_PROMOTE_THRESHOLD ∧ sc = true
        · simp only [hprom.1, hprom.2, and_self, ite_true]
          rw [hprom.2] at hrepr;
          exact sharedCowAlloc_wellFormed hwf ha haGt1 (.flat cap true) .trie (a.elems ++ [v])
            (dupElems st.elemHeap a.elems)
            (dupElems_preserves_fresh st.elemHeap a.elems st.nextElemId hwf.elemFresh)
            (dupElems_preserves_rcPos st.elemHeap a.elems hwf.elemRcPos)
            hEhRcPush
            (fun cap' sc' h => by injection h with h1 _; subst h1; exact hcap)
            (fun _ _ h => by cases h)
        · simp only [hprom, ite_false]
          exact sharedCowAlloc_wellFormed hwf ha haGt1
            (.flat cap (sc || decide (a.elems.length > COW_PROMOTE_THRESHOLD)))
            (.flat (nextCap (a.elems.length + 1)) (decide (a.elems.length > COW_PROMOTE_THRESHOLD)))
            (a.elems ++ [v])
            (dupElems st.elemHeap a.elems)
            (dupElems_preserves_fresh st.elemHeap a.elems st.nextElemId hwf.elemFresh)
            (dupElems_preserves_rcPos st.elemHeap a.elems hwf.elemRcPos)
            hEhRcPush
            (fun cap' sc' h => by injection h with h1 _; subst h1; exact hcap)
            (fun cap' sc' h => by
              injection h with h1 _; subst h1
              simp only [List.length_append, List.length_singleton]
              exact nextCap_ge (a.elems.length + 1))
      | trie =>
        dsimp only
        exact sharedCowAlloc_wellFormed hwf ha haGt1 .trie .trie (a.elems ++ [v])
          (dupElems st.elemHeap a.elems)
          (dupElems_preserves_fresh st.elemHeap a.elems st.nextElemId hwf.elemFresh)
          (dupElems_preserves_rcPos st.elemHeap a.elems hwf.elemRcPos)
          hEhRcPush
          (fun _ _ h => by cases h)
          (fun _ _ h => by cases h)

theorem coreSet_wellFormed {st : MachineState} {p idx v : Nat}
    (hwf : WellFormedOwned st (some p) (some v)) :
    WellFormedOwned (coreSet st p idx v).1 (coreSet st p idx v).2 none := by
  unfold coreSet
  cases ha : st.arrHeap p with
  | none =>
    have hrc := hwf.arrRcExact p
    simp [arrRcOf, ha, optEq_self] at hrc
  | some a =>
    have hplt := wellFormedOwned_arr_lt hwf ha
    have hpos := hwf.arrRcPos p a ha
    have hallLive := wellFormedOwned_allLive hwf ha
    dsimp only
    by_cases hidx : idx < a.elems.length
    · simp only [hidx, dite_true]
      by_cases hsame : a.elems[idx] = v
      · -- Same-value fast path
        simp only [hsame, ite_true]
        refine ⟨hwf.arrFresh, dropElem_preserves_fresh hwf.elemFresh,
          hwf.arrRcPos, dropElem_preserves_rcPos hwf.elemRcPos,
          hwf.arrRcExact, ?_, hwf.flatCapValid⟩
        intro e
        dsimp only
        rw [elemRcOf_dropElem hwf.elemRcPos]
        have heq := hwf.elemRcExact e
        unfold totalElemRefs at heq ⊢
        dsimp only
        rw [optEq_none]
        by_cases hve : v = e
        · subst e; rw [optEq_self] at heq; simp only [ite_true]; omega
        · rw [optEq_ne hve] at heq; simp only [hve, ite_false]; omega
      · simp only [hsame, ite_false]
        by_cases hrc1 : a.rc = 1
        · -- Unique `rc == 1` in-place set
          simp only [hrc1, ite_true]
          refine ⟨?_, dropElem_preserves_fresh hwf.elemFresh,
            ?_, dropElem_preserves_rcPos hwf.elemRcPos, ?_, ?_, ?_⟩
          · intro q hq
            dsimp only at hq ⊢
            have hqp : q ≠ p := by omega
            simp [arrHeapUpdate, hqp, hwf.arrFresh q hq]
          · intro q obj hq
            dsimp only at hq
            by_cases hqp : q = p
            · subst q; simp [arrHeapUpdate] at hq; subst hq; dsimp only; omega
            · simp [arrHeapUpdate, hqp] at hq; exact hwf.arrRcPos q obj hq
          · intro q
            have hrcq := hwf.arrRcExact q
            by_cases hqp : q = p
            · subst q; simp [arrRcOf, arrHeapUpdate, ha, hrc1] at hrcq ⊢; exact hrcq
            · simp [arrRcOf, arrHeapUpdate, hqp] at hrcq ⊢; exact hrcq
          · intro e
            dsimp only
            rw [elemRcOf_dropElem hwf.elemRcPos]
            have hup := arrHeapElemRefsUpTo_update_lt st.arrHeap st.nextArrId p
              (some { a with rc := 1, elems := a.elems.set idx v }) e hplt
            simp only [ha] at hup
            have hlc := listCount_set a.elems idx v e hidx
            have heq := hwf.elemRcExact e
            unfold totalElemRefs at heq ⊢
            dsimp only
            rw [optEq_none]
            have hslot := arrHeapElemRefsUpTo_ge_slot st.arrHeap st.nextArrId p a e hplt ha
            by_cases hve : v = e
            · subst e
              rw [optEq_self] at heq
              simp only [ite_true] at hlc
              simp only [hsame, ite_false] at hlc ⊢
              omega
            · rw [optEq_ne hve] at heq
              simp only [hve, ite_false] at hlc
              by_cases hold : a.elems[idx] = e
              · have hcnt := listCount_getElem_pos a.elems idx hidx
                rw [hold] at hcnt
                simp only [hold, ite_true] at hlc ⊢
                omega
              · simp only [hold, ite_false] at hlc ⊢
                omega
          · intro q obj cap' sc' hq hrepr'
            dsimp only at hq
            by_cases hqp : q = p
            · subst q
              simp [arrHeapUpdate] at hq
              subst hq
              simp only [List.length_set]
              exact hwf.flatCapValid p a cap' sc' ha hrepr'
            · simp [arrHeapUpdate, hqp] at hq
              exact hwf.flatCapValid q obj cap' sc' hq hrepr'
        · -- Shared `rc > 1` COW set
          simp only [hrc1, ite_false]
          have haGt1 : a.rc > 1 := by omega
          have hEhRcClone : ∀ e,
              elemRcOf (dupElemsExcept st.elemHeap a.elems idx) e + optEq (some v) e =
                elemRcOf st.elemHeap e + listCount (a.elems.set idx v) e := by
            intro e
            rw [elemRcOf_dupElemsExcept st.elemHeap a.elems idx hallLive e]
            rw [listCount_set_eq_except a.elems idx v e hidx]
            by_cases hve : v = e
            · subst e; simp [optEq_self]; omega
            · simp [optEq_ne hve, hve]
          have hEhRcProm : ∀ e,
              elemRcOf (dropElem (dupElems st.elemHeap a.elems) a.elems[idx]) e + optEq (some v) e =
                elemRcOf st.elemHeap e + listCount (a.elems.set idx v) e := by
            intro e
            rw [elemRc_promote_eq_clone_except st.elemHeap a.elems idx hidx hwf.elemRcPos hallLive e]
            exact hEhRcClone e
          cases hrepr : a.repr with
          | flat cap sc =>
            dsimp only
            have hcap := hwf.flatCapValid p a cap sc ha hrepr
            by_cases hprom : a.elems.length > COW_PROMOTE_THRESHOLD ∧ sc = true
            · simp only [hprom.1, hprom.2, and_self, ite_true]
              rw [hprom.2] at hrepr;
              exact sharedCowAlloc_wellFormed hwf ha haGt1 (.flat cap true) .trie (a.elems.set idx v)
                (dropElem (dupElems st.elemHeap a.elems) a.elems[idx])
                (dropElem_preserves_fresh (dupElems_preserves_fresh st.elemHeap a.elems st.nextElemId hwf.elemFresh))
                (dropElem_preserves_rcPos (dupElems_preserves_rcPos st.elemHeap a.elems hwf.elemRcPos))
                hEhRcProm
                (fun cap' sc' h => by injection h with h1 _; subst h1; exact hcap)
                (fun _ _ h => by cases h)
            · simp only [hprom, ite_false]
              exact sharedCowAlloc_wellFormed hwf ha haGt1
                (.flat cap (sc || decide (a.elems.length > COW_PROMOTE_THRESHOLD)))
                (.flat (if cap ≥ a.elems.length then cap else nextCap a.elems.length)
                       (decide (a.elems.length > COW_PROMOTE_THRESHOLD)))
                (a.elems.set idx v)
                (dupElemsExcept st.elemHeap a.elems idx)
                (dupElemsExcept_preserves_fresh st.elemHeap a.elems idx st.nextElemId hwf.elemFresh)
                (dupElemsExcept_preserves_rcPos st.elemHeap a.elems idx hwf.elemRcPos)
                hEhRcClone
                (fun cap' sc' h => by injection h with h1 _; subst h1; exact hcap)
                (fun cap' sc' h => by
                  injection h with h1 _; subst h1
                  simp only [List.length_set]
                  by_cases hge : cap ≥ a.elems.length
                  · simp only [hge, ite_true]
                  · exfalso; exact hge hcap)
          | trie =>
            dsimp only
            exact sharedCowAlloc_wellFormed hwf ha haGt1 .trie .trie (a.elems.set idx v)
              (dupElemsExcept st.elemHeap a.elems idx)
              (dupElemsExcept_preserves_fresh st.elemHeap a.elems idx st.nextElemId hwf.elemFresh)
              (dupElemsExcept_preserves_rcPos st.elemHeap a.elems idx hwf.elemRcPos)
              hEhRcClone
              (fun _ _ h => by cases h)
              (fun _ _ h => by cases h)
    · -- OOB: drop `a` and drop `v`, return `none`
      simp only [hidx, dite_false]
      unfold dropArrPtr
      simp only [ha]
      by_cases hrc1 : a.rc ≤ 1
      · simp only [hrc1, ite_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro q hq
          dsimp only at hq ⊢
          by_cases hqp : q = p
          · subst q; simp [arrHeapUpdate]
          · simp [arrHeapUpdate, hqp, hwf.arrFresh q hq]
        · exact dropElem_preserves_fresh (dropElems_preserves_fresh st.elemHeap a.elems st.nextElemId hwf.elemFresh)
        · intro q obj hq
          dsimp only at hq
          by_cases hqp : q = p
          · subst q; simp [arrHeapUpdate] at hq
          · simp [arrHeapUpdate, hqp] at hq; exact hwf.arrRcPos q obj hq
        · exact dropElem_preserves_rcPos (dropElems_preserves_rcPos st.elemHeap a.elems hwf.elemRcPos)
        · intro q
          have hrcq := hwf.arrRcExact q
          rw [optEq_none]
          by_cases hqp : q = p
          · subst q
            simp [arrRcOf, arrHeapUpdate, ha, optEq_self] at hrcq ⊢
            omega
          · have hne : p ≠ q := fun h => hqp h.symm
            simp [arrRcOf, arrHeapUpdate, hqp, optEq_ne hne] at hrcq ⊢
            exact hrcq
        · intro e
          dsimp only
          rw [elemRcOf_dropElem (dropElems_preserves_rcPos st.elemHeap a.elems hwf.elemRcPos)]
          rw [elemRcOf_dropElems st.elemHeap a.elems hwf.elemRcPos e]
          have hup := arrHeapElemRefsUpTo_update_lt st.arrHeap st.nextArrId p none e hplt
          simp only [ha] at hup
          have heq := hwf.elemRcExact e
          unfold totalElemRefs at heq ⊢
          dsimp only
          rw [optEq_none]
          by_cases hve : v = e
          · subst e; rw [optEq_self] at heq; simp only [ite_true]; omega
          · rw [optEq_ne hve] at heq; simp only [hve, ite_false]; omega
        · intro q obj cap' sc' hq hrepr'
          dsimp only at hq
          by_cases hqp : q = p
          · subst q; simp [arrHeapUpdate] at hq
          · simp [arrHeapUpdate, hqp] at hq
            exact hwf.flatCapValid q obj cap' sc' hq hrepr'
      · simp only [hrc1, ite_false]
        refine ⟨?_, dropElem_preserves_fresh hwf.elemFresh,
          ?_, dropElem_preserves_rcPos hwf.elemRcPos, ?_, ?_, ?_⟩
        · intro q hq
          dsimp only at hq ⊢
          have hqp : q ≠ p := by omega
          simp [arrHeapUpdate, hqp, hwf.arrFresh q hq]
        · intro q obj hq
          dsimp only at hq
          by_cases hqp : q = p
          · subst q; simp [arrHeapUpdate] at hq; subst hq; dsimp only; omega
          · simp [arrHeapUpdate, hqp] at hq; exact hwf.arrRcPos q obj hq
        · intro q
          have hrcq := hwf.arrRcExact q
          rw [optEq_none]
          by_cases hqp : q = p
          · subst q
            simp [arrRcOf, arrHeapUpdate, ha, optEq_self] at hrcq ⊢
            omega
          · have hne : p ≠ q := fun h => hqp h.symm
            simp [arrRcOf, arrHeapUpdate, hqp, optEq_ne hne] at hrcq ⊢
            exact hrcq
        · intro e
          dsimp only
          rw [elemRcOf_dropElem hwf.elemRcPos]
          have hup := arrHeapElemRefsUpTo_update_lt st.arrHeap st.nextArrId p
            (some { a with rc := a.rc - 1 }) e hplt
          simp only [ha] at hup
          have heq := hwf.elemRcExact e
          unfold totalElemRefs at heq ⊢
          dsimp only
          rw [optEq_none]
          by_cases hve : v = e
          · subst e; rw [optEq_self] at heq; simp only [ite_true]; omega
          · rw [optEq_ne hve] at heq; simp only [hve, ite_false]; omega
        · intro q obj cap' sc' hq hrepr'
          dsimp only at hq
          by_cases hqp : q = p
          · subst q; simp [arrHeapUpdate] at hq; subst hq
            exact hwf.flatCapValid p a cap' sc' ha hrepr'
          · simp [arrHeapUpdate, hqp] at hq
            exact hwf.flatCapValid q obj cap' sc' hq hrepr'

theorem corePush_arrEnv (st : MachineState) (p v : Nat) :
    (corePush st p v).1.arrEnv = st.arrEnv := by
  unfold corePush
  cases st.arrHeap p with
  | none => rfl
  | some a =>
    dsimp only
    split
    · cases a.repr <;> rfl
    · cases a.repr with
      | flat cap sc => dsimp only; split <;> rfl
      | trie => rfl

theorem coreSet_arrEnv (st : MachineState) (p idx v : Nat) :
    (coreSet st p idx v).1.arrEnv = st.arrEnv := by
  unfold coreSet
  cases st.arrHeap p with
  | none => rfl
  | some a =>
    dsimp only
    split
    · split
      · rfl
      · split
        · rfl
        · cases a.repr with
          | flat cap sc => dsimp only; split <;> rfl
          | trie => rfl
    · unfold dropArrPtr
      cases st.arrHeap p with
      | none => rfl
      | some a' => dsimp only; split <;> rfl

theorem step_preserves_wellFormed {st : MachineState} (hwf : WellFormed st) (ins : Instr) :
    WellFormed (step st ins) := by
  cases ins with
  | allocElem payload dst =>
    dsimp only [step]
    unfold opAllocElem
    by_cases hdst : dst < st.elemEnv.length
    · simp only [hdst, ite_true]
      have hwf1 := clearElemSlot_wellFormed hwf dst
      have hlen1 : dst < (clearElemSlot st dst).elemEnv.length := by
        rw [clearElemSlot_length]; exact hdst
      have hget1 := clearElemSlot_slotGet_self st dst hdst
      generalize hst1 : clearElemSlot st dst = st1 at hwf1 hlen1 hget1 ⊢
      refine ⟨hwf1.arrFresh, ?_, hwf1.arrRcPos, ?_, hwf1.arrRcExact, ?_, hwf1.flatCapValid⟩
      · intro e he
        dsimp only at he ⊢
        have hne : e ≠ st1.nextElemId := by omega
        simp [elemHeapUpdate, hne, hwf1.elemFresh e (by omega)]
      · intro e obj he
        dsimp only at he
        by_cases hen : e = st1.nextElemId
        · subst e; simp [elemHeapUpdate] at he; subst he; dsimp only; omega
        · simp [elemHeapUpdate, hen] at he; exact hwf1.elemRcPos e obj he
      · intro e
        dsimp only
        have hr := rootRefs_slotSet st1.elemEnv dst (some st1.nextElemId) e hlen1
        rw [hget1, optEq_none] at hr
        have heq := hwf1.elemRcExact e
        unfold totalElemRefs at heq ⊢
        dsimp only
        rw [optEq_none] at heq ⊢
        by_cases hen : e = st1.nextElemId
        · subst e
          rw [optEq_self] at hr
          have hfresh := hwf1.elemFresh st1.nextElemId (Nat.le_refl _)
          simp [elemRcOf, elemHeapUpdate, hfresh] at heq ⊢
          omega
        · have hne : st1.nextElemId ≠ e := fun h => hen h.symm
          rw [optEq_ne hne] at hr
          simp [elemRcOf, elemHeapUpdate, hen] at heq ⊢
          omega
    · simp only [hdst, ite_false]; exact hwf
  | dupElem src dst =>
    dsimp only [step]
    unfold opDupElem
    by_cases hbounds : src < st.elemEnv.length ∧ dst < st.elemEnv.length
    · simp only [hbounds.1, hbounds.2, and_self, ite_true]
      cases hget : slotGet st.elemEnv src with
      | none => exact clearElemSlot_wellFormed hwf dst
      | some e =>
        dsimp only
        have hlive : ∃ eo, st.elemHeap e = some eo ∧ eo.rc > 0 := by
          rcases wellFormed_no_elem_root_uaf hwf hget with ⟨eo, heo, hge⟩
          exact ⟨eo, heo, by omega⟩
        have hwf1 : WellFormedOwned { st with elemHeap := dupElem st.elemHeap e } none (some e) := by
          refine ⟨hwf.arrFresh, dupElem_preserves_fresh hwf.elemFresh,
            hwf.arrRcPos, dupElem_preserves_rcPos hwf.elemRcPos, hwf.arrRcExact, ?_, hwf.flatCapValid⟩
          intro q
          dsimp only
          rw [elemRcOf_dupElem hlive]
          have heq := hwf.elemRcExact q
          unfold totalElemRefs at heq ⊢
          dsimp only
          rw [optEq_none] at heq
          by_cases heq' : e = q
          · subst q; rw [optEq_self]; simp only [ite_true]; omega
          · rw [optEq_ne heq']; simp only [heq', ite_false]; omega
        have hwf2 := clearElemSlot_wellFormed hwf1 dst
        have hlen2 : dst < (clearElemSlot { st with elemHeap := dupElem st.elemHeap e } dst).elemEnv.length := by
          rw [clearElemSlot_length]; exact hbounds.2
        have hget2 := clearElemSlot_slotGet_self { st with elemHeap := dupElem st.elemHeap e } dst hbounds.2
        generalize hst2 : clearElemSlot { st with elemHeap := dupElem st.elemHeap e } dst = st2 at hwf2 hlen2 hget2 ⊢
        refine ⟨hwf2.arrFresh, hwf2.elemFresh, hwf2.arrRcPos, hwf2.elemRcPos,
          hwf2.arrRcExact, ?_, hwf2.flatCapValid⟩
        intro q
        have hr := rootRefs_slotSet st2.elemEnv dst (some e) q hlen2
        rw [hget2, optEq_none] at hr
        have heq := hwf2.elemRcExact q
        unfold totalElemRefs at heq ⊢
        dsimp only
        rw [optEq_none]
        omega
    · simp only [hbounds, ite_false]; exact hwf
  | dropElem slot => exact clearElemSlot_wellFormed hwf slot
  | allocArr dst =>
    dsimp only [step]
    unfold opAllocArr
    by_cases hdst : dst < st.arrEnv.length
    · simp only [hdst, ite_true]
      have hwf1 := clearArrSlot_wellFormed hwf dst
      have hlen1 : dst < (clearArrSlot st dst).arrEnv.length := by
        rw [clearArrSlot_length]; exact hdst
      have hget1 := clearArrSlot_slotGet_self st dst hdst
      generalize hst1 : clearArrSlot st dst = st1 at hwf1 hlen1 hget1 ⊢
      refine ⟨?_, hwf1.elemFresh, ?_, hwf1.elemRcPos, ?_, ?_, ?_⟩
      · intro p hp
        dsimp only at hp ⊢
        have hne : p ≠ st1.nextArrId := by omega
        simp [arrHeapUpdate, hne, hwf1.arrFresh p (by omega)]
      · intro p obj hp
        dsimp only at hp
        by_cases hpn : p = st1.nextArrId
        · subst p; simp [arrHeapUpdate] at hp; subst hp; dsimp only; omega
        · simp [arrHeapUpdate, hpn] at hp; exact hwf1.arrRcPos p obj hp
      · intro p
        dsimp only
        have hr := rootRefs_slotSet st1.arrEnv dst (some st1.nextArrId) p hlen1
        rw [hget1, optEq_none] at hr
        have hrc := hwf1.arrRcExact p
        rw [optEq_none] at hrc ⊢
        by_cases hpn : p = st1.nextArrId
        · subst p
          rw [optEq_self] at hr
          have hfresh := hwf1.arrFresh st1.nextArrId (Nat.le_refl _)
          simp [arrRcOf, arrHeapUpdate, hfresh] at hrc ⊢
          omega
        · have hne : st1.nextArrId ≠ p := fun h => hpn h.symm
          rw [optEq_ne hne] at hr
          simp [arrRcOf, arrHeapUpdate, hpn] at hrc ⊢
          omega
      · intro e
        dsimp only
        have heq := hwf1.elemRcExact e
        unfold totalElemRefs at heq ⊢
        dsimp only
        simp only [arrHeapElemRefsUpTo, arrHeapUpdate, ite_true, listCount]
        rw [arrHeapElemRefsUpTo_update_ge _ st1.nextArrId st1.nextArrId _ e (Nat.le_refl _)]
        omega
      · intro p obj cap sc hp hrepr
        dsimp only at hp
        by_cases hpn : p = st1.nextArrId
        · subst p; simp [arrHeapUpdate] at hp; subst hp
          injection hrepr with hcap _; subst hcap; simp
        · simp [arrHeapUpdate, hpn] at hp
          exact hwf1.flatCapValid p obj cap sc hp hrepr
    · simp only [hdst, ite_false]; exact hwf
  | dupArr src dst =>
    dsimp only [step]
    unfold opDupArr
    by_cases hbounds : src < st.arrEnv.length ∧ dst < st.arrEnv.length
    · simp only [hbounds.1, hbounds.2, and_self, ite_true]
      cases hget : slotGet st.arrEnv src with
      | none => exact clearArrSlot_wellFormed hwf dst
      | some p =>
        dsimp only
        cases ha : st.arrHeap p with
        | none => exact hwf
        | some a =>
          dsimp only
          have hplt := wellFormedOwned_arr_lt hwf ha
          have hwf1 : WellFormedOwned
              { st with arrHeap := arrHeapUpdate st.arrHeap p (some { a with rc := a.rc + 1 }) }
              (some p) none := by
            refine ⟨?_, hwf.elemFresh, ?_, hwf.elemRcPos, ?_, ?_, ?_⟩
            · intro q hq
              dsimp only at hq ⊢
              have hqp : q ≠ p := by omega
              simp [arrHeapUpdate, hqp, hwf.arrFresh q hq]
            · intro q obj hq
              dsimp only at hq
              by_cases hqp : q = p
              · subst q; simp [arrHeapUpdate] at hq; subst hq; dsimp only; omega
              · simp [arrHeapUpdate, hqp] at hq; exact hwf.arrRcPos q obj hq
            · intro q
              dsimp only
              have hrc := hwf.arrRcExact q
              rw [optEq_none] at hrc
              by_cases hqp : q = p
              · subst q; simp [arrRcOf, arrHeapUpdate, ha, optEq_self] at hrc ⊢; omega
              · have hne : p ≠ q := fun h => hqp h.symm
                simp [arrRcOf, arrHeapUpdate, hqp, optEq_ne hne] at hrc ⊢; exact hrc
            · intro e
              have hup := arrHeapElemRefsUpTo_update_lt st.arrHeap st.nextArrId p
                (some { a with rc := a.rc + 1 }) e hplt
              simp only [ha] at hup
              have heq := hwf.elemRcExact e
              unfold totalElemRefs at heq ⊢
              dsimp only
              omega
            · intro q obj cap sc hq hrepr
              dsimp only at hq
              by_cases hqp : q = p
              · subst q; simp [arrHeapUpdate] at hq; subst hq
                exact hwf.flatCapValid p a cap sc ha hrepr
              · simp [arrHeapUpdate, hqp] at hq
                exact hwf.flatCapValid q obj cap sc hq hrepr
          have hwf2 := clearArrSlot_wellFormed hwf1 dst
          have hlen2 : dst < (clearArrSlot { st with arrHeap := arrHeapUpdate st.arrHeap p (some { a with rc := a.rc + 1 }) } dst).arrEnv.length := by
            rw [clearArrSlot_length]; exact hbounds.2
          have hget2 := clearArrSlot_slotGet_self { st with arrHeap := arrHeapUpdate st.arrHeap p (some { a with rc := a.rc + 1 }) } dst hbounds.2
          generalize hst2 : clearArrSlot { st with arrHeap := arrHeapUpdate st.arrHeap p (some { a with rc := a.rc + 1 }) } dst = st2 at hwf2 hlen2 hget2 ⊢
          refine ⟨hwf2.arrFresh, hwf2.elemFresh, hwf2.arrRcPos, hwf2.elemRcPos,
            ?_, hwf2.elemRcExact, hwf2.flatCapValid⟩
          intro q
          dsimp only
          have hr := rootRefs_slotSet st2.arrEnv dst (some p) q hlen2
          rw [hget2, optEq_none] at hr
          have hrc := hwf2.arrRcExact q
          rw [optEq_none]
          omega
    · simp only [hbounds, ite_false]; exact hwf
  | dropArr slot => exact clearArrSlot_wellFormed hwf slot
  | push arrSlot valSlot dstSlot =>
    dsimp only [step]
    unfold opPush
    by_cases hbounds : arrSlot < st.arrEnv.length ∧ valSlot < st.elemEnv.length ∧ dstSlot < st.arrEnv.length
    · simp only [hbounds.1, hbounds.2.1, hbounds.2.2, and_self, ite_true]
      cases hga : slotGet st.arrEnv arrSlot with
      | none => exact hwf
      | some p =>
        cases hge : slotGet st.elemEnv valSlot with
        | none => exact hwf
        | some v =>
          dsimp only
          have hwf1 : WellFormedOwned
              { st with arrEnv := slotSet st.arrEnv arrSlot none,
                        elemEnv := slotSet st.elemEnv valSlot none }
              (some p) (some v) := by
            refine ⟨hwf.arrFresh, hwf.elemFresh, hwf.arrRcPos, hwf.elemRcPos, ?_, ?_, hwf.flatCapValid⟩
            · intro q
              dsimp only
              have hr := rootRefs_slotSet st.arrEnv arrSlot none q hbounds.1
              rw [hga, optEq_none] at hr
              have hrc := hwf.arrRcExact q
              rw [optEq_none] at hrc
              omega
            · intro e
              have hr := rootRefs_slotSet st.elemEnv valSlot none e hbounds.2.1
              rw [hge, optEq_none] at hr
              have heq := hwf.elemRcExact e
              unfold totalElemRefs at heq ⊢
              dsimp only
              rw [optEq_none] at heq
              omega
          have hwf2 := corePush_wellFormed hwf1
          have hlen1 : dstSlot < (corePush
              { st with arrEnv := slotSet st.arrEnv arrSlot none,
                        elemEnv := slotSet st.elemEnv valSlot none } p v).1.arrEnv.length := by
            rw [corePush_arrEnv]; simp [slotSet_length, hbounds.2.2]
          have hwf3 := clearArrSlot_wellFormed hwf2 dstSlot
          have hlen3 : dstSlot < (clearArrSlot (corePush
              { st with arrEnv := slotSet st.arrEnv arrSlot none,
                        elemEnv := slotSet st.elemEnv valSlot none } p v).1 dstSlot).arrEnv.length := by
            rw [clearArrSlot_length]; exact hlen1
          have hget3 := clearArrSlot_slotGet_self (corePush
              { st with arrEnv := slotSet st.arrEnv arrSlot none,
                        elemEnv := slotSet st.elemEnv valSlot none } p v).1 dstSlot hlen1
          generalize hres : (corePush
              { st with arrEnv := slotSet st.arrEnv arrSlot none,
                        elemEnv := slotSet st.elemEnv valSlot none } p v).2 = resOpt at hwf3 ⊢
          generalize hst3 : clearArrSlot (corePush
              { st with arrEnv := slotSet st.arrEnv arrSlot none,
                        elemEnv := slotSet st.elemEnv valSlot none } p v).1 dstSlot = st3 at hwf3 hlen3 hget3 ⊢
          refine ⟨hwf3.arrFresh, hwf3.elemFresh, hwf3.arrRcPos, hwf3.elemRcPos,
            ?_, hwf3.elemRcExact, hwf3.flatCapValid⟩
          intro q
          have hr := rootRefs_slotSet st3.arrEnv dstSlot resOpt q hlen3
          rw [hget3, optEq_none] at hr
          have hrc := hwf3.arrRcExact q
          dsimp only
          rw [optEq_none]
          omega
    · simp only [hbounds, ite_false]; exact hwf
  | set arrSlot idx valSlot dstSlot =>
    dsimp only [step]
    unfold opSet
    by_cases hbounds : arrSlot < st.arrEnv.length ∧ valSlot < st.elemEnv.length ∧ dstSlot < st.arrEnv.length
    · simp only [hbounds.1, hbounds.2.1, hbounds.2.2, and_self, ite_true]
      cases hga : slotGet st.arrEnv arrSlot with
      | none => exact hwf
      | some p =>
        cases hge : slotGet st.elemEnv valSlot with
        | none => exact hwf
        | some v =>
          dsimp only
          have hwf1 : WellFormedOwned
              { st with arrEnv := slotSet st.arrEnv arrSlot none,
                        elemEnv := slotSet st.elemEnv valSlot none }
              (some p) (some v) := by
            refine ⟨hwf.arrFresh, hwf.elemFresh, hwf.arrRcPos, hwf.elemRcPos, ?_, ?_, hwf.flatCapValid⟩
            · intro q
              dsimp only
              have hr := rootRefs_slotSet st.arrEnv arrSlot none q hbounds.1
              rw [hga, optEq_none] at hr
              have hrc := hwf.arrRcExact q
              rw [optEq_none] at hrc
              omega
            · intro e
              have hr := rootRefs_slotSet st.elemEnv valSlot none e hbounds.2.1
              rw [hge, optEq_none] at hr
              have heq := hwf.elemRcExact e
              unfold totalElemRefs at heq ⊢
              dsimp only
              rw [optEq_none] at heq
              omega
          have hwf2 := coreSet_wellFormed (idx := idx) hwf1
          have hlen1 : dstSlot < (coreSet
              { st with arrEnv := slotSet st.arrEnv arrSlot none,
                        elemEnv := slotSet st.elemEnv valSlot none } p idx v).1.arrEnv.length := by
            rw [coreSet_arrEnv]; simp [slotSet_length, hbounds.2.2]
          have hwf3 := clearArrSlot_wellFormed hwf2 dstSlot
          have hlen3 : dstSlot < (clearArrSlot (coreSet
              { st with arrEnv := slotSet st.arrEnv arrSlot none,
                        elemEnv := slotSet st.elemEnv valSlot none } p idx v).1 dstSlot).arrEnv.length := by
            rw [clearArrSlot_length]; exact hlen1
          have hget3 := clearArrSlot_slotGet_self (coreSet
              { st with arrEnv := slotSet st.arrEnv arrSlot none,
                        elemEnv := slotSet st.elemEnv valSlot none } p idx v).1 dstSlot hlen1
          generalize hres : (coreSet
              { st with arrEnv := slotSet st.arrEnv arrSlot none,
                        elemEnv := slotSet st.elemEnv valSlot none } p idx v).2 = resOpt at hwf3 ⊢
          generalize hst3 : clearArrSlot (coreSet
              { st with arrEnv := slotSet st.arrEnv arrSlot none,
                        elemEnv := slotSet st.elemEnv valSlot none } p idx v).1 dstSlot = st3 at hwf3 hlen3 hget3 ⊢
          refine ⟨hwf3.arrFresh, hwf3.elemFresh, hwf3.arrRcPos, hwf3.elemRcPos,
            ?_, hwf3.elemRcExact, hwf3.flatCapValid⟩
          intro q
          have hr := rootRefs_slotSet st3.arrEnv dstSlot resOpt q hlen3
          rw [hget3, optEq_none] at hr
          have hrc := hwf3.arrRcExact q
          dsimp only
          rw [optEq_none]
          omega
    · simp only [hbounds, ite_false]; exact hwf

theorem exec_preserves_wellFormed {st : MachineState} (hwf : WellFormed st) (prog : List Instr) :
    WellFormed (exec st prog) := by
  induction prog generalizing st with
  | nil => exact hwf
  | cons ins rest ih =>
    exact ih (step_preserves_wellFormed hwf ins)


/-! ============================================================================
    Part 4: Pure Persistent Array Semantics & Observational Purity (Refinement)
    ============================================================================ -/

/-- Pure persistent functional machine state (no heap aliasing, no reference counts). -/
structure PureState where
  arrs : List (Option (List Int))
  elems : List (Option Int)
  deriving DecidableEq, Repr

/-- Abstract an element pointer to its immutable `Int` payload. -/
def absElem (eh : ElemHeap) (e : Nat) : Option Int :=
  match eh e with
  | some eo => some eo.payload
  | none => none

/-- Abstract a list of element pointers to their `List Int` payloads. -/
def absArrElems (eh : ElemHeap) : List Nat → List Int
  | [] => []
  | e :: es =>
    (match eh e with | some eo => eo.payload | none => 0) :: absArrElems eh es

/-- Abstract an array pointer to its immutable `List Int` value. -/
def absArr (st : MachineState) (p : Nat) : Option (List Int) :=
  match st.arrHeap p with
  | some a => some (absArrElems st.elemHeap a.elems)
  | none => none

/-- Abstract a pointer environment using a pointwise abstraction function. -/
def absEnv {α : Type} (f : Nat → Option α) : PtrEnv → List (Option α)
  | [] => []
  | none :: xs => none :: absEnv f xs
  | some p :: xs => f p :: absEnv f xs

/-- Full abstraction from concrete two-tier Perceus state to pure persistent state. -/
def absState (st : MachineState) : PureState where
  arrs := absEnv (absArr st) st.arrEnv
  elems := absEnv (absElem st.elemHeap) st.elemEnv

/-- Pure persistent single-step semantics (referentially transparent, zero aliasing). -/
def pureStep (ps : PureState) : Instr → PureState
  | .allocElem payload dst =>
    if dst < ps.elems.length then
      { ps with elems := slotSet ps.elems dst (some payload) }
    else ps
  | .dupElem src dst =>
    if src < ps.elems.length ∧ dst < ps.elems.length then
      { ps with elems := slotSet ps.elems dst (slotGet ps.elems src) }
    else ps
  | .dropElem slot =>
    if slot < ps.elems.length then
      { ps with elems := slotSet ps.elems slot none }
    else ps
  | .allocArr dst =>
    if dst < ps.arrs.length then
      { ps with arrs := slotSet ps.arrs dst (some []) }
    else ps
  | .dupArr src dst =>
    if src < ps.arrs.length ∧ dst < ps.arrs.length then
      { ps with arrs := slotSet ps.arrs dst (slotGet ps.arrs src) }
    else ps
  | .dropArr slot =>
    if slot < ps.arrs.length then
      { ps with arrs := slotSet ps.arrs slot none }
    else ps
  | .push arrSlot valSlot dstSlot =>
    if arrSlot < ps.arrs.length ∧ valSlot < ps.elems.length ∧ dstSlot < ps.arrs.length then
      match slotGet ps.arrs arrSlot, slotGet ps.elems valSlot with
      | some xs, some v =>
        let arrs1 := slotSet ps.arrs arrSlot none
        { arrs := slotSet arrs1 dstSlot (some (xs ++ [v]))
          elems := slotSet ps.elems valSlot none }
      | _, _ => ps
    else ps
  | .set arrSlot idx valSlot dstSlot =>
    if arrSlot < ps.arrs.length ∧ valSlot < ps.elems.length ∧ dstSlot < ps.arrs.length then
      match slotGet ps.arrs arrSlot, slotGet ps.elems valSlot with
      | some xs, some v =>
        let arrs1 := slotSet ps.arrs arrSlot none
        let res := if idx < xs.length then some (xs.set idx v) else none
        { arrs := slotSet arrs1 dstSlot res
          elems := slotSet ps.elems valSlot none }
      | _, _ => ps
    else ps

/-- Pure persistent multi-step execution. -/
def pureExec (ps : PureState) (prog : List Instr) : PureState :=
  prog.foldl pureStep ps

/-! ### Abstraction Helper Lemmas -/

theorem absEnv_length {α : Type} (f : Nat → Option α) (env : PtrEnv) :
    (absEnv f env).length = env.length := by
  induction env with
  | nil => rfl
  | cons o xs ih =>
    cases o <;> simp [absEnv, ih]

theorem slotGet_absEnv {α : Type} (f : Nat → Option α) (env : PtrEnv) (x : Nat) :
    slotGet (absEnv f env) x =
      match slotGet env x with
      | some p => f p
      | none => none := by
  induction env generalizing x with
  | nil => rfl
  | cons o xs ih =>
    cases x with
    | zero => cases o <;> rfl
    | succ k => cases o <;> exact ih k

theorem absEnv_slotSet {α : Type} (f : Nat → Option α) (env : PtrEnv) (x : Nat) (v : Option Nat) :
    absEnv f (slotSet env x v) =
      slotSet (absEnv f env) x (match v with | some p => f p | none => none) := by
  induction env generalizing x with
  | nil => rfl
  | cons o xs ih =>
    cases x with
    | zero => cases o <;> cases v <;> rfl
    | succ k =>
      cases o <;> simp [slotSet, absEnv, ih]

theorem slotSet_slotSet_self {α : Type} (env : List (Option α)) (x : Nat) (v1 v2 : Option α) :
    slotSet (slotSet env x v1) x v2 = slotSet env x v2 := by
  induction env generalizing x with
  | nil => rfl
  | cons a xs ih =>
    cases x with
    | zero => rfl
    | succ k => simp [slotSet, ih]

theorem slotSet_none_of_get_none {α : Type} (env : List (Option α)) (x : Nat)
    (hget : slotGet env x = none) :
    slotSet env x none = env := by
  induction env generalizing x with
  | nil => rfl
  | cons a xs ih =>
    cases x with
    | zero => simp [slotGet] at hget; subst hget; rfl
    | succ k => simp only [slotSet]; congr 1; exact ih k hget

theorem absEnv_ext {α : Type} {f g : Nat → Option α} {env : PtrEnv}
    (h : ∀ p, rootRefs env p > 0 → f p = g p) :
    absEnv f env = absEnv g env := by
  induction env with
  | nil => rfl
  | cons o xs ih =>
    cases o with
    | none =>
      simp only [absEnv]
      congr 1
      apply ih
      intro p hp
      apply h p
      simp [rootRefs, optEq]; omega
    | some p =>
      simp only [absEnv]
      have hp : f p = g p := h p (by simp [rootRefs, optEq]; omega)
      rw [hp]
      congr 1
      apply ih
      intro q hq
      apply h q
      simp [rootRefs]; omega

theorem absArrElems_length (eh : ElemHeap) (es : List Nat) :
    (absArrElems eh es).length = es.length := by
  induction es with
  | nil => rfl
  | cons x xs ih => simp [absArrElems, ih]

theorem absArrElems_append (eh : ElemHeap) (xs ys : List Nat) :
    absArrElems eh (xs ++ ys) = absArrElems eh xs ++ absArrElems eh ys := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [absArrElems, ih]

theorem absArrElems_set (eh : ElemHeap) (es : List Nat) (idx v : Nat) (eo : ElemObj)
    (hv : eh v = some eo) :
    absArrElems eh (es.set idx v) = (absArrElems eh es).set idx eo.payload := by
  induction es generalizing idx with
  | nil => rfl
  | cons x xs ih =>
    cases idx with
    | zero => simp [List.set, absArrElems, hv]
    | succ k => simp [List.set, absArrElems, ih]

theorem absArrElems_ext {eh1 eh2 : ElemHeap} {es : List Nat}
    (h : ∀ e, listCount es e > 0 → absElem eh1 e = absElem eh2 e) :
    absArrElems eh1 es = absArrElems eh2 es := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    simp only [absArrElems]
    have hx := h x (by simp [listCount]; omega)
    unfold absElem at hx
    have hhead : (match eh1 x with | some eo => eo.payload | none => 0) =
                 (match eh2 x with | some eo => eo.payload | none => 0) := by
      cases h1 : eh1 x <;> cases h2 : eh2 x <;> simp [h1, h2] at hx ⊢
      exact hx
    rw [hhead]
    congr 1
    apply ih
    intro e he
    exact h e (by simp [listCount]; omega)

theorem absElem_eq_of_survive {eh1 eh2 : ElemHeap} {e : Nat}
    (hlive : elemRcOf eh2 e > 0)
    (hpres : ∀ eo2, eh2 e = some eo2 → ∃ eo1, eh1 e = some eo1 ∧ eo2.payload = eo1.payload) :
    absElem eh2 e = absElem eh1 e := by
  cases h2 : eh2 e with
  | none => simp [elemRcOf, h2] at hlive
  | some eo2 =>
    rcases hpres eo2 h2 with ⟨eo1, h1, hpay⟩
    simp [absElem, h1, h2, hpay]

theorem absArrEnv_congr {st1 st2 : MachineState} {oa oe : Option Nat}
    (hwf2 : WellFormedOwned st2 oa oe)
    (henv : st2.arrEnv = st1.arrEnv)
    (hArrAgree : ∀ p, rootRefs st1.arrEnv p > 0 →
      ∃ a1 a2, st1.arrHeap p = some a1 ∧ st2.arrHeap p = some a2 ∧ a2.elems = a1.elems)
    (hElemPres : ∀ e eo2, st2.elemHeap e = some eo2 →
      ∃ eo1, st1.elemHeap e = some eo1 ∧ eo2.payload = eo1.payload) :
    absEnv (absArr st2) st2.arrEnv = absEnv (absArr st1) st1.arrEnv := by
  rw [henv]
  apply absEnv_ext
  intro p hp
  rcases hArrAgree p hp with ⟨a1, a2, ha1, ha2, helems⟩
  simp only [absArr, ha1, ha2, helems]
  congr 1
  apply absArrElems_ext
  intro e hcnt
  have hlive : elemRcOf st2.elemHeap e > 0 := by
    have hlt := wellFormedOwned_arr_lt hwf2 ha2
    have hslot := arrHeapElemRefsUpTo_ge_slot st2.arrHeap st2.nextArrId p a2 e hlt ha2
    rw [helems] at hslot
    have heq := hwf2.elemRcExact e
    unfold totalElemRefs at heq
    omega
  exact absElem_eq_of_survive hlive (hElemPres e)

theorem absElemEnv_congr {st1 st2 : MachineState} {oa oe : Option Nat}
    (hwf2 : WellFormedOwned st2 oa oe)
    (henv : st2.elemEnv = st1.elemEnv)
    (hElemPres : ∀ e eo2, st2.elemHeap e = some eo2 →
      ∃ eo1, st1.elemHeap e = some eo1 ∧ eo2.payload = eo1.payload) :
    absEnv (absElem st2.elemHeap) st2.elemEnv = absEnv (absElem st1.elemHeap) st1.elemEnv := by
  rw [henv]
  apply absEnv_ext
  intro e he
  have hlive : elemRcOf st2.elemHeap e > 0 := by
    have hrc := hwf2.elemRcExact e
    unfold totalElemRefs at hrc
    rw [henv] at hrc
    omega
  exact absElem_eq_of_survive hlive (hElemPres e)

theorem clearArrSlot_absState {st : MachineState} {oa oe : Option Nat}
    (hwf : WellFormedOwned st oa oe) (slot : Nat) :
    absState (clearArrSlot st slot) =
      if slot < st.arrEnv.length then
        { absState st with arrs := slotSet (absState st).arrs slot none }
      else absState st := by
  have hwf2 := clearArrSlot_wellFormed hwf slot
  unfold clearArrSlot at hwf2 ⊢
  by_cases hslot : slot < st.arrEnv.length
  · simp only [hslot, ite_true] at hwf2 ⊢
    cases hget : slotGet st.arrEnv slot with
    | none =>
      have hss := slotSet_none_of_get_none st.arrEnv slot hget
      unfold absState
      dsimp only
      congr 1
      rw [show slotSet (absEnv _ _) slot none = absEnv _ (slotSet _ slot none) from (absEnv_slotSet _ _ slot none).symm, hss]
    | some p =>
      simp only [hget] at hwf2 ⊢
      unfold dropArrPtr at hwf2 ⊢
      cases ha : st.arrHeap p with
      | none =>
        have hge := rootRefs_ge_optEq st.arrEnv slot p
        rw [hget, optEq_self] at hge
        have hrc := hwf.arrRcExact p
        simp [arrRcOf, ha] at hrc
        omega
      | some a =>
        simp only [ha] at hwf2 ⊢
        have hEqState : ∀ (st' : MachineState),
            WellFormedOwned st' oa oe →
            st'.arrEnv = slotSet st.arrEnv slot none →
            st'.elemEnv = st.elemEnv →
            (∀ q, rootRefs st'.arrEnv q > 0 →
              ∃ a1 a2, st.arrHeap q = some a1 ∧ st'.arrHeap q = some a2 ∧ a2.elems = a1.elems) →
            (∀ e eo2, st'.elemHeap e = some eo2 →
              ∃ eo1, st.elemHeap e = some eo1 ∧ eo2.payload = eo1.payload) →
            absState st' = { absState st with arrs := slotSet (absState st).arrs slot none } := by
          intro st' hwf' haenv heenv hAA hEP
          unfold absState
          congr 1
          · rw [haenv]
            have h1 : absEnv (absArr st') (slotSet st.arrEnv slot none) =
                      absEnv (absArr st) (slotSet st.arrEnv slot none) := by
              apply absEnv_ext
              intro q hq
              rw [← haenv] at hq
              rcases hAA q hq with ⟨a1, a2, ha1, ha2, helems⟩
              simp only [absArr, ha1, ha2, helems]
              congr 1
              apply absArrElems_ext
              intro e hcnt
              have hlive : elemRcOf st'.elemHeap e > 0 := by
                have hlt := wellFormedOwned_arr_lt hwf' ha2
                have hslot' := arrHeapElemRefsUpTo_ge_slot st'.arrHeap st'.nextArrId q a2 e hlt ha2
                rw [helems] at hslot'
                have heq := hwf'.elemRcExact e
                unfold totalElemRefs at heq
                omega
              exact absElem_eq_of_survive hlive (hEP e)
            rw [h1, absEnv_slotSet]
          · exact absElemEnv_congr hwf' heenv hEP
        by_cases hrc1 : a.rc ≤ 1
        · simp only [hrc1, ite_true] at hwf2 ⊢
          apply hEqState _ hwf2 rfl rfl
          · intro q hq
            have hrc' := hwf2.arrRcExact q
            dsimp only at hq hrc'
            by_cases hqp : q = p
            · subst q
              simp [arrRcOf, arrHeapUpdate] at hrc'
              omega
            · cases hq1 : st.arrHeap q with
              | none =>
                simp [arrRcOf, arrHeapUpdate, hqp, hq1] at hrc'
                omega
              | some aq =>
                exact ⟨aq, aq, rfl, by simp [arrHeapUpdate, hqp, hq1], rfl⟩
          · intro e eo2 he2
            exact dropElems_preserves_payload st.elemHeap a.elems e eo2 he2
        · simp only [hrc1, ite_false] at hwf2 ⊢
          apply hEqState _ hwf2 rfl rfl
          · intro q hq
            have hrc' := hwf2.arrRcExact q
            dsimp only at hq hrc'
            by_cases hqp : q = p
            · subst q
              exact ⟨a, { a with rc := a.rc - 1 }, ha, by simp [arrHeapUpdate], rfl⟩
            · cases hq1 : st.arrHeap q with
              | none =>
                simp [arrRcOf, arrHeapUpdate, hqp, hq1] at hrc'
                omega
              | some aq =>
                exact ⟨aq, aq, rfl, by simp [arrHeapUpdate, hqp, hq1], rfl⟩
          · intro e eo2 he2; exact ⟨eo2, he2, rfl⟩
  · simp only [hslot, ite_false]

theorem clearElemSlot_absState {st : MachineState} {oa oe : Option Nat}
    (hwf : WellFormedOwned st oa oe) (slot : Nat) :
    absState (clearElemSlot st slot) =
      if slot < st.elemEnv.length then
        { absState st with elems := slotSet (absState st).elems slot none }
      else absState st := by
  have hwf2 := clearElemSlot_wellFormed hwf slot
  unfold clearElemSlot at hwf2 ⊢
  by_cases hslot : slot < st.elemEnv.length
  · simp only [hslot, ite_true] at hwf2 ⊢
    cases hget : slotGet st.elemEnv slot with
    | none =>
      have hss := slotSet_none_of_get_none st.elemEnv slot hget
      unfold absState
      dsimp only
      congr 1
      rw [show slotSet (absEnv _ _) slot none = absEnv _ (slotSet _ slot none) from (absEnv_slotSet _ _ slot none).symm, hss]
    | some e0 =>
      simp only [hget] at hwf2 ⊢
      unfold absState
      congr 1
      · apply absArrEnv_congr (st1 := st) hwf2 rfl
        · intro p hp
          have hrc := hwf.arrRcExact p
          cases hap : st.arrHeap p with
          | none => simp [arrRcOf, hap] at hrc; omega
          | some ap => exact ⟨ap, ap, rfl, rfl, rfl⟩
        · intro e eo2 he2
          exact dropElem_preserves_payload he2
      · have h1 : absEnv (absElem (dropElem st.elemHeap e0)) (slotSet st.elemEnv slot none) =
                  absEnv (absElem st.elemHeap) (slotSet st.elemEnv slot none) := by
          apply absEnv_ext
          intro e he
          have hlive : elemRcOf (dropElem st.elemHeap e0) e > 0 := by
            have hrc := hwf2.elemRcExact e
            unfold totalElemRefs at hrc
            dsimp only at hrc
            omega
          exact absElem_eq_of_survive hlive (fun eo2 h2 => dropElem_preserves_payload h2)
        rw [h1, absEnv_slotSet]
  · simp only [hslot, ite_false]

/-- Core `corePush` preserves all other live arrays and elements, and produces `absArr p ++ [absElem v]`. -/
theorem corePush_abs {st : MachineState} {p v : Nat} {a : ArrObj} {veo : ElemObj}
    (hwf : WellFormedOwned st (some p) (some v))
    (ha : st.arrHeap p = some a)
    (hv : st.elemHeap v = some veo) :
    absEnv (absArr (corePush st p v).1) (corePush st p v).1.arrEnv = absEnv (absArr st) st.arrEnv ∧
    absEnv (absElem (corePush st p v).1.elemHeap) (corePush st p v).1.elemEnv = absEnv (absElem st.elemHeap) st.elemEnv ∧
    (match (corePush st p v).2 with | some r => absArr (corePush st p v).1 r | none => none) =
      some (absArrElems st.elemHeap a.elems ++ [veo.payload]) := by
  have hwf2 := corePush_wellFormed hwf
  unfold corePush at hwf2 ⊢
  simp only [ha] at hwf2 ⊢
  by_cases hrc1 : a.rc = 1
  · simp only [hrc1, ite_true] at hwf2 ⊢
    have hpNotRoot : rootRefs st.arrEnv p = 0 := by
      have hrc := hwf.arrRcExact p
      simp [arrRcOf, ha, hrc1, optEq_self] at hrc
      omega
    cases hrepr : a.repr with
    | flat cap sc =>
      simp only [hrepr] at hwf2 ⊢
      refine ⟨?_, trivial, ?_⟩
      · apply absArrEnv_congr (st1 := st) hwf2 rfl
        · intro q hq
          have hqp : q ≠ p := by intro h; subst h; omega
          have hrc := hwf.arrRcExact q
          cases haq : st.arrHeap q with
          | none => simp [arrRcOf, haq] at hrc; omega
          | some aq => exact ⟨aq, aq, rfl, by simp [arrHeapUpdate, hqp, haq], rfl⟩
        · intro e eo2 he2; exact ⟨eo2, he2, rfl⟩
      · simp [absArr, arrHeapUpdate, absArrElems_append, absArrElems, hv]
    | trie =>
      simp only [hrepr] at hwf2 ⊢
      refine ⟨?_, trivial, ?_⟩
      · apply absArrEnv_congr (st1 := st) hwf2 rfl
        · intro q hq
          have hqp : q ≠ p := by intro h; subst h; omega
          have hrc := hwf.arrRcExact q
          cases haq : st.arrHeap q with
          | none => simp [arrRcOf, haq] at hrc; omega
          | some aq => exact ⟨aq, aq, rfl, by simp [arrHeapUpdate, hqp, haq], rfl⟩
        · intro e eo2 he2; exact ⟨eo2, he2, rfl⟩
      · simp [absArr, arrHeapUpdate, absArrElems_append, absArrElems, hv]
  · simp only [hrc1, ite_false] at hwf2 ⊢
    have hEhPres : ∀ e eo2, dupElems st.elemHeap a.elems e = some eo2 →
        ∃ eo1, st.elemHeap e = some eo1 ∧ eo2.payload = eo1.payload := by
      intro e eo2 h2
      cases h1 : st.elemHeap e with
      | none =>
        have hrc := elemRcOf_dupElems st.elemHeap a.elems (wellFormedOwned_allLive hwf ha) e
        have hpos2 := dupElems_preserves_rcPos st.elemHeap a.elems hwf.elemRcPos e eo2 h2
        have hcnt0 : listCount a.elems e = 0 := by
          match Nat.eq_zero_or_pos (listCount a.elems e) with
          | Or.inl h0 => exact h0
          | Or.inr hpos =>
            rcases wellFormedOwned_allLive hwf ha e hpos with ⟨eo, heo, _⟩
            rw [h1] at heo; cases heo
        simp [elemRcOf, h1, h2, hcnt0] at hrc
        omega
      | some eo1 =>
        rcases dupElems_preserves_payload st.elemHeap a.elems e eo1 h1 with ⟨eo2', h2', hpay, _⟩
        rw [h2] at h2'; injection h2' with h2''; subst h2''
        exact ⟨eo1, rfl, hpay⟩
    have hAbsPush : ∀ (aRepr' newRepr : ArrRepr),
        WellFormedOwned
          { st with
            arrHeap := arrHeapUpdate (arrHeapUpdate st.arrHeap p (some { a with rc := a.rc - 1, repr := aRepr' }))
                         st.nextArrId (some { rc := 1, repr := newRepr, elems := a.elems ++ [v] })
            elemHeap := dupElems st.elemHeap a.elems
            nextArrId := st.nextArrId + 1 }
          (some st.nextArrId) none →
        absEnv (absArr
          { st with
            arrHeap := arrHeapUpdate (arrHeapUpdate st.arrHeap p (some { a with rc := a.rc - 1, repr := aRepr' }))
                         st.nextArrId (some { rc := 1, repr := newRepr, elems := a.elems ++ [v] })
            elemHeap := dupElems st.elemHeap a.elems
            nextArrId := st.nextArrId + 1 }) st.arrEnv = absEnv (absArr st) st.arrEnv ∧
        absEnv (absElem (dupElems st.elemHeap a.elems)) st.elemEnv = absEnv (absElem st.elemHeap) st.elemEnv ∧
        absArr
          { st with
            arrHeap := arrHeapUpdate (arrHeapUpdate st.arrHeap p (some { a with rc := a.rc - 1, repr := aRepr' }))
                         st.nextArrId (some { rc := 1, repr := newRepr, elems := a.elems ++ [v] })
            elemHeap := dupElems st.elemHeap a.elems
            nextArrId := st.nextArrId + 1 } st.nextArrId =
          some (absArrElems st.elemHeap a.elems ++ [veo.payload]) := by
      intro aRepr' newRepr hwf'
      refine ⟨?_, ?_, ?_⟩
      · apply absArrEnv_congr (st1 := st) hwf' rfl
        · intro q hq
          have hrc := hwf.arrRcExact q
          cases haq : st.arrHeap q with
          | none => simp [arrRcOf, haq] at hrc; omega
          | some aq =>
            have hqlt := wellFormedOwned_arr_lt hwf haq
            have hqn : q ≠ st.nextArrId := by omega
            by_cases hqp : q = p
            · subst q
              rw [ha] at haq; injection haq with haq'; subst haq'
              exact ⟨a, { a with rc := a.rc - 1, repr := aRepr' }, rfl,
                by simp [arrHeapUpdate, hqn], rfl⟩
            · exact ⟨aq, aq, rfl, by simp [arrHeapUpdate, hqn, hqp, haq], rfl⟩
        · exact hEhPres
      · exact absElemEnv_congr hwf' rfl hEhPres
      · simp only [absArr, arrHeapUpdate, ite_true, absArrElems_append]
        congr 1
        have h1 : absArrElems (dupElems st.elemHeap a.elems) a.elems = absArrElems st.elemHeap a.elems := by
          apply absArrElems_ext
          intro e hcnt
          rcases wellFormedOwned_allLive hwf ha e hcnt with ⟨eo1, heo1, _⟩
          rcases dupElems_preserves_payload st.elemHeap a.elems e eo1 heo1 with ⟨eo2, heo2, hpay, _⟩
          simp [absElem, heo1, heo2, hpay]
        have h2 : absArrElems (dupElems st.elemHeap a.elems) [v] = [veo.payload] := by
          rcases dupElems_preserves_payload st.elemHeap a.elems v veo hv with ⟨eo2, heo2, hpay, _⟩
          simp [absArrElems, heo2, hpay]
        rw [h1, h2]
    cases hrepr : a.repr with
    | flat cap sc =>
      simp only [hrepr] at hwf2 ⊢
      by_cases hprom : a.elems.length > COW_PROMOTE_THRESHOLD ∧ sc = true
      · simp only [hprom.1, hprom.2, and_self, ite_true] at hwf2 ⊢
        exact hAbsPush (.flat cap true) .trie hwf2
      · simp only [hprom, ite_false] at hwf2 ⊢
        exact hAbsPush _ _ hwf2
    | trie =>
      simp only [hrepr] at hwf2 ⊢
      exact hAbsPush .trie .trie hwf2

/-- Core `coreSet` preserves all other live arrays and elements, and produces `some (xs.set idx v)`
    when `idx < len` or `none` on OOB. -/
theorem coreSet_abs {st : MachineState} {p idx v : Nat} {a : ArrObj} {veo : ElemObj}
    (hwf : WellFormedOwned st (some p) (some v))
    (ha : st.arrHeap p = some a)
    (hv : st.elemHeap v = some veo) :
    absEnv (absArr (coreSet st p idx v).1) (coreSet st p idx v).1.arrEnv = absEnv (absArr st) st.arrEnv ∧
    absEnv (absElem (coreSet st p idx v).1.elemHeap) (coreSet st p idx v).1.elemEnv = absEnv (absElem st.elemHeap) st.elemEnv ∧
    (match (coreSet st p idx v).2 with | some r => absArr (coreSet st p idx v).1 r | none => none) =
      if idx < a.elems.length then
        some ((absArrElems st.elemHeap a.elems).set idx veo.payload)
      else none := by
  have hwf2 := coreSet_wellFormed (idx := idx) hwf
  unfold coreSet at hwf2 ⊢
  simp only [ha] at hwf2 ⊢
  by_cases hidx : idx < a.elems.length
  · simp only [hidx, dite_true, ite_true] at hwf2 ⊢
    by_cases hsame : a.elems[idx] = v
    · simp only [hsame, ite_true] at hwf2 ⊢
      refine ⟨?_, ?_, ?_⟩
      · apply absArrEnv_congr (st1 := st) hwf2 rfl
        · intro q hq
          have hrc := hwf.arrRcExact q
          cases haq : st.arrHeap q with
          | none => simp [arrRcOf, haq] at hrc; omega
          | some aq => exact ⟨aq, aq, rfl, rfl, rfl⟩
        · intro e eo2 he2; exact dropElem_preserves_payload he2
      · exact absElemEnv_congr hwf2 rfl (fun e eo2 h2 => dropElem_preserves_payload h2)
      · simp only [absArr, ha]
        congr 1
        have hdrop : absArrElems (dropElem st.elemHeap v) a.elems = absArrElems st.elemHeap a.elems := by
          apply absArrElems_ext
          intro e hcnt
          have hlive : elemRcOf (dropElem st.elemHeap v) e > 0 := by
            have hlt := wellFormedOwned_arr_lt hwf2 ha
            have hslot := arrHeapElemRefsUpTo_ge_slot st.arrHeap st.nextArrId p a e hlt ha
            have heq := hwf2.elemRcExact e
            unfold totalElemRefs at heq
            dsimp only at heq
            omega
          exact absElem_eq_of_survive hlive (fun eo2 h2 => dropElem_preserves_payload h2)
        rw [hdrop]
        have hsetId : (absArrElems st.elemHeap a.elems).set idx veo.payload = absArrElems st.elemHeap a.elems := by
          rw [← absArrElems_set st.elemHeap a.elems idx v veo hv]
          have hlistId : a.elems.set idx v = a.elems := by
            rw [← hsame]; exact List.set_getElem_self hidx
          rw [hlistId]
        exact hsetId.symm
    · simp only [hsame, ite_false] at hwf2 ⊢
      by_cases hrc1 : a.rc = 1
      · simp only [hrc1, ite_true] at hwf2 ⊢
        have hpNotRoot : rootRefs st.arrEnv p = 0 := by
          have hrc := hwf.arrRcExact p
          simp [arrRcOf, ha, hrc1, optEq_self] at hrc
          omega
        refine ⟨?_, ?_, ?_⟩
        · apply absArrEnv_congr (st1 := st) hwf2 rfl
          · intro q hq
            have hqp : q ≠ p := by intro h; subst h; omega
            have hrc := hwf.arrRcExact q
            cases haq : st.arrHeap q with
            | none => simp [arrRcOf, haq] at hrc; omega
            | some aq => exact ⟨aq, aq, rfl, by simp [arrHeapUpdate, hqp, haq], rfl⟩
          · intro e eo2 he2; exact dropElem_preserves_payload he2
        · exact absElemEnv_congr hwf2 rfl (fun e eo2 h2 => dropElem_preserves_payload h2)
        · simp only [absArr, arrHeapUpdate, ite_true]
          congr 1
          have hdrop : absArrElems (dropElem st.elemHeap a.elems[idx]) (a.elems.set idx v) =
                       absArrElems st.elemHeap (a.elems.set idx v) := by
            apply absArrElems_ext
            intro e hcnt
            have hlive : elemRcOf (dropElem st.elemHeap a.elems[idx]) e > 0 := by
              have hlt : p < st.nextArrId := wellFormedOwned_arr_lt hwf ha
              have hslot := arrHeapElemRefsUpTo_ge_slot
                (arrHeapUpdate st.arrHeap p (some { a with rc := 1, elems := a.elems.set idx v }))
                st.nextArrId p { a with rc := 1, elems := a.elems.set idx v } e hlt
                (by simp [arrHeapUpdate])
              dsimp only at hslot
              have heq := hwf2.elemRcExact e
              unfold totalElemRefs at heq
              dsimp only at heq
              omega
            exact absElem_eq_of_survive hlive (fun eo2 h2 => dropElem_preserves_payload h2)
          rw [hdrop, absArrElems_set st.elemHeap a.elems idx v veo hv]
      · simp only [hrc1, ite_false] at hwf2 ⊢
        have hAbsSet : ∀ (aRepr' newRepr : ArrRepr) (eh' : ElemHeap),
            WellFormedOwned
              { st with
                arrHeap := arrHeapUpdate (arrHeapUpdate st.arrHeap p (some { a with rc := a.rc - 1, repr := aRepr' }))
                             st.nextArrId (some { rc := 1, repr := newRepr, elems := a.elems.set idx v })
                elemHeap := eh'
                nextArrId := st.nextArrId + 1 }
              (some st.nextArrId) none →
            (∀ e eo2, eh' e = some eo2 → ∃ eo1, st.elemHeap e = some eo1 ∧ eo2.payload = eo1.payload) →
            absEnv (absArr
              { st with
                arrHeap := arrHeapUpdate (arrHeapUpdate st.arrHeap p (some { a with rc := a.rc - 1, repr := aRepr' }))
                             st.nextArrId (some { rc := 1, repr := newRepr, elems := a.elems.set idx v })
                elemHeap := eh'
                nextArrId := st.nextArrId + 1 }) st.arrEnv = absEnv (absArr st) st.arrEnv ∧
            absEnv (absElem eh') st.elemEnv = absEnv (absElem st.elemHeap) st.elemEnv ∧
            absArr
              { st with
                arrHeap := arrHeapUpdate (arrHeapUpdate st.arrHeap p (some { a with rc := a.rc - 1, repr := aRepr' }))
                             st.nextArrId (some { rc := 1, repr := newRepr, elems := a.elems.set idx v })
                elemHeap := eh'
                nextArrId := st.nextArrId + 1 } st.nextArrId =
              some ((absArrElems st.elemHeap a.elems).set idx veo.payload) := by
          intro aRepr' newRepr eh' hwf' hPres
          refine ⟨?_, ?_, ?_⟩
          · apply absArrEnv_congr (st1 := st) hwf' rfl
            · intro q hq
              have hrc := hwf.arrRcExact q
              cases haq : st.arrHeap q with
              | none => simp [arrRcOf, haq] at hrc; omega
              | some aq =>
                have hqlt := wellFormedOwned_arr_lt hwf haq
                have hqn : q ≠ st.nextArrId := by omega
                by_cases hqp : q = p
                · subst q
                  rw [ha] at haq; injection haq with haq'; subst haq'
                  exact ⟨a, { a with rc := a.rc - 1, repr := aRepr' }, rfl,
                    by simp [arrHeapUpdate, hqn], rfl⟩
                · exact ⟨aq, aq, rfl, by simp [arrHeapUpdate, hqn, hqp, haq], rfl⟩
            · exact hPres
          · exact absElemEnv_congr hwf' rfl hPres
          · simp only [absArr, arrHeapUpdate, ite_true]
            congr 1
            have h1 : absArrElems eh' (a.elems.set idx v) = absArrElems st.elemHeap (a.elems.set idx v) := by
              apply absArrElems_ext
              intro e hcnt
              have hlive : elemRcOf eh' e > 0 := by
                have hslot := arrHeapElemRefsUpTo_ge_slot
                  (arrHeapUpdate (arrHeapUpdate st.arrHeap p (some { a with rc := a.rc - 1, repr := aRepr' }))
                    st.nextArrId (some { rc := 1, repr := newRepr, elems := a.elems.set idx v }))
                  (st.nextArrId + 1) st.nextArrId
                  { rc := 1, repr := newRepr, elems := a.elems.set idx v } e (Nat.lt_succ_self _)
                  (by simp [arrHeapUpdate])
                dsimp only at hslot
                have heq := hwf'.elemRcExact e
                unfold totalElemRefs at heq
                dsimp only at heq
                omega
              exact absElem_eq_of_survive hlive (hPres e)
            rw [h1, absArrElems_set st.elemHeap a.elems idx v veo hv]
        have hPresDup : ∀ e eo2, dupElems st.elemHeap a.elems e = some eo2 →
            ∃ eo1, st.elemHeap e = some eo1 ∧ eo2.payload = eo1.payload := by
          intro e eo2 h2
          cases h1 : st.elemHeap e with
          | none =>
            have hrc := elemRcOf_dupElems st.elemHeap a.elems (wellFormedOwned_allLive hwf ha) e
            have hpos2 := dupElems_preserves_rcPos st.elemHeap a.elems hwf.elemRcPos e eo2 h2
            have hcnt0 : listCount a.elems e = 0 := by
              match Nat.eq_zero_or_pos (listCount a.elems e) with
              | Or.inl h0 => exact h0
              | Or.inr hpos =>
                rcases wellFormedOwned_allLive hwf ha e hpos with ⟨eo, heo, _⟩
                rw [h1] at heo; cases heo
            simp [elemRcOf, h1, h2, hcnt0] at hrc; omega
          | some eo1 =>
            rcases dupElems_preserves_payload st.elemHeap a.elems e eo1 h1 with ⟨eo2', h2', hpay, _⟩
            rw [h2] at h2'; injection h2' with h2''; subst h2''
            exact ⟨eo1, rfl, hpay⟩
        have hPresExcept : ∀ e eo2, dupElemsExcept st.elemHeap a.elems idx e = some eo2 →
            ∃ eo1, st.elemHeap e = some eo1 ∧ eo2.payload = eo1.payload := by
          intro e eo2 h2
          cases h1 : st.elemHeap e with
          | none =>
            have hrc := elemRcOf_dupElemsExcept st.elemHeap a.elems idx (wellFormedOwned_allLive hwf ha) e
            have hpos2 := dupElemsExcept_preserves_rcPos st.elemHeap a.elems idx hwf.elemRcPos e eo2 h2
            have hcnt0 : listCountExcept a.elems idx e = 0 := by
              have hadd := listCountExcept_add a.elems idx e hidx
              have hc0 : listCount a.elems e = 0 := by
                match Nat.eq_zero_or_pos (listCount a.elems e) with
                | Or.inl h0 => exact h0
                | Or.inr hpos =>
                  rcases wellFormedOwned_allLive hwf ha e hpos with ⟨eo, heo, _⟩
                  rw [h1] at heo; cases heo
              omega
            simp [elemRcOf, h1, h2, hcnt0] at hrc; omega
          | some eo1 =>
            rcases dupElemsExcept_preserves_payload st.elemHeap a.elems idx e eo1 h1 with ⟨eo2', h2', hpay, _⟩
            rw [h2] at h2'; injection h2' with h2''; subst h2''
            exact ⟨eo1, rfl, hpay⟩
        cases hrepr : a.repr with
        | flat cap sc =>
          simp only [hrepr] at hwf2 ⊢
          by_cases hprom : a.elems.length > COW_PROMOTE_THRESHOLD ∧ sc = true
          · simp only [hprom.1, hprom.2, and_self, ite_true] at hwf2 ⊢
            apply hAbsSet (.flat cap true) .trie _ hwf2
            intro e eo2 h2
            rcases dropElem_preserves_payload h2 with ⟨eo1, h1, hp1⟩
            rcases hPresDup e eo1 h1 with ⟨eo0, h0, hp0⟩
            exact ⟨eo0, h0, hp1.trans hp0⟩
          · simp only [hprom, ite_false] at hwf2 ⊢
            exact hAbsSet _ _ _ hwf2 hPresExcept
        | trie =>
          simp only [hrepr] at hwf2 ⊢
          exact hAbsSet .trie .trie _ hwf2 hPresExcept
  · simp only [hidx, dite_false, ite_false] at hwf2 ⊢
    unfold dropArrPtr at hwf2 ⊢
    simp only [ha] at hwf2 ⊢
    by_cases hrc1 : a.rc ≤ 1
    · simp only [hrc1, ite_true] at hwf2 ⊢
      have hPres : ∀ e eo2, dropElem (dropElems st.elemHeap a.elems) v e = some eo2 →
          ∃ eo1, st.elemHeap e = some eo1 ∧ eo2.payload = eo1.payload := by
        intro e eo2 h2
        rcases dropElem_preserves_payload h2 with ⟨eo1, h1, hp1⟩
        rcases dropElems_preserves_payload st.elemHeap a.elems e eo1 h1 with ⟨eo0, h0, hp0⟩
        exact ⟨eo0, h0, hp1.trans hp0⟩
      refine ⟨?_, absElemEnv_congr hwf2 rfl hPres, trivial⟩
      apply absArrEnv_congr (st1 := st) hwf2 rfl
      · intro q hq
        have hrc' := hwf2.arrRcExact q
        dsimp only at hrc'
        by_cases hqp : q = p
        · subst q; simp [arrRcOf, arrHeapUpdate] at hrc'; omega
        · cases haq : st.arrHeap q with
          | none => simp [arrRcOf, arrHeapUpdate, hqp, haq] at hrc'; omega
          | some aq => exact ⟨aq, aq, rfl, by simp [arrHeapUpdate, hqp, haq], rfl⟩
      · exact hPres
    · simp only [hrc1, ite_false] at hwf2 ⊢
      have hPres : ∀ e eo2, dropElem st.elemHeap v e = some eo2 →
          ∃ eo1, st.elemHeap e = some eo1 ∧ eo2.payload = eo1.payload :=
        fun _ _ h2 => dropElem_preserves_payload h2
      refine ⟨?_, absElemEnv_congr hwf2 rfl hPres, trivial⟩
      apply absArrEnv_congr (st1 := st) hwf2 rfl
      · intro q hq
        have hrc' := hwf2.arrRcExact q
        dsimp only at hrc'
        by_cases hqp : q = p
        · subst q; exact ⟨a, { a with rc := a.rc - 1 }, ha, by simp [arrHeapUpdate], rfl⟩
        · cases haq : st.arrHeap q with
          | none => simp [arrRcOf, arrHeapUpdate, hqp, haq] at hrc'; omega
          | some aq => exact ⟨aq, aq, rfl, by simp [arrHeapUpdate, hqp, haq], rfl⟩
      · exact hPres

/-- Main Observational Purity / Refinement Theorem:
    Every single concrete Perceus flat-array COW instruction refines the pure persistent
    functional array semantics exactly. -/
theorem step_refines_pure {st : MachineState} (hwf : WellFormed st) (ins : Instr) :
    absState (step st ins) = pureStep (absState st) ins := by
  cases ins with
  | allocElem payload dst =>
    dsimp only [step, pureStep]
    unfold opAllocElem
    have hlen : (absState st).elems.length = st.elemEnv.length := absEnv_length _ _
    rw [hlen]
    by_cases hdst : dst < st.elemEnv.length
    · simp only [hdst, ite_true]
      have hwf1 := clearElemSlot_wellFormed hwf dst
      have hAbs1 := clearElemSlot_absState hwf dst
      simp only [hdst, ite_true] at hAbs1
      generalize hst1 : clearElemSlot st dst = st1 at hwf1 hAbs1 ⊢
      unfold absState at hAbs1 ⊢
      injection hAbs1 with hArr1 hElem1
      congr 1
      · rw [← hArr1]
        apply absEnv_ext
        intro p hp
        dsimp only at hp
        have hrc := hwf1.arrRcExact p
        cases hap : st1.arrHeap p with
        | none => simp [arrRcOf, hap, optEq] at hrc; omega
        | some ap =>
          simp only [absArr, hap]
          congr 1
          apply absArrElems_ext
          intro e hcnt
          rcases wellFormedOwned_allLive hwf1 hap e hcnt with ⟨eo, heo, _⟩
          have helt := wellFormedOwned_elem_lt hwf1 heo
          have hne : e ≠ st1.nextElemId := by omega
          simp [absElem, elemHeapUpdate, hne]
      · rw [absEnv_slotSet]
        have hExt : absEnv (absElem (elemHeapUpdate st1.elemHeap st1.nextElemId (some { rc := 1, payload := payload }))) st1.elemEnv =
                    absEnv (absElem st1.elemHeap) st1.elemEnv := by
          apply absEnv_ext
          intro e he
          have hrc := hwf1.elemRcExact e
          unfold totalElemRefs at hrc
          cases heo : st1.elemHeap e with
          | none => simp [elemRcOf, heo, optEq] at hrc; omega
          | some eo =>
            have helt := wellFormedOwned_elem_lt hwf1 heo
            have hne : e ≠ st1.nextElemId := by omega
            simp [absElem, elemHeapUpdate, hne]
        rw [hExt, hElem1, slotSet_slotSet_self]
        simp [absElem, elemHeapUpdate]
    · simp only [hdst, ite_false]
  | dupElem src dst =>
    dsimp only [step, pureStep]
    unfold opDupElem
    have hlen : (absState st).elems.length = st.elemEnv.length := absEnv_length _ _
    rw [hlen]
    by_cases hbounds : src < st.elemEnv.length ∧ dst < st.elemEnv.length
    · simp only [hbounds.1, hbounds.2, and_self, ite_true]
      rw [show slotGet (absState st).elems src =
            match slotGet st.elemEnv src with | some e => absElem st.elemHeap e | none => none
          from slotGet_absEnv _ _ _]
      cases hget : slotGet st.elemEnv src with
      | none =>
        have hAbs := clearElemSlot_absState hwf dst
        simp only [hbounds.2, ite_true] at hAbs
        exact hAbs
      | some e =>
        dsimp only
        rcases wellFormed_no_elem_root_uaf hwf hget with ⟨eo, heo, hge⟩
        have hlive : ∃ eo, st.elemHeap e = some eo ∧ eo.rc > 0 := ⟨eo, heo, by omega⟩
        have hwf1 : WellFormedOwned { st with elemHeap := dupElem st.elemHeap e } none (some e) := by
          refine ⟨hwf.arrFresh, dupElem_preserves_fresh hwf.elemFresh,
            hwf.arrRcPos, dupElem_preserves_rcPos hwf.elemRcPos, hwf.arrRcExact, ?_, hwf.flatCapValid⟩
          intro q
          dsimp only
          rw [elemRcOf_dupElem hlive]
          have heq := hwf.elemRcExact q
          unfold totalElemRefs at heq ⊢
          dsimp only
          rw [optEq_none] at heq
          by_cases heq' : e = q
          · subst q; rw [optEq_self]; simp only [ite_true]; omega
          · rw [optEq_ne heq']; simp only [heq', ite_false]; omega
        have hPres1 : ∀ q eo', dupElem st.elemHeap e q = some eo' →
            ∃ eo0, st.elemHeap q = some eo0 ∧ eo'.payload = eo0.payload := by
          intro q eo' hq'
          cases hq0 : st.elemHeap q with
          | none =>
            have hrc := elemRcOf_dupElem (e := q) hlive
            have hpos := dupElem_preserves_rcPos hwf.elemRcPos q eo' hq'
            by_cases heq : e = q
            · subst q; rw [heo] at hq0; cases hq0
            · simp [elemRcOf, hq0, hq', heq] at hrc; omega
          | some eo0 =>
            rcases dupElem_preserves_payload (x := e) hq0 with ⟨eo1, h1, hp, _⟩
            rw [hq'] at h1; injection h1 with h1'; subst h1'
            exact ⟨eo0, rfl, hp⟩
        have hAbs1 : absState { st with elemHeap := dupElem st.elemHeap e } = absState st := by
          unfold absState
          congr 1
          · apply absArrEnv_congr (st1 := st) hwf1 rfl
            · intro p hp
              have hrc := hwf.arrRcExact p
              cases hap : st.arrHeap p with
              | none => simp [arrRcOf, hap] at hrc; omega
              | some ap => exact ⟨ap, ap, rfl, rfl, rfl⟩
            · exact hPres1
          · exact absElemEnv_congr hwf1 rfl hPres1
        have hAbs2 := clearElemSlot_absState hwf1 dst
        simp only [hbounds.2, ite_true, hAbs1] at hAbs2
        have hwf2 := clearElemSlot_wellFormed hwf1 dst
        have hElem2 : absElem (clearElemSlot { st with elemHeap := dupElem st.elemHeap e } dst).elemHeap e =
                      absElem st.elemHeap e := by
          have hlive2 : elemRcOf (clearElemSlot { st with elemHeap := dupElem st.elemHeap e } dst).elemHeap e > 0 := by
            have hrc := hwf2.elemRcExact e
            rw [optEq_self] at hrc
            omega
          have hPres2 : ∀ eo2, (clearElemSlot { st with elemHeap := dupElem st.elemHeap e } dst).elemHeap e = some eo2 →
              ∃ eo0, st.elemHeap e = some eo0 ∧ eo2.payload = eo0.payload := by
            intro eo2 h2
            unfold clearElemSlot at h2
            simp only [hbounds.2, ite_true] at h2
            cases hgd : slotGet st.elemEnv dst with
            | none => rw [hgd] at h2; exact hPres1 e eo2 h2
            | some ed =>
              rw [hgd] at h2
              rcases dropElem_preserves_payload h2 with ⟨eo1, h1, hp1⟩
              rcases hPres1 e eo1 h1 with ⟨eo0, h0, hp0⟩
              exact ⟨eo0, h0, hp1.trans hp0⟩
          exact absElem_eq_of_survive hlive2 hPres2
        generalize hst2 : clearElemSlot { st with elemHeap := dupElem st.elemHeap e } dst = st2 at hAbs2 hElem2 ⊢
        unfold absState at hAbs2 ⊢
        injection hAbs2 with hArr2 hEl2
        congr 1
        · rw [absEnv_slotSet, hEl2, slotSet_slotSet_self]; dsimp only; rw [hElem2]
    · simp only [hbounds, ite_false]
  | dropElem slot =>
    dsimp only [step, pureStep]
    have hlen : (absState st).elems.length = st.elemEnv.length := absEnv_length _ _
    rw [hlen]
    exact clearElemSlot_absState hwf slot
  | allocArr dst =>
    dsimp only [step, pureStep]
    unfold opAllocArr
    have hlen : (absState st).arrs.length = st.arrEnv.length := absEnv_length _ _
    rw [hlen]
    by_cases hdst : dst < st.arrEnv.length
    · simp only [hdst, ite_true]
      have hwf1 := clearArrSlot_wellFormed hwf dst
      have hAbs1 := clearArrSlot_absState hwf dst
      simp only [hdst, ite_true] at hAbs1
      generalize hst1 : clearArrSlot st dst = st1 at hwf1 hAbs1 ⊢
      unfold absState at hAbs1 ⊢
      injection hAbs1 with hArr1 hElem1
      congr 1
      rw [absEnv_slotSet]
      have hExt : absEnv (absArr
          { st1 with
            arrHeap := arrHeapUpdate st1.arrHeap st1.nextArrId (some { rc := 1, repr := .flat 4 false, elems := [] })
            arrEnv := slotSet st1.arrEnv dst (some st1.nextArrId)
            nextArrId := st1.nextArrId + 1 }) st1.arrEnv = absEnv (absArr st1) st1.arrEnv := by
        apply absEnv_ext
        intro p hp
        have hrc := hwf1.arrRcExact p
        cases hap : st1.arrHeap p with
        | none => simp [arrRcOf, hap, optEq] at hrc; omega
        | some ap =>
          have hplt := wellFormedOwned_arr_lt hwf1 hap
          have hne : p ≠ st1.nextArrId := by omega
          simp [absArr, arrHeapUpdate, hne]
      rw [hExt, hArr1, slotSet_slotSet_self]
      simp [absArr, arrHeapUpdate, absArrElems]
    · simp only [hdst, ite_false]
  | dupArr src dst =>
    dsimp only [step, pureStep]
    unfold opDupArr
    have hlen : (absState st).arrs.length = st.arrEnv.length := absEnv_length _ _
    rw [hlen]
    by_cases hbounds : src < st.arrEnv.length ∧ dst < st.arrEnv.length
    · simp only [hbounds.1, hbounds.2, and_self, ite_true]
      rw [show slotGet (absState st).arrs src =
            match slotGet st.arrEnv src with | some p => absArr st p | none => none
          from slotGet_absEnv _ _ _]
      cases hget : slotGet st.arrEnv src with
      | none =>
        have hAbs := clearArrSlot_absState hwf dst
        simp only [hbounds.2, ite_true] at hAbs
        exact hAbs
      | some p =>
        dsimp only
        rcases wellFormed_no_arr_uaf hwf hget with ⟨a, ha, hge⟩
        simp only [ha]
        have hplt := wellFormedOwned_arr_lt hwf ha
        have hwf1 : WellFormedOwned
            { st with arrHeap := arrHeapUpdate st.arrHeap p (some { a with rc := a.rc + 1 }) }
            (some p) none := by
          refine ⟨?_, hwf.elemFresh, ?_, hwf.elemRcPos, ?_, ?_, ?_⟩
          · intro q hq; dsimp only at hq ⊢; have hne : q ≠ p := by omega
            simp [arrHeapUpdate, hne, hwf.arrFresh q hq]
          · intro q obj hq; dsimp only at hq
            by_cases hqp : q = p
            · subst q; simp [arrHeapUpdate] at hq; subst hq; dsimp only; omega
            · simp [arrHeapUpdate, hqp] at hq; exact hwf.arrRcPos q obj hq
          · intro q; dsimp only; have hrc := hwf.arrRcExact q; rw [optEq_none] at hrc
            by_cases hqp : q = p
            · subst q; simp [arrRcOf, arrHeapUpdate, ha, optEq_self] at hrc ⊢; omega
            · have hne : p ≠ q := fun h => hqp h.symm
              simp [arrRcOf, arrHeapUpdate, hqp, optEq_ne hne] at hrc ⊢; exact hrc
          · intro e
            have hup := arrHeapElemRefsUpTo_update_lt st.arrHeap st.nextArrId p
              (some { a with rc := a.rc + 1 }) e hplt
            simp only [ha] at hup
            have heq := hwf.elemRcExact e; unfold totalElemRefs at heq ⊢; dsimp only; omega
          · intro q obj cap sc hq hrepr; dsimp only at hq
            by_cases hqp : q = p
            · subst q; simp [arrHeapUpdate] at hq; subst hq; exact hwf.flatCapValid p a cap sc ha hrepr
            · simp [arrHeapUpdate, hqp] at hq; exact hwf.flatCapValid q obj cap sc hq hrepr
        have hAbs1 : absState { st with arrHeap := arrHeapUpdate st.arrHeap p (some { a with rc := a.rc + 1 }) } =
                     absState st := by
          unfold absState; congr 1
          apply absArrEnv_congr (st1 := st) hwf1 rfl
          · intro q hq
            by_cases hqp : q = p
            · subst q; exact ⟨a, { a with rc := a.rc + 1 }, ha, by simp [arrHeapUpdate], rfl⟩
            · have hrc := hwf.arrRcExact q
              cases haq : st.arrHeap q with
              | none => simp [arrRcOf, haq] at hrc; omega
              | some aq => exact ⟨aq, aq, rfl, by simp [arrHeapUpdate, hqp, haq], rfl⟩
          · intro e eo2 h2; exact ⟨eo2, h2, rfl⟩
        have hAbs2 := clearArrSlot_absState hwf1 dst
        simp only [hbounds.2, ite_true, hAbs1] at hAbs2
        have hwf2 := clearArrSlot_wellFormed hwf1 dst
        have hArrP2 : absArr (clearArrSlot { st with arrHeap := arrHeapUpdate st.arrHeap p (some { a with rc := a.rc + 1 }) } dst) p =
                      absArr st p := by
          have hst1_p : (clearArrSlot { st with arrHeap := arrHeapUpdate st.arrHeap p (some { a with rc := a.rc + 1 }) } dst).arrHeap p =
              some { a with rc := a.rc + 1 } ∨
              (clearArrSlot { st with arrHeap := arrHeapUpdate st.arrHeap p (some { a with rc := a.rc + 1 }) } dst).arrHeap p =
              some { a with rc := a.rc } := by
            unfold clearArrSlot
            simp only [hbounds.2, ite_true]
            cases slotGet st.arrEnv dst with
            | none => exact Or.inl (by simp [arrHeapUpdate])
            | some q =>
              dsimp only; unfold dropArrPtr
              by_cases hqp : q = p
              · subst q
                simp only [arrHeapUpdate, ite_true]
                have hgt : ¬(a.rc + 1 ≤ 1) := by omega
                simp only [hgt, ite_false]
                exact Or.inr (by simp [arrHeapUpdate])
              · simp only [arrHeapUpdate, hqp, ite_false]
                cases st.arrHeap q with
                | none => exact Or.inl (by simp [arrHeapUpdate])
                | some aq =>
                  dsimp only
                  split
                  · exact Or.inl (by simp [arrHeapUpdate, show p ≠ q from fun h => hqp h.symm])
                  · exact Or.inl (by simp [arrHeapUpdate, show p ≠ q from fun h => hqp h.symm])
          have hPres2 : ∀ e eo2, (clearArrSlot { st with arrHeap := arrHeapUpdate st.arrHeap p (some { a with rc := a.rc + 1 }) } dst).elemHeap e = some eo2 →
              ∃ eo1, st.elemHeap e = some eo1 ∧ eo2.payload = eo1.payload := by
            intro e eo2 h2
            unfold clearArrSlot at h2
            simp only [hbounds.2, ite_true] at h2
            cases hgd : slotGet st.arrEnv dst with
            | none => rw [hgd] at h2; exact ⟨eo2, h2, rfl⟩
            | some q =>
              rw [hgd] at h2; dsimp only at h2; unfold dropArrPtr at h2; dsimp only at h2
              cases hq : arrHeapUpdate st.arrHeap p (some { a with rc := a.rc + 1 }) q with
              | none => rw [hq] at h2; exact ⟨eo2, h2, rfl⟩
              | some aq =>
                rw [hq] at h2; dsimp only at h2
                split at h2
                · exact dropElems_preserves_payload st.elemHeap aq.elems e eo2 h2
                · exact ⟨eo2, h2, rfl⟩
          rcases hst1_p with hp2 | hp2
          · simp only [absArr, ha, hp2]; congr 1
            apply absArrElems_ext; intro e hcnt
            have hlive : elemRcOf (clearArrSlot { st with arrHeap := arrHeapUpdate st.arrHeap p (some { a with rc := a.rc + 1 }) } dst).elemHeap e > 0 := by
              have hlt := wellFormedOwned_arr_lt hwf2 hp2
              have hslot := arrHeapElemRefsUpTo_ge_slot _ _ p _ e hlt hp2
              dsimp only at hslot
              have heq := hwf2.elemRcExact e; unfold totalElemRefs at heq; omega
            exact absElem_eq_of_survive hlive (hPres2 e)
          · simp only [absArr, ha, hp2]; congr 1
            apply absArrElems_ext; intro e hcnt
            have hlive : elemRcOf (clearArrSlot { st with arrHeap := arrHeapUpdate st.arrHeap p (some { a with rc := a.rc + 1 }) } dst).elemHeap e > 0 := by
              have hlt := wellFormedOwned_arr_lt hwf2 hp2
              have hslot := arrHeapElemRefsUpTo_ge_slot _ _ p _ e hlt hp2
              have heq := hwf2.elemRcExact e; unfold totalElemRefs at heq; omega
            exact absElem_eq_of_survive hlive (hPres2 e)
        generalize hst2 : clearArrSlot { st with arrHeap := arrHeapUpdate st.arrHeap p (some { a with rc := a.rc + 1 }) } dst = st2 at hAbs2 hArrP2 ⊢
        unfold absState at hAbs2 ⊢
        injection hAbs2 with hArr2 hEl2
        congr 1
        have hA : absArr { st2 with arrEnv := slotSet st2.arrEnv dst (some p) } = absArr st2 := rfl
        rw [hA, absEnv_slotSet, hArr2, slotSet_slotSet_self]; dsimp only; rw [hArrP2]
    · simp only [hbounds, ite_false]
  | dropArr slot =>
    dsimp only [step, pureStep]
    have hlen : (absState st).arrs.length = st.arrEnv.length := absEnv_length _ _
    rw [hlen]
    exact clearArrSlot_absState hwf slot
  | push arrSlot valSlot dstSlot =>
    dsimp only [step, pureStep]
    unfold opPush
    have hlenA : (absState st).arrs.length = st.arrEnv.length := absEnv_length _ _
    have hlenE : (absState st).elems.length = st.elemEnv.length := absEnv_length _ _
    rw [hlenA, hlenE]
    by_cases hbounds : arrSlot < st.arrEnv.length ∧ valSlot < st.elemEnv.length ∧ dstSlot < st.arrEnv.length
    · simp only [hbounds.1, hbounds.2.1, hbounds.2.2, and_self, ite_true]
      rw [show slotGet (absState st).arrs arrSlot =
            match slotGet st.arrEnv arrSlot with | some p => absArr st p | none => none
          from slotGet_absEnv _ _ _]
      rw [show slotGet (absState st).elems valSlot =
            match slotGet st.elemEnv valSlot with | some e => absElem st.elemHeap e | none => none
          from slotGet_absEnv _ _ _]
      cases hga : slotGet st.arrEnv arrSlot with
      | none => rfl
      | some p =>
        cases hge : slotGet st.elemEnv valSlot with
        | none => simp
        | some v =>
          dsimp only
          rcases wellFormed_no_arr_uaf hwf hga with ⟨a, ha, _⟩
          rcases wellFormed_no_elem_root_uaf hwf hge with ⟨veo, hv, _⟩
          simp only [absArr, absElem, ha, hv]
          let st1 : MachineState := { st with arrEnv := slotSet st.arrEnv arrSlot none,
                                              elemEnv := slotSet st.elemEnv valSlot none }
          have hwf1 : WellFormedOwned st1 (some p) (some v) := by
            refine ⟨hwf.arrFresh, hwf.elemFresh, hwf.arrRcPos, hwf.elemRcPos, ?_, ?_, hwf.flatCapValid⟩
            · intro q; dsimp only [st1]
              have hr := rootRefs_slotSet st.arrEnv arrSlot none q hbounds.1
              rw [hga, optEq_none] at hr
              have hrc := hwf.arrRcExact q; rw [optEq_none] at hrc; omega
            · intro e; dsimp only [st1]
              have hr := rootRefs_slotSet st.elemEnv valSlot none e hbounds.2.1
              rw [hge, optEq_none] at hr
              have heq := hwf.elemRcExact e; unfold totalElemRefs at heq ⊢; dsimp only
              rw [optEq_none] at heq; omega
          have hwf2 := corePush_wellFormed hwf1
          have hAbs2 := corePush_abs hwf1 ha hv
          have hlen2 : dstSlot < (corePush st1 p v).1.arrEnv.length := by
            rw [corePush_arrEnv]; simp [st1, slotSet_length, hbounds.2.2]
          have hAbs3 := clearArrSlot_absState hwf2 dstSlot
          simp only [hlen2, ite_true] at hAbs3
          have hwf3 := clearArrSlot_wellFormed hwf2 dstSlot
          -- Result pointer survives `clearArrSlot` because `ownedArr = resOpt`!
          have hResPres :
              (match (corePush st1 p v).2 with
               | some r => absArr (clearArrSlot (corePush st1 p v).1 dstSlot) r
               | none => none) =
              some (absArrElems st.elemHeap a.elems ++ [veo.payload]) := by
            rcases hAbs2 with ⟨_, _, hres2⟩
            cases hro : (corePush st1 p v).2 with
            | none => rw [hro] at hres2; cases hres2
            | some r =>
              rw [hro] at hres2 hwf2 hwf3
              have hrc2 := hwf2.arrRcExact r
              rw [optEq_self] at hrc2
              cases hr2 : (corePush st1 p v).1.arrHeap r with
              | none => simp [arrRcOf, hr2] at hrc2
              | some ar =>
                have hPres3 : ∀ e eo3, (clearArrSlot (corePush st1 p v).1 dstSlot).elemHeap e = some eo3 →
                    ∃ eo2, (corePush st1 p v).1.elemHeap e = some eo2 ∧ eo3.payload = eo2.payload := by
                  intro e eo3 h3
                  unfold clearArrSlot at h3; simp only [hlen2, ite_true] at h3
                  cases hgd : slotGet (corePush st1 p v).1.arrEnv dstSlot with
                  | none => rw [hgd] at h3; exact ⟨eo3, h3, rfl⟩
                  | some q =>
                    rw [hgd] at h3; dsimp only at h3; unfold dropArrPtr at h3
                    cases hq : (corePush st1 p v).1.arrHeap q with
                    | none => rw [hq] at h3; exact ⟨eo3, h3, rfl⟩
                    | some aq =>
                      rw [hq] at h3; dsimp only at h3
                      split at h3
                      · exact dropElems_preserves_payload _ aq.elems e eo3 h3
                      · exact ⟨eo3, h3, rfl⟩
                have hr3 : ∃ ar3, (clearArrSlot (corePush st1 p v).1 dstSlot).arrHeap r = some ar3 ∧ ar3.elems = ar.elems := by
                  unfold clearArrSlot; simp only [hlen2, ite_true]
                  cases hgd : slotGet (corePush st1 p v).1.arrEnv dstSlot with
                  | none => exact ⟨ar, hr2, rfl⟩
                  | some q =>
                    dsimp only; unfold dropArrPtr
                    by_cases hqr : q = r
                    · subst q
                      have hge := rootRefs_ge_optEq (corePush st1 p v).1.arrEnv dstSlot r
                      rw [hgd, optEq_self] at hge
                      simp [arrRcOf, hr2] at hrc2
                      have hgt : ¬(ar.rc ≤ 1) := by omega
                      simp only [hr2, hgt, ite_false]
                      exact ⟨{ ar with rc := ar.rc - 1 }, by simp [arrHeapUpdate], rfl⟩
                    · cases hq : (corePush st1 p v).1.arrHeap q with
                      | none => exact ⟨ar, hr2, rfl⟩
                      | some aq =>
                        dsimp only
                        split
                        · exact ⟨ar, by simp [arrHeapUpdate, show r ≠ q from fun h => hqr h.symm, hr2], rfl⟩
                        · exact ⟨ar, by simp [arrHeapUpdate, show r ≠ q from fun h => hqr h.symm, hr2], rfl⟩
                rcases hr3 with ⟨ar3, har3, helems3⟩
                rw [← hres2]
                simp only [absArr, hr2, har3, helems3]
                congr 1
                apply absArrElems_ext
                intro e hcnt
                have hlive : elemRcOf (clearArrSlot (corePush st1 p v).1 dstSlot).elemHeap e > 0 := by
                  have hlt := wellFormedOwned_arr_lt hwf3 har3
                  have hslot := arrHeapElemRefsUpTo_ge_slot _ _ r ar3 e hlt har3
                  rw [helems3] at hslot
                  have heq := hwf3.elemRcExact e; unfold totalElemRefs at heq; omega
                exact absElem_eq_of_survive hlive (hPres3 e)
          rcases hAbs2 with ⟨hArr2, hElem2, _⟩
          generalize hst3 : clearArrSlot (corePush st1 p v).1 dstSlot = st3 at hAbs3 hResPres ⊢
          unfold absState at hAbs3 ⊢
          injection hAbs3 with hArr3 hElem3
          congr 1
          · have hA : absArr { st3 with arrEnv := slotSet st3.arrEnv dstSlot (corePush st1 p v).2 } = absArr st3 := rfl
            rw [hA, absEnv_slotSet, hArr3, slotSet_slotSet_self]
            dsimp only
            rw [hArr2, absEnv_slotSet, hResPres]; rfl
          · rw [hElem3]; dsimp only; rw [hElem2, absEnv_slotSet]
    · simp only [hbounds, ite_false]
  | set arrSlot idx valSlot dstSlot =>
    dsimp only [step, pureStep]
    unfold opSet
    have hlenA : (absState st).arrs.length = st.arrEnv.length := absEnv_length _ _
    have hlenE : (absState st).elems.length = st.elemEnv.length := absEnv_length _ _
    rw [hlenA, hlenE]
    by_cases hbounds : arrSlot < st.arrEnv.length ∧ valSlot < st.elemEnv.length ∧ dstSlot < st.arrEnv.length
    · simp only [hbounds.1, hbounds.2.1, hbounds.2.2, and_self, ite_true]
      rw [show slotGet (absState st).arrs arrSlot =
            match slotGet st.arrEnv arrSlot with | some p => absArr st p | none => none
          from slotGet_absEnv _ _ _]
      rw [show slotGet (absState st).elems valSlot =
            match slotGet st.elemEnv valSlot with | some e => absElem st.elemHeap e | none => none
          from slotGet_absEnv _ _ _]
      cases hga : slotGet st.arrEnv arrSlot with
      | none => rfl
      | some p =>
        cases hge : slotGet st.elemEnv valSlot with
        | none => simp
        | some v =>
          dsimp only
          rcases wellFormed_no_arr_uaf hwf hga with ⟨a, ha, _⟩
          rcases wellFormed_no_elem_root_uaf hwf hge with ⟨veo, hv, _⟩
          simp only [absArr, absElem, ha, hv, absArrElems_length]
          let st1 : MachineState := { st with arrEnv := slotSet st.arrEnv arrSlot none,
                                              elemEnv := slotSet st.elemEnv valSlot none }
          have hwf1 : WellFormedOwned st1 (some p) (some v) := by
            refine ⟨hwf.arrFresh, hwf.elemFresh, hwf.arrRcPos, hwf.elemRcPos, ?_, ?_, hwf.flatCapValid⟩
            · intro q; dsimp only [st1]
              have hr := rootRefs_slotSet st.arrEnv arrSlot none q hbounds.1
              rw [hga, optEq_none] at hr
              have hrc := hwf.arrRcExact q; rw [optEq_none] at hrc; omega
            · intro e; dsimp only [st1]
              have hr := rootRefs_slotSet st.elemEnv valSlot none e hbounds.2.1
              rw [hge, optEq_none] at hr
              have heq := hwf.elemRcExact e; unfold totalElemRefs at heq ⊢; dsimp only
              rw [optEq_none] at heq; omega
          have hwf2 := coreSet_wellFormed (idx := idx) hwf1
          have hAbs2 := coreSet_abs (idx := idx) hwf1 ha hv
          have hlen2 : dstSlot < (coreSet st1 p idx v).1.arrEnv.length := by
            rw [coreSet_arrEnv]; simp [st1, slotSet_length, hbounds.2.2]
          have hAbs3 := clearArrSlot_absState hwf2 dstSlot
          simp only [hlen2, ite_true] at hAbs3
          have hwf3 := clearArrSlot_wellFormed hwf2 dstSlot
          have hResPres :
              (match (coreSet st1 p idx v).2 with
               | some r => absArr (clearArrSlot (coreSet st1 p idx v).1 dstSlot) r
               | none => none) =
              if idx < a.elems.length then
                some ((absArrElems st.elemHeap a.elems).set idx veo.payload)
              else none := by
            rcases hAbs2 with ⟨_, _, hres2⟩
            cases hro : (coreSet st1 p idx v).2 with
            | none => rw [hro] at hres2; exact hres2
            | some r =>
              rw [hro] at hres2 hwf2 hwf3
              have hrc2 := hwf2.arrRcExact r
              rw [optEq_self] at hrc2
              cases hr2 : (coreSet st1 p idx v).1.arrHeap r with
              | none => simp [arrRcOf, hr2] at hrc2
              | some ar =>
                have hPres3 : ∀ e eo3, (clearArrSlot (coreSet st1 p idx v).1 dstSlot).elemHeap e = some eo3 →
                    ∃ eo2, (coreSet st1 p idx v).1.elemHeap e = some eo2 ∧ eo3.payload = eo2.payload := by
                  intro e eo3 h3
                  unfold clearArrSlot at h3; simp only [hlen2, ite_true] at h3
                  cases hgd : slotGet (coreSet st1 p idx v).1.arrEnv dstSlot with
                  | none => rw [hgd] at h3; exact ⟨eo3, h3, rfl⟩
                  | some q =>
                    rw [hgd] at h3; dsimp only at h3; unfold dropArrPtr at h3
                    cases hq : (coreSet st1 p idx v).1.arrHeap q with
                    | none => rw [hq] at h3; exact ⟨eo3, h3, rfl⟩
                    | some aq =>
                      rw [hq] at h3; dsimp only at h3
                      split at h3
                      · exact dropElems_preserves_payload _ aq.elems e eo3 h3
                      · exact ⟨eo3, h3, rfl⟩
                have hr3 : ∃ ar3, (clearArrSlot (coreSet st1 p idx v).1 dstSlot).arrHeap r = some ar3 ∧ ar3.elems = ar.elems := by
                  unfold clearArrSlot; simp only [hlen2, ite_true]
                  cases hgd : slotGet (coreSet st1 p idx v).1.arrEnv dstSlot with
                  | none => exact ⟨ar, hr2, rfl⟩
                  | some q =>
                    dsimp only; unfold dropArrPtr
                    by_cases hqr : q = r
                    · subst q
                      have hge := rootRefs_ge_optEq (coreSet st1 p idx v).1.arrEnv dstSlot r
                      rw [hgd, optEq_self] at hge
                      simp [arrRcOf, hr2] at hrc2
                      have hgt : ¬(ar.rc ≤ 1) := by omega
                      simp only [hr2, hgt, ite_false]
                      exact ⟨{ ar with rc := ar.rc - 1 }, by simp [arrHeapUpdate], rfl⟩
                    · cases hq : (coreSet st1 p idx v).1.arrHeap q with
                      | none => exact ⟨ar, hr2, rfl⟩
                      | some aq =>
                        dsimp only
                        split
                        · exact ⟨ar, by simp [arrHeapUpdate, show r ≠ q from fun h => hqr h.symm, hr2], rfl⟩
                        · exact ⟨ar, by simp [arrHeapUpdate, show r ≠ q from fun h => hqr h.symm, hr2], rfl⟩
                rcases hr3 with ⟨ar3, har3, helems3⟩
                rw [← hres2]
                simp only [absArr, hr2, har3, helems3]
                congr 1
                apply absArrElems_ext
                intro e hcnt
                have hlive : elemRcOf (clearArrSlot (coreSet st1 p idx v).1 dstSlot).elemHeap e > 0 := by
                  have hlt := wellFormedOwned_arr_lt hwf3 har3
                  have hslot := arrHeapElemRefsUpTo_ge_slot _ _ r ar3 e hlt har3
                  rw [helems3] at hslot
                  have heq := hwf3.elemRcExact e; unfold totalElemRefs at heq; omega
                exact absElem_eq_of_survive hlive (hPres3 e)
          rcases hAbs2 with ⟨hArr2, hElem2, _⟩
          generalize hst3 : clearArrSlot (coreSet st1 p idx v).1 dstSlot = st3 at hAbs3 hResPres ⊢
          unfold absState at hAbs3 ⊢
          injection hAbs3 with hArr3 hElem3
          congr 1
          · have hA : absArr { st3 with arrEnv := slotSet st3.arrEnv dstSlot (coreSet st1 p idx v).2 } = absArr st3 := rfl
            rw [hA, absEnv_slotSet, hArr3, slotSet_slotSet_self]
            dsimp only
            rw [hArr2, absEnv_slotSet, hResPres]; rfl
          · rw [hElem3]; dsimp only; rw [hElem2, absEnv_slotSet]
    · simp only [hbounds, ite_false]

/-- Multi-step Observational Purity / Refinement Theorem over arbitrary programs. -/
theorem exec_refines_pure {st : MachineState} (hwf : WellFormed st) (prog : List Instr) :
    absState (exec st prog) = pureExec (absState st) prog := by
  induction prog generalizing st with
  | nil => rfl
  | cons ins rest ih =>
    change absState (exec (step st ins) rest) = pureExec (pureStep (absState st) ins) rest
    rw [ih (step_preserves_wellFormed hwf ins), step_refines_pure hwf ins]

/-- Observational Non-Interference for `set`: any array slot `y ≠ arrSlot ∧ y ≠ dstSlot`
    retains its exact observable `List Int` contents regardless of whether `set` ran in-place
    (`rc == 1`), cloned (`rc > 1`), or promoted to trie (`len > 512`). -/
theorem opSet_preserves_other_arr_slot {st : MachineState} (hwf : WellFormed st)
    {arrSlot idx valSlot dstSlot y : Nat}
    (hya : y ≠ arrSlot) (hyd : y ≠ dstSlot) :
    slotGet (absState (step st (.set arrSlot idx valSlot dstSlot))).arrs y =
      slotGet (absState st).arrs y := by
  rw [step_refines_pure hwf]
  dsimp only [pureStep]
  split
  · cases slotGet (absState st).arrs arrSlot with
    | none => rfl
    | some xs =>
      cases slotGet (absState st).elems valSlot with
      | none => rfl
      | some v =>
        dsimp only
        rw [slotGet_slotSet_ne _ dstSlot y _ hyd, slotGet_slotSet_ne _ arrSlot y _ hya]
  · rfl

/-- Observational Non-Interference for `push`: any array slot `y ≠ arrSlot ∧ y ≠ dstSlot`
    retains its exact observable `List Int` contents regardless of whether `push` ran in-place
    (`rc == 1`), cloned (`rc > 1`), or promoted to trie (`len > 512`). -/
theorem opPush_preserves_other_arr_slot {st : MachineState} (hwf : WellFormed st)
    {arrSlot valSlot dstSlot y : Nat}
    (hya : y ≠ arrSlot) (hyd : y ≠ dstSlot) :
    slotGet (absState (step st (.push arrSlot valSlot dstSlot))).arrs y =
      slotGet (absState st).arrs y := by
  rw [step_refines_pure hwf]
  dsimp only [pureStep]
  split
  · cases slotGet (absState st).arrs arrSlot with
    | none => rfl
    | some xs =>
      cases slotGet (absState st).elems valSlot with
      | none => rfl
      | some v =>
        dsimp only
        rw [slotGet_slotSet_ne _ dstSlot y _ hyd, slotGet_slotSet_ne _ arrSlot y _ hya]
  · rfl

/-! ============================================================================
    Part 5: Exact Structural & Element-RC Guarantees (`rt_shim.c` Invariants)
    ============================================================================ -/

/-- Unique `rc == 1` in-place `set` (`rt_shim.c:2563-2570`, `2688-2695`):
    mutates at the exact same address `p` with ZERO new array allocation, preserves `rc = 1`
    and `repr`, and decrements ONLY `old = a.elems[idx]` by 1. -/
theorem rc1_set_inplace_zero_alloc {st : MachineState} {p idx v : Nat} {a : ArrObj}
    (hwf : WellFormedOwned st (some p) (some v))
    (ha : st.arrHeap p = some a) (hrc1 : a.rc = 1)
    (hidx : idx < a.elems.length) (hne : a.elems[idx] ≠ v) :
    let (st', resOpt) := coreSet st p idx v
    resOpt = some p ∧
    st'.nextArrId = st.nextArrId ∧
    st'.arrHeap p = some { a with rc := 1, elems := a.elems.set idx v } ∧
    ∀ e, elemRcOf st'.elemHeap e = elemRcOf st.elemHeap e - (if a.elems[idx] = e then 1 else 0) := by
  unfold coreSet
  simp only [ha, hidx, dite_true, hne, hrc1, ite_false, ite_true]
  refine ⟨trivial, trivial, by simp [arrHeapUpdate], ?_⟩
  intro e
  exact elemRcOf_dropElem hwf.elemRcPos

/-- Unique `rc == 1` in-place `push` (`rt_shim.c:2300-2329`, `2449-2459`):
    mutates at the exact same address `p` with ZERO new array allocation, preserves `rc = 1`,
    keeps `cap` unchanged when `len < cap`, and leaves EVERY element's RC completely unchanged. -/
theorem rc1_push_inplace_zero_alloc {st : MachineState} {p v cap : Nat} {sc : Bool} {a : ArrObj}
    (ha : st.arrHeap p = some a) (hrc1 : a.rc = 1) (hrepr : a.repr = .flat cap sc) :
    let (st', resOpt) := corePush st p v
    resOpt = some p ∧
    st'.nextArrId = st.nextArrId ∧
    st'.elemHeap = st.elemHeap ∧
    (a.elems.length < cap →
      st'.arrHeap p = some { a with rc := 1, repr := .flat cap sc, elems := a.elems ++ [v] }) := by
  unfold corePush
  simp only [ha, hrc1, hrepr, ite_true]
  refine ⟨trivial, trivial, trivial, ?_⟩
  intro hlt
  simp [arrHeapUpdate, hlt]

/-- Shared `rc > 1` small flat array (`len ≤ 512`) `push`:
    clones into a fresh flat array with `rc = 1, sharedCow = false`, decrements `a.rc` by 1,
    leaves `a.elems` untouched, and increments every copied element's RC by `listCount a.elems e`. -/
theorem shared_small_push_clones_flat {st : MachineState} {p v cap : Nat} {sc : Bool} {a : ArrObj}
    (hwf : WellFormedOwned st (some p) (some v))
    (ha : st.arrHeap p = some a) (hgt1 : a.rc > 1)
    (hrepr : a.repr = .flat cap sc) (hsmall : a.elems.length ≤ COW_PROMOTE_THRESHOLD) :
    let (st', resOpt) := corePush st p v
    resOpt = some st.nextArrId ∧
    st'.nextArrId = st.nextArrId + 1 ∧
    st'.arrHeap st.nextArrId =
      some { rc := 1, repr := .flat (nextCap (a.elems.length + 1)) false, elems := a.elems ++ [v] } ∧
    st'.arrHeap p = some { a with rc := a.rc - 1, repr := .flat cap sc } ∧
    ∀ e, elemRcOf st'.elemHeap e = elemRcOf st.elemHeap e + listCount a.elems e := by
  have hne1 : a.rc ≠ 1 := by omega
  have hnotgt : ¬(a.elems.length > COW_PROMOTE_THRESHOLD) := by omega
  have hplt := wellFormedOwned_arr_lt hwf ha
  have hpne : p ≠ st.nextArrId := by omega
  unfold corePush
  simp only [ha, hne1, hrepr, hnotgt, decide_false, Bool.or_false, false_and, ite_false]
  refine ⟨trivial, trivial, by simp [arrHeapUpdate], by simp [arrHeapUpdate, hpne], ?_⟩
  intro e
  exact elemRcOf_dupElems st.elemHeap a.elems (wellFormedOwned_allLive hwf ha) e

/-- Shared `rc > 1` large flat array (`len > 512`, `sharedCow = false`) FIRST COW `push`:
    clones flat with `sharedCow = true` AND sets `S1_ARR_AUX_SHARED_COW` (`sharedCow = true`) on `a`
    (hysteresis step 1, `rt_shim.c:2339-2344`). -/
theorem shared_large_first_cow_marks_hysteresis_push
    {st : MachineState} {p v cap : Nat} {a : ArrObj}
    (hwf : WellFormedOwned st (some p) (some v))
    (ha : st.arrHeap p = some a) (hgt1 : a.rc > 1)
    (hrepr : a.repr = .flat cap false) (hlarge : a.elems.length > COW_PROMOTE_THRESHOLD) :
    let (st', resOpt) := corePush st p v
    resOpt = some st.nextArrId ∧
    st'.arrHeap st.nextArrId =
      some { rc := 1, repr := .flat (nextCap (a.elems.length + 1)) true, elems := a.elems ++ [v] } ∧
    st'.arrHeap p = some { a with rc := a.rc - 1, repr := .flat cap true } ∧
    ∀ e, elemRcOf st'.elemHeap e = elemRcOf st.elemHeap e + listCount a.elems e := by
  have hne1 : a.rc ≠ 1 := by omega
  have hplt := wellFormedOwned_arr_lt hwf ha
  have hpne : p ≠ st.nextArrId := by omega
  unfold corePush
  simp only [ha, hne1, hrepr, hlarge, decide_true, Bool.false_or, Bool.false_eq_true, and_false, ite_false]
  refine ⟨trivial, by simp [arrHeapUpdate], by simp [arrHeapUpdate, hpne], ?_⟩
  intro e
  exact elemRcOf_dupElems st.elemHeap a.elems (wellFormedOwned_allLive hwf ha) e

/-- Shared `rc > 1` large flat array (`len > 512`, `sharedCow = true`) SECOND COW `push`:
    promotes cleanly to persistent `ArrRepr.trie` with `rc = 1` (`rt_shim.c:2331-2336`),
    decrements `a.rc` by 1, and preserves exact element RC counts. -/
theorem shared_large_second_cow_promotes_to_trie_push
    {st : MachineState} {p v cap : Nat} {a : ArrObj}
    (hwf : WellFormedOwned st (some p) (some v))
    (ha : st.arrHeap p = some a) (hgt1 : a.rc > 1)
    (hrepr : a.repr = .flat cap true) (hlarge : a.elems.length > COW_PROMOTE_THRESHOLD) :
    let (st', resOpt) := corePush st p v
    resOpt = some st.nextArrId ∧
    st'.arrHeap st.nextArrId = some { rc := 1, repr := .trie, elems := a.elems ++ [v] } ∧
    st'.arrHeap p = some { a with rc := a.rc - 1, repr := .flat cap true } ∧
    ∀ e, elemRcOf st'.elemHeap e = elemRcOf st.elemHeap e + listCount a.elems e := by
  have hne1 : a.rc ≠ 1 := by omega
  have hplt := wellFormedOwned_arr_lt hwf ha
  have hpne : p ≠ st.nextArrId := by omega
  unfold corePush
  simp only [ha, hne1, hrepr, hlarge, and_self, ite_false, ite_true]
  refine ⟨trivial, by simp [arrHeapUpdate], by simp [arrHeapUpdate, hpne], ?_⟩
  intro e
  exact elemRcOf_dupElems st.elemHeap a.elems (wellFormedOwned_allLive hwf ha) e

/-- Shared `rc > 1` large flat array (`len > 512`, `sharedCow = false`) FIRST COW `set`:
    clones flat with `sharedCow = true`, marks `a.sharedCow = true` (`rt_shim.c:2580-2585`),
    and dups only `i ≠ idx` elements (`rt_shim.c:2588-2590`). -/
theorem shared_large_first_cow_marks_hysteresis_set
    {st : MachineState} {p idx v cap : Nat} {a : ArrObj}
    (hwf : WellFormedOwned st (some p) (some v))
    (ha : st.arrHeap p = some a) (hgt1 : a.rc > 1)
    (hrepr : a.repr = .flat cap false) (hlarge : a.elems.length > COW_PROMOTE_THRESHOLD)
    (hidx : idx < a.elems.length) (hne : a.elems[idx] ≠ v) :
    let (st', resOpt) := coreSet st p idx v
    resOpt = some st.nextArrId ∧
    (∃ cap', st'.arrHeap st.nextArrId =
      some { rc := 1, repr := .flat cap' true, elems := a.elems.set idx v }) ∧
    st'.arrHeap p = some { a with rc := a.rc - 1, repr := .flat cap true } ∧
    ∀ e, elemRcOf st'.elemHeap e = elemRcOf st.elemHeap e + listCountExcept a.elems idx e := by
  have hne1 : a.rc ≠ 1 := by omega
  have hplt := wellFormedOwned_arr_lt hwf ha
  have hpne : p ≠ st.nextArrId := by omega
  unfold coreSet
  simp only [ha, hidx, dite_true, hne, hne1, hrepr, hlarge, decide_true, Bool.false_or, Bool.false_eq_true, and_false, ite_false]
  refine ⟨trivial, ⟨if cap ≥ a.elems.length then cap else nextCap a.elems.length, by simp [arrHeapUpdate]⟩, by simp [arrHeapUpdate, hpne], ?_⟩
  intro e
  exact elemRcOf_dupElemsExcept st.elemHeap a.elems idx (wellFormedOwned_allLive hwf ha) e

/-- Shared `rc > 1` large flat array (`len > 512`, `sharedCow = true`) SECOND COW `set`:
    promotes cleanly to persistent `ArrRepr.trie` (`rt_shim.c:2573-2577`), decrements `a.rc` by 1,
    and achieves the EXACT same element RC delta (`+ listCountExcept a.elems idx e`) as flat cloning! -/
theorem shared_large_second_cow_promotes_to_trie_set
    {st : MachineState} {p idx v cap : Nat} {a : ArrObj}
    (hwf : WellFormedOwned st (some p) (some v))
    (ha : st.arrHeap p = some a) (hgt1 : a.rc > 1)
    (hrepr : a.repr = .flat cap true) (hlarge : a.elems.length > COW_PROMOTE_THRESHOLD)
    (hidx : idx < a.elems.length) (hne : a.elems[idx] ≠ v) :
    let (st', resOpt) := coreSet st p idx v
    resOpt = some st.nextArrId ∧
    st'.arrHeap st.nextArrId = some { rc := 1, repr := .trie, elems := a.elems.set idx v } ∧
    st'.arrHeap p = some { a with rc := a.rc - 1, repr := .flat cap true } ∧
    ∀ e, elemRcOf st'.elemHeap e = elemRcOf st.elemHeap e + listCountExcept a.elems idx e := by
  have hne1 : a.rc ≠ 1 := by omega
  have hplt := wellFormedOwned_arr_lt hwf ha
  have hpne : p ≠ st.nextArrId := by omega
  unfold coreSet
  simp only [ha, hidx, dite_true, hne, hne1, hrepr, hlarge, and_self, ite_false, ite_true]
  refine ⟨trivial, by simp [arrHeapUpdate], by simp [arrHeapUpdate, hpne], ?_⟩
  intro e
  rw [elemRc_promote_eq_clone_except st.elemHeap a.elems idx hidx hwf.elemRcPos (wellFormedOwned_allLive hwf ha) e]
  exact elemRcOf_dupElemsExcept st.elemHeap a.elems idx (wellFormedOwned_allLive hwf ha) e

/-- End-to-end Master Element-RC Conservation Theorem across ALL Perceus instructions
    (unique in-place `set`/`push`, shared clone `set`/`push`, `len > 512` trie promotion,
    same-value fast path, OOB drop, alloc/dup/drop). -/
theorem exact_elem_rc_invariant_all_paths {st : MachineState} (hwf : WellFormed st) (ins : Instr) :
    ∀ e, elemRcOf (step st ins).elemHeap e = totalElemRefs (step st ins) e := by
  intro e
  have h := (step_preserves_wellFormed hwf ins).elemRcExact e
  rw [optEq_none] at h
  omega

/-! ============================================================================
    Part 6: Fail-Closed Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Helper concrete state: two array slots `[some 0, some 0]` sharing flat array `0` (`rc = 2`,
    `elems = [0]`) where element `0` has payload `10` (`rc = 1`), and element slot `[some 1]`
    holds element `1` with payload `99` (`rc = 1`). -/
def sharedTwoRootState : MachineState where
  arrHeap := fun q => if q = 0 then some { rc := 2, repr := .flat 4 false, elems := [0] } else none
  elemHeap := fun e =>
    if e = 0 then some { rc := 1, payload := 10 }
    else if e = 1 then some { rc := 1, payload := 99 }
    else none
  arrEnv := [some 0, some 0]
  elemEnv := [some 1]
  nextArrId := 1
  nextElemId := 2

theorem sharedTwoRootState_wellFormed : WellFormed sharedTwoRootState := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; dsimp only [sharedTwoRootState] at hp ⊢; simp [show p ≠ 0 by omega]
  · intro e he; dsimp only [sharedTwoRootState] at he ⊢; simp [show e ≠ 0 by omega, show e ≠ 1 by omega]
  · intro p obj h; simp [sharedTwoRootState] at h; rcases h with ⟨_, rfl⟩; simp
  · intro e obj h; simp [sharedTwoRootState] at h
    split at h
    · injection h with h'; subst h'; simp
    · split at h
      · injection h with h'; subst h'; simp
      · cases h
  · intro p
    cases p with
    | zero => decide
    | succ k => simp [sharedTwoRootState, arrRcOf, rootRefs, optEq]
  · intro e
    cases e with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ m =>
        simp [sharedTwoRootState, elemRcOf, totalElemRefs, rootRefs, arrHeapElemRefsUpTo, listCount, optEq]
  · intro p obj cap sc h hrepr
    simp [sharedTwoRootState] at h
    rcases h with ⟨_, rfl⟩
    injection hrepr with hcap _
    subst hcap
    decide

/-- Negative Control 1: Buggy `set` that mutates in place WITHOUT checking `rc == 1`. -/
def buggyInplaceSet (st : MachineState) (arrSlot idx valSlot dstSlot : Nat) : MachineState :=
  match slotGet st.arrEnv arrSlot, slotGet st.elemEnv valSlot with
  | some p, some v =>
    match st.arrHeap p with
    | some a =>
      if hidx : idx < a.elems.length then
        let old := a.elems[idx]
        let st1 := { st with
          arrHeap := arrHeapUpdate st.arrHeap p (some { a with elems := a.elems.set idx v })
          elemHeap := dropElem st.elemHeap old
          arrEnv := slotSet (slotSet st.arrEnv arrSlot none) dstSlot (some p)
          elemEnv := slotSet st.elemEnv valSlot none }
        st1
      else st
    | none => st
  | _, _ => st

/-- Proof that in-place `set` on `rc = 2` corrupts the aliased root variable `slot 1`
    and violates observational purity (`pureStep`). -/
theorem neg_inplace_set_when_rc2_breaks_purity :
    ¬ (absState (buggyInplaceSet sharedTwoRootState 0 0 0 0) =
       pureStep (absState sharedTwoRootState) (.set 0 0 0 0)) := by
  decide

/-- Negative Control 2: Buggy `push` that mutates in place WITHOUT checking `rc == 1`. -/
def buggyInplacePush (st : MachineState) (arrSlot valSlot dstSlot : Nat) : MachineState :=
  match slotGet st.arrEnv arrSlot, slotGet st.elemEnv valSlot with
  | some p, some v =>
    match st.arrHeap p with
    | some a =>
      { st with
        arrHeap := arrHeapUpdate st.arrHeap p (some { a with elems := a.elems ++ [v] })
        arrEnv := slotSet (slotSet st.arrEnv arrSlot none) dstSlot (some p)
        elemEnv := slotSet st.elemEnv valSlot none }
    | none => st
  | _, _ => st

/-- Proof that in-place `push` on `rc = 2` corrupts the aliased root variable `slot 1`
    and violates observational purity (`pureStep`). -/
theorem neg_inplace_push_when_rc2_breaks_purity :
    ¬ (absState (buggyInplacePush sharedTwoRootState 0 0 0) =
       pureStep (absState sharedTwoRootState) (.push 0 0 0)) := by
  decide

/-- Negative Control 3: Buggy shared COW clone `push` that omits `dupElems` on copied elements.
    Proves `elemRcExact` fails (element 0 has `rc = 1` despite being held by TWO live arrays!). -/
def buggySharedPushNoElemDup (st : MachineState) (p v : Nat) : MachineState × Option Nat :=
  match st.arrHeap p with
  | some a =>
    let newId := st.nextArrId
    let a' : ArrObj := { a with rc := a.rc - 1 }
    let na : ArrObj := { rc := 1, repr := .flat (nextCap (a.elems.length + 1)) false, elems := a.elems ++ [v] }
    let ah' := arrHeapUpdate (arrHeapUpdate st.arrHeap p (some a')) newId (some na)
    ({ st with arrHeap := ah', nextArrId := newId + 1 }, some newId)
  | none => (st, none)

theorem neg_shared_clone_without_elem_dup_violates_elem_rc :
    let st1 := { sharedTwoRootState with arrEnv := [none, some 0], elemEnv := [none] }
    let (st2, res) := buggySharedPushNoElemDup st1 0 1
    ¬ WellFormedOwned st2 res none := by
  dsimp only; intro hwf
  have h0 := hwf.elemRcExact 0
  simp [buggySharedPushNoElemDup, sharedTwoRootState, elemRcOf, totalElemRefs,
    rootRefs, arrHeapElemRefsUpTo, arrHeapUpdate, listCount, optEq] at h0

/-- Negative Control 4: Buggy `len > 512` trie-promotion `set` that omits `dropElem old`
    after `s1_arr_flat_to_trie` (`dupElems`). Proves element RC leaks (`rc = 2` vs `totalElemRefs = 1`)! -/
def buggyPromoteSetNoOldDrop (st : MachineState) (p idx v : Nat) : MachineState × Option Nat :=
  match st.arrHeap p with
  | some a =>
    let newId := st.nextArrId
    let eh1 := dupElems st.elemHeap a.elems -- omits `dropElem eh1 a.elems[idx]`!
    let a' : ArrObj := { a with rc := a.rc - 1 }
    let tr : ArrObj := { rc := 1, repr := .trie, elems := a.elems.set idx v }
    let ah' := arrHeapUpdate (arrHeapUpdate st.arrHeap p (some a')) newId (some tr)
    ({ st with arrHeap := ah', elemHeap := eh1, nextArrId := newId + 1 }, some newId)
  | none => (st, none)

theorem neg_promote_set_without_old_drop_leaks_elem_rc :
    let st1 := { sharedTwoRootState with arrEnv := [none, some 0], elemEnv := [none] }
    let (st2, res) := buggyPromoteSetNoOldDrop st1 0 0 1
    ¬ WellFormedOwned st2 res none := by
  dsimp only; intro hwf
  have h0 := hwf.elemRcExact 0
  simp [buggyPromoteSetNoOldDrop, sharedTwoRootState, elemRcOf, dupElems, dupElem,
    elemHeapUpdate, totalElemRefs, rootRefs, arrHeapElemRefsUpTo, arrHeapUpdate,
    listCount, optEq] at h0

/-- Negative Control 5: Buggy unique `rc == 1` in-place `set` that omits `dropElem old`.
    Proves element RC leaks (`old` remains live with `rc = 1` despite 0 references!). -/
def uniqueOneRootState : MachineState where
  arrHeap := fun q => if q = 0 then some { rc := 1, repr := .flat 4 false, elems := [0] } else none
  elemHeap := fun e =>
    if e = 0 then some { rc := 1, payload := 10 }
    else if e = 1 then some { rc := 1, payload := 99 }
    else none
  arrEnv := [none]
  elemEnv := [none]
  nextArrId := 1
  nextElemId := 2

def buggyInplaceSetNoOldDrop (st : MachineState) (p idx v : Nat) : MachineState × Option Nat :=
  match st.arrHeap p with
  | some a =>
    ({ st with arrHeap := arrHeapUpdate st.arrHeap p (some { a with elems := a.elems.set idx v }) }, some p)
  | none => (st, none)

theorem neg_inplace_set_without_old_drop_leaks_elem_rc :
    let (st2, res) := buggyInplaceSetNoOldDrop uniqueOneRootState 0 0 1
    ¬ WellFormedOwned st2 res none := by
  intro hwf
  have h0 := hwf.elemRcExact 0
  simp [uniqueOneRootState, elemRcOf, totalElemRefs,
    rootRefs, arrHeapElemRefsUpTo, arrHeapUpdate, listCount, optEq] at h0

/-- Negative Control 6: Buggy same-value fast path (`old == val`, `rt_shim.c:2558-2562`)
    that returns `a` unchanged WITHOUT calling `s1_drop_elem(val)`. Proves element RC leaks! -/
def sameValOwnedState : MachineState where
  arrHeap := fun q => if q = 0 then some { rc := 1, repr := .flat 4 false, elems := [0] } else none
  elemHeap := fun e => if e = 0 then some { rc := 2, payload := 10 } else none
  arrEnv := [none]
  elemEnv := [none]
  nextArrId := 1
  nextElemId := 1

theorem neg_same_val_set_without_val_drop_leaks_elem_rc :
    ¬ WellFormedOwned sameValOwnedState (some 0) none := by
  intro hwf
  have h0 := hwf.elemRcExact 0
  simp [sameValOwnedState, elemRcOf, totalElemRefs, rootRefs, arrHeapElemRefsUpTo,
    listCount, optEq] at h0

end ZedVerify.FlatArrUniqueCowSound
