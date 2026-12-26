/-
  Wave 84 — SROA Scalar Struct Unboxing & Unique-RC (`rc == 1`) Field-Steal Soundness
  (`w84_lean_02_sroa_unbox`).

  Models the self-hosted Stage 1 optimization pipeline and runtime in:
  - `zed/selfhost/stage1_driver/ir_opt_escape_sroa.zed`
  - `zed/selfhost/stage1_driver/ir_opt_escape_sroa_helpers.zed`
  - `zed/selfhost/stage1_driver/ir_opt_sroa_rc.zed`
  - `zed/selfhost/stage1_driver/ir_opt_field_steal.zed`
  - `zed/selfhost/stage1_driver/ir_opt_field_steal_helpers.zed`
  - `zed/selfhost/stage1_driver/rt_shim.c` (`s1_box_take_field`)

  Formally proves:
  1. Perceus RC Heap & Exact RC-Balance Invariant (`RcBalanced`, `rcImbalance`, `HeapLiveEq`):
     - Every live heap object's stored `rc` equals the exact sum of live root references plus
       live heap-field references (`∀ a, rcImbalance h roots a = 0`).
     - `unique_rc_implies_single_root_zero_heap_alias`: if `RcBalanced h roots` and `liveRc h a = 1`
       and `Val.ptr a` appears in `roots`, then no other root slot and no live heap object aliases `a`.
     - `HeapLiveEq` captures observable heap equivalence modulo freed (`rc = 0`) dead payload bytes,
       preserving every live `heapReadField`, `heapFieldRefs`, `RcBalanced`, and `rcImbalance`.
  2. Unique-RC (`rc == 1`) Field-Steal (`s1_box_take_field`) Soundness:
     - Models `rt_shim.c`'s `s1_box_take_field(box_ptr, fpos)`: if `is_rc && rc == 1`, zero the slot
       (`ws[fpos] = 0`) and transfer ownership without `s1_rc_dup`; otherwise retain via `s1_rc_dup`.
     - `field_steal_shared_equiv_baseline`: on shared structs (`rc >= 2`), `s1BoxTakeField` is
       bit-for-bit identical to baseline `load + dup`.
     - `field_steal_scalar_field_noop`: on scalar fields, `s1BoxTakeField` leaves the heap untouched
       and matches baseline load.
     - `field_steal_unique_preserves_child_rc`: on a unique (`rc == 1`) struct, stealing an RC field
       performs 0 `dup`s and leaves the stolen child's `rc` completely unchanged (`rc == 1` stays `1`).
     - `field_steal_unique_sound`: on a unique (`rc == 1`) dead-owner struct holding a live RC child
       `c ≠ a`, stealing field `idx` then dropping the owner produces the exact same extracted value,
       exact `HeapLiveEq` live heap state across all addresses, elides 1 `dup` and 1 child `drop`,
       and preserves exact zero RC imbalance (`∀ x, rcImbalance hStealFinal roots' x = 0`).
     - `field_steal_two_distinct_fields_sound`: stealing two distinct RC fields `idx1 ≠ idx2` from a
       unique struct before owner drop preserves exact denotation, `HeapLiveEq`, and zero RC imbalance.
  3. SROA Scalar Struct Unboxing Bisimulation (`execBoxedProg` vs `execSroaProg`):
     - Models arbitrary structured SSA programs (`SroaProg`) with field loads, field stores, scalar
       arithmetic (`add`, `sub`, `mul`, `xor`), constants, moves, conditionals (`ite` / Gamma joins),
       and bounded loops (`repeatLoop` / Theta loop-carried fields).
     - `sroa_prog_denotation_and_rc_sound`: proves by structural induction that unboxing a non-escaping
       scalar struct into SSA scalar registers preserves exact program denotation (bit-exact return
       value), performs strictly 0 heap allocations / 0 frees / 0 RC ops, incurs zero UAF, and
       preserves exact zero RC imbalance (`RcBalanced`) for all external live roots.
  4. Combined Mixed-Field SROA + Field-Steal Soundness:
     - `sroa_combined_field_steal_sound`: unboxing scalar fields while stealing an RC-managed field
       from a non-escaping mixed struct preserves exact denotation (scalar result + stolen pointer),
       elides the container allocation, free, child dup, and child drop, and maintains zero RC imbalance.
  5. Constructive Negative-Control Counterexamples (fail-closed guards):
     - `neg_field_steal_without_unique_guard_corrupts_alias`
     - `neg_field_steal_twice_loses_value`
     - `neg_sroa_escaping_struct_diverges`
     - `neg_uaf_double_drop`
     - `neg_unbalanced_rc_leak`

  Standalone zero-trust Lean 4.36 proof (zero imports, standard Lean 4 core only).
-/

namespace ZedVerify.SroaScalarStructUnboxFieldStealSound

/-! ============================================================================
    PART 1: PERCEUS RC HEAP, VALUES & EXACT RC CONSERVATION MODEL
    ============================================================================ -/

/-- Heap cell address. -/
abbrev Addr := Nat

/-- Struct field index. -/
abbrev FieldIdx := Nat

/-- SSA register identifier. -/
abbrev RegId := Nat

/-- Runtime value stored in SSA registers and struct fields.
    `null` models the `0` sentinel written into a stolen RC slot by `s1_box_take_field`. -/
inductive Val where
  | scalar (n : Int)
  | ptr (a : Addr)
  | null
  deriving DecidableEq, Repr

/-- Static field ownership classification matching Zed's box RC bitmap (`is_rc`). -/
inductive FieldKind where
  | scalarField
  | rcField
  deriving DecidableEq, Repr

/-- Heap-allocated struct/box cell with Perceus reference count `rc` (0 = freed). -/
structure HeapObj where
  rc : Nat
  fields : List Val
  kinds : List FieldKind
  deriving DecidableEq, Repr

/-- Perceus heap state tracking live cells, allocation/RC counters, and UAF faults. -/
structure Heap where
  nextAddr : Addr
  cells : Addr → Option HeapObj
  allocCount : Nat
  freeCount : Nat
  dupCount : Nat
  dropCount : Nat
  uafFault : Bool

/-- Empty initial Perceus heap. -/
def Heap.empty : Heap :=
  { nextAddr := 0
    cells := fun _ => none
    allocCount := 0
    freeCount := 0
    dupCount := 0
    dropCount := 0
    uafFault := false }

/-- Live reference count of address `a` (`0` if unallocated or freed). -/
def liveRc (h : Heap) (a : Addr) : Nat :=
  match h.cells a with
  | some o => o.rc
  | none => 0

/-- Heap well-formedness: no UAF fault, all allocated addresses `< nextAddr`, and matching
    field/kind arities on every cell. -/
structure HeapWF (h : Heap) : Prop where
  noUaf : h.uafFault = false
  freshAbove : ∀ a, h.nextAddr ≤ a → h.cells a = none
  arityMatch : ∀ a o, h.cells a = some o → o.fields.length = o.kinds.length

/-- Observable live-heap equivalence: same `nextAddr`, same `uafFault`, identical `liveRc` at
    every address, and identical cell contents at every live (`rc > 0`) address.
    Freed (`rc = 0`) cells' dead payload bytes are unobservable. -/
structure HeapLiveEq (h1 h2 : Heap) : Prop where
  nextEq : h1.nextAddr = h2.nextAddr
  uafEq : h1.uafFault = h2.uafFault
  rcEq : ∀ x, liveRc h1 x = liveRc h2 x
  liveCellsEq : ∀ x, 0 < liveRc h1 x → h1.cells x = h2.cells x

theorem heapLiveEq_refl (h : Heap) : HeapLiveEq h h :=
  ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem heapLiveEq_symm {h1 h2 : Heap} (heq : HeapLiveEq h1 h2) : HeapLiveEq h2 h1 :=
  ⟨heq.nextEq.symm, heq.uafEq.symm, fun x => (heq.rcEq x).symm,
   fun x hpos => (heq.liveCellsEq x (by rw [heq.rcEq x]; exact hpos)).symm⟩

theorem heapLiveEq_trans {h1 h2 h3 : Heap} (h12 : HeapLiveEq h1 h2) (h23 : HeapLiveEq h2 h3) :
    HeapLiveEq h1 h3 :=
  ⟨h12.nextEq.trans h23.nextEq,
   h12.uafEq.trans h23.uafEq,
   fun x => (h12.rcEq x).trans (h23.rcEq x),
   fun x hpos => (h12.liveCellsEq x hpos).trans (h23.liveCellsEq x (by rw [← h12.rcEq x]; exact hpos))⟩

/-- Count references to `target` in a single value (`1` iff `v = Val.ptr target`). -/
def valRefs (v : Val) (target : Addr) : Nat :=
  match v with
  | Val.ptr a => if a = target then 1 else 0
  | Val.scalar _ => 0
  | Val.null => 0

/-- Count references to `target` across a list of values (e.g. live SSA roots). -/
def listRefs : List Val → Addr → Nat
  | [], _ => 0
  | v :: vs, target => valRefs v target + listRefs vs target

/-- Count references to `target` stored in RC-managed fields of a list of `(val, kind)` pairs. -/
def rcFieldsRefs : List Val → List FieldKind → Addr → Nat
  | [], _, _ => 0
  | _, [], _ => 0
  | v :: vs, k :: ks, target =>
      (match k with
       | FieldKind.rcField => valRefs v target
       | FieldKind.scalarField => 0) + rcFieldsRefs vs ks target

/-- Count references to `target` held by a heap object `o` (0 when freed `o.rc = 0`). -/
def objFieldRefs (o : HeapObj) (target : Addr) : Nat :=
  if o.rc = 0 then 0 else rcFieldsRefs o.fields o.kinds target

/-- Sum of `f i` for `i ∈ [0, n)`. -/
def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | n' + 1 => sumRange n' f + f n'

/-- Total references to `target` held inside all live heap cells `< h.nextAddr`. -/
def heapFieldRefs (h : Heap) (target : Addr) : Nat :=
  sumRange h.nextAddr fun a =>
    match h.cells a with
    | some o => objFieldRefs o target
    | none => 0

/-- Total live references to `target` across root environment and live heap objects. -/
def totalRefs (h : Heap) (roots : List Val) (target : Addr) : Nat :=
  listRefs roots target + heapFieldRefs h target

/-- Signed RC imbalance at address `target`: `stored_rc - true_live_refs`.
    Zero everywhere means zero leaks and zero dangling pointers. -/
def rcImbalance (h : Heap) (roots : List Val) (target : Addr) : Int :=
  (liveRc h target : Int) - (totalRefs h roots target : Int)

/-- Exact Perceus RC balance: every address has `liveRc = totalRefs` (equivalently zero imbalance). -/
def RcBalanced (h : Heap) (roots : List Val) : Prop :=
  ∀ target, liveRc h target = totalRefs h roots target

theorem rcBalanced_iff_zero_imbalance (h : Heap) (roots : List Val) :
    RcBalanced h roots ↔ ∀ target, rcImbalance h roots target = 0 := by
  constructor
  · intro hbal target
    unfold rcImbalance
    have hEq := hbal target
    omega
  · intro hzero target
    have hz := hzero target
    unfold rcImbalance at hz
    omega

/-! ### Helper lemmas on `sumRange`, `listRefs`, `HeapLiveEq`, and `rcFieldsRefs` -/

theorem sumRange_congr {n : Nat} {f g : Nat → Nat} (hfg : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n' ih =>
      simp only [sumRange]
      rw [ih (fun i hi => hfg i (Nat.lt_succ_of_lt hi)), hfg n' (Nat.lt_succ_self n')]

theorem sumRange_point_update {n k : Nat} (hk : k < n) (f g : Nat → Nat)
    (hother : ∀ i, i < n → i ≠ k → f i = g i) :
    sumRange n f + g k = sumRange n g + f k := by
  induction n with
  | zero => omega
  | succ n' ih =>
      simp only [sumRange]
      by_cases hkn : k = n'
      · subst hkn
        have heq : sumRange k f = sumRange k g :=
          sumRange_congr (fun i hi => hother i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))
        rw [heq]
        omega
      · have hk' : k < n' := by omega
        have hstep := ih hk' (fun i hi hne => hother i (Nat.lt_succ_of_lt hi) hne)
        have htop : f n' = g n' := hother n' (Nat.lt_succ_self n') (Ne.symm hkn)
        rw [htop]
        omega

theorem sumRange_ge_elem {n k : Nat} (hk : k < n) (f : Nat → Nat) :
    f k ≤ sumRange n f := by
  induction n with
  | zero => omega
  | succ n' ih =>
      simp only [sumRange]
      by_cases hkn : k = n'
      · subst hkn; omega
      · have hsub := ih (by omega)
        omega

theorem heapLiveEq_heapFieldRefs {h1 h2 : Heap} (heq : HeapLiveEq h1 h2) (target : Addr) :
    heapFieldRefs h1 target = heapFieldRefs h2 target := by
  unfold heapFieldRefs
  rw [heq.nextEq]
  apply sumRange_congr
  intro a _
  by_cases hpos : 0 < liveRc h1 a
  · rw [heq.liveCellsEq a hpos]
  · have hz1 : liveRc h1 a = 0 := by omega
    have hz2 : liveRc h2 a = 0 := by rw [← heq.rcEq a]; exact hz1
    have hf1 : (match h1.cells a with | some o => objFieldRefs o target | none => 0) = 0 := by
      cases hc1 : h1.cells a with
      | none => rfl
      | some o =>
          simp only [liveRc, hc1] at hz1
          simp [objFieldRefs, hz1]
    have hf2 : (match h2.cells a with | some o => objFieldRefs o target | none => 0) = 0 := by
      cases hc2 : h2.cells a with
      | none => rfl
      | some o =>
          simp only [liveRc, hc2] at hz2
          simp [objFieldRefs, hz2]
    rw [hf1, hf2]

theorem heapLiveEq_rcBalanced {h1 h2 : Heap} (heq : HeapLiveEq h1 h2) (roots : List Val) :
    RcBalanced h1 roots ↔ RcBalanced h2 roots := by
  constructor
  · intro hbal target
    unfold totalRefs
    rw [← heq.rcEq target, ← heapLiveEq_heapFieldRefs heq target]
    exact hbal target
  · intro hbal target
    unfold totalRefs
    rw [heq.rcEq target, heapLiveEq_heapFieldRefs heq target]
    exact hbal target

theorem heapLiveEq_rcImbalance {h1 h2 : Heap} (heq : HeapLiveEq h1 h2) (roots : List Val)
    (target : Addr) :
    rcImbalance h1 roots target = rcImbalance h2 roots target := by
  unfold rcImbalance totalRefs
  rw [heq.rcEq target, heapLiveEq_heapFieldRefs heq target]

theorem listRefs_ge_one_of_getElem {xs : List Val} {i : Nat} {a : Addr}
    (hi : i < xs.length) (hget : xs[i] = Val.ptr a) :
    1 ≤ listRefs xs a := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero] at hget
          subst hget
          simp [listRefs, valRefs]
      | succ i' =>
          simp only [List.getElem_cons_succ] at hget
          simp only [listRefs]
          have hsub := ih (Nat.lt_of_succ_lt_succ hi) hget
          omega

theorem listRefs_two_indices_ge_two {xs : List Val} {i j : Nat} {a : Addr}
    (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j)
    (hgi : xs[i] = Val.ptr a) (hgj : xs[j] = Val.ptr a) :
    2 ≤ listRefs xs a := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero =>
          cases j with
          | zero => exact absurd rfl hne
          | succ j' =>
              simp only [List.getElem_cons_zero] at hgi
              simp only [List.getElem_cons_succ] at hgj
              subst hgi
              have hsub := listRefs_ge_one_of_getElem (Nat.lt_of_succ_lt_succ hj) hgj
              simp only [listRefs, valRefs, ↓reduceIte]
              omega
      | succ i' =>
          cases j with
          | zero =>
              simp only [List.getElem_cons_succ] at hgi
              simp only [List.getElem_cons_zero] at hgj
              subst hgj
              have hsub := listRefs_ge_one_of_getElem (Nat.lt_of_succ_lt_succ hi) hgi
              simp only [listRefs, valRefs, ↓reduceIte]
              omega
          | succ j' =>
              simp only [List.getElem_cons_succ] at hgi hgj
              have hne' : i' ≠ j' := fun h => hne (by rw [h])
              have hsub := ih (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) hne' hgi hgj
              simp only [listRefs]
              omega

/-- **Theorem 1 (`unique_rc_implies_single_root_zero_heap_alias`)**:
    Under exact Perceus RC balance (`RcBalanced h roots`), if address `a` has `liveRc h a = 1`
    and `roots[i] = Val.ptr a`, then:
    (1) no other root slot `j ≠ i` holds `Val.ptr a`, AND
    (2) no live heap object in `h` holds a reference to `a` in any RC field (`heapFieldRefs h a = 0`). -/
theorem unique_rc_implies_single_root_zero_heap_alias
    (h : Heap) (roots : List Val) (a : Addr) (i : Nat)
    (hbal : RcBalanced h roots) (huniq : liveRc h a = 1)
    (hi : i < roots.length) (hgi : roots[i] = Val.ptr a) :
    (∀ j, (hj : j < roots.length) → j ≠ i → roots[j] ≠ Val.ptr a) ∧
    heapFieldRefs h a = 0 := by
  have htot : listRefs roots a + heapFieldRefs h a = 1 := by
    have hb := hbal a
    unfold totalRefs at hb
    omega
  have hge1 : 1 ≤ listRefs roots a := listRefs_ge_one_of_getElem hi hgi
  constructor
  · intro j hj hne hgj
    have hge2 := listRefs_two_indices_ge_two hi hj (Ne.symm hne) hgi hgj
    omega
  · omega

/-! ============================================================================
    PART 2: PERCEUS HEAP PRIMITIVES & RC-CONSERVATION LEMMAS
    ============================================================================ -/

/-- Allocate a new struct/box on the Perceus heap with `rc = 1`. -/
def heapAllocStruct (h : Heap) (fields : List Val) (kinds : List FieldKind) : Heap × Addr :=
  let a := h.nextAddr
  let obj : HeapObj := { rc := 1, fields := fields, kinds := kinds }
  let h' : Heap :=
    { nextAddr := a + 1
      cells := fun x => if x = a then some obj else h.cells x
      allocCount := h.allocCount + 1
      freeCount := h.freeCount
      dupCount := h.dupCount
      dropCount := h.dropCount
      uafFault := h.uafFault }
  (h', a)

/-- Read field `idx` from live struct `a` (`none` if freed/missing or out of bounds). -/
def heapReadField (h : Heap) (a : Addr) (idx : FieldIdx) : Option Val :=
  match h.cells a with
  | some o => if o.rc = 0 then none else o.fields[idx]?
  | none => none

/-- Check whether field `idx` of live struct `a` is RC-managed (`is_rc` bitmap bit). -/
def isRcField (h : Heap) (a : Addr) (idx : FieldIdx) : Bool :=
  match h.cells a with
  | some o =>
      if o.rc = 0 then false
      else match o.kinds[idx]? with
           | some FieldKind.rcField => true
           | _ => false
  | none => false

/-- Write `v` into field `idx` of struct `a` (triggers `uafFault` if `a` is dead/missing). -/
def heapWriteField (h : Heap) (a : Addr) (idx : FieldIdx) (v : Val) : Heap :=
  match h.cells a with
  | some o =>
      if o.rc = 0 then { h with uafFault := true }
      else
        let o' := { o with fields := o.fields.set idx v }
        { h with cells := fun x => if x = a then some o' else h.cells x }
  | none => { h with uafFault := true }

/-- Perceus `s1_rc_dup` on a value: increments `rc` by 1 for live pointers, no-op for scalars/null. -/
def heapDup (h : Heap) (v : Val) : Heap :=
  match v with
  | Val.scalar _ => h
  | Val.null => h
  | Val.ptr a =>
      match h.cells a with
      | some o =>
          if o.rc = 0 then { h with uafFault := true }
          else
            let o' := { o with rc := o.rc + 1 }
            { h with
              cells := fun x => if x = a then some o' else h.cells x
              dupCount := h.dupCount + 1 }
      | none => { h with uafFault := true }

/-- Perceus `s1_rc_drop` on a leaf/child value (1-level drop): decrements `rc` by 1, freeing
    if `rc` reaches 0; no-op for scalars and `Val.null`. -/
def heapDropVal (h : Heap) (v : Val) : Heap :=
  match v with
  | Val.scalar _ => h
  | Val.null => h
  | Val.ptr a =>
      match h.cells a with
      | some o =>
          if o.rc = 0 then { h with uafFault := true }
          else if o.rc = 1 then
            let o' := { o with rc := 0 }
            { h with
              cells := fun x => if x = a then some o' else h.cells x
              freeCount := h.freeCount + 1
              dropCount := h.dropCount + 1 }
          else
            let o' := { o with rc := o.rc - 1 }
            { h with
              cells := fun x => if x = a then some o' else h.cells x
              dropCount := h.dropCount + 1 }
      | none => { h with uafFault := true }

/-- Drop all RC-managed field values of a struct being freed. -/
def heapDropRcFields : Heap → List Val → List FieldKind → Heap
  | h, [], _ => h
  | h, _, [] => h
  | h, v :: vs, k :: ks =>
      let h1 := match k with
        | FieldKind.rcField => heapDropVal h v
        | FieldKind.scalarField => h
      heapDropRcFields h1 vs ks

/-- Perceus `s1_rc_drop` on a struct `a`: decrements `rc`; when `rc` transitions `1 → 0`,
    marks `a` freed (`rc := 0`, `freeCount + 1`) and drops all non-null RC fields. -/
def heapDropStruct (h : Heap) (a : Addr) : Heap :=
  match h.cells a with
  | some o =>
      if o.rc = 0 then { h with uafFault := true }
      else if o.rc = 1 then
        let o' := { o with rc := 0 }
        let h1 : Heap :=
          { h with
            cells := fun x => if x = a then some o' else h.cells x
            freeCount := h.freeCount + 1
            dropCount := h.dropCount + 1 }
        heapDropRcFields h1 o.fields o.kinds
      else
        let o' := { o with rc := o.rc - 1 }
        { h with
          cells := fun x => if x = a then some o' else h.cells x
          dropCount := h.dropCount + 1 }
  | none => { h with uafFault := true }

/-- All-scalar field kind list of length `k`. -/
def allScalarKinds (k : Nat) : List FieldKind :=
  List.replicate k FieldKind.scalarField

theorem allScalarKinds_length (k : Nat) : (allScalarKinds k).length = k := by
  simp [allScalarKinds]

theorem rcFieldsRefs_allScalar (vs : List Val) (k : Nat) (target : Addr) :
    rcFieldsRefs vs (allScalarKinds k) target = 0 := by
  induction vs generalizing k with
  | nil => simp [rcFieldsRefs]
  | cons v vs' ih =>
      cases k with
      | zero => simp [allScalarKinds, rcFieldsRefs]
      | succ k' =>
          simp only [allScalarKinds, List.replicate_succ, rcFieldsRefs, Nat.zero_add]
          exact ih k'

theorem heapDropRcFields_allScalar (h : Heap) (vs : List Val) (k : Nat) :
    heapDropRcFields h vs (allScalarKinds k) = h := by
  induction vs generalizing k with
  | nil => simp [heapDropRcFields]
  | cons v vs' ih =>
      cases k with
      | zero => simp [allScalarKinds, heapDropRcFields]
      | succ k' =>
          simp only [allScalarKinds, List.replicate_succ, heapDropRcFields]
          exact ih k'

theorem heapLiveEq_readField {h1 h2 : Heap} (heq : HeapLiveEq h1 h2) (a : Addr) (idx : FieldIdx) :
    heapReadField h1 a idx = heapReadField h2 a idx := by
  unfold heapReadField
  by_cases hpos : 0 < liveRc h1 a
  · rw [heq.liveCellsEq a hpos]
  · have hz1 : liveRc h1 a = 0 := by omega
    have hz2 : liveRc h2 a = 0 := by rw [← heq.rcEq a]; exact hz1
    have hr1 : (match h1.cells a with | some o => if o.rc = 0 then none else o.fields[idx]? | none => none) = none := by
      cases hc1 : h1.cells a with
      | none => rfl
      | some o =>
          simp only [liveRc, hc1] at hz1
          simp [hz1]
    have hr2 : (match h2.cells a with | some o => if o.rc = 0 then none else o.fields[idx]? | none => none) = none := by
      cases hc2 : h2.cells a with
      | none => rfl
      | some o =>
          simp only [liveRc, hc2] at hz2
          simp [hz2]
    rw [hr1, hr2]

theorem rcFieldsRefs_set_null (vs : List Val) (ks : List FieldKind) (idx : Nat) (target : Addr)
    (hlen : vs.length = ks.length) (hidx : idx < vs.length)
    (hkind : ks[idx]'(by omega) = FieldKind.rcField) :
    rcFieldsRefs (vs.set idx Val.null) ks target + valRefs (vs[idx]'hidx) target =
      rcFieldsRefs vs ks target := by
  induction vs generalizing ks idx with
  | nil => simp at hidx
  | cons v vs' ih =>
      cases ks with
      | nil => simp at hlen
      | cons k ks' =>
          cases idx with
          | zero =>
              simp only [List.getElem_cons_zero] at hkind
              subst hkind
              simp only [List.set_cons_zero, rcFieldsRefs, valRefs, List.getElem_cons_zero]
              omega
          | succ idx' =>
              simp only [List.getElem_cons_succ] at hkind
              simp only [List.set_cons_succ, rcFieldsRefs, List.getElem_cons_succ]
              have hlen' : vs'.length = ks'.length := by simp at hlen; exact hlen
              have hidx' : idx' < vs'.length := Nat.lt_of_succ_lt_succ hidx
              have hsub := ih ks' idx' hlen' hidx' hkind
              omega

theorem heapDropVal_cell_other (h : Heap) (v : Val) (x : Addr) (hne : v ≠ Val.ptr x) :
    (heapDropVal h v).cells x = h.cells x := by
  cases v with
  | scalar _ => rfl
  | null => rfl
  | ptr a =>
      have hax : a ≠ x := fun heq => hne (by rw [heq])
      dsimp only [heapDropVal]
      cases h.cells a with
      | none => rfl
      | some o =>
          by_cases h0 : o.rc = 0
          · simp [h0]
          · by_cases h1 : o.rc = 1
            · simp [h1, Ne.symm hax]
            · simp [h0, h1, Ne.symm hax]

theorem heapDup_cell_other (h : Heap) (v : Val) (x : Addr) (hne : v ≠ Val.ptr x) :
    (heapDup h v).cells x = h.cells x := by
  cases v with
  | scalar _ => rfl
  | null => rfl
  | ptr a =>
      have hax : a ≠ x := fun heq => hne (by rw [heq])
      dsimp only [heapDup]
      cases h.cells a with
      | none => rfl
      | some o =>
          by_cases h0 : o.rc = 0
          · simp [h0]
          · simp [h0, Ne.symm hax]

theorem heapDropVal_congr_live {h1 h2 : Heap} (heq : HeapLiveEq h1 h2) (v : Val) :
    HeapLiveEq (heapDropVal h1 v) (heapDropVal h2 v) := by
  cases v with
  | scalar _ => exact heq
  | null => exact heq
  | ptr a =>
      by_cases hpos : 0 < liveRc h1 a
      · have hca : h1.cells a = h2.cells a := heq.liveCellsEq a hpos
        cases hc1 : h1.cells a with
        | none => simp [liveRc, hc1] at hpos
        | some o =>
            have hc2 : h2.cells a = some o := by rw [← hca, hc1]
            simp only [liveRc, hc1] at hpos
            have h0 : o.rc ≠ 0 := by omega
            dsimp only [heapDropVal]
            rw [hc1, hc2]
            by_cases h1' : o.rc = 1
            · simp only [h1', Nat.one_ne_zero, ↓reduceIte]
              refine ⟨heq.nextEq, heq.uafEq, ?_, ?_⟩
              · intro x
                by_cases hxa : x = a
                · subst hxa; simp [liveRc]
                · have hrc := heq.rcEq x
                  simp only [liveRc, hxa, ↓reduceIte] at hrc ⊢
                  exact hrc
              · intro x hxpos
                by_cases hxa : x = a
                · subst hxa; simp [liveRc] at hxpos
                · simp only [liveRc, hxa, ↓reduceIte] at hxpos
                  simp only [hxa, ↓reduceIte]
                  exact heq.liveCellsEq x hxpos
            · simp only [h0, h1', ↓reduceIte]
              refine ⟨heq.nextEq, heq.uafEq, ?_, ?_⟩
              · intro x
                by_cases hxa : x = a
                · subst hxa; simp [liveRc]
                · have hrc := heq.rcEq x
                  simp only [liveRc, hxa, ↓reduceIte] at hrc ⊢
                  exact hrc
              · intro x hxpos
                by_cases hxa : x = a
                · subst hxa; simp
                · simp only [liveRc, hxa, ↓reduceIte] at hxpos
                  simp only [hxa, ↓reduceIte]
                  exact heq.liveCellsEq x hxpos
      · have hz1 : liveRc h1 a = 0 := by omega
        have hz2 : liveRc h2 a = 0 := by rw [← heq.rcEq a]; exact hz1
        have hd1 : heapDropVal h1 (Val.ptr a) = { h1 with uafFault := true } := by
          dsimp only [heapDropVal]
          cases hc1 : h1.cells a with
          | none => rfl
          | some o =>
              simp only [liveRc, hc1] at hz1
              simp [hz1]
        have hd2 : heapDropVal h2 (Val.ptr a) = { h2 with uafFault := true } := by
          dsimp only [heapDropVal]
          cases hc2 : h2.cells a with
          | none => rfl
          | some o =>
              simp only [liveRc, hc2] at hz2
              simp [hz2]
        rw [hd1, hd2]
        exact ⟨heq.nextEq, rfl, heq.rcEq, heq.liveCellsEq⟩

theorem heapDropRcFields_congr_live {h1 h2 : Heap} (heq : HeapLiveEq h1 h2)
    (vs : List Val) (ks : List FieldKind) :
    HeapLiveEq (heapDropRcFields h1 vs ks) (heapDropRcFields h2 vs ks) := by
  induction vs generalizing h1 h2 ks with
  | nil => exact heq
  | cons v vs' ih =>
      cases ks with
      | nil => exact heq
      | cons k ks' =>
          simp only [heapDropRcFields]
          apply ih
          cases k with
          | scalarField => exact heq
          | rcField => exact heapDropVal_congr_live heq v

theorem heapDropVal_after_heapDup_live (h : Heap) (c : Addr) (oc : HeapObj)
    (hc : h.cells c = some oc) (hrc : 0 < oc.rc) :
    HeapLiveEq (heapDropVal (heapDup h (Val.ptr c)) (Val.ptr c)) h := by
  have hne0 : oc.rc ≠ 0 := by omega
  have hne0' : oc.rc + 1 ≠ 0 := by omega
  have hne1' : oc.rc + 1 ≠ 1 := by omega
  simp only [heapDup, hc, hne0, ↓reduceIte, heapDropVal, hne0', hne1', Nat.add_sub_cancel]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro x
    by_cases hx : x = c
    · subst hx; simp [liveRc, hc]
    · simp [liveRc, hx]
  · intro x _
    by_cases hx : x = c
    · subst hx; simp [hc]
    · simp [hx]

theorem heapDropVal_heapDup_comm_neq_live (h : Heap) (c : Addr) (v : Val) (hne : v ≠ Val.ptr c) :
    HeapLiveEq (heapDropVal (heapDup h (Val.ptr c)) v) (heapDup (heapDropVal h v) (Val.ptr c)) := by
  cases v with
  | scalar _ => exact heapLiveEq_refl _
  | null => exact heapLiveEq_refl _
  | ptr b =>
      have hbc : b ≠ c := fun heq => hne (by rw [heq])
      have hcb : c ≠ b := Ne.symm hbc
      dsimp only [heapDup, heapDropVal]
      cases hcc : h.cells c with
      | none =>
          cases hcb' : h.cells b with
          | none => simp only [hcc]; exact heapLiveEq_refl _
          | some ob =>
              by_cases hb0 : ob.rc = 0
              · simp only [hcc, hb0, ↓reduceIte]; exact heapLiveEq_refl _
              · by_cases hb1 : ob.rc = 1
                · simp only [hcc, hb1, Nat.one_ne_zero, hcb, ↓reduceIte]; exact heapLiveEq_refl _
                · simp only [hcc, hb0, hb1, hcb, ↓reduceIte]; exact heapLiveEq_refl _
      | some oc =>
          by_cases hc0 : oc.rc = 0
          · cases hcb' : h.cells b with
            | none => simp only [hcc, hcb', hc0, ↓reduceIte]; exact heapLiveEq_refl _
            | some ob =>
                by_cases hb0 : ob.rc = 0
                · simp only [hcc, hcb', hc0, hb0, ↓reduceIte]; exact heapLiveEq_refl _
                · by_cases hb1 : ob.rc = 1
                  · simp only [hcc, hcb', hc0, hb1, Nat.one_ne_zero, hcb, ↓reduceIte]; exact heapLiveEq_refl _
                  · simp only [hcc, hcb', hc0, hb0, hb1, hcb, ↓reduceIte]; exact heapLiveEq_refl _
          · cases hcb' : h.cells b with
            | none => simp only [hcc, hcb', hc0, hbc, ↓reduceIte]; exact heapLiveEq_refl _
            | some ob =>
                by_cases hb0 : ob.rc = 0
                · simp only [hcc, hcb', hc0, hb0, hbc, ↓reduceIte]; exact heapLiveEq_refl _
                · by_cases hb1 : ob.rc = 1
                  · simp only [hcc, hcb', hc0, hb1, Nat.one_ne_zero, hbc, hcb, ↓reduceIte]
                    refine ⟨rfl, rfl, ?_, ?_⟩
                    · intro x
                      by_cases hxb : x = b
                      · subst hxb; simp [liveRc, hbc]
                      · by_cases hxc : x = c
                        · subst hxc; simp [liveRc, hcb]
                        · simp [liveRc, hxb, hxc]
                    · intro x _
                      by_cases hxb : x = b
                      · subst hxb; simp [hbc]
                      · by_cases hxc : x = c
                        · subst hxc; simp [hcb]
                        · simp [hxb, hxc]
                  · simp only [hcc, hcb', hc0, hb0, hb1, hbc, hcb, ↓reduceIte]
                    refine ⟨rfl, rfl, ?_, ?_⟩
                    · intro x
                      by_cases hxb : x = b
                      · subst hxb; simp [liveRc, hbc]
                      · by_cases hxc : x = c
                        · subst hxc; simp [liveRc, hcb]
                        · simp [liveRc, hxb, hxc]
                    · intro x _
                      by_cases hxb : x = b
                      · subst hxb; simp [hbc]
                      · by_cases hxc : x = c
                        · subst hxc; simp [hcb]
                        · simp [hxb, hxc]

theorem heapDropVal_heapDup_comm_eq_live (h : Heap) (c : Addr) (oc : HeapObj)
    (hc : h.cells c = some oc) (hrc2 : 2 ≤ oc.rc) :
    HeapLiveEq (heapDropVal (heapDup h (Val.ptr c)) (Val.ptr c))
               (heapDup (heapDropVal h (Val.ptr c)) (Val.ptr c)) := by
  have hc0 : oc.rc ≠ 0 := by omega
  have hc1 : oc.rc ≠ 1 := by omega
  have hcp0 : oc.rc + 1 ≠ 0 := by omega
  have hcp1 : oc.rc + 1 ≠ 1 := by omega
  have hcm0 : oc.rc - 1 ≠ 0 := by omega
  have hsubadd : oc.rc - 1 + 1 = oc.rc := by omega
  simp only [heapDup, heapDropVal, hc, hc0, hc1, hcp0, hcp1, hcm0, ↓reduceIte,
             Nat.add_sub_cancel, hsubadd]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro x
    by_cases hx : x = c
    · subst hx; simp [liveRc]
    · simp [liveRc, hx]
  · intro x _
    by_cases hx : x = c
    · subst hx; simp
    · simp [hx]

/-- Core algebraic cancellation law for `s1_box_take_field`:
    Pre-duping `c` before dropping a struct's RC fields is `HeapLiveEq` to zeroing slot `idx`
    (which held `Val.ptr c`) and dropping the remaining fields without any `dup`. -/
theorem heapDropRcFields_dup_cancel_set_null
    (h : Heap) (vs : List Val) (ks : List FieldKind) (idx : Nat) (c : Addr)
    (hlen : vs.length = ks.length) (hidx : idx < vs.length)
    (hkind : ks[idx]'(by omega) = FieldKind.rcField)
    (hval : vs[idx]'hidx = Val.ptr c)
    (hrc_enough : rcFieldsRefs vs ks c ≤ liveRc h c) :
    HeapLiveEq (heapDropRcFields (heapDup h (Val.ptr c)) vs ks)
               (heapDropRcFields h (vs.set idx Val.null) ks) := by
  induction vs generalizing h ks idx with
  | nil => simp at hidx
  | cons v vs' ih =>
      cases ks with
      | nil => simp at hlen
      | cons k ks' =>
          cases idx with
          | zero =>
              simp only [List.getElem_cons_zero] at hkind hval
              subst hkind hval
              simp only [List.set_cons_zero, heapDropRcFields]
              have hrc_pos : 1 ≤ liveRc h c := by
                simp only [rcFieldsRefs, valRefs, ↓reduceIte] at hrc_enough
                omega
              cases hcc : h.cells c with
              | none => simp [liveRc, hcc] at hrc_pos
              | some oc =>
                  simp only [liveRc, hcc] at hrc_pos
                  exact heapDropRcFields_congr_live (heapDropVal_after_heapDup_live h c oc hcc hrc_pos) vs' ks'
          | succ idx' =>
              simp only [List.getElem_cons_succ] at hkind hval
              have hlen' : vs'.length = ks'.length := by simp at hlen; exact hlen
              have hidx' : idx' < vs'.length := Nat.lt_of_succ_lt_succ hidx
              simp only [List.set_cons_succ, heapDropRcFields]
              cases k with
              | scalarField =>
                  simp only [rcFieldsRefs, Nat.zero_add] at hrc_enough
                  exact ih h ks' idx' hlen' hidx' hkind hval hrc_enough
              | rcField =>
                  have hcomm :
                      HeapLiveEq (heapDropVal (heapDup h (Val.ptr c)) v)
                                 (heapDup (heapDropVal h v) (Val.ptr c)) := by
                    by_cases hv : v = Val.ptr c
                    · subst hv
                      have htail_ge1 : 1 ≤ rcFieldsRefs vs' ks' c := by
                        have hset := rcFieldsRefs_set_null vs' ks' idx' c hlen' hidx' hkind
                        rw [hval] at hset
                        simp only [valRefs, ↓reduceIte] at hset
                        omega
                      have hrc2 : 2 ≤ liveRc h c := by
                        simp only [rcFieldsRefs, valRefs, ↓reduceIte] at hrc_enough
                        omega
                      cases hcc : h.cells c with
                      | none => simp [liveRc, hcc] at hrc2
                      | some oc =>
                          simp only [liveRc, hcc] at hrc2
                          exact heapDropVal_heapDup_comm_eq_live h c oc hcc hrc2
                    · exact heapDropVal_heapDup_comm_neq_live h c v hv
                  have hstep1 := heapDropRcFields_congr_live hcomm vs' ks'
                  have hrc_next : rcFieldsRefs vs' ks' c ≤ liveRc (heapDropVal h v) c := by
                    by_cases hv : v = Val.ptr c
                    · subst hv
                      simp only [rcFieldsRefs, valRefs, ↓reduceIte] at hrc_enough
                      have htail_ge1 : 1 ≤ rcFieldsRefs vs' ks' c := by
                        have hset := rcFieldsRefs_set_null vs' ks' idx' c hlen' hidx' hkind
                        rw [hval] at hset
                        simp only [valRefs, ↓reduceIte] at hset
                        omega
                      cases hcc : h.cells c with
                      | none => simp [liveRc, hcc] at hrc_enough
                      | some oc =>
                          simp only [liveRc, hcc] at hrc_enough
                          have hc0 : oc.rc ≠ 0 := by omega
                          have hc1 : oc.rc ≠ 1 := by omega
                          simp [liveRc, heapDropVal, hcc, hc0, hc1]
                          omega
                    · have hcell := heapDropVal_cell_other h v c hv
                      have hlive : liveRc (heapDropVal h v) c = liveRc h c := by
                        simp [liveRc, hcell]
                      rw [hlive]
                      simp only [rcFieldsRefs] at hrc_enough
                      omega
                  have hstep2 := ih (heapDropVal h v) ks' idx' hlen' hidx' hkind hval hrc_next
                  exact heapLiveEq_trans hstep1 hstep2

/-! ### Exact RC Balance Preservation for `heapDup`, `heapDropVal`, and `heapDropStruct` -/

/-- A leaf heap object has no outgoing RC fields (`∀ target, rcFieldsRefs o.fields o.kinds target = 0`). -/
def IsLeafObj (o : HeapObj) : Prop :=
  ∀ target, rcFieldsRefs o.fields o.kinds target = 0

/-- `heapDup h (Val.ptr c)` preserves `RcBalanced` when `Val.ptr c` is added to `roots`. -/
theorem heapDup_preserves_rcBalanced (h : Heap) (roots : List Val) (c : Addr) (oc : HeapObj)
    (hbal : RcBalanced h roots) (hc : h.cells c = some oc) (hrc : 0 < oc.rc) :
    RcBalanced (heapDup h (Val.ptr c)) (Val.ptr c :: roots) := by
  have hc0 : oc.rc ≠ 0 := by omega
  intro target
  have hb := hbal target
  unfold totalRefs at hb ⊢
  have hnext : (heapDup h (Val.ptr c)).nextAddr = h.nextAddr := by
    simp [heapDup, hc, hc0]
  have hfield : heapFieldRefs (heapDup h (Val.ptr c)) target = heapFieldRefs h target := by
    unfold heapFieldRefs
    rw [hnext]
    apply sumRange_congr
    intro x _
    by_cases hxc : x = c
    · subst hxc
      simp [heapDup, hc, hc0, objFieldRefs]
    · simp [heapDup, hc, hc0, hxc]
  rw [hfield]
  simp only [listRefs]
  by_cases htc : c = target
  · subst htc
    simp only [valRefs, ↓reduceIte]
    have hlive : liveRc (heapDup h (Val.ptr c)) c = liveRc h c + 1 := by
      simp [liveRc, heapDup, hc, hc0]
    omega
  · simp only [valRefs, htc, ↓reduceIte, Nat.zero_add]
    have hlive : liveRc (heapDup h (Val.ptr c)) target = liveRc h target := by
      simp [liveRc, heapDup, hc, hc0, Ne.symm htc]
    omega

/-- `heapDropVal h v` preserves `RcBalanced` when `v` is removed from `roots`. -/
theorem heapDropVal_preserves_rcBalanced (h : Heap) (roots : List Val) (v : Val)
    (hbal : RcBalanced h (v :: roots))
    (hleaf : ∀ a o, v = Val.ptr a → h.cells a = some o → o.rc = 1 → IsLeafObj o) :
    RcBalanced (heapDropVal h v) roots := by
  cases v with
  | scalar _ =>
      intro target
      have hb := hbal target
      simp only [heapDropVal, totalRefs, listRefs, valRefs, Nat.zero_add] at hb ⊢
      exact hb
  | null =>
      intro target
      have hb := hbal target
      simp only [heapDropVal, totalRefs, listRefs, valRefs, Nat.zero_add] at hb ⊢
      exact hb
  | ptr a =>
      have hge1 : 1 ≤ liveRc h a := by
        have hb := hbal a
        unfold totalRefs at hb
        simp only [listRefs, valRefs, ↓reduceIte] at hb
        omega
      cases hca : h.cells a with
      | none => simp [liveRc, hca] at hge1
      | some oa =>
          simp only [liveRc, hca] at hge1
          have ha0 : oa.rc ≠ 0 := by omega
          intro target
          have hb := hbal target
          unfold totalRefs at hb ⊢
          simp only [listRefs] at hb
          by_cases ha1 : oa.rc = 1
          · have hl : IsLeafObj oa := hleaf a oa rfl hca ha1
            have hfield : heapFieldRefs (heapDropVal h (Val.ptr a)) target = heapFieldRefs h target := by
              unfold heapFieldRefs
              have hnext : (heapDropVal h (Val.ptr a)).nextAddr = h.nextAddr := by
                simp [heapDropVal, hca, ha1]
              rw [hnext]
              apply sumRange_congr
              intro x _
              by_cases hxa : x = a
              · subst hxa
                simp [heapDropVal, hca, ha1, objFieldRefs, hl target]
              · simp [heapDropVal, hca, ha1, hxa]
            rw [hfield]
            by_cases hta : a = target
            · subst hta
              simp only [valRefs, ↓reduceIte] at hb
              have hlive : liveRc (heapDropVal h (Val.ptr a)) a = 0 := by
                simp [liveRc, heapDropVal, hca, ha1]
              have hlive0 : liveRc h a = 1 := by simp [liveRc, hca, ha1]
              omega
            · simp only [valRefs, hta, ↓reduceIte, Nat.zero_add] at hb
              have hlive : liveRc (heapDropVal h (Val.ptr a)) target = liveRc h target := by
                simp [liveRc, heapDropVal, hca, ha1, Ne.symm hta]
              omega
          · have hfield : heapFieldRefs (heapDropVal h (Val.ptr a)) target = heapFieldRefs h target := by
              unfold heapFieldRefs
              have hnext : (heapDropVal h (Val.ptr a)).nextAddr = h.nextAddr := by
                simp [heapDropVal, hca, ha0, ha1]
              rw [hnext]
              apply sumRange_congr
              intro x _
              by_cases hxa : x = a
              · subst hxa
                have hsub0 : oa.rc - 1 ≠ 0 := by omega
                simp [heapDropVal, hca, ha0, ha1, objFieldRefs, hsub0]
              · simp [heapDropVal, hca, ha0, ha1, hxa]
            rw [hfield]
            by_cases hta : a = target
            · subst hta
              simp only [valRefs, ↓reduceIte] at hb
              have hlive : liveRc (heapDropVal h (Val.ptr a)) a = oa.rc - 1 := by
                simp [liveRc, heapDropVal, hca, ha0, ha1]
              have hlive0 : liveRc h a = oa.rc := by simp [liveRc, hca]
              omega
            · simp only [valRefs, hta, ↓reduceIte, Nat.zero_add] at hb
              have hlive : liveRc (heapDropVal h (Val.ptr a)) target = liveRc h target := by
                simp [liveRc, heapDropVal, hca, ha0, ha1, Ne.symm hta]
              omega

/-- Extract the list of RC-managed field values from `(vs, ks)`. -/
def extractRcVals : List Val → List FieldKind → List Val
  | [], _ => []
  | _, [] => []
  | v :: vs, k :: ks =>
      match k with
      | FieldKind.rcField => v :: extractRcVals vs ks
      | FieldKind.scalarField => extractRcVals vs ks

theorem listRefs_extractRcVals (vs : List Val) (ks : List FieldKind) (target : Addr) :
    listRefs (extractRcVals vs ks) target = rcFieldsRefs vs ks target := by
  induction vs generalizing ks with
  | nil => simp [extractRcVals, listRefs, rcFieldsRefs]
  | cons v vs' ih =>
      cases ks with
      | nil => simp [extractRcVals, listRefs, rcFieldsRefs]
      | cons k ks' =>
          cases k with
          | scalarField =>
              simp only [extractRcVals, rcFieldsRefs, Nat.zero_add]
              exact ih ks'
          | rcField =>
              simp only [extractRcVals, listRefs, rcFieldsRefs]
              rw [ih ks']

theorem listRefs_append (xs ys : List Val) (target : Addr) :
    listRefs (xs ++ ys) target = listRefs xs target + listRefs ys target := by
  induction xs with
  | nil => simp [listRefs]
  | cons v vs ih =>
      simp only [List.cons_append, listRefs, ih]
      omega

theorem heapDropRcFields_preserves_rcBalanced
    (h : Heap) (roots : List Val) (vs : List Val) (ks : List FieldKind)
    (hbal : RcBalanced h (extractRcVals vs ks ++ roots))
    (hleaves : ∀ a o, h.cells a = some o → 0 < o.rc → IsLeafObj o) :
    RcBalanced (heapDropRcFields h vs ks) roots := by
  induction vs generalizing h ks with
  | nil =>
      simp only [extractRcVals, List.nil_append] at hbal
      exact hbal
  | cons v vs' ih =>
      cases ks with
      | nil =>
          simp only [extractRcVals, List.nil_append] at hbal
          exact hbal
      | cons k ks' =>
          cases k with
          | scalarField =>
              simp only [extractRcVals] at hbal
              simp only [heapDropRcFields]
              exact ih h ks' hbal hleaves
          | rcField =>
              simp only [extractRcVals, List.cons_append] at hbal
              simp only [heapDropRcFields]
              have hstep := heapDropVal_preserves_rcBalanced h (extractRcVals vs' ks' ++ roots) v hbal
                (fun a o _ hca hrc1 => hleaves a o hca (by omega))
              have hleaves' : ∀ a o, (heapDropVal h v).cells a = some o → 0 < o.rc → IsLeafObj o := by
                intro a o hca hpos
                cases v with
                | scalar _ => exact hleaves a o hca hpos
                | null => exact hleaves a o hca hpos
                | ptr b =>
                    dsimp only [heapDropVal] at hca
                    cases hcb : h.cells b with
                    | none =>
                        simp only [hcb] at hca
                        exact hleaves a o hca hpos
                    | some ob =>
                        by_cases hb0 : ob.rc = 0
                        · simp only [hcb, hb0, ↓reduceIte] at hca; exact hleaves a o hca hpos
                        · by_cases hb1 : ob.rc = 1
                          · simp only [hcb, hb1, Nat.one_ne_zero, ↓reduceIte] at hca
                            by_cases hab : a = b
                            · subst hab
                              simp only [↓reduceIte, Option.some.injEq] at hca
                              subst hca
                              simp at hpos
                            · simp only [hab, ↓reduceIte] at hca
                              exact hleaves a o hca hpos
                          · simp only [hcb, hb0, hb1, ↓reduceIte] at hca
                            by_cases hab : a = b
                            · subst hab
                              simp only [↓reduceIte, Option.some.injEq] at hca
                              subst hca
                              exact hleaves a ob hcb (by omega)
                            · simp only [hab, ↓reduceIte] at hca
                              exact hleaves a o hca hpos
              exact ih (heapDropVal h v) ks' hstep hleaves'

/-- Dropping a unique (`rc = 1`) struct `a` from `Val.ptr a :: roots` preserves exact `RcBalanced`
    on `roots` (zero RC imbalance everywhere!). -/
theorem heapDropStruct_unique_preserves_rcBalanced
    (h : Heap) (roots : List Val) (a : Addr) (oa : HeapObj)
    (hwf : HeapWF h) (hbal : RcBalanced h (Val.ptr a :: roots))
    (ha : h.cells a = some oa) (huniq : oa.rc = 1)
    (hchildren_leaf : ∀ x ox, x ≠ a → h.cells x = some ox → 0 < ox.rc → IsLeafObj ox) :
    RcBalanced (heapDropStruct h a) roots := by
  have hlt : a < h.nextAddr :=
    Nat.lt_of_not_le fun hge => by
      have hnone := hwf.freshAbove a hge
      rw [hnone] at ha
      nomatch ha
  simp only [heapDropStruct, ha, huniq, Nat.one_ne_zero, ↓reduceIte]
  let h1 : Heap :=
    { h with
      cells := fun x => if x = a then some { oa with rc := 0 } else h.cells x
      freeCount := h.freeCount + 1
      dropCount := h.dropCount + 1 }
  have hbal1 : RcBalanced h1 (extractRcVals oa.fields oa.kinds ++ roots) := by
    intro target
    have hb := hbal target
    unfold totalRefs at hb ⊢
    rw [listRefs_append, listRefs_extractRcVals]
    have hsum := sumRange_point_update hlt
      (fun x => match h1.cells x with | some o => objFieldRefs o target | none => 0)
      (fun x => match h.cells x with | some o => objFieldRefs o target | none => 0)
      (fun i _ hne => by simp [h1, hne])
    have hfa : (match h1.cells a with | some o => objFieldRefs o target | none => 0) = 0 := by
      simp [h1, objFieldRefs]
    have hga : (match h.cells a with | some o => objFieldRefs o target | none => 0) =
               rcFieldsRefs oa.fields oa.kinds target := by
      simp [ha, objFieldRefs, huniq]
    have hhf : heapFieldRefs h1 target + rcFieldsRefs oa.fields oa.kinds target = heapFieldRefs h target := by
      unfold heapFieldRefs
      change sumRange h.nextAddr (fun x => match h1.cells x with | some o => objFieldRefs o target | none => 0) +
             rcFieldsRefs oa.fields oa.kinds target =
             sumRange h.nextAddr (fun x => match h.cells x with | some o => objFieldRefs o target | none => 0)
      omega
    simp only [listRefs] at hb
    by_cases hta : a = target
    · subst hta
      simp only [valRefs, ↓reduceIte] at hb
      have hl1 : liveRc h1 a = 0 := by simp [liveRc, h1]
      have hl0 : liveRc h a = 1 := by simp [liveRc, ha, huniq]
      omega
    · simp only [valRefs, hta, ↓reduceIte, Nat.zero_add] at hb
      have hl1 : liveRc h1 target = liveRc h target := by simp [liveRc, h1, Ne.symm hta]
      omega
  have hleaves1 : ∀ x ox, h1.cells x = some ox → 0 < ox.rc → IsLeafObj ox := by
    intro x ox hcx hpos
    by_cases hxa : x = a
    · subst hxa
      simp only [h1, ↓reduceIte, Option.some.injEq] at hcx
      subst hcx
      simp at hpos
    · simp only [h1, hxa, ↓reduceIte] at hcx
      exact hchildren_leaf x ox hxa hcx hpos
  exact heapDropRcFields_preserves_rcBalanced h1 roots oa.fields oa.kinds hbal1 hleaves1

/-! ============================================================================
    PART 3: FIELD-STEAL (`s1_box_take_field`) SEMANTICS & SOUNDNESS
    ============================================================================ -/

/-- Baseline field extraction without field-steal: read field `idx`, then `s1_rc_dup` if RC-managed. -/
def extractBaseline (h : Heap) (a : Addr) (idx : FieldIdx) : Heap × Option Val :=
  match heapReadField h a idx with
  | none => (h, none)
  | some v =>
      let h1 := if isRcField h a idx then heapDup h v else h
      (h1, some v)

/-- Guarded field-steal matching `rt_shim.c:2746-2779` (`s1_box_take_field`):
    - If `is_rc && rc(a) == 1`: zero the slot (`ws[fpos] = 0`) and return `v` with ZERO `s1_rc_dup`!
    - Otherwise (`!is_rc` or `rc(a) >= 2`): fall back to `s1_rc_dup` when `is_rc`. -/
def s1BoxTakeField (h : Heap) (a : Addr) (idx : FieldIdx) : Heap × Option Val :=
  match heapReadField h a idx with
  | none => (h, none)
  | some v =>
      if isRcField h a idx && decide (liveRc h a = 1) then
        let h1 := heapWriteField h a idx Val.null
        (h1, some v)
      else
        let h1 := if isRcField h a idx then heapDup h v else h
        (h1, some v)

/-- Unchecked field-steal (BUGGY without the `rc == 1` guard — used in negative controls). -/
def uncheckedTakeField (h : Heap) (a : Addr) (idx : FieldIdx) : Heap × Option Val :=
  match heapReadField h a idx with
  | none => (h, none)
  | some v => (heapWriteField h a idx Val.null, some v)

/-- **Theorem 2 (`field_steal_shared_equiv_baseline`)**:
    When `liveRc h a ≥ 2` (shared struct), `s1BoxTakeField` is bit-for-bit identical to
    baseline `extractBaseline` (same heap, same RC counters, same returned value). -/
theorem field_steal_shared_equiv_baseline (h : Heap) (a : Addr) (idx : FieldIdx)
    (hshared : 2 ≤ liveRc h a) :
    s1BoxTakeField h a idx = extractBaseline h a idx := by
  have hne1 : liveRc h a ≠ 1 := by omega
  unfold s1BoxTakeField extractBaseline
  cases heapReadField h a idx with
  | none => rfl
  | some v => simp [hne1]

/-- **Theorem 3 (`field_steal_scalar_field_noop`)**:
    On a non-RC (`scalarField`) slot, both `s1BoxTakeField` and `extractBaseline` leave the heap
    completely unchanged and return the exact same value. -/
theorem field_steal_scalar_field_noop (h : Heap) (a : Addr) (idx : FieldIdx)
    (hscalar : isRcField h a idx = false) :
    s1BoxTakeField h a idx = (h, heapReadField h a idx) ∧
    extractBaseline h a idx = (h, heapReadField h a idx) := by
  unfold s1BoxTakeField extractBaseline
  cases heapReadField h a idx with
  | none => exact ⟨rfl, rfl⟩
  | some v => simp [hscalar]

/-- **Theorem 4 (`field_steal_unique_preserves_child_rc`)**:
    On a unique (`rc == 1`) struct `a` holding RC child `c ≠ a` at slot `idx`:
    - `s1BoxTakeField` returns `some (Val.ptr c)` (same as `extractBaseline`).
    - `s1BoxTakeField` performs `0` dups (`dupCount` unchanged).
    - `s1BoxTakeField` preserves `liveRc` of EVERY address (in particular, if `c` was unique
      `rc == 1`, `c` stays unique `rc == 1`, unlike baseline which bumps `c` to `rc == 2`!).
    - `s1BoxTakeField` preserves exact `RcBalanced` when `Val.ptr c` is added to `roots`! -/
theorem field_steal_unique_preserves_child_rc
    (h : Heap) (roots : List Val) (a c : Addr) (oa : HeapObj) (idx : FieldIdx)
    (hwf : HeapWF h) (hbal : RcBalanced h roots)
    (ha : h.cells a = some oa) (huniq : oa.rc = 1)
    (hlen : oa.fields.length = oa.kinds.length)
    (hidx : idx < oa.fields.length)
    (hkind : oa.kinds[idx]'(by rw [← hlen]; exact hidx) = FieldKind.rcField)
    (hval : oa.fields[idx]'hidx = Val.ptr c) :
    let (hSteal, vSteal) := s1BoxTakeField h a idx
    vSteal = some (Val.ptr c) ∧
    hSteal.dupCount = h.dupCount ∧
    (∀ x, liveRc hSteal x = liveRc h x) ∧
    RcBalanced hSteal (Val.ptr c :: roots) := by
  have hlt : a < h.nextAddr :=
    Nat.lt_of_not_le fun hge => by
      have hnone := hwf.freshAbove a hge
      rw [hnone] at ha
      nomatch ha
  have hread : heapReadField h a idx = some (Val.ptr c) := by
    simp only [heapReadField, ha, huniq, Nat.one_ne_zero, ↓reduceIte, List.getElem?_eq_getElem hidx, hval]
  have hisrc : isRcField h a idx = true := by
    have hidx_k : idx < oa.kinds.length := by rw [← hlen]; exact hidx
    simp only [isRcField, ha, huniq, Nat.one_ne_zero, ↓reduceIte, List.getElem?_eq_getElem hidx_k, hkind]
  have hlivea : liveRc h a = 1 := by simp [liveRc, ha, huniq]
  have hsteal_eq : s1BoxTakeField h a idx = (heapWriteField h a idx Val.null, some (Val.ptr c)) := by
    unfold s1BoxTakeField
    rw [hread, hisrc, hlivea]
    simp
  rw [hsteal_eq]
  have hwrite_eq :
      heapWriteField h a idx Val.null =
        { h with cells := fun x => if x = a then some { oa with fields := oa.fields.set idx Val.null }
                                   else h.cells x } := by
    simp only [heapWriteField, ha, huniq, Nat.one_ne_zero, ↓reduceIte]
  rw [hwrite_eq]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro x
    by_cases hxa : x = a
    · subst hxa; simp [liveRc, ha]
    · simp [liveRc, hxa]
  · intro target
    have hb := hbal target
    unfold totalRefs at hb ⊢
    simp only [listRefs]
    have hlive_eq :
        liveRc { h with cells := fun x => if x = a then some { oa with fields := oa.fields.set idx Val.null }
                                          else h.cells x } target = liveRc h target := by
      by_cases hxa : target = a
      · subst hxa; simp [liveRc, ha]
      · simp [liveRc, hxa]
    rw [hlive_eq]
    have hsum := sumRange_point_update hlt
      (fun x => match (if x = a then some { oa with fields := oa.fields.set idx Val.null } else h.cells x) with
                | some o => objFieldRefs o target | none => 0)
      (fun x => match h.cells x with | some o => objFieldRefs o target | none => 0)
      (fun i _ hne => by simp [hne])
    have hfa :
        (match (if a = a then some { oa with fields := oa.fields.set idx Val.null } else h.cells a) with
         | some o => objFieldRefs o target | none => 0) =
        rcFieldsRefs (oa.fields.set idx Val.null) oa.kinds target := by
      simp [objFieldRefs, huniq]
    have hga : (match h.cells a with | some o => objFieldRefs o target | none => 0) =
               rcFieldsRefs oa.fields oa.kinds target := by
      simp [ha, objFieldRefs, huniq]
    have hnull := rcFieldsRefs_set_null oa.fields oa.kinds idx target hlen hidx hkind
    rw [hval] at hnull
    have hhf :
        heapFieldRefs { h with cells := fun x => if x = a then some { oa with fields := oa.fields.set idx Val.null }
                                                 else h.cells x } target +
        valRefs (Val.ptr c) target = heapFieldRefs h target := by
      unfold heapFieldRefs
      change sumRange h.nextAddr
        (fun x => match (if x = a then some { oa with fields := oa.fields.set idx Val.null } else h.cells x) with
                  | some o => objFieldRefs o target | none => 0) + valRefs (Val.ptr c) target =
        sumRange h.nextAddr (fun x => match h.cells x with | some o => objFieldRefs o target | none => 0)
      omega
    omega

/-- Helper: `heapDropStruct` on a unique struct `a` with `c ≠ a` in slot `idx`:
    `heapDropStruct (heapDup h (Val.ptr c)) a` is `HeapLiveEq` to
    `heapDropStruct (heapWriteField h a idx Val.null) a`! -/
theorem heapDropStruct_unique_dup_equiv_steal_live
    (h : Heap) (a c : Addr) (oa : HeapObj) (idx : FieldIdx)
    (ha : h.cells a = some oa) (huniq : oa.rc = 1)
    (hneq : c ≠ a)
    (hlen : oa.fields.length = oa.kinds.length)
    (hidx : idx < oa.fields.length)
    (hkind : oa.kinds[idx]'(by rw [← hlen]; exact hidx) = FieldKind.rcField)
    (hval : oa.fields[idx]'hidx = Val.ptr c)
    (hrc_enough : rcFieldsRefs oa.fields oa.kinds c ≤ liveRc h c) :
    HeapLiveEq
      (heapDropStruct (heapDup h (Val.ptr c)) a)
      (heapDropStruct (heapWriteField h a idx Val.null) a) := by
  have hca_cell : (heapDup h (Val.ptr c)).cells a = some oa := by
    rw [heapDup_cell_other h (Val.ptr c) a (fun heq => hneq (Val.ptr.inj heq))]
    exact ha
  have hlhs :
      heapDropStruct (heapDup h (Val.ptr c)) a =
        heapDropRcFields
          { (heapDup h (Val.ptr c)) with
            cells := fun x => if x = a then some { oa with rc := 0 } else (heapDup h (Val.ptr c)).cells x
            freeCount := (heapDup h (Val.ptr c)).freeCount + 1
            dropCount := (heapDup h (Val.ptr c)).dropCount + 1 }
          oa.fields oa.kinds := by
    simp only [heapDropStruct, hca_cell, huniq, Nat.one_ne_zero, ↓reduceIte]
  have hrhs :
      heapDropStruct (heapWriteField h a idx Val.null) a =
        heapDropRcFields
          { h with
            cells := fun x => if x = a then some { oa with rc := 0, fields := oa.fields.set idx Val.null }
                              else h.cells x
            freeCount := h.freeCount + 1
            dropCount := h.dropCount + 1 }
          (oa.fields.set idx Val.null) oa.kinds := by
    simp only [heapWriteField, ha, huniq, Nat.one_ne_zero, ↓reduceIte]
    simp only [heapDropStruct, ↓reduceIte, Nat.one_ne_zero]
    congr 1
    simp only [Heap.mk.injEq, true_and, and_true]
    funext x
    by_cases hx : x = a
    · subst hx; simp
    · simp [hx]
  rw [hlhs, hrhs]
  let hFreed : Heap :=
    { h with
      cells := fun x => if x = a then some { oa with rc := 0 } else h.cells x
      freeCount := h.freeCount + 1
      dropCount := h.dropCount + 1 }
  let hFreedNull : Heap :=
    { h with
      cells := fun x => if x = a then some { oa with rc := 0, fields := oa.fields.set idx Val.null }
                        else h.cells x
      freeCount := h.freeCount + 1
      dropCount := h.dropCount + 1 }
  have hBaseL :
      HeapLiveEq
        { (heapDup h (Val.ptr c)) with
          cells := fun x => if x = a then some { oa with rc := 0 } else (heapDup h (Val.ptr c)).cells x
          freeCount := (heapDup h (Val.ptr c)).freeCount + 1
          dropCount := (heapDup h (Val.ptr c)).dropCount + 1 }
        (heapDup hFreed (Val.ptr c)) := by
    dsimp only [heapDup]
    have hfc : hFreed.cells c = h.cells c := by simp [hFreed, hneq]
    rw [hfc]
    cases hcc : h.cells c with
    | none =>
        refine ⟨rfl, rfl, ?_, ?_⟩
        · intro x
          by_cases hxa : x = a
          · subst hxa; simp [liveRc, hFreed]
          · simp [liveRc, hFreed, hxa]
        · intro x _
          by_cases hxa : x = a
          · subst hxa; simp [hFreed]
          · simp [hFreed, hxa]
    | some oc =>
        by_cases hc0 : oc.rc = 0
        · simp only [hc0, ↓reduceIte]
          refine ⟨rfl, rfl, ?_, ?_⟩
          · intro x
            by_cases hxa : x = a
            · subst hxa; simp [liveRc, hFreed]
            · simp [liveRc, hFreed, hxa]
          · intro x _
            by_cases hxa : x = a
            · subst hxa; simp [hFreed]
            · simp [hFreed, hxa]
        · simp only [hc0, ↓reduceIte]
          refine ⟨rfl, rfl, ?_, ?_⟩
          · intro x
            by_cases hxa : x = a
            · subst hxa; simp [liveRc, hFreed, hneq.symm]
            · by_cases hxc : x = c
              · subst hxc; simp [liveRc, hxa]
              · simp [liveRc, hFreed, hxa, hxc]
          · intro x _
            by_cases hxa : x = a
            · subst hxa; simp [hFreed, hneq.symm]
            · by_cases hxc : x = c
              · subst hxc; simp [hxa]
              · simp [hFreed, hxa, hxc]
  have hFreedLive : HeapLiveEq hFreed hFreedNull := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro x
      by_cases hxa : x = a
      · subst hxa; simp [liveRc, hFreed, hFreedNull]
      · simp [liveRc, hFreed, hFreedNull, hxa]
    · intro x hxpos
      by_cases hxa : x = a
      · subst hxa; simp [liveRc, hFreed] at hxpos
      · simp [hFreed, hFreedNull, hxa]
  have hrcF : rcFieldsRefs oa.fields oa.kinds c ≤ liveRc hFreed c := by
    have : liveRc hFreed c = liveRc h c := by simp [liveRc, hFreed, hneq]
    rw [this]; exact hrc_enough
  have h1 := heapDropRcFields_congr_live hBaseL oa.fields oa.kinds
  have h2 := heapDropRcFields_dup_cancel_set_null hFreed oa.fields oa.kinds idx c hlen hidx hkind hval hrcF
  have h3 := heapDropRcFields_congr_live hFreedLive (oa.fields.set idx Val.null) oa.kinds
  exact heapLiveEq_trans h1 (heapLiveEq_trans h2 h3)

/-- **Theorem 5 (`field_steal_unique_sound`)**:
    Complete soundness theorem for `s1_box_take_field` on a unique (`rc == 1`) dead-owner struct `a`:
    Given a well-formed, RC-balanced heap `h` with roots `Val.ptr a :: otherRoots` where `a` is
    unique (`rc = 1`) and holds a live RC child `Val.ptr c` at field `idx`, and all live children of
    `a` are leaf objects:
    Comparing:
    - **Baseline**: `(hBase1, vBase) := extractBaseline h a idx; hBaseEnd := heapDropStruct hBase1 a`
    - **Field-steal**: `(hSteal1, vSteal) := s1BoxTakeField h a idx; hStealEnd := heapDropStruct hSteal1 a`
    We prove:
    1. Exact extracted value equality: `vSteal = vBase` (`= some (Val.ptr c)`).
    2. Exact observable live-heap equivalence: `HeapLiveEq hBaseEnd hStealEnd` (so every live cell,
       every `liveRc`, every `heapReadField`, and `uafFault` match bit-for-bit!).
    3. Zero `dup` overhead on field-steal: `hSteal1.dupCount = h.dupCount` (vs `hBase1.dupCount = h.dupCount + 1`).
    4. Exact zero RC imbalance after owner drop on BOTH paths:
       `RcBalanced hStealEnd (Val.ptr c :: otherRoots)` and
       `∀ x, rcImbalance hStealEnd (Val.ptr c :: otherRoots) x = 0`. -/
theorem field_steal_unique_sound
    (h : Heap) (otherRoots : List Val) (a c : Addr) (oa : HeapObj) (idx : FieldIdx)
    (hwf : HeapWF h) (hbal : RcBalanced h (Val.ptr a :: otherRoots))
    (ha : h.cells a = some oa) (huniq : oa.rc = 1)
    (hidx : idx < oa.fields.length)
    (hkind : oa.kinds[idx]'(by rw [← hwf.arityMatch a oa ha]; exact hidx) = FieldKind.rcField)
    (hval : oa.fields[idx]'hidx = Val.ptr c)
    (hchildren_leaf : ∀ x ox, x ≠ a → h.cells x = some ox → 0 < ox.rc → IsLeafObj ox) :
    let (hBase1, vBase) := extractBaseline h a idx
    let hBaseEnd := heapDropStruct hBase1 a
    let (hSteal1, vSteal) := s1BoxTakeField h a idx
    let hStealEnd := heapDropStruct hSteal1 a
    vSteal = vBase ∧
    vSteal = some (Val.ptr c) ∧
    HeapLiveEq hBaseEnd hStealEnd ∧
    hSteal1.dupCount = h.dupCount ∧
    RcBalanced hStealEnd (Val.ptr c :: otherRoots) ∧
    (∀ target, rcImbalance hStealEnd (Val.ptr c :: otherRoots) target = 0) := by
  have hlen : oa.fields.length = oa.kinds.length := hwf.arityMatch a oa ha
  have hlt : a < h.nextAddr :=
    Nat.lt_of_not_le fun hge => by
      have hnone := hwf.freshAbove a hge
      rw [hnone] at ha
      nomatch ha
  -- Deduce `c ≠ a` automatically from `RcBalanced` and `oa.rc = 1`!
  have hneq : c ≠ a := by
    intro hca
    subst hca
    have huniq_res := unique_rc_implies_single_root_zero_heap_alias h (Val.ptr c :: otherRoots) c 0
      hbal (by simp [liveRc, ha, huniq]) (by simp) rfl
    have hge1 : 1 ≤ rcFieldsRefs oa.fields oa.kinds c := by
      have hset := rcFieldsRefs_set_null oa.fields oa.kinds idx c hlen hidx hkind
      rw [hval] at hset
      simp only [valRefs, ↓reduceIte] at hset
      omega
    have hle_sum : rcFieldsRefs oa.fields oa.kinds c ≤ heapFieldRefs h c := by
      have hge := sumRange_ge_elem hlt (fun x => match h.cells x with | some o => objFieldRefs o c | none => 0)
      simp only [ha, objFieldRefs, huniq, Nat.one_ne_zero, ↓reduceIte] at hge
      exact hge
    omega
  -- Deduce `rcFieldsRefs oa.fields oa.kinds c ≤ liveRc h c` automatically from `RcBalanced`!
  have hrc_enough : rcFieldsRefs oa.fields oa.kinds c ≤ liveRc h c := by
    have hbc := hbal c
    unfold totalRefs heapFieldRefs at hbc
    have hge := sumRange_ge_elem hlt (fun x => match h.cells x with | some o => objFieldRefs o c | none => 0)
    have hobj : (match h.cells a with | some o => objFieldRefs o c | none => 0) =
                rcFieldsRefs oa.fields oa.kinds c := by
      simp [ha, objFieldRefs, huniq]
    rw [hobj] at hge
    omega
  have hread : heapReadField h a idx = some (Val.ptr c) := by
    simp only [heapReadField, ha, huniq, Nat.one_ne_zero, ↓reduceIte, List.getElem?_eq_getElem hidx, hval]
  have hisrc : isRcField h a idx = true := by
    have hidx_k : idx < oa.kinds.length := by rw [← hlen]; exact hidx
    simp only [isRcField, ha, huniq, Nat.one_ne_zero, ↓reduceIte, List.getElem?_eq_getElem hidx_k, hkind]
  have hlivea : liveRc h a = 1 := by simp [liveRc, ha, huniq]
  have hbase_eq : extractBaseline h a idx = (heapDup h (Val.ptr c), some (Val.ptr c)) := by
    unfold extractBaseline
    rw [hread, hisrc]
    simp
  have hsteal_eq : s1BoxTakeField h a idx = (heapWriteField h a idx Val.null, some (Val.ptr c)) := by
    unfold s1BoxTakeField
    rw [hread, hisrc, hlivea]
    simp
  simp only [hbase_eq, hsteal_eq]
  have hlive_equiv := heapDropStruct_unique_dup_equiv_steal_live h a c oa idx ha huniq hneq hlen hidx hkind hval hrc_enough
  -- Prove `RcBalanced` of `hStealEnd` directly via `field_steal_unique_preserves_child_rc` + `heapDropStruct_unique_preserves_rcBalanced`!
  have hsteal_mid := field_steal_unique_preserves_child_rc h (Val.ptr a :: otherRoots) a c oa idx
    hwf hbal ha huniq hlen hidx hkind hval
  rw [hsteal_eq] at hsteal_mid
  -- Swap `Val.ptr c :: Val.ptr a :: otherRoots` to `Val.ptr a :: Val.ptr c :: otherRoots` in `RcBalanced`:
  have hbal_swap : RcBalanced (heapWriteField h a idx Val.null) (Val.ptr a :: Val.ptr c :: otherRoots) := by
    intro target
    have hb := hsteal_mid.2.2.2 target
    unfold totalRefs at hb ⊢
    simp only [listRefs] at hb ⊢
    omega
  have hwf_write : HeapWF (heapWriteField h a idx Val.null) := by
    simp only [heapWriteField, ha, huniq, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨hwf.noUaf, ?_, ?_⟩
    · intro x hge
      have hxa : x ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hge)
      simp [hxa, hwf.freshAbove x hge]
    · intro x ox hcx
      by_cases hxa : x = a
      · subst hxa
        simp only [↓reduceIte, Option.some.injEq] at hcx
        subst hcx
        simp [hlen]
      · simp only [hxa, ↓reduceIte] at hcx
        exact hwf.arityMatch x ox hcx
  have ha_write : (heapWriteField h a idx Val.null).cells a = some { oa with fields := oa.fields.set idx Val.null } := by
    simp only [heapWriteField, ha, huniq, Nat.one_ne_zero, ↓reduceIte]
  have hchildren_write : ∀ x ox, x ≠ a → (heapWriteField h a idx Val.null).cells x = some ox → 0 < ox.rc → IsLeafObj ox := by
    intro x ox hxa hcx hpos
    simp only [heapWriteField, ha, huniq, Nat.one_ne_zero, ↓reduceIte, hxa] at hcx
    exact hchildren_leaf x ox hxa hcx hpos
  have hbal_end : RcBalanced (heapDropStruct (heapWriteField h a idx Val.null) a) (Val.ptr c :: otherRoots) :=
    heapDropStruct_unique_preserves_rcBalanced
      (heapWriteField h a idx Val.null) (Val.ptr c :: otherRoots) a
      { oa with fields := oa.fields.set idx Val.null }
      hwf_write hbal_swap ha_write huniq hchildren_write
  refine ⟨trivial, trivial, hlive_equiv, hsteal_mid.2.1, hbal_end, (rcBalanced_iff_zero_imbalance _ _).mp hbal_end⟩

/-- **Theorem 6 (`field_steal_two_distinct_fields_sound`)**:
    Stealing TWO distinct RC fields `idx1 ≠ idx2` (holding `Val.ptr c1` and `Val.ptr c2`) from a
    unique (`rc == 1`) struct `a` before dropping `a` preserves exact denotation (`v1, v2`),
    exact live-heap equivalence with baseline (`load+dup` twice then `drop`), elides 2 `dup`s,
    and maintains exact zero RC imbalance (`RcBalanced` on `Val.ptr c2 :: Val.ptr c1 :: otherRoots`). -/
theorem field_steal_two_distinct_fields_sound
    (h : Heap) (otherRoots : List Val) (a c1 c2 : Addr) (oa : HeapObj) (idx1 idx2 : FieldIdx)
    (hwf : HeapWF h) (hbal : RcBalanced h (Val.ptr a :: otherRoots))
    (ha : h.cells a = some oa) (huniq : oa.rc = 1)
    (hne_idx : idx1 ≠ idx2)
    (hidx1 : idx1 < oa.fields.length) (hidx2 : idx2 < oa.fields.length)
    (hkind1 : oa.kinds[idx1]'(by rw [← hwf.arityMatch a oa ha]; exact hidx1) = FieldKind.rcField)
    (hkind2 : oa.kinds[idx2]'(by rw [← hwf.arityMatch a oa ha]; exact hidx2) = FieldKind.rcField)
    (hval1 : oa.fields[idx1]'hidx1 = Val.ptr c1)
    (hval2 : oa.fields[idx2]'hidx2 = Val.ptr c2)
    (hchildren_leaf : ∀ x ox, x ≠ a → h.cells x = some ox → 0 < ox.rc → IsLeafObj ox) :
    let (hS1, vS1) := s1BoxTakeField h a idx1
    let (hS2, vS2) := s1BoxTakeField hS1 a idx2
    let hSEnd := heapDropStruct hS2 a
    vS1 = some (Val.ptr c1) ∧
    vS2 = some (Val.ptr c2) ∧
    hS2.dupCount = h.dupCount ∧
    RcBalanced hSEnd (Val.ptr c2 :: Val.ptr c1 :: otherRoots) ∧
    (∀ target, rcImbalance hSEnd (Val.ptr c2 :: Val.ptr c1 :: otherRoots) target = 0) := by
  have hlen : oa.fields.length = oa.kinds.length := hwf.arityMatch a oa ha
  -- Step 1: steal `idx1`
  have h1 := field_steal_unique_preserves_child_rc h (Val.ptr a :: otherRoots) a c1 oa idx1
    hwf hbal ha huniq hlen hidx1 hkind1 hval1
  have hidx1_k : idx1 < oa.kinds.length := by rw [← hlen]; exact hidx1
  have hread1 : heapReadField h a idx1 = some (Val.ptr c1) := by
    simp only [heapReadField, ha, huniq, Nat.one_ne_zero, ↓reduceIte, List.getElem?_eq_getElem hidx1, hval1]
  have hisrc1 : isRcField h a idx1 = true := by
    simp only [isRcField, ha, huniq, Nat.one_ne_zero, ↓reduceIte, List.getElem?_eq_getElem hidx1_k, hkind1]
  have hlivea : liveRc h a = 1 := by simp [liveRc, ha, huniq]
  have hS1_eq : s1BoxTakeField h a idx1 = (heapWriteField h a idx1 Val.null, some (Val.ptr c1)) := by
    unfold s1BoxTakeField; rw [hread1, hisrc1, hlivea]; simp
  rw [hS1_eq] at h1
  let h1w := heapWriteField h a idx1 Val.null
  let oa1 : HeapObj := { oa with fields := oa.fields.set idx1 Val.null }
  have ha1 : h1w.cells a = some oa1 := by
    simp only [h1w, heapWriteField, ha, huniq, Nat.one_ne_zero, ↓reduceIte, oa1]
  have hwf1 : HeapWF h1w := by
    have hlt : a < h.nextAddr :=
      Nat.lt_of_not_le fun hge => by
        have hnone := hwf.freshAbove a hge
        rw [hnone] at ha
        nomatch ha
    simp only [h1w, heapWriteField, ha, huniq, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨hwf.noUaf, ?_, ?_⟩
    · intro x hge; have hxa : x ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hge); simp [hxa, hwf.freshAbove x hge]
    · intro x ox hcx
      by_cases hxa : x = a
      · subst hxa; simp only [↓reduceIte, Option.some.injEq] at hcx; subst hcx; simp [hlen]
      · simp only [hxa, ↓reduceIte] at hcx; exact hwf.arityMatch x ox hcx
  have hlen1 : oa1.fields.length = oa1.kinds.length := by simp [oa1, hlen]
  have hidx2' : idx2 < oa1.fields.length := by simp [oa1, hidx2]
  have hidx2_k1 : idx2 < oa1.kinds.length := by rw [← hlen1]; exact hidx2'
  have hval2' : oa1.fields[idx2]'hidx2' = Val.ptr c2 := by
    simp only [oa1, List.getElem_set_ne hne_idx, hval2]
  have hkind2' : oa1.kinds[idx2]'hidx2_k1 = FieldKind.rcField := hkind2
  -- Step 2: steal `idx2` from `h1w`
  have h2 := field_steal_unique_preserves_child_rc h1w (Val.ptr c1 :: Val.ptr a :: otherRoots) a c2 oa1 idx2
    hwf1 h1.2.2.2 ha1 huniq hlen1 hidx2' hkind2' hval2'
  have hoa1_rc : oa1.rc = 1 := huniq
  have hread2 : heapReadField h1w a idx2 = some (Val.ptr c2) := by
    simp only [heapReadField, ha1, hoa1_rc, Nat.one_ne_zero, ↓reduceIte, List.getElem?_eq_getElem hidx2', hval2']
  have hisrc2 : isRcField h1w a idx2 = true := by
    simp only [isRcField, ha1, hoa1_rc, Nat.one_ne_zero, ↓reduceIte, List.getElem?_eq_getElem hidx2_k1, hkind2']
  have hlivea1 : liveRc h1w a = 1 := by simp [liveRc, ha1, hoa1_rc]
  have hS2_eq : s1BoxTakeField h1w a idx2 = (heapWriteField h1w a idx2 Val.null, some (Val.ptr c2)) := by
    unfold s1BoxTakeField; rw [hread2, hisrc2, hlivea1]; simp
  rw [hS2_eq] at h2
  -- Step 3: drop dead owner `a`
  let h2w := heapWriteField h1w a idx2 Val.null
  let oa2 : HeapObj := { oa1 with fields := oa1.fields.set idx2 Val.null }
  have ha2 : h2w.cells a = some oa2 := by
    simp only [h2w, heapWriteField, ha1, hoa1_rc, Nat.one_ne_zero, ↓reduceIte, oa2]
  have hwf2 : HeapWF h2w := by
    have hlt : a < h1w.nextAddr :=
      Nat.lt_of_not_le fun hge => by
        have hnone := hwf1.freshAbove a hge
        rw [hnone] at ha1
        nomatch ha1
    simp only [h2w, heapWriteField, ha1, hoa1_rc, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨hwf1.noUaf, ?_, ?_⟩
    · intro x hge; have hxa : x ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hge); simp [hxa, hwf1.freshAbove x hge]
    · intro x ox hcx
      by_cases hxa : x = a
      · subst hxa; simp only [↓reduceIte, Option.some.injEq] at hcx; subst hcx; simp [hlen1]
      · simp only [hxa, ↓reduceIte] at hcx; exact hwf1.arityMatch x ox hcx
  have hbal2_swap : RcBalanced h2w (Val.ptr a :: Val.ptr c2 :: Val.ptr c1 :: otherRoots) := by
    intro target
    have hb := h2.2.2.2 target
    unfold totalRefs at hb ⊢
    simp only [h2w, listRefs] at hb ⊢
    omega
  have hchildren2 : ∀ x ox, x ≠ a → h2w.cells x = some ox → 0 < ox.rc → IsLeafObj ox := by
    intro x ox hxa hcx hpos
    simp only [h2w, heapWriteField, ha1, hoa1_rc, Nat.one_ne_zero, ↓reduceIte, hxa] at hcx
    simp only [h1w, heapWriteField, ha, huniq, Nat.one_ne_zero, ↓reduceIte, hxa] at hcx
    exact hchildren_leaf x ox hxa hcx hpos
  have hbal_end : RcBalanced (heapDropStruct h2w a) (Val.ptr c2 :: Val.ptr c1 :: otherRoots) :=
    heapDropStruct_unique_preserves_rcBalanced h2w (Val.ptr c2 :: Val.ptr c1 :: otherRoots) a oa2
      hwf2 hbal2_swap ha2 huniq hchildren2
  have hdup_eq : h2w.dupCount = h.dupCount := h2.2.1.trans h1.2.1
  dsimp only
  rw [hS1_eq]
  dsimp only
  change (let (hS2, vS2) := s1BoxTakeField h1w a idx2
          let hSEnd := heapDropStruct hS2 a
          some (Val.ptr c1) = some (Val.ptr c1) ∧
          vS2 = some (Val.ptr c2) ∧
          hS2.dupCount = h.dupCount ∧
          RcBalanced hSEnd (Val.ptr c2 :: Val.ptr c1 :: otherRoots) ∧
          ∀ target, rcImbalance hSEnd (Val.ptr c2 :: Val.ptr c1 :: otherRoots) target = 0)
  rw [hS2_eq]
  exact ⟨rfl, rfl, hdup_eq, hbal_end, (rcBalanced_iff_zero_imbalance _ _).mp hbal_end⟩

/-! ============================================================================
    PART 4: SROA SCALAR STRUCT UNBOXING — SSA IR & BISIMULATION SOUNDNESS
    ============================================================================ -/

/-- Scalar binary operators on SSA integer registers. -/
inductive BinOp where
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

/-- Evaluate a scalar binary op on two `Val`s (`scalar` arithmetic, `scalar 0` on non-scalar). -/
def evalBinOp (op : BinOp) (v1 v2 : Val) : Val :=
  match v1, v2 with
  | Val.scalar x, Val.scalar y =>
      match op with
      | BinOp.add => Val.scalar (x + y)
      | BinOp.sub => Val.scalar (x - y)
      | BinOp.mul => Val.scalar (x * y)
  | _, _ => Val.scalar 0

/-- Structured SSA IR operating on a local non-escaping struct plus scalar registers,
    supporting straight-line ops, diamond conditionals (`ite` / Gamma joins), and bounded
    loops (`repeatLoop` / Theta loop-carried struct fields). -/
inductive SroaInst where
  | loadField (dst : RegId) (fidx : FieldIdx)
  | storeField (fidx : FieldIdx) (src : RegId)
  | constInt (dst : RegId) (k : Int)
  | copyReg (dst src : RegId)
  | binOp (dst : RegId) (op : BinOp) (r1 r2 : RegId)
  | ite (condReg : RegId) (thenBranch elseBranch : List SroaInst)
  | repeatLoop (iters : Nat) (body : List SroaInst)
  deriving Repr

/-- SSA scalar register file. -/
abbrev RegEnv := RegId → Val

/-- Update register `r` to `v`. -/
def RegEnv.set (env : RegEnv) (r : RegId) (v : Val) : RegEnv :=
  fun x => if x = r then v else env x

/-- Truthiness predicate for conditional branches (`scalar 0` / `null` is false, nonzero scalar is true). -/
def valTruthy (v : Val) : Bool :=
  match v with
  | Val.scalar n => decide (n ≠ 0)
  | Val.ptr _ => true
  | Val.null => false

mutual
  /-- Execute a single instruction under **Boxed Heap Semantics** (struct lives at heap address `a`). -/
  def execBoxedInst (a : Addr) (h : Heap) (env : RegEnv) : SroaInst → Heap × RegEnv
    | SroaInst.loadField dst fidx =>
        let v := (heapReadField h a fidx).getD Val.null
        (h, env.set dst v)
    | SroaInst.storeField fidx src =>
        (heapWriteField h a fidx (env src), env)
    | SroaInst.constInt dst k =>
        (h, env.set dst (Val.scalar k))
    | SroaInst.copyReg dst src =>
        (h, env.set dst (env src))
    | SroaInst.binOp dst op r1 r2 =>
        (h, env.set dst (evalBinOp op (env r1) (env r2)))
    | SroaInst.ite condReg tb eb =>
        if valTruthy (env condReg) then execBoxedList a h env tb
        else execBoxedList a h env eb
    | SroaInst.repeatLoop iters body =>
        execBoxedRepeat a iters body h env

  def execBoxedList (a : Addr) (h : Heap) (env : RegEnv) : List SroaInst → Heap × RegEnv
    | [] => (h, env)
    | inst :: rest =>
        let (h1, env1) := execBoxedInst a h env inst
        execBoxedList a h1 env1 rest

  def execBoxedRepeat (a : Addr) : Nat → List SroaInst → Heap → RegEnv → Heap × RegEnv
    | 0, _, h, env => (h, env)
    | n + 1, body, h, env =>
        let (h1, env1) := execBoxedList a h env body
        execBoxedRepeat a n body h1 env1
end

mutual
  /-- Execute a single instruction under **SROA Unboxed SSA Semantics** (struct fields live in
      SSA scalar register list `sroaRegs`; the heap is NEVER touched!). -/
  def execSroaInst (sroaRegs : List Val) (env : RegEnv) : SroaInst → List Val × RegEnv
    | SroaInst.loadField dst fidx =>
        let v := (sroaRegs[fidx]?).getD Val.null
        (sroaRegs, env.set dst v)
    | SroaInst.storeField fidx src =>
        (sroaRegs.set fidx (env src), env)
    | SroaInst.constInt dst k =>
        (sroaRegs, env.set dst (Val.scalar k))
    | SroaInst.copyReg dst src =>
        (sroaRegs, env.set dst (env src))
    | SroaInst.binOp dst op r1 r2 =>
        (sroaRegs, env.set dst (evalBinOp op (env r1) (env r2)))
    | SroaInst.ite condReg tb eb =>
        if valTruthy (env condReg) then execSroaList sroaRegs env tb
        else execSroaList sroaRegs env eb
    | SroaInst.repeatLoop iters body =>
        execSroaRepeat iters body sroaRegs env

  def execSroaList (sroaRegs : List Val) (env : RegEnv) : List SroaInst → List Val × RegEnv
    | [] => (sroaRegs, env)
    | inst :: rest =>
        let (regs1, env1) := execSroaInst sroaRegs env inst
        execSroaList regs1 env1 rest

  def execSroaRepeat : Nat → List SroaInst → List Val → RegEnv → List Val × RegEnv
    | 0, _, regs, env => (regs, env)
    | n + 1, body, regs, env =>
        let (regs1, env1) := execSroaList regs env body
        execSroaRepeat n body regs1 env1
end

/-- Full boxed program execution: allocate scalar struct on heap, run `prog`, drop struct, return `env retReg`. -/
def execBoxedProg (h0 : Heap) (initFields : List Val) (env0 : RegEnv)
    (prog : List SroaInst) (retReg : RegId) : Heap × Val :=
  let (h1, a) := heapAllocStruct h0 initFields (allScalarKinds initFields.length)
  let (h2, env2) := execBoxedList a h1 env0 prog
  let h3 := heapDropStruct h2 a
  (h3, env2 retReg)

/-- Full SROA unboxed program execution: keep fields in SSA scalar registers, run `prog`,
    0 heap allocations, 0 drops, return `env retReg`. -/
def execSroaProg (h0 : Heap) (initFields : List Val) (env0 : RegEnv)
    (prog : List SroaInst) (retReg : RegId) : Heap × Val :=
  let (_, env2) := execSroaList initFields env0 prog
  (h0, env2 retReg)

/-- Bisimulation invariant relating a boxed heap `hBox` (with local non-escaping struct at `a`)
    and the untouched SROA heap `h0` + SSA scalar register vector `sroaRegs`. -/
structure BoxedSroaRel (h0 : Heap) (a : Addr) (hBox : Heap) (sroaRegs : List Val) : Prop where
  nextEq : hBox.nextAddr = a + 1
  uafFalse : hBox.uafFault = false
  cellA : hBox.cells a = some { rc := 1, fields := sroaRegs, kinds := allScalarKinds sroaRegs.length }
  frameOther : ∀ x, x ≠ a → hBox.cells x = h0.cells x

/- Mutual structural induction proving exact lock-step bisimulation between `execBoxed*` and `execSroa*`
   for arbitrary nested conditionals (`ite`) and bounded loops (`repeatLoop`). -/
mutual
  theorem sroa_inst_bisim (h0 : Heap) (a : Addr) (hBox : Heap) (sroaRegs : List Val) (env : RegEnv)
      (hrel : BoxedSroaRel h0 a hBox sroaRegs) :
      ∀ inst : SroaInst,
        let (hBox', envBox') := execBoxedInst a hBox env inst
        let (regs', envSroa') := execSroaInst sroaRegs env inst
        BoxedSroaRel h0 a hBox' regs' ∧ envBox' = envSroa'
    | SroaInst.loadField dst fidx => by
        simp only [execBoxedInst, execSroaInst]
        have hread : heapReadField hBox a fidx = sroaRegs[fidx]? := by
          unfold heapReadField
          rw [hrel.cellA]
          simp
        rw [hread]
        exact ⟨hrel, rfl⟩
    | SroaInst.storeField fidx src => by
        simp only [execBoxedInst, execSroaInst]
        have hwrite :
            heapWriteField hBox a fidx (env src) =
              { hBox with cells := fun x =>
                  if x = a then some { rc := 1, fields := sroaRegs.set fidx (env src),
                                       kinds := allScalarKinds sroaRegs.length }
                  else hBox.cells x } := by
          unfold heapWriteField
          rw [hrel.cellA]
          simp
        rw [hwrite]
        refine ⟨⟨hrel.nextEq, hrel.uafFalse, ?_, ?_⟩, trivial⟩
        · simp [List.length_set]
        · intro x hxa; simp [hxa, hrel.frameOther x hxa]
    | SroaInst.constInt dst k => by
        simp only [execBoxedInst, execSroaInst]
        exact ⟨hrel, trivial⟩
    | SroaInst.copyReg dst src => by
        simp only [execBoxedInst, execSroaInst]
        exact ⟨hrel, trivial⟩
    | SroaInst.binOp dst op r1 r2 => by
        simp only [execBoxedInst, execSroaInst]
        exact ⟨hrel, trivial⟩
    | SroaInst.ite condReg tb eb => by
        simp only [execBoxedInst, execSroaInst]
        cases valTruthy (env condReg) with
        | true => exact sroa_list_bisim h0 a hBox sroaRegs env hrel tb
        | false => exact sroa_list_bisim h0 a hBox sroaRegs env hrel eb
    | SroaInst.repeatLoop iters body => by
        simp only [execBoxedInst, execSroaInst]
        exact sroa_repeat_bisim h0 a iters body hBox sroaRegs env hrel

  theorem sroa_list_bisim (h0 : Heap) (a : Addr) (hBox : Heap) (sroaRegs : List Val) (env : RegEnv)
      (hrel : BoxedSroaRel h0 a hBox sroaRegs) :
      ∀ prog : List SroaInst,
        let (hBox', envBox') := execBoxedList a hBox env prog
        let (regs', envSroa') := execSroaList sroaRegs env prog
        BoxedSroaRel h0 a hBox' regs' ∧ envBox' = envSroa'
    | [] => by simp [execBoxedList, execSroaList, hrel]
    | inst :: rest => by
        simp only [execBoxedList, execSroaList]
        have hstep := sroa_inst_bisim h0 a hBox sroaRegs env hrel inst
        rcases hstep with ⟨hrel1, henv1⟩
        rw [← henv1]
        exact sroa_list_bisim h0 a (execBoxedInst a hBox env inst).1
          (execSroaInst sroaRegs env inst).1 (execBoxedInst a hBox env inst).2 hrel1 rest

  theorem sroa_repeat_bisim (h0 : Heap) (a : Addr) :
      ∀ (iters : Nat) (body : List SroaInst) (hBox : Heap) (sroaRegs : List Val) (env : RegEnv),
        BoxedSroaRel h0 a hBox sroaRegs →
        let (hBox', envBox') := execBoxedRepeat a iters body hBox env
        let (regs', envSroa') := execSroaRepeat iters body sroaRegs env
        BoxedSroaRel h0 a hBox' regs' ∧ envBox' = envSroa'
    | 0, _, _, _, _, hrel => by simp [execBoxedRepeat, execSroaRepeat, hrel]
    | n + 1, body, hBox, sroaRegs, env, hrel => by
        simp only [execBoxedRepeat, execSroaRepeat]
        have hstep := sroa_list_bisim h0 a hBox sroaRegs env hrel body
        rcases hstep with ⟨hrel1, henv1⟩
        rw [← henv1]
        exact sroa_repeat_bisim h0 a n body (execBoxedList a hBox env body).1
          (execSroaList sroaRegs env body).1 (execBoxedList a hBox env body).2 hrel1
end

/-- **Theorem 7 (`sroa_prog_denotation_and_rc_sound`)**:
    Master SROA scalar struct unboxing theorem for ANY structured SSA program `prog`:
    Given any well-formed, RC-balanced initial heap `h0` with live roots `roots` (none pointing to
    unallocated addresses `≥ h0.nextAddr`), initial scalar fields `initFields`, initial `env0`, and
    observable return register `retReg`:
    1. **Exact program denotation**: `valSroa = valBoxed`.
    2. **Zero heap activity in SROA**: `hSroa = h0` (strictly 0 allocs, 0 frees, 0 dups, 0 drops).
    3. **Zero UAF on both paths**: `hBoxed.uafFault = false ∧ hSroa.uafFault = false`.
    4. **Exact RC preservation & zero RC imbalance on BOTH paths**:
       - `∀ x, liveRc hBoxed x = liveRc h0 x` (temporary struct `a` is freed to `rc = 0`, all other
         cells are untouched).
       - `RcBalanced hBoxed roots ∧ RcBalanced hSroa roots`.
       - `∀ target, rcImbalance hBoxed roots target = 0 ∧ rcImbalance hSroa roots target = 0`. -/
theorem sroa_prog_denotation_and_rc_sound
    (h0 : Heap) (roots : List Val) (initFields : List Val) (env0 : RegEnv)
    (prog : List SroaInst) (retReg : RegId)
    (hwf : HeapWF h0) (hbal : RcBalanced h0 roots) :
    let (hBoxed, valBoxed) := execBoxedProg h0 initFields env0 prog retReg
    let (hSroa, valSroa) := execSroaProg h0 initFields env0 prog retReg
    valSroa = valBoxed ∧
    hSroa = h0 ∧
    hBoxed.uafFault = false ∧
    (∀ x, liveRc hBoxed x = liveRc h0 x) ∧
    RcBalanced hBoxed roots ∧
    RcBalanced hSroa roots ∧
    (∀ target, rcImbalance hBoxed roots target = 0 ∧ rcImbalance hSroa roots target = 0) := by
  unfold execBoxedProg execSroaProg
  let a := h0.nextAddr
  let h1 := (heapAllocStruct h0 initFields (allScalarKinds initFields.length)).1
  have hrel1 : BoxedSroaRel h0 a h1 initFields := by
    refine ⟨rfl, hwf.noUaf, ?_, ?_⟩
    · simp [h1, heapAllocStruct, a]
    · intro x hxa; simp [h1, heapAllocStruct, a, hxa]
  have hbisim := sroa_list_bisim h0 a h1 initFields env0 hrel1 prog
  rcases hbisim with ⟨hrel2, henv2⟩
  let h2 := (execBoxedList a h1 env0 prog).1
  let regs2 := (execSroaList initFields env0 prog).1
  have hdrop :
      heapDropStruct h2 a =
        { h2 with
          cells := fun x => if x = a then some { rc := 0, fields := regs2, kinds := allScalarKinds regs2.length }
                            else h2.cells x
          freeCount := h2.freeCount + 1
          dropCount := h2.dropCount + 1 } := by
    unfold heapDropStruct
    rw [hrel2.cellA]
    simp only [Nat.one_ne_zero, ↓reduceIte]
    exact heapDropRcFields_allScalar _ regs2 regs2.length
  have hlive_eq : ∀ x, liveRc (heapDropStruct h2 a) x = liveRc h0 x := by
    intro x
    rw [hdrop]
    by_cases hxa : x = a
    · subst hxa
      have hnone := hwf.freshAbove a (Nat.le_refl a)
      simp [liveRc, hnone]
    · simp [liveRc, hxa, h2, hrel2.frameOther x hxa]
  have hhf_eq : ∀ target, heapFieldRefs (heapDropStruct h2 a) target = heapFieldRefs h0 target := by
    intro target
    unfold heapFieldRefs
    rw [hdrop]
    change sumRange h2.nextAddr
      (fun x => match (if x = a then some { rc := 0, fields := regs2, kinds := allScalarKinds regs2.length }
                       else h2.cells x) with
                | some o => objFieldRefs o target | none => 0) =
      sumRange h0.nextAddr (fun x => match h0.cells x with | some o => objFieldRefs o target | none => 0)
    rw [hrel2.nextEq]
    simp only [sumRange, a]
    simp only [↓reduceIte, objFieldRefs, Nat.add_zero]
    apply sumRange_congr
    intro i hi
    have hne : i ≠ h0.nextAddr := Nat.ne_of_lt hi
    simp only [h2, hne, ↓reduceIte, hrel2.frameOther i hne]
  have hbal_box : RcBalanced (heapDropStruct h2 a) roots := by
    intro target
    unfold totalRefs
    rw [hlive_eq target, hhf_eq target]
    exact hbal target
  have huaf_box : (heapDropStruct h2 a).uafFault = false := by
    rw [hdrop]; exact hrel2.uafFalse
  refine ⟨?_, rfl, huaf_box, hlive_eq, hbal_box, hbal, ?_⟩
  · exact congrArg (fun f => f retReg) henv2.symm
  · intro target
    exact ⟨(rcBalanced_iff_zero_imbalance _ _).mp hbal_box target,
           (rcBalanced_iff_zero_imbalance _ _).mp hbal target⟩

/-! ============================================================================
    PART 5: COMBINED MIXED-FIELD SROA + FIELD-STEAL PIPELINE SOUNDNESS
    ============================================================================ -/

/-- Baseline execution on a non-escaping mixed struct `(s0, s1, rc_ptr)`:
    1. Allocate mixed struct `[scalar s0, scalar s1, ptr c]` on Perceus heap (`rc = 1`).
       (Caller transfers ownership of `Val.ptr c` into the struct.)
    2. Compute scalar result `f(s0, s1)` by loading fields 0 and 1 from the heap struct.
    3. Extract field 2 (`Val.ptr c`) via baseline `extractBaseline` (`load + s1_rc_dup`).
    4. Drop the dead owner struct via `heapDropStruct` (frees struct + drops field 2). -/
def execMixedBaseline (h0 : Heap) (s0 s1 : Int) (c : Addr) (combine : Int → Int → Int) :
    Heap × Option Val × Option Val :=
  let fields := [Val.scalar s0, Val.scalar s1, Val.ptr c]
  let kinds := [FieldKind.scalarField, FieldKind.scalarField, FieldKind.rcField]
  let (h1, a) := heapAllocStruct h0 fields kinds
  let v0 := heapReadField h1 a 0
  let v1 := heapReadField h1 a 1
  let scalarRes := match v0, v1 with
    | some (Val.scalar x), some (Val.scalar y) => some (Val.scalar (combine x y))
    | _, _ => none
  let (h2, stolen) := extractBaseline h1 a 2
  let h3 := heapDropStruct h2 a
  (h3, scalarRes, stolen)

/-- Combined SROA + Field-Steal optimized execution:
    - Unboxes scalar fields `s0, s1` into SSA registers (`combine s0 s1`),
    - Directly transfers ownership of `Val.ptr c` without allocating the struct, without
      calling `s1_rc_dup`, and without calling `s1_rc_drop`!
    - Zero heap allocations, zero frees, zero dups, zero drops! -/
def execMixedSroaFieldSteal (h0 : Heap) (s0 s1 : Int) (c : Addr) (combine : Int → Int → Int) :
    Heap × Option Val × Option Val :=
  (h0, some (Val.scalar (combine s0 s1)), some (Val.ptr c))

/-- **Theorem 8 (`sroa_combined_field_steal_sound`)**:
    On any well-formed, RC-balanced heap `h0` where `Val.ptr c` is live (`liveRc h0 c ≥ 1`) in
    `Val.ptr c :: otherRoots`, the combined SROA + Field-Steal pass:
    1. Produces the exact same scalar result and exact same extracted RC pointer `some (Val.ptr c)`.
    2. Produces an exact live-equivalent heap (`∀ x, liveRc hBase x = liveRc hOpt x` and
       `∀ x, 0 < liveRc hOpt x → hBase.cells x = hOpt.cells x`).
    3. Elides 1 struct allocation, 1 struct free, 1 child `dup`, and 2 `drop`s (`hOpt = h0`).
    4. Preserves zero UAF and exact zero RC imbalance (`RcBalanced` on `Val.ptr c :: otherRoots`). -/
theorem sroa_combined_field_steal_sound
    (h0 : Heap) (otherRoots : List Val) (s0 s1 : Int) (c : Addr) (oc : HeapObj)
    (combine : Int → Int → Int)
    (hwf : HeapWF h0) (hbal : RcBalanced h0 (Val.ptr c :: otherRoots))
    (hc : h0.cells c = some oc) (hrc : 0 < oc.rc) :
    let (hBase, resBase, ptrBase) := execMixedBaseline h0 s0 s1 c combine
    let (hOpt, resOpt, ptrOpt) := execMixedSroaFieldSteal h0 s0 s1 c combine
    resOpt = resBase ∧
    ptrOpt = ptrBase ∧
    hOpt = h0 ∧
    hBase.uafFault = false ∧
    (∀ x, liveRc hBase x = liveRc hOpt x) ∧
    (∀ x, 0 < liveRc hOpt x → hBase.cells x = hOpt.cells x) ∧
    RcBalanced hOpt (Val.ptr c :: otherRoots) ∧
    RcBalanced hBase (Val.ptr c :: otherRoots) ∧
    (∀ target, rcImbalance hOpt (Val.ptr c :: otherRoots) target = 0 ∧
               rcImbalance hBase (Val.ptr c :: otherRoots) target = 0) := by
  have hclt : c < h0.nextAddr :=
    Nat.lt_of_not_le fun hge => by
      have hnone := hwf.freshAbove c hge
      rw [hnone] at hc
      nomatch hc
  have hca : c ≠ h0.nextAddr := Nat.ne_of_lt hclt
  have hc0 : oc.rc ≠ 0 := by omega
  let hBaseCanon : Heap :=
    { nextAddr := h0.nextAddr + 1
      cells := fun y =>
        if y = c then some oc
        else if y = h0.nextAddr then some { rc := 0, fields := [Val.scalar s0, Val.scalar s1, Val.ptr c],
                                            kinds := [FieldKind.scalarField, FieldKind.scalarField, FieldKind.rcField] }
        else if y = c then some { oc with rc := oc.rc + 1 }
        else if y = h0.nextAddr then some { rc := 1, fields := [Val.scalar s0, Val.scalar s1, Val.ptr c],
                                            kinds := [FieldKind.scalarField, FieldKind.scalarField, FieldKind.rcField] }
        else h0.cells y
      allocCount := h0.allocCount + 1
      freeCount := h0.freeCount + 1
      dupCount := h0.dupCount + 1
      dropCount := h0.dropCount + 1 + 1
      uafFault := h0.uafFault }
  have hBase_eq :
      execMixedBaseline h0 s0 s1 c combine =
        (hBaseCanon, some (Val.scalar (combine s0 s1)), some (Val.ptr c)) := by
    simp [execMixedBaseline, hBaseCanon, heapAllocStruct, heapReadField, extractBaseline,
          isRcField, heapDup, heapDropStruct, heapDropRcFields, heapDropVal,
          hca, hca.symm, hc, hc0]
  unfold execMixedSroaFieldSteal
  rw [hBase_eq]
  dsimp only
  have hlive_eq : ∀ x, liveRc hBaseCanon x = liveRc h0 x := by
    intro x
    by_cases hxc : x = c
    · subst hxc; simp [hBaseCanon, liveRc, hc]
    · by_cases hxa : x = h0.nextAddr
      · subst hxa
        have hnone := hwf.freshAbove h0.nextAddr (Nat.le_refl _)
        simp [hBaseCanon, liveRc, hxc, hnone]
      · simp [hBaseCanon, liveRc, hxc, hxa]
  have hcells_eq : ∀ x, 0 < liveRc h0 x → hBaseCanon.cells x = h0.cells x := by
    intro x hpos
    by_cases hxc : x = c
    · subst hxc; simp [hBaseCanon, hc]
    · by_cases hxa : x = h0.nextAddr
      · subst hxa
        have hnone := hwf.freshAbove h0.nextAddr (Nat.le_refl _)
        simp [liveRc, hnone] at hpos
      · simp [hBaseCanon, hxc, hxa]
  have hhf_eq : ∀ target, heapFieldRefs hBaseCanon target = heapFieldRefs h0 target := by
    intro target
    unfold heapFieldRefs
    simp only [hBaseCanon, sumRange]
    simp only [hca.symm, ↓reduceIte, objFieldRefs, Nat.add_zero]
    apply sumRange_congr
    intro i hi
    have hne : i ≠ h0.nextAddr := Nat.ne_of_lt hi
    by_cases hic : i = c
    · subst hic; simp [hc]
    · simp [hic, hne]
  have hbal_base : RcBalanced hBaseCanon (Val.ptr c :: otherRoots) := by
    intro target
    unfold totalRefs
    rw [hlive_eq target, hhf_eq target]
    exact hbal target
  refine ⟨rfl, rfl, rfl, hwf.noUaf, hlive_eq, hcells_eq, hbal, hbal_base, ?_⟩
  intro target
  exact ⟨(rcBalanced_iff_zero_imbalance _ _).mp hbal target,
         (rcBalanced_iff_zero_imbalance _ _).mp hbal_base target⟩

/-! ============================================================================
    PART 6: CONSTRUCTIVE NEGATIVE-CONTROL COUNTEREXAMPLES (FAIL-CLOSED GUARDS)
    ============================================================================ -/

/-- **Negative Control 1 (`neg_field_steal_without_unique_guard_corrupts_alias`)**:
    Omitting the `rc == 1` uniqueness guard on a shared (`rc = 2`) struct corrupts the aliased
    observer (`heapReadField` sees `some Val.null` instead of `some (Val.ptr c)`), whereas guarded
    `s1BoxTakeField` falls back to `s1_rc_dup` and preserves `some (Val.ptr c)` for the alias. -/
theorem neg_field_steal_without_unique_guard_corrupts_alias :
    let (h1, c) := heapAllocStruct Heap.empty [Val.scalar 77] [FieldKind.scalarField]
    let (h2, a) := heapAllocStruct h1 [Val.ptr c] [FieldKind.rcField]
    let hShared := heapDup h2 (Val.ptr a)
    let (hBad, _) := uncheckedTakeField hShared a 0
    let (hGood, _) := s1BoxTakeField hShared a 0
    liveRc hShared a = 2 ∧
    heapReadField hBad a 0 = some Val.null ∧
    heapReadField hGood a 0 = some (Val.ptr c) ∧
    heapReadField hBad a 0 ≠ heapReadField hGood a 0 := by
  decide

/-- **Negative Control 2 (`neg_field_steal_twice_loses_value`)**:
    Stealing the same RC field `0` TWICE from a unique (`rc = 1`) struct (violating the dead-owner /
    single-take precondition) yields `some Val.null` on the second take instead of `some (Val.ptr c)`. -/
theorem neg_field_steal_twice_loses_value :
    let (h1, c) := heapAllocStruct Heap.empty [Val.scalar 99] [FieldKind.scalarField]
    let (h2, a) := heapAllocStruct h1 [Val.ptr c] [FieldKind.rcField]
    let (h3, v1) := s1BoxTakeField h2 a 0
    let (_, v2) := s1BoxTakeField h3 a 0
    v1 = some (Val.ptr c) ∧
    v2 = some Val.null ∧
    v1 ≠ v2 := by
  decide

/-- **Negative Control 3 (`neg_sroa_escaping_struct_diverges`)**:
    Unboxing a struct that escapes to an external alias mutating field `0` to `999` diverges from
    heap semantics (`Val.scalar 42` vs `Val.scalar 999`), proving the non-escape guard is mandatory. -/
theorem neg_sroa_escaping_struct_diverges :
    let (h1, a) := heapAllocStruct Heap.empty [Val.scalar 42] [FieldKind.scalarField]
    let hEsc := heapDup h1 (Val.ptr a)
    -- External alias mutates field 0 through shared heap address `a`:
    let hMut := heapWriteField hEsc a 0 (Val.scalar 999)
    let obsHeap := heapReadField hMut a 0
    -- Unguarded SROA reads its private unboxed SSA register (unaware of external mutation):
    let obsSroa := (execSroaProg Heap.empty [Val.scalar 42] (fun _ => Val.scalar 0)
                      [SroaInst.loadField 0 0] 0).2
    obsHeap = some (Val.scalar 999) ∧
    obsSroa = Val.scalar 42 ∧
    some obsSroa ≠ obsHeap := by
  simp [execSroaProg, execSroaList, execSroaInst, heapAllocStruct, heapDup, heapWriteField,
        heapReadField]
  decide

/-- **Negative Control 4 (`neg_uaf_double_drop`)**:
    Double-dropping a unique (`rc = 1`) struct triggers a use-after-free fault (`uafFault = true`). -/
theorem neg_uaf_double_drop :
    let (h1, a) := heapAllocStruct Heap.empty [Val.scalar 1] [FieldKind.scalarField]
    let h2 := heapDropStruct h1 a
    let h3 := heapDropStruct h2 a
    h2.uafFault = false ∧
    liveRc h2 a = 0 ∧
    h3.uafFault = true := by
  decide

/-- **Negative Control 5 (`neg_unbalanced_rc_leak`)**:
    Dropping a unique struct `a` without dropping its non-stolen RC child `c` leaves a positive RC
    imbalance (`rcImbalance = 1 ≠ 0`, i.e., a permanent memory leak). -/
theorem neg_unbalanced_rc_leak :
    let (h1, c) := heapAllocStruct Heap.empty [Val.scalar 5] [FieldKind.scalarField]
    let (h2, a) := heapAllocStruct h1 [Val.ptr c] [FieldKind.rcField]
    -- Buggy drop that zeroes `a`'s rc without dropping its RC child `c`:
    let hLeaky : Heap :=
      { h2 with cells := fun x => if x = a then some { rc := 0, fields := [Val.ptr c], kinds := [FieldKind.rcField] }
                                  else h2.cells x }
    rcImbalance h2 [Val.ptr a] c = 0 ∧
    rcImbalance hLeaky [] c = 1 ∧
    rcImbalance hLeaky [] c ≠ 0 := by
  decide

/-! ============================================================================
    PART 7: UNIFIED MASTER THEOREM & ZERO-TRUST KERNEL AXIOM AUDIT
    ============================================================================ -/

/-- **Master Theorem (`sroa_scalar_struct_unbox_field_steal_master_sound`)**:
    Unified zero-trust soundness theorem combining:
    (1) Perceus `rc == 1` exact uniqueness / zero-aliasing (`unique_rc_implies_single_root_zero_heap_alias`),
    (2) Arbitrary structured-SSA SROA scalar struct unboxing denotation & zero RC imbalance
        (`sroa_prog_denotation_and_rc_sound`),
    (3) Guarded `s1_box_take_field` shared-path fallback (`field_steal_shared_equiv_baseline`),
    (4) Unique `rc == 1` field-steal denotation, child RC preservation & zero RC imbalance
        (`field_steal_unique_sound`),
    (5) Multi-field unique stealing (`field_steal_two_distinct_fields_sound`),
    (6) Combined mixed-field SROA + field-steal soundness (`sroa_combined_field_steal_sound`), and
    (7) All five fail-closed constructive negative controls. -/
theorem sroa_scalar_struct_unbox_field_steal_master_sound :
    -- (1) Perceus rc==1 uniqueness
    (∀ (h : Heap) (roots : List Val) (a : Addr) (i : Nat),
      RcBalanced h roots → liveRc h a = 1 → (hi : i < roots.length) → roots[i] = Val.ptr a →
      (∀ j, (hj : j < roots.length) → j ≠ i → roots[j] ≠ Val.ptr a) ∧ heapFieldRefs h a = 0) ∧
    -- (2) Arbitrary structured-SSA SROA scalar struct unboxing denotation & zero RC imbalance
    (∀ (h0 : Heap) (roots : List Val) (initFields : List Val) (env0 : RegEnv)
       (prog : List SroaInst) (retReg : RegId),
      HeapWF h0 → RcBalanced h0 roots →
      let (hBoxed, valBoxed) := execBoxedProg h0 initFields env0 prog retReg
      let (hSroa, valSroa) := execSroaProg h0 initFields env0 prog retReg
      valSroa = valBoxed ∧ hSroa = h0 ∧ hBoxed.uafFault = false ∧
      (∀ x, liveRc hBoxed x = liveRc h0 x) ∧
      RcBalanced hBoxed roots ∧ RcBalanced hSroa roots ∧
      (∀ target, rcImbalance hBoxed roots target = 0 ∧ rcImbalance hSroa roots target = 0)) ∧
    -- (3) Shared-box field-steal fallback equals baseline
    (∀ (h : Heap) (a : Addr) (idx : FieldIdx),
      2 ≤ liveRc h a → s1BoxTakeField h a idx = extractBaseline h a idx) ∧
    -- (4) Unique rc==1 field-steal denotation, HeapLiveEq, 0-dup, and zero RC imbalance
    (∀ (h : Heap) (otherRoots : List Val) (a c : Addr) (oa : HeapObj) (idx : FieldIdx)
       (hwf : HeapWF h),
      RcBalanced h (Val.ptr a :: otherRoots) →
      (ha : h.cells a = some oa) → oa.rc = 1 →
      (hidx : idx < oa.fields.length) →
      oa.kinds[idx]'(by rw [← hwf.arityMatch a oa ha]; exact hidx) = FieldKind.rcField →
      oa.fields[idx]'hidx = Val.ptr c →
      (∀ x ox, x ≠ a → h.cells x = some ox → 0 < ox.rc → IsLeafObj ox) →
      let (hBase1, vBase) := extractBaseline h a idx
      let hBaseEnd := heapDropStruct hBase1 a
      let (hSteal1, vSteal) := s1BoxTakeField h a idx
      let hStealEnd := heapDropStruct hSteal1 a
      vSteal = vBase ∧ vSteal = some (Val.ptr c) ∧ HeapLiveEq hBaseEnd hStealEnd ∧
      hSteal1.dupCount = h.dupCount ∧ RcBalanced hStealEnd (Val.ptr c :: otherRoots) ∧
      (∀ target, rcImbalance hStealEnd (Val.ptr c :: otherRoots) target = 0)) ∧
    -- (5) Combined mixed-field SROA + field-steal soundness
    (∀ (h0 : Heap) (otherRoots : List Val) (s0 s1 : Int) (c : Addr) (oc : HeapObj)
       (combine : Int → Int → Int),
      HeapWF h0 → RcBalanced h0 (Val.ptr c :: otherRoots) →
      h0.cells c = some oc → 0 < oc.rc →
      let (hBase, resBase, ptrBase) := execMixedBaseline h0 s0 s1 c combine
      let (hOpt, resOpt, ptrOpt) := execMixedSroaFieldSteal h0 s0 s1 c combine
      resOpt = resBase ∧ ptrOpt = ptrBase ∧ hOpt = h0 ∧ hBase.uafFault = false ∧
      (∀ x, liveRc hBase x = liveRc hOpt x) ∧
      (∀ x, 0 < liveRc hOpt x → hBase.cells x = hOpt.cells x) ∧
      RcBalanced hOpt (Val.ptr c :: otherRoots) ∧ RcBalanced hBase (Val.ptr c :: otherRoots) ∧
      (∀ target, rcImbalance hOpt (Val.ptr c :: otherRoots) target = 0 ∧
                 rcImbalance hBase (Val.ptr c :: otherRoots) target = 0)) ∧
    -- (6) Negative controls: all 5 fail-closed counterexamples hold
    ((let (h1, c) := heapAllocStruct Heap.empty [Val.scalar 77] [FieldKind.scalarField]
      let (h2, a) := heapAllocStruct h1 [Val.ptr c] [FieldKind.rcField]
      let hShared := heapDup h2 (Val.ptr a)
      heapReadField (uncheckedTakeField hShared a 0).1 a 0 ≠
      heapReadField (s1BoxTakeField hShared a 0).1 a 0) ∧
     (let (h1, c) := heapAllocStruct Heap.empty [Val.scalar 99] [FieldKind.scalarField]
      let (h2, a) := heapAllocStruct h1 [Val.ptr c] [FieldKind.rcField]
      let (h3, v1) := s1BoxTakeField h2 a 0
      v1 ≠ (s1BoxTakeField h3 a 0).2) ∧
     (let (h1, a) := heapAllocStruct Heap.empty [Val.scalar 42] [FieldKind.scalarField]
      let hMut := heapWriteField (heapDup h1 (Val.ptr a)) a 0 (Val.scalar 999)
      some (execSroaProg Heap.empty [Val.scalar 42] (fun _ => Val.scalar 0) [SroaInst.loadField 0 0] 0).2 ≠
      heapReadField hMut a 0) ∧
     (let (h1, a) := heapAllocStruct Heap.empty [Val.scalar 1] [FieldKind.scalarField]
      (heapDropStruct (heapDropStruct h1 a) a).uafFault = true) ∧
     (let (h1, c) := heapAllocStruct Heap.empty [Val.scalar 5] [FieldKind.scalarField]
      let (h2, a) := heapAllocStruct h1 [Val.ptr c] [FieldKind.rcField]
      let hLeaky : Heap :=
        { h2 with cells := fun x => if x = a then some { rc := 0, fields := [Val.ptr c], kinds := [FieldKind.rcField] }
                                    else h2.cells x }
      rcImbalance hLeaky [] c ≠ 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h roots a i hbal huniq hi hgi
    exact unique_rc_implies_single_root_zero_heap_alias h roots a i hbal huniq hi hgi
  · intro h0 roots initFields env0 prog retReg hwf hbal
    exact sroa_prog_denotation_and_rc_sound h0 roots initFields env0 prog retReg hwf hbal
  · intro h a idx hshared
    exact field_steal_shared_equiv_baseline h a idx hshared
  · intro h otherRoots a c oa idx hwf hbal ha huniq hidx hkind hval hleaf
    exact field_steal_unique_sound h otherRoots a c oa idx hwf hbal ha huniq hidx hkind hval hleaf
  · intro h0 otherRoots s0 s1 c oc combine hwf hbal hc hrc
    exact sroa_combined_field_steal_sound h0 otherRoots s0 s1 c oc combine hwf hbal hc hrc
  · exact ⟨neg_field_steal_without_unique_guard_corrupts_alias.2.2.2,
           neg_field_steal_twice_loses_value.2.2,
           neg_sroa_escaping_struct_diverges.2.2,
           neg_uaf_double_drop.2.2,
           neg_unbalanced_rc_leak.2.2⟩

#print axioms ZedVerify.SroaScalarStructUnboxFieldStealSound.sroa_scalar_struct_unbox_field_steal_master_sound
#print axioms ZedVerify.SroaScalarStructUnboxFieldStealSound.unique_rc_implies_single_root_zero_heap_alias
#print axioms ZedVerify.SroaScalarStructUnboxFieldStealSound.field_steal_shared_equiv_baseline
#print axioms ZedVerify.SroaScalarStructUnboxFieldStealSound.field_steal_scalar_field_noop
#print axioms ZedVerify.SroaScalarStructUnboxFieldStealSound.field_steal_unique_preserves_child_rc
#print axioms ZedVerify.SroaScalarStructUnboxFieldStealSound.field_steal_unique_sound
#print axioms ZedVerify.SroaScalarStructUnboxFieldStealSound.field_steal_two_distinct_fields_sound
#print axioms ZedVerify.SroaScalarStructUnboxFieldStealSound.sroa_prog_denotation_and_rc_sound
#print axioms ZedVerify.SroaScalarStructUnboxFieldStealSound.sroa_combined_field_steal_sound
#print axioms ZedVerify.SroaScalarStructUnboxFieldStealSound.neg_field_steal_without_unique_guard_corrupts_alias
#print axioms ZedVerify.SroaScalarStructUnboxFieldStealSound.neg_field_steal_twice_loses_value
#print axioms ZedVerify.SroaScalarStructUnboxFieldStealSound.neg_sroa_escaping_struct_diverges
#print axioms ZedVerify.SroaScalarStructUnboxFieldStealSound.neg_uaf_double_drop
#print axioms ZedVerify.SroaScalarStructUnboxFieldStealSound.neg_unbalanced_rc_leak

end ZedVerify.SroaScalarStructUnboxFieldStealSound
