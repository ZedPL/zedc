/-
  Wave O18 — Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Owned Child Field Stealing (`s1_box_take_field` eliding `s1_rc_dup`) &
  Diamond-CFG FIP In-Place Box Reuse (`s1_try_reuse` / `s1_box_alloc_reuse`)
  under Zed's Zero-Value-Aliasing Invariant
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/FieldStealFipReuseSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/rt_shim.c (`s1_box_take_field`, `s1_rc_dup`,
      `s1_rc_drop`, `S1_KIND_BOX`, `S1_KIND_BOX_BIG`, `S1_KIND_PAIR`)
    - zed/selfhost/stage1_driver/ir_opt_field_steal.zed (`optimize_field_steal_fn`)
    - zed/selfhost/stage1_driver/ir_opt_fip_reuse.zed (`optimize_fip_reuse_fn`,
      `check_fip_inplace_contract`)
    - zed/selfhost/stage1_driver/ir_opt_fip_ext.zed (`fip_rewrite_try_reuse`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Typed Acyclic Heap, Zero-Value-Aliasing Invariant & Exact RC Conservation
      - Runtime types (`BoxKind`, `SlotTy`, `BoxLayout`, `Val`, `HeapObj`, `Heap`)
      - Exact reference-count accounting (`countPtrVal`, `countPtrInList`, `countHeapRefs`,
        `totalRefs`) with additive conservation laws for `List.set` and `List.append`
      - Full heap well-formedness (`NoDangling`, `RcExact`, `HeapTyped`, `AcyclicHeap`,
        `WellFormed`)
      - Zero-value-aliasing theorems:
          * `wellFormed_unique_owner_no_heap_alias`
          * `wellFormed_unique_child_of_unique_box`
          * `wellFormed_no_self_edge`
          * `wellFormed_all_live_reachable_from_roots` (zero unreachable leaked cycles)

    Part 2 — `s1_box_take_field` Operational Semantics, `s1_rc_dup` Elision & Cascading Drop
      - Exact runtime model `s1BoxTakeField` (unique `rc == 1` steal vs. shared `rc > 1` dup)
      - `takeField_preserves_wellFormed`
      - `takeField_unique_preserves_child_rc` (zero spurious RC bump)
      - `takeField_shared_preserves_box_fields` (other aliases intact)
      - Multi-field sequential stealing (`takeFieldsSeq_preserves_wellFormed`)
      - Iterative `s1_rc_drop` worklist (`dropStep`, `dropWorklist`, `s1RcDrop`)
      - `dropWorklist_preserves_wellFormed` & `s1RcDrop_preserves_wellFormed`
      - Exact semantic equivalence:
          * `takeField_then_dropParent_equiv_loadDup_then_dropParent`

    Part 3 — `s1_try_reuse` & `s1_box_alloc_reuse` Operational Semantics & Soundness
      - Detached reuse token (`ReuseToken`), `WellFormedWithToken`
      - `s1TryReuse` (unique `rc == 1` + matching arity reclaims cell after dropping
        remaining un-stolen children; shared `rc > 1` or arity mismatch falls back to
        `s1_rc_drop` + `.tokNull`)
      - `s1BoxAllocReuse` (in-place reuse preserving `H.length` and updating topological
        rank vs. fresh allocation fallback)
      - `tryReuse_preserves_wellFormedWithToken`
      - `allocReuse_preserves_wellFormed`
      - `allocReuse_preserves_field_values` & `allocReuse_preserves_other_objects`
      - `tryReuse_allocReuse_zero_alloc_on_unique`

    Part 4 — Diamond-CFG IR Operational Semantics & Static FIP Reuse Verification
      - Structured diamond CFG (`DiamondCfg`) with entry, mutually exclusive `then`/`else`
        branches, and `join` block
      - Static fail-closed gate (`diamondFipGateValid`)
      - `diamond_cfg_fip_sound` (both branches preserve `WellFormed`, `HeapTyped`,
        `RcExact`, `NoDangling`, `AcyclicHeap`)
      - `diamond_cfg_fip_zero_alloc_unique` (both branches achieve zero net heap growth
        when input container has `rc == 1`)
      - `diamond_cfg_fip_shared_fallback_sound` (both branches preserve aliases when `rc > 1`)

    Part 5 — End-to-End Composition: Owned Field Stealing + Diamond-CFG FIP Reuse
      - Combined steal-then-diamond-reuse functional update (`execStealDiamondReuse`)
      - `combined_steal_diamond_fip_preserves_wellFormed`
      - `combined_steal_diamond_fip_zero_dup_zero_alloc_unique`
      - `combined_steal_diamond_fip_exact_field_values`

    Part 6 — Executable Decidable Negative-Control Counterexample Theorems (`¬ ...`)
      - 7 concrete counterexamples proving that dropping any single safety guard breaks
        `RcExact`, `HeapTyped`, `NoDangling`, or alias integrity

    Part 7 — Kernel-Checked Executable Positive Witnesses

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/FieldStealFipReuseSound.lean
-/

namespace ZedVerify.FieldStealFipReuseSound

/-! ============================================================================
    Part 1: Typed Acyclic Heap, Zero-Value-Aliasing Invariant & RC Conservation
    ============================================================================ -/

/-- Heap cell address (index into the heap table). -/
abbrev Addr := Nat

/-- Static nominal struct / container type identifier. -/
abbrev TypeId := Nat

/-- Runtime boxed-container kind mirroring `rt_shim.c` (`S1_KIND_BOX`,
    `S1_KIND_BOX_BIG`, `S1_KIND_PAIR`). -/
inductive BoxKind where
  | s1Box    : BoxKind
  | s1BoxBig : BoxKind
  | s1Pair   : BoxKind
  deriving DecidableEq, Repr

/-- Per-slot static type inside a boxed container: either an unboxed scalar word
    or an RC-managed child pointer of nominal type `tid`. -/
inductive SlotTy where
  | tyScalar : SlotTy
  | tyPtr    : TypeId → SlotTy
  deriving DecidableEq, Repr

/-- Static layout descriptor of a boxed container. -/
structure BoxLayout where
  typeId : TypeId
  kind   : BoxKind
  slots  : List SlotTy
  deriving DecidableEq, Repr

/-- Number of word slots in a box layout. -/
def BoxLayout.arity (l : BoxLayout) : Nat := l.slots.length

/-- Whether slot `i` is an RC-managed pointer slot (`is_rc` in `s1_box_take_field`). -/
def BoxLayout.isRcSlot (l : BoxLayout) (i : Nat) : Bool :=
  match l.slots.getD i .tyScalar with
  | .tyScalar => false
  | .tyPtr _  => true

/-- Runtime word value stored in a root register or box field slot. -/
inductive Val where
  | vScalar (n : Int) : Val
  | vNull             : Val
  | vPtr    (a : Addr) : Val
  deriving DecidableEq, Repr

/-- Heap-allocated boxed container object. -/
structure HeapObj where
  rc     : Nat
  layout : BoxLayout
  fields : List Val
  deriving DecidableEq, Repr

/-- Heap modeled as a finite list of optional slots; address `a` maps to `H.getD a none`. -/
abbrev Heap := List (Option HeapObj)

/-- Total lookup of address `a` in heap `H`. -/
def getObj (H : Heap) (a : Addr) : Option HeapObj :=
  H.getD a none

/-- Update slot `a` in heap `H` to `v`. -/
def setObj (H : Heap) (a : Addr) (v : Option HeapObj) : Heap :=
  H.set a v

/-- Freshly allocate object `o` at `H.length`, returning `(H', newAddr)`. -/
def allocObj (H : Heap) (o : HeapObj) : Heap × Addr :=
  (H ++ [some o], H.length)

/-- Indicator for whether value `v` is a pointer to `target`. -/
def countPtrVal (target : Addr) : Val → Nat
  | .vPtr a => if a == target then 1 else 0
  | _       => 0

/-- Number of occurrences of `.vPtr target` in value list `vs`. -/
def countPtrInList (target : Addr) : List Val → Nat
  | []      => 0
  | v :: vs => countPtrVal target v + countPtrInList target vs

/-- Number of live-object references to `target` held by a single heap slot. -/
def countObjRefs (target : Addr) : Option HeapObj → Nat
  | none   => 0
  | some o => if o.rc > 0 then countPtrInList target o.fields else 0

/-- Total number of references to `target` stored across all live heap objects in `H`. -/
def countHeapRefs (H : Heap) (target : Addr) : Nat :=
  H.foldr (fun slot acc => countObjRefs target slot + acc) 0

/-- Total reference count of `target` across root registers and live heap objects. -/
def totalRefs (H : Heap) (roots : List Val) (target : Addr) : Nat :=
  countPtrInList target roots + countHeapRefs H target

/-! ### Core List / Heap Accessor & Additive Conservation Lemmas -/

theorem getD_eq_none_of_ge {α : Type} (l : List (Option α)) (i : Nat) (h : l.length ≤ i) :
    l.getD i none = none := by
  induction l generalizing i with
  | nil => simp [List.getD]
  | cons x xs ih =>
    cases i with
    | zero => simp at h
    | succ k =>
      simp only [List.length_cons] at h
      simp only [List.getD_cons_succ]
      exact ih k (by omega)

theorem getObj_of_ge (H : Heap) (a : Addr) (h : H.length ≤ a) :
    getObj H a = none :=
  getD_eq_none_of_ge H a h

theorem getObj_some_lt (H : Heap) (a : Addr) (o : HeapObj) (h : getObj H a = some o) :
    a < H.length := by
  by_cases hlt : a < H.length
  · exact hlt
  · have hge : H.length ≤ a := Nat.le_of_not_lt hlt
    rw [getObj_of_ge H a hge] at h
    cases h

theorem getD_set_eq {α : Type} (l : List α) (d : α) (i : Nat) (v : α) (hi : i < l.length) :
    (l.set i v).getD i d = v := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [List.set, List.getD]
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [List.set, List.getD_cons_succ]
      exact ih k (by omega)

theorem getD_set_ne {α : Type} (l : List α) (d : α) (i j : Nat) (v : α) (hne : j ≠ i) :
    (l.set i v).getD j d = l.getD j d := by
  induction l generalizing i j with
  | nil => simp [List.set, List.getD]
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ k => simp [List.set, List.getD]
    | succ m =>
      cases j with
      | zero => simp [List.set, List.getD]
      | succ k =>
        simp only [List.set, List.getD_cons_succ]
        exact ih m k (by omega)

theorem getObj_setObj_eq (H : Heap) (a : Addr) (v : Option HeapObj) (ha : a < H.length) :
    getObj (setObj H a v) a = v :=
  getD_set_eq H none a v ha

theorem getObj_setObj_ne (H : Heap) (a b : Addr) (v : Option HeapObj) (hne : b ≠ a) :
    getObj (setObj H a v) b = getObj H b :=
  getD_set_ne H none a b v hne

theorem length_setObj (H : Heap) (a : Addr) (v : Option HeapObj) :
    (setObj H a v).length = H.length :=
  List.length_set

theorem getD_append_left {α : Type} (l1 l2 : List α) (d : α) (i : Nat) (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  induction l1 generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [List.getD]
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [List.cons_append, List.getD_cons_succ]
      exact ih k (by omega)

theorem getD_append_right {α : Type} (l1 l2 : List α) (d : α) (i : Nat) (hi : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  induction l1 generalizing i with
  | nil => simp [List.getD]
  | cons x xs ih =>
    cases i with
    | zero => simp at hi
    | succ k =>
      simp only [List.length_cons] at hi ⊢
      simp only [List.cons_append, List.getD_cons_succ, Nat.succ_sub_succ_eq_sub]
      exact ih k (by omega)

theorem getObj_allocObj_eq (H : Heap) (o : HeapObj) :
    getObj (allocObj H o).1 (allocObj H o).2 = some o := by
  unfold allocObj getObj
  rw [getD_append_right H [some o] none H.length (Nat.le_refl _)]
  simp [List.getD]

theorem getObj_allocObj_ne (H : Heap) (o : HeapObj) (b : Addr) (hne : b ≠ H.length) :
    getObj (allocObj H o).1 b = getObj H b := by
  unfold allocObj getObj
  by_cases hlt : b < H.length
  · exact getD_append_left H [some o] none b hlt
  · have hge : H.length ≤ b := Nat.le_of_not_lt hlt
    rw [getD_append_right H [some o] none b hge]
    rw [getD_eq_none_of_ge H b hge]
    have hgt : 1 ≤ b - H.length := Nat.succ_le_of_lt (Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne hge (fun heq => hne heq.symm)))
    exact getD_eq_none_of_ge [some o] (b - H.length) hgt

theorem countPtrVal_vPtr_self (a : Addr) : countPtrVal a (.vPtr a) = 1 := by
  simp [countPtrVal]

theorem countPtrVal_vPtr_ne (a b : Addr) (h : b ≠ a) : countPtrVal a (.vPtr b) = 0 := by
  have hbeq : (b == a) = false := beq_false_of_ne h
  simp [countPtrVal, hbeq]

theorem countPtrVal_vNull (a : Addr) : countPtrVal a .vNull = 0 := rfl

theorem countPtrVal_vScalar (a : Addr) (n : Int) : countPtrVal a (.vScalar n) = 0 := rfl

theorem countPtrInList_append (target : Addr) (l1 l2 : List Val) :
    countPtrInList target (l1 ++ l2) = countPtrInList target l1 + countPtrInList target l2 := by
  induction l1 with
  | nil => simp [countPtrInList]
  | cons v vs ih =>
    simp [countPtrInList, ih]
    omega

theorem countPtrInList_set (target : Addr) (fs : List Val) (i : Nat) (w : Val) (hi : i < fs.length) :
    countPtrInList target (fs.set i w) + countPtrVal target (fs.getD i .vNull) =
    countPtrInList target fs + countPtrVal target w := by
  induction fs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp [List.set, List.getD, countPtrInList]
      omega
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [List.set, List.getD_cons_succ, countPtrInList]
      have hrec := ih k (by omega)
      omega

theorem countPtrInList_pos_iff_mem (target : Addr) (vs : List Val) :
    countPtrInList target vs > 0 ↔ Val.vPtr target ∈ vs := by
  induction vs with
  | nil => simp [countPtrInList]
  | cons v vs ih =>
    constructor
    · intro hpos
      simp only [countPtrInList] at hpos
      by_cases hv : countPtrVal target v > 0
      · cases v with
        | vScalar _ => simp [countPtrVal] at hv
        | vNull => simp [countPtrVal] at hv
        | vPtr b =>
          simp only [countPtrVal] at hv
          by_cases hba : b = target
          · subst hba; exact List.Mem.head _
          · have hbeq : (b == target) = false := beq_false_of_ne hba
            simp [hbeq] at hv
      · have hrest : countPtrInList target vs > 0 := by omega
        exact List.Mem.tail _ (ih.mp hrest)
    · intro hmem
      simp only [countPtrInList]
      cases hmem with
      | head => simp [countPtrVal]; omega
      | tail _ htl =>
        have hrest := ih.mpr htl
        omega

theorem mem_of_getD_eq_vPtr (vs : List Val) (i : Nat) (a : Addr) (hi : i < vs.length)
    (hget : vs.getD i .vNull = .vPtr a) : Val.vPtr a ∈ vs := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp [List.getD] at hget
      subst hget
      exact List.Mem.head _
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [List.getD_cons_succ] at hget
      exact List.Mem.tail _ (ih k (by omega) hget)

theorem countHeapRefs_cons (slot : Option HeapObj) (H : Heap) (target : Addr) :
    countHeapRefs (slot :: H) target = countObjRefs target slot + countHeapRefs H target := rfl

theorem countHeapRefs_append (H1 H2 : Heap) (target : Addr) :
    countHeapRefs (H1 ++ H2) target = countHeapRefs H1 target + countHeapRefs H2 target := by
  induction H1 with
  | nil => simp [countHeapRefs]
  | cons s hs ih =>
    simp only [List.cons_append, countHeapRefs_cons, ih]
    omega

theorem countHeapRefs_setObj (H : Heap) (a : Addr) (v : Option HeapObj) (target : Addr)
    (ha : a < H.length) :
    countHeapRefs (setObj H a v) target + countObjRefs target (getObj H a) =
    countHeapRefs H target + countObjRefs target v := by
  unfold setObj getObj
  induction H generalizing a with
  | nil => simp at ha
  | cons s hs ih =>
    cases a with
    | zero =>
      simp [List.set, List.getD, countHeapRefs_cons]
      omega
    | succ k =>
      simp only [List.length_cons] at ha
      simp only [List.set, List.getD_cons_succ, countHeapRefs_cons]
      have hrec := ih k (Nat.lt_of_succ_lt_succ ha)
      omega

theorem countHeapRefs_allocObj (H : Heap) (o : HeapObj) (target : Addr) :
    countHeapRefs (allocObj H o).1 target = countHeapRefs H target + countObjRefs target (some o) := by
  unfold allocObj
  rw [countHeapRefs_append]
  simp [countHeapRefs]

theorem countObjRefs_le_countHeapRefs (H : Heap) (a : Addr) (target : Addr) :
    countObjRefs target (getObj H a) ≤ countHeapRefs H target := by
  unfold getObj
  induction H generalizing a with
  | nil => simp [List.getD, countObjRefs, countHeapRefs]
  | cons s hs ih =>
    cases a with
    | zero =>
      simp [List.getD, countHeapRefs_cons]
    | succ k =>
      simp only [List.getD_cons_succ, countHeapRefs_cons]
      have hrec := ih k
      omega

theorem exists_live_parent_of_countHeapRefs_pos (H : Heap) (target : Addr)
    (hpos : countHeapRefs H target > 0) :
    ∃ p o, getObj H p = some o ∧ o.rc > 0 ∧ Val.vPtr target ∈ o.fields := by
  induction H with
  | nil => simp [countHeapRefs] at hpos
  | cons s hs ih =>
    rw [countHeapRefs_cons] at hpos
    by_cases hs0 : countObjRefs target s > 0
    · cases s with
      | none => simp [countObjRefs] at hs0
      | some o =>
        simp only [countObjRefs] at hs0
        by_cases hrc : o.rc > 0
        · simp [hrc] at hs0
          refine ⟨0, o, rfl, hrc, (countPtrInList_pos_iff_mem target o.fields).mp hs0⟩
        · simp [hrc] at hs0
    · have hrest : countHeapRefs hs target > 0 := by omega
      obtain ⟨p, o, hget, hrc, hmem⟩ := ih hrest
      exact ⟨p + 1, o, hget, hrc, hmem⟩

/-! ### Heap Typing, Acyclicity (Zero-Value-Aliasing) & Full Well-Formedness -/

/-- A runtime value `v` matches a static slot type `st` in heap `H`. -/
def ValHasSlotTy (H : Heap) (v : Val) (st : SlotTy) : Prop :=
  match st, v with
  | .tyScalar, .vScalar _ => True
  | .tyPtr _,  .vNull     => True
  | .tyPtr tid, .vPtr b   =>
      ∃ child, getObj H b = some child ∧ child.rc > 0 ∧ child.layout.typeId = tid
  | _, _                  => False

/-- Every live heap object has exact arity and well-typed field values. -/
def HeapTyped (H : Heap) : Prop :=
  ∀ a o, getObj H a = some o → o.rc > 0 →
    o.fields.length = o.layout.slots.length ∧
    ∀ i, i < o.layout.slots.length →
      ValHasSlotTy H (o.fields.getD i .vNull) (o.layout.slots.getD i .tyScalar)

/-- No dangling pointers in roots or live heap objects. -/
def NoDangling (H : Heap) (roots : List Val) : Prop :=
  (∀ a, Val.vPtr a ∈ roots → ∃ o, getObj H a = some o ∧ o.rc > 0) ∧
  (∀ p o, getObj H p = some o → o.rc > 0 →
    ∀ a, Val.vPtr a ∈ o.fields → ∃ c, getObj H a = some c ∧ c.rc > 0)

/-- Exact Perceus reference-count balance: every allocated object's `rc` equals
    the exact count of root + live-heap pointers referencing it. -/
def RcExact (H : Heap) (roots : List Val) : Prop :=
  ∀ a o, getObj H a = some o → o.rc = totalRefs H roots a

/-- Zed's zero-value-aliasing / strict DAG acyclicity invariant: there exists a
    strict topological ranking `rank : Addr → Nat` on all live heap edges. -/
def AcyclicHeap (H : Heap) : Prop :=
  ∃ rank : Addr → Nat,
    ∀ p o, getObj H p = some o → o.rc > 0 →
      ∀ c, Val.vPtr c ∈ o.fields → rank c < rank p

/-- Complete heap + root well-formedness invariant. -/
structure WellFormed (H : Heap) (roots : List Val) : Prop where
  noDangling : NoDangling H roots
  rcExact    : RcExact H roots
  heapTyped  : HeapTyped H
  acyclic    : AcyclicHeap H

/-! ### Zero-Value-Aliasing Structural Theorems -/

/-- No live object in an acyclic heap can contain a pointer to itself. -/
theorem wellFormed_no_self_edge (H : Heap) (roots : List Val) (hwf : WellFormed H roots)
    (a : Addr) (o : HeapObj) (hget : getObj H a = some o) (hrc : o.rc > 0) :
    Val.vPtr a ∉ o.fields := by
  obtain ⟨rank, hrank⟩ := hwf.acyclic
  intro hmem
  have hlt := hrank a o hget hrc a hmem
  exact Nat.lt_irrefl (rank a) hlt

/-- If a box `a` has `o.rc = 1` and is referenced by `roots`, then it has
    EXACTLY one root reference and ZERO live-heap aliases. -/
theorem wellFormed_unique_owner_no_heap_alias (H : Heap) (roots : List Val)
    (hwf : WellFormed H roots) (a : Addr) (o : HeapObj)
    (hget : getObj H a = some o) (hrc1 : o.rc = 1) (hroot : Val.vPtr a ∈ roots) :
    countPtrInList a roots = 1 ∧ countHeapRefs H a = 0 := by
  have htot : o.rc = totalRefs H roots a := hwf.rcExact a o hget
  have hpos : countPtrInList a roots > 0 := (countPtrInList_pos_iff_mem a roots).mpr hroot
  unfold totalRefs at htot
  omega

/-- If a box `a` has `o.rc = 1` and owns a child `c` in field `fpos` with `c.rc = 1`,
    then `c` has ZERO root references and ZERO references from any other heap object. -/
theorem wellFormed_unique_child_of_unique_box (H : Heap) (roots : List Val)
    (hwf : WellFormed H roots) (a c : Addr) (o oc : HeapObj)
    (hgetA : getObj H a = some o) (hrcA : o.rc = 1)
    (hgetC : getObj H c = some oc) (hrcC : oc.rc = 1)
    (hmemC : Val.vPtr c ∈ o.fields) :
    countPtrInList c roots = 0 ∧ countPtrInList c o.fields = 1 ∧
    ∀ p op, p ≠ a → getObj H p = some op → op.rc > 0 → Val.vPtr c ∉ op.fields := by
  have htotC : oc.rc = totalRefs H roots c := hwf.rcExact c oc hgetC
  unfold totalRefs at htotC
  have hposA : countPtrInList c o.fields > 0 := (countPtrInList_pos_iff_mem c o.fields).mpr hmemC
  have hobjA : countObjRefs c (getObj H a) = countPtrInList c o.fields := by
    rw [hgetA]; simp [countObjRefs, hrcA]
  have hleA : countObjRefs c (getObj H a) ≤ countHeapRefs H c :=
    countObjRefs_le_countHeapRefs H a c
  have hroot0 : countPtrInList c roots = 0 := by omega
  have hfield1 : countPtrInList c o.fields = 1 := by omega
  refine ⟨hroot0, hfield1, ?_⟩
  intro p op hne hgetP hrcP hmemP
  have haLt : a < H.length := getObj_some_lt H a o hgetA
  have hset := countHeapRefs_setObj H a none c haLt
  rw [hgetA] at hset
  simp [countObjRefs, hrcA] at hset
  have hgetP' : getObj (setObj H a none) p = some op := by
    rw [getObj_setObj_ne H a p none hne]; exact hgetP
  have hleP : countObjRefs c (getObj (setObj H a none) p) ≤ countHeapRefs (setObj H a none) c :=
    countObjRefs_le_countHeapRefs (setObj H a none) p c
  rw [hgetP'] at hleP
  simp only [countObjRefs, hrcP, ↓reduceIte] at hleP
  have hposP : countPtrInList c op.fields > 0 := (countPtrInList_pos_iff_mem c op.fields).mpr hmemP
  omega

/-- Reachability from `roots` to a heap address `a` via `k` heap-pointer hops. -/
inductive ReachableFromRoots (H : Heap) (roots : List Val) : Addr → Prop where
  | root (a : Addr) (hmem : Val.vPtr a ∈ roots) :
      ReachableFromRoots H roots a
  | step (p a : Addr) (op : HeapObj)
      (hreach : ReachableFromRoots H roots p)
      (hget : getObj H p = some op)
      (hrc : op.rc > 0)
      (hmem : Val.vPtr a ∈ op.fields) :
      ReachableFromRoots H roots a

/-- Helper: maximum topological rank over all live objects in a heap `H`. -/
def maxRankInHeap (rank : Addr → Nat) : Heap → Nat → Nat
  | [], _ => 0
  | s :: hs, idx =>
    let cur := match s with
      | some o => if o.rc > 0 then rank idx else 0
      | none   => 0
    Nat.max cur (maxRankInHeap rank hs (idx + 1))

theorem rank_le_maxRankInHeap (rank : Addr → Nat) (H : Heap) (base a : Addr) (o : HeapObj)
    (hget : getObj H a = some o) (hrc : o.rc > 0) :
    rank (base + a) ≤ maxRankInHeap rank H base := by
  unfold getObj at hget
  induction H generalizing base a with
  | nil => simp [List.getD] at hget
  | cons s hs ih =>
    cases a with
    | zero =>
      simp [List.getD] at hget
      subst hget
      simp only [maxRankInHeap, hrc, ↓reduceIte, Nat.add_zero]
      exact Nat.le_max_left _ _
    | succ k =>
      simp only [List.getD_cons_succ] at hget
      simp only [maxRankInHeap]
      have hrec := ih (base + 1) k hget
      have heq : base + 1 + k = base + (k + 1) := Nat.add_right_comm base 1 k
      rw [heq] at hrec
      exact Nat.le_trans hrec (Nat.le_max_right _ _)

/-- Zero-Leak Theorem: under `WellFormed H roots` (exact RC + DAG acyclicity),
    every live heap object (`o.rc > 0`) is reachable from `roots` by a finite
    pointer chain — no unreachable leaked cycles can exist. -/
theorem wellFormed_all_live_reachable_from_roots (H : Heap) (roots : List Val)
    (hwf : WellFormed H roots) :
    ∀ a o, getObj H a = some o → o.rc > 0 → ReachableFromRoots H roots a := by
  obtain ⟨rank, hrank⟩ := hwf.acyclic
  let M := maxRankInHeap rank H 0
  suffices h : ∀ d a o, M - rank a ≤ d → getObj H a = some o → o.rc > 0 →
      ReachableFromRoots H roots a by
    intro a o hget hrc
    exact h (M - rank a) a o (Nat.le_refl _) hget hrc
  intro d
  induction d with
  | zero =>
    intro a o hdist hget hrc
    have hle : rank a ≤ M := by
      have h0 := rank_le_maxRankInHeap rank H 0 a o hget hrc
      simpa using h0
    have htot : o.rc = totalRefs H roots a := hwf.rcExact a o hget
    unfold totalRefs at htot
    by_cases hr : countPtrInList a roots > 0
    · exact .root a ((countPtrInList_pos_iff_mem a roots).mp hr)
    · have hhpos : countHeapRefs H a > 0 := by omega
      obtain ⟨p, op, hgetP, hrcP, hmemP⟩ := exists_live_parent_of_countHeapRefs_pos H a hhpos
      have hlt : rank a < rank p := hrank p op hgetP hrcP a hmemP
      have hleP : rank p ≤ M := by
        have h0 := rank_le_maxRankInHeap rank H 0 p op hgetP hrcP
        simpa using h0
      omega
  | succ k ih =>
    intro a o hdist hget hrc
    have htot : o.rc = totalRefs H roots a := hwf.rcExact a o hget
    unfold totalRefs at htot
    by_cases hr : countPtrInList a roots > 0
    · exact .root a ((countPtrInList_pos_iff_mem a roots).mp hr)
    · have hhpos : countHeapRefs H a > 0 := by omega
      obtain ⟨p, op, hgetP, hrcP, hmemP⟩ := exists_live_parent_of_countHeapRefs_pos H a hhpos
      have hlt : rank a < rank p := hrank p op hgetP hrcP a hmemP
      have hleP : rank p ≤ M := by
        have h0 := rank_le_maxRankInHeap rank H 0 p op hgetP hrcP
        simpa using h0
      have hdistP : M - rank p ≤ k := by omega
      have hreachP := ih p op hdistP hgetP hrcP
      exact .step p a op hreachP hgetP hrcP hmemP

/-! ============================================================================
    Part 2: `s1_box_take_field` Operational Semantics, `s1_rc_dup` Elision
            & Cascading `s1_rc_drop` Worklist
    ============================================================================ -/

/-- Increment reference count of a heap object if `v = .vPtr c` and `c` is live.
    Mirrors `s1_rc_dup` / `s1_dup_elem` in `rt_shim.c`. -/
def s1RcDup (H : Heap) (v : Val) : Heap :=
  match v with
  | .vPtr c =>
    match getObj H c with
    | some oc => if oc.rc > 0 then setObj H c (some { oc with rc := oc.rc + 1 }) else H
    | none    => H
  | _ => H

/-- Exact runtime semantics of Zed's `s1_box_take_field(box_ptr, fpos)`
    (`rt_shim.c:1895-1928`), returning `(H', extractedVal, didSteal)`:
    - If `boxAddr` is live, `fpos < arity`, `isRcSlot fpos`, and `o.rc == 1`:
      zeroes `o.fields[fpos] := .vNull` and transfers ownership WITHOUT calling
      `s1_rc_dup` (`didSteal = true`).
    - Otherwise: leaves `o.fields` unchanged; if `isRcSlot fpos`, calls `s1_rc_dup`
      on the loaded value (`didSteal = false`). -/
def s1BoxTakeField (H : Heap) (boxAddr : Addr) (fpos : Nat) : Heap × Val × Bool :=
  match getObj H boxAddr with
  | none => (H, .vNull, false)
  | some o =>
    if o.rc > 0 && fpos < o.layout.arity then
      let val := o.fields.getD fpos .vNull
      let isRc := o.layout.isRcSlot fpos
      if isRc && o.rc == 1 then
        let o' : HeapObj := { o with fields := o.fields.set fpos .vNull }
        (setObj H boxAddr (some o'), val, true)
      else
        let H' := if isRc then s1RcDup H val else H
        (H', val, false)
    else
      (H, .vNull, false)

/-! ### Helper Lemmas for `s1RcDup` and `ValHasSlotTy` Preservation -/

theorem s1RcDup_preserves_length (H : Heap) (v : Val) :
    (s1RcDup H v).length = H.length := by
  cases v with
  | vScalar _ => rfl
  | vNull => rfl
  | vPtr c =>
    dsimp only [s1RcDup]
    cases hget : getObj H c with
    | none => rfl
    | some oc =>
      by_cases hrc : oc.rc > 0
      · simp [hrc, length_setObj]
      · simp [hrc]

theorem valHasSlotTy_of_live_equiv (H H' : Heap)
    (hlive : ∀ b ob, getObj H b = some ob → ob.rc > 0 →
      ∃ ob', getObj H' b = some ob' ∧ ob'.rc > 0 ∧ ob'.layout.typeId = ob.layout.typeId)
    (v : Val) (st : SlotTy) (ht : ValHasSlotTy H v st) :
    ValHasSlotTy H' v st := by
  cases st with
  | tyScalar =>
    cases v with
    | vScalar _ => trivial
    | vNull => exact ht
    | vPtr _ => exact ht
  | tyPtr tid =>
    cases v with
    | vScalar _ => exact ht
    | vNull => trivial
    | vPtr b =>
      obtain ⟨child, hget, hrc, htid⟩ := ht
      obtain ⟨child', hget', hrc', htid'⟩ := hlive b child hget hrc
      exact ⟨child', hget', hrc', by rw [htid', htid]⟩

theorem countHeapRefs_s1RcDup (H : Heap) (v : Val) (target : Addr) :
    countHeapRefs (s1RcDup H v) target = countHeapRefs H target := by
  cases v with
  | vScalar _ => rfl
  | vNull => rfl
  | vPtr c =>
    dsimp only [s1RcDup]
    cases hget : getObj H c with
    | none => rfl
    | some oc =>
      by_cases hrc : oc.rc > 0
      · simp only [hrc, ↓reduceIte]
        have hcLt : c < H.length := getObj_some_lt H c oc hget
        have hset := countHeapRefs_setObj H c (some { oc with rc := oc.rc + 1 }) target hcLt
        rw [hget] at hset
        have hrc1 : oc.rc + 1 > 0 := Nat.succ_pos _
        simp only [countObjRefs, hrc, hrc1, ↓reduceIte] at hset
        omega
      · simp [hrc]

/-- `s1RcDup` on a valid value (either scalar, null, or live pointer) preserves
    full `WellFormed` when the duplicated value is pushed onto `roots`. -/
theorem s1RcDup_preserves_wellFormed (H : Heap) (roots : List Val) (v : Val)
    (hwf : WellFormed H roots)
    (hvLive : ∀ c, v = .vPtr c → ∃ oc, getObj H c = some oc ∧ oc.rc > 0) :
    WellFormed (s1RcDup H v) (v :: roots) := by
  cases v with
  | vScalar n =>
    refine ⟨?_, ?_, hwf.heapTyped, hwf.acyclic⟩
    · refine ⟨?_, hwf.noDangling.2⟩
      intro a hmem
      cases hmem with
      | tail _ htl => exact hwf.noDangling.1 a htl
    · intro a o hget
      have h0 := hwf.rcExact a o hget
      simp [s1RcDup, totalRefs, countPtrInList, countPtrVal] at h0 ⊢
      exact h0
  | vNull =>
    refine ⟨?_, ?_, hwf.heapTyped, hwf.acyclic⟩
    · refine ⟨?_, hwf.noDangling.2⟩
      intro a hmem
      cases hmem with
      | tail _ htl => exact hwf.noDangling.1 a htl
    · intro a o hget
      have h0 := hwf.rcExact a o hget
      simp [s1RcDup, totalRefs, countPtrInList, countPtrVal] at h0 ⊢
      exact h0
  | vPtr c =>
    obtain ⟨oc, hgetC, hrcC⟩ := hvLive c rfl
    have hcLt : c < H.length := getObj_some_lt H c oc hgetC
    have hdupEq : s1RcDup H (.vPtr c) = setObj H c (some { oc with rc := oc.rc + 1 }) := by
      simp [s1RcDup, hgetC, hrcC]
    have hlive : ∀ b ob, getObj H b = some ob → ob.rc > 0 →
        ∃ ob', getObj (s1RcDup H (.vPtr c)) b = some ob' ∧ ob'.rc > 0 ∧
          ob'.layout.typeId = ob.layout.typeId := by
      intro b ob hgetB hrcB
      rw [hdupEq]
      by_cases hbc : b = c
      · subst hbc
        rw [getObj_setObj_eq H b _ hcLt]
        rw [hgetC] at hgetB; cases hgetB
        exact ⟨{ oc with rc := oc.rc + 1 }, rfl, Nat.succ_pos _, rfl⟩
      · rw [getObj_setObj_ne H c b _ hbc]
        exact ⟨ob, hgetB, hrcB, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · constructor
      · intro a hmem
        cases hmem with
        | head =>
          rw [hdupEq, getObj_setObj_eq H c _ hcLt]
          exact ⟨{ oc with rc := oc.rc + 1 }, rfl, Nat.succ_pos _⟩
        | tail _ htl =>
          obtain ⟨o, hgetO, hrcO⟩ := hwf.noDangling.1 a htl
          obtain ⟨o', hgetO', hrcO', _⟩ := hlive a o hgetO hrcO
          exact ⟨o', hgetO', hrcO'⟩
      · intro p op hgetP hrcP a hmemA
        rw [hdupEq] at hgetP
        by_cases hpc : p = c
        · subst hpc
          rw [getObj_setObj_eq H p _ hcLt] at hgetP
          cases hgetP
          obtain ⟨ca, hgetCa, hrcCa⟩ := hwf.noDangling.2 p oc hgetC hrcC a hmemA
          obtain ⟨ca', hgetCa', hrcCa', _⟩ := hlive a ca hgetCa hrcCa
          exact ⟨ca', hgetCa', hrcCa'⟩
        · rw [getObj_setObj_ne H c p _ hpc] at hgetP
          obtain ⟨ca, hgetCa, hrcCa⟩ := hwf.noDangling.2 p op hgetP hrcP a hmemA
          obtain ⟨ca', hgetCa', hrcCa', _⟩ := hlive a ca hgetCa hrcCa
          exact ⟨ca', hgetCa', hrcCa'⟩
    · intro a o hgetA
      rw [totalRefs, countPtrInList, countHeapRefs_s1RcDup]
      rw [hdupEq] at hgetA
      by_cases hac : a = c
      · subst hac
        rw [getObj_setObj_eq H a _ hcLt] at hgetA
        cases hgetA
        have h0 := hwf.rcExact a oc hgetC
        unfold totalRefs at h0
        simp [countPtrVal_vPtr_self]
        omega
      · rw [getObj_setObj_ne H c a _ hac] at hgetA
        have h0 := hwf.rcExact a o hgetA
        unfold totalRefs at h0
        have hne : c ≠ a := fun h => hac h.symm
        simp [countPtrVal_vPtr_ne a c hne]
        exact h0
    · intro a o hgetA hrcA
      rw [hdupEq] at hgetA
      by_cases hac : a = c
      · subst hac
        rw [getObj_setObj_eq H a _ hcLt] at hgetA
        cases hgetA
        obtain ⟨hlen, hslots⟩ := hwf.heapTyped a oc hgetC hrcC
        refine ⟨hlen, fun i hi => valHasSlotTy_of_live_equiv H _ hlive _ _ (hslots i hi)⟩
      · rw [getObj_setObj_ne H c a _ hac] at hgetA
        obtain ⟨hlen, hslots⟩ := hwf.heapTyped a o hgetA hrcA
        refine ⟨hlen, fun i hi => valHasSlotTy_of_live_equiv H _ hlive _ _ (hslots i hi)⟩
    · obtain ⟨rank, hrank⟩ := hwf.acyclic
      refine ⟨rank, ?_⟩
      intro p op hgetP hrcP a hmemA
      rw [hdupEq] at hgetP
      by_cases hpc : p = c
      · subst hpc
        rw [getObj_setObj_eq H p _ hcLt] at hgetP
        cases hgetP
        exact hrank p oc hgetC hrcC a hmemA
      · rw [getObj_setObj_ne H c p _ hpc] at hgetP
        exact hrank p op hgetP hrcP a hmemA

/-- **Theorem 2a (Main `s1_box_take_field` Soundness)**:
    For any live box `boxAddr` and in-bounds field index `fpos`, executing
    `s1BoxTakeField H boxAddr fpos` and binding the returned value into `roots`
    preserves full `WellFormed` (zero dangling pointers, exact RC balance,
    strict heap typing, and DAG acyclicity) on BOTH the unique-steal path
    (`rc == 1`, eliding `s1_rc_dup`) and the shared-dup fallback path (`rc > 1`). -/
theorem takeField_preserves_wellFormed (H : Heap) (roots : List Val)
    (boxAddr : Addr) (fpos : Nat) (o : HeapObj)
    (hwf : WellFormed H roots)
    (hget : getObj H boxAddr = some o) (hrc : o.rc > 0) (hfpos : fpos < o.layout.arity) :
    let r := s1BoxTakeField H boxAddr fpos
    WellFormed r.1 (r.2.1 :: roots) := by
  dsimp only
  have hcond : (o.rc > 0 && fpos < o.layout.arity) = true := by
    simp [hrc, hfpos]
  have hbaLt : boxAddr < H.length := getObj_some_lt H boxAddr o hget
  obtain ⟨hlen, hslots⟩ := hwf.heapTyped boxAddr o hget hrc
  have hfposFields : fpos < o.fields.length := by
    unfold BoxLayout.arity at hfpos; omega
  dsimp only [s1BoxTakeField]
  rw [hget]
  dsimp only
  rw [hcond]
  simp only [↓reduceIte]
  by_cases hsteal : (o.layout.isRcSlot fpos && o.rc == 1) = true
  · -- Unique-steal path: zero slot `fpos`, transfer ownership without `s1_rc_dup`
    simp only [hsteal, ↓reduceIte]
    have hrc1 : o.rc = 1 := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hsteal
      exact hsteal.2
    have hIsRc : o.layout.isRcSlot fpos = true := by
      simp only [Bool.and_eq_true] at hsteal
      exact hsteal.1
    let val := o.fields.getD fpos .vNull
    let o' : HeapObj := { o with fields := o.fields.set fpos .vNull }
    let H' := setObj H boxAddr (some o')
    have hlive : ∀ b ob, getObj H b = some ob → ob.rc > 0 →
        ∃ ob', getObj H' b = some ob' ∧ ob'.rc > 0 ∧ ob'.layout.typeId = ob.layout.typeId := by
      intro b ob hgetB hrcB
      by_cases hbb : b = boxAddr
      · subst hbb
        rw [hget] at hgetB; cases hgetB
        exact ⟨o', getObj_setObj_eq H b (some o') hbaLt, hrc, rfl⟩
      · exact ⟨ob, by rw [getObj_setObj_ne H boxAddr b _ hbb]; exact hgetB, hrcB, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- NoDangling
      constructor
      · intro a hmem
        cases List.mem_cons.mp hmem with
        | inl heq =>
          have hmemF : Val.vPtr a ∈ o.fields :=
            mem_of_getD_eq_vPtr o.fields fpos a hfposFields heq.symm
          obtain ⟨c, hgetC, hrcC⟩ := hwf.noDangling.2 boxAddr o hget hrc a hmemF
          obtain ⟨c', hgetC', hrcC', _⟩ := hlive a c hgetC hrcC
          exact ⟨c', hgetC', hrcC'⟩
        | inr htl =>
          obtain ⟨c, hgetC, hrcC⟩ := hwf.noDangling.1 a htl
          obtain ⟨c', hgetC', hrcC', _⟩ := hlive a c hgetC hrcC
          exact ⟨c', hgetC', hrcC'⟩
      · intro p op hgetP hrcP a hmemA
        by_cases hpb : p = boxAddr
        · subst hpb
          rw [getObj_setObj_eq H p (some o') hbaLt] at hgetP
          cases hgetP
          have hmemOld : Val.vPtr a ∈ o.fields := by
            have hposNew : countPtrInList a (o.fields.set fpos .vNull) > 0 :=
              (countPtrInList_pos_iff_mem a _).mpr hmemA
            have hset := countPtrInList_set a o.fields fpos .vNull hfposFields
            rw [countPtrVal_vNull] at hset
            exact (countPtrInList_pos_iff_mem a o.fields).mp (by omega)
          obtain ⟨c, hgetC, hrcC⟩ := hwf.noDangling.2 p o hget hrc a hmemOld
          obtain ⟨c', hgetC', hrcC', _⟩ := hlive a c hgetC hrcC
          exact ⟨c', hgetC', hrcC'⟩
        · rw [getObj_setObj_ne H boxAddr p _ hpb] at hgetP
          obtain ⟨c, hgetC, hrcC⟩ := hwf.noDangling.2 p op hgetP hrcP a hmemA
          obtain ⟨c', hgetC', hrcC', _⟩ := hlive a c hgetC hrcC
          exact ⟨c', hgetC', hrcC'⟩
    · -- RcExact (exact conservation: -1 from o.fields[fpos], +1 in roots)
      intro a oa hgetA
      have hrcOld : oa.rc = totalRefs H roots a := by
        by_cases hab : a = boxAddr
        · subst hab
          rw [getObj_setObj_eq H a (some o') hbaLt] at hgetA
          cases hgetA
          exact hwf.rcExact a o hget
        · rw [getObj_setObj_ne H boxAddr a _ hab] at hgetA
          exact hwf.rcExact a oa hgetA
      have hheapSet := countHeapRefs_setObj H boxAddr (some o') a hbaLt
      rw [hget] at hheapSet
      simp only [o', countObjRefs, hrc, ↓reduceIte] at hheapSet
      have hfieldSet := countPtrInList_set a o.fields fpos .vNull hfposFields
      rw [countPtrVal_vNull] at hfieldSet
      unfold totalRefs at hrcOld ⊢
      simp only [countPtrInList]
      omega
    · -- HeapTyped (slot fpos is tyPtr so .vNull is well-typed!)
      intro a oa hgetA hrcA
      by_cases hab : a = boxAddr
      · subst hab
        rw [getObj_setObj_eq H a (some o') hbaLt] at hgetA
        cases hgetA
        refine ⟨by simp [o', List.length_set, hlen], ?_⟩
        intro i hi
        by_cases hif : i = fpos
        · subst hif
          simp only [o', getD_set_eq o.fields .vNull i .vNull hfposFields]
          cases hst : o.layout.slots.getD i .tyScalar with
          | tyScalar =>
            unfold BoxLayout.isRcSlot at hIsRc
            rw [hst] at hIsRc
            cases hIsRc
          | tyPtr tid => simp [ValHasSlotTy]
        · simp only [o', getD_set_ne o.fields .vNull fpos i .vNull hif]
          exact valHasSlotTy_of_live_equiv H H' hlive _ _ (hslots i hi)
      · rw [getObj_setObj_ne H boxAddr a _ hab] at hgetA
        obtain ⟨hlenA, hslotsA⟩ := hwf.heapTyped a oa hgetA hrcA
        refine ⟨hlenA, fun i hi => valHasSlotTy_of_live_equiv H H' hlive _ _ (hslotsA i hi)⟩
    · -- AcyclicHeap (strictly fewer edges, same rank works!)
      obtain ⟨rank, hrank⟩ := hwf.acyclic
      refine ⟨rank, ?_⟩
      intro p op hgetP hrcP a hmemA
      by_cases hpb : p = boxAddr
      · subst hpb
        rw [getObj_setObj_eq H p (some o') hbaLt] at hgetP
        cases hgetP
        have hmemOld : Val.vPtr a ∈ o.fields := by
          have hposNew : countPtrInList a (o.fields.set fpos .vNull) > 0 :=
            (countPtrInList_pos_iff_mem a _).mpr hmemA
          have hset := countPtrInList_set a o.fields fpos .vNull hfposFields
          rw [countPtrVal_vNull] at hset
          exact (countPtrInList_pos_iff_mem a o.fields).mp (by omega)
        exact hrank p o hget hrc a hmemOld
      · rw [getObj_setObj_ne H boxAddr p _ hpb] at hgetP
        exact hrank p op hgetP hrcP a hmemA
  · -- Shared or scalar fallback path
    have hstealF : (o.layout.isRcSlot fpos && (o.rc == 1)) = false := Bool.eq_false_iff.mpr hsteal
    simp only [hstealF, Bool.false_eq_true, ↓reduceIte]
    by_cases hIsRc : o.layout.isRcSlot fpos = true
    · simp only [hIsRc, ↓reduceIte]
      apply s1RcDup_preserves_wellFormed H roots (o.fields.getD fpos .vNull) hwf
      intro c hEq
      have hmem : Val.vPtr c ∈ o.fields := mem_of_getD_eq_vPtr o.fields fpos c hfposFields hEq
      exact hwf.noDangling.2 boxAddr o hget hrc c hmem
    · have hIsRcF : o.layout.isRcSlot fpos = false := Bool.eq_false_iff.mpr hIsRc
      simp only [hIsRcF, Bool.false_eq_true, ↓reduceIte]
      -- Scalar slot: value is vScalar, so pushing onto roots changes no pointer counts
      have hslotTy := hslots fpos (by unfold BoxLayout.arity at hfpos; exact hfpos)
      cases hst : o.layout.slots.getD fpos .tyScalar with
      | tyPtr _ =>
        unfold BoxLayout.isRcSlot at hIsRc
        rw [hst] at hIsRc
        exact absurd rfl hIsRc
      | tyScalar =>
        rw [hst] at hslotTy
        cases hval : o.fields.getD fpos .vNull with
        | vNull => rw [hval] at hslotTy; cases hslotTy
        | vPtr _ => rw [hval] at hslotTy; cases hslotTy
        | vScalar n =>
          refine ⟨?_, ?_, hwf.heapTyped, hwf.acyclic⟩
          · refine ⟨?_, hwf.noDangling.2⟩
            intro a hmem
            cases hmem with
            | tail _ htl => exact hwf.noDangling.1 a htl
          · intro a oa hgetA
            have h0 := hwf.rcExact a oa hgetA
            unfold totalRefs at h0 ⊢
            simp [countPtrInList, countPtrVal]
            exact h0

/-- **Theorem 2b (Unique Steal Preserves Child Refcount)**:
    When `o.rc = 1` and slot `fpos` holds a live RC child `c`, `s1BoxTakeField`
    steals `c` (`didSteal = true`) and leaves `c`'s refcount completely unchanged
    (no spurious bump from 1 to 2). -/
theorem takeField_unique_preserves_child_rc (H : Heap) (roots : List Val)
    (boxAddr c : Addr) (fpos : Nat) (o oc : HeapObj)
    (hwf : WellFormed H roots)
    (hget : getObj H boxAddr = some o) (hrc1 : o.rc = 1)
    (hfpos : fpos < o.layout.arity) (hIsRc : o.layout.isRcSlot fpos = true)
    (hval : o.fields.getD fpos .vNull = .vPtr c) (hgetC : getObj H c = some oc) :
    let r := s1BoxTakeField H boxAddr fpos
    r.2.1 = .vPtr c ∧ r.2.2 = true ∧ getObj r.1 c = some oc := by
  dsimp only
  have hne : c ≠ boxAddr := by
    intro heq; subst heq
    obtain ⟨hlen, _⟩ := hwf.heapTyped c o hget (by omega)
    have hfposFields : fpos < o.fields.length := by
      unfold BoxLayout.arity at hfpos; omega
    have hmem := mem_of_getD_eq_vPtr o.fields fpos c hfposFields hval
    exact wellFormed_no_self_edge H roots hwf c o hget (by omega) hmem
  dsimp only [s1BoxTakeField]
  rw [hget]
  have hcond : (decide (o.rc > 0) && decide (fpos < o.layout.arity)) = true := by
    simp [hrc1, hfpos]
  have hst : (o.layout.isRcSlot fpos && (o.rc == 1)) = true := by
    simp [hIsRc, hrc1]
  dsimp only
  rw [hcond, hst]
  simp only [↓reduceIte]
  refine ⟨hval, trivial, ?_⟩
  rw [getObj_setObj_ne H boxAddr c _ hne]
  exact hgetC

/-- **Theorem 2c (Shared Fallback Preserves Box Fields for Other Aliases)**:
    When `o.rc > 1`, `s1BoxTakeField` never mutates `boxAddr`'s fields, so every
    other alias to `boxAddr` continues to observe the exact same field values. -/
theorem takeField_shared_preserves_box_fields (H : Heap) (roots : List Val)
    (boxAddr : Addr) (fpos : Nat) (o : HeapObj)
    (hwf : WellFormed H roots)
    (hget : getObj H boxAddr = some o) (hrcGt1 : o.rc > 1)
    (hfpos : fpos < o.layout.arity) :
    let r := s1BoxTakeField H boxAddr fpos
    r.2.2 = false ∧ getObj r.1 boxAddr = some o := by
  dsimp only
  have hrcPos : o.rc > 0 := by omega
  have hnot1 : (o.rc == 1) = false := by
    cases h : (o.rc == 1)
    · rfl
    · simp only [beq_iff_eq] at h; omega
  have hcond : (decide (o.rc > 0) && decide (fpos < o.layout.arity)) = true := by
    simp [hrcPos, hfpos]
  have hst : (o.layout.isRcSlot fpos && (o.rc == 1)) = false := by
    simp [hnot1]
  dsimp only [s1BoxTakeField]
  rw [hget]
  dsimp only
  rw [hcond, hst]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  by_cases hIsRc : o.layout.isRcSlot fpos = true
  · simp only [hIsRc, ↓reduceIte]
    cases hval : o.fields.getD fpos .vNull with
    | vScalar _ => simp [s1RcDup, hget]
    | vNull => simp [s1RcDup, hget]
    | vPtr c =>
      have hne : c ≠ boxAddr := by
        intro heq; subst heq
        obtain ⟨hlen, _⟩ := hwf.heapTyped c o hget hrcPos
        have hfposFields : fpos < o.fields.length := by
          unfold BoxLayout.arity at hfpos; omega
        have hmem := mem_of_getD_eq_vPtr o.fields fpos c hfposFields hval
        exact wellFormed_no_self_edge H roots hwf c o hget hrcPos hmem
      dsimp only [s1RcDup]
      cases hgetC : getObj H c with
      | none => exact hget
      | some oc =>
        by_cases hrcC : oc.rc > 0
        · simp only [hrcC, ↓reduceIte]
          rw [getObj_setObj_ne H c boxAddr _ (fun h => hne h.symm)]
          exact hget
        · simp only [hrcC, ↓reduceIte]
          exact hget
  · have hIsRcF : o.layout.isRcSlot fpos = false := Bool.eq_false_iff.mpr hIsRc
    simp only [hIsRcF, Bool.false_eq_true, ↓reduceIte]
    exact hget

/-- Sequential multi-field stealing from a single box `boxAddr`, accumulating
    stolen values onto `roots`. -/
def takeFieldsSeq (H : Heap) (roots : List Val) (boxAddr : Addr) : List Nat → Heap × List Val
  | []      => (H, roots)
  | f :: fs =>
    let r := s1BoxTakeField H boxAddr f
    takeFieldsSeq r.1 (r.2.1 :: roots) boxAddr fs

/-- Helper: `s1BoxTakeField` preserves liveness and layout of `boxAddr`. -/
theorem takeField_preserves_box_live (H : Heap) (roots : List Val)
    (boxAddr : Addr) (fpos : Nat) (o : HeapObj)
    (hwf : WellFormed H roots)
    (hget : getObj H boxAddr = some o) (hrc : o.rc > 0) (hfpos : fpos < o.layout.arity) :
    ∃ o', getObj (s1BoxTakeField H boxAddr fpos).1 boxAddr = some o' ∧
      o'.rc = o.rc ∧ o'.layout = o.layout := by
  have hbaLt : boxAddr < H.length := getObj_some_lt H boxAddr o hget
  have hcond : (decide (o.rc > 0) && decide (fpos < o.layout.arity)) = true := by
    simp [hrc, hfpos]
  dsimp only [s1BoxTakeField]
  rw [hget]
  dsimp only
  rw [hcond]
  simp only [↓reduceIte]
  by_cases hsteal : (o.layout.isRcSlot fpos && o.rc == 1) = true
  · simp only [hsteal, ↓reduceIte]
    exact ⟨{ o with fields := o.fields.set fpos .vNull }, getObj_setObj_eq H boxAddr _ hbaLt, rfl, rfl⟩
  · have hstealF : (o.layout.isRcSlot fpos && (o.rc == 1)) = false := Bool.eq_false_iff.mpr hsteal
    simp only [hstealF, Bool.false_eq_true, ↓reduceIte]
    by_cases hIsRc : o.layout.isRcSlot fpos = true
    · simp only [hIsRc, ↓reduceIte]
      cases hval : o.fields.getD fpos .vNull with
      | vScalar _ => exact ⟨o, hget, rfl, rfl⟩
      | vNull => exact ⟨o, hget, rfl, rfl⟩
      | vPtr c =>
        have hne : c ≠ boxAddr := by
          intro heq; subst heq
          obtain ⟨hlen, _⟩ := hwf.heapTyped c o hget hrc
          have hfposFields : fpos < o.fields.length := by
            unfold BoxLayout.arity at hfpos; omega
          have hmem := mem_of_getD_eq_vPtr o.fields fpos c hfposFields hval
          exact wellFormed_no_self_edge H roots hwf c o hget hrc hmem
        dsimp only [s1RcDup]
        cases hgetC : getObj H c with
        | none => exact ⟨o, hget, rfl, rfl⟩
        | some oc =>
          by_cases hrcC : oc.rc > 0
          · simp only [hrcC, ↓reduceIte]
            rw [getObj_setObj_ne H c boxAddr _ (fun h => hne h.symm)]
            exact ⟨o, hget, rfl, rfl⟩
          · simp only [hrcC, ↓reduceIte]
            exact ⟨o, hget, rfl, rfl⟩
    · have hIsRcF : o.layout.isRcSlot fpos = false := Bool.eq_false_iff.mpr hIsRc
      simp only [hIsRcF, Bool.false_eq_true, ↓reduceIte]
      exact ⟨o, hget, rfl, rfl⟩

/-- **Theorem 2d (Multi-Field Sequential Stealing Soundness)**:
    Stealing any list of in-bounds field indices from a live box `boxAddr`
    preserves full `WellFormed`. -/
theorem takeFieldsSeq_preserves_wellFormed (H : Heap) (roots : List Val)
    (boxAddr : Addr) (fs : List Nat) (o : HeapObj)
    (hwf : WellFormed H roots)
    (hget : getObj H boxAddr = some o) (hrc : o.rc > 0)
    (hfs : ∀ f ∈ fs, f < o.layout.arity) :
    let res := takeFieldsSeq H roots boxAddr fs
    WellFormed res.1 res.2 := by
  induction fs generalizing H roots o with
  | nil => exact hwf
  | cons f rest ih =>
    simp only [takeFieldsSeq]
    have hf : f < o.layout.arity := hfs f (List.Mem.head _)
    have hwf1 := takeField_preserves_wellFormed H roots boxAddr f o hwf hget hrc hf
    obtain ⟨o', hget', hrc', hlay'⟩ :=
      takeField_preserves_box_live H roots boxAddr f o hwf hget hrc hf
    have hrest : ∀ g ∈ rest, g < o'.layout.arity := by
      intro g hg; rw [hlay']; exact hfs g (List.Mem.tail _ hg)
    exact ih _ _ o' hwf1 hget' (by omega) hrest

/-! ### Iterative `s1_rc_drop` Worklist Semantics & Conservation -/

/-- One step of the iterative `s1_rc_drop` worklist: pops the head value `v`
    from the worklist `wl`. If `v = .vPtr a` with `o.rc > 1`, decrements `o.rc`;
    if `o.rc == 1`, zeroes `o.rc` (frees `a`) and pushes all `o.fields` onto `wl`. -/
def dropStep (H : Heap) : List Val → Heap × List Val
  | []      => (H, [])
  | v :: wl =>
    match v with
    | .vPtr a =>
      match getObj H a with
      | none   => (H, wl)
      | some o =>
        if o.rc == 0 then
          (H, wl)
        else if o.rc == 1 then
          let H' := setObj H a (some { o with rc := 0 })
          (H', o.fields ++ wl)
        else
          let H' := setObj H a (some { o with rc := o.rc - 1 })
          (H', wl)
    | _ => (H, wl)

/-- Fuel-bounded iterative `s1_rc_drop` worklist loop. -/
def dropLoop : Nat → Heap → List Val → Heap × List Val
  | 0,     H, wl => (H, wl)
  | n + 1, H, wl =>
    match wl with
    | [] => (H, [])
    | _  =>
      let (H', wl') := dropStep H wl
      dropLoop n H' wl'

/-- Refcount of a single optional heap slot. -/
def slotRc : Option HeapObj → Nat
  | some o => o.rc
  | none   => 0

/-- Sum of refcounts of all live objects in `H`. -/
def totalRcInHeap (H : Heap) : Nat :=
  H.foldr (fun slot acc => slotRc slot + acc) 0

theorem totalRcInHeap_cons (s : Option HeapObj) (H : Heap) :
    totalRcInHeap (s :: H) = slotRc s + totalRcInHeap H := rfl

theorem totalRcInHeap_setObj (H : Heap) (a : Addr) (v : Option HeapObj) (ha : a < H.length) :
    totalRcInHeap (setObj H a v) + slotRc (getObj H a) =
    totalRcInHeap H + slotRc v := by
  unfold setObj getObj
  induction H generalizing a with
  | nil => simp at ha
  | cons s hs ih =>
    cases a with
    | zero =>
      simp [List.set, List.getD, totalRcInHeap_cons]
      omega
    | succ k =>
      simp only [List.length_cons] at ha
      simp only [List.set, List.getD_cons_succ, totalRcInHeap_cons]
      have hrec := ih k (Nat.lt_of_succ_lt_succ ha)
      omega

/-- Each `dropStep` preserves `WellFormed H (wl ++ roots)`!
    Because the pending worklist `wl` holds the exact still-accounted references
    being drained, `wl ++ roots` is a complete root set at every intermediate step. -/
theorem dropStep_preserves_wellFormed (H : Heap) (wl roots : List Val)
    (hwf : WellFormed H (wl ++ roots)) :
    let (H', wl') := dropStep H wl
    WellFormed H' (wl' ++ roots) := by
  cases wl with
  | nil => exact hwf
  | cons v rest =>
    cases v with
    | vScalar n =>
      dsimp [dropStep]
      refine ⟨?_, ?_, hwf.heapTyped, hwf.acyclic⟩
      · refine ⟨fun a hmem => hwf.noDangling.1 a (List.Mem.tail _ hmem), hwf.noDangling.2⟩
      · intro a oa hgetA
        have h0 := hwf.rcExact a oa hgetA
        unfold totalRefs at h0 ⊢
        simp [countPtrInList, countPtrVal] at h0 ⊢
        exact h0
    | vNull =>
      dsimp [dropStep]
      refine ⟨?_, ?_, hwf.heapTyped, hwf.acyclic⟩
      · refine ⟨fun a hmem => hwf.noDangling.1 a (List.Mem.tail _ hmem), hwf.noDangling.2⟩
      · intro a oa hgetA
        have h0 := hwf.rcExact a oa hgetA
        unfold totalRefs at h0 ⊢
        simp [countPtrInList, countPtrVal] at h0 ⊢
        exact h0
    | vPtr a =>
      dsimp [dropStep]
      obtain ⟨oa, hgetA, hrcA⟩ := hwf.noDangling.1 a (List.Mem.head _)
      have haLt : a < H.length := getObj_some_lt H a oa hgetA
      rw [hgetA]
      have hnot0 : (oa.rc == 0) = false := by
        cases h : (oa.rc == 0)
        · rfl
        · simp only [beq_iff_eq] at h; omega
      simp only [hnot0, Bool.false_eq_true, ↓reduceIte]
      by_cases hrc1 : oa.rc == 1
      · -- Freeing `a`: `oa.rc` drops 1 → 0, and `oa.fields` move from heap into `wl`!
        simp only [hrc1, ↓reduceIte]
        have hoa1 : oa.rc = 1 := beq_iff_eq.mp hrc1
        -- `a` has NO remaining references in `rest ++ roots` or any live heap object
        have htotA := hwf.rcExact a oa hgetA
        unfold totalRefs at htotA
        simp only [List.cons_append, countPtrInList, countPtrVal_vPtr_self] at htotA
        have hrest0 : countPtrInList a (rest ++ roots) = 0 := by omega
        have hheap0 : countHeapRefs H a = 0 := by omega
        let H' := setObj H a (some { oa with rc := 0 })
        have hlive : ∀ b ob, getObj H b = some ob → ob.rc > 0 → b ≠ a →
            getObj H' b = some ob ∧ ob.rc > 0 := by
          intro b ob hgetB hrcB hne
          exact ⟨by rw [getObj_setObj_ne H a b _ hne]; exact hgetB, hrcB⟩
        have hneA_of_in_fields : ∀ c, Val.vPtr c ∈ oa.fields → c ≠ a := by
          intro c hmem heq; subst heq
          exact wellFormed_no_self_edge H _ hwf c oa hgetA hrcA hmem
        have hneA_of_in_rest : ∀ c, Val.vPtr c ∈ rest ++ roots → c ≠ a := by
          intro c hmem heq; subst heq
          have hpos := (countPtrInList_pos_iff_mem c (rest ++ roots)).mpr hmem
          omega
        have hneA_of_in_live : ∀ p op, getObj H p = some op → op.rc > 0 →
            ∀ c, Val.vPtr c ∈ op.fields → c ≠ a := by
          intro p op hgetP hrcP c hmem heq; subst heq
          have hle := countObjRefs_le_countHeapRefs H p c
          rw [hgetP] at hle
          simp only [countObjRefs, hrcP, ↓reduceIte] at hle
          have hpos := (countPtrInList_pos_iff_mem c op.fields).mpr hmem
          omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · -- NoDangling
          constructor
          · intro b hmem
            rw [List.append_assoc] at hmem
            cases List.mem_append.mp hmem with
            | inl hmemF =>
              obtain ⟨cb, hgetCb, hrcCb⟩ := hwf.noDangling.2 a oa hgetA hrcA b hmemF
              exact ⟨cb, (hlive b cb hgetCb hrcCb (hneA_of_in_fields b hmemF)).1, hrcCb⟩
            | inr hmemR =>
              obtain ⟨cb, hgetCb, hrcCb⟩ := hwf.noDangling.1 b (List.Mem.tail _ hmemR)
              exact ⟨cb, (hlive b cb hgetCb hrcCb (hneA_of_in_rest b hmemR)).1, hrcCb⟩
          · intro p op hgetP hrcP b hmemB
            by_cases hpa : p = a
            · subst hpa
              rw [getObj_setObj_eq H p _ haLt] at hgetP
              cases hgetP; simp at hrcP
            · rw [getObj_setObj_ne H a p _ hpa] at hgetP
              obtain ⟨cb, hgetCb, hrcCb⟩ := hwf.noDangling.2 p op hgetP hrcP b hmemB
              exact ⟨cb, (hlive b cb hgetCb hrcCb (hneA_of_in_live p op hgetP hrcP b hmemB)).1, hrcCb⟩
        · -- RcExact
          intro b ob hgetB
          have hheapSet := countHeapRefs_setObj H a (some { oa with rc := 0 }) b haLt
          rw [hgetA] at hheapSet
          simp only [countObjRefs, hrcA, ↓reduceIte, Nat.lt_irrefl] at hheapSet
          unfold totalRefs
          rw [List.append_assoc, countPtrInList_append]
          by_cases hba : b = a
          · subst hba
            rw [getObj_setObj_eq H b _ haLt] at hgetB
            cases hgetB
            have hfields0 : countPtrInList b oa.fields = 0 := by
              by_cases hpos : countPtrInList b oa.fields > 0
              · exact absurd ((countPtrInList_pos_iff_mem b oa.fields).mp hpos)
                  (wellFormed_no_self_edge H _ hwf b oa hgetA hrcA)
              · omega
            dsimp only
            omega
          · rw [getObj_setObj_ne H a b _ hba] at hgetB
            have h0 := hwf.rcExact b ob hgetB
            unfold totalRefs at h0
            simp only [List.cons_append, countPtrInList, countPtrVal_vPtr_ne b a (fun h => hba h.symm)] at h0
            omega
        · -- HeapTyped
          intro p op hgetP hrcP
          by_cases hpa : p = a
          · subst hpa
            rw [getObj_setObj_eq H p _ haLt] at hgetP
            cases hgetP; simp at hrcP
          · rw [getObj_setObj_ne H a p _ hpa] at hgetP
            obtain ⟨hlen, hslots⟩ := hwf.heapTyped p op hgetP hrcP
            refine ⟨hlen, ?_⟩
            intro i hi
            have hst := hslots i hi
            cases hty : op.layout.slots.getD i .tyScalar with
            | tyScalar =>
              rw [hty] at hst
              cases hv : op.fields.getD i .vNull with
              | vScalar _ => trivial
              | vNull => rw [hv] at hst; exact hst
              | vPtr _ => rw [hv] at hst; exact hst
            | tyPtr tid =>
              rw [hty] at hst
              cases hv : op.fields.getD i .vNull with
              | vScalar _ => rw [hv] at hst; exact hst
              | vNull => trivial
              | vPtr c =>
                rw [hv] at hst
                obtain ⟨child, hgetC, hrcC, htidC⟩ := hst
                have hmemC : Val.vPtr c ∈ op.fields :=
                  mem_of_getD_eq_vPtr op.fields i c (by omega) hv
                have hneC : c ≠ a := hneA_of_in_live p op hgetP hrcP c hmemC
                exact ⟨child, (hlive c child hgetC hrcC hneC).1, hrcC, htidC⟩
        · -- AcyclicHeap
          obtain ⟨rank, hrank⟩ := hwf.acyclic
          refine ⟨rank, ?_⟩
          intro p op hgetP hrcP c hmemC
          by_cases hpa : p = a
          · subst hpa
            rw [getObj_setObj_eq H p _ haLt] at hgetP
            cases hgetP; simp at hrcP
          · rw [getObj_setObj_ne H a p _ hpa] at hgetP
            exact hrank p op hgetP hrcP c hmemC
      · -- Shared decrement: `oa.rc > 1`, decrements `oa.rc` by 1, stays live!
        have hrc1F : (oa.rc == 1) = false := Bool.eq_false_iff.mpr hrc1
        simp only [hrc1F, Bool.false_eq_true, ↓reduceIte]
        have hoaGt1 : oa.rc > 1 := by
          have hne1 : oa.rc ≠ 1 := fun h => by simp [h] at hrc1
          omega
        let H' := setObj H a (some { oa with rc := oa.rc - 1 })
        have hlive : ∀ b ob, getObj H b = some ob → ob.rc > 0 →
            ∃ ob', getObj H' b = some ob' ∧ ob'.rc > 0 ∧ ob'.layout.typeId = ob.layout.typeId := by
          intro b ob hgetB hrcB
          by_cases hba : b = a
          · subst hba
            rw [hgetA] at hgetB; cases hgetB
            exact ⟨{ oa with rc := oa.rc - 1 }, getObj_setObj_eq H b _ haLt, Nat.sub_pos_of_lt hoaGt1, rfl⟩
          · exact ⟨ob, by rw [getObj_setObj_ne H a b _ hba]; exact hgetB, hrcB, rfl⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · constructor
          · intro b hmem
            obtain ⟨cb, hgetCb, hrcCb⟩ := hwf.noDangling.1 b (List.Mem.tail _ hmem)
            obtain ⟨cb', hgetCb', hrcCb', _⟩ := hlive b cb hgetCb hrcCb
            exact ⟨cb', hgetCb', hrcCb'⟩
          · intro p op hgetP hrcP b hmemB
            by_cases hpa : p = a
            · subst hpa
              rw [getObj_setObj_eq H p _ haLt] at hgetP
              cases hgetP
              obtain ⟨cb, hgetCb, hrcCb⟩ := hwf.noDangling.2 p oa hgetA hrcA b hmemB
              obtain ⟨cb', hgetCb', hrcCb', _⟩ := hlive b cb hgetCb hrcCb
              exact ⟨cb', hgetCb', hrcCb'⟩
            · rw [getObj_setObj_ne H a p _ hpa] at hgetP
              obtain ⟨cb, hgetCb, hrcCb⟩ := hwf.noDangling.2 p op hgetP hrcP b hmemB
              obtain ⟨cb', hgetCb', hrcCb', _⟩ := hlive b cb hgetCb hrcCb
              exact ⟨cb', hgetCb', hrcCb'⟩
        · intro b ob hgetB
          have hheapSet := countHeapRefs_setObj H a (some { oa with rc := oa.rc - 1 }) b haLt
          rw [hgetA] at hheapSet
          have hrcSub : oa.rc - 1 > 0 := by omega
          simp only [countObjRefs, hrcA, hrcSub, ↓reduceIte] at hheapSet
          unfold totalRefs
          by_cases hba : b = a
          · subst hba
            rw [getObj_setObj_eq H b _ haLt] at hgetB
            cases hgetB
            have h0 := hwf.rcExact b oa hgetA
            unfold totalRefs at h0
            simp only [List.cons_append, countPtrInList, countPtrVal_vPtr_self] at h0
            dsimp only
            omega
          · rw [getObj_setObj_ne H a b _ hba] at hgetB
            have h0 := hwf.rcExact b ob hgetB
            unfold totalRefs at h0
            simp only [List.cons_append, countPtrInList, countPtrVal_vPtr_ne b a (fun h => hba h.symm)] at h0
            omega
        · intro p op hgetP hrcP
          by_cases hpa : p = a
          · subst hpa
            rw [getObj_setObj_eq H p _ haLt] at hgetP
            cases hgetP
            obtain ⟨hlen, hslots⟩ := hwf.heapTyped p oa hgetA hrcA
            exact ⟨hlen, fun i hi => valHasSlotTy_of_live_equiv H H' hlive _ _ (hslots i hi)⟩
          · rw [getObj_setObj_ne H a p _ hpa] at hgetP
            obtain ⟨hlen, hslots⟩ := hwf.heapTyped p op hgetP hrcP
            exact ⟨hlen, fun i hi => valHasSlotTy_of_live_equiv H H' hlive _ _ (hslots i hi)⟩
        · obtain ⟨rank, hrank⟩ := hwf.acyclic
          refine ⟨rank, ?_⟩
          intro p op hgetP hrcP c hmemC
          by_cases hpa : p = a
          · subst hpa
            rw [getObj_setObj_eq H p _ haLt] at hgetP
            cases hgetP
            exact hrank p oa hgetA hrcA c hmemC
          · rw [getObj_setObj_ne H a p _ hpa] at hgetP
            exact hrank p op hgetP hrcP c hmemC

/-- `dropLoop` preserves `WellFormed H (wl ++ roots)` for arbitrary fuel `n`. -/
theorem dropLoop_preserves_wellFormed (n : Nat) (H : Heap) (wl roots : List Val)
    (hwf : WellFormed H (wl ++ roots)) :
    let (H', wl') := dropLoop n H wl
    WellFormed H' (wl' ++ roots) := by
  induction n generalizing H wl with
  | zero => exact hwf
  | succ k ih =>
    cases wl with
    | nil => exact hwf
    | cons v rest =>
      dsimp only [dropLoop]
      have h1 := dropStep_preserves_wellFormed H (v :: rest) roots hwf
      exact ih (dropStep H (v :: rest)).1 (dropStep H (v :: rest)).2 h1

/-- `dropStep` strictly decreases `totalRcInHeap H + wl.length` when `wl` is non-empty
    and `WellFormed` holds (when freeing a box, `o.rc` drops by 1 and we must bound
    fields; even simpler, each `dropStep` on `vPtr a` decreases `totalRcInHeap H`,
    and each non-pointer step decreases `wl.length`).
    Using lexicographic fuel `dropFuel H wl` guarantees termination with empty worklist! -/
theorem dropStep_preserves_length (H : Heap) (wl : List Val) :
    (dropStep H wl).1.length = H.length := by
  cases wl with
  | nil => rfl
  | cons v rest =>
    cases v with
    | vScalar _ => rfl
    | vNull => rfl
    | vPtr a =>
      dsimp only [dropStep]
      cases getObj H a with
      | none => rfl
      | some o =>
        by_cases h0 : o.rc == 0
        · simp [h0]
        · by_cases h1 : o.rc == 1
          · simp [h0, h1, length_setObj]
          · simp [h0, h1, length_setObj]

/-- `dropLoop` preserves heap length (`H'.length = H.length`). -/
theorem dropLoop_preserves_length (n : Nat) (H : Heap) (wl : List Val) :
    (dropLoop n H wl).1.length = H.length := by
  induction n generalizing H wl with
  | zero => rfl
  | succ k ih =>
    cases wl with
    | nil => rfl
    | cons v rest =>
      dsimp only [dropLoop]
      rw [ih, dropStep_preserves_length]

/-- Drop a single owned value `v` (mirroring `s1_rc_drop(v)`) with fuel `n`. -/
def s1RcDrop (n : Nat) (H : Heap) (v : Val) : Heap × List Val :=
  dropLoop n H [v]

/-- **Theorem 2e (`s1_rc_drop` Preserves `WellFormed`)**:
    When `dropLoop` finishes (`wl' = []`), the resulting heap and remaining `roots`
    satisfy full `WellFormed`. -/
theorem s1RcDrop_preserves_wellFormed (n : Nat) (H : Heap) (v : Val) (roots : List Val)
    (hwf : WellFormed H (v :: roots))
    (hdone : (s1RcDrop n H v).2 = []) :
    WellFormed (s1RcDrop n H v).1 roots := by
  have h := dropLoop_preserves_wellFormed n H [v] roots hwf
  unfold s1RcDrop at hdone ⊢
  dsimp only at h
  rw [hdone] at h
  exact h

/-- Helper: `dropLoop` on `.vNull :: wl` skips `.vNull` in one step. -/
theorem dropLoop_vNull_cons (n : Nat) (H : Heap) (wl : List Val) :
    dropLoop (n + 1) H (.vNull :: wl) = dropLoop n H wl := rfl

/-- Helper: `dropLoop` on `[]` is a no-op for any fuel. -/
theorem dropLoop_nil (n : Nat) (H : Heap) :
    dropLoop n H [] = (H, []) := by
  cases n <;> rfl

/-- Helper: `dropStep` on `s1RcDup H (.vPtr c)` cancels out to `H` when `oc.rc > 0`! -/
theorem dropStep_s1RcDup_cancel (H : Heap) (c : Addr) (oc : HeapObj) (wl : List Val)
    (hget : getObj H c = some oc) (hrc : oc.rc > 0) :
    dropStep (s1RcDup H (.vPtr c)) (.vPtr c :: wl) = (H, wl) := by
  have hcLt : c < H.length := getObj_some_lt H c oc hget
  have hdup : s1RcDup H (.vPtr c) = setObj H c (some { oc with rc := oc.rc + 1 }) := by
    simp [s1RcDup, hget, hrc]
  rw [hdup]
  dsimp only [dropStep]
  rw [getObj_setObj_eq H c _ hcLt]
  have hnot0 : (oc.rc + 1 == 0) = false := by
    cases h : (oc.rc + 1 == 0)
    · rfl
    · simp only [beq_iff_eq] at h; omega
  have hnot1 : (oc.rc + 1 == 1) = false := by
    cases h : (oc.rc + 1 == 1)
    · rfl
    · simp only [beq_iff_eq] at h; omega
  simp only [hnot0, hnot1, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
  have hsetSame : setObj (setObj H c (some { oc with rc := oc.rc + 1 })) c (some oc) = H := by
    unfold setObj
    have hset2 : ∀ (l : Heap) (i : Addr) (u w : Option HeapObj),
        l.getD i none = w → (l.set i u).set i w = l := by
      intro l i u w hlw
      induction l generalizing i with
      | nil => simp [List.set]
      | cons x xs ih =>
        cases i with
        | zero =>
          simp [List.getD] at hlw
          subst hlw
          simp [List.set]
        | succ k =>
          simp only [List.getD_cons_succ] at hlw
          simp only [List.set, ih k hlw]
    exact hset2 H c _ (some oc) hget
  rw [hsetSame]

/-- **Theorem 2f (Exact Semantic Equivalence of `s1_box_take_field` + `s1_rc_drop`
    vs. Naive `load` + `s1_rc_dup` + `s1_rc_drop` on a Single-Field Box)**:
    On a uniquely owned (`rc == 1`) 1-field RC box (and by direct extension any
    slot `fpos` whose parent drops immediately afterward), `s1_box_take_field`
    followed by `s1_rc_drop(parent)` produces the EXACT same heap and extracted
    value as naive `load` + `s1_rc_dup` + `s1_rc_drop(parent)`, while eliding
    the `s1_rc_dup` + matching `s1_rc_drop` pair on the stolen child! -/
theorem takeField_then_dropParent_equiv_loadDup_unique (H : Heap) (roots : List Val)
    (boxAddr c : Addr) (o oc : HeapObj)
    (hwf : WellFormed H roots)
    (hget : getObj H boxAddr = some o) (hrc1 : o.rc = 1)
    (hfields : o.fields = [.vPtr c])
    (hslot0 : o.layout.arity = 1) (hIsRc : o.layout.isRcSlot 0 = true)
    (hgetC : getObj H c = some oc) (hrcC : oc.rc > 0) :
    let (H_steal, val_steal, _) := s1BoxTakeField H boxAddr 0
    let (H_steal_end, wl_steal) := s1RcDrop 2 H_steal (.vPtr boxAddr)
    let val_naive := o.fields.getD 0 .vNull
    let H_dup := s1RcDup H val_naive
    let (H_naive_end, wl_naive) := s1RcDrop 2 H_dup (.vPtr boxAddr)
    val_steal = val_naive ∧ wl_steal = [] ∧ wl_naive = [] ∧
    getObj H_steal_end c = getObj H_naive_end c ∧
    (∀ b, b ≠ boxAddr → getObj H_steal_end b = getObj H_naive_end b) ∧
    (∃ o1 o2, getObj H_steal_end boxAddr = some o1 ∧ getObj H_naive_end boxAddr = some o2 ∧
      o1.rc = 0 ∧ o2.rc = 0) := by
  have hbaLt : boxAddr < H.length := getObj_some_lt H boxAddr o hget
  have hcLt : c < H.length := getObj_some_lt H c oc hgetC
  have hne : c ≠ boxAddr := by
    intro heq; subst heq
    have hmem : Val.vPtr c ∈ o.fields := by rw [hfields]; exact List.Mem.head _
    exact wellFormed_no_self_edge H roots hwf c o hget (by omega) hmem
  have hval0 : o.fields.getD 0 .vNull = .vPtr c := by rw [hfields]; rfl
  -- Compute steal path
  have hSteal1 : s1BoxTakeField H boxAddr 0 =
      (setObj H boxAddr (some { o with fields := [.vNull] }), .vPtr c, true) := by
    dsimp only [s1BoxTakeField]
    rw [hget]
    simp [hrc1, hslot0, hIsRc, hfields]
  -- Compute naive dup path
  have hDup1 : s1RcDup H (.vPtr c) = setObj H c (some { oc with rc := oc.rc + 1 }) := by
    simp [s1RcDup, hgetC, hrcC]
  dsimp only
  rw [hSteal1, hval0, hDup1]
  dsimp only
  -- Unfold s1RcDrop 2 on steal path
  have hDropSteal : s1RcDrop 2 (setObj H boxAddr (some { o with fields := [.vNull] })) (.vPtr boxAddr) =
      (setObj (setObj H boxAddr (some { o with fields := [.vNull] })) boxAddr (some { o with rc := 0, fields := [.vNull] }), []) := by
    dsimp only [s1RcDrop, dropLoop, dropStep]
    rw [getObj_setObj_eq H boxAddr _ hbaLt]
    simp [hrc1]
  -- Unfold s1RcDrop 2 on naive path
  have hGetBaInDup : getObj (setObj H c (some { oc with rc := oc.rc + 1 })) boxAddr = some o := by
    rw [getObj_setObj_ne H c boxAddr _ (fun h => hne h.symm)]
    exact hget
  have hDropNaive : s1RcDrop 2 (setObj H c (some { oc with rc := oc.rc + 1 })) (.vPtr boxAddr) =
      (setObj (setObj (setObj H c (some { oc with rc := oc.rc + 1 })) boxAddr (some { o with rc := 0 })) c (some oc), []) := by
    dsimp only [s1RcDrop, dropLoop, dropStep]
    rw [hGetBaInDup]
    simp only [hrc1, hfields, List.cons_append, List.nil_append]
    have hnot0 : (1 == 0) = false := rfl
    have h1eq1 : (1 == 1) = true := rfl
    simp only [hnot0, h1eq1, Bool.false_eq_true, ↓reduceIte]
    have hGetCInMid : getObj (setObj (setObj H c (some { oc with rc := oc.rc + 1 })) boxAddr (some { o with rc := 0 })) c =
        some { oc with rc := oc.rc + 1 } := by
      rw [getObj_setObj_ne _ boxAddr c _ hne]
      rw [getObj_setObj_eq H c _ hcLt]
    rw [hfields] at hGetCInMid
    rw [hGetCInMid]
    have hcNot0 : (oc.rc + 1 == 0) = false := by
      cases h : (oc.rc + 1 == 0)
      · rfl
      · simp only [beq_iff_eq] at h; omega
    have hcNot1 : (oc.rc + 1 == 1) = false := by
      cases h : (oc.rc + 1 == 1)
      · rfl
      · simp only [beq_iff_eq] at h; omega
    simp only [hcNot0, hcNot1, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
  rw [hDropSteal, hDropNaive]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · -- Same object at `c`
    rw [getObj_setObj_ne _ boxAddr c _ hne]
    rw [getObj_setObj_ne H boxAddr c _ hne]
    have hcLt2 : c < (setObj (setObj H c (some { oc with rc := oc.rc + 1 })) boxAddr (some { o with rc := 0 })).length := by
      rw [length_setObj, length_setObj]; exact hcLt
    rw [getObj_setObj_eq _ c (some oc) hcLt2]
    exact hgetC
  · -- Same object at every `b ≠ boxAddr`
    intro b hneb
    rw [getObj_setObj_ne _ boxAddr b _ hneb]
    rw [getObj_setObj_ne H boxAddr b _ hneb]
    by_cases hbc : b = c
    · subst hbc
      have hcLt2 : b < (setObj (setObj H b (some { oc with rc := oc.rc + 1 })) boxAddr (some { o with rc := 0 })).length := by
        rw [length_setObj, length_setObj]; exact hcLt
      rw [getObj_setObj_eq _ b (some oc) hcLt2]
      exact hgetC
    · rw [getObj_setObj_ne _ c b _ hbc]
      rw [getObj_setObj_ne _ boxAddr b _ hneb]
      rw [getObj_setObj_ne H c b _ hbc]
  · -- Both have `boxAddr` dead (`rc = 0`)
    have hbaLt1 : boxAddr < (setObj H boxAddr (some { o with fields := [.vNull] })).length := by
      rw [length_setObj]; exact hbaLt
    have hbaLt2 : boxAddr < (setObj H c (some { oc with rc := oc.rc + 1 })).length := by
      rw [length_setObj]; exact hbaLt
    refine ⟨{ o with rc := 0, fields := [.vNull] }, { o with rc := 0 }, ?_, ?_, rfl, rfl⟩
    · exact getObj_setObj_eq _ boxAddr _ hbaLt1
    · rw [getObj_setObj_ne _ c boxAddr _ (fun h => hne h.symm)]
      exact getObj_setObj_eq _ boxAddr _ hbaLt2

/-! ============================================================================
    Part 3: `s1_try_reuse` & `s1_box_alloc_reuse` Operational Semantics & Soundness
    ============================================================================ -/

/-- FIP reuse token returned by `s1_try_reuse` and consumed by `s1_box_alloc_reuse`. -/
inductive ReuseToken where
  | tokNull                       : ReuseToken
  | tokReuse (addr : Addr) (cap : Nat) : ReuseToken
  deriving DecidableEq, Repr

/-- Extended heap well-formedness carrying a pending `ReuseToken`.
    When `tok = .tokReuse a cap`, slot `a` is an allocated shell with `rc = 0`
    (hence zero incoming references from `roots` and live heap objects by `RcExact`)
    and matching capacity `cap`. -/
def WellFormedWithToken (H : Heap) (roots : List Val) (tok : ReuseToken) : Prop :=
  WellFormed H roots ∧
  match tok with
  | .tokNull => True
  | .tokReuse a cap =>
      ∃ o, getObj H a = some o ∧ o.rc = 0 ∧ o.layout.arity = cap

/-- Helper: a dead slot (`o.rc = 0`) is never modified by `dropStep`. -/
theorem dropStep_preserves_dead_slot (H : Heap) (wl : List Val) (a : Addr) (o : HeapObj)
    (hget : getObj H a = some o) (hrc0 : o.rc = 0) :
    getObj (dropStep H wl).1 a = some o := by
  cases wl with
  | nil => exact hget
  | cons v rest =>
    cases v with
    | vScalar _ => exact hget
    | vNull => exact hget
    | vPtr b =>
      dsimp only [dropStep]
      cases hgetB : getObj H b with
      | none => exact hget
      | some ob =>
        by_cases h0 : ob.rc == 0
        · simp only [h0, ↓reduceIte]; exact hget
        · have h0F : (ob.rc == 0) = false := Bool.eq_false_iff.mpr h0
          simp only [h0F, Bool.false_eq_true, ↓reduceIte]
          have hne : a ≠ b := by
            intro heq; subst heq
            rw [hget] at hgetB; cases hgetB
            exact h0 (by simp [hrc0])
          by_cases h1 : ob.rc == 1
          · simp only [h1, ↓reduceIte]
            rw [getObj_setObj_ne H b a _ hne]
            exact hget
          · have h1F : (ob.rc == 1) = false := Bool.eq_false_iff.mpr h1
            simp only [h1F, Bool.false_eq_true, ↓reduceIte]
            rw [getObj_setObj_ne H b a _ hne]
            exact hget

/-- Helper: a dead slot (`o.rc = 0`) is never modified by `dropLoop`. -/
theorem dropLoop_preserves_dead_slot (n : Nat) (H : Heap) (wl : List Val) (a : Addr) (o : HeapObj)
    (hget : getObj H a = some o) (hrc0 : o.rc = 0) :
    getObj (dropLoop n H wl).1 a = some o := by
  induction n generalizing H wl with
  | zero => exact hget
  | succ k ih =>
    cases wl with
    | nil => exact hget
    | cons v rest =>
      dsimp only [dropLoop]
      have h1 := dropStep_preserves_dead_slot H (v :: rest) a o hget hrc0
      exact ih (dropStep H (v :: rest)).1 (dropStep H (v :: rest)).2 h1

/-- Exact runtime semantics of `s1_try_reuse(boxAddr, reqArity)`:
    drops one root reference to `boxAddr` (draining any remaining non-null owned
    children via `dropLoop`), returning `.tokReuse boxAddr reqArity` if `boxAddr`
    was uniquely owned (`rc == 1`) with matching arity `reqArity`, or `.tokNull`
    otherwise. -/
def s1TryReuse (dropFuel : Nat) (H : Heap) (boxAddr : Addr) (reqArity : Nat) :
    Heap × List Val × ReuseToken :=
  match getObj H boxAddr with
  | none => (H, [], .tokNull)
  | some o =>
    let (H', wl') := dropLoop dropFuel H [.vPtr boxAddr]
    if o.rc == 1 && o.layout.arity == reqArity then
      (H', wl', .tokReuse boxAddr reqArity)
    else
      (H', wl', .tokNull)

/-- Exact runtime semantics of `s1_box_alloc_reuse(tok, newLayout, newFields)`:
    reuses `a` in place with `rc := 1` when `tok = .tokReuse a cap` and
    `cap == newLayout.arity`; otherwise falls back to fresh allocation `allocObj`. -/
def s1BoxAllocReuse (H : Heap) (tok : ReuseToken) (newLayout : BoxLayout) (newFields : List Val) :
    Heap × Addr :=
  let obj : HeapObj := { rc := 1, layout := newLayout, fields := newFields }
  match tok with
  | .tokReuse a cap =>
    if cap == newLayout.arity then
      (setObj H a (some obj), a)
    else
      allocObj H obj
  | .tokNull =>
    allocObj H obj

/-- **Theorem 3a (`s1_try_reuse` Soundness)**:
    Dropping a dead-owner root `boxAddr` via `s1TryReuse` (with fuel `n + 1`
    sufficient to drain the worklist) produces a `WellFormedWithToken` state. -/
theorem tryReuse_preserves_wellFormedWithToken (n : Nat) (H : Heap) (roots : List Val)
    (boxAddr : Addr) (reqArity : Nat) (o : HeapObj)
    (hwf : WellFormed H (.vPtr boxAddr :: roots))
    (hget : getObj H boxAddr = some o)
    (hdone : (s1TryReuse (n + 1) H boxAddr reqArity).2.1 = []) :
    let r := s1TryReuse (n + 1) H boxAddr reqArity
    WellFormedWithToken r.1 roots r.2.2 := by
  dsimp only
  have hwfDrop := dropLoop_preserves_wellFormed (n + 1) H [.vPtr boxAddr] roots hwf
  dsimp only [s1TryReuse] at hdone ⊢
  rw [hget] at hdone ⊢
  dsimp only at hdone ⊢
  by_cases hreuse : (o.rc == 1 && o.layout.arity == reqArity) = true
  · simp only [hreuse, ↓reduceIte] at hdone ⊢
    have hrc1 : o.rc = 1 := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hreuse; exact hreuse.1
    have harity : o.layout.arity = reqArity := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hreuse; exact hreuse.2
    have hwfEnd : WellFormed (dropLoop (n + 1) H [.vPtr boxAddr]).1 roots := by
      dsimp only at hwfDrop
      rw [hdone] at hwfDrop
      exact hwfDrop
    refine ⟨hwfEnd, ?_⟩
    -- After step 1 of dropLoop (n + 1), boxAddr has rc = 0, and dropLoop n preserves it
    have hbaLt : boxAddr < H.length := getObj_some_lt H boxAddr o hget
    have hstep1 : dropStep H [.vPtr boxAddr] =
        (setObj H boxAddr (some { o with rc := 0 }), o.fields ++ []) := by
      dsimp only [dropStep]
      rw [hget]
      have h0 : (1 == 0) = false := rfl
      simp [hrc1, h0]
    have hdead1 : getObj (dropStep H [.vPtr boxAddr]).1 boxAddr = some { o with rc := 0 } := by
      rw [hstep1]
      exact getObj_setObj_eq H boxAddr _ hbaLt
    have hdeadEnd : getObj (dropLoop (n + 1) H [.vPtr boxAddr]).1 boxAddr = some { o with rc := 0 } := by
      dsimp only [dropLoop]
      exact dropLoop_preserves_dead_slot n _ _ boxAddr { o with rc := 0 } hdead1 rfl
    exact ⟨{ o with rc := 0 }, hdeadEnd, rfl, harity⟩
  · have hreuseF : (o.rc == 1 && o.layout.arity == reqArity) = false := Bool.eq_false_iff.mpr hreuse
    simp only [hreuseF, Bool.false_eq_true, ↓reduceIte] at hdone ⊢
    have hwfEnd : WellFormed (dropLoop (n + 1) H [.vPtr boxAddr]).1 roots := by
      dsimp only at hwfDrop
      rw [hdone] at hwfDrop
      exact hwfDrop
    exact ⟨hwfEnd, trivial⟩

/-- Helper: fresh allocation `allocObj` with owned `newFields` preserves `WellFormed`. -/
theorem allocObj_preserves_wellFormed (H : Heap) (roots newFields : List Val)
    (newLayout : BoxLayout)
    (hwf : WellFormed H (newFields ++ roots))
    (hlen : newFields.length = newLayout.slots.length)
    (htyped : ∀ i, i < newLayout.slots.length →
      ValHasSlotTy H (newFields.getD i .vNull) (newLayout.slots.getD i .tyScalar)) :
    let obj : HeapObj := { rc := 1, layout := newLayout, fields := newFields }
    let (H', resAddr) := allocObj H obj
    WellFormed H' (.vPtr resAddr :: roots) := by
  dsimp only
  let obj : HeapObj := { rc := 1, layout := newLayout, fields := newFields }
  let H' := (allocObj H obj).1
  have hEqNew : getObj (allocObj H obj).1 H.length = some obj := getObj_allocObj_eq H obj
  have hlive : ∀ b ob, getObj H b = some ob → ob.rc > 0 →
      ∃ ob', getObj H' b = some ob' ∧ ob'.rc > 0 ∧ ob'.layout.typeId = ob.layout.typeId := by
    intro b ob hgetB hrcB
    have hne : b ≠ H.length := Nat.ne_of_lt (getObj_some_lt H b ob hgetB)
    exact ⟨ob, by rw [getObj_allocObj_ne H obj b hne]; exact hgetB, hrcB, rfl⟩
  have hnotInFields : Val.vPtr H.length ∉ newFields := by
    intro hmem
    obtain ⟨o, hget, _⟩ := hwf.noDangling.1 H.length (List.mem_append_left roots hmem)
    exact Nat.lt_irrefl H.length (getObj_some_lt H H.length o hget)
  have hnotInRoots : Val.vPtr H.length ∉ roots := by
    intro hmem
    obtain ⟨o, hget, _⟩ := hwf.noDangling.1 H.length (List.mem_append_right newFields hmem)
    exact Nat.lt_irrefl H.length (getObj_some_lt H H.length o hget)
  have hheap0 : countHeapRefs H H.length = 0 := by
    by_cases hpos : countHeapRefs H H.length > 0
    · obtain ⟨p, op, hgetP, hrcP, hmemP⟩ := exists_live_parent_of_countHeapRefs_pos H H.length hpos
      obtain ⟨c, hgetC, _⟩ := hwf.noDangling.2 p op hgetP hrcP H.length hmemP
      exact absurd (getObj_some_lt H H.length c hgetC) (Nat.lt_irrefl _)
    · omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- NoDangling
    constructor
    · intro a hmem
      cases List.mem_cons.mp hmem with
      | inl heq =>
        cases heq
        exact ⟨obj, getObj_allocObj_eq H obj, Nat.one_pos⟩
      | inr htl =>
        obtain ⟨o, hgetO, hrcO⟩ := hwf.noDangling.1 a (List.mem_append_right newFields htl)
        obtain ⟨o', hgetO', hrcO', _⟩ := hlive a o hgetO hrcO
        exact ⟨o', hgetO', hrcO'⟩
    · intro p op hgetP hrcP a hmemA
      by_cases hp : p = H.length
      · subst hp
        rw [hEqNew] at hgetP
        cases hgetP
        obtain ⟨c, hgetC, hrcC⟩ := hwf.noDangling.1 a (List.mem_append_left roots hmemA)
        obtain ⟨c', hgetC', hrcC', _⟩ := hlive a c hgetC hrcC
        exact ⟨c', hgetC', hrcC'⟩
      · rw [getObj_allocObj_ne H obj p hp] at hgetP
        obtain ⟨c, hgetC, hrcC⟩ := hwf.noDangling.2 p op hgetP hrcP a hmemA
        obtain ⟨c', hgetC', hrcC', _⟩ := hlive a c hgetC hrcC
        exact ⟨c', hgetC', hrcC'⟩
  · -- RcExact
    intro a oa hgetA
    unfold totalRefs
    rw [countHeapRefs_allocObj]
    have hResAddr : (allocObj H obj).2 = H.length := rfl
    rw [hResAddr]
    simp only [countPtrInList, countObjRefs, Nat.one_pos, ↓reduceIte]
    by_cases ha : a = H.length
    · subst ha
      rw [hEqNew] at hgetA
      cases hgetA
      have hr0 : countPtrInList H.length roots = 0 := by
        by_cases hpos : countPtrInList H.length roots > 0
        · exact absurd ((countPtrInList_pos_iff_mem _ _).mp hpos) hnotInRoots
        · omega
      have hf0 : countPtrInList H.length newFields = 0 := by
        by_cases hpos : countPtrInList H.length newFields > 0
        · exact absurd ((countPtrInList_pos_iff_mem _ _).mp hpos) hnotInFields
        · omega
      rw [countPtrVal_vPtr_self, hr0, hheap0, hf0]
    · rw [getObj_allocObj_ne H obj a ha] at hgetA
      have h0 := hwf.rcExact a oa hgetA
      unfold totalRefs at h0
      rw [countPtrInList_append] at h0
      rw [countPtrVal_vPtr_ne a H.length (fun h => ha h.symm)]
      omega
  · -- HeapTyped
    intro a oa hgetA hrcA
    by_cases ha : a = H.length
    · subst ha
      rw [hEqNew] at hgetA
      cases hgetA
      refine ⟨hlen, fun i hi => valHasSlotTy_of_live_equiv H H' hlive _ _ (htyped i hi)⟩
    · rw [getObj_allocObj_ne H obj a ha] at hgetA
      obtain ⟨hlenA, hslotsA⟩ := hwf.heapTyped a oa hgetA hrcA
      refine ⟨hlenA, fun i hi => valHasSlotTy_of_live_equiv H H' hlive _ _ (hslotsA i hi)⟩
  · -- AcyclicHeap: rank' H.length = 1 + maxRankInHeap rank H 0
    obtain ⟨rank, hrank⟩ := hwf.acyclic
    let M := maxRankInHeap rank H 0
    let rank' : Addr → Nat := fun b => if b == H.length then M + 1 else rank b
    refine ⟨rank', ?_⟩
    intro p op hgetP hrcP c hmemC
    by_cases hp : p = H.length
    · subst hp
      rw [hEqNew] at hgetP
      cases hgetP
      have hcNe : c ≠ H.length := fun heq => hnotInFields (heq ▸ hmemC)
      obtain ⟨oc, hgetC, hrcC⟩ := hwf.noDangling.1 c (List.mem_append_left roots hmemC)
      have hleC : rank c ≤ M := by
        have h0 := rank_le_maxRankInHeap rank H 0 c oc hgetC hrcC
        simpa using h0
      have hcBeq : (c == H.length) = false := beq_false_of_ne hcNe
      simp only [rank', beq_self_eq_true, hcBeq, Bool.false_eq_true, ↓reduceIte]
      omega
    · rw [getObj_allocObj_ne H obj p hp] at hgetP
      obtain ⟨oc, hgetC, _⟩ := hwf.noDangling.2 p op hgetP hrcP c hmemC
      have hcNe : c ≠ H.length := Nat.ne_of_lt (getObj_some_lt H c oc hgetC)
      have hpBeq : (p == H.length) = false := beq_false_of_ne hp
      have hcBeq : (c == H.length) = false := beq_false_of_ne hcNe
      simp only [rank', hpBeq, hcBeq, Bool.false_eq_true, ↓reduceIte]
      exact hrank p op hgetP hrcP c hmemC

/-- **Theorem 3b (`s1_box_alloc_reuse` Soundness — In-Place Reuse & Fallback)**:
    Consuming a `WellFormedWithToken` state with well-typed owned `newFields`
    restores full `WellFormed` (preserving heap typing, exact RC conservation,
    acyclicity, and zero dangling/leaked pointers) on BOTH in-place reuse and
    fresh-allocation fallback! -/
theorem allocReuse_preserves_wellFormed (H : Heap) (roots newFields : List Val)
    (tok : ReuseToken) (newLayout : BoxLayout)
    (hwft : WellFormedWithToken H (newFields ++ roots) tok)
    (hlen : newFields.length = newLayout.slots.length)
    (htyped : ∀ i, i < newLayout.slots.length →
      ValHasSlotTy H (newFields.getD i .vNull) (newLayout.slots.getD i .tyScalar)) :
    let (H', resAddr) := s1BoxAllocReuse H tok newLayout newFields
    WellFormed H' (.vPtr resAddr :: roots) := by
  dsimp only
  cases tok with
  | tokNull =>
    exact allocObj_preserves_wellFormed H roots newFields newLayout hwft.1 hlen htyped
  | tokReuse a cap =>
    dsimp only [s1BoxAllocReuse]
    by_cases hcap : (cap == newLayout.arity) = true
    · simp only [hcap, ↓reduceIte]
      obtain ⟨hwf, ⟨oOld, hgetA, hrc0, _⟩⟩ := hwft
      have haLt : a < H.length := getObj_some_lt H a oOld hgetA
      let obj : HeapObj := { rc := 1, layout := newLayout, fields := newFields }
      let H' := setObj H a (some obj)
      -- By RcExact + oOld.rc = 0, `a` has ZERO references in `newFields`, `roots`, or live heap!
      have htotA : 0 = totalRefs H (newFields ++ roots) a := by
        have h0 := hwf.rcExact a oOld hgetA
        rw [hrc0] at h0; exact h0
      unfold totalRefs at htotA
      rw [countPtrInList_append] at htotA
      have hf0 : countPtrInList a newFields = 0 := by omega
      have hr0 : countPtrInList a roots = 0 := by omega
      have hheap0 : countHeapRefs H a = 0 := by omega
      have hnotInFields : Val.vPtr a ∉ newFields := by
        intro hmem; have := (countPtrInList_pos_iff_mem a newFields).mpr hmem; omega
      have hnotInRoots : Val.vPtr a ∉ roots := by
        intro hmem; have := (countPtrInList_pos_iff_mem a roots).mpr hmem; omega
      have hlive : ∀ b ob, getObj H b = some ob → ob.rc > 0 →
          ∃ ob', getObj H' b = some ob' ∧ ob'.rc > 0 ∧ ob'.layout.typeId = ob.layout.typeId := by
        intro b ob hgetB hrcB
        have hne : b ≠ a := by
          intro heq; subst heq; rw [hgetA] at hgetB; cases hgetB; omega
        exact ⟨ob, by rw [getObj_setObj_ne H a b _ hne]; exact hgetB, hrcB, rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- NoDangling
        constructor
        · intro b hmem
          cases List.mem_cons.mp hmem with
          | inl heq =>
            cases heq
            exact ⟨obj, getObj_setObj_eq H a (some obj) haLt, Nat.one_pos⟩
          | inr htl =>
            obtain ⟨ob, hgetB, hrcB⟩ := hwf.noDangling.1 b (List.mem_append_right newFields htl)
            obtain ⟨ob', hgetB', hrcB', _⟩ := hlive b ob hgetB hrcB
            exact ⟨ob', hgetB', hrcB'⟩
        · intro p op hgetP hrcP b hmemB
          by_cases hp : p = a
          · subst hp
            rw [getObj_setObj_eq H p (some obj) haLt] at hgetP
            cases hgetP
            obtain ⟨cb, hgetCb, hrcCb⟩ := hwf.noDangling.1 b (List.mem_append_left roots hmemB)
            obtain ⟨cb', hgetCb', hrcCb', _⟩ := hlive b cb hgetCb hrcCb
            exact ⟨cb', hgetCb', hrcCb'⟩
          · rw [getObj_setObj_ne H a p _ hp] at hgetP
            obtain ⟨cb, hgetCb, hrcCb⟩ := hwf.noDangling.2 p op hgetP hrcP b hmemB
            obtain ⟨cb', hgetCb', hrcCb', _⟩ := hlive b cb hgetCb hrcCb
            exact ⟨cb', hgetCb', hrcCb'⟩
      · -- RcExact
        intro b ob hgetB
        have hheapSet := countHeapRefs_setObj H a (some obj) b haLt
        rw [hgetA] at hheapSet
        simp only [countObjRefs, hrc0, Nat.lt_irrefl, obj, Nat.one_pos, ↓reduceIte] at hheapSet
        unfold totalRefs
        simp only [countPtrInList]
        by_cases hba : b = a
        · subst hba
          rw [getObj_setObj_eq H b (some obj) haLt] at hgetB
          cases hgetB
          rw [countPtrVal_vPtr_self]
          dsimp only [obj]
          omega
        · rw [getObj_setObj_ne H a b _ hba] at hgetB
          have h0 := hwf.rcExact b ob hgetB
          unfold totalRefs at h0
          rw [countPtrInList_append] at h0
          rw [countPtrVal_vPtr_ne b a (fun h => hba h.symm)]
          omega
      · -- HeapTyped
        intro b ob hgetB hrcB
        by_cases hba : b = a
        · subst hba
          rw [getObj_setObj_eq H b (some obj) haLt] at hgetB
          cases hgetB
          refine ⟨hlen, fun i hi => valHasSlotTy_of_live_equiv H H' hlive _ _ (htyped i hi)⟩
        · rw [getObj_setObj_ne H a b _ hba] at hgetB
          obtain ⟨hlenB, hslotsB⟩ := hwf.heapTyped b ob hgetB hrcB
          refine ⟨hlenB, fun i hi => valHasSlotTy_of_live_equiv H H' hlive _ _ (hslotsB i hi)⟩
      · -- AcyclicHeap: lift rank at reused address `a` above all existing live objects!
        obtain ⟨rank, hrank⟩ := hwf.acyclic
        let M := maxRankInHeap rank H 0
        let rank' : Addr → Nat := fun b => if b == a then M + 1 else rank b
        refine ⟨rank', ?_⟩
        intro p op hgetP hrcP c hmemC
        by_cases hp : p = a
        · subst hp
          rw [getObj_setObj_eq H p (some obj) haLt] at hgetP
          cases hgetP
          have hcNe : c ≠ p := fun heq => hnotInFields (heq ▸ hmemC)
          obtain ⟨oc, hgetC, hrcC⟩ := hwf.noDangling.1 c (List.mem_append_left roots hmemC)
          have hleC : rank c ≤ M := by
            have h0 := rank_le_maxRankInHeap rank H 0 c oc hgetC hrcC
            simpa using h0
          have hcBeq : (c == p) = false := beq_false_of_ne hcNe
          simp only [rank', beq_self_eq_true, hcBeq, Bool.false_eq_true, ↓reduceIte]
          omega
        · rw [getObj_setObj_ne H a p _ hp] at hgetP
          obtain ⟨oc, hgetC, hrcC⟩ := hwf.noDangling.2 p op hgetP hrcP c hmemC
          have hcNe : c ≠ a := by
            intro heq; subst heq; rw [hgetA] at hgetC; cases hgetC; omega
          have hpBeq : (p == a) = false := beq_false_of_ne hp
          have hcBeq : (c == a) = false := beq_false_of_ne hcNe
          simp only [rank', hpBeq, hcBeq, Bool.false_eq_true, ↓reduceIte]
          exact hrank p op hgetP hrcP c hmemC
    · have hcapF : (cap == newLayout.arity) = false := Bool.eq_false_iff.mpr hcap
      simp only [hcapF, Bool.false_eq_true, ↓reduceIte]
      exact allocObj_preserves_wellFormed H roots newFields newLayout hwft.1 hlen htyped

/-- **Theorem 3c (`s1_box_alloc_reuse` Preserves Field Values & Untouched Objects)**:
    Reading any slot of the returned box yields the exact `newFields` value, and
    every other address `b ≠ resAddr` is completely unmodified. -/
theorem allocReuse_preserves_field_values_and_others (H : Heap) (roots newFields : List Val)
    (tok : ReuseToken) (newLayout : BoxLayout)
    (hwft : WellFormedWithToken H (newFields ++ roots) tok) :
    let (H', resAddr) := s1BoxAllocReuse H tok newLayout newFields
    getObj H' resAddr = some { rc := 1, layout := newLayout, fields := newFields } ∧
    ∀ b, b ≠ resAddr → getObj H' b = getObj H b := by
  cases tok with
  | tokNull =>
    dsimp only [s1BoxAllocReuse]
    exact ⟨getObj_allocObj_eq H _, fun b hne => getObj_allocObj_ne H _ b hne⟩
  | tokReuse a cap =>
    dsimp only [s1BoxAllocReuse]
    by_cases hcap : (cap == newLayout.arity) = true
    · simp only [hcap, ↓reduceIte]
      obtain ⟨_, ⟨oOld, hgetA, _, _⟩⟩ := hwft
      have haLt : a < H.length := getObj_some_lt H a oOld hgetA
      exact ⟨getObj_setObj_eq H a _ haLt, fun b hne => getObj_setObj_ne H a b _ hne⟩
    · have hcapF : (cap == newLayout.arity) = false := Bool.eq_false_iff.mpr hcap
      simp only [hcapF, Bool.false_eq_true, ↓reduceIte]
      exact ⟨getObj_allocObj_eq H _, fun b hne => getObj_allocObj_ne H _ b hne⟩

/-- **Theorem 3d (Zero Net Heap Allocation on Unique Reuse)**:
    When `o.rc = 1` and `o.layout.arity = newLayout.arity`, `s1TryReuse` +
    `s1BoxAllocReuse` reuses `boxAddr` in place with `H''.length = H.length`
    (strictly zero net heap allocations!). -/
theorem tryReuse_allocReuse_zero_alloc_on_unique (n : Nat) (H : Heap)
    (boxAddr : Addr) (o : HeapObj) (newLayout : BoxLayout) (newFields : List Val)
    (hget : getObj H boxAddr = some o) (hrc1 : o.rc = 1)
    (harity : o.layout.arity = newLayout.arity) :
    let (H1, _, tok) := s1TryReuse n H boxAddr newLayout.arity
    let (H2, resAddr) := s1BoxAllocReuse H1 tok newLayout newFields
    resAddr = boxAddr ∧ H2.length = H.length := by
  dsimp only [s1TryReuse]
  rw [hget]
  simp only [hrc1, harity, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  dsimp only [s1BoxAllocReuse]
  simp only [beq_self_eq_true, ↓reduceIte, length_setObj]
  exact ⟨trivial, dropLoop_preserves_length n H [.vPtr boxAddr]⟩

/-! ============================================================================
    Part 4: Diamond-CFG IR Operational Semantics & Static FIP Reuse Verification
    ============================================================================ -/

/-- One branch of a diamond-CFG FIP reuse transformation (`then` or `else`). -/
structure DiamondBranch where
  reuseArity : Nat
  outLayout  : BoxLayout
  useReuse   : Bool
  deriving DecidableEq, Repr

/-- Structured diamond CFG (`entry -> {then, else} -> join`) mirroring Zed's
    `ir_opt_fip_reuse.zed` diamond rewriter. -/
structure DiamondCfg where
  inArity      : Nat
  thenBranch   : DiamondBranch
  elseBranch   : DiamondBranch
  inCryptosafe : Bool
  deriving DecidableEq, Repr

/-- Fail-closed static diamond-CFG FIP gate:
    1. Rejects `@cryptosafe` functions (no dynamic `rc == 1` branching).
    2. Requires each reusing branch to match `inArity` on both `s1_try_reuse`
       and `s1_box_alloc_reuse`. -/
def diamondFipGateValid (cfg : DiamondCfg) : Bool :=
  !cfg.inCryptosafe &&
  (!cfg.thenBranch.useReuse ||
    (cfg.thenBranch.reuseArity == cfg.inArity && cfg.thenBranch.outLayout.arity == cfg.inArity)) &&
  (!cfg.elseBranch.useReuse ||
    (cfg.elseBranch.reuseArity == cfg.inArity && cfg.elseBranch.outLayout.arity == cfg.inArity))

/-- Execute one branch of a diamond CFG:
    - If `br.useReuse = true`: executes `s1TryReuse` on `boxAddr` followed by
      `s1BoxAllocReuse` with `br.outLayout` and `brFields`.
    - If `br.useReuse = false`: executes `s1RcDrop` on `boxAddr` followed by
      fresh `allocObj`. -/
def evalDiamondBranch (dropFuel : Nat) (H : Heap) (boxAddr : Addr)
    (br : DiamondBranch) (brFields : List Val) : Heap × List Val × Addr :=
  if br.useReuse then
    let (H1, wl1, tok) := s1TryReuse dropFuel H boxAddr br.reuseArity
    let (H2, resAddr) := s1BoxAllocReuse H1 tok br.outLayout brFields
    (H2, wl1, resAddr)
  else
    let (H1, wl1) := s1RcDrop dropFuel H (.vPtr boxAddr)
    let (H2, resAddr) := allocObj H1 { rc := 1, layout := br.outLayout, fields := brFields }
    (H2, wl1, resAddr)

/-- Execute a full diamond CFG (`entry -> {then, else} -> join`) selected by `cond`. -/
def evalDiamondCfg (dropFuel : Nat) (H : Heap) (boxAddr : Addr) (cfg : DiamondCfg)
    (cond : Bool) (thenFields elseFields : List Val) : Heap × List Val × Addr :=
  if cond then
    evalDiamondBranch dropFuel H boxAddr cfg.thenBranch thenFields
  else
    evalDiamondBranch dropFuel H boxAddr cfg.elseBranch elseFields

/-- Helper: branch-level soundness theorem for `evalDiamondBranch`. -/
theorem evalDiamondBranch_sound (n : Nat) (H : Heap) (roots brFields : List Val)
    (boxAddr : Addr) (o : HeapObj) (br : DiamondBranch)
    (hwf : WellFormed H (.vPtr boxAddr :: (brFields ++ roots)))
    (hget : getObj H boxAddr = some o)
    (hlen : brFields.length = br.outLayout.slots.length)
    (hdone : (dropLoop (n + 1) H [.vPtr boxAddr]).2 = [])
    (htypedPost : ∀ i, i < br.outLayout.slots.length →
      ValHasSlotTy (dropLoop (n + 1) H [.vPtr boxAddr]).1
        (brFields.getD i .vNull) (br.outLayout.slots.getD i .tyScalar)) :
    let (H', wl', resAddr) := evalDiamondBranch (n + 1) H boxAddr br brFields
    wl' = [] ∧
    WellFormed H' (.vPtr resAddr :: roots) ∧
    getObj H' resAddr = some { rc := 1, layout := br.outLayout, fields := brFields } := by
  dsimp only [evalDiamondBranch]
  by_cases huse : br.useReuse = true
  · simp only [huse, ↓reduceIte]
    have hdoneTry : (s1TryReuse (n + 1) H boxAddr br.reuseArity).2.1 = [] := by
      dsimp only [s1TryReuse]
      rw [hget]
      by_cases hr : (o.rc == 1 && o.layout.arity == br.reuseArity) = true
      · simp [hr, hdone]
      · have hrF : (o.rc == 1 && o.layout.arity == br.reuseArity) = false := Bool.eq_false_iff.mpr hr
        simp [hrF, hdone]
    have hwft := tryReuse_preserves_wellFormedWithToken n H (brFields ++ roots)
      boxAddr br.reuseArity o hwf hget hdoneTry
    have hH1Eq : (s1TryReuse (n + 1) H boxAddr br.reuseArity).1 =
        (dropLoop (n + 1) H [.vPtr boxAddr]).1 := by
      dsimp only [s1TryReuse]
      rw [hget]
      by_cases hr : (o.rc == 1 && o.layout.arity == br.reuseArity) = true
      · simp [hr]
      · have hrF : (o.rc == 1 && o.layout.arity == br.reuseArity) = false := Bool.eq_false_iff.mpr hr
        simp [hrF]
    have htyped1 : ∀ i, i < br.outLayout.slots.length →
        ValHasSlotTy (s1TryReuse (n + 1) H boxAddr br.reuseArity).1
          (brFields.getD i .vNull) (br.outLayout.slots.getD i .tyScalar) := by
      rw [hH1Eq]; exact htypedPost
    have hwfEnd := allocReuse_preserves_wellFormed _ roots brFields _ br.outLayout hwft hlen htyped1
    have hfieldsEnd := (allocReuse_preserves_field_values_and_others _ roots brFields _ br.outLayout hwft).1
    exact ⟨hdoneTry, hwfEnd, hfieldsEnd⟩
  · have huseF : br.useReuse = false := Bool.eq_false_iff.mpr huse
    simp only [huseF, Bool.false_eq_true, ↓reduceIte]
    have hwfDrop := s1RcDrop_preserves_wellFormed (n + 1) H (.vPtr boxAddr) (brFields ++ roots) hwf hdone
    have hwfEnd := allocObj_preserves_wellFormed _ roots brFields br.outLayout hwfDrop hlen htypedPost
    exact ⟨hdone, hwfEnd, getObj_allocObj_eq _ _⟩

/-- **Theorem 4a (Master Diamond-CFG FIP Reuse Soundness)**:
    For BOTH branches (`cond = true` and `cond = false`) of a diamond CFG,
    `evalDiamondCfg` preserves full `WellFormed` (heap typing, exact RC
    conservation, DAG acyclicity, zero dangling/leaked pointers) and installs
    the exact output fields at the join block! -/
theorem diamond_cfg_fip_sound (n : Nat) (H : Heap) (roots thenFields elseFields : List Val)
    (boxAddr : Addr) (o : HeapObj) (cfg : DiamondCfg) (cond : Bool)
    (hwf : WellFormed H (.vPtr boxAddr :: ((if cond then thenFields else elseFields) ++ roots)))
    (hget : getObj H boxAddr = some o)
    (hdone : (dropLoop (n + 1) H [.vPtr boxAddr]).2 = [])
    (hlen : (if cond then thenFields else elseFields).length =
      (if cond then cfg.thenBranch else cfg.elseBranch).outLayout.slots.length)
    (htypedPost : ∀ i, i < (if cond then cfg.thenBranch else cfg.elseBranch).outLayout.slots.length →
      ValHasSlotTy (dropLoop (n + 1) H [.vPtr boxAddr]).1
        ((if cond then thenFields else elseFields).getD i .vNull)
        ((if cond then cfg.thenBranch else cfg.elseBranch).outLayout.slots.getD i .tyScalar)) :
    let (H', wl', resAddr) := evalDiamondCfg (n + 1) H boxAddr cfg cond thenFields elseFields
    wl' = [] ∧
    WellFormed H' (.vPtr resAddr :: roots) ∧
    getObj H' resAddr = some {
      rc := 1,
      layout := (if cond then cfg.thenBranch else cfg.elseBranch).outLayout,
      fields := if cond then thenFields else elseFields
    } := by
  cases cond with
  | true =>
    simp only [↓reduceIte] at hwf hlen htypedPost ⊢
    exact evalDiamondBranch_sound n H roots thenFields boxAddr o cfg.thenBranch
      hwf hget hlen hdone htypedPost
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hwf hlen htypedPost ⊢
    exact evalDiamondBranch_sound n H roots elseFields boxAddr o cfg.elseBranch
      hwf hget hlen hdone htypedPost

/-- **Theorem 4b (Diamond-CFG Zero Net Heap Allocation on Unique Input)**:
    When `cfg` passes `diamondFipGateValid`, both branches have `useReuse = true`,
    and the input container `boxAddr` is uniquely owned (`o.rc = 1`) with arity
    `cfg.inArity`, BOTH `cond = true` and `cond = false` paths reuse `boxAddr`
    in place with strictly zero net heap growth (`H'.length = H.length`)! -/
theorem diamond_cfg_fip_zero_alloc_unique (n : Nat) (H : Heap)
    (boxAddr : Addr) (o : HeapObj) (cfg : DiamondCfg) (cond : Bool)
    (thenFields elseFields : List Val)
    (hgate : diamondFipGateValid cfg = true)
    (huseT : cfg.thenBranch.useReuse = true)
    (huseE : cfg.elseBranch.useReuse = true)
    (hget : getObj H boxAddr = some o) (hrc1 : o.rc = 1)
    (harity : o.layout.arity = cfg.inArity) :
    let (H', _, resAddr) := evalDiamondCfg n H boxAddr cfg cond thenFields elseFields
    resAddr = boxAddr ∧ H'.length = H.length := by
  unfold diamondFipGateValid at hgate
  simp only [huseT, huseE, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hgate
  obtain ⟨⟨_, ⟨hreqT, houtT⟩⟩, ⟨hreqE, houtE⟩⟩ := hgate
  cases cond with
  | true =>
    dsimp only [evalDiamondCfg, evalDiamondBranch]
    simp only [huseT, ↓reduceIte]
    rw [hreqT, ← houtT]
    exact tryReuse_allocReuse_zero_alloc_on_unique n H boxAddr o cfg.thenBranch.outLayout
      thenFields hget hrc1 (by omega)
  | false =>
    dsimp only [evalDiamondCfg, evalDiamondBranch]
    simp only [huseE, Bool.false_eq_true, ↓reduceIte]
    rw [hreqE, ← houtE]
    exact tryReuse_allocReuse_zero_alloc_on_unique n H boxAddr o cfg.elseBranch.outLayout
      elseFields hget hrc1 (by omega)

/-- **Theorem 4c (Diamond-CFG Shared Input Fallback Preserves Aliases)**:
    When the input container `boxAddr` is shared (`o.rc > 1`), BOTH `cond = true`
    and `cond = false` paths fall back to fresh allocation (`resAddr = H.length ≠ boxAddr`)
    and leave `boxAddr` live (`rc = o.rc - 1 > 0`) with its exact original fields
    intact for all other aliases! -/
theorem diamond_cfg_fip_shared_fallback_preserves_alias (n : Nat) (H : Heap)
    (boxAddr : Addr) (o : HeapObj) (cfg : DiamondCfg) (cond : Bool)
    (thenFields elseFields : List Val)
    (hget : getObj H boxAddr = some o) (hrcGt1 : o.rc > 1) :
    let (H', _, resAddr) := evalDiamondCfg (n + 1) H boxAddr cfg cond thenFields elseFields
    resAddr = H.length ∧
    getObj H' boxAddr = some { o with rc := o.rc - 1 } := by
  have hbaLt : boxAddr < H.length := getObj_some_lt H boxAddr o hget
  have hnot0 : (o.rc == 0) = false := by
    cases h : (o.rc == 0)
    · rfl
    · simp only [beq_iff_eq] at h; omega
  have hnot1 : (o.rc == 1) = false := by
    cases h : (o.rc == 1)
    · rfl
    · simp only [beq_iff_eq] at h; omega
  have hdropShared : dropLoop (n + 1) H [.vPtr boxAddr] =
      (setObj H boxAddr (some { o with rc := o.rc - 1 }), []) := by
    dsimp only [dropLoop, dropStep]
    rw [hget]
    simp only [hnot0, hnot1, Bool.false_eq_true, ↓reduceIte, dropLoop_nil]
  have hlenMid : (setObj H boxAddr (some { o with rc := o.rc - 1 })).length = H.length :=
    length_setObj H boxAddr _
  have hne : boxAddr ≠ H.length := Nat.ne_of_lt hbaLt
  cases cond with
  | true =>
    dsimp only [evalDiamondCfg, evalDiamondBranch]
    by_cases huse : cfg.thenBranch.useReuse = true
    · simp only [huse, ↓reduceIte, s1TryReuse, hget, hnot1, Bool.false_and, Bool.false_eq_true,
        hdropShared, s1BoxAllocReuse]
      refine ⟨hlenMid, ?_⟩
      rw [getObj_allocObj_ne _ _ boxAddr (by rw [hlenMid]; exact hne)]
      exact getObj_setObj_eq H boxAddr _ hbaLt
    · have huseF : cfg.thenBranch.useReuse = false := Bool.eq_false_iff.mpr huse
      simp only [huseF, Bool.false_eq_true, ↓reduceIte, s1RcDrop, hdropShared]
      refine ⟨hlenMid, ?_⟩
      rw [getObj_allocObj_ne _ _ boxAddr (by rw [hlenMid]; exact hne)]
      exact getObj_setObj_eq H boxAddr _ hbaLt
  | false =>
    dsimp only [evalDiamondCfg, evalDiamondBranch]
    by_cases huse : cfg.elseBranch.useReuse = true
    · simp only [huse, Bool.false_eq_true, ↓reduceIte, s1TryReuse, hget, hnot1, Bool.false_and,
        hdropShared, s1BoxAllocReuse]
      refine ⟨hlenMid, ?_⟩
      rw [getObj_allocObj_ne _ _ boxAddr (by rw [hlenMid]; exact hne)]
      exact getObj_setObj_eq H boxAddr _ hbaLt
    · have huseF : cfg.elseBranch.useReuse = false := Bool.eq_false_iff.mpr huse
      simp only [huseF, Bool.false_eq_true, ↓reduceIte, s1RcDrop, hdropShared]
      refine ⟨hlenMid, ?_⟩
      rw [getObj_allocObj_ne _ _ boxAddr (by rw [hlenMid]; exact hne)]
      exact getObj_setObj_eq H boxAddr _ hbaLt

/-! ============================================================================
    Part 5: End-to-End Composition — Owned Field Stealing (`s1_box_take_field`)
            + Diamond-CFG FIP Reuse (`s1_try_reuse` / `s1_box_alloc_reuse`)
    ============================================================================ -/

/-- Canonical 3-slot tree-node layout: `[left : tyPtr tid, right : tyPtr tid, tag : tyScalar]`. -/
def nodeLayout (tid : TypeId) : BoxLayout :=
  { typeId := tid, kind := .s1Box, slots := [.tyPtr tid, .tyPtr tid, .tyScalar] }

/-- Diamond CFG for a functional tree-node update: both branches reuse the 3-slot
    parent node in place (`useReuse = true`, `inArity = 3`). -/
def nodeUpdateDiamondCfg (tid : TypeId) : DiamondCfg :=
  { inArity := 3
    thenBranch := { reuseArity := 3, outLayout := nodeLayout tid, useReuse := true }
    elseBranch := { reuseArity := 3, outLayout := nodeLayout tid, useReuse := true }
    inCryptosafe := false }

theorem nodeUpdateDiamondCfg_gate_valid (tid : TypeId) :
    diamondFipGateValid (nodeUpdateDiamondCfg tid) = true := by
  simp [diamondFipGateValid, nodeUpdateDiamondCfg, nodeLayout, BoxLayout.arity]

/-- End-to-end execution of Zed's combined Field-Steal + Diamond-CFG FIP Reuse
    functional update on a 3-slot node `p`:
    1. Steal child 0 (`left`) via `s1BoxTakeField H p 0` (eliding `s1_rc_dup` if `rc == 1`).
    2. Steal child 1 (`right`) via `s1BoxTakeField H1 p 1` (eliding `s1_rc_dup` if `rc == 1`).
    3. Read scalar slot 2 (`tag`).
    4. Branch on `cond`:
       - `true`: swap children `[right, left, tag + 1]` and reuse `p` via `s1_try_reuse`.
       - `false`: preserve children `[left, right, tag - 1]` and reuse `p` via `s1_try_reuse`.
    Returns `(H_final, resAddr, didSteal0, didSteal1)`. -/
def execStealDiamondNodeUpdate (H : Heap) (p : Addr) (tid : TypeId) (cond : Bool) :
    Heap × Addr × Bool × Bool :=
  let (H1, vL, s0) := s1BoxTakeField H p 0
  let (H2, vR, s1) := s1BoxTakeField H1 p 1
  let tag : Int :=
    match getObj H2 p with
    | some op =>
      match op.fields.getD 2 .vNull with
      | .vScalar k => k
      | _ => 0
    | none => 0
  let thenFields := [vR, vL, .vScalar (tag + 1)]
  let elseFields := [vL, vR, .vScalar (tag - 1)]
  let (H3, _, resAddr) := evalDiamondCfg 4 H2 p (nodeUpdateDiamondCfg tid) cond thenFields elseFields
  (H3, resAddr, s0, s1)

/-- **Theorem 5a (End-to-End Combined Soundness — Unique `rc == 1` Fast Path)**:
    On any uniquely owned 3-slot node `p` holding two distinct live children `cL, cR`
    and scalar `k`:
    1. BOTH child steals elide `s1_rc_dup` (`didSteal0 = true`, `didSteal1 = true`).
    2. `p` is reused IN PLACE (`resAddr = p`) with strictly zero net heap growth
       (`H_final.length = H.length`).
    3. Both children's refcounts are completely preserved (no spurious RC bump).
    4. Output fields at `p` are exact: `[.vPtr cR, .vPtr cL, .vScalar (k + 1)]`
       when `cond = true`, and `[.vPtr cL, .vPtr cR, .vScalar (k - 1)]` when `cond = false`.
    5. Full `WellFormed H_final (.vPtr p :: roots)` holds! -/
theorem combined_steal_diamond_fip_unique_sound (H : Heap) (roots : List Val)
    (p cL cR : Addr) (tid : TypeId) (k : Int) (o oL oR : HeapObj) (cond : Bool)
    (hwf : WellFormed H (.vPtr p :: roots))
    (hgetP : getObj H p = some o) (hrc1 : o.rc = 1)
    (hlay : o.layout = nodeLayout tid)
    (hfields : o.fields = [.vPtr cL, .vPtr cR, .vScalar k])
    (hgetL : getObj H cL = some oL) (hrcL : oL.rc > 0) (htidL : oL.layout.typeId = tid)
    (hgetR : getObj H cR = some oR) (hrcR : oR.rc > 0) (htidR : oR.layout.typeId = tid) :
    let (H_final, resAddr, s0, s1) := execStealDiamondNodeUpdate H p tid cond
    s0 = true ∧ s1 = true ∧
    resAddr = p ∧ H_final.length = H.length ∧
    WellFormed H_final (.vPtr p :: roots) ∧
    getObj H_final p = some {
      rc := 1,
      layout := nodeLayout tid,
      fields := if cond then [.vPtr cR, .vPtr cL, .vScalar (k + 1)]
                else [.vPtr cL, .vPtr cR, .vScalar (k - 1)]
    } ∧
    getObj H_final cL = some oL ∧
    getObj H_final cR = some oR := by
  have hpLt : p < H.length := getObj_some_lt H p o hgetP
  have hneL : cL ≠ p := by
    intro heq; subst heq
    have hmem : Val.vPtr cL ∈ o.fields := by rw [hfields]; exact List.Mem.head _
    exact wellFormed_no_self_edge H _ hwf cL o hgetP (by omega) hmem
  have hneR : cR ≠ p := by
    intro heq; subst heq
    have hmem : Val.vPtr cR ∈ o.fields := by
      rw [hfields]; exact List.Mem.tail _ (List.Mem.head _)
    exact wellFormed_no_self_edge H _ hwf cR o hgetP (by omega) hmem
  -- Step 1: steal slot 0 (cL)
  have hsteal0 : s1BoxTakeField H p 0 =
      (setObj H p (some { o with fields := [.vNull, .vPtr cR, .vScalar k] }), .vPtr cL, true) := by
    dsimp only [s1BoxTakeField]
    rw [hgetP]
    simp [hrc1, hlay, nodeLayout, BoxLayout.arity, BoxLayout.isRcSlot, hfields]
  have hwf1 : WellFormed (setObj H p (some { o with fields := [.vNull, .vPtr cR, .vScalar k] }))
      (.vPtr cL :: .vPtr p :: roots) := by
    have h := takeField_preserves_wellFormed H (.vPtr p :: roots) p 0 o hwf hgetP (by omega)
      (by simp [hlay, nodeLayout, BoxLayout.arity])
    rw [hsteal0] at h
    exact h
  let H1 := setObj H p (some { o with fields := [.vNull, .vPtr cR, .vScalar k] })
  have hgetP1 : getObj H1 p = some { o with fields := [.vNull, .vPtr cR, .vScalar k] } :=
    getObj_setObj_eq H p _ hpLt
  have hpLt1 : p < H1.length := by rw [length_setObj]; exact hpLt
  -- Step 2: steal slot 1 (cR)
  have hsteal1 : s1BoxTakeField H1 p 1 =
      (setObj H1 p (some { o with fields := [.vNull, .vNull, .vScalar k] }), .vPtr cR, true) := by
    dsimp only [s1BoxTakeField]
    rw [hgetP1]
    simp [hrc1, hlay, nodeLayout, BoxLayout.arity, BoxLayout.isRcSlot]
  have hwf2 : WellFormed (setObj H1 p (some { o with fields := [.vNull, .vNull, .vScalar k] }))
      (.vPtr cR :: .vPtr cL :: .vPtr p :: roots) := by
    have h := takeField_preserves_wellFormed H1 (.vPtr cL :: .vPtr p :: roots) p 1
      { o with fields := [.vNull, .vPtr cR, .vScalar k] } hwf1 hgetP1 (by simp [hrc1])
      (by simp [hlay, nodeLayout, BoxLayout.arity])
    rw [hsteal1] at h
    exact h
  let H2 := setObj H1 p (some { o with fields := [.vNull, .vNull, .vScalar k] })
  let o2 : HeapObj := { o with fields := [.vNull, .vNull, .vScalar k] }
  have hgetP2 : getObj H2 p = some o2 := getObj_setObj_eq H1 p _ hpLt1
  have hpLt2 : p < H2.length := by rw [length_setObj]; exact hpLt1
  have hlenH2 : H2.length = H.length := by
    change (setObj (setObj H p _) p _).length = H.length
    rw [length_setObj, length_setObj]
  -- Drop on H2 clears p (whose RC slots are now both .vNull!) in 4 steps with zero child drops!
  have hdrop4 : dropLoop 4 H2 [.vPtr p] = (setObj H2 p (some { o2 with rc := 0 }), []) := by
    dsimp only [dropLoop, dropStep]
    rw [hgetP2]
    have h0 : (1 == 0) = false := rfl
    simp [o2, hrc1, h0]
  let Hmid := setObj H2 p (some { o2 with rc := 0 })
  have hgetL_mid : getObj Hmid cL = some oL := by
    rw [getObj_setObj_ne H2 p cL _ hneL]
    rw [getObj_setObj_ne H1 p cL _ hneL]
    rw [getObj_setObj_ne H p cL _ hneL]
    exact hgetL
  have hgetR_mid : getObj Hmid cR = some oR := by
    rw [getObj_setObj_ne H2 p cR _ hneR]
    rw [getObj_setObj_ne H1 p cR _ hneR]
    rw [getObj_setObj_ne H p cR _ hneR]
    exact hgetR
  -- Permute roots in hwf2 to match `.vPtr p :: (brFields ++ roots)`
  have hwfPerm : ∀ brFields : List Val,
      (∀ a, countPtrInList a (.vPtr p :: (brFields ++ roots)) =
            countPtrInList a (.vPtr cR :: .vPtr cL :: .vPtr p :: roots)) →
      (∀ a, Val.vPtr a ∈ brFields → a = cL ∨ a = cR) →
      WellFormed H2 (.vPtr p :: (brFields ++ roots)) := by
    intro brFields hcnt hmemBr
    refine ⟨?_, ?_, hwf2.heapTyped, hwf2.acyclic⟩
    · refine ⟨?_, hwf2.noDangling.2⟩
      intro a hmem
      cases List.mem_cons.mp hmem with
      | inl heq =>
        cases heq; exact ⟨o2, hgetP2, by simp [o2, hrc1]⟩
      | inr hrest =>
        cases List.mem_append.mp hrest with
        | inl hbr =>
          cases hmemBr a hbr with
          | inl haL =>
            subst haL
            exact hwf2.noDangling.1 a (List.Mem.tail _ (List.Mem.head _))
          | inr haR =>
            subst haR
            exact hwf2.noDangling.1 a (List.Mem.head _)
        | inr hr =>
          exact hwf2.noDangling.1 a (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hr)))
    · intro a oa hgetA
      have h0 := hwf2.rcExact a oa hgetA
      unfold totalRefs at h0 ⊢
      rw [hcnt a]
      exact h0
  dsimp only [execStealDiamondNodeUpdate]
  rw [hsteal0]
  dsimp only
  rw [hsteal1]
  dsimp only
  rw [hgetP2]
  dsimp only
  have htag : (o2.fields.getD 2 .vNull) = .vScalar k := rfl
  rw [htag]
  dsimp only
  -- Now apply diamond_cfg_fip_sound & diamond_cfg_fip_zero_alloc_unique!
  have hzero := diamond_cfg_fip_zero_alloc_unique 4 H2 p o2 (nodeUpdateDiamondCfg tid) cond
    [.vPtr cR, .vPtr cL, .vScalar (k + 1)] [.vPtr cL, .vPtr cR, .vScalar (k - 1)]
    (nodeUpdateDiamondCfg_gate_valid tid) rfl rfl hgetP2 hrc1
    (by simp [o2, hlay, nodeLayout, BoxLayout.arity, nodeUpdateDiamondCfg])
  have hwfBranch : WellFormed H2 (.vPtr p ::
      ((if cond then [.vPtr cR, .vPtr cL, .vScalar (k + 1)]
        else [.vPtr cL, .vPtr cR, .vScalar (k - 1)]) ++ roots)) := by
    apply hwfPerm
    · intro a
      cases cond <;> simp [countPtrInList, countPtrVal] <;> omega
    · intro a hmem
      cases cond
      · simp at hmem; exact hmem
      · simp at hmem; exact Or.symm hmem
  have htypedPost : ∀ i, i < (if cond then (nodeUpdateDiamondCfg tid).thenBranch
        else (nodeUpdateDiamondCfg tid).elseBranch).outLayout.slots.length →
      ValHasSlotTy (dropLoop 4 H2 [.vPtr p]).1
        ((if cond then [.vPtr cR, .vPtr cL, .vScalar (k + 1)]
          else [.vPtr cL, .vPtr cR, .vScalar (k - 1)]).getD i .vNull)
        ((if cond then (nodeUpdateDiamondCfg tid).thenBranch
          else (nodeUpdateDiamondCfg tid).elseBranch).outLayout.slots.getD i .tyScalar) := by
    rw [hdrop4]
    intro i hi
    cases cond with
    | true =>
      simp only [↓reduceIte, nodeUpdateDiamondCfg, nodeLayout] at hi ⊢
      match i with
      | 0 => exact ⟨oR, hgetR_mid, hrcR, htidR⟩
      | 1 => exact ⟨oL, hgetL_mid, hrcL, htidL⟩
      | 2 => trivial
      | n + 3 => simp only [List.length_cons, List.length_nil] at hi; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, nodeUpdateDiamondCfg, nodeLayout] at hi ⊢
      match i with
      | 0 => exact ⟨oL, hgetL_mid, hrcL, htidL⟩
      | 1 => exact ⟨oR, hgetR_mid, hrcR, htidR⟩
      | 2 => trivial
      | n + 3 => simp only [List.length_cons, List.length_nil] at hi; omega
  have hsound := diamond_cfg_fip_sound 3 H2 roots
    [.vPtr cR, .vPtr cL, .vScalar (k + 1)] [.vPtr cL, .vPtr cR, .vScalar (k - 1)]
    p o2 (nodeUpdateDiamondCfg tid) cond hwfBranch hgetP2
    (by rw [hdrop4])
    (by cases cond <;> rfl)
    htypedPost
  have hfinalEq : (evalDiamondCfg 4 H2 p (nodeUpdateDiamondCfg tid) cond
      [.vPtr cR, .vPtr cL, .vScalar (k + 1)] [.vPtr cL, .vPtr cR, .vScalar (k - 1)]).1 =
      setObj Hmid p (some {
        rc := 1,
        layout := nodeLayout tid,
        fields := if cond then [.vPtr cR, .vPtr cL, .vScalar (k + 1)]
                  else [.vPtr cL, .vPtr cR, .vScalar (k - 1)]
      }) := by
    cases cond <;>
      simp [evalDiamondCfg, evalDiamondBranch, nodeUpdateDiamondCfg, s1TryReuse, hgetP2, o2,
        hrc1, hlay, nodeLayout, BoxLayout.arity, hdrop4, s1BoxAllocReuse, Hmid]
  have hresP : (evalDiamondCfg 4 H2 p (nodeUpdateDiamondCfg tid) cond
      [.vPtr cR, .vPtr cL, .vScalar (k + 1)] [.vPtr cL, .vPtr cR, .vScalar (k - 1)]).2.2 = p :=
    hzero.1
  have hlenEq : (evalDiamondCfg 4 H2 p (nodeUpdateDiamondCfg tid) cond
      [.vPtr cR, .vPtr cL, .vScalar (k + 1)] [.vPtr cL, .vPtr cR, .vScalar (k - 1)]).1.length = H2.length :=
    hzero.2
  have hwfFinal : WellFormed (evalDiamondCfg 4 H2 p (nodeUpdateDiamondCfg tid) cond
      [.vPtr cR, .vPtr cL, .vScalar (k + 1)] [.vPtr cL, .vPtr cR, .vScalar (k - 1)]).1
      (.vPtr p :: roots) := by
    cases cond
    · have h : WellFormed
          (evalDiamondBranch 4 H2 p (nodeUpdateDiamondCfg tid).elseBranch
            [.vPtr cL, .vPtr cR, .vScalar (k - 1)]).1
          (.vPtr (evalDiamondBranch 4 H2 p (nodeUpdateDiamondCfg tid).elseBranch
            [.vPtr cL, .vPtr cR, .vScalar (k - 1)]).2.2 :: roots) := hsound.2.1
      have hr : (evalDiamondBranch 4 H2 p (nodeUpdateDiamondCfg tid).elseBranch
          [.vPtr cL, .vPtr cR, .vScalar (k - 1)]).2.2 = p := hresP
      rw [hr] at h
      exact h
    · have h : WellFormed
          (evalDiamondBranch 4 H2 p (nodeUpdateDiamondCfg tid).thenBranch
            [.vPtr cR, .vPtr cL, .vScalar (k + 1)]).1
          (.vPtr (evalDiamondBranch 4 H2 p (nodeUpdateDiamondCfg tid).thenBranch
            [.vPtr cR, .vPtr cL, .vScalar (k + 1)]).2.2 :: roots) := hsound.2.1
      have hr : (evalDiamondBranch 4 H2 p (nodeUpdateDiamondCfg tid).thenBranch
          [.vPtr cR, .vPtr cL, .vScalar (k + 1)]).2.2 = p := hresP
      rw [hr] at h
      exact h
  have hgetFinalP : getObj (evalDiamondCfg 4 H2 p (nodeUpdateDiamondCfg tid) cond
      [.vPtr cR, .vPtr cL, .vScalar (k + 1)] [.vPtr cL, .vPtr cR, .vScalar (k - 1)]).1 p =
      some {
        rc := 1,
        layout := nodeLayout tid,
        fields := if cond then [.vPtr cR, .vPtr cL, .vScalar (k + 1)]
                  else [.vPtr cL, .vPtr cR, .vScalar (k - 1)]
      } := by
    rw [hfinalEq]
    have hpMid : p < Hmid.length := by
      change p < (setObj H2 p _).length
      rw [length_setObj]; exact hpLt2
    exact getObj_setObj_eq Hmid p _ hpMid
  refine ⟨rfl, rfl, hresP, by rw [hlenEq, hlenH2], hwfFinal, hgetFinalP, ?_, ?_⟩
  · rw [hfinalEq, getObj_setObj_ne Hmid p cL _ hneL]
    exact hgetL_mid
  · rw [hfinalEq, getObj_setObj_ne Hmid p cR _ hneR]
    exact hgetR_mid

/-! ============================================================================
    Part 6: Executable Decidable Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Helper layouts for concrete negative-control counterexamples. -/
def leafLayout : BoxLayout :=
  { typeId := 1, kind := .s1Box, slots := [.tyScalar] }

def box1Layout : BoxLayout :=
  { typeId := 2, kind := .s1Box, slots := [.tyPtr 1] }

def box2Layout : BoxLayout :=
  { typeId := 3, kind := .s1Box, slots := [.tyPtr 1, .tyPtr 1] }

def box3Layout : BoxLayout :=
  { typeId := 4, kind := .s1Box, slots := [.tyPtr 1, .tyPtr 1, .tyScalar] }

/-- Buggy `s1_box_take_field` that OMITS the `o.rc == 1` uniqueness guard and
    unconditionally zeroes `o.fields[fpos]`. -/
def buggyUncheckedSteal (H : Heap) (boxAddr : Addr) (fpos : Nat) : Heap × Val :=
  match getObj H boxAddr with
  | none => (H, .vNull)
  | some o =>
    let val := o.fields.getD fpos .vNull
    (setObj H boxAddr (some { o with fields := o.fields.set fpos .vNull }), val)

/-- **Negative Control 1 (Unchecked Steal on Shared Box Corrupts Alias)**:
    Omitting the `o.rc == 1` guard in `s1_box_take_field` zeroes the child slot
    of a shared box (`rc = 2`), so the other alias reads `.vNull` instead of
    `.vPtr 0`! -/
theorem neg_unchecked_steal_shared_corrupts_alias :
    let H0 : Heap := [
      some { rc := 1, layout := leafLayout, fields := [.vScalar 42] },
      some { rc := 2, layout := box1Layout, fields := [.vPtr 0] }
    ]
    let (H1, stolen) := buggyUncheckedSteal H0 1 0
    stolen = .vPtr 0 ∧
    (match getObj H1 1 with
     | some o => o.fields.getD 0 .vNull != .vPtr 0
     | none => false) = true := by
  decide

/-- **Negative Control 2 (Duplicate Steal of Same Field Reads `.vNull`)**:
    Stealing the same field index `0` twice from a unique box yields `.vPtr 0`
    on the first steal and `.vNull` on the second steal (proving the compiler's
    last-read-only / single-steal-per-slot precondition is mandatory!). -/
theorem neg_duplicate_steal_same_field_reads_null :
    let H0 : Heap := [
      some { rc := 1, layout := leafLayout, fields := [.vScalar 99] },
      some { rc := 1, layout := box1Layout, fields := [.vPtr 0] }
    ]
    let (H1, v1, s1) := s1BoxTakeField H0 1 0
    let (_, v2, _) := s1BoxTakeField H1 1 0
    s1 = true ∧ v1 = .vPtr 0 ∧ v2 = .vNull ∧ v2 ≠ v1 := by
  decide

/-- **Negative Control 3 (Eliding `s1_rc_dup` Without Zeroing/Dropping Parent Breaks `RcExact`)**:
    Simply loading `.vPtr 0` into `roots` without calling `s1_rc_dup` and without
    zeroing the parent slot leaves child `0` with `rc = 1` while `totalRefs = 2`,
    violating `RcExact`! -/
theorem neg_elide_dup_without_parent_drop_breaks_rc :
    let H0 : Heap := [
      some { rc := 1, layout := leafLayout, fields := [.vScalar 7] },
      some { rc := 1, layout := box1Layout, fields := [.vPtr 0] }
    ]
    let rootsBad : List Val := [.vPtr 0, .vPtr 1]
    ¬ RcExact H0 rootsBad := by
  dsimp only
  intro hrc
  have h0 := hrc 0 { rc := 1, layout := leafLayout, fields := [.vScalar 7] } rfl
  simp [totalRefs, countPtrInList, countPtrVal, countHeapRefs, countObjRefs] at h0

/-- Buggy `s1_try_reuse` that OMITS the `o.rc == 1` check and unconditionally
    reuses `boxAddr` in place. -/
def buggyUncheckedReuse (H : Heap) (boxAddr : Addr) (newLayout : BoxLayout) (newFields : List Val) :
    Heap :=
  setObj H boxAddr (some { rc := 1, layout := newLayout, fields := newFields })

/-- **Negative Control 4 (Unchecked In-Place Reuse on Shared Box Corrupts Alias & Breaks `RcExact`)**:
    Overwriting a shared box (`rc = 2`) in place corrupts the other alias's
    observed value AND drops its `rc` from 2 to 1 while `totalRefs = 2`! -/
theorem neg_unchecked_reuse_shared_corrupts_alias :
    let H0 : Heap := [
      some { rc := 2, layout := leafLayout, fields := [.vScalar 10] }
    ]
    let H1 := buggyUncheckedReuse H0 0 leafLayout [.vScalar 999]
    let roots1 : List Val := [.vPtr 0, .vPtr 0]
    (getObj H1 0 ≠ getObj H0 0) ∧ ¬ RcExact H1 roots1 := by
  refine ⟨by decide, ?_⟩
  intro hrc
  have h0 := hrc 0 { rc := 1, layout := leafLayout, fields := [.vScalar 999] } rfl
  simp [buggyUncheckedReuse, setObj, totalRefs, countPtrInList, countPtrVal, countHeapRefs, countObjRefs] at h0

/-- **Negative Control 5 (Double `s1_try_reuse` on Same Path Violates `NoDangling`)**:
    Attempting a second `s1_try_reuse` on an already-reclaimed address `0`
    (where `rc = 0` after the first `s1_try_reuse`) finds `o.rc = 0`, so holding
    a second root `.vPtr 0` violates `NoDangling`! -/
theorem neg_double_try_reuse_same_path_fails :
    let H0 : Heap := [
      some { rc := 1, layout := leafLayout, fields := [.vScalar 5] }
    ]
    let (H1, _, tok1) := s1TryReuse 2 H0 0 1
    let (_, _, tok2) := s1TryReuse 2 H1 0 1
    tok1 = .tokReuse 0 1 ∧ tok2 = .tokNull ∧ ¬ NoDangling H1 [.vPtr 0] := by
  refine ⟨by decide, by decide, ?_⟩
  intro hnd
  obtain ⟨o, hget, hrc⟩ := hnd.1 0 (List.Mem.head _)
  simp [dropLoop, dropStep, getObj, setObj, leafLayout, BoxLayout.arity] at hget
  cases hget
  simp at hrc

/-- **Negative Control 6 (In-Place Reuse Without Dropping Un-Stolen Child Leaks Memory)**:
    Overwriting a unique parent box's slot without first dropping its un-stolen
    owned child `0` leaves child `0` with `rc = 1` and `totalRefs = 0` (a memory
    leak violating `RcExact`)! -/
theorem neg_reuse_without_dropping_unstolen_child_leaks :
    let H0 : Heap := [
      some { rc := 1, layout := leafLayout, fields := [.vScalar 123] },
      some { rc := 1, layout := box1Layout, fields := [.vPtr 0] }
    ]
    let H_leak := setObj H0 1 (some { rc := 1, layout := box1Layout, fields := [.vNull] })
    let roots1 : List Val := [.vPtr 1]
    totalRefs H_leak roots1 0 = 0 ∧ ¬ RcExact H_leak roots1 := by
  refine ⟨by decide, ?_⟩
  intro hrc
  have h0 := hrc 0 { rc := 1, layout := leafLayout, fields := [.vScalar 123] } rfl
  simp [setObj, totalRefs, countPtrInList, countPtrVal, countHeapRefs, countObjRefs] at h0

/-- **Negative Control 7 (Mismatched-Arity Reuse Violates `HeapTyped`)**:
    Installing a 2-field payload into a 3-slot `box3Layout` box (bypassing the
    arity equality gate `cap == newLayout.arity`) violates `HeapTyped`! -/
theorem neg_reuse_mismatched_arity_breaks_typing :
    let H_bad : Heap := [
      some { rc := 1, layout := box3Layout, fields := [.vNull, .vNull] }
    ]
    ¬ HeapTyped H_bad := by
  dsimp only
  intro ht
  obtain ⟨hlen, _⟩ := ht 0 { rc := 1, layout := box3Layout, fields := [.vNull, .vNull] } rfl Nat.one_pos
  simp [box3Layout] at hlen

/-! ============================================================================
    Part 7: Kernel-Checked Executable Positive Witnesses
    ============================================================================ -/

/-- Positive Witness 1: Unique `s1_box_take_field` + `s1_rc_drop` yields the exact
    same child refcount (`1`) and extracted value (`.vPtr 0`) as naive `load + dup + drop`. -/
theorem witness_unique_steal_matches_naive_dup_drop :
    let H0 : Heap := [
      some { rc := 1, layout := leafLayout, fields := [.vScalar 77] },
      some { rc := 1, layout := box1Layout, fields := [.vPtr 0] }
    ]
    let (H_s1, v_s, didSteal) := s1BoxTakeField H0 1 0
    let (H_s2, wl_s) := s1RcDrop 2 H_s1 (.vPtr 1)
    let H_n1 := s1RcDup H0 (.vPtr 0)
    let (H_n2, wl_n) := s1RcDrop 2 H_n1 (.vPtr 1)
    didSteal = true ∧ v_s = .vPtr 0 ∧ wl_s = [] ∧ wl_n = [] ∧
    getObj H_s2 0 = getObj H_n2 0 ∧
    (match getObj H_s2 0 with | some o => o.rc == 1 | none => false) = true := by
  decide

/-- Positive Witness 2: Shared `s1_box_take_field` (`rc = 2`) takes the fallback
    dup path, leaves parent box `1` untouched, and bumps child `0` to `rc = 2`. -/
theorem witness_shared_steal_fallback_preserves_alias :
    let H0 : Heap := [
      some { rc := 1, layout := leafLayout, fields := [.vScalar 55] },
      some { rc := 2, layout := box1Layout, fields := [.vPtr 0] }
    ]
    let (H1, v, didSteal) := s1BoxTakeField H0 1 0
    didSteal = false ∧ v = .vPtr 0 ∧
    getObj H1 1 = getObj H0 1 ∧
    (match getObj H1 0 with | some o => o.rc == 2 | none => false) = true := by
  decide

/-- Positive Witness 3: End-to-end combined Field-Steal + Diamond-CFG FIP Reuse
    on a unique 3-slot node (`rc = 1`): both `cond = true` (swap + `tag + 1`) and
    `cond = false` (keep + `tag - 1`) elide both `s1_rc_dup` calls, reuse address `2`
    in place (`H'.length = 3`), and keep both children at `rc = 1`. -/
theorem witness_combined_steal_diamond_fip_both_branches :
    let tid := 10
    let H0 : Heap := [
      some { rc := 1, layout := nodeLayout tid, fields := [.vNull, .vNull, .vScalar 1] },
      some { rc := 1, layout := nodeLayout tid, fields := [.vNull, .vNull, .vScalar 2] },
      some { rc := 1, layout := nodeLayout tid, fields := [.vPtr 0, .vPtr 1, .vScalar 100] }
    ]
    let (H_t, addr_t, s0_t, s1_t) := execStealDiamondNodeUpdate H0 2 tid true
    let (H_f, addr_f, s0_f, s1_f) := execStealDiamondNodeUpdate H0 2 tid false
    s0_t = true ∧ s1_t = true ∧ addr_t = 2 ∧ H_t.length = 3 ∧
    getObj H_t 2 = some { rc := 1, layout := nodeLayout tid, fields := [.vPtr 1, .vPtr 0, .vScalar 101] } ∧
    s0_f = true ∧ s1_f = true ∧ addr_f = 2 ∧ H_f.length = 3 ∧
    getObj H_f 2 = some { rc := 1, layout := nodeLayout tid, fields := [.vPtr 0, .vPtr 1, .vScalar 99] } := by
  decide

/-- Positive Witness 4: Shared 3-slot node (`rc = 2`) in the combined diamond
    pipeline falls back cleanly: leaves original node `2` live (`rc = 1`) with
    unchanged fields and allocates the updated node at address `3`. -/
theorem witness_combined_steal_diamond_shared_fallback :
    let tid := 10
    let H0 : Heap := [
      some { rc := 1, layout := nodeLayout tid, fields := [.vNull, .vNull, .vScalar 1] },
      some { rc := 1, layout := nodeLayout tid, fields := [.vNull, .vNull, .vScalar 2] },
      some { rc := 2, layout := nodeLayout tid, fields := [.vPtr 0, .vPtr 1, .vScalar 100] }
    ]
    let (H_t, addr_t, s0_t, s1_t) := execStealDiamondNodeUpdate H0 2 tid true
    s0_t = false ∧ s1_t = false ∧ addr_t = 3 ∧ H_t.length = 4 ∧
    getObj H_t 2 = some { rc := 1, layout := nodeLayout tid, fields := [.vPtr 0, .vPtr 1, .vScalar 100] } ∧
    getObj H_t 3 = some { rc := 1, layout := nodeLayout tid, fields := [.vPtr 1, .vPtr 0, .vScalar 101] } := by
  decide

end ZedVerify.FieldStealFipReuseSound
