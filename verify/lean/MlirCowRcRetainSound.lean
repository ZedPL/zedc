/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  MLIR/LLVM Perceus RC Runtime (`runtime_rc.zed`) `@zed_rc_push_i64` COW Slow Path
  Element-Retain Conservation, Zero-UAF / Zero-Double-Free / Live-Zero Reclamation,
  and Raw-`memcpy` Missing-Retain Use-After-Free & Double-Free Counterexamples.

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Audit Ref:  Audit #21 Finding F-05 (`21_hdl_mlir_dist_audit.md`)
  Module:     verify/lean/MlirCowRcRetainSound.lean
  Mirrors:
    - `zed/backend/mlir_llvm/runtime_rc.zed`
        (`llvm_rc_alloc_ir`, `llvm_rc_retain_unique_ir`,
         `llvm_rc_release_ir`, `llvm_rc_push_ir` — `@zed_rc_alloc`,
         `@zed_rc_retain`, `@zed_rc_is_unique`, `@zed_rc_release`,
         `@zed_rc_push_i64` `fast_unique` & `slow_cow` paths)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero warnings):

    Part 1 — `S1RcHdr` Metadata Bitfield (`kind = meta & 7`, `elem_rc = meta & 8`),
             Heap State, Reference Multiplicity, and Global RC Conservation Invariant
    Part 2 — Perceus RC Runtime Semantics (`@zed_rc_alloc`, `@zed_rc_retain`,
             `@zed_rc_is_unique`, `@zed_rc_release`, Indexed `0..len-1` Retain Loop,
             Fixed vs. Buggy `@zed_rc_push_i64` COW Slow Path)
    Part 3 — Exact RC Delta & Conservation Lemmas for Element Retain/Release Loops,
             `@zed_rc_release` Preservation, and Empty-Roots `live == 0` Theorem
    Part 4 — Main Soundness Theorems: Fixed COW Element Retain Preserves Global RC
             Conservation, Zero UAF, Zero Double-Free, and `live == 0` After
             Releasing Both Original & Cloned Arrays (Plus Unique Fast Path & Scalar COW)
    Part 5 — Counterexample Theorems: Raw `memcpy` Without Element Retain Breaks RC
             Conservation and Causes Use-After-Free (`rc == 0` While Referenced by Clone)
             and Double-Free (Both Concrete Witness & General Parametric Family)
    Part 6 — Zero-Trust Axiom Verification Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/MlirCowRcRetainSound.lean
-/

namespace ZedVerify.MlirCowRcRetainSound

/-! ============================================================================
    Part 1: `S1RcHdr` Metadata Bitfield, Heap State & Global RC Conservation
    ============================================================================ -/

/-- Heap object identifier (abstract non-null pointer). -/
abbrev ObjId := Nat

/-- `S1RcHdr` kind tag for `S1Str` (`meta & 7 == 0`). -/
def S1_KIND_STR : Nat := 0

/-- `S1RcHdr` kind tag for `S1Arr` (`meta & 7 == 1`). -/
def S1_KIND_ARR : Nat := 1

/-- `S1RcHdr` flag bit indicating array elements are RC-managed pointers (`meta & 8 != 0`). -/
def S1_META_ELEM_RC_BIT : Nat := 8

/-- Canonical metadata for an RC-element array (`S1_KIND_ARR | S1_META_ELEM_RC_BIT = 9`). -/
def S1_META_RC_ARR : Nat := S1_KIND_ARR ||| S1_META_ELEM_RC_BIT

/-- Canonical metadata for a scalar `i64` array (`S1_KIND_ARR = 1`). -/
def S1_META_SCALAR_ARR : Nat := S1_KIND_ARR

/-- Extract `kind = md & 7` (mirrors `%kind = and i64 %meta, 7` in `runtime_rc.zed:123`). -/
def metaKind (md : Nat) : Nat := md &&& 7

/-- Test `elem_rc` bit `md & 8 != 0` (mirrors `and i64 %meta, 8; icmp ne ..., 0` at L131-132). -/
def metaHasRcElems (md : Nat) : Bool := (md &&& S1_META_ELEM_RC_BIT) != 0

/-- Predicate: `md` describes an RC-element array (`kind == 1 && (md & 8) != 0`). -/
def isRcElemArray (md : Nat) : Bool :=
  metaKind md == S1_KIND_ARR && metaHasRcElems md

/-- Predicate: `md` describes a scalar array (`kind == 1 && (md & 8) == 0`). -/
def isScalarArray (md : Nat) : Bool :=
  metaKind md == S1_KIND_ARR && !metaHasRcElems md

theorem meta_bitfield_identities :
    metaKind S1_META_RC_ARR = S1_KIND_ARR ∧
    metaHasRcElems S1_META_RC_ARR = true ∧
    isRcElemArray S1_META_RC_ARR = true ∧
    isScalarArray S1_META_RC_ARR = false ∧
    metaKind S1_META_SCALAR_ARR = S1_KIND_ARR ∧
    metaHasRcElems S1_META_SCALAR_ARR = false ∧
    isRcElemArray S1_META_SCALAR_ARR = false ∧
    isScalarArray S1_META_SCALAR_ARR = true ∧
    isRcElemArray S1_KIND_STR = false := by
  decide

/-- State of a single heap slot in the Perceus RC allocator. -/
inductive ObjState where
  | unalloc
  | live (rc : Nat) (md : Nat) (elems : List ObjId)
  | freed
  deriving DecidableEq, Repr

/-- Perceus RC heap with monotonic fresh-ID allocator and double-free fault latch. -/
structure Heap where
  objs            : Nat → ObjState
  nextId          : Nat
  doubleFreeFault : Bool

/-- Empty initial heap. -/
def Heap.empty : Heap :=
  { objs := fun _ => .unalloc, nextId := 0, doubleFreeFault := false }

/-- Update a single heap slot at `id`. -/
def Heap.setObj (h : Heap) (id : Nat) (st : ObjState) : Heap :=
  { h with objs := fun i => if i = id then st else h.objs i }

theorem Heap.setObj_self (h : Heap) (id : Nat) (st : ObjState) :
    (h.setObj id st).objs id = st := by
  simp [Heap.setObj]

theorem Heap.setObj_ne (h : Heap) (id i : Nat) (st : ObjState) (hne : i ≠ id) :
    (h.setObj id st).objs i = h.objs i := by
  simp [Heap.setObj, hne]

/-- Current reference count of `id` (`0` if unallocated or freed). -/
def rcOf (h : Heap) (id : Nat) : Nat :=
  match h.objs id with
  | .live rc _ _ => rc
  | _ => 0

/-- Metadata word of `id` (`0` if unallocated or freed). -/
def metaOf (h : Heap) (id : Nat) : Nat :=
  match h.objs id with
  | .live _ md _ => md
  | _ => 0

/-- Element list of `id` (`[]` if unallocated or freed). -/
def elemsOf (h : Heap) (id : Nat) : List Nat :=
  match h.objs id with
  | .live _ _ elems => elems
  | _ => []

/-- Predicate: object `id` is currently live with positive RC. -/
def isLive (h : Heap) (id : Nat) : Bool :=
  match h.objs id with
  | .live rc _ _ => rc > 0
  | _ => false

/-- Predicate: object `id` has been freed (`rc == 0`, reclaimed). -/
def isFreed (h : Heap) (id : Nat) : Bool :=
  match h.objs id with
  | .freed => true
  | _ => false

/-- Predicate: `id` is a live leaf RC object (not an RC-element array). -/
def isLiveLeaf (h : Heap) (id : Nat) : Prop :=
  ∃ rc md elems, h.objs id = .live rc md elems ∧ rc > 0 ∧ isRcElemArray md = false

/-! ### Finite Summation & Multiplicity Utilities -/

/-- Exact multiplicity of `target` in a list of object IDs. -/
def countId (target : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = target then 1 else 0) + countId target xs

/-- Remove one occurrence of `target` from a root multiset. -/
def removeOne (target : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = target then xs else x :: removeOne target xs

/-- Sum of `f i` for `i ∈ {0, ..., n - 1}`. -/
def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumRange k f + f k

theorem countId_nil (t : Nat) : countId t [] = 0 := rfl

theorem countId_cons (t x : Nat) (xs : List Nat) :
    countId t (x :: xs) = (if x = t then 1 else 0) + countId t xs := rfl

theorem countId_append (t : Nat) (xs ys : List Nat) :
    countId t (xs ++ ys) = countId t xs + countId t ys := by
  induction xs with
  | nil => simp [countId]
  | cons x xs ih =>
    simp [countId, ih]
    omega

theorem countId_pos_iff_mem (t : Nat) (xs : List Nat) :
    0 < countId t xs ↔ t ∈ xs := by
  induction xs with
  | nil => simp [countId]
  | cons x xs ih =>
    simp only [countId, List.mem_cons]
    by_cases h : x = t
    · subst h
      simp only [↓reduceIte, true_or, iff_true]
      omega
    · simp [h, ih, Ne.symm h]

theorem countId_eq_zero_of_not_mem {t : Nat} {xs : List Nat} (h : t ∉ xs) :
    countId t xs = 0 := by
  have hnp : ¬ (0 < countId t xs) := fun hp => h ((countId_pos_iff_mem t xs).mp hp)
  omega

theorem countId_removeOne_self (t : Nat) (xs : List Nat) (hmem : t ∈ xs) :
    countId t (removeOne t xs) + 1 = countId t xs := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [removeOne, countId]
    by_cases h : x = t
    · subst h; simp; omega
    · simp only [h, ↓reduceIte, countId]
      have hmem' : t ∈ xs := by
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hm
        · exact absurd rfl h
        · exact hm
      have := ih hmem'
      omega

theorem countId_removeOne_ne (t u : Nat) (xs : List Nat) (hne : u ≠ t) :
    countId u (removeOne t xs) = countId u xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [removeOne]
    by_cases h : x = t
    · subst h
      have hne' : x ≠ u := Ne.symm hne
      simp [countId, hne']
    · simp [countId, h, ih]

theorem sumRange_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_zero_of_all_zero {n : Nat} {f : Nat → Nat} (h : ∀ i, i < n → f i = 0) :
    sumRange n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_ge_at {n k : Nat} (f : Nat → Nat) (hk : k < n) :
    f k ≤ sumRange n f := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumRange]
    by_cases heq : k = m
    · subst heq; omega
    · have hkm : k < m := by omega
      have := ih hkm
      omega

theorem sumRange_update {n k : Nat} (f : Nat → Nat) (v : Nat) (hk : k < n) :
    sumRange n (fun i => if i = k then v else f i) + f k = sumRange n f + v := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumRange]
    by_cases heq : k = m
    · subst heq
      have hcongr : sumRange k (fun i => if i = k then v else f i) = sumRange k f :=
        sumRange_congr (fun i hi => by simp [Nat.ne_of_lt hi])
      rw [hcongr]
      simp only [↓reduceIte]
      omega
    · have hkm : k < m := by omega
      have hne : m ≠ k := by omega
      simp only [hne, ↓reduceIte]
      have := ih hkm
      omega

/-! ### Global Reference Counting, Live Object Count & Safety Predicates -/

/-- Number of references held by a single heap slot `st` to `target`. -/
def slotChildRefs (st : ObjState) (target : Nat) : Nat :=
  match st with
  | .live _ md elems => if isRcElemArray md then countId target elems else 0
  | _ => 0

/-- Total heap-internal references to `target` from all live RC-element arrays in `h`. -/
def heapRefs (h : Heap) (target : Nat) : Nat :=
  sumRange h.nextId (fun i => slotChildRefs (h.objs i) target)

/-- Total references to `target` across external roots and live heap arrays. -/
def totalRefs (h : Heap) (roots : List Nat) (target : Nat) : Nat :=
  countId target roots + heapRefs h target

/-- Number of live objects currently allocated in `h` (`g_s1_live_objects`). -/
def liveCount (h : Heap) : Nat :=
  sumRange h.nextId (fun i => if isLive h i then 1 else 0)

/-- Zero Use-After-Free safety: every root and every element of every live RC-element
    array points to a currently live object (`rc > 0`). -/
def NoUaf (h : Heap) (roots : List Nat) : Prop :=
  (∀ r ∈ roots, isLive h r = true) ∧
  (∀ a rc md elems, h.objs a = .live rc md elems → rc > 0 →
    isRcElemArray md = true → ∀ c ∈ elems, isLive h c = true)

/-- Zero Double-Free safety: no object has ever been released while already freed. -/
def NoDoubleFree (h : Heap) : Prop :=
  h.doubleFreeFault = false

/-- Global Perceus RC Conservation Invariant:
    1. No double-free fault has occurred.
    2. All IDs `>= nextId` are unallocated.
    3. Every live object has `rc > 0` equal to its exact `totalRefs h roots id`,
       and if it is an RC-element array, every element is a live leaf RC object
       (stratified two-level ownership: arrays of RC leaves such as strings/boxes/scalar arrays).
    4. Every unallocated or freed object has `totalRefs h roots id = 0`. -/
def HeapWellFormed (h : Heap) (roots : List Nat) : Prop :=
  h.doubleFreeFault = false ∧
  (∀ id, id ≥ h.nextId → h.objs id = .unalloc) ∧
  (∀ id, match h.objs id with
    | .live rc md elems =>
        rc > 0 ∧
        rc = totalRefs h roots id ∧
        (isRcElemArray md = true → ∀ c ∈ elems, isLiveLeaf h c)
    | _ =>
        totalRefs h roots id = 0)

/-- Global RC conservation immediately implies zero Use-After-Free. -/
theorem wellFormed_implies_noUaf {h : Heap} {roots : List Nat}
    (hwf : HeapWellFormed h roots) : NoUaf h roots := by
  rcases hwf with ⟨_, _, hrc⟩
  constructor
  · intro r hr
    have hpos : 0 < countId r roots := (countId_pos_iff_mem r roots).mpr hr
    have hobj := hrc r
    cases hst : h.objs r with
    | unalloc =>
      rw [hst] at hobj
      unfold totalRefs at hobj
      omega
    | freed =>
      rw [hst] at hobj
      unfold totalRefs at hobj
      omega
    | live rc md elems =>
      rw [hst] at hobj
      simp [isLive, hst, hobj.1]
  · intro a rc md elems ha _ hrcArr c hc
    have hobj := hrc a
    rw [ha] at hobj
    rcases hobj.2.2 hrcArr c hc with ⟨rc', m', e', hcs, hrcpos, _⟩
    simp [isLive, hcs, hrcpos]

/-- Global RC conservation immediately implies zero Double-Free. -/
theorem wellFormed_implies_noDoubleFree {h : Heap} {roots : List Nat}
    (hwf : HeapWellFormed h roots) : NoDoubleFree h :=
  hwf.1

/-- An empty heap with no roots is well-formed and has `liveCount = 0`. -/
theorem empty_heap_wellFormed :
    HeapWellFormed Heap.empty [] ∧ liveCount Heap.empty = 0 := by
  refine ⟨⟨rfl, fun _ _ => rfl, ?_⟩, rfl⟩
  intro id
  simp [Heap.empty, totalRefs, heapRefs, sumRange, countId]

/-- Helper: under `HeapWellFormed`, any live object has `id < h.nextId`. -/
theorem wellFormed_live_lt_nextId {h : Heap} {roots : List Nat}
    (hwf : HeapWellFormed h roots) {id rc md elems}
    (hlive : h.objs id = .live rc md elems) : id < h.nextId := by
  by_cases hlt : id < h.nextId
  · exact hlt
  · have hge : id ≥ h.nextId := Nat.le_of_not_lt hlt
    have hun := hwf.2.1 id hge
    rw [hlive] at hun
    cases hun

/-- Helper: under `HeapWellFormed`, no live RC-element array is referenced by another array. -/
theorem wellFormed_heapRefs_rcArr_zero {h : Heap} {roots : List Nat}
    (hwf : HeapWellFormed h roots) {a rc md elems}
    (ha : h.objs a = .live rc md elems) (harr : isRcElemArray md = true) :
    heapRefs h a = 0 := by
  rcases hwf with ⟨_, _, hrc⟩
  unfold heapRefs
  apply sumRange_zero_of_all_zero
  intro i _
  unfold slotChildRefs
  cases hi : h.objs i with
  | unalloc => rfl
  | freed => rfl
  | live rci mi ei =>
    by_cases hmi : isRcElemArray mi = true
    · simp only [hmi, ↓reduceIte]
      by_cases hmem : a ∈ ei
      · have hobi := hrc i
        rw [hi] at hobi
        rcases hobi.2.2 hmi a hmem with ⟨rc', m', e', hca, _, hnotarr⟩
        rw [ha] at hca
        cases hca
        rw [harr] at hnotarr
        cases hnotarr
      · exact countId_eq_zero_of_not_mem hmem
    · simp [hmi]

/-- Theorem (Empty Roots -> Live Zero): When all external roots are released (`roots = []`),
    global RC conservation guarantees `liveCount h = 0` (zero memory leaks). -/
theorem wellFormed_empty_roots_liveCount_zero {h : Heap}
    (hwf : HeapWellFormed h []) : liveCount h = 0 := by
  have hnoArr : ∀ i, i < h.nextId → ∀ rc md elems,
      h.objs i = .live rc md elems → isRcElemArray md = false := by
    intro i _ rc md elems hi
    by_cases harr : isRcElemArray md = true
    · have hhr := wellFormed_heapRefs_rcArr_zero hwf hi harr
      have hobj := hwf.2.2 i
      rw [hi] at hobj
      unfold totalRefs at hobj
      simp only [countId_nil, hhr] at hobj
      omega
    · cases hm : isRcElemArray md
      · rfl
      · exact absurd hm harr
  have hnoHeapRefs : ∀ target, heapRefs h target = 0 := by
    intro target
    unfold heapRefs
    apply sumRange_zero_of_all_zero
    intro i hi
    unfold slotChildRefs
    cases hst : h.objs i with
    | unalloc => rfl
    | freed => rfl
    | live rci mi ei =>
      have hfalse := hnoArr i hi rci mi ei hst
      simp [hfalse]
  unfold liveCount
  apply sumRange_zero_of_all_zero
  intro i _
  have hobj := hwf.2.2 i
  cases hst : h.objs i with
  | unalloc => simp [isLive, hst]
  | freed => simp [isLive, hst]
  | live rc md elems =>
    rw [hst] at hobj
    unfold totalRefs at hobj
    simp only [countId_nil, hnoHeapRefs i] at hobj
    omega

/-! ============================================================================
    Part 2: Perceus RC Runtime Semantics (Mirroring `mlir_llvm/runtime_rc.zed`)
    ============================================================================ -/

/-- `@zed_rc_alloc(meta, len, cap)`: allocates fresh object `id = h.nextId` with `rc = 1`.
    (Mirrors `llvm_rc_alloc_ir` in `runtime_rc.zed:32-64`.) -/
def rcAlloc (h : Heap) (md : Nat) (elems : List Nat) : Nat × Heap :=
  let id := h.nextId
  let h' : Heap :=
    { objs := fun i => if i = id then .live 1 md elems else h.objs i
      nextId := id + 1
      doubleFreeFault := h.doubleFreeFault }
  (id, h')

/-- `@zed_rc_retain(obj)`: increments `rc` by 1 if live (`rc > 0`).
    (Mirrors `llvm_rc_retain_unique_ir` in `runtime_rc.zed:70-86`.) -/
def rcRetain (h : Heap) (id : Nat) : Heap :=
  match h.objs id with
  | .live rc md elems =>
    if rc > 0 then h.setObj id (.live (rc + 1) md elems) else h
  | _ => h

/-- `@zed_rc_is_unique(obj)`: returns `true` iff `rc == 1`.
    (Mirrors `llvm_rc_retain_unique_ir` in `runtime_rc.zed:87-99`.) -/
def rcIsUnique (h : Heap) (id : Nat) : Bool :=
  match h.objs id with
  | .live rc _ _ => rc == 1
  | _ => false

/-- Retain every element in a list of RC pointers (list form of the `0..len-1` retain loop). -/
def rcRetainElems (h : Heap) : List Nat → Heap
  | [] => h
  | c :: cs => rcRetainElems (rcRetain h c) cs

/-- Indexed `0..len-1` loop form of `rcRetainElems` mirroring LLVM IR `retain_loop`:
    `for i in start .. elems.length - 1: call @zed_rc_retain(elems[i])`. -/
def rcRetainRange (h : Heap) (elems : List Nat) (start : Nat) : Heap :=
  match elems.drop start with
  | [] => h
  | c :: cs => rcRetainElems (rcRetain h c) cs

theorem rcRetainRange_zero_eq (h : Heap) (elems : List Nat) :
    rcRetainRange h elems 0 = rcRetainElems h elems := by
  cases elems with
  | nil => rfl
  | cons c cs => rfl

/-- Single-object release step for leaf (non-RC-element) objects.
    If `id` is already `.freed` or `.unalloc`, latches `doubleFreeFault := true`. -/
def rcReleaseLeaf (h : Heap) (id : Nat) : Heap :=
  match h.objs id with
  | .live rc md elems =>
    if rc ≤ 1 then
      h.setObj id .freed
    else
      h.setObj id (.live (rc - 1) md elems)
  | .freed => { h with doubleFreeFault := true }
  | .unalloc => { h with doubleFreeFault := true }

/-- Release every child element in `elems` (mirrors `drop_loop` in `runtime_rc.zed:134-143`). -/
def rcReleaseElems (h : Heap) : List Nat → Heap
  | [] => h
  | c :: cs => rcReleaseElems (rcReleaseLeaf h c) cs

/-- `@zed_rc_release(obj)`: decrements `rc`; if `rc` reaches `0` and `kind == 1 && meta & 8 != 0`,
    iterates `drop_loop` over `0..len-1` releasing each child before freeing `obj`.
    (Mirrors `llvm_rc_release_ir` in `runtime_rc.zed:105-152`.) -/
def rcRelease (h : Heap) (id : Nat) : Heap :=
  match h.objs id with
  | .live rc md elems =>
    if rc ≤ 1 then
      let hFreed := h.setObj id .freed
      if isRcElemArray md then
        rcReleaseElems hFreed elems
      else
        hFreed
    else
      h.setObj id (.live (rc - 1) md elems)
  | .freed => { h with doubleFreeFault := true }
  | .unalloc => { h with doubleFreeFault := true }

/-- Release a sequence of roots in order. -/
def rcReleaseAll (h : Heap) : List Nat → Heap
  | [] => h
  | r :: rs => rcReleaseAll (rcRelease h r) rs

/-- FIXED `@zed_rc_push_i64(obj, val)` (Audit #21 F-05 fix):
    - If `rc == 1` (`fast_unique`): appends `val` in-place and returns `obj`.
    - If `rc > 1` (`slow_cow`): allocates `dst` with same `smeta`, copies `sdata[0..slen-1]`,
      **retains every copied element `0..slen-1` when `smeta & 8 != 0`**, writes `val` at `slen`,
      releases `obj`, and returns `dst`. -/
def rcPushFixed (h : Heap) (obj : Nat) (val : Nat) : Nat × Heap :=
  match h.objs obj with
  | .live rc md elems =>
    if rc == 1 then
      (obj, h.setObj obj (.live 1 md (elems ++ [val])))
    else
      let (dst, h1) := rcAlloc h md (elems ++ [val])
      let h2 := if isRcElemArray md then rcRetainElems h1 elems else h1
      let h3 := rcRelease h2 obj
      (dst, h3)
  | _ => (obj, h)

/-- BUGGY `@zed_rc_push_i64(obj, val)` (exact pre-fix `runtime_rc.zed:158-214`):
    - On `slow_cow`, copies `sdata[0..slen-1]` via raw `llvm.memcpy` **without** retaining
      copied RC elements when `smeta & 8 != 0`, then releases `obj` and returns `dst`. -/
def rcPushBuggy (h : Heap) (obj : Nat) (val : Nat) : Nat × Heap :=
  match h.objs obj with
  | .live rc md elems =>
    if rc == 1 then
      (obj, h.setObj obj (.live 1 md (elems ++ [val])))
    else
      let (dst, h1) := rcAlloc h md (elems ++ [val])
      -- F-05 BUG: raw `llvm.memcpy` without `rcRetainElems` when `meta & 8 != 0`!
      let h2 := rcRelease h1 obj
      (dst, h2)
  | _ => (obj, h)

/-! ============================================================================
    Part 3: Exact RC Delta & Conservation Lemmas
    ============================================================================ -/

/-- `rcRetain` preserves `nextId` and `doubleFreeFault`. -/
theorem rcRetain_meta_invariants (h : Heap) (c : Nat) :
    (rcRetain h c).nextId = h.nextId ∧
    (rcRetain h c).doubleFreeFault = h.doubleFreeFault := by
  unfold rcRetain
  cases h.objs c with
  | unalloc => exact ⟨rfl, rfl⟩
  | freed => exact ⟨rfl, rfl⟩
  | live rc m e =>
    by_cases hpos : rc > 0 <;> simp [hpos, Heap.setObj]

/-- `rcRetain` on a live leaf increments its RC by 1 and leaves all other objects unchanged. -/
theorem rcRetain_leaf_objs {h : Heap} {c : Nat} (hl : isLiveLeaf h c) :
    ∀ i, (rcRetain h c).objs i =
      if i = c then
        match h.objs c with
        | .live rc m e => .live (rc + 1) m e
        | s => s
      else h.objs i := by
  rcases hl with ⟨rc, m, e, hcs, hpos, _⟩
  intro i
  unfold rcRetain
  rw [hcs]
  simp only [hpos, ↓reduceIte, Heap.setObj]

/-- `rcRetain` never changes `slotChildRefs` of any slot, hence preserves `heapRefs`. -/
theorem rcRetain_preserves_heapRefs (h : Heap) (c target : Nat) :
    heapRefs (rcRetain h c) target = heapRefs h target := by
  unfold heapRefs
  have hnext : (rcRetain h c).nextId = h.nextId := (rcRetain_meta_invariants h c).1
  rw [hnext]
  apply sumRange_congr
  intro i _
  unfold rcRetain
  cases hcs : h.objs c with
  | unalloc => rfl
  | freed => rfl
  | live rc m e =>
    by_cases hpos : rc > 0
    · simp only [hpos, ↓reduceIte, Heap.setObj]
      by_cases heq : i = c
      · subst heq; simp [slotChildRefs, hcs]
      · simp [heq]
    · simp [hpos]

/-- `rcRetain` on any object preserves `isLiveLeaf` for all objects. -/
theorem rcRetain_preserves_isLiveLeaf (h : Heap) (c x : Nat) (hx : isLiveLeaf h x) :
    isLiveLeaf (rcRetain h c) x := by
  rcases hx with ⟨rcx, mx, ex, hxs, hpos, hnotarr⟩
  unfold rcRetain
  cases hcs : h.objs c with
  | unalloc => exact ⟨rcx, mx, ex, hxs, hpos, hnotarr⟩
  | freed => exact ⟨rcx, mx, ex, hxs, hpos, hnotarr⟩
  | live rcc mc ec =>
    by_cases hcpos : rcc > 0
    · simp only [hcpos, ↓reduceIte, Heap.setObj]
      by_cases heq : x = c
      · subst heq
        rw [hcs] at hxs
        cases hxs
        exact ⟨rcx + 1, mx, ex, by simp, by omega, hnotarr⟩
      · exact ⟨rcx, mx, ex, by simp [heq, hxs], hpos, hnotarr⟩
    · simp only [hcpos, ↓reduceIte]
      exact ⟨rcx, mx, ex, hxs, hpos, hnotarr⟩

/-- Exact effect of `rcRetainElems h xs` on every heap slot when all `x ∈ xs` are live leaves:
    each live slot `i` has its RC incremented by `countId i xs`, and all non-live slots
    are completely unchanged. -/
theorem rcRetainElems_effect (xs : List Nat) :
    ∀ h : Heap, (∀ x ∈ xs, isLiveLeaf h x) →
    (rcRetainElems h xs).nextId = h.nextId ∧
    (rcRetainElems h xs).doubleFreeFault = h.doubleFreeFault ∧
    (∀ target, heapRefs (rcRetainElems h xs) target = heapRefs h target) ∧
    (∀ i, match h.objs i with
      | .live rc m e =>
        (rcRetainElems h xs).objs i = .live (rc + countId i xs) m e
      | s =>
        (rcRetainElems h xs).objs i = s) := by
  induction xs with
  | nil =>
    intro h _
    refine ⟨rfl, rfl, fun _ => rfl, ?_⟩
    intro i
    cases hst : h.objs i <;> simp [rcRetainElems, countId, hst]
  | cons c cs ih =>
    intro h hall
    have hcLeaf : isLiveLeaf h c := hall c List.mem_cons_self
    have hcsLeaf : ∀ x ∈ cs, isLiveLeaf (rcRetain h c) x :=
      fun x hx => rcRetain_preserves_isLiveLeaf h c x (hall x (List.mem_cons_of_mem c hx))
    rcases ih (rcRetain h c) hcsLeaf with ⟨hnext, hdf, hhr, hobjs⟩
    have hmeta := rcRetain_meta_invariants h c
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [rcRetainElems]; rw [hnext, hmeta.1]
    · simp only [rcRetainElems]; rw [hdf, hmeta.2]
    · intro target
      simp only [rcRetainElems]
      rw [hhr target, rcRetain_preserves_heapRefs]
    · intro i
      simp only [rcRetainElems, countId]
      have hi1 := hobjs i
      have hret := rcRetain_leaf_objs hcLeaf i
      by_cases heq : i = c
      · subst heq
        rcases hcLeaf with ⟨rcc, mc, ec, hcs, _, _⟩
        rw [hcs] at hret ⊢
        simp only [↓reduceIte] at hret
        rw [hret] at hi1
        simp only [hi1, ↓reduceIte]
        congr 1
        omega
      · have hne : c ≠ i := Ne.symm heq
        simp only [heq, ↓reduceIte] at hret
        simp only [hne, ↓reduceIte]
        rw [hret] at hi1
        cases hst : h.objs i with
        | unalloc => rw [hst] at hi1; exact hi1
        | freed => rw [hst] at hi1; exact hi1
        | live rc m e =>
          rw [hst] at hi1
          simp only [hi1]
          congr 1
          omega

/-- Corollary: `rcRetainElems` increments `rcOf` of every live object by exact multiplicity `countId i xs`. -/
theorem rcRetainElems_rcOf {h : Heap} {xs : List Nat}
    (hall : ∀ x ∈ xs, isLiveLeaf h x) (i : Nat) (hlive : isLive h i = true) :
    rcOf (rcRetainElems h xs) i = rcOf h i + countId i xs := by
  have heff := (rcRetainElems_effect xs h hall).2.2.2 i
  cases hst : h.objs i with
  | unalloc => simp [isLive, hst] at hlive
  | freed => simp [isLive, hst] at hlive
  | live rc m e =>
    rw [hst] at heff
    simp [rcOf, hst, heff]

/-- `rcReleaseLeaf` on a live leaf preserves `nextId`, `doubleFreeFault`, and `heapRefs`. -/
theorem rcReleaseLeaf_preserves_heapRefs {h : Heap} {c : Nat}
    (hl : isLiveLeaf h c) (target : Nat) :
    (rcReleaseLeaf h c).nextId = h.nextId ∧
    (rcReleaseLeaf h c).doubleFreeFault = h.doubleFreeFault ∧
    heapRefs (rcReleaseLeaf h c) target = heapRefs h target := by
  rcases hl with ⟨rc, m, e, hcs, _, hnotarr⟩
  unfold rcReleaseLeaf
  rw [hcs]
  by_cases hle : rc ≤ 1
  · simp only [hle, ↓reduceIte]
    refine ⟨rfl, rfl, ?_⟩
    unfold heapRefs
    apply sumRange_congr
    intro i _
    by_cases heq : i = c
    · subst heq; simp [Heap.setObj, slotChildRefs, hcs, hnotarr]
    · simp [Heap.setObj, heq]
  · simp only [hle, ↓reduceIte]
    refine ⟨rfl, rfl, ?_⟩
    unfold heapRefs
    apply sumRange_congr
    intro i _
    by_cases heq : i = c
    · subst heq; simp [Heap.setObj, slotChildRefs, hcs, hnotarr]
    · simp [Heap.setObj, heq]

/-- Exact effect of `rcReleaseElems h xs` when every `x ∈ xs` is a live leaf with
    sufficient refcount (`countId x xs ≤ rc`): zero double-free faults, `heapRefs` preserved,
    every live slot `i` has `rc` decremented by `countId i xs` (freed iff `rc ≤ countId i xs`
    and `countId i xs > 0`), and all non-live slots are untouched. -/
theorem rcReleaseElems_effect (xs : List Nat) :
    ∀ h : Heap,
    (∀ x ∈ xs, ∃ rc m e, h.objs x = .live rc m e ∧ countId x xs ≤ rc ∧ isRcElemArray m = false) →
    (rcReleaseElems h xs).nextId = h.nextId ∧
    (rcReleaseElems h xs).doubleFreeFault = h.doubleFreeFault ∧
    (∀ target, heapRefs (rcReleaseElems h xs) target = heapRefs h target) ∧
    (∀ i, match h.objs i with
      | .live rc m e =>
        if countId i xs = 0 then
          (rcReleaseElems h xs).objs i = .live rc m e
        else if rc ≤ countId i xs then
          (rcReleaseElems h xs).objs i = .freed
        else
          (rcReleaseElems h xs).objs i = .live (rc - countId i xs) m e
      | s =>
        (rcReleaseElems h xs).objs i = s) := by
  induction xs with
  | nil =>
    intro h _
    refine ⟨rfl, rfl, fun _ => rfl, ?_⟩
    intro i
    cases hst : h.objs i <;> simp [rcReleaseElems, countId, hst]
  | cons c cs ih =>
    intro h hall
    have hcInfo := hall c List.mem_cons_self
    rcases hcInfo with ⟨rcc, mc, ec, hcs, hrcge, hnotarr⟩
    have hcPos : rcc > 0 := by
      simp only [countId, ↓reduceIte] at hrcge
      omega
    have hcLeaf : isLiveLeaf h c := ⟨rcc, mc, ec, hcs, hcPos, hnotarr⟩
    have hstep : ∀ target,
        (rcReleaseLeaf h c).nextId = h.nextId ∧
        (rcReleaseLeaf h c).doubleFreeFault = h.doubleFreeFault ∧
        heapRefs (rcReleaseLeaf h c) target = heapRefs h target :=
      rcReleaseLeaf_preserves_heapRefs hcLeaf
    have hcsAll : ∀ x ∈ cs, ∃ rc m e,
        (rcReleaseLeaf h c).objs x = .live rc m e ∧ countId x cs ≤ rc ∧ isRcElemArray m = false := by
      intro x hx
      rcases hall x (List.mem_cons_of_mem c hx) with ⟨rcx, mx, ex, hxs, hxge, hxnotarr⟩
      have hxpos : 0 < countId x cs := (countId_pos_iff_mem x cs).mpr hx
      unfold rcReleaseLeaf
      rw [hcs]
      by_cases heq : x = c
      · subst heq
        rw [hcs] at hxs
        cases hxs
        simp only [countId, ↓reduceIte] at hxge
        have hgt1 : ¬ (rcc ≤ 1) := by omega
        simp only [hgt1, ↓reduceIte, Heap.setObj, ↓reduceIte]
        exact ⟨rcc - 1, mc, ec, rfl, by omega, hnotarr⟩
      · have hne : c ≠ x := Ne.symm heq
        simp only [countId, hne, ↓reduceIte] at hxge
        by_cases hle1 : rcc ≤ 1
        · simp only [hle1, ↓reduceIte, Heap.setObj, heq, ↓reduceIte]
          exact ⟨rcx, mx, ex, hxs, by omega, hxnotarr⟩
        · simp only [hle1, ↓reduceIte, Heap.setObj, heq, ↓reduceIte]
          exact ⟨rcx, mx, ex, hxs, by omega, hxnotarr⟩
    rcases ih (rcReleaseLeaf h c) hcsAll with ⟨hnext, hdf, hhr, hobjs⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [rcReleaseElems]; rw [hnext, (hstep 0).1]
    · simp only [rcReleaseElems]; rw [hdf, (hstep 0).2.1]
    · intro target
      simp only [rcReleaseElems]
      rw [hhr target, (hstep target).2.2]
    · intro i
      simp only [rcReleaseElems, countId]
      have hi1 := hobjs i
      by_cases heq : i = c
      · subst heq
        rw [hcs]
        simp only [↓reduceIte]
        have hnz : ¬ (1 + countId i cs = 0) := by omega
        simp only [hnz, ↓reduceIte]
        by_cases hle1 : rcc ≤ 1
        · have hrel_i : (rcReleaseLeaf h i).objs i = .freed := by
            unfold rcReleaseLeaf; rw [hcs]; simp [hle1, Heap.setObj]
          rw [hrel_i] at hi1
          have hleAll : rcc ≤ 1 + countId i cs := by omega
          simp only [hleAll, ↓reduceIte]
          exact hi1
        · have hrel_i : (rcReleaseLeaf h i).objs i = .live (rcc - 1) mc ec := by
            unfold rcReleaseLeaf; rw [hcs]; simp [hle1, Heap.setObj]
          rw [hrel_i] at hi1
          by_cases hcs0 : countId i cs = 0
          · simp only [hcs0, ↓reduceIte] at hi1
            have hnotle : ¬ (rcc ≤ 1 + 0) := by omega
            simp only [hcs0, hnotle, ↓reduceIte]
            simpa using hi1
          · simp only [hcs0, ↓reduceIte] at hi1
            by_cases hleAll : rcc ≤ 1 + countId i cs
            · have hleSub : rcc - 1 ≤ countId i cs := by omega
              simp only [hleSub, ↓reduceIte] at hi1
              simp only [hleAll, ↓reduceIte]
              exact hi1
            · have hgtSub : ¬ (rcc - 1 ≤ countId i cs) := by omega
              simp only [hgtSub, ↓reduceIte] at hi1
              simp only [hleAll, ↓reduceIte]
              rw [hi1]
              congr 1
              omega
      · have hne : c ≠ i := Ne.symm heq
        simp only [hne, ↓reduceIte]
        have hrelEq : (rcReleaseLeaf h c).objs i = h.objs i := by
          unfold rcReleaseLeaf
          rw [hcs]
          by_cases hle1 : rcc ≤ 1 <;> simp [hle1, Heap.setObj, heq]
        rw [hrelEq] at hi1
        cases hst : h.objs i with
        | unalloc => rw [hst] at hi1; exact hi1
        | freed => rw [hst] at hi1; exact hi1
        | live rc m e =>
          rw [hst] at hi1
          simpa using hi1

/-- Core Conservation Theorem for `@zed_rc_release`:
    Releasing any root `r ∈ roots` preserves `HeapWellFormed h' (removeOne r roots)`,
    zero UAF, and zero double-free. -/
theorem rcRelease_preserves_wellFormed {h : Heap} {roots : List Nat} {r : Nat}
    (hwf : HeapWellFormed h roots) (hmem : r ∈ roots) :
    HeapWellFormed (rcRelease h r) (removeOne r roots) := by
  have hrPos : 0 < countId r roots := (countId_pos_iff_mem r roots).mpr hmem
  have hrObj := hwf.2.2 r
  cases hst : h.objs r with
  | unalloc =>
    rw [hst] at hrObj
    unfold totalRefs at hrObj
    omega
  | freed =>
    rw [hst] at hrObj
    unfold totalRefs at hrObj
    omega
  | live rcr mr er =>
    rw [hst] at hrObj
    rcases hrObj with ⟨hrcPos, hrcEq, hrcElems⟩
    have hrLt : r < h.nextId := wellFormed_live_lt_nextId hwf hst
    unfold rcRelease
    rw [hst]
    by_cases hle1 : rcr ≤ 1
    · -- Case 1: `rc == 1`, object `r` is reclaimed (freed)
      simp only [hle1, ↓reduceIte]
      have hcount1 : countId r roots = 1 ∧ heapRefs h r = 0 := by
        unfold totalRefs at hrcEq
        omega
      have hremSelf : countId r (removeOne r roots) = 0 := by
        have := countId_removeOne_self r roots hmem
        omega
      have hFreed_unalloc : ∀ id, id ≥ (h.setObj r .freed).nextId → (h.setObj r .freed).objs id = .unalloc := by
        intro id hid
        have hne : id ≠ r := by
          have : (h.setObj r .freed).nextId = h.nextId := rfl
          omega
        rw [Heap.setObj_ne h r id .freed hne]
        exact hwf.2.1 id hid
      have hFreed_heapRefs : ∀ target,
          heapRefs (h.setObj r .freed) target + (if isRcElemArray mr then countId target er else 0) =
          heapRefs h target := by
        intro target
        unfold heapRefs
        have hupd := sumRange_update (fun i => slotChildRefs (h.objs i) target) 0 hrLt
        have hcongr :
            sumRange h.nextId (fun i => slotChildRefs ((h.setObj r .freed).objs i) target) =
            sumRange h.nextId (fun i => if i = r then 0 else slotChildRefs (h.objs i) target) := by
          apply sumRange_congr
          intro i _
          by_cases heq : i = r
          · subst heq; simp [Heap.setObj, slotChildRefs]
          · simp [Heap.setObj, heq]
        have hnext : (h.setObj r .freed).nextId = h.nextId := rfl
        rw [hnext, hcongr]
        have hslotr : slotChildRefs (h.objs r) target =
            if isRcElemArray mr then countId target er else 0 := by
          simp [slotChildRefs, hst]
        rw [hslotr] at hupd
        omega
      by_cases harr : isRcElemArray mr = true
      · -- Subcase 1a: `r` is an RC-element array -> run `rcReleaseElems (h.setObj r .freed) er`
        simp only [harr, ↓reduceIte]
        have hErPre : ∀ x ∈ er, ∃ rc m e,
            (h.setObj r .freed).objs x = .live rc m e ∧ countId x er ≤ rc ∧ isRcElemArray m = false := by
          intro x hx
          rcases hrcElems harr x hx with ⟨rcx, mx, ex, hxs, _, hxnotarr⟩
          have hne : x ≠ r := by
            intro heq
            subst heq
            rw [hst] at hxs
            cases hxs
            rw [harr] at hxnotarr
            cases hxnotarr
          have hxObj := hwf.2.2 x
          rw [hxs] at hxObj
          have hhr_x := hFreed_heapRefs x
          simp only [harr, ↓reduceIte] at hhr_x
          have hge : countId x er ≤ rcx := by
            unfold totalRefs at hxObj
            omega
          exact ⟨rcx, mx, ex, by rw [Heap.setObj_ne h r x .freed hne]; exact hxs, hge, hxnotarr⟩
        rcases rcReleaseElems_effect er (h.setObj r .freed) hErPre with ⟨hnext, hdf, hhr, hobjs⟩
        refine ⟨by rw [hdf]; exact hwf.1, ?_, ?_⟩
        · intro id hid
          rw [hnext] at hid
          have hi := hobjs id
          have hun := hFreed_unalloc id hid
          rw [hun] at hi
          exact hi
        · intro id
          have hi := hobjs id
          have hhr_id : heapRefs (rcReleaseElems (h.setObj r .freed) er) id + countId id er = heapRefs h id := by
            rw [hhr id]
            have := hFreed_heapRefs id
            simpa [harr] using this
          by_cases hidr : id = r
          · subst hidr
            have hfr : (h.setObj id .freed).objs id = .freed := Heap.setObj_self h id .freed
            rw [hfr] at hi
            rw [hi]
            unfold totalRefs
            omega
          · have hfr : (h.setObj r .freed).objs id = h.objs id := Heap.setObj_ne h r id .freed hidr
            have hremNe : countId id (removeOne r roots) = countId id roots :=
              countId_removeOne_ne r id roots hidr
            have hidObj := hwf.2.2 id
            rw [hfr] at hi
            cases hids : h.objs id with
            | unalloc =>
              rw [hids] at hi hidObj
              rw [hi]
              unfold totalRefs at hidObj ⊢
              omega
            | freed =>
              rw [hids] at hi hidObj
              rw [hi]
              unfold totalRefs at hidObj ⊢
              omega
            | live rci mi ei =>
              rw [hids] at hi hidObj
              rcases hidObj with ⟨hrciPos, hrciEq, hrciElems⟩
              by_cases hcnt0 : countId id er = 0
              · simp only [hcnt0, ↓reduceIte] at hi
                rw [hi]
                refine ⟨hrciPos, ?_, ?_⟩
                · unfold totalRefs at hrciEq ⊢
                  omega
                · intro hmi c hc
                  rcases hrciElems hmi c hc with ⟨rcc, mc, ec, hcs, hrcPosc, hnotarrc⟩
                  have hcne : c ≠ r := by
                    intro heq; subst heq; rw [hst] at hcs; cases hcs
                    rw [harr] at hnotarrc; cases hnotarrc
                  have hcObj := hwf.2.2 c
                  rw [hcs] at hcObj
                  have hc_hr_ge : 1 ≤ heapRefs (rcReleaseElems (h.setObj r .freed) er) c := by
                    rw [hhr c]
                    have hidLt : id < h.nextId := wellFormed_live_lt_nextId hwf hids
                    have hge := sumRange_ge_at (fun i => slotChildRefs ((h.setObj r .freed).objs i) c) hidLt
                    have hslotId : slotChildRefs ((h.setObj r .freed).objs id) c = countId c ei := by
                      rw [Heap.setObj_ne h r id .freed hidr]
                      simp [slotChildRefs, hids, hmi]
                    have hcpos : 0 < countId c ei := (countId_pos_iff_mem c ei).mpr hc
                    unfold heapRefs
                    change 1 ≤ sumRange h.nextId (fun i => slotChildRefs ((h.setObj r .freed).objs i) c)
                    omega
                  have hc_hr_eq : heapRefs (rcReleaseElems (h.setObj r .freed) er) c + countId c er = heapRefs h c := by
                    rw [hhr c]
                    have := hFreed_heapRefs c
                    simpa [harr] using this
                  have hc_step := hobjs c
                  have hc_fr : (h.setObj r .freed).objs c = .live rcc mc ec := by
                    rw [Heap.setObj_ne h r c .freed hcne]; exact hcs
                  rw [hc_fr] at hc_step
                  by_cases hccnt0 : countId c er = 0
                  · simp only [hccnt0, ↓reduceIte] at hc_step
                    exact ⟨rcc, mc, ec, hc_step, hrcPosc, hnotarrc⟩
                  · have hgt : ¬ (rcc ≤ countId c er) := by
                      unfold totalRefs at hcObj
                      omega
                    simp only [hccnt0, hgt, ↓reduceIte] at hc_step
                    exact ⟨rcc - countId c er, mc, ec, hc_step, by omega, hnotarrc⟩
              · by_cases hle : rci ≤ countId id er
                · simp only [hcnt0, hle, ↓reduceIte] at hi
                  rw [hi]
                  unfold totalRefs at hrciEq ⊢
                  omega
                · simp only [hcnt0, hle, ↓reduceIte] at hi
                  rw [hi]
                  have hnotArrI : isRcElemArray mi = false := by
                    have hmemI : id ∈ er := (countId_pos_iff_mem id er).mp (by omega)
                    rcases hrcElems harr id hmemI with ⟨_, m', _, hids', _, hna⟩
                    rw [hids] at hids'
                    cases hids'
                    exact hna
                  refine ⟨by omega, ?_, ?_⟩
                  · unfold totalRefs at hrciEq ⊢
                    omega
                  · intro hmi
                    rw [hnotArrI] at hmi
                    cases hmi
      · -- Subcase 1b: `r` is NOT an RC-element array -> simply freed
        have harrFalse : isRcElemArray mr = false := by
          cases hm : isRcElemArray mr
          · rfl
          · exact absurd hm harr
        simp only [harrFalse, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hwf.1, hFreed_unalloc, ?_⟩
        intro id
        have hhr_id : heapRefs (h.setObj r .freed) id = heapRefs h id := by
          have := hFreed_heapRefs id
          simpa [harrFalse] using this
        by_cases hidr : id = r
        · subst hidr
          rw [Heap.setObj_self h id .freed]
          unfold totalRefs
          omega
        · have hremNe : countId id (removeOne r roots) = countId id roots :=
            countId_removeOne_ne r id roots hidr
          have hidObj := hwf.2.2 id
          rw [Heap.setObj_ne h r id .freed hidr]
          cases hids : h.objs id with
          | unalloc =>
            rw [hids] at hidObj
            unfold totalRefs at hidObj ⊢
            omega
          | freed =>
            rw [hids] at hidObj
            unfold totalRefs at hidObj ⊢
            omega
          | live rci mi ei =>
            rw [hids] at hidObj
            rcases hidObj with ⟨hrciPos, hrciEq, hrciElems⟩
            refine ⟨hrciPos, ?_, ?_⟩
            · unfold totalRefs at hrciEq ⊢
              omega
            · intro hmi c hc
              rcases hrciElems hmi c hc with ⟨rcc, mc, ec, hcs, hrcPosc, hnotarrc⟩
              have hcne : c ≠ r := by
                intro heq; subst heq
                have hge := sumRange_ge_at (fun i => slotChildRefs (h.objs i) c)
                  (wellFormed_live_lt_nextId hwf hids)
                have hslot : slotChildRefs (h.objs id) c = countId c ei := by
                  simp [slotChildRefs, hids, hmi]
                have hcpos : 0 < countId c ei := (countId_pos_iff_mem c ei).mpr hc
                unfold heapRefs at hcount1
                omega
              exact ⟨rcc, mc, ec, by rw [Heap.setObj_ne h r c .freed hcne]; exact hcs, hrcPosc, hnotarrc⟩
    · -- Case 2: `rc > 1`, decrement `rc` in-place
      simp only [hle1, ↓reduceIte]
      have hDec_hr : ∀ target, heapRefs (h.setObj r (.live (rcr - 1) mr er)) target = heapRefs h target := by
        intro target
        unfold heapRefs
        apply sumRange_congr
        intro i _
        by_cases heq : i = r
        · subst heq; simp [Heap.setObj, slotChildRefs, hst]
        · simp [Heap.setObj, heq]
      refine ⟨hwf.1, ?_, ?_⟩
      · intro id hid
        have hne : id ≠ r := by
          have : (h.setObj r (.live (rcr - 1) mr er)).nextId = h.nextId := rfl
          omega
        rw [Heap.setObj_ne h r id _ hne]
        exact hwf.2.1 id hid
      · intro id
        by_cases hidr : id = r
        · subst hidr
          rw [Heap.setObj_self h id _]
          have hremSelf := countId_removeOne_self id roots hmem
          refine ⟨by omega, ?_, ?_⟩
          · unfold totalRefs at hrcEq ⊢
            rw [hDec_hr id]
            omega
          · intro hmi c hc
            rcases hrcElems hmi c hc with ⟨rcc, mc, ec, hcs, hrcPosc, hnotarrc⟩
            have hcne : c ≠ id := by
              intro heq; subst heq; rw [hst] at hcs; cases hcs
              rw [hmi] at hnotarrc; cases hnotarrc
            exact ⟨rcc, mc, ec, by rw [Heap.setObj_ne h id c _ hcne]; exact hcs, hrcPosc, hnotarrc⟩
        · have hremNe : countId id (removeOne r roots) = countId id roots :=
            countId_removeOne_ne r id roots hidr
          have hidObj := hwf.2.2 id
          rw [Heap.setObj_ne h r id _ hidr]
          cases hids : h.objs id with
          | unalloc =>
            rw [hids] at hidObj
            unfold totalRefs at hidObj ⊢
            rw [hDec_hr id]
            omega
          | freed =>
            rw [hids] at hidObj
            unfold totalRefs at hidObj ⊢
            rw [hDec_hr id]
            omega
          | live rci mi ei =>
            rw [hids] at hidObj
            rcases hidObj with ⟨hrciPos, hrciEq, hrciElems⟩
            refine ⟨hrciPos, ?_, ?_⟩
            · unfold totalRefs at hrciEq ⊢
              rw [hDec_hr id]
              omega
            · intro hmi c hc
              rcases hrciElems hmi c hc with ⟨rcc, mc, ec, hcs, hrcPosc, hnotarrc⟩
              by_cases hcr : c = r
              · subst hcr
                rw [hst] at hcs
                cases hcs
                exact ⟨rcr - 1, mr, er, Heap.setObj_self h c _, by omega, hnotarrc⟩
              · exact ⟨rcc, mc, ec, by rw [Heap.setObj_ne h r c _ hcr]; exact hcs, hrcPosc, hnotarrc⟩

/-- Releasing every root in `roots` sequentially preserves `HeapWellFormed`, `NoUaf`,
    `NoDoubleFree`, and terminates with `liveCount = 0`! -/
theorem rcReleaseAll_liveCount_zero (roots : List Nat) :
    ∀ h : Heap, HeapWellFormed h roots →
    HeapWellFormed (rcReleaseAll h roots) [] ∧
    NoUaf (rcReleaseAll h roots) [] ∧
    NoDoubleFree (rcReleaseAll h roots) ∧
    liveCount (rcReleaseAll h roots) = 0 := by
  induction roots with
  | nil =>
    intro h hwf
    exact ⟨hwf, wellFormed_implies_noUaf hwf, wellFormed_implies_noDoubleFree hwf,
           wellFormed_empty_roots_liveCount_zero hwf⟩
  | cons r rs ih =>
    intro h hwf
    have hwf1 : HeapWellFormed (rcRelease h r) (removeOne r (r :: rs)) :=
      rcRelease_preserves_wellFormed hwf List.mem_cons_self
    have hrem : removeOne r (r :: rs) = rs := by simp [removeOne]
    rw [hrem] at hwf1
    exact ih (rcRelease h r) hwf1

/-! ============================================================================
    Part 4: Main Soundness Theorems — Fixed `@zed_rc_push_i64` COW Element Retain
    ============================================================================ -/

/-- Helper: `rcAlloc` on a fresh slot updates `heapRefs` by exact child multiplicity. -/
theorem rcAlloc_heapRefs (h : Heap) (md : Nat) (elems : List Nat) (target : Nat) :
    heapRefs (rcAlloc h md elems).2 target =
    heapRefs h target + (if isRcElemArray md then countId target elems else 0) := by
  unfold rcAlloc heapRefs
  simp only [sumRange]
  have hcongr :
      sumRange h.nextId (fun i => slotChildRefs (if i = h.nextId then .live 1 md elems else h.objs i) target) =
      sumRange h.nextId (fun i => slotChildRefs (h.objs i) target) := by
    apply sumRange_congr
    intro i hi
    have hne : i ≠ h.nextId := Nat.ne_of_lt hi
    simp [hne]
  rw [hcongr]
  simp [slotChildRefs]

/-- MAIN THEOREM 1 (F-05 Fixed COW Slow Path Preserves Global RC Conservation):
    When `@zed_rc_push_i64` executes the `slow_cow` path on a shared RC-element array `obj`
    (`rc >= 2`, `kind == 1`, `meta & 8 != 0`, arbitrary length `len`, arbitrary duplicate elements)
    with owned leaf value `val`, retaining every copied element in `0..len-1` preserves:
      1. Global RC conservation (`HeapWellFormed h' roots'`),
      2. Zero Use-After-Free (`NoUaf h' roots'`),
      3. Zero Double-Free (`NoDoubleFree h'`),
      4. `obj` remains live with `rc - 1 >= 1` and `dst` is fresh with `rc = 1` and `elems ++ [val]`,
      5. Every copied element `c ∈ elems` has its RC incremented by `countId c elems` (exact `+1`
         per copied slot in `0..len-1`). -/
theorem cow_slow_path_fixed_preserves_rc_conservation
    {h : Heap} {roots : List Nat} {obj val : Nat} {rc md : Nat} {elems : List Nat}
    (hwf : HeapWellFormed h roots)
    (hobj : h.objs obj = .live rc md elems)
    (hshared : rc ≥ 2)
    (hrcArr : isRcElemArray md = true)
    (hobjMem : obj ∈ roots)
    (hvalMem : val ∈ removeOne obj roots)
    (hvalLeaf : isLiveLeaf h val) :
    let (dst, h') := rcPushFixed h obj val
    let roots' := dst :: removeOne val (removeOne obj roots)
    dst = h.nextId ∧
    HeapWellFormed h' roots' ∧
    NoUaf h' roots' ∧
    NoDoubleFree h' ∧
    h'.objs dst = .live 1 md (elems ++ [val]) ∧
    h'.objs obj = .live (rc - 1) md elems ∧
    (∀ c ∈ elems, rcOf h' c = rcOf h c + countId c elems) := by
  have hnot1 : (rc == 1) = false := by
    cases hrc : rc == 1
    · rfl
    · have : rc = 1 := beq_iff_eq.mp hrc; omega
  have hobjLt : obj < h.nextId := wellFormed_live_lt_nextId hwf hobj
  have hobjInfo := hwf.2.2 obj
  rw [hobj] at hobjInfo
  rcases hobjInfo with ⟨_, hobjRcEq, hobjElems⟩
  have hvalNeObj : val ≠ obj := by
    intro heq
    subst heq
    rcases hvalLeaf with ⟨_, _, _, hvo, _, hnotarr⟩
    rw [hobj] at hvo
    cases hvo
    rw [hrcArr] at hnotarr
    cases hnotarr
  -- Step 1: `rcAlloc` creates `h.nextId` with `rc = 1`, `elems ++ [val]`
  let h1 := (rcAlloc h md (elems ++ [val])).2
  have h1_next : h1.nextId = h.nextId + 1 := rfl
  have h1_hr : ∀ target, heapRefs h1 target = heapRefs h target + countId target (elems ++ [val]) := by
    intro target
    have := rcAlloc_heapRefs h md (elems ++ [val]) target
    simpa [h1, hrcArr] using this
  have h1_self : h1.objs h.nextId = .live 1 md (elems ++ [val]) := by
    simp [h1, rcAlloc]
  have h1_ne : ∀ i, i ≠ h.nextId → h1.objs i = h.objs i := by
    intro i hne; simp [h1, rcAlloc, hne]
  have h1_elemsLeaf : ∀ x ∈ elems, isLiveLeaf h1 x := by
    intro x hx
    rcases hobjElems hrcArr x hx with ⟨rcx, mx, ex, hxs, hpx, hnax⟩
    have hxlt : x < h.nextId := wellFormed_live_lt_nextId hwf hxs
    exact ⟨rcx, mx, ex, by rw [h1_ne x (Nat.ne_of_lt hxlt)]; exact hxs, hpx, hnax⟩
  have h1_valLeaf : isLiveLeaf h1 val := by
    rcases hvalLeaf with ⟨rcv, mv, ev, hvs, hpv, hnav⟩
    have hvlt : val < h.nextId := wellFormed_live_lt_nextId hwf hvs
    exact ⟨rcv, mv, ev, by rw [h1_ne val (Nat.ne_of_lt hvlt)]; exact hvs, hpv, hnav⟩
  -- Step 2: `rcRetainElems h1 elems` retains every copied element in `0..len-1`
  let h2 := rcRetainElems h1 elems
  rcases rcRetainElems_effect elems h1 h1_elemsLeaf with ⟨h2_next, h2_df, h2_hr, h2_objs⟩
  let rootsMid := h.nextId :: removeOne val roots
  have hvalMemRoots : val ∈ roots := by
    have hpos : 0 < countId val (removeOne obj roots) :=
      (countId_pos_iff_mem val (removeOne obj roots)).mpr hvalMem
    rw [countId_removeOne_ne obj val roots hvalNeObj] at hpos
    exact (countId_pos_iff_mem val roots).mp hpos
  have hobjMemMid : obj ∈ rootsMid := by
    apply List.mem_cons_of_mem
    have hpos : 0 < countId obj roots := (countId_pos_iff_mem obj roots).mpr hobjMem
    have heq := countId_removeOne_ne val obj roots (Ne.symm hvalNeObj)
    exact (countId_pos_iff_mem obj (removeOne val roots)).mp (by omega)
  have hdstNotInElems : countId h.nextId elems = 0 := by
    apply countId_eq_zero_of_not_mem
    intro hmem
    rcases hobjElems hrcArr h.nextId hmem with ⟨_, _, _, hds, _, _⟩
    have := wellFormed_live_lt_nextId hwf hds
    omega
  have hvalNeDst : val ≠ h.nextId := by
    rcases hvalLeaf with ⟨_, _, _, hvs, _, _⟩
    exact Nat.ne_of_lt (wellFormed_live_lt_nextId hwf hvs)
  -- Prove `HeapWellFormed h2 rootsMid`
  have hwf2 : HeapWellFormed h2 rootsMid := by
    refine ⟨by rw [h2_df]; exact hwf.1, ?_, ?_⟩
    · intro id hid
      have hid' : id ≥ h.nextId + 1 := by rw [h2_next, h1_next] at hid; exact hid
      have hi := h2_objs id
      have h1un : h1.objs id = .unalloc := by
        rw [h1_ne id (by omega)]
        exact hwf.2.1 id (by omega)
      rw [h1un] at hi
      exact hi
    · intro id
      have hi := h2_objs id
      have hhr2 : heapRefs h2 id = heapRefs h id + countId id elems + countId id [val] := by
        rw [h2_hr id, h1_hr id, countId_append]
        omega
      by_cases hiddst : id = h.nextId
      · subst hiddst
        rw [h1_self] at hi
        have hcntv : countId h.nextId [val] = 0 := by simp [countId, hvalNeDst]
        have hdstObj := hwf.2.2 h.nextId
        rw [hwf.2.1 h.nextId (Nat.le_refl _)] at hdstObj
        unfold totalRefs at hdstObj
        have hroots0 : countId h.nextId (removeOne val roots) = 0 := by
          have := countId_removeOne_ne val h.nextId roots (Ne.symm hvalNeDst)
          omega
        rw [hi]
        refine ⟨by omega, ?_, ?_⟩
        · unfold totalRefs
          simp only [rootsMid, countId, ↓reduceIte, hroots0]
          omega
        · intro _ c hc
          simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with hce | rfl
          · rcases h1_elemsLeaf c hce with ⟨rcc, mc, ec, hcs, hpc, hnac⟩
            have hc2 := h2_objs c
            rw [hcs] at hc2
            exact ⟨rcc + countId c elems, mc, ec, hc2, by omega, hnac⟩
          · rcases h1_valLeaf with ⟨rcv, mv, ev, hvs, hpv, hnav⟩
            have hv2 := h2_objs c
            rw [hvs] at hv2
            exact ⟨rcv + countId c elems, mv, ev, hv2, by omega, hnav⟩
      · rw [h1_ne id hiddst] at hi
        have hidObj := hwf.2.2 id
        have hdstNeId : h.nextId ≠ id := Ne.symm hiddst
        have hrootsMid_id : countId id rootsMid + (if id = val then 1 else 0) = countId id roots := by
          simp only [rootsMid, countId, hdstNeId, ↓reduceIte]
          by_cases hidval : id = val
          · subst hidval
            have := countId_removeOne_self id roots hvalMemRoots
            simp only [↓reduceIte]; omega
          · have := countId_removeOne_ne val id roots hidval
            simp only [hidval, ↓reduceIte]; omega
        have hcntSingle : countId id [val] = if id = val then 1 else 0 := by
          by_cases hidval : id = val
          · subst hidval; simp [countId]
          · have hne : val ≠ id := Ne.symm hidval; simp [countId, hidval, hne]
        cases hids : h.objs id with
        | unalloc =>
          rw [hids] at hi hidObj
          rw [hi]
          have hcnt0 : countId id elems = 0 := by
            apply countId_eq_zero_of_not_mem
            intro hmem
            rcases hobjElems hrcArr id hmem with ⟨_, _, _, hds, _, _⟩
            rw [hids] at hds; cases hds
          unfold totalRefs at hidObj ⊢
          omega
        | freed =>
          rw [hids] at hi hidObj
          rw [hi]
          have hcnt0 : countId id elems = 0 := by
            apply countId_eq_zero_of_not_mem
            intro hmem
            rcases hobjElems hrcArr id hmem with ⟨_, _, _, hds, _, _⟩
            rw [hids] at hds; cases hds
          unfold totalRefs at hidObj ⊢
          omega
        | live rci mi ei =>
          rw [hids] at hi hidObj
          rcases hidObj with ⟨hrciPos, hrciEq, hrciElems⟩
          rw [hi]
          refine ⟨by omega, ?_, ?_⟩
          · unfold totalRefs at hrciEq ⊢
            omega
          · intro hmi c hc
            rcases hrciElems hmi c hc with ⟨rcc, mc, ec, hcs, hpc, hnac⟩
            have hclt : c < h.nextId := wellFormed_live_lt_nextId hwf hcs
            have hc2 := h2_objs c
            have hc1 : h1.objs c = .live rcc mc ec := by rw [h1_ne c (Nat.ne_of_lt hclt)]; exact hcs
            rw [hc1] at hc2
            exact ⟨rcc + countId c elems, mc, ec, hc2, by omega, hnac⟩
  -- Step 3: `rcRelease h2 obj` drops caller's 1 owned ref to `obj`
  have hwf3 : HeapWellFormed (rcRelease h2 obj) (removeOne obj rootsMid) :=
    rcRelease_preserves_wellFormed hwf2 hobjMemMid
  have hrootsEq : removeOne obj rootsMid = h.nextId :: removeOne val (removeOne obj roots) := by
    have hdstNeObj : h.nextId ≠ obj := Nat.ne_of_gt hobjLt
    have hcomm : ∀ xs : List Nat, removeOne obj (removeOne val xs) = removeOne val (removeOne obj xs) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        by_cases hxv : x = val
        · subst hxv
          simp [removeOne, hvalNeObj]
        · by_cases hxo : x = obj
          · subst hxo
            simp [removeOne, hxv]
          · simp [removeOne, hxv, hxo, ih]
    simp only [rootsMid, removeOne, hdstNeObj, ↓reduceIte, hcomm]
  rw [hrootsEq] at hwf3
  have hobjNotInElems : countId obj elems = 0 := by
    apply countId_eq_zero_of_not_mem
    intro hmem
    rcases hobjElems hrcArr obj hmem with ⟨_, _, _, hos, _, hna⟩
    rw [hobj] at hos; cases hos; rw [hrcArr] at hna; cases hna
  have h2_obj : h2.objs obj = .live rc md elems := by
    have hi := h2_objs obj
    have h1o : h1.objs obj = .live rc md elems := by rw [h1_ne obj (Nat.ne_of_lt hobjLt)]; exact hobj
    rw [h1o] at hi
    simpa [hobjNotInElems] using hi
  have hnotLe1 : ¬ (rc ≤ 1) := by omega
  have h3_eq : rcRelease h2 obj = h2.setObj obj (.live (rc - 1) md elems) := by
    unfold rcRelease
    rw [h2_obj]
    simp [hnotLe1]
  have h3_dst : (rcRelease h2 obj).objs h.nextId = .live 1 md (elems ++ [val]) := by
    rw [h3_eq, Heap.setObj_ne h2 obj h.nextId _ (Nat.ne_of_gt hobjLt)]
    have hi := h2_objs h.nextId
    rw [h1_self] at hi
    simpa [hdstNotInElems] using hi
  have h3_obj : (rcRelease h2 obj).objs obj = .live (rc - 1) md elems := by
    rw [h3_eq]; exact Heap.setObj_self h2 obj _
  have h3_elems : ∀ c ∈ elems, rcOf (rcRelease h2 obj) c = rcOf h c + countId c elems := by
    intro c hc
    rcases hobjElems hrcArr c hc with ⟨rcc, mc, ec, hcs, _, hnac⟩
    have hcneObj : c ≠ obj := by
      intro heq; subst heq; rw [hobj] at hcs; cases hcs; rw [hrcArr] at hnac; cases hnac
    have hclt : c < h.nextId := wellFormed_live_lt_nextId hwf hcs
    have hi := h2_objs c
    have h1c : h1.objs c = .live rcc mc ec := by rw [h1_ne c (Nat.ne_of_lt hclt)]; exact hcs
    rw [h1c] at hi
    have h2c : h2.objs c = .live (rcc + countId c elems) mc ec := hi
    rw [h3_eq]
    unfold rcOf
    rw [Heap.setObj_ne h2 obj c _ hcneObj, h2c, hcs]
  have hpush : rcPushFixed h obj val = (h.nextId, rcRelease h2 obj) := by
    unfold rcPushFixed
    rw [hobj]
    simp only [hnot1, Bool.false_eq_true, ↓reduceIte, hrcArr]
    rfl
  rw [hpush]
  exact ⟨rfl, hwf3, wellFormed_implies_noUaf hwf3, wellFormed_implies_noDoubleFree hwf3,
         h3_dst, h3_obj, h3_elems⟩

/-- MAIN THEOREM 2 (End-to-End COW Clone + Release Both Original & Cloned Arrays -> `live == 0`):
    Starting from a well-formed heap with `roots = [obj, obj, val]` (two live handles to shared
    RC-element array `obj`, plus one owned leaf `val`):
      1. `rcPushFixed h obj val` produces `(dst, h1)` preserving `HeapWellFormed`, `NoUaf`,
         and `NoDoubleFree`.
      2. Releasing the original array `obj` (`h2 = rcRelease h1 obj`) preserves `HeapWellFormed`,
         `NoUaf`, `NoDoubleFree`, AND every copied element `c ∈ elems` remains LIVE (`rcOf h2 c ≥ 1`)
         for `dst`!
      3. Subsequently releasing the cloned array `dst` (`h3 = rcRelease h2 dst`) preserves
         `HeapWellFormed`, `NoUaf`, `NoDoubleFree`, AND reclaims ALL objects (`liveCount h3 = 0`)! -/
theorem cow_slow_path_fixed_release_both_arrays_sound
    {h : Heap} {obj val : Nat} {rc md : Nat} {elems : List Nat}
    (hwf : HeapWellFormed h [obj, obj, val])
    (hobj : h.objs obj = .live rc md elems)
    (hrcArr : isRcElemArray md = true)
    (hvalLeaf : isLiveLeaf h val) :
    let (dst, h1) := rcPushFixed h obj val
    let h2 := rcRelease h1 obj
    let h3 := rcRelease h2 dst
    HeapWellFormed h1 [dst, obj] ∧ NoUaf h1 [dst, obj] ∧ NoDoubleFree h1 ∧
    HeapWellFormed h2 [dst] ∧ NoUaf h2 [dst] ∧ NoDoubleFree h2 ∧
    (∀ c ∈ elems, isLive h2 c = true ∧ rcOf h2 c ≥ 1) ∧
    HeapWellFormed h3 [] ∧ NoUaf h3 [] ∧ NoDoubleFree h3 ∧
    liveCount h3 = 0 := by
  have hvalNeObj : val ≠ obj := by
    intro heq; subst heq
    rcases hvalLeaf with ⟨_, _, _, hvo, _, hna⟩
    rw [hobj] at hvo; cases hvo; rw [hrcArr] at hna; cases hna
  have hshared : rc ≥ 2 := by
    have hobjInfo := hwf.2.2 obj
    rw [hobj] at hobjInfo
    unfold totalRefs at hobjInfo
    have hcnt : countId obj [obj, obj, val] = 2 := by simp [countId, hvalNeObj]
    omega
  have hobjMem : obj ∈ [obj, obj, val] := List.mem_cons_self
  have hrem1 : removeOne obj [obj, obj, val] = [obj, val] := by simp [removeOne]
  have hvalMem : val ∈ removeOne obj [obj, obj, val] := by
    rw [hrem1]; exact List.mem_cons_of_mem obj List.mem_cons_self
  have hrem2 : removeOne val (removeOne obj [obj, obj, val]) = [obj] := by
    rw [hrem1]
    have hne : obj ≠ val := Ne.symm hvalNeObj
    simp [removeOne, hne]
  have hmain := cow_slow_path_fixed_preserves_rc_conservation
    hwf hobj hshared hrcArr hobjMem hvalMem hvalLeaf
  dsimp only at hmain ⊢
  rw [hrem2] at hmain
  rcases hmain with ⟨hdstEq, hwf1, hnoUaf1, hnoDf1, hdst1, hobj1, _⟩
  have hobjLt : obj < h.nextId := wellFormed_live_lt_nextId hwf hobj
  have hdstNeObj : (rcPushFixed h obj val).1 ≠ obj := by
    rw [hdstEq]; exact Nat.ne_of_gt hobjLt
  have hobjIn1 : obj ∈ [(rcPushFixed h obj val).1, obj] :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have hwf2 : HeapWellFormed (rcRelease (rcPushFixed h obj val).2 obj)
      (removeOne obj [(rcPushFixed h obj val).1, obj]) :=
    rcRelease_preserves_wellFormed hwf1 hobjIn1
  have hremObj1 : removeOne obj [(rcPushFixed h obj val).1, obj] = [(rcPushFixed h obj val).1] := by
    simp [removeOne, hdstNeObj]
  rw [hremObj1] at hwf2
  have hnoUaf2 : NoUaf (rcRelease (rcPushFixed h obj val).2 obj) [(rcPushFixed h obj val).1] :=
    wellFormed_implies_noUaf hwf2
  have hnoDf2 : NoDoubleFree (rcRelease (rcPushFixed h obj val).2 obj) :=
    wellFormed_implies_noDoubleFree hwf2
  -- Show `dst` is unchanged by `rcRelease h1 obj`
  have hdstLive2 :
      (rcRelease (rcPushFixed h obj val).2 obj).objs (rcPushFixed h obj val).1 =
      .live 1 md (elems ++ [val]) := by
    unfold rcRelease
    rw [hobj1]
    by_cases hle1 : rc - 1 ≤ 1
    · simp only [hle1, ↓reduceIte, hrcArr]
      have hwf1_o := hwf1.2.2 obj
      rw [hobj1] at hwf1_o
      have hErPre : ∀ x ∈ elems, ∃ rcx mx ex,
          ((rcPushFixed h obj val).2.setObj obj .freed).objs x = .live rcx mx ex ∧
          countId x elems ≤ rcx ∧ isRcElemArray mx = false := by
        intro x hx
        rcases hwf1_o.2.2 hrcArr x hx with ⟨rcx, mx, ex, hxs, _, hxna⟩
        have hxne : x ≠ obj := by
          intro heq; subst heq; rw [hobj1] at hxs; cases hxs; rw [hrcArr] at hxna; cases hxna
        have hxInfo := hwf1.2.2 x
        rw [hxs] at hxInfo
        have hobjLt1 : obj < (rcPushFixed h obj val).2.nextId :=
          wellFormed_live_lt_nextId hwf1 hobj1
        have hge := sumRange_ge_at (fun i => slotChildRefs ((rcPushFixed h obj val).2.objs i) x) hobjLt1
        have hslot : slotChildRefs ((rcPushFixed h obj val).2.objs obj) x = countId x elems := by
          simp [slotChildRefs, hobj1, hrcArr]
        unfold totalRefs heapRefs at hxInfo
        exact ⟨rcx, mx, ex,
               by rw [Heap.setObj_ne _ obj x .freed hxne]; exact hxs,
               by omega, hxna⟩
      have heff := (rcReleaseElems_effect elems ((rcPushFixed h obj val).2.setObj obj .freed) hErPre).2.2.2
        (rcPushFixed h obj val).1
      have hsetDst : ((rcPushFixed h obj val).2.setObj obj .freed).objs (rcPushFixed h obj val).1 =
          .live 1 md (elems ++ [val]) := by
        rw [Heap.setObj_ne _ obj _ .freed hdstNeObj]; exact hdst1
      rw [hsetDst] at heff
      have hdstNotIn : countId (rcPushFixed h obj val).1 elems = 0 := by
        apply countId_eq_zero_of_not_mem
        intro hmem
        rcases hwf1_o.2.2 hrcArr _ hmem with ⟨_, _, _, hds, _, hna⟩
        rw [hdst1] at hds; cases hds; rw [hrcArr] at hna; cases hna
      simpa [hdstNotIn] using heff
    · simp only [hle1, ↓reduceIte]
      rw [Heap.setObj_ne _ obj _ _ hdstNeObj]
      exact hdst1
  have hElemsLive2 : ∀ c ∈ elems,
      isLive (rcRelease (rcPushFixed h obj val).2 obj) c = true ∧
      rcOf (rcRelease (rcPushFixed h obj val).2 obj) c ≥ 1 := by
    intro c hc
    have hcmem : c ∈ elems ++ [val] := List.mem_append_left [val] hc
    have hlive := hnoUaf2.2 (rcPushFixed h obj val).1 1 md (elems ++ [val]) hdstLive2
      (by omega) hrcArr c hcmem
    refine ⟨hlive, ?_⟩
    cases hcs : (rcRelease (rcPushFixed h obj val).2 obj).objs c with
    | unalloc => simp [isLive, hcs] at hlive
    | freed => simp [isLive, hcs] at hlive
    | live rcc mc ec =>
      simp only [isLive, hcs, decide_eq_true_eq] at hlive
      simp [rcOf, hcs]
      omega
  -- Step 3: release `dst` from `[dst]` -> `[]`, `liveCount = 0`
  have hwf3 : HeapWellFormed (rcRelease (rcRelease (rcPushFixed h obj val).2 obj) (rcPushFixed h obj val).1)
      (removeOne (rcPushFixed h obj val).1 [(rcPushFixed h obj val).1]) :=
    rcRelease_preserves_wellFormed hwf2 List.mem_cons_self
  have hremDst : removeOne (rcPushFixed h obj val).1 [(rcPushFixed h obj val).1] = [] := by
    simp [removeOne]
  rw [hremDst] at hwf3
  exact ⟨hwf1, hnoUaf1, hnoDf1,
         hwf2, hnoUaf2, hnoDf2,
         hElemsLive2,
         hwf3, wellFormed_implies_noUaf hwf3, wellFormed_implies_noDoubleFree hwf3,
         wellFormed_empty_roots_liveCount_zero hwf3⟩

/-- Fast Unique Path (`rc == 1`) Theorem:
    When `obj` is uniquely owned (`rc == 1`), in-place append in `@zed_rc_push_i64`
    preserves `HeapWellFormed`, `NoUaf`, and `NoDoubleFree` without cloning or retaining elements. -/
theorem fast_unique_path_preserves_rc_conservation
    {h : Heap} {roots : List Nat} {obj val : Nat} {md : Nat} {elems : List Nat}
    (hwf : HeapWellFormed h roots)
    (hobj : h.objs obj = .live 1 md elems)
    (hrcArr : isRcElemArray md = true)
    (hvalMem : val ∈ roots)
    (hvalLeaf : isLiveLeaf h val) :
    let (res, h') := rcPushFixed h obj val
    let roots' := removeOne val roots
    res = obj ∧
    HeapWellFormed h' roots' ∧
    NoUaf h' roots' ∧
    NoDoubleFree h' := by
  have hobjLt : obj < h.nextId := wellFormed_live_lt_nextId hwf hobj
  have hvalNeObj : val ≠ obj := by
    intro heq; subst heq
    rcases hvalLeaf with ⟨_, _, _, hvo, _, hna⟩
    rw [hobj] at hvo; cases hvo; rw [hrcArr] at hna; cases hna
  let h' := h.setObj obj (.live 1 md (elems ++ [val]))
  have hpush : rcPushFixed h obj val = (obj, h') := by
    unfold rcPushFixed; rw [hobj]; rfl
  have hhr' : ∀ target, heapRefs h' target = heapRefs h target + (if target = val then 1 else 0) := by
    intro target
    unfold heapRefs
    have hupd := sumRange_update (fun i => slotChildRefs (h.objs i) target)
      (countId target (elems ++ [val])) hobjLt
    have hcongr :
        sumRange h.nextId (fun i => slotChildRefs (h'.objs i) target) =
        sumRange h.nextId (fun i => if i = obj then countId target (elems ++ [val]) else slotChildRefs (h.objs i) target) := by
      apply sumRange_congr
      intro i _
      by_cases heq : i = obj
      · subst heq; simp [h', Heap.setObj, slotChildRefs, hrcArr]
      · simp [h', Heap.setObj, heq]
    have hslot : slotChildRefs (h.objs obj) target = countId target elems := by
      simp [slotChildRefs, hobj, hrcArr]
    rw [hslot] at hupd
    have hnext : h'.nextId = h.nextId := rfl
    rw [hnext, hcongr]
    have happ := countId_append target elems [val]
    have hsingle : countId target [val] = if target = val then 1 else 0 := by
      by_cases htv : target = val
      · subst htv; simp [countId]
      · have hne : val ≠ target := Ne.symm htv; simp [countId, htv, hne]
    omega
  have hwf' : HeapWellFormed h' (removeOne val roots) := by
    refine ⟨hwf.1, ?_, ?_⟩
    · intro id hid
      have hnext : h'.nextId = h.nextId := rfl
      have hne : id ≠ obj := by omega
      rw [Heap.setObj_ne h obj id _ hne]
      exact hwf.2.1 id hid
    · intro id
      have hidObj := hwf.2.2 id
      have htotEq : totalRefs h' (removeOne val roots) id = totalRefs h roots id := by
        unfold totalRefs
        rw [hhr' id]
        by_cases hidv : id = val
        · subst hidv
          have := countId_removeOne_self id roots hvalMem
          simp only [↓reduceIte]; omega
        · have := countId_removeOne_ne val id roots hidv
          simp only [hidv, ↓reduceIte]; omega
      by_cases hido : id = obj
      · subst hido
        rw [hobj] at hidObj
        have hself : h'.objs id = .live 1 md (elems ++ [val]) := Heap.setObj_self h id _
        rw [hself]
        refine ⟨by omega, by rw [htotEq]; exact hidObj.2.1, ?_⟩
        intro _ c hc
        simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hce | rfl
        · rcases hidObj.2.2 hrcArr c hce with ⟨rcc, mc, ec, hcs, hpc, hnac⟩
          have hcne : c ≠ id := by
            intro heq; subst heq; rw [hobj] at hcs; cases hcs; rw [hrcArr] at hnac; cases hnac
          exact ⟨rcc, mc, ec, by rw [Heap.setObj_ne h id c _ hcne]; exact hcs, hpc, hnac⟩
        · rcases hvalLeaf with ⟨rcv, mv, ev, hvs, hpv, hnav⟩
          exact ⟨rcv, mv, ev, by rw [Heap.setObj_ne h id c _ hvalNeObj]; exact hvs, hpv, hnav⟩
      · have hne_id : h'.objs id = h.objs id := Heap.setObj_ne h obj id _ hido
        rw [hne_id]
        cases hids : h.objs id with
        | unalloc => rw [hids] at hidObj; rw [htotEq]; exact hidObj
        | freed => rw [hids] at hidObj; rw [htotEq]; exact hidObj
        | live rci mi ei =>
          rw [hids] at hidObj
          refine ⟨hidObj.1, by rw [htotEq]; exact hidObj.2.1, ?_⟩
          intro hmi c hc
          rcases hidObj.2.2 hmi c hc with ⟨rcc, mc, ec, hcs, hpc, hnac⟩
          have hcne : c ≠ obj := by
            intro heq; subst heq; rw [hobj] at hcs; cases hcs; rw [hrcArr] at hnac; cases hnac
          exact ⟨rcc, mc, ec, by rw [Heap.setObj_ne h obj c _ hcne]; exact hcs, hpc, hnac⟩
  rw [hpush]
  exact ⟨rfl, hwf', wellFormed_implies_noUaf hwf', wellFormed_implies_noDoubleFree hwf'⟩

/-- Scalar Array COW Theorem (`meta & 8 == 0`):
    For scalar `i64` arrays (`isRcElemArray md = false`), raw `memcpy` without element retain
    DOES preserve `HeapWellFormed`, `NoUaf`, and `NoDoubleFree` — proving that the retain loop
    is required specifically when `meta & 8 != 0`. -/
theorem scalar_array_cow_preserves_rc_conservation
    {h : Heap} {roots : List Nat} {obj val : Nat} {rc md : Nat} {elems : List Nat}
    (hwf : HeapWellFormed h roots)
    (hobj : h.objs obj = .live rc md elems)
    (hshared : rc ≥ 2)
    (hscalar : isRcElemArray md = false)
    (hobjMem : obj ∈ roots) :
    let (dst, h') := rcPushFixed h obj val
    let roots' := dst :: removeOne obj roots
    rcPushFixed h obj val = rcPushBuggy h obj val ∧
    HeapWellFormed h' roots' ∧
    NoUaf h' roots' ∧
    NoDoubleFree h' := by
  have hnot1 : (rc == 1) = false := by
    cases hrc : rc == 1
    · rfl
    · have : rc = 1 := beq_iff_eq.mp hrc; omega
  have hsame : rcPushFixed h obj val = rcPushBuggy h obj val := by
    unfold rcPushFixed rcPushBuggy
    rw [hobj]
    simp [hnot1, hscalar]
  let h1 := (rcAlloc h md (elems ++ [val])).2
  have h1_next : h1.nextId = h.nextId + 1 := rfl
  have h1_self : h1.objs h.nextId = .live 1 md (elems ++ [val]) := by simp [h1, rcAlloc]
  have h1_ne : ∀ i, i ≠ h.nextId → h1.objs i = h.objs i := by
    intro i hne; simp [h1, rcAlloc, hne]
  have h1_hr : ∀ target, heapRefs h1 target = heapRefs h target := by
    intro target
    have := rcAlloc_heapRefs h md (elems ++ [val]) target
    simpa [h1, hscalar] using this
  have hwf1 : HeapWellFormed h1 (h.nextId :: roots) := by
    refine ⟨hwf.1, ?_, ?_⟩
    · intro id hid
      have hid' : id ≥ h.nextId + 1 := by rw [h1_next] at hid; exact hid
      rw [h1_ne id (by omega)]
      exact hwf.2.1 id (by omega)
    · intro id
      by_cases hidd : id = h.nextId
      · subst hidd
        have hdstObj := hwf.2.2 h.nextId
        rw [hwf.2.1 h.nextId (Nat.le_refl _)] at hdstObj
        rw [h1_self]
        refine ⟨by omega, ?_, fun h => by rw [hscalar] at h; cases h⟩
        unfold totalRefs at hdstObj ⊢
        rw [h1_hr h.nextId]
        simp only [countId, ↓reduceIte]
        omega
      · have hne : h.nextId ≠ id := Ne.symm hidd
        rw [h1_ne id hidd]
        have hidObj := hwf.2.2 id
        have htot : totalRefs h1 (h.nextId :: roots) id = totalRefs h roots id := by
          unfold totalRefs
          rw [h1_hr id]
          simp [countId, hne]
        cases hids : h.objs id with
        | unalloc => rw [hids] at hidObj; rw [htot]; exact hidObj
        | freed => rw [hids] at hidObj; rw [htot]; exact hidObj
        | live rci mi ei =>
          rw [hids] at hidObj
          refine ⟨hidObj.1, by rw [htot]; exact hidObj.2.1, ?_⟩
          intro hmi c hc
          rcases hidObj.2.2 hmi c hc with ⟨rcc, mc, ec, hcs, hpc, hnac⟩
          have hclt : c < h.nextId := wellFormed_live_lt_nextId hwf hcs
          exact ⟨rcc, mc, ec, by rw [h1_ne c (Nat.ne_of_lt hclt)]; exact hcs, hpc, hnac⟩
  have hobjIn1 : obj ∈ h.nextId :: roots := List.mem_cons_of_mem h.nextId hobjMem
  have hwf2 : HeapWellFormed (rcRelease h1 obj) (removeOne obj (h.nextId :: roots)) :=
    rcRelease_preserves_wellFormed hwf1 hobjIn1
  have hobjLt : obj < h.nextId := wellFormed_live_lt_nextId hwf hobj
  have hdstNeObj : h.nextId ≠ obj := Nat.ne_of_gt hobjLt
  have hrem : removeOne obj (h.nextId :: roots) = h.nextId :: removeOne obj roots := by
    simp [removeOne, hdstNeObj]
  rw [hrem] at hwf2
  have hpush : rcPushFixed h obj val = (h.nextId, rcRelease h1 obj) := by
    unfold rcPushFixed; rw [hobj]
    simp only [hnot1, Bool.false_eq_true, ↓reduceIte, hscalar]
    rfl
  rw [hpush] at hsame ⊢
  exact ⟨hsame, hwf2, wellFormed_implies_noUaf hwf2, wellFormed_implies_noDoubleFree hwf2⟩

/-! ============================================================================
    Part 5: Counterexample Theorems — Raw `memcpy` Without Element Retain (F-05)
    ============================================================================ -/

/-- Concrete F-05 counterexample initial heap:
    - Object `0`: leaf string (`meta = 0`, `rc = 1`, owned by array `2`)
    - Object `1`: new leaf string to push (`meta = 0`, `rc = 1`, owned by caller root)
    - Object `2`: shared RC-element array (`meta = 9 = 1 | 8`, `rc = 2`, `elems = [0]`,
      owned by two handles `[2, 2]`).
    Roots: `[2, 2, 1]`. -/
def f05InitHeap : Heap :=
  { objs := fun i =>
      if i = 0 then .live 1 S1_KIND_STR []
      else if i = 1 then .live 1 S1_KIND_STR []
      else if i = 2 then .live 2 S1_META_RC_ARR [0]
      else .unalloc
    nextId := 3
    doubleFreeFault := false }

def f05InitRoots : List Nat := [2, 2, 1]

/-- The F-05 initial state is well-formed (`HeapWellFormed`, `NoUaf`, `NoDoubleFree`)
    with `liveCount = 3`. -/
theorem f05InitHeap_wellFormed :
    HeapWellFormed f05InitHeap f05InitRoots ∧
    NoUaf f05InitHeap f05InitRoots ∧
    NoDoubleFree f05InitHeap ∧
    liveCount f05InitHeap = 3 := by
  have hwf : HeapWellFormed f05InitHeap f05InitRoots := by
    refine ⟨rfl, ?_, ?_⟩
    · intro id hid
      have h0 : id ≠ 0 := by change id ≥ 3 at hid; omega
      have h1 : id ≠ 1 := by change id ≥ 3 at hid; omega
      have h2 : id ≠ 2 := by change id ≥ 3 at hid; omega
      simp [f05InitHeap, h0, h1, h2]
    · intro id
      match id with
      | 0 => refine ⟨by decide, by decide, fun h => by cases h⟩
      | 1 => refine ⟨by decide, by decide, fun h => by cases h⟩
      | 2 =>
        refine ⟨by decide, by decide, ?_⟩
        intro _ c hc
        simp only [List.mem_singleton] at hc
        subst hc
        exact ⟨1, S1_KIND_STR, [], rfl, by decide, by decide⟩
      | n + 3 =>
        have h0 : n + 3 ≠ 0 := by omega
        have h1 : n + 3 ≠ 1 := by omega
        have h2 : n + 3 ≠ 2 := by omega
        simp [f05InitHeap, f05InitRoots, totalRefs, heapRefs, sumRange, slotChildRefs,
              countId, isRcElemArray, metaKind, metaHasRcElems, S1_META_RC_ARR,
              S1_KIND_ARR, S1_KIND_STR, S1_META_ELEM_RC_BIT, h1, h2]
  exact ⟨hwf, wellFormed_implies_noUaf hwf, wellFormed_implies_noDoubleFree hwf, by decide⟩

/-- COUNTEREXAMPLE THEOREM 1 (RC Conservation Broken Immediately by Raw `memcpy`):
    On `f05InitHeap`, `rcPushBuggy` (raw `memcpy` without element retain) produces clone `dst = 3`
    where child `0` has `rc == 1`, even though BOTH `obj = 2` and `dst = 3` reference `0`
    (`totalRefs == 2`). Thus global RC conservation is immediately violated! -/
theorem buggy_cow_memcpy_breaks_rc_conservation :
    let (dst, h1) := rcPushBuggy f05InitHeap 2 1
    dst = 3 ∧
    rcOf h1 0 = 1 ∧
    totalRefs h1 [dst, 2] 0 = 2 ∧
    ¬ HeapWellFormed h1 [dst, 2] := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro hwf
  have h0 := hwf.2.2 0
  change match (rcPushBuggy f05InitHeap 2 1).2.objs 0 with
    | .live rc md elems =>
        rc > 0 ∧ rc = totalRefs (rcPushBuggy f05InitHeap 2 1).2 [(rcPushBuggy f05InitHeap 2 1).1, 2] 0 ∧
        (isRcElemArray md = true → ∀ c ∈ elems, isLiveLeaf (rcPushBuggy f05InitHeap 2 1).2 c)
    | _ => totalRefs (rcPushBuggy f05InitHeap 2 1).2 [(rcPushBuggy f05InitHeap 2 1).1, 2] 0 = 0 at h0
  have hlive : (rcPushBuggy f05InitHeap 2 1).2.objs 0 = .live 1 S1_KIND_STR [] := by decide
  have hdst : (rcPushBuggy f05InitHeap 2 1).1 = 3 := by decide
  have htot : totalRefs (rcPushBuggy f05InitHeap 2 1).2 [3, 2] 0 = 2 := by decide
  rw [hdst, hlive, htot] at h0
  omega

/-- COUNTEREXAMPLE THEOREM 2 (Raw `memcpy` Without Element Retain Causes Use-After-Free):
    After `rcPushBuggy` clones `obj = 2` into `dst = 3` and the original array `obj = 2` is
    released (`h2 = rcRelease h1 2`):
      - The cloned array `dst = 3` is STILL LIVE (`isLive h2 3 = true`, `rcOf h2 3 = 1`),
      - `dst = 3` STILL holds a pointer to child `0` (`0 ∈ elemsOf h2 3`),
      - YET child `0` has **`rcOf h2 0 = 0`** and **`isFreed h2 0 = true`**!
      - Therefore **`¬ NoUaf h2 [dst]`** (Use-After-Free)! -/
theorem buggy_cow_memcpy_causes_uaf :
    let (dst, h1) := rcPushBuggy f05InitHeap 2 1
    let h2 := rcRelease h1 2
    dst = 3 ∧
    isLive h2 dst = true ∧
    rcOf h2 dst = 1 ∧
    (0 ∈ elemsOf h2 dst) ∧
    rcOf h2 0 = 0 ∧
    isFreed h2 0 = true ∧
    ¬ NoUaf h2 [dst] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro hnoUaf
  change NoUaf (rcRelease (rcPushBuggy f05InitHeap 2 1).2 2) [(rcPushBuggy f05InitHeap 2 1).1] at hnoUaf
  have h3live : (rcRelease (rcPushBuggy f05InitHeap 2 1).2 2).objs 3 =
      .live 1 S1_META_RC_ARR [0, 1] := by decide
  have h0dead : isLive (rcRelease (rcPushBuggy f05InitHeap 2 1).2 2) 0 = false := by decide
  have h0live := hnoUaf.2 3 1 S1_META_RC_ARR [0, 1] h3live (by decide) (by decide) 0 (by decide)
  rw [h0dead] at h0live
  cases h0live

/-- COUNTEREXAMPLE THEOREM 3 (Subsequent Release of Clone Causes Double-Free):
    Continuing from `h2`, releasing the cloned array `dst = 3` (`h3 = rcRelease h2 dst`)
    attempts to release the already-freed child `0`, triggering `doubleFreeFault = true`
    (`¬ NoDoubleFree h3`)! -/
theorem buggy_cow_memcpy_causes_double_free :
    let (dst, h1) := rcPushBuggy f05InitHeap 2 1
    let h2 := rcRelease h1 2
    let h3 := rcRelease h2 dst
    h3.doubleFreeFault = true ∧ ¬ NoDoubleFree h3 := by
  refine ⟨by decide, ?_⟩
  intro hndf
  change (rcRelease (rcRelease (rcPushBuggy f05InitHeap 2 1).2 2)
      (rcPushBuggy f05InitHeap 2 1).1).doubleFreeFault = false at hndf
  have hfault : (rcRelease (rcRelease (rcPushBuggy f05InitHeap 2 1).2 2)
      (rcPushBuggy f05InitHeap 2 1).1).doubleFreeFault = true := by decide
  rw [hfault] at hndf
  cases hndf

/-- CONTRAST WITNESS (Fixed `rcPushFixed` on the Exact Same `f05InitHeap`):
    With the F-05 element-retain loop, the exact same sequence `rcPushFixed -> rcRelease 2 ->
    rcRelease 3` keeps child `0` alive (`rc == 1`) after releasing `2`, has zero UAF, zero
    double-free, and ends with `liveCount = 0`. -/
theorem fixed_cow_on_f05_witness_sound :
    let (dst, h1) := rcPushFixed f05InitHeap 2 1
    let h2 := rcRelease h1 2
    let h3 := rcRelease h2 dst
    dst = 3 ∧
    rcOf h1 0 = 2 ∧
    rcOf h2 0 = 1 ∧
    isLive h2 0 = true ∧
    NoUaf h2 [dst] ∧
    NoDoubleFree h3 ∧
    liveCount h3 = 0 := by
  have hwf := f05InitHeap_wellFormed.1
  have hvalLeaf : isLiveLeaf f05InitHeap 1 := ⟨1, S1_KIND_STR, [], rfl, by decide, by decide⟩
  have hsound := cow_slow_path_fixed_release_both_arrays_sound
    (h := f05InitHeap) (obj := 2) (val := 1) (rc := 2) (md := S1_META_RC_ARR) (elems := [0])
    hwf rfl (by decide) hvalLeaf
  dsimp only at hsound ⊢
  exact ⟨by decide, by decide, by decide, by decide, hsound.2.2.2.2.1,
         hsound.2.2.2.2.2.2.2.2.2.1, hsound.2.2.2.2.2.2.2.2.2.2⟩

/-- GENERAL PARAMETRIC COUNTEREXAMPLE THEOREM (Arbitrary Non-Empty RC-Element Array):
    For ANY well-formed heap `h` with `roots = [obj, obj, val]` where `obj` is a shared
    RC-element array (`rc = 2`, `meta & 8 != 0`) containing a non-empty list `elems = c :: rest`
    of live leaf children (with `c` uniquely owned by `obj`, i.e., `rcOf h c = countId c (c :: rest)`):
    executing buggy raw-`memcpy` COW (`rcPushBuggy h obj val`) followed by releasing `obj`
    ALWAYS causes Use-After-Free:
      - `dst` is live (`isLive h2 dst = true`),
      - `c ∈ elemsOf h2 dst`,
      - YET `rcOf h2 c = 0` and `isFreed h2 c = true` (`¬ NoUaf h2 [dst]`)! -/
theorem buggy_cow_memcpy_parametric_uaf
    {h : Heap} {obj val c : Nat} {md : Nat} {rest : List Nat}
    (hwf : HeapWellFormed h [obj, obj, val])
    (hobj : h.objs obj = .live 2 md (c :: rest))
    (hrcArr : isRcElemArray md = true)
    (hcRc : rcOf h c = countId c (c :: rest)) :
    let (dst, h1) := rcPushBuggy h obj val
    let h2 := rcRelease h1 obj
    isLive h2 dst = true ∧
    (c ∈ elemsOf h2 dst) ∧
    rcOf h2 c = 0 ∧
    isFreed h2 c = true ∧
    ¬ NoUaf h2 [dst] := by
  have hobjInfo := hwf.2.2 obj
  rw [hobj] at hobjInfo
  have hobjLt : obj < h.nextId := wellFormed_live_lt_nextId hwf hobj
  have hcLeaf : isLiveLeaf h c := hobjInfo.2.2 hrcArr c List.mem_cons_self
  rcases hcLeaf with ⟨rcc, mc, ec, hcs, _, hnac⟩
  have hrcEq : rcc = countId c (c :: rest) := by
    simpa [rcOf, hcs] using hcRc
  let hAlloc := (rcAlloc h md ((c :: rest) ++ [val])).2
  have hobjNeDst : obj ≠ h.nextId := Nat.ne_of_lt hobjLt
  have hAllocObj : hAlloc.objs obj = .live 2 md (c :: rest) := by
    simp [hAlloc, rcAlloc, hobjNeDst, hobj]
  have h1Eq : rcPushBuggy h obj val = (h.nextId, hAlloc.setObj obj (.live 1 md (c :: rest))) := by
    unfold rcPushBuggy
    rw [hobj]
    simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    have hrel : rcRelease hAlloc obj = hAlloc.setObj obj (.live 1 md (c :: rest)) := by
      unfold rcRelease
      rw [hAllocObj]
      simp
    change (h.nextId, rcRelease hAlloc obj) = (h.nextId, hAlloc.setObj obj (.live 1 md (c :: rest)))
    rw [hrel]
  let h1 := hAlloc.setObj obj (.live 1 md (c :: rest))
  have h1Obj : h1.objs obj = .live 1 md (c :: rest) := Heap.setObj_self hAlloc obj _
  have h2Eq : rcRelease h1 obj = rcReleaseElems (h1.setObj obj .freed) (c :: rest) := by
    unfold rcRelease
    rw [h1Obj]
    simp [hrcArr]
  have hPre : ∀ x ∈ c :: rest, ∃ rcx mx ex,
      (h1.setObj obj .freed).objs x = .live rcx mx ex ∧
      countId x (c :: rest) ≤ rcx ∧ isRcElemArray mx = false := by
    intro x hx
    rcases hobjInfo.2.2 hrcArr x hx with ⟨rcx, mx, ex, hxs, _, hxna⟩
    have hxneObj : x ≠ obj := by
      intro heq; subst heq; rw [hobj] at hxs; cases hxs; rw [hrcArr] at hxna; cases hxna
    have hxlt : x < h.nextId := wellFormed_live_lt_nextId hwf hxs
    have hxneDst : x ≠ h.nextId := Nat.ne_of_lt hxlt
    have hxObj := hwf.2.2 x
    rw [hxs] at hxObj
    have hge := sumRange_ge_at (fun i => slotChildRefs (h.objs i) x) hobjLt
    have hslot : slotChildRefs (h.objs obj) x = countId x (c :: rest) := by
      simp [slotChildRefs, hobj, hrcArr]
    unfold totalRefs heapRefs at hxObj
    exact ⟨rcx, mx, ex,
           by simp [h1, hAlloc, rcAlloc, Heap.setObj, hxneObj, hxneDst, hxs],
           by omega, hxna⟩
  have heff := (rcReleaseElems_effect (c :: rest) (h1.setObj obj .freed) hPre).2.2.2
  have hdstNotIn : countId h.nextId (c :: rest) = 0 := by
    apply countId_eq_zero_of_not_mem
    intro hmem
    rcases hobjInfo.2.2 hrcArr h.nextId hmem with ⟨_, _, _, hds, _, _⟩
    have := wellFormed_live_lt_nextId hwf hds; omega
  have hdstBefore : (h1.setObj obj .freed).objs h.nextId = .live 1 md ((c :: rest) ++ [val]) := by
    have hne : h.nextId ≠ obj := Nat.ne_of_gt hobjLt
    simp [h1, hAlloc, rcAlloc, Heap.setObj, hne]
  have hdstAfter : (rcRelease h1 obj).objs h.nextId = .live 1 md ((c :: rest) ++ [val]) := by
    rw [h2Eq]
    have hd := heff h.nextId
    rw [hdstBefore] at hd
    simpa [hdstNotIn] using hd
  have hcneObj : c ≠ obj := by
    intro heq; subst heq; rw [hobj] at hcs; cases hcs; rw [hrcArr] at hnac; cases hnac
  have hclt : c < h.nextId := wellFormed_live_lt_nextId hwf hcs
  have hcneDst : c ≠ h.nextId := Nat.ne_of_lt hclt
  have hcBefore : (h1.setObj obj .freed).objs c = .live rcc mc ec := by
    simp [h1, hAlloc, rcAlloc, Heap.setObj, hcneObj, hcneDst, hcs]
  have hcAfter : (rcRelease h1 obj).objs c = .freed := by
    rw [h2Eq]
    have hc := heff c
    rw [hcBefore] at hc
    have hnz : countId c (c :: rest) ≠ 0 := by simp [countId]
    have hle : rcc ≤ countId c (c :: rest) := by omega
    simpa [hnz, hle] using hc
  dsimp only [h1] at hdstAfter hcAfter
  rw [h1Eq]
  dsimp only
  refine ⟨by simp [isLive, hdstAfter], ?_, by simp [rcOf, hcAfter], by simp [isFreed, hcAfter], ?_⟩
  · simp [elemsOf, hdstAfter]
  · intro hnoUaf
    have hcLive := hnoUaf.2 h.nextId 1 md ((c :: rest) ++ [val]) hdstAfter (by omega) hrcArr c
      (List.mem_append_left [val] List.mem_cons_self)
    simp [isLive, hcAfter] at hcLive

/-! ============================================================================
    Part 6: Zero-Trust Axiom Verification Audit (`#guard_msgs`)
    ============================================================================ -/

/-- info: 'ZedVerify.MlirCowRcRetainSound.wellFormed_implies_noUaf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MlirCowRcRetainSound.wellFormed_implies_noUaf

/-- info: 'ZedVerify.MlirCowRcRetainSound.wellFormed_empty_roots_liveCount_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MlirCowRcRetainSound.wellFormed_empty_roots_liveCount_zero

/-- info: 'ZedVerify.MlirCowRcRetainSound.rcRetainElems_rcOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MlirCowRcRetainSound.rcRetainElems_rcOf

/-- info: 'ZedVerify.MlirCowRcRetainSound.rcRelease_preserves_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MlirCowRcRetainSound.rcRelease_preserves_wellFormed

/-- info: 'ZedVerify.MlirCowRcRetainSound.rcReleaseAll_liveCount_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MlirCowRcRetainSound.rcReleaseAll_liveCount_zero

/-- info: 'ZedVerify.MlirCowRcRetainSound.cow_slow_path_fixed_preserves_rc_conservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MlirCowRcRetainSound.cow_slow_path_fixed_preserves_rc_conservation

/-- info: 'ZedVerify.MlirCowRcRetainSound.cow_slow_path_fixed_release_both_arrays_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MlirCowRcRetainSound.cow_slow_path_fixed_release_both_arrays_sound

/-- info: 'ZedVerify.MlirCowRcRetainSound.fast_unique_path_preserves_rc_conservation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MlirCowRcRetainSound.fast_unique_path_preserves_rc_conservation

/-- info: 'ZedVerify.MlirCowRcRetainSound.scalar_array_cow_preserves_rc_conservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MlirCowRcRetainSound.scalar_array_cow_preserves_rc_conservation

/-- info: 'ZedVerify.MlirCowRcRetainSound.buggy_cow_memcpy_breaks_rc_conservation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MlirCowRcRetainSound.buggy_cow_memcpy_breaks_rc_conservation

/-- info: 'ZedVerify.MlirCowRcRetainSound.buggy_cow_memcpy_causes_uaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MlirCowRcRetainSound.buggy_cow_memcpy_causes_uaf

/-- info: 'ZedVerify.MlirCowRcRetainSound.buggy_cow_memcpy_causes_double_free' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.MlirCowRcRetainSound.buggy_cow_memcpy_causes_double_free

/-- info: 'ZedVerify.MlirCowRcRetainSound.fixed_cow_on_f05_witness_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MlirCowRcRetainSound.fixed_cow_on_f05_witness_sound

/-- info: 'ZedVerify.MlirCowRcRetainSound.buggy_cow_memcpy_parametric_uaf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MlirCowRcRetainSound.buggy_cow_memcpy_parametric_uaf

end ZedVerify.MlirCowRcRetainSound
