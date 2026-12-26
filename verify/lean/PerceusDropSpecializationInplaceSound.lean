/-!
  ==============================================================================
  Module: verify/lean/PerceusDropSpecializationInplaceSound.lean
  Campaign: ZedPL Formal Verification — Road to 1,000 Zero-Trust Proofs (W86)
  Topic: Perceus drop specialization & constructor-tag match reuse preserving
         zero-leak exact refcount
  ==============================================================================

  Formalizes and proves the complete zero-trust soundness of ZedPL's Perceus
  drop specialization and constructor-tag match in-place reuse pass:
    - Compiler architecture mirrored:
        * `design/05-compilation-and-runtime/01-zir-and-memory.md`
          (`zed-zir::rc_insert`, `zed-zir::rc_reuse`, `REFCOUNT_FRAME`)
        * `zed/selfhost/codegen/ssa_ump_reuse.zed`
        * `zed/backend/arm64_full/arm64_opt_rc_inline.zed`
        * Reinking et al., *Perceus: Garbage-Free Reference Counting with Reuse*
          (PLDI 2021)
    - Standalone zero-trust Lean 4.36.0 core (`Init` only — ZERO Mathlib,
      ZERO external imports, ZERO `sorry`, ZERO `axiom`, ZERO `admit`,
      ZERO `unsafe`, ZERO `implemented_by`, ZERO `partial`, ZERO `native_decide`).

  Verified command:
    lean --trust=0 -DwarningAsError=true verify/lean/PerceusDropSpecializationInplaceSound.lean
-/

namespace ZedVerify.PerceusDropSpecializationInplaceSound

/-! ============================================================================
    SECTION 1: CORE VALUES, HEAP MODEL, AND EXACT REFERENCE COUNTING
    ============================================================================ -/

/-- Algebraic data type constructor tag (e.g., `#cons`, `#node`, `#some`). -/
abbrev CtorTag := Nat

/-- Slab allocator size class (determined by constructor layout/arity). -/
abbrev SizeClass := Nat

/-- Runtime values in the Perceus IR machine.
    - `scalar n`       : unboxed scalar (zero heap footprint, zero RC traffic).
    - `ptr a`          : owning pointer to a live heap constructor cell `a`.
    - `reuseTok a sc`  : linear reuse token owning an uninitialized slot `a` of
                         size class `sc`, awaiting in-place `allocReuse` or drop.
    - `nullTok`        : empty reuse token (forces fresh allocation on `allocReuse`). -/
inductive Val where
  | scalar (n : Int)
  | ptr (a : Nat)
  | reuseTok (a : Nat) (sc : SizeClass)
  | nullTok
  deriving DecidableEq, Repr

/-- A live heap-allocated constructor object.
    `immortal = true` models `REFCOUNT_FRAME` / static immortal objects whose
    `Dup` and `Drop` are no-ops and whose `isUnique` predicate is always `false`. -/
structure HeapObj where
  tag : CtorTag
  sizeClass : SizeClass
  fields : List Val
  rc : Nat
  immortal : Bool
  deriving DecidableEq, Repr

/-- State of an occupied heap slot: either a live constructor object or an
    uninitialized reusable slot owned linearly by a `Val.reuseTok`. -/
inductive HeapSlot where
  | live (obj : HeapObj)
  | reusable (sc : SizeClass)
  deriving DecidableEq, Repr

/-- Runtime heap with a monotonic bump watermark `nextAddr`. -/
structure Heap where
  cells : Nat → Option HeapSlot
  nextAddr : Nat

/-- Root environment (local variables / stack frame slots). -/
abbrev Env := List Val

/-- Point update on heap cells. -/
def Heap.setCell (h : Heap) (a : Nat) (s : Option HeapSlot) : Heap :=
  { cells := fun x => if x = a then s else h.cells x
  , nextAddr := h.nextAddr }

/-- Bump allocation of a new cell at `h.nextAddr`. -/
def Heap.allocCell (h : Heap) (s : HeapSlot) : Heap :=
  { cells := fun x => if x = h.nextAddr then some s else h.cells x
  , nextAddr := h.nextAddr + 1 }

@[simp] theorem Heap.setCell_nextAddr (h : Heap) (a : Nat) (s : Option HeapSlot) :
    (h.setCell a s).nextAddr = h.nextAddr := rfl

@[simp] theorem Heap.allocCell_nextAddr (h : Heap) (s : HeapSlot) :
    (h.allocCell s).nextAddr = h.nextAddr + 1 := rfl

@[simp] theorem Heap.setCell_eq (h : Heap) (a : Nat) (s : Option HeapSlot) :
    (h.setCell a s).cells a = s := by
  simp [Heap.setCell]

theorem Heap.setCell_ne (h : Heap) {a x : Nat} (hne : x ≠ a) (s : Option HeapSlot) :
    (h.setCell a s).cells x = h.cells x := by
  simp [Heap.setCell, hne]

@[simp] theorem Heap.allocCell_eq (h : Heap) (s : HeapSlot) :
    (h.allocCell s).cells h.nextAddr = some s := by
  simp [Heap.allocCell]

theorem Heap.allocCell_ne (h : Heap) {x : Nat} (hne : x ≠ h.nextAddr) (s : HeapSlot) :
    (h.allocCell s).cells x = h.cells x := by
  simp [Heap.allocCell, hne]

/-- Pointwise extensional equality on heaps (same watermark and identical cells). -/
def HeapEq (h1 h2 : Heap) : Prop :=
  h1.nextAddr = h2.nextAddr ∧ ∀ a, h1.cells a = h2.cells a

theorem HeapEq.refl (h : Heap) : HeapEq h h := ⟨rfl, fun _ => rfl⟩

theorem HeapEq.symm {h1 h2 : Heap} (heq : HeapEq h1 h2) : HeapEq h2 h1 :=
  ⟨heq.1.symm, fun a => (heq.2 a).symm⟩

theorem HeapEq.trans {h1 h2 h3 : Heap} (h12 : HeapEq h1 h2) (h23 : HeapEq h2 h3) :
    HeapEq h1 h3 :=
  ⟨h12.1.trans h23.1, fun a => (h12.2 a).trans (h23.2 a)⟩

theorem Heap.setCell_same (h : Heap) (a : Nat) (s1 s2 : Option HeapSlot) :
    HeapEq ((h.setCell a s1).setCell a s2) (h.setCell a s2) := by
  refine ⟨rfl, fun x => ?_⟩
  simp only [Heap.setCell]
  by_cases hxa : x = a
  · subst hxa; simp
  · simp [hxa]

theorem Heap.setCell_self (h : Heap) (a : Nat) :
    HeapEq (h.setCell a (h.cells a)) h := by
  refine ⟨rfl, fun x => ?_⟩
  simp only [Heap.setCell]
  by_cases hxa : x = a
  · subst hxa; simp
  · simp [hxa]

theorem Heap.setCell_comm (h : Heap) {a b : Nat} (hne : a ≠ b)
    (sa sb : Option HeapSlot) :
    HeapEq ((h.setCell a sa).setCell b sb) ((h.setCell b sb).setCell a sa) := by
  refine ⟨rfl, fun x => ?_⟩
  simp only [Heap.setCell]
  by_cases hxb : x = b
  · subst hxb
    have hba : x ≠ a := Ne.symm hne
    simp [hba]
  · simp [hxb]

theorem Heap.setCell_congr {h1 h2 : Heap} (heq : HeapEq h1 h2) (a : Nat)
    (s : Option HeapSlot) :
    HeapEq (h1.setCell a s) (h2.setCell a s) := by
  refine ⟨heq.1, fun x => ?_⟩
  simp only [Heap.setCell]
  split
  · rfl
  · exact heq.2 x

/-! ============================================================================
    SECTION 2: FINITE RANGE SUMS, MAXIMA, AND REFERENCE COUNT ACCOUNTING
    ============================================================================ -/

/-- Sum of `f i` for `0 ≤ i < n`. -/
def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumRange k f + f k

/-- Maximum of `f i` for `0 ≤ i < n` (0 when `n = 0`). -/
def maxRange (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => Nat.max (maxRange k f) (f k)

theorem sumRange_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_zero {n : Nat} {f : Nat → Nat} (h : ∀ i, i < n → f i = 0) :
    sumRange n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_le_of_point {n k : Nat} {f : Nat → Nat} (hk : k < n) :
    f k ≤ sumRange n f := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumRange]
    by_cases hkm : k = m
    · subst hkm; omega
    · have := ih (by omega)
      omega

theorem sumRange_update {n k v : Nat} {f : Nat → Nat} (hk : k < n) :
    sumRange n (fun i => if i = k then v else f i) + f k = sumRange n f + v := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumRange]
    by_cases hkm : k = m
    · subst hkm
      have hcongr : sumRange k (fun i => if i = k then v else f i) = sumRange k f :=
        sumRange_congr (fun i hi => by
          have hne : i ≠ k := Nat.ne_of_lt hi
          simp [hne])
      simp only [ite_true]
      rw [hcongr]
      omega
    · have hne : m ≠ k := Ne.symm hkm
      simp only [hne, ite_false]
      have := ih (by omega)
      omega

theorem le_maxRange {n k : Nat} (f : Nat → Nat) (hk : k < n) :
    f k ≤ maxRange n f := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [maxRange]
    by_cases hkm : k = m
    · subst hkm
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

/-- Count occurrences of `.ptr a` in a single `Val`. -/
def countValPtr (a : Nat) : Val → Nat
  | .ptr b => if b = a then 1 else 0
  | _ => 0

/-- Count occurrences of `.reuseTok a _` in a single `Val`. -/
def countValTok (a : Nat) : Val → Nat
  | .reuseTok b _ => if b = a then 1 else 0
  | _ => 0

/-- Count occurrences of `.ptr a` in a list of values. -/
def countListPtr (a : Nat) : List Val → Nat
  | [] => 0
  | v :: vs => countValPtr a v + countListPtr a vs

/-- Count occurrences of `.reuseTok a _` in a list of values. -/
def countListTok (a : Nat) : List Val → Nat
  | [] => 0
  | v :: vs => countValTok a v + countListTok a vs

theorem countListPtr_append (a : Nat) (xs ys : List Val) :
    countListPtr a (xs ++ ys) = countListPtr a xs + countListPtr a ys := by
  induction xs with
  | nil => simp [countListPtr]
  | cons x xs ih => simp [countListPtr, ih, Nat.add_assoc]

theorem countListTok_append (a : Nat) (xs ys : List Val) :
    countListTok a (xs ++ ys) = countListTok a xs + countListTok a ys := by
  induction xs with
  | nil => simp [countListTok]
  | cons x xs ih => simp [countListTok, ih, Nat.add_assoc]

theorem countListPtr_pos_iff_mem (a : Nat) (vs : List Val) :
    0 < countListPtr a vs ↔ Val.ptr a ∈ vs := by
  induction vs with
  | nil => simp [countListPtr]
  | cons v vs ih =>
    simp only [countListPtr, List.mem_cons]
    cases v with
    | scalar _ => simp [countValPtr, ih]
    | nullTok => simp [countValPtr, ih]
    | reuseTok _ _ => simp [countValPtr, ih]
    | ptr b =>
      simp only [countValPtr]
      by_cases hba : b = a
      · subst hba
        constructor
        · intro _; left; rfl
        · intro _; simp only [ite_true]; omega
      · have hab : a ≠ b := Ne.symm hba
        simp only [hba, ite_false, Nat.zero_add, Val.ptr.injEq]
        constructor
        · intro h; right; exact ih.mp h
        · intro h
          cases h with
          | inl heq => exact absurd heq hab
          | inr hmem => exact ih.mpr hmem

theorem countListPtr_eq_zero_of_not_mem {a : Nat} {vs : List Val} (h : Val.ptr a ∉ vs) :
    countListPtr a vs = 0 := by
  cases hpos : countListPtr a vs with
  | zero => rfl
  | succ k =>
    exfalso
    have hlt : 0 < countListPtr a vs := by omega
    exact h ((countListPtr_pos_iff_mem a vs).mp hlt)

/-- Number of pointer references to `a` stored inside heap cell `b`. -/
def cellFieldPtrRefs (h : Heap) (b a : Nat) : Nat :=
  match h.cells b with
  | some (.live obj) => countListPtr a obj.fields
  | _ => 0

/-- Total pointer references to `a` from all live heap cells below `h.nextAddr`. -/
def heapPtrRefs (h : Heap) (a : Nat) : Nat :=
  sumRange h.nextAddr (fun b => cellFieldPtrRefs h b a)

/-- Total pointer references to `a` from the root environment. -/
def rootPtrRefs (env : Env) (a : Nat) : Nat :=
  countListPtr a env

/-- Total reuse token references to `a` from the root environment. -/
def rootTokRefs (env : Env) (a : Nat) : Nat :=
  countListTok a env

@[simp] theorem rootPtrRefs_nil (a : Nat) : rootPtrRefs [] a = 0 := rfl
@[simp] theorem rootTokRefs_nil (a : Nat) : rootTokRefs [] a = 0 := rfl

@[simp] theorem rootPtrRefs_cons (v : Val) (env : Env) (a : Nat) :
    rootPtrRefs (v :: env) a = countValPtr a v + rootPtrRefs env a := rfl

@[simp] theorem rootTokRefs_cons (v : Val) (env : Env) (a : Nat) :
    rootTokRefs (v :: env) a = countValTok a v + rootTokRefs env a := rfl

@[simp] theorem rootPtrRefs_append (xs ys : Env) (a : Nat) :
    rootPtrRefs (xs ++ ys) a = countListPtr a xs + rootPtrRefs ys a :=
  countListPtr_append a xs ys

@[simp] theorem rootTokRefs_append (xs ys : Env) (a : Nat) :
    rootTokRefs (xs ++ ys) a = countListTok a xs + rootTokRefs ys a :=
  countListTok_append a xs ys

theorem heapPtrRefs_congr {h1 h2 : Heap} (heq : HeapEq h1 h2) (a : Nat) :
    heapPtrRefs h1 a = heapPtrRefs h2 a := by
  unfold heapPtrRefs
  rw [heq.1]
  apply sumRange_congr
  intro b _
  unfold cellFieldPtrRefs
  rw [heq.2 b]

theorem heapPtrRefs_setCell_update (h : Heap) {b : Nat} (hb : b < h.nextAddr)
    (s : Option HeapSlot) (a : Nat) :
    heapPtrRefs (h.setCell b s) a + cellFieldPtrRefs h b a =
      heapPtrRefs h a + (match s with | some (.live obj) => countListPtr a obj.fields | _ => 0) := by
  unfold heapPtrRefs
  change sumRange h.nextAddr (fun i => cellFieldPtrRefs (h.setCell b s) i a) + cellFieldPtrRefs h b a = _
  have hrew : sumRange h.nextAddr (fun i => cellFieldPtrRefs (h.setCell b s) i a) =
      sumRange h.nextAddr (fun i =>
        if i = b then (match s with | some (.live obj) => countListPtr a obj.fields | _ => 0)
        else cellFieldPtrRefs h i a) := by
    apply sumRange_congr
    intro i _
    unfold cellFieldPtrRefs Heap.setCell
    by_cases hib : i = b
    · subst hib; simp
    · simp [hib]
  rw [hrew]
  exact sumRange_update hb

theorem heapPtrRefs_setCell_none (h : Heap) {b : Nat} (hb : b < h.nextAddr) (a : Nat) :
    heapPtrRefs (h.setCell b none) a + cellFieldPtrRefs h b a = heapPtrRefs h a := by
  have := heapPtrRefs_setCell_update h hb none a
  simpa using this

theorem heapPtrRefs_setCell_reusable (h : Heap) {b : Nat} (hb : b < h.nextAddr)
    (sc : SizeClass) (a : Nat) :
    heapPtrRefs (h.setCell b (some (.reusable sc))) a + cellFieldPtrRefs h b a = heapPtrRefs h a := by
  have := heapPtrRefs_setCell_update h hb (some (.reusable sc)) a
  simpa using this

theorem heapPtrRefs_setCell_live (h : Heap) {b : Nat} (hb : b < h.nextAddr)
    (obj : HeapObj) (a : Nat) :
    heapPtrRefs (h.setCell b (some (.live obj))) a + cellFieldPtrRefs h b a =
      heapPtrRefs h a + countListPtr a obj.fields := by
  have := heapPtrRefs_setCell_update h hb (some (.live obj)) a
  simpa using this

theorem heapPtrRefs_setCell_same_fields (h : Heap) {b : Nat} (hb : b < h.nextAddr)
    {obj1 obj2 : HeapObj}
    (hcell : h.cells b = some (.live obj1))
    (hfields : obj2.fields = obj1.fields) (a : Nat) :
    heapPtrRefs (h.setCell b (some (.live obj2))) a = heapPtrRefs h a := by
  have hupd := heapPtrRefs_setCell_live h hb obj2 a
  simp only [cellFieldPtrRefs, hcell, hfields] at hupd
  omega

theorem heapPtrRefs_allocCell_live (h : Heap) (obj : HeapObj) (a : Nat) :
    heapPtrRefs (h.allocCell (.live obj)) a =
      heapPtrRefs h a + countListPtr a obj.fields := by
  unfold heapPtrRefs Heap.allocCell
  simp only [sumRange]
  have hcongr : sumRange h.nextAddr (fun b => cellFieldPtrRefs
      { cells := fun x => if x = h.nextAddr then some (.live obj) else h.cells x
      , nextAddr := h.nextAddr + 1 } b a) =
      sumRange h.nextAddr (fun b => cellFieldPtrRefs h b a) := by
    apply sumRange_congr
    intro b hb
    have hne : b ≠ h.nextAddr := Nat.ne_of_lt hb
    simp [cellFieldPtrRefs, hne]
  rw [hcongr]
  simp [cellFieldPtrRefs]

/-! ============================================================================
    SECTION 3: HEAP & EXACT-REFCOUNT INVARIANTS + ZERO-LEAK THEOREM
    ============================================================================ -/

/-- No value in a list is a reuse token (heap fields never hold linear tokens). -/
def NoReuseToks (vs : List Val) : Prop :=
  ∀ a sc, Val.reuseTok a sc ∉ vs

theorem countListTok_eq_zero_of_noReuseToks {vs : List Val} (h : NoReuseToks vs) (a : Nat) :
    countListTok a vs = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hv : ∀ x sc, v ≠ Val.reuseTok x sc := by
      intro x sc heq
      exact h x sc (by simp [heq])
    have hvs : NoReuseToks vs := fun x sc hmem => h x sc (List.mem_cons_of_mem v hmem)
    have h1 : countValTok a v = 0 := by
      cases v with
      | scalar _ => rfl
      | ptr _ => rfl
      | nullTok => rfl
      | reuseTok b sc => exact absurd rfl (hv b sc)
    simp [countListTok, h1, ih hvs]

/-- Exact Perceus reference-count and linear reuse-token invariant. -/
structure ExactRcInv (h : Heap) (env : Env) : Prop where
  bounded_cells : ∀ a, h.nextAddr ≤ a → h.cells a = none
  bounded_root_ptr : ∀ a, h.nextAddr ≤ a → rootPtrRefs env a = 0
  bounded_root_tok : ∀ a, h.nextAddr ≤ a → rootTokRefs env a = 0
  bounded_heap_ptr : ∀ a obj b, h.cells a = some (.live obj) →
    Val.ptr b ∈ obj.fields → b < h.nextAddr
  no_heap_toks : ∀ a obj, h.cells a = some (.live obj) → NoReuseToks obj.fields
  slot_exact : ∀ a, a < h.nextAddr →
    match h.cells a with
    | some (.live obj) =>
      if obj.immortal then
        rootTokRefs env a = 0
      else
        1 ≤ obj.rc ∧
        obj.rc = rootPtrRefs env a + heapPtrRefs h a ∧
        rootTokRefs env a = 0
    | some (.reusable _) =>
      rootPtrRefs env a + heapPtrRefs h a = 0 ∧
      rootTokRefs env a = 1
    | none =>
      rootPtrRefs env a + heapPtrRefs h a = 0 ∧
      rootTokRefs env a = 0

theorem ExactRcInv.cell_some_lt {h : Heap} {env : Env} (hexact : ExactRcInv h env)
    {a : Nat} {s : HeapSlot} (hcell : h.cells a = some s) : a < h.nextAddr := by
  cases Nat.lt_or_ge a h.nextAddr with
  | inl hlt => exact hlt
  | inr hge =>
    have hnone := hexact.bounded_cells a hge
    rw [hcell] at hnone
    cases hnone

/-- Acyclic heap invariant: there exists a topological rank strictly decreasing
    along every heap pointer edge (guaranteed in Zed by keypath well-foundedness). -/
def AcyclicHeap (h : Heap) : Prop :=
  ∃ rank : Nat → Nat,
    ∀ a obj b, h.cells a = some (.live obj) →
      Val.ptr b ∈ obj.fields → rank b < rank a

/-- Immortal closure: static/frame immortal objects (`REFCOUNT_FRAME`) do not
    hold owning pointers to mutable non-immortal heap-RC objects. -/
def ImmortalClosed (h : Heap) : Prop :=
  ∀ a obj b bObj,
    h.cells a = some (.live obj) →
    obj.immortal = true →
    Val.ptr b ∈ obj.fields →
    h.cells b = some (.live bObj) →
    bObj.immortal = true

/-- Combined well-formedness state invariant. -/
structure ValidState (h : Heap) (env : Env) : Prop where
  exactRc : ExactRcInv h env
  acyclic : AcyclicHeap h
  immortalClosed : ImmortalClosed h

/-- Environment holds zero heap pointers and zero reuse tokens (e.g., scalar return). -/
def EnvEmptyRefs (env : Env) : Prop :=
  (∀ a, rootPtrRefs env a = 0) ∧ (∀ a, rootTokRefs env a = 0)

/-- Zero-leak predicate: every cell in the heap is either freed (`none`) or
    a static/frame immortal object — zero leaked non-immortal objects and
    zero leaked reusable slots. -/
def ZeroLeakHeap (h : Heap) : Prop :=
  ∀ a, match h.cells a with
       | none => True
       | some (.live obj) => obj.immortal = true
       | some (.reusable _) => False

/-- Predicate that cell `a` is a live non-immortal heap object. -/
def isLiveNonImmortal (h : Heap) (a : Nat) : Bool :=
  match h.cells a with
  | some (.live obj) => !obj.immortal
  | _ => false

/-- Constructive search for a maximum-rank live non-immortal cell below `n`. -/
def findMaxRankLive (h : Heap) (rank : Nat → Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
    match findMaxRankLive h rank k with
    | none => if isLiveNonImmortal h k then some k else none
    | some best =>
      if isLiveNonImmortal h k && rank best < rank k then some k else some best

theorem findMaxRankLive_spec (h : Heap) (rank : Nat → Nat) (n : Nat) :
    match findMaxRankLive h rank n with
    | none => ∀ a, a < n → isLiveNonImmortal h a = false
    | some m =>
      m < n ∧ isLiveNonImmortal h m = true ∧
      ∀ a, a < n → isLiveNonImmortal h a = true → rank a ≤ rank m := by
  induction n with
  | zero =>
    simp [findMaxRankLive]
  | succ k ih =>
    simp only [findMaxRankLive]
    cases hprev : findMaxRankLive h rank k with
    | none =>
      rw [hprev] at ih
      cases hk : isLiveNonImmortal h k with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        intro a ha
        by_cases hak : a = k
        · subst hak; exact hk
        · exact ih a (by omega)
      | true =>
        simp only [↓reduceIte]
        refine ⟨Nat.lt_succ_self k, hk, fun a ha hlive => ?_⟩
        by_cases hak : a = k
        · subst hak; exact Nat.le_refl _
        · exfalso
          have := ih a (by omega)
          rw [this] at hlive
          exact Bool.noConfusion hlive
    | some best =>
      rw [hprev] at ih
      rcases ih with ⟨hbest_lt, hbest_live, hbest_max⟩
      by_cases hcond : isLiveNonImmortal h k = true ∧ rank best < rank k
      · have hcondB : (isLiveNonImmortal h k && decide (rank best < rank k)) = true := by
          simp [hcond.1, hcond.2]
        simp only [hcondB, ↓reduceIte]
        refine ⟨Nat.lt_succ_self k, hcond.1, fun a ha hlive => ?_⟩
        by_cases hak : a = k
        · subst hak; exact Nat.le_refl _
        · have := hbest_max a (by omega) hlive
          omega
      · have hcondB : (isLiveNonImmortal h k && decide (rank best < rank k)) = false := by
          cases hk : isLiveNonImmortal h k with
          | false => rfl
          | true =>
            have hle : ¬ (rank best < rank k) := fun hlt => hcond ⟨hk, hlt⟩
            simp [hle]
        simp only [hcondB, Bool.false_eq_true, ↓reduceIte]
        refine ⟨Nat.lt_succ_of_lt hbest_lt, hbest_live, fun a ha hlive => ?_⟩
        by_cases hak : a = k
        · subst hak
          have hle : ¬ (rank best < rank a) := fun hlt => hcond ⟨hlive, hlt⟩
          omega
        · exact hbest_max a (by omega) hlive

/-- **Zero-Leak Exact Refcount Theorem**:
    In any valid acyclic heap with exact refcounts and immortal closure, once
    all root pointers and reuse tokens have been dropped (`EnvEmptyRefs env`),
    zero non-immortal objects and zero reusable slots remain anywhere in the heap. -/
theorem zero_leak_when_roots_empty {h : Heap} {env : Env}
    (hvalid : ValidState h env) (hempty : EnvEmptyRefs env) :
    ZeroLeakHeap h := by
  rcases hvalid with ⟨hexact, ⟨rank, hrank⟩, himm⟩
  intro a
  by_cases hlt : a < h.nextAddr
  · cases hcell : h.cells a with
    | none => trivial
    | some slot =>
      cases slot with
      | reusable sc =>
        have hslot := hexact.slot_exact a hlt
        simp only [hcell] at hslot
        have htok0 := hempty.2 a
        omega
      | live obj =>
        simp only []
        cases himmObj : obj.immortal with
        | true => rfl
        | false =>
          exfalso
          have hspec := findMaxRankLive_spec h rank h.nextAddr
          cases hmax : findMaxRankLive h rank h.nextAddr with
          | none =>
            rw [hmax] at hspec
            have hfalse := hspec a hlt
            simp [isLiveNonImmortal, hcell, himmObj] at hfalse
          | some m =>
            rw [hmax] at hspec
            rcases hspec with ⟨hm_lt, hm_live, hm_max⟩
            cases hm_cell : h.cells m with
            | none => simp [isLiveNonImmortal, hm_cell] at hm_live
            | some mslot =>
              cases mslot with
              | reusable _ => simp [isLiveNonImmortal, hm_cell] at hm_live
              | live mobj =>
                have hm_nonimm : mobj.immortal = false := by
                  simp [isLiveNonImmortal, hm_cell] at hm_live
                  exact hm_live
                have hheap0 : heapPtrRefs h m = 0 := by
                  unfold heapPtrRefs
                  apply sumRange_zero
                  intro b hb
                  unfold cellFieldPtrRefs
                  cases hb_cell : h.cells b with
                  | none => rfl
                  | some bslot =>
                    cases bslot with
                    | reusable _ => rfl
                    | live bobj =>
                      apply countListPtr_eq_zero_of_not_mem
                      intro hmem
                      cases hb_imm : bobj.immortal with
                      | true =>
                        have := himm b bobj m mobj hb_cell hb_imm hmem hm_cell
                        rw [hm_nonimm] at this
                        exact Bool.noConfusion this
                      | false =>
                        have hblive : isLiveNonImmortal h b = true := by
                          simp [isLiveNonImmortal, hb_cell, hb_imm]
                        have hle := hm_max b hb hblive
                        have hlt_r := hrank b bobj m hb_cell hmem
                        omega
                have hslot := hexact.slot_exact m hm_lt
                simp only [hm_cell, hm_nonimm, Bool.false_eq_true, ↓reduceIte] at hslot
                have hroot0 := hempty.1 m
                omega
  · have hnone := hexact.bounded_cells a (Nat.le_of_not_lt hlt)
    rw [hnone]
    trivial

theorem validState_of_heapEq {h1 h2 : Heap} {env : Env}
    (heq : HeapEq h1 h2) (hvalid : ValidState h1 env) : ValidState h2 env := by
  rcases hvalid with ⟨hexact, ⟨rank, hrank⟩, himm⟩
  have hna : h1.nextAddr = h2.nextAddr := heq.1
  refine ⟨?_, ⟨rank, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha; rw [← heq.2 a]; exact hexact.bounded_cells a (by omega)
    · intro a ha; exact hexact.bounded_root_ptr a (by omega)
    · intro a ha; exact hexact.bounded_root_tok a (by omega)
    · intro a obj b ha hmem
      rw [← heq.2 a] at ha
      have hlt := hexact.bounded_heap_ptr a obj b ha hmem
      omega
    · intro a obj ha; rw [← heq.2 a] at ha; exact hexact.no_heap_toks a obj ha
    · intro a ha
      have hslot := hexact.slot_exact a (by omega)
      rw [← heq.2 a, ← heapPtrRefs_congr heq a]
      exact hslot
  · intro a obj b ha hmem
    rw [← heq.2 a] at ha
    exact hrank a obj b ha hmem
  · intro a obj b bObj ha himmA hmem hb
    rw [← heq.2 a] at ha
    rw [← heq.2 b] at hb
    exact himm a obj b bObj ha himmA hmem hb

theorem validState_of_envCountEq {h : Heap} {env1 env2 : Env}
    (hptr : ∀ a, rootPtrRefs env1 a = rootPtrRefs env2 a)
    (htok : ∀ a, rootTokRefs env1 a = rootTokRefs env2 a)
    (hvalid : ValidState h env1) : ValidState h env2 := by
  rcases hvalid with ⟨hexact, hacyc, himm⟩
  refine ⟨⟨hexact.bounded_cells, ?_, ?_, hexact.bounded_heap_ptr, hexact.no_heap_toks, ?_⟩, hacyc, himm⟩
  · intro a ha; rw [← hptr a]; exact hexact.bounded_root_ptr a ha
  · intro a ha; rw [← htok a]; exact hexact.bounded_root_tok a ha
  · intro a ha
    have hslot := hexact.slot_exact a ha
    rw [← hptr a, ← htok a]
    exact hslot

/-! ============================================================================
    SECTION 4: PRIMITIVE PERCEUS OPERATIONS (DUP, DROP, ALLOC, REUSE)
    ============================================================================ -/

/-- Duplicate an owned value (`RcOp::Dup`). No-op on scalars, `nullTok`, and
    immortal (`REFCOUNT_FRAME`) objects; rejects duplicating a linear `reuseTok`. -/
def dupVal (h : Heap) (v : Val) : Option Heap :=
  match v with
  | .scalar _ => some h
  | .nullTok => some h
  | .reuseTok _ _ => none
  | .ptr a =>
    match h.cells a with
    | some (.live obj) =>
      if obj.immortal then
        some h
      else
        some (h.setCell a (some (.live { obj with rc := obj.rc + 1 })))
    | _ => none

/-- Sequential fold over a list of values producing an updated heap. -/
def foldMHeap (f : Heap → Val → Option Heap) (h : Heap) : List Val → Option Heap
  | [] => some h
  | v :: vs =>
    match f h v with
    | some h' => foldMHeap f h' vs
    | none => none

/-- Duplicate a list of values left-to-right. -/
def dupList (h : Heap) (vs : List Val) : Option Heap :=
  foldMHeap dupVal h vs

/-- Generic recursive Perceus drop (`RcOp::Drop`) with explicit fuel bound
    (total, structurally recursive — zero `partial`!). -/
def dropVal (fuel : Nat) (h : Heap) (v : Val) : Option Heap :=
  match v with
  | .scalar _ => some h
  | .nullTok => some h
  | .reuseTok a _ =>
    match h.cells a with
    | some (.reusable _) => some (h.setCell a none)
    | _ => none
  | .ptr a =>
    match h.cells a with
    | some (.live obj) =>
      if obj.immortal then
        some h
      else if obj.rc > 1 then
        some (h.setCell a (some (.live { obj with rc := obj.rc - 1 })))
      else if obj.rc == 1 then
        match fuel with
        | 0 => none
        | fuel' + 1 =>
          foldMHeap (dropVal fuel') (h.setCell a none) obj.fields
      else
        none
    | _ => none

/-- Drop a list of values left-to-right. -/
def dropList (fuel : Nat) (h : Heap) (vs : List Val) : Option Heap :=
  foldMHeap (dropVal fuel) h vs

/-- Constructor allocation with optional Perceus in-place reuse (`allocReuse`). -/
def allocReuse (h : Heap) (tok : Val) (targetTag : CtorTag) (targetSc : SizeClass)
    (newFields : List Val) : Option (Heap × Nat) :=
  match tok with
  | .reuseTok a sc =>
    if sc == targetSc then
      match h.cells a with
      | some (.reusable sc') =>
        if sc' == targetSc then
          let obj : HeapObj :=
            { tag := targetTag
            , sizeClass := targetSc
            , fields := newFields
            , rc := 1
            , immortal := false }
          some (h.setCell a (some (.live obj)), a)
        else
          none
      | _ => none
    else
      none
  | .nullTok =>
    let a := h.nextAddr
    let obj : HeapObj :=
      { tag := targetTag
      , sizeClass := targetSc
      , fields := newFields
      , rc := 1
      , immortal := false }
    some (h.allocCell (.live obj), a)
  | _ => none

/-- Drop an unused reuse token (e.g., on a branch that does not allocate). -/
def dropReuseTok (h : Heap) (tok : Val) : Option Heap :=
  match tok with
  | .nullTok => some h
  | .reuseTok a _ =>
    match h.cells a with
    | some (.reusable _) => some (h.setCell a none)
    | _ => none
  | _ => none

/-! ============================================================================
    SECTION 5: SOUNDNESS OF PRIMITIVE PERCEUS OPERATIONS
    ============================================================================ -/

/-- Predicate that a value can be legally duplicated in heap `h`. -/
def ValidDupVal (h : Heap) : Val → Prop
  | .ptr a => ∃ obj, h.cells a = some (.live obj)
  | .reuseTok _ _ => False
  | .scalar _ => True
  | .nullTok => True

/-- `dupVal` on a valid live pointer / scalar / `nullTok` succeeds and preserves
    `ValidState` when `v` is pushed onto `env`. -/
theorem dupVal_preserves_validState {h : Heap} {env : Env} {v : Val}
    (hvalid : ValidState h env) (hvalid_v : ValidDupVal h v) :
    ∃ h', dupVal h v = some h' ∧ ValidState h' (v :: env) := by
  rcases hvalid with ⟨hexact, ⟨rank, hrank⟩, himm⟩
  cases v with
  | scalar n =>
    refine ⟨h, rfl, ⟨?_, ⟨rank, hrank⟩, himm⟩⟩
    refine ⟨hexact.bounded_cells, ?_, ?_, hexact.bounded_heap_ptr, hexact.no_heap_toks, ?_⟩
    · intro a ha; simpa [countValPtr] using hexact.bounded_root_ptr a ha
    · intro a ha; simpa [countValTok] using hexact.bounded_root_tok a ha
    · intro a ha; simpa [countValPtr, countValTok] using hexact.slot_exact a ha
  | nullTok =>
    refine ⟨h, rfl, ⟨?_, ⟨rank, hrank⟩, himm⟩⟩
    refine ⟨hexact.bounded_cells, ?_, ?_, hexact.bounded_heap_ptr, hexact.no_heap_toks, ?_⟩
    · intro a ha; simpa [countValPtr] using hexact.bounded_root_ptr a ha
    · intro a ha; simpa [countValTok] using hexact.bounded_root_tok a ha
    · intro a ha; simpa [countValPtr, countValTok] using hexact.slot_exact a ha
  | reuseTok _ _ => exact False.elim hvalid_v
  | ptr a =>
    rcases hvalid_v with ⟨obj, hcell⟩
    have ha_lt : a < h.nextAddr := hexact.cell_some_lt hcell
    cases himmObj : obj.immortal with
    | true =>
      refine ⟨h, by simp [dupVal, hcell, himmObj], ⟨?_, ⟨rank, hrank⟩, himm⟩⟩
      refine ⟨hexact.bounded_cells, ?_, ?_, hexact.bounded_heap_ptr, hexact.no_heap_toks, ?_⟩
      · intro x hx
        have hne : a ≠ x := by omega
        simp [countValPtr, hne]
        exact hexact.bounded_root_ptr x hx
      · intro x hx
        simpa [countValTok] using hexact.bounded_root_tok x hx
      · intro x hx
        have hslot := hexact.slot_exact x hx
        by_cases hxa : x = a
        · subst hxa
          simp only [hcell, himmObj, ↓reduceIte] at hslot ⊢
          simpa [countValTok] using hslot
        · have hne : a ≠ x := Ne.symm hxa
          simpa [countValPtr, countValTok, hne] using hslot
    | false =>
      let obj' : HeapObj := { obj with rc := obj.rc + 1 }
      let h' := h.setCell a (some (.live obj'))
      refine ⟨h', by simp [dupVal, hcell, himmObj, h', obj'], ⟨?_, ⟨rank, ?_⟩, ?_⟩⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          simp only [h', Heap.setCell_nextAddr] at hx
          have hne : x ≠ a := by omega
          rw [Heap.setCell_ne h hne]
          exact hexact.bounded_cells x hx
        · intro x hx
          simp only [h', Heap.setCell_nextAddr] at hx
          have hne : a ≠ x := by omega
          simp [countValPtr, hne]
          exact hexact.bounded_root_ptr x hx
        · intro x hx
          simp only [h', Heap.setCell_nextAddr] at hx
          simpa [countValTok] using hexact.bounded_root_tok x hx
        · intro x xobj b hxcell hmem
          simp only [h', Heap.setCell_nextAddr]
          by_cases hxa : x = a
          · subst hxa
            simp [h', Heap.setCell] at hxcell
            subst hxcell
            exact hexact.bounded_heap_ptr x obj b hcell hmem
          · simp [h', Heap.setCell, hxa] at hxcell
            exact hexact.bounded_heap_ptr x xobj b hxcell hmem
        · intro x xobj hxcell
          by_cases hxa : x = a
          · subst hxa
            simp [h', Heap.setCell] at hxcell
            subst hxcell
            exact hexact.no_heap_toks x obj hcell
          · simp [h', Heap.setCell, hxa] at hxcell
            exact hexact.no_heap_toks x xobj hxcell
        · intro x hx
          have hslot := hexact.slot_exact x hx
          have hheap_eq : heapPtrRefs h' x = heapPtrRefs h x :=
            heapPtrRefs_setCell_same_fields h ha_lt hcell (obj2 := obj') rfl x
          by_cases hxa : x = a
          · subst hxa
            simp only [hcell, himmObj, Bool.false_eq_true, ↓reduceIte] at hslot
            have hcell' : h'.cells x = some (.live obj') := Heap.setCell_eq h x _
            simp only [hcell', obj', himmObj, Bool.false_eq_true, ↓reduceIte, hheap_eq,
              rootPtrRefs_cons, rootTokRefs_cons, countValPtr, countValTok]
            omega
          · have hne : a ≠ x := Ne.symm hxa
            have hcell' : h'.cells x = h.cells x := Heap.setCell_ne h hxa _
            rw [hcell', hheap_eq]
            simpa [countValPtr, countValTok, hne] using hslot
      · intro x xobj b hxcell hmem
        by_cases hxa : x = a
        · subst hxa
          simp [h', Heap.setCell] at hxcell
          subst hxcell
          exact hrank x obj b hcell hmem
        · simp [h', Heap.setCell, hxa] at hxcell
          exact hrank x xobj b hxcell hmem
      · intro x xobj b bObj hxcell hx_imm hmem hbcell
        have hxcell_orig : h.cells x = some (.live xobj) := by
          by_cases hxa : x = a
          · subst hxa
            simp [h', Heap.setCell] at hxcell
            subst hxcell
            simp [obj', himmObj] at hx_imm
          · simp [h', Heap.setCell, hxa] at hxcell
            exact hxcell
        by_cases hba : b = a
        · subst hba
          simp [h', Heap.setCell] at hbcell
          subst hbcell
          have := himm x xobj b obj hxcell_orig hx_imm hmem hcell
          simp [himmObj] at this
        · simp [h', Heap.setCell, hba] at hbcell
          exact himm x xobj b bObj hxcell_orig hx_imm hmem hbcell

/-- `dupList` preserves `ValidState` and keeps all live cells live with unchanged fields. -/
theorem dupList_preserves_validState {h : Heap} {env : Env} (vs : List Val)
    (hvalid : ValidState h env)
    (hvs : ∀ v, v ∈ vs → ValidDupVal h v) :
    ∃ h', dupList h vs = some h' ∧ ValidState h' (vs ++ env) ∧
      (∀ a obj, h.cells a = some (.live obj) →
        ∃ obj', h'.cells a = some (.live obj') ∧ obj'.fields = obj.fields ∧ obj'.immortal = obj.immortal) := by
  induction vs generalizing h env with
  | nil =>
    refine ⟨h, rfl, hvalid, fun a obj hcell => ⟨obj, hcell, rfl, rfl⟩⟩
  | cons v rest ih =>
    have hv : ValidDupVal h v := hvs v (List.mem_cons_self ..)
    rcases dupVal_preserves_validState hvalid hv with ⟨h1, hdup1, hvalid1⟩
    have hlive_pres : ∀ a obj, h.cells a = some (.live obj) →
        ∃ obj', h1.cells a = some (.live obj') ∧ obj'.fields = obj.fields ∧ obj'.immortal = obj.immortal := by
      intro a obj hcell
      cases v with
      | scalar _ => simp [dupVal] at hdup1; subst hdup1; exact ⟨obj, hcell, rfl, rfl⟩
      | nullTok => simp [dupVal] at hdup1; subst hdup1; exact ⟨obj, hcell, rfl, rfl⟩
      | reuseTok _ _ => exact False.elim hv
      | ptr b =>
        rcases hv with ⟨bobj, hbcell⟩
        simp [dupVal, hbcell] at hdup1
        cases hbimm : bobj.immortal with
        | true =>
          simp [hbimm] at hdup1; subst hdup1; exact ⟨obj, hcell, rfl, rfl⟩
        | false =>
          simp [hbimm] at hdup1; subst hdup1
          by_cases hab : a = b
          · subst hab
            rw [hcell] at hbcell
            injection hbcell with hs
            injection hs with hobj
            subst hobj
            refine ⟨{ obj with rc := obj.rc + 1 }, ?_, rfl, rfl⟩
            simp [Heap.setCell, hbimm]
          · exact ⟨obj, by rw [Heap.setCell_ne h hab, hcell], rfl, rfl⟩
    have hrest_v : ∀ u, u ∈ rest → ValidDupVal h1 u := by
      intro u hu
      have hu0 := hvs u (List.mem_cons_of_mem v hu)
      cases u with
      | ptr a =>
        rcases hu0 with ⟨obj, hcell⟩
        rcases hlive_pres a obj hcell with ⟨obj', hcell', _, _⟩
        exact ⟨obj', hcell'⟩
      | reuseTok _ _ => exact False.elim hu0
      | scalar _ => trivial
      | nullTok => trivial
    rcases ih hvalid1 hrest_v with ⟨h2, hdup2, hvalid2, hpres2⟩
    have hvalid2' : ValidState h2 ((v :: rest) ++ env) := by
      apply validState_of_envCountEq _ _ hvalid2
      · intro a
        simp only [List.cons_append, rootPtrRefs_cons, rootPtrRefs_append]
        omega
      · intro a
        simp only [List.cons_append, rootTokRefs_cons, rootTokRefs_append]
        omega
    refine ⟨h2, by simp [dupList, foldMHeap, hdup1]; exact hdup2, hvalid2', ?_⟩
    intro a obj hcell
    rcases hlive_pres a obj hcell with ⟨obj1, hcell1, hf1, hi1⟩
    rcases hpres2 a obj1 hcell1 with ⟨obj2, hcell2, hf2, hi2⟩
    exact ⟨obj2, hcell2, hf2.trans hf1, hi2.trans hi1⟩

/-- Freeing a unique non-immortal cell `a` (from `.ptr a :: env`) and moving
    its fields into the environment (`obj.fields ++ env`) preserves `ValidState`. -/
theorem unlink_unique_cell_preserves_validState {h : Heap} {env : Env} {a : Nat} {obj : HeapObj}
    (hvalid : ValidState h (.ptr a :: env))
    (hcell : h.cells a = some (.live obj))
    (himm : obj.immortal = false)
    (hrc1 : obj.rc = 1) :
    ValidState (h.setCell a none) (obj.fields ++ env) := by
  rcases hvalid with ⟨hexact, ⟨rank, hrank⟩, himmCl⟩
  have ha_lt : a < h.nextAddr := hexact.cell_some_lt hcell
  have hslot_a := hexact.slot_exact a ha_lt
  simp only [hcell, himm, Bool.false_eq_true, ↓reduceIte, rootPtrRefs_cons, rootTokRefs_cons,
    countValPtr, countValTok] at hslot_a
  have hroot_a : rootPtrRefs env a = 0 := by omega
  have hheap_a : heapPtrRefs h a = 0 := by omega
  have htok_a : rootTokRefs env a = 0 := by omega
  have hnot_self : Val.ptr a ∉ obj.fields := by
    intro hmem
    have := hrank a obj a hcell hmem
    omega
  have hnotoks_fields : NoReuseToks obj.fields := hexact.no_heap_toks a obj hcell
  refine ⟨?_, ⟨rank, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Heap.setCell_nextAddr] at hx
      have hne : x ≠ a := by omega
      rw [Heap.setCell_ne h hne]
      exact hexact.bounded_cells x hx
    · intro x hx
      simp only [Heap.setCell_nextAddr] at hx
      have hne : a ≠ x := by omega
      have hrx : rootPtrRefs env x = 0 := by
        have := hexact.bounded_root_ptr x hx
        simpa [countValPtr, hne] using this
      have hfx : countListPtr x obj.fields = 0 := by
        apply countListPtr_eq_zero_of_not_mem
        intro hmem
        have hlt := hexact.bounded_heap_ptr a obj x hcell hmem
        omega
      simp [hfx, hrx]
    · intro x hx
      simp only [Heap.setCell_nextAddr] at hx
      have htx : rootTokRefs env x = 0 := by
        have := hexact.bounded_root_tok x hx
        simpa [countValTok] using this
      have hftx : countListTok x obj.fields = 0 := countListTok_eq_zero_of_noReuseToks hnotoks_fields x
      simp [hftx, htx]
    · intro x xobj b hxcell hmem
      simp only [Heap.setCell_nextAddr]
      by_cases hxa : x = a
      · subst hxa; simp [Heap.setCell] at hxcell
      · simp [Heap.setCell, hxa] at hxcell
        exact hexact.bounded_heap_ptr x xobj b hxcell hmem
    · intro x xobj hxcell
      by_cases hxa : x = a
      · subst hxa; simp [Heap.setCell] at hxcell
      · simp [Heap.setCell, hxa] at hxcell
        exact hexact.no_heap_toks x xobj hxcell
    · intro x hx
      have hupd := heapPtrRefs_setCell_none h ha_lt x
      have hcf : cellFieldPtrRefs h a x = countListPtr x obj.fields := by
        simp [cellFieldPtrRefs, hcell]
      rw [hcf] at hupd
      have hftx : countListTok x obj.fields = 0 := countListTok_eq_zero_of_noReuseToks hnotoks_fields x
      by_cases hxa : x = a
      · subst hxa
        rw [Heap.setCell_eq]
        have hfx0 : countListPtr x obj.fields = 0 := countListPtr_eq_zero_of_not_mem hnot_self
        have hheap1 : heapPtrRefs (h.setCell x none) x = 0 := by omega
        simp only [rootPtrRefs_append, rootTokRefs_append, hfx0, hftx]
        omega
      · have hne : a ≠ x := Ne.symm hxa
        rw [Heap.setCell_ne h hxa]
        have hslot := hexact.slot_exact x hx
        have hroot_rel : rootPtrRefs (obj.fields ++ env) x + heapPtrRefs (h.setCell a none) x =
            rootPtrRefs (.ptr a :: env) x + heapPtrRefs h x := by
          simp only [rootPtrRefs_append, rootPtrRefs_cons, countValPtr, hne, ite_false]
          omega
        have htok_rel : rootTokRefs (obj.fields ++ env) x = rootTokRefs (.ptr a :: env) x := by
          simp only [rootTokRefs_append, rootTokRefs_cons, countValTok, hftx, Nat.zero_add]
        rw [hroot_rel, htok_rel]
        exact hslot
  · intro x xobj b hxcell hmem
    by_cases hxa : x = a
    · subst hxa; simp [Heap.setCell] at hxcell
    · simp [Heap.setCell, hxa] at hxcell
      exact hrank x xobj b hxcell hmem
  · intro x xobj b bObj hxcell hx_imm hmem hbcell
    by_cases hxa : x = a
    · subst hxa; simp [Heap.setCell] at hxcell
    · by_cases hba : b = a
      · subst hba; simp [Heap.setCell] at hbcell
      · simp [Heap.setCell, hxa] at hxcell
        simp [Heap.setCell, hba] at hbcell
        exact himmCl x xobj b bObj hxcell hx_imm hmem hbcell

/-- Converting a unique non-immortal cell `a` (from `.ptr a :: env`) into a
    linear reusable slot `reusable obj.sizeClass` owned by `.reuseTok a obj.sizeClass`
    while moving `obj.fields` into `env` preserves `ValidState`. -/
theorem recycle_unique_cell_preserves_validState {h : Heap} {env : Env} {a : Nat} {obj : HeapObj}
    (hvalid : ValidState h (.ptr a :: env))
    (hcell : h.cells a = some (.live obj))
    (himm : obj.immortal = false)
    (hrc1 : obj.rc = 1) :
    ValidState (h.setCell a (some (.reusable obj.sizeClass)))
      (.reuseTok a obj.sizeClass :: (obj.fields ++ env)) := by
  rcases hvalid with ⟨hexact, ⟨rank, hrank⟩, himmCl⟩
  have ha_lt : a < h.nextAddr := hexact.cell_some_lt hcell
  have hslot_a := hexact.slot_exact a ha_lt
  simp only [hcell, himm, Bool.false_eq_true, ↓reduceIte, rootPtrRefs_cons, rootTokRefs_cons,
    countValPtr, countValTok] at hslot_a
  have hroot_a : rootPtrRefs env a = 0 := by omega
  have hheap_a : heapPtrRefs h a = 0 := by omega
  have htok_a : rootTokRefs env a = 0 := by omega
  have hnot_self : Val.ptr a ∉ obj.fields := by
    intro hmem
    have := hrank a obj a hcell hmem
    omega
  have hnotoks_fields : NoReuseToks obj.fields := hexact.no_heap_toks a obj hcell
  refine ⟨?_, ⟨rank, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Heap.setCell_nextAddr] at hx
      have hne : x ≠ a := by omega
      rw [Heap.setCell_ne h hne]
      exact hexact.bounded_cells x hx
    · intro x hx
      simp only [Heap.setCell_nextAddr] at hx
      have hne : a ≠ x := by omega
      have hrx : rootPtrRefs env x = 0 := by
        have := hexact.bounded_root_ptr x hx
        simpa [countValPtr, hne] using this
      have hfx : countListPtr x obj.fields = 0 := by
        apply countListPtr_eq_zero_of_not_mem
        intro hmem
        have hlt := hexact.bounded_heap_ptr a obj x hcell hmem
        omega
      simp [countValPtr, hfx, hrx]
    · intro x hx
      simp only [Heap.setCell_nextAddr] at hx
      have hne : a ≠ x := by omega
      have htx : rootTokRefs env x = 0 := by
        have := hexact.bounded_root_tok x hx
        simpa [countValTok] using this
      have hftx : countListTok x obj.fields = 0 := countListTok_eq_zero_of_noReuseToks hnotoks_fields x
      simp [countValTok, hne, hftx, htx]
    · intro x xobj b hxcell hmem
      simp only [Heap.setCell_nextAddr]
      by_cases hxa : x = a
      · subst hxa; simp [Heap.setCell] at hxcell
      · simp [Heap.setCell, hxa] at hxcell
        exact hexact.bounded_heap_ptr x xobj b hxcell hmem
    · intro x xobj hxcell
      by_cases hxa : x = a
      · subst hxa; simp [Heap.setCell] at hxcell
      · simp [Heap.setCell, hxa] at hxcell
        exact hexact.no_heap_toks x xobj hxcell
    · intro x hx
      have hupd := heapPtrRefs_setCell_reusable h ha_lt obj.sizeClass x
      have hcf : cellFieldPtrRefs h a x = countListPtr x obj.fields := by
        simp [cellFieldPtrRefs, hcell]
      rw [hcf] at hupd
      have hftx : countListTok x obj.fields = 0 := countListTok_eq_zero_of_noReuseToks hnotoks_fields x
      by_cases hxa : x = a
      · subst hxa
        rw [Heap.setCell_eq]
        have hfx0 : countListPtr x obj.fields = 0 := countListPtr_eq_zero_of_not_mem hnot_self
        have hheap1 : heapPtrRefs (h.setCell x (some (.reusable obj.sizeClass))) x = 0 := by omega
        simp only [rootPtrRefs_cons, rootPtrRefs_append, rootTokRefs_cons, rootTokRefs_append,
          countValPtr, countValTok, ite_true, hfx0, hftx]
        omega
      · have hne : a ≠ x := Ne.symm hxa
        rw [Heap.setCell_ne h hxa]
        have hslot := hexact.slot_exact x hx
        have hroot_rel : rootPtrRefs (.reuseTok a obj.sizeClass :: (obj.fields ++ env)) x +
            heapPtrRefs (h.setCell a (some (.reusable obj.sizeClass))) x =
            rootPtrRefs (.ptr a :: env) x + heapPtrRefs h x := by
          simp only [rootPtrRefs_cons, rootPtrRefs_append, countValPtr, hne, ite_false]
          omega
        have htok_rel : rootTokRefs (.reuseTok a obj.sizeClass :: (obj.fields ++ env)) x =
            rootTokRefs (.ptr a :: env) x := by
          simp only [rootTokRefs_cons, rootTokRefs_append, countValTok, hne, ite_false, hftx]
          omega
        rw [hroot_rel, htok_rel]
        exact hslot
  · intro x xobj b hxcell hmem
    by_cases hxa : x = a
    · subst hxa; simp [Heap.setCell] at hxcell
    · simp [Heap.setCell, hxa] at hxcell
      exact hrank x xobj b hxcell hmem
  · intro x xobj b bObj hxcell hx_imm hmem hbcell
    by_cases hxa : x = a
    · subst hxa; simp [Heap.setCell] at hxcell
    · by_cases hba : b = a
      · subst hba; simp [Heap.setCell] at hbcell
      · simp [Heap.setCell, hxa] at hxcell
        simp [Heap.setCell, hba] at hbcell
        exact himmCl x xobj b bObj hxcell hx_imm hmem hbcell

/-- Base case (`fuel = 0`): non-recursive `dropVal` (scalars, `nullTok`, `reuseTok`,
    immortal objects, and shared objects with `rc > 1`) preserves `ValidState`. -/
theorem dropVal_zero_preserves_validState {h h' : Heap} {env : Env} {v : Val}
    (hvalid : ValidState h (v :: env)) (hdrop : dropVal 0 h v = some h') :
    ValidState h' env := by
  rcases hvalid with ⟨hexact, ⟨rank, hrank⟩, himmCl⟩
  cases v with
  | scalar _ =>
    simp [dropVal] at hdrop; subst hdrop
    refine ⟨⟨hexact.bounded_cells, ?_, ?_, hexact.bounded_heap_ptr, hexact.no_heap_toks, ?_⟩, ⟨rank, hrank⟩, himmCl⟩
    · intro a ha; simpa [countValPtr] using hexact.bounded_root_ptr a ha
    · intro a ha; simpa [countValTok] using hexact.bounded_root_tok a ha
    · intro a ha; simpa [countValPtr, countValTok] using hexact.slot_exact a ha
  | nullTok =>
    simp [dropVal] at hdrop; subst hdrop
    refine ⟨⟨hexact.bounded_cells, ?_, ?_, hexact.bounded_heap_ptr, hexact.no_heap_toks, ?_⟩, ⟨rank, hrank⟩, himmCl⟩
    · intro a ha; simpa [countValPtr] using hexact.bounded_root_ptr a ha
    · intro a ha; simpa [countValTok] using hexact.bounded_root_tok a ha
    · intro a ha; simpa [countValPtr, countValTok] using hexact.slot_exact a ha
  | reuseTok a sc =>
    simp only [dropVal] at hdrop
    cases hcell : h.cells a with
    | none => simp [hcell] at hdrop
    | some slot =>
      cases slot with
      | live _ => simp [hcell] at hdrop
      | reusable sc' =>
        simp [hcell] at hdrop; subst hdrop
        have ha_lt : a < h.nextAddr := hexact.cell_some_lt hcell
        have hslot_a := hexact.slot_exact a ha_lt
        simp only [hcell, rootPtrRefs_cons, rootTokRefs_cons, countValPtr, countValTok, ite_true] at hslot_a
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨rank, ?_⟩, ?_⟩
        · intro x hx
          simp only [Heap.setCell_nextAddr] at hx
          have hne : x ≠ a := by omega
          rw [Heap.setCell_ne h hne]; exact hexact.bounded_cells x hx
        · intro x hx
          simp only [Heap.setCell_nextAddr] at hx
          simpa [countValPtr] using hexact.bounded_root_ptr x hx
        · intro x hx
          simp only [Heap.setCell_nextAddr] at hx
          have hne : a ≠ x := by omega
          simpa [countValTok, hne] using hexact.bounded_root_tok x hx
        · intro x xobj b hxcell hmem
          simp only [Heap.setCell_nextAddr]
          by_cases hxa : x = a
          · subst hxa; simp [Heap.setCell] at hxcell
          · simp [Heap.setCell, hxa] at hxcell; exact hexact.bounded_heap_ptr x xobj b hxcell hmem
        · intro x xobj hxcell
          by_cases hxa : x = a
          · subst hxa; simp [Heap.setCell] at hxcell
          · simp [Heap.setCell, hxa] at hxcell; exact hexact.no_heap_toks x xobj hxcell
        · intro x hx
          have hupd := heapPtrRefs_setCell_none h ha_lt x
          have hcf : cellFieldPtrRefs h a x = 0 := by simp [cellFieldPtrRefs, hcell]
          rw [hcf] at hupd
          have hheap_eq : heapPtrRefs (h.setCell a none) x = heapPtrRefs h x := by omega
          by_cases hxa : x = a
          · subst hxa
            rw [Heap.setCell_eq, hheap_eq]
            omega
          · have hne : a ≠ x := Ne.symm hxa
            rw [Heap.setCell_ne h hxa, hheap_eq]
            have hslot := hexact.slot_exact x hx
            simpa [countValPtr, countValTok, hne] using hslot
        · intro x xobj b hxcell hmem
          by_cases hxa : x = a
          · subst hxa; simp [Heap.setCell] at hxcell
          · simp [Heap.setCell, hxa] at hxcell; exact hrank x xobj b hxcell hmem
        · intro x xobj b bObj hxcell hx_imm hmem hbcell
          by_cases hxa : x = a
          · subst hxa; simp [Heap.setCell] at hxcell
          · by_cases hba : b = a
            · subst hba; simp [Heap.setCell] at hbcell
            · simp [Heap.setCell, hxa] at hxcell
              simp [Heap.setCell, hba] at hbcell
              exact himmCl x xobj b bObj hxcell hx_imm hmem hbcell
  | ptr a =>
    simp only [dropVal] at hdrop
    cases hcell : h.cells a with
    | none => simp [hcell] at hdrop
    | some slot =>
      cases slot with
      | reusable _ => simp [hcell] at hdrop
      | live obj =>
        simp only [hcell] at hdrop
        have ha_lt : a < h.nextAddr := hexact.cell_some_lt hcell
        cases himmObj : obj.immortal with
        | true =>
          simp [himmObj] at hdrop; subst hdrop
          refine ⟨⟨hexact.bounded_cells, ?_, ?_, hexact.bounded_heap_ptr, hexact.no_heap_toks, ?_⟩, ⟨rank, hrank⟩, himmCl⟩
          · intro x hx
            have hne : a ≠ x := by omega
            simpa [countValPtr, hne] using hexact.bounded_root_ptr x hx
          · intro x hx; simpa [countValTok] using hexact.bounded_root_tok x hx
          · intro x hx
            have hslot := hexact.slot_exact x hx
            by_cases hxa : x = a
            · subst hxa; simp only [hcell, himmObj, ↓reduceIte] at hslot ⊢
              simpa [countValTok] using hslot
            · have hne : a ≠ x := Ne.symm hxa
              simpa [countValPtr, countValTok, hne] using hslot
        | false =>
          simp only [himmObj, Bool.false_eq_true, ↓reduceIte] at hdrop
          by_cases hgt : obj.rc > 1
          · simp only [hgt, ↓reduceIte, Option.some.injEq] at hdrop
            subst hdrop
            let obj' : HeapObj := { obj with rc := obj.rc - 1, immortal := false }
            refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨rank, ?_⟩, ?_⟩
            · intro x hx
              simp only [Heap.setCell_nextAddr] at hx
              have hne : x ≠ a := by omega
              rw [Heap.setCell_ne h hne]; exact hexact.bounded_cells x hx
            · intro x hx
              simp only [Heap.setCell_nextAddr] at hx
              have hne : a ≠ x := by omega
              simpa [countValPtr, hne] using hexact.bounded_root_ptr x hx
            · intro x hx
              simp only [Heap.setCell_nextAddr] at hx
              simpa [countValTok] using hexact.bounded_root_tok x hx
            · intro x xobj b hxcell hmem
              simp only [Heap.setCell_nextAddr]
              by_cases hxa : x = a
              · subst hxa; simp [Heap.setCell] at hxcell; subst hxcell
                exact hexact.bounded_heap_ptr x obj b hcell hmem
              · simp [Heap.setCell, hxa] at hxcell
                exact hexact.bounded_heap_ptr x xobj b hxcell hmem
            · intro x xobj hxcell
              by_cases hxa : x = a
              · subst hxa; simp [Heap.setCell] at hxcell; subst hxcell
                exact hexact.no_heap_toks x obj hcell
              · simp [Heap.setCell, hxa] at hxcell
                exact hexact.no_heap_toks x xobj hxcell
            · intro x hx
              have hheap_eq : heapPtrRefs (h.setCell a (some (.live obj'))) x = heapPtrRefs h x :=
                heapPtrRefs_setCell_same_fields h ha_lt hcell (obj2 := obj') rfl x
              by_cases hxa : x = a
              · subst hxa
                have hslot := hexact.slot_exact x hx
                simp only [hcell, himmObj, Bool.false_eq_true, ↓reduceIte, rootPtrRefs_cons,
                  rootTokRefs_cons, countValPtr, countValTok] at hslot
                rw [Heap.setCell_eq]
                change if obj'.immortal then rootTokRefs env x = 0 else
                  1 ≤ obj'.rc ∧ obj'.rc = rootPtrRefs env x + heapPtrRefs (h.setCell x (some (.live obj'))) x ∧ rootTokRefs env x = 0
                rw [hheap_eq]
                simp only [obj', Bool.false_eq_true, ↓reduceIte]
                omega
              · have hne : a ≠ x := Ne.symm hxa
                rw [Heap.setCell_ne h hxa]
                have hslot := hexact.slot_exact x hx
                change match h.cells x with
                  | some (.live o) => if o.immortal then rootTokRefs env x = 0 else
                      1 ≤ o.rc ∧ o.rc = rootPtrRefs env x + heapPtrRefs (h.setCell a (some (.live obj'))) x ∧ rootTokRefs env x = 0
                  | some (.reusable _) => rootPtrRefs env x + heapPtrRefs (h.setCell a (some (.live obj'))) x = 0 ∧ rootTokRefs env x = 1
                  | none => rootPtrRefs env x + heapPtrRefs (h.setCell a (some (.live obj'))) x = 0 ∧ rootTokRefs env x = 0
                rw [hheap_eq]
                simpa [countValPtr, countValTok, hne] using hslot
            · intro x xobj b hxcell hmem
              by_cases hxa : x = a
              · subst hxa; simp [Heap.setCell] at hxcell; subst hxcell
                exact hrank x obj b hcell hmem
              · simp [Heap.setCell, hxa] at hxcell; exact hrank x xobj b hxcell hmem
            · intro x xobj b bObj hxcell hx_imm hmem hbcell
              have hxcell0 : h.cells x = some (.live xobj) := by
                by_cases hxa : x = a
                · subst hxa; simp [Heap.setCell] at hxcell; subst hxcell
                  simp at hx_imm
                · simp [Heap.setCell, hxa] at hxcell; exact hxcell
              by_cases hba : b = a
              · subst hba; simp [Heap.setCell] at hbcell; subst hbcell
                have := himmCl x xobj b obj hxcell0 hx_imm hmem hcell
                simp [himmObj] at this
              · simp [Heap.setCell, hba] at hbcell
                exact himmCl x xobj b bObj hxcell0 hx_imm hmem hbcell
          · simp [hgt] at hdrop

/-- `dropVal` preserves `ValidState` for arbitrary recursion depth `fuel`. -/
theorem dropVal_preserves_validState (fuel : Nat) :
    ∀ {h h' : Heap} {env : Env} {v : Val},
      ValidState h (v :: env) →
      dropVal fuel h v = some h' →
      ValidState h' env := by
  induction fuel with
  | zero => exact dropVal_zero_preserves_validState
  | succ fuel' ih =>
    intro h h' env v hvalid hdrop
    have hfold : ∀ (vs : List Val) (h0 h1 : Heap) (e0 : Env),
        ValidState h0 (vs ++ e0) →
        foldMHeap (dropVal fuel') h0 vs = some h1 →
        ValidState h1 e0 := by
      intro vs
      induction vs with
      | nil =>
        intro h0 h1 e0 hv hf
        simp [foldMHeap] at hf; subst hf; exact hv
      | cons u us ih_us =>
        intro h0 h1 e0 hv hf
        simp only [foldMHeap] at hf
        cases hu : dropVal fuel' h0 u with
        | none => simp [hu] at hf
        | some hm =>
          simp only [hu] at hf
          exact ih_us hm h1 e0 (ih hv hu) hf
    cases v with
    | scalar _ => exact dropVal_zero_preserves_validState hvalid hdrop
    | nullTok => exact dropVal_zero_preserves_validState hvalid hdrop
    | reuseTok a sc => exact dropVal_zero_preserves_validState hvalid hdrop
    | ptr a =>
      simp only [dropVal] at hdrop
      cases hcell : h.cells a with
      | none => simp [hcell] at hdrop
      | some slot =>
        cases slot with
        | reusable _ => simp [hcell] at hdrop
        | live obj =>
          simp only [hcell] at hdrop
          cases himmObj : obj.immortal with
          | true =>
            exact dropVal_zero_preserves_validState hvalid
              (by simp [dropVal, hcell, himmObj]; simpa [himmObj] using hdrop)
          | false =>
            simp only [himmObj, Bool.false_eq_true, ↓reduceIte] at hdrop
            by_cases hgt : obj.rc > 1
            · exact dropVal_zero_preserves_validState hvalid
                (by simp [dropVal, hcell, himmObj, hgt]; simpa [hgt] using hdrop)
            · simp only [hgt, ↓reduceIte] at hdrop
              by_cases hrc1 : obj.rc == 1
              · simp only [hrc1, ↓reduceIte] at hdrop
                have hrc1_eq : obj.rc = 1 := by simpa using hrc1
                have hunlink := unlink_unique_cell_preserves_validState hvalid hcell himmObj hrc1_eq
                exact hfold obj.fields (h.setCell a none) h' env hunlink hdrop
              · simp [hrc1] at hdrop

/-- `dropList` preserves `ValidState` whenever it succeeds. -/
theorem dropList_preserves_validState (fuel : Nat) (vs : List Val) :
    ∀ {h h' : Heap} {env : Env},
      ValidState h (vs ++ env) →
      dropList fuel h vs = some h' →
      ValidState h' env := by
  induction vs with
  | nil =>
    intro h h' env hv hf
    simp [dropList, foldMHeap] at hf; subst hf; exact hv
  | cons v rest ih =>
    intro h h' env hv hf
    simp only [dropList, foldMHeap] at hf
    cases hd : dropVal fuel h v with
    | none => simp [hd] at hf
    | some hm =>
      simp only [hd] at hf
      exact ih (dropVal_preserves_validState fuel hv hd) hf

/-- `dropReuseTok` preserves `ValidState` whenever it succeeds. -/
theorem dropReuseTok_preserves_validState {h h' : Heap} {env : Env} {tok : Val}
    (hvalid : ValidState h (tok :: env))
    (hdrop : dropReuseTok h tok = some h') :
    ValidState h' env := by
  cases tok with
  | nullTok =>
    simp [dropReuseTok] at hdrop; subst hdrop
    exact dropVal_zero_preserves_validState hvalid rfl
  | reuseTok a sc =>
    exact dropVal_zero_preserves_validState hvalid (by simpa [dropReuseTok, dropVal] using hdrop)
  | scalar _ => simp [dropReuseTok] at hdrop
  | ptr _ => simp [dropReuseTok] at hdrop

/-- **`allocReuse` Preservation Theorem**:
    Both the in-place reuse path (`tok = .reuseTok a sc` with matching size class)
    and the fresh-allocation fallback path (`tok = .nullTok`) preserve `ValidState`
    (exact refcounts, acyclicity via fresh topological rank `maxRank + 1`, and
    immortal closure). -/
theorem allocReuse_preserves_validState {h h' : Heap} {env : Env} {tok : Val}
    {targetTag : CtorTag} {targetSc : SizeClass} {newFields : List Val} {a' : Nat}
    (hvalid : ValidState h (tok :: (newFields ++ env)))
    (hnotoks : NoReuseToks newFields)
    (halloc : allocReuse h tok targetTag targetSc newFields = some (h', a')) :
    ValidState h' (.ptr a' :: env) := by
  rcases hvalid with ⟨hexact, ⟨rank, hrank⟩, himmCl⟩
  cases tok with
  | scalar _ => simp [allocReuse] at halloc
  | ptr _ => simp [allocReuse] at halloc
  | nullTok =>
    simp only [allocReuse, Option.some.injEq, Prod.mk.injEq] at halloc
    rcases halloc with ⟨hh', ha'⟩
    subst hh'; subst ha'
    let obj : HeapObj :=
      { tag := targetTag, sizeClass := targetSc, fields := newFields, rc := 1, immortal := false }
    let maxR := maxRange h.nextAddr rank
    let rank' : Nat → Nat := fun x => if x = h.nextAddr then maxR + 1 else rank x
    have hnew_lt : ∀ b, Val.ptr b ∈ newFields → b < h.nextAddr := by
      intro b hmem
      cases Nat.lt_or_ge b h.nextAddr with
      | inl hlt => exact hlt
      | inr hge =>
        have h0 := hexact.bounded_root_ptr b hge
        have hpos : 0 < countListPtr b newFields := (countListPtr_pos_iff_mem b newFields).mpr hmem
        simp only [rootPtrRefs_cons, rootPtrRefs_append, countValPtr] at h0
        omega
    have hnot_self : Val.ptr h.nextAddr ∉ newFields := fun hmem => by
      have := hnew_lt h.nextAddr hmem; omega
    have hheap_a0 : heapPtrRefs h h.nextAddr = 0 := by
      unfold heapPtrRefs
      apply sumRange_zero
      intro b _
      unfold cellFieldPtrRefs
      cases hbc : h.cells b with
      | none => rfl
      | some sl =>
        cases sl with
        | reusable _ => rfl
        | live bobj =>
          apply countListPtr_eq_zero_of_not_mem
          intro hmem
          have := hexact.bounded_heap_ptr b bobj h.nextAddr hbc hmem
          omega
    refine ⟨?_, ⟨rank', ?_⟩, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp only [Heap.allocCell_nextAddr] at hx
        have hne : x ≠ h.nextAddr := by omega
        rw [Heap.allocCell_ne h hne]
        exact hexact.bounded_cells x (by omega)
      · intro x hx
        simp only [Heap.allocCell_nextAddr] at hx
        have hne : h.nextAddr ≠ x := by omega
        have h0 := hexact.bounded_root_ptr x (by omega)
        simp only [rootPtrRefs_cons, rootPtrRefs_append, countValPtr] at h0
        simp only [rootPtrRefs_cons, countValPtr, hne, ite_false]
        omega
      · intro x hx
        simp only [Heap.allocCell_nextAddr] at hx
        have h0 := hexact.bounded_root_tok x (by omega)
        simp only [rootTokRefs_cons, rootTokRefs_append, countValTok] at h0
        simp only [rootTokRefs_cons, countValTok]
        omega
      · intro x xobj b hxcell hmem
        simp only [Heap.allocCell_nextAddr]
        by_cases hxa : x = h.nextAddr
        · subst hxa
          rw [Heap.allocCell_eq] at hxcell
          injection hxcell with hs; injection hs with hobj; subst hobj
          have hlt := hnew_lt b hmem
          omega
        · rw [Heap.allocCell_ne h hxa] at hxcell
          have hlt := hexact.bounded_heap_ptr x xobj b hxcell hmem
          omega
      · intro x xobj hxcell
        by_cases hxa : x = h.nextAddr
        · subst hxa
          rw [Heap.allocCell_eq] at hxcell
          injection hxcell with hs; injection hs with hobj; subst hobj
          exact hnotoks
        · rw [Heap.allocCell_ne h hxa] at hxcell
          exact hexact.no_heap_toks x xobj hxcell
      · intro x hx
        have hheap1 := heapPtrRefs_allocCell_live h obj x
        have hftx : countListTok x newFields = 0 := countListTok_eq_zero_of_noReuseToks hnotoks x
        by_cases hxa : x = h.nextAddr
        · subst hxa
          rw [Heap.allocCell_eq]
          change if obj.immortal then rootTokRefs (.ptr h.nextAddr :: env) h.nextAddr = 0 else
            1 ≤ obj.rc ∧ obj.rc = rootPtrRefs (.ptr h.nextAddr :: env) h.nextAddr +
              heapPtrRefs (h.allocCell (.live obj)) h.nextAddr ∧
              rootTokRefs (.ptr h.nextAddr :: env) h.nextAddr = 0
          rw [hheap1]
          have hfx0 : countListPtr h.nextAddr newFields = 0 := countListPtr_eq_zero_of_not_mem hnot_self
          have hrx0 : rootPtrRefs env h.nextAddr = 0 := by
            have := hexact.bounded_root_ptr h.nextAddr (Nat.le_refl _)
            simp only [rootPtrRefs_cons, rootPtrRefs_append, countValPtr] at this
            omega
          have htx0 : rootTokRefs env h.nextAddr = 0 := by
            have := hexact.bounded_root_tok h.nextAddr (Nat.le_refl _)
            simp only [rootTokRefs_cons, rootTokRefs_append, countValTok] at this
            omega
          simp only [obj, Bool.false_eq_true, ↓reduceIte, rootPtrRefs_cons, rootTokRefs_cons,
            countValPtr, countValTok, hheap_a0, hfx0]
          omega
        · have hlt : x < h.nextAddr := by simp only [Heap.allocCell_nextAddr] at hx; omega
          have hne : h.nextAddr ≠ x := Ne.symm hxa
          rw [Heap.allocCell_ne h hxa]
          have hslot := hexact.slot_exact x hlt
          change match h.cells x with
            | some (.live o) => if o.immortal then rootTokRefs (.ptr h.nextAddr :: env) x = 0 else
                1 ≤ o.rc ∧ o.rc = rootPtrRefs (.ptr h.nextAddr :: env) x + heapPtrRefs (h.allocCell (.live obj)) x ∧
                  rootTokRefs (.ptr h.nextAddr :: env) x = 0
            | some (.reusable _) => rootPtrRefs (.ptr h.nextAddr :: env) x + heapPtrRefs (h.allocCell (.live obj)) x = 0 ∧
                rootTokRefs (.ptr h.nextAddr :: env) x = 1
            | none => rootPtrRefs (.ptr h.nextAddr :: env) x + heapPtrRefs (h.allocCell (.live obj)) x = 0 ∧
                rootTokRefs (.ptr h.nextAddr :: env) x = 0
          have hroot_rel : rootPtrRefs (.ptr h.nextAddr :: env) x + heapPtrRefs (h.allocCell (.live obj)) x =
              rootPtrRefs (.nullTok :: (newFields ++ env)) x + heapPtrRefs h x := by
            rw [hheap1]
            simp only [rootPtrRefs_cons, rootPtrRefs_append, countValPtr, hne, ite_false, obj]
            omega
          have htok_rel : rootTokRefs (.ptr h.nextAddr :: env) x =
              rootTokRefs (.nullTok :: (newFields ++ env)) x := by
            simp only [rootTokRefs_cons, rootTokRefs_append, countValTok, hftx]
            omega
          rw [hroot_rel, htok_rel]
          exact hslot
    · intro x xobj b hxcell hmem
      by_cases hxa : x = h.nextAddr
      · subst hxa
        rw [Heap.allocCell_eq] at hxcell
        injection hxcell with hs; injection hs with hobj; subst hobj
        have hlt := hnew_lt b hmem
        have hba : b ≠ h.nextAddr := Nat.ne_of_lt hlt
        simp only [rank', hba, ite_false, ite_true]
        have hle := le_maxRange rank hlt
        omega
      · rw [Heap.allocCell_ne h hxa] at hxcell
        have hlt := hexact.bounded_heap_ptr x xobj b hxcell hmem
        have hba : b ≠ h.nextAddr := Nat.ne_of_lt hlt
        simp only [rank', hba, hxa, ite_false]
        exact hrank x xobj b hxcell hmem
    · intro x xobj b bObj hxcell hx_imm hmem hbcell
      by_cases hxa : x = h.nextAddr
      · subst hxa
        rw [Heap.allocCell_eq] at hxcell
        injection hxcell with hs; injection hs with hobj; subst hobj
        simp at hx_imm
      · rw [Heap.allocCell_ne h hxa] at hxcell
        have hlt := hexact.bounded_heap_ptr x xobj b hxcell hmem
        have hba : b ≠ h.nextAddr := Nat.ne_of_lt hlt
        rw [Heap.allocCell_ne h hba] at hbcell
        exact himmCl x xobj b bObj hxcell hx_imm hmem hbcell
  | reuseTok a sc =>
    simp only [allocReuse] at halloc
    cases hsc : (sc == targetSc) with
    | false => simp [hsc] at halloc
    | true =>
      simp only [hsc, ↓reduceIte] at halloc
      cases hcell : h.cells a with
      | none => simp [hcell] at halloc
      | some slot =>
        cases slot with
        | live _ => simp [hcell] at halloc
        | reusable sc' =>
          simp only [hcell] at halloc
          cases hsc' : (sc' == targetSc) with
          | false => simp [hsc'] at halloc
          | true =>
            simp only [hsc', ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at halloc
            rcases halloc with ⟨hh', ha'⟩
            subst hh'; subst ha'
            have ha_lt : a < h.nextAddr := hexact.cell_some_lt hcell
            have hslot_a := hexact.slot_exact a ha_lt
            simp only [hcell, rootPtrRefs_cons, rootPtrRefs_append, rootTokRefs_cons,
              rootTokRefs_append, countValPtr, countValTok, ite_true] at hslot_a
            have hheap_a0 : heapPtrRefs h a = 0 := by omega
            have hfx_a0 : countListPtr a newFields = 0 := by omega
            have hrx_a0 : rootPtrRefs env a = 0 := by omega
            have htx_a0 : rootTokRefs env a = 0 := by omega
            have hnew_lt : ∀ b, Val.ptr b ∈ newFields → b < h.nextAddr := by
              intro b hmem
              cases Nat.lt_or_ge b h.nextAddr with
              | inl hlt => exact hlt
              | inr hge =>
                have h0 := hexact.bounded_root_ptr b hge
                have hpos : 0 < countListPtr b newFields := (countListPtr_pos_iff_mem b newFields).mpr hmem
                simp only [rootPtrRefs_cons, rootPtrRefs_append, countValPtr] at h0
                omega
            have hnew_ne_a : ∀ b, Val.ptr b ∈ newFields → b ≠ a := by
              intro b hmem hba
              subst hba
              have hpos : 0 < countListPtr b newFields := (countListPtr_pos_iff_mem b newFields).mpr hmem
              omega
            have hno_heap_to_a : ∀ x xobj, h.cells x = some (.live xobj) → Val.ptr a ∉ xobj.fields := by
              intro x xobj hxcell hmem
              have hx_lt : x < h.nextAddr := hexact.cell_some_lt hxcell
              have hle := sumRange_le_of_point (f := fun b => cellFieldPtrRefs h b a) hx_lt
              have hcf : cellFieldPtrRefs h x a = countListPtr a xobj.fields := by
                simp [cellFieldPtrRefs, hxcell]
              have hpos : 0 < countListPtr a xobj.fields := (countListPtr_pos_iff_mem a xobj.fields).mpr hmem
              unfold heapPtrRefs at hheap_a0
              omega
            let obj : HeapObj :=
              { tag := targetTag, sizeClass := targetSc, fields := newFields, rc := 1, immortal := false }
            let maxR := maxRange h.nextAddr rank
            let rank' : Nat → Nat := fun x => if x = a then maxR + 1 else rank x
            refine ⟨?_, ⟨rank', ?_⟩, ?_⟩
            · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro x hx
                simp only [Heap.setCell_nextAddr] at hx
                have hne : x ≠ a := by omega
                rw [Heap.setCell_ne h hne]
                exact hexact.bounded_cells x hx
              · intro x hx
                simp only [Heap.setCell_nextAddr] at hx
                have hne : a ≠ x := by omega
                have h0 := hexact.bounded_root_ptr x hx
                simp only [rootPtrRefs_cons, rootPtrRefs_append, countValPtr] at h0
                simp only [rootPtrRefs_cons, countValPtr, hne, ite_false]
                omega
              · intro x hx
                simp only [Heap.setCell_nextAddr] at hx
                have hne : a ≠ x := by omega
                have h0 := hexact.bounded_root_tok x hx
                simp only [rootTokRefs_cons, rootTokRefs_append, countValTok, hne, ite_false] at h0
                simp only [rootTokRefs_cons, countValTok]
                omega
              · intro x xobj b hxcell hmem
                simp only [Heap.setCell_nextAddr]
                by_cases hxa : x = a
                · subst hxa
                  rw [Heap.setCell_eq] at hxcell
                  injection hxcell with hs; injection hs with hobj; subst hobj
                  exact hnew_lt b hmem
                · rw [Heap.setCell_ne h hxa] at hxcell
                  exact hexact.bounded_heap_ptr x xobj b hxcell hmem
              · intro x xobj hxcell
                by_cases hxa : x = a
                · subst hxa
                  rw [Heap.setCell_eq] at hxcell
                  injection hxcell with hs; injection hs with hobj; subst hobj
                  exact hnotoks
                · rw [Heap.setCell_ne h hxa] at hxcell
                  exact hexact.no_heap_toks x xobj hxcell
              · intro x hx
                have hupd := heapPtrRefs_setCell_live h ha_lt obj x
                have hcf : cellFieldPtrRefs h a x = 0 := by simp [cellFieldPtrRefs, hcell]
                rw [hcf] at hupd
                have hftx : countListTok x newFields = 0 := countListTok_eq_zero_of_noReuseToks hnotoks x
                by_cases hxa : x = a
                · subst hxa
                  rw [Heap.setCell_eq]
                  change if obj.immortal then rootTokRefs (.ptr x :: env) x = 0 else
                    1 ≤ obj.rc ∧ obj.rc = rootPtrRefs (.ptr x :: env) x +
                      heapPtrRefs (h.setCell x (some (.live obj))) x ∧
                      rootTokRefs (.ptr x :: env) x = 0
                  have hheap1 : heapPtrRefs (h.setCell x (some (.live obj))) x = 0 := by
                    simp only [obj, hfx_a0, hheap_a0] at hupd; omega
                  rw [hheap1]
                  simp only [obj, Bool.false_eq_true, ↓reduceIte, rootPtrRefs_cons, rootTokRefs_cons,
                    countValPtr, countValTok]
                  omega
                · have hne : a ≠ x := Ne.symm hxa
                  rw [Heap.setCell_ne h hxa]
                  have hslot := hexact.slot_exact x hx
                  change match h.cells x with
                    | some (.live o) => if o.immortal then rootTokRefs (.ptr a :: env) x = 0 else
                        1 ≤ o.rc ∧ o.rc = rootPtrRefs (.ptr a :: env) x + heapPtrRefs (h.setCell a (some (.live obj))) x ∧
                          rootTokRefs (.ptr a :: env) x = 0
                    | some (.reusable _) => rootPtrRefs (.ptr a :: env) x + heapPtrRefs (h.setCell a (some (.live obj))) x = 0 ∧
                        rootTokRefs (.ptr a :: env) x = 1
                    | none => rootPtrRefs (.ptr a :: env) x + heapPtrRefs (h.setCell a (some (.live obj))) x = 0 ∧
                        rootTokRefs (.ptr a :: env) x = 0
                  have hroot_rel : rootPtrRefs (.ptr a :: env) x + heapPtrRefs (h.setCell a (some (.live obj))) x =
                      rootPtrRefs (.reuseTok a sc :: (newFields ++ env)) x + heapPtrRefs h x := by
                    simp only [rootPtrRefs_cons, rootPtrRefs_append, countValPtr, hne, ite_false, obj] at hupd ⊢
                    omega
                  have htok_rel : rootTokRefs (.ptr a :: env) x =
                      rootTokRefs (.reuseTok a sc :: (newFields ++ env)) x := by
                    simp only [rootTokRefs_cons, rootTokRefs_append, countValTok, hne, ite_false, hftx]
                    omega
                  rw [hroot_rel, htok_rel]
                  exact hslot
            · intro x xobj b hxcell hmem
              by_cases hxa : x = a
              · subst hxa
                rw [Heap.setCell_eq] at hxcell
                injection hxcell with hs; injection hs with hobj; subst hobj
                have hlt := hnew_lt b hmem
                have hba := hnew_ne_a b hmem
                simp only [rank', hba, ite_false, ite_true]
                have hle := le_maxRange rank hlt
                omega
              · rw [Heap.setCell_ne h hxa] at hxcell
                have hba : b ≠ a := fun heq => by subst heq; exact hno_heap_to_a x xobj hxcell hmem
                simp only [rank', hba, hxa, ite_false]
                exact hrank x xobj b hxcell hmem
            · intro x xobj b bObj hxcell hx_imm hmem hbcell
              by_cases hxa : x = a
              · subst hxa
                rw [Heap.setCell_eq] at hxcell
                injection hxcell with hs; injection hs with hobj; subst hobj
                simp at hx_imm
              · rw [Heap.setCell_ne h hxa] at hxcell
                have hba : b ≠ a := fun heq => by subst heq; exact hno_heap_to_a x xobj hxcell hmem
                rw [Heap.setCell_ne h hba] at hbcell
                exact himmCl x xobj b bObj hxcell hx_imm hmem hbcell

/-! ============================================================================
    SECTION 6: PERCEUS DROP SPECIALIZATION & CONSTRUCTOR-TAG MATCH REUSE
    ============================================================================ -/

/-- Partition constructor fields into `(usedFields, deadFields)` according to a
    static liveness bitmask `usedMask` for the matched arm body. -/
def partitionByMask : List Bool → List Val → List Val × List Val
  | [], _ => ([], [])
  | _, [] => ([], [])
  | true :: ms, v :: vs =>
    let p := partitionByMask ms vs
    (v :: p.1, p.2)
  | false :: ms, v :: vs =>
    let p := partitionByMask ms vs
    (p.1, v :: p.2)

theorem partitionByMask_countListPtr (a : Nat) :
    ∀ (ms : List Bool) (vs : List Val),
      ms.length = vs.length →
      countListPtr a (partitionByMask ms vs).1 + countListPtr a (partitionByMask ms vs).2 =
        countListPtr a vs
  | [], [], _ => rfl
  | true :: ms, v :: vs, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have ih := partitionByMask_countListPtr a ms vs hlen
    simp only [partitionByMask, countListPtr]
    omega
  | false :: ms, v :: vs, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have ih := partitionByMask_countListPtr a ms vs hlen
    simp only [partitionByMask, countListPtr]
    omega
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

theorem partitionByMask_countListTok (a : Nat) :
    ∀ (ms : List Bool) (vs : List Val),
      ms.length = vs.length →
      countListTok a (partitionByMask ms vs).1 + countListTok a (partitionByMask ms vs).2 =
        countListTok a vs
  | [], [], _ => rfl
  | true :: ms, v :: vs, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have ih := partitionByMask_countListTok a ms vs hlen
    simp only [partitionByMask, countListTok]
    omega
  | false :: ms, v :: vs, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have ih := partitionByMask_countListTok a ms vs hlen
    simp only [partitionByMask, countListTok]
    omega
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

theorem partitionByMask_mem_fst :
    ∀ (ms : List Bool) (vs : List Val) (v : Val),
      v ∈ (partitionByMask ms vs).1 → v ∈ vs
  | [], _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | true :: ms, u :: vs, v, h => by
    simp only [partitionByMask, List.mem_cons] at h ⊢
    cases h with
    | inl heq => left; exact heq
    | inr hmem => right; exact partitionByMask_mem_fst ms vs v hmem
  | false :: ms, u :: vs, v, h => by
    simp only [partitionByMask] at h
    exact List.mem_cons_of_mem u (partitionByMask_mem_fst ms vs v h)

theorem partitionByMask_mem_snd :
    ∀ (ms : List Bool) (vs : List Val) (v : Val),
      v ∈ (partitionByMask ms vs).2 → v ∈ vs
  | [], _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | true :: ms, u :: vs, v, h => by
    simp only [partitionByMask] at h
    exact List.mem_cons_of_mem u (partitionByMask_mem_snd ms vs v h)
  | false :: ms, u :: vs, v, h => by
    simp only [partitionByMask, List.mem_cons] at h ⊢
    cases h with
    | inl heq => left; exact heq
    | inr hmem => right; exact partitionByMask_mem_snd ms vs v hmem

/-- **Perceus Drop-Specialized Constructor-Tag Match** (`dropSpecMatch`):
    Given an owned scrutinee `.ptr a` matched against constructor `expectedTag`
    with field-liveness mask `usedMask` and reuse flag `wantReuse`:
    - **Unique fast path (`!obj.immortal && obj.rc == 1`)**:
      Transfers ownership of `usedFields` directly with ZERO `dup`s, drops only
      `deadFields`, and either recycles cell `a` into `.reusable obj.sizeClass`
      (emitting `Val.reuseTok a obj.sizeClass`) or frees cell `a` (emitting `Val.nullTok`).
    - **Shared / immortal slow path (`obj.immortal || obj.rc > 1`)**:
      Duplicates only `usedFields`, decrements `a`'s refcount (no-op if immortal),
      and emits `Val.nullTok`. -/
def dropSpecMatch (fuel : Nat) (h : Heap) (a : Nat)
    (expectedTag : CtorTag) (usedMask : List Bool) (wantReuse : Bool) :
    Option (Heap × Val × List Val) :=
  match h.cells a with
  | some (.live obj) =>
    if obj.tag == expectedTag && usedMask.length == obj.fields.length then
      let p := partitionByMask usedMask obj.fields
      let usedFields := p.1
      let deadFields := p.2
      if !obj.immortal && obj.rc == 1 then
        let h1 := if wantReuse then h.setCell a (some (.reusable obj.sizeClass))
                  else h.setCell a none
        let tok := if wantReuse then Val.reuseTok a obj.sizeClass else Val.nullTok
        match dropList fuel h1 deadFields with
        | some h2 => some (h2, tok, usedFields)
        | none => none
      else
        match dupList h usedFields with
        | some h1 =>
          match dropVal 0 h1 (.ptr a) with
          | some h2 => some (h2, Val.nullTok, usedFields)
          | none => none
        | none => none
    else
      none
  | _ => none

/-- Unspecialized (naive) Perceus constructor-tag match: duplicates all used fields
    unconditionally and then invokes generic `dropVal (fuel + 1)` on the scrutinee. -/
def naiveMatch (fuel : Nat) (h : Heap) (a : Nat)
    (expectedTag : CtorTag) (usedMask : List Bool) :
    Option (Heap × List Val) :=
  match h.cells a with
  | some (.live obj) =>
    if obj.tag == expectedTag && usedMask.length == obj.fields.length then
      let usedFields := (partitionByMask usedMask obj.fields).1
      match dupList h usedFields with
      | some h1 =>
        match dropVal (fuel + 1) h1 (.ptr a) with
        | some h2 => some (h2, usedFields)
        | none => none
      | none => none
    else
      none
  | _ => none

/-- Helper: every field of a live object in a `ValidState` heap is a valid `dupVal` target. -/
theorem field_validDupVal_of_validState {h : Heap} {env : Env} {a : Nat} {obj : HeapObj}
    (hvalid : ValidState h env)
    (hcell : h.cells a = some (.live obj)) :
    ∀ v, v ∈ obj.fields → ValidDupVal h v := by
  intro v hv
  cases v with
  | scalar _ => trivial
  | nullTok => trivial
  | reuseTok b sc =>
    exact False.elim (hvalid.exactRc.no_heap_toks a obj hcell b sc hv)
  | ptr b =>
    have ha_lt : a < h.nextAddr := hvalid.exactRc.cell_some_lt hcell
    have hb_lt : b < h.nextAddr := hvalid.exactRc.bounded_heap_ptr a obj b hcell hv
    have hpos : 0 < countListPtr b obj.fields := (countListPtr_pos_iff_mem b obj.fields).mpr hv
    have hle : cellFieldPtrRefs h a b ≤ heapPtrRefs h b := sumRange_le_of_point (f := fun x => cellFieldPtrRefs h x b) ha_lt
    have hcf : cellFieldPtrRefs h a b = countListPtr b obj.fields := by simp [cellFieldPtrRefs, hcell]
    have hslot := hvalid.exactRc.slot_exact b hb_lt
    cases hbc : h.cells b with
    | none =>
      simp only [hbc] at hslot
      omega
    | some sl =>
      cases sl with
      | reusable _ =>
        simp only [hbc] at hslot
        omega
      | live bobj =>
        exact ⟨bobj, hbc⟩

/-- **Drop Specialization Exact-Refcount Preservation Theorem**:
    `dropSpecMatch` preserves `ValidState` (exact refcounts, acyclicity, and
    immortal closure) on BOTH the unique fast path (with or without reuse token)
    and the shared / immortal slow path! -/
theorem dropSpecMatch_preserves_validState {fuel : Nat} {h h' : Heap} {env : Env}
    {a : Nat} {expectedTag : CtorTag} {usedMask : List Bool} {wantReuse : Bool}
    {tok : Val} {usedFields : List Val}
    (hvalid : ValidState h (.ptr a :: env))
    (hmatch : dropSpecMatch fuel h a expectedTag usedMask wantReuse = some (h', tok, usedFields)) :
    ValidState h' (tok :: (usedFields ++ env)) := by
  simp only [dropSpecMatch] at hmatch
  cases hcell : h.cells a with
  | none => simp [hcell] at hmatch
  | some slot =>
    cases slot with
    | reusable _ => simp [hcell] at hmatch
    | live obj =>
      simp only [hcell] at hmatch
      cases hguard : (obj.tag == expectedTag && usedMask.length == obj.fields.length) with
      | false => simp [hguard] at hmatch
      | true =>
        simp only [hguard, ↓reduceIte] at hmatch
        have hlen : usedMask.length = obj.fields.length := by
          cases ht : (obj.tag == expectedTag) <;> simp [ht] at hguard
          exact hguard
        cases huniq : (!obj.immortal && obj.rc == 1) with
        | true =>
          simp only [huniq, ↓reduceIte] at hmatch
          have himm : obj.immortal = false := by
            cases hi : obj.immortal <;> simp [hi] at huniq; rfl
          have hrc1 : obj.rc = 1 := by
            simp [himm] at huniq
            exact huniq
          cases wantReuse with
          | true =>
            simp only [↓reduceIte] at hmatch
            cases hdrop : dropList fuel (h.setCell a (some (.reusable obj.sizeClass)))
                (partitionByMask usedMask obj.fields).2 with
            | none => simp [hdrop] at hmatch
            | some h2 =>
              simp only [hdrop, Option.some.injEq, Prod.mk.injEq] at hmatch
              rcases hmatch with ⟨hh', htok, hused⟩
              subst hh'; subst htok; subst hused
              have hrec := recycle_unique_cell_preserves_validState hvalid hcell himm hrc1
              -- Reorder environment to `deadFields ++ (tok :: (usedFields ++ env))`
              have hreord : ValidState (h.setCell a (some (.reusable obj.sizeClass)))
                  ((partitionByMask usedMask obj.fields).2 ++
                    (.reuseTok a obj.sizeClass :: ((partitionByMask usedMask obj.fields).1 ++ env))) := by
                apply validState_of_envCountEq _ _ hrec
                · intro x
                  have hp := partitionByMask_countListPtr x usedMask obj.fields hlen
                  simp only [rootPtrRefs_cons, rootPtrRefs_append, countValPtr]
                  omega
                · intro x
                  have ht := partitionByMask_countListTok x usedMask obj.fields hlen
                  simp only [rootTokRefs_cons, rootTokRefs_append, countValTok]
                  omega
              exact dropList_preserves_validState fuel _ hreord hdrop
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hmatch
            cases hdrop : dropList fuel (h.setCell a none)
                (partitionByMask usedMask obj.fields).2 with
            | none => simp [hdrop] at hmatch
            | some h2 =>
              simp only [hdrop, Option.some.injEq, Prod.mk.injEq] at hmatch
              rcases hmatch with ⟨hh', htok, hused⟩
              subst hh'; subst htok; subst hused
              have hunlink := unlink_unique_cell_preserves_validState hvalid hcell himm hrc1
              have hreord : ValidState (h.setCell a none)
                  ((partitionByMask usedMask obj.fields).2 ++
                    (.nullTok :: ((partitionByMask usedMask obj.fields).1 ++ env))) := by
                apply validState_of_envCountEq _ _ hunlink
                · intro x
                  have hp := partitionByMask_countListPtr x usedMask obj.fields hlen
                  simp only [rootPtrRefs_cons, rootPtrRefs_append, countValPtr]
                  omega
                · intro x
                  have ht := partitionByMask_countListTok x usedMask obj.fields hlen
                  simp only [rootTokRefs_cons, rootTokRefs_append, countValTok]
                  omega
              exact dropList_preserves_validState fuel _ hreord hdrop
        | false =>
          simp only [huniq, Bool.false_eq_true, ↓reduceIte] at hmatch
          cases hdup : dupList h (partitionByMask usedMask obj.fields).1 with
          | none => simp [hdup] at hmatch
          | some h1 =>
            simp only [hdup] at hmatch
            cases hdrop : dropVal 0 h1 (.ptr a) with
            | none => simp [hdrop] at hmatch
            | some h2 =>
              simp only [hdrop, Option.some.injEq, Prod.mk.injEq] at hmatch
              rcases hmatch with ⟨hh', htok, hused⟩
              subst hh'; subst htok; subst hused
              have hused_dup : ∀ v, v ∈ (partitionByMask usedMask obj.fields).1 → ValidDupVal h v := by
                intro v hv
                exact field_validDupVal_of_validState hvalid hcell v
                  (partitionByMask_mem_fst usedMask obj.fields v hv)
              rcases dupList_preserves_validState (partitionByMask usedMask obj.fields).1 hvalid hused_dup with
                ⟨h1', hdup', hvalid1, _⟩
              rw [hdup] at hdup'
              injection hdup' with hh1; subst hh1
              -- Reorder `usedFields ++ (.ptr a :: env)` to `.ptr a :: (usedFields ++ env)`
              have hreord1 : ValidState h1 (.ptr a :: ((partitionByMask usedMask obj.fields).1 ++ env)) := by
                apply validState_of_envCountEq _ _ hvalid1
                · intro x
                  simp only [rootPtrRefs_append, rootPtrRefs_cons]
                  omega
                · intro x
                  simp only [rootTokRefs_append, rootTokRefs_cons]
                  omega
              have hvalid2 := dropVal_zero_preserves_validState hreord1 hdrop
              -- Adding `Val.nullTok` to env preserves all ptr/tok counts
              apply validState_of_envCountEq _ _ hvalid2
              · intro x; simp [countValPtr]
              · intro x; simp [countValTok]

/-- On a unique non-immortal scrutinee with `wantReuse = true`, `dropSpecMatch`
    emits a live `Val.reuseTok a obj.sizeClass` without advancing `nextAddr`. -/
theorem dropSpecMatch_unique_emits_reuseTok {fuel : Nat} {h h' : Heap} {a : Nat}
    {obj : HeapObj} {expectedTag : CtorTag} {usedMask : List Bool}
    {tok : Val} {usedFields : List Val}
    (hcell : h.cells a = some (.live obj))
    (himm : obj.immortal = false)
    (hrc1 : obj.rc = 1)
    (hmatch : dropSpecMatch fuel h a expectedTag usedMask true = some (h', tok, usedFields)) :
    tok = Val.reuseTok a obj.sizeClass ∧ h'.nextAddr = h.nextAddr := by
  have hdrop_nextAddr : ∀ (f : Nat) (vs : List Val) (h0 h1 : Heap),
      dropList f h0 vs = some h1 → h1.nextAddr = h0.nextAddr := by
    have hdropVal_nextAddr : ∀ (f : Nat) (h0 h1 : Heap) (v : Val),
        dropVal f h0 v = some h1 → h1.nextAddr = h0.nextAddr := by
      intro f
      induction f with
      | zero =>
        intro h0 h1 v hd
        cases v with
        | scalar _ => simp [dropVal] at hd; subst hd; rfl
        | nullTok => simp [dropVal] at hd; subst hd; rfl
        | reuseTok b _ =>
          simp only [dropVal] at hd
          cases hc : h0.cells b with
          | none => simp [hc] at hd
          | some sl =>
            cases sl with
            | live _ => simp [hc] at hd
            | reusable _ => simp [hc] at hd; subst hd; rfl
        | ptr b =>
          simp only [dropVal] at hd
          cases hc : h0.cells b with
          | none => simp [hc] at hd
          | some sl =>
            cases sl with
            | reusable _ => simp [hc] at hd
            | live o =>
              simp only [hc] at hd
              cases hi : o.immortal with
              | true => simp [hi] at hd; subst hd; rfl
              | false =>
                simp only [hi, Bool.false_eq_true, ↓reduceIte] at hd
                by_cases hgt : o.rc > 1
                · simp [hgt] at hd; subst hd; rfl
                · simp [hgt] at hd
      | succ f' ih =>
        intro h0 h1 v hd
        have hfold_na : ∀ (ws : List Val) (ha hb : Heap),
            foldMHeap (dropVal f') ha ws = some hb → hb.nextAddr = ha.nextAddr := by
          intro ws
          induction ws with
          | nil => intro ha hb hf; simp [foldMHeap] at hf; subst hf; rfl
          | cons w ws ihw =>
            intro ha hb hf
            simp only [foldMHeap] at hf
            cases hw : dropVal f' ha w with
            | none => simp [hw] at hf
            | some hm =>
              simp only [hw] at hf
              exact (ihw hm hb hf).trans (ih ha hm w hw)
        cases v with
        | scalar _ => simp [dropVal] at hd; subst hd; rfl
        | nullTok => simp [dropVal] at hd; subst hd; rfl
        | reuseTok b _ =>
          simp only [dropVal] at hd
          cases hc : h0.cells b with
          | none => simp [hc] at hd
          | some sl =>
            cases sl with
            | live _ => simp [hc] at hd
            | reusable _ => simp [hc] at hd; subst hd; rfl
        | ptr b =>
          simp only [dropVal] at hd
          cases hc : h0.cells b with
          | none => simp [hc] at hd
          | some sl =>
            cases sl with
            | reusable _ => simp [hc] at hd
            | live o =>
              simp only [hc] at hd
              cases hi : o.immortal with
              | true => simp [hi] at hd; subst hd; rfl
              | false =>
                simp only [hi, Bool.false_eq_true, ↓reduceIte] at hd
                by_cases hgt : o.rc > 1
                · simp [hgt] at hd; subst hd; rfl
                · simp only [hgt, ↓reduceIte] at hd
                  by_cases h1eq : o.rc == 1
                  · simp only [h1eq, ↓reduceIte] at hd
                    exact (hfold_na o.fields (h0.setCell b none) h1 hd)
                  · simp [h1eq] at hd
    intro f vs
    induction vs with
    | nil => intro h0 h1 hd; simp [dropList, foldMHeap] at hd; subst hd; rfl
    | cons w ws ih =>
      intro h0 h1 hd
      simp only [dropList, foldMHeap] at hd
      cases hw : dropVal f h0 w with
      | none => simp [hw] at hd
      | some hm =>
        simp only [hw] at hd
        exact (ih hm h1 hd).trans (hdropVal_nextAddr f h0 hm w hw)
  simp only [dropSpecMatch, hcell, himm, hrc1, Bool.not_false, beq_self_eq_true,
    Bool.and_self, ↓reduceIte] at hmatch
  cases hguard : (obj.tag == expectedTag && usedMask.length == obj.fields.length) with
  | false => simp [hguard] at hmatch
  | true =>
    simp only [hguard, ↓reduceIte] at hmatch
    cases hdrop : dropList fuel (h.setCell a (some (.reusable obj.sizeClass)))
        (partitionByMask usedMask obj.fields).2 with
    | none => simp [hdrop] at hmatch
    | some h2 =>
      simp only [hdrop, Option.some.injEq, Prod.mk.injEq] at hmatch
      rcases hmatch with ⟨hh', htok, _⟩
      subst hh'; subst htok
      exact ⟨rfl, hdrop_nextAddr fuel _ (h.setCell a (some (.reusable obj.sizeClass))) h2 hdrop⟩

/-- On any shared (`rc > 1`) or immortal (`immortal = true`) scrutinee,
    `dropSpecMatch` ALWAYS emits `Val.nullTok` (never unsafely recycles). -/
theorem dropSpecMatch_shared_or_immortal_emits_nullTok {fuel : Nat} {h h' : Heap} {a : Nat}
    {obj : HeapObj} {expectedTag : CtorTag} {usedMask : List Bool} {wantReuse : Bool}
    {tok : Val} {usedFields : List Val}
    (hcell : h.cells a = some (.live obj))
    (hnot_uniq : obj.immortal = true ∨ obj.rc ≠ 1)
    (hmatch : dropSpecMatch fuel h a expectedTag usedMask wantReuse = some (h', tok, usedFields)) :
    tok = Val.nullTok := by
  have hcond : (!obj.immortal && obj.rc == 1) = false := by
    cases hnot_uniq with
    | inl hi => simp [hi]
    | inr hne =>
      have hbeq : (obj.rc == 1) = false := beq_false_of_ne hne
      simp [hbeq]
  simp only [dropSpecMatch, hcell, hcond, Bool.false_eq_true, ↓reduceIte] at hmatch
  cases hguard : (obj.tag == expectedTag && usedMask.length == obj.fields.length) with
  | false => simp [hguard] at hmatch
  | true =>
    simp only [hguard, ↓reduceIte] at hmatch
    cases hdup : dupList h (partitionByMask usedMask obj.fields).1 with
    | none => simp [hdup] at hmatch
    | some h1 =>
      simp only [hdup] at hmatch
      cases hdrop : dropVal 0 h1 (.ptr a) with
      | none => simp [hdrop] at hmatch
      | some h2 =>
        simp only [hdrop, Option.some.injEq, Prod.mk.injEq] at hmatch
        exact hmatch.2.1.symm

/-- **Exact Equivalence on Shared / Immortal Path**:
    On any shared (`obj.rc > 1`) or immortal (`obj.immortal = true`) scrutinee,
    `dropSpecMatch` (with `wantReuse = false`) produces the exact same heap and
    extracted fields as `naiveMatch`! -/
theorem dropSpecMatch_equiv_naiveMatch_shared_or_immortal {fuel : Nat} {h h_spec : Heap}
    {a : Nat} {obj : HeapObj} {expectedTag : CtorTag} {usedMask : List Bool}
    {tok : Val} {usedFields : List Val}
    (hcell : h.cells a = some (.live obj))
    (hshared : obj.immortal = true ∨ obj.rc > 1)
    (hspec : dropSpecMatch fuel h a expectedTag usedMask false = some (h_spec, tok, usedFields)) :
    naiveMatch fuel h a expectedTag usedMask = some (h_spec, usedFields) ∧ tok = Val.nullTok := by
  have hnot_uniq : obj.immortal = true ∨ obj.rc ≠ 1 := by
    cases hshared with
    | inl hi => left; exact hi
    | inr hgt => right; omega
  have hcond : (!obj.immortal && obj.rc == 1) = false := by
    cases hnot_uniq with
    | inl hi => simp [hi]
    | inr hne => simp [beq_false_of_ne hne]
  simp only [dropSpecMatch, hcell, hcond, Bool.false_eq_true, ↓reduceIte] at hspec
  simp only [naiveMatch, hcell]
  cases hguard : (obj.tag == expectedTag && usedMask.length == obj.fields.length) with
  | false => simp [hguard] at hspec
  | true =>
    simp only [hguard, ↓reduceIte] at hspec ⊢
    cases hdup : dupList h (partitionByMask usedMask obj.fields).1 with
    | none => simp [hdup] at hspec
    | some h1 =>
      simp only [hdup] at hspec ⊢
      cases hdrop0 : dropVal 0 h1 (.ptr a) with
      | none => simp [hdrop0] at hspec
      | some h2 =>
        simp only [hdrop0, Option.some.injEq, Prod.mk.injEq] at hspec
        rcases hspec with ⟨hh, htok, hused⟩
        subst hh; subst htok; subst hused
        -- Since `dropVal 0 h1 (.ptr a) = some h2`, it took the immortal or `rc > 1` branch,
        -- so `dropVal (fuel + 1) h1 (.ptr a) = some h2` identically!
        have hdrop_succ : dropVal (fuel + 1) h1 (.ptr a) = some h2 := by
          simp only [dropVal] at hdrop0 ⊢
          cases hc1 : h1.cells a with
          | none => simp [hc1] at hdrop0
          | some sl =>
            cases sl with
            | reusable _ => simp [hc1] at hdrop0
            | live o1 =>
              simp only [hc1] at hdrop0 ⊢
              cases hi1 : o1.immortal with
              | true => simpa [hi1] using hdrop0
              | false =>
                simp only [hi1, Bool.false_eq_true, ↓reduceIte] at hdrop0 ⊢
                by_cases hgt1 : o1.rc > 1
                · simpa [hgt1] using hdrop0
                · simp [hgt1] at hdrop0
        simp [hdrop_succ]

/-- **Dup-Drop Cancellation Lemma**:
    Duplicating any valid value `v` (whose refcount is already ≥ 1) and immediately
    dropping it restores the exact original heap (`HeapEq`) for any `fuel`! -/
theorem dupVal_dropVal_cancel {fuel : Nat} {h h1 : Heap} {env : Env} {v : Val}
    (hvalid : ValidState h (v :: env))
    (hdup : dupVal h v = some h1) :
    ∃ h2, dropVal fuel h1 v = some h2 ∧ HeapEq h2 h := by
  cases v with
  | scalar _ =>
    simp [dupVal] at hdup; subst hdup
    exact ⟨h, by simp [dropVal], HeapEq.refl h⟩
  | nullTok =>
    simp [dupVal] at hdup; subst hdup
    exact ⟨h, by simp [dropVal], HeapEq.refl h⟩
  | reuseTok _ _ => simp [dupVal] at hdup
  | ptr a =>
    simp only [dupVal] at hdup
    cases hcell : h.cells a with
    | none => simp [hcell] at hdup
    | some sl =>
      cases sl with
      | reusable _ => simp [hcell] at hdup
      | live obj =>
        simp only [hcell] at hdup
        cases himm : obj.immortal with
        | true =>
          simp [himm] at hdup; subst hdup
          exact ⟨h, by simp [dropVal, hcell, himm], HeapEq.refl h⟩
        | false =>
          simp only [himm, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdup
          subst hdup
          have ha_lt : a < h.nextAddr := hvalid.exactRc.cell_some_lt hcell
          have hslot := hvalid.exactRc.slot_exact a ha_lt
          simp only [hcell, himm, Bool.false_eq_true, ↓reduceIte] at hslot
          have hrc_ge1 : 1 ≤ obj.rc := hslot.1
          have hgt : obj.rc + 1 > 1 := by omega
          let obj_inc : HeapObj := { obj with rc := obj.rc + 1 }
          let obj_dec : HeapObj := { obj_inc with rc := obj_inc.rc - 1 }
          have hobj_eq : obj_dec = obj := by
            cases obj
            simp only [obj_dec, obj_inc]
            congr 1
          refine ⟨(h.setCell a (some (.live obj_inc))).setCell a (some (.live obj_dec)), ?_, ?_⟩
          · simp [dropVal, Heap.setCell_eq, obj_inc, himm, hgt, obj_dec]
          · rw [hobj_eq]
            have h1eq := Heap.setCell_same h a (some (.live obj_inc)) (some (.live obj))
            have h2eq : HeapEq (h.setCell a (some (.live obj))) h := by
              rw [← hcell]
              exact Heap.setCell_self h a
            exact h1eq.trans h2eq

/-- **Exact Equivalence of `dropSpecMatch` and `naiveMatch` on Unique All-Fields-Used Path**:
    When `obj.immortal = false`, `obj.rc = 1`, and all fields are used
    (`usedMask = List.replicate obj.fields.length true`), `dropSpecMatch` executes
    ZERO `dup`s and ZERO field `drop`s, and its resulting heap is extensionally
    identical (`HeapEq`) to `naiveMatch`! -/
theorem partitionByMask_allTrue (vs : List Val) :
    partitionByMask (List.replicate vs.length true) vs = (vs, []) := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp [List.replicate, partitionByMask, ih]

theorem dupVal_congr {h1 h2 h1' : Heap} {v : Val} (heq : HeapEq h1 h2)
    (hdup : dupVal h1 v = some h1') :
    ∃ h2', dupVal h2 v = some h2' ∧ HeapEq h1' h2' := by
  cases v with
  | scalar _ => simp [dupVal] at hdup; subst hdup; exact ⟨h2, rfl, heq⟩
  | nullTok => simp [dupVal] at hdup; subst hdup; exact ⟨h2, rfl, heq⟩
  | reuseTok _ _ => simp [dupVal] at hdup
  | ptr a =>
    simp only [dupVal] at hdup ⊢
    rw [← heq.2 a]
    cases hc : h1.cells a with
    | none => simp [hc] at hdup
    | some sl =>
      cases sl with
      | reusable _ => simp [hc] at hdup
      | live obj =>
        simp only [hc] at hdup ⊢
        cases hi : obj.immortal with
        | true => simp [hi] at hdup; subst hdup; exact ⟨h2, rfl, heq⟩
        | false =>
          simp only [hi, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdup ⊢
          subst hdup
          exact ⟨h2.setCell a (some (.live { obj with rc := obj.rc + 1, immortal := false })), rfl,
            Heap.setCell_congr heq a _⟩

theorem dropVal_congr (fuel : Nat) :
    ∀ {h1 h2 h1' : Heap} {v : Val}, HeapEq h1 h2 →
      dropVal fuel h1 v = some h1' →
      ∃ h2', dropVal fuel h2 v = some h2' ∧ HeapEq h1' h2' := by
  induction fuel with
  | zero =>
    intro h1 h2 h1' v heq hd
    cases v with
    | scalar _ => simp [dropVal] at hd; subst hd; exact ⟨h2, rfl, heq⟩
    | nullTok => simp [dropVal] at hd; subst hd; exact ⟨h2, rfl, heq⟩
    | reuseTok a _ =>
      simp only [dropVal] at hd ⊢
      rw [← heq.2 a]
      cases hc : h1.cells a with
      | none => simp [hc] at hd
      | some sl =>
        cases sl with
        | live _ => simp [hc] at hd
        | reusable _ =>
          simp only [hc, Option.some.injEq] at hd ⊢
          subst hd
          exact ⟨h2.setCell a none, rfl, Heap.setCell_congr heq a none⟩
    | ptr a =>
      simp only [dropVal] at hd ⊢
      rw [← heq.2 a]
      cases hc : h1.cells a with
      | none => simp [hc] at hd
      | some sl =>
        cases sl with
        | reusable _ => simp [hc] at hd
        | live obj =>
          simp only [hc] at hd ⊢
          cases hi : obj.immortal with
          | true => simp [hi] at hd; subst hd; exact ⟨h2, rfl, heq⟩
          | false =>
            simp only [hi, Bool.false_eq_true, ↓reduceIte] at hd ⊢
            by_cases hgt : obj.rc > 1
            · simp only [hgt, ↓reduceIte, Option.some.injEq] at hd ⊢
              subst hd
              exact ⟨h2.setCell a (some (.live { obj with rc := obj.rc - 1, immortal := false })), rfl,
                Heap.setCell_congr heq a _⟩
            · simp [hgt] at hd
  | succ fuel' ih =>
    intro h1 h2 h1' v heq hd
    have hfold_congr : ∀ (ws : List Val) (ha hb ha' : Heap),
        HeapEq ha hb → foldMHeap (dropVal fuel') ha ws = some ha' →
        ∃ hb', foldMHeap (dropVal fuel') hb ws = some hb' ∧ HeapEq ha' hb' := by
      intro ws
      induction ws with
      | nil =>
        intro ha hb ha' hq hf
        simp [foldMHeap] at hf; subst hf; exact ⟨hb, rfl, hq⟩
      | cons w ws ihw =>
        intro ha hb ha' hq hf
        simp only [foldMHeap] at hf ⊢
        cases hw : dropVal fuel' ha w with
        | none => simp [hw] at hf
        | some hm1 =>
          simp only [hw] at hf
          rcases ih hq hw with ⟨hm2, hw2, hqm⟩
          simp only [hw2]
          exact ihw hm1 hm2 ha' hqm hf
    cases v with
    | scalar _ => simp [dropVal] at hd; subst hd; exact ⟨h2, rfl, heq⟩
    | nullTok => simp [dropVal] at hd; subst hd; exact ⟨h2, rfl, heq⟩
    | reuseTok a _ =>
      simp only [dropVal] at hd ⊢
      rw [← heq.2 a]
      cases hc : h1.cells a with
      | none => simp [hc] at hd
      | some sl =>
        cases sl with
        | live _ => simp [hc] at hd
        | reusable _ =>
          simp only [hc, Option.some.injEq] at hd ⊢
          subst hd
          exact ⟨h2.setCell a none, rfl, Heap.setCell_congr heq a none⟩
    | ptr a =>
      simp only [dropVal] at hd ⊢
      rw [← heq.2 a]
      cases hc : h1.cells a with
      | none => simp [hc] at hd
      | some sl =>
        cases sl with
        | reusable _ => simp [hc] at hd
        | live obj =>
          simp only [hc] at hd ⊢
          cases hi : obj.immortal with
          | true => simp [hi] at hd; subst hd; exact ⟨h2, rfl, heq⟩
          | false =>
            simp only [hi, Bool.false_eq_true, ↓reduceIte] at hd ⊢
            by_cases hgt : obj.rc > 1
            · simp only [hgt, ↓reduceIte, Option.some.injEq] at hd ⊢
              subst hd
              exact ⟨h2.setCell a (some (.live { obj with rc := obj.rc - 1, immortal := false })), rfl,
                Heap.setCell_congr heq a _⟩
            · simp only [hgt, ↓reduceIte] at hd ⊢
              by_cases h1eq : obj.rc == 1
              · simp only [h1eq, ↓reduceIte] at hd ⊢
                exact hfold_congr obj.fields (h1.setCell a none) (h2.setCell a none) h1'
                  (Heap.setCell_congr heq a none) hd
              · simp [h1eq] at hd

/-- `dupVal` commutes with `dupVal` on any two values! -/
theorem dupVal_comm {h h1 h2 : Heap} {u v : Val}
    (hu : dupVal h u = some h1) (hv : dupVal h1 v = some h2) :
    ∃ h1' h2', dupVal h v = some h1' ∧ dupVal h1' u = some h2' ∧ HeapEq h2 h2' := by
  cases u with
  | scalar _ => simp [dupVal] at hu; subst hu; exact ⟨h2, h2, hv, rfl, HeapEq.refl h2⟩
  | nullTok => simp [dupVal] at hu; subst hu; exact ⟨h2, h2, hv, rfl, HeapEq.refl h2⟩
  | reuseTok _ _ => simp [dupVal] at hu
  | ptr a =>
    cases v with
    | scalar _ => simp [dupVal] at hv; subst hv; exact ⟨h, h1, rfl, hu, HeapEq.refl h1⟩
    | nullTok => simp [dupVal] at hv; subst hv; exact ⟨h, h1, rfl, hu, HeapEq.refl h1⟩
    | reuseTok _ _ => simp [dupVal] at hv
    | ptr b =>
      simp only [dupVal] at hu
      cases hca : h.cells a with
      | none => simp [hca] at hu
      | some sla =>
        cases sla with
        | reusable _ => simp [hca] at hu
        | live obja =>
          simp only [hca] at hu
          cases hia : obja.immortal with
          | true =>
            simp [hia] at hu; subst hu
            simp only [dupVal] at hv
            cases hcb : h.cells b with
            | none => simp [hcb] at hv
            | some slb =>
              cases slb with
              | reusable _ => simp [hcb] at hv
              | live objb =>
                simp only [hcb] at hv
                cases hib : objb.immortal with
                | true =>
                  simp [hib] at hv; subst hv
                  exact ⟨h, h, by simp [dupVal, hcb, hib], by simp [dupVal, hca, hia], HeapEq.refl h⟩
                | false =>
                  simp only [hib, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hv
                  subst hv
                  have hne : a ≠ b := by
                    intro heq; subst heq
                    rw [hca] at hcb; injection hcb with hs; injection hs with ho; subst ho
                    rw [hia] at hib; exact Bool.noConfusion hib
                  refine ⟨h.setCell b (some (.live { objb with rc := objb.rc + 1, immortal := false })),
                          h.setCell b (some (.live { objb with rc := objb.rc + 1, immortal := false })),
                          by simp [dupVal, hcb, hib], ?_, HeapEq.refl _⟩
                  simp [dupVal, Heap.setCell_ne h hne, hca, hia]
          | false =>
            simp only [hia, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hu
            subst hu
            by_cases hab : a = b
            · subst hab
              simp only [dupVal, Heap.setCell_eq, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq] at hv
              subst hv
              exact ⟨h.setCell a (some (.live { obja with rc := obja.rc + 1, immortal := false })),
                (h.setCell a (some (.live { obja with rc := obja.rc + 1, immortal := false }))).setCell a
                  (some (.live { obja with rc := obja.rc + 1 + 1, immortal := false })),
                by simp [dupVal, hca, hia],
                by simp [dupVal, Heap.setCell_eq],
                HeapEq.refl _⟩
            · have hba : b ≠ a := Ne.symm hab
              simp only [dupVal, Heap.setCell_ne h hba] at hv
              cases hcb : h.cells b with
              | none => simp [hcb] at hv
              | some slb =>
                cases slb with
                | reusable _ => simp [hcb] at hv
                | live objb =>
                  simp only [hcb] at hv
                  cases hib : objb.immortal with
                  | true =>
                    simp [hib] at hv; subst hv
                    exact ⟨h, h.setCell a (some (.live { obja with rc := obja.rc + 1, immortal := false })),
                      by simp [dupVal, hcb, hib], by simp [dupVal, hca, hia], HeapEq.refl _⟩
                  | false =>
                    simp only [hib, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hv
                    subst hv
                    exact ⟨h.setCell b (some (.live { objb with rc := objb.rc + 1, immortal := false })),
                      (h.setCell b (some (.live { objb with rc := objb.rc + 1, immortal := false }))).setCell a
                        (some (.live { obja with rc := obja.rc + 1, immortal := false })),
                      by simp [dupVal, hcb, hib],
                      by simp [dupVal, Heap.setCell_ne h hab, hca, hia],
                      Heap.setCell_comm h hab _ _⟩

/-- `dupVal` commutes with `setCell a none` whenever `v ≠ .ptr a`. -/
theorem dupVal_setCell_none_comm {h h1 : Heap} {a : Nat} {v : Val}
    (hne : v ≠ Val.ptr a) (hdup : dupVal h v = some h1) :
    dupVal (h.setCell a none) v = some (h1.setCell a none) ∨
    (∃ h2, dupVal (h.setCell a none) v = some h2 ∧ HeapEq (h1.setCell a none) h2) := by
  cases v with
  | scalar _ => simp [dupVal] at hdup; subst hdup; left; rfl
  | nullTok => simp [dupVal] at hdup; subst hdup; left; rfl
  | reuseTok _ _ => simp [dupVal] at hdup
  | ptr b =>
    have hba : b ≠ a := fun heq => hne (by rw [heq])
    simp only [dupVal] at hdup
    cases hcb : h.cells b with
    | none => simp [hcb] at hdup
    | some sl =>
      cases sl with
      | reusable _ => simp [hcb] at hdup
      | live obj =>
        simp only [hcb] at hdup
        cases hi : obj.immortal with
        | true =>
          simp [hi] at hdup; subst hdup
          left; simp [dupVal, Heap.setCell_ne h hba, hcb, hi]
        | false =>
          simp only [hi, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdup
          subst hdup
          right
          refine ⟨(h.setCell a none).setCell b (some (.live { obj with rc := obj.rc + 1, immortal := false })), ?_, ?_⟩
          · simp [dupVal, Heap.setCell_ne h hba, hcb, hi]
          · exact Heap.setCell_comm h hba _ _

/-- `dupList` followed by `dropList` on the same list `vs` cancels completely
    back to the original heap (`HeapEq`), for any `fuel`! -/
theorem dupList_dropList_cancel {fuel : Nat} (vs : List Val) :
    ∀ {h h1 : Heap} {env : Env},
      ValidState h (vs ++ env) →
      dupList h vs = some h1 →
      ∃ h2, dropList fuel h1 vs = some h2 ∧ HeapEq h2 h := by
  induction vs with
  | nil =>
    intro h h1 env _ hdup
    simp [dupList, foldMHeap] at hdup; subst hdup
    exact ⟨h, rfl, HeapEq.refl h⟩
  | cons v rest ih =>
    intro h h1 env hvalid hdup
    simp only [dupList, foldMHeap] at hdup
    cases hdv : dupVal h v with
    | none => simp [hdv] at hdup
    | some hm =>
      simp only [hdv] at hdup
      -- First prove `dupVal h v` commutes past `dupList hm rest`? Even simpler:
      -- `dupList` on `v :: rest` is `dupVal h v >>= dupList · rest`.
      -- Push `v` past `rest`? Or use `dupVal_preserves_validState`!
      -- Notice: `ValidState hm (v :: (v :: rest ++ env))`, and `dupList hm rest = some h1`,
      -- so `ValidState h1 (rest ++ (v :: (v :: rest ++ env)))`.
      -- Wait: in `dropList fuel h1 (v :: rest)`, we drop `v` FIRST from `h1`, then `rest`!
      -- Let's commute `dupVal` past `dupList`:
      have hcomm_list : ∀ (ws : List Val) (ha hb hc : Heap),
          dupVal ha v = some hb → dupList hb ws = some hc →
          ∃ hb' hc', dupList ha ws = some hb' ∧ dupVal hb' v = some hc' ∧ HeapEq hc hc' := by
        intro ws
        induction ws with
        | nil =>
          intro ha hb hc h1' h2'
          simp [dupList, foldMHeap] at h2'; subst h2'
          exact ⟨ha, hb, rfl, h1', HeapEq.refl hb⟩
        | cons w ws' ihw =>
          intro ha hb hc h1' h2'
          simp only [dupList, foldMHeap] at h2'
          cases hdw : dupVal hb w with
          | none => simp [hdw] at h2'
          | some hmid =>
            simp only [hdw] at h2'
            rcases dupVal_comm h1' hdw with ⟨ha1, hmid1, hdw0, hdv1, hq1⟩
            -- Transfer `dupList hmid ws' = some hc` along `HeapEq hmid hmid1`
            have hdupList_congr : ∀ (xs : List Val) (x1 x2 x1' : Heap),
                HeapEq x1 x2 → dupList x1 xs = some x1' →
                ∃ x2', dupList x2 xs = some x2' ∧ HeapEq x1' x2' := by
              intro xs
              induction xs with
              | nil => intro x1 x2 x1' hq hf; simp [dupList, foldMHeap] at hf; subst hf; exact ⟨x2, rfl, hq⟩
              | cons z zs ihz =>
                intro x1 x2 x1' hq hf
                simp only [dupList, foldMHeap] at hf ⊢
                cases hz : dupVal x1 z with
                | none => simp [hz] at hf
                | some xm1 =>
                  simp only [hz] at hf
                  rcases dupVal_congr hq hz with ⟨xm2, hz2, hqm⟩
                  simp only [hz2]
                  exact ihz xm1 xm2 x1' hqm hf
            rcases hdupList_congr ws' hmid hmid1 hc hq1 h2' with ⟨hc1, hws1, hqc1⟩
            rcases ihw ha1 hmid1 hc1 hdv1 hws1 with ⟨hb', hc', hws', hdv', hqc2⟩
            refine ⟨hb', hc', by simp [dupList, foldMHeap, hdw0]; exact hws', hdv', hqc1.trans hqc2⟩
      rcases hcomm_list rest h hm h1 hdv hdup with ⟨h_after_rest, h1', hdup_rest, hdup_v_last, hq1⟩
      -- Now `h_after_rest` has `ValidState h_after_rest (rest ++ (v :: rest ++ env))`, so `v` is in its env!
      have hv_valid : ValidDupVal h v := by
        cases v with
        | scalar _ => trivial
        | nullTok => trivial
        | reuseTok _ _ => simp [dupVal] at hdv
        | ptr a =>
          simp only [dupVal] at hdv
          cases hca : h.cells a with
          | none => simp [hca] at hdv
          | some sl =>
            cases sl with
            | reusable _ => simp [hca] at hdv
            | live o => exact ⟨o, hca⟩
      have hrest_valid : ∀ u, u ∈ rest → ValidDupVal h u := by
        intro u hu
        have hmem : u ∈ (v :: rest) ++ env := List.mem_append_left env (List.mem_cons_of_mem v hu)
        cases u with
        | scalar _ => trivial
        | nullTok => trivial
        | reuseTok b sc =>
          -- Cannot happen because `dupList h rest = some h_after_rest` would fail on `reuseTok`!
          exfalso
          have hfail : ∀ (xs : List Val) (hx hy : Heap), Val.reuseTok b sc ∈ xs → dupList hx xs = some hy → False := by
            intro xs
            induction xs with
            | nil => intro hx hy hmem; cases hmem
            | cons z zs ihz =>
              intro hx hy hmem hf
              simp only [dupList, foldMHeap] at hf
              cases hmem with
              | head => simp [dupVal] at hf
              | tail _ hmem' =>
                cases hz : dupVal hx z with
                | none => simp [hz] at hf
                | some hm' => simp only [hz] at hf; exact ihz hm' hy hmem' hf
          exact hfail rest h h_after_rest hu hdup_rest
        | ptr b =>
          have hpos : 0 < rootPtrRefs ((v :: rest) ++ env) b :=
            (countListPtr_pos_iff_mem b ((v :: rest) ++ env)).mpr hmem
          have hb_lt : b < h.nextAddr := by
            cases Nat.lt_or_ge b h.nextAddr with
            | inl hlt => exact hlt
            | inr hge =>
              have h0 := hvalid.exactRc.bounded_root_ptr b hge
              omega
          have hslot := hvalid.exactRc.slot_exact b hb_lt
          cases hcb : h.cells b with
          | none => simp only [hcb] at hslot; omega
          | some sl =>
            cases sl with
            | reusable _ => simp only [hcb] at hslot; omega
            | live o => exact ⟨o, hcb⟩
      rcases dupList_preserves_validState rest hvalid hrest_valid with ⟨h_ar', hdup_rest', hvalid_ar, _⟩
      rw [hdup_rest] at hdup_rest'
      injection hdup_rest' with har_eq; subst har_eq
      -- Reorder `rest ++ ((v :: rest) ++ env)` so `v` is at the head
      have hvalid_ar_v : ValidState h_after_rest (v :: (rest ++ (rest ++ env))) := by
        apply validState_of_envCountEq _ _ hvalid_ar
        · intro x; simp only [rootPtrRefs_append, rootPtrRefs_cons, countListPtr]; omega
        · intro x; simp only [rootTokRefs_append, rootTokRefs_cons, countListTok]; omega
      rcases dupVal_dropVal_cancel (fuel := fuel) hvalid_ar_v hdup_v_last with ⟨h_cancel, hdrop_v', hq_cancel⟩
      rcases dropVal_congr fuel hq1.symm hdrop_v' with ⟨h_after_v, hdrop_v1, hq_v1⟩
      have hq_mid : HeapEq h_after_v h_after_rest := hq_v1.symm.trans hq_cancel
      -- Apply IH to `rest` on `h` with env `v :: env`
      have hvalid_rest : ValidState h (rest ++ (v :: env)) := by
        apply validState_of_envCountEq _ _ hvalid
        · intro x; simp only [rootPtrRefs_append, rootPtrRefs_cons, countListPtr]; omega
        · intro x; simp only [rootTokRefs_append, rootTokRefs_cons, countListTok]; omega
      rcases ih hvalid_rest hdup_rest with ⟨h_final0, hdrop_rest0, hq_final0⟩
      -- Transfer `dropList fuel h_after_rest rest = some h_final0` along `HeapEq h_after_rest h_after_v`
      have hdropList_congr : ∀ (xs : List Val) (x1 x2 x1' : Heap),
          HeapEq x1 x2 → dropList fuel x1 xs = some x1' →
          ∃ x2', dropList fuel x2 xs = some x2' ∧ HeapEq x1' x2' := by
        intro xs
        induction xs with
        | nil => intro x1 x2 x1' hq hf; simp [dropList, foldMHeap] at hf; subst hf; exact ⟨x2, rfl, hq⟩
        | cons z zs ihz =>
          intro x1 x2 x1' hq hf
          simp only [dropList, foldMHeap] at hf ⊢
          cases hz : dropVal fuel x1 z with
          | none => simp [hz] at hf
          | some xm1 =>
            simp only [hz] at hf
            rcases dropVal_congr fuel hq hz with ⟨xm2, hz2, hqm⟩
            simp only [hz2]
            exact ihz xm1 xm2 x1' hqm hf
      rcases hdropList_congr rest h_after_rest h_after_v h_final0 hq_mid.symm hdrop_rest0 with
        ⟨h_final, hdrop_rest1, hq_final1⟩
      exact ⟨h_final, by simp [dropList, foldMHeap, hdrop_v1]; exact hdrop_rest1,
        hq_final1.symm.trans hq_final0⟩

/-- **Unique All-Fields-Used Drop-Specialization Equivalence**:
    On a unique non-immortal scrutinee (`!obj.immortal ∧ obj.rc = 1`) where all
    fields are used (`usedMask = List.replicate obj.fields.length true`),
    `dropSpecMatch` (zero `dup`s, zero field `drop`s) produces the exact same
    heap (`HeapEq`) and bindings as `naiveMatch` (which `dup`s all fields and
    calls generic `dropVal`)! -/
theorem dropSpecMatch_equiv_naiveMatch_unique_allUsed {fuel : Nat} {h : Heap} {env : Env}
    {a : Nat} {obj : HeapObj} {expectedTag : CtorTag}
    (hvalid : ValidState h (.ptr a :: env))
    (hcell : h.cells a = some (.live obj))
    (htag : obj.tag = expectedTag)
    (himm : obj.immortal = false)
    (hrc1 : obj.rc = 1) :
    let usedMask := List.replicate obj.fields.length true
    ∃ h_spec h_naive,
      dropSpecMatch fuel h a expectedTag usedMask false = some (h_spec, Val.nullTok, obj.fields) ∧
      naiveMatch fuel h a expectedTag usedMask = some (h_naive, obj.fields) ∧
      HeapEq h_spec h_naive := by
  intro usedMask
  have hpart : partitionByMask usedMask obj.fields = (obj.fields, []) :=
    partitionByMask_allTrue obj.fields
  have hlen : usedMask.length = obj.fields.length := List.length_replicate ..
  have hguard : (obj.tag == expectedTag && usedMask.length == obj.fields.length) = true := by
    simp [htag, hlen]
  have hspec_eq : dropSpecMatch fuel h a expectedTag usedMask false =
      some (h.setCell a none, Val.nullTok, obj.fields) := by
    simp [dropSpecMatch, hcell, hguard, hpart, himm, hrc1, dropList, foldMHeap]
  -- Now evaluate `naiveMatch`
  have hvalid_dup : ∀ v, v ∈ obj.fields → ValidDupVal h v :=
    field_validDupVal_of_validState hvalid hcell
  rcases dupList_preserves_validState obj.fields hvalid hvalid_dup with ⟨h1, hdup1, _, _⟩
  -- Since `a` is acyclic, `.ptr a ∉ obj.fields`, so `dupList` does not touch cell `a`
  -- AND commutes with `setCell a none`!
  have hnot_self : ∀ v, v ∈ obj.fields → v ≠ Val.ptr a := by
    intro v hv heq
    subst heq
    rcases hvalid.acyclic with ⟨rank, hrank⟩
    have := hrank a obj a hcell hv
    omega
  have hdup_comm_set : ∀ (ws : List Val) (ha hb : Heap),
      (∀ v, v ∈ ws → v ≠ Val.ptr a) →
      dupList ha ws = some hb →
      hb.cells a = ha.cells a ∧
      ∃ hb', dupList (ha.setCell a none) ws = some hb' ∧ HeapEq (hb.setCell a none) hb' := by
    intro ws
    induction ws with
    | nil =>
      intro ha hb _ hd
      simp [dupList, foldMHeap] at hd; subst hd
      exact ⟨rfl, ha.setCell a none, rfl, HeapEq.refl _⟩
    | cons w ws ih =>
      intro ha hb hne hd
      simp only [dupList, foldMHeap] at hd
      cases hw : dupVal ha w with
      | none => simp [hw] at hd
      | some hm =>
        simp only [hw] at hd
        have hw_ne : w ≠ Val.ptr a := hne w (List.mem_cons_self ..)
        have hcell_hm : hm.cells a = ha.cells a := by
          cases w with
          | scalar _ => simp [dupVal] at hw; subst hw; rfl
          | nullTok => simp [dupVal] at hw; subst hw; rfl
          | reuseTok _ _ => simp [dupVal] at hw
          | ptr b =>
            have hba : a ≠ b := fun heq => hw_ne (by rw [heq])
            simp only [dupVal] at hw
            cases hcb : ha.cells b with
            | none => simp [hcb] at hw
            | some sl =>
              cases sl with
              | reusable _ => simp [hcb] at hw
              | live ob =>
                simp only [hcb] at hw
                cases hi : ob.immortal with
                | true => simp [hi] at hw; subst hw; rfl
                | false =>
                  simp only [hi, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hw
                  subst hw
                  exact Heap.setCell_ne ha hba _
        rcases ih hm hb (fun u hu => hne u (List.mem_cons_of_mem w hu)) hd with ⟨hcb_eq, hb', hdup_ws, hqb⟩
        refine ⟨hcb_eq.trans hcell_hm, ?_⟩
        have hstep := dupVal_setCell_none_comm hw_ne hw
        cases hstep with
        | inl heq_step =>
          exact ⟨hb', by simp [dupList, foldMHeap, heq_step]; exact hdup_ws, hqb⟩
        | inr hex =>
          rcases hex with ⟨hm2, hw2, hqm⟩
          have hdupList_congr : ∀ (xs : List Val) (x1 x2 x1' : Heap),
              HeapEq x1 x2 → dupList x1 xs = some x1' →
              ∃ x2', dupList x2 xs = some x2' ∧ HeapEq x1' x2' := by
            intro xs
            induction xs with
            | nil => intro x1 x2 x1' hq hf; simp [dupList, foldMHeap] at hf; subst hf; exact ⟨x2, rfl, hq⟩
            | cons z zs ihz =>
              intro x1 x2 x1' hq hf
              simp only [dupList, foldMHeap] at hf ⊢
              cases hz : dupVal x1 z with
              | none => simp [hz] at hf
              | some xm1 =>
                simp only [hz] at hf
                rcases dupVal_congr hq hz with ⟨xm2, hz2, hqm'⟩
                simp only [hz2]
                exact ihz xm1 xm2 x1' hqm' hf
          rcases hdupList_congr ws (hm.setCell a none) hm2 hb' hqm hdup_ws with ⟨hb'', hdup_ws2, hqb2⟩
          exact ⟨hb'', by simp [dupList, foldMHeap, hw2]; exact hdup_ws2, hqb.trans hqb2⟩
  rcases hdup_comm_set obj.fields h h1 hnot_self hdup1 with ⟨h1_cell_a, h1_unlinked, hdup_unlinked, hq_unlinked⟩
  have h1_cell_obj : h1.cells a = some (.live obj) := h1_cell_a.trans hcell
  have hunlink_valid := unlink_unique_cell_preserves_validState hvalid hcell himm hrc1
  rcases dupList_dropList_cancel (fuel := fuel) obj.fields hunlink_valid hdup_unlinked with
    ⟨h_naive0, hdrop_naive0, hq_naive0⟩
  -- Transfer `dropList fuel h1_unlinked obj.fields = some h_naive0` back to `h1.setCell a none`
  have hdropList_congr : ∀ (xs : List Val) (x1 x2 x1' : Heap),
      HeapEq x1 x2 → dropList fuel x1 xs = some x1' →
      ∃ x2', dropList fuel x2 xs = some x2' ∧ HeapEq x1' x2' := by
    intro xs
    induction xs with
    | nil => intro x1 x2 x1' hq hf; simp [dropList, foldMHeap] at hf; subst hf; exact ⟨x2, rfl, hq⟩
    | cons z zs ihz =>
      intro x1 x2 x1' hq hf
      simp only [dropList, foldMHeap] at hf ⊢
      cases hz : dropVal fuel x1 z with
      | none => simp [hz] at hf
      | some xm1 =>
        simp only [hz] at hf
        rcases dropVal_congr fuel hq hz with ⟨xm2, hz2, hqm⟩
        simp only [hz2]
        exact ihz xm1 xm2 x1' hqm hf
  rcases hdropList_congr obj.fields h1_unlinked (h1.setCell a none) h_naive0 hq_unlinked.symm hdrop_naive0 with
    ⟨h_naive, hdrop_naive, hq_naive1⟩
  have hnaive_eq : naiveMatch fuel h a expectedTag usedMask = some (h_naive, obj.fields) := by
    simp only [naiveMatch, hcell, hguard, ↓reduceIte, hpart, hdup1]
    have hdrop_a : dropVal (fuel + 1) h1 (.ptr a) = some h_naive := by
      simp only [dropVal, h1_cell_obj, himm, hrc1, Bool.false_eq_true, ↓reduceIte,
        Nat.lt_irrefl, beq_self_eq_true]
      exact hdrop_naive
    simp [hdrop_a]
  exact ⟨h.setCell a none, h_naive, hspec_eq, hnaive_eq, (hq_naive1.symm.trans hq_naive0).symm⟩

/-- **Combined Constructor-Tag Match In-Place Reuse Step (`ctorMatchReuse`)**:
    Matches `.ptr a` against `expectedTag`, runs drop specialization with
    `wantReuse = true`, and allocates `targetTag` (of `targetSc`) reusing `a`'s
    slot in-place whenever `a` is unique and `obj.sizeClass == targetSc`! -/
def ctorMatchReuse (fuel : Nat) (h : Heap) (a : Nat)
    (expectedTag : CtorTag) (usedMask : List Bool)
    (targetTag : CtorTag) (targetSc : SizeClass)
    (buildFields : List Val → List Val) : Option (Heap × Nat) :=
  match dropSpecMatch fuel h a expectedTag usedMask true with
  | some (h1, tok, usedFields) =>
    allocReuse h1 tok targetTag targetSc (buildFields usedFields)
  | none => none

/-- **`ctorMatchReuse` Zero-Allocation In-Place Reuse Theorem**:
    When scrutinee `a` is unique (`!obj.immortal ∧ obj.rc = 1`) and has matching
    size class (`obj.sizeClass = targetSc`), `ctorMatchReuse` reuses address `a`
    in place (`a' = a`) with ZERO bump allocations (`h'.nextAddr = h.nextAddr`)! -/
theorem ctorMatchReuse_zero_alloc_on_unique {fuel : Nat} {h h' : Heap} {a a' : Nat}
    {obj : HeapObj} {expectedTag targetTag : CtorTag} {targetSc : SizeClass}
    {usedMask : List Bool} {buildFields : List Val → List Val}
    (hcell : h.cells a = some (.live obj))
    (himm : obj.immortal = false)
    (hrc1 : obj.rc = 1)
    (hsc : obj.sizeClass = targetSc)
    (hreuse : ctorMatchReuse fuel h a expectedTag usedMask targetTag targetSc buildFields = some (h', a')) :
    a' = a ∧ h'.nextAddr = h.nextAddr := by
  simp only [ctorMatchReuse] at hreuse
  cases hm : dropSpecMatch fuel h a expectedTag usedMask true with
  | none => simp [hm] at hreuse
  | some res =>
    rcases res with ⟨h1, tok, usedFields⟩
    simp only [hm] at hreuse
    rcases dropSpecMatch_unique_emits_reuseTok hcell himm hrc1 hm with ⟨htok, hna1⟩
    subst htok
    simp only [allocReuse, hsc, beq_self_eq_true, ↓reduceIte] at hreuse
    cases hc1 : h1.cells a with
    | none => simp [hc1] at hreuse
    | some sl =>
      cases sl with
      | live _ => simp [hc1] at hreuse
      | reusable sc' =>
        simp only [hc1] at hreuse
        cases hsc' : (sc' == targetSc) with
        | false => simp [hsc'] at hreuse
        | true =>
          simp only [hsc', ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hreuse
          rcases hreuse with ⟨hh', ha'⟩
          subst hh'; subst ha'
          exact ⟨rfl, hna1⟩

/-! ============================================================================
    SECTION 7: MASTER SOUNDNESS THEOREM & NEGATIVE-CONTROL REFUTATIONS
    ============================================================================ -/

/-- **MASTER SOUNDNESS THEOREM (`perceus_drop_specialization_inplace_sound`)**:
    Unifies all five core guarantees of ZedPL's Perceus drop specialization and
    constructor-tag match in-place reuse pass:
    1. `dropSpecMatch` preserves `ValidState` (exact refcounts, acyclicity,
       immortal closure) on both unique and shared/immortal paths.
    2. `allocReuse` preserves `ValidState` on both in-place reuse and fresh
       allocation fallback paths.
    3. `dropReuseTok` preserves `ValidState` when a branch discards a token.
    4. On unique matching-size-class constructor matches, `ctorMatchReuse`
       reuses address `a` in place with ZERO bump allocations (`h'.nextAddr = h.nextAddr`).
    5. Dropping all roots in any `ValidState` guarantees `ZeroLeakHeap`
       (zero leaked non-immortal objects and zero leaked reusable slots). -/
theorem perceus_drop_specialization_inplace_sound :
    -- (1) Drop specialization preserves exact-RC & acyclicity
    (∀ fuel h h' env a tag mask wantReuse tok used,
      ValidState h (.ptr a :: env) →
      dropSpecMatch fuel h a tag mask wantReuse = some (h', tok, used) →
      ValidState h' (tok :: (used ++ env))) ∧
    -- (2) Constructor-tag `allocReuse` preserves exact-RC & acyclicity
    (∀ h h' env tok tag sc fields a',
      ValidState h (tok :: (fields ++ env)) →
      NoReuseToks fields →
      allocReuse h tok tag sc fields = some (h', a') →
      ValidState h' (.ptr a' :: env)) ∧
    -- (3) Dropping an unused reuse token preserves exact-RC & acyclicity
    (∀ h h' env tok,
      ValidState h (tok :: env) →
      dropReuseTok h tok = some h' →
      ValidState h' env) ∧
    -- (4) Unique matching-size-class match achieves zero-alloc in-place reuse
    (∀ fuel h h' a a' obj tag targetTag targetSc mask build,
      h.cells a = some (.live obj) →
      obj.immortal = false →
      obj.rc = 1 →
      obj.sizeClass = targetSc →
      ctorMatchReuse fuel h a tag mask targetTag targetSc build = some (h', a') →
      a' = a ∧ h'.nextAddr = h.nextAddr) ∧
    -- (5) Exact zero-leak guarantee when all roots are dropped
    (∀ h env, ValidState h env → EnvEmptyRefs env → ZeroLeakHeap h) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro fuel h h' env a tag mask wantReuse tok used hv hm
    exact dropSpecMatch_preserves_validState hv hm
  · intro h h' env tok tag sc fields a' hv hnt ha
    exact allocReuse_preserves_validState hv hnt ha
  · intro h h' env tok hv hd
    exact dropReuseTok_preserves_validState hv hd
  · intro fuel h h' a a' obj tag targetTag targetSc mask build hc hi hr hsc hcr
    exact ctorMatchReuse_zero_alloc_on_unique hc hi hr hsc hcr
  · intro h env hv he
    exact zero_leak_when_roots_empty hv he

/-! ### Concrete Negative-Control Counterexample / Refutation Theorems -/

/-- **Negative Control 1 (Missing Uniqueness Check Corrupts Shared Alias & Breaks Exact RC)**:
    On a concrete heap where cell `0` has `tag = 1`, `rc = 2` (shared by two
    roots `[.ptr 0, .ptr 0]`), an unsound pass that skips the `rc == 1` guard
    and overwrites cell `0` in-place with `tag = 2, rc = 1`:
    (a) corrupts the constructor tag seen by the surviving alias (`2 ≠ 1`), and
    (b) violates `ExactRcInv` (`rc = 1 ≠ 2 = rootPtrRefs + heapPtrRefs`);
    whereas `dropSpecMatch` safely emits `Val.nullTok` and leaves cell `0` with
    its original `tag = 1` and `rc = 1`. -/
theorem neg_ctrl_1_unsound_reuse_shared_rc2_corrupts_alias :
    let objShared : HeapObj :=
      { tag := 1, sizeClass := 1, fields := [.scalar 10], rc := 2, immortal := false }
    let h0 : Heap :=
      { cells := fun x => if x = 0 then some (.live objShared) else none
      , nextAddr := 1 }
    let objUnsound : HeapObj :=
      { tag := 2, sizeClass := 1, fields := [.scalar 99], rc := 1, immortal := false }
    let hUnsound : Heap := h0.setCell 0 (some (.live objUnsound))
    let envAfter : Env := [.ptr 0, .ptr 0]
    -- Unsound in-place overwrite corrupts tag AND violates ExactRcInv:
    (hUnsound.cells 0 = some (.live objUnsound) ∧ objUnsound.tag ≠ objShared.tag) ∧
    ¬ ExactRcInv hUnsound envAfter ∧
    -- Sound `dropSpecMatch` emits `nullTok` and preserves tag = 1 with rc = 1:
    ∃ hSafe,
      dropSpecMatch 4 h0 0 1 [true] true = some (hSafe, Val.nullTok, [.scalar 10]) ∧
      hSafe.cells 0 = some (.live { objShared with rc := 1 }) := by
  intro objShared h0 objUnsound hUnsound envAfter
  refine ⟨⟨rfl, by decide⟩, ?_, ?_⟩
  · intro hexact
    have hslot := hexact.slot_exact 0 (by decide)
    simp [hUnsound, envAfter, objUnsound, h0, Heap.setCell, rootPtrRefs, countListPtr, countValPtr] at hslot
    omega
  · refine ⟨h0.setCell 0 (some (.live { objShared with rc := 1 })), rfl, rfl⟩

/-- **Negative Control 2 (Drop Specialization Omitting Dead-Field Drop Leaks Memory)**:
    On a concrete heap with `cell 0 = Leaf(42) [rc=1]` and
    `cell 1 = Pair(7, ptr 0) [rc=1]` under root `[.ptr 1]`, matching `Pair(x, _)`
    with `usedMask = [true, false]` and freeing cell `1` WITHOUT dropping the
    dead field `.ptr 0` leaves cell `0` leaked (`¬ ZeroLeakHeap`) and breaks
    `ExactRcInv` on `[.scalar 7]`; whereas `dropSpecMatch` drops dead field
    `.ptr 0` and achieves `ZeroLeakHeap`. -/
theorem neg_ctrl_2_drop_spec_omitting_dead_field_leaks :
    let leaf : HeapObj :=
      { tag := 10, sizeClass := 1, fields := [.scalar 42], rc := 1, immortal := false }
    let pair : HeapObj :=
      { tag := 20, sizeClass := 2, fields := [.scalar 7, .ptr 0], rc := 1, immortal := false }
    let h0 : Heap :=
      { cells := fun x => if x = 0 then some (.live leaf) else if x = 1 then some (.live pair) else none
      , nextAddr := 2 }
    let hLeaky : Heap := h0.setCell 1 none
    -- Omitting dead-field drop leaks cell 0 and breaks ExactRcInv:
    ¬ ZeroLeakHeap hLeaky ∧
    ¬ ExactRcInv hLeaky [.scalar 7] ∧
    -- Sound `dropSpecMatch` frees BOTH cell 1 and dead child cell 0 -> ZeroLeakHeap:
    ∃ hSafe,
      dropSpecMatch 4 h0 1 20 [true, false] false = some (hSafe, Val.nullTok, [.scalar 7]) ∧
      ZeroLeakHeap hSafe := by
  intro leaf pair h0 hLeaky
  refine ⟨?_, ?_, ?_⟩
  · intro hzl
    have h0cell := hzl 0
    simp [hLeaky, h0, leaf, Heap.setCell] at h0cell
  · intro hexact
    have hslot := hexact.slot_exact 0 (by decide)
    simp [hLeaky, h0, leaf, Heap.setCell, rootPtrRefs, countListPtr, countValPtr, heapPtrRefs,
      sumRange, cellFieldPtrRefs] at hslot
  · refine ⟨(h0.setCell 1 none).setCell 0 none, rfl, ?_⟩
    intro a
    by_cases ha0 : a = 0
    · subst ha0; simp [Heap.setCell]
    · by_cases ha1 : a = 1
      · subst ha1; simp [Heap.setCell]
      · simp [Heap.setCell, h0, ha0, ha1]

/-- **Negative Control 3 (Size-Class Mismatch Rejected Fail-Closed)**:
    Attempting `allocReuse` with a reuse token of `sizeClass = 1` to allocate a
    3-field constructor of `sizeClass = 3` is rejected (`none`), proving the
    size-class compatibility guard is strictly enforced. -/
theorem neg_ctrl_3_size_class_mismatch_reuse_rejected :
    let h0 : Heap :=
      { cells := fun x => if x = 0 then some (.reusable 1) else none
      , nextAddr := 1 }
    allocReuse h0 (.reuseTok 0 1) 7 3 [.scalar 1, .scalar 2, .scalar 3] = none := by
  rfl

/-- **Negative Control 4 (Immortal `REFCOUNT_FRAME` Cell Never Recycled)**:
    An immortal stack-frame cell (`immortal = true`, `rc = 1`) is NEVER converted
    into a reuse token even when `wantReuse = true`; `dropSpecMatch` emits
    `Val.nullTok` and preserves the immortal cell intact. -/
theorem neg_ctrl_4_immortal_frame_cell_never_reused :
    let frameObj : HeapObj :=
      { tag := 5, sizeClass := 1, fields := [.scalar 9], rc := 1, immortal := true }
    let h0 : Heap :=
      { cells := fun x => if x = 0 then some (.live frameObj) else none
      , nextAddr := 1 }
    dropSpecMatch 4 h0 0 5 [true] true = some (h0, Val.nullTok, [.scalar 9]) ∧
    h0.cells 0 = some (.live frameObj) := by
  exact ⟨rfl, rfl⟩

/-- **Negative Control 5 (Duplicate Reuse Token Violates Linearity & Fails Second Reuse)**:
    Duplicating a linear reuse token `[.reuseTok 0 1, .reuseTok 0 1]` violates
    `ExactRcInv` (`rootTokRefs = 2 ≠ 1`), and after the first `allocReuse`
    consumes slot `0`, a second `allocReuse` on the duplicated token fails (`none`). -/
theorem neg_ctrl_5_double_reuse_token_violates_exactRc :
    let h0 : Heap :=
      { cells := fun x => if x = 0 then some (.reusable 1) else none
      , nextAddr := 1 }
    ¬ ExactRcInv h0 [.reuseTok 0 1, .reuseTok 0 1] ∧
    ∃ h1,
      allocReuse h0 (.reuseTok 0 1) 3 1 [.scalar 1] = some (h1, 0) ∧
      allocReuse h1 (.reuseTok 0 1) 4 1 [.scalar 2] = none := by
  intro h0
  refine ⟨?_, ?_⟩
  · intro hexact
    have hslot := hexact.slot_exact 0 (by decide)
    simp [h0, rootTokRefs, countListTok, countValTok] at hslot
  · refine ⟨h0.setCell 0 (some (.live { tag := 3, sizeClass := 1, fields := [.scalar 1], rc := 1, immortal := false })), rfl, rfl⟩

/-! ============================================================================
    SECTION 8: ZERO-TRUST KERNEL AXIOM AUDIT
    ============================================================================ -/

#print axioms ZedVerify.PerceusDropSpecializationInplaceSound.perceus_drop_specialization_inplace_sound
#print axioms ZedVerify.PerceusDropSpecializationInplaceSound.zero_leak_when_roots_empty
#print axioms ZedVerify.PerceusDropSpecializationInplaceSound.dropSpecMatch_preserves_validState
#print axioms ZedVerify.PerceusDropSpecializationInplaceSound.dropSpecMatch_equiv_naiveMatch_shared_or_immortal
#print axioms ZedVerify.PerceusDropSpecializationInplaceSound.dropSpecMatch_equiv_naiveMatch_unique_allUsed
#print axioms ZedVerify.PerceusDropSpecializationInplaceSound.allocReuse_preserves_validState
#print axioms ZedVerify.PerceusDropSpecializationInplaceSound.ctorMatchReuse_zero_alloc_on_unique
#print axioms ZedVerify.PerceusDropSpecializationInplaceSound.neg_ctrl_1_unsound_reuse_shared_rc2_corrupts_alias
#print axioms ZedVerify.PerceusDropSpecializationInplaceSound.neg_ctrl_2_drop_spec_omitting_dead_field_leaks
#print axioms ZedVerify.PerceusDropSpecializationInplaceSound.neg_ctrl_3_size_class_mismatch_reuse_rejected
#print axioms ZedVerify.PerceusDropSpecializationInplaceSound.neg_ctrl_4_immortal_frame_cell_never_reused
#print axioms ZedVerify.PerceusDropSpecializationInplaceSound.neg_ctrl_5_double_reuse_token_violates_exactRc

end ZedVerify.PerceusDropSpecializationInplaceSound
