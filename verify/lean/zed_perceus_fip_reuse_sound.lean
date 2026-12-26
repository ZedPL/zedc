/-!
# Perceus Functional-In-Place (FIP) Reuse Token Soundness
Standalone Lean 4 (`Init` only) formalization proving that reusing a unique
(`rc == 1`), same-size heap allocation via a linear Perceus reuse token
preserves heap well-formedness, exact heap size invariance (`netAlloc == 0`,
zero alloc/free traffic, exact `liveCount` and `liveWords`), exact deep-value
semantic equivalence for the result and all disjoint roots, shared-object
aliasing safety (`rc >= 2`), multi-step FIP pipeline zero-allocation invariance,
linear token consumption safety, and necessity of the `rc == 1` and same-size guards.
-/
namespace Zed.PerceusFipReuseSound

/-! ## 1. Heap, Value, and Reuse-Token Model -/
inductive Val where | imm (n : Int) | ptr (a : Nat) deriving DecidableEq, Repr
structure Obj where
  rc : Nat
  size : Nat
  tag : Nat
  fields : List Val
  deriving DecidableEq, Repr
structure Heap where
  store : Nat → Option Obj
  nextAddr : Nat
  allocCount : Nat
  freeCount : Nat
inductive ReuseToken where | none | some (addr : Nat) (size : Nat) deriving DecidableEq, Repr

def updateStore (s : Nat → Option Obj) (a : Nat) (v : Option Obj) : Nat → Option Obj :=
  fun x => if x = a then v else s x
theorem updateStore_eq (s : Nat → Option Obj) (a : Nat) (v : Option Obj) :
    updateStore s a v a = v := by simp [updateStore]
theorem updateStore_ne (s : Nat → Option Obj) (a x : Nat) (v : Option Obj) (h : x ≠ a) :
    updateStore s a v x = s x := by simp [updateStore, h]

structure WellFormedHeap (h : Heap) : Prop where
  fresh : ∀ a, h.nextAddr ≤ a → h.store a = none
  rc_pos : ∀ a o, h.store a = some o → o.rc ≥ 1
  size_eq : ∀ a o, h.store a = some o → o.fields.length = o.size
theorem WellFormedHeap.lt_nextAddr {h : Heap} (hwf : WellFormedHeap h)
    {a : Nat} {o : Obj} (hs : h.store a = some o) : a < h.nextAddr := by
  by_cases hlt : a < h.nextAddr
  · exact hlt
  · have hnone := hwf.fresh a (Nat.le_of_not_lt hlt); rw [hnone] at hs; contradiction

/-! ## 2. Parametric Heap Size Metrics & Net Allocation Accounting -/
def sumStoreUpTo (f : Option Obj → Nat) (s : Nat → Option Obj) : Nat → Nat
  | 0 => 0
  | n + 1 => sumStoreUpTo f s n + f (s n)
def blockWeight : Option Obj → Nat | some _ => 1 | none => 0
def wordWeight : Option Obj → Nat | some o => o.size | none => 0
def liveCount (h : Heap) : Nat := sumStoreUpTo blockWeight h.store h.nextAddr
def liveWords (h : Heap) : Nat := sumStoreUpTo wordWeight h.store h.nextAddr
def netAlloc (h0 h1 : Heap) : Int :=
  ((h1.allocCount : Int) - (h0.allocCount : Int)) - ((h1.freeCount : Int) - (h0.freeCount : Int))

theorem sumStoreUpTo_update_above (f : Option Obj → Nat) (s : Nat → Option Obj)
    (a : Nat) (v : Option Obj) :
    ∀ n, n ≤ a → sumStoreUpTo f (updateStore s a v) n = sumStoreUpTo f s n
  | 0, _ => rfl
  | n + 1, hle => by
    have hne : n ≠ a := by omega
    simp [sumStoreUpTo, updateStore, hne, sumStoreUpTo_update_above f s a v n (by omega)]
theorem sumStoreUpTo_update_same_weight (f : Option Obj → Nat) (s : Nat → Option Obj)
    (a : Nat) (v v' : Option Obj) (hs : s a = v) (hw : f v' = f v) :
    ∀ n, a < n → sumStoreUpTo f (updateStore s a v') n = sumStoreUpTo f s n
  | 0, hlt => by omega
  | n + 1, hlt => by
    by_cases heq : n = a
    · subst heq
      simp [sumStoreUpTo, updateStore, hs, hw, sumStoreUpTo_update_above f s n v' n (Nat.le_refl n)]
    · simp [sumStoreUpTo, updateStore, heq, sumStoreUpTo_update_same_weight f s a v v' hs hw n (by omega)]
theorem sumStoreUpTo_update_none (f : Option Obj → Nat) (s : Nat → Option Obj)
    (a : Nat) (o : Obj) (hs : s a = some o) (hf0 : f none = 0) :
    ∀ n, a < n → sumStoreUpTo f (updateStore s a none) n + f (some o) = sumStoreUpTo f s n
  | 0, hlt => by omega
  | n + 1, hlt => by
    by_cases heq : n = a
    · subst heq
      simp [sumStoreUpTo, updateStore, hs, hf0, sumStoreUpTo_update_above f s n none n (Nat.le_refl n)]
    · have ih := sumStoreUpTo_update_none f s a o hs hf0 n (by omega)
      simp only [sumStoreUpTo, updateStore, heq, ↓reduceIte]; omega

/-! ## 3. Reference Semantics vs. Perceus FIP Reuse Semantics -/
def dropRef (h : Heap) (a : Nat) : Heap :=
  match h.store a with
  | none => h
  | some o =>
    if o.rc = 1 then { h with store := updateStore h.store a none, freeCount := h.freeCount + 1 }
    else { h with store := updateStore h.store a (some { o with rc := o.rc - 1 }) }
def allocFresh (h : Heap) (tag : Nat) (fields : List Val) : Heap × Nat :=
  let a := h.nextAddr
  let o : Obj := { rc := 1, size := fields.length, tag := tag, fields := fields }
  ({ store := updateStore h.store a (some o), nextAddr := a + 1,
     allocCount := h.allocCount + 1, freeCount := h.freeCount }, a)
def stepRef (h : Heap) (a : Nat) (tag : Nat) (fields : List Val) : Heap × Nat :=
  allocFresh (dropRef h a) tag fields
def dropReuse (h : Heap) (a : Nat) : Heap × ReuseToken :=
  match h.store a with
  | none => (h, ReuseToken.none)
  | some o =>
    if o.rc = 1 then (h, ReuseToken.some a o.size)
    else ({ h with store := updateStore h.store a (some { o with rc := o.rc - 1 }) }, ReuseToken.none)
def allocReuse (h : Heap) (tok : ReuseToken) (tag : Nat) (fields : List Val) : Heap × Nat :=
  match tok with
  | ReuseToken.none => allocFresh h tag fields
  | ReuseToken.some a sz =>
    if sz = fields.length then
      let o : Obj := { rc := 1, size := fields.length, tag := tag, fields := fields }
      ({ h with store := updateStore h.store a (some o) }, a)
    else
      allocFresh { h with store := updateStore h.store a none, freeCount := h.freeCount + 1 } tag fields
def stepFip (h : Heap) (a : Nat) (tag : Nat) (fields : List Val) : Heap × Nat :=
  let (h1, tok) := dropReuse h a
  allocReuse h1 tok tag fields
def allocReuseLinear (h : Heap) (tok : ReuseToken) (tag : Nat) (fields : List Val) :
    Heap × Nat × ReuseToken :=
  let (h', addr) := allocReuse h tok tag fields
  (h', addr, ReuseToken.none)

/-! ## 4. Well-Formedness & Heap-Size Invariance Theorems -/
theorem dropReuse_token_sound {h : Heap} {a : Nat} {h1 : Heap} {addr sz : Nat}
    (hdr : dropReuse h a = (h1, ReuseToken.some addr sz)) :
    h1 = h ∧ addr = a ∧ ∃ o, h.store a = some o ∧ o.rc = 1 ∧ o.size = sz := by
  unfold dropReuse at hdr
  cases hs : h.store a with
  | none => simp [hs] at hdr
  | some o =>
    simp only [hs] at hdr; split at hdr
    · rename_i hrc; injection hdr with hh htok; injection htok with ha hsz
      exact ⟨hh.symm, ha.symm, o, rfl, hrc, hsz⟩
    · simp at hdr
theorem stepFip_unique_same_size_eq {h : Heap} {a : Nat} {o : Obj} {tag : Nat} {fields : List Val}
    (hs : h.store a = some o) (hrc : o.rc = 1) (hsz : o.size = fields.length) :
    let o' : Obj := { rc := 1, size := fields.length, tag := tag, fields := fields }
    stepFip h a tag fields = ({ h with store := updateStore h.store a (some o') }, a) := by
  simp [stepFip, dropReuse, allocReuse, hs, hrc, hsz]

/-- Main Heap Invariance Theorem (Fast Path): unique (`rc == 1`) same-size reuse
    preserves `netAlloc == 0`, zero alloc/free traffic, `liveCount`, `liveWords`, and `WellFormedHeap`. -/
theorem fip_reuse_unique_same_size_invariants {h : Heap} (hwf : WellFormedHeap h)
    {a : Nat} {o : Obj} {tag : Nat} {fields : List Val}
    (hs : h.store a = some o) (hrc : o.rc = 1) (hsz : o.size = fields.length) :
    (stepFip h a tag fields).2 = a ∧
    (stepFip h a tag fields).1.nextAddr = h.nextAddr ∧
    (stepFip h a tag fields).1.allocCount = h.allocCount ∧
    (stepFip h a tag fields).1.freeCount = h.freeCount ∧
    netAlloc h (stepFip h a tag fields).1 = 0 ∧
    liveCount (stepFip h a tag fields).1 = liveCount h ∧
    liveWords (stepFip h a tag fields).1 = liveWords h ∧
    WellFormedHeap (stepFip h a tag fields).1 := by
  rw [stepFip_unique_same_size_eq (tag := tag) (fields := fields) hs hrc hsz]
  have halt : a < h.nextAddr := hwf.lt_nextAddr hs
  let o' : Obj := { rc := 1, size := fields.length, tag := tag, fields := fields }
  refine ⟨rfl, rfl, rfl, rfl, by simp [netAlloc],
    sumStoreUpTo_update_same_weight blockWeight h.store a (some o) (some o') hs rfl h.nextAddr halt,
    sumStoreUpTo_update_same_weight wordWeight h.store a (some o) (some o') hs
      (by simp [wordWeight, o', hsz]) h.nextAddr halt, ?_, ?_, ?_⟩
  · intro x hx; dsimp only at hx ⊢
    rw [updateStore_ne _ _ _ _ (by omega)]; exact hwf.fresh x hx
  · intro x ox hxo; dsimp only at hxo
    by_cases heq : x = a
    · subst heq; rw [updateStore_eq] at hxo; injection hxo with hox; rw [← hox]; dsimp only; omega
    · rw [updateStore_ne _ _ _ _ heq] at hxo; exact hwf.rc_pos x ox hxo
  · intro x ox hxo; dsimp only at hxo
    by_cases heq : x = a
    · subst heq; rw [updateStore_eq] at hxo; injection hxo with hox; rw [← hox]
    · rw [updateStore_ne _ _ _ _ heq] at hxo; exact hwf.size_eq x ox hxo

/-- Fallback Equivalence Theorem (`rc >= 2` or size mismatch). -/
theorem stepFip_eq_stepRef_on_fallback {h : Heap} {a : Nat} {tag : Nat} {fields : List Val}
    (hfb : ∀ o, h.store a = some o → o.rc ≠ 1 ∨ o.size ≠ fields.length) :
    stepFip h a tag fields = stepRef h a tag fields := by
  unfold stepFip stepRef dropReuse dropRef
  cases hs : h.store a with
  | none => simp [allocReuse]
  | some o =>
    by_cases hrc : o.rc = 1
    · have hne : o.size ≠ fields.length := (hfb o hs).elim (fun h1 => absurd hrc h1) id
      simp [hrc, allocReuse, hne]
    · simp [hrc, allocReuse]

/-- Size-mismatch fallback is block-count neutral (`netAlloc == 0`, `liveCount` unchanged). -/
theorem fip_reuse_size_mismatch_netAlloc_zero {h : Heap} (hwf : WellFormedHeap h)
    {a : Nat} {o : Obj} {tag : Nat} {fields : List Val}
    (hs : h.store a = some o) (hrc : o.rc = 1) (hne : o.size ≠ fields.length) :
    (stepFip h a tag fields).2 = h.nextAddr ∧
    netAlloc h (stepFip h a tag fields).1 = 0 ∧
    liveCount (stepFip h a tag fields).1 = liveCount h ∧
    liveWords (stepFip h a tag fields).1 + o.size = liveWords h + fields.length := by
  have halt : a < h.nextAddr := hwf.lt_nextAddr hs
  simp only [stepFip, dropReuse, allocReuse, allocFresh, hs, hrc, hne, ↓reduceIte]
  refine ⟨trivial, by unfold netAlloc; dsimp only; omega, ?_, ?_⟩
  · unfold liveCount
    simp only [sumStoreUpTo, updateStore_eq, blockWeight]
    rw [sumStoreUpTo_update_above blockWeight _ h.nextAddr _ h.nextAddr (Nat.le_refl _)]
    exact sumStoreUpTo_update_none blockWeight h.store a o hs rfl h.nextAddr halt
  · unfold liveWords
    simp only [sumStoreUpTo, updateStore_eq, wordWeight]
    rw [sumStoreUpTo_update_above wordWeight _ h.nextAddr _ h.nextAddr (Nat.le_refl _)]
    have hsub := sumStoreUpTo_update_none wordWeight h.store a o hs rfl h.nextAddr halt
    dsimp [wordWeight] at hsub; omega

/-! ## 5. Deep Value Denotation & Exact Semantic Equivalence -/
inductive SemVal where
  | imm (n : Int) | node (tag : Nat) (children : List SemVal) | dangling | fuelOut
  deriving Repr
mutual
  def denoteVal (h : Heap) : Nat → Val → SemVal
    | 0, _ => SemVal.fuelOut
    | _ + 1, Val.imm n => SemVal.imm n
    | fuel + 1, Val.ptr p =>
      match h.store p with
      | none => SemVal.dangling
      | some o => SemVal.node o.tag (denoteList h fuel o.fields)
  def denoteList (h : Heap) : Nat → List Val → List SemVal
    | _, [] => []
    | fuel, v :: vs => denoteVal h fuel v :: denoteList h fuel vs
end
def NotReachable (h : Heap) (target : Nat) : Nat → Val → Prop
  | 0, _ => True | _ + 1, Val.imm _ => True
  | fuel + 1, Val.ptr p =>
    p ≠ target ∧ match h.store p with
      | none => True | some o => ∀ f ∈ o.fields, NotReachable h target fuel f
def ValBounded (h : Heap) (bound : Nat) : Nat → Val → Prop
  | 0, _ => True | _ + 1, Val.imm _ => True
  | fuel + 1, Val.ptr p =>
    p < bound ∧ match h.store p with
      | none => True | some o => ∀ f ∈ o.fields, ValBounded h bound fuel f

theorem denoteList_eq_of_pointwise {h1 h2 : Heap} {fuel : Nat} :
    ∀ fs : List Val, (∀ f ∈ fs, denoteVal h1 fuel f = denoteVal h2 fuel f) →
      denoteList h1 fuel fs = denoteList h2 fuel fs
  | [], _ => by simp [denoteList]
  | x :: xs, hall => by
    simp only [denoteList]; congr 1
    · exact hall x (by simp)
    · exact denoteList_eq_of_pointwise xs (fun y hy => hall y (by simp [hy]))
theorem denoteVal_eq_of_store_eq {h1 h2 : Heap} (heq : h1.store = h2.store) :
    ∀ fuel v, denoteVal h1 fuel v = denoteVal h2 fuel v
  | 0, _ => by simp [denoteVal]
  | _ + 1, Val.imm _ => by simp [denoteVal]
  | fuel + 1, Val.ptr p => by
    simp only [denoteVal, heq]
    cases h2.store p with
    | none => rfl
    | some o =>
      dsimp only; congr 1; apply denoteList_eq_of_pointwise
      intro f _; exact denoteVal_eq_of_store_eq heq fuel f
theorem denoteVal_update_unreachable (h : Heap) (target : Nat) (vnew : Option Obj) :
    ∀ fuel v, NotReachable h target fuel v →
      denoteVal { h with store := updateStore h.store target vnew } fuel v = denoteVal h fuel v
  | 0, _, _ => by simp [denoteVal]
  | _ + 1, Val.imm _, _ => by simp [denoteVal]
  | fuel + 1, Val.ptr p, ⟨hne, hsub⟩ => by
    simp only [denoteVal, updateStore, hne, ↓reduceIte]
    cases hs : h.store p with
    | none => rfl
    | some o =>
      simp only [hs] at hsub ⊢; congr 1; apply denoteList_eq_of_pointwise
      intro f hf; exact denoteVal_update_unreachable h target vnew fuel f (hsub f hf)
theorem ValBounded.notReachable_ge {h : Heap} {bound target : Nat} (hge : bound ≤ target) :
    ∀ fuel v, ValBounded h bound fuel v → NotReachable h target fuel v
  | 0, _, _ => trivial | _ + 1, Val.imm _, _ => trivial
  | fuel + 1, Val.ptr p, ⟨hlt, hsub⟩ => by
    refine ⟨by omega, ?_⟩
    cases hs : h.store p with
    | none => trivial
    | some o =>
      simp only [hs] at hsub; intro f hf
      exact ValBounded.notReachable_ge hge fuel f (hsub f hf)

/-- Frame Theorem: Any disjoint live root `v` denotes identically under `stepFip` and `stepRef`. -/
theorem fip_frame_equiv {h : Heap} {a : Nat} {o : Obj} {tag : Nat} {fields : List Val}
    (hs : h.store a = some o) (hrc : o.rc = 1) (hsz : o.size = fields.length)
    (fuel : Nat) (v : Val)
    (hnr : NotReachable h a fuel v) (hbnd : ValBounded h h.nextAddr fuel v) :
    denoteVal (stepFip h a tag fields).1 fuel v = denoteVal h fuel v ∧
    denoteVal (stepRef h a tag fields).1 fuel v = denoteVal h fuel v ∧
    denoteVal (stepFip h a tag fields).1 fuel v = denoteVal (stepRef h a tag fields).1 fuel v := by
  rw [stepFip_unique_same_size_eq (tag := tag) (fields := fields) hs hrc hsz]
  simp only [stepRef, dropRef, allocFresh, hs, hrc, ↓reduceIte]
  let newObj : Obj := { rc := 1, size := fields.length, tag := tag, fields := fields }
  have hfip := denoteVal_update_unreachable h a (some newObj) fuel v hnr
  let hDrop : Heap := { h with store := updateStore h.store a none }
  have hnrDrop : NotReachable hDrop h.nextAddr fuel v := by
    have aux : ∀ k u, NotReachable h a k u → NotReachable h h.nextAddr k u →
        NotReachable hDrop h.nextAddr k u := by
      intro k; induction k with
      | zero => intro _ _ _; trivial
      | succ k ih =>
        intro u h1 h2; cases u with
        | imm _ => trivial
        | ptr p =>
          rcases h1 with ⟨hpne, hsub1⟩; rcases h2 with ⟨hpf, hsub2⟩
          refine ⟨hpf, ?_⟩; simp only [hDrop, updateStore, hpne, ↓reduceIte]
          cases hsp : h.store p with
          | none => trivial
          | some op =>
            simp only [hsp] at hsub1 hsub2; intro f hf
            exact ih f (hsub1 f hf) (hsub2 f hf)
    exact aux fuel v hnr (ValBounded.notReachable_ge (Nat.le_refl h.nextAddr) fuel v hbnd)
  have href1 := denoteVal_update_unreachable hDrop h.nextAddr (some newObj) fuel v hnrDrop
  have href2 := denoteVal_update_unreachable h a none fuel v hnr
  let hRefHeap : Heap :=
    { store := updateStore (updateStore h.store a none) h.nextAddr (some newObj),
      nextAddr := h.nextAddr + 1, allocCount := h.allocCount + 1, freeCount := h.freeCount + 1 }
  have href : denoteVal hRefHeap fuel v = denoteVal h fuel v :=
    (denoteVal_eq_of_store_eq (h1 := hRefHeap)
      (h2 := { hDrop with store := updateStore hDrop.store h.nextAddr (some newObj) })
      rfl fuel v).trans (href1.trans href2)
  exact ⟨hfip, href, hfip.trans href.symm⟩

/-- Main Semantic Equivalence Theorem: the constructed object from `stepFip` denotes
    identically to the freshly allocated object from `stepRef` at every fuel depth. -/
theorem fip_reuse_semantic_equiv {h : Heap} {a : Nat} {o : Obj} {tag : Nat} {fields : List Val}
    (hs : h.store a = some o) (hrc : o.rc = 1) (hsz : o.size = fields.length) (fuel : Nat)
    (hfields_nr : ∀ f ∈ fields, NotReachable h a fuel f)
    (hfields_bnd : ∀ f ∈ fields, ValBounded h h.nextAddr fuel f) :
    denoteVal (stepFip h a tag fields).1 (fuel + 1) (Val.ptr (stepFip h a tag fields).2) =
    denoteVal (stepRef h a tag fields).1 (fuel + 1) (Val.ptr (stepRef h a tag fields).2) := by
  have hstepFip := stepFip_unique_same_size_eq (tag := tag) (fields := fields) hs hrc hsz
  rw [hstepFip]; simp only [stepRef, dropRef, allocFresh, hs, hrc, ↓reduceIte, denoteVal, updateStore_eq]
  congr 1; apply denoteList_eq_of_pointwise; intro f hf
  have hfr := fip_frame_equiv (tag := tag) (fields := fields) hs hrc hsz fuel f
    (hfields_nr f hf) (hfields_bnd f hf)
  rw [hstepFip] at hfr; simp only [stepRef, dropRef, allocFresh, hs, hrc, ↓reduceIte] at hfr
  exact hfr.2.2

/-- Shared Aliasing Safety Theorem (`rc >= 2`). -/
theorem fip_shared_preserves_alias {h : Heap} (hwf : WellFormedHeap h)
    {a : Nat} {o : Obj} {tag : Nat} {fields : List Val}
    (hs : h.store a = some o) (hshared : o.rc ≥ 2) :
    (stepFip h a tag fields).2 ≠ a ∧
    (stepFip h a tag fields).1.store a = some { o with rc := o.rc - 1 } ∧
    WellFormedHeap (stepFip h a tag fields).1 := by
  have hne1 : o.rc ≠ 1 := by omega
  have halt : a < h.nextAddr := hwf.lt_nextAddr hs
  have hneAddr : h.nextAddr ≠ a := by omega
  simp only [stepFip, dropReuse, allocReuse, allocFresh, hs, hne1, ↓reduceIte]
  refine ⟨hneAddr, by rw [updateStore_ne _ _ _ _ hneAddr.symm, updateStore_eq], ?_, ?_, ?_⟩
  · intro x hx; dsimp only at hx ⊢
    rw [updateStore_ne _ _ _ _ (by omega), updateStore_ne _ _ _ _ (by omega)]
    exact hwf.fresh x (by omega)
  · intro x ox hxo; dsimp only at hxo
    by_cases hx1 : x = h.nextAddr
    · subst hx1; rw [updateStore_eq] at hxo; injection hxo with hox; rw [← hox]; dsimp only; omega
    · rw [updateStore_ne _ _ _ _ hx1] at hxo
      by_cases hx2 : x = a
      · subst hx2; rw [updateStore_eq] at hxo; injection hxo with hox; rw [← hox]; dsimp only; omega
      · rw [updateStore_ne _ _ _ _ hx2] at hxo; exact hwf.rc_pos x ox hxo
  · intro x ox hxo; dsimp only at hxo
    by_cases hx1 : x = h.nextAddr
    · subst hx1; rw [updateStore_eq] at hxo; injection hxo with hox; rw [← hox]
    · rw [updateStore_ne _ _ _ _ hx1] at hxo
      by_cases hx2 : x = a
      · subst hx2; rw [updateStore_eq] at hxo; injection hxo with hox; rw [← hox]; exact hwf.size_eq x o hs
      · rw [updateStore_ne _ _ _ _ hx2] at hxo; exact hwf.size_eq x ox hxo

/-! ## 6. Multi-Step FIP Pipeline & Linear Consumption Safety -/
structure FipOp where
  addr : Nat
  tag : Nat
  fields : List Val
def runFipPipeline (h : Heap) : List FipOp → Heap
  | [] => h
  | op :: ops => runFipPipeline (stepFip h op.addr op.tag op.fields).1 ops
def AllUniqueSameSize (h : Heap) : List FipOp → Prop
  | [] => True
  | op :: ops =>
    (∃ o, h.store op.addr = some o ∧ o.rc = 1 ∧ o.size = op.fields.length) ∧
    AllUniqueSameSize (stepFip h op.addr op.tag op.fields).1 ops

/-- Inductive Multi-Step FIP Pipeline Invariance Theorem. -/
theorem fip_pipeline_zero_alloc_invariants :
    ∀ (ops : List FipOp) (h : Heap), WellFormedHeap h → AllUniqueSameSize h ops →
      (runFipPipeline h ops).allocCount = h.allocCount ∧
      (runFipPipeline h ops).freeCount = h.freeCount ∧
      netAlloc h (runFipPipeline h ops) = 0 ∧
      liveCount (runFipPipeline h ops) = liveCount h ∧
      liveWords (runFipPipeline h ops) = liveWords h ∧
      WellFormedHeap (runFipPipeline h ops)
  | [], h, hwf, _ => ⟨rfl, rfl, by simp [runFipPipeline, netAlloc], rfl, rfl, hwf⟩
  | op :: ops, h, hwf, ⟨⟨o, hs, hrc, hsz⟩, hrest⟩ => by
    rcases fip_reuse_unique_same_size_invariants (tag := op.tag) (fields := op.fields) hwf hs hrc hsz with
      ⟨_, _, ha1, hf1, _, hlc1, hlw1, hwf1⟩
    rcases fip_pipeline_zero_alloc_invariants ops (stepFip h op.addr op.tag op.fields).1 hwf1 hrest with
      ⟨ha2, hf2, _, hlc2, hlw2, hwf2⟩
    have ha : (runFipPipeline h (op :: ops)).allocCount = h.allocCount := ha2.trans ha1
    have hf : (runFipPipeline h (op :: ops)).freeCount = h.freeCount := hf2.trans hf1
    exact ⟨ha, hf, by unfold netAlloc; rw [ha, hf]; omega, hlc2.trans hlc1, hlw2.trans hlw1, hwf2⟩

/-- Linear token consumption prevents double-reuse aliasing. -/
theorem linear_token_no_double_reuse {h : Heap} (hwf : WellFormedHeap h)
    {a : Nat} {o : Obj} {t1 t2 : Nat} {fs1 fs2 : List Val}
    (hs : h.store a = some o) (hrc : o.rc = 1) (hsz : o.size = fs1.length) :
    let r0 := dropReuse h a
    let r1 := allocReuseLinear r0.1 r0.2 t1 fs1
    let r2 := allocReuseLinear r1.1 r1.2.2 t2 fs2
    r1.2.1 = a ∧ r2.2.1 = h.nextAddr ∧ r2.2.1 ≠ r1.2.1 := by
  have halt : a < h.nextAddr := hwf.lt_nextAddr hs
  simp only [dropReuse, allocReuseLinear, allocReuse, allocFresh, hs, hrc, hsz, ↓reduceIte]
  exact ⟨trivial, trivial, by omega⟩

/-! ## 7. Necessity of Uniqueness (`rc == 1`) and Same-Size Guards -/
theorem rc_guard_necessary_for_alias_safety {h : Heap} (hwf : WellFormedHeap h)
    {a : Nat} {o : Obj} {newTag : Nat} {fields : List Val}
    (hs : h.store a = some o) (hshared : o.rc ≥ 2) (htag : newTag ≠ o.tag) :
    let uObj : Obj := { rc := 1, size := fields.length, tag := newTag, fields := fields }
    let hUnsound : Heap := { h with store := updateStore h.store a (some uObj) }
    (∃ oU, hUnsound.store a = some oU ∧ oU.tag ≠ o.tag) ∧
    (∃ oF, (stepFip h a newTag fields).1.store a = some oF ∧ oF.tag = o.tag) := by
  have hsafe := fip_shared_preserves_alias (tag := newTag) (fields := fields) hwf hs hshared
  exact ⟨⟨{ rc := 1, size := fields.length, tag := newTag, fields := fields },
    updateStore_eq _ _ _, htag⟩, ⟨{ o with rc := o.rc - 1 }, hsafe.2.1, rfl⟩⟩

theorem size_guard_necessary_for_liveWords_invariance {h : Heap} (hwf : WellFormedHeap h)
    {a : Nat} {o : Obj} {tag : Nat} {fields : List Val}
    (hs : h.store a = some o) (hrc : o.rc = 1) (hne : o.size ≠ fields.length) :
    liveWords (stepFip h a tag fields).1 ≠ liveWords h := by
  have hlw := (fip_reuse_size_mismatch_netAlloc_zero (tag := tag) (fields := fields)
    hwf hs hrc hne).2.2.2
  intro heq; rw [heq] at hlw; omega

end Zed.PerceusFipReuseSound
