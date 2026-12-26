/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Perceus Reference-Count Conservation Across ZABI v1 Shared-ZedRtContext
  Dynamic Library Boundaries (`verify/lean/zed_zabi_perceus_cross_dylib.lean`)
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/zed_zabi_perceus_cross_dylib.lean
-/
namespace ZedVerify.ZabiPerceusCrossDylib

/-! ## Part 1: ZABI v1 Handshake, Shared-ZedRtContext State & Accounting -/
abbrev DylibId := Nat
abbrev ObjId   := Nat
abbrev CtxId   := Nat
abbrev ZABI_V1 : Nat := 1

structure ZabiHeader where
  abiVersion : Nat
  ctxId : CtxId
  deriving DecidableEq, Repr

@[simp] def zabiCompatible (h1 h2 : ZabiHeader) : Bool :=
  (h1.abiVersion == ZABI_V1) && (h2.abiVersion == ZABI_V1) && (h1.ctxId == h2.ctxId)

structure Slot where
  live : Bool
  rc : Nat
  children : List ObjId
  deriving DecidableEq, Repr

abbrev leafSlot : Slot := { live := true,  rc := 1, children := [] }
abbrev deadSlot : Slot := { live := false, rc := 0, children := [] }
@[simp] def liveRc (s : Slot) : Nat := if s.live then s.rc else 0
def totalLiveRc : List Slot → Nat | [] => 0 | s :: rest => liveRc s + totalLiveRc rest
def countPred (p : α → Bool) : List α → Nat | [] => 0 | x :: xs => (if p x then 1 else 0) + countPred p xs
@[simp] def countObj (xs : List ObjId) (o : ObjId) : Nat := countPred (· == o) xs
@[simp] def countOwned (xs : List (DylibId × ObjId)) (o : ObjId) : Nat := countPred (fun e => e.2 == o) xs
@[simp] def countOwnedIn (xs : List (DylibId × ObjId)) (d : DylibId) (o : ObjId) : Nat := countPred (fun e => e.1 == d && e.2 == o) xs
@[simp] def countBorrows (bs : List (DylibId × DylibId × ObjId)) (o : ObjId) : Nat := countPred (fun e => e.2.2 == o) bs
@[simp] def countBorrowsFrom (bs : List (DylibId × DylibId × ObjId)) (d : DylibId) (o : ObjId) : Nat := countPred (fun e => e.1 == d && e.2.2 == o) bs
def countHeapRefs : List Slot → ObjId → Nat
  | [], _ => 0 | s :: rest, o => (if s.live then countObj s.children o else 0) + countHeapRefs rest o
def removeOne [BEq α] (target : α) : List α → Option (List α)
  | [] => none | x :: xs => if x == target then some xs else (removeOne target xs).map (x :: ·)

structure ZabiState where
  ctxId : CtxId
  headers : DylibId → ZabiHeader
  slots : List Slot
  owned : List (DylibId × ObjId)
  borrows : List (DylibId × DylibId × ObjId)

abbrev dylibValid (s : ZabiState) (d : DylibId) : Prop := s.headers d = { abiVersion := ZABI_V1, ctxId := s.ctxId }
abbrev ExactRC (s : ZabiState) : Prop :=
  ∀ o : ObjId, (match s.slots[o]? with | some sl => liveRc sl | none => 0) = countOwned s.owned o + countHeapRefs s.slots o
abbrev FreeClean (s : ZabiState) : Prop :=
  ∀ (o : ObjId) (sl : Slot), s.slots[o]? = some sl → sl.live = false → sl.rc = 0 ∧ sl.children = []
abbrev LivePositive (s : ZabiState) : Prop :=
  ∀ (o : ObjId) (sl : Slot), s.slots[o]? = some sl → sl.live = true → sl.rc ≥ 1
abbrev BorrowBacked (s : ZabiState) : Prop :=
  ∀ (d : DylibId) (o : ObjId), countBorrowsFrom s.borrows d o > 0 → countOwnedIn s.owned d o ≥ 1

structure WellFormed (s : ZabiState) : Prop where
  exactRC : ExactRC s
  freeClean : FreeClean s
  livePositive : LivePositive s
  borrowBacked : BorrowBacked s

/-! ## Part 2: Core Counting & Slot-Update Conservation Lemmas -/
theorem countPred_append (p : α → Bool) (xs ys : List α) : countPred p (xs ++ ys) = countPred p xs + countPred p ys := by
  induction xs with | nil => simp [countPred] | cons _ _ ih => simp [countPred, ih]; omega
theorem countPred_mono {p q : α → Bool} (h : ∀ x, p x = true → q x = true) (xs : List α) : countPred p xs ≤ countPred q xs := by
  induction xs with | nil => simp [countPred] | cons x _ ih => simp only [countPred]; cases hp : p x with | false => simp; omega | true => rw [h x hp]; simp; omega
theorem countPred_pos_of_mem {p : α → Bool} {a : α} {xs : List α} (hmem : a ∈ xs) (hp : p a = true) : countPred p xs ≥ 1 := by
  induction xs with | nil => cases hmem | cons _ _ ih => cases hmem with | head => simp [countPred, hp] | tail _ htl => have := ih htl; simp only [countPred]; omega
theorem countPred_removeOne [BEq α] [LawfulBEq α] {p : α → Bool} {a : α} {xs ys : List α}
    (h : removeOne a xs = some ys) : countPred p xs = countPred p ys + (if p a then 1 else 0) := by
  induction xs generalizing ys with
  | nil => simp [removeOne] at h
  | cons x tl ih =>
    simp only [removeOne] at h; split at h
    · rename_i heq; have hxa : x = a := beq_iff_eq.mp heq; subst hxa; injection h with hys; subst hys; simp [countPred]; omega
    · cases hrem : removeOne a tl with
      | none => rw [hrem] at h; simp at h
      | some tl' => rw [hrem] at h; simp at h; subst h; have := ih hrem; simp only [countPred]; omega
theorem countOwnedIn_le_countOwned (xs : List (DylibId × ObjId)) (d : DylibId) (o : ObjId) : countOwnedIn xs d o ≤ countOwned xs o :=
  countPred_mono (fun _ h => by simp at h; exact beq_iff_eq.mpr h.2) xs
theorem countOwned_map_const (d : DylibId) (cs : List ObjId) (o : ObjId) : countOwned (cs.map (fun c => (d, c))) o = countObj cs o := by
  induction cs with | nil => simp [countPred] | cons _ _ ih => simp [countPred] at ih ⊢; omega
theorem countBorrows_pos_iff_exists_from (bs : List (DylibId × DylibId × ObjId)) (o : ObjId) :
    countBorrows bs o > 0 ↔ ∃ c, countBorrowsFrom bs c o > 0 := by
  induction bs with
  | nil => simp [countPred]
  | cons hd tl ih =>
    rcases hd with ⟨c, e, x⟩; constructor
    · intro h; by_cases hxo : x = o
      · subst hxo; exact ⟨c, by simp [countPred]; omega⟩
      · simp [countPred, hxo] at h; obtain ⟨c', hc'⟩ := ih.mp h; exact ⟨c', by simp only [countBorrowsFrom, countPred] at hc' ⊢; omega⟩
    · rintro ⟨c', hc'⟩; by_cases hxo : x = o
      · subst hxo; simp [countPred]; omega
      · simp [countPred, hxo] at hc'; have htl := ih.mpr ⟨c', hc'⟩; simp only [countBorrows, countPred] at htl ⊢; omega
theorem totalLiveRc_set {slots : List Slot} {i : Nat} {old new : Slot} (h : slots[i]? = some old) :
    totalLiveRc (slots.set i new) + liveRc old = totalLiveRc slots + liveRc new := by
  induction slots generalizing i with
  | nil => simp at h
  | cons _ _ ih => cases i with
    | zero => simp at h; subst h; simp [List.set, totalLiveRc]; omega
    | succ _ => simp at h; have := ih h; simp only [List.set, totalLiveRc]; omega
theorem countHeapRefs_set {slots : List Slot} {i : Nat} {old new : Slot} (h : slots[i]? = some old) (o : ObjId) :
    countHeapRefs (slots.set i new) o + (if old.live then countObj old.children o else 0) =
    countHeapRefs slots o + (if new.live then countObj new.children o else 0) := by
  induction slots generalizing i with
  | nil => simp at h
  | cons _ _ ih => cases i with
    | zero => simp at h; subst h; simp [List.set, countHeapRefs]; omega
    | succ _ => simp at h; have := ih h; simp only [List.set, countHeapRefs]; omega
theorem countHeapRefs_append_leaf (slots : List Slot) (o : ObjId) : countHeapRefs (slots ++ [leafSlot]) o = countHeapRefs slots o := by
  induction slots with | nil => simp [countHeapRefs, countPred] | cons _ _ ih => simp [countHeapRefs, ih]
theorem countHeapRefs_pos_of_edge {slots : List Slot} {u o : ObjId} {sl : Slot}
    (hu : slots[u]? = some sl) (hlive : sl.live = true) (hmem : o ∈ sl.children) : countHeapRefs slots o ≥ 1 := by
  induction slots generalizing u with
  | nil => simp at hu
  | cons _ _ ih => cases u with
    | zero => simp at hu; subst hu; have := countPred_pos_of_mem hmem (p := (· == o)) (by simp); simp only [countHeapRefs, countObj, hlive, ↓reduceIte]; omega
    | succ _ => simp at hu; have := ih hu; simp only [countHeapRefs]; omega
theorem getElem?_set_eq {α : Type} {xs : List α} {i : Nat} {a b : α} (h : xs[i]? = some a) : (xs.set i b)[i]? = some b := by
  simp [(List.getElem?_eq_some_iff.mp h).1]
theorem getElem?_append_singleton {α : Type} (xs : List α) (a : α) (x : Nat) :
    (xs ++ [a])[x]? = if x < xs.length then xs[x]? else if x = xs.length then some a else none := by
  by_cases h1 : x < xs.length
  · simp [h1, List.getElem?_append_left h1]
  · by_cases h2 : x = xs.length
    · subst h2; simp
    · have hnone : (xs ++ [a])[x]? = none := List.getElem?_eq_none (by simp; omega); simp [h1, h2, hnone]

/-! ## Part 3: ZABI v1 Cross-Dylib Perceus Transition System -/
inductive ZabiOp where
  | allocLeaf (d : DylibId) | dup (d : DylibId) (o : ObjId) | ownedTransfer (src dst : DylibId) (o : ObjId)
  | borrowEnter (caller callee : DylibId) (o : ObjId) | borrowDup (caller callee : DylibId) (o : ObjId)
  | borrowExit (caller callee : DylibId) (o : ObjId) | dropNonZero (d : DylibId) (o : ObjId) | dropToZero (d : DylibId) (o : ObjId)
  deriving DecidableEq, Repr

abbrev borrowSafeAfterRemove (s : ZabiState) (d : DylibId) (o : ObjId) : Prop :=
  countBorrowsFrom s.borrows d o > 0 → countOwnedIn s.owned d o ≥ 2

inductive Step : ZabiState → ZabiOp → ZabiState → Prop where
  | allocLeaf {s : ZabiState} {d : DylibId} (hval : dylibValid s d) :
      Step s (.allocLeaf d) { s with slots := s.slots ++ [leafSlot], owned := (d, s.slots.length) :: s.owned }
  | dup {s : ZabiState} {d : DylibId} {o : ObjId} {sl : Slot}
      (hval : dylibValid s d) (hown : countOwnedIn s.owned d o ≥ 1) (hslot : s.slots[o]? = some sl) (hlive : sl.live = true) :
      Step s (.dup d o) { s with slots := s.slots.set o { sl with rc := sl.rc + 1 }, owned := (d, o) :: s.owned }
  | ownedTransfer {s : ZabiState} {src dst : DylibId} {o : ObjId} {owned' : List (DylibId × ObjId)}
      (hab : zabiCompatible (s.headers src) (s.headers dst) = true) (hsrc : dylibValid s src) (hdst : dylibValid s dst)
      (hrem : removeOne (src, o) s.owned = some owned') (hbor : borrowSafeAfterRemove s src o) :
      Step s (.ownedTransfer src dst o) { s with owned := (dst, o) :: owned' }
  | borrowEnter {s : ZabiState} {caller callee : DylibId} {o : ObjId}
      (hab : zabiCompatible (s.headers caller) (s.headers callee) = true) (hown : countOwnedIn s.owned caller o ≥ 1) :
      Step s (.borrowEnter caller callee o) { s with borrows := (caller, callee, o) :: s.borrows }
  | borrowDup {s : ZabiState} {caller callee : DylibId} {o : ObjId} {sl : Slot}
      (hab : zabiCompatible (s.headers caller) (s.headers callee) = true) (hmem : (caller, callee, o) ∈ s.borrows)
      (hslot : s.slots[o]? = some sl) (hlive : sl.live = true) :
      Step s (.borrowDup caller callee o) { s with slots := s.slots.set o { sl with rc := sl.rc + 1 }, owned := (callee, o) :: s.owned }
  | borrowExit {s : ZabiState} {caller callee : DylibId} {o : ObjId} {borrows' : List (DylibId × DylibId × ObjId)}
      (hrem : removeOne (caller, callee, o) s.borrows = some borrows') :
      Step s (.borrowExit caller callee o) { s with borrows := borrows' }
  | dropNonZero {s : ZabiState} {d : DylibId} {o : ObjId} {sl : Slot} {owned' : List (DylibId × ObjId)}
      (hval : dylibValid s d) (hslot : s.slots[o]? = some sl) (hlive : sl.live = true) (hrc : sl.rc ≥ 2)
      (hrem : removeOne (d, o) s.owned = some owned') (hbor : borrowSafeAfterRemove s d o) :
      Step s (.dropNonZero d o) { s with slots := s.slots.set o { sl with rc := sl.rc - 1 }, owned := owned' }
  | dropToZero {s : ZabiState} {d : DylibId} {o : ObjId} {sl : Slot} {owned' : List (DylibId × ObjId)}
      (hval : dylibValid s d) (hslot : s.slots[o]? = some sl) (hlive : sl.live = true) (hrc : sl.rc = 1)
      (hrem : removeOne (d, o) s.owned = some owned') (hbor : borrowSafeAfterRemove s d o) :
      Step s (.dropToZero d o) { s with slots := s.slots.set o deadSlot, owned := sl.children.map (fun c => (d, c)) ++ owned' }

inductive Steps : ZabiState → List ZabiOp → ZabiState → Prop where
  | nil (s : ZabiState) : Steps s [] s
  | cons {s1 s2 s3 : ZabiState} {op : ZabiOp} {ops : List ZabiOp} : Step s1 op s2 → Steps s2 ops s3 → Steps s1 (op :: ops) s3

/-! ## Part 4: Inductive Preservation of `WellFormed` -/
private theorem borrowBacked_after_remove {s : ZabiState} {d : DylibId} {o : ObjId} {owned' : List (DylibId × ObjId)}
    (hbb : BorrowBacked s) (hrem : removeOne (d, o) s.owned = some owned') (hbor : borrowSafeAfterRemove s d o) :
    ∀ d' x, countBorrowsFrom s.borrows d' x > 0 → countOwnedIn owned' d' x ≥ 1 := by
  intro d' x hbf; have hcur := hbb d' x hbf
  have hcnt := countPred_removeOne (p := fun e : DylibId × ObjId => e.1 == d' && e.2 == x) hrem
  simp only [countOwnedIn] at hcur ⊢
  by_cases hm : d = d' ∧ o = x
  · rcases hm with ⟨rfl, rfl⟩; have hge2 := hbor hbf; simp at hcnt hge2; omega
  · have hfalse : (d == d' && o == x) = false := by cases h1 : d == d' <;> cases h2 : o == x <;> simp_all
    simp [hfalse] at hcnt; omega
private theorem set_live_clean_pos {s : ZabiState} {i : ObjId} {sl : Slot} (newSl : Slot)
    (hwf : WellFormed s) (hslot : s.slots[i]? = some sl) (hlive : newSl.live = true) (hrc : newSl.rc ≥ 1) :
    (∀ (x : ObjId) (sl' : Slot), (s.slots.set i newSl)[x]? = some sl' → sl'.live = false → sl'.rc = 0 ∧ sl'.children = []) ∧
    (∀ (x : ObjId) (sl' : Slot), (s.slots.set i newSl)[x]? = some sl' → sl'.live = true → sl'.rc ≥ 1) :=
  ⟨fun x sl' hsl hdead => by
     by_cases hix : i = x
     · subst hix; rw [getElem?_set_eq hslot] at hsl; injection hsl with h; subst h; simp [hlive] at hdead
     · rw [List.getElem?_set_ne hix] at hsl; exact hwf.freeClean x sl' hsl hdead,
   fun x sl' hsl hlive' => by
     by_cases hix : i = x
     · subst hix; rw [getElem?_set_eq hslot] at hsl; injection hsl with h; subst h; exact hrc
     · rw [List.getElem?_set_ne hix] at hsl; exact hwf.livePositive x sl' hsl hlive'⟩
private theorem wellFormed_incRc {s : ZabiState} {d : DylibId} {o : ObjId} {sl : Slot}
    (hwf : WellFormed s) (hslot : s.slots[o]? = some sl) (hlive : sl.live = true) :
    WellFormed { s with slots := s.slots.set o { sl with rc := sl.rc + 1 }, owned := (d, o) :: s.owned } := by
  have ⟨hfc, hlp⟩ := set_live_clean_pos { sl with rc := sl.rc + 1 } hwf hslot hlive (by dsimp; omega)
  refine ⟨?_, hfc, hlp, fun d' x hbf => by have h := hwf.borrowBacked d' x hbf; simp only [countOwnedIn, countPred] at h ⊢; omega⟩
  intro x; have hx := hwf.exactRC x
  have hhr := countHeapRefs_set hslot x (new := { sl with rc := sl.rc + 1 }); dsimp only at hhr
  have hhr_eq : countHeapRefs (s.slots.set o { sl with rc := sl.rc + 1 }) x = countHeapRefs s.slots x := by omega
  rw [hhr_eq]; simp only [countOwned, countPred] at hx ⊢
  by_cases hox : o = x
  · subst hox; rw [getElem?_set_eq hslot, hslot] at *; simp [hlive] at hx ⊢; omega
  · rw [List.getElem?_set_ne hox]; simp [hox]; exact hx
theorem step_preserves_wellFormed {s s' : ZabiState} {op : ZabiOp} (hwf : WellFormed s) (hstep : Step s op s') : WellFormed s' := by
  cases hstep with
  | allocLeaf =>
    refine ⟨?_, ?_, ?_, fun d' x hbf => by have h := hwf.borrowBacked d' x hbf; simp only [countOwnedIn, countPred] at h ⊢; omega⟩
    · intro x; have hx := hwf.exactRC x
      rw [countHeapRefs_append_leaf, getElem?_append_singleton]; simp only [countOwned, countPred] at hx ⊢
      by_cases hlt : x < s.slots.length
      · have hne : s.slots.length ≠ x := Nat.ne_of_gt hlt; simp [hlt, hne] at hx ⊢; exact hx
      · by_cases heq : x = s.slots.length
        · subst heq; rw [List.getElem?_eq_none (Nat.le_refl _)] at hx; simp at hx ⊢; omega
        · have hne : s.slots.length ≠ x := fun h => heq h.symm
          have hnone : s.slots[x]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
          rw [hnone] at hx; simp [hlt, heq, hne]; exact hx
    · intro x sl hsl hdead; rw [getElem?_append_singleton] at hsl; split at hsl
      · exact hwf.freeClean x sl hsl hdead
      · split at hsl
        · injection hsl with h; subst h; simp at hdead
        · cases hsl
    · intro x sl hsl hlive; rw [getElem?_append_singleton] at hsl; split at hsl
      · exact hwf.livePositive x sl hsl hlive
      · split at hsl
        · injection hsl with h; subst h; simp
        · cases hsl
  | dup _ _ hslot hlive => exact wellFormed_incRc hwf hslot hlive
  | ownedTransfer _ _ _ hrem hbor =>
    refine ⟨?_, hwf.freeClean, hwf.livePositive, fun d' x hbf => by
      have h := borrowBacked_after_remove hwf.borrowBacked hrem hbor d' x hbf; simp only [countOwnedIn, countPred] at h ⊢; omega⟩
    intro x; have hx := hwf.exactRC x; have hco := countPred_removeOne (p := fun e : DylibId × ObjId => e.2 == x) hrem
    simp only [countOwned, countPred] at hx hco ⊢; omega
  | borrowEnter _ hown =>
    refine ⟨hwf.exactRC, hwf.freeClean, hwf.livePositive, fun d' x hbf => ?_⟩
    simp only [countBorrowsFrom, countPred] at hbf; split at hbf
    · rename_i hm; simp at hm; rcases hm with ⟨rfl, rfl⟩; exact hown
    · exact hwf.borrowBacked d' x (by simp only [countBorrowsFrom]; omega)
  | borrowDup _ _ hslot hlive => exact wellFormed_incRc hwf hslot hlive
  | borrowExit hrem =>
    refine ⟨hwf.exactRC, hwf.freeClean, hwf.livePositive, fun d' x hbf => ?_⟩
    have hcb := countPred_removeOne (p := fun e : DylibId × DylibId × ObjId => e.1 == d' && e.2.2 == x) hrem
    simp only [countBorrowsFrom] at hbf; exact hwf.borrowBacked d' x (by simp only [countBorrowsFrom]; omega)
  | @dropNonZero _ o sl _ _ hslot hlive hrc hrem hbor =>
    have ⟨hfc, hlp⟩ := set_live_clean_pos { sl with rc := sl.rc - 1 } hwf hslot hlive (by dsimp; omega)
    refine ⟨?_, hfc, hlp, borrowBacked_after_remove (s := s) hwf.borrowBacked hrem hbor⟩
    intro x; have hx := hwf.exactRC x; have hco := countPred_removeOne (p := fun e : DylibId × ObjId => e.2 == x) hrem
    have hhr := countHeapRefs_set hslot x (new := { sl with rc := sl.rc - 1 }); dsimp only at hhr
    have hhr_eq : countHeapRefs (s.slots.set o { sl with rc := sl.rc - 1 }) x = countHeapRefs s.slots x := by omega
    rw [hhr_eq]; simp only [countOwned] at hx ⊢
    by_cases hox : o = x
    · subst hox; rw [getElem?_set_eq hslot, hslot] at *; simp [hlive] at hx hco ⊢; omega
    · rw [List.getElem?_set_ne hox]; simp [hox] at hco; omega
  | @dropToZero _ o sl _ _ hslot hlive hrc hrem hbor =>
    refine ⟨?_, ?_, ?_, fun d' x hbf => by
      have h := borrowBacked_after_remove hwf.borrowBacked hrem hbor d' x hbf; simp only [countOwnedIn] at h ⊢; rw [countPred_append]; omega⟩
    · intro x; have hx := hwf.exactRC x; have hco := countPred_removeOne (p := fun e : DylibId × ObjId => e.2 == x) hrem
      have hhr := countHeapRefs_set hslot x (new := deadSlot)
      simp only [hlive, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at hhr; simp only [countOwned] at hx ⊢
      rw [countPred_append, show countPred (fun e : DylibId × ObjId => e.2 == x) _ = countObj sl.children x from countOwned_map_const _ _ x]
      by_cases hox : o = x
      · subst hox; rw [getElem?_set_eq hslot, hslot] at *; simp only [liveRc, hlive, hrc, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true] at hx hco ⊢; omega
      · rw [List.getElem?_set_ne hox]; simp [hox] at hco; omega
    · intro x sl' hsl hdead; by_cases hox : o = x
      · subst hox; rw [getElem?_set_eq hslot] at hsl; injection hsl with h; subst h; exact ⟨rfl, rfl⟩
      · rw [List.getElem?_set_ne hox] at hsl; exact hwf.freeClean x sl' hsl hdead
    · intro x sl' hsl hlive'; by_cases hox : o = x
      · subst hox; rw [getElem?_set_eq hslot] at hsl; injection hsl with h; subst h; simp at hlive'
      · rw [List.getElem?_set_ne hox] at hsl; exact hwf.livePositive x sl' hsl hlive'
theorem steps_preserves_wellFormed {s s' : ZabiState} {ops : List ZabiOp} (hwf : WellFormed s) (hsteps : Steps s ops s') : WellFormed s' := by
  induction hsteps with | nil _ => exact hwf | cons hstep _ ih => exact ih (step_preserves_wellFormed hwf hstep)

/-! ## Part 5: Conservation, Borrow Invariance & Zero-Dangling-Handle Theorems -/
theorem ownedTransfer_conserves_live_rc {s s' : ZabiState} {src dst : DylibId} {o : ObjId}
    (hwf : WellFormed s) (hstep : Step s (.ownedTransfer src dst o) s') :
    WellFormed s' ∧ totalLiveRc s'.slots = totalLiveRc s.slots ∧
    (∀ x : ObjId, s'.slots[x]? = s.slots[x]?) ∧ (∀ x : ObjId, countOwned s'.owned x = countOwned s.owned x) ∧
    (src ≠ dst → countOwnedIn s'.owned src o + 1 = countOwnedIn s.owned src o ∧
                 countOwnedIn s'.owned dst o = countOwnedIn s.owned dst o + 1) := by
  have hwf' := step_preserves_wellFormed hwf hstep
  cases hstep with
  | ownedTransfer _ _ _ hrem _ =>
    refine ⟨hwf', rfl, fun _ => rfl, ?_, ?_⟩
    · intro x; have hco := countPred_removeOne (p := fun e : DylibId × ObjId => e.2 == x) hrem; simp only [countOwned, countPred] at hco ⊢; omega
    · intro hne
      have hsrc := countPred_removeOne (p := fun e : DylibId × ObjId => e.1 == src && e.2 == o) hrem
      have hdst := countPred_removeOne (p := fun e : DylibId × ObjId => e.1 == dst && e.2 == o) hrem
      have h1 : (src == dst) = false := beq_false_of_ne hne
      have h2 : (dst == src) = false := beq_false_of_ne (Ne.symm hne)
      simp only [countOwnedIn, countPred, h1, h2, beq_self_eq_true, Bool.false_and, Bool.and_self, ↓reduceIte, Bool.false_eq_true] at hsrc hdst ⊢; omega
theorem borrowEnter_rc_invariant {s s' : ZabiState} {caller callee : DylibId} {o : ObjId} (hstep : Step s (.borrowEnter caller callee o) s') :
    s'.slots = s.slots ∧ totalLiveRc s'.slots = totalLiveRc s.slots ∧ s'.owned = s.owned := by cases hstep; exact ⟨rfl, rfl, rfl⟩
theorem borrowExit_rc_invariant {s s' : ZabiState} {caller callee : DylibId} {o : ObjId} (hstep : Step s (.borrowExit caller callee o) s') :
    s'.slots = s.slots ∧ totalLiveRc s'.slots = totalLiveRc s.slots ∧ s'.owned = s.owned := by cases hstep; exact ⟨rfl, rfl, rfl⟩
theorem borrowedCall_local_dup_drop_rc_invariant {s0 s1 s2 s3 s4 : ZabiState} {caller callee : DylibId} {o : ObjId}
    (h1 : Step s0 (.borrowEnter caller callee o) s1) (h2 : Step s1 (.borrowDup caller callee o) s2)
    (h3 : Step s2 (.dropNonZero callee o) s3) (h4 : Step s3 (.borrowExit caller callee o) s4) :
    totalLiveRc s4.slots = totalLiveRc s0.slots ∧ (∀ x : ObjId, s4.slots[x]? = s0.slots[x]?) := by
  cases h1
  match h2 with
  | @Step.borrowDup _ _ _ _ sl _ _ hslot hlive =>
    match h3 with
    | @Step.dropNonZero _ _ _ sl2 _ _ hslot2 _ _ _ _ =>
      cases h4; dsimp only at hslot hslot2 ⊢
      rw [getElem?_set_eq hslot] at hslot2; injection hslot2 with hsl; subst hsl
      cases sl with | mk lv rc cs =>
      simp only at hlive; subst hlive
      have htr1 := totalLiveRc_set hslot (new := { live := true, rc := rc + 1, children := cs })
      have htr2 := totalLiveRc_set (getElem?_set_eq hslot (b := { live := true, rc := rc + 1, children := cs }))
        (new := { live := true, rc := rc + 1 - 1, children := cs })
      simp only [liveRc, ↓reduceIte] at htr1 htr2
      refine ⟨by dsimp only; omega, fun x => ?_⟩
      by_cases hox : o = x
      · subst hox; rw [getElem?_set_eq (getElem?_set_eq hslot), hslot]; simp
      · rw [List.getElem?_set_ne hox, List.getElem?_set_ne hox]
theorem active_borrow_blocks_dropToZero {s : ZabiState} {d : DylibId} {o : ObjId}
    (hwf : WellFormed s) (hbor : countBorrows s.borrows o > 0) : ¬ ∃ s', Step s (.dropToZero d o) s' := by
  rintro ⟨_, hstep⟩
  match hstep with
  | @Step.dropToZero _ _ _ sl owned' _ hslot hlive hrc hrem hsafe =>
    obtain ⟨c, hc⟩ := (countBorrows_pos_iff_exists_from s.borrows o).mp hbor
    have hown_c := hwf.borrowBacked c o hc
    have hex := hwf.exactRC o; rw [hslot] at hex; simp only [liveRc, hlive, hrc, ↓reduceIte] at hex
    by_cases hdc : d = c
    · subst hdc; have hge2 := hsafe hc; have := countOwnedIn_le_countOwned s.owned d o; omega
    · have hco := countPred_removeOne (p := fun e : DylibId × ObjId => e.2 == o) hrem
      have hci := countPred_removeOne (p := fun e : DylibId × ObjId => e.1 == c && e.2 == o) hrem
      have hle' := countOwnedIn_le_countOwned owned' c o
      have hne : (d == c) = false := beq_false_of_ne hdc
      simp only [countOwned, countOwnedIn, hne, beq_self_eq_true, Bool.false_and, ↓reduceIte, Bool.false_eq_true] at hco hci hown_c hle' hex; omega

def IsRoot (s : ZabiState) (o : ObjId) : Prop := countOwned s.owned o > 0 ∨ countBorrows s.borrows o > 0
def HeapEdge (s : ZabiState) (u v : ObjId) : Prop := ∃ sl : Slot, s.slots[u]? = some sl ∧ sl.live = true ∧ v ∈ sl.children
inductive Reachable (s : ZabiState) : ObjId → Prop where
  | root {o : ObjId} : IsRoot s o → Reachable s o
  | step {u v : ObjId} : Reachable s u → HeapEdge s u v → Reachable s v
theorem zero_rc_not_reachable {s : ZabiState} {o : ObjId} {sl : Slot}
    (hwf : WellFormed s) (hslot : s.slots[o]? = some sl) (hzero : liveRc sl = 0) :
    countOwned s.owned o = 0 ∧ countBorrows s.borrows o = 0 ∧ (∀ u, ¬ HeapEdge s u o) ∧ ¬ Reachable s o := by
  have hex := hwf.exactRC o; rw [hslot] at hex; simp only [hzero] at hex
  have hown0 : countOwned s.owned o = 0 := by omega
  have hheap0 : countHeapRefs s.slots o = 0 := by omega
  have hbor0 : countBorrows s.borrows o = 0 := match hcb : countBorrows s.borrows o with
    | 0 => rfl
    | k + 1 => by
      obtain ⟨c, hc⟩ := (countBorrows_pos_iff_exists_from s.borrows o).mp (by omega)
      have h1 := hwf.borrowBacked c o hc; have h2 := countOwnedIn_le_countOwned s.owned c o; omega
  have hnoedge : ∀ u, ¬ HeapEdge s u o := by rintro u ⟨slu, hsu, hlu, hmem⟩; have := countHeapRefs_pos_of_edge hsu hlu hmem; omega
  have hnreach : ¬ Reachable s o := fun hr => by
    cases hr with | root hroot => rcases hroot with h1 | h2 <;> omega | step _ hedge => exact hnoedge _ hedge
  exact ⟨hown0, hbor0, hnoedge, hnreach⟩
theorem reachable_implies_live {s : ZabiState} {x : ObjId} (hwf : WellFormed s) (hrx : Reachable s x) :
    ∃ sl : Slot, s.slots[x]? = some sl ∧ sl.live = true ∧ sl.rc ≥ 1 := by
  have hpos : countOwned s.owned x + countHeapRefs s.slots x ≥ 1 := by
    cases hrx with
    | root hroot =>
      rcases hroot with h1 | h2
      · omega
      · obtain ⟨c, hc⟩ := (countBorrows_pos_iff_exists_from s.borrows x).mp h2
        have h1 := hwf.borrowBacked c x hc; have h2 := countOwnedIn_le_countOwned s.owned c x; omega
    | step _ hedge => rcases hedge with ⟨slu, hsu, hlu, hmem⟩; have := countHeapRefs_pos_of_edge hsu hlu hmem; omega
  have hex := hwf.exactRC x
  cases hget : s.slots[x]? with
  | none => simp [hget] at hex hpos; omega
  | some slx => cases hlivex : slx.live with
    | false => simp [hget, hlivex] at hex hpos; omega
    | true => exact ⟨slx, rfl, hlivex, hwf.livePositive x slx hget hlivex⟩
theorem dropToZero_zero_dangling_handles {s s' : ZabiState} {d : DylibId} {o : ObjId}
    (hwf : WellFormed s) (hstep : Step s (.dropToZero d o) s') :
    WellFormed s' ∧ s'.slots[o]? = some deadSlot ∧ totalLiveRc s'.slots + 1 = totalLiveRc s.slots ∧
    countOwned s'.owned o = 0 ∧ countBorrows s'.borrows o = 0 ∧ (∀ u, ¬ HeapEdge s' u o) ∧ ¬ Reachable s' o ∧
    (∀ x : ObjId, Reachable s' x → ∃ sl : Slot, s'.slots[x]? = some sl ∧ sl.live = true ∧ sl.rc ≥ 1) := by
  have hwf' := step_preserves_wellFormed hwf hstep
  cases hstep with
  | dropToZero _ hslot hlive hrc _ _ =>
    have hslot' : (s.slots.set o deadSlot)[o]? = some deadSlot := getElem?_set_eq hslot
    have htr := totalLiveRc_set hslot (new := deadSlot)
    simp only [liveRc, hlive, hrc, ↓reduceIte, Bool.false_eq_true] at htr
    obtain ⟨hown0, hbor0, hnoedge, hnreach⟩ := zero_rc_not_reachable hwf' hslot' rfl
    exact ⟨hwf', hslot', by omega, hown0, hbor0, hnoedge, hnreach, fun _ hr => reachable_implies_live hwf' hr⟩

/-! ## Part 6: Fail-Closed Negative Controls & Kernel-Checked Witness -/
theorem mismatched_ctx_blocks_transfer {s : ZabiState} {src dst : DylibId} {o : ObjId}
    (hne : (s.headers src).ctxId ≠ (s.headers dst).ctxId) : ¬ ∃ s', Step s (.ownedTransfer src dst o) s' := by
  rintro ⟨_, hstep⟩; cases hstep with | ownedTransfer hab => simp [zabiCompatible] at hab; exact hne hab.2
theorem wrong_abi_version_blocks_borrow {s : ZabiState} {caller callee : DylibId} {o : ObjId}
    (hbad : (s.headers callee).abiVersion ≠ ZABI_V1) : ¬ ∃ s', Step s (.borrowEnter caller callee o) s' := by
  rintro ⟨_, hstep⟩; cases hstep with | borrowEnter hab => simp [zabiCompatible] at hab; exact hbad hab.1.2

def initState : ZabiState :=
  { ctxId := 42, headers := fun _ => { abiVersion := ZABI_V1, ctxId := 42 }, slots := [], owned := [], borrows := [] }
theorem initState_wellFormed : WellFormed initState :=
  ⟨fun _ => rfl, fun _ _ h => by simp [initState] at h,
   fun _ _ h => by simp [initState] at h, fun _ _ h => by simp [initState, countPred] at h⟩
theorem witness_three_dylib_lifecycle :
    ∃ sFinal, Steps initState
        [ .allocLeaf 0, .ownedTransfer 0 1 0, .borrowEnter 1 2 0,
          .borrowDup 1 2 0, .dropNonZero 2 0, .borrowExit 1 2 0, .dropToZero 1 0 ] sFinal ∧
      WellFormed sFinal ∧ totalLiveRc sFinal.slots = 0 ∧ ¬ Reachable sFinal 0 := by
  let s1 : ZabiState := { initState with slots := [leafSlot], owned := [(0, 0)] }
  let s2 : ZabiState := { s1 with owned := [(1, 0)] }
  let s3 : ZabiState := { s2 with borrows := [(1, 2, 0)] }
  let s4 : ZabiState := { s3 with slots := [{ live := true, rc := 2, children := [] }], owned := [(2, 0), (1, 0)] }
  let s5 : ZabiState := { s4 with slots := [leafSlot], owned := [(1, 0)] }
  let s6 : ZabiState := { s5 with borrows := [] }
  let s7 : ZabiState := { s6 with slots := [deadSlot], owned := [] }
  have h1 : Step initState (.allocLeaf 0) s1 := Step.allocLeaf rfl
  have h2 : Step s1 (.ownedTransfer 0 1 0) s2 := Step.ownedTransfer rfl rfl rfl rfl (fun h => by simp [s1, initState, countPred] at h)
  have h3 : Step s2 (.borrowEnter 1 2 0) s3 := Step.borrowEnter rfl (by decide)
  have h4 : Step s3 (.borrowDup 1 2 0) s4 := Step.borrowDup (s := s3) (caller := 1) (callee := 2) (o := 0) rfl (by decide) rfl rfl
  have h5 : Step s4 (.dropNonZero 2 0) s5 := Step.dropNonZero (s := s4) (d := 2) (o := 0)
    (sl := { live := true, rc := 2, children := [] }) rfl rfl rfl (by decide) rfl (fun h => by simp [s4, s3, countPred] at h)
  have h6 : Step s5 (.borrowExit 1 2 0) s6 := Step.borrowExit rfl
  have h7 : Step s6 (.dropToZero 1 0) s7 := Step.dropToZero (s := s6) (d := 1) (o := 0) (sl := leafSlot)
    rfl rfl rfl rfl rfl (fun h => by simp [s6, countPred] at h)
  have hwf6 := steps_preserves_wellFormed initState_wellFormed
    (Steps.cons h1 (Steps.cons h2 (Steps.cons h3 (Steps.cons h4 (Steps.cons h5 (Steps.cons h6 (Steps.nil s6)))))))
  obtain ⟨hwf7, _, _, _, _, _, hnreach, _⟩ := dropToZero_zero_dangling_handles hwf6 h7
  exact ⟨s7, Steps.cons h1 (Steps.cons h2 (Steps.cons h3 (Steps.cons h4
    (Steps.cons h5 (Steps.cons h6 (Steps.cons h7 (Steps.nil s7))))))), hwf7, rfl, hnreach⟩

end ZedVerify.ZabiPerceusCrossDylib
