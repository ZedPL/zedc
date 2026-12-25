/-
  ZedVerify.FlatVecSetInlineFast — Zero-trust Lean 4 soundness proofs for inline
  `FlatVec` (`FlatI64`/`FlatF64`) `.set(idx, val)` Perceus fast-path lowering
  (`zed/selfhost/codegen/ssa_flat_vec.zed`, `zed/selfhost/codegen/ssa_flat_chain.zed`, `zed/selfhost/codegen/ssa_ump_elide.zed`,
  `zed/selfhost/codegen/ssa_flat_mut.zed`; `zed/selfhost/rt/flat_vec.zed`, `zed/selfhost/rt/flat_vec_prealloc.zed`):
  1. `unsigned_bounds_iff_signed_in_range`: signed `[0, len)` iff unsigned `<u len`.
  2. `inline_unique_inplace_equiv_ref`: `rc == 1` in-place store matches `refArraySet`
     in observable values and `liveCount` with `0` new allocations.
  3. `inline_shared_cow_preserves_aliases`: `rc > 1` CoW fallback matches `refArraySet`
     identically while leaving every alias and unrelated handle untouched.
  4. `oob_preserves_heap_and_returns_err`: OOB returns `#outOfBounds`, heap unchanged.
  5. Negative controls: `rc > 1` in-place alias corruption, negative-index OOB without
     unsigned check, and negative-length breakdown of unsigned bounds check.
-/

namespace ZedVerify.FlatVecSetInlineFast

/-! ## Section 1: FlatVec Heap Model (`FlatI64` / `FlatF64`) -/

inductive FlatKind where
  | flatI64 | flatF64
  deriving DecidableEq, Repr

/-- Runtime tag code matching `ObjTag::FlatI64 = 20`, `ObjTag::FlatF64 = 21`. -/
def FlatKind.tagCode : FlatKind → Nat
  | .flatI64 => 20 | .flatF64 => 21

/-- Heap-allocated flat unboxed array (`i64` values or canonical `f64` bits). -/
structure FlatObj where
  kind     : FlatKind
  data     : List Int
  rc       : Nat
  poisoned : Bool
  deriving DecidableEq, Repr

def FlatObj.isLive (o : FlatObj) : Bool := !o.poisoned && decide (o.rc > 0)
def FlatObj.decRc (o : FlatObj) : FlatObj :=
  { o with rc := o.rc - 1, poisoned := o.poisoned || (o.rc - 1 == 0) }
abbrev Handle := Nat

structure FlatHeap where
  objs   : List FlatObj
  allocs : Nat
  deriving DecidableEq, Repr

def countLive : List FlatObj → Nat
  | [] => 0
  | o :: rest => (if o.isLive then 1 else 0) + countLive rest

def FlatHeap.liveCount (h : FlatHeap) : Nat := countLive h.objs
def FlatHeap.readVal (h : FlatHeap) (p : Handle) : Option (FlatKind × List Int) :=
  match h.objs[p]? with
  | some o => if o.isLive then some (o.kind, o.data) else none
  | none => none
def FlatHeap.writeSlot (h : FlatHeap) (p : Handle) (o : FlatObj) : FlatHeap :=
  { h with objs := h.objs.set p o }
def FlatHeap.allocObj (h : FlatHeap) (o : FlatObj) : Handle × FlatHeap :=
  (h.objs.length, { objs := h.objs ++ [o], allocs := h.allocs + 1 })

inductive SetErr where
  | outOfBounds | invalidHandle
  deriving DecidableEq, Repr

inductive SetResult where
  | ok (res : Handle) (heap : FlatHeap)
  | err (code : SetErr) (heap : FlatHeap)
  deriving DecidableEq, Repr

/-! ## Section 2: Reference vs. Inline Fast-Path Semantics (and Buggy Controls) -/

def signedInBounds (idx : BitVec 64) (len : Nat) : Bool :=
  decide (0 ≤ idx.toInt) && decide (idx.toInt < (len : Int))
def unsignedInBounds (idx : BitVec 64) (len : Nat) : Bool := decide (idx.toNat < len)

/-- Functional reference semantics of `FlatVec.set(p, idx, val)`. -/
def refArraySet (h : FlatHeap) (p : Handle) (idx : BitVec 64) (val : Int) : SetResult :=
  match h.objs[p]? with
  | none => .err .invalidHandle h
  | some o =>
    if !o.isLive then .err .invalidHandle h
    else if signedInBounds idx o.data.length then
      let fresh : FlatObj := { kind := o.kind, data := o.data.set idx.toInt.toNat val, rc := 1, poisoned := false }
      let (newP, hAlloc) := (h.writeSlot p o.decRc).allocObj fresh
      .ok newP hAlloc
    else .err .outOfBounds h

/-- Inline Perceus fast-path lowering: unsigned `(idx.toNat < len)` + `rc == 1` in-place
    store (`0` allocations) vs. `rc > 1` CoW clone-and-write fallback. -/
def inlineFastArraySet (h : FlatHeap) (p : Handle) (idx : BitVec 64) (val : Int) : SetResult :=
  match h.objs[p]? with
  | none => .err .invalidHandle h
  | some o =>
    if !o.isLive then .err .invalidHandle h
    else if unsignedInBounds idx o.data.length then
      if o.rc == 1 then .ok p (h.writeSlot p { o with data := o.data.set idx.toNat val })
      else
        let fresh : FlatObj := { kind := o.kind, data := o.data.set idx.toNat val, rc := 1, poisoned := false }
        let (newP, hAlloc) := (h.writeSlot p o.decRc).allocObj fresh
        .ok newP hAlloc
    else .err .outOfBounds h

/-- Negative control: buggy lowering omitting the `rc == 1` uniqueness guard. -/
def buggyInplaceNoRcGuard (h : FlatHeap) (p : Handle) (idx : BitVec 64) (val : Int) : SetResult :=
  match h.objs[p]? with
  | none => .err .invalidHandle h
  | some o =>
    if !o.isLive then .err .invalidHandle h
    else if unsignedInBounds idx o.data.length then .ok p (h.writeSlot p { o with data := o.data.set idx.toNat val })
    else .err .outOfBounds h

/-- Negative control: signed `< len` without `0 ≤ idx` or unsigned cast. -/
def buggySignedLtOnly (idx : BitVec 64) (len : Nat) : Bool := decide (idx.toInt < (len : Int))

/-- Negative control: signed-`<` fast path writes before header `+24` on negative `idx`,
    poisoning the object instead of returning `#outOfBounds`. -/
def buggySetSignedLtOnly (h : FlatHeap) (p : Handle) (idx : BitVec 64) (val : Int) : SetResult :=
  match h.objs[p]? with
  | none => .err .invalidHandle h
  | some o =>
    if !o.isLive then .err .invalidHandle h
    else if buggySignedLtOnly idx o.data.length then
      if idx.toInt < 0 then .ok p (h.writeSlot p { o with poisoned := true })
      else .ok p (h.writeSlot p { o with data := o.data.set idx.toNat val })
    else .err .outOfBounds h

/-! ## Section 3: Bounds Equivalence & Heap Counting Lemmas -/

/-- Theorem 1: Signed range `0 ≤ idx < len` iff unsigned cast `idx.toNat < len.toNat`
    for any non-negative 64-bit length `len` (`0 ≤ len.toInt`). -/
theorem unsigned_bounds_iff_signed_in_range
    (idx len : BitVec 64) (hLen : 0 ≤ len.toInt) :
    (0 ≤ idx.toInt ∧ idx.toInt < len.toInt) ↔ idx.toNat < len.toNat := by
  have hltIdx : idx.toNat < 2 ^ 64 := idx.isLt
  have hltLen : len.toNat < 2 ^ 64 := len.isLt
  rw [BitVec.toInt_eq_toNat_cond len] at hLen ⊢
  refine Decidable.byCases (p := 2 * len.toNat < 2 ^ 64) (fun hL => ?_) (fun hL => ?_)
  · rw [ite_eq_left hL] at hLen ⊢
    rw [BitVec.toInt_eq_toNat_cond idx]
    refine Decidable.byCases (p := 2 * idx.toNat < 2 ^ 64) (fun hI => ?_) (fun hI => ?_)
    · rw [ite_eq_left hI]
      exact ⟨fun ⟨_, hlt⟩ => Int.ofNat_lt.mp hlt,
             fun hlt => ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hlt⟩⟩
    · rw [ite_eq_right hI]
      exact ⟨fun ⟨hge, _⟩ => by
               have h1 : (idx.toNat : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hltIdx
               omega,
             fun hlt => by omega⟩
  · rw [ite_eq_right hL] at hLen
    have h1 : (len.toNat : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hltLen; omega
/-- info: 'ZedVerify.FlatVecSetInlineFast.unsigned_bounds_iff_signed_in_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FlatVecSetInlineFast.unsigned_bounds_iff_signed_in_range

/-- Boolean equivalence `unsignedInBounds = signedInBounds` for `len ≤ 2^63` (`u32` headers). -/
theorem unsignedInBounds_eq_signedInBounds
    (idx : BitVec 64) (len : Nat) (hLen : len ≤ 2 ^ 63) :
    unsignedInBounds idx len = signedInBounds idx len := by
  have hltIdx : idx.toNat < 2 ^ 64 := idx.isLt
  unfold unsignedInBounds signedInBounds; rw [BitVec.toInt_eq_toNat_cond idx]
  refine Decidable.byCases (p := 2 * idx.toNat < 2 ^ 64) (fun hI => ?_) (fun hI => ?_)
  · rw [ite_eq_left hI, decide_eq_true (Int.natCast_nonneg idx.toNat), Bool.true_and]
    refine Decidable.byCases (p := idx.toNat < len) (fun h => ?_) (fun h => ?_)
    · rw [decide_eq_true h, decide_eq_true (Int.ofNat_lt.mpr h)]
    · rw [decide_eq_false h, decide_eq_false (fun h' => h (Int.ofNat_lt.mp h'))]
  · rw [ite_eq_right hI]
    have hneg : ¬ ((0 : Int) ≤ (idx.toNat : Int) - ((2 ^ 64 : Nat) : Int)) := by
      have h1 : (idx.toNat : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hltIdx; omega
    rw [decide_eq_false (by omega : ¬ (idx.toNat < len)), decide_eq_false hneg, Bool.false_and]
/-- info: 'ZedVerify.FlatVecSetInlineFast.unsignedInBounds_eq_signedInBounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FlatVecSetInlineFast.unsignedInBounds_eq_signedInBounds

theorem idx_toInt_toNat_eq_toNat
    (idx : BitVec 64) (len : Nat) (hLen : len ≤ 2 ^ 63) (hIn : idx.toNat < len) :
    idx.toInt.toNat = idx.toNat := by
  rw [BitVec.toInt_eq_toNat_of_lt (by omega : 2 * idx.toNat < 2 ^ 64)]; rfl
/-- info: 'ZedVerify.FlatVecSetInlineFast.idx_toInt_toNat_eq_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FlatVecSetInlineFast.idx_toInt_toNat_eq_toNat

theorem countLive_append (xs ys : List FlatObj) :
    countLive (xs ++ ys) = countLive xs + countLive ys := by
  induction xs with
  | nil => simp [countLive]
  | cons _ _ ih => simp only [List.cons_append, countLive, ih, Nat.add_assoc]
/-- info: 'ZedVerify.FlatVecSetInlineFast.countLive_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.FlatVecSetInlineFast.countLive_append

theorem countLive_set_same_live (xs : List FlatObj) (p : Nat) (o o' : FlatObj)
    (hp : xs[p]? = some o) (hl : o'.isLive = o.isLive) :
    countLive (xs.set p o') = countLive xs := by
  induction xs generalizing p with
  | nil => simp at hp
  | cons _ _ ih =>
    cases p with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hp; subst hp; simp only [List.set_cons_zero, countLive, hl]
    | succ k => simp only [List.getElem?_cons_succ] at hp; simp only [List.set_cons_succ, countLive, ih k hp]
/-- info: 'ZedVerify.FlatVecSetInlineFast.countLive_set_same_live' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.FlatVecSetInlineFast.countLive_set_same_live

theorem countLive_set_live_to_dead (xs : List FlatObj) (p : Nat) (o o' : FlatObj)
    (hp : xs[p]? = some o) (h1 : o.isLive = true) (h2 : o'.isLive = false) :
    countLive (xs.set p o') + 1 = countLive xs := by
  induction xs generalizing p with
  | nil => simp at hp
  | cons _ _ ih =>
    cases p with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp; subst hp
      simp only [List.set_cons_zero, countLive, h1, h2, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]; omega
    | succ k =>
      simp only [List.getElem?_cons_succ] at hp; simp only [List.set_cons_succ, countLive]
      have hsub := ih k hp; omega
/-- info: 'ZedVerify.FlatVecSetInlineFast.countLive_set_live_to_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FlatVecSetInlineFast.countLive_set_live_to_dead

theorem lt_length_of_getElem?_eq_some {α : Type} (xs : List α) (p : Nat) (o : α)
    (hp : xs[p]? = some o) : p < xs.length := by
  refine Decidable.byCases (p := p < xs.length) (fun h => h) (fun h => ?_)
  rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hp; contradiction
/-- info: 'ZedVerify.FlatVecSetInlineFast.lt_length_of_getElem?_eq_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.FlatVecSetInlineFast.lt_length_of_getElem?_eq_some

/-! ## Section 4: Core Soundness Theorems & Header Guard Equivalence -/

/-- Theorem 2: When `rc == 1` and `idx` is in bounds, in-place mutation produces the exact
    same observable values and `liveCount` as `refArraySet` with `0` new allocations. -/
theorem inline_unique_inplace_equiv_ref
    (h : FlatHeap) (p : Handle) (o : FlatObj) (idx : BitVec 64) (val : Int)
    (hp : h.objs[p]? = some o) (hNotPoisoned : o.poisoned = false) (hRc : o.rc = 1)
    (hLenMax : o.data.length ≤ 2 ^ 63)
    (hInBounds : 0 ≤ idx.toInt ∧ idx.toInt < (o.data.length : Int)) :
    ∃ resFast hFast resRef hRef,
      inlineFastArraySet h p idx val = .ok resFast hFast ∧
      refArraySet h p idx val = .ok resRef hRef ∧
      resFast = p ∧
      hFast.readVal resFast = hRef.readVal resRef ∧
      hFast.readVal resFast = some (o.kind, o.data.set idx.toNat val) ∧
      (∀ q : Handle, q < h.objs.length → q ≠ p →
        hFast.readVal q = hRef.readVal q ∧ hFast.readVal q = h.readVal q) ∧
      hFast.liveCount = hRef.liveCount ∧ hFast.liveCount = h.liveCount ∧
      hFast.allocs = h.allocs ∧ hRef.allocs = h.allocs + 1 ∧
      (hFast.objs[p]?).map (fun x => (x.rc, x.poisoned)) = some (1, false) := by
  have hpLt : p < h.objs.length := lt_length_of_getElem?_eq_some h.objs p o hp
  have hLive : o.isLive = true := by unfold FlatObj.isLive; rw [hNotPoisoned, hRc]; rfl
  have hSigned : signedInBounds idx o.data.length = true := by
    unfold signedInBounds; rw [decide_eq_true hInBounds.1, decide_eq_true hInBounds.2]; rfl
  have hUnsigned : unsignedInBounds idx o.data.length = true := by
    rw [unsignedInBounds_eq_signedInBounds idx o.data.length hLenMax, hSigned]
  have hIdxEq : idx.toInt.toNat = idx.toNat :=
    idx_toInt_toNat_eq_toNat idx o.data.length hLenMax (of_decide_eq_true hUnsigned)
  let updated : FlatObj := { o with data := o.data.set idx.toNat val }
  let fresh : FlatObj := { kind := o.kind, data := o.data.set idx.toNat val, rc := 1, poisoned := false }
  let hFast : FlatHeap := h.writeSlot p updated
  let hRef : FlatHeap := ((h.writeSlot p o.decRc).allocObj fresh).2
  have hUpdLive : updated.isLive = true := by
    dsimp only [updated, FlatObj.isLive]; rw [hNotPoisoned, hRc]; rfl
  have hSetLen : (h.objs.set p o.decRc).length = h.objs.length := List.length_set
  have hFastRead : hFast.readVal p = some (o.kind, o.data.set idx.toNat val) := by
    dsimp only [FlatHeap.readVal, hFast, FlatHeap.writeSlot]
    rw [List.getElem?_set_self hpLt]; dsimp only; rw [hUpdLive]; rfl
  have hRefRead : hRef.readVal h.objs.length = some (o.kind, o.data.set idx.toNat val) := by
    dsimp only [FlatHeap.readVal, hRef, FlatHeap.allocObj, FlatHeap.writeSlot]
    rw [List.getElem?_append_right (Nat.le_of_eq hSetLen), hSetLen, Nat.sub_self]; rfl
  have hFastLive : hFast.liveCount = h.liveCount :=
    countLive_set_same_live h.objs p o updated hp (by rw [hUpdLive, hLive])
  refine ⟨p, hFast, h.objs.length, hRef, ?_, ?_, rfl, by rw [hFastRead, hRefRead], hFastRead,
    ?_, ?_, hFastLive, rfl, rfl, ?_⟩
  · dsimp only [inlineFastArraySet, hFast, updated]; rw [hp]; dsimp only
    rw [hLive, hUnsigned, hRc]; rfl
  · dsimp only [refArraySet]; rw [hp]; dsimp only
    rw [hLive, hSigned, hIdxEq]; dsimp only [FlatHeap.allocObj, FlatHeap.writeSlot, hRef, fresh]
    rw [hSetLen]; rfl
  · intro q hqLt hqNe
    have hne : p ≠ q := fun hEq => hqNe hEq.symm
    have hFastQ : hFast.objs[q]? = h.objs[q]? := List.getElem?_set_ne hne
    have hRefQ : hRef.objs[q]? = h.objs[q]? := by
      dsimp only [hRef, FlatHeap.allocObj, FlatHeap.writeSlot]
      rw [List.getElem?_append_left (hSetLen.symm ▸ hqLt), List.getElem?_set_ne hne]
    simp only [FlatHeap.readVal, hFastQ, hRefQ, and_self]
  · have hDecDead : o.decRc.isLive = false := by
      unfold FlatObj.decRc FlatObj.isLive; rw [hNotPoisoned, hRc]; rfl
    have hRefLive : hRef.liveCount = h.liveCount := by
      dsimp only [FlatHeap.liveCount, hRef, FlatHeap.allocObj, FlatHeap.writeSlot]
      rw [countLive_append]; exact countLive_set_live_to_dead h.objs p o o.decRc hp hLive hDecDead
    rw [hFastLive, hRefLive]
  · dsimp only [hFast, FlatHeap.writeSlot]
    rw [List.getElem?_set_self hpLt]; dsimp only [Option.map, updated]; rw [hRc, hNotPoisoned]
/-- info: 'ZedVerify.FlatVecSetInlineFast.inline_unique_inplace_equiv_ref' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FlatVecSetInlineFast.inline_unique_inplace_equiv_ref

/-- Theorem 3: When `rc > 1`, CoW fallback yields the exact `refArraySet` result and
    preserves every pre-existing handle (all aliases to `p` and unrelated handles) untouched. -/
theorem inline_shared_cow_preserves_aliases
    (h : FlatHeap) (p : Handle) (o : FlatObj) (idx : BitVec 64) (val : Int)
    (hp : h.objs[p]? = some o) (hNotPoisoned : o.poisoned = false) (hRc : o.rc > 1)
    (hLenMax : o.data.length ≤ 2 ^ 63)
    (hInBounds : 0 ≤ idx.toInt ∧ idx.toInt < (o.data.length : Int)) :
    inlineFastArraySet h p idx val = refArraySet h p idx val ∧
    ∃ newP hPost,
      inlineFastArraySet h p idx val = .ok newP hPost ∧
      newP ≠ p ∧
      hPost.readVal newP = some (o.kind, o.data.set idx.toNat val) ∧
      hPost.readVal p = some (o.kind, o.data) ∧
      (hPost.objs[p]?).map (fun x => (x.rc, x.poisoned)) = some (o.rc - 1, false) ∧
      (∀ q : Handle, q < h.objs.length → hPost.readVal q = h.readVal q) ∧
      hPost.liveCount = h.liveCount + 1 ∧ hPost.allocs = h.allocs + 1 := by
  have hpLt : p < h.objs.length := lt_length_of_getElem?_eq_some h.objs p o hp
  have hRcNe1 : (o.rc == 1) = false := by
    cases hEq : (o.rc == 1) with
    | false => rfl | true => exact False.elim (Nat.ne_of_gt hRc (Nat.eq_of_beq_eq_true hEq))
  have hDecPos : o.rc - 1 > 0 := Nat.sub_pos_of_lt hRc
  have hDecNe0 : (o.rc - 1 == 0) = false := by
    cases hEq : (o.rc - 1 == 0) with
    | false => rfl | true => exact False.elim (Nat.ne_of_gt hDecPos (Nat.eq_of_beq_eq_true hEq))
  have hLive : o.isLive = true := by
    unfold FlatObj.isLive; rw [hNotPoisoned, decide_eq_true (Nat.lt_trans Nat.zero_lt_one hRc)]; rfl
  have hDecLive : o.decRc.isLive = true := by
    unfold FlatObj.decRc FlatObj.isLive; rw [hNotPoisoned, hDecNe0, decide_eq_true hDecPos]; rfl
  have hSigned : signedInBounds idx o.data.length = true := by
    unfold signedInBounds; rw [decide_eq_true hInBounds.1, decide_eq_true hInBounds.2]; rfl
  have hUnsigned : unsignedInBounds idx o.data.length = true := by
    rw [unsignedInBounds_eq_signedInBounds idx o.data.length hLenMax, hSigned]
  have hIdxEq : idx.toInt.toNat = idx.toNat :=
    idx_toInt_toNat_eq_toNat idx o.data.length hLenMax (of_decide_eq_true hUnsigned)
  let fresh : FlatObj := { kind := o.kind, data := o.data.set idx.toNat val, rc := 1, poisoned := false }
  let hPost : FlatHeap := ((h.writeSlot p o.decRc).allocObj fresh).2
  have hSetLen : (h.objs.set p o.decRc).length = h.objs.length := List.length_set
  have hFastEq : inlineFastArraySet h p idx val = .ok h.objs.length hPost := by
    dsimp only [inlineFastArraySet]; rw [hp]; dsimp only
    rw [hLive, hUnsigned, hRcNe1]; dsimp only [FlatHeap.allocObj, FlatHeap.writeSlot, hPost, fresh]
    rw [hSetLen]; rfl
  have hRefEq : refArraySet h p idx val = .ok h.objs.length hPost := by
    dsimp only [refArraySet]; rw [hp]; dsimp only
    rw [hLive, hSigned, hIdxEq]; dsimp only [FlatHeap.allocObj, FlatHeap.writeSlot, hPost, fresh]
    rw [hSetLen]; rfl
  have hReadP : hPost.readVal p = some (o.kind, o.data) := by
    dsimp only [FlatHeap.readVal, hPost, FlatHeap.allocObj, FlatHeap.writeSlot]
    rw [List.getElem?_append_left (hSetLen.symm ▸ hpLt), List.getElem?_set_self hpLt]
    dsimp only; rw [hDecLive]; rfl
  refine ⟨by rw [hFastEq, hRefEq], h.objs.length, hPost, hFastEq, Nat.ne_of_gt hpLt, ?_, hReadP,
    ?_, ?_, ?_, rfl⟩
  · dsimp only [FlatHeap.readVal, hPost, FlatHeap.allocObj, FlatHeap.writeSlot]
    rw [List.getElem?_append_right (Nat.le_of_eq hSetLen), hSetLen, Nat.sub_self]; rfl
  · dsimp only [hPost, FlatHeap.allocObj, FlatHeap.writeSlot]
    rw [List.getElem?_append_left (hSetLen.symm ▸ hpLt), List.getElem?_set_self hpLt]
    dsimp only [Option.map, FlatObj.decRc]; rw [hNotPoisoned, hDecNe0]; rfl
  · intro q hqLt
    refine Decidable.byCases (p := q = p) (fun hqp => ?_) (fun hqp => ?_)
    · subst hqp; rw [hReadP]; dsimp only [FlatHeap.readVal]; rw [hp]; dsimp only; rw [hLive]; rfl
    · have hne : p ≠ q := fun hEq => hqp hEq.symm
      dsimp only [FlatHeap.readVal, hPost, FlatHeap.allocObj, FlatHeap.writeSlot]
      rw [List.getElem?_append_left (hSetLen.symm ▸ hqLt), List.getElem?_set_ne hne]
  · dsimp only [FlatHeap.liveCount, hPost, FlatHeap.allocObj, FlatHeap.writeSlot]
    rw [countLive_append, countLive_set_same_live h.objs p o o.decRc hp (by rw [hDecLive, hLive])]; rfl
/-- info: 'ZedVerify.FlatVecSetInlineFast.inline_shared_cow_preserves_aliases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FlatVecSetInlineFast.inline_shared_cow_preserves_aliases

/-- Theorem 4: Out-of-bounds index leaves the heap unmodified and returns `#outOfBounds`. -/
theorem oob_preserves_heap_and_returns_err
    (h : FlatHeap) (p : Handle) (o : FlatObj) (idx : BitVec 64) (val : Int)
    (hp : h.objs[p]? = some o) (hLive : o.isLive = true) (hLenMax : o.data.length ≤ 2 ^ 63)
    (hOob : idx.toInt < 0 ∨ (o.data.length : Int) ≤ idx.toInt) :
    inlineFastArraySet h p idx val = .err .outOfBounds h ∧
    refArraySet h p idx val = .err .outOfBounds h := by
  have hSignedFalse : signedInBounds idx o.data.length = false := by
    unfold signedInBounds
    rcases hOob with hNeg | hGe
    · rw [decide_eq_false (by omega : ¬ (0 ≤ idx.toInt)), Bool.false_and]
    · rw [decide_eq_false (by omega : ¬ (idx.toInt < (o.data.length : Int))), Bool.and_false]
  have hUnsignedFalse : unsignedInBounds idx o.data.length = false := by
    rw [unsignedInBounds_eq_signedInBounds idx o.data.length hLenMax, hSignedFalse]
  exact ⟨by dsimp only [inlineFastArraySet]; rw [hp]; dsimp only; rw [hLive, hUnsignedFalse]; rfl,
         by dsimp only [refArraySet]; rw [hp]; dsimp only; rw [hLive, hSignedFalse]; rfl⟩
/-- info: 'ZedVerify.FlatVecSetInlineFast.oob_preserves_heap_and_returns_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FlatVecSetInlineFast.oob_preserves_heap_and_returns_err

/-- Theorem 5: Missing, freed, or poisoned handles return `#invalidHandle` leaving `h` intact. -/
theorem invalid_or_poisoned_preserves_heap
    (h : FlatHeap) (p : Handle) (idx : BitVec 64) (val : Int)
    (hBad : h.objs[p]? = none ∨ ∃ o, h.objs[p]? = some o ∧ o.isLive = false) :
    inlineFastArraySet h p idx val = .err .invalidHandle h ∧
    refArraySet h p idx val = .err .invalidHandle h := by
  rcases hBad with hNone | ⟨o, hp, hDead⟩
  · exact ⟨by dsimp only [inlineFastArraySet]; rw [hNone], by dsimp only [refArraySet]; rw [hNone]⟩
  · exact ⟨by dsimp only [inlineFastArraySet]; rw [hp]; dsimp only; rw [hDead]; rfl,
           by dsimp only [refArraySet]; rw [hp]; dsimp only; rw [hDead]; rfl⟩
/-- info: 'ZedVerify.FlatVecSetInlineFast.invalid_or_poisoned_preserves_heap' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.FlatVecSetInlineFast.invalid_or_poisoned_preserves_heap

/-- Theorem 6: Branchless combined `rc == 1 ∧ obj_tag == want` XOR/OR guard equivalence
    matching `zed/selfhost/codegen/ssa_ump_elide.zed`. -/
theorem combined_rc_tag_guard_iff (rc objTag wantTag : BitVec 64) :
    (((rc ^^^ 1#64) ||| (objTag ^^^ wantTag)) = 0#64) ↔ (rc = 1#64 ∧ objTag = wantTag) := by
  constructor
  · intro h; constructor <;> (
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hbit := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hbit
      cases h1 : rc.getLsbD i <;> cases h2 : (1#64).getLsbD i <;>
        cases h3 : objTag.getLsbD i <;> cases h4 : wantTag.getLsbD i <;>
        simp [h1, h2, h3, h4] at hbit ⊢)
  · intro ⟨hrc, htag⟩; subst hrc htag; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
/-- info: 'ZedVerify.FlatVecSetInlineFast.combined_rc_tag_guard_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FlatVecSetInlineFast.combined_rc_tag_guard_iff

/-- Theorem 7 (Total Equivalence): Across all valid flat-array paths, `inlineFastArraySet`
    agrees observationally with `refArraySet`, preserves `liveCount`, and never allocates more. -/
theorem inline_total_observational_equiv_ref
    (h : FlatHeap) (p : Handle) (idx : BitVec 64) (val : Int)
    (hLenOk : ∀ o, h.objs[p]? = some o → o.data.length ≤ 2 ^ 63) :
    (∃ e, inlineFastArraySet h p idx val = .err e h ∧ refArraySet h p idx val = .err e h) ∨
    (∃ rF hF rR hR,
      inlineFastArraySet h p idx val = .ok rF hF ∧ refArraySet h p idx val = .ok rR hR ∧
      hF.readVal rF = hR.readVal rR ∧ hF.liveCount = hR.liveCount ∧ hF.allocs ≤ hR.allocs ∧
      (∀ q : Handle, q < h.objs.length → q ≠ p → hF.readVal q = hR.readVal q)) := by
  cases hp : h.objs[p]? with
  | none => exact Or.inl ⟨.invalidHandle, invalid_or_poisoned_preserves_heap h p idx val (Or.inl hp)⟩
  | some o =>
    cases hLive : o.isLive with
    | false => exact Or.inl ⟨.invalidHandle, invalid_or_poisoned_preserves_heap h p idx val (Or.inr ⟨o, hp, hLive⟩)⟩
    | true =>
      have hLenMax : o.data.length ≤ 2 ^ 63 := hLenOk o hp
      have hNotPoisoned : o.poisoned = false := by
        unfold FlatObj.isLive at hLive; cases hpo : o.poisoned <;> simp [hpo] at hLive ⊢
      have hRcPos : o.rc > 0 := by
        unfold FlatObj.isLive at hLive; rw [hNotPoisoned] at hLive
        simp only [Bool.not_false, Bool.true_and] at hLive; exact of_decide_eq_true hLive
      refine Decidable.byCases (p := 0 ≤ idx.toInt) (fun hGe0 => ?_) (fun hLt0 =>
        Or.inl ⟨.outOfBounds, oob_preserves_heap_and_returns_err h p o idx val hp hLive hLenMax
          (Or.inl (Int.lt_of_not_ge hLt0))⟩)
      refine Decidable.byCases (p := idx.toInt < (o.data.length : Int)) (fun hLtLen => ?_) (fun hGeLen =>
        Or.inl ⟨.outOfBounds, oob_preserves_heap_and_returns_err h p o idx val hp hLive hLenMax
          (Or.inr (Int.not_lt.mp hGeLen))⟩)
      refine Decidable.byCases (p := o.rc = 1) (fun hRc1 => ?_) (fun hRcNe1 => ?_)
      · obtain ⟨rF, hF, rR, hR, hEqF, hEqR, _, hRead, _, hOther, hLiveEq, _, hAF, hAR, _⟩ :=
          inline_unique_inplace_equiv_ref h p o idx val hp hNotPoisoned hRc1 hLenMax ⟨hGe0, hLtLen⟩
        exact Or.inr ⟨rF, hF, rR, hR, hEqF, hEqR, hRead, hLiveEq, by omega,
          fun q hq hne => (hOther q hq hne).1⟩
      · obtain ⟨hEqBoth, newP, hPost, hEqF, _, _, _, _, _, _, _⟩ :=
          inline_shared_cow_preserves_aliases h p o idx val hp hNotPoisoned (by omega) hLenMax ⟨hGe0, hLtLen⟩
        exact Or.inr ⟨newP, hPost, newP, hPost, hEqF, hEqBoth.symm.trans hEqF,
          rfl, rfl, Nat.le_refl _, fun _ _ _ => rfl⟩
/-- info: 'ZedVerify.FlatVecSetInlineFast.inline_total_observational_equiv_ref' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FlatVecSetInlineFast.inline_total_observational_equiv_ref

/-! ## Section 5: Fail-Closed Negative Controls -/

/-- Negative Control 1: Writing in place when `rc = 2` silently corrupts the shared alias
    handle (`[10, 20, 30]` -> `[10, 99, 30]`), whereas `inlineFastArraySet` performs CoW. -/
theorem neg_ctrl_inplace_when_rc_gt_1_corrupts_alias :
    let h0 : FlatHeap := { objs := [{ kind := .flatI64, data := [10, 20, 30], rc := 2, poisoned := false }], allocs := 1 }
    let hBug : FlatHeap := { objs := [{ kind := .flatI64, data := [10, 99, 30], rc := 2, poisoned := false }], allocs := 1 }
    let hSafe : FlatHeap :=
      { objs := [{ kind := .flatI64, data := [10, 20, 30], rc := 1, poisoned := false },
                 { kind := .flatI64, data := [10, 99, 30], rc := 1, poisoned := false }], allocs := 2 }
    buggyInplaceNoRcGuard h0 0 1#64 99 = .ok 0 hBug ∧
    hBug.readVal 0 = some (.flatI64, [10, 99, 30]) ∧ hBug.readVal 0 ≠ h0.readVal 0 ∧
    inlineFastArraySet h0 0 1#64 99 = .ok 1 hSafe ∧ refArraySet h0 0 1#64 99 = .ok 1 hSafe ∧
    hSafe.readVal 0 = h0.readVal 0 := by decide
/-- info: 'ZedVerify.FlatVecSetInlineFast.neg_ctrl_inplace_when_rc_gt_1_corrupts_alias' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.FlatVecSetInlineFast.neg_ctrl_inplace_when_rc_gt_1_corrupts_alias

/-- Negative Control 2: Dropping the unsigned bounds check allows negative index `-1` to
    bypass signed `< len` and poison slot `0`, whereas `inlineFastArraySet` returns `#outOfBounds`. -/
theorem neg_ctrl_negative_idx_without_unsigned_check_oob :
    let h0 : FlatHeap := { objs := [{ kind := .flatF64, data := [10, 20, 30], rc := 1, poisoned := false }], allocs := 1 }
    let negIdx : BitVec 64 := BitVec.ofInt 64 (-1)
    let hPoisoned : FlatHeap := { objs := [{ kind := .flatF64, data := [10, 20, 30], rc := 1, poisoned := true }], allocs := 1 }
    buggySignedLtOnly negIdx 3 = true ∧ unsignedInBounds negIdx 3 = false ∧ signedInBounds negIdx 3 = false ∧
    buggySetSignedLtOnly h0 0 negIdx 42 = .ok 0 hPoisoned ∧ hPoisoned.readVal 0 = none ∧
    inlineFastArraySet h0 0 negIdx 42 = .err .outOfBounds h0 ∧
    refArraySet h0 0 negIdx 42 = .err .outOfBounds h0 := by decide
/-- info: 'ZedVerify.FlatVecSetInlineFast.neg_ctrl_negative_idx_without_unsigned_check_oob' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.FlatVecSetInlineFast.neg_ctrl_negative_idx_without_unsigned_check_oob

/-- Negative Control 3: Dropping `0 ≤ len.toInt` breaks the unsigned check (`len = -1`, `idx = 0`). -/
theorem neg_ctrl_negative_len_breaks_unsigned_check :
    let idx : BitVec 64 := 0#64
    let len : BitVec 64 := BitVec.ofInt 64 (-1)
    len.toInt < 0 ∧ idx.toNat < len.toNat ∧ ¬ (0 ≤ idx.toInt ∧ idx.toInt < len.toInt) := by decide
/-- info: 'ZedVerify.FlatVecSetInlineFast.neg_ctrl_negative_len_breaks_unsigned_check' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.FlatVecSetInlineFast.neg_ctrl_negative_len_breaks_unsigned_check

end ZedVerify.FlatVecSetInlineFast
