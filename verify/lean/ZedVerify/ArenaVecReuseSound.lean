/-
  ZedVerify.ArenaVecReuseSound — Zero-trust Lean 4 soundness proofs for Zed's
  unique-owner arena/vector in-place reuse (`ArenaVecReuse`):
  (a) Unique (`rc = 1`) in-place `set` (`i < len`) and `push` (`len < cap`) match
      pure functional CoW in observable list with zero allocation (`allocs' = allocs`).
  (b) Capacity doubling growth preserves exact prefix contents, `len' = len + 1`,
      `cap' ≥ len'`, `cap' ≥ 2 * cap`, all existing indices, and next-push reuse.
  (c) Negative controls: omitting the `rc = 1` guard when `rc ≥ 2` corrupts an
      aliased snapshot (`view alias' ≠ view alias`) for both `set` and `push`.
  (d) Out-of-bounds `i ≥ len` (including spare backing slots `len ≤ i < cap`)
      fails closed with `#outOfBounds` leaving the buffer untouched.
-/

namespace ZedVerify.ArenaVecReuseSound

/-! ## Section 1: Flat Arena/Vector Heap Model -/

structure FlatBuf where
  rc    : Nat
  len   : Nat
  cap   : Nat
  slots : List Int
  deriving DecidableEq, Repr

def FlatBuf.WellFormed (b : FlatBuf) : Prop := b.len ≤ b.cap ∧ b.slots.length = b.cap
def FlatBuf.isLive (b : FlatBuf) : Bool := decide (b.rc > 0)
def FlatBuf.decRc (b : FlatBuf) : FlatBuf := { b with rc := b.rc - 1 }
def FlatBuf.view (b : FlatBuf) : List Int := b.slots.take b.len
def grownCap (cap len : Nat) : Nat := max 4 (max (2 * cap) (len + 1))
def growSlots (pref : List Int) (v : Int) (newCap : Nat) : List Int :=
  pref ++ [v] ++ List.replicate (newCap - (pref.length + 1)) 0

abbrev Handle := Nat

structure Arena where
  bufs   : List FlatBuf
  allocs : Nat
  deriving DecidableEq, Repr

def Arena.view (a : Arena) (h : Handle) : Option (List Int) :=
  match a.bufs[h]? with
  | some b => if b.isLive then some b.view else none
  | none => none

def Arena.writeBuf (a : Arena) (h : Handle) (b : FlatBuf) : Arena := { a with bufs := a.bufs.set h b }
def Arena.cowAlloc (a : Arena) (p : Handle) (b fresh : FlatBuf) : Handle × Arena :=
  (a.bufs.length, { bufs := a.bufs.set p b.decRc ++ [fresh], allocs := a.allocs + 1 })

inductive ArenaErr where | outOfBounds | invalidHandle deriving DecidableEq, Repr
inductive ArenaRes where
  | ok (handle : Handle) (arena : Arena)
  | err (code : ArenaErr) (arena : Arena)
  deriving DecidableEq, Repr

/-- Postcondition for unique (`rc = 1`) zero-alloc in-place reuse matching pure CoW. -/
def UniqueReusePost (a : Arena) (p : Handle) (rReuse rCow : ArenaRes) (b' : FlatBuf)
    (exp : List Int) : Prop :=
  ∃ aR pC aC, rReuse = .ok p aR ∧ rCow = .ok pC aC ∧ aR.bufs[p]? = some b' ∧ b'.WellFormed ∧
    aR.view p = aC.view pC ∧ aR.view p = some exp ∧ aR.allocs = a.allocs ∧ aC.allocs = a.allocs + 1 ∧
    (∀ q : Handle, q < a.bufs.length → q ≠ p → aR.view q = aC.view q ∧ aR.view q = a.view q)

/-- Postcondition for shared (`rc ≥ 2`) CoW updates: fresh handle, alias intact, RC conserved. -/
def SharedCowPost (a : Arena) (p newP : Handle) (a' : Arena) (b : FlatBuf) (exp : List Int) : Prop :=
  newP ≠ p ∧ a'.view newP = some exp ∧ a'.view p = a.view p ∧
  (∀ q : Handle, q < a.bufs.length → a'.view q = a.view q) ∧
  (∃ bOld bNew, a'.bufs[p]? = some bOld ∧ a'.bufs[newP]? = some bNew ∧ bOld.rc + bNew.rc = b.rc) ∧
  a'.allocs = a.allocs + 1

/-- Total observational refinement: identical errors/views with no extra heap allocations. -/
def RefinesCow (a : Arena) (p : Handle) (rReuse rCow : ArenaRes) : Prop :=
  (∃ e, rReuse = .err e a ∧ rCow = .err e a) ∨
  (∃ hR aR hC aC, rReuse = .ok hR aR ∧ rCow = .ok hC aC ∧
    aR.view hR = aC.view hC ∧ aR.allocs ≤ aC.allocs ∧
    (∀ q : Handle, q < a.bufs.length → q ≠ p → aR.view q = aC.view q))

/-! ## Section 2: Pure CoW Specification, ArenaVecReuse, and Buggy Controls -/

def freshSetBuf (b : FlatBuf) (i : Nat) (v : Int) : FlatBuf :=
  { rc := 1, len := b.len, cap := b.len, slots := b.view.set i v }
def freshPushBuf (b : FlatBuf) (v : Int) : FlatBuf :=
  let c := grownCap b.cap b.len
  { rc := 1, len := b.len + 1, cap := c, slots := growSlots b.view v c }
def cowOk (a : Arena) (p : Handle) (b fresh : FlatBuf) : ArenaRes :=
  let r := a.cowAlloc p b fresh; .ok r.1 r.2
def withLive (a : Arena) (p : Handle) (f : FlatBuf → ArenaRes) : ArenaRes :=
  match a.bufs[p]? with
  | some b => if b.isLive then f b else .err .invalidHandle a
  | none => .err .invalidHandle a

def refCowSet (a : Arena) (p i : Nat) (v : Int) : ArenaRes :=
  withLive a p fun b =>
    if i < b.len then cowOk a p b (freshSetBuf b i v) else .err .outOfBounds a
def reuseSet (a : Arena) (p i : Nat) (v : Int) : ArenaRes :=
  withLive a p fun b =>
    if i < b.len then
      if b.rc = 1 then .ok p (a.writeBuf p { b with slots := b.slots.set i v })
      else cowOk a p b (freshSetBuf b i v)
    else .err .outOfBounds a
def refCowPush (a : Arena) (p : Handle) (v : Int) : ArenaRes :=
  withLive a p fun b => cowOk a p b (freshPushBuf b v)
def reusePush (a : Arena) (p : Handle) (v : Int) : ArenaRes :=
  withLive a p fun b =>
    if b.rc = 1 ∧ b.len < b.cap then
      .ok p (a.writeBuf p { b with len := b.len + 1, slots := b.slots.set b.len v })
    else cowOk a p b (freshPushBuf b v)
def buggySetNoRcGuard (a : Arena) (p i : Nat) (v : Int) : ArenaRes :=
  withLive a p fun b =>
    if i < b.len then .ok p (a.writeBuf p { b with slots := b.slots.set i v })
    else .err .outOfBounds a
def buggyPushNoRcGuard (a : Arena) (p : Handle) (v : Int) : ArenaRes :=
  withLive a p fun b =>
    if b.len < b.cap then
      .ok p (a.writeBuf p { b with len := b.len + 1, slots := b.slots.set b.len v })
    else cowOk a p b (freshPushBuf b v)

/-! ## Section 3: Core Buffer, Slot, and Arena Lemmas -/

private theorem take_set_eq_set_take : ∀ (xs : List Int) (n i : Nat) (v : Int),
    (xs.set i v).take n = (xs.take n).set i v
  | [], _, _, _ => by simp
  | _ :: _, 0, _, _ => by simp
  | _ :: _, _ + 1, 0, _ => by simp
  | _ :: xs, n + 1, i + 1, v => by simp [take_set_eq_set_take xs n i v]

private theorem take_succ_set_eq_append : ∀ (xs : List Int) (n : Nat) (v : Int),
    n < xs.length → (xs.set n v).take (n + 1) = xs.take n ++ [v]
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => by simp
  | _ :: xs, n + 1, v, h => by
    simp only [List.length_cons] at h
    simp [take_succ_set_eq_append xs n v (by omega)]

private theorem view_len_wf (b : FlatBuf) (hWf : b.WellFormed) : b.view.length = b.len := by
  unfold FlatBuf.view; rw [List.length_take, hWf.2]; exact Nat.min_eq_left hWf.1

private theorem writeBuf_props (a : Arena) (p : Handle) (b upd : FlatBuf)
    (hp : a.bufs[p]? = some b) (hUpdLive : upd.isLive = true) :
    (a.writeBuf p upd).bufs[p]? = some upd ∧ (a.writeBuf p upd).view p = some upd.view ∧
    (a.writeBuf p upd).allocs = a.allocs ∧
    (∀ q : Handle, q ≠ p → (a.writeBuf p upd).view q = a.view q) := by
  have hAt : (a.writeBuf p upd).bufs[p]? = some upd :=
    List.getElem?_set_self (List.getElem?_eq_some_iff.mp hp).1
  refine ⟨hAt, by dsimp only [Arena.view]; rw [hAt]; simp [hUpdLive], rfl, fun q hqNe => ?_⟩
  dsimp only [Arena.view, Arena.writeBuf]; rw [List.getElem?_set_ne (fun h => hqNe h.symm)]

private theorem cowAlloc_props (a : Arena) (p : Handle) (b fresh : FlatBuf)
    (hFLive : fresh.isLive = true) :
    let r := a.cowAlloc p b fresh
    r.2.bufs[r.1]? = some fresh ∧ r.2.view r.1 = some fresh.view ∧ r.2.allocs = a.allocs + 1 ∧
    (∀ q : Handle, q < a.bufs.length → q ≠ p → r.2.view q = a.view q) := by
  have hSetLen : (a.bufs.set p b.decRc).length = a.bufs.length := List.length_set
  have hAt : (a.cowAlloc p b fresh).2.bufs[(a.cowAlloc p b fresh).1]? = some fresh := by
    dsimp only [Arena.cowAlloc]
    rw [List.getElem?_append_right (Nat.le_of_eq hSetLen), hSetLen, Nat.sub_self]; rfl
  refine ⟨hAt, by dsimp only [Arena.view]; rw [hAt]; simp [hFLive], rfl, fun q hqLt hqNe => ?_⟩
  dsimp only [Arena.view, Arena.cowAlloc]
  rw [List.getElem?_append_left (hSetLen.symm ▸ hqLt), List.getElem?_set_ne (fun h => hqNe h.symm)]

private theorem unique_reuse_step (a : Arena) (p : Handle) (b upd fresh : FlatBuf)
    (rReuse rCow : ArenaRes) (exp : List Int)
    (hp : a.bufs[p]? = some b) (hUpdWf : upd.WellFormed) (hUpdLive : upd.isLive = true)
    (hFLive : fresh.isLive = true) (hUV : upd.view = exp) (hFV : fresh.view = exp)
    (hR : rReuse = .ok p (a.writeBuf p upd)) (hC : rCow = cowOk a p b fresh) :
    UniqueReusePost a p rReuse rCow upd exp := by
  obtain ⟨hAt, hUpdV, hUpdA, hUpdO⟩ := writeBuf_props a p b upd hp hUpdLive
  obtain ⟨_, hCowV, hCowA, hCowO⟩ := cowAlloc_props a p b fresh hFLive
  exact ⟨a.writeBuf p upd, (a.cowAlloc p b fresh).1, (a.cowAlloc p b fresh).2,
    hR, hC, hAt, hUpdWf, by rw [hUpdV, hUV, hCowV, hFV], by rw [hUpdV, hUV], hUpdA, hCowA,
    fun q hqLt hqNe => ⟨(hUpdO q hqNe).trans (hCowO q hqLt hqNe).symm, hUpdO q hqNe⟩⟩

private theorem cowAlloc_shared (a : Arena) (p : Handle) (b fresh : FlatBuf)
    (hp : a.bufs[p]? = some b) (hRc : b.rc ≥ 2) (hFRc : fresh.rc = 1) :
    SharedCowPost a p (a.cowAlloc p b fresh).1 (a.cowAlloc p b fresh).2 b fresh.view := by
  have hpLt : p < a.bufs.length := (List.getElem?_eq_some_iff.mp hp).1
  have hSetLen : (a.bufs.set p b.decRc).length = a.bufs.length := List.length_set
  obtain ⟨hAtN, hVN, hAl, hO⟩ := cowAlloc_props a p b fresh (by simp [FlatBuf.isLive, hFRc])
  have hAtP : (a.cowAlloc p b fresh).2.bufs[p]? = some b.decRc := by
    dsimp only [Arena.cowAlloc]
    rw [List.getElem?_append_left (hSetLen.symm ▸ hpLt), List.getElem?_set_self hpLt]
  have hVP : (a.cowAlloc p b fresh).2.view p = a.view p := by
    dsimp only [Arena.view]; rw [hAtP, hp]; dsimp only
    rw [show b.decRc.isLive = true by simp [FlatBuf.decRc, FlatBuf.isLive]; omega,
        show b.isLive = true by simp [FlatBuf.isLive]; omega]; rfl
  refine ⟨Nat.ne_of_gt hpLt, hVN, hVP, fun q hqLt => ?_,
    ⟨b.decRc, fresh, hAtP, hAtN, by dsimp only [FlatBuf.decRc]; omega⟩, hAl⟩
  by_cases hqp : q = p
  · exact hqp ▸ hVP
  · exact hO q hqLt hqp

private theorem freshSetBuf_props (b : FlatBuf) (i : Nat) (v : Int) (hbWf : b.WellFormed) :
    (freshSetBuf b i v).WellFormed ∧ (freshSetBuf b i v).isLive = true ∧
    (freshSetBuf b i v).view = b.view.set i v := by
  have hlen : (b.view.set i v).length = b.len := by rw [List.length_set, view_len_wf b hbWf]
  exact ⟨⟨Nat.le_refl b.len, hlen⟩, by simp [freshSetBuf, FlatBuf.isLive],
    List.take_of_length_le (Nat.le_of_eq hlen)⟩

private theorem freshPushBuf_props (b : FlatBuf) (v : Int) (hbWf : b.WellFormed) :
    (freshPushBuf b v).WellFormed ∧ (freshPushBuf b v).isLive = true ∧
    (freshPushBuf b v).view = b.view ++ [v] := by
  have hvl := view_len_wf b hbWf
  have hCapGe : b.len + 1 ≤ grownCap b.cap b.len := by unfold grownCap; omega
  have hSLen : (growSlots b.view v (grownCap b.cap b.len)).length = grownCap b.cap b.len := by
    unfold growSlots; simp only [List.length_append, List.length_singleton, List.length_replicate, hvl]; omega
  refine ⟨⟨hCapGe, hSLen⟩, by simp [freshPushBuf, FlatBuf.isLive], ?_⟩
  unfold FlatBuf.view freshPushBuf growSlots; dsimp only
  have hlen : (b.view ++ [v]).length = b.len + 1 := by simp [hvl]
  rw [List.take_append_of_le_length (Nat.le_of_eq hlen.symm)]
  exact List.take_of_length_le (Nat.le_of_eq hlen)

private theorem withLive_refines (a : Arena) (p : Handle) (f g : FlatBuf → ArenaRes)
    (hLive : ∀ b, a.bufs[p]? = some b → b.isLive = true → RefinesCow a p (f b) (g b)) :
    RefinesCow a p (withLive a p f) (withLive a p g) := by
  unfold withLive
  cases hp : a.bufs[p]? with
  | none => exact Or.inl ⟨.invalidHandle, rfl, rfl⟩
  | some b =>
    cases hl : b.isLive with
    | false => exact Or.inl ⟨.invalidHandle, by simp [hl], by simp [hl]⟩
    | true => simpa [hl] using hLive b hp hl

private theorem refines_of_unique {a : Arena} {p : Handle} {rR rC : ArenaRes} {b' : FlatBuf}
    {exp : List Int} (h : UniqueReusePost a p rR rC b' exp) : RefinesCow a p rR rC := by
  obtain ⟨aR, rC', aC, hR, hC, _, _, hV, _, hAR, hAC, hO⟩ := h
  exact Or.inr ⟨p, aR, rC', aC, hR, hC, hV, by omega, fun q hq hne => (hO q hq hne).1⟩

/-! ## Section 4: Core Soundness Theorems -/

/-- Theorem 1 (Spec (a) - Set): Unique `set` at `i < len` matches CoW with `0` allocations. -/
theorem reuse_set_unique_equiv_cow
    (a : Arena) (p i : Nat) (b : FlatBuf) (v : Int)
    (hp : a.bufs[p]? = some b) (hbWf : b.WellFormed) (hRc : b.rc = 1) (hi : i < b.len) :
    UniqueReusePost a p (reuseSet a p i v) (refCowSet a p i v)
      { b with slots := b.slots.set i v } (b.view.set i v) := by
  have hLive : b.isLive = true := by simp [FlatBuf.isLive, hRc]
  obtain ⟨_, hFLive, hFV⟩ := freshSetBuf_props b i v hbWf
  exact unique_reuse_step a p b { b with slots := b.slots.set i v } (freshSetBuf b i v) _ _ _
    hp ⟨hbWf.1, by simp [hbWf.2]⟩ (by simp [FlatBuf.isLive, hRc]) hFLive
    (take_set_eq_set_take b.slots b.len i v) hFV
    (by simp [reuseSet, withLive, hp, hLive, hi, hRc])
    (by simp [refCowSet, withLive, hp, hLive, hi])

/-- Theorem 2 (Spec (a) - Push): Unique `push` within `len < cap` matches CoW with `0` allocs. -/
theorem reuse_push_unique_in_cap_equiv_cow
    (a : Arena) (p : Handle) (b : FlatBuf) (v : Int)
    (hp : a.bufs[p]? = some b) (hbWf : b.WellFormed) (hRc : b.rc = 1) (hCap : b.len < b.cap) :
    let upd : FlatBuf := { b with len := b.len + 1, slots := b.slots.set b.len v }
    UniqueReusePost a p (reusePush a p v) (refCowPush a p v) upd (b.view ++ [v]) ∧
    upd.len = b.len + 1 ∧ upd.cap = b.cap ∧ (∀ j, j < b.len → upd.slots[j]? = b.slots[j]?) := by
  have hLive : b.isLive = true := by simp [FlatBuf.isLive, hRc]
  obtain ⟨_, hFLive, hFV⟩ := freshPushBuf_props b v hbWf
  refine ⟨unique_reuse_step a p b _ (freshPushBuf b v) _ _ _ hp
    ⟨Nat.succ_le_of_lt hCap, by simp [hbWf.2]⟩ (by simp [FlatBuf.isLive, hRc]) hFLive
    (take_succ_set_eq_append b.slots b.len v (hbWf.2.symm ▸ hCap)) hFV
    (by simp [reusePush, withLive, hp, hLive, hRc, hCap])
    (by simp [refCowPush, withLive, hp, hLive]),
    rfl, rfl, fun j hj => List.getElem?_set_ne (Nat.ne_of_gt hj)⟩

/-- Theorem 3 (Spec (b) - Doubling Bounds): `grownCap ≥ 4, 2*cap, len+1` and strict spare room. -/
theorem grown_cap_doubling_bounds (cap len : Nat) :
    4 ≤ grownCap cap len ∧ 2 * cap ≤ grownCap cap len ∧
    len + 1 ≤ grownCap cap len ∧ cap + 1 < grownCap cap cap := by
  unfold grownCap; omega

/-- Theorem 4 (Spec (b) - Growth): Doubling growth preserves prefix, `len'`, `cap'`, and indices. -/
theorem reuse_push_grow_preserves_prefix_and_bounds
    (a : Arena) (p : Handle) (b : FlatBuf) (v : Int)
    (hp : a.bufs[p]? = some b) (hbWf : b.WellFormed) (hLive : b.isLive = true)
    (hFull : b.len = b.cap) :
    ∃ newP a' b',
      reusePush a p v = .ok newP a' ∧ refCowPush a p v = .ok newP a' ∧
      a'.bufs[newP]? = some b' ∧ b'.rc = 1 ∧ b'.len = b.len + 1 ∧
      b'.cap ≥ b'.len ∧ b'.cap ≥ 2 * b.cap ∧ b'.cap ≥ 4 ∧ b'.len < b'.cap ∧
      b'.WellFormed ∧ b'.view = b.view ++ [v] ∧
      (∀ j, j < b.len → b'.view[j]? = b.view[j]? ∧ b'.slots[j]? = b.slots[j]?) ∧
      b'.view[b.len]? = some v ∧ a'.allocs = a.allocs + 1 := by
  have hvl := view_len_wf b hbWf
  have hB := grown_cap_doubling_bounds b.cap b.len
  obtain ⟨hFWf, hFLive, hFView⟩ := freshPushBuf_props b v hbWf
  obtain ⟨hAtNew, _, hAllocs, _⟩ := cowAlloc_props a p b (freshPushBuf b v) hFLive
  refine ⟨_, _, freshPushBuf b v,
    by simp [reusePush, withLive, hp, hLive, show ¬ (b.len < b.cap) by omega, cowOk],
    by simp [refCowPush, withLive, hp, hLive, cowOk],
    hAtNew, rfl, rfl, hB.2.2.1, hB.2.1, hB.1,
    by dsimp only [freshPushBuf]; rw [hFull]; exact hB.2.2.2, hFWf, hFView, fun j hj => ?_,
    by rw [hFView, List.getElem?_append_right (Nat.le_of_eq hvl), hvl, Nat.sub_self]; rfl, hAllocs⟩
  have hjv : j < b.view.length := by omega
  refine ⟨by rw [hFView, List.getElem?_append_left hjv], ?_⟩
  dsimp only [freshPushBuf, growSlots]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left hjv]
  exact List.getElem?_take_of_lt hj

/-- Theorem 5 (Spec (b)+(a)): The push immediately after growth runs in-place (`0` allocs). -/
theorem reuse_push_after_grow_fits_zero_alloc
    (a : Arena) (p : Handle) (b : FlatBuf) (v1 v2 : Int)
    (hp : a.bufs[p]? = some b) (hbWf : b.WellFormed) (hLive : b.isLive = true)
    (hFull : b.len = b.cap) :
    ∃ p1 a1 a2,
      reusePush a p v1 = .ok p1 a1 ∧ reusePush a1 p1 v2 = .ok p1 a2 ∧
      a2.allocs = a1.allocs ∧ a2.view p1 = some (b.view ++ [v1, v2]) := by
  obtain ⟨p1, a1, b1, hP1, _, hAt1, hRc1, _, _, _, _, hCap1, hWf1, hV1, _, _, _⟩ :=
    reuse_push_grow_preserves_prefix_and_bounds a p b v1 hp hbWf hLive hFull
  obtain ⟨⟨a2, _, _, hP2, _, _, _, _, hV2, hA2, _, _⟩, _, _, _⟩ :=
    reuse_push_unique_in_cap_equiv_cow a1 p1 b1 v2 hAt1 hWf1 hRc1 hCap1
  exact ⟨p1, a1, a2, hP1, hP2, hA2, by rw [hV2, hV1]; simp [List.append_assoc]⟩

/-- Theorem 6: Shared (`rc ≥ 2`) `set` equals CoW, preserves alias `p`, and conserves RC. -/
theorem reuse_set_shared_preserves_alias
    (a : Arena) (p i : Nat) (b : FlatBuf) (v : Int)
    (hp : a.bufs[p]? = some b) (hbWf : b.WellFormed) (hRc : b.rc ≥ 2) (hi : i < b.len) :
    reuseSet a p i v = refCowSet a p i v ∧
    ∃ newP a', reuseSet a p i v = .ok newP a' ∧ SharedCowPost a p newP a' b (b.view.set i v) := by
  have hLive : b.isLive = true := by simp [FlatBuf.isLive]; omega
  have hPost := cowAlloc_shared a p b (freshSetBuf b i v) hp hRc rfl
  rw [(freshSetBuf_props b i v hbWf).2.2] at hPost
  have hR : reuseSet a p i v = cowOk a p b (freshSetBuf b i v) := by
    simp [reuseSet, withLive, hp, hLive, hi, show b.rc ≠ 1 by omega]
  exact ⟨hR.trans (by simp [refCowSet, withLive, hp, hLive, hi]), _, _, hR, hPost⟩

/-- Theorem 7: Shared (`rc ≥ 2`) `push` equals CoW, preserves alias `p`, and conserves RC. -/
theorem reuse_push_shared_preserves_alias
    (a : Arena) (p : Handle) (b : FlatBuf) (v : Int)
    (hp : a.bufs[p]? = some b) (hbWf : b.WellFormed) (hRc : b.rc ≥ 2) :
    reusePush a p v = refCowPush a p v ∧
    ∃ newP a', reusePush a p v = .ok newP a' ∧ SharedCowPost a p newP a' b (b.view ++ [v]) := by
  have hLive : b.isLive = true := by simp [FlatBuf.isLive]; omega
  have hPost := cowAlloc_shared a p b (freshPushBuf b v) hp hRc rfl
  rw [(freshPushBuf_props b v hbWf).2.2] at hPost
  have hR : reusePush a p v = cowOk a p b (freshPushBuf b v) := by
    simp [reusePush, withLive, hp, hLive, show b.rc ≠ 1 by omega]
  exact ⟨hR.trans (by simp [refCowPush, withLive, hp, hLive]), _, _, hR, hPost⟩

/-- Theorem 8 (Spec (d) - OOB): Any `i ≥ len` (including spare slots) returns `#outOfBounds`. -/
theorem oob_set_fails_closed
    (a : Arena) (p i : Nat) (b : FlatBuf) (v : Int)
    (hp : a.bufs[p]? = some b) (hLive : b.isLive = true) (hOob : i ≥ b.len) :
    reuseSet a p i v = .err .outOfBounds a ∧ refCowSet a p i v = .err .outOfBounds a := by
  have hNotLt : ¬ (i < b.len) := Nat.not_lt_of_ge hOob
  exact ⟨by simp [reuseSet, withLive, hp, hLive, hNotLt], by simp [refCowSet, withLive, hp, hLive, hNotLt]⟩

/-- Theorem 9: Missing or freed (`rc = 0`) handles fail closed with `#invalidHandle`. -/
theorem invalid_handle_fails_closed
    (a : Arena) (p i : Nat) (v : Int)
    (hBad : a.bufs[p]? = none ∨ ∃ b, a.bufs[p]? = some b ∧ b.isLive = false) :
    reuseSet a p i v = .err .invalidHandle a ∧ refCowSet a p i v = .err .invalidHandle a ∧
    reusePush a p v = .err .invalidHandle a ∧ refCowPush a p v = .err .invalidHandle a := by
  rcases hBad with hNone | ⟨b, hp, hDead⟩
  · simp [reuseSet, refCowSet, reusePush, refCowPush, withLive, hNone]
  · simp [reuseSet, refCowSet, reusePush, refCowPush, withLive, hp, hDead]

/-- Theorem 10 (Total Equivalence - Set): `reuseSet` refines `refCowSet` across all inputs. -/
theorem reuse_set_total_equiv_cow
    (a : Arena) (p i : Nat) (v : Int) (hWf : ∀ b, a.bufs[p]? = some b → b.WellFormed) :
    RefinesCow a p (reuseSet a p i v) (refCowSet a p i v) := by
  refine withLive_refines a p _ _ fun b hp hLive => ?_
  by_cases hi : i < b.len
  · by_cases hRc1 : b.rc = 1
    · simpa [reuseSet, refCowSet, withLive, hp, hLive] using
        refines_of_unique (reuse_set_unique_equiv_cow a p i b v hp (hWf b hp) hRc1 hi)
    · let cow := a.cowAlloc p b (freshSetBuf b i v)
      exact Or.inr ⟨cow.1, cow.2, cow.1, cow.2, by simp [hi, hRc1, cowOk, cow],
        by simp [hi, cowOk, cow], rfl, Nat.le_refl _, fun _ _ _ => rfl⟩
  · exact Or.inl ⟨.outOfBounds, by simp [hi], by simp [hi]⟩

/-- Theorem 11 (Total Equivalence - Push): `reusePush` refines `refCowPush` across all inputs. -/
theorem reuse_push_total_equiv_cow
    (a : Arena) (p : Handle) (v : Int) (hWf : ∀ b, a.bufs[p]? = some b → b.WellFormed) :
    RefinesCow a p (reusePush a p v) (refCowPush a p v) := by
  refine withLive_refines a p _ _ fun b hp hLive => ?_
  by_cases hIn : b.rc = 1 ∧ b.len < b.cap
  · simpa [reusePush, refCowPush, withLive, hp, hLive] using
      refines_of_unique (reuse_push_unique_in_cap_equiv_cow a p b v hp (hWf b hp) hIn.1 hIn.2).1
  · let cow := a.cowAlloc p b (freshPushBuf b v)
    exact Or.inr ⟨cow.1, cow.2, cow.1, cow.2, by simp [hIn, cowOk, cow],
      by simp [cowOk, cow], rfl, Nat.le_refl _, fun _ _ _ => rfl⟩

/-! ## Section 5: Fail-Closed Negative Controls -/

/-- Theorem 12 (Spec (c)): Unguarded in-place `set` at `rc ≥ 2` corrupts any alias (`v ≠ old`). -/
theorem neg_inplace_set_rc_ge_2_corrupts_any_alias
    (a : Arena) (alias i : Nat) (b : FlatBuf) (old v : Int)
    (hp : a.bufs[alias]? = some b) (hWf : b.WellFormed) (hRc : b.rc ≥ 2)
    (hi : i < b.len) (hOld : b.slots[i]? = some old) (hNe : v ≠ old) :
    ∃ aBug, buggySetNoRcGuard a alias i v = .ok alias aBug ∧ aBug.view alias ≠ a.view alias := by
  have hLive : b.isLive = true := by simp [FlatBuf.isLive]; omega
  let upd : FlatBuf := { b with slots := b.slots.set i v }
  refine ⟨a.writeBuf alias upd, by simp [buggySetNoRcGuard, withLive, hp, hLive, hi, upd], fun hEq => ?_⟩
  have hW := (writeBuf_props a alias b upd hp (by simp [upd, FlatBuf.isLive]; omega)).2.1
  rw [hW, show upd.view = b.view.set i v from take_set_eq_set_take b.slots b.len i v,
    show a.view alias = some b.view by simp [Arena.view, hp, hLive], Option.some.injEq] at hEq
  have hAtI := congrArg (fun xs => xs[i]?) hEq
  rw [List.getElem?_set_self (by rw [view_len_wf b hWf]; exact hi),
    FlatBuf.view, List.getElem?_take_of_lt hi, hOld] at hAtI
  exact hNe (Option.some.inj hAtI)

/-- Theorem 13 (Spec (c)): Concrete `rc = 2` alias corruption counterexample (`set` and `push`). -/
theorem neg_ctrl_rc_ge_2_counterexample :
    let alias : Handle := 0
    let a0 : Arena := { bufs := [{ rc := 2, len := 3, cap := 4, slots := [10, 20, 30, 0] }], allocs := 1 }
    let aBugSet : Arena := { bufs := [{ rc := 2, len := 3, cap := 4, slots := [10, 99, 30, 0] }], allocs := 1 }
    let aBugPush : Arena := { bufs := [{ rc := 2, len := 4, cap := 4, slots := [10, 20, 30, 40] }], allocs := 1 }
    let aSafeSet : Arena := { bufs := [{ rc := 1, len := 3, cap := 4, slots := [10, 20, 30, 0] },
                                       { rc := 1, len := 3, cap := 3, slots := [10, 99, 30] }], allocs := 2 }
    let aSafePush : Arena := { bufs := [{ rc := 1, len := 3, cap := 4, slots := [10, 20, 30, 0] },
                                        { rc := 1, len := 4, cap := 8, slots := [10, 20, 30, 40, 0, 0, 0, 0] }], allocs := 2 }
    buggySetNoRcGuard a0 alias 1 99 = .ok alias aBugSet ∧ aBugSet.view alias ≠ a0.view alias ∧
    reuseSet a0 alias 1 99 = .ok 1 aSafeSet ∧ aSafeSet.view alias = a0.view alias ∧
    buggyPushNoRcGuard a0 alias 40 = .ok alias aBugPush ∧ aBugPush.view alias ≠ a0.view alias ∧
    reusePush a0 alias 40 = .ok 1 aSafePush ∧ aSafePush.view alias = a0.view alias := by decide

/-- Theorem 14 (Spec (d)): Spare backing slot `len ≤ i < cap` fails closed with `#outOfBounds`. -/
theorem neg_ctrl_spare_slot_oob_untouched :
    let a0 : Arena := { bufs := [{ rc := 1, len := 2, cap := 4, slots := [7, 8, 0, 0] }], allocs := 1 }
    reuseSet a0 0 2 99 = .err .outOfBounds a0 ∧ refCowSet a0 0 2 99 = .err .outOfBounds a0 := by decide

/-! ## Section 6: Zero-Trust Axiom Audit -/

/-- info: 'ZedVerify.ArenaVecReuseSound.reuse_set_unique_equiv_cow' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ArenaVecReuseSound.reuse_set_unique_equiv_cow
/-- info: 'ZedVerify.ArenaVecReuseSound.reuse_push_unique_in_cap_equiv_cow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ArenaVecReuseSound.reuse_push_unique_in_cap_equiv_cow
/-- info: 'ZedVerify.ArenaVecReuseSound.grown_cap_doubling_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ArenaVecReuseSound.grown_cap_doubling_bounds
/-- info: 'ZedVerify.ArenaVecReuseSound.reuse_push_grow_preserves_prefix_and_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ArenaVecReuseSound.reuse_push_grow_preserves_prefix_and_bounds
/-- info: 'ZedVerify.ArenaVecReuseSound.reuse_push_after_grow_fits_zero_alloc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ArenaVecReuseSound.reuse_push_after_grow_fits_zero_alloc
/-- info: 'ZedVerify.ArenaVecReuseSound.reuse_set_shared_preserves_alias' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ArenaVecReuseSound.reuse_set_shared_preserves_alias
/-- info: 'ZedVerify.ArenaVecReuseSound.reuse_push_shared_preserves_alias' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ArenaVecReuseSound.reuse_push_shared_preserves_alias
/-- info: 'ZedVerify.ArenaVecReuseSound.oob_set_fails_closed' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ArenaVecReuseSound.oob_set_fails_closed
/-- info: 'ZedVerify.ArenaVecReuseSound.invalid_handle_fails_closed' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ArenaVecReuseSound.invalid_handle_fails_closed
/-- info: 'ZedVerify.ArenaVecReuseSound.reuse_set_total_equiv_cow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ArenaVecReuseSound.reuse_set_total_equiv_cow
/-- info: 'ZedVerify.ArenaVecReuseSound.reuse_push_total_equiv_cow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ArenaVecReuseSound.reuse_push_total_equiv_cow
/-- info: 'ZedVerify.ArenaVecReuseSound.neg_inplace_set_rc_ge_2_corrupts_any_alias' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ArenaVecReuseSound.neg_inplace_set_rc_ge_2_corrupts_any_alias
/-- info: 'ZedVerify.ArenaVecReuseSound.neg_ctrl_rc_ge_2_counterexample' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ArenaVecReuseSound.neg_ctrl_rc_ge_2_counterexample
/-- info: 'ZedVerify.ArenaVecReuseSound.neg_ctrl_spare_slot_oob_untouched' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ArenaVecReuseSound.neg_ctrl_spare_slot_oob_untouched

end ZedVerify.ArenaVecReuseSound
