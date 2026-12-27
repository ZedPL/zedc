/-
  Zero-Trust Lean 4 Formal Verification (`w109_41_W109BorrowedSliceLifetimeSound`)
  Repository: ZedPL/zedc (`@borrowed` `(ptr, len)` Slice Lifetime & Non-Escaping FFI Frame Soundness)
  Module: verify/lean/W109BorrowedSliceLifetimeSound.lean
  Formalizes and machine-checks:
  1. Pointer validity across the entire foreign call: frame-pinned `(ptr, len)` slices remain live,
     in-bounds, and address-disjoint at every step of an arbitrary multi-step FFI execution trace.
  2. Zero use-after-free & non-escaping FFI frame discipline: active frame pins block premature
     Perceus deallocation, borrowed handles cannot escape via return, globals, or outer frames, and
     post-exit dereferences are rejected.
  3. Zero aliasing mutation of shared immutable slices: read-only `@borrowed` writes fail closed,
     shared `rc >= 2` buffers and aliased slices retain bit-exact payloads and RC across the call.
  4. Unique out-buffer ownership transfer: freshly allocated `rc = 1` output buffers are disjoint
     from all borrowed inputs, safely mutable in-place, and transfer linearly with zero leaks.
  Pure Lean 4 core + `Init` (zero external imports, zero trust escapes).
-/

namespace ZedVerify.W109BorrowedSliceLifetimeSound

/-! ## Section 1: Regions, Heap Model, Borrowed `(ptr, len)` Slices & Disjointness -/
abbrev BufId := Nat
abbrev FrameId := Nat
abbrev Addr := Nat
inductive SlicePerm where
  | readOnly | uniqueMut deriving DecidableEq
inductive RegionState where
  | live (base : Addr) (len : Nat) (elemBytes : Nat) (rc : Nat)
         (payload : List Nat) (pins : List FrameId)
  | freed (base : Addr) (len : Nat) deriving DecidableEq
abbrev Heap := BufId → Option RegionState
structure BorrowedSlice where
  bufId : BufId
  ptr : Addr
  len : Nat
  elemBytes : Nat
  ownerFrame : FrameId
  perm : SlicePerm deriving DecidableEq
def AddrDisjoint (b1 s1 b2 s2 : Nat) : Prop := b1 + s1 ≤ b2 ∨ b2 + s2 ≤ b1
theorem addrDisjoint_symm {b1 s1 b2 s2 : Nat} (h : AddrDisjoint b1 s1 b2 s2) :
    AddrDisjoint b2 s2 b1 s1 := h.elim Or.inr Or.inl
def RegionLive (h : Heap) (id : BufId) : Prop :=
  ∃ b l eb rc pl pins, h id = some (.live b l eb rc pl pins) ∧ rc ≥ 1 ∧ eb > 0 ∧ pl.length = l
def PointerValid (h : Heap) (s : BorrowedSlice) : Prop :=
  ∃ b l eb rc pl pins,
    h s.bufId = some (.live b l eb rc pl pins) ∧ s.ptr = b ∧ s.len = l ∧ s.elemBytes = eb ∧
    rc ≥ 1 ∧ eb > 0 ∧ pl.length = l ∧ s.ownerFrame ∈ pins
def ElemAddr (s : BorrowedSlice) (idx : Nat) : Addr := s.ptr + idx * s.elemBytes
theorem elemAddr_in_span (s : BorrowedSlice) (idx : Nat) (hidx : idx < s.len) :
    s.ptr ≤ ElemAddr s idx ∧ ElemAddr s idx + s.elemBytes ≤ s.ptr + s.len * s.elemBytes := by
  unfold ElemAddr; refine ⟨Nat.le_add_right _ _, ?_⟩
  have hmul : idx * s.elemBytes + s.elemBytes ≤ s.len * s.elemBytes := by
    have h1 := Nat.mul_le_mul_right s.elemBytes (Nat.succ_le_of_lt hidx); rwa [Nat.succ_mul] at h1
  rw [Nat.add_assoc]; exact Nat.add_le_add_left hmul s.ptr
def HeapDisjoint (h : Heap) : Prop :=
  ∀ id1 id2 b1 l1 eb1 rc1 p1 pins1 b2 l2 eb2 rc2 p2 pins2,
    id1 ≠ id2 → h id1 = some (.live b1 l1 eb1 rc1 p1 pins1) →
    h id2 = some (.live b2 l2 eb2 rc2 p2 pins2) → AddrDisjoint b1 (l1 * eb1) b2 (l2 * eb2)
def HeapWF (h : Heap) : Prop :=
  (∀ id b l eb rc pl pins, h id = some (.live b l eb rc pl pins) →
    rc ≥ 1 ∧ eb > 0 ∧ pl.length = l) ∧ HeapDisjoint h
theorem pointerValid_not_freed (h : Heap) (s : BorrowedSlice) (hv : PointerValid h s)
    (b l : Nat) : h s.bufId ≠ some (.freed b l) := by
  rcases hv with ⟨_, _, _, _, _, _, hEq, _⟩; rw [hEq]; intro hc; cases hc
theorem pointerValid_implies_live (h : Heap) (s : BorrowedSlice) (hv : PointerValid h s) :
    RegionLive h s.bufId := by
  rcases hv with ⟨b, l, eb, rc, pl, pins, hEq, _, _, _, hrc, heb, hlen, _⟩
  exact ⟨b, l, eb, rc, pl, pins, hEq, hrc, heb, hlen⟩

/-! ## Section 2: FFI Call Frames & Non-Escaping Lifetime Discipline -/
structure FfiFrame where
  frameId : FrameId
  slices : List BorrowedSlice deriving DecidableEq
abbrev FfiStack := List FfiFrame
def FrameActive (stk : FfiStack) (fid : FrameId) : Prop := ∃ fr ∈ stk, fr.frameId = fid
inductive EscapeSite where
  | returnValue | globalStatic | outerFrame (targetFid : FrameId) deriving DecidableEq
def allowSliceEscape (s : BorrowedSlice) (site : EscapeSite) : Bool :=
  match s.perm, site with
  | .uniqueMut, .returnValue => true
  | _, _ => false
inductive FfiReturnKind where
  | scalar | borrowedSlice (s : BorrowedSlice) | uniqueOutBuf (id : BufId) deriving DecidableEq
def checkFfiReturnKind : FfiReturnKind → Bool
  | .scalar | .uniqueOutBuf _ => true
  | .borrowedSlice _ => false
theorem borrowed_never_escapes_anywhere (s : BorrowedSlice) (site : EscapeSite)
    (hro : s.perm = .readOnly) :
    allowSliceEscape s site = false := by cases site <;> simp [allowSliceEscape, hro]
theorem static_ffi_rejects_borrowed_return (s : BorrowedSlice) :
    checkFfiReturnKind (.borrowedSlice s) = false := rfl
theorem static_ffi_accepts_unique_out (id : BufId) :
    checkFfiReturnKind (.uniqueOutBuf id) = true := rfl
def FrameIdsDistinct (stk : FfiStack) : Prop := (stk.map FfiFrame.frameId).Nodup
theorem popFrame_deactivates_top (fr : FfiFrame) (rest : FfiStack)
    (hdist : FrameIdsDistinct (fr :: rest)) : ¬ FrameActive rest fr.frameId := by
  intro ⟨fr', hmem, heq⟩; unfold FrameIdsDistinct at hdist
  simp only [List.map_cons, List.nodup_cons] at hdist
  exact hdist.1 (heq ▸ List.mem_map_of_mem hmem)

/-! ## Section 3: Pin/Unpin Primitives & Heap Invariance -/
def updatePins (f : List FrameId → List FrameId) (h : Heap) (id : BufId) : Heap :=
  fun k => if k = id then
      match h k with
      | some (.live b l eb rc pl pins) => some (.live b l eb rc pl (f pins))
      | other => other
    else h k
def pinRegion (h : Heap) (id : BufId) (fid : FrameId) : Heap := updatePins (fid :: ·) h id
def unpinRegion (h : Heap) (id : BufId) (fid : FrameId) : Heap := updatePins (·.erase fid) h id
theorem updatePins_other (f : List FrameId → List FrameId) (h : Heap) (id k : BufId)
    (hne : k ≠ id) : updatePins f h id k = h k := by simp [updatePins, hne]
theorem pinRegion_other (h : Heap) (id k : BufId) (fid : FrameId) (hne : k ≠ id) :
    pinRegion h id fid k = h k := updatePins_other _ h id k hne
theorem unpinRegion_other (h : Heap) (id k : BufId) (fid : FrameId) (hne : k ≠ id) :
    unpinRegion h id fid k = h k := updatePins_other _ h id k hne
theorem unpin_pin_region_eq (h : Heap) (id : BufId) (fid : FrameId) :
    unpinRegion (pinRegion h id fid) id fid = h := by
  funext k; by_cases hk : k = id
  · subst hk; cases hEq : h k with
    | none => simp [unpinRegion, pinRegion, updatePins, hEq]
    | some st => cases st with
      | live _ _ _ _ _ _ => simp [unpinRegion, pinRegion, updatePins, hEq, List.erase_cons_head]
      | freed _ _ => simp [unpinRegion, pinRegion, updatePins, hEq]
  · simp [unpinRegion, pinRegion, updatePins, hk]
theorem updatePins_live_lift (f : List FrameId → List FrameId) (h : Heap) (id k : BufId)
    (b l eb rc : Nat) (pl : List Nat) (pins : List FrameId)
    (hEq : updatePins f h id k = some (.live b l eb rc pl pins)) :
    ∃ pins0, h k = some (.live b l eb rc pl pins0) := by
  by_cases hk : k = id
  · subst hk; cases h0 : h k with
    | none => simp [updatePins, h0] at hEq
    | some st => cases st with
      | live b0 l0 eb0 rc0 pl0 pins0 =>
        simp only [updatePins, ↓reduceIte, h0, Option.some.injEq, RegionState.live.injEq] at hEq
        rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl, _⟩; exact ⟨pins0, rfl⟩
      | freed _ _ => simp [updatePins, h0] at hEq
  · rw [updatePins_other f h id k hk] at hEq; exact ⟨pins, hEq⟩
theorem updatePins_preserves_wf (f : List FrameId → List FrameId) (h : Heap) (id : BufId)
    (hwf : HeapWF h) : HeapWF (updatePins f h id) := by
  rcases hwf with ⟨hloc, hdisj⟩; constructor
  · intro k b l eb rc pl pins hEq
    rcases updatePins_live_lift f h id k b l eb rc pl pins hEq with ⟨pins0, h0⟩
    exact hloc k b l eb rc pl pins0 h0
  · intro id1 id2 b1 l1 eb1 rc1 p1 pins1 b2 l2 eb2 rc2 p2 pins2 hne h1 h2
    rcases updatePins_live_lift f h id id1 b1 l1 eb1 rc1 p1 pins1 h1 with ⟨pins1', h1'⟩
    rcases updatePins_live_lift f h id id2 b2 l2 eb2 rc2 p2 pins2 h2 with ⟨pins2', h2'⟩
    exact hdisj id1 id2 b1 l1 eb1 rc1 p1 pins1' b2 l2 eb2 rc2 p2 pins2' hne h1' h2'
theorem pinRegion_preserves_wf (h : Heap) (id : BufId) (fid : FrameId) (hwf : HeapWF h) :
    HeapWF (pinRegion h id fid) := updatePins_preserves_wf _ h id hwf
theorem unpinRegion_preserves_wf (h : Heap) (id : BufId) (fid : FrameId) (hwf : HeapWF h) :
    HeapWF (unpinRegion h id fid) := updatePins_preserves_wf _ h id hwf
theorem pinRegion_preserves_pointerValid (h : Heap) (id : BufId) (fid : FrameId)
    (s : BorrowedSlice) (hv : PointerValid h s) : PointerValid (pinRegion h id fid) s := by
  rcases hv with ⟨b, l, eb, rc, pl, pins, hEq, hptr, hlen, hebEq, hrc, heb, hplen, hmem⟩
  by_cases hk : s.bufId = id
  · refine ⟨b, l, eb, rc, pl, fid :: pins, ?_, hptr, hlen, hebEq, hrc, heb, hplen,
      List.mem_cons_of_mem fid hmem⟩
    rw [← hk]; simp [pinRegion, updatePins, hEq]
  · refine ⟨b, l, eb, rc, pl, pins, ?_, hptr, hlen, hebEq, hrc, heb, hplen, hmem⟩
    rw [pinRegion_other h id s.bufId fid hk]; exact hEq
theorem pinRegion_establishes_pointerValid (h : Heap) (id : BufId) (fid : FrameId)
    (b l eb rc : Nat) (pl : List Nat) (pins : List FrameId)
    (hEq : h id = some (.live b l eb rc pl pins))
    (hrc : rc ≥ 1) (heb : eb > 0) (hplen : pl.length = l) :
    PointerValid (pinRegion h id fid)
      { bufId := id, ptr := b, len := l, elemBytes := eb, ownerFrame := fid, perm := .readOnly } :=
  ⟨b, l, eb, rc, pl, fid :: pins, by simp [pinRegion, updatePins, hEq],
   rfl, rfl, rfl, hrc, heb, hplen, List.mem_cons_self⟩

/-! ## Section 4: Foreign Operations, Zero UAF & Zero Aliasing Mutation -/
def readSlice (h : Heap) (stk : FfiStack) (s : BorrowedSlice) (idx : Nat) : Option Nat :=
  if stk.any (fun fr => fr.frameId == s.ownerFrame) then
    match h s.bufId with
    | some (.live _ len _ _ payload pins) =>
      if idx < len && pins.contains s.ownerFrame then payload[idx]? else none
    | _ => none
  else none
def writeSlice (h : Heap) (s : BorrowedSlice) (idx val : Nat) : Option Heap :=
  match s.perm with
  | .readOnly => none
  | .uniqueMut =>
    match h s.bufId with
    | some (.live b len eb rc payload pins) =>
      if rc == 1 && pins.isEmpty && idx < len then
        some (fun k => if k = s.bufId then some (.live b len eb rc (payload.set idx val) pins)
                       else h k)
      else none
    | _ => none
def perceusDrop (h : Heap) (id : BufId) : Option Heap :=
  match h id with
  | some (.live b len eb rc payload pins) =>
    if !pins.isEmpty then none
    else if rc > 1 then
      some (fun k => if k = id then some (.live b len eb (rc - 1) payload pins) else h k)
    else some (fun k => if k = id then some (.freed b len) else h k)
  | _ => none
theorem borrowed_write_always_rejected (h : Heap) (s : BorrowedSlice) (idx val : Nat)
    (hro : s.perm = .readOnly) : writeSlice h s idx val = none := by simp [writeSlice, hro]
theorem shared_write_always_rejected (h : Heap) (s : BorrowedSlice) (idx val : Nat)
    (b l eb rc : Nat) (pl : List Nat) (pins : List FrameId)
    (hEq : h s.bufId = some (.live b l eb rc pl pins)) (hshared : rc ≥ 2) :
    writeSlice h s idx val = none := by
  cases hperm : s.perm with
  | readOnly => simp [writeSlice, hperm]
  | uniqueMut =>
    have hne : (rc == 1) = false := beq_false_of_ne (by omega)
    simp [writeSlice, hperm, hEq, hne]
theorem pinned_region_cannot_be_freed (h : Heap) (id : BufId) (fid : FrameId)
    (b l eb rc : Nat) (pl : List Nat) (pins : List FrameId)
    (hEq : h id = some (.live b l eb rc pl pins)) (hpin : fid ∈ pins) :
    perceusDrop h id = none := by
  have hne : pins.isEmpty = false := by cases pins with | nil => cases hpin | cons _ _ => rfl
  simp [perceusDrop, hEq, hne]
theorem pointerValid_blocks_perceusDrop (h : Heap) (s : BorrowedSlice) (hv : PointerValid h s) :
    perceusDrop h s.bufId = none := by
  rcases hv with ⟨b, l, eb, rc, pl, pins, hEq, _, _, _, _, _, _, hmem⟩
  exact pinned_region_cannot_be_freed h s.bufId s.ownerFrame b l eb rc pl pins hEq hmem
theorem readSlice_valid_inbounds (h : Heap) (stk : FfiStack) (s : BorrowedSlice) (idx : Nat)
    (hact : FrameActive stk s.ownerFrame) (hv : PointerValid h s) (hidx : idx < s.len) :
    ∃ b l eb rc pl pins val, h s.bufId = some (.live b l eb rc pl pins) ∧
      readSlice h stk s idx = some val ∧ pl[idx]? = some val := by
  rcases hact with ⟨fr, hfrmem, hfreq⟩
  rcases hv with ⟨b, l, eb, rc, pl, pins, hEq, _, hlen, _, _, _, hplen, hpinmem⟩
  have hany : stk.any (fun f => f.frameId == s.ownerFrame) = true :=
    List.any_eq_true.mpr ⟨fr, hfrmem, beq_iff_eq.mpr hfreq⟩
  have hidx' : idx < l := hlen ▸ hidx
  have hidxpl : idx < pl.length := hplen.symm ▸ hidx'
  refine ⟨b, l, eb, rc, pl, pins, pl[idx], hEq, ?_, List.getElem?_eq_getElem hidxpl⟩
  simp [readSlice, hany, hEq, hidx', hpinmem, List.getElem?_eq_getElem hidxpl]
theorem readSlice_after_exit_rejected (h : Heap) (stk : FfiStack) (s : BorrowedSlice) (idx : Nat)
    (hinact : ¬ FrameActive stk s.ownerFrame) : readSlice h stk s idx = none := by
  have hany : stk.any (fun f => f.frameId == s.ownerFrame) = false := by
    cases hbool : stk.any (fun f => f.frameId == s.ownerFrame) with
    | false => rfl
    | true =>
      exfalso; rcases List.any_eq_true.mp hbool with ⟨fr, hmem, heq⟩
      exact hinact ⟨fr, hmem, beq_iff_eq.mp heq⟩
  simp [readSlice, hany]
theorem aliased_borrowed_slices_observe_equal (h : Heap) (stk : FfiStack)
    (s1 s2 : BorrowedSlice) (idx : Nat) (halias : s1.bufId = s2.bufId)
    (hact1 : FrameActive stk s1.ownerFrame) (hact2 : FrameActive stk s2.ownerFrame)
    (hv1 : PointerValid h s1) (hv2 : PointerValid h s2) (hidx : idx < s1.len) :
    readSlice h stk s1 idx = readSlice h stk s2 idx := by
  rcases readSlice_valid_inbounds h stk s1 idx hact1 hv1 hidx with
    ⟨_, _, _, _, pl1, _, _, hEq1, hR1, hG1⟩
  have hidx2 : idx < s2.len := by
    rcases hv1 with ⟨_, l1', _, _, _, _, hEq1', _, hl1', _⟩
    rcases hv2 with ⟨_, l2', _, _, _, _, hEq2', _, hl2', _⟩
    rw [← halias, hEq1', Option.some.injEq, RegionState.live.injEq] at hEq2'; omega
  rcases readSlice_valid_inbounds h stk s2 idx hact2 hv2 hidx2 with
    ⟨_, _, _, _, pl2, _, _, hEq2, hR2, hG2⟩
  rw [← halias, hEq1, Option.some.injEq, RegionState.live.injEq] at hEq2
  rcases hEq2 with ⟨_, _, _, _, rfl, _⟩; rw [hR1, hR2, ← hG1, hG2]

/-! ## Section 5: Unique Out-Buffer Allocation, Mutation & Ownership Transfer -/
structure FreshOutSpec (h : Heap) where
  outId : BufId
  base : Addr
  len : Nat
  elemBytes : Nat
  initVal : Nat
  fresh : h outId = none
  ebPos : elemBytes > 0
  disjointAll : ∀ id b l eb rc pl pins,
    h id = some (.live b l eb rc pl pins) → AddrDisjoint base (len * elemBytes) b (l * eb)
def allocUniqueOut (h : Heap) (spec : FreshOutSpec h) : Heap :=
  fun k => if k = spec.outId then
      some (.live spec.base spec.len spec.elemBytes 1 (List.replicate spec.len spec.initVal) [])
    else h k
def UniqueOwned (h : Heap) (id : BufId) : Prop :=
  ∃ b l eb pl, h id = some (.live b l eb 1 pl []) ∧ eb > 0 ∧ pl.length = l
theorem allocUniqueOut_establishes_unique (h : Heap) (spec : FreshOutSpec h) :
    UniqueOwned (allocUniqueOut h spec) spec.outId :=
  ⟨spec.base, spec.len, spec.elemBytes, List.replicate spec.len spec.initVal,
   by simp [allocUniqueOut], spec.ebPos, List.length_replicate⟩
theorem allocUniqueOut_distinct_from_live (h : Heap) (spec : FreshOutSpec h) (id : BufId)
    (hlive : RegionLive h id) : spec.outId ≠ id := by
  intro heq; subst heq; rcases hlive with ⟨_, _, _, _, _, _, hEq, _⟩; rw [spec.fresh] at hEq; cases hEq
theorem allocUniqueOut_preserves_other (h : Heap) (spec : FreshOutSpec h) (k : BufId)
    (hne : k ≠ spec.outId) : allocUniqueOut h spec k = h k := by simp [allocUniqueOut, hne]
theorem allocUniqueOut_preserves_pointerValid (h : Heap) (spec : FreshOutSpec h)
    (s : BorrowedSlice) (hv : PointerValid h s) : PointerValid (allocUniqueOut h spec) s := by
  have hne : s.bufId ≠ spec.outId :=
    Ne.symm (allocUniqueOut_distinct_from_live h spec s.bufId (pointerValid_implies_live h s hv))
  rcases hv with ⟨b, l, eb, rc, pl, pins, hEq, hrest⟩
  exact ⟨b, l, eb, rc, pl, pins,
    by rw [allocUniqueOut_preserves_other h spec s.bufId hne]; exact hEq, hrest⟩
theorem allocUniqueOut_preserves_wf (h : Heap) (spec : FreshOutSpec h) (hwf : HeapWF h) :
    HeapWF (allocUniqueOut h spec) := by
  rcases hwf with ⟨hloc, hdisj⟩; constructor
  · intro k b l eb rc pl pins hEq
    by_cases hk : k = spec.outId
    · subst hk; simp only [allocUniqueOut, ↓reduceIte, Option.some.injEq, RegionState.live.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨Nat.le_refl 1, spec.ebPos, List.length_replicate⟩
    · rw [allocUniqueOut_preserves_other h spec k hk] at hEq; exact hloc k b l eb rc pl pins hEq
  · intro id1 id2 b1 l1 eb1 rc1 p1 pins1 b2 l2 eb2 rc2 p2 pins2 hne h1 h2
    by_cases h1eq : id1 = spec.outId
    · subst h1eq; have h2ne : id2 ≠ spec.outId := Ne.symm hne
      simp only [allocUniqueOut, ↓reduceIte, Option.some.injEq, RegionState.live.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [allocUniqueOut_preserves_other h spec id2 h2ne] at h2
      exact spec.disjointAll id2 b2 l2 eb2 rc2 p2 pins2 h2
    · rw [allocUniqueOut_preserves_other h spec id1 h1eq] at h1
      by_cases h2eq : id2 = spec.outId
      · subst h2eq; simp only [allocUniqueOut, ↓reduceIte, Option.some.injEq, RegionState.live.injEq] at h2
        rcases h2 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact addrDisjoint_symm (spec.disjointAll id1 b1 l1 eb1 rc1 p1 pins1 h1)
      · rw [allocUniqueOut_preserves_other h spec id2 h2eq] at h2
        exact hdisj id1 id2 b1 l1 eb1 rc1 p1 pins1 b2 l2 eb2 rc2 p2 pins2 hne h1 h2
def writeUniqueOut (h : Heap) (outId idx val : Nat) : Heap :=
  fun k => if k = outId then
      match h k with
      | some (.live b len eb 1 payload []) =>
        if idx < len then some (.live b len eb 1 (payload.set idx val) []) else h k
      | other => other
    else h k
theorem writeUniqueOut_preserves_other (h : Heap) (outId idx val k : Nat) (hne : k ≠ outId) :
    writeUniqueOut h outId idx val k = h k := by simp [writeUniqueOut, hne]
theorem writeUniqueOut_live_lift (h : Heap) (outId idx val k b l eb rc : Nat)
    (pl : List Nat) (pins : List FrameId)
    (hEq : writeUniqueOut h outId idx val k = some (.live b l eb rc pl pins)) :
    ∃ pl0, h k = some (.live b l eb rc pl0 pins) ∧ pl.length = pl0.length := by
  by_cases hk : k = outId
  · subst hk; simp only [writeUniqueOut, ↓reduceIte] at hEq
    cases h0 : h k with
    | none => rw [h0] at hEq; cases hEq
    | some st =>
      rw [h0] at hEq
      cases st with
      | freed _ _ => cases hEq
      | live b0 l0 eb0 rc0 pl0 pins0 =>
        cases rc0 with
        | zero => exact ⟨pl, by simpa using hEq, rfl⟩
        | succ rc' => cases rc' with
          | succ _ => exact ⟨pl, by simpa using hEq, rfl⟩
          | zero => cases pins0 with
            | cons _ _ => exact ⟨pl, by simpa using hEq, rfl⟩
            | nil =>
              by_cases hidx : idx < l0
              · simp only [hidx, ↓reduceIte, Option.some.injEq, RegionState.live.injEq] at hEq
                rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; exact ⟨pl0, rfl, List.length_set⟩
              · simp only [hidx, ↓reduceIte] at hEq; exact ⟨pl, by simpa using hEq, rfl⟩
  · rw [writeUniqueOut_preserves_other h outId idx val k hk] at hEq; exact ⟨pl, hEq, rfl⟩
theorem writeUniqueOut_preserves_unique (h : Heap) (outId idx val : Nat)
    (hu : UniqueOwned h outId) : UniqueOwned (writeUniqueOut h outId idx val) outId := by
  rcases hu with ⟨b, l, eb, pl, hEq, heb, hplen⟩
  by_cases hidx : idx < l
  · exact ⟨b, l, eb, pl.set idx val, by simp [writeUniqueOut, hEq, hidx], heb,
      by rw [List.length_set, hplen]⟩
  · exact ⟨b, l, eb, pl, by simp [writeUniqueOut, hEq, hidx], heb, hplen⟩
theorem writeUniqueOut_preserves_wf (h : Heap) (outId idx val : Nat) (hwf : HeapWF h) :
    HeapWF (writeUniqueOut h outId idx val) := by
  rcases hwf with ⟨hloc, hdisj⟩; constructor
  · intro k b l eb rc pl pins hEq
    rcases writeUniqueOut_live_lift h outId idx val k b l eb rc pl pins hEq with ⟨pl0, h0, hlen⟩
    have h0wf := hloc k b l eb rc pl0 pins h0; exact ⟨h0wf.1, h0wf.2.1, hlen.trans h0wf.2.2⟩
  · intro id1 id2 b1 l1 eb1 rc1 p1 pins1 b2 l2 eb2 rc2 p2 pins2 hne h1 h2
    rcases writeUniqueOut_live_lift h outId idx val id1 b1 l1 eb1 rc1 p1 pins1 h1 with ⟨p1', h1', _⟩
    rcases writeUniqueOut_live_lift h outId idx val id2 b2 l2 eb2 rc2 p2 pins2 h2 with ⟨p2', h2', _⟩
    exact hdisj id1 id2 b1 l1 eb1 rc1 p1' pins1 b2 l2 eb2 rc2 p2' pins2 hne h1' h2'
theorem uniqueOwned_frees_cleanly (h : Heap) (outId : BufId) (hu : UniqueOwned h outId) :
    ∃ h', perceusDrop h outId = some h' ∧ (∃ b l, h' outId = some (.freed b l)) ∧
      (∀ k, k ≠ outId → h' k = h k) := by
  rcases hu with ⟨b, l, eb, pl, hEq, _, _⟩
  exact ⟨fun k => if k = outId then some (.freed b l) else h k,
    by simp [perceusDrop, hEq], ⟨b, l, by simp⟩, fun k hk => by simp [hk]⟩

/-! ## Section 6: Multi-Step Foreign Trace & Master Compositional Soundness -/
inductive ForeignOp where
  | readBorrowed (s : BorrowedSlice) (idx : Nat)
  | writeOut (outId : BufId) (idx val : Nat) deriving DecidableEq
def stepForeignOp (h : Heap) : ForeignOp → Heap
  | .readBorrowed _ _ => h
  | .writeOut outId idx val => writeUniqueOut h outId idx val
def runForeignTrace (h : Heap) : List ForeignOp → Heap
  | [] => h
  | op :: rest => runForeignTrace (stepForeignOp h op) rest
def TraceWritesOnly (ops : List ForeignOp) (outId : BufId) : Prop :=
  ∀ op ∈ ops, ∀ id idx val, op = .writeOut id idx val → id = outId
theorem runForeignTrace_preserves_other (h : Heap) (ops : List ForeignOp) (outId k : BufId)
    (honly : TraceWritesOnly ops outId) (hne : k ≠ outId) :
    runForeignTrace h ops k = h k := by
  induction ops generalizing h with
  | nil => rfl
  | cons op rest ih =>
    have hstep : stepForeignOp h op k = h k := by
      cases op with
      | readBorrowed _ _ => rfl
      | writeOut id idx val =>
        have hid : id = outId := honly (.writeOut id idx val) List.mem_cons_self id idx val rfl
        subst hid; exact writeUniqueOut_preserves_other h id idx val k hne
    rw [runForeignTrace,
      ih (stepForeignOp h op) (fun o ho => honly o (List.mem_cons_of_mem op ho)), hstep]
theorem runForeignTrace_preserves_pointerValid (h : Heap) (ops : List ForeignOp)
    (outId : BufId) (s : BorrowedSlice)
    (honly : TraceWritesOnly ops outId) (hne : s.bufId ≠ outId) (hv : PointerValid h s) :
    PointerValid (runForeignTrace h ops) s := by
  rcases hv with ⟨b, l, eb, rc, pl, pins, hEq, hrest⟩
  exact ⟨b, l, eb, rc, pl, pins,
    by rw [runForeignTrace_preserves_other h ops outId s.bufId honly hne]; exact hEq, hrest⟩
theorem runForeignTrace_preserves_unique (h : Heap) (ops : List ForeignOp) (outId : BufId)
    (honly : TraceWritesOnly ops outId) (hu : UniqueOwned h outId) :
    UniqueOwned (runForeignTrace h ops) outId := by
  induction ops generalizing h with
  | nil => exact hu
  | cons op rest ih =>
    apply ih (stepForeignOp h op) (fun o ho => honly o (List.mem_cons_of_mem op ho))
    cases op with
    | readBorrowed _ _ => exact hu
    | writeOut id idx val =>
      have hid : id = outId := honly (.writeOut id idx val) List.mem_cons_self id idx val rfl
      subst hid; exact writeUniqueOut_preserves_unique h id idx val hu
theorem runForeignTrace_preserves_wf (h : Heap) (ops : List ForeignOp) (hwf : HeapWF h) :
    HeapWF (runForeignTrace h ops) := by
  induction ops generalizing h with
  | nil => exact hwf
  | cons op rest ih =>
    apply ih (stepForeignOp h op)
    cases op with
    | readBorrowed _ _ => exact hwf
    | writeOut id idx val => exact writeUniqueOut_preserves_wf h id idx val hwf
theorem w109_borrowed_slice_lifetime_master_sound
    (h : Heap) (stk : FfiStack) (fid : FrameId) (inId : BufId)
    (b l eb rc : Nat) (pl : List Nat) (pins : List FrameId)
    (hwf : HeapWF h) (hIn : h inId = some (.live b l eb rc pl pins))
    (hfidFresh : ¬ FrameActive stk fid) (hspec : FreshOutSpec (pinRegion h inId fid))
    (ops : List ForeignOp) (honly : TraceWritesOnly ops hspec.outId) :
    let hPinned := pinRegion h inId fid
    let s : BorrowedSlice :=
      { bufId := inId, ptr := b, len := l, elemBytes := eb, ownerFrame := fid, perm := .readOnly }
    let fr : FfiFrame := { frameId := fid, slices := [s] }
    let stkActive : FfiStack := fr :: stk
    let hAlloc := allocUniqueOut hPinned hspec
    let hMid := runForeignTrace hAlloc ops
    let hExit := unpinRegion hMid inId fid
    (PointerValid hPinned s ∧ PointerValid hAlloc s ∧ PointerValid hMid s ∧
     (∀ idx, idx < s.len →
       ∃ val, readSlice hMid stkActive s idx = some val ∧ pl[idx]? = some val)) ∧
    (perceusDrop hMid inId = none ∧ (∀ site, allowSliceEscape s site = false) ∧
     checkFfiReturnKind (.borrowedSlice s) = false ∧
     (∀ idx, readSlice hExit stk s idx = none)) ∧
    ((∀ idx val, writeSlice hMid s idx val = none) ∧ hExit inId = h inId ∧
     (∀ aliasId, aliasId ≠ hspec.outId → aliasId ≠ inId → hExit aliasId = h aliasId)) ∧
    (hspec.outId ≠ inId ∧ UniqueOwned hExit hspec.outId ∧
     checkFfiReturnKind (.uniqueOutBuf hspec.outId) = true ∧ HeapWF hExit) := by
  intro hPinned s fr stkActive hAlloc hMid hExit
  have hInWF := hwf.1 inId b l eb rc pl pins hIn
  have hvPin : PointerValid hPinned s :=
    pinRegion_establishes_pointerValid h inId fid b l eb rc pl pins hIn hInWF.1 hInWF.2.1 hInWF.2.2
  have hOutNeIn : hspec.outId ≠ inId :=
    allocUniqueOut_distinct_from_live hPinned hspec inId (pointerValid_implies_live hPinned s hvPin)
  have hvAlloc : PointerValid hAlloc s := allocUniqueOut_preserves_pointerValid hPinned hspec s hvPin
  have hvMid : PointerValid hMid s :=
    runForeignTrace_preserves_pointerValid hAlloc ops hspec.outId s honly (Ne.symm hOutNeIn) hvAlloc
  have hAct : FrameActive stkActive fid := ⟨fr, List.mem_cons_self, rfl⟩
  have hMidEqPin : hMid inId = hPinned inId := by
    dsimp only [hMid, hAlloc]
    rw [runForeignTrace_preserves_other _ ops hspec.outId inId honly (Ne.symm hOutNeIn)]
    exact allocUniqueOut_preserves_other hPinned hspec inId (Ne.symm hOutNeIn)
  have hExitIn : hExit inId = h inId := by
    dsimp only [hExit]
    have : unpinRegion hMid inId fid inId = unpinRegion hPinned inId fid inId := by
      simp [unpinRegion, updatePins, hMidEqPin]
    rw [this]; exact congrFun (unpin_pin_region_eq h inId fid) inId
  have hMidWF : HeapWF hMid :=
    runForeignTrace_preserves_wf hAlloc ops
      (allocUniqueOut_preserves_wf hPinned hspec (pinRegion_preserves_wf h inId fid hwf))
  have hMidUnique : UniqueOwned hMid hspec.outId :=
    runForeignTrace_preserves_unique hAlloc ops hspec.outId honly
      (allocUniqueOut_establishes_unique hPinned hspec)
  have hExitUnique : UniqueOwned hExit hspec.outId := by
    rcases hMidUnique with ⟨bo, lo, ebo, plo, hEqO, hebo, hpleno⟩
    refine ⟨bo, lo, ebo, plo, ?_, hebo, hpleno⟩
    dsimp only [hExit]; rw [unpinRegion_other hMid inId hspec.outId fid hOutNeIn]; exact hEqO
  refine ⟨⟨hvPin, hvAlloc, hvMid, ?_⟩,
    ⟨pointerValid_blocks_perceusDrop hMid s hvMid,
     fun site => borrowed_never_escapes_anywhere s site rfl,
     static_ffi_rejects_borrowed_return s,
     fun idx => readSlice_after_exit_rejected hExit stk s idx hfidFresh⟩,
    ⟨fun idx val => borrowed_write_always_rejected hMid s idx val rfl, hExitIn, ?_⟩,
    ⟨hOutNeIn, hExitUnique, static_ffi_accepts_unique_out hspec.outId,
     unpinRegion_preserves_wf hMid inId fid hMidWF⟩⟩
  · intro idx hidx
    rcases readSlice_valid_inbounds hMid stkActive s idx hAct hvMid hidx with
      ⟨_, _, _, _, pl', _, val, hEq', hRead, hGet⟩
    have hPinEq : hPinned inId = some (.live b l eb rc pl (fid :: pins)) := by
      simp [hPinned, pinRegion, updatePins, hIn]
    rw [hMidEqPin, hPinEq, Option.some.injEq, RegionState.live.injEq] at hEq'
    rcases hEq' with ⟨_, _, _, _, rfl, _⟩; exact ⟨val, hRead, hGet⟩
  · intro aliasId hneOut hneIn
    change unpinRegion (runForeignTrace (allocUniqueOut (pinRegion h inId fid) hspec) ops)
      inId fid aliasId = h aliasId
    rw [unpinRegion_other _ inId aliasId fid hneIn,
      runForeignTrace_preserves_other _ ops hspec.outId aliasId honly hneOut,
      allocUniqueOut_preserves_other _ hspec aliasId hneOut,
      pinRegion_other h inId aliasId fid hneIn]

end ZedVerify.W109BorrowedSliceLifetimeSound
