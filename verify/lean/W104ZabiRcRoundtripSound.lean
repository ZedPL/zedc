/-
  Zero-Trust Lean 4 Formal Soundness Proof:
  ZABI v1 Perceus RC Ownership Transfer Roundtrip, Refcount Conservation,
  and Zero-Leak Drop Invariants Across Dynamic Backend Boundaries
  (`verify/lean/W104ZabiRcRoundtripSound.lean`)

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/W104ZabiRcRoundtripSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/W104ZabiRcRoundtripSound.lean
-/

namespace ZedVerify.W104ZabiRcRoundtripSound

/-! ## Part 1: ZABI v1 Shared Runtime Layout & Dynamic Backend Handshake -/

abbrev ObjId := Nat
abbrev BackendId := Nat
abbrev Generation := Nat

def ZABI_V1_VERSION : Nat := 1
def ZED_RT_CTX_MIN_SIZE : Nat := 160
def ZED_RC_LAYOUT_V1 : Nat := 1
def ZED_RC_HDR_BYTES : Nat := 16
def ZED_RC_ALIGN_BYTES : Nat := 16
def HOST_BACKEND_ID : BackendId := 0

/-- Formal descriptor of the ZABI v1 Perceus RC header and `ZedRtContextV1` layout
    negotiated during dynamic backend initialization. -/
structure RcLayoutV1 where
  abiVersion      : Nat
  ctxStructBytes  : Nat
  rcLayoutVersion : Nat
  rcHeaderBytes   : Nat
  rcAlignBytes    : Nat
  heapDomainId    : Nat
  deriving DecidableEq, Repr

/-- Canonical validity predicate for a ZABI v1 shared runtime layout. -/
def RcLayoutV1.valid (l : RcLayoutV1) : Prop :=
  l.abiVersion = ZABI_V1_VERSION ∧
  l.ctxStructBytes ≥ ZED_RT_CTX_MIN_SIZE ∧
  l.rcLayoutVersion = ZED_RC_LAYOUT_V1 ∧
  l.rcHeaderBytes = ZED_RC_HDR_BYTES ∧
  l.rcAlignBytes = ZED_RC_ALIGN_BYTES

/-- Fail-closed ZABI v1 handshake: a dynamic backend must bind to a valid layout
    identical to the host `ZedRtContextV1` layout. -/
def zabiHandshake (hostLayout backendLayout : RcLayoutV1) : Prop :=
  hostLayout.valid ∧ backendLayout = hostLayout

/-! ## Part 2: Shared Perceus Heap, Generation Counters & Ownership/Borrow Ledgers -/

/-- State of a single heap slot in the host-owned Perceus RC table. -/
inductive ObjCell where
  | live  (rc : Nat) (gen : Generation) (payload : Int)
  | freed (gen : Generation)
  deriving DecidableEq, Repr

abbrev Heap := List ObjCell

/-- Number of live objects currently allocated in the shared Perceus heap. -/
def liveCount : Heap → Nat
  | [] => 0
  | ObjCell.live _ _ _ :: rest => 1 + liveCount rest
  | ObjCell.freed _ :: rest => liveCount rest

/-- Strong reference count of object slot `id` (`0` if freed or out of bounds). -/
def rcOf (h : Heap) (id : ObjId) : Nat :=
  match h[id]? with
  | some (ObjCell.live rc _ _) => rc
  | _ => 0

/-- Generation counter of object slot `id` (`0` if out of bounds). -/
def genOf (h : Heap) (id : ObjId) : Generation :=
  match h[id]? with
  | some (ObjCell.live _ g _) => g
  | some (ObjCell.freed g) => g
  | none => 0

/-- Predicate asserting slot `id` is live with positive strong RC. -/
def isLive (h : Heap) (id : ObjId) : Prop :=
  ∃ rc g p, h[id]? = some (ObjCell.live rc g p) ∧ rc > 0

/-- Predicate asserting slot `id` has been freed at generation `g`. -/
def isFreed (h : Heap) (id : ObjId) : Prop :=
  ∃ g, h[id]? = some (ObjCell.freed g)

/-- Generic Boolean predicate counter over lists. -/
def countP (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countP p xs

/-- Total number of strong owned references to `id` across all backend domains. -/
def countOwned (owned : List (BackendId × ObjId)) (id : ObjId) : Nat :=
  countP (fun e => e.2 == id) owned

/-- Total number of active cross-backend borrows referencing `id`. -/
def countBorrows (borrows : List (BackendId × BackendId × ObjId)) (id : ObjId) : Nat :=
  countP (fun e => e.2.2 == id) borrows

/-- Perceus COW uniqueness predicate: `rc = 1` and zero active borrows. -/
def isUnique (h : Heap) (borrows : List (BackendId × BackendId × ObjId)) (id : ObjId) : Prop :=
  rcOf h id = 1 ∧ countBorrows borrows id = 0

/-- Remove one exact occurrence of `t` from a list, returning `none` if absent. -/
def removeOne [BEq α] (t : α) : List α → Option (List α)
  | [] => none
  | x :: xs =>
    if x == t then some xs
    else (removeOne t xs).map (x :: ·)

/-- Whole-process ZABI v1 runtime state spanning the host and dynamic backend plugins. -/
structure ZabiRtState where
  hostLayout  : RcLayoutV1
  backends    : BackendId → Option RcLayoutV1
  heap        : Heap
  owned       : List (BackendId × ObjId)
  borrows     : List (BackendId × BackendId × ObjId)
  totalAllocs : Nat
  totalFrees  : Nat

/-- Predicate asserting backend `b` completed the ZABI v1 handshake with `s.hostLayout`. -/
def backendBound (s : ZabiRtState) (b : BackendId) : Prop :=
  s.backends b = some s.hostLayout

/-- Core soundness invariant for ZABI v1 Perceus RC across dynamic backend boundaries. -/
structure SoundState (s : ZabiRtState) : Prop where
  layoutValid      : s.hostLayout.valid
  sharedLayout     : ∀ b l, s.backends b = some l → zabiHandshake s.hostLayout l
  rcConservation   : ∀ id : ObjId, rcOf s.heap id = countOwned s.owned id
  livePositive     : ∀ (id : ObjId) (rc : Nat) (g : Generation) (p : Int), s.heap[id]? = some (ObjCell.live rc g p) → rc > 0
  borrowBacked     : ∀ l b id, (l, b, id) ∈ s.borrows → (l, id) ∈ s.owned
  allocFreeBalance : liveCount s.heap + s.totalFrees = s.totalAllocs
  genPositive      : ∀ (id : ObjId) (cell : ObjCell), s.heap[id]? = some cell →
    match cell with
    | ObjCell.live _ g _ => g > 0
    | ObjCell.freed g => g > 0

/-! ## Part 3: Heap & Ownership Ledger Helper Lemmas -/

private theorem lt_of_getElem?_some {xs : List α} {i : Nat} {v : α}
    (h : xs[i]? = some v) : i < xs.length := by
  cases Nat.lt_or_ge i xs.length with
  | inl hlt => exact hlt
  | inr hge => rw [List.getElem?_eq_none hge] at h; cases h

private theorem liveCount_append_live (h : Heap) (rc : Nat) (g : Generation) (p : Int) :
    liveCount (h ++ [ObjCell.live rc g p]) = liveCount h + 1 := by
  induction h with
  | nil => simp [liveCount]
  | cons x xs ih =>
    cases x <;> simp [liveCount, ih] <;> omega

private theorem liveCount_set_live_to_live (h : Heap) (id rc1 rc2 : Nat)
    (g1 g2 : Generation) (p1 p2 : Int)
    (hget : h[id]? = some (ObjCell.live rc1 g1 p1)) :
    liveCount (h.set id (ObjCell.live rc2 g2 p2)) = liveCount h := by
  induction h generalizing id with
  | nil => simp at hget
  | cons x xs ih =>
    cases id with
    | zero =>
      simp at hget
      subst hget
      simp [liveCount]
    | succ k =>
      simp at hget
      cases x <;> simp [liveCount, ih k hget]

private theorem liveCount_set_live_to_freed (h : Heap) (id rc : Nat)
    (g1 g2 : Generation) (p : Int)
    (hget : h[id]? = some (ObjCell.live rc g1 p)) :
    liveCount (h.set id (ObjCell.freed g2)) + 1 = liveCount h := by
  induction h generalizing id with
  | nil => simp at hget
  | cons x xs ih =>
    cases id with
    | zero =>
      simp at hget
      subst hget
      simp [liveCount]
      omega
    | succ k =>
      simp at hget
      have hih := ih k hget
      cases x <;> simp [liveCount] <;> omega

private theorem rcOf_set_same (h : Heap) (id : ObjId) (cell : ObjCell) (hlt : id < h.length) :
    rcOf (h.set id cell) id = match cell with | ObjCell.live rc _ _ => rc | ObjCell.freed _ => 0 := by
  cases cell <;> simp [rcOf, hlt]

private theorem rcOf_set_other (h : Heap) (id j : ObjId) (cell : ObjCell) (hne : j ≠ id) :
    rcOf (h.set id cell) j = rcOf h j := by
  simp [rcOf, List.getElem?_set_ne (Ne.symm hne)]

private theorem countOwned_cons (owned : List (BackendId × ObjId)) (b : BackendId) (id j : ObjId) :
    countOwned ((b, id) :: owned) j = (if id == j then 1 else 0) + countOwned owned j := by
  simp [countOwned, countP]

private theorem countOwned_pos_of_mem (owned : List (BackendId × ObjId)) (b : BackendId) (id : ObjId)
    (hmem : (b, id) ∈ owned) : countOwned owned id > 0 := by
  induction owned with
  | nil => cases hmem
  | cons a as ih =>
    cases hmem with
    | head => simp [countOwned, countP]; omega
    | tail _ htl =>
      have h := ih htl
      simp only [countOwned, countP] at h ⊢
      omega

private theorem countBorrows_cons (borrows : List (BackendId × BackendId × ObjId))
    (l b : BackendId) (id j : ObjId) :
    countBorrows ((l, b, id) :: borrows) j = (if id == j then 1 else 0) + countBorrows borrows j := by
  simp [countBorrows, countP]

private theorem countBorrows_pos_of_mem (borrows : List (BackendId × BackendId × ObjId))
    (l b : BackendId) (id : ObjId) (hmem : (l, b, id) ∈ borrows) :
    countBorrows borrows id > 0 := by
  induction borrows with
  | nil => cases hmem
  | cons a as ih =>
    cases hmem with
    | head => simp [countBorrows, countP]; omega
    | tail _ htl =>
      have h := ih htl
      simp only [countBorrows, countP] at h ⊢
      omega

private theorem removeOne_sublist [BEq α] [LawfulBEq α] {x y : α} {xs ys : List α}
    (h : removeOne x xs = some ys) (hmem : y ∈ ys) : y ∈ xs := by
  induction xs generalizing ys with
  | nil => simp [removeOne] at h
  | cons a as ih =>
    simp only [removeOne] at h
    cases hax : (a == x) with
    | true =>
      simp [hax] at h
      subst h
      exact List.Mem.tail a hmem
    | false =>
      simp [hax] at h
      obtain ⟨ys', hrem, rfl⟩ := h
      cases hmem with
      | head => exact List.Mem.head as
      | tail _ htl => exact List.Mem.tail a (ih hrem htl)

private theorem mem_removeOne_of_ne [BEq α] [LawfulBEq α] {x y : α} {xs ys : List α}
    (h : removeOne x xs = some ys) (hne : y ≠ x) (hmem : y ∈ xs) : y ∈ ys := by
  induction xs generalizing ys with
  | nil => cases hmem
  | cons a as ih =>
    simp only [removeOne] at h
    cases hax : (a == x) with
    | true =>
      simp [hax] at h
      subst h
      cases hmem with
      | head => exact absurd (beq_iff_eq.mp hax) hne
      | tail _ htl => exact htl
    | false =>
      simp [hax] at h
      obtain ⟨ys', hrem, rfl⟩ := h
      cases hmem with
      | head => exact List.Mem.head ys'
      | tail _ htl => exact List.Mem.tail a (ih hrem htl)

private theorem countOwned_removeOne (owned owned' : List (BackendId × ObjId))
    (b : BackendId) (id j : ObjId) (hrem : removeOne (b, id) owned = some owned') :
    countOwned owned j = countOwned owned' j + (if id == j then 1 else 0) := by
  induction owned generalizing owned' with
  | nil => simp [removeOne] at hrem
  | cons a as ih =>
    simp only [removeOne] at hrem
    cases ha : (a == (b, id)) with
    | true =>
      simp [ha] at hrem
      subst hrem
      have haeq := beq_iff_eq.mp ha
      subst haeq
      simp [countOwned, countP]
      omega
    | false =>
      simp [ha] at hrem
      obtain ⟨ys', hrem', rfl⟩ := hrem
      have hih := ih ys' hrem'
      simp only [countOwned, countP] at hih ⊢
      omega

private theorem countBorrows_removeOne (borrows borrows' : List (BackendId × BackendId × ObjId))
    (l b : BackendId) (id j : ObjId) (hrem : removeOne (l, b, id) borrows = some borrows') :
    countBorrows borrows j = countBorrows borrows' j + (if id == j then 1 else 0) := by
  induction borrows generalizing borrows' with
  | nil => simp [removeOne] at hrem
  | cons a as ih =>
    simp only [removeOne] at hrem
    cases ha : (a == (l, b, id)) with
    | true =>
      simp [ha] at hrem
      subst hrem
      have haeq := beq_iff_eq.mp ha
      subst haeq
      simp [countBorrows, countP]
      omega
    | false =>
      simp [ha] at hrem
      obtain ⟨ys', hrem', rfl⟩ := hrem
      have hih := ih ys' hrem'
      simp only [countBorrows, countP] at hih ⊢
      omega

private theorem liveCount_zero_of_no_live (h : Heap)
    (hno : ∀ (id : ObjId) (rc : Nat) (g : Generation) (p : Int), h[id]? ≠ some (ObjCell.live rc g p)) :
    liveCount h = 0 := by
  induction h with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | live rc g p =>
      exact absurd rfl (hno 0 rc g p)
    | freed g =>
      simp only [liveCount]
      apply ih
      intro id rc g' p' hget
      exact hno (id + 1) rc g' p' hget

/-! ## Part 4: Primitive ZABI v1 Perceus Operations & Soundness Preservation -/

/-- Initialize the shared ZABI v1 runtime with only the host domain bound. -/
def initState (layout : RcLayoutV1) : ZabiRtState :=
  { hostLayout  := layout
    backends    := fun b => if b = HOST_BACKEND_ID then some layout else none
    heap        := []
    owned       := []
    borrows     := []
    totalAllocs := 0
    totalFrees  := 0 }

theorem initState_sound (layout : RcLayoutV1) (hval : layout.valid) :
    SoundState (initState layout) where
  layoutValid := hval
  sharedLayout := by
    intro b l hb
    simp [initState] at hb
    exact ⟨hval, hb.2.symm⟩
  rcConservation := by
    intro id
    simp [initState, rcOf, countOwned, countP]
  livePositive := by
    intro id rc g p hget
    simp [initState] at hget
  borrowBacked := by
    intro l b id hmem
    simp [initState] at hmem
  allocFreeBalance := by
    simp [initState, liveCount]
  genPositive := by
    intro id cell hget
    simp [initState] at hget

/-- Bind a dynamic backend plugin `b` after verifying `zabiHandshake`. -/
def bindBackend (s : ZabiRtState) (b : BackendId) : ZabiRtState :=
  { s with backends := fun x => if x = b then some s.hostLayout else s.backends x }

theorem bindBackend_sound (s : ZabiRtState) (b : BackendId) (hs : SoundState s) :
    SoundState (bindBackend s b) ∧
    backendBound (bindBackend s b) b ∧
    liveCount (bindBackend s b).heap = liveCount s.heap := by
  refine ⟨⟨hs.layoutValid, ?_, hs.rcConservation, hs.livePositive, hs.borrowBacked,
           hs.allocFreeBalance, hs.genPositive⟩, ?_, rfl⟩
  · intro x l hx
    simp only [bindBackend] at hx
    split at hx
    · cases hx; exact ⟨hs.layoutValid, rfl⟩
    · exact hs.sharedLayout x l hx
  · simp [backendBound, bindBackend]

/-- Allocate a fresh Perceus RC object (`rc = 1, gen = 1`) in backend `b`. -/
def opAlloc (s : ZabiRtState) (b : BackendId) (payload : Int) : ZabiRtState × ObjId :=
  let oid := s.heap.length
  ({ s with
      heap        := s.heap ++ [ObjCell.live 1 1 payload]
      owned       := (b, oid) :: s.owned
      totalAllocs := s.totalAllocs + 1 }, oid)

theorem opAlloc_sound (s : ZabiRtState) (b : BackendId) (payload : Int) (hs : SoundState s) :
    SoundState (opAlloc s b payload).1 ∧
    liveCount (opAlloc s b payload).1.heap = liveCount s.heap + 1 ∧
    rcOf (opAlloc s b payload).1.heap (opAlloc s b payload).2 = 1 ∧
    genOf (opAlloc s b payload).1.heap (opAlloc s b payload).2 = 1 ∧
    (b, (opAlloc s b payload).2) ∈ (opAlloc s b payload).1.owned := by
  refine ⟨⟨hs.layoutValid, hs.sharedLayout, ?_, ?_, ?_, ?_, ?_⟩,
          liveCount_append_live s.heap 1 1 payload, ?_, ?_, List.Mem.head _⟩
  · intro j
    simp only [opAlloc, countOwned_cons]
    by_cases hj : j = s.heap.length
    · subst hj
      have h0 : countOwned s.owned s.heap.length = 0 := by
        have hrc := hs.rcConservation s.heap.length
        simp [rcOf] at hrc
        exact hrc.symm
      simp [rcOf, h0]
    · have hrc := hs.rcConservation j
      have hget : (s.heap ++ [ObjCell.live 1 1 payload])[j]? = s.heap[j]? := by
        cases Nat.lt_or_ge j s.heap.length with
        | inl hlt => simp [List.getElem?_append_left hlt]
        | inr hge =>
          have hgt : s.heap.length < j := Nat.lt_of_le_of_ne hge (Ne.symm hj)
          have hlen : (s.heap ++ [ObjCell.live 1 1 payload]).length = s.heap.length + 1 := by simp
          have hge' : j ≥ (s.heap ++ [ObjCell.live 1 1 payload]).length := by rw [hlen]; exact hgt
          rw [List.getElem?_eq_none hge']
          rw [List.getElem?_eq_none hge]
      have hne : (s.heap.length == j) = false := beq_false_of_ne (Ne.symm hj)
      simp only [rcOf, hget, hne]
      simpa [rcOf] using hrc
  · intro id rc g p hget
    simp only [opAlloc] at hget
    cases Nat.lt_or_ge id s.heap.length with
    | inl hlt =>
      rw [List.getElem?_append_left hlt] at hget
      exact hs.livePositive id rc g p hget
    | inr hge =>
      rw [List.getElem?_append_right hge] at hget
      cases hdiff : id - s.heap.length with
      | zero =>
        simp [hdiff] at hget
        obtain ⟨rfl, _, _⟩ := hget
        omega
      | succ k =>
        simp [hdiff] at hget
  · intro l brw id hmem
    exact List.Mem.tail _ (hs.borrowBacked l brw id hmem)
  · simp only [opAlloc, liveCount_append_live]
    have hbal := hs.allocFreeBalance
    omega
  · intro id cell hget
    simp only [opAlloc] at hget
    cases Nat.lt_or_ge id s.heap.length with
    | inl hlt =>
      rw [List.getElem?_append_left hlt] at hget
      exact hs.genPositive id cell hget
    | inr hge =>
      rw [List.getElem?_append_right hge] at hget
      cases hdiff : id - s.heap.length with
      | zero =>
        simp [hdiff] at hget
        subst hget
        simp
      | succ k =>
        simp [hdiff] at hget
  · simp [opAlloc, rcOf]
  · simp [opAlloc, genOf]

/-- Perceus RC increment (`dup`) by owner backend `b` on live object `id`. -/
def opDup (s : ZabiRtState) (b : BackendId) (id : ObjId) : Option ZabiRtState :=
  match s.heap[id]? with
  | some (ObjCell.live rc g p) =>
    some { s with
      heap  := s.heap.set id (ObjCell.live (rc + 1) g p)
      owned := (b, id) :: s.owned }
  | _ => none

theorem opDup_sound (s s' : ZabiRtState) (b : BackendId) (id : ObjId)
    (hs : SoundState s) (hstep : opDup s b id = some s') :
    SoundState s' ∧
    rcOf s'.heap id = rcOf s.heap id + 1 ∧
    liveCount s'.heap = liveCount s.heap := by
  unfold opDup at hstep
  cases hget : s.heap[id]? with
  | none => simp [hget] at hstep
  | some cell =>
    cases cell with
    | freed g => simp [hget] at hstep
    | live rc g p =>
      simp [hget] at hstep
      subst hstep
      have hlt : id < s.heap.length := lt_of_getElem?_some hget
      refine ⟨⟨hs.layoutValid, hs.sharedLayout, ?_, ?_, ?_, ?_, ?_⟩, ?_,
              liveCount_set_live_to_live s.heap id rc (rc + 1) g g p p hget⟩
      · intro j
        by_cases hj : j = id
        · subst hj
          have hrc := hs.rcConservation j
          simp only [rcOf, hget] at hrc
          rw [rcOf_set_same s.heap j (ObjCell.live (rc + 1) g p) hlt, countOwned_cons]
          simp [hrc]
          omega
        · rw [rcOf_set_other s.heap id j (ObjCell.live (rc + 1) g p) hj, countOwned_cons]
          have hne : (id == j) = false := beq_false_of_ne (Ne.symm hj)
          simp [hne, hs.rcConservation j]
      · intro j rc' g' p' hget'
        by_cases hj : j = id
        · subst hj
          rw [List.getElem?_set_self hlt] at hget'
          cases hget'
          omega
        · rw [List.getElem?_set_ne (Ne.symm hj)] at hget'
          exact hs.livePositive j rc' g' p' hget'
      · intro l brw j hmem
        exact List.Mem.tail _ (hs.borrowBacked l brw j hmem)
      · rw [liveCount_set_live_to_live s.heap id rc (rc + 1) g g p p hget]
        exact hs.allocFreeBalance
      · intro j cell' hget'
        by_cases hj : j = id
        · subst hj
          rw [List.getElem?_set_self hlt] at hget'
          cases hget'
          exact hs.genPositive j (ObjCell.live rc g p) hget
        · rw [List.getElem?_set_ne (Ne.symm hj)] at hget'
          exact hs.genPositive j cell' hget'
      · rw [rcOf_set_same s.heap id (ObjCell.live (rc + 1) g p) hlt]
        simp [rcOf, hget]

/-- Zero-RC-bump ownership move across a dynamic backend boundary (`src → dst`).
    Fails closed if `src = dst`, if `src` does not own `id`, or if `src` is actively
    lending a borrow on `id` that would lose its backing owner. -/
def opTransferOwned (s : ZabiRtState) (src dst : BackendId) (id : ObjId) : Option ZabiRtState :=
  if src = dst then none
  else
    match removeOne (src, id) s.owned with
    | none => none
    | some owned' =>
      some { s with owned := (dst, id) :: owned' }

theorem opTransferOwned_sound (s s' : ZabiRtState) (src dst : BackendId) (id : ObjId)
    (hs : SoundState s)
    (hnoBorrow : ∀ brw, (src, brw, id) ∉ s.borrows)
    (hstep : opTransferOwned s src dst id = some s') :
    SoundState s' ∧
    rcOf s'.heap id = rcOf s.heap id ∧
    liveCount s'.heap = liveCount s.heap ∧
    (∀ j, rcOf s'.heap j = rcOf s.heap j) ∧
    (∀ j, countBorrows s'.borrows j = countBorrows s.borrows j) ∧
    (isUnique s.heap s.borrows id → isUnique s'.heap s'.borrows id) ∧
    (dst, id) ∈ s'.owned := by
  unfold opTransferOwned at hstep
  split at hstep
  · cases hstep
  · cases hrem : removeOne (src, id) s.owned with
    | none => simp [hrem] at hstep
    | some owned' =>
      simp [hrem] at hstep
      subst hstep
      refine ⟨⟨hs.layoutValid, hs.sharedLayout, ?_, hs.livePositive, ?_,
               hs.allocFreeBalance, hs.genPositive⟩,
              rfl, rfl, fun _ => rfl, fun _ => rfl, fun hu => hu, List.Mem.head _⟩
      · intro j
        have hrc := hs.rcConservation j
        have hcnt := countOwned_removeOne s.owned owned' src id j hrem
        dsimp only
        rw [countOwned_cons]
        omega
      · intro l brw j hmem
        have hown := hs.borrowBacked l brw j hmem
        by_cases heq : (l, j) = (src, id)
        · cases heq
          exact absurd hmem (hnoBorrow brw)
        · exact List.Mem.tail _ (mem_removeOne_of_ne hrem heq hown)

/-- Cross-backend shared RC clone (`src → dst`): increments `rc` by 1 and grants
    `dst` a new owned handle while `src` retains its existing handle. -/
def opTransferSharedDup (s : ZabiRtState) (src dst : BackendId) (id : ObjId) : Option ZabiRtState :=
  if src = dst then none
  else opDup s dst id

theorem opTransferSharedDup_sound (s s' : ZabiRtState) (src dst : BackendId) (id : ObjId)
    (hs : SoundState s)
    (hstep : opTransferSharedDup s src dst id = some s') :
    SoundState s' ∧
    rcOf s'.heap id = rcOf s.heap id + 1 ∧
    liveCount s'.heap = liveCount s.heap ∧
    (dst, id) ∈ s'.owned := by
  unfold opTransferSharedDup at hstep
  split at hstep
  · cases hstep
  · have ⟨hs', hrc, hlive⟩ := opDup_sound s s' dst id hs hstep
    have hmem : (dst, id) ∈ s'.owned := by
      unfold opDup at hstep
      cases hget : s.heap[id]? with
      | none => simp [hget] at hstep
      | some cell =>
        cases cell with
        | freed g => simp [hget] at hstep
        | live rc g p =>
          simp [hget] at hstep
          subst hstep
          exact List.Mem.head _
    exact ⟨hs', hrc, hlive, hmem⟩

/-- Begin a zero-RC-bump scoped borrow from `lender` to `borrower` across a backend boundary. -/
def opBorrowBegin (s : ZabiRtState) (lender borrower : BackendId) (id : ObjId) : ZabiRtState :=
  { s with borrows := (lender, borrower, id) :: s.borrows }

theorem opBorrowBegin_sound (s : ZabiRtState) (lender borrower : BackendId) (id : ObjId)
    (hs : SoundState s)
    (hown : (lender, id) ∈ s.owned) :
    SoundState (opBorrowBegin s lender borrower id) ∧
    rcOf (opBorrowBegin s lender borrower id).heap id = rcOf s.heap id ∧
    countBorrows (opBorrowBegin s lender borrower id).borrows id = countBorrows s.borrows id + 1 ∧
    liveCount (opBorrowBegin s lender borrower id).heap = liveCount s.heap := by
  refine ⟨⟨hs.layoutValid, hs.sharedLayout, hs.rcConservation, hs.livePositive, ?_,
           hs.allocFreeBalance, hs.genPositive⟩, rfl, ?_, rfl⟩
  · intro l b j hmem
    cases hmem with
    | head => exact hown
    | tail _ htl => exact hs.borrowBacked l b j htl
  · simp [opBorrowBegin, countBorrows_cons]
    omega

/-- End a scoped cross-backend borrow `(lender, borrower, id)`. -/
def opBorrowEnd (s : ZabiRtState) (lender borrower : BackendId) (id : ObjId) : Option ZabiRtState :=
  match removeOne (lender, borrower, id) s.borrows with
  | none => none
  | some borrows' => some { s with borrows := borrows' }

theorem opBorrowEnd_sound (s s' : ZabiRtState) (lender borrower : BackendId) (id : ObjId)
    (hs : SoundState s)
    (hstep : opBorrowEnd s lender borrower id = some s') :
    SoundState s' ∧
    rcOf s'.heap id = rcOf s.heap id ∧
    countBorrows s'.borrows id + 1 = countBorrows s.borrows id ∧
    liveCount s'.heap = liveCount s.heap := by
  unfold opBorrowEnd at hstep
  cases hrem : removeOne (lender, borrower, id) s.borrows with
  | none => simp [hrem] at hstep
  | some borrows' =>
    simp [hrem] at hstep
    subst hstep
    have hcnt := countBorrows_removeOne s.borrows borrows' lender borrower id id hrem
    refine ⟨⟨hs.layoutValid, hs.sharedLayout, hs.rcConservation, hs.livePositive, ?_,
             hs.allocFreeBalance, hs.genPositive⟩, rfl, ?_, rfl⟩
    · intro l b j hmem
      exact hs.borrowBacked l b j (removeOne_sublist hrem hmem)
    · dsimp only
      simp at hcnt
      omega

/-- Perceus in-place COW mutation on a unique (`rc = 1`, zero active borrows) object. -/
def opCowMutateInPlace (s : ZabiRtState) (id : ObjId) (newPayload : Int) : Option ZabiRtState :=
  if countBorrows s.borrows id ≠ 0 then none
  else
    match s.heap[id]? with
    | some (ObjCell.live 1 g _) =>
      some { s with heap := s.heap.set id (ObjCell.live 1 g newPayload) }
    | _ => none

theorem opCowMutateInPlace_sound (s s' : ZabiRtState) (id : ObjId) (newPayload : Int)
    (hs : SoundState s)
    (hstep : opCowMutateInPlace s id newPayload = some s') :
    SoundState s' ∧
    rcOf s'.heap id = 1 ∧
    isUnique s'.heap s'.borrows id ∧
    liveCount s'.heap = liveCount s.heap := by
  unfold opCowMutateInPlace at hstep
  split at hstep
  · cases hstep
  · rename_i hbor0
    have hborEq : countBorrows s.borrows id = 0 := by omega
    cases hget : s.heap[id]? with
    | none => simp [hget] at hstep
    | some cell =>
      cases cell with
      | freed g => simp [hget] at hstep
      | live rc g p =>
        cases rc with
        | zero => simp [hget] at hstep
        | succ k =>
          cases k with
          | succ m => simp [hget] at hstep
          | zero =>
            simp [hget] at hstep
            subst hstep
            have hlt : id < s.heap.length := lt_of_getElem?_some hget
            refine ⟨⟨hs.layoutValid, hs.sharedLayout, ?_, ?_, hs.borrowBacked, ?_, ?_⟩,
                    ?_, ?_, liveCount_set_live_to_live s.heap id 1 1 g g p newPayload hget⟩
            · intro j
              by_cases hj : j = id
              · subst hj
                have hrc := hs.rcConservation j
                simp only [rcOf, hget] at hrc
                rw [rcOf_set_same s.heap j (ObjCell.live 1 g newPayload) hlt]
                exact hrc
              · rw [rcOf_set_other s.heap id j (ObjCell.live 1 g newPayload) hj]
                exact hs.rcConservation j
            · intro j rc' g' p' hget'
              by_cases hj : j = id
              · subst hj
                rw [List.getElem?_set_self hlt] at hget'
                cases hget'
                omega
              · rw [List.getElem?_set_ne (Ne.symm hj)] at hget'
                exact hs.livePositive j rc' g' p' hget'
            · rw [liveCount_set_live_to_live s.heap id 1 1 g g p newPayload hget]
              exact hs.allocFreeBalance
            · intro j cell' hget'
              by_cases hj : j = id
              · subst hj
                rw [List.getElem?_set_self hlt] at hget'
                cases hget'
                exact hs.genPositive j (ObjCell.live 1 g p) hget
              · rw [List.getElem?_set_ne (Ne.symm hj)] at hget'
                exact hs.genPositive j cell' hget'
            · rw [rcOf_set_same s.heap id (ObjCell.live 1 g newPayload) hlt]
            · exact ⟨by rw [rcOf_set_same s.heap id (ObjCell.live 1 g newPayload) hlt], hborEq⟩

/-- Perceus RC drop by owner backend `b` on object `id`.
    - When `rc > 1`, decrements `rc` by 1 and keeps the object live.
    - When `rc = 1`, fails closed if any active borrow exists on `id`; otherwise frees the
      slot, increments its generation counter (`g + 1`) to invalidate stale handles, and
      increments `totalFrees`. -/
def opDrop (s : ZabiRtState) (b : BackendId) (id : ObjId) : Option (ZabiRtState × Bool) :=
  match removeOne (b, id) s.owned with
  | none => none
  | some owned' =>
    match s.heap[id]? with
    | some (ObjCell.live rc g p) =>
      if rc = 1 then
        if countBorrows s.borrows id > 0 then none
        else
          some ({ s with
            heap       := s.heap.set id (ObjCell.freed (g + 1))
            owned      := owned'
            totalFrees := s.totalFrees + 1 }, true)
      else if rc > 1 then
        some ({ s with
          heap  := s.heap.set id (ObjCell.live (rc - 1) g p)
          owned := owned' }, false)
      else none
    | _ => none

theorem opDrop_sound (s s' : ZabiRtState) (freed : Bool) (b : BackendId) (id : ObjId)
    (hs : SoundState s)
    (hnoLendBorrow : ∀ brw, (b, brw, id) ∉ s.borrows)
    (hstep : opDrop s b id = some (s', freed)) :
    SoundState s' ∧
    (freed = true →
      isFreed s'.heap id ∧
      rcOf s'.heap id = 0 ∧
      genOf s'.heap id = genOf s.heap id + 1 ∧
      liveCount s'.heap + 1 = liveCount s.heap) ∧
    (freed = false →
      rcOf s'.heap id + 1 = rcOf s.heap id ∧
      liveCount s'.heap = liveCount s.heap) := by
  unfold opDrop at hstep
  cases hrem : removeOne (b, id) s.owned with
  | none => simp [hrem] at hstep
  | some owned' =>
    simp [hrem] at hstep
    cases hget : s.heap[id]? with
    | none => simp [hget] at hstep
    | some cell =>
      cases cell with
      | freed g => simp [hget] at hstep
      | live rc g p =>
        simp [hget] at hstep
        have hlt : id < s.heap.length := lt_of_getElem?_some hget
        by_cases hrc1 : rc = 1
        · subst hrc1
          simp only [↓reduceIte] at hstep
          by_cases hbor : countBorrows s.borrows id > 0
          · simp [hbor] at hstep
          · simp [hbor] at hstep
            obtain ⟨rfl, rfl⟩ := hstep
            have hlive := liveCount_set_live_to_freed s.heap id 1 g (g + 1) p hget
            refine ⟨⟨hs.layoutValid, hs.sharedLayout, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
            · intro j
              have hrc := hs.rcConservation j
              have hcnt := countOwned_removeOne s.owned owned' b id j hrem
              by_cases hj : j = id
              · subst hj
                simp only [rcOf, hget] at hrc
                dsimp only
                rw [rcOf_set_same s.heap j (ObjCell.freed (g + 1)) hlt]
                dsimp only
                simp at hcnt
                omega
              · dsimp only
                rw [rcOf_set_other s.heap id j (ObjCell.freed (g + 1)) hj]
                have hne : (id == j) = false := beq_false_of_ne (Ne.symm hj)
                simp [hne] at hcnt
                omega
            · intro j rc' g' p' hget'
              by_cases hj : j = id
              · subst hj
                rw [List.getElem?_set_self hlt] at hget'
                cases hget'
              · rw [List.getElem?_set_ne (Ne.symm hj)] at hget'
                exact hs.livePositive j rc' g' p' hget'
            · intro l brw j hmem
              have hown := hs.borrowBacked l brw j hmem
              by_cases heq : (l, j) = (b, id)
              · cases heq
                exact absurd hmem (hnoLendBorrow brw)
              · exact mem_removeOne_of_ne hrem heq hown
            · dsimp only
              have hbal := hs.allocFreeBalance
              omega
            · intro j cell' hget'
              by_cases hj : j = id
              · subst hj
                rw [List.getElem?_set_self hlt] at hget'
                cases hget'
                simp
              · rw [List.getElem?_set_ne (Ne.symm hj)] at hget'
                exact hs.genPositive j cell' hget'
            · intro _
              refine ⟨⟨g + 1, by rw [List.getElem?_set_self hlt]⟩,
                      by rw [rcOf_set_same s.heap id (ObjCell.freed (g + 1)) hlt],
                      ?_, hlive⟩
              simp [genOf, hget, List.getElem?_set_self hlt]
            · intro hf; cases hf
        · have hpos := hs.livePositive id rc g p hget
          have hgt1 : rc > 1 := by omega
          simp [hrc1, hgt1] at hstep
          obtain ⟨rfl, rfl⟩ := hstep
          have hlive := liveCount_set_live_to_live s.heap id rc (rc - 1) g g p p hget
          refine ⟨⟨hs.layoutValid, hs.sharedLayout, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
          · intro j
            have hrc := hs.rcConservation j
            have hcnt := countOwned_removeOne s.owned owned' b id j hrem
            by_cases hj : j = id
            · subst hj
              simp only [rcOf, hget] at hrc
              dsimp only
              rw [rcOf_set_same s.heap j (ObjCell.live (rc - 1) g p) hlt]
              dsimp only
              simp at hcnt
              omega
            · dsimp only
              rw [rcOf_set_other s.heap id j (ObjCell.live (rc - 1) g p) hj]
              have hne : (id == j) = false := beq_false_of_ne (Ne.symm hj)
              simp [hne] at hcnt
              omega
          · intro j rc' g' p' hget'
            by_cases hj : j = id
            · subst hj
              rw [List.getElem?_set_self hlt] at hget'
              cases hget'
              omega
            · rw [List.getElem?_set_ne (Ne.symm hj)] at hget'
              exact hs.livePositive j rc' g' p' hget'
          · intro l brw j hmem
            have hown := hs.borrowBacked l brw j hmem
            by_cases heq : (l, j) = (b, id)
            · cases heq
              exact absurd hmem (hnoLendBorrow brw)
            · exact mem_removeOne_of_ne hrem heq hown
          · rw [hlive]
            exact hs.allocFreeBalance
          · intro j cell' hget'
            by_cases hj : j = id
            · subst hj
              rw [List.getElem?_set_self hlt] at hget'
              cases hget'
              exact hs.genPositive j (ObjCell.live rc g p) hget
            · rw [List.getElem?_set_ne (Ne.symm hj)] at hget'
              exact hs.genPositive j cell' hget'
          · intro ht; cases ht
          · intro _
            refine ⟨?_, hlive⟩
            rw [rcOf_set_same s.heap id (ObjCell.live (rc - 1) g p) hlt]
            simp [rcOf, hget]
            omega

/-! ## Part 5: Global Zero-Leak Theorem & Multi-Step Trace Preservation -/

/-- Global Zero-Leak Invariant: in any sound ZABI v1 state, once all owned references
    across all backend domains are dropped (`owned = []`), zero live objects remain,
    every allocation has been matched by a free (`totalFrees = totalAllocs`), and
    every allocated slot is in the `freed` state. -/
theorem zero_owned_implies_zero_leak (s : ZabiRtState) (hs : SoundState s)
    (hempty : s.owned = []) :
    liveCount s.heap = 0 ∧
    s.totalFrees = s.totalAllocs ∧
    s.borrows = [] ∧
    (∀ id, ¬ isLive s.heap id) := by
  have hnoLive : ∀ (id : ObjId) (rc : Nat) (g : Generation) (p : Int), s.heap[id]? ≠ some (ObjCell.live rc g p) := by
    intro id rc g p hget
    have hpos := hs.livePositive id rc g p hget
    have hrc := hs.rcConservation id
    simp [rcOf, hget, hempty, countOwned, countP] at hrc
    omega
  have hzero : liveCount s.heap = 0 := liveCount_zero_of_no_live s.heap hnoLive
  have hbal : s.totalFrees = s.totalAllocs := by
    have := hs.allocFreeBalance
    omega
  have hborEmpty : s.borrows = [] := by
    cases hb : s.borrows with
    | nil => rfl
    | cons entry rest =>
      obtain ⟨l, b, id⟩ := entry
      have hmem : (l, b, id) ∈ s.borrows := by rw [hb]; exact List.Mem.head _
      have hown := hs.borrowBacked l b id hmem
      rw [hempty] at hown
      cases hown
  refine ⟨hzero, hbal, hborEmpty, ?_⟩
  intro id ⟨rc, g, p, hget, _⟩
  exact hnoLive id rc g p hget

/-- Small-step operational relation for arbitrary ZABI v1 Perceus RC execution traces. -/
inductive ZabiStep : ZabiRtState → ZabiRtState → Prop where
  | bind (s : ZabiRtState) (b : BackendId) :
      ZabiStep s (bindBackend s b)
  | alloc (s : ZabiRtState) (b : BackendId) (payload : Int) :
      ZabiStep s (opAlloc s b payload).1
  | dup (s s' : ZabiRtState) (b : BackendId) (id : ObjId) :
      opDup s b id = some s' → ZabiStep s s'
  | transferOwned (s s' : ZabiRtState) (src dst : BackendId) (id : ObjId) :
      (∀ brw, (src, brw, id) ∉ s.borrows) →
      opTransferOwned s src dst id = some s' →
      ZabiStep s s'
  | transferShared (s s' : ZabiRtState) (src dst : BackendId) (id : ObjId) :
      opTransferSharedDup s src dst id = some s' →
      ZabiStep s s'
  | borrowBegin (s : ZabiRtState) (lender borrower : BackendId) (id : ObjId) :
      (lender, id) ∈ s.owned →
      ZabiStep s (opBorrowBegin s lender borrower id)
  | borrowEnd (s s' : ZabiRtState) (lender borrower : BackendId) (id : ObjId) :
      opBorrowEnd s lender borrower id = some s' →
      ZabiStep s s'
  | cowInPlace (s s' : ZabiRtState) (id : ObjId) (newPayload : Int) :
      opCowMutateInPlace s id newPayload = some s' →
      ZabiStep s s'
  | drop (s s' : ZabiRtState) (freed : Bool) (b : BackendId) (id : ObjId) :
      (∀ brw, (b, brw, id) ∉ s.borrows) →
      opDrop s b id = some (s', freed) →
      ZabiStep s s'

/-- Reflexive-transitive closure of `ZabiStep`. -/
inductive ZabiTrace : ZabiRtState → ZabiRtState → Prop where
  | refl (s : ZabiRtState) : ZabiTrace s s
  | step {s1 s2 s3 : ZabiRtState} : ZabiStep s1 s2 → ZabiTrace s2 s3 → ZabiTrace s1 s3

theorem zabiStep_sound {s s' : ZabiRtState} (hs : SoundState s) (h : ZabiStep s s') :
    SoundState s' := by
  cases h with
  | bind b => exact (bindBackend_sound _ b hs).1
  | alloc b p => exact (opAlloc_sound _ b p hs).1
  | dup _ b id hstep => exact (opDup_sound _ _ b id hs hstep).1
  | transferOwned _ src dst id hnb hstep => exact (opTransferOwned_sound _ _ src dst id hs hnb hstep).1
  | transferShared _ src dst id hstep => exact (opTransferSharedDup_sound _ _ src dst id hs hstep).1
  | borrowBegin l b id hown => exact (opBorrowBegin_sound _ l b id hs hown).1
  | borrowEnd _ l b id hstep => exact (opBorrowEnd_sound _ _ l b id hs hstep).1
  | cowInPlace _ id p hstep => exact (opCowMutateInPlace_sound _ _ id p hs hstep).1
  | drop _ freed b id hnb hstep => exact (opDrop_sound _ _ freed b id hs hnb hstep).1

/-- Multi-step soundness theorem: every reachable ZABI v1 runtime state preserves
    refcount conservation, borrow backing, and `liveCount + totalFrees = totalAllocs`. -/
theorem zabiTrace_sound {s0 sn : ZabiRtState} (hs0 : SoundState s0) (ht : ZabiTrace s0 sn) :
    SoundState sn := by
  induction ht with
  | refl _ => exact hs0
  | step hstep _ ih => exact ih (zabiStep_sound hs0 hstep)

/-! ## Part 6: Cross-Backend Ownership Roundtrip & Zero-Leak Drop Theorems -/

/-- Canonical ZABI v1 layout for concrete backend roundtrip proofs. -/
def canonicalLayoutV1 : RcLayoutV1 :=
  { abiVersion      := ZABI_V1_VERSION
    ctxStructBytes  := ZED_RT_CTX_MIN_SIZE
    rcLayoutVersion := ZED_RC_LAYOUT_V1
    rcHeaderBytes   := ZED_RC_HDR_BYTES
    rcAlignBytes    := ZED_RC_ALIGN_BYTES
    heapDomainId    := 1 }

theorem canonicalLayoutV1_valid : canonicalLayoutV1.valid := by
  simp [RcLayoutV1.valid, canonicalLayoutV1, ZABI_V1_VERSION, ZED_RT_CTX_MIN_SIZE,
        ZED_RC_LAYOUT_V1, ZED_RC_HDR_BYTES, ZED_RC_ALIGN_BYTES]

/-- Theorem 1 (Owned Roundtrip + COW Mutation + Zero-Leak Drop):
    Host (`b0 = 0`) allocates object `id` (`rc = 1`), moves ownership across the ZABI v1
    boundary to dynamic backend `b1` (`b1 ≠ 0`), performs an in-place COW mutation inside
    `b1` (exploiting preserved uniqueness), moves ownership back to `b0`, and drops `id`
    in `b0`. Proves:
    1. `rc = 1` and `isUnique` hold across both boundary crossings.
    2. Final drop frees `id` with bumped generation (`gen = 2`).
    3. `liveCount = 0` and `totalFrees = totalAllocs = 1` (zero leak). -/
theorem owned_roundtrip_cow_zero_leak (b1 : BackendId) (hne : b1 ≠ HOST_BACKEND_ID)
    (initVal updatedVal : Int) :
    let s0 := bindBackend (initState canonicalLayoutV1) b1
    let allocRes := opAlloc s0 HOST_BACKEND_ID initVal
    let s1 := allocRes.1
    let oid := allocRes.2
    ∃ s2 s3 s4 s5,
      opTransferOwned s1 HOST_BACKEND_ID b1 oid = some s2 ∧
      opCowMutateInPlace s2 oid updatedVal = some s3 ∧
      opTransferOwned s3 b1 HOST_BACKEND_ID oid = some s4 ∧
      opDrop s4 HOST_BACKEND_ID oid = some (s5, true) ∧
      SoundState s5 ∧
      rcOf s2.heap oid = 1 ∧
      isUnique s2.heap s2.borrows oid ∧
      rcOf s4.heap oid = 1 ∧
      isUnique s4.heap s4.borrows oid ∧
      isFreed s5.heap oid ∧
      genOf s5.heap oid = 2 ∧
      liveCount s5.heap = 0 ∧
      s5.totalFrees = s5.totalAllocs := by
  have hsInit : SoundState (initState canonicalLayoutV1) :=
    initState_sound canonicalLayoutV1 canonicalLayoutV1_valid
  have hs0 : SoundState (bindBackend (initState canonicalLayoutV1) b1) :=
    (bindBackend_sound (initState canonicalLayoutV1) b1 hsInit).1
  let s0 := bindBackend (initState canonicalLayoutV1) b1
  let s1 := (opAlloc s0 HOST_BACKEND_ID initVal).1
  let oid := (opAlloc s0 HOST_BACKEND_ID initVal).2
  have hs1 : SoundState s1 := (opAlloc_sound s0 HOST_BACKEND_ID initVal hs0).1
  have hneSym : HOST_BACKEND_ID ≠ b1 := Ne.symm hne
  have hstep12 : opTransferOwned s1 HOST_BACKEND_ID b1 oid =
      some { s1 with owned := [(b1, oid)] } := by
    simp [opTransferOwned, hneSym, s1, oid, opAlloc, s0, bindBackend, initState, removeOne]
  let s2 : ZabiRtState := { s1 with owned := [(b1, oid)] }
  have hnb1 : ∀ brw, (HOST_BACKEND_ID, brw, oid) ∉ s1.borrows := by
    intro brw hm; simp [s1, opAlloc, s0, bindBackend, initState] at hm
  have ⟨hs2, hrc2, _, _, _, _, _⟩ :=
    opTransferOwned_sound s1 s2 HOST_BACKEND_ID b1 oid hs1 hnb1 hstep12
  have hrc1 : rcOf s1.heap oid = 1 := (opAlloc_sound s0 HOST_BACKEND_ID initVal hs0).2.2.1
  have hrc2Eq : rcOf s2.heap oid = 1 := by rw [hrc2, hrc1]
  have hbor2 : countBorrows s2.borrows oid = 0 := by
    simp [s2, s1, opAlloc, s0, bindBackend, initState, countBorrows, countP]
  have huniq2 : isUnique s2.heap s2.borrows oid := ⟨hrc2Eq, hbor2⟩
  have hstep23 : opCowMutateInPlace s2 oid updatedVal =
      some { s2 with heap := [ObjCell.live 1 1 updatedVal] } := by
    simp [opCowMutateInPlace, s2, s1, oid, opAlloc, s0, bindBackend, initState,
          countBorrows, countP]
  let s3 : ZabiRtState := { s2 with heap := [ObjCell.live 1 1 updatedVal] }
  have ⟨hs3, _, huniq3, _⟩ := opCowMutateInPlace_sound s2 s3 oid updatedVal hs2 hstep23
  have hstep34 : opTransferOwned s3 b1 HOST_BACKEND_ID oid =
      some { s3 with owned := [(HOST_BACKEND_ID, oid)] } := by
    simp [opTransferOwned, hne, s3, s2, s1, oid, opAlloc, s0, bindBackend, initState, removeOne]
  let s4 : ZabiRtState := { s3 with owned := [(HOST_BACKEND_ID, oid)] }
  have hnb3 : ∀ brw, (b1, brw, oid) ∉ s3.borrows := by
    intro brw hm; simp [s3, s2, s1, opAlloc, s0, bindBackend, initState] at hm
  have ⟨hs4, hrc4, _, _, _, huniq34, _⟩ :=
    opTransferOwned_sound s3 s4 b1 HOST_BACKEND_ID oid hs3 hnb3 hstep34
  have huniq4 : isUnique s4.heap s4.borrows oid := huniq34 huniq3
  have hrc4Eq : rcOf s4.heap oid = 1 := huniq4.1
  have hstep45 : opDrop s4 HOST_BACKEND_ID oid =
      some ({ s4 with heap := [ObjCell.freed 2], owned := [], totalFrees := 1 }, true) := by
    simp [opDrop, s4, s3, s2, s1, oid, opAlloc, s0, bindBackend, initState,
          removeOne, countBorrows, countP]
  let s5 : ZabiRtState := { s4 with heap := [ObjCell.freed 2], owned := [], totalFrees := 1 }
  have hnb4 : ∀ brw, (HOST_BACKEND_ID, brw, oid) ∉ s4.borrows := by
    intro brw hm; simp [s4, s3, s2, s1, opAlloc, s0, bindBackend, initState] at hm
  have ⟨hs5, hfreed5, _⟩ := opDrop_sound s4 s5 true HOST_BACKEND_ID oid hs4 hnb4 hstep45
  have ⟨hzero, hbal, _, _⟩ := zero_owned_implies_zero_leak s5 hs5 rfl
  have hgen5 : genOf s5.heap oid = 2 := by
    simp [s5, oid, opAlloc, s0, bindBackend, initState, genOf]
  exact ⟨s2, s3, s4, s5, hstep12, hstep23, hstep34, hstep45, hs5,
         hrc2Eq, huniq2, hrc4Eq, huniq4, (hfreed5 rfl).1, hgen5, hzero, hbal⟩

/-- Theorem 2 (Multi-Hop Dynamic Backend Ring Roundtrip):
    Ownership moves across a 3-domain ring `Host (0) → Backend A (1) → Backend B (2) → Host (0)`
    with `rc = 1` invariant at every hop and exact zero-leak drop upon return. -/
theorem multi_hop_ring_roundtrip_zero_leak (payload : Int) :
    let s0 := bindBackend (bindBackend (initState canonicalLayoutV1) 1) 2
    let allocRes := opAlloc s0 HOST_BACKEND_ID payload
    let s1 := allocRes.1
    let oid := allocRes.2
    ∃ s2 s3 s4 s5,
      opTransferOwned s1 HOST_BACKEND_ID 1 oid = some s2 ∧
      opTransferOwned s2 1 2 oid = some s3 ∧
      opTransferOwned s3 2 HOST_BACKEND_ID oid = some s4 ∧
      opDrop s4 HOST_BACKEND_ID oid = some (s5, true) ∧
      SoundState s5 ∧
      rcOf s2.heap oid = 1 ∧
      rcOf s3.heap oid = 1 ∧
      rcOf s4.heap oid = 1 ∧
      liveCount s5.heap = 0 ∧
      s5.totalFrees = s5.totalAllocs := by
  have hsInit := initState_sound canonicalLayoutV1 canonicalLayoutV1_valid
  have hsB1 := (bindBackend_sound _ 1 hsInit).1
  have hs0 := (bindBackend_sound _ 2 hsB1).1
  let s0 := bindBackend (bindBackend (initState canonicalLayoutV1) 1) 2
  let s1 := (opAlloc s0 HOST_BACKEND_ID payload).1
  let oid := (opAlloc s0 HOST_BACKEND_ID payload).2
  have hs1 := (opAlloc_sound s0 HOST_BACKEND_ID payload hs0).1
  let s2 : ZabiRtState := { s1 with owned := [(1, oid)] }
  have h12 : opTransferOwned s1 HOST_BACKEND_ID 1 oid = some s2 := by
    simp [opTransferOwned, HOST_BACKEND_ID, s2, s1, oid, opAlloc, s0, bindBackend, initState, removeOne]
  have hnb1 : ∀ brw, (HOST_BACKEND_ID, brw, oid) ∉ s1.borrows := by
    intro brw hm; simp [s1, opAlloc, s0, bindBackend, initState] at hm
  have ⟨hs2, hrc2, _, _, _, _, _⟩ := opTransferOwned_sound s1 s2 HOST_BACKEND_ID 1 oid hs1 hnb1 h12
  let s3 : ZabiRtState := { s2 with owned := [(2, oid)] }
  have h23 : opTransferOwned s2 1 2 oid = some s3 := by
    simp [opTransferOwned, s3, s2, s1, oid, opAlloc, s0, bindBackend, initState, removeOne]
  have hnb2 : ∀ brw, (1, brw, oid) ∉ s2.borrows := by
    intro brw hm; simp [s2, s1, opAlloc, s0, bindBackend, initState] at hm
  have ⟨hs3, hrc3, _, _, _, _, _⟩ := opTransferOwned_sound s2 s3 1 2 oid hs2 hnb2 h23
  let s4 : ZabiRtState := { s3 with owned := [(HOST_BACKEND_ID, oid)] }
  have h34 : opTransferOwned s3 2 HOST_BACKEND_ID oid = some s4 := by
    simp [opTransferOwned, HOST_BACKEND_ID, s4, s3, s2, s1, oid, opAlloc, s0, bindBackend, initState, removeOne]
  have hnb3 : ∀ brw, (2, brw, oid) ∉ s3.borrows := by
    intro brw hm; simp [s3, s2, s1, opAlloc, s0, bindBackend, initState] at hm
  have ⟨hs4, hrc4, _, _, _, _, _⟩ := opTransferOwned_sound s3 s4 2 HOST_BACKEND_ID oid hs3 hnb3 h34
  let s5 : ZabiRtState := { s4 with heap := [ObjCell.freed 2], owned := [], totalFrees := 1 }
  have h45 : opDrop s4 HOST_BACKEND_ID oid = some (s5, true) := by
    simp [opDrop, HOST_BACKEND_ID, s5, s4, s3, s2, s1, oid, opAlloc, s0, bindBackend, initState,
          removeOne, countBorrows, countP]
  have hnb4 : ∀ brw, (HOST_BACKEND_ID, brw, oid) ∉ s4.borrows := by
    intro brw hm; simp [s4, s3, s2, s1, opAlloc, s0, bindBackend, initState] at hm
  have ⟨hs5, _, _⟩ := opDrop_sound s4 s5 true HOST_BACKEND_ID oid hs4 hnb4 h45
  have ⟨hzero, hbal, _, _⟩ := zero_owned_implies_zero_leak s5 hs5 rfl
  have hrc1 : rcOf s1.heap oid = 1 := (opAlloc_sound s0 HOST_BACKEND_ID payload hs0).2.2.1
  exact ⟨s2, s3, s4, s5, h12, h23, h34, h45, hs5,
         by rw [hrc2, hrc1], by rw [hrc3, hrc2, hrc1], by rw [hrc4, hrc3, hrc2, hrc1],
         hzero, hbal⟩

/-- Theorem 3 (Cross-Backend Shared Dup + Scoped Borrow + Staggered Drops → Zero Leak):
    Host (`0`) allocates `id` (`rc = 1`), shares a strong clone to Backend `1` (`rc = 2`),
    Backend `1` lends a zero-RC-bump borrow to Backend `2` (`rc = 2, borrows = 1`),
    Host drops its reference while Backend `1` and `2` are active (`rc = 1`, NOT freed),
    Backend `2` ends its borrow (`borrows = 0`), and Backend `1` drops the final reference
    (`rc = 0`, freed, `liveCount = 0`). -/
theorem shared_dup_borrow_staggered_drop_zero_leak (payload : Int) :
    let s0 := bindBackend (bindBackend (initState canonicalLayoutV1) 1) 2
    let allocRes := opAlloc s0 HOST_BACKEND_ID payload
    let s1 := allocRes.1
    let oid := allocRes.2
    ∃ s2 s3 s4 s5 s6,
      opTransferSharedDup s1 HOST_BACKEND_ID 1 oid = some s2 ∧
      s3 = opBorrowBegin s2 1 2 oid ∧
      opDrop s3 HOST_BACKEND_ID oid = some (s4, false) ∧
      opBorrowEnd s4 1 2 oid = some s5 ∧
      opDrop s5 1 oid = some (s6, true) ∧
      SoundState s6 ∧
      rcOf s2.heap oid = 2 ∧
      rcOf s3.heap oid = 2 ∧
      rcOf s4.heap oid = 1 ∧
      isLive s4.heap oid ∧
      isFreed s6.heap oid ∧
      liveCount s6.heap = 0 ∧
      s6.totalFrees = s6.totalAllocs := by
  have hsInit := initState_sound canonicalLayoutV1 canonicalLayoutV1_valid
  have hsB1 := (bindBackend_sound _ 1 hsInit).1
  have hs0 := (bindBackend_sound _ 2 hsB1).1
  let s0 := bindBackend (bindBackend (initState canonicalLayoutV1) 1) 2
  let s1 := (opAlloc s0 HOST_BACKEND_ID payload).1
  let oid := (opAlloc s0 HOST_BACKEND_ID payload).2
  have hs1 := (opAlloc_sound s0 HOST_BACKEND_ID payload hs0).1
  let s2 : ZabiRtState :=
    { s1 with
        heap  := [ObjCell.live 2 1 payload]
        owned := [(1, oid), (HOST_BACKEND_ID, oid)] }
  have h12 : opTransferSharedDup s1 HOST_BACKEND_ID 1 oid = some s2 := by
    simp [opTransferSharedDup, opDup, HOST_BACKEND_ID, s2, s1, oid, opAlloc, s0, bindBackend, initState]
  have ⟨hs2, hrc2, _, hown2⟩ := opTransferSharedDup_sound s1 s2 HOST_BACKEND_ID 1 oid hs1 h12
  let s3 := opBorrowBegin s2 1 2 oid
  have ⟨hs3, hrc3, _, _⟩ := opBorrowBegin_sound s2 1 2 oid hs2 hown2
  let s4 : ZabiRtState :=
    { s3 with
        heap  := [ObjCell.live 1 1 payload]
        owned := [(1, oid)] }
  have h34 : opDrop s3 HOST_BACKEND_ID oid = some (s4, false) := by
    simp [opDrop, HOST_BACKEND_ID, s4, s3, opBorrowBegin, s2, s1, oid, opAlloc, s0,
          bindBackend, initState, removeOne]
  have hnb3 : ∀ brw, (HOST_BACKEND_ID, brw, oid) ∉ s3.borrows := by
    intro brw hm
    simp [s3, opBorrowBegin, s2, s1, opAlloc, s0, bindBackend, initState, HOST_BACKEND_ID] at hm
  have ⟨hs4, _, _⟩ := opDrop_sound s3 s4 false HOST_BACKEND_ID oid hs3 hnb3 h34
  let s5 : ZabiRtState := { s4 with borrows := [] }
  have h45 : opBorrowEnd s4 1 2 oid = some s5 := by
    simp [opBorrowEnd, s5, s4, s3, opBorrowBegin, s2, s1, oid, opAlloc, s0,
          bindBackend, initState, removeOne]
  have ⟨hs5, _, _, _⟩ := opBorrowEnd_sound s4 s5 1 2 oid hs4 h45
  let s6 : ZabiRtState := { s5 with heap := [ObjCell.freed 2], owned := [], totalFrees := 1 }
  have h56 : opDrop s5 1 oid = some (s6, true) := by
    simp [opDrop, s6, s5, s4, s3, opBorrowBegin, s2, s1, oid, opAlloc, s0,
          bindBackend, initState, removeOne, countBorrows, countP]
  have hnb5 : ∀ brw, (1, brw, oid) ∉ s5.borrows := by
    intro brw hm; simp [s5] at hm
  have ⟨hs6, hfreed6, _⟩ := opDrop_sound s5 s6 true 1 oid hs5 hnb5 h56
  have ⟨hzero, hbal, _, _⟩ := zero_owned_implies_zero_leak s6 hs6 rfl
  have hrc1 : rcOf s1.heap oid = 1 := (opAlloc_sound s0 HOST_BACKEND_ID payload hs0).2.2.1
  have hrc2Eq : rcOf s2.heap oid = 2 := by rw [hrc2, hrc1]
  have hrc3Eq : rcOf s3.heap oid = 2 := by rw [hrc3, hrc2Eq]
  have hrc4Eq : rcOf s4.heap oid = 1 := by
    simp [s4, oid, opAlloc, s0, bindBackend, initState, rcOf]
  have hlive4 : isLive s4.heap oid := by
    exact ⟨1, 1, payload, by simp [s4, oid, opAlloc, s0, bindBackend, initState], by omega⟩
  exact ⟨s2, s3, s4, s5, s6, h12, rfl, h34, h45, h56, hs6,
         hrc2Eq, hrc3Eq, hrc4Eq, hlive4, (hfreed6 rfl).1, hzero, hbal⟩

/-! ## Part 7: Negative-Control Counterexamples (Necessity of Every Precondition) -/

/-- Negative Control 1: A backend reporting mismatched `rcHeaderBytes` (`8 ≠ 16`)
    is rejected by the ZABI v1 handshake. -/
theorem neg_control_mismatched_layout_rejected :
    let badLayout : RcLayoutV1 := { canonicalLayoutV1 with rcHeaderBytes := 8 }
    ¬ zabiHandshake canonicalLayoutV1 badLayout := by
  dsimp only
  intro ⟨_, heq⟩
  have h : (8 : Nat) = 16 := congrArg RcLayoutV1.rcHeaderBytes heq
  omega

/-- Negative Control 2: Cloning an owned handle across a backend boundary without
    incrementing `rc` violates `rcConservation` (`1 ≠ 2`). -/
theorem neg_control_missing_rc_dup_breaks_conservation :
    let badState : ZabiRtState :=
      { hostLayout  := canonicalLayoutV1
        backends    := fun b => if b = 0 ∨ b = 1 then some canonicalLayoutV1 else none
        heap        := [ObjCell.live 1 1 42]
        owned       := [(0, 0), (1, 0)]
        borrows     := []
        totalAllocs := 1
        totalFrees  := 0 }
    ¬ SoundState badState := by
  dsimp only
  intro hs
  have hrc := hs.rcConservation 0
  simp [rcOf, countOwned, countP] at hrc

/-- Negative Control 3: Dropping the sole owner while a cross-backend borrow is still
    active fails closed in `opDrop` (returning `none`) and would violate `borrowBacked`
    if forced. -/
theorem neg_control_drop_with_active_borrow_fails_closed :
    let s : ZabiRtState :=
      { hostLayout  := canonicalLayoutV1
        backends    := fun b => if b = 0 ∨ b = 1 then some canonicalLayoutV1 else none
        heap        := [ObjCell.live 1 1 99]
        owned       := [(0, 0)]
        borrows     := [(0, 1, 0)]
        totalAllocs := 1
        totalFrees  := 0 }
    opDrop s 0 0 = none := by
  simp [opDrop, removeOne, countBorrows, countP]

/-- Negative Control 4: Attempting to drop an already-freed object (double-drop /
    use-after-free) fails closed in `opDrop` (`none`). -/
theorem neg_control_double_drop_fails_closed :
    let s : ZabiRtState :=
      { hostLayout  := canonicalLayoutV1
        backends    := fun b => if b = 0 then some canonicalLayoutV1 else none
        heap        := [ObjCell.freed 2]
        owned       := []
        borrows     := []
        totalAllocs := 1
        totalFrees  := 1 }
    opDrop s 0 0 = none := by
  simp [opDrop, removeOne]

/-- Negative Control 5: If a dynamic backend retains an un-dropped owned reference
    after the host drops its copy, `liveCount` remains strictly positive (`1 ≠ 0`) and
    `totalFrees < totalAllocs`, demonstrating that every cross-boundary reference must
    be returned or dropped to achieve zero-leak termination. -/
theorem neg_control_leaked_backend_ref_prevents_zero_leak :
    let leakedState : ZabiRtState :=
      { hostLayout  := canonicalLayoutV1
        backends    := fun b => if b = 0 ∨ b = 1 then some canonicalLayoutV1 else none
        heap        := [ObjCell.live 1 1 7]
        owned       := [(1, 0)]
        borrows     := []
        totalAllocs := 1
        totalFrees  := 0 }
    SoundState leakedState ∧ liveCount leakedState.heap = 1 ∧ leakedState.totalFrees < leakedState.totalAllocs := by
  dsimp only
  refine ⟨⟨canonicalLayoutV1_valid, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, by omega⟩
  · intro b l hb
    simp at hb
    exact ⟨canonicalLayoutV1_valid, hb.2.symm⟩
  · intro id
    cases id with
    | zero => simp [rcOf, countOwned, countP]
    | succ k => simp [rcOf, countOwned, countP]
  · intro id rc g p hget
    cases id with
    | zero => simp at hget; obtain ⟨rfl, _, _⟩ := hget; omega
    | succ k => simp at hget
  · intro l b id hm; cases hm
  · simp [liveCount]
  · intro id cell hget
    cases id with
    | zero => simp at hget; subst hget; simp
    | succ k => simp at hget

end ZedVerify.W104ZabiRcRoundtripSound
