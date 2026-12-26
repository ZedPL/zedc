/-
  Zero-Trust Lean 4 Formal Soundness Proof:
  Perceus Reference-Count Balance Across a ZABI v1 Dylib Call Boundary
  with Shared `ZedRtContextV1` (`verify/lean/W101_ZabiPerceusSoundness.lean`)
  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/W101_ZabiPerceusSoundness.lean
-/
namespace ZedVerify.W101ZabiPerceusSoundness

/-! ## Part 1: ZABI v1 Handshake & Shared `ZedRtContextV1` Descriptor -/
abbrev ObjId := Nat
abbrev ModuleId := Nat
def ZABI_V1_VERSION : Nat := 1
def ZED_RT_CTX_MIN_SIZE : Nat := 160
def ZED_RC_LAYOUT_V1 : Nat := 1
def ZED_RC_HDR_BYTES : Nat := 16
/-- Formal model of `ZedRtContextV1` (`sizeof == 160` bytes) shared across
    the host and all dynamically loaded `ZABI v1` backend/OS plugins. -/
structure ZedRtContextV1 where
  magic : Nat
  version : Nat
  structSize : Nat
  rcLayoutVersion : Nat
  rcHdrBytes : Nat
  heapDomainId : Nat
  deriving DecidableEq, Repr
def ZedRtContextV1.valid (ctx : ZedRtContextV1) : Prop :=
  ctx.version = ZABI_V1_VERSION ∧ ctx.structSize ≥ ZED_RT_CTX_MIN_SIZE ∧
  ctx.rcLayoutVersion = ZED_RC_LAYOUT_V1 ∧ ctx.rcHdrBytes = ZED_RC_HDR_BYTES
/-- `__zed_zabi_v1_init` handshake: dylib binds to the exact host `ZedRtContextV1`. -/
def zabiHandshake (hostCtx dylibCtx : ZedRtContextV1) : Prop := hostCtx.valid ∧ dylibCtx = hostCtx

/-! ## Part 2: Shared Heap, Ownership & Borrow Accounting -/
inductive ObjStatus where | live (rc : Nat) | freed deriving DecidableEq, Repr
abbrev Heap := List ObjStatus
/-- Total live heap objects (`ZedRtContextV1.live_objects()`). -/
def liveCount : Heap → Nat | [] => 0 | .live _ :: r => 1 + liveCount r | .freed :: r => liveCount r
/-- Reference count of slot `id` (0 if freed or out of bounds). -/
def rcOf (h : Heap) (id : ObjId) : Nat := match h[id]? with | some (ObjStatus.live n) => n | _ => 0
def isLive (h : Heap) (id : ObjId) : Prop := ∃ n, h[id]? = some (ObjStatus.live n) ∧ n > 0
def isFreed (h : Heap) (id : ObjId) : Prop := h[id]? = some ObjStatus.freed
def countP (p : α → Bool) : List α → Nat | [] => 0 | x :: xs => (if p x then 1 else 0) + countP p xs
def countOwned (owned : List (ModuleId × ObjId)) (id : ObjId) : Nat := countP (fun e => e.2 == id) owned
def removeOne [BEq α] (t : α) : List α → Option (List α) | [] => none | x :: xs => if x == t then some xs else (removeOne t xs).map (x :: ·)
/-- Whole-process runtime state sharing a single `ZedRtContextV1`. -/
structure RtState where
  hostCtx  : ZedRtContextV1
  dylibCtx : ModuleId → Option ZedRtContextV1
  heap     : Heap
  owned    : List (ModuleId × ObjId)
  borrows  : List (ModuleId × ModuleId × ObjId)
def moduleBound (s : RtState) (m : ModuleId) : Prop := s.dylibCtx m = some s.hostCtx
/-- Core Perceus + `ZABI v1` soundness invariant. -/
structure SoundState (s : RtState) : Prop where
  ctxValid     : s.hostCtx.valid
  sharedCtx    : ∀ m c, s.dylibCtx m = some c → zabiHandshake s.hostCtx c
  rcExact      : ∀ id : ObjId, rcOf s.heap id = countOwned s.owned id
  livePos      : ∀ (id : ObjId) (n : Nat), s.heap[id]? = some (ObjStatus.live n) → n > 0
  borrowBacked : ∀ l b id, (l, b, id) ∈ s.borrows → (l, id) ∈ s.owned

/-! ## Part 3: Helper Lemmas -/
private theorem lt_of_getElem?_some {xs : List α} {i : Nat} {v : α}
    (h : xs[i]? = some v) : i < xs.length := by
  cases Nat.lt_or_ge i xs.length with
  | inl hlt => exact hlt
  | inr hge => rw [List.getElem?_eq_none hge] at h; cases h
private theorem liveCount_append_live (h : Heap) (n : Nat) :
    liveCount (h ++ [ObjStatus.live n]) = liveCount h + 1 := by
  induction h with
  | nil => simp [liveCount]
  | cons x xs ih => cases x <;> simp [liveCount, ih] <;> omega
private theorem liveCount_set_live_to_live (h : Heap) (id n m : Nat)
    (hget : h[id]? = some (ObjStatus.live n)) :
    liveCount (h.set id (ObjStatus.live m)) = liveCount h := by
  induction h generalizing id with
  | nil => simp at hget
  | cons x xs ih =>
    cases id with
    | zero => simp at hget; subst hget; simp [liveCount]
    | succ k => simp at hget; cases x <;> simp [liveCount, ih k hget]
private theorem liveCount_set_live_to_freed (h : Heap) (id n : Nat)
    (hget : h[id]? = some (ObjStatus.live n)) :
    liveCount (h.set id ObjStatus.freed) + 1 = liveCount h := by
  induction h generalizing id with
  | nil => simp at hget
  | cons x xs ih =>
    cases id with
    | zero => simp at hget; subst hget; simp [liveCount]; omega
    | succ k => simp at hget; have hih := ih k hget; cases x <;> simp [liveCount] <;> omega
private theorem rcOf_set_same (h : Heap) (id : ObjId) (st : ObjStatus) (hlt : id < h.length) :
    rcOf (h.set id st) id = match st with | .live n => n | .freed => 0 := by
  cases st <;> simp [rcOf, hlt]
private theorem rcOf_set_other (h : Heap) (id j : ObjId) (st : ObjStatus) (hne : j ≠ id) :
    rcOf (h.set id st) j = rcOf h j := by
  simp [rcOf, List.getElem?_set_ne (Ne.symm hne)]
private theorem countOwned_pos_of_mem (owned : List (ModuleId × ObjId)) (m : ModuleId) (id : ObjId)
    (hmem : (m, id) ∈ owned) : countOwned owned id > 0 := by
  induction owned with
  | nil => cases hmem
  | cons a as ih =>
    cases hmem with
    | head => simp [countOwned, countP]; omega
    | tail _ htl => have h := ih htl; simp only [countOwned, countP] at h ⊢; omega
private theorem removeOne_sublist [BEq α] [LawfulBEq α] {x y : α} {xs ys : List α}
    (h : removeOne x xs = some ys) (hmem : y ∈ ys) : y ∈ xs := by
  induction xs generalizing ys with
  | nil => simp [removeOne] at h
  | cons a as ih =>
    simp only [removeOne] at h
    cases hax : (a == x) with
    | true => simp [hax] at h; subst h; exact List.Mem.tail a hmem
    | false =>
      simp [hax] at h; obtain ⟨ys', hrem, rfl⟩ := h
      cases hmem with | head => exact List.Mem.head as | tail _ htl => exact List.Mem.tail a (ih hrem htl)
private theorem mem_removeOne_of_ne [BEq α] [LawfulBEq α] {x y : α} {xs ys : List α}
    (h : removeOne x xs = some ys) (hne : y ≠ x) (hmem : y ∈ xs) : y ∈ ys := by
  induction xs generalizing ys with
  | nil => cases hmem
  | cons a as ih =>
    simp only [removeOne] at h
    cases hax : (a == x) with
    | true =>
      simp [hax] at h; subst h
      cases hmem with | head => exact absurd (beq_iff_eq.mp hax) hne | tail _ htl => exact htl
    | false =>
      simp [hax] at h; obtain ⟨ys', hrem, rfl⟩ := h
      cases hmem with | head => exact List.Mem.head ys' | tail _ htl => exact List.Mem.tail a (ih hrem htl)
private theorem countOwned_removeOne (owned owned' : List (ModuleId × ObjId))
    (m : ModuleId) (id j : ObjId) (hrem : removeOne (m, id) owned = some owned') :
    countOwned owned j = countOwned owned' j + (if id == j then 1 else 0) := by
  induction owned generalizing owned' with
  | nil => simp [removeOne] at hrem
  | cons a as ih =>
    simp only [removeOne] at hrem
    cases ha : (a == (m, id)) with
    | true =>
      simp [ha] at hrem; subst hrem; have haeq := beq_iff_eq.mp ha
      subst haeq; simp [countOwned, countP]; omega
    | false =>
      simp [ha] at hrem; obtain ⟨ys', hrem', rfl⟩ := hrem
      have hih := ih ys' hrem'; simp only [countOwned, countP] at hih ⊢; omega
private theorem countOwned_cons (owned : List (ModuleId × ObjId)) (m : ModuleId) (id j : ObjId) :
    countOwned ((m, id) :: owned) j = (if id == j then 1 else 0) + countOwned owned j := by
  simp [countOwned, countP]

/-! ## Part 4: Primitive Perceus & ZABI v1 Operations -/
def initState (ctx : ZedRtContextV1) : RtState :=
  { hostCtx := ctx, dylibCtx := fun m => if m = 0 then some ctx else none,
    heap := [], owned := [], borrows := [] }
theorem initState_sound (ctx : ZedRtContextV1) (hval : ctx.valid) : SoundState (initState ctx) where
  ctxValid := hval
  sharedCtx := by intro m c hm; simp [initState] at hm; exact ⟨hval, hm.2.symm⟩
  rcExact := by intro id; simp [initState, rcOf, countOwned, countP]
  livePos := by intro id n h; simp [initState] at h
  borrowBacked := by intro l b id h; simp [initState] at h
/-- Load a `ZABI v1` dylib via `__zed_zabi_v1_init`, binding it to `s.hostCtx`. -/
def loadDylib (s : RtState) (d : ModuleId) : RtState :=
  { s with dylibCtx := fun m => if m = d then some s.hostCtx else s.dylibCtx m }
theorem loadDylib_sound (s : RtState) (d : ModuleId) (hs : SoundState s) :
    SoundState (loadDylib s d) ∧ liveCount (loadDylib s d).heap = liveCount s.heap := by
  refine ⟨⟨hs.ctxValid, ?_, hs.rcExact, hs.livePos, hs.borrowBacked⟩, rfl⟩
  intro m c hm; simp [loadDylib] at hm
  split at hm
  · cases hm; exact ⟨hs.ctxValid, rfl⟩
  · exact hs.sharedCtx m c hm
/-- Allocate a fresh Perceus object (`rc = 1`) in module `m` via shared `ZedRtContextV1`. -/
def opAlloc (s : RtState) (m : ModuleId) : RtState × ObjId :=
  ({ s with heap := s.heap ++ [ObjStatus.live 1], owned := (m, s.heap.length) :: s.owned }, s.heap.length)
theorem opAlloc_sound (s : RtState) (m : ModuleId) (hs : SoundState s) :
    SoundState (opAlloc s m).1 ∧ liveCount (opAlloc s m).1.heap = liveCount s.heap + 1 ∧
    (m, (opAlloc s m).2) ∈ (opAlloc s m).1.owned := by
  refine ⟨⟨hs.ctxValid, hs.sharedCtx, ?_, ?_, ?_⟩, liveCount_append_live s.heap 1, List.Mem.head _⟩
  · intro j; simp only [opAlloc, countOwned_cons]
    by_cases hj : j = s.heap.length
    · subst hj
      have h0 : countOwned s.owned s.heap.length = 0 := by
        have hrc := hs.rcExact s.heap.length; simp [rcOf] at hrc; exact hrc.symm
      simp [rcOf, h0]
    · have hrc := hs.rcExact j
      have hget : (s.heap ++ [ObjStatus.live 1])[j]? = s.heap[j]? := by
        cases Nat.lt_or_ge j s.heap.length with
        | inl hlt => simp [List.getElem?_append_left hlt]
        | inr hge =>
          have hge1 : (s.heap ++ [ObjStatus.live 1]).length ≤ j := by
            simp only [List.length_append, List.length_singleton]; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hge (Ne.symm hj))
          rw [List.getElem?_eq_none hge1, List.getElem?_eq_none hge]
      simp [rcOf, hget, beq_false_of_ne (Ne.symm hj)]; simpa [rcOf] using hrc
  · intro j n hget; simp only [opAlloc] at hget
    cases Nat.lt_or_ge j s.heap.length with
    | inl hlt => rw [List.getElem?_append_left hlt] at hget; exact hs.livePos j n hget
    | inr hge =>
      by_cases heq : j = s.heap.length
      · subst heq; simp at hget; omega
      · have hge1 : (s.heap ++ [ObjStatus.live 1]).length ≤ j := by
          simp only [List.length_append, List.length_singleton]; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hge (Ne.symm heq))
        rw [List.getElem?_eq_none hge1] at hget; cases hget
  · intro l b id hmem; exact List.Mem.tail _ (hs.borrowBacked l b id hmem)
/-- Perceus `rc_dup` (`rc := rc + 1`), creating an owned handle for module `m`. -/
def opDup (s : RtState) (m : ModuleId) (id : ObjId) : RtState :=
  { s with heap := s.heap.set id (ObjStatus.live (rcOf s.heap id + 1)), owned := (m, id) :: s.owned }
theorem opDup_sound_of_pos (s : RtState) (m : ModuleId) (id : ObjId)
    (hs : SoundState s) (hpos : rcOf s.heap id > 0) :
    SoundState (opDup s m id) ∧ liveCount (opDup s m id).heap = liveCount s.heap := by
  have hlive : ∃ n, s.heap[id]? = some (ObjStatus.live n) := by
    cases hget : s.heap[id]? with
    | none => simp [rcOf, hget] at hpos
    | some st => cases st with | freed => simp [rcOf, hget] at hpos | live n => exact ⟨n, rfl⟩
  obtain ⟨n, hget⟩ := hlive; have hlt := lt_of_getElem?_some hget
  refine ⟨⟨hs.ctxValid, hs.sharedCtx, ?_, ?_, ?_⟩,
          liveCount_set_live_to_live s.heap id n (rcOf s.heap id + 1) hget⟩
  · intro j; simp only [opDup, countOwned_cons]
    by_cases hj : j = id
    · subst hj; rw [rcOf_set_same s.heap j _ hlt, hs.rcExact j]; simp; omega
    · rw [rcOf_set_other s.heap id j _ hj, hs.rcExact j]; simp [beq_false_of_ne (Ne.symm hj)]
  · intro j k hget'; simp only [opDup] at hget'
    by_cases hj : j = id
    · subst hj; rw [List.getElem?_set_self hlt] at hget'; cases hget'; omega
    · rw [List.getElem?_set_ne (Ne.symm hj)] at hget'; exact hs.livePos j k hget'
  · intro l b o hbm; exact List.Mem.tail _ (hs.borrowBacked l b o hbm)
/-- Perceus `rc_drop`: decrements `rc` when `rc > 1`, or frees when `rc = 1`. -/
def opDrop (s : RtState) (id : ObjId) (owned' : List (ModuleId × ObjId)) : RtState :=
  let newSt := if rcOf s.heap id ≤ 1 then ObjStatus.freed else ObjStatus.live (rcOf s.heap id - 1)
  { s with heap := s.heap.set id newSt, owned := owned' }
theorem opDrop_sound_shared (s : RtState) (m : ModuleId) (id : ObjId)
    (owned' : List (ModuleId × ObjId)) (hs : SoundState s)
    (hrem : removeOne (m, id) s.owned = some owned') (hrc2 : rcOf s.heap id ≥ 2)
    (hbor : ∀ b, (m, b, id) ∈ s.borrows → (m, id) ∈ owned') :
    SoundState (opDrop s id owned') ∧ liveCount (opDrop s id owned').heap = liveCount s.heap := by
  have hlive : ∃ n, s.heap[id]? = some (ObjStatus.live n) := by
    cases hget : s.heap[id]? with
    | none => simp [rcOf, hget] at hrc2
    | some st => cases st with | freed => simp [rcOf, hget] at hrc2 | live n => exact ⟨n, rfl⟩
  obtain ⟨n, hget⟩ := hlive; have hlt := lt_of_getElem?_some hget
  have hnotle : ¬ (rcOf s.heap id ≤ 1) := by omega
  refine ⟨⟨hs.ctxValid, hs.sharedCtx, ?_, ?_, ?_⟩, ?_⟩
  · intro j; simp only [opDrop, hnotle, ↓reduceIte]
    have hcnt := countOwned_removeOne s.owned owned' m id j hrem
    by_cases hj : j = id
    · subst hj; rw [rcOf_set_same s.heap j _ hlt, hs.rcExact j]; dsimp only; simp at hcnt; omega
    · rw [rcOf_set_other s.heap id j _ hj, hs.rcExact j]; simp [beq_false_of_ne (Ne.symm hj)] at hcnt; exact hcnt
  · intro j k hget'; simp only [opDrop, hnotle, ↓reduceIte] at hget'
    by_cases hj : j = id
    · subst hj; rw [List.getElem?_set_self hlt] at hget'; cases hget'; omega
    · rw [List.getElem?_set_ne (Ne.symm hj)] at hget'; exact hs.livePos j k hget'
  · intro l b o hbm
    by_cases hpair : (l, o) = (m, id)
    · cases hpair; exact hbor b hbm
    · exact mem_removeOne_of_ne hrem hpair (hs.borrowBacked l b o hbm)
  · simp only [opDrop, hnotle, ↓reduceIte]; exact liveCount_set_live_to_live s.heap id n (rcOf s.heap id - 1) hget
theorem opDrop_sound_unique (s : RtState) (m : ModuleId) (id : ObjId)
    (owned' : List (ModuleId × ObjId)) (hs : SoundState s)
    (hrem : removeOne (m, id) s.owned = some owned') (hrc1 : rcOf s.heap id = 1)
    (hnobor : ∀ b, (m, b, id) ∉ s.borrows) :
    SoundState (opDrop s id owned') ∧ liveCount (opDrop s id owned').heap + 1 = liveCount s.heap ∧
    isFreed (opDrop s id owned').heap id := by
  have hlive : s.heap[id]? = some (ObjStatus.live 1) := by
    cases hget : s.heap[id]? with
    | none => simp [rcOf, hget] at hrc1
    | some st => cases st with | freed => simp [rcOf, hget] at hrc1 | live n => simp [rcOf, hget] at hrc1; subst hrc1; rfl
  have hlt := lt_of_getElem?_some hlive; have hle : rcOf s.heap id ≤ 1 := by omega
  refine ⟨⟨hs.ctxValid, hs.sharedCtx, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j; simp only [opDrop, hle, ↓reduceIte]
    have hcnt := countOwned_removeOne s.owned owned' m id j hrem
    by_cases hj : j = id
    · subst hj; rw [rcOf_set_same s.heap j _ hlt]; dsimp only; have hrc := hs.rcExact j; simp at hcnt; omega
    · rw [rcOf_set_other s.heap id j _ hj, hs.rcExact j]; simp [beq_false_of_ne (Ne.symm hj)] at hcnt; exact hcnt
  · intro j k hget'; simp only [opDrop, hle, ↓reduceIte] at hget'
    by_cases hj : j = id
    · subst hj; rw [List.getElem?_set_self hlt] at hget'; cases hget'
    · rw [List.getElem?_set_ne (Ne.symm hj)] at hget'; exact hs.livePos j k hget'
  · intro l b o hbm
    by_cases hpair : (l, o) = (m, id)
    · cases hpair; exact absurd hbm (hnobor b)
    · exact mem_removeOne_of_ne hrem hpair (hs.borrowBacked l b o hbm)
  · simp only [opDrop, hle, ↓reduceIte]; exact liveCount_set_live_to_freed s.heap id 1 hlive
  · simp only [opDrop, hle, ↓reduceIte, isFreed]; exact List.getElem?_set_self hlt
/-- Zero-copy Perceus ownership handoff across a `ZABI v1` boundary. -/
def opHandoff (s : RtState) (dst : ModuleId) (id : ObjId) (owned' : List (ModuleId × ObjId)) : RtState :=
  { s with owned := (dst, id) :: owned' }
theorem opHandoff_sound (s : RtState) (src dst : ModuleId) (id : ObjId)
    (owned' : List (ModuleId × ObjId)) (hs : SoundState s)
    (_hsrc : moduleBound s src) (_hdst : moduleBound s dst)
    (hrem : removeOne (src, id) s.owned = some owned')
    (hbor : ∀ b, (src, b, id) ∈ s.borrows → (src, id) ∈ (dst, id) :: owned') :
    SoundState (opHandoff s dst id owned') ∧ liveCount (opHandoff s dst id owned').heap = liveCount s.heap := by
  refine ⟨⟨hs.ctxValid, hs.sharedCtx, ?_, hs.livePos, ?_⟩, rfl⟩
  · intro j; simp only [opHandoff, countOwned_cons]
    rw [hs.rcExact j, countOwned_removeOne s.owned owned' src id j hrem]; omega
  · intro l b o hbm
    by_cases hpair : (l, o) = (src, id)
    · cases hpair; exact hbor b hbm
    · exact List.Mem.tail _ (mem_removeOne_of_ne hrem hpair (hs.borrowBacked l b o hbm))
def opBorrowEnter (s : RtState) (lender borrower : ModuleId) (id : ObjId) : RtState :=
  { s with borrows := (lender, borrower, id) :: s.borrows }
theorem opBorrowEnter_sound (s : RtState) (lender borrower : ModuleId) (id : ObjId)
    (hs : SoundState s) (_hl : moduleBound s lender) (_hb : moduleBound s borrower)
    (hown : (lender, id) ∈ s.owned) :
    SoundState (opBorrowEnter s lender borrower id) ∧
    liveCount (opBorrowEnter s lender borrower id).heap = liveCount s.heap := by
  refine ⟨⟨hs.ctxValid, hs.sharedCtx, hs.rcExact, hs.livePos, ?_⟩, rfl⟩
  intro l b o hbm; cases hbm with | head => exact hown | tail _ htl => exact hs.borrowBacked l b o htl
def opBorrowExit (s : RtState) (borrows' : List (ModuleId × ModuleId × ObjId)) : RtState :=
  { s with borrows := borrows' }
theorem opBorrowExit_sound (s : RtState) (lender borrower : ModuleId) (id : ObjId)
    (borrows' : List (ModuleId × ModuleId × ObjId)) (hs : SoundState s)
    (hrem : removeOne (lender, borrower, id) s.borrows = some borrows') :
    SoundState (opBorrowExit s borrows') ∧ liveCount (opBorrowExit s borrows').heap = liveCount s.heap := by
  refine ⟨⟨hs.ctxValid, hs.sharedCtx, hs.rcExact, hs.livePos, ?_⟩, rfl⟩
  intro l b o hbm; exact hs.borrowBacked l b o (removeOne_sublist hrem hbm)

/-! ## Part 5: Memory Safety Theorems (No UAF & No Double-Free) -/
/-- No Use-After-Free for any owned handle across host or dylibs. -/
theorem no_use_after_free_owned (s : RtState) (m : ModuleId) (id : ObjId)
    (hs : SoundState s) (hown : (m, id) ∈ s.owned) : isLive s.heap id ∧ ¬ isFreed s.heap id := by
  have hpos : rcOf s.heap id > 0 := by rw [hs.rcExact id]; exact countOwned_pos_of_mem s.owned m id hown
  cases hget : s.heap[id]? with
  | none => simp [rcOf, hget] at hpos
  | some st => cases st with
    | freed => simp [rcOf, hget] at hpos
    | live n => exact ⟨⟨n, hget, hs.livePos id n hget⟩, fun hfr => by simp [isFreed, hget] at hfr⟩
/-- No Use-After-Free for any borrowed handle across a `ZABI v1` call boundary. -/
theorem no_use_after_free_borrowed (s : RtState) (lender borrower : ModuleId) (id : ObjId)
    (hs : SoundState s) (hbor : (lender, borrower, id) ∈ s.borrows) :
    isLive s.heap id ∧ ¬ isFreed s.heap id :=
  no_use_after_free_owned s lender id hs (hs.borrowBacked lender borrower id hbor)
/-- No Double-Free: a freed slot has zero owned handles in every module. -/
theorem no_double_free (s : RtState) (id : ObjId) (hs : SoundState s) (hfr : isFreed s.heap id) :
    countOwned s.owned id = 0 ∧ ∀ m, (m, id) ∉ s.owned := by
  have hzero : countOwned s.owned id = 0 := by
    have hrc := hs.rcExact id; simp [isFreed] at hfr; simp [rcOf, hfr] at hrc; exact hrc.symm
  refine ⟨hzero, fun m hmem => ?_⟩
  have hpos := countOwned_pos_of_mem s.owned m id hmem; omega
/-- No dangling borrow on free: a freed slot cannot have any active borrow. -/
theorem no_dangling_borrow_on_free (s : RtState) (id : ObjId)
    (hs : SoundState s) (hfr : isFreed s.heap id) : ∀ l b, (l, b, id) ∉ s.borrows :=
  fun l b hbm => (no_double_free s id hs hfr).2 l (hs.borrowBacked l b id hbm)

/-! ## Part 6: ZABI v1 Call Frames (`live_after == live_before`) -/
def borrowedCallFrame (s : RtState) (caller callee : ModuleId) (id : ObjId) : RtState :=
  let s1 := opBorrowEnter s caller callee id
  opBorrowExit (opDrop (opDup s1 callee id) id s1.owned) s.borrows
theorem borrowed_call_frame_preserves_live
    (s : RtState) (caller callee : ModuleId) (id : ObjId)
    (hs : SoundState s) (hc : moduleBound s caller) (hd : moduleBound s callee)
    (hown : (caller, id) ∈ s.owned) :
    SoundState (borrowedCallFrame s caller callee id) ∧
    liveCount (borrowedCallFrame s caller callee id).heap = liveCount s.heap ∧
    isLive (opBorrowEnter s caller callee id).heap id ∧
    ¬ isFreed (opBorrowEnter s caller callee id).heap id := by
  dsimp only [borrowedCallFrame]
  have ⟨hs1, hlive1⟩ := opBorrowEnter_sound s caller callee id hs hc hd hown
  have huaf := no_use_after_free_borrowed _ caller callee id hs1 (List.Mem.head _)
  have hpos1 : rcOf (opBorrowEnter s caller callee id).heap id > 0 := by
    rw [hs1.rcExact id]; exact countOwned_pos_of_mem _ caller id hown
  have ⟨hs2, hlive2⟩ := opDup_sound_of_pos _ callee id hs1 hpos1
  have hrc2 : rcOf (opDup (opBorrowEnter s caller callee id) callee id).heap id ≥ 2 := by
    rw [hs2.rcExact id]; simp only [opDup, countOwned_cons]; have h1 := hs1.rcExact id; simp; omega
  have hrem2 : removeOne (callee, id) (opDup (opBorrowEnter s caller callee id) callee id).owned =
      some (opBorrowEnter s caller callee id).owned := by simp [opDup, removeOne]
  have hbor2 : ∀ b, (callee, b, id) ∈ (opDup (opBorrowEnter s caller callee id) callee id).borrows →
      (callee, id) ∈ (opBorrowEnter s caller callee id).owned := by
    intro b hbm; cases hbm with | head => exact hown | tail _ htl => exact hs.borrowBacked callee b id htl
  have ⟨hs3, hlive3⟩ := opDrop_sound_shared _ callee id _ hs2 hrem2 hrc2 hbor2
  have hrem3 : removeOne (caller, callee, id)
      (opDrop (opDup (opBorrowEnter s caller callee id) callee id) id
        (opBorrowEnter s caller callee id).owned).borrows = some s.borrows := by
    simp [opDrop, opDup, opBorrowEnter, removeOne]
  have ⟨hs4, hlive4⟩ := opBorrowExit_sound _ caller callee id s.borrows hs3 hrem3
  exact ⟨hs4, by rw [hlive4, hlive3, hlive2, hlive1], huaf.1, huaf.2⟩
def ownedRoundtripFrame (s : RtState) (caller callee : ModuleId) (id : ObjId)
    (owned' : List (ModuleId × ObjId)) : RtState :=
  opHandoff (opHandoff s callee id owned') caller id owned'
theorem owned_handoff_roundtrip_preserves_live
    (s : RtState) (caller callee : ModuleId) (id : ObjId) (owned' : List (ModuleId × ObjId))
    (hs : SoundState s) (hc : moduleBound s caller) (hd : moduleBound s callee)
    (hrem : removeOne (caller, id) s.owned = some owned')
    (hnc : ∀ b, (caller, b, id) ∉ s.borrows) (hnd : ∀ b, (callee, b, id) ∉ s.borrows) :
    SoundState (ownedRoundtripFrame s caller callee id owned') ∧
    liveCount (ownedRoundtripFrame s caller callee id owned').heap = liveCount s.heap := by
  dsimp only [ownedRoundtripFrame]
  have ⟨hs1, hlive1⟩ := opHandoff_sound s caller callee id owned' hs hc hd hrem (fun b h => absurd h (hnc b))
  have hrem1 : removeOne (callee, id) (opHandoff s callee id owned').owned = some owned' := by simp [opHandoff, removeOne]
  have ⟨hs2, hlive2⟩ := opHandoff_sound _ callee caller id owned' hs1 hd hc hrem1 (fun b h => absurd h (hnd b))
  exact ⟨hs2, by rw [hlive2, hlive1]⟩
def ownedConsumeFrame (s : RtState) (caller callee : ModuleId) (id : ObjId) : RtState :=
  opDrop (opHandoff (opDup s caller id) callee id s.owned) id s.owned
theorem owned_handoff_consume_preserves_live
    (s : RtState) (caller callee : ModuleId) (id : ObjId)
    (hs : SoundState s) (hc : moduleBound s caller) (hd : moduleBound s callee)
    (hown : (caller, id) ∈ s.owned) :
    SoundState (ownedConsumeFrame s caller callee id) ∧
    liveCount (ownedConsumeFrame s caller callee id).heap = liveCount s.heap := by
  dsimp only [ownedConsumeFrame]
  have hpos : rcOf s.heap id > 0 := by rw [hs.rcExact id]; exact countOwned_pos_of_mem s.owned caller id hown
  have ⟨hs1, hlive1⟩ := opDup_sound_of_pos s caller id hs hpos
  have hrem1 : removeOne (caller, id) (opDup s caller id).owned = some s.owned := by simp [opDup, removeOne]
  have ⟨hs2, hlive2⟩ := opHandoff_sound _ caller callee id s.owned hs1 hc hd hrem1 (fun _ _ => List.Mem.tail _ hown)
  have hrc2 : rcOf (opHandoff (opDup s caller id) callee id s.owned).heap id ≥ 2 := by
    rw [hs2.rcExact id]; simp only [opHandoff, countOwned_cons]
    have hp := countOwned_pos_of_mem s.owned caller id hown; simp; omega
  have hrem2 : removeOne (callee, id) (opHandoff (opDup s caller id) callee id s.owned).owned = some s.owned := by
    simp [opHandoff, removeOne]
  have ⟨hs3, hlive3⟩ := opDrop_sound_shared _ callee id s.owned hs2 hrem2 hrc2 (fun b h => hs.borrowBacked callee b id h)
  exact ⟨hs3, by rw [hlive3, hlive2, hlive1]⟩
def ownedReplaceFrame (s : RtState) (caller callee : ModuleId) (id : ObjId)
    (owned' : List (ModuleId × ObjId)) : RtState :=
  let res := opAlloc (opDrop (opHandoff s callee id owned') id owned') callee
  opHandoff res.1 caller res.2 owned'
theorem owned_handoff_replace_preserves_live
    (s : RtState) (caller callee : ModuleId) (id : ObjId) (owned' : List (ModuleId × ObjId))
    (hs : SoundState s) (hc : moduleBound s caller) (hd : moduleBound s callee)
    (hrem : removeOne (caller, id) s.owned = some owned') (hrc1 : rcOf s.heap id = 1)
    (hnc : ∀ b, (caller, b, id) ∉ s.borrows) (hnd : ∀ b, (callee, b, id) ∉ s.borrows) :
    SoundState (ownedReplaceFrame s caller callee id owned') ∧
    liveCount (ownedReplaceFrame s caller callee id owned').heap = liveCount s.heap := by
  dsimp only [ownedReplaceFrame]
  have ⟨hs1, hlive1⟩ := opHandoff_sound s caller callee id owned' hs hc hd hrem (fun b h => absurd h (hnc b))
  have hrem1 : removeOne (callee, id) (opHandoff s callee id owned').owned = some owned' := by simp [opHandoff, removeOne]
  have ⟨hs2, hlive2, _⟩ := opDrop_sound_unique _ callee id owned' hs1 hrem1 hrc1 hnd
  have ⟨hs3, hlive3, _⟩ := opAlloc_sound _ callee hs2
  have hrem3 : removeOne (callee, (opAlloc (opDrop (opHandoff s callee id owned') id owned') callee).2)
      (opAlloc (opDrop (opHandoff s callee id owned') id owned') callee).1.owned = some owned' := by
    simp [opAlloc, opDrop, removeOne]
  have hnobor3 : ∀ b, (callee, b, (opAlloc (opDrop (opHandoff s callee id owned') id owned') callee).2) ∉
      (opAlloc (opDrop (opHandoff s callee id owned') id owned') callee).1.borrows := by
    intro b hbm; have hown2 := hs2.borrowBacked callee b _ hbm
    have hpos2 : rcOf (opDrop (opHandoff s callee id owned') id owned').heap
        (opAlloc (opDrop (opHandoff s callee id owned') id owned') callee).2 > 0 := by
      rw [hs2.rcExact]; exact countOwned_pos_of_mem _ callee _ hown2
    have hnone : (opDrop (opHandoff s callee id owned') id owned').heap[
        (opAlloc (opDrop (opHandoff s callee id owned') id owned') callee).2]? = none := by simp [opAlloc]
    simp [rcOf, hnone] at hpos2
  have ⟨hs4, hlive4⟩ := opHandoff_sound _ callee caller _ owned' hs3 hd hc hrem3 (fun b h => absurd h (hnobor3 b))
  exact ⟨hs4, by rw [hlive4, hlive3]; omega⟩

/-! ## Part 7: Compositional Closure Across Arbitrary ZABI v1 Call Traces -/
inductive BalancedZabiTrace : RtState → RtState → Prop where
  | refl (s : RtState) : BalancedZabiTrace s s
  | load (s : RtState) (d : ModuleId) : BalancedZabiTrace s (loadDylib s d)
  | borrowedCall (s : RtState) (c d : ModuleId) (id : ObjId)
      (hc : moduleBound s c) (hd : moduleBound s d) (hown : (c, id) ∈ s.owned) :
      BalancedZabiTrace s (borrowedCallFrame s c d id)
  | ownedRoundtrip (s : RtState) (c d : ModuleId) (id : ObjId) (owned' : List (ModuleId × ObjId))
      (hc : moduleBound s c) (hd : moduleBound s d) (hrem : removeOne (c, id) s.owned = some owned')
      (hnc : ∀ b, (c, b, id) ∉ s.borrows) (hnd : ∀ b, (d, b, id) ∉ s.borrows) :
      BalancedZabiTrace s (ownedRoundtripFrame s c d id owned')
  | ownedConsume (s : RtState) (c d : ModuleId) (id : ObjId)
      (hc : moduleBound s c) (hd : moduleBound s d) (hown : (c, id) ∈ s.owned) :
      BalancedZabiTrace s (ownedConsumeFrame s c d id)
  | ownedReplace (s : RtState) (c d : ModuleId) (id : ObjId) (owned' : List (ModuleId × ObjId))
      (hc : moduleBound s c) (hd : moduleBound s d) (hrem : removeOne (c, id) s.owned = some owned')
      (hrc1 : rcOf s.heap id = 1) (hnc : ∀ b, (c, b, id) ∉ s.borrows) (hnd : ∀ b, (d, b, id) ∉ s.borrows) :
      BalancedZabiTrace s (ownedReplaceFrame s c d id owned')
  | trans {s1 s2 s3 : RtState} : BalancedZabiTrace s1 s2 → BalancedZabiTrace s2 s3 → BalancedZabiTrace s1 s3
/-- Master Theorem: Any balanced `ZABI v1` trace across host and loaded dylibs
    preserves `SoundState` and strictly conserves `liveCount` (`live_after = live_before`),
    guaranteeing no use-after-free and no double-free. -/
theorem zabi_perceus_soundness {s s' : RtState}
    (htr : BalancedZabiTrace s s') (hs : SoundState s) :
    SoundState s' ∧ liveCount s'.heap = liveCount s.heap := by
  induction htr with
  | refl _ => exact ⟨hs, rfl⟩
  | load s d => exact loadDylib_sound s d hs
  | borrowedCall s c d id hc hd hown =>
    have h := borrowed_call_frame_preserves_live s c d id hs hc hd hown; exact ⟨h.1, h.2.1⟩
  | ownedRoundtrip s c d id owned' hc hd hrem hnc hnd =>
    exact owned_handoff_roundtrip_preserves_live s c d id owned' hs hc hd hrem hnc hnd
  | ownedConsume s c d id hc hd hown =>
    exact owned_handoff_consume_preserves_live s c d id hs hc hd hown
  | ownedReplace s c d id owned' hc hd hrem hrc1 hnc hnd =>
    exact owned_handoff_replace_preserves_live s c d id owned' hs hc hd hrem hrc1 hnc hnd
  | trans _ _ ih1 ih2 =>
    obtain ⟨hs2, h12⟩ := ih1 hs; obtain ⟨hs3, h23⟩ := ih2 hs2; exact ⟨hs3, h23.trans h12⟩

end ZedVerify.W101ZabiPerceusSoundness
