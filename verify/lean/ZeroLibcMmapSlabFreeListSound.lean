/-
  Wave 69 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/ZeroLibcMmapSlabFreeListSound.lean

  Zero-Libc Linux `mmap` Perceus Size-Class Slab Allocator Free-List Soundness:
  Formalizes Zed's zero-libc Linux `mmap` slab allocator for Perceus fixed-size
  object classes, proving:
    1. Page-aligned slab geometry (`PAGE_SIZE = 4096`, `HEADER_SIZE = 64`),
       exact `ptr & ~(PAGE_SIZE - 1)` slab header recovery, and byte-level
       disjointness of all live slots from each other and from the slab header.
    2. Intrusive singly-linked free-list (`freeHead` + in-slot `intrusiveNext`
       pointer at byte offset `[0..7]`) synchronized with the per-slab fullness
       bitmap (`liveBitmap`) and exact `liveCount` header counter.
    3. `0xDD` poison-on-free (`POISON_BYTE = 0xDD`) for all payload bytes
       `[8 .. stride - 1]` of every free slot, preserving live-slot and header
       memory untouched.
    4. Zero double-free aliasing: freeing an already-free slot fails closed via
       the fullness bitmap guard, keeping the intrusive free-list duplicate-free
       and guaranteeing consecutive allocations never alias.
    5. Exact slab reclamation (`munmap`): a slab is reclaimable if and only if
       `liveCount = 0`, equivalent to an all-zero fullness bitmap and zero live
       pointers remaining in the page.
    6. Multi-step trace preservation across arbitrary sequences of `alloc`,
       `free`, `write`, and `reclaim` operations.
    7. Five negative-control counterexample theorems proving every guard and
       precondition is strictly necessary.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/ZeroLibcMmapSlabFreeListSound.lean
-/

namespace ZedVerify.ZeroLibcMmapSlabFreeListSound

/-! ## Section 1: Linux `mmap` Page Layout, Size Classes & Byte-Level Disjointness -/

def PAGE_SIZE : Nat := 4096
def HEADER_SIZE : Nat := 64
def PTR_SIZE : Nat := 8
def POISON_BYTE : Nat := 0xDD

inductive SizeClass where
  | c16 | c32 | c64 | c128 | c256 | c512
  deriving DecidableEq, Repr

def SizeClass.stride : SizeClass → Nat
  | .c16  => 16  | .c32  => 32  | .c64  => 64
  | .c128 => 128 | .c256 => 256 | .c512 => 512

def SizeClass.capacity (sc : SizeClass) : Nat := (PAGE_SIZE - HEADER_SIZE) / sc.stride

theorem SizeClass.stride_ge_16 (sc : SizeClass) : 16 ≤ sc.stride := by cases sc <;> decide
theorem SizeClass.stride_pos (sc : SizeClass) : 0 < sc.stride := by cases sc <;> decide
theorem SizeClass.stride_gt_ptr (sc : SizeClass) : PTR_SIZE < sc.stride := by cases sc <;> decide
theorem SizeClass.stride_aligned8 (sc : SizeClass) : sc.stride % 8 = 0 := by cases sc <;> decide
theorem SizeClass.capacity_pos (sc : SizeClass) : 0 < sc.capacity := by cases sc <;> decide
theorem SizeClass.fits_in_page (sc : SizeClass) :
    HEADER_SIZE + sc.capacity * sc.stride ≤ PAGE_SIZE := by cases sc <;> decide

structure SlabLayout where
  baseAddr : Nat
  sc       : SizeClass
  deriving DecidableEq, Repr

def SlabLayout.wf (L : SlabLayout) : Prop :=
  0 < L.baseAddr ∧ L.baseAddr % PAGE_SIZE = 0

def SlabLayout.slotAddr (L : SlabLayout) (idx : Nat) : Nat :=
  L.baseAddr + HEADER_SIZE + idx * L.sc.stride

def SlabLayout.slotContains (L : SlabLayout) (idx a : Nat) : Prop :=
  L.slotAddr idx ≤ a ∧ a < L.slotAddr idx + L.sc.stride

def SlabLayout.headerContains (L : SlabLayout) (a : Nat) : Prop :=
  L.baseAddr ≤ a ∧ a < L.baseAddr + HEADER_SIZE

def SlabLayout.pageContains (L : SlabLayout) (a : Nat) : Prop :=
  L.baseAddr ≤ a ∧ a < L.baseAddr + PAGE_SIZE

theorem SlabLayout.slotAddr_aligned8 {L : SlabLayout} (hwf : L.wf) (idx : Nat) :
    L.slotAddr idx % 8 = 0 := by
  unfold SlabLayout.slotAddr
  have hbase : L.baseAddr % 8 = 0 := by have h1 := hwf.2; unfold PAGE_SIZE at h1; omega
  have hmul : (idx * L.sc.stride) % 8 = 0 := by rw [Nat.mul_mod, L.sc.stride_aligned8]; simp
  unfold HEADER_SIZE; omega

theorem SlabLayout.slot_within_page {L : SlabLayout} {idx a : Nat}
    (hidx : idx < L.sc.capacity) (ha : L.slotContains idx a) : L.pageContains a := by
  unfold SlabLayout.slotContains SlabLayout.slotAddr at ha
  unfold SlabLayout.pageContains
  have hfit := L.sc.fits_in_page
  have hstep : (idx + 1) * L.sc.stride ≤ L.sc.capacity * L.sc.stride :=
    Nat.mul_le_mul_right L.sc.stride (Nat.succ_le_of_lt hidx)
  rw [Nat.succ_mul] at hstep; omega

/-- Exact zero-libc page-mask recovery: `(slotAddr / PAGE_SIZE) * PAGE_SIZE = baseAddr`. -/
theorem SlabLayout.slotAddr_page_recovery {L : SlabLayout} (hwf : L.wf)
    {idx : Nat} (hidx : idx < L.sc.capacity) :
    (L.slotAddr idx / PAGE_SIZE) * PAGE_SIZE = L.baseAddr := by
  have hmem : L.slotContains idx (L.slotAddr idx) := by
    unfold SlabLayout.slotContains; have := L.sc.stride_pos; omega
  have hpage := L.slot_within_page hidx hmem
  unfold SlabLayout.pageContains at hpage
  obtain ⟨_, hmod⟩ := hwf
  have hq : L.baseAddr = (L.baseAddr / PAGE_SIZE) * PAGE_SIZE := by
    have hdiv := Nat.div_add_mod L.baseAddr PAGE_SIZE
    rw [hmod, Nat.add_zero] at hdiv; rw [Nat.mul_comm]; exact hdiv.symm
  have hdiff : L.slotAddr idx - L.baseAddr < PAGE_SIZE := by omega
  have hsum : L.slotAddr idx =
      (L.slotAddr idx - L.baseAddr) + (L.baseAddr / PAGE_SIZE) * PAGE_SIZE := by omega
  have hdivEq : L.slotAddr idx / PAGE_SIZE = L.baseAddr / PAGE_SIZE := by
    rw [hsum, Nat.add_mul_div_right _ _ (by decide : 0 < PAGE_SIZE)]
    rw [Nat.div_eq_of_lt hdiff, Nat.zero_add]
  rw [hdivEq, ← hq]

theorem SlabLayout.slot_idx_recovery {L : SlabLayout} (idx : Nat) :
    (L.slotAddr idx - L.baseAddr - HEADER_SIZE) / L.sc.stride = idx := by
  unfold SlabLayout.slotAddr
  have hsub : L.baseAddr + HEADER_SIZE + idx * L.sc.stride - L.baseAddr - HEADER_SIZE =
      idx * L.sc.stride := by omega
  rw [hsub, Nat.mul_div_cancel _ L.sc.stride_pos]

/-- Distinct slots are strictly byte-disjoint. -/
theorem SlabLayout.slot_disjoint_of_ne {L : SlabLayout} {i j a : Nat}
    (hne : i ≠ j) (hi : L.slotContains i a) : ¬ L.slotContains j a := by
  intro hj
  unfold SlabLayout.slotContains SlabLayout.slotAddr at hi hj
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (i + 1) * L.sc.stride ≤ j * L.sc.stride :=
      Nat.mul_le_mul_right L.sc.stride (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at hle; omega
  · have hle : (j + 1) * L.sc.stride ≤ i * L.sc.stride :=
      Nat.mul_le_mul_right L.sc.stride (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_mul] at hle; omega

/-- No slot ever overlaps the 64-byte slab header. -/
theorem SlabLayout.slot_disjoint_header {L : SlabLayout} {idx a : Nat}
    (hslot : L.slotContains idx a) : ¬ L.headerContains a := by
  intro hhdr; unfold SlabLayout.slotContains SlabLayout.slotAddr at hslot
  unfold SlabLayout.headerContains at hhdr; omega

theorem SlabLayout.slotAddr_injective {L : SlabLayout} {i j : Nat}
    (heq : L.slotAddr i = L.slotAddr j) : i = j := by
  have h1 := L.slot_idx_recovery i; have h2 := L.slot_idx_recovery j
  rw [heq] at h1; omega

/-! ## Section 2: Fullness Bitmap Counter, Intrusive Chain & `0xDD` Poison Helpers -/

def countLive (bm : Nat → Bool) : Nat → Nat
  | 0     => 0
  | n + 1 => countLive bm n + if bm n then 1 else 0

theorem countLive_le (bm : Nat → Bool) : ∀ n, countLive bm n ≤ n
  | 0     => Nat.le_refl 0
  | n + 1 => by
    unfold countLive; have ih := countLive_le bm n
    cases bm n <;> simp <;> omega

theorem countLive_congr {bm1 bm2 : Nat → Bool} :
    ∀ n, (∀ i < n, bm1 i = bm2 i) → countLive bm1 n = countLive bm2 n
  | 0, _ => rfl
  | n + 1, h => by
    unfold countLive
    rw [countLive_congr n (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))),
        h n (Nat.lt_succ_self n)]

theorem countLive_eq_zero_iff (bm : Nat → Bool) :
    ∀ n, countLive bm n = 0 ↔ ∀ i < n, bm i = false
  | 0 => by simp [countLive]
  | n + 1 => by
    unfold countLive
    constructor
    · intro h i hi
      cases hbn : bm n with
      | true => simp [hbn] at h
      | false =>
        simp [hbn] at h
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
        · exact (countLive_eq_zero_iff bm n).mp h i hlt
        · subst heq; exact hbn
    · intro hall
      have hbn : bm n = false := hall n (Nat.lt_succ_self n)
      have hprev := (countLive_eq_zero_iff bm n).mpr
        (fun i hi => hall i (Nat.lt_trans hi (Nat.lt_succ_self n)))
      simp [hbn, hprev]

theorem countLive_eq_cap_iff (bm : Nat → Bool) :
    ∀ n, countLive bm n = n ↔ ∀ i < n, bm i = true
  | 0 => by simp [countLive]
  | n + 1 => by
    unfold countLive; have hle := countLive_le bm n
    constructor
    · intro h i hi
      cases hbn : bm n with
      | false => simp [hbn] at h; omega
      | true =>
        simp [hbn] at h
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
        · exact (countLive_eq_cap_iff bm n).mp h i hlt
        · subst heq; exact hbn
    · intro hall
      have hbn : bm n = true := hall n (Nat.lt_succ_self n)
      have hprev := (countLive_eq_cap_iff bm n).mpr
        (fun i hi => hall i (Nat.lt_trans hi (Nat.lt_succ_self n)))
      simp [hbn, hprev]

theorem countLive_set_true (bm : Nat → Bool) (idx : Nat) :
    ∀ n, idx < n → bm idx = false →
      countLive (fun i => if i = idx then true else bm i) n = countLive bm n + 1
  | 0, hlt, _ => by omega
  | n + 1, hlt, hfalse => by
    unfold countLive
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq
    · have hne : n ≠ idx := by omega
      rw [countLive_set_true bm idx n hlt' hfalse, ite_eq_right (fun h => absurd h hne)]
      cases bm n <;> simp <;> omega
    · subst heq
      have hcongr : countLive (fun i => if i = idx then true else bm i) idx = countLive bm idx :=
        countLive_congr idx (fun i hi => by simp [show i ≠ idx by omega])
      rw [hcongr, hfalse]; simp

theorem countLive_set_false (bm : Nat → Bool) (idx : Nat) :
    ∀ n, idx < n → bm idx = true →
      countLive (fun i => if i = idx then false else bm i) n + 1 = countLive bm n
  | 0, hlt, _ => by omega
  | n + 1, hlt, htrue => by
    unfold countLive
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq
    · have hne : n ≠ idx := by omega
      have ih := countLive_set_false bm idx n hlt' htrue
      rw [ite_eq_right (fun h => absurd h hne)]
      cases bm n <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
    · subst heq
      have hcongr : countLive (fun i => if i = idx then false else bm i) idx = countLive bm idx :=
        countLive_congr idx (fun i hi => by simp [show i ≠ idx by omega])
      rw [hcongr, htrue]; simp

/-- Intrusive singly-linked free-list reachability from `head` through `nextFn`. -/
def ChainFollows : Option Nat → (Nat → Option Nat) → List Nat → Prop
  | none,   _,      []      => True
  | some h, nextFn, x :: xs => h = x ∧ ChainFollows (nextFn h) nextFn xs
  | _,      _,      _       => False

theorem ChainFollows_update_unused {head : Option Nat} {nextFn : Nat → Option Nat}
    {chain : List Nat} {idx : Nat} {val : Option Nat}
    (hc : ChainFollows head nextFn chain) (hnot : idx ∉ chain) :
    ChainFollows head (fun i => if i = idx then val else nextFn i) chain := by
  induction chain generalizing head with
  | nil => cases head with | none => trivial | some _ => exact False.elim hc
  | cons x xs ih =>
    cases head with
    | none => exact False.elim hc
    | some h =>
      obtain ⟨heq, hrest⟩ := hc; subst heq
      have hne : h ≠ idx := fun hEq => hnot (by simp [hEq])
      have hnot_xs : idx ∉ xs := fun hmem => hnot (by simp [hmem])
      refine ⟨rfl, ?_⟩
      dsimp only
      simp only [hne, ↓reduceIte]
      exact ih hrest hnot_xs

def slotPoisoned (L : SlabLayout) (m : Nat → Nat) (idx : Nat) : Prop :=
  ∀ off, PTR_SIZE ≤ off → off < L.sc.stride → m (L.slotAddr idx + off) = POISON_BYTE

def poisonSlotMem (L : SlabLayout) (m : Nat → Nat) (idx : Nat) : Nat → Nat :=
  fun a =>
    if L.slotAddr idx + PTR_SIZE ≤ a ∧ a < L.slotAddr idx + L.sc.stride then POISON_BYTE else m a

theorem poisonSlotMem_poisons_target (L : SlabLayout) (m : Nat → Nat) (idx : Nat) :
    slotPoisoned L (poisonSlotMem L m idx) idx := by
  intro off hlo hhi; unfold poisonSlotMem
  have hc : L.slotAddr idx + PTR_SIZE ≤ L.slotAddr idx + off ∧
      L.slotAddr idx + off < L.slotAddr idx + L.sc.stride := by omega
  simp [hc]

theorem poisonSlotMem_preserves_other_slot (L : SlabLayout) (m : Nat → Nat)
    {idx j a : Nat} (hne : j ≠ idx) (hj : L.slotContains j a) :
    poisonSlotMem L m idx a = m a := by
  unfold poisonSlotMem
  have hnot := L.slot_disjoint_of_ne hne hj
  have hneg : ¬ (L.slotAddr idx + PTR_SIZE ≤ a ∧ a < L.slotAddr idx + L.sc.stride) := fun h =>
    hnot (by unfold SlabLayout.slotContains; omega)
  simp [hneg]

theorem poisonSlotMem_preserves_header (L : SlabLayout) (m : Nat → Nat)
    (idx : Nat) {a : Nat} (hhdr : L.headerContains a) :
    poisonSlotMem L m idx a = m a := by
  unfold poisonSlotMem
  have hneg : ¬ (L.slotAddr idx + PTR_SIZE ≤ a ∧ a < L.slotAddr idx + L.sc.stride) := fun h => by
    have hslot : L.slotContains idx a := by unfold SlabLayout.slotContains; omega
    exact L.slot_disjoint_header hslot hhdr
  simp [hneg]

/-! ## Section 3: Slab State, Global Invariant & Initialization -/

structure SlabState where
  layout        : SlabLayout
  liveBitmap    : Nat → Bool
  liveCount     : Nat
  freeHead      : Option Nat
  intrusiveNext : Nat → Option Nat
  freeChain     : List Nat
  mem           : Nat → Nat
  reclaimed     : Bool

structure SlabState.Inv (s : SlabState) : Prop where
  layoutWf       : s.layout.wf
  bitmapBounds   : ∀ i, s.layout.sc.capacity ≤ i → s.liveBitmap i = false
  chainValid     : ChainFollows s.freeHead s.intrusiveNext s.freeChain
  chainNodup     : s.freeChain.Nodup
  chainPartition : ∀ i, i < s.layout.sc.capacity → (i ∈ s.freeChain ↔ s.liveBitmap i = false)
  chainInBounds  : ∀ i, i ∈ s.freeChain → i < s.layout.sc.capacity
  liveCountExact : s.liveCount = countLive s.liveBitmap s.layout.sc.capacity
  freePoisoned   : ∀ i, i < s.layout.sc.capacity → s.liveBitmap i = false →
                     slotPoisoned s.layout s.mem i
  reclaimedEmpty : s.reclaimed = true → s.liveCount = 0

def buildRangeFrom (cap : Nat) : Nat → Nat → List Nat
  | _, 0     => []
  | k, n + 1 => k :: buildRangeFrom cap (k + 1) n

theorem mem_buildRangeFrom (cap : Nat) :
    ∀ n k x, x ∈ buildRangeFrom cap k n ↔ k ≤ x ∧ x < k + n
  | 0, k, x => by simp [buildRangeFrom]
  | n + 1, k, x => by
    simp only [buildRangeFrom, List.mem_cons, mem_buildRangeFrom cap n (k + 1) x]; omega

theorem nodup_buildRangeFrom (cap : Nat) : ∀ n k, (buildRangeFrom cap k n).Nodup
  | 0, _ => List.nodup_nil
  | n + 1, k => by
    unfold buildRangeFrom
    refine List.nodup_cons.mpr ⟨?_, nodup_buildRangeFrom cap n (k + 1)⟩
    rw [mem_buildRangeFrom]; omega

def initNext (cap : Nat) (i : Nat) : Option Nat := if i + 1 < cap then some (i + 1) else none

theorem chainFollows_buildRangeFrom (cap : Nat) :
    ∀ n k, k + n = cap →
      ChainFollows (if k < cap then some k else none) (initNext cap) (buildRangeFrom cap k n)
  | 0, k, hsum => by
    have hnot : ¬ (k < cap) := by omega
    simp [buildRangeFrom, hnot, ChainFollows]
  | n + 1, k, hsum => by
    have hlt : k < cap := by omega
    simp only [hlt, ↓reduceIte, buildRangeFrom, ChainFollows]
    exact ⟨trivial, chainFollows_buildRangeFrom cap n (k + 1) (by omega)⟩

def initSlab (L : SlabLayout) : SlabState where
  layout        := L
  liveBitmap    := fun _ => false
  liveCount     := 0
  freeHead      := some 0
  intrusiveNext := initNext L.sc.capacity
  freeChain     := buildRangeFrom L.sc.capacity 0 L.sc.capacity
  mem           := fun _ => POISON_BYTE
  reclaimed     := false

theorem initSlab_inv {L : SlabLayout} (hwf : L.wf) : (initSlab L).Inv where
  layoutWf     := hwf
  bitmapBounds := fun _ _ => rfl
  chainValid   := by
    have hc := chainFollows_buildRangeFrom L.sc.capacity L.sc.capacity 0 (Nat.zero_add _)
    have hpos := L.sc.capacity_pos
    simpa [initSlab, hpos] using hc
  chainNodup   := nodup_buildRangeFrom L.sc.capacity L.sc.capacity 0
  chainPartition := fun i hi => by
    dsimp only [initSlab] at hi ⊢
    exact ⟨fun _ => rfl, fun _ => (mem_buildRangeFrom L.sc.capacity L.sc.capacity 0 i).mpr (by omega)⟩
  chainInBounds := fun i hi => by
    dsimp only [initSlab] at hi ⊢
    rw [mem_buildRangeFrom] at hi; omega
  liveCountExact := by
    symm; exact (countLive_eq_zero_iff (fun _ => false) L.sc.capacity).mpr (fun _ _ => rfl)
  freePoisoned   := fun _ _ _ _ _ _ => rfl
  reclaimedEmpty := fun h => Bool.noConfusion h

/-! ## Section 4: Alloc, Free (with Double-Free Guard & `0xDD` Poison), Write & Reclaim -/

def allocSlot (s : SlabState) : Option (Nat × SlabState) :=
  if s.reclaimed then none
  else
    match s.freeHead with
    | none     => none
    | some idx =>
      some (s.layout.slotAddr idx, {
        s with
        liveBitmap := fun i => if i = idx then true else s.liveBitmap i
        liveCount  := s.liveCount + 1
        freeHead   := s.intrusiveNext idx
        freeChain  := s.freeChain.tail
      })

def freeSlot (s : SlabState) (ptr : Nat) : Option SlabState :=
  if s.reclaimed then none
  else if s.layout.baseAddr + HEADER_SIZE ≤ ptr ∧
      (ptr - s.layout.baseAddr - HEADER_SIZE) % s.layout.sc.stride = 0 then
    let idx := (ptr - s.layout.baseAddr - HEADER_SIZE) / s.layout.sc.stride
    if idx < s.layout.sc.capacity ∧ s.liveBitmap idx = true then
      some {
        s with
        liveBitmap    := fun i => if i = idx then false else s.liveBitmap i
        liveCount     := s.liveCount - 1
        freeHead      := some idx
        intrusiveNext := fun i => if i = idx then s.freeHead else s.intrusiveNext i
        freeChain     := idx :: s.freeChain
        mem           := poisonSlotMem s.layout s.mem idx
      }
    else none
  else none

def writeLiveByte (s : SlabState) (idx off val : Nat) : Option SlabState :=
  if s.reclaimed then none
  else if idx < s.layout.sc.capacity ∧ s.liveBitmap idx = true ∧ off < s.layout.sc.stride then
    some { s with mem := fun a => if a = s.layout.slotAddr idx + off then val else s.mem a }
  else none

def reclaimSlab (s : SlabState) : Option SlabState :=
  if s.reclaimed = false ∧ s.liveCount = 0 then some { s with reclaimed := true } else none

theorem allocSlot_layout_eq {s s' : SlabState} {ptr : Nat}
    (halloc : allocSlot s = some (ptr, s')) : s'.layout = s.layout := by
  unfold allocSlot at halloc
  cases hrec : s.reclaimed with
  | true => simp [hrec] at halloc
  | false =>
    rw [hrec] at halloc; simp only [Bool.false_eq_true, ↓reduceIte] at halloc
    cases hhead : s.freeHead with
    | none => rw [hhead] at halloc; cases halloc
    | some idx => rw [hhead] at halloc; cases halloc; rfl

/-! ## Section 5: Soundness Theorems (Disjointness, No Double-Free, Poison, Reclamation) -/

/-- Any two distinct live slots in a valid slab occupy strictly disjoint byte ranges. -/
theorem live_allocations_byte_disjoint {s : SlabState} {i j a : Nat}
    (_hinv : s.Inv) (hne : i ≠ j)
    (_hi : s.liveBitmap i = true) (_hj : s.liveBitmap j = true)
    (ha : s.layout.slotContains i a) : ¬ s.layout.slotContains j a :=
  s.layout.slot_disjoint_of_ne hne ha

theorem allocSlot_preserves_inv {s s' : SlabState} {ptr : Nat}
    (hinv : s.Inv) (halloc : allocSlot s = some (ptr, s')) : s'.Inv := by
  unfold allocSlot at halloc
  cases hrec : s.reclaimed with
  | true => simp [hrec] at halloc
  | false =>
    rw [hrec] at halloc; simp only [Bool.false_eq_true, ↓reduceIte] at halloc
    cases hhead : s.freeHead with
    | none => rw [hhead] at halloc; cases halloc
    | some idx =>
      rw [hhead] at halloc; cases halloc
      have hchain := hinv.chainValid; rw [hhead] at hchain
      cases hfc : s.freeChain with
      | nil => rw [hfc] at hchain; exact False.elim hchain
      | cons x xs =>
        rw [hfc] at hchain; obtain ⟨hx, htail⟩ := hchain; subst hx
        have hnodup := hinv.chainNodup; rw [hfc, List.nodup_cons] at hnodup
        obtain ⟨hnot_xs, hnodup_xs⟩ := hnodup
        have hidx_lt := hinv.chainInBounds idx (by rw [hfc]; exact List.mem_cons_self)
        have hidx_free := (hinv.chainPartition idx hidx_lt).mp (by rw [hfc]; exact List.mem_cons_self)
        refine {
          layoutWf := hinv.layoutWf
          bitmapBounds := fun i hi => by
            dsimp only at hi ⊢
            have hne : i ≠ idx := by omega
            simp only [hne, ↓reduceIte]; exact hinv.bitmapBounds i hi
          chainValid := by simpa [hfc] using htail
          chainNodup := by simpa [hfc] using hnodup_xs
          chainPartition := fun i hi => by
            dsimp only at hi ⊢; simp only [List.tail_cons]
            by_cases hEq : i = idx
            · subst hEq; simp [hnot_xs]
            · simp only [hEq, ↓reduceIte]
              have hpart := hinv.chainPartition i hi; rw [hfc, List.mem_cons] at hpart
              exact ⟨fun hm => hpart.mp (Or.inr hm), fun hbf =>
                (hpart.mpr hbf).elim (fun h => absurd h hEq) id⟩
          chainInBounds := fun i hi => by
            dsimp only at hi ⊢; simp only [List.tail_cons] at hi
            exact hinv.chainInBounds i (by rw [hfc]; exact List.mem_cons_of_mem idx hi)
          liveCountExact := by
            dsimp only; rw [hinv.liveCountExact]
            exact (countLive_set_true s.liveBitmap idx s.layout.sc.capacity hidx_lt hidx_free).symm
          freePoisoned := fun i hi hbf => by
            dsimp only at hi hbf ⊢
            by_cases hEq : i = idx
            · subst hEq; simp at hbf
            · simp only [hEq, ↓reduceIte] at hbf; exact hinv.freePoisoned i hi hbf
          reclaimedEmpty := fun h => Bool.noConfusion h
        }

/-- Every successful allocation returns a fresh slot disjoint from all previously live slots. -/
theorem allocSlot_disjoint_from_existing_live {s s' : SlabState} {ptr : Nat}
    (hinv : s.Inv) (halloc : allocSlot s = some (ptr, s')) :
    ∃ idx, idx < s.layout.sc.capacity ∧ ptr = s.layout.slotAddr idx ∧
      s.liveBitmap idx = false ∧ s'.liveBitmap idx = true ∧
      (∀ j a, s.liveBitmap j = true → s.layout.slotContains idx a → ¬ s.layout.slotContains j a) := by
  unfold allocSlot at halloc
  cases hrec : s.reclaimed with
  | true => simp [hrec] at halloc
  | false =>
    rw [hrec] at halloc; simp only [Bool.false_eq_true, ↓reduceIte] at halloc
    cases hhead : s.freeHead with
    | none => rw [hhead] at halloc; cases halloc
    | some idx =>
      rw [hhead] at halloc; cases halloc
      have hchain := hinv.chainValid; rw [hhead] at hchain
      cases hfc : s.freeChain with
      | nil => rw [hfc] at hchain; exact False.elim hchain
      | cons x xs =>
        rw [hfc] at hchain; obtain ⟨hx, _⟩ := hchain; subst hx
        have hidx_lt := hinv.chainInBounds idx (by rw [hfc]; exact List.mem_cons_self)
        have hidx_free := (hinv.chainPartition idx hidx_lt).mp (by rw [hfc]; exact List.mem_cons_self)
        refine ⟨idx, hidx_lt, rfl, hidx_free, by simp, ?_⟩
        intro j a hj ha
        have hne : idx ≠ j := fun hEq => by subst hEq; rw [hidx_free] at hj; exact Bool.noConfusion hj
        exact s.layout.slot_disjoint_of_ne hne ha

/-- Allocation returns `none` on an active slab iff the slab fullness bitmap is completely full. -/
theorem allocSlot_none_iff_full {s : SlabState} (hinv : s.Inv) (hact : s.reclaimed = false) :
    allocSlot s = none ↔ s.liveCount = s.layout.sc.capacity := by
  unfold allocSlot; rw [hact]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hinv.liveCountExact, countLive_eq_cap_iff]
  constructor
  · intro hnone i hi
    cases hhead : s.freeHead with
    | some idx => rw [hhead] at hnone; cases hnone
    | none =>
      have hchain := hinv.chainValid; rw [hhead] at hchain
      cases hfc : s.freeChain with
      | cons _ _ => rw [hfc] at hchain; exact False.elim hchain
      | nil =>
        cases hbm : s.liveBitmap i with
        | true => rfl
        | false =>
          have hmem := (hinv.chainPartition i hi).mpr hbm
          rw [hfc] at hmem; exact False.elim (List.not_mem_nil hmem)
  · intro hall
    cases hhead : s.freeHead with
    | none => rfl
    | some idx =>
      have hchain := hinv.chainValid; rw [hhead] at hchain
      cases hfc : s.freeChain with
      | nil => rw [hfc] at hchain; exact False.elim hchain
      | cons x xs =>
        rw [hfc] at hchain; obtain ⟨hx, _⟩ := hchain; subst hx
        have hlt := hinv.chainInBounds idx (by rw [hfc]; exact List.mem_cons_self)
        have hbf := (hinv.chainPartition idx hlt).mp (by rw [hfc]; exact List.mem_cons_self)
        have hbt := hall idx hlt; rw [hbf] at hbt; exact Bool.noConfusion hbt

theorem freeSlot_preserves_inv {s s' : SlabState} {ptr : Nat}
    (hinv : s.Inv) (hfree : freeSlot s ptr = some s') : s'.Inv := by
  unfold freeSlot at hfree
  cases hrec : s.reclaimed with
  | true => rw [hrec] at hfree; simp at hfree
  | false =>
    rw [hrec] at hfree; simp only [Bool.false_eq_true, ↓reduceIte] at hfree
    by_cases halign : s.layout.baseAddr + HEADER_SIZE ≤ ptr ∧
        (ptr - s.layout.baseAddr - HEADER_SIZE) % s.layout.sc.stride = 0
    · simp only [halign, and_self, ↓reduceIte] at hfree
      generalize hidx_def : (ptr - s.layout.baseAddr - HEADER_SIZE) / s.layout.sc.stride = idx at hfree
      by_cases hguard : idx < s.layout.sc.capacity ∧ s.liveBitmap idx = true
      · simp only [hguard, and_self, ↓reduceIte] at hfree; cases hfree
        obtain ⟨hidx_lt, hidx_live⟩ := hguard
        have hnot_in : idx ∉ s.freeChain := fun hmem => by
          have hbf := (hinv.chainPartition idx hidx_lt).mp hmem
          rw [hidx_live] at hbf; exact Bool.noConfusion hbf
        have hcount := countLive_set_false s.liveBitmap idx s.layout.sc.capacity hidx_lt hidx_live
        refine {
          layoutWf := hinv.layoutWf
          bitmapBounds := fun i hi => by
            dsimp only at hi ⊢
            have hne : i ≠ idx := by omega
            simp only [hne, ↓reduceIte]; exact hinv.bitmapBounds i hi
          chainValid := by
            unfold ChainFollows; dsimp only; refine ⟨rfl, ?_⟩
            simp only [↓reduceIte]
            exact ChainFollows_update_unused hinv.chainValid hnot_in
          chainNodup := List.nodup_cons.mpr ⟨hnot_in, hinv.chainNodup⟩
          chainPartition := fun i hi => by
            dsimp only at hi ⊢
            by_cases hEq : i = idx
            · subst hEq; simp
            · simp only [List.mem_cons, hEq, false_or, ↓reduceIte]; exact hinv.chainPartition i hi
          chainInBounds := fun i hi => by
            dsimp only at hi ⊢
            rcases List.mem_cons.mp hi with hEq | hmem
            · subst hEq; exact hidx_lt
            · exact hinv.chainInBounds i hmem
          liveCountExact := by dsimp only; rw [hinv.liveCountExact]; omega
          freePoisoned := fun i hi hbf => by
            dsimp only at hi hbf ⊢
            by_cases hEq : i = idx
            · subst hEq; exact poisonSlotMem_poisons_target s.layout s.mem i
            · simp only [hEq, ↓reduceIte] at hbf
              intro off hlo hhi
              have ha : s.layout.slotContains i (s.layout.slotAddr i + off) := by
                unfold SlabLayout.slotContains; omega
              rw [poisonSlotMem_preserves_other_slot s.layout s.mem hEq ha]
              exact hinv.freePoisoned i hi hbf off hlo hhi
          reclaimedEmpty := fun h => Bool.noConfusion h
        }
      · simp only [hguard, ↓reduceIte] at hfree; cases hfree
    · simp only [halign, ↓reduceIte] at hfree; cases hfree

/-- Zero double-free aliasing: freeing the same pointer a second time always fails closed. -/
theorem freeSlot_rejects_double_free {s s' : SlabState} {ptr : Nat}
    (hfree : freeSlot s ptr = some s') : freeSlot s' ptr = none := by
  unfold freeSlot at hfree
  cases hrec : s.reclaimed with
  | true => rw [hrec] at hfree; simp at hfree
  | false =>
    rw [hrec] at hfree; simp only [Bool.false_eq_true, ↓reduceIte] at hfree
    by_cases halign : s.layout.baseAddr + HEADER_SIZE ≤ ptr ∧
        (ptr - s.layout.baseAddr - HEADER_SIZE) % s.layout.sc.stride = 0
    · simp only [halign, and_self, ↓reduceIte] at hfree
      generalize hidx_def : (ptr - s.layout.baseAddr - HEADER_SIZE) / s.layout.sc.stride = idx at hfree
      by_cases hguard : idx < s.layout.sc.capacity ∧ s.liveBitmap idx = true
      · simp only [hguard, and_self, ↓reduceIte] at hfree; cases hfree
        unfold freeSlot; simp [halign, hidx_def]
      · simp only [hguard, ↓reduceIte] at hfree; cases hfree
    · simp only [halign, ↓reduceIte] at hfree; cases hfree

/-- Consecutive allocations after any valid free never return aliasing pointers. -/
theorem no_aliasing_after_free_realloc {s s1 s2 s3 : SlabState} {ptr ptr1 ptr2 : Nat}
    (hinv : s.Inv) (hfree : freeSlot s ptr = some s1)
    (ha1 : allocSlot s1 = some (ptr1, s2)) (ha2 : allocSlot s2 = some (ptr2, s3)) :
    ptr1 ≠ ptr2 := by
  have hinv1 := freeSlot_preserves_inv hinv hfree
  have hinv2 := allocSlot_preserves_inv hinv1 ha1
  have hlay := allocSlot_layout_eq ha1
  obtain ⟨i1, _, hptr1, _, hi1_live, _⟩ := allocSlot_disjoint_from_existing_live hinv1 ha1
  obtain ⟨i2, _, hptr2, hi2_free, _, _⟩ := allocSlot_disjoint_from_existing_live hinv2 ha2
  intro hEq; rw [hptr1, hptr2, hlay] at hEq
  have hiEq := s1.layout.slotAddr_injective hEq
  rw [hiEq] at hi1_live; rw [hi1_live] at hi2_free; exact Bool.noConfusion hi2_free

/-- Freeing a slot poisons its payload with `0xDD` while leaving all other live slots untouched. -/
theorem freeSlot_poisons_and_preserves_live {s s' : SlabState} {ptr : Nat}
    (hfree : freeSlot s ptr = some s') :
    let idx := (ptr - s.layout.baseAddr - HEADER_SIZE) / s.layout.sc.stride
    slotPoisoned s.layout s'.mem idx ∧
    (∀ j a, j ≠ idx → s.layout.slotContains j a → s'.mem a = s.mem a) := by
  unfold freeSlot at hfree
  cases hrec : s.reclaimed with
  | true => rw [hrec] at hfree; simp at hfree
  | false =>
    rw [hrec] at hfree; simp only [Bool.false_eq_true, ↓reduceIte] at hfree
    by_cases halign : s.layout.baseAddr + HEADER_SIZE ≤ ptr ∧
        (ptr - s.layout.baseAddr - HEADER_SIZE) % s.layout.sc.stride = 0
    · simp only [halign, and_self, ↓reduceIte] at hfree
      dsimp only
      generalize hidx_def : (ptr - s.layout.baseAddr - HEADER_SIZE) / s.layout.sc.stride = idx at hfree ⊢
      by_cases hguard : idx < s.layout.sc.capacity ∧ s.liveBitmap idx = true
      · simp only [hguard, and_self, ↓reduceIte] at hfree; cases hfree
        exact ⟨poisonSlotMem_poisons_target s.layout s.mem idx,
          fun j a hne hj => poisonSlotMem_preserves_other_slot s.layout s.mem hne hj⟩
      · simp only [hguard, ↓reduceIte] at hfree; cases hfree
    · simp only [halign, ↓reduceIte] at hfree; cases hfree

theorem writeLiveByte_preserves_inv {s s' : SlabState} {idx off val : Nat}
    (hinv : s.Inv) (hw : writeLiveByte s idx off val = some s') : s'.Inv := by
  unfold writeLiveByte at hw
  cases hrec : s.reclaimed with
  | true => rw [hrec] at hw; simp at hw
  | false =>
    rw [hrec] at hw; simp only [Bool.false_eq_true, ↓reduceIte] at hw
    by_cases hcond : idx < s.layout.sc.capacity ∧ s.liveBitmap idx = true ∧ off < s.layout.sc.stride
    · simp only [hcond, and_self, ↓reduceIte] at hw; cases hw
      obtain ⟨_, hlive, hoff⟩ := hcond
      refine {
        layoutWf := hinv.layoutWf, bitmapBounds := hinv.bitmapBounds
        chainValid := hinv.chainValid, chainNodup := hinv.chainNodup
        chainPartition := hinv.chainPartition, chainInBounds := hinv.chainInBounds
        liveCountExact := hinv.liveCountExact, reclaimedEmpty := fun h => Bool.noConfusion h
        freePoisoned := fun i hi hbf off' hlo' hhi' => by
          dsimp only at hi hbf hlo' hhi' ⊢
          have hne : i ≠ idx := fun hEq => by subst hEq; rw [hbf] at hlive; exact Bool.noConfusion hlive
          have ha_ne : s.layout.slotAddr i + off' ≠ s.layout.slotAddr idx + off := fun hEq => by
            have hi_in : s.layout.slotContains i (s.layout.slotAddr i + off') := by
              unfold SlabLayout.slotContains; omega
            have hidx_in : s.layout.slotContains idx (s.layout.slotAddr i + off') := by
              rw [hEq]; unfold SlabLayout.slotContains; omega
            exact s.layout.slot_disjoint_of_ne hne hi_in hidx_in
          simp only [ha_ne, ↓reduceIte]
          exact hinv.freePoisoned i hi hbf off' hlo' hhi'
      }
    · simp only [hcond, ↓reduceIte] at hw; cases hw

/-- Exact slab reclamation criterion: `munmap` succeeds iff `liveCount = 0`, iff every
    bit in the fullness bitmap is clear, iff all slots are free and `0xDD`-poisoned. -/
theorem reclaimSlab_exact_criterion {s : SlabState} (hinv : s.Inv) (hact : s.reclaimed = false) :
    ((reclaimSlab s).isSome ↔ s.liveCount = 0) ∧
    (s.liveCount = 0 ↔ ∀ i < s.layout.sc.capacity, s.liveBitmap i = false) ∧
    (s.liveCount = 0 ↔ ∀ i < s.layout.sc.capacity,
        i ∈ s.freeChain ∧ slotPoisoned s.layout s.mem i) := by
  have h1 : (reclaimSlab s).isSome ↔ s.liveCount = 0 := by unfold reclaimSlab; simp [hact]
  have h2 : s.liveCount = 0 ↔ ∀ i < s.layout.sc.capacity, s.liveBitmap i = false := by
    rw [hinv.liveCountExact, countLive_eq_zero_iff]
  have h3 : s.liveCount = 0 ↔ ∀ i < s.layout.sc.capacity,
      i ∈ s.freeChain ∧ slotPoisoned s.layout s.mem i := by
    rw [h2]
    exact ⟨fun hall i hi => ⟨(hinv.chainPartition i hi).mpr (hall i hi), hinv.freePoisoned i hi (hall i hi)⟩,
           fun hall i hi => (hinv.chainPartition i hi).mp (hall i hi).1⟩
  exact ⟨h1, h2, h3⟩

/-- When `reclaimSlab` succeeds, zero live pointers remain anywhere in the page. -/
theorem reclaimSlab_zero_live_pointers {s s' : SlabState}
    (hinv : s.Inv) (hrec : reclaimSlab s = some s') :
    s'.Inv ∧ ∀ i, s'.liveBitmap i = false := by
  unfold reclaimSlab at hrec
  by_cases hcond : s.reclaimed = false ∧ s.liveCount = 0
  · simp only [hcond, and_self, ↓reduceIte] at hrec; cases hrec
    obtain ⟨_, hzero⟩ := hcond
    refine ⟨{
      layoutWf := hinv.layoutWf, bitmapBounds := hinv.bitmapBounds
      chainValid := hinv.chainValid, chainNodup := hinv.chainNodup
      chainPartition := hinv.chainPartition, chainInBounds := hinv.chainInBounds
      liveCountExact := by dsimp only; rw [← hzero]; exact hinv.liveCountExact
      freePoisoned := hinv.freePoisoned
      reclaimedEmpty := fun _ => rfl
    }, ?_⟩
    intro i
    by_cases hi : i < s.layout.sc.capacity
    · rw [hinv.liveCountExact, countLive_eq_zero_iff] at hzero; exact hzero i hi
    · exact hinv.bitmapBounds i (Nat.le_of_not_lt hi)
  · simp only [hcond, ↓reduceIte] at hrec; cases hrec

/-! ## Section 6: Multi-Step Trace Preservation -/

inductive SlabOp where
  | alloc | free (ptr : Nat) | write (idx off val : Nat) | reclaim
  deriving DecidableEq, Repr

def stepSlab (s : SlabState) : SlabOp → SlabState
  | .alloc           => match allocSlot s with | some (_, s') => s' | none => s
  | .free ptr        => match freeSlot s ptr with | some s' => s' | none => s
  | .write idx o val => match writeLiveByte s idx o val with | some s' => s' | none => s
  | .reclaim         => match reclaimSlab s with | some s' => s' | none => s

def runTrace (s : SlabState) : List SlabOp → SlabState
  | []        => s
  | op :: ops => runTrace (stepSlab s op) ops

theorem stepSlab_preserves_inv {s : SlabState} (hinv : s.Inv) (op : SlabOp) :
    (stepSlab s op).Inv := by
  cases op with
  | alloc =>
    dsimp only [stepSlab]; cases h : allocSlot s with
    | none => exact hinv | some res => exact allocSlot_preserves_inv hinv h
  | free ptr =>
    dsimp only [stepSlab]; cases h : freeSlot s ptr with
    | none => exact hinv | some s' => exact freeSlot_preserves_inv hinv h
  | write idx off val =>
    dsimp only [stepSlab]; cases h : writeLiveByte s idx off val with
    | none => exact hinv | some s' => exact writeLiveByte_preserves_inv hinv h
  | reclaim =>
    dsimp only [stepSlab]; cases h : reclaimSlab s with
    | none => exact hinv | some s' => exact (reclaimSlab_zero_live_pointers hinv h).1

/-- Any arbitrary trace starting from a page-aligned `initSlab` preserves full slab soundness. -/
theorem runTrace_preserves_inv {L : SlabLayout} (hwf : L.wf) (ops : List SlabOp) :
    (runTrace (initSlab L) ops).Inv := by
  suffices ∀ s, s.Inv → (runTrace s ops).Inv from this (initSlab L) (initSlab_inv hwf)
  induction ops with
  | nil => intro s hs; exact hs
  | cons op rest ih => intro s hs; exact ih (stepSlab s op) (stepSlab_preserves_inv hs op)

/-! ## Section 7: Positive Witness & Five Negative-Control Counterexample Theorems -/

def sampleLayout : SlabLayout := ⟨0x10000, .c64⟩

theorem sampleLayout_wf : sampleLayout.wf := by
  unfold sampleLayout SlabLayout.wf PAGE_SIZE; decide

/-- Positive witness: alloc -> write -> free -> reclaim succeeds with `0xDD` poison and `liveCount = 0`. -/
theorem positive_alloc_write_free_reclaim_witness :
    ∃ ptr s1 s2 s3 s4,
      allocSlot (initSlab sampleLayout) = some (ptr, s1) ∧
      writeLiveByte s1 0 12 0x42 = some s2 ∧
      freeSlot s2 ptr = some s3 ∧
      s3.mem (ptr + 12) = POISON_BYTE ∧
      reclaimSlab s3 = some s4 ∧
      s4.liveCount = 0 := by
  let s0 := initSlab sampleLayout
  let s1 := { s0 with
    liveBitmap := (fun i => if i = 0 then true else s0.liveBitmap i)
    liveCount := 1
    freeHead := initNext sampleLayout.sc.capacity 0
    freeChain := s0.freeChain.tail }
  let s2 := { s1 with mem := (fun a => if a = sampleLayout.slotAddr 0 + 12 then 0x42 else s1.mem a) }
  have h2 : writeLiveByte s1 0 12 0x42 = some s2 := by
    unfold writeLiveByte
    simp [s1, s2, s0, initSlab, sampleLayout, SizeClass.capacity, SizeClass.stride, PAGE_SIZE, HEADER_SIZE]
  let s3 := { s2 with
    liveBitmap := (fun i => if i = 0 then false else s2.liveBitmap i)
    liveCount := 0
    freeHead := some 0
    intrusiveNext := (fun i => if i = 0 then s2.freeHead else s2.intrusiveNext i)
    freeChain := 0 :: s2.freeChain
    mem := poisonSlotMem sampleLayout s2.mem 0 }
  have h3 : freeSlot s2 (sampleLayout.slotAddr 0) = some s3 := by
    unfold freeSlot
    simp [s2, s1, s0, s3, initSlab, sampleLayout, SlabLayout.slotAddr,
      SizeClass.capacity, SizeClass.stride, PAGE_SIZE, HEADER_SIZE]
  have hpois := poisonSlotMem_poisons_target sampleLayout s2.mem 0 12 (by decide) (by decide)
  let s4 := { s3 with reclaimed := true }
  have h4 : reclaimSlab s3 = some s4 := by unfold reclaimSlab; simp [s3, s2, s1, s0, s4, initSlab]
  exact ⟨sampleLayout.slotAddr 0, s1, s2, s3, s4, rfl, h2, h3, hpois, h4, rfl⟩

/-- Negative Control 1: Omitting the fullness-bitmap double-free guard allows double-free
    push, causing two consecutive allocations to return the EXACT SAME aliasing pointer. -/
def freeSlotUnchecked (s : SlabState) (idx : Nat) : SlabState :=
  { s with
    liveBitmap := (fun i => if i = idx then false else s.liveBitmap i)
    liveCount := s.liveCount - 1
    freeHead := some idx
    intrusiveNext := (fun i => if i = idx then s.freeHead else s.intrusiveNext i)
    freeChain := idx :: s.freeChain
    mem := poisonSlotMem s.layout s.mem idx }

theorem neg_control_1_double_free_causes_aliasing :
    ∃ s1 s2 p1 p2 s3 s4,
      allocSlot (initSlab sampleLayout) = some (p1, s1) ∧
      s2 = freeSlotUnchecked (freeSlotUnchecked s1 0) 0 ∧
      allocSlot s2 = some (p1, s3) ∧
      allocSlot s3 = some (p2, s4) ∧ p1 = p2 := by
  let s0 := initSlab sampleLayout
  let s1 := { s0 with
    liveBitmap := (fun i => if i = 0 then true else s0.liveBitmap i)
    liveCount := 1
    freeHead := initNext sampleLayout.sc.capacity 0
    freeChain := s0.freeChain.tail }
  let s2 := freeSlotUnchecked (freeSlotUnchecked s1 0) 0
  let s3 := { s2 with
    liveBitmap := (fun i => if i = 0 then true else s2.liveBitmap i)
    liveCount := s2.liveCount + 1
    freeHead := s2.intrusiveNext 0
    freeChain := s2.freeChain.tail }
  let s4 := { s3 with
    liveBitmap := (fun i => if i = 0 then true else s3.liveBitmap i)
    liveCount := s3.liveCount + 1
    freeHead := s3.intrusiveNext 0
    freeChain := s3.freeChain.tail }
  exact ⟨s1, s2, sampleLayout.slotAddr 0, sampleLayout.slotAddr 0, s3, s4, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative Control 2: Omitting 4096-byte page alignment breaks `ptr & ~(PAGE_SIZE - 1)`
    slab base-address recovery. -/
theorem neg_control_2_unaligned_base_breaks_page_recovery :
    ∃ L : SlabLayout, ¬ L.wf ∧ (L.slotAddr 0 / PAGE_SIZE) * PAGE_SIZE ≠ L.baseAddr := by
  refine ⟨⟨0x10010, .c64⟩, ?_, ?_⟩
  · unfold SlabLayout.wf PAGE_SIZE; decide
  · unfold SlabLayout.slotAddr PAGE_SIZE HEADER_SIZE SizeClass.stride; decide

/-- Negative Control 3: Omitting the `liveCount == 0` guard on `munmap` allows reclaiming
    a slab while a live object pointer is still allocated in the fullness bitmap. -/
def reclaimSlabUnchecked (s : SlabState) : SlabState := { s with reclaimed := true }

theorem neg_control_3_reclaim_nonzero_live_dangles :
    ∃ p s1 sReclaimed,
      allocSlot (initSlab sampleLayout) = some (p, s1) ∧
      sReclaimed = reclaimSlabUnchecked s1 ∧
      sReclaimed.reclaimed = true ∧ sReclaimed.liveBitmap 0 = true ∧ ¬ sReclaimed.Inv := by
  let s0 := initSlab sampleLayout
  let s1 := { s0 with
    liveBitmap := (fun i => if i = 0 then true else s0.liveBitmap i)
    liveCount := 1
    freeHead := initNext sampleLayout.sc.capacity 0
    freeChain := s0.freeChain.tail }
  let sR := reclaimSlabUnchecked s1
  refine ⟨sampleLayout.slotAddr 0, s1, sR, rfl, rfl, rfl, rfl, ?_⟩
  intro hinv; exact Nat.noConfusion (hinv.reclaimedEmpty rfl)

/-- Negative Control 4: Omitting `0xDD` poison-on-free leaves stale user bytes (`0x42`)
    readable inside a freed slot, violating `slotPoisoned`. -/
def freeSlotNoPoison (s : SlabState) (idx : Nat) : SlabState :=
  { s with
    liveBitmap := (fun i => if i = idx then false else s.liveBitmap i)
    liveCount := s.liveCount - 1
    freeHead := some idx
    intrusiveNext := (fun i => if i = idx then s.freeHead else s.intrusiveNext i)
    freeChain := idx :: s.freeChain }

theorem neg_control_4_unpoisoned_free_leaks_payload :
    ∃ p s1 s2 sFree,
      allocSlot (initSlab sampleLayout) = some (p, s1) ∧
      writeLiveByte s1 0 12 0x42 = some s2 ∧
      sFree = freeSlotNoPoison s2 0 ∧
      sFree.mem (sampleLayout.slotAddr 0 + 12) = 0x42 ∧
      ¬ slotPoisoned sampleLayout sFree.mem 0 := by
  let s0 := initSlab sampleLayout
  let s1 := { s0 with
    liveBitmap := (fun i => if i = 0 then true else s0.liveBitmap i)
    liveCount := 1
    freeHead := initNext sampleLayout.sc.capacity 0
    freeChain := s0.freeChain.tail }
  let s2 := { s1 with mem := (fun a => if a = sampleLayout.slotAddr 0 + 12 then 0x42 else s1.mem a) }
  have h2 : writeLiveByte s1 0 12 0x42 = some s2 := by
    unfold writeLiveByte
    simp [s1, s2, s0, initSlab, sampleLayout, SizeClass.capacity, SizeClass.stride, PAGE_SIZE, HEADER_SIZE]
  let sF := freeSlotNoPoison s2 0
  refine ⟨sampleLayout.slotAddr 0, s1, s2, sF, rfl, h2, rfl, by simp [sF, freeSlotNoPoison, s2], ?_⟩
  intro hpois
  have hdd := hpois 12 (by decide) (by decide)
  simp [sF, freeSlotNoPoison, s2, POISON_BYTE] at hdd

/-- Negative Control 5: A sub-pointer stride (`stride = 4 < PTR_SIZE = 8`) causes the
    8-byte intrusive `next` pointer of slot 0 to overwrite slot 1's memory region. -/
theorem neg_control_5_subptr_stride_overlaps_next_slot :
    let badStride := 4
    let slot0End := 0x10000 + HEADER_SIZE + PTR_SIZE
    let slot1Start := 0x10000 + HEADER_SIZE + 1 * badStride
    slot1Start < slot0End := by
  unfold HEADER_SIZE PTR_SIZE; decide

end ZedVerify.ZeroLibcMmapSlabFreeListSound
