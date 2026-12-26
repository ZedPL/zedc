/- Wave 68 — Zero-Trust Soundness of Zero-Libc Linux mmap/munmap Perceus Slab Allocator.
   Proves: (1) 4096B page alignment & 16B slot alignment; (2) intrusive freelist acyclicity;
   (3) global non-overlapping live blocks; (4) poison-on-free UAF/double-free detection & Perceus reuse;
   (5) exact munmap reclamation (zero leaked pages); (6) CE1–CE5 refutations, trace witnesses & kernel audit.
   Pure Lean 4 `Init` (standalone, zero external modules, zero proof holes, zero custom assumptions). -/
namespace LinuxMmapPerceusSlab
/-! ## 1. Linux Page Geometry, Size Classes, and Alignment Constants -/
def PAGE_SIZE : Nat := 4096
def SLAB_HEADER : Nat := 64
def MIN_ALIGN : Nat := 16
def LIVE_MAGIC : Nat := 0xA110CA7E
def POISON_MAGIC : Nat := 0xDEADBEEF
inductive SizeClass where | sc16 | sc32 | sc64 | sc128 | sc256 | sc512 | sc1024 deriving DecidableEq, Repr
def slotStride : SizeClass → Nat
  | .sc16 => 16 | .sc32 => 32 | .sc64 => 64 | .sc128 => 128 | .sc256 => 256 | .sc512 => 512 | .sc1024 => 1024
def slabPages : SizeClass → Nat
  | .sc16 | .sc32 | .sc64 | .sc128 | .sc256 => 1 | .sc512 => 2 | .sc1024 => 4
def slabBytes (sc : SizeClass) : Nat := slabPages sc * PAGE_SIZE
def slabCapacity (sc : SizeClass) : Nat := (slabBytes sc - SLAB_HEADER) / slotStride sc
def classForBytes (n : Nat) : Option SizeClass :=
  if n ≤ 16 then some .sc16 else if n ≤ 32 then some .sc32 else if n ≤ 64 then some .sc64
  else if n ≤ 128 then some .sc128 else if n ≤ 256 then some .sc256
  else if n ≤ 512 then some .sc512 else if n ≤ 1024 then some .sc1024 else none
theorem slotStride_pos (sc : SizeClass) : 0 < slotStride sc := by cases sc <;> decide
theorem slabBytes_pos (sc : SizeClass) : 0 < slabBytes sc := by cases sc <;> decide
theorem slabCapacity_pos (sc : SizeClass) : 0 < slabCapacity sc := by cases sc <;> decide
theorem slotStride_align16 (sc : SizeClass) : MIN_ALIGN ∣ slotStride sc := by cases sc <;> decide
theorem slabBytes_page_aligned (sc : SizeClass) : PAGE_SIZE ∣ slabBytes sc := ⟨slabPages sc, Nat.mul_comm _ _⟩
theorem slab_fits_all_slots (sc : SizeClass) : SLAB_HEADER + slabCapacity sc * slotStride sc ≤ slabBytes sc := by cases sc <;> decide
theorem classForBytes_fits {n : Nat} {sc : SizeClass} (h : classForBytes n = some sc) : n ≤ slotStride sc := by
  unfold classForBytes at h
  repeat (split at h; · (cases h; assumption))
  cases h
/-! ## 2. Byte Intervals, Disjointness, and Slab Layout Geometry -/
structure ByteInterval where
  base : Nat
  len : Nat
  deriving DecidableEq, Repr
def Disjoint (a b : ByteInterval) : Prop := a.base + a.len ≤ b.base ∨ b.base + b.len ≤ a.base
def SubInterval (inner outer : ByteInterval) : Prop := outer.base ≤ inner.base ∧ inner.base + inner.len ≤ outer.base + outer.len
def slotAddr (base : Nat) (sc : SizeClass) (idx : Nat) : Nat := base + SLAB_HEADER + idx * slotStride sc
def slotInterval (base : Nat) (sc : SizeClass) (idx : Nat) : ByteInterval := ⟨slotAddr base sc idx, slotStride sc⟩
def slabInterval (base : Nat) (sc : SizeClass) : ByteInterval := ⟨base, slabBytes sc⟩
theorem Disjoint.symm {a b : ByteInterval} (h : Disjoint a b) : Disjoint b a := h.elim Or.inr Or.inl
theorem disjoint_of_subinterval {a b r1 r2 : ByteInterval} (h1 : SubInterval a r1) (h2 : SubInterval b r2) (hd : Disjoint r1 r2) : Disjoint a b := by
  rcases h1 with ⟨_, _⟩; rcases h2 with ⟨_, _⟩; exact hd.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
theorem slotAddr_align16 {base : Nat} (hb : PAGE_SIZE ∣ base) (sc : SizeClass) (idx : Nat) : MIN_ALIGN ∣ slotAddr base sc idx := by
  rcases hb with ⟨k, rfl⟩; rcases slotStride_align16 sc with ⟨m, hm⟩
  refine ⟨256 * k + 4 + idx * m, ?_⟩; simp only [slotAddr, hm, PAGE_SIZE, SLAB_HEADER, MIN_ALIGN]
  have hmul : idx * (16 * m) = 16 * (idx * m) := by rw [← Nat.mul_assoc, Nat.mul_comm idx 16, Nat.mul_assoc]
  omega
theorem slotInterval_in_slab (base : Nat) (sc : SizeClass) {idx : Nat} (hidx : idx < slabCapacity sc) :
    SubInterval (slotInterval base sc idx) (slabInterval base sc) := by
  have hfit := slab_fits_all_slots sc
  have hmul : (idx + 1) * slotStride sc ≤ slabCapacity sc * slotStride sc := Nat.mul_le_mul_right _ hidx
  rw [Nat.add_mul, Nat.one_mul] at hmul
  exact ⟨by simp [slotInterval, slabInterval, slotAddr]; omega, by simp [slotInterval, slabInterval, slotAddr]; omega⟩
theorem slotInterval_disjoint_header (base : Nat) (sc : SizeClass) (idx : Nat) : Disjoint ⟨base, SLAB_HEADER⟩ (slotInterval base sc idx) := by
  left; simp [slotInterval, slotAddr]
theorem same_slab_slots_disjoint (base : Nat) (sc : SizeClass) {i j : Nat} (hne : i ≠ j) :
    Disjoint (slotInterval base sc i) (slotInterval base sc j) := by
  rcases (show i + 1 ≤ j ∨ j + 1 ≤ i by omega) with h | h
  · left; have hm := Nat.mul_le_mul_right (slotStride sc) h; rw [Nat.add_mul, Nat.one_mul] at hm; simp [slotInterval, slotAddr]; omega
  · right; have hm := Nat.mul_le_mul_right (slotStride sc) h; rw [Nat.add_mul, Nat.one_mul] at hm; simp [slotInterval, slotAddr]; omega
/-! ## 3. Perceus Slot Metadata, Poison-on-Free, and Intrusive Freelist Acyclicity -/
structure SlotMeta where
  rc : Nat
  tag : Nat
  deriving DecidableEq, Repr
def getSlot : List (Nat × SlotMeta) → Nat → SlotMeta
  | [], _ => ⟨0, POISON_MAGIC⟩ | (k, v) :: rest, idx => if k == idx then v else getSlot rest idx
def setSlot (slots : List (Nat × SlotMeta)) (idx : Nat) (m : SlotMeta) : List (Nat × SlotMeta) := (idx, m) :: slots
theorem getSlot_setSlot_eq (s : List (Nat × SlotMeta)) (i : Nat) (m : SlotMeta) : getSlot (setSlot s i m) i = m := by simp [setSlot, getSlot]
theorem getSlot_setSlot_ne (s : List (Nat × SlotMeta)) {i j : Nat} (hne : i ≠ j) (m : SlotMeta) : getSlot (setSlot s i m) j = getSlot s j := by
  simp [setSlot, getSlot, beq_iff_eq, hne]
def freelistNext : List Nat → Nat → Option Nat
  | [], _ | [_], _ => none | x :: y :: rest, cur => if x == cur then some y else freelistNext (y :: rest) cur
def walkFreelist : Nat → List Nat → Nat → List Nat
  | 0, _, _ => [] | fuel + 1, fl, cur => match freelistNext fl cur with | none => [cur] | some nxt => cur :: walkFreelist fuel fl nxt
theorem freelistNext_mem {l : List Nat} {cur nxt : Nat} (h : freelistNext l cur = some nxt) : nxt ∈ l := by
  induction l with | nil => cases h | cons u us ih =>
    cases us with | nil => cases h | cons v vs =>
      simp only [freelistNext] at h; split at h
      · cases h; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · exact List.mem_cons_of_mem _ (ih h)
theorem freelistNext_tail_of_nodup {x : Nat} {xs : List Nat} (hnd : (x :: xs).Nodup) {cur : Nat} (hcur : cur ∈ xs) :
    freelistNext (x :: xs) cur = freelistNext xs cur := by
  cases xs with | nil => cases hcur | cons y rest =>
    have hxne : x ≠ cur := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hcur); simp [freelistNext, beq_iff_eq, hxne]
theorem walkFreelist_tail_of_nodup {a : Nat} {rest : List Nat} (hnd : (a :: rest).Nodup) :
    ∀ fuel cur, cur ∈ rest → walkFreelist fuel (a :: rest) cur = walkFreelist fuel rest cur := by
  intro fuel; induction fuel with | zero => intro _ _; rfl | succ f ih =>
    intro cur hcur; simp only [walkFreelist, freelistNext_tail_of_nodup hnd hcur]
    cases hn : freelistNext rest cur with | none => rfl | some nxt => simp [ih nxt (freelistNext_mem hn)]
theorem walkFreelist_eq_self : ∀ {fl : List Nat}, fl.Nodup → ∀ x xs, fl = x :: xs → walkFreelist (xs.length + 1) fl x = x :: xs
  | [], _, _, _, h => nomatch h | [a], _, x, xs, h => by cases h; rfl
  | a :: b :: bs, hnd, x, xs, h => by
    cases h; have ih := walkFreelist_eq_self (List.nodup_cons.mp hnd).2 b bs rfl
    rw [List.length_cons, walkFreelist]; simp only [freelistNext, beq_self_eq_true, ↓reduceIte]
    rw [walkFreelist_tail_of_nodup hnd (bs.length + 1) b (List.mem_cons_self ..), ih]
theorem freelist_acyclic {x : Nat} {xs : List Nat} (hnd : (x :: xs).Nodup) :
    (walkFreelist (xs.length + 1) (x :: xs) x).Nodup ∧ walkFreelist (xs.length + 1) (x :: xs) x = x :: xs :=
  let heq := walkFreelist_eq_self hnd x xs rfl; ⟨by rw [heq]; exact hnd, heq⟩
/-! ## 4. Slab Invariant and Single-Slab Operations -/
structure Slab where
  id : Nat
  base : Nat
  sc : SizeClass
  freeList : List Nat
  liveList : List Nat
  slots : List (Nat × SlotMeta)
  deriving DecidableEq, Repr
structure SlabInv (s : Slab) : Prop where
  pageAligned : PAGE_SIZE ∣ s.base
  freeNodup : s.freeList.Nodup
  liveNodup : s.liveList.Nodup
  freeInBounds : ∀ i ∈ s.freeList, i < slabCapacity s.sc
  liveInBounds : ∀ i ∈ s.liveList, i < slabCapacity s.sc
  disjointLists : ∀ i, i ∈ s.freeList → i ∉ s.liveList
  completePartition : ∀ i, i < slabCapacity s.sc → i ∈ s.freeList ∨ i ∈ s.liveList
  liveHealthy : ∀ i ∈ s.liveList, (getSlot s.slots i).rc ≥ 1 ∧ (getSlot s.slots i).tag = LIVE_MAGIC
  freePoisoned : ∀ i ∈ s.freeList, (getSlot s.slots i).rc = 0 ∧ (getSlot s.slots i).tag = POISON_MAGIC
def mkFreshSlab (id base : Nat) (sc : SizeClass) : Slab := ⟨id, base, sc, List.range (slabCapacity sc), [], []⟩
theorem mkFreshSlab_inv (id : Nat) {base : Nat} (hb : PAGE_SIZE ∣ base) (sc : SizeClass) : SlabInv (mkFreshSlab id base sc) where
  pageAligned := hb; freeNodup := List.nodup_range; liveNodup := List.nodup_nil
  freeInBounds := fun _ h => List.mem_range.mp h; liveInBounds := fun _ h => nomatch h
  disjointLists := fun _ _ h => nomatch h; completePartition := fun _ h => Or.inl (List.mem_range.mpr h)
  liveHealthy := fun _ h => nomatch h; freePoisoned := fun _ _ => ⟨rfl, rfl⟩
private theorem slabInv_setLive {s : Slab} (hinv : SlabInv s) {idx rc : Nat} (hnf : idx ∉ s.freeList) (hrc : rc ≥ 1) :
    SlabInv ⟨s.id, s.base, s.sc, s.freeList, s.liveList, setSlot s.slots idx ⟨rc, LIVE_MAGIC⟩⟩ := by
  refine ⟨hinv.pageAligned, hinv.freeNodup, hinv.liveNodup, hinv.freeInBounds, hinv.liveInBounds, hinv.disjointLists, hinv.completePartition, ?_, ?_⟩
  · intro i hi; by_cases heq : idx = i
    · subst heq; simp [getSlot_setSlot_eq, hrc]
    · rw [getSlot_setSlot_ne _ heq]; exact hinv.liveHealthy i hi
  · intro i hi; have hne : idx ≠ i := fun h => hnf (h ▸ hi); rw [getSlot_setSlot_ne _ hne]; exact hinv.freePoisoned i hi
def slabPopAlloc (s : Slab) : Option (Slab × Nat) :=
  match s.freeList with | [] => none | idx :: rest => some (⟨s.id, s.base, s.sc, rest, idx :: s.liveList, setSlot s.slots idx ⟨1, LIVE_MAGIC⟩⟩, idx)
theorem slabPopAlloc_inv {s s' : Slab} {idx : Nat} (hinv : SlabInv s) (hpop : slabPopAlloc s = some (s', idx)) :
    SlabInv s' ∧ s'.id = s.id ∧ s'.base = s.base ∧ s'.sc = s.sc ∧ s'.liveList ≠ [] := by
  unfold slabPopAlloc at hpop; cases hfl : s.freeList with | nil => simp [hfl] at hpop | cons hd tl =>
    simp only [hfl, Option.some.injEq, Prod.mk.injEq] at hpop; rcases hpop with ⟨rfl, rfl⟩
    have hnd := List.nodup_cons.mp (hfl ▸ hinv.freeNodup); have hhd_mem : hd ∈ s.freeList := hfl ▸ List.mem_cons_self ..
    have hhd_nl := hinv.disjointLists hd hhd_mem; have hhd_lt := hinv.freeInBounds hd hhd_mem
    refine ⟨⟨hinv.pageAligned, hnd.2, List.nodup_cons.mpr ⟨hhd_nl, hinv.liveNodup⟩,
      fun i hi => hinv.freeInBounds i (hfl ▸ List.mem_cons_of_mem _ hi),
      fun i hi => (List.mem_cons.mp hi).elim (· ▸ hhd_lt) (hinv.liveInBounds i),
      fun i hi hl => (List.mem_cons.mp hl).elim (fun e => hnd.1 (e ▸ hi)) (hinv.disjointLists i (hfl ▸ List.mem_cons_of_mem _ hi)),
      fun i hi => (hinv.completePartition i hi).elim
        (fun hf => by rw [hfl] at hf; exact (List.mem_cons.mp hf).elim (fun e => Or.inr (e ▸ List.mem_cons_self ..)) Or.inl)
        (fun hl => Or.inr (List.mem_cons_of_mem _ hl)), ?_, ?_⟩, rfl, rfl, rfl, List.cons_ne_nil hd s.liveList⟩
    · intro i hi; rcases List.mem_cons.mp hi with rfl | hi'
      · simp [getSlot_setSlot_eq]
      · have hne : hd ≠ i := fun h => hhd_nl (h ▸ hi'); rw [getSlot_setSlot_ne _ hne]; exact hinv.liveHealthy i hi'
    · intro i hi; have hne : hd ≠ i := fun h => hnd.1 (h ▸ hi); rw [getSlot_setSlot_ne _ hne]; exact hinv.freePoisoned i (hfl ▸ List.mem_cons_of_mem _ hi)
def slabIncRef (s : Slab) (idx : Nat) : Option Slab :=
  let m := getSlot s.slots idx
  if m.rc ≥ 1 && m.tag == LIVE_MAGIC then some ⟨s.id, s.base, s.sc, s.freeList, s.liveList, setSlot s.slots idx ⟨m.rc + 1, LIVE_MAGIC⟩⟩ else none
theorem slabIncRef_inv {s s' : Slab} {idx : Nat} (hinv : SlabInv s) (hidx : idx < slabCapacity s.sc) (hinc : slabIncRef s idx = some s') :
    SlabInv s' ∧ s'.id = s.id ∧ s'.base = s.base ∧ s'.sc = s.sc ∧ s'.liveList = s.liveList := by
  unfold slabIncRef at hinc; dsimp only at hinc; split at hinc
  · rename_i hc; cases hinc
    have hl := (hinv.completePartition idx hidx).elim (fun hf => by exfalso; simp [(hinv.freePoisoned idx hf).1] at hc) id
    exact ⟨slabInv_setLive hinv (fun hf => hinv.disjointLists idx hf hl) (by omega), rfl, rfl, rfl, rfl⟩
  · cases hinc
def slabDecRef (s : Slab) (idx : Nat) : Option Slab :=
  let m := getSlot s.slots idx
  if m.rc ≥ 1 && m.tag == LIVE_MAGIC then
    if m.rc > 1 then some ⟨s.id, s.base, s.sc, s.freeList, s.liveList, setSlot s.slots idx ⟨m.rc - 1, LIVE_MAGIC⟩⟩
    else some ⟨s.id, s.base, s.sc, idx :: s.freeList, s.liveList.erase idx, setSlot s.slots idx ⟨0, POISON_MAGIC⟩⟩
  else none
theorem slabDecRef_inv {s s' : Slab} {idx : Nat} (hinv : SlabInv s) (hidx : idx < slabCapacity s.sc) (hdec : slabDecRef s idx = some s') :
    SlabInv s' ∧ s'.id = s.id ∧ s'.base = s.base ∧ s'.sc = s.sc := by
  unfold slabDecRef at hdec; dsimp only at hdec; split at hdec
  · rename_i hc
    have hl := (hinv.completePartition idx hidx).elim (fun hf => by exfalso; simp [(hinv.freePoisoned idx hf).1] at hc) id
    have hnf : idx ∉ s.freeList := fun hf => hinv.disjointLists idx hf hl
    split at hdec
    · rename_i hgt; cases hdec; exact ⟨slabInv_setLive hinv hnf (by omega), rfl, rfl, rfl⟩
    · cases hdec; have hme := fun i => List.Nodup.mem_erase_iff (a := i) (b := idx) hinv.liveNodup
      refine ⟨⟨hinv.pageAligned, List.nodup_cons.mpr ⟨hnf, hinv.freeNodup⟩, hinv.liveNodup.erase idx,
        fun i hi => (List.mem_cons.mp hi).elim (· ▸ hidx) (hinv.freeInBounds i),
        fun i hi => hinv.liveInBounds i ((hme i).mp hi).2,
        fun i hi hr => let hrm := (hme i).mp hr; (List.mem_cons.mp hi).elim (fun e => hrm.1 e) (fun hi' => hinv.disjointLists i hi' hrm.2),
        fun i hi => if heq : i = idx then heq ▸ Or.inl (List.mem_cons_self ..) else (hinv.completePartition i hi).elim (fun hf => Or.inl (List.mem_cons_of_mem _ hf)) (fun hl' => Or.inr ((hme i).mpr ⟨heq, hl'⟩)),
        fun i hi => by have hrm := (hme i).mp hi; rw [getSlot_setSlot_ne _ (Ne.symm hrm.1)]; exact hinv.liveHealthy i hrm.2, ?_⟩, rfl, rfl, rfl⟩
      intro i hi; rcases List.mem_cons.mp hi with rfl | hi'
      · simp [getSlot_setSlot_eq]
      · have hne : idx ≠ i := fun h => hnf (h ▸ hi'); rw [getSlot_setSlot_ne _ hne]; exact hinv.freePoisoned i hi'
  · cases hdec
/-! ## 5. Zero-Libc Linux `mmap`/`munmap` Allocator & Global Soundness Theorems -/
structure MmapRegion where
  base : Nat
  bytes : Nat
  deriving DecidableEq, Repr
structure Ptr where
  slabId : Nat
  slotIdx : Nat
  addr : Nat
  deriving DecidableEq, Repr
inductive AccessResult where | ok (rc : Nat) | uafDetected | unmappedDetected | invalidAddr deriving DecidableEq, Repr
structure Allocator where
  nextId : Nat
  nextBase : Nat
  slabs : List Slab
  osRegions : List MmapRegion
  deriving DecidableEq, Repr
def initAllocator : Allocator := ⟨0, 0x10000000, [], []⟩
def totalMappedBytes (st : Allocator) : Nat := st.osRegions.foldl (fun acc r => acc + r.bytes) 0
def totalSlabBytes (st : Allocator) : Nat := st.slabs.foldl (fun acc s => acc + slabBytes s.sc) 0
def totalLiveBlocks (st : Allocator) : Nat := st.slabs.foldl (fun acc s => acc + s.liveList.length) 0
def slabRegion (s : Slab) : MmapRegion := ⟨s.base, slabBytes s.sc⟩
def findSlab : List Slab → Nat → Option Slab
  | [], _ => none | s :: rest, id => if s.id == id then some s else findSlab rest id
def mapOneSlab {α : Type} (f : Slab → Option (Slab × α)) : List Slab → Option (List Slab × α)
  | [] => none
  | s :: rest => match f s with
    | some (s', a) => some (s' :: rest, a)
    | none => match mapOneSlab f rest with | some (r', a) => some (s :: r', a) | none => none
def tryAllocSlab (sc : SizeClass) (s : Slab) : Option (Slab × Ptr) :=
  if s.sc == sc then match slabPopAlloc s with | some (s', i) => some (s', ⟨s.id, i, slotAddr s.base s.sc i⟩) | none => none else none
def tryIncSlab (p : Ptr) (s : Slab) : Option (Slab × Unit) :=
  if s.id == p.slabId && p.slotIdx < slabCapacity s.sc && p.addr == slotAddr s.base s.sc p.slotIdx then
    match slabIncRef s p.slotIdx with | some s' => some (s', ()) | none => none else none
def alloc (st : Allocator) (reqBytes : Nat) : Option (Allocator × Ptr) :=
  match classForBytes reqBytes with
  | none => none
  | some sc => match mapOneSlab (tryAllocSlab sc) st.slabs with
    | some (sl', p) => some (⟨st.nextId, st.nextBase, sl', st.osRegions⟩, p)
    | none => match slabPopAlloc (mkFreshSlab st.nextId st.nextBase sc) with
      | none => none
      | some (s', idx) => some (⟨st.nextId + 1, st.nextBase + slabBytes sc, s' :: st.slabs, ⟨st.nextBase, slabBytes sc⟩ :: st.osRegions⟩, ⟨s'.id, idx, slotAddr s'.base sc idx⟩)
def incRef (st : Allocator) (p : Ptr) : Option Allocator :=
  match mapOneSlab (tryIncSlab p) st.slabs with | none => none | some (sl', _) => some ⟨st.nextId, st.nextBase, sl', st.osRegions⟩
def tryReuse (st : Allocator) (p : Ptr) : Option (Allocator × Ptr) :=
  match findSlab st.slabs p.slabId with
  | none => none
  | some s => if p.slotIdx < slabCapacity s.sc && p.addr == slotAddr s.base s.sc p.slotIdx &&
      (getSlot s.slots p.slotIdx).rc == 1 && (getSlot s.slots p.slotIdx).tag == LIVE_MAGIC then some (st, p) else none
def decRefSlabs (p : Ptr) : List Slab → List MmapRegion → Option (List Slab × List MmapRegion)
  | [], _ | _ :: _, [] => none
  | s :: sr, r :: rr => if s.id == p.slabId then
      if p.slotIdx < slabCapacity s.sc && p.addr == slotAddr s.base s.sc p.slotIdx then
        match slabDecRef s p.slotIdx with | none => none | some s' => if s'.liveList.isEmpty then some (sr, rr) else some (s' :: sr, r :: rr)
      else none
    else match decRefSlabs p sr rr with | some (sr', rr') => some (s :: sr', r :: rr') | none => none
def decRef (st : Allocator) (p : Ptr) : Option Allocator :=
  match decRefSlabs p st.slabs st.osRegions with | none => none | some (sl', regs') => some ⟨st.nextId, st.nextBase, sl', regs'⟩
def accessCheck (st : Allocator) (p : Ptr) : AccessResult :=
  match findSlab st.slabs p.slabId with
  | none => .unmappedDetected
  | some s => if p.slotIdx < slabCapacity s.sc && p.addr == slotAddr s.base s.sc p.slotIdx then
      let m := getSlot s.slots p.slotIdx; if m.rc ≥ 1 && m.tag == LIVE_MAGIC then .ok m.rc else .uafDetected else .invalidAddr
structure SlabsInv (nextId nextBase : Nat) (slabs : List Slab) : Prop where
  allInv : ∀ s ∈ slabs, SlabInv s
  nonEmpty : ∀ s ∈ slabs, s.liveList ≠ []
  idsUnique : (slabs.map Slab.id).Nodup
  idsBound : ∀ s ∈ slabs, s.id < nextId
  basesBound : ∀ s ∈ slabs, s.base + slabBytes s.sc ≤ nextBase
  disjoint : slabs.Pairwise (fun s1 s2 => Disjoint (slabInterval s1.base s1.sc) (slabInterval s2.base s2.sc))
structure AllocInv (st : Allocator) : Prop where
  nextBaseAligned : PAGE_SIZE ∣ st.nextBase
  slabsOk : SlabsInv st.nextId st.nextBase st.slabs
  osRegionsExact : st.osRegions = st.slabs.map slabRegion
theorem initAllocator_inv : AllocInv initAllocator where
  nextBaseAligned := ⟨65536, rfl⟩; osRegionsExact := rfl
  slabsOk := SlabsInv.mk (fun _ h => nomatch h) (fun _ h => nomatch h) List.nodup_nil (fun _ h => nomatch h) (fun _ h => nomatch h) List.Pairwise.nil
private theorem foldl_add_shift {α : Type} (f : α → Nat) (l : List α) (a : Nat) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with | nil => simp | cons x xs ih => simp only [List.foldl_cons, Nat.zero_add]; rw [ih (a + f x), ih (f x), Nat.add_assoc]
private theorem pairwise_rel_of_mem {α : Type} {R : α → α → Prop} (hsym : ∀ a b, R a b → R b a)
    {l : List α} (hpw : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : R a b := by
  induction hpw with | nil => cases ha | @cons x xs hx _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact hx b hb'
    · exact hsym b a (hx a ha')
    · exact ih ha' hb'
theorem exact_mapped_bytes_conservation {st : Allocator} (hinv : AllocInv st) : totalMappedBytes st = totalSlabBytes st := by
  unfold totalMappedBytes totalSlabBytes; rw [hinv.osRegionsExact]; generalize st.slabs = sl
  induction sl with | nil => rfl | cons s rest ih =>
    simp only [List.map_cons, slabRegion, List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift MmapRegion.bytes, foldl_add_shift (fun x : Slab => slabBytes x.sc), ih]
theorem exact_munmap_zero_leaks {st : Allocator} (hinv : AllocInv st) (hzero : totalLiveBlocks st = 0) :
    st.slabs = [] ∧ st.osRegions = [] ∧ totalMappedBytes st = 0 := by
  have hempty : st.slabs = [] := by
    cases hsl : st.slabs with | nil => rfl | cons s rest =>
      exfalso; have hpos : 0 < s.liveList.length := List.length_pos_iff.mpr (hinv.slabsOk.nonEmpty s (hsl ▸ List.mem_cons_self ..))
      unfold totalLiveBlocks at hzero; rw [hsl, List.foldl_cons, Nat.zero_add, foldl_add_shift (fun x : Slab => x.liveList.length)] at hzero; omega
  have hregs : st.osRegions = [] := by rw [hinv.osRegionsExact, hempty]; rfl
  exact ⟨hempty, hregs, by simp [totalMappedBytes, hregs]⟩
theorem global_page_alignment {st : Allocator} (hinv : AllocInv st) : ∀ r ∈ st.osRegions, PAGE_SIZE ∣ r.base ∧ PAGE_SIZE ∣ r.bytes := by
  intro r hr; rw [hinv.osRegionsExact, List.mem_map] at hr; rcases hr with ⟨s, hs, rfl⟩
  exact ⟨(hinv.slabsOk.allInv s hs).pageAligned, slabBytes_page_aligned s.sc⟩
theorem global_live_blocks_non_overlapping {st : Allocator} (hinv : AllocInv st) {s1 s2 : Slab} (hs1 : s1 ∈ st.slabs) (hs2 : s2 ∈ st.slabs)
    {i j : Nat} (hi : i ∈ s1.liveList) (hj : j ∈ s2.liveList) (hdiff : s1.id ≠ s2.id ∨ i ≠ j) :
    Disjoint (slotInterval s1.base s1.sc i) (slotInterval s2.base s2.sc j) := by
  by_cases hsame : s1 = s2
  · subst hsame; exact same_slab_slots_disjoint s1.base s1.sc (hdiff.elim (fun h => absurd rfl h) id)
  · exact disjoint_of_subinterval (slotInterval_in_slab s1.base s1.sc ((hinv.slabsOk.allInv s1 hs1).liveInBounds i hi))
      (slotInterval_in_slab s2.base s2.sc ((hinv.slabsOk.allInv s2 hs2).liveInBounds j hj))
      (pairwise_rel_of_mem (fun _ _ h => h.symm) hinv.slabsOk.disjoint hs1 hs2 hsame)
private theorem findSlab_mem_of_nodup {sl : List Slab} (hnd : (sl.map Slab.id).Nodup) {s : Slab} (hs : s ∈ sl) : findSlab sl s.id = some s := by
  induction sl with | nil => cases hs | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd; simp only [findSlab]
    rcases List.mem_cons.mp hs with rfl | hs'
    · simp
    · have hne : a.id ≠ s.id := fun h => hnd.1 (h ▸ List.mem_map_of_mem hs'); simp [beq_false_of_ne hne, ih hnd.2 hs']
private theorem findSlab_none_of_forall {sl : List Slab} {id : Nat} (hgone : ∀ s ∈ sl, s.id ≠ id) : findSlab sl id = none := by
  induction sl with | nil => rfl | cons a rest ih =>
    simp [findSlab, beq_false_of_ne (hgone a (List.mem_cons_self ..)), ih (fun s hs => hgone s (List.mem_cons_of_mem _ hs))]
theorem poison_uaf_detected_active {st : Allocator} (hinv : AllocInv st) {s : Slab} (hs : s ∈ st.slabs) {p : Ptr}
    (hid : s.id = p.slabId) (hfree : p.slotIdx ∈ s.freeList) (haddr : p.addr = slotAddr s.base s.sc p.slotIdx) : accessCheck st p = .uafDetected := by
  have hfind : findSlab st.slabs p.slabId = some s := hid ▸ findSlab_mem_of_nodup hinv.slabsOk.idsUnique hs
  have hsi := hinv.slabsOk.allInv s hs; simp [accessCheck, hfind, hsi.freeInBounds p.slotIdx hfree, haddr, (hsi.freePoisoned p.slotIdx hfree).1]
theorem unmapped_uaf_detected {st : Allocator} {p : Ptr} (hgone : ∀ s ∈ st.slabs, s.id ≠ p.slabId) :
    accessCheck st p = .unmappedDetected := by simp [accessCheck, findSlab_none_of_forall hgone]
private theorem slabsInv_tail {nid nb : Nat} {s : Slab} {rest : List Slab} (h : SlabsInv nid nb (s :: rest)) : SlabsInv nid nb rest :=
  ⟨fun x hx => h.allInv x (List.mem_cons_of_mem _ hx), fun x hx => h.nonEmpty x (List.mem_cons_of_mem _ hx),
   (List.nodup_cons.mp h.idsUnique).2, fun x hx => h.idsBound x (List.mem_cons_of_mem _ hx),
   fun x hx => h.basesBound x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp h.disjoint).2⟩
private theorem slabsInv_replace_head {nid nb : Nat} {s s' : Slab} {rest : List Slab} (h : SlabsInv nid nb (s :: rest))
    (hsi : SlabInv s') (hne : s'.liveList ≠ []) (hid : s'.id = s.id) (hba : s'.base = s.base) (hsc : s'.sc = s.sc) : SlabsInv nid nb (s' :: rest) := by
  have ht := slabsInv_tail h
  exact ⟨fun x hx => (List.mem_cons.mp hx).elim (· ▸ hsi) (ht.allInv x), fun x hx => (List.mem_cons.mp hx).elim (· ▸ hne) (ht.nonEmpty x),
    by simp [hid, List.nodup_cons.mp h.idsUnique],
    fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hid ▸ h.idsBound s (List.mem_cons_self ..)) (ht.idsBound x),
    fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hba ▸ hsc ▸ h.basesBound s (List.mem_cons_self ..)) (ht.basesBound x),
    List.pairwise_cons.mpr ⟨fun y hy => by rw [hba, hsc]; exact (List.pairwise_cons.mp h.disjoint).1 y hy, ht.disjoint⟩⟩
private theorem slabsInv_cons_sub {nid nb : Nat} {s : Slab} {rest rest' : List Slab} (h : SlabsInv nid nb (s :: rest)) (hr' : SlabsInv nid nb rest')
    (hsub_id : ∀ id ∈ rest'.map Slab.id, id ∈ rest.map Slab.id) (hsub_reg : ∀ r ∈ rest'.map slabRegion, r ∈ rest.map slabRegion) : SlabsInv nid nb (s :: rest') := by
  refine ⟨fun x hx => (List.mem_cons.mp hx).elim (· ▸ h.allInv s (List.mem_cons_self ..)) (hr'.allInv x),
    fun x hx => (List.mem_cons.mp hx).elim (· ▸ h.nonEmpty s (List.mem_cons_self ..)) (hr'.nonEmpty x),
    List.nodup_cons.mpr ⟨fun hm => (List.nodup_cons.mp h.idsUnique).1 (hsub_id _ hm), hr'.idsUnique⟩,
    fun x hx => (List.mem_cons.mp hx).elim (· ▸ h.idsBound s (List.mem_cons_self ..)) (hr'.idsBound x),
    fun x hx => (List.mem_cons.mp hx).elim (· ▸ h.basesBound s (List.mem_cons_self ..)) (hr'.basesBound x),
    List.pairwise_cons.mpr ⟨fun y hy => ?_, hr'.disjoint⟩⟩
  rcases List.mem_map.mp (hsub_reg _ (List.mem_map_of_mem hy)) with ⟨z, hz, heq⟩
  have hb : z.base = y.base := congrArg MmapRegion.base heq; have hby : slabBytes z.sc = slabBytes y.sc := congrArg MmapRegion.bytes heq
  have hd := (List.pairwise_cons.mp h.disjoint).1 z hz; simp only [slabInterval] at hd ⊢; rw [← hb, ← hby]; exact hd
private theorem mapOneSlab_preserves {α : Type} {f : Slab → Option (Slab × α)}
    (hf : ∀ s s' a, SlabInv s → s.liveList ≠ [] → f s = some (s', a) → SlabInv s' ∧ s'.liveList ≠ [] ∧ s'.id = s.id ∧ s'.base = s.base ∧ s'.sc = s.sc)
    {nid nb : Nat} {sl sl' : List Slab} {a : α} (h : SlabsInv nid nb sl) (hres : mapOneSlab f sl = some (sl', a)) :
    SlabsInv nid nb sl' ∧ sl'.map Slab.id = sl.map Slab.id ∧ sl'.map slabRegion = sl.map slabRegion := by
  induction sl generalizing sl' with | nil => cases hres | cons s rest ih =>
    unfold mapOneSlab at hres; cases hfs : f s with
    | some pair => rcases pair with ⟨s', a'⟩; simp only [hfs, Option.some.injEq, Prod.mk.injEq] at hres; rcases hres with ⟨rfl, rfl⟩
                   rcases hf s s' a' (h.allInv s (List.mem_cons_self ..)) (h.nonEmpty s (List.mem_cons_self ..)) hfs with ⟨hsi, hne, hid, hba, hsc⟩
                   exact ⟨slabsInv_replace_head h hsi hne hid hba hsc, by simp [hid], by simp [slabRegion, hba, hsc]⟩
    | none => simp only [hfs] at hres; cases hrec : mapOneSlab f rest with | none => simp [hrec] at hres | some pair =>
      rcases pair with ⟨r', a'⟩; simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hres; rcases hres with ⟨rfl, rfl⟩
      rcases ih (slabsInv_tail h) hrec with ⟨hr', hid', hreg'⟩
      exact ⟨slabsInv_cons_sub h hr' (fun _ m => hid' ▸ m) (fun _ m => hreg' ▸ m), by simp [hid'], by simp [hreg']⟩
theorem alloc_preserves_inv {st st' : Allocator} {req : Nat} {p : Ptr} (hinv : AllocInv st) (halloc : alloc st req = some (st', p)) : AllocInv st' := by
  unfold alloc at halloc; cases hsc : classForBytes req with | none => simp [hsc] at halloc | some sc =>
    simp only [hsc] at halloc; cases hex : mapOneSlab (tryAllocSlab sc) st.slabs with
    | some pair =>
      rcases pair with ⟨sl', p'⟩; simp only [hex, Option.some.injEq, Prod.mk.injEq] at halloc; rcases halloc with ⟨rfl, rfl⟩
      have hstep : ∀ s s' q, SlabInv s → s.liveList ≠ [] → tryAllocSlab sc s = some (s', q) → SlabInv s' ∧ s'.liveList ≠ [] ∧ s'.id = s.id ∧ s'.base = s.base ∧ s'.sc = s.sc := by
        intro s s' q hsi _ ht; unfold tryAllocSlab at ht; split at ht
        · cases hp : slabPopAlloc s with | none => simp [hp] at ht | some pr =>
            rcases pr with ⟨s0, i0⟩; simp only [hp, Option.some.injEq, Prod.mk.injEq] at ht; rcases ht with ⟨rfl, _⟩; rcases slabPopAlloc_inv hsi hp with ⟨a, b, c, d, e⟩; exact ⟨a, e, b, c, d⟩
        · cases ht
      rcases mapOneSlab_preserves hstep hinv.slabsOk hex with ⟨hok', _, hreg'⟩; exact ⟨hinv.nextBaseAligned, hok', by rw [hinv.osRegionsExact, hreg']⟩
    | none =>
      simp only [hex] at halloc; cases hpop : slabPopAlloc (mkFreshSlab st.nextId st.nextBase sc) with | none => simp [hpop] at halloc | some pair =>
        rcases pair with ⟨s', idx⟩; simp only [hpop, Option.some.injEq, Prod.mk.injEq] at halloc; rcases halloc with ⟨rfl, rfl⟩
        rcases slabPopAlloc_inv (mkFreshSlab_inv st.nextId hinv.nextBaseAligned sc) hpop with ⟨hsi', hid', hba', hsc', hne'⟩
        refine ⟨Nat.dvd_add hinv.nextBaseAligned (slabBytes_page_aligned sc),
          ⟨fun x hx => (List.mem_cons.mp hx).elim (· ▸ hsi') (hinv.slabsOk.allInv x), fun x hx => (List.mem_cons.mp hx).elim (· ▸ hne') (hinv.slabsOk.nonEmpty x),
           List.nodup_cons.mpr ⟨fun hm => ?_, hinv.slabsOk.idsUnique⟩,
           fun x hx => (List.mem_cons.mp hx).elim (fun e => by subst e; rw [hid']; simp [mkFreshSlab]) (fun hx' => by dsimp only; have := hinv.slabsOk.idsBound x hx'; omega),
           fun x hx => (List.mem_cons.mp hx).elim (fun e => by subst e; rw [hba', hsc']; simp [mkFreshSlab]) (fun hx' => by dsimp only; have := hinv.slabsOk.basesBound x hx'; omega),
           List.pairwise_cons.mpr ⟨fun y hy => Or.inr (by rw [hba', hsc']; simp [mkFreshSlab, slabInterval]; exact hinv.slabsOk.basesBound y hy), hinv.slabsOk.disjoint⟩⟩,
          by simp [hinv.osRegionsExact, slabRegion, hba', hsc', mkFreshSlab]⟩
        rcases List.mem_map.mp hm with ⟨z, hz, hzid⟩; have hlt := hinv.slabsOk.idsBound z hz; rw [hid'] at hzid; simp [mkFreshSlab] at hzid; omega
theorem incRef_preserves_inv {st st' : Allocator} {p : Ptr} (hinv : AllocInv st) (hinc : incRef st p = some st') : AllocInv st' := by
  unfold incRef at hinc; cases hi : mapOneSlab (tryIncSlab p) st.slabs with | none => simp [hi] at hinc | some pair =>
    rcases pair with ⟨sl', u⟩; simp only [hi, Option.some.injEq] at hinc; subst hinc
    have hstep : ∀ s s' a, SlabInv s → s.liveList ≠ [] → tryIncSlab p s = some (s', a) → SlabInv s' ∧ s'.liveList ≠ [] ∧ s'.id = s.id ∧ s'.base = s.base ∧ s'.sc = s.sc := by
      intro s s' a hsi hne ht; unfold tryIncSlab at ht; split at ht
      · rename_i hb; have hlt : p.slotIdx < slabCapacity s.sc := by simp at hb; exact hb.1.2
        cases hs : slabIncRef s p.slotIdx with | none => simp [hs] at ht | some s0 =>
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at ht; rcases ht with ⟨rfl, _⟩; rcases slabIncRef_inv hsi hlt hs with ⟨x1, x2, x3, x4, x5⟩; exact ⟨x1, x5 ▸ hne, x2, x3, x4⟩
      · cases ht
    rcases mapOneSlab_preserves hstep hinv.slabsOk hi with ⟨hok', _, hreg'⟩; exact ⟨hinv.nextBaseAligned, hok', by rw [hinv.osRegionsExact, hreg']⟩
private theorem decRefSlabs_preserves (p : Ptr) (nid nb : Nat) {sl sl' : List Slab} {regs regs' : List MmapRegion}
    (h : SlabsInv nid nb sl) (hreg : regs = sl.map slabRegion) (hres : decRefSlabs p sl regs = some (sl', regs')) :
    SlabsInv nid nb sl' ∧ (∀ id ∈ sl'.map Slab.id, id ∈ sl.map Slab.id) ∧ (∀ r ∈ sl'.map slabRegion, r ∈ sl.map slabRegion) ∧ regs' = sl'.map slabRegion := by
  induction sl generalizing sl' regs regs' with | nil => cases hres | cons s rest ih =>
    subst hreg; simp only [List.map_cons, decRefSlabs] at hres; split at hres
    · split at hres
      · rename_i hb; have hlt : p.slotIdx < slabCapacity s.sc := by simp at hb; exact hb.1
        cases hdec : slabDecRef s p.slotIdx with | none => simp [hdec] at hres | some s' =>
          simp only [hdec] at hres; rcases slabDecRef_inv (h.allInv s (List.mem_cons_self ..)) hlt hdec with ⟨hsi', hid', hba', hsc'⟩
          split at hres
          · simp only [Option.some.injEq, Prod.mk.injEq] at hres; rcases hres with ⟨rfl, rfl⟩; exact ⟨slabsInv_tail h, fun _ m => List.mem_cons_of_mem _ m, fun _ m => List.mem_cons_of_mem _ m, rfl⟩
          · rename_i hne_emp; simp only [Option.some.injEq, Prod.mk.injEq] at hres; rcases hres with ⟨rfl, rfl⟩
            exact ⟨slabsInv_replace_head h hsi' (fun he => by simp [he] at hne_emp) hid' hba' hsc', fun _ m => by simp [hid'] at m ⊢; exact m, fun _ m => by simp [slabRegion, hba', hsc'] at m ⊢; exact m, by simp [slabRegion, hba', hsc']⟩
      · cases hres
    · cases hrec : decRefSlabs p rest (rest.map slabRegion) with | none => simp [hrec] at hres | some pair =>
        rcases pair with ⟨r', rr'⟩; simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hres; rcases hres with ⟨rfl, rfl⟩
        rcases ih (slabsInv_tail h) rfl hrec with ⟨hr', hsid, hsreg, hreg'⟩
        exact ⟨slabsInv_cons_sub h hr' hsid hsreg, fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ List.mem_cons_self ..) (fun m' => List.mem_cons_of_mem _ (hsid _ m')),
          fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ List.mem_cons_self ..) (fun m' => List.mem_cons_of_mem _ (hsreg _ m')), by simp [hreg']⟩
theorem decRef_preserves_inv {st st' : Allocator} {p : Ptr} (hinv : AllocInv st) (hdec : decRef st p = some st') : AllocInv st' := by
  unfold decRef at hdec; cases hds : decRefSlabs p st.slabs st.osRegions with | none => simp [hds] at hdec | some pair =>
    rcases pair with ⟨sl', regs'⟩; simp only [hds, Option.some.injEq] at hdec; subst hdec
    rcases decRefSlabs_preserves p st.nextId st.nextBase hinv.slabsOk hinv.osRegionsExact hds with ⟨hok', _, _, hreg'⟩; exact ⟨hinv.nextBaseAligned, hok', hreg'⟩
theorem tryReuse_preserves_inv {st st' : Allocator} {p p' : Ptr} (hinv : AllocInv st) (hreuse : tryReuse st p = some (st', p')) :
    AllocInv st' ∧ p' = p ∧ st'.osRegions = st.osRegions := by
  unfold tryReuse at hreuse; cases hf : findSlab st.slabs p.slabId with | none => simp [hf] at hreuse | some s =>
    simp only [hf] at hreuse; split at hreuse <;> cases hreuse; exact ⟨hinv, rfl, rfl⟩
/-! ## 6. Counterexample Refutations (CE1–CE5), Trace Witnesses (`decide`), & Kernel Audit -/
theorem ce1_unaligned_mmap_rejected : ¬ (PAGE_SIZE ∣ 0x10000010) := by decide
theorem ce2_cyclic_freelist_rejected : ¬ ([0, 1, 0] : List Nat).Nodup := by decide
theorem ce3_overlapping_slabs_rejected : ¬ Disjoint (slabInterval 0x10000000 .sc64) (slabInterval 0x10000800 .sc64) := by
  unfold Disjoint slabInterval slabBytes slabPages PAGE_SIZE; decide
theorem ce4_missing_poison_causes_silent_uaf :
    let badAlloc : Allocator := ⟨1, 0x10001000, [⟨0, 0x10000000, .sc64, [0], [], [(0, ⟨1, LIVE_MAGIC⟩)]⟩], [⟨0x10000000, 4096⟩]⟩
    accessCheck badAlloc ⟨0, 0, slotAddr 0x10000000 .sc64 0⟩ = .ok 1 := by decide
theorem ce5_skipped_munmap_leaks_pages :
    let leaked : Allocator := ⟨1, 0x10001000, [], [⟨0x10000000, 4096⟩]⟩
    totalLiveBlocks leaked = 0 ∧ totalMappedBytes leaked = 4096 := by decide
def runWitness1 : Bool := (do
  let (st1, p1) ← alloc initAllocator 48; let (st2, p2) ← alloc st1 48; let st3 ← incRef st2 p2
  let (st4, p1') ← tryReuse st3 p1; let st5 ← decRef st4 p1'; let st6 ← decRef st5 p2; let st7 ← decRef st6 p2
  pure ((p1' == p1) && (accessCheck st5 p1 == AccessResult.uafDetected) && (decRef st5 p1 == none) &&
        (accessCheck st5 p2 == AccessResult.ok 2) && (totalMappedBytes st5 == 4096) && (accessCheck st6 p2 == AccessResult.ok 1) &&
        (accessCheck st7 p2 == AccessResult.unmappedDetected) && st7.slabs.isEmpty && st7.osRegions.isEmpty && (totalMappedBytes st7 == 0))).getD false
def runWitness2 : Bool := (do
  let (st1, p16) ← alloc initAllocator 16; let (st2, p512) ← alloc st1 500; let st3 ← decRef st2 p16; let st4 ← decRef st3 p512
  pure ((totalMappedBytes st2 == 12288) && (p16.addr % MIN_ALIGN == 0) && (p512.addr % MIN_ALIGN == 0) &&
        (p16.addr + 16 ≤ p512.addr || p512.addr + 512 ≤ p16.addr) && (totalMappedBytes st3 == 8192) &&
        (totalMappedBytes st4 == 0) && st4.osRegions.isEmpty)).getD false
theorem witness1_uaf_poison_and_exact_munmap : runWitness1 = true := by decide
theorem witness2_multiclass_nonoverlap_and_reclaim : runWitness2 = true := by decide
/-! ## 7. Zero-Trust Kernel Audit (`#guard_msgs in #print axioms`) -/
/-- info: 'LinuxMmapPerceusSlab.freelist_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms freelist_acyclic
/-- info: 'LinuxMmapPerceusSlab.global_page_alignment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms global_page_alignment
/-- info: 'LinuxMmapPerceusSlab.global_live_blocks_non_overlapping' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms global_live_blocks_non_overlapping
/-- info: 'LinuxMmapPerceusSlab.poison_uaf_detected_active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms poison_uaf_detected_active
/-- info: 'LinuxMmapPerceusSlab.exact_munmap_zero_leaks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exact_munmap_zero_leaks
/-- info: 'LinuxMmapPerceusSlab.alloc_preserves_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alloc_preserves_inv
/-- info: 'LinuxMmapPerceusSlab.incRef_preserves_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms incRef_preserves_inv
/-- info: 'LinuxMmapPerceusSlab.decRef_preserves_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decRef_preserves_inv
end LinuxMmapPerceusSlab
