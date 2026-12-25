/-!
# WASM32 Linear-Memory Perceus Slab Allocator Disjointness & OOM Fail-Closed Soundness
Formalizes the WASM32 linear-memory Perceus bump/slab allocator:
- 64 KiB (`65536`-byte) WASM32 linear memory pages up to the 4 GiB (`65536`-page) ceiling,
- 8-byte aligned Perceus slab header (`8` bytes) + aligned payload block geometry,
- `memory.grow` success (zero-initialized page extension) and failure (`-1` OOM fail-closed),
- free-list reuse, bump allocation, grow-on-demand allocation, Perceus RC drop, and
  bounds-checked payload writes.
Proves pairwise disjointness of all live and free allocations, alignment, strict confinement to
`[heapBase, memPages * 65536)`, byte-level non-interference across blocks and headers,
progress within page limits, drop+alloc slab reuse equivalence, monotonicity, and OOM
fail-closed preservation without corrupting existing slabs.
Pure Lean 4 core + `Init` only; zero-trust kernel-checked (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.Wasm32LinearSlabPerceusBoundsSound

-- ============================================================================
-- Section 1: WASM32 Linear Memory Constants, Alignment & Page Arithmetic
-- ============================================================================

def PAGE_SIZE : Nat := 65536
def WASM32_MAX_PAGES : Nat := 65536
def WASM32_MAX_BYTES : Nat := WASM32_MAX_PAGES * PAGE_SIZE
def SLAB_ALIGN : Nat := 8
def PERCEUS_HDR_SIZE : Nat := 8
def alignUp (n : Nat) : Nat := ((n + SLAB_ALIGN - 1) / SLAB_ALIGN) * SLAB_ALIGN
def pagesNeeded (bytes : Nat) : Nat := (bytes + PAGE_SIZE - 1) / PAGE_SIZE
def blockTotalSize (req : Nat) : Nat := PERCEUS_HDR_SIZE + alignUp (if req = 0 then 1 else req)
/-- Theorem 1: `alignUp` never shrinks its argument. -/
theorem alignUp_ge (n : Nat) : n ≤ alignUp n := by unfold alignUp SLAB_ALIGN; omega
/-- Theorem 2: `alignUp` always produces an 8-byte aligned value. -/
theorem alignUp_mod (n : Nat) : alignUp n % SLAB_ALIGN = 0 := by unfold alignUp SLAB_ALIGN; omega
/-- Theorem 3: `alignUp` is idempotent. -/
theorem alignUp_idempotent (n : Nat) : alignUp (alignUp n) = alignUp n := by
  unfold alignUp SLAB_ALIGN; omega
/-- Theorem 4: `alignUp` is monotone. -/
theorem alignUp_mono {n m : Nat} (h : n ≤ m) : alignUp n ≤ alignUp m := by
  unfold alignUp SLAB_ALIGN; omega
/-- Theorem 5: `alignUp` adds strictly less than `SLAB_ALIGN` bytes of padding. -/
theorem alignUp_tight (n : Nat) : alignUp n < n + SLAB_ALIGN := by unfold alignUp SLAB_ALIGN; omega
/-- Theorem 6: `pagesNeeded` is both sufficient and minimal for covering `bytes`. -/
theorem pagesNeeded_sufficient_and_minimal (bytes : Nat) :
    bytes ≤ pagesNeeded bytes * PAGE_SIZE ∧
    ∀ p, bytes ≤ p * PAGE_SIZE → pagesNeeded bytes ≤ p := by
  unfold pagesNeeded PAGE_SIZE
  exact ⟨by omega, fun p hp => by omega⟩
/-- Theorem 7: `blockTotalSize` is strictly larger than the header, covers `req`, and is aligned. -/
theorem blockTotalSize_props (req : Nat) :
    PERCEUS_HDR_SIZE < blockTotalSize req ∧
    PERCEUS_HDR_SIZE + req ≤ blockTotalSize req ∧
    blockTotalSize req % SLAB_ALIGN = 0 := by
  unfold blockTotalSize PERCEUS_HDR_SIZE alignUp SLAB_ALIGN
  split <;> omega

-- ============================================================================
-- Section 2: Slab Block Geometry, Disjointness & Linear Memory Bounds
-- ============================================================================

structure Block where
  id        : Nat
  base      : Nat
  totalSize : Nat
  rc        : Nat
  deriving Repr, DecidableEq
def Block.endAddr (b : Block) : Nat := b.base + b.totalSize
def Block.payloadAddr (b : Block) : Nat := b.base + PERCEUS_HDR_SIZE
def Block.payloadSize (b : Block) : Nat := b.totalSize - PERCEUS_HDR_SIZE
def Block.disjoint (a b : Block) : Prop := a.endAddr ≤ b.base ∨ b.endAddr ≤ a.base
def Block.contains (b : Block) (addr : Nat) : Prop := b.base ≤ addr ∧ addr < b.endAddr
def Block.containsHeader (b : Block) (addr : Nat) : Prop := b.base ≤ addr ∧ addr < b.payloadAddr
def Block.containsPayload (b : Block) (addr : Nat) : Prop := b.payloadAddr ≤ addr ∧ addr < b.endAddr
def Block.wf (heapBase bump : Nat) (b : Block) : Prop :=
  heapBase ≤ b.base ∧ b.endAddr ≤ bump ∧ PERCEUS_HDR_SIZE < b.totalSize ∧
  b.base % SLAB_ALIGN = 0 ∧ b.totalSize % SLAB_ALIGN = 0
def PairwiseDisjoint (bs : List Block) : Prop := List.Pairwise Block.disjoint bs
/-- Theorem 8: Block disjointness is symmetric. -/
theorem Block.disjoint_symm {a b : Block} (h : a.disjoint b) : b.disjoint a :=
  h.elim Or.inr Or.inl
/-- Theorem 9: Disjoint blocks share no byte address in WASM32 linear memory. -/
theorem Block.disjoint_no_shared_addr {a b : Block} {addr : Nat}
    (hdisj : a.disjoint b) (ha : a.contains addr) (hb : b.contains addr) : False := by
  unfold Block.disjoint Block.contains Block.endAddr at *; omega
/-- Theorem 10: A block's Perceus header and payload regions are strictly disjoint. -/
theorem Block.header_disjoint_payload (b : Block) (addr : Nat) :
    ¬ (b.containsHeader addr ∧ b.containsPayload addr) := by
  unfold Block.containsHeader Block.containsPayload Block.payloadAddr; omega
/-- Theorem 11: An 8-byte aligned block base yields an 8-byte aligned payload pointer. -/
theorem Block.payloadAddr_aligned {b : Block} (h : b.base % SLAB_ALIGN = 0) :
    b.payloadAddr % SLAB_ALIGN = 0 := by
  unfold Block.payloadAddr PERCEUS_HDR_SIZE SLAB_ALIGN at *; omega
/-- Theorem 12: Any well-formed block under `bump ≤ memPages * PAGE_SIZE` lies strictly
    within `[heapBase, memPages * 65536)`. -/
theorem Block.wf_within_mem {heapBase bump memPages : Nat} {b : Block}
    (hwf : b.wf heapBase bump) (hbump : bump ≤ memPages * PAGE_SIZE) :
    heapBase ≤ b.base ∧ b.endAddr ≤ memPages * PAGE_SIZE :=
  ⟨hwf.1, Nat.le_trans hwf.2.1 hbump⟩
/-- Theorem 13: Block well-formedness is preserved as the bump frontier grows monotonically. -/
theorem Block.wf_mono_bump {heapBase bump₁ bump₂ : Nat} {b : Block}
    (hwf : b.wf heapBase bump₁) (hle : bump₁ ≤ bump₂) : b.wf heapBase bump₂ :=
  ⟨hwf.1, Nat.le_trans hwf.2.1 hle, hwf.2.2⟩

-- ============================================================================
-- Section 3: Linear Memory, Allocator State, Invariant & `memory.grow`
-- ============================================================================

abbrev LinearMem := Nat → UInt8
def zeroRange (mem : LinearMem) (lo hi : Nat) : LinearMem :=
  fun addr => if lo ≤ addr ∧ addr < hi then 0 else mem addr
def writeByte (mem : LinearMem) (target : Nat) (val : UInt8) : LinearMem :=
  fun addr => if addr = target then val else mem addr
structure SlabState where
  heapBase : Nat
  bump     : Nat
  memPages : Nat
  maxPages : Nat
  nextId   : Nat
  live     : List Block
  freeList : List Block
  mem      : LinearMem
structure SlabInv (s : SlabState) : Prop where
  heapBase_aligned : s.heapBase % SLAB_ALIGN = 0
  bump_aligned     : s.bump % SLAB_ALIGN = 0
  heapBase_le_bump : s.heapBase ≤ s.bump
  bump_le_mem      : s.bump ≤ s.memPages * PAGE_SIZE
  pages_le_max     : s.memPages ≤ s.maxPages
  max_le_wasm32    : s.maxPages ≤ WASM32_MAX_PAGES
  live_wf          : ∀ b ∈ s.live, b.wf s.heapBase s.bump ∧ b.rc ≥ 1 ∧ b.id < s.nextId
  free_wf          : ∀ b ∈ s.freeList, b.wf s.heapBase s.bump ∧ b.rc = 0 ∧ b.id < s.nextId
  live_disjoint    : PairwiseDisjoint s.live
  free_disjoint    : PairwiseDisjoint s.freeList
  live_free_disj   : ∀ a ∈ s.live, ∀ b ∈ s.freeList, a.disjoint b
  live_ids_unique  : List.Pairwise (fun a b => a.id ≠ b.id) s.live
def initState (heapBase initPages maxPages : Nat) : SlabState :=
  { heapBase := heapBase, bump := heapBase, memPages := initPages, maxPages := maxPages
    nextId := 0, live := [], freeList := [], mem := fun _ => 0 }
/-- WASM32 `memory.grow delta`: returns `(Int.ofNat oldPages, s')` with zero-initialized new
    pages on success, or `(-1, s)` leaving the entire state untouched on host OOM / overflow. -/
def memGrow (s : SlabState) (delta : Nat) (hostOom : Bool) : Int × SlabState :=
  if hostOom || !(decide (s.memPages + delta ≤ s.maxPages)) then
    (-1, s)
  else
    let oldBytes := s.memPages * PAGE_SIZE
    let newBytes := (s.memPages + delta) * PAGE_SIZE
    (Int.ofNat s.memPages,
      { s with memPages := s.memPages + delta, mem := zeroRange s.mem oldBytes newBytes })
/-- Theorem 14: `initState` satisfies `SlabInv` under valid initial geometry. -/
theorem initState_wf {heapBase initPages maxPages : Nat}
    (hal : heapBase % SLAB_ALIGN = 0) (hbounds : heapBase ≤ initPages * PAGE_SIZE)
    (hpages : initPages ≤ maxPages) (hmax : maxPages ≤ WASM32_MAX_PAGES) :
    SlabInv (initState heapBase initPages maxPages) :=
  { heapBase_aligned := hal, bump_aligned := hal, heapBase_le_bump := Nat.le_refl _
    bump_le_mem := hbounds, pages_le_max := hpages, max_le_wasm32 := hmax
    live_wf := (fun _ h => by cases h), free_wf := (fun _ h => by cases h)
    live_disjoint := List.Pairwise.nil, free_disjoint := List.Pairwise.nil
    live_free_disj := (fun _ h => by cases h), live_ids_unique := List.Pairwise.nil }
/-- Theorem 15: Host OOM forces `memory.grow` to return `-1` and leave state unchanged. -/
theorem memGrow_fail_on_host_oom (s : SlabState) (delta : Nat) :
    memGrow s delta true = (-1, s) := by simp [memGrow]
/-- Theorem 16: Exceeding `maxPages` forces `memory.grow` to return `-1` and leave state unchanged. -/
theorem memGrow_fail_on_limit_exceeded (s : SlabState) (delta : Nat) (hostOom : Bool)
    (h : s.maxPages < s.memPages + delta) : memGrow s delta hostOom = (-1, s) := by
  have hnot : ¬ (s.memPages + delta ≤ s.maxPages) := by omega
  simp [memGrow, hnot]
/-- Theorem 17: Whenever `memory.grow` returns `-1`, the allocator state is identically preserved. -/
theorem memGrow_fail_preserves_all (s : SlabState) (delta : Nat) (hostOom : Bool)
    (hfail : (memGrow s delta hostOom).1 = -1) : (memGrow s delta hostOom).2 = s := by
  unfold memGrow at hfail ⊢
  by_cases hc : (hostOom || !decide (s.memPages + delta ≤ s.maxPages)) = true
  · simp [hc]
  · simp [hc] at hfail
/-- Theorem 18: `memory.grow` never modifies any existing byte below `s.memPages * PAGE_SIZE`. -/
theorem memGrow_preserves_existing_bytes (s : SlabState) (delta : Nat) (hostOom : Bool)
    (addr : Nat) (haddr : addr < s.memPages * PAGE_SIZE) :
    (memGrow s delta hostOom).2.mem addr = s.mem addr := by
  unfold memGrow
  split
  · rfl
  · simp only [zeroRange]
    have hnot : ¬ (s.memPages * PAGE_SIZE ≤ addr ∧ addr < (s.memPages + delta) * PAGE_SIZE) := by omega
    simp [hnot]
/-- Theorem 19: Successful `memory.grow` zero-initializes every byte in the newly added pages. -/
theorem memGrow_ok_zeroes_new_pages (s : SlabState) (delta : Nat) (hostOom : Bool) (addr : Nat)
    (hok : (memGrow s delta hostOom).1 ≠ -1)
    (hlo : s.memPages * PAGE_SIZE ≤ addr) (hhi : addr < (s.memPages + delta) * PAGE_SIZE) :
    (memGrow s delta hostOom).2.mem addr = 0 := by
  unfold memGrow at hok ⊢
  by_cases hc : (hostOom || !decide (s.memPages + delta ≤ s.maxPages)) = true
  · simp [hc] at hok
  · simp [hc, zeroRange, hlo, hhi]
/-- Theorem 20: `memory.grow` always preserves `SlabInv` (both on success and on `-1` failure). -/
theorem memGrow_preserves_inv {s : SlabState} (hinv : SlabInv s) (delta : Nat) (hostOom : Bool) :
    SlabInv (memGrow s delta hostOom).2 := by
  unfold memGrow
  split
  · exact hinv
  · rename_i hcond
    have hle : s.memPages + delta ≤ s.maxPages := by cases hostOom <;> simp_all
    have hbytes : s.memPages * PAGE_SIZE ≤ (s.memPages + delta) * PAGE_SIZE :=
      Nat.mul_le_mul_right PAGE_SIZE (Nat.le_add_right s.memPages delta)
    exact { hinv with bump_le_mem := Nat.le_trans hinv.bump_le_mem hbytes, pages_le_max := hle }

-- ============================================================================
-- Section 4: Slab Allocation (Free-List Reuse, Bump, Grow & OOM Fail-Closed)
-- ============================================================================

def takeFreeBlock (need : Nat) : List Block → Option (Block × List Block)
  | [] => none
  | b :: rest =>
    if need ≤ b.totalSize then some (b, rest)
    else match takeFreeBlock need rest with
      | none => none
      | some (found, rest') => some (found, b :: rest')
inductive AllocOutcome where
  | ok (blk : Block) (state : SlabState)
  | oom (growRet : Int) (state : SlabState)
def AllocOutcome.state : AllocOutcome → SlabState
  | .ok _ s  => s
  | .oom _ s => s
def slabAlloc (s : SlabState) (reqBytes : Nat) (hostOom : Bool) : AllocOutcome :=
  let need := blockTotalSize reqBytes
  match takeFreeBlock need s.freeList with
  | some (fb, rest) =>
    let blk : Block := { fb with id := s.nextId, rc := 1 }
    .ok blk { s with nextId := s.nextId + 1, live := blk :: s.live, freeList := rest }
  | none =>
    let endA := s.bump + need
    if endA ≤ s.memPages * PAGE_SIZE then
      let blk : Block := { id := s.nextId, base := s.bump, totalSize := need, rc := 1 }
      .ok blk { s with bump := endA, nextId := s.nextId + 1, live := blk :: s.live }
    else
      let delta := pagesNeeded endA - s.memPages
      let res := memGrow s delta hostOom
      if res.1 = -1 then
        .oom (-1) s
      else
        let s1 := res.2
        let blk : Block := { id := s1.nextId, base := s1.bump, totalSize := need, rc := 1 }
        .ok blk { s1 with bump := s1.bump + need, nextId := s1.nextId + 1, live := blk :: s1.live }
private theorem takeFreeBlock_spec {need : Nat} {fl : List Block} {fb : Block} {rest : List Block}
    (htake : takeFreeBlock need fl = some (fb, rest)) :
    fb ∈ fl ∧ need ≤ fb.totalSize ∧ (∀ x ∈ rest, x ∈ fl) ∧
    (PairwiseDisjoint fl → PairwiseDisjoint rest ∧ ∀ x ∈ rest, fb.disjoint x) := by
  induction fl generalizing rest with
  | nil => simp [takeFreeBlock] at htake
  | cons b bs ih =>
    simp only [takeFreeBlock] at htake
    split at htake
    · rename_i hle
      injection htake with hpair; cases hpair
      refine ⟨List.Mem.head _, hle, fun _ hx => List.Mem.tail _ hx, fun hpw => ?_⟩
      rw [PairwiseDisjoint, List.pairwise_cons] at hpw; exact ⟨hpw.2, hpw.1⟩
    · cases hrec : takeFreeBlock need bs with
      | none => simp [hrec] at htake
      | some p =>
        rcases p with ⟨found, rest'⟩; simp [hrec] at htake; rcases htake with ⟨rfl, rfl⟩
        rcases ih hrec with ⟨hmem, hsz, hsub, hpw_fn⟩
        refine ⟨List.Mem.tail _ hmem, hsz, ?_, ?_⟩
        · intro x hx; cases hx with | head => exact List.Mem.head _ | tail _ hx' => exact List.Mem.tail _ (hsub x hx')
        · intro hpw; rw [PairwiseDisjoint, List.pairwise_cons] at hpw
          rcases hpw_fn hpw.2 with ⟨hpw_rest', hdisj_rest'⟩
          refine ⟨by rw [PairwiseDisjoint, List.pairwise_cons]; exact ⟨fun x hx => hpw.1 x (hsub x hx), hpw_rest'⟩, ?_⟩
          intro x hx; cases hx with | head => exact Block.disjoint_symm (hpw.1 found hmem) | tail _ hx' => exact hdisj_rest' x hx'
private theorem takeFreeBlock_exists {need : Nat} {fl : List Block}
    (hex : ∃ b ∈ fl, need ≤ b.totalSize) : ∃ fb rest, takeFreeBlock need fl = some (fb, rest) := by
  induction fl with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons b bs ih =>
    simp only [takeFreeBlock]
    by_cases hle : need ≤ b.totalSize
    · exact ⟨b, bs, by simp [hle]⟩
    · have hex' : ∃ x ∈ bs, need ≤ x.totalSize := by
        rcases hex with ⟨x, hx, hsz⟩
        cases hx with | head => exact absurd hsz hle | tail _ hx' => exact ⟨x, hx', hsz⟩
      rcases ih hex' with ⟨fb, rest', hrec⟩; exact ⟨fb, b :: rest', by simp [hle, hrec]⟩
private theorem bumpAlloc_preserves_inv {s : SlabState} {reqBytes : Nat} (hinv : SlabInv s)
    (hfit : s.bump + blockTotalSize reqBytes ≤ s.memPages * PAGE_SIZE) :
    let need := blockTotalSize reqBytes
    let blk : Block := { id := s.nextId, base := s.bump, totalSize := need, rc := 1 }
    SlabInv { s with bump := s.bump + need, nextId := s.nextId + 1, live := blk :: s.live } := by
  intro need blk
  have hprops := blockTotalSize_props reqBytes
  have hbump_le : s.bump ≤ s.bump + need := Nat.le_add_right _ _
  have hbump_al' : (s.bump + need) % SLAB_ALIGN = 0 := by
    have h1 := hinv.bump_aligned; have h2 := hprops.2.2; unfold SLAB_ALIGN at *; omega
  have hblk_wf : blk.wf s.heapBase (s.bump + need) :=
    ⟨hinv.heapBase_le_bump, Nat.le_refl _, hprops.1, hinv.bump_aligned, hprops.2.2⟩
  refine
    { hinv with
      bump_aligned := hbump_al', heapBase_le_bump := Nat.le_trans hinv.heapBase_le_bump hbump_le
      bump_le_mem := hfit, live_wf := ?_, free_wf := ?_, live_disjoint := ?_
      live_free_disj := ?_, live_ids_unique := ?_ }
  · intro b hb; cases hb with
    | head => exact ⟨hblk_wf, Nat.le_refl 1, Nat.lt_succ_self _⟩
    | tail _ hb' =>
      rcases hinv.live_wf b hb' with ⟨hwf, hrc, hid⟩
      exact ⟨Block.wf_mono_bump hwf hbump_le, hrc, Nat.lt_succ_of_lt hid⟩
  · intro b hb; rcases hinv.free_wf b hb with ⟨hwf, hrc, hid⟩
    exact ⟨Block.wf_mono_bump hwf hbump_le, hrc, Nat.lt_succ_of_lt hid⟩
  · rw [PairwiseDisjoint, List.pairwise_cons]
    exact ⟨fun x hx => Or.inr (hinv.live_wf x hx).1.2.1, hinv.live_disjoint⟩
  · intro a ha b hb; cases ha with
    | head => exact Or.inr (hinv.free_wf b hb).1.2.1
    | tail _ ha' => exact hinv.live_free_disj a ha' b hb
  · rw [List.pairwise_cons]
    refine ⟨fun x hx => ?_, hinv.live_ids_unique⟩
    have hid := (hinv.live_wf x hx).2.2; show s.nextId ≠ x.id; omega
/-- Theorem 21: Any OOM outcome of `slabAlloc` returns `-1` and leaves the allocator state
    identically unchanged (fail-closed). -/
theorem slabAlloc_oom_fail_closed (s : SlabState) (req : Nat) (hostOom : Bool)
    (r : Int) (s' : SlabState) (hoom : slabAlloc s req hostOom = .oom r s') :
    r = -1 ∧ s' = s := by
  unfold slabAlloc at hoom
  cases htake : takeFreeBlock (blockTotalSize req) s.freeList with
  | some p => simp [htake] at hoom
  | none =>
    simp only [htake] at hoom
    split at hoom
    · cases hoom
    · split at hoom
      · cases hoom; exact ⟨rfl, rfl⟩
      · cases hoom
/-- Theorem 22: `slabAlloc` preserves `SlabInv` across all four execution paths
    (free-list reuse, in-page bump, `memory.grow` + bump, and OOM fail-closed). -/
theorem slabAlloc_preserves_inv {s : SlabState} (hinv : SlabInv s)
    (req : Nat) (hostOom : Bool) : SlabInv (slabAlloc s req hostOom).state := by
  unfold slabAlloc
  cases htake : takeFreeBlock (blockTotalSize req) s.freeList with
  | some p =>
    rcases p with ⟨fb, rest⟩
    simp only [htake, AllocOutcome.state]
    rcases takeFreeBlock_spec htake with ⟨hfb_mem, _, hrest_sub, hpw_fn⟩
    rcases hpw_fn hinv.free_disjoint with ⟨hrest_pw, hfb_disj_rest⟩
    rcases hinv.free_wf fb hfb_mem with ⟨hfb_wf, _, _⟩
    refine
      { hinv with
        live_wf := ?_, free_wf := ?_, live_disjoint := ?_, free_disjoint := hrest_pw
        live_free_disj := ?_, live_ids_unique := ?_ }
    · intro b hb; cases hb with
      | head => exact ⟨hfb_wf, Nat.le_refl 1, Nat.lt_succ_self _⟩
      | tail _ hb' =>
        rcases hinv.live_wf b hb' with ⟨hwf, hrc, hid⟩; exact ⟨hwf, hrc, Nat.lt_succ_of_lt hid⟩
    · intro b hb
      rcases hinv.free_wf b (hrest_sub b hb) with ⟨hwf, hrc, hid⟩; exact ⟨hwf, hrc, Nat.lt_succ_of_lt hid⟩
    · rw [PairwiseDisjoint, List.pairwise_cons]
      exact ⟨fun x hx => Block.disjoint_symm (hinv.live_free_disj x hx fb hfb_mem), hinv.live_disjoint⟩
    · intro a ha b hb; cases ha with
      | head => exact hfb_disj_rest b hb
      | tail _ ha' => exact hinv.live_free_disj a ha' b (hrest_sub b hb)
    · rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, hinv.live_ids_unique⟩
      have hid := (hinv.live_wf x hx).2.2; show s.nextId ≠ x.id; omega
  | none =>
    simp only [htake]
    by_cases hfit : s.bump + blockTotalSize req ≤ s.memPages * PAGE_SIZE
    · simp only [hfit, ↓reduceIte, AllocOutcome.state]; exact bumpAlloc_preserves_inv hinv hfit
    · simp only [hfit, ↓reduceIte]
      by_cases hfail : (memGrow s (pagesNeeded (s.bump + blockTotalSize req) - s.memPages) hostOom).1 = -1
      · simp only [hfail, ↓reduceIte, AllocOutcome.state]; exact hinv
      · simp only [hfail, ↓reduceIte, AllocOutcome.state]
        have hinv1 := memGrow_preserves_inv hinv (pagesNeeded (s.bump + blockTotalSize req) - s.memPages) hostOom
        have hfit1 : (memGrow s (pagesNeeded (s.bump + blockTotalSize req) - s.memPages) hostOom).2.bump +
            blockTotalSize req ≤
            (memGrow s (pagesNeeded (s.bump + blockTotalSize req) - s.memPages) hostOom).2.memPages * PAGE_SIZE := by
          unfold memGrow at hfail ⊢
          by_cases hc : (hostOom || !decide (s.memPages + (pagesNeeded (s.bump + blockTotalSize req) - s.memPages) ≤ s.maxPages)) = true
          · simp [hc] at hfail
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            have hsuf := (pagesNeeded_sufficient_and_minimal (s.bump + blockTotalSize req)).1
            have hlt : s.memPages < pagesNeeded (s.bump + blockTotalSize req) := by
              cases Nat.lt_or_ge s.memPages (pagesNeeded (s.bump + blockTotalSize req)) with
              | inl h => exact h
              | inr hge => have hmul := Nat.mul_le_mul_right PAGE_SIZE hge; omega
            have hadd : s.memPages + (pagesNeeded (s.bump + blockTotalSize req) - s.memPages) =
                pagesNeeded (s.bump + blockTotalSize req) := by omega
            rw [hadd]; exact hsuf
        exact bumpAlloc_preserves_inv hinv1 hfit1
/-- Theorem 23: Every block returned by a successful `slabAlloc` is live, aligned, covers the
    requested payload + header, and lies strictly within `[heapBase, memPages * 65536)`. -/
theorem slabAlloc_ok_returned_block_valid {s s' : SlabState} {req : Nat} {hostOom : Bool}
    {blk : Block} (hinv : SlabInv s) (hok : slabAlloc s req hostOom = .ok blk s') :
    blk ∈ s'.live ∧ blk.wf s'.heapBase s'.bump ∧ blk.endAddr ≤ s'.memPages * PAGE_SIZE ∧
    blk.payloadAddr % SLAB_ALIGN = 0 ∧ PERCEUS_HDR_SIZE + req ≤ blk.totalSize := by
  have hinv' : SlabInv s' := by have h := slabAlloc_preserves_inv hinv req hostOom; rw [hok] at h; exact h
  have hprops := blockTotalSize_props req
  have hmem_sz : blk ∈ s'.live ∧ blockTotalSize req ≤ blk.totalSize := by
    unfold slabAlloc at hok
    cases htake : takeFreeBlock (blockTotalSize req) s.freeList with
    | some p =>
      rcases p with ⟨fb, rest⟩; simp [htake] at hok; rcases hok with ⟨rfl, rfl⟩
      exact ⟨List.Mem.head _, (takeFreeBlock_spec htake).2.1⟩
    | none =>
      simp only [htake] at hok
      split at hok
      · injection hok with h1 h2; subst h1; subst h2; exact ⟨List.Mem.head _, Nat.le_refl _⟩
      · split at hok
        · cases hok
        · injection hok with h1 h2; subst h1; subst h2; exact ⟨List.Mem.head _, Nat.le_refl _⟩
  rcases hinv'.live_wf blk hmem_sz.1 with ⟨hwf, _, _⟩
  exact ⟨hmem_sz.1, hwf, (Block.wf_within_mem hwf hinv'.bump_le_mem).2,
    Block.payloadAddr_aligned hwf.2.2.2.1, Nat.le_trans hprops.2.1 hmem_sz.2⟩
/-- Theorem 24: Any newly allocated block is pairwise disjoint from every previously live block. -/
theorem slabAlloc_ok_disjoint_from_existing {s s' : SlabState} {req : Nat} {hostOom : Bool}
    {blk : Block} (hinv : SlabInv s) (hok : slabAlloc s req hostOom = .ok blk s') :
    ∀ b ∈ s.live, blk.disjoint b := by
  have hinv' : SlabInv s' := by have h := slabAlloc_preserves_inv hinv req hostOom; rw [hok] at h; exact h
  have hcons : s'.live = blk :: s.live := by
    unfold slabAlloc at hok
    cases htake : takeFreeBlock (blockTotalSize req) s.freeList with
    | some p => rcases p with ⟨fb, rest⟩; simp [htake] at hok; rcases hok with ⟨rfl, rfl⟩; rfl
    | none =>
      simp only [htake] at hok
      split at hok
      · injection hok with h1 h2; subst h1; subst h2; rfl
      · split at hok
        · cases hok
        · injection hok with h1 h2; subst h1; subst h2; unfold memGrow; split <;> rfl
  have hpw := hinv'.live_disjoint
  rw [hcons, PairwiseDisjoint, List.pairwise_cons] at hpw; exact hpw.1
/-- Theorem 25 (Progress — Free-List Fast Path): When a fitting slab exists in `freeList`,
    `slabAlloc` succeeds even under `hostOom = true`, without advancing `bump` or `memPages`. -/
theorem slabAlloc_progress_freelist (s : SlabState) (req : Nat) (hostOom : Bool)
    (hex : ∃ b ∈ s.freeList, blockTotalSize req ≤ b.totalSize) :
    ∃ blk s', slabAlloc s req hostOom = .ok blk s' ∧ s'.memPages = s.memPages ∧ s'.bump = s.bump := by
  rcases takeFreeBlock_exists hex with ⟨fb, rest, htake⟩
  exact ⟨{ fb with id := s.nextId, rc := 1 },
    { s with nextId := s.nextId + 1, live := { fb with id := s.nextId, rc := 1 } :: s.live, freeList := rest },
    by simp [slabAlloc, htake], rfl, rfl⟩
/-- Theorem 26 (Progress — Bounded Capacity): When `hostOom = false` and
    `s.bump + blockTotalSize req ≤ s.maxPages * PAGE_SIZE`, `slabAlloc` always succeeds. -/
theorem slabAlloc_progress_within_maxPages {s : SlabState} (_hinv : SlabInv s) (req : Nat)
    (hcap : s.bump + blockTotalSize req ≤ s.maxPages * PAGE_SIZE) :
    ∃ blk s', slabAlloc s req false = .ok blk s' := by
  unfold slabAlloc
  cases htake : takeFreeBlock (blockTotalSize req) s.freeList with
  | some p => rcases p with ⟨fb, rest⟩; simp only [htake]; exact ⟨_, _, rfl⟩
  | none =>
    simp only [htake]
    by_cases hfit : s.bump + blockTotalSize req ≤ s.memPages * PAGE_SIZE
    · simp only [hfit, ↓reduceIte]; exact ⟨_, _, rfl⟩
    · simp only [hfit, ↓reduceIte]
      have hmin := (pagesNeeded_sufficient_and_minimal (s.bump + blockTotalSize req)).2 s.maxPages hcap
      have hlt : s.memPages ≤ pagesNeeded (s.bump + blockTotalSize req) := by
        cases Nat.lt_or_ge (pagesNeeded (s.bump + blockTotalSize req)) s.memPages with
        | inr h => exact h
        | inl hlt' =>
          have hsuf := (pagesNeeded_sufficient_and_minimal (s.bump + blockTotalSize req)).1
          have hmul := Nat.mul_le_mul_right PAGE_SIZE (Nat.le_of_lt hlt'); omega
      have hpages_le : s.memPages + (pagesNeeded (s.bump + blockTotalSize req) - s.memPages) ≤ s.maxPages := by
        omega
      have hgrow_ne : (memGrow s (pagesNeeded (s.bump + blockTotalSize req) - s.memPages) false).1 ≠ -1 := by
        unfold memGrow; simp [hpages_le]
      simp only [hgrow_ne, ↓reduceIte]; exact ⟨_, _, rfl⟩
/-- Theorem 27 (OOM Fail-Closed Non-Corruption): When `slabAlloc` fails with OOM (`-1`),
    all live slabs, free slabs, linear memory contents, page counts, and `SlabInv` are untouched. -/
theorem slabAlloc_oom_preserves_existing_slabs {s s' : SlabState} {req : Nat} {hostOom : Bool}
    {r : Int} (hinv : SlabInv s) (hoom : slabAlloc s req hostOom = .oom r s') :
    r = -1 ∧ s'.live = s.live ∧ s'.freeList = s.freeList ∧
    s'.mem = s.mem ∧ s'.memPages = s.memPages ∧ SlabInv s' := by
  rcases slabAlloc_oom_fail_closed s req hostOom r s' hoom with ⟨hr, hs'⟩
  subst hs'; exact ⟨hr, rfl, rfl, rfl, rfl, hinv⟩

-- ============================================================================
-- Section 5: Perceus Drop, Slab Reuse Equivalence & Byte-Level Non-Interference
-- ============================================================================

def dropInList (id : Nat) : List Block → List Block × Option Block
  | [] => ([], none)
  | b :: bs =>
    if b.id = id then
      if b.rc ≤ 1 then (bs, some { b with rc := 0 }) else ({ b with rc := b.rc - 1 } :: bs, none)
    else
      let (bs', freed) := dropInList id bs
      (b :: bs', freed)
def perceusDrop (s : SlabState) (id : Nat) : SlabState :=
  match dropInList id s.live with
  | (live', none)      => { s with live := live' }
  | (live', some fblk) => { s with live := live', freeList := fblk :: s.freeList }
def findLive (id : Nat) : List Block → Option Block
  | [] => none
  | b :: bs => if b.id = id then some b else findLive id bs
/-- Bounds-checked payload byte write; fails closed (`none`) on missing ID or OOB offset. -/
def writePayloadByte (s : SlabState) (id offset : Nat) (val : UInt8) : Option SlabState :=
  match findLive id s.live with
  | none => none
  | some b =>
    if offset < b.payloadSize then
      some { s with mem := writeByte s.mem (b.payloadAddr + offset) val }
    else none
private theorem findLive_spec {id : Nat} {bs : List Block} {b : Block}
    (hf : findLive id bs = some b) : b ∈ bs ∧ b.id = id := by
  induction bs with
  | nil => simp [findLive] at hf
  | cons x xs ih =>
    simp only [findLive] at hf
    split at hf
    · injection hf with h; subst h; exact ⟨List.Mem.head _, ‹_›⟩
    · rcases ih hf with ⟨hm, hid⟩; exact ⟨List.Mem.tail _ hm, hid⟩
private theorem dropInList_spec (id : Nat) (bs : List Block) :
    let (bs', freed) := dropInList id bs
    (∀ b ∈ bs', ∃ orig ∈ bs,
      b.id = orig.id ∧ b.base = orig.base ∧ b.totalSize = orig.totalSize ∧
      (orig.rc ≥ 1 → b.rc ≥ 1)) ∧
    (∀ f, freed = some f → ∃ orig ∈ bs,
      f.id = orig.id ∧ f.base = orig.base ∧ f.totalSize = orig.totalSize ∧ f.rc = 0) ∧
    (PairwiseDisjoint bs → PairwiseDisjoint bs' ∧
      ∀ f, freed = some f → ∀ x ∈ bs', x.disjoint f) ∧
    (List.Pairwise (fun a b => a.id ≠ b.id) bs →
      List.Pairwise (fun a b => a.id ≠ b.id) bs') := by
  induction bs with
  | nil =>
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h),
      fun _ => ⟨List.Pairwise.nil, (fun _ h => by cases h)⟩, fun _ => List.Pairwise.nil⟩
  | cons x xs ih =>
    rcases ih with ⟨hmem, hfreed, hpw_disj, hpw_id⟩
    simp only [dropInList]
    split
    · split
      · refine ⟨fun b hb => ⟨b, List.Mem.tail _ hb, rfl, rfl, rfl, fun h => h⟩, ?_, ?_, ?_⟩
        · intro f hf; injection hf with h; subst h; exact ⟨x, List.Mem.head _, rfl, rfl, rfl, rfl⟩
        · intro hpw; rw [PairwiseDisjoint, List.pairwise_cons] at hpw
          refine ⟨hpw.2, fun f hf y hy => ?_⟩
          injection hf with h; subst h; exact Block.disjoint_symm (hpw.1 y hy)
        · intro hpw; rw [List.pairwise_cons] at hpw; exact hpw.2
      · rename_i hgt
        refine ⟨?_, (fun _ h => by cases h), ?_, ?_⟩
        · intro b hb; cases hb with
          | head => exact ⟨x, List.Mem.head _, rfl, rfl, rfl, fun _ => by show x.rc - 1 ≥ 1; omega⟩
          | tail _ hb' => exact ⟨b, List.Mem.tail _ hb', rfl, rfl, rfl, fun h => h⟩
        · intro hpw; rw [PairwiseDisjoint, List.pairwise_cons] at hpw
          exact ⟨by rw [PairwiseDisjoint, List.pairwise_cons]; exact ⟨hpw.1, hpw.2⟩,
            fun _ h => by cases h⟩
        · intro hpw; rw [List.pairwise_cons] at hpw ⊢; exact ⟨hpw.1, hpw.2⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro b hb; cases hb with
        | head => exact ⟨x, List.Mem.head _, rfl, rfl, rfl, fun h => h⟩
        | tail _ hb' =>
          rcases hmem b hb' with ⟨orig, horig, hid, hbase, hsz, hrc⟩
          exact ⟨orig, List.Mem.tail _ horig, hid, hbase, hsz, hrc⟩
      · intro f hf
        rcases hfreed f hf with ⟨orig, horig, hid, hbase, hsz, hrc⟩
        exact ⟨orig, List.Mem.tail _ horig, hid, hbase, hsz, hrc⟩
      · intro hpw; rw [PairwiseDisjoint, List.pairwise_cons] at hpw
        rcases hpw_disj hpw.2 with ⟨hpw_xs', hf_disj⟩
        refine ⟨?_, ?_⟩
        · rw [PairwiseDisjoint, List.pairwise_cons]
          refine ⟨fun y hy => ?_, hpw_xs'⟩
          rcases hmem y hy with ⟨orig, horig, _, hbase, hsz, _⟩
          have hd := hpw.1 orig horig; unfold Block.disjoint Block.endAddr at hd ⊢; omega
        · intro f hf y hy; cases hy with
          | head =>
            rcases hfreed f hf with ⟨orig, horig, _, hbase, hsz, _⟩
            have hd := hpw.1 orig horig; unfold Block.disjoint Block.endAddr at hd ⊢; omega
          | tail _ hy' => exact hf_disj f hf y hy'
      · intro hpw; rw [List.pairwise_cons] at hpw ⊢
        refine ⟨fun y hy => ?_, hpw_id hpw.2⟩
        rcases hmem y hy with ⟨orig, horig, hid, _, _, _⟩
        rw [hid]; exact hpw.1 orig horig
/-- Theorem 28: `perceusDrop` preserves `SlabInv` (decrement-in-place or push to `freeList`). -/
theorem perceusDrop_preserves_inv {s : SlabState} (hinv : SlabInv s) (id : Nat) :
    SlabInv (perceusDrop s id) := by
  have hspec := dropInList_spec id s.live
  unfold perceusDrop
  cases hdrop : dropInList id s.live with
  | mk live' freed =>
    rw [hdrop] at hspec
    rcases hspec with ⟨hmem, hfreed, hpw_disj, hpw_id⟩
    rcases hpw_disj hinv.live_disjoint with ⟨hlive'_pw, hlive'_f_disj⟩
    have hlive'_wf : ∀ b ∈ live', b.wf s.heapBase s.bump ∧ b.rc ≥ 1 ∧ b.id < s.nextId := by
      intro b hb
      rcases hmem b hb with ⟨orig, horig, hid, hbase, hsz, hrc⟩
      rcases hinv.live_wf orig horig with ⟨⟨h1, h2, h3, h4, h5⟩, horig_rc, horig_id⟩
      exact ⟨⟨by rw [hbase]; exact h1, by unfold Block.endAddr at h2 ⊢; rw [hbase, hsz]; exact h2,
        by rw [hsz]; exact h3, by rw [hbase]; exact h4, by rw [hsz]; exact h5⟩,
        hrc horig_rc, by rw [hid]; exact horig_id⟩
    have hlive'_free_disj : ∀ a ∈ live', ∀ b ∈ s.freeList, a.disjoint b := by
      intro a ha b hb
      rcases hmem a ha with ⟨orig, horig, _, hbase, hsz, _⟩
      have hd := hinv.live_free_disj orig horig b hb; unfold Block.disjoint Block.endAddr at hd ⊢; omega
    cases freed with
    | none =>
      exact
        { hinv with
          live_wf := hlive'_wf, live_disjoint := hlive'_pw
          live_free_disj := hlive'_free_disj, live_ids_unique := hpw_id hinv.live_ids_unique }
    | some fblk =>
      rcases hfreed fblk rfl with ⟨orig, horig, hid, hbase, hsz, hfrc⟩
      rcases hinv.live_wf orig horig with ⟨⟨h1, h2, h3, h4, h5⟩, _, horig_id⟩
      refine
        { hinv with
          live_wf := hlive'_wf, free_wf := ?_, live_disjoint := hlive'_pw
          free_disjoint := ?_, live_free_disj := ?_, live_ids_unique := hpw_id hinv.live_ids_unique }
      · intro b hb; cases hb with
        | head =>
          exact ⟨⟨by rw [hbase]; exact h1, by unfold Block.endAddr at h2 ⊢; rw [hbase, hsz]; exact h2,
            by rw [hsz]; exact h3, by rw [hbase]; exact h4, by rw [hsz]; exact h5⟩,
            hfrc, by rw [hid]; exact horig_id⟩
        | tail _ hb' => exact hinv.free_wf b hb'
      · rw [PairwiseDisjoint, List.pairwise_cons]
        refine ⟨fun y hy => ?_, hinv.free_disjoint⟩
        have hd := hinv.live_free_disj orig horig y hy; unfold Block.disjoint Block.endAddr at hd ⊢; omega
      · intro a ha b hb; cases hb with
        | head => exact hlive'_f_disj fblk rfl a ha
        | tail _ hb' => exact hlive'_free_disj a ha b hb'
/-- Theorem 29 (Equivalence of Drop+Alloc Slab Reuse): Dropping a uniquely owned (`rc = 1`)
    block `b` and immediately allocating `req` with `blockTotalSize req ≤ b.totalSize`
    reuses `b`'s exact `(base, totalSize)` slab footprint with zero page growth or bump advance. -/
theorem drop_then_alloc_reuses_exact_slab (s : SlabState) (id req : Nat) (hostOom : Bool)
    (live' : List Block) (fblk : Block)
    (hdrop : dropInList id s.live = (live', some fblk))
    (hfit : blockTotalSize req ≤ fblk.totalSize) :
    ∃ blk s',
      slabAlloc (perceusDrop s id) req hostOom = .ok blk s' ∧
      blk.base = fblk.base ∧ blk.totalSize = fblk.totalSize ∧
      s'.memPages = s.memPages ∧ s'.bump = s.bump := by
  have h1 : perceusDrop s id = { s with live := live', freeList := fblk :: s.freeList } := by
    simp [perceusDrop, hdrop]
  refine ⟨{ fblk with id := s.nextId, rc := 1 },
    { s with nextId := s.nextId + 1, live := { fblk with id := s.nextId, rc := 1 } :: live' },
    ?_, rfl, rfl, rfl, rfl⟩
  rw [h1]; simp [slabAlloc, takeFreeBlock, hfit]
/-- Theorem 30: Bounds-checked payload byte writes preserve `SlabInv`. -/
theorem writePayloadByte_preserves_inv {s s' : SlabState} {id off : Nat} {v : UInt8}
    (hinv : SlabInv s) (hw : writePayloadByte s id off v = some s') : SlabInv s' := by
  unfold writePayloadByte at hw
  cases hf : findLive id s.live with
  | none => simp [hf] at hw
  | some b =>
    simp only [hf] at hw
    split at hw
    · injection hw with hs'; subst hs'; exact { hinv with }
    · cases hw
private theorem pairwise_rel_of_ne {α : Type} {R : α → α → Prop} {bs : List α}
    (hsym : ∀ {x y}, R x y → R y x) (hpw : List.Pairwise R bs)
    {a b : α} (ha : a ∈ bs) (hb : b ∈ bs) (hne : a ≠ b) : R a b := by
  induction bs with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpw
    cases ha with
    | head => cases hb with | head => exact absurd rfl hne | tail _ hb' => exact hpw.1 b hb'
    | tail _ ha' => cases hb with | head => exact hsym (hpw.1 a ha') | tail _ hb' => exact ih hpw.2 ha' hb'
/-- Theorem 31 (Non-Interference — Live Slabs): Writing to live block `id`'s payload never
    alters any byte (header or payload) of any other live block. -/
theorem writePayloadByte_noninterference_live {s s' : SlabState} {id off : Nat} {v : UInt8}
    (hinv : SlabInv s) (hw : writePayloadByte s id off v = some s') :
    ∀ b ∈ s.live, b.id ≠ id → ∀ addr, b.contains addr → s'.mem addr = s.mem addr := by
  unfold writePayloadByte at hw
  cases hf : findLive id s.live with
  | none => simp [hf] at hw
  | some target =>
    simp only [hf] at hw
    split at hw
    · rename_i hoff
      injection hw with hs'; subst hs'
      rcases findLive_spec hf with ⟨htarget_mem, htarget_id⟩
      intro b hb hne_id addr hcontains
      have hne_blk : target ≠ b := fun heq => hne_id (by rw [← heq, htarget_id])
      have hdisj := pairwise_rel_of_ne Block.disjoint_symm hinv.live_disjoint htarget_mem hb hne_blk
      have ht_contains : target.contains (target.payloadAddr + off) := by
        unfold Block.payloadSize at hoff; unfold Block.contains Block.payloadAddr Block.endAddr
        have hsz := (hinv.live_wf target htarget_mem).1.2.2.1; omega
      have haddr_ne : addr ≠ target.payloadAddr + off := fun heq =>
        Block.disjoint_no_shared_addr hdisj ht_contains (heq ▸ hcontains)
      simp [writeByte, haddr_ne]
    · cases hw
/-- Theorem 32 (Non-Interference — Free Slabs & Own Header): Writing to a live block's payload
    never corrupts any byte of any free slab nor its own Perceus RC header. -/
theorem writePayloadByte_noninterference_free_and_header {s s' : SlabState} {id off : Nat} {v : UInt8}
    (hinv : SlabInv s) (hw : writePayloadByte s id off v = some s') :
    (∀ b ∈ s.freeList, ∀ addr, b.contains addr → s'.mem addr = s.mem addr) ∧
    (∀ b ∈ s.live, b.id = id → ∀ addr, b.containsHeader addr → s'.mem addr = s.mem addr) := by
  unfold writePayloadByte at hw
  cases hf : findLive id s.live with
  | none => simp [hf] at hw
  | some target =>
    simp only [hf] at hw
    split at hw
    · rename_i hoff
      injection hw with hs'; subst hs'
      rcases findLive_spec hf with ⟨htarget_mem, htarget_id⟩
      constructor
      · intro b hb addr hcontains
        have hdisj := hinv.live_free_disj target htarget_mem b hb
        have ht_contains : target.contains (target.payloadAddr + off) := by
          unfold Block.payloadSize at hoff; unfold Block.contains Block.payloadAddr Block.endAddr
          have hsz := (hinv.live_wf target htarget_mem).1.2.2.1; omega
        have haddr_ne : addr ≠ target.payloadAddr + off := fun heq =>
          Block.disjoint_no_shared_addr hdisj ht_contains (heq ▸ hcontains)
        simp [writeByte, haddr_ne]
      · intro b hb hbid addr hhdr
        have hbeq : b = target := by
          by_cases heq : b = target
          · exact heq
          · exfalso
            have hne_id := pairwise_rel_of_ne (fun h => Ne.symm h) hinv.live_ids_unique hb htarget_mem heq
            exact hne_id (by rw [hbid, htarget_id])
        subst hbeq
        have haddr_ne : addr ≠ b.payloadAddr + off := by unfold Block.containsHeader at hhdr; omega
        simp [writeByte, haddr_ne]
    · cases hw

-- ============================================================================
-- Section 6: Multi-Step Operational Semantics, Monotonicity & Master Safety
-- ============================================================================

inductive SlabOp where
  | alloc (reqBytes : Nat) (hostOom : Bool)
  | drop (id : Nat)
  | write (id : Nat) (offset : Nat) (val : UInt8)
  | grow (delta : Nat) (hostOom : Bool)
  deriving Repr, DecidableEq
def execOp (s : SlabState) : SlabOp → SlabState
  | .alloc req oom    => (slabAlloc s req oom).state
  | .drop id          => perceusDrop s id
  | .write id off val => match writePayloadByte s id off val with | some s' => s' | none => s
  | .grow delta oom   => (memGrow s delta oom).2
def execOps (s : SlabState) : List SlabOp → SlabState
  | []        => s
  | op :: ops => execOps (execOp s op) ops
/-- Theorem 33: Every single `execOp` transition preserves `SlabInv`. -/
theorem execOp_preserves_inv {s : SlabState} (hinv : SlabInv s) (op : SlabOp) :
    SlabInv (execOp s op) := by
  cases op with
  | alloc req oom => exact slabAlloc_preserves_inv hinv req oom
  | drop id => exact perceusDrop_preserves_inv hinv id
  | write id off val =>
    simp only [execOp]
    cases hw : writePayloadByte s id off val with
    | none => exact hinv
    | some s' => exact writePayloadByte_preserves_inv hinv hw
  | grow delta oom => exact memGrow_preserves_inv hinv delta oom
/-- Theorem 34: Arbitrary multi-step traces `execOps` preserve `SlabInv`. -/
theorem execOps_preserves_inv {s : SlabState} (hinv : SlabInv s) (ops : List SlabOp) :
    SlabInv (execOps s ops) := by
  induction ops generalizing s with
  | nil => exact hinv
  | cons op rest ih => exact ih (execOp_preserves_inv hinv op)
private theorem execOp_monotone_aux (s : SlabState) (op : SlabOp) :
    s.bump ≤ (execOp s op).bump ∧ s.memPages ≤ (execOp s op).memPages ∧
    (execOp s op).maxPages = s.maxPages ∧ (execOp s op).heapBase = s.heapBase := by
  cases op with
  | alloc req oom =>
    simp only [execOp, slabAlloc]
    cases takeFreeBlock (blockTotalSize req) s.freeList with
    | some _ => exact ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩
    | none =>
      simp only
      split
      · exact ⟨Nat.le_add_right _ _, Nat.le_refl _, rfl, rfl⟩
      · split
        · exact ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩
        · unfold memGrow; split
          · exact ⟨Nat.le_add_right _ _, Nat.le_refl _, rfl, rfl⟩
          · exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, rfl, rfl⟩
  | drop id =>
    simp only [execOp, perceusDrop]
    cases dropInList id s.live with | mk _ freed => cases freed <;> exact ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩
  | write id off val =>
    simp only [execOp]
    cases hw : writePayloadByte s id off val with
    | none => exact ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩
    | some s' =>
      unfold writePayloadByte at hw
      cases hf : findLive id s.live with
      | none => simp [hf] at hw
      | some b =>
        simp only [hf] at hw
        split at hw
        · injection hw with hs'; subst hs'; exact ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩
        · cases hw
  | grow delta oom =>
    simp only [execOp, memGrow]
    split
    · exact ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩
    · exact ⟨Nat.le_refl _, Nat.le_add_right _ _, rfl, rfl⟩
/-- Theorem 35 (Monotonicity & Hard Page Ceiling): Across any trace `ops`, `bump` and `memPages`
    grow monotonically, `heapBase` and `maxPages` remain invariant, and `memPages ≤ s.maxPages`. -/
theorem execOps_monotone_and_bounded {s : SlabState} (hinv : SlabInv s) (ops : List SlabOp) :
    s.bump ≤ (execOps s ops).bump ∧ s.memPages ≤ (execOps s ops).memPages ∧
    (execOps s ops).memPages ≤ s.maxPages ∧ (execOps s ops).heapBase = s.heapBase := by
  induction ops generalizing s with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _, hinv.pages_le_max, rfl⟩
  | cons op rest ih =>
    simp only [execOps]
    have hstep := execOp_monotone_aux s op
    rcases ih (execOp_preserves_inv hinv op) with ⟨hb, hp, hmax, hbase⟩
    exact ⟨Nat.le_trans hstep.1 hb, Nat.le_trans hstep.2.1 hp,
      by rw [hstep.2.2.1] at hmax; exact hmax, by rw [hbase, hstep.2.2.2]⟩
/-- Theorem 36 (Master WASM32 Linear-Memory Perceus Slab Safety Theorem):
    From any valid `initState`, after ANY sequence of allocations, Perceus drops, payload writes,
    and `memory.grow` calls (including `-1` OOM failures):
    1. Every live block is 8-byte aligned and within `[heapBase, memPages * 65536)` (≤ 4 GiB).
    2. Distinct live blocks are pairwise disjoint and share no byte address.
    3. Every live block is disjoint from every free slab block. -/
theorem master_wasm32_slab_safety
    {heapBase initPages maxPages : Nat}
    (hal : heapBase % SLAB_ALIGN = 0) (hbounds : heapBase ≤ initPages * PAGE_SIZE)
    (hpages : initPages ≤ maxPages) (hmax : maxPages ≤ WASM32_MAX_PAGES)
    (ops : List SlabOp) :
    let s := execOps (initState heapBase initPages maxPages) ops
    (∀ b ∈ s.live,
      heapBase ≤ b.base ∧ b.endAddr ≤ s.memPages * PAGE_SIZE ∧
      s.memPages * PAGE_SIZE ≤ WASM32_MAX_BYTES ∧
      b.base % SLAB_ALIGN = 0 ∧ b.payloadAddr % SLAB_ALIGN = 0 ∧ b.totalSize % SLAB_ALIGN = 0) ∧
    (∀ a ∈ s.live, ∀ b ∈ s.live, a ≠ b →
      a.disjoint b ∧ ∀ addr, ¬ (a.contains addr ∧ b.contains addr)) ∧
    (∀ a ∈ s.live, ∀ f ∈ s.freeList, a.disjoint f) := by
  intro s
  have hinv0 := initState_wf hal hbounds hpages hmax
  have hinv := execOps_preserves_inv hinv0 ops
  have hbase_eq : s.heapBase = heapBase := (execOps_monotone_and_bounded hinv0 ops).2.2.2
  refine ⟨?_, ?_, hinv.live_free_disj⟩
  · intro b hb
    rcases hinv.live_wf b hb with ⟨hwf, _, _⟩
    have hwin := Block.wf_within_mem hwf hinv.bump_le_mem
    have hwasm : s.memPages * PAGE_SIZE ≤ WASM32_MAX_BYTES :=
      Nat.mul_le_mul_right PAGE_SIZE (Nat.le_trans hinv.pages_le_max hinv.max_le_wasm32)
    exact ⟨by rw [← hbase_eq]; exact hwin.1, hwin.2, hwasm,
      hwf.2.2.2.1, Block.payloadAddr_aligned hwf.2.2.2.1, hwf.2.2.2.2⟩
  · intro a ha b hb hne
    have hdisj := pairwise_rel_of_ne Block.disjoint_symm hinv.live_disjoint ha hb hne
    exact ⟨hdisj, fun addr ⟨hca, hcb⟩ => Block.disjoint_no_shared_addr hdisj hca hcb⟩

-- ============================================================================
-- Section 7: Fail-Closed Negative Controls
-- ============================================================================

/-- Theorem 37 (Negative Control): An unaligned live block violates `SlabInv`. -/
theorem neg_unaligned_base_violates_inv (s : SlabState) (b : Block)
    (hmem : b ∈ s.live) (hunaligned : b.base % SLAB_ALIGN ≠ 0) : ¬ SlabInv s :=
  fun hinv => hunaligned (hinv.live_wf b hmem).1.2.2.2.1
/-- Theorem 38 (Negative Control): Overlapping distinct live blocks violate `SlabInv`. -/
theorem neg_overlapping_live_blocks_violate_inv (s : SlabState) (a b : Block) (addr : Nat)
    (ha : a ∈ s.live) (hb : b ∈ s.live) (hne : a ≠ b)
    (hca : a.contains addr) (hcb : b.contains addr) : ¬ SlabInv s :=
  fun hinv =>
    Block.disjoint_no_shared_addr
      (pairwise_rel_of_ne Block.disjoint_symm hinv.live_disjoint ha hb hne) hca hcb

end ZedVerify.Wasm32LinearSlabPerceusBoundsSound
