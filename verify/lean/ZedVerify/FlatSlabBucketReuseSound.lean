/-
  Zero-Trust Lean 4 Soundness Proofs for `FlatSlab` Exact-Capacity Bucket Indexing,
  Bit-62 Tagged Intrusive Freelist, Header Re-Initialization, OOM Safety, and
  Zero-Leak Reclamation on Drop.

  Mirrors:
  - `zed/selfhost/rt/flat_slab.zed` (`FLAT_SLAB_MAX_CAP`, `BUCKET_COUNT`,
    `BUCKET_POOL_LIMIT`, `bucket_for_cap`, `bucket_for_size`, `drain_dealloc`;
    former helpers try_recycle_flat_cap, try_recycle, pop_recycled were removed/refactored)
  - `zed/selfhost/rt/rc_fast.zed` (`DEAD_SLAB_FLAG`, `DEAD_SLAB_LINK_BIT`,
    `DEAD_SLAB_NONE_RAW`, `slab_push_dead`, `slab_pop_dead`)
  - `zed/selfhost/rt/heap.zed` (`max_live_bytes` budget check and full `RcHeader` overwrite;
    former helpers alloc_raw, pop_recycled, drain_freelists were removed/refactored)
-/

namespace ZedVerify.FlatSlabBucketReuseSound

/-! ## Section 1: Exact-Capacity Bucket Indexing & Bijection -/

/-- `RcHeader` byte size (`HEADER_SIZE = 24` in `zed/selfhost/rt/heap_raw.zed`). -/
def headerSize : Nat := 24

/-- Element stride in bytes (`size_of::<u64>() = 8`). -/
def wordSize : Nat := 8

/-- Maximum flat-array element capacity eligible for `FlatSlab` pooling (`FLAT_SLAB_MAX_CAP = 64`). -/
def flatSlabMaxCap : Nat := 64

/-- Number of exact-capacity buckets (`BUCKET_COUNT = 64`, covering `cap = 1..=64`). -/
def bucketCount : Nat := 64

/-- Maximum number of dead blocks retained per exact-capacity bucket (`BUCKET_POOL_LIMIT = 64`). -/
def bucketPoolLimit : Nat := 64

/-- Contiguous byte size of a flat array with element capacity `cap`: `HEADER_SIZE + 8 * cap`. -/
def flatArrayBytes (cap : Nat) : Nat :=
  headerSize + wordSize * cap

/-- Exact-capacity bucket index mirroring `flat_slab::bucket_for_cap`. -/
def bucketForCap (cap : Nat) : Option Nat :=
  if cap = 0 ∨ cap > flatSlabMaxCap then none else some (cap - 1)

/-- Exact-size bucket index over `Nat` mirroring `flat_slab::bucket_for_size`. -/
def bucketForSize (bytes : Nat) : Option Nat :=
  if bytes < headerSize + wordSize then
    none
  else
    let delta := bytes - (headerSize + wordSize)
    if delta % 8 ≠ 0 then
      none
    else
      let bucket := delta / 8
      if bucket < bucketCount then some bucket else none

/-- Exact 64-bit wrapping `bucket_for_size` mirroring `zed/selfhost/rt/flat_slab.zed` bit-for-bit. -/
def bucketForSize64 (bytes : UInt64) : Option Nat :=
  let delta : UInt64 := bytes - UInt64.ofNat (headerSize + wordSize)
  if (delta &&& 7) != 0 then
    none
  else
    let bucket := (delta >>> 3).toNat
    if bucket < bucketCount then some bucket else none

/-- Exact-capacity bijection (forward): `bucketForSize (24 + 8 * cap) = some (cap - 1)` for `1 ≤ cap ≤ 64`. -/
theorem bucketForSize_exact_cap (cap : Nat) (hlo : 1 ≤ cap) (hhi : cap ≤ flatSlabMaxCap) :
    bucketForSize (headerSize + 8 * cap) = some (cap - 1) := by
  unfold bucketForSize headerSize wordSize flatSlabMaxCap bucketCount at *
  have hge : ¬ (24 + 8 * cap < 24 + 8) := by omega
  have hmod : (24 + 8 * cap - (24 + 8)) % 8 = 0 := by omega
  have hdiv : (24 + 8 * cap - (24 + 8)) / 8 = cap - 1 := by omega
  have hlt : cap - 1 < 64 := by omega
  simp [hge, hmod, hdiv, hlt]

/-- `bucketForSize (HEADER_SIZE + 8 * cap)` agrees with `bucketForCap cap` for every `cap : Nat`. -/
theorem bucketForSize_eq_bucketForCap (cap : Nat) :
    bucketForSize (headerSize + 8 * cap) = bucketForCap cap := by
  unfold bucketForSize bucketForCap headerSize wordSize flatSlabMaxCap bucketCount
  by_cases h0 : cap = 0
  · subst h0
    simp
  · by_cases hgt : cap > 64
    · have hge : ¬ (24 + 8 * cap < 24 + 8) := by omega
      have hmod : (24 + 8 * cap - (24 + 8)) % 8 = 0 := by omega
      have hnotlt : ¬ ((24 + 8 * cap - (24 + 8)) / 8 < 64) := by omega
      simp [h0, hgt, hge, hmod, hnotlt]
    · have hge : ¬ (24 + 8 * cap < 24 + 8) := by omega
      have hmod : (24 + 8 * cap - (24 + 8)) % 8 = 0 := by omega
      have hdiv : (24 + 8 * cap - (24 + 8)) / 8 = cap - 1 := by omega
      have hlt : cap - 1 < 64 := by omega
      simp [h0, hgt, hge, hmod, hdiv, hlt]

/-- `cap = 0` (`HEADER_SIZE`) is never pooled. -/
theorem bucketForSize_cap_zero :
    bucketForSize (headerSize + 8 * 0) = none := by
  unfold bucketForSize headerSize wordSize
  simp

/-- Any `cap > 64` is never pooled. -/
theorem bucketForSize_cap_gt_max (cap : Nat) (hgt : cap > flatSlabMaxCap) :
    bucketForSize (headerSize + 8 * cap) = none := by
  rw [bucketForSize_eq_bucketForCap]
  unfold bucketForCap
  simp [hgt]

/-- Any non-8-byte-aligned size returns `none`. -/
theorem bucketForSize_unaligned (bytes : Nat) (halign : bytes % 8 ≠ 0) :
    bucketForSize bytes = none := by
  unfold bucketForSize headerSize wordSize
  by_cases hlt : bytes < 24 + 8
  · simp [hlt]
  · have hmod : (bytes - (24 + 8)) % 8 ≠ 0 := by omega
    simp [hlt, hmod]

/-- Any size strictly below `HEADER_SIZE + 8` (`32` bytes) returns `none`. -/
theorem bucketForSize_below_min (bytes : Nat) (hsmall : bytes < headerSize + 8) :
    bucketForSize bytes = none := by
  unfold bucketForSize headerSize wordSize at *
  simp [hsmall]

/-- Bijection (left inverse): every valid bucket `b < 64` maps back to `some b` via `HEADER_SIZE + 8 * (b + 1)`. -/
theorem bucketForSize_bijection_left (b : Nat) (hb : b < bucketCount) :
    bucketForSize (headerSize + 8 * (b + 1)) = some b := by
  have h := bucketForSize_exact_cap (b + 1) (by omega) (by unfold flatSlabMaxCap bucketCount at *; omega)
  simpa using h

/-- Bijection (right inverse): `bucketForSize bytes = some b` uniquely determines `b < 64` and `bytes = HEADER_SIZE + 8 * (b + 1)`. -/
theorem bucketForSize_bijection_right (bytes b : Nat) (h : bucketForSize bytes = some b) :
    b < bucketCount ∧ bytes = headerSize + 8 * (b + 1) := by
  unfold bucketForSize wordSize at h
  unfold headerSize bucketCount at h ⊢
  by_cases hlt : bytes < 24 + 8
  · simp [hlt] at h
  · simp only [hlt, ↓reduceIte] at h
    by_cases hmod : (bytes - (24 + 8)) % 8 ≠ 0
    · simp [hmod] at h
    · simp only [hmod, ↓reduceIte] at h
      by_cases hbc : (bytes - (24 + 8)) / 8 < 64
      · simp only [hbc, ↓reduceIte, Option.some.injEq] at h
        subst h
        omega
      · simp [hbc] at h

/-- Injectivity: two sizes mapping to the same `FlatSlab` bucket must be byte-for-byte equal. -/
theorem bucketForSize_injective (s1 s2 b : Nat)
    (h1 : bucketForSize s1 = some b) (h2 : bucketForSize s2 = some b) :
    s1 = s2 := by
  have ⟨_, hs1⟩ := bucketForSize_bijection_right s1 b h1
  have ⟨_, hs2⟩ := bucketForSize_bijection_right s2 b h2
  rw [hs1, hs2]

/-- Bit-exact equivalence between 64-bit wrapping `bucket_for_size` (`zed/selfhost/rt/flat_slab.zed`) and `Nat` `bucketForSize`.
    In particular, underflow wraparound when `bytes < 32` never produces a false-positive bucket `< 64`. -/
theorem bucketForSize64_eq_bucketForSize (bytes : UInt64) :
    bucketForSize64 bytes = bucketForSize bytes.toNat := by
  unfold bucketForSize64 bucketForSize headerSize wordSize bucketCount
  let d : UInt64 := bytes - UInt64.ofNat (24 + 8)
  change (if (d &&& 7) != 0 then none else if (d >>> 3).toNat < 64 then some (d >>> 3).toNat else none) = _
  have hsub :
      d.toNat = if bytes.toNat < 32 then bytes.toNat + 2 ^ 64 - 32 else bytes.toNat - 32 := by
    have hlt := bytes.toNat_lt_size
    simp only [UInt64.size] at hlt
    have hof : (UInt64.ofNat (24 + 8)).toNat = 32 := by decide
    dsimp only [d]
    rw [UInt64.toNat_sub, hof]
    split <;> omega
  have hand : (d &&& 7).toNat = d.toNat % 8 := by
    have h7 : (7 : UInt64).toNat = 7 := by decide
    rw [UInt64.toNat_and, h7]
    exact Nat.and_two_pow_sub_one_eq_mod d.toNat 3
  have hshr : (d >>> 3).toNat = d.toNat / 8 := by
    rw [UInt64.toNat_shiftRight]
    have h3 : (3 : UInt64).toNat % 64 = 3 := by decide
    rw [h3]
    exact Nat.shiftRight_eq_div_pow d.toNat 3
  have hne0 : ((d &&& 7) != 0) = decide (d.toNat % 8 ≠ 0) := by
    by_cases h0 : (d &&& 7) = 0
    · have hmod : d.toNat % 8 = 0 := by rw [← hand, h0]; rfl
      simp [h0, hmod]
    · have hmod : d.toNat % 8 ≠ 0 := by
        intro hm
        apply h0
        apply UInt64.toNat_inj.mp
        rw [hand, hm]
        rfl
      simp [h0, hmod]
  rw [hne0, hshr]
  by_cases hlt : bytes.toNat < 24 + 8
  · have hlt32 : bytes.toNat < 32 := by omega
    simp only [hlt32, ↓reduceIte] at hsub
    simp only [hlt, ↓reduceIte, hsub]
    split
    · rfl
    · split
      · omega
      · rfl
  · have hge32 : ¬ (bytes.toNat < 32) := by omega
    simp only [hge32, ↓reduceIte] at hsub
    simp only [hlt, ↓reduceIte, hsub]
    by_cases hm : (bytes.toNat - 32) % 8 = 0
    · simp [hm]
    · simp [hm]

/-- 64-bit `bucketForSize64` exact-capacity corollary for all `1 ≤ cap ≤ 64`. -/
theorem bucketForSize64_exact_cap (cap : Nat) (hlo : 1 ≤ cap) (hhi : cap ≤ flatSlabMaxCap) :
    bucketForSize64 (UInt64.ofNat (headerSize + 8 * cap)) = some (cap - 1) := by
  rw [bucketForSize64_eq_bucketForSize]
  have hsmall : headerSize + 8 * cap < UInt64.size := by
    unfold headerSize flatSlabMaxCap at *
    have hsz : UInt64.size = 2 ^ 64 := rfl
    omega
  rw [UInt64.toNat_ofNat_of_lt' hsmall]
  exact bucketForSize_exact_cap cap hlo hhi

/-- Fast-path `try_recycle_flat_cap` (`cap.wrapping_sub(1) as usize < BUCKET_COUNT`)
    matches `1 ≤ cap ≤ 64` exactly, including `cap = 0` wrapping to `u32::MAX`. -/
theorem tryRecycleFlatCap_bucket_iff (cap : UInt32) :
    (cap - 1).toNat < bucketCount ↔ 1 ≤ cap.toNat ∧ cap.toNat ≤ flatSlabMaxCap := by
  unfold bucketCount flatSlabMaxCap
  have hlt := cap.toNat_lt_size
  simp only [UInt32.size] at hlt
  have hsub : (cap - 1).toNat = if cap.toNat = 0 then 2 ^ 32 - 1 else cap.toNat - 1 := by
    rw [UInt32.toNat_sub]
    have h1 : (1 : UInt32).toNat = 1 := by decide
    rw [h1]
    split <;> omega
  rw [hsub]
  split <;> omega

/-! ## Section 2: Bit-62 Tagged Intrusive Freelist & Header Re-Initialization -/

/-- Flag bit set in `RcHeader::flags` while a dead node resides in `FlatSlab` (`zed/selfhost/rt/rc_fast.zed`). -/
def deadSlabFlag : UInt16 := 0x2000

/-- Bit-62 intrusive freelist link tag (`DEAD_SLAB_LINK_BIT = 1 << 62`, `zed/selfhost/rt/rc_fast.zed`). -/
def deadSlabLinkBit : UInt64 := (1 : UInt64) <<< 62

/-- Sentinel encoded at offset 0 of the tail node (`DEAD_SLAB_NONE_RAW = (1 << 62) | 4`, `zed/selfhost/rt/rc_fast.zed`). -/
def deadSlabNoneRaw : UInt64 := deadSlabLinkBit ||| 4

/-- Fast-path RC ceiling (`FAST_RC_CEIL = 1 << 62`, `zed/selfhost/rt/rc_fast.zed`). -/
def fastRcCeil : UInt64 := (1 : UInt64) <<< 62

/-- Canonical 8-byte aligned non-null heap pointer with bit 62 clear. -/
def ValidHeapPtr (addr : UInt64) : Prop :=
  addr ≠ 0 ∧ (addr &&& 7) = 0 ∧ (addr &&& deadSlabLinkBit) = 0

/-- Encodes the next dead node pointer into offset 0 of a dead `RcHeader` (`slab_push_dead`). -/
def encodeDeadNext (next : Option UInt64) : UInt64 :=
  match next with
  | none => deadSlabNoneRaw
  | some addr => addr ||| deadSlabLinkBit

/-- Decodes the next dead node pointer from offset 0 of a dead `RcHeader` (`slab_pop_dead`). -/
def decodeDeadNext (raw : UInt64) : Option UInt64 :=
  if raw == deadSlabNoneRaw then
    none
  else
    some (raw &&& ~~~deadSlabLinkBit)

/-- Every encoded intrusive freelist link word has bit 62 set. -/
theorem encodeDeadNext_sets_bit62 (next : Option UInt64) :
    (encodeDeadNext next &&& deadSlabLinkBit) = deadSlabLinkBit := by
  cases next with
  | none =>
      unfold encodeDeadNext deadSlabNoneRaw deadSlabLinkBit
      decide
  | some addr =>
      unfold encodeDeadNext
      apply UInt64.eq_of_toBitVec_eq
      ext i hi
      simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or]
      cases deadSlabLinkBit.toBitVec[i] <;> simp

/-- Every encoded intrusive freelist link word is non-zero (`NonNull<RcHeader>` invariant). -/
theorem encodeDeadNext_nonzero (next : Option UInt64) :
    encodeDeadNext next ≠ 0 := by
  intro h0
  have hbit := encodeDeadNext_sets_bit62 next
  rw [h0] at hbit
  have hzero : ((0 : UInt64) &&& deadSlabLinkBit) = 0 := by
    unfold deadSlabLinkBit; decide
  rw [hzero] at hbit
  have hne : (0 : UInt64) ≠ deadSlabLinkBit := by
    unfold deadSlabLinkBit; decide
  exact hne hbit

/-- Inline Cranelift RC fast-path check `(raw.wrapping_sub(2) < FAST_RC_CEIL - 2)` is ALWAYS false
    for any dead node sitting in `FlatSlab`, forcing slow-path `DEAD_SLAB_FLAG` UAF detection. -/
theorem encodeDeadNext_never_fast_rc (next : Option UInt64) :
    ¬ ((encodeDeadNext next - 2) < fastRcCeil - 2) := by
  have hbit := encodeDeadNext_sets_bit62 next
  have hge : (encodeDeadNext next).toNat ≥ 2 ^ 62 := by
    have h62 : deadSlabLinkBit.toNat = 2 ^ 62 := by
      unfold deadSlabLinkBit; decide
    have hle : ((encodeDeadNext next) &&& deadSlabLinkBit).toNat ≤ (encodeDeadNext next).toNat := by
      rw [UInt64.toNat_and]
      exact Nat.and_le_left
    rw [hbit, h62] at hle
    exact hle
  have hlt_size := (encodeDeadNext next).toNat_lt_size
  simp only [UInt64.size] at hlt_size
  have hsub : (encodeDeadNext next - 2).toNat = (encodeDeadNext next).toNat - 2 := by
    rw [UInt64.toNat_sub]
    have h2 : (2 : UInt64).toNat = 2 := by decide
    rw [h2]
    omega
  have hceil : (fastRcCeil - 2).toNat = 2 ^ 62 - 2 := by
    unfold fastRcCeil; decide
  intro hlt
  have hnat : (encodeDeadNext next - 2).toNat < (fastRcCeil - 2).toNat := hlt
  omega

/-- Decoding the encoded `none` sentinel recovers `none`. -/
theorem decode_encodeDeadNext_none :
    decodeDeadNext (encodeDeadNext none) = none := by
  unfold decodeDeadNext encodeDeadNext deadSlabNoneRaw deadSlabLinkBit
  decide

/-- Decoding any encoded `ValidHeapPtr` recovers `some addr` losslessly. -/
theorem decode_encodeDeadNext_some (addr : UInt64) (hvalid : ValidHeapPtr addr) :
    decodeDeadNext (encodeDeadNext (some addr)) = some addr := by
  rcases hvalid with ⟨_, halign, hbit62⟩
  unfold decodeDeadNext encodeDeadNext
  have hne : (addr ||| deadSlabLinkBit) ≠ deadSlabNoneRaw := by
    intro heq
    have hlow : ((addr ||| deadSlabLinkBit) &&& 7) = (deadSlabNoneRaw &&& 7) := by
      rw [heq]
    have hlhs : ((addr ||| deadSlabLinkBit) &&& 7) = 0 := by
      have hlink7 : (deadSlabLinkBit &&& 7) = 0 := by
        unfold deadSlabLinkBit; decide
      apply UInt64.eq_of_toBitVec_eq
      have ha : (addr.toBitVec &&& (7 : UInt64).toBitVec) = (0 : UInt64).toBitVec :=
        congrArg UInt64.toBitVec halign
      have hl : (deadSlabLinkBit.toBitVec &&& (7 : UInt64).toBitVec) = (0 : UInt64).toBitVec :=
        congrArg UInt64.toBitVec hlink7
      ext i hi
      have hai := congrArg (fun v => v[i]'hi) ha
      have hli := congrArg (fun v => v[i]'hi) hl
      simp only [BitVec.getElem_and, UInt64.toBitVec_zero, BitVec.getElem_zero] at hai hli
      simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or,
        UInt64.toBitVec_zero, BitVec.getElem_zero]
      cases h7i : (7 : UInt64).toBitVec[i]
      · simp
      · rw [h7i, Bool.and_true] at hai hli
        simp [hai, hli]
    have hrhs : (deadSlabNoneRaw &&& 7) = 4 := by
      unfold deadSlabNoneRaw deadSlabLinkBit; decide
    rw [hlhs, hrhs] at hlow
    have h04 : (0 : UInt64) ≠ 4 := by decide
    exact h04 hlow
  have hbeq : ((addr ||| deadSlabLinkBit) == deadSlabNoneRaw) = false :=
    beq_false_of_ne hne
  rw [hbeq]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  apply UInt64.eq_of_toBitVec_eq
  have hbv62 : (addr.toBitVec &&& deadSlabLinkBit.toBitVec) = (0 : UInt64).toBitVec :=
    congrArg UInt64.toBitVec hbit62
  ext i hi
  have hi62 := congrArg (fun v => v[i]'hi) hbv62
  simp only [BitVec.getElem_and, UInt64.toBitVec_zero, BitVec.getElem_zero] at hi62
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_not,
    BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not]
  cases hb : deadSlabLinkBit.toBitVec[i]
  · simp
  · rw [hb, Bool.and_true] at hi62
    simp [hi62]

/-- Abstract model of the 24-byte `RcHeader` (`refcount`, `tag`, `len`, `cap`, `flags`). -/
structure RcHeader where
  refcount : UInt64
  tag : Nat
  len : Nat
  cap : Nat
  flags : UInt16
  deriving DecidableEq, Repr

/-- Header mutation performed by `slab_push_dead`: sets `DEAD_SLAB_FLAG` and writes bit-62 link word at offset 0. -/
def markDeadHeader (h : RcHeader) (next : Option UInt64) : RcHeader :=
  { h with
    refcount := encodeDeadNext next
    flags := h.flags ||| deadSlabFlag }

/-- Full 24-byte header re-initialization performed by `RtHeap::alloc_raw` (`ptr.as_ptr().write(hdr)`). -/
def reinitLiveHeader (tag len cap : Nat) : RcHeader :=
  { refcount := 1
    tag := tag
    len := len
    cap := cap
    flags := 0 }

/-- Header re-initialization completely erases bit-62 intrusive freelist link bits and `DEAD_SLAB_FLAG`,
    leaving `refcount = 1` and `flags = 0` regardless of the prior dead header or freelist link. -/
theorem reinit_erases_bit62_and_dead_flag (old : RcHeader) (next : Option UInt64) (tag len cap : Nat) :
    let _dead := markDeadHeader old next
    let live := reinitLiveHeader tag len cap
    (live.refcount &&& deadSlabLinkBit) = 0 ∧
    (live.flags &&& deadSlabFlag) = 0 ∧
    live.refcount = 1 ∧
    live.flags = 0 := by
  dsimp only [reinitLiveHeader]
  refine ⟨?_, ?_, rfl, rfl⟩
  · unfold deadSlabLinkBit; decide
  · unfold deadSlabFlag; decide

/-! ## Section 3: `BUCKET_POOL_LIMIT = 64`, `live_objects`/`live_bytes` Invariance, OOM Safety & Full Drain -/

/-- Functional model of `FlatSlab`: 64 exact-capacity intrusive freelist buckets (`0..63`). -/
structure FlatSlabState where
  buckets : Nat → List Nat

/-- Empty `FlatSlab` matching `FlatSlab::new()`. -/
def emptySlab : FlatSlabState :=
  ⟨fun _ => []⟩

/-- Well-formedness invariant: every bucket `b < 64` holds at most `BUCKET_POOL_LIMIT = 64` nodes,
    and all out-of-range indices are empty. -/
def FlatSlabState.wf (s : FlatSlabState) : Prop :=
  (∀ b, b < bucketCount → (s.buckets b).length ≤ bucketPoolLimit) ∧
  (∀ b, b ≥ bucketCount → s.buckets b = [])

/-- Sum of list lengths across buckets `0 ..< n`. -/
def sumBucketLens (f : Nat → List Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBucketLens f n + (f n).length

/-- Total number of pooled nodes across all 64 buckets (mirrors `FlatSlab::pooled_len`). -/
def FlatSlabState.pooledCount (s : FlatSlabState) : Nat :=
  sumBucketLens s.buckets bucketCount

/-- Updates a single bucket `b` in `FlatSlabState`. -/
def FlatSlabState.setBucket (s : FlatSlabState) (b : Nat) (xs : List Nat) : FlatSlabState :=
  ⟨fun i => if i = b then xs else s.buckets i⟩

/-- Models `FlatSlab::try_recycle` (for eligible tags): pushes `ptr` into `bucketForSize size`
    iff the bucket exists and currently has `< BUCKET_POOL_LIMIT` nodes. -/
def FlatSlabState.tryRecycle (s : FlatSlabState) (ptr size : Nat) : Bool × FlatSlabState :=
  match bucketForSize size with
  | none => (false, s)
  | some b =>
      if (s.buckets b).length < bucketPoolLimit then
        (true, s.setBucket b (ptr :: s.buckets b))
      else
        (false, s)

/-- Models `FlatSlab::pop_recycled`: pops the head dead node from `bucketForSize size` if non-empty. -/
def FlatSlabState.popRecycled (s : FlatSlabState) (size : Nat) : Option (Nat × FlatSlabState) :=
  match bucketForSize size with
  | none => none
  | some b =>
      match s.buckets b with
      | [] => none
      | ptr :: rest => some (ptr, s.setBucket b rest)

/-- Collects all pooled nodes across buckets `0 ..< n` (models `FlatSlab::drain_dealloc`). -/
def drainBuckets (f : Nat → List Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => drainBuckets f n ++ f n

/-- Full drain of all 64 buckets on `RtHeap::drop` (`FlatSlab::drain_dealloc`). -/
def FlatSlabState.drainAll (s : FlatSlabState) : List Nat × FlatSlabState :=
  (drainBuckets s.buckets bucketCount, emptySlab)

private theorem sumBucketLens_congr (f g : Nat → List Nat) (n : Nat)
    (h : ∀ i, i < n → f i = g i) :
    sumBucketLens f n = sumBucketLens g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumBucketLens]
      rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem sumBucketLens_zero_fn (n : Nat) :
    sumBucketLens (fun _ => []) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumBucketLens, ih]

private theorem sumBucketLens_le_mul (f : Nat → List Nat) (n cap : Nat)
    (h : ∀ i, i < n → (f i).length ≤ cap) :
    sumBucketLens f n ≤ n * cap := by
  induction n with
  | zero => simp [sumBucketLens]
  | succ k ih =>
      simp only [sumBucketLens]
      have hk := ih (fun i hi => h i (by omega))
      have hlast := h k (by omega)
      have hmul : (k + 1) * cap = k * cap + cap := Nat.succ_mul k cap
      omega

private theorem sumBucketLens_setBucket_push (f : Nat → List Nat) (b ptr n : Nat) (hb : b < n) :
    sumBucketLens (fun i => if i = b then ptr :: f b else f i) n = sumBucketLens f n + 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
      simp only [sumBucketLens]
      by_cases hkb : k = b
      · subst hkb
        have heq : sumBucketLens (fun i => if i = k then ptr :: f k else f i) k = sumBucketLens f k :=
          sumBucketLens_congr _ _ k (fun i hi => by simp [Nat.ne_of_lt hi])
        rw [heq]
        simp
        omega
      · have hlt : b < k := by omega
        rw [ih hlt]
        simp [hkb]
        omega

private theorem sumBucketLens_setBucket_pop (f : Nat → List Nat) (b ptr : Nat) (rest : List Nat)
    (n : Nat) (hb : b < n) (hhead : f b = ptr :: rest) :
    sumBucketLens (fun i => if i = b then rest else f i) n + 1 = sumBucketLens f n := by
  induction n with
  | zero => omega
  | succ k ih =>
      simp only [sumBucketLens]
      by_cases hkb : k = b
      · subst hkb
        have heq : sumBucketLens (fun i => if i = k then rest else f i) k = sumBucketLens f k :=
          sumBucketLens_congr _ _ k (fun i hi => by simp [Nat.ne_of_lt hi])
        rw [heq, hhead]
        simp
        omega
      · have hlt : b < k := by omega
        have hk := ih hlt
        simp only [hkb, ↓reduceIte]
        omega

private theorem drainBuckets_length (f : Nat → List Nat) (n : Nat) :
    (drainBuckets f n).length = sumBucketLens f n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp [drainBuckets, sumBucketLens, List.length_append, ih]

/-- `emptySlab` is well-formed and holds zero pooled nodes. -/
theorem emptySlab_wf : emptySlab.wf ∧ emptySlab.pooledCount = 0 := by
  refine ⟨⟨fun _ _ => by simp [emptySlab], fun _ _ => rfl⟩, ?_⟩
  exact sumBucketLens_zero_fn bucketCount

/-- `tryRecycle` preserves the `BUCKET_POOL_LIMIT = 64` capacity bound on every bucket. -/
theorem tryRecycle_preserves_wf (s : FlatSlabState) (ptr size : Nat) (hwf : s.wf) :
    (s.tryRecycle ptr size).2.wf := by
  unfold FlatSlabState.tryRecycle
  cases hb : bucketForSize size with
  | none => exact hwf
  | some b =>
      have ⟨hb_lt, _⟩ := bucketForSize_bijection_right size b hb
      by_cases hcap : (s.buckets b).length < bucketPoolLimit
      · simp only [hcap, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · intro i hi
          simp only [FlatSlabState.setBucket]
          by_cases hib : i = b
          · subst hib; simp only [↓reduceIte, List.length_cons]; omega
          · simp only [hib, ↓reduceIte]; exact hwf.1 i hi
        · intro i hi
          simp only [FlatSlabState.setBucket]
          have hib : i ≠ b := by omega
          simp only [hib, ↓reduceIte]
          exact hwf.2 i hi
      · simp only [hcap, ↓reduceIte]
        exact hwf

/-- `tryRecycle` rejects recycling when the target bucket is already at `BUCKET_POOL_LIMIT = 64`,
    leaving the slab unchanged so the caller deallocates directly. -/
theorem tryRecycle_rejects_full_bucket (s : FlatSlabState) (ptr size b : Nat)
    (hb : bucketForSize size = some b) (hfull : (s.buckets b).length ≥ bucketPoolLimit) :
    s.tryRecycle ptr size = (false, s) := by
  unfold FlatSlabState.tryRecycle
  rw [hb]
  have hnotlt : ¬ ((s.buckets b).length < bucketPoolLimit) := by omega
  simp [hnotlt]

/-- `popRecycled` preserves the `BUCKET_POOL_LIMIT = 64` invariant. -/
theorem popRecycled_preserves_wf (s s' : FlatSlabState) (size ptr : Nat)
    (hwf : s.wf) (hpop : s.popRecycled size = some (ptr, s')) : s'.wf := by
  unfold FlatSlabState.popRecycled at hpop
  cases hb : bucketForSize size with
  | none => simp [hb] at hpop
  | some b =>
      rw [hb] at hpop
      have ⟨hb_lt, _⟩ := bucketForSize_bijection_right size b hb
      cases hlist : s.buckets b with
      | nil => simp [hlist] at hpop
      | cons p rest =>
          simp only [hlist, Option.some.injEq, Prod.mk.injEq] at hpop
          rcases hpop with ⟨_, rfl⟩
          refine ⟨?_, ?_⟩
          · intro i hi
            simp only [FlatSlabState.setBucket]
            by_cases hib : i = b
            · subst hib
              have hlen := hwf.1 i hi
              rw [hlist] at hlen
              simp only [↓reduceIte, List.length_cons] at hlen ⊢
              omega
            · simp only [hib, ↓reduceIte]
              exact hwf.1 i hi
          · intro i hi
            simp only [FlatSlabState.setBucket]
            have hib : i ≠ b := by omega
            simp only [hib, ↓reduceIte]
            exact hwf.2 i hi

/-- Global pool capacity bound: a well-formed `FlatSlab` caches at most `64 * 64 = 4096` blocks total. -/
theorem pooledCount_le_max_total (s : FlatSlabState) (hwf : s.wf) :
    s.pooledCount ≤ bucketCount * bucketPoolLimit :=
  sumBucketLens_le_mul s.buckets bucketCount bucketPoolLimit hwf.1

/-- `RtHeap` accounting state coupled with `FlatSlab`:
    `osAllocated` tracks total OS-allocated blocks still owned by the heap (live + pooled). -/
structure HeapState where
  liveObjects : Nat
  liveBytes : Nat
  maxLiveBytes : Option Nat
  slab : FlatSlabState
  osAllocated : Nat

/-- Zero-leak conservation invariant: `slab` is well-formed and every OS-allocated block
    is accounted for either as a live object or as a pooled node in `FlatSlab`. -/
def HeapInv (h : HeapState) : Prop :=
  h.slab.wf ∧ h.osAllocated = h.liveObjects + h.slab.pooledCount

/-- Budget check mirroring `RtHeap::alloc_raw` (`zed/selfhost/rt/heap.zed`): executed BEFORE `pop_recycled`. -/
def budgetAllows (maxLiveBytes : Option Nat) (liveBytes size : Nat) : Bool :=
  match maxLiveBytes with
  | none => true
  | some limit => decide (liveBytes + size ≤ limit)

/-- Allocation step mirroring `RtHeap::alloc_raw`:
    checks `max_live_bytes` FIRST, then pops from `FlatSlab` (reusing with zero OS alloc)
    or allocates fresh from the OS. -/
def allocFromSlabOrOs (h : HeapState) (size freshPtr : Nat) : Option (Nat × HeapState) :=
  if budgetAllows h.maxLiveBytes h.liveBytes size then
    match h.slab.popRecycled size with
    | some (ptr, slab') =>
        some (ptr, { h with
          liveObjects := h.liveObjects + 1
          liveBytes := h.liveBytes + size
          slab := slab'
          osAllocated := h.osAllocated })
    | none =>
        some (freshPtr, { h with
          liveObjects := h.liveObjects + 1
          liveBytes := h.liveBytes + size
          slab := h.slab
          osAllocated := h.osAllocated + 1 })
  else
    none

/-- Release step mirroring `RtHeap::release_live` + `FlatSlab::try_recycle`:
    decrements `liveObjects`/`liveBytes`, then retains the block in `FlatSlab` if space permits,
    or deallocates directly to the OS (decrementing `osAllocated`). -/
def releaseLive (h : HeapState) (ptr size : Nat) : HeapState :=
  let (recycled, slab') := h.slab.tryRecycle ptr size
  { h with
    liveObjects := h.liveObjects - 1
    liveBytes := h.liveBytes - size
    slab := slab'
    osAllocated := if recycled then h.osAllocated else h.osAllocated - 1 }

/-- Heap drop mirroring `RtHeap::drop` -> `FlatSlab::drain_dealloc`:
    drains and deallocates every pooled node in all 64 buckets. -/
def dropHeap (h : HeapState) : Nat × HeapState :=
  let (freed, slab') := h.slab.drainAll
  (freed.length, { h with slab := slab', osAllocated := h.osAllocated - freed.length })

/-- OOM safety: when `liveBytes + size > limit`, `allocFromSlabOrOs` fails BEFORE touching `FlatSlab`,
    never popping or leaking a pooled node even when the target bucket is non-empty. -/
theorem oom_never_pops_or_leaks (h : HeapState) (limit size freshPtr : Nat)
    (hlim : h.maxLiveBytes = some limit) (hoom : h.liveBytes + size > limit) :
    allocFromSlabOrOs h size freshPtr = none := by
  unfold allocFromSlabOrOs budgetAllows
  rw [hlim]
  have hfalse : decide (h.liveBytes + size ≤ limit) = false := by
    simp; omega
  simp [hfalse]

/-- Push-then-pop reuse invariance: releasing a live block of eligible size into a non-full bucket
    and immediately allocating the same size returns the exact recycled pointer, preserves
    `liveObjects` and `liveBytes`, preserves `pooledCount`, and performs zero OS allocations. -/
theorem push_pop_reuse_live_invariance (h : HeapState) (ptr size freshPtr b : Nat)
    (hlive : 1 ≤ h.liveObjects) (hbytes : size ≤ h.liveBytes)
    (hb : bucketForSize size = some b) (hroom : (h.slab.buckets b).length < bucketPoolLimit)
    (hbud : ∀ lim, h.maxLiveBytes = some lim → h.liveBytes ≤ lim) :
    let h1 := releaseLive h ptr size
    ∃ h2,
      allocFromSlabOrOs h1 size freshPtr = some (ptr, h2) ∧
      h2.liveObjects = h.liveObjects ∧
      h2.liveBytes = h.liveBytes ∧
      h2.slab.pooledCount = h.slab.pooledCount ∧
      h2.osAllocated = h.osAllocated := by
  have ⟨hb_lt, _⟩ := bucketForSize_bijection_right size b hb
  have hrec : h.slab.tryRecycle ptr size = (true, h.slab.setBucket b (ptr :: h.slab.buckets b)) := by
    unfold FlatSlabState.tryRecycle
    rw [hb]
    simp [hroom]
  have hbud_ok : budgetAllows h.maxLiveBytes (h.liveBytes - size) size = true := by
    unfold budgetAllows
    cases hml : h.maxLiveBytes with
    | none => rfl
    | some lim =>
        have hle := hbud lim hml
        simp; omega
  have hpop : (h.slab.setBucket b (ptr :: h.slab.buckets b)).popRecycled size =
      some (ptr, (h.slab.setBucket b (ptr :: h.slab.buckets b)).setBucket b (h.slab.buckets b)) := by
    unfold FlatSlabState.popRecycled FlatSlabState.setBucket
    rw [hb]
    simp
  have hpool_eq :
      ((h.slab.setBucket b (ptr :: h.slab.buckets b)).setBucket b (h.slab.buckets b)).pooledCount =
      h.slab.pooledCount := by
    unfold FlatSlabState.pooledCount FlatSlabState.setBucket
    apply sumBucketLens_congr
    intro i _
    by_cases hib : i = b <;> simp [hib]
  refine ⟨{
    liveObjects := (h.liveObjects - 1) + 1
    liveBytes := (h.liveBytes - size) + size
    maxLiveBytes := h.maxLiveBytes
    slab := (h.slab.setBucket b (ptr :: h.slab.buckets b)).setBucket b (h.slab.buckets b)
    osAllocated := h.osAllocated }, ?_, by dsimp; omega, by dsimp; omega, hpool_eq, rfl⟩
  unfold releaseLive allocFromSlabOrOs
  rw [hrec]
  simp only [↓reduceIte, hbud_ok, hpop]

/-- `allocFromSlabOrOs` preserves the zero-leak conservation invariant `HeapInv`. -/
theorem alloc_preserves_heapInv (h h' : HeapState) (size freshPtr ptr : Nat)
    (hinv : HeapInv h) (halloc : allocFromSlabOrOs h size freshPtr = some (ptr, h')) :
    HeapInv h' := by
  rcases hinv with ⟨hwf, hcons⟩
  unfold allocFromSlabOrOs at halloc
  split at halloc
  · cases hpop : h.slab.popRecycled size with
    | some pair =>
        rcases pair with ⟨p, slab'⟩
        simp only [hpop, Option.some.injEq, Prod.mk.injEq] at halloc
        rcases halloc with ⟨_, rfl⟩
        have hwf' := popRecycled_preserves_wf h.slab slab' size p hwf hpop
        have hpool : slab'.pooledCount + 1 = h.slab.pooledCount := by
          unfold FlatSlabState.popRecycled at hpop
          cases hb : bucketForSize size with
          | none => simp [hb] at hpop
          | some b =>
              rw [hb] at hpop
              have ⟨hb_lt, _⟩ := bucketForSize_bijection_right size b hb
              cases hlist : h.slab.buckets b with
              | nil => simp [hlist] at hpop
              | cons q rest =>
                  simp only [hlist, Option.some.injEq, Prod.mk.injEq] at hpop
                  rcases hpop with ⟨_, rfl⟩
                  exact sumBucketLens_setBucket_pop h.slab.buckets b q rest bucketCount hb_lt hlist
        exact ⟨hwf', by dsimp; omega⟩
    | none =>
        simp only [hpop, Option.some.injEq, Prod.mk.injEq] at halloc
        rcases halloc with ⟨_, rfl⟩
        exact ⟨hwf, by dsimp; omega⟩
  · simp at halloc

/-- `releaseLive` preserves the zero-leak conservation invariant `HeapInv`. -/
theorem releaseLive_preserves_heapInv (h : HeapState) (ptr size : Nat)
    (hinv : HeapInv h) (hlive : 1 ≤ h.liveObjects) :
    HeapInv (releaseLive h ptr size) := by
  rcases hinv with ⟨hwf, hcons⟩
  unfold releaseLive
  cases hrec : h.slab.tryRecycle ptr size with
  | mk recycled slab' =>
      have hwf' : slab'.wf := by
        have h2 := tryRecycle_preserves_wf h.slab ptr size hwf
        rw [hrec] at h2
        exact h2
      cases recycled with
      | true =>
          have hpool : slab'.pooledCount = h.slab.pooledCount + 1 := by
            unfold FlatSlabState.tryRecycle at hrec
            cases hb : bucketForSize size with
            | none => simp [hb] at hrec
            | some b =>
                rw [hb] at hrec
                have ⟨hb_lt, _⟩ := bucketForSize_bijection_right size b hb
                by_cases hroom : (h.slab.buckets b).length < bucketPoolLimit
                · simp only [hroom, ↓reduceIte, Prod.mk.injEq, true_and] at hrec
                  subst hrec
                  exact sumBucketLens_setBucket_push h.slab.buckets b ptr bucketCount hb_lt
                · simp [hroom] at hrec
          exact ⟨hwf', by dsimp; omega⟩
      | false =>
          have hsame : slab' = h.slab := by
            unfold FlatSlabState.tryRecycle at hrec
            cases hb : bucketForSize size with
            | none =>
                simp [hb] at hrec
                exact hrec.symm
            | some b =>
                rw [hb] at hrec
                by_cases hroom : (h.slab.buckets b).length < bucketPoolLimit
                · simp [hroom] at hrec
                · simp only [hroom, ↓reduceIte, Prod.mk.injEq, true_and] at hrec
                  exact hrec.symm
          subst hsame
          exact ⟨hwf, by dsimp; omega⟩

/-- Full drain frees every single pooled node across all 64 buckets and leaves `FlatSlab` empty. -/
theorem drainAll_frees_all_pooled_nodes (s : FlatSlabState) :
    let (freed, s') := s.drainAll
    freed.length = s.pooledCount ∧ s'.pooledCount = 0 ∧ (∀ b, s'.buckets b = []) := by
  unfold FlatSlabState.drainAll FlatSlabState.pooledCount
  refine ⟨drainBuckets_length s.buckets bucketCount, sumBucketLens_zero_fn bucketCount, fun _ => rfl⟩

/-- Zero-leak drop theorem: when `liveObjects = 0`, `dropHeap` deallocates all `pooledCount` nodes
    and returns `osAllocated = 0` (zero leaked blocks). -/
theorem dropHeap_zero_leak (h : HeapState) (hinv : HeapInv h) (hlive0 : h.liveObjects = 0) :
    let (freedCount, h') := dropHeap h
    freedCount = h.slab.pooledCount ∧ h'.slab.pooledCount = 0 ∧ h'.osAllocated = 0 := by
  rcases hinv with ⟨_, hcons⟩
  unfold dropHeap FlatSlabState.drainAll
  have hlen : (drainBuckets h.slab.buckets bucketCount).length = h.slab.pooledCount :=
    drainBuckets_length h.slab.buckets bucketCount
  have hempty : emptySlab.pooledCount = 0 := sumBucketLens_zero_fn bucketCount
  refine ⟨hlen, hempty, by dsimp; omega⟩

/-! ## Section 4: Fail-Closed Negative Controls -/

/-- Negative control: `HEADER_SIZE` alone (`cap = 0`) is rejected by `bucketForSize`. -/
theorem neg_bucket_rejects_header_only :
    bucketForSize headerSize = none := by
  unfold bucketForSize headerSize wordSize
  decide

/-- Negative control: non-8-byte-aligned `HEADER_SIZE + 4` is rejected by `bucketForSize`. -/
theorem neg_bucket_rejects_unaligned_4 :
    bucketForSize (headerSize + 4) = none := by
  unfold bucketForSize headerSize wordSize
  decide

/-- Negative control: `cap = 65` (`HEADER_SIZE + 8 * 65`) exceeds `FLAT_SLAB_MAX_CAP` and is rejected. -/
theorem neg_bucket_rejects_cap_65 :
    bucketForSize (headerSize + 8 * 65) = none := by
  unfold bucketForSize headerSize wordSize bucketCount
  decide

/-- Negative control: 64-bit wrapping `bucketForSize64` rejects underflow inputs `0`, `24`, `31`. -/
theorem neg_bucket64_rejects_underflow :
    bucketForSize64 0 = none ∧ bucketForSize64 24 = none ∧ bucketForSize64 31 = none := by
  unfold bucketForSize64 headerSize wordSize bucketCount
  decide

/-- Negative control: tight 48-byte budget with 1 live 48-byte object and 1 pooled 48-byte node
    rejects a second 48-byte allocation (mirroring `zed/selfhost/rt/flat_slab.zed`). -/
theorem neg_oom_rejects_even_with_pooled_node :
    let pooledSlab := emptySlab.setBucket 2 [0x1000]
    let tightHeap : HeapState :=
      { liveObjects := 1, liveBytes := 48, maxLiveBytes := some 48, slab := pooledSlab, osAllocated := 2 }
    allocFromSlabOrOs tightHeap 48 0x2000 = none := by
  exact oom_never_pops_or_leaks
    { liveObjects := 1, liveBytes := 48, maxLiveBytes := some 48,
      slab := emptySlab.setBucket 2 [0x1000], osAllocated := 2 }
    48 48 0x2000 rfl (by dsimp; omega)

/-! ## Section 5: Zero-Trust Axiom Audit -/

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.bucketForSize_exact_cap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.bucketForSize_exact_cap

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.bucketForSize_eq_bucketForCap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.bucketForSize_eq_bucketForCap

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.bucketForSize_cap_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.bucketForSize_cap_zero

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.bucketForSize_cap_gt_max' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.bucketForSize_cap_gt_max

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.bucketForSize_unaligned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.bucketForSize_unaligned

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.bucketForSize_below_min' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.bucketForSize_below_min

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.bucketForSize_bijection_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.bucketForSize_bijection_left

/--
info: 'ZedVerify.FlatSlabBucketReuseSound.bucketForSize_bijection_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.bucketForSize_bijection_right

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.bucketForSize_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.bucketForSize_injective

/--
info: 'ZedVerify.FlatSlabBucketReuseSound.bucketForSize64_eq_bucketForSize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.bucketForSize64_eq_bucketForSize

/--
info: 'ZedVerify.FlatSlabBucketReuseSound.bucketForSize64_exact_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.bucketForSize64_exact_cap

/--
info: 'ZedVerify.FlatSlabBucketReuseSound.tryRecycleFlatCap_bucket_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.tryRecycleFlatCap_bucket_iff

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.encodeDeadNext_sets_bit62' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.encodeDeadNext_sets_bit62

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.encodeDeadNext_nonzero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.encodeDeadNext_nonzero

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.encodeDeadNext_never_fast_rc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.encodeDeadNext_never_fast_rc

/--
info: 'ZedVerify.FlatSlabBucketReuseSound.decode_encodeDeadNext_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.decode_encodeDeadNext_none

/--
info: 'ZedVerify.FlatSlabBucketReuseSound.decode_encodeDeadNext_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.decode_encodeDeadNext_some

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.reinit_erases_bit62_and_dead_flag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.reinit_erases_bit62_and_dead_flag

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.emptySlab_wf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.emptySlab_wf

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.tryRecycle_preserves_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.tryRecycle_preserves_wf

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.tryRecycle_rejects_full_bucket' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.tryRecycle_rejects_full_bucket

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.popRecycled_preserves_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.popRecycled_preserves_wf

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.pooledCount_le_max_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.pooledCount_le_max_total

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.oom_never_pops_or_leaks' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.oom_never_pops_or_leaks

/--
info: 'ZedVerify.FlatSlabBucketReuseSound.push_pop_reuse_live_invariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.push_pop_reuse_live_invariance

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.alloc_preserves_heapInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.alloc_preserves_heapInv

/--
info: 'ZedVerify.FlatSlabBucketReuseSound.releaseLive_preserves_heapInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.releaseLive_preserves_heapInv

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.drainAll_frees_all_pooled_nodes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.drainAll_frees_all_pooled_nodes

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.dropHeap_zero_leak' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.dropHeap_zero_leak

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.neg_bucket_rejects_header_only' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.neg_bucket_rejects_header_only

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.neg_bucket_rejects_unaligned_4' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.neg_bucket_rejects_unaligned_4

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.neg_bucket_rejects_cap_65' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.neg_bucket_rejects_cap_65

/--
info: 'ZedVerify.FlatSlabBucketReuseSound.neg_bucket64_rejects_underflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.neg_bucket64_rejects_underflow

/-- info: 'ZedVerify.FlatSlabBucketReuseSound.neg_oom_rejects_even_with_pooled_node' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBucketReuseSound.neg_oom_rejects_even_with_pooled_node

end ZedVerify.FlatSlabBucketReuseSound
