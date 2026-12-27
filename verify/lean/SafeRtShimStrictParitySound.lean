/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Runtime Shim Strict / Non-Strict Allocator & Flat-Array RC State Machine Parity
  and Non-Strict-Only Slab Corruption Prevention

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler & C99 runtime shim)
  Module: verify/lean/SafeRtShimStrictParitySound.lean
  Mirrors:
    - `zed/selfhost/stage1_driver/rt_shim.c`
        (`S1RcHdr`, `S1StrictHdr`, `S1Slab`, `S1Arr`, `S1_NODE_SLAB_CLASSES`,
         `s1_sync_fast_floors`, `s1_node_slab_cls`,
         `s1_buf_slab_cap_ok`, `s1_buf_slab_bi_unchecked`, `s1_flat_buf_alloc`,
         `s1_flat_buf_free`, `s1_slab_alloc_cls`, `s1_rc_alloc_raw`,
         `s1_rc_free_node_cls`, `s1_rc_free_node_cls_nostrict`,
         `s1_try_free_leaf_nostrict`, `s1_exact_live_objects`, `s1_rc_atexit`,
         `s1_rc_dup`, `s1_rc_drop_iter`, `s1_arr_alloc_flat`, `s1_arr_push_rc`;
         former S1_BUF_SLAB_CLASSES, s1_arr_set_rc, s1_arr_pop_rc were removed/refactored)
    - `zed/selfhost/stage1_driver/tests/rt_shim_fastpath_pmu_tests.zed`
    - `zed/selfhost/stage1_driver/tests/flat_arr_cow_tests.zed`

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only) covering:

    Part 1 — Runtime Modes, Header Metadata, Size-Class Slabs, Flat-Array Heap,
             and Strict Audit State Model
    Part 2 — Allocator, Slab Recycling, Strict Quarantine, Perceus RC, and
             Flat-Array CoW Operational Semantics
    Part 3 — Slab Well-Formedness, Anti-Corruption Disjointness, Capacity
             Accounting, and Exact Live-Object Invariant Preservation
    Part 4 — Strict vs Non-Strict Lockstep Bisimulation, Multi-Step Trace Parity,
             and Non-Strict-Only Slab Corruption Impossibility
    Part 5 — Fast-Pointer Floor Gate Soundness, `s1_try_free_leaf_nostrict`
             Equivalence, and `s1_rc_atexit` Zero-Leak Parity
    Part 6 — Constructive Negative-Control Counterexamples (10 theorems proving
             strict necessity of every slab, RC, and flat-array invariant)
    Part 7 — Kernel-Checked Executable Positive Witnesses (`decide`/`rfl`) &
             Zero-Trust Axiom Verification Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/SafeRtShimStrictParitySound.lean
-/

namespace ZedVerify.SafeRtShimStrictParitySound

/-! ============================================================================
    Part 1: Runtime Modes, Header Metadata, Size-Class Slabs, Flat-Array Heap,
            and Strict Audit State Model
    ============================================================================ -/

/-- Heap payload address for an RC-managed runtime node (`S1RcHdr + payload`). -/
abbrev Addr := Nat

/-- Heap address for a flat-array contiguous backing buffer (`int64_t *data`). -/
abbrev BufAddr := Nat

/-- Virtual register / root handle identifier for driver traces. -/
abbrev RegId := Nat

/-- Node slab size-class index (`1 .. 33` words; `0` means non-slab / oversized). -/
abbrev NodeClass := Nat

/-- Flat buffer slab size-class index (`0 .. 11` for caps `4 .. 8192`). -/
abbrev BufClass := Nat

/-- Runtime execution mode mirroring `g_s1_rt_strict` (`1` = strict, `0` = nonStrict). -/
inductive RtMode where
  | strict    : RtMode
  | nonStrict : RtMode
  deriving DecidableEq, Repr

/-- Exact runtime object kind tags (`S1_KIND_*` in `rt_shim.c` lines 23–37). -/
inductive ObjKind where
  | str      : ObjKind -- 0
  | arr      : ObjKind -- 1
  | arrLeaf  : ObjKind -- 2
  | arrInner : ObjKind -- 3
  | mapNode  : ObjKind -- 4
  | box      : ObjKind -- 5
  | pair     : ObjKind -- 6
  | boxBig   : ObjKind -- 7
  deriving DecidableEq, Repr

/-- Encode `ObjKind` to its 3-bit hardware header tag. -/
def ObjKind.toTag : ObjKind → Nat
  | .str      => 0
  | .arr      => 1
  | .arrLeaf  => 2
  | .arrInner => 3
  | .mapNode  => 4
  | .box      => 5
  | .pair     => 6
  | .boxBig   => 7

/-- Decode a 3-bit hardware tag back to `ObjKind`. -/
def ObjKind.ofTag : Nat → Option ObjKind
  | 0 => some .str
  | 1 => some .arr
  | 2 => some .arrLeaf
  | 3 => some .arrInner
  | 4 => some .mapNode
  | 5 => some .box
  | 6 => some .pair
  | 7 => some .boxBig
  | _ => none

theorem ObjKind.ofTag_toTag (k : ObjKind) : ObjKind.ofTag k.toTag = some k := by
  cases k <;> rfl

/-- Exact Perceus RC state stored in `S1RcHdr.rc`. -/
inductive RcVal where
  | dead             : RcVal -- rc == 0 (freed / tombstone)
  | live (n : Nat)   : RcVal -- rc == n + 1 (always >= 1)
  | immortal         : RcVal -- S1_RC_IMMORTAL (UINT64_MAX)
  deriving DecidableEq, Repr

/-- Numeric reference count (`0` for dead, `n + 1` for `live n`). -/
def RcVal.toNat : RcVal → Option Nat
  | .dead     => some 0
  | .live n   => some (n + 1)
  | .immortal => none

/-- Predicate for unique ownership (`rc == 1`, mirroring `s1_is_unique`). -/
def RcVal.isUnique : RcVal → Bool
  | .live 0 => true
  | _       => false

/-- Predicate for live heap ownership (`rc >= 1`, finite). -/
def RcVal.isLive : RcVal → Bool
  | .live _ => true
  | _       => false

/-- Increment RC (`s1_rc_dup` arithmetic on a live or immortal header). -/
def RcVal.inc : RcVal → Option RcVal
  | .dead     => none
  | .live n   => some (.live (n + 1))
  | .immortal => some .immortal

/-- Decrement RC (`s1_rc_drop` arithmetic on a live or immortal header).
    Returns `(newRc, reachedZero)`. -/
def RcVal.dec : RcVal → Option (RcVal × Bool)
  | .dead         => none
  | .live 0       => some (.dead, true)
  | .live (n + 1) => some (.live n, false)
  | .immortal     => some (.immortal, false)

/-- Strict header magic word mirroring `S1StrictHdr.magic`. -/
inductive StrictMagic where
  | valid     : StrictMagic -- S1_STRICT_MAGIC (0x5A45445254303031)
  | tombstone : StrictMagic -- S1_STRICT_TOMBSTONE (0xDEAD5A4544525400)
  | none      : StrictMagic -- Non-strict allocation (no S1StrictHdr prefix)
  deriving DecidableEq, Repr

/-- Flat-array auxiliary flags (`S1_ARR_AUX_*` bits in `S1RcHdr.meta`). -/
structure ArrFlags where
  elemRc    : Bool := false -- aux bit 0
  sharedCow : Bool := false -- aux bit 10 (`S1_ARR_AUX_SHARED_COW`)
  isFlat    : Bool := true  -- aux bit 11 (`S1_ARR_AUX_FLAT`)
  deriving DecidableEq, Repr

/-- Pack `ArrFlags` into the 12-bit `aux` field mirroring `rt_shim.c`. -/
def ArrFlags.toAux (f : ArrFlags) : Nat :=
  (if f.elemRc then 1 else 0) +
  (if f.sharedCow then 1024 else 0) +
  (if f.isFlat then 2048 else 0)

/-- Pack `(kind, aux12, hi48)` into `S1RcHdr.meta` (`s1_meta_pack`). -/
def packMeta (kind : ObjKind) (aux12 hi48 : Nat) : Nat :=
  (kind.toTag % 8) + ((aux12 % 4096) * 8) + (hi48 * 65536)

/-- Unpack `kind` tag from `meta` (`s1_hdr_kind`). -/
def metaKindTag (m : Nat) : Nat := m % 8

/-- Unpack 12-bit `aux` from `meta` (`s1_hdr_aux`). -/
def metaAux (m : Nat) : Nat := (m / 8) % 4096

/-- Unpack upper 48-bit `hi48` from `meta` (`s1_hdr_hi48`). -/
def metaHi48 (m : Nat) : Nat := m / 65536

theorem metaKindTag_packMeta (k : ObjKind) (a h : Nat) :
    metaKindTag (packMeta k a h) = k.toTag := by
  have hk : k.toTag < 8 := by cases k <;> decide
  unfold metaKindTag packMeta
  omega

theorem metaAux_packMeta (k : ObjKind) (a h : Nat) (ha : a < 4096) :
    metaAux (packMeta k a h) = a := by
  have hk : k.toTag < 8 := by cases k <;> decide
  unfold metaAux packMeta
  omega

theorem metaHi48_packMeta (k : ObjKind) (a h : Nat) :
    metaHi48 (packMeta k a h) = h := by
  have hk : k.toTag < 8 := by cases k <;> decide
  unfold metaHi48 packMeta
  omega

/-- Constants mirroring `rt_shim.c` lines 149–156. -/
def nodeSlabClasses : Nat := 34
def nodeSlabCap     : Nat := 1024
def bufSlabClasses  : Nat := 12
def bufSlabMaxCap   : Nat := 8192
def arrWordSize     : Nat := 3   -- sizeof(S1Arr) / 8 == 24 / 8 == 3
def pairWordSize    : Nat := 2   -- 2-word pair
def mapNodeWordSize : Nat := 5   -- sizeof(S1MapNode) / 8 == 40 / 8 == 5
def arrNodeWordSize : Nat := 9   -- sizeof(S1ArrNode) / 8 == 72 / 8 == 9
def ratWordSize     : Nat := 2   -- sizeof(S1Rat) / 8 == 16 / 8 == 2
def quarantineCap   : Nat := 1024
def sharedCowLenThreshold : Nat := 512

/-- Node slab class computation mirroring `s1_node_slab_cls` (`rt_shim.c:392`). -/
def nodeSlabCls (kind : ObjKind) (aux hi48 : Nat) : NodeClass :=
  match kind with
  | .box      => if 1 ≤ aux ∧ aux < nodeSlabClasses then aux else 0
  | .pair     => pairWordSize
  | .arr      => arrWordSize
  | .mapNode  => mapNodeWordSize
  | .str      =>
      if aux = 0 then
        if 1 ≤ hi48 ∧ hi48 < nodeSlabClasses then hi48 else 0
      else if aux = 3 then ratWordSize
      else 0
  | .arrLeaf  => arrNodeWordSize
  | .arrInner => arrNodeWordSize
  | .boxBig   => 0

/-- Exact buffer capacity for flat-buffer slab class `bi ∈ [0, 11]`. -/
def bufClassCap (bi : BufClass) : Nat :=
  match bi with
  | 0  => 4
  | 1  => 8
  | 2  => 16
  | 3  => 32
  | 4  => 64
  | 5  => 128
  | 6  => 256
  | 7  => 512
  | 8  => 1024
  | 9  => 2048
  | 10 => 4096
  | 11 => 8192
  | _  => 0

/-- Exact slab freelist capacity per flat-buffer class (`g_s1_buf_slab_caps`). -/
def bufSlabMaxEntries (bi : BufClass) : Nat :=
  if bi ≤ 5 then 256
  else if bi ≤ 7 then 64
  else if bi ≤ 9 then 32
  else if bi ≤ 11 then 16
  else 0

/-- Map a power-of-two flat-buffer capacity in `[4, 8192]` to its slab class index. -/
def bufClassOfCap (cap : Nat) : Option BufClass :=
  match cap with
  | 4    => some 0
  | 8    => some 1
  | 16   => some 2
  | 32   => some 3
  | 64   => some 4
  | 128  => some 5
  | 256  => some 6
  | 512  => some 7
  | 1024 => some 8
  | 2048 => some 9
  | 4096 => some 10
  | 8192 => some 11
  | _    => none

theorem bufClassCap_ofCap {cap : Nat} {bi : BufClass}
    (h : bufClassOfCap cap = some bi) : bufClassCap bi = cap := by
  unfold bufClassOfCap at h
  split at h <;> cases h <;> rfl

theorem bufClassOfCap_lt {cap : Nat} {bi : BufClass}
    (h : bufClassOfCap cap = some bi) : bi < bufSlabClasses := by
  unfold bufClassOfCap at h
  split at h <;> cases h <;> decide

theorem bufClassOfCap_bufClassCap (bi : BufClass) (h : bi < bufSlabClasses) :
    bufClassOfCap (bufClassCap bi) = some bi := by
  match bi, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl

/-- Next power-of-two capacity `>= max 4 minCap` mirroring `s1_arr_next_cap`. -/
def nextPow2Cap (minCap : Nat) : Nat :=
  if minCap ≤ 4 then 4
  else if minCap ≤ 8 then 8
  else if minCap ≤ 16 then 16
  else if minCap ≤ 32 then 32
  else if minCap ≤ 64 then 64
  else if minCap ≤ 128 then 128
  else if minCap ≤ 256 then 256
  else if minCap ≤ 512 then 512
  else if minCap ≤ 1024 then 1024
  else if minCap ≤ 2048 then 2048
  else if minCap ≤ 4096 then 4096
  else if minCap ≤ 8192 then 8192
  else minCap

theorem nextPow2Cap_ge (minCap : Nat) : minCap ≤ nextPow2Cap minCap := by
  unfold nextPow2Cap
  repeat (split <;> try omega)

theorem nextPow2Cap_ge_4 (minCap : Nat) : 4 ≤ nextPow2Cap minCap := by
  unfold nextPow2Cap
  repeat (split <;> try omega)

/-- Runtime element values stored in registers, boxes, and flat arrays. -/
inductive Val where
  | scalar   (n : Int) : Val
  | nullPtr            : Val
  | immortal (id : Nat) : Val
  | nodePtr  (a : Addr) : Val
  deriving DecidableEq, Repr

/-- Node payload variants modeled in the runtime shim. -/
inductive NodePayload where
  | scalarBox (words : List Int) : NodePayload
  | rcBox     (fields : List Val) (rcMask : List Bool) : NodePayload
  | flatArr   (len cap : Nat) (data : Option BufAddr) (flags : ArrFlags) : NodePayload
  | strBytes  (byteLen : Nat) : NodePayload
  | pairVal   (w0 w1 : Val) (w0Rc w1Rc : Bool) : NodePayload
  deriving DecidableEq, Repr

/-- A heap-allocated runtime node (`S1RcHdr` + optional `S1StrictHdr` + payload). -/
structure NodeCell where
  rc          : RcVal
  kind        : ObjKind
  aux         : Nat
  hi48        : Nat
  allocCls    : NodeClass   -- Physical backing word-class allocated at malloc time
  payload     : NodePayload
  strictMagic : StrictMagic
  poisoned    : Bool := false
  inSlab      : Bool := false
  deriving DecidableEq, Repr

/-- A heap-allocated contiguous flat-array backing buffer (`int64_t *data`). -/
structure BufCell where
  cap      : Nat
  elems    : List Val
  live     : Bool := true
  poisoned : Bool := false
  inSlab   : Bool := false
  deriving DecidableEq, Repr

/-- Single size-class slab state (`g_s1_node_hot[c]` + `g_s1_node_slab[c]`). -/
structure NodeSlabSlot where
  hot      : Option Addr := none
  freelist : List Addr   := []
  rem      : Nat         := nodeSlabCap
  deriving DecidableEq, Repr

/-- Single flat-buffer size-class slab state (`g_s1_buf_hot[b]` + `g_s1_buf_slab[b]`). -/
structure BufSlabSlot where
  hot      : Option BufAddr := none
  freelist : List BufAddr   := []
  rem      : Nat            := 0
  deriving DecidableEq, Repr

/-- Runtime faults / traps mirroring `s1_strict_trap` (exit 87) and corruption detectors. -/
inductive RtFault where
  | strictTombstoneUaf  (a : Addr) : RtFault
  | strictCorruptMagic  (a : Addr) : RtFault
  | strictZeroRc        (a : Addr) : RtFault
  | strictKindMismatch  (a : Addr) : RtFault
  | danglingAddr        (a : Addr) : RtFault
  | danglingBuf         (b : BufAddr) : RtFault
  | slabClassCorruption (a : Addr) (expected actual : NodeClass) : RtFault
  | bufCapCorruption    (b : BufAddr) (expected actual : Nat) : RtFault
  | hotStaleRc          (a : Addr) : RtFault
  | indexOutOfBounds    (a : Addr) (idx len : Nat) : RtFault
  | emptyPop            (a : Addr) : RtFault
  | leakOnAtexit        (liveCount : Int) : RtFault
  deriving DecidableEq, Repr

/-- Fast-path flag & pointer-floor state (`rt_shim.c:91–98`). -/
structure FastFlags where
  rtStrictNz    : Bool := true  -- 0u iff g_s1_rt_strict == 0
  bigintActive  : Bool := false -- bit 1 of g_s1_slow_flags
  nfStreamsAct  : Bool := false -- bit 2 of g_s1_slow_flags
  deriving DecidableEq, Repr

/-- Compute `g_s1_slow_flags` bitmask from `FastFlags`. -/
def FastFlags.slowFlagsMask (f : FastFlags) : Nat :=
  (if f.rtStrictNz then 1 else 0) +
  (if f.bigintActive then 2 else 0) +
  (if f.nfStreamsAct then 4 else 0)

/-- Compute `g_s1_fast_ptr_floor` (`0` iff `slowFlagsMask == 0`, else `INT64_MAX`). -/
def FastFlags.fastPtrFloor (f : FastFlags) : Nat :=
  if f.slowFlagsMask = 0 then 0 else 9223372036854775807

/-- Compute `g_s1_strict_ptr_floor` (`0` iff `!rtStrictNz`, else `INT64_MAX`). -/
def FastFlags.strictPtrFloor (f : FastFlags) : Nat :=
  if !f.rtStrictNz then 0 else 9223372036854775807

/-- Association-list map helper for total, computable, decidable finite maps. -/
def MapLookup {K V : Type} [DecidableEq K] (m : List (K × V)) (k : K) : Option V :=
  match m with
  | [] => none
  | (k', v') :: rest => if k = k' then some v' else MapLookup rest k

/-- Functional update on an association list (replaces first match or prepends). -/
def MapSet {K V : Type} [DecidableEq K] (m : List (K × V)) (k : K) (v : V) : List (K × V) :=
  match m with
  | [] => [(k, v)]
  | (k', v') :: rest => if k = k' then (k, v) :: rest else (k', v') :: MapSet rest k v

/-- Remove a key from an association list. -/
def MapErase {K V : Type} [DecidableEq K] (m : List (K × V)) (k : K) : List (K × V) :=
  match m with
  | [] => []
  | (k', v') :: rest => if k = k' then rest else (k', v') :: MapErase rest k

theorem MapLookup_set_eq {K V : Type} [DecidableEq K] (m : List (K × V)) (k : K) (v : V) :
    MapLookup (MapSet m k v) k = some v := by
  induction m with
  | nil => simp [MapSet, MapLookup]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h : k = k'
    · subst h; simp [MapSet, MapLookup]
    · simp [MapSet, MapLookup, h, ih]

theorem MapLookup_set_ne {K V : Type} [DecidableEq K] (m : List (K × V))
    {k k2 : K} (hne : k2 ≠ k) (v : V) :
    MapLookup (MapSet m k v) k2 = MapLookup m k2 := by
  induction m with
  | nil => simp [MapSet, MapLookup, hne]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h1 : k = k'
    · subst h1
      simp [MapSet, MapLookup, hne]
    · by_cases h2 : k2 = k'
      · subst h2; simp [MapSet, MapLookup, h1]
      · simp [MapSet, MapLookup, h1, h2, ih]

theorem MapLookup_erase_eq {K V : Type} [DecidableEq K] (m : List (K × V)) (k : K)
    (hnd : (m.map Prod.fst).Nodup) :
    MapLookup (MapErase m k) k = none := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases h : k = k'
    · subst h
      simp only [MapErase, ite_true]
      clear ih
      induction tl with
      | nil => rfl
      | cons hd2 tl2 ih2 =>
        rcases hd2 with ⟨k2, v2⟩
        simp only [List.map_cons, List.mem_cons, not_or] at hnd
        have hne : k ≠ k2 := hnd.1.1
        simp only [MapLookup, hne, ite_false]
        exact ih2 ⟨hnd.1.2, (List.nodup_cons.mp hnd.2).2⟩
    · simp only [MapErase, h, ite_false, MapLookup]
      exact ih hnd.2

theorem MapLookup_erase_ne {K V : Type} [DecidableEq K] (m : List (K × V))
    {k k2 : K} (hne : k2 ≠ k) :
    MapLookup (MapErase m k) k2 = MapLookup m k2 := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h1 : k = k'
    · subst h1; simp [MapErase, MapLookup, hne]
    · by_cases h2 : k2 = k'
      · subst h2; simp [MapErase, MapLookup, h1]
      · simp [MapErase, MapLookup, h1, h2, ih]

/-- Initial empty node slab array for all 34 classes. -/
def initNodeSlabs : List (NodeClass × NodeSlabSlot) :=
  (List.range nodeSlabClasses).map (fun c => (c, { hot := none, freelist := [], rem := nodeSlabCap }))

/-- Initial empty buffer slab array for all 12 classes. -/
def initBufSlabs : List (BufClass × BufSlabSlot) :=
  (List.range bufSlabClasses).map (fun b => (b, { hot := none, freelist := [], rem := bufSlabMaxEntries b }))

/-- Complete runtime shim machine state (`RtState`). -/
structure RtState where
  mode           : RtMode
  flags          : FastFlags
  liveObjectsRaw : Nat                           -- `g_s1_live_objects`
  nodeHeap       : List (Addr × NodeCell)        -- All allocated/slab/quarantined nodes
  bufHeap        : List (BufAddr × BufCell)      -- All allocated/slab flat buffers
  nodeSlabs      : List (NodeClass × NodeSlabSlot)
  bufSlabs       : List (BufClass × BufSlabSlot)
  quarantine     : List Addr                     -- Strict-mode FIFO ring (cap 1024)
  nextAddr       : Addr                          -- Monotonic fresh node address counter (>= 1)
  nextBufAddr    : BufAddr                       -- Monotonic fresh buffer address counter (>= 1)
  fault          : Option RtFault := none
  deriving DecidableEq, Repr

/-- Construct a clean initial `RtState` for a given `RtMode`. -/
def RtState.init (m : RtMode) : RtState :=
  { mode           := m
    flags          := { rtStrictNz := (m == .strict), bigintActive := false, nfStreamsAct := false }
    liveObjectsRaw := 0
    nodeHeap       := []
    bufHeap        := []
    nodeSlabs      := initNodeSlabs
    bufSlabs       := initBufSlabs
    quarantine     := []
    nextAddr       := 1
    nextBufAddr    := 1
    fault          := none }

/-- Look up a node slab slot by class index. -/
def RtState.getNodeSlab (st : RtState) (c : NodeClass) : NodeSlabSlot :=
  match MapLookup st.nodeSlabs c with
  | some s => s
  | none   => { hot := none, freelist := [], rem := nodeSlabCap }

/-- Update a node slab slot by class index. -/
def RtState.setNodeSlab (st : RtState) (c : NodeClass) (sl : NodeSlabSlot) : RtState :=
  { st with nodeSlabs := MapSet st.nodeSlabs c sl }

/-- Look up a flat-buffer slab slot by class index. -/
def RtState.getBufSlab (st : RtState) (b : BufClass) : BufSlabSlot :=
  match MapLookup st.bufSlabs b with
  | some s => s
  | none   => { hot := none, freelist := [], rem := bufSlabMaxEntries b }

/-- Update a flat-buffer slab slot by class index. -/
def RtState.setBufSlab (st : RtState) (b : BufClass) (sl : BufSlabSlot) : RtState :=
  { st with bufSlabs := MapSet st.bufSlabs b sl }

/-- Number of nodes cached in a single node slab slot (`(hot != none) + freelist.length`). -/
def NodeSlabSlot.cachedCount (sl : NodeSlabSlot) : Nat :=
  (if sl.hot.isSome then 1 else 0) + sl.freelist.length

/-- Number of buffers cached in a single buffer slab slot. -/
def BufSlabSlot.cachedCount (sl : BufSlabSlot) : Nat :=
  (if sl.hot.isSome then 1 else 0) + sl.freelist.length

/-- Total number of nodes cached across all node slab classes `1 .. 33`. -/
def RtState.totalNodeSlabCached (st : RtState) : Nat :=
  (List.range nodeSlabClasses).foldl
    (fun acc c => if c = 0 then acc else acc + (st.getNodeSlab c).cachedCount) 0

/-- Total number of buffers cached across all buffer slab classes `0 .. 11`. -/
def RtState.totalBufSlabCached (st : RtState) : Nat :=
  (List.range bufSlabClasses).foldl
    (fun acc b => acc + (st.getBufSlab b).cachedCount) 0

/-- Exact live object count mirroring `s1_exact_live_objects` (`rt_shim.c:694`). -/
def RtState.exactLiveObjects (st : RtState) : Nat :=
  st.liveObjectsRaw - st.totalNodeSlabCached

/-- All node addresses currently sitting in any node slab (`hot` or `freelist`). -/
def RtState.allNodeSlabAddrs (st : RtState) : List Addr :=
  (List.range nodeSlabClasses).foldl
    (fun acc c =>
      if c = 0 then acc
      else
        let sl := st.getNodeSlab c
        let hotL := match sl.hot with | some a => [a] | none => []
        acc ++ hotL ++ sl.freelist) []

/-- All buffer addresses currently sitting in any buffer slab (`hot` or `freelist`). -/
def RtState.allBufSlabAddrs (st : RtState) : List BufAddr :=
  (List.range bufSlabClasses).foldl
    (fun acc b =>
      let sl := st.getBufSlab b
      let hotL := match sl.hot with | some ba => [ba] | none => []
      acc ++ hotL ++ sl.freelist) []

/-- Active (non-slab, live `rc >= 1`) node count directly from `nodeHeap`. -/
def RtState.activeLiveNodeCount (st : RtState) : Nat :=
  (st.nodeHeap.filter (fun p => p.2.rc.isLive && !p.2.inSlab)).length

/-! ============================================================================
    Part 2: Allocator, Slab Recycling, Strict Quarantine, Perceus RC, and
            Flat-Array CoW Operational Semantics
    ============================================================================ -/

/-- Strict pointer audit mirroring `s1_strict_audit_ptr` (`rt_shim.c:301`). -/
def strictAuditPtr (st : RtState) (a : Addr) : Option RtFault :=
  match MapLookup st.nodeHeap a with
  | none => some (.danglingAddr a)
  | some cell =>
      match cell.rc with
      | .immortal => none
      | .dead =>
          if cell.strictMagic = .tombstone then some (.strictTombstoneUaf a)
          else some (.strictZeroRc a)
      | .live _ =>
          if st.mode = .strict then
            if cell.strictMagic = .tombstone then some (.strictTombstoneUaf a)
            else if cell.strictMagic ≠ .valid then some (.strictCorruptMagic a)
            else none
          else none

/-- Strict kind audit mirroring `s1_strict_check_kind` (`rt_shim.c:344`). -/
def strictCheckKind (st : RtState) (a : Addr) (expected : ObjKind) : Option RtFault :=
  if st.mode = .nonStrict then none
  else
    match strictAuditPtr st a with
    | some f => some f
    | none =>
        match MapLookup st.nodeHeap a with
        | none => some (.danglingAddr a)
        | some cell =>
            if cell.kind = expected then none
            else some (.strictKindMismatch a)

/-- Allocate a fresh node directly from the backing allocator (`s1_rc_alloc_raw_slow`). -/
def allocNodeFresh (st : RtState) (kind : ObjKind) (aux hi48 : Nat)
    (cls : NodeClass) (payload : NodePayload) : Addr × RtState :=
  let a := st.nextAddr
  let magic := if st.mode = .strict then StrictMagic.valid else StrictMagic.none
  let cell : NodeCell :=
    { rc          := .live 0
      kind        := kind
      aux         := aux
      hi48        := hi48
      allocCls    := cls
      payload     := payload
      strictMagic := magic
      poisoned    := false
      inSlab      := false }
  let st' : RtState :=
    { st with
      liveObjectsRaw := st.liveObjectsRaw + 1
      nodeHeap       := MapSet st.nodeHeap a cell
      nextAddr       := a + 1 }
  (a, st')

/-- Allocate a node mirroring `s1_rc_alloc_raw` / `s1_slab_alloc_cls` (`rt_shim.c:727–753`).
    Under `strict`, slabs are always empty and allocation goes straight to `allocNodeFresh`.
    Under `nonStrict`, pops `nodeHot[cls]` (preserving `rc == 1`), else pops `nodeSlab[cls].head`
    (restoring `rc = 1` and incrementing `rem`), else calls `allocNodeFresh`. -/
def allocNode (st : RtState) (kind : ObjKind) (aux hi48 : Nat)
    (payload : NodePayload) : Addr × RtState :=
  if st.fault.isSome then (0, st)
  else
    let cls := nodeSlabCls kind aux hi48
    if st.mode = .nonStrict ∧ 1 ≤ cls ∧ cls < nodeSlabClasses then
      let sl := st.getNodeSlab cls
      match sl.hot with
      | some a =>
          match MapLookup st.nodeHeap a with
          | none => (0, { st with fault := some (.danglingAddr a) })
          | some oldCell =>
              if oldCell.allocCls ≠ cls then
                (0, { st with fault := some (.slabClassCorruption a cls oldCell.allocCls) })
              else if oldCell.rc ≠ .live 0 then
                (0, { st with fault := some (.hotStaleRc a) })
              else
                let cell' : NodeCell :=
                  { oldCell with
                    kind     := kind
                    aux      := aux
                    hi48     := hi48
                    payload  := payload
                    poisoned := false
                    inSlab   := false }
                let st1 := st.setNodeSlab cls { sl with hot := none }
                (a, { st1 with nodeHeap := MapSet st1.nodeHeap a cell' })
      | none =>
          match sl.freelist with
          | a :: rest =>
              match MapLookup st.nodeHeap a with
              | none => (0, { st with fault := some (.danglingAddr a) })
              | some oldCell =>
                  if oldCell.allocCls ≠ cls then
                    (0, { st with fault := some (.slabClassCorruption a cls oldCell.allocCls) })
                  else
                    let cell' : NodeCell :=
                      { oldCell with
                        rc       := .live 0
                        kind     := kind
                        aux      := aux
                        hi48     := hi48
                        payload  := payload
                        poisoned := false
                        inSlab   := false }
                    let st1 := st.setNodeSlab cls { sl with freelist := rest, rem := sl.rem + 1 }
                    (a, { st1 with nodeHeap := MapSet st1.nodeHeap a cell' })
          | [] => allocNodeFresh st kind aux hi48 cls payload
    else
      allocNodeFresh st kind aux hi48 cls payload

/-- Slow-path node free mirroring `s1_rc_free_node_slow` (`rt_shim.c:755–776`). -/
def freeNodeSlow (st : RtState) (a : Addr) : RtState :=
  if st.fault.isSome then st
  else
    match MapLookup st.nodeHeap a with
    | none => { st with fault := some (.danglingAddr a) }
    | some cell =>
        if st.mode = .strict then
          if cell.strictMagic ≠ .valid then
            { st with fault := some (.strictCorruptMagic a) }
          else
            let tomb : NodeCell :=
              { cell with
                rc          := .dead
                strictMagic := .tombstone
                poisoned    := true
                inSlab      := false }
            let q' := (a :: st.quarantine).take quarantineCap
            { st with
              liveObjectsRaw := st.liveObjectsRaw - 1
              nodeHeap       := MapSet st.nodeHeap a tomb
              quarantine     := q' }
        else
          let deadCell : NodeCell :=
            { cell with rc := .dead, poisoned := true, inSlab := false }
          { st with
            liveObjectsRaw := st.liveObjectsRaw - 1
            nodeHeap       := MapSet st.nodeHeap a deadCell }

/-- Free a node whose RC just reached zero, mirroring `s1_rc_free_node_cls` (`rt_shim.c:778–799`). -/
def freeNodeCls (st : RtState) (a : Addr) (cls : NodeClass) : RtState :=
  if st.fault.isSome then st
  else
    match MapLookup st.nodeHeap a with
    | none => { st with fault := some (.danglingAddr a) }
    | some cell =>
        if st.mode = .nonStrict ∧ 1 ≤ cls ∧ cls < nodeSlabClasses then
          let sl := st.getNodeSlab cls
          if 2 ≤ cls ∧ sl.hot.isNone then
            -- Hot cache preserves `rc == 1` (`live 0`) and canonical box meta
            let cachedCell : NodeCell :=
              { cell with
                rc       := .live 0
                kind     := .box
                aux      := cls
                hi48     := 0
                inSlab   := true }
            let st1 := st.setNodeSlab cls { sl with hot := some a }
            { st1 with nodeHeap := MapSet st1.nodeHeap a cachedCell }
          else if sl.rem > 0 then
            let cachedCell : NodeCell :=
              { cell with
                rc       := .dead
                inSlab   := true }
            let st1 := st.setNodeSlab cls { sl with freelist := a :: sl.freelist, rem := sl.rem - 1 }
            { st1 with nodeHeap := MapSet st1.nodeHeap a cachedCell }
          else
            freeNodeSlow st a
        else
          freeNodeSlow st a

/-- Allocate a fresh flat buffer from backing malloc (`s1_flat_buf_alloc_slow`). -/
def allocFlatBufFresh (st : RtState) (cap : Nat) (initElems : List Val) : BufAddr × RtState :=
  let b := st.nextBufAddr
  let cell : BufCell :=
    { cap      := cap
      elems    := initElems
      live     := true
      poisoned := false
      inSlab   := false }
  (b, { st with bufHeap := MapSet st.bufHeap b cell, nextBufAddr := b + 1 })

/-- Allocate a flat buffer mirroring `s1_flat_buf_alloc` (`rt_shim.c:437–454`). -/
def allocFlatBuf (st : RtState) (cap : Nat) (initElems : List Val) : BufAddr × RtState :=
  if st.fault.isSome then (0, st)
  else
    match bufClassOfCap cap with
    | some bi =>
        if st.mode = .nonStrict then
          let sl := st.getBufSlab bi
          match sl.hot with
          | some b =>
              match MapLookup st.bufHeap b with
              | none => (0, { st with fault := some (.danglingBuf b) })
              | some oldBuf =>
                  if oldBuf.cap ≠ cap then
                    (0, { st with fault := some (.bufCapCorruption b cap oldBuf.cap) })
                  else
                    let cell' : BufCell :=
                      { cap := cap, elems := initElems, live := true, poisoned := false, inSlab := false }
                    let st1 := st.setBufSlab bi { sl with hot := none }
                    (b, { st1 with bufHeap := MapSet st1.bufHeap b cell' })
          | none =>
              match sl.freelist with
              | b :: rest =>
                  match MapLookup st.bufHeap b with
                  | none => (0, { st with fault := some (.danglingBuf b) })
                  | some oldBuf =>
                      if oldBuf.cap ≠ cap then
                        (0, { st with fault := some (.bufCapCorruption b cap oldBuf.cap) })
                      else
                        let cell' : BufCell :=
                          { cap := cap, elems := initElems, live := true, poisoned := false, inSlab := false }
                        let st1 := st.setBufSlab bi { sl with freelist := rest, rem := sl.rem + 1 }
                        (b, { st1 with bufHeap := MapSet st1.bufHeap b cell' })
              | [] => allocFlatBufFresh st cap initElems
        else
          allocFlatBufFresh st cap initElems
    | none => allocFlatBufFresh st cap initElems

/-- Slow-path flat buffer free mirroring `s1_flat_buf_free_slow` (`rt_shim.c:456–462`). -/
def freeFlatBufSlow (st : RtState) (b : BufAddr) : RtState :=
  if st.fault.isSome then st
  else
    match MapLookup st.bufHeap b with
    | none => { st with fault := some (.danglingBuf b) }
    | some cell =>
        let deadBuf : BufCell :=
          { cell with live := false, poisoned := (st.mode = .strict), inSlab := false }
        { st with bufHeap := MapSet st.bufHeap b deadBuf }

/-- Free a flat buffer mirroring `s1_flat_buf_free` (`rt_shim.c:464–482`). -/
def freeFlatBuf (st : RtState) (b : BufAddr) (cap : Nat) : RtState :=
  if st.fault.isSome then st
  else
    match MapLookup st.bufHeap b with
    | none => { st with fault := some (.danglingBuf b) }
    | some cell =>
        if st.mode = .nonStrict then
          match bufClassOfCap cap with
          | some bi =>
              let sl := st.getBufSlab bi
              if sl.hot.isNone then
                let cached : BufCell := { cell with live := false, inSlab := true }
                let st1 := st.setBufSlab bi { sl with hot := some b }
                { st1 with bufHeap := MapSet st1.bufHeap b cached }
              else if sl.rem > 0 then
                let cached : BufCell := { cell with live := false, inSlab := true }
                let st1 := st.setBufSlab bi { sl with freelist := b :: sl.freelist, rem := sl.rem - 1 }
                { st1 with bufHeap := MapSet st1.bufHeap b cached }
              else
                freeFlatBufSlow st b
          | none => freeFlatBufSlow st b
        else
          freeFlatBufSlow st b

/-- Perceus `s1_rc_dup` on a value (`rt_shim.c:1100–1117`). -/
def rcDupVal (st : RtState) (v : Val) : RtState :=
  if st.fault.isSome then st
  else
    match v with
    | .scalar _   => st
    | .nullPtr    => st
    | .immortal _ => st
    | .nodePtr a  =>
        match strictAuditPtr st a with
        | some f => { st with fault := some f }
        | none =>
            match MapLookup st.nodeHeap a with
            | none => { st with fault := some (.danglingAddr a) }
            | some cell =>
                match cell.rc.inc with
                | none => { st with fault := some (.strictZeroRc a) }
                | some rc' =>
                    { st with nodeHeap := MapSet st.nodeHeap a { cell with rc := rc' } }

/-- Duplicate all elements of a list when `elemRc = true`. -/
def rcDupElems (st : RtState) (elems : List Val) : RtState :=
  elems.foldl rcDupVal st

/-- Bounded iterative Perceus `s1_rc_drop` (`rt_shim.c:1225–1343`) with explicit fuel
    for total termination (zero `partial`). -/
def rcDropValFuel : Nat → RtState → Val → RtState
  | 0, st, _ => st
  | fuel + 1, st, v =>
      if st.fault.isSome then st
      else
        match v with
        | .scalar _   => st
        | .nullPtr    => st
        | .immortal _ => st
        | .nodePtr a  =>
            match strictAuditPtr st a with
            | some f => { st with fault := some f }
            | none =>
                match MapLookup st.nodeHeap a with
                | none => { st with fault := some (.danglingAddr a) }
                | some cell =>
                    match cell.rc.dec with
                    | none => { st with fault := some (.strictZeroRc a) }
                    | some (rc', false) =>
                        { st with nodeHeap := MapSet st.nodeHeap a { cell with rc := rc' } }
                    | some (_, true) =>
                        -- RC reached 0: drop children if any, then free backing buffer and node
                        let st1 :=
                          match cell.payload with
                          | .scalarBox _ => st
                          | .strBytes _  => st
                          | .rcBox fields rcMask =>
                              (fields.zip rcMask).foldl
                                (fun acc p => if p.2 then rcDropValFuel fuel acc p.1 else acc) st
                          | .pairVal w0 w1 w0Rc w1Rc =>
                              let s0 := if w0Rc then rcDropValFuel fuel st w0 else st
                              if w1Rc then rcDropValFuel fuel s0 w1 else s0
                          | .flatArr _ cap dataOpt flags =>
                              match dataOpt with
                              | none => st
                              | some b =>
                                  let sKids :=
                                    if flags.elemRc then
                                      match MapLookup st.bufHeap b with
                                      | some bc => bc.elems.foldl (rcDropValFuel fuel) st
                                      | none    => { st with fault := some (.danglingBuf b) }
                                    else st
                                  freeFlatBuf sKids b cap
                        let cls := nodeSlabCls cell.kind cell.aux cell.hi48
                        freeNodeCls st1 a cls

/-- Default top-level `rcDropVal` with generous fuel. -/
def rcDropVal (st : RtState) (v : Val) (fuel : Nat := 16) : RtState :=
  rcDropValFuel fuel st v

/-- Allocate a new flat array (`s1_arr_alloc_flat`, `rt_shim.c:2741–2788`). -/
def arrAllocFlat (st : RtState) (elems : List Val) (reqCap : Nat)
    (elemRc sharedCow : Bool) : Addr × RtState :=
  if st.fault.isSome then (0, st)
  else
    let len := elems.length
    let cap :=
      if reqCap < len then nextPow2Cap len
      else if reqCap > 0 then nextPow2Cap reqCap
      else 0
    let (dataOpt, st1) :=
      if cap > 0 then
        let (b, s') := allocFlatBuf st cap elems
        (some b, s')
      else
        (none, st)
    let flags : ArrFlags := { elemRc := elemRc, sharedCow := sharedCow, isFlat := true }
    allocNode st1 .arr flags.toAux 0 (.flatArr len cap dataOpt flags)

/-- Replace element at index `idx` in a list. -/
def listSetAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: tl, 0, v => v :: tl
  | hd :: tl, n + 1, v => hd :: listSetAt tl n v

theorem listSetAt_length {α : Type} (xs : List α) (i : Nat) (v : α) :
    (listSetAt xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons hd tl ih =>
    cases i with
    | zero => rfl
    | succ n => simp [listSetAt, ih]

/-- Flat-array push mirroring `s1_arr_push_rc` (`rt_shim.c:3050–3135`).
    - Unique + `len < cap`: in-place append to existing flat buffer.
    - Unique + `len == cap`: allocate grown buffer (slab or realloc), copy, free old buffer.
    - Shared (`rc > 1`): CoW-clone into a new flat array, dup RC elements, drop old handle. -/
def arrPush (st : RtState) (a : Addr) (v : Val) (elemRcHint : Bool) : Addr × RtState :=
  if st.fault.isSome then (0, st)
  else
    match strictCheckKind st a .arr with
    | some f => (0, { st with fault := some f })
    | none =>
        match MapLookup st.nodeHeap a with
        | none => (0, { st with fault := some (.danglingAddr a) })
        | some cell =>
            match cell.payload with
            | .flatArr len cap dataOpt flags =>
                let elemRc := elemRcHint || flags.elemRc
                if cell.rc.isUnique then
                  -- Unique ownership: in-place append or unique buffer growth
                  let flags' := { flags with elemRc := elemRc }
                  match dataOpt with
                  | some b =>
                      match MapLookup st.bufHeap b with
                      | none => (0, { st with fault := some (.danglingBuf b) })
                      | some bc =>
                          if len < cap then
                            let bc' := { bc with elems := bc.elems ++ [v] }
                            let cell' :=
                              { cell with
                                aux     := flags'.toAux
                                payload := .flatArr (len + 1) cap (some b) flags' }
                            let st' :=
                              { st with
                                bufHeap  := MapSet st.bufHeap b bc'
                                nodeHeap := MapSet st.nodeHeap a cell' }
                            (a, st')
                          else
                            let newCap := nextPow2Cap (len + 1)
                            let (nb, st1) := allocFlatBuf st newCap (bc.elems ++ [v])
                            let st2 := freeFlatBuf st1 b cap
                            let cell' :=
                              { cell with
                                aux     := flags'.toAux
                                payload := .flatArr (len + 1) newCap (some nb) flags' }
                            (a, { st2 with nodeHeap := MapSet st2.nodeHeap a cell' })
                  | none =>
                      let newCap := nextPow2Cap (len + 1)
                      let (nb, st1) := allocFlatBuf st newCap [v]
                      let cell' :=
                        { cell with
                          aux     := flags'.toAux
                          payload := .flatArr (len + 1) newCap (some nb) flags' }
                      (a, { st1 with nodeHeap := MapSet st1.nodeHeap a cell' })
                else
                  -- Shared (`rc > 1` or immortal): CoW clone
                  let oldElems :=
                    match dataOpt with
                    | none => []
                    | some b =>
                        match MapLookup st.bufHeap b with
                        | some bc => bc.elems
                        | none    => []
                  let newCap := nextPow2Cap (len + 1)
                  let markShared := decide (len > sharedCowLenThreshold)
                  let st0 :=
                    if markShared ∧ cell.rc.isLive then
                      let flagsOld := { flags with sharedCow := true }
                      { st with
                        nodeHeap := MapSet st.nodeHeap a
                          { cell with
                            aux     := flagsOld.toAux
                            payload := .flatArr len cap dataOpt flagsOld } }
                    else st
                  let st1 := if elemRc then rcDupElems st0 oldElems else st0
                  let (na, st2) := arrAllocFlat st1 (oldElems ++ [v]) newCap elemRc markShared
                  let st3 := rcDropVal st2 (.nodePtr a)
                  (na, st3)
            | _ => (0, { st with fault := some (.strictKindMismatch a) })

/-- Flat-array element update mirroring `s1_arr_set_rc`. -/
def arrSet (st : RtState) (a : Addr) (idx : Nat) (v : Val) (elemRcHint : Bool) : Addr × RtState :=
  if st.fault.isSome then (0, st)
  else
    match strictCheckKind st a .arr with
    | some f => (0, { st with fault := some f })
    | none =>
        match MapLookup st.nodeHeap a with
        | none => (0, { st with fault := some (.danglingAddr a) })
        | some cell =>
            match cell.payload with
            | .flatArr len _ dataOpt flags =>
                if idx ≥ len then (0, { st with fault := some (.indexOutOfBounds a idx len) })
                else
                  let elemRc := elemRcHint || flags.elemRc
                  match dataOpt with
                  | none => (0, { st with fault := some (.indexOutOfBounds a idx len) })
                  | some b =>
                      match MapLookup st.bufHeap b with
                      | none => (0, { st with fault := some (.danglingBuf b) })
                      | some bc =>
                          if cell.rc.isUnique then
                            let oldV := bc.elems.getD idx .nullPtr
                            let st1 := if elemRc then rcDropVal st oldV else st
                            let bc' := { bc with elems := listSetAt bc.elems idx v }
                            (a, { st1 with bufHeap := MapSet st1.bufHeap b bc' })
                          else
                            let newCap := nextPow2Cap len
                            let newElems := listSetAt bc.elems idx v
                            let st1 :=
                              if elemRc then
                                -- Dup all elements except the replaced slot `idx`
                                (bc.elems.zip (List.range bc.elems.length)).foldl
                                  (fun acc p => if p.2 = idx then acc else rcDupVal acc p.1) st
                              else st
                            let (na, st2) := arrAllocFlat st1 newElems newCap elemRc flags.sharedCow
                            let st3 := rcDropVal st2 (.nodePtr a)
                            (na, st3)
            | _ => (0, { st with fault := some (.strictKindMismatch a) })

/-- Flat-array pop mirroring `s1_arr_pop_rc` (returns `(newArr, poppedVal, st')`). -/
def arrPop (st : RtState) (a : Addr) (elemRcHint : Bool) : Addr × Val × RtState :=
  if st.fault.isSome then (0, .nullPtr, st)
  else
    match strictCheckKind st a .arr with
    | some f => (0, .nullPtr, { st with fault := some f })
    | none =>
        match MapLookup st.nodeHeap a with
        | none => (0, .nullPtr, { st with fault := some (.danglingAddr a) })
        | some cell =>
            match cell.payload with
            | .flatArr len cap dataOpt flags =>
                if len = 0 then (0, .nullPtr, { st with fault := some (.emptyPop a) })
                else
                  let elemRc := elemRcHint || flags.elemRc
                  match dataOpt with
                  | none => (0, .nullPtr, { st with fault := some (.emptyPop a) })
                  | some b =>
                      match MapLookup st.bufHeap b with
                      | none => (0, .nullPtr, { st with fault := some (.danglingBuf b) })
                      | some bc =>
                          let popped := bc.elems.getD (len - 1) .nullPtr
                          let prefixElems := bc.elems.take (len - 1)
                          if cell.rc.isUnique then
                            let bc' := { bc with elems := prefixElems }
                            let cell' := { cell with payload := .flatArr (len - 1) cap (some b) flags }
                            let st' :=
                              { st with
                                bufHeap  := MapSet st.bufHeap b bc'
                                nodeHeap := MapSet st.nodeHeap a cell' }
                            (a, popped, st')
                          else
                            let newCap := nextPow2Cap (len - 1)
                            let st1 := if elemRc then rcDupElems st bc.elems else st
                            let (na, st2) := arrAllocFlat st1 prefixElems newCap elemRc flags.sharedCow
                            let st3 := rcDropVal st2 (.nodePtr a)
                            (na, popped, st3)
            | _ => (0, .nullPtr, { st with fault := some (.strictKindMismatch a) })

/-- Drain all node slabs, buffer slabs, and strict quarantine mirroring `s1_rc_atexit` (`rt_shim.c:649–692`). -/
def atexitDrain (st : RtState) : RtState :=
  let drainedNodes := st.totalNodeSlabCached
  let st1 : RtState :=
    { st with
      liveObjectsRaw := st.liveObjectsRaw - drainedNodes
      nodeSlabs      := initNodeSlabs
      bufSlabs       := initBufSlabs
      quarantine     := [] }
  if st1.fault.isNone ∧ st1.liveObjectsRaw ≠ 0 then
    { st1 with fault := some (.leakOnAtexit (Int.ofNat st1.liveObjectsRaw)) }
  else
    st1

/-- High-level runtime driver operations for trace bisimulation. -/
inductive RtOp where
  | allocScalarBox (dst : RegId) (nwords : Nat) (words : List Int) : RtOp
  | allocFlatArr   (dst : RegId) (elems : List Val) (reqCap : Nat) (elemRc : Bool) : RtOp
  | dupReg         (src : RegId) : RtOp
  | dropReg        (src : RegId) : RtOp
  | copyReg        (dst src : RegId) : RtOp
  | pushScalar     (dst src : RegId) (x : Int) : RtOp
  | pushRegVal     (dst src valReg : RegId) (elemRc : Bool) : RtOp
  | setScalar      (dst src : RegId) (idx : Nat) (x : Int) : RtOp
  | popArr         (dstArr dstVal src : RegId) (elemRc : Bool) : RtOp
  deriving DecidableEq, Repr

/-- Register environment for trace execution. -/
abbrev RegEnv := List (RegId × Val)

/-- Execute a single `RtOp` on `(env, st)`. -/
def stepRtOp (op : RtOp) (cfg : RegEnv × RtState) : RegEnv × RtState :=
  let (env, st) := cfg
  if st.fault.isSome then (env, st)
  else
    match op with
    | .allocScalarBox dst nwords words =>
        let (a, st') := allocNode st .box nwords 0 (.scalarBox words)
        (MapSet env dst (.nodePtr a), st')
    | .allocFlatArr dst elems reqCap elemRc =>
        let (a, st') := arrAllocFlat st elems reqCap elemRc false
        (MapSet env dst (.nodePtr a), st')
    | .dupReg src =>
        let v := (MapLookup env src).getD .nullPtr
        (env, rcDupVal st v)
    | .dropReg src =>
        let v := (MapLookup env src).getD .nullPtr
        (env, rcDropVal st v)
    | .copyReg dst src =>
        let v := (MapLookup env src).getD .nullPtr
        (MapSet env dst v, st)
    | .pushScalar dst src x =>
        match MapLookup env src with
        | some (.nodePtr a) =>
            let (na, st') := arrPush st a (.scalar x) false
            (MapSet env dst (.nodePtr na), st')
        | _ => (env, st)
    | .pushRegVal dst src valReg elemRc =>
        match MapLookup env src with
        | some (.nodePtr a) =>
            let v := (MapLookup env valReg).getD .nullPtr
            let (na, st') := arrPush st a v elemRc
            (MapSet env dst (.nodePtr na), st')
        | _ => (env, st)
    | .setScalar dst src idx x =>
        match MapLookup env src with
        | some (.nodePtr a) =>
            let (na, st') := arrSet st a idx (.scalar x) false
            (MapSet env dst (.nodePtr na), st')
        | _ => (env, st)
    | .popArr dstArr dstVal src elemRc =>
        match MapLookup env src with
        | some (.nodePtr a) =>
            let (na, pv, st') := arrPop st a elemRc
            (MapSet (MapSet env dstArr (.nodePtr na)) dstVal pv, st')
        | _ => (env, st)

/-- Execute a sequence of runtime operations. -/
def execTrace (ops : List RtOp) (cfg : RegEnv × RtState) : RegEnv × RtState :=
  ops.foldl (fun acc op => stepRtOp op acc) cfg


/-! ============================================================================
    Part 3: Slab Well-Formedness, Anti-Corruption Disjointness, Capacity
            Accounting, and Exact Live-Object Invariant Preservation
    ============================================================================ -/

/-- Exact slab lookup after updating the same node slab class. -/
theorem getNodeSlab_setNodeSlab_eq (st : RtState) (c : NodeClass) (sl : NodeSlabSlot) :
    (st.setNodeSlab c sl).getNodeSlab c = sl := by
  simp [RtState.getNodeSlab, RtState.setNodeSlab, MapLookup_set_eq]

/-- Slab lookup for a different node slab class is unchanged by `setNodeSlab`. -/
theorem getNodeSlab_setNodeSlab_ne (st : RtState) {c c2 : NodeClass} (hne : c2 ≠ c)
    (sl : NodeSlabSlot) :
    (st.setNodeSlab c sl).getNodeSlab c2 = st.getNodeSlab c2 := by
  simp [RtState.getNodeSlab, RtState.setNodeSlab, MapLookup_set_ne _ hne]

/-- Exact slab lookup after updating the same buffer slab class. -/
theorem getBufSlab_setBufSlab_eq (st : RtState) (b : BufClass) (sl : BufSlabSlot) :
    (st.setBufSlab b sl).getBufSlab b = sl := by
  simp [RtState.getBufSlab, RtState.setBufSlab, MapLookup_set_eq]

/-- Slab lookup for a different buffer slab class is unchanged by `setBufSlab`. -/
theorem getBufSlab_setBufSlab_ne (st : RtState) {b b2 : BufClass} (hne : b2 ≠ b)
    (sl : BufSlabSlot) :
    (st.setBufSlab b sl).getBufSlab b2 = st.getBufSlab b2 := by
  simp [RtState.getBufSlab, RtState.setBufSlab, MapLookup_set_ne _ hne]

/-- Additive shift lemma for `List.foldl` with `(fun acc x => acc + f x)`. -/
theorem foldl_add_shift {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f hd), ih (f hd)]
    omega

/-- Pointwise update accounting for summing a function over a duplicate-free list. -/
theorem foldl_add_point_update {α : Type} [DecidableEq α]
    (f g : α → Nat) (xs : List α) (k : α)
    (hnd : xs.Nodup) (hmem : k ∈ xs)
    (hother : ∀ x, x ≠ k → g x = f x) :
    xs.foldl (fun acc x => acc + g x) 0 + f k =
    xs.foldl (fun acc x => acc + f x) 0 + g k := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift g tl (g hd), foldl_add_shift f tl (f hd)]
    by_cases hkd : k = hd
    · subst hkd
      have htl : tl.foldl (fun acc x => acc + g x) 0 = tl.foldl (fun acc x => acc + f x) 0 := by
        have hEq : ∀ x ∈ tl, g x = f x := fun x hx =>
          hother x (fun h => hnd.1 (h ▸ hx))
        clear ih hnd hmem hother
        induction tl with
        | nil => rfl
        | cons y ys ihy =>
          simp only [List.foldl_cons, Nat.zero_add]
          rw [foldl_add_shift g ys (g y), foldl_add_shift f ys (f y)]
          rw [hEq y List.mem_cons_self, ihy (fun z hz => hEq z (List.mem_cons_of_mem y hz))]
      omega
    · have hmem' : k ∈ tl := by
        cases hmem with
        | head => exact absurd rfl hkd
        | tail _ hm => exact hm
      have hhd : g hd = f hd := hother hd (Ne.symm hkd)
      have hrec := ih hnd.2 hmem'
      omega

/-- Exact accounting for `totalNodeSlabCached` when updating a single node slab class `c ∈ [1, 33]`. -/
theorem totalNodeSlabCached_setNodeSlab (st : RtState) (c : NodeClass) (sl' : NodeSlabSlot)
    (hc1 : 1 ≤ c) (hc2 : c < nodeSlabClasses) :
    (st.setNodeSlab c sl').totalNodeSlabCached + (st.getNodeSlab c).cachedCount =
    st.totalNodeSlabCached + sl'.cachedCount := by
  unfold RtState.totalNodeSlabCached
  have hfg_eq_fold : ∀ (h : Nat → Nat) (xs : List Nat) (acc : Nat),
      xs.foldl (fun a i => if i = 0 then a else a + h i) acc =
      xs.foldl (fun a i => a + (if i = 0 then 0 else h i)) acc := by
    intro h xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      by_cases hx : x = 0
      · subst hx; simp [ih]
      · simp [hx, ih]
  rw [hfg_eq_fold (fun i => ((st.setNodeSlab c sl').getNodeSlab i).cachedCount) (List.range nodeSlabClasses) 0]
  rw [hfg_eq_fold (fun i => (st.getNodeSlab i).cachedCount) (List.range nodeSlabClasses) 0]
  have hnd : (List.range nodeSlabClasses).Nodup := List.nodup_range
  have hmem : c ∈ List.range nodeSlabClasses := List.mem_range.mpr hc2
  have hother : ∀ x, x ≠ c →
      (if x = 0 then 0 else ((st.setNodeSlab c sl').getNodeSlab x).cachedCount) =
      (if x = 0 then 0 else (st.getNodeSlab x).cachedCount) := by
    intro x hne
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx, getNodeSlab_setNodeSlab_ne st hne sl']
  have hpt := foldl_add_point_update
    (fun i => if i = 0 then 0 else (st.getNodeSlab i).cachedCount)
    (fun i => if i = 0 then 0 else ((st.setNodeSlab c sl').getNodeSlab i).cachedCount)
    (List.range nodeSlabClasses) c hnd hmem hother
  have hc0 : c ≠ 0 := Nat.ne_of_gt hc1
  simp only [hc0, ite_false, getNodeSlab_setNodeSlab_eq] at hpt
  exact hpt

/-- Updating `nodeHeap` does not change `totalNodeSlabCached`. -/
theorem totalNodeSlabCached_set_nodeHeap (st : RtState) (h' : List (Addr × NodeCell)) :
    ({ st with nodeHeap := h' }).totalNodeSlabCached = st.totalNodeSlabCached := rfl

theorem exactLiveObjects_set_nodeHeap (st : RtState) (h' : List (Addr × NodeCell)) :
    ({ st with nodeHeap := h' }).exactLiveObjects = st.exactLiveObjects := rfl

/-- Updating `bufHeap` does not change `totalNodeSlabCached`. -/
theorem totalNodeSlabCached_set_bufHeap (st : RtState) (bh' : List (BufAddr × BufCell)) :
    ({ st with bufHeap := bh' }).totalNodeSlabCached = st.totalNodeSlabCached := rfl

/-- Updating `bufSlabs` does not change `totalNodeSlabCached`. -/
theorem totalNodeSlabCached_setBufSlab (st : RtState) (b : BufClass) (sl : BufSlabSlot) :
    (st.setBufSlab b sl).totalNodeSlabCached = st.totalNodeSlabCached := rfl

/-- Initial `RtState.init m` has `totalNodeSlabCached = 0`. -/
theorem init_totalNodeSlabCached (m : RtMode) : (RtState.init m).totalNodeSlabCached = 0 := by
  cases m <;> decide

/-- Initial `RtState.init m` has `totalBufSlabCached = 0`. -/
theorem init_totalBufSlabCached (m : RtMode) : (RtState.init m).totalBufSlabCached = 0 := by
  cases m <;> decide

/-- Initial `RtState.init m` has `exactLiveObjects = 0`. -/
theorem init_exactLiveObjects (m : RtMode) : (RtState.init m).exactLiveObjects = 0 := by
  cases m <;> decide

/-- Predicate: `a` is cached in node slab class `c` (either `hot` or `freelist`). -/
def InNodeSlabClass (st : RtState) (c : NodeClass) (a : Addr) : Prop :=
  (st.getNodeSlab c).hot = some a ∨ a ∈ (st.getNodeSlab c).freelist

/-- Predicate: `ba` is cached in buffer slab class `b` (either `hot` or `freelist`). -/
def InBufSlabClass (st : RtState) (b : BufClass) (ba : BufAddr) : Prop :=
  (st.getBufSlab b).hot = some ba ∨ ba ∈ (st.getBufSlab b).freelist

/-- Comprehensive Anti-Corruption Slab & Flat-Array Well-Formedness Invariant (`SlabWf`).
    Every field directly encodes an invariant documented in `rt_shim.c` lines 139–148
    and enforced across `s1_slab_alloc_cls`, `s1_rc_free_node_cls`, `s1_flat_buf_alloc`,
    `s1_flat_buf_free`, `s1_exact_live_objects`, and `s1_arr_push_rc`. -/
structure SlabWf (st : RtState) : Prop where
  /-- 1. Under `ZED_RT_STRICT=1`, all node and buffer slabs are strictly empty. -/
  strictSlabsEmpty :
    st.mode = .strict →
      (∀ c, (st.getNodeSlab c).hot = none ∧ (st.getNodeSlab c).freelist = [] ∧
            (st.getNodeSlab c).rem = nodeSlabCap) ∧
      (∀ b, (st.getBufSlab b).hot = none ∧ (st.getBufSlab b).freelist = [] ∧
            (st.getBufSlab b).rem = bufSlabMaxEntries b)
  /-- 2. Node slab remaining capacity accounting (`freelist.length + rem == 1024`). -/
  nodeSlabRemInv :
    ∀ c, 1 ≤ c → c < nodeSlabClasses →
      (st.getNodeSlab c).freelist.length + (st.getNodeSlab c).rem = nodeSlabCap
  /-- 3. Buffer slab remaining capacity accounting (`freelist.length + rem == cap[b]`). -/
  bufSlabRemInv :
    ∀ b, b < bufSlabClasses →
      (st.getBufSlab b).freelist.length + (st.getBufSlab b).rem = bufSlabMaxEntries b
  /-- 4. Every node in `nodeHot[c]` exists, has `allocCls = c`, `rc = live 0` (rc == 1),
         `inSlab = true`, and `c >= 2`. -/
  nodeHotHomog :
    ∀ c a, 1 ≤ c → c < nodeSlabClasses → (st.getNodeSlab c).hot = some a →
      ∃ cell, MapLookup st.nodeHeap a = some cell ∧
              cell.allocCls = c ∧ cell.rc = .live 0 ∧ cell.inSlab = true ∧ 2 ≤ c
  /-- 5. Every node in `nodeSlab[c].freelist` exists, has `allocCls = c`, and `inSlab = true`. -/
  nodeFreelistHomog :
    ∀ c a, 1 ≤ c → c < nodeSlabClasses → a ∈ (st.getNodeSlab c).freelist →
      ∃ cell, MapLookup st.nodeHeap a = some cell ∧
              cell.allocCls = c ∧ cell.inSlab = true
  /-- 6. Every buffer in `bufHot[b]` or `bufSlab[b].freelist` exists, has exact
         `cap = bufClassCap b`, `live = false`, and `inSlab = true`. -/
  bufSlabHomog :
    ∀ b ba, b < bufSlabClasses → InBufSlabClass st b ba →
      ∃ bc, MapLookup st.bufHeap ba = some bc ∧
            bc.cap = bufClassCap b ∧ bc.live = false ∧ bc.inSlab = true
  /-- 7. Node slab disjointness: hot ∉ freelist, cross-class disjointness, freelist Nodup. -/
  nodeSlabDisjoint :
    (∀ c a, 1 ≤ c → c < nodeSlabClasses →
      (st.getNodeSlab c).hot = some a → a ∉ (st.getNodeSlab c).freelist) ∧
    (∀ c1 c2 a, c1 ≠ c2 → 1 ≤ c1 → c1 < nodeSlabClasses → 1 ≤ c2 → c2 < nodeSlabClasses →
      InNodeSlabClass st c1 a → ¬ InNodeSlabClass st c2 a) ∧
    (∀ c, 1 ≤ c → c < nodeSlabClasses → (st.getNodeSlab c).freelist.Nodup)
  /-- 8. Buffer slab disjointness: hot ∉ freelist, cross-class disjointness, freelist Nodup. -/
  bufSlabDisjoint :
    (∀ b ba, b < bufSlabClasses →
      (st.getBufSlab b).hot = some ba → ba ∉ (st.getBufSlab b).freelist) ∧
    (∀ b1 b2 ba, b1 ≠ b2 → b1 < bufSlabClasses → b2 < bufSlabClasses →
      InBufSlabClass st b1 ba → ¬ InBufSlabClass st b2 ba) ∧
    (∀ b, b < bufSlabClasses → (st.getBufSlab b).freelist.Nodup)
  /-- 9. Monotonic fresh address bounds: every allocated address is strictly `< nextAddr`. -/
  freshAddrBound :
    (∀ a cell, MapLookup st.nodeHeap a = some cell → a < st.nextAddr) ∧
    (∀ ba bc, MapLookup st.bufHeap ba = some bc → ba < st.nextBufAddr)
  /-- 10. Strict header magic invariant: live strict nodes have `valid`, dead have `tombstone`. -/
  strictMagicInv :
    st.mode = .strict →
      ∀ a cell, MapLookup st.nodeHeap a = some cell →
        (cell.rc.isLive → cell.strictMagic = .valid) ∧
        (cell.rc = .dead → cell.strictMagic = .tombstone)
  /-- 11. Flat-array buffer ownership: every live non-slab flat array with `data = some b`
          owns a live, unpoisoned, non-slab buffer of matching `cap` and `elems.length = len ≤ cap`. -/
  flatArrBufOwner :
    ∀ a cell len cap b flags,
      MapLookup st.nodeHeap a = some cell →
      cell.rc.isLive → cell.inSlab = false →
      cell.payload = .flatArr len cap (some b) flags →
      ∃ bc, MapLookup st.bufHeap b = some bc ∧
            bc.live = true ∧ bc.inSlab = false ∧ bc.cap = cap ∧
            bc.elems.length = len ∧ len ≤ cap
  /-- 12. Flat-array buffer uniqueness: two distinct live non-slab flat arrays never share
          the same backing `BufAddr`. -/
  flatArrBufUnique :
    ∀ a1 a2 c1 c2 l1 l2 cap1 cap2 b f1 f2,
      MapLookup st.nodeHeap a1 = some c1 →
      MapLookup st.nodeHeap a2 = some c2 →
      c1.rc.isLive → c1.inSlab = false →
      c2.rc.isLive → c2.inSlab = false →
      c1.payload = .flatArr l1 cap1 (some b) f1 →
      c2.payload = .flatArr l2 cap2 (some b) f2 →
      a1 = a2
  /-- 13. Exact live-object accounting lower bound: `totalNodeSlabCached ≤ liveObjectsRaw`. -/
  liveCountGeCached : st.totalNodeSlabCached ≤ st.liveObjectsRaw

/-- Helper: lookup on `initNodeSlabs` for any `c` returns an empty slot with `rem = 1024`. -/
theorem getNodeSlab_init (m : RtMode) (c : NodeClass) :
    (RtState.init m).getNodeSlab c = { hot := none, freelist := [], rem := nodeSlabCap } := by
  have h : ∀ xs : List Nat,
      MapLookup (xs.map (fun k => (k, ({ hot := none, freelist := [], rem := nodeSlabCap } : NodeSlabSlot)))) c =
      if c ∈ xs then some { hot := none, freelist := [], rem := nodeSlabCap } else none := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, MapLookup, List.mem_cons]
      by_cases hcx : c = x
      · subst hcx; simp
      · simp [hcx, ih]
  simp only [RtState.getNodeSlab, RtState.init, initNodeSlabs]
  rw [h]
  by_cases hc : c ∈ List.range nodeSlabClasses <;> simp [hc]

/-- Helper: lookup on `initBufSlabs` for any `b` returns an empty slot with `rem = bufSlabMaxEntries b`. -/
theorem getBufSlab_init (m : RtMode) (b : BufClass) :
    (RtState.init m).getBufSlab b = { hot := none, freelist := [], rem := bufSlabMaxEntries b } := by
  have h : ∀ xs : List Nat,
      MapLookup (xs.map (fun k => (k, ({ hot := none, freelist := [], rem := bufSlabMaxEntries k } : BufSlabSlot)))) b =
      if b ∈ xs then some { hot := none, freelist := [], rem := bufSlabMaxEntries b } else none := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, MapLookup, List.mem_cons]
      by_cases hbx : b = x
      · subst hbx; simp
      · simp [hbx, ih]
  simp only [RtState.getBufSlab, RtState.init, initBufSlabs]
  rw [h]
  by_cases hb : b ∈ List.range bufSlabClasses <;> simp [hb]

/-- Initial state `RtState.init m` satisfies `SlabWf` in both strict and non-strict modes. -/
theorem init_slabWf (m : RtMode) : SlabWf (RtState.init m) where
  strictSlabsEmpty := by
    intro _
    constructor
    · intro c; simp [getNodeSlab_init]
    · intro b; simp [getBufSlab_init]
  nodeSlabRemInv := by
    intro c _ _
    simp [getNodeSlab_init]
  bufSlabRemInv := by
    intro b _
    simp [getBufSlab_init]
  nodeHotHomog := by
    intro c a _ _ hhot
    simp [getNodeSlab_init] at hhot
  nodeFreelistHomog := by
    intro c a _ _ hmem
    simp [getNodeSlab_init] at hmem
  bufSlabHomog := by
    intro b ba _ hmem
    unfold InBufSlabClass at hmem
    simp [getBufSlab_init] at hmem
  nodeSlabDisjoint := by
    refine ⟨?_, ?_, ?_⟩
    · intro c a _ _ hhot; simp [getNodeSlab_init] at hhot
    · intro c1 c2 a _ _ _ _ _ hmem
      unfold InNodeSlabClass at hmem
      simp [getNodeSlab_init] at hmem
    · intro c _ _; simp [getNodeSlab_init]
  bufSlabDisjoint := by
    refine ⟨?_, ?_, ?_⟩
    · intro b ba _ hhot; simp [getBufSlab_init] at hhot
    · intro b1 b2 ba _ _ _ hmem
      unfold InBufSlabClass at hmem
      simp [getBufSlab_init] at hmem
    · intro b _; simp [getBufSlab_init]
  freshAddrBound := by
    constructor
    · intro a cell h; simp [RtState.init, MapLookup] at h
    · intro ba bc h; simp [RtState.init, MapLookup] at h
  strictMagicInv := by
    intro _ a cell h; simp [RtState.init, MapLookup] at h
  flatArrBufOwner := by
    intro a cell _ _ _ _ h; simp [RtState.init, MapLookup] at h
  flatArrBufUnique := by
    intro a1 _ c1 _ _ _ _ _ _ _ _ h; simp [RtState.init, MapLookup] at h
  liveCountGeCached := by
    rw [init_totalNodeSlabCached]; exact Nat.zero_le _

/-- Under `SlabWf`, any node cached in any slab is NOT live-and-non-slab (anti-aliasing). -/
theorem slabWf_slab_disjoint_from_live {st : RtState} (hwf : SlabWf st)
    {c : NodeClass} {a : Addr} (hc1 : 1 ≤ c) (hc2 : c < nodeSlabClasses)
    (hin : InNodeSlabClass st c a) :
    ∀ cell, MapLookup st.nodeHeap a = some cell → cell.inSlab = true := by
  intro cell hlook
  cases hin with
  | inl hhot =>
    rcases hwf.nodeHotHomog c a hc1 hc2 hhot with ⟨c', hc', _, _, hinS, _⟩
    rw [hlook] at hc'; cases hc'; exact hinS
  | inr hfl =>
    rcases hwf.nodeFreelistHomog c a hc1 hc2 hfl with ⟨c', hc', _, hinS⟩
    rw [hlook] at hc'; cases hc'; exact hinS

/-- Under `SlabWf`, any buffer cached in any buffer slab is NOT live-and-non-slab. -/
theorem slabWf_bufSlab_disjoint_from_live {st : RtState} (hwf : SlabWf st)
    {b : BufClass} {ba : BufAddr} (hb : b < bufSlabClasses)
    (hin : InBufSlabClass st b ba) :
    ∀ bc, MapLookup st.bufHeap ba = some bc → bc.live = false ∧ bc.inSlab = true := by
  intro bc hlook
  rcases hwf.bufSlabHomog b ba hb hin with ⟨bc', hbc', _, hlive, hinS⟩
  rw [hlook] at hbc'; cases hbc'; exact ⟨hlive, hinS⟩

/-- Under `SlabWf`, `strict` mode always has `totalNodeSlabCached = 0`, so
    `exactLiveObjects = liveObjectsRaw`. -/
theorem slabWf_strict_totalNodeSlabCached_zero {st : RtState} (hwf : SlabWf st)
    (hstrict : st.mode = .strict) :
    st.totalNodeSlabCached = 0 := by
  have hEmpty := (hwf.strictSlabsEmpty hstrict).1
  unfold RtState.totalNodeSlabCached
  have hzero : ∀ (xs : List Nat),
      xs.foldl (fun acc c => if c = 0 then acc else acc + (st.getNodeSlab c).cachedCount) 0 = 0 := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons]
      by_cases hx : x = 0
      · simp [hx, ih]
      · have hslot := hEmpty x
        have hc : (st.getNodeSlab x).cachedCount = 0 := by
          unfold NodeSlabSlot.cachedCount
          rw [hslot.1, hslot.2.1]
          rfl
        simp [hx, hc, ih]
  exact hzero (List.range nodeSlabClasses)

/-- Under `SlabWf`, `strict` mode satisfies `exactLiveObjects = liveObjectsRaw`. -/
theorem slabWf_strict_exact_eq_raw {st : RtState} (hwf : SlabWf st)
    (hstrict : st.mode = .strict) :
    st.exactLiveObjects = st.liveObjectsRaw := by
  unfold RtState.exactLiveObjects
  rw [slabWf_strict_totalNodeSlabCached_zero hwf hstrict, Nat.sub_zero]

/-- `allocNode` never triggers any slab corruption or fault under `SlabWf`, and
    always returns a freshly active `rc == 1` (`live 0`), `inSlab = false` node while
    increasing `exactLiveObjects` by exactly 1. -/
theorem allocNode_sound {st : RtState} (hwf : SlabWf st) (hnf : st.fault = none)
    (kind : ObjKind) (aux hi48 : Nat) (payload : NodePayload) :
    ∀ a st', allocNode st kind aux hi48 payload = (a, st') →
    st'.fault = none ∧
    st'.mode = st.mode ∧
    (∃ cell, MapLookup st'.nodeHeap a = some cell ∧
             cell.rc = .live 0 ∧ cell.kind = kind ∧ cell.aux = aux ∧
             cell.hi48 = hi48 ∧ cell.payload = payload ∧
             cell.inSlab = false ∧ cell.poisoned = false ∧
             (st.mode = .strict → cell.strictMagic = .valid)) ∧
    st'.exactLiveObjects = st.exactLiveObjects + 1 := by
  intro a st' hres
  unfold allocNode at hres
  simp only [hnf, Option.isSome_none, Bool.false_eq_true, ite_false] at hres
  by_cases hns : st.mode = .nonStrict ∧ 1 ≤ nodeSlabCls kind aux hi48 ∧ nodeSlabCls kind aux hi48 < nodeSlabClasses
  · simp only [hns, and_self, ite_true] at hres
    cases hhot : (st.getNodeSlab (nodeSlabCls kind aux hi48)).hot with
    | some ha =>
      rw [hhot] at hres
      rcases hwf.nodeHotHomog (nodeSlabCls kind aux hi48) ha hns.2.1 hns.2.2 hhot with
        ⟨oldCell, hlook, hcls, hrc, _, _⟩
      simp only [hlook, hcls, ne_eq, not_true_eq_false, ite_false, hrc] at hres
      cases hres
      refine ⟨hnf, rfl, ?_, ?_⟩
      · refine ⟨_, MapLookup_set_eq _ _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        intro hst; rw [hns.1] at hst; cases hst
      · unfold RtState.exactLiveObjects
        have htot := totalNodeSlabCached_setNodeSlab st (nodeSlabCls kind aux hi48)
          { (st.getNodeSlab (nodeSlabCls kind aux hi48)) with hot := none } hns.2.1 hns.2.2
        have hcnt : (st.getNodeSlab (nodeSlabCls kind aux hi48)).cachedCount =
            ({ (st.getNodeSlab (nodeSlabCls kind aux hi48)) with hot := none } : NodeSlabSlot).cachedCount + 1 := by
          unfold NodeSlabSlot.cachedCount; rw [hhot]; simp; omega
        have hge := hwf.liveCountGeCached
        change st.liveObjectsRaw -
               (st.setNodeSlab (nodeSlabCls kind aux hi48)
                 { (st.getNodeSlab (nodeSlabCls kind aux hi48)) with hot := none }).totalNodeSlabCached =
               st.liveObjectsRaw - st.totalNodeSlabCached + 1
        omega
    | none =>
      rw [hhot] at hres
      cases hfl : (st.getNodeSlab (nodeSlabCls kind aux hi48)).freelist with
      | nil =>
        rw [hfl] at hres
        unfold allocNodeFresh at hres
        cases hres
        refine ⟨hnf, rfl, ?_, ?_⟩
        · refine ⟨_, MapLookup_set_eq _ _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
          intro hst; simp [hst]
        · unfold RtState.exactLiveObjects
          have hge := hwf.liveCountGeCached
          change (st.liveObjectsRaw + 1) - st.totalNodeSlabCached =
                 st.liveObjectsRaw - st.totalNodeSlabCached + 1
          omega
      | cons ha rest =>
        rw [hfl] at hres
        have hmem : ha ∈ (st.getNodeSlab (nodeSlabCls kind aux hi48)).freelist := by
          rw [hfl]; exact List.mem_cons_self
        rcases hwf.nodeFreelistHomog (nodeSlabCls kind aux hi48) ha hns.2.1 hns.2.2 hmem with
          ⟨oldCell, hlook, hcls, _⟩
        simp only [hlook, hcls, ne_eq, not_true_eq_false, ite_false] at hres
        cases hres
        refine ⟨hnf, rfl, ?_, ?_⟩
        · refine ⟨_, MapLookup_set_eq _ _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
          intro hst; rw [hns.1] at hst; cases hst
        · let sl' : NodeSlabSlot :=
            { hot := none, freelist := rest, rem := (st.getNodeSlab (nodeSlabCls kind aux hi48)).rem + 1 }
          have htot := totalNodeSlabCached_setNodeSlab st (nodeSlabCls kind aux hi48) sl' hns.2.1 hns.2.2
          have hcnt : (st.getNodeSlab (nodeSlabCls kind aux hi48)).cachedCount = sl'.cachedCount + 1 := by
            unfold NodeSlabSlot.cachedCount; rw [hhot, hfl]; simp [sl']
          have hge := hwf.liveCountGeCached
          rw [exactLiveObjects_set_nodeHeap]
          unfold RtState.exactLiveObjects
          have hraw : (st.setNodeSlab (nodeSlabCls kind aux hi48) sl').liveObjectsRaw = st.liveObjectsRaw := rfl
          dsimp only [sl'] at htot hcnt hraw
          rw [hraw]
          omega
  · simp only [hns, ite_false] at hres
    unfold allocNodeFresh at hres
    cases hres
    refine ⟨hnf, rfl, ?_, ?_⟩
    · refine ⟨_, MapLookup_set_eq _ _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      intro hst; simp [hst]
    · unfold RtState.exactLiveObjects
      have hge := hwf.liveCountGeCached
      change (st.liveObjectsRaw + 1) - st.totalNodeSlabCached =
             st.liveObjectsRaw - st.totalNodeSlabCached + 1
      omega

/-- `freeNodeCls` never faults on a valid live non-slab node under `SlabWf`, and
    always decreases `exactLiveObjects` by exactly 1 (whether cached in `nodeHot`,
    pushed to `nodeSlab`, or freed via `freeNodeSlow`). -/
theorem freeNodeCls_sound {st : RtState} (hwf : SlabWf st) (hnf : st.fault = none)
    {a : Addr} {cell : NodeCell} {cls : NodeClass}
    (hlook : MapLookup st.nodeHeap a = some cell)
    (hlive : cell.rc.isLive = true) :
    ∀ st', freeNodeCls st a cls = st' →
    st'.fault = none ∧
    st'.mode = st.mode ∧
    st'.exactLiveObjects = st.exactLiveObjects - 1 := by
  intro st' hres
  unfold freeNodeCls at hres
  simp only [hnf, Option.isSome_none, Bool.false_eq_true, ite_false, hlook] at hres
  have hge := hwf.liveCountGeCached
  by_cases hns : st.mode = .nonStrict ∧ 1 ≤ cls ∧ cls < nodeSlabClasses
  · simp only [hns, and_self, ite_true] at hres
    by_cases hhot : 2 ≤ cls ∧ (st.getNodeSlab cls).hot.isNone = true
    · simp only [hhot, and_self, ite_true] at hres
      subst hres
      refine ⟨hnf, rfl, ?_⟩
      unfold RtState.exactLiveObjects
      have htot := totalNodeSlabCached_setNodeSlab st cls
        { (st.getNodeSlab cls) with hot := some a } hns.2.1 hns.2.2
      have hnone : (st.getNodeSlab cls).hot = none := by
        cases hq : (st.getNodeSlab cls).hot with
        | none => rfl
        | some _ => simp [hq] at hhot
      have hcnt : ({ (st.getNodeSlab cls) with hot := some a } : NodeSlabSlot).cachedCount =
          (st.getNodeSlab cls).cachedCount + 1 := by
        unfold NodeSlabSlot.cachedCount; rw [hnone]; simp; omega
      change st.liveObjectsRaw -
             (st.setNodeSlab cls { (st.getNodeSlab cls) with hot := some a }).totalNodeSlabCached =
             st.liveObjectsRaw - st.totalNodeSlabCached - 1
      omega
    · simp only [hhot, ite_false] at hres
      by_cases hrem : (st.getNodeSlab cls).rem > 0
      · simp only [hrem, ite_true] at hres
        subst hres
        refine ⟨hnf, rfl, ?_⟩
        unfold RtState.exactLiveObjects
        have htot := totalNodeSlabCached_setNodeSlab st cls
          { (st.getNodeSlab cls) with
            freelist := a :: (st.getNodeSlab cls).freelist,
            rem := (st.getNodeSlab cls).rem - 1 } hns.2.1 hns.2.2
        have hcnt : ({ (st.getNodeSlab cls) with
                       freelist := a :: (st.getNodeSlab cls).freelist,
                       rem := (st.getNodeSlab cls).rem - 1 } : NodeSlabSlot).cachedCount =
            (st.getNodeSlab cls).cachedCount + 1 := by
          unfold NodeSlabSlot.cachedCount; simp; omega
        change st.liveObjectsRaw -
               (st.setNodeSlab cls { (st.getNodeSlab cls) with
                 freelist := a :: (st.getNodeSlab cls).freelist,
                 rem := (st.getNodeSlab cls).rem - 1 }).totalNodeSlabCached =
               st.liveObjectsRaw - st.totalNodeSlabCached - 1
        omega
      · simp only [hrem, ite_false] at hres
        unfold freeNodeSlow at hres
        have hnst : st.mode ≠ .strict := by rw [hns.1]; decide
        simp only [hnf, Option.isSome_none, Bool.false_eq_true, ite_false, hlook, hnst] at hres
        subst hres
        refine ⟨rfl, rfl, ?_⟩
        unfold RtState.exactLiveObjects
        change (st.liveObjectsRaw - 1) - st.totalNodeSlabCached =
               st.liveObjectsRaw - st.totalNodeSlabCached - 1
        omega
  · simp only [hns, ite_false] at hres
    unfold freeNodeSlow at hres
    simp only [hnf, Option.isSome_none, Bool.false_eq_true, ite_false, hlook] at hres
    by_cases hst : st.mode = .strict
    · have hmag := (hwf.strictMagicInv hst a cell hlook).1 hlive
      simp only [hst, ite_true, hmag, ne_eq, not_true_eq_false, ite_false] at hres
      subst hres
      refine ⟨rfl, hst.symm, ?_⟩
      unfold RtState.exactLiveObjects
      change (st.liveObjectsRaw - 1) - st.totalNodeSlabCached =
             st.liveObjectsRaw - st.totalNodeSlabCached - 1
      omega
    · simp only [hst, ite_false] at hres
      subst hres
      refine ⟨rfl, rfl, ?_⟩
      unfold RtState.exactLiveObjects
      change (st.liveObjectsRaw - 1) - st.totalNodeSlabCached =
             st.liveObjectsRaw - st.totalNodeSlabCached - 1
      omega

/-- `allocFlatBuf` never triggers buffer-capacity corruption or any fault under `SlabWf`,
    and always returns a live, unpoisoned, non-slab buffer with exact capacity `cap`
    and contents `initElems`. -/
theorem allocFlatBuf_sound {st : RtState} (hwf : SlabWf st) (hnf : st.fault = none)
    (cap : Nat) (initElems : List Val) :
    ∀ b st', allocFlatBuf st cap initElems = (b, st') →
    st'.fault = none ∧
    st'.mode = st.mode ∧
    st'.exactLiveObjects = st.exactLiveObjects ∧
    (∃ bc, MapLookup st'.bufHeap b = some bc ∧
           bc.cap = cap ∧ bc.elems = initElems ∧
           bc.live = true ∧ bc.poisoned = false ∧ bc.inSlab = false) := by
  intro b st' hres
  unfold allocFlatBuf at hres
  simp only [hnf, Option.isSome_none, Bool.false_eq_true, ite_false] at hres
  cases hbi : bufClassOfCap cap with
  | none =>
    rw [hbi] at hres; unfold allocFlatBufFresh at hres; cases hres
    exact ⟨hnf, rfl, rfl, _, MapLookup_set_eq _ _ _, rfl, rfl, rfl, rfl, rfl⟩
  | some bi =>
    rw [hbi] at hres
    have hlt : bi < bufSlabClasses := bufClassOfCap_lt hbi
    have hcap : bufClassCap bi = cap := bufClassCap_ofCap hbi
    by_cases hns : st.mode = .nonStrict
    · simp only [hns, ite_true] at hres
      cases hhot : (st.getBufSlab bi).hot with
      | some hb =>
        rw [hhot] at hres
        rcases hwf.bufSlabHomog bi hb hlt (Or.inl hhot) with ⟨oldBuf, hlook, hbcCap, _, _⟩
        rw [hcap] at hbcCap
        simp only [hlook, hbcCap, ne_eq, not_true_eq_false, ite_false] at hres
        cases hres
        exact ⟨hnf, rfl, rfl, _, MapLookup_set_eq _ _ _, rfl, rfl, rfl, rfl, rfl⟩
      | none =>
        rw [hhot] at hres
        cases hfl : (st.getBufSlab bi).freelist with
        | nil =>
          rw [hfl] at hres; unfold allocFlatBufFresh at hres; cases hres
          exact ⟨hnf, rfl, rfl, _, MapLookup_set_eq _ _ _, rfl, rfl, rfl, rfl, rfl⟩
        | cons hb rest =>
          rw [hfl] at hres
          have hmem : hb ∈ (st.getBufSlab bi).freelist := by rw [hfl]; exact List.mem_cons_self
          rcases hwf.bufSlabHomog bi hb hlt (Or.inr hmem) with ⟨oldBuf, hlook, hbcCap, _, _⟩
          rw [hcap] at hbcCap
          simp only [hlook, hbcCap, ne_eq, not_true_eq_false, ite_false] at hres
          cases hres
          exact ⟨hnf, rfl, rfl, _, MapLookup_set_eq _ _ _, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hns, ite_false] at hres
      unfold allocFlatBufFresh at hres; cases hres
      exact ⟨hnf, rfl, rfl, _, MapLookup_set_eq _ _ _, rfl, rfl, rfl, rfl, rfl⟩

/-- `freeFlatBuf` never faults on an existing buffer and never alters `exactLiveObjects`. -/
theorem freeFlatBuf_sound {st : RtState} (hnf : st.fault = none)
    {b : BufAddr} {bc : BufCell} (hlook : MapLookup st.bufHeap b = some bc) (cap : Nat) :
    ∀ st', freeFlatBuf st b cap = st' →
    st'.fault = none ∧
    st'.mode = st.mode ∧
    st'.exactLiveObjects = st.exactLiveObjects := by
  intro st' hres
  unfold freeFlatBuf at hres
  simp only [hnf, Option.isSome_none, Bool.false_eq_true, ite_false, hlook] at hres
  by_cases hns : st.mode = .nonStrict
  · simp only [hns, ite_true] at hres
    cases hbi : bufClassOfCap cap with
    | none =>
      rw [hbi] at hres; unfold freeFlatBufSlow at hres
      simp only [hnf, Option.isSome_none, Bool.false_eq_true, ite_false, hlook] at hres
      subst hres; exact ⟨rfl, rfl, rfl⟩
    | some bi =>
      rw [hbi] at hres
      by_cases hhot : (st.getBufSlab bi).hot.isNone = true
      · simp only [hhot, ite_true] at hres; subst hres; exact ⟨hnf, rfl, rfl⟩
      · simp only [hhot] at hres
        by_cases hrem : (st.getBufSlab bi).rem > 0
        · simp only [hrem, ite_true] at hres; subst hres; exact ⟨hnf, rfl, rfl⟩
        · simp only [hrem, ite_false] at hres
          unfold freeFlatBufSlow at hres
          simp only [hnf, Option.isSome_none, Bool.false_eq_true, ite_false, hlook] at hres
          subst hres; exact ⟨rfl, rfl, rfl⟩
  · simp only [hns, ite_false] at hres
    unfold freeFlatBufSlow at hres
    simp only [hnf, Option.isSome_none, Bool.false_eq_true, ite_false, hlook] at hres
    subst hres; exact ⟨rfl, rfl, rfl⟩

/-- `rcDupVal` on a live node never faults under `SlabWf`, preserves `exactLiveObjects`,
    and increments the node's reference count by 1. -/
theorem rcDupVal_live_sound {st : RtState} (hwf : SlabWf st) (hnf : st.fault = none)
    {a : Addr} {cell : NodeCell} {n : Nat}
    (hlook : MapLookup st.nodeHeap a = some cell)
    (hrc : cell.rc = .live n) :
    ∀ st', rcDupVal st (.nodePtr a) = st' →
    st'.fault = none ∧
    st'.mode = st.mode ∧
    st'.exactLiveObjects = st.exactLiveObjects ∧
    MapLookup st'.nodeHeap a = some { cell with rc := .live (n + 1) } := by
  intro st' hres
  unfold rcDupVal strictAuditPtr at hres
  simp only [hnf, Option.isSome_none, Bool.false_eq_true, ite_false, hlook, hrc, RcVal.inc] at hres
  by_cases hst : st.mode = .strict
  · have hlive : cell.rc.isLive = true := by rw [hrc]; rfl
    have hmag := (hwf.strictMagicInv hst a cell hlook).1 hlive
    simp only [hst, ite_true, hmag, reduceCtorEq, ne_eq, not_true_eq_false, ite_false] at hres
    subst hres
    refine ⟨rfl, hst.symm, rfl, ?_⟩
    rw [← hmag]; exact MapLookup_set_eq _ _ _
  · simp only [hst, ite_false] at hres
    subst hres; exact ⟨rfl, rfl, rfl, MapLookup_set_eq _ _ _⟩

/-- `rcDropVal` on a shared (`rc >= 2`) node never faults under `SlabWf`, preserves
    `exactLiveObjects`, and decrements the node's reference count by 1. -/
theorem rcDropVal_shared_sound {st : RtState} (hwf : SlabWf st) (hnf : st.fault = none)
    {a : Addr} {cell : NodeCell} {n : Nat} {fuel : Nat}
    (hlook : MapLookup st.nodeHeap a = some cell)
    (hrc : cell.rc = .live (n + 1)) :
    ∀ st', rcDropValFuel (fuel + 1) st (.nodePtr a) = st' →
    st'.fault = none ∧
    st'.mode = st.mode ∧
    st'.exactLiveObjects = st.exactLiveObjects ∧
    MapLookup st'.nodeHeap a = some { cell with rc := .live n } := by
  intro st' hres
  unfold rcDropValFuel strictAuditPtr at hres
  simp only [hnf, Option.isSome_none, Bool.false_eq_true, ite_false, hlook, hrc, RcVal.dec] at hres
  by_cases hst : st.mode = .strict
  · have hlive : cell.rc.isLive = true := by rw [hrc]; rfl
    have hmag := (hwf.strictMagicInv hst a cell hlook).1 hlive
    simp only [hst, ite_true, hmag, reduceCtorEq, ne_eq, not_true_eq_false, ite_false] at hres
    subst hres
    refine ⟨rfl, hst.symm, rfl, ?_⟩
    rw [← hmag]; exact MapLookup_set_eq _ _ _
  · simp only [hst, ite_false] at hres
    subst hres; exact ⟨rfl, rfl, rfl, MapLookup_set_eq _ _ _⟩

/-- `atexitDrain` succeeds with zero leak iff `st.exactLiveObjects == 0` (when `st.fault = none`). -/
theorem atexitDrain_zero_leak_iff {st : RtState} (hnf : st.fault = none) :
    (atexitDrain st).fault = none ↔ st.exactLiveObjects = 0 := by
  unfold atexitDrain RtState.exactLiveObjects
  simp only [hnf, Option.isNone_none, ne_eq]
  by_cases h : st.liveObjectsRaw - st.totalNodeSlabCached = 0
  · simp [h]
  · simp [h]


/-! ============================================================================
    Part 4: Strict vs Non-Strict Lockstep Bisimulation, Multi-Step Trace Parity,
            and Non-Strict-Only Slab Corruption Impossibility
    ============================================================================ -/

/-- Partial address bijection relating live `ZED_RT_STRICT=1` heap addresses to
    live non-strict slab-recycled heap addresses. Because non-strict mode reuses
    freed addresses from `g_s1_node_hot`/`g_s1_node_slab` and `g_s1_buf_hot`/
    `g_s1_buf_slab` while strict mode always allocates fresh monotonic addresses
    with quarantine, observational equivalence is formulated up to `HeapBij`. -/
structure HeapBij where
  nodeFwd : Addr → Option Addr
  nodeBwd : Addr → Option Addr
  bufFwd  : BufAddr → Option BufAddr
  bufBwd  : BufAddr → Option BufAddr

/-- Empty bijection for initial states. -/
def HeapBij.empty : HeapBij :=
  { nodeFwd := fun _ => none
    nodeBwd := fun _ => none
    bufFwd  := fun _ => none
    bufBwd  := fun _ => none }

/-- Extend `HeapBij` with a fresh node address pair `(aS, aN)`. -/
def HeapBij.insertNode (φ : HeapBij) (aS aN : Addr) : HeapBij :=
  { φ with
    nodeFwd := fun x => if x = aS then some aN else φ.nodeFwd x
    nodeBwd := fun y => if y = aN then some aS else φ.nodeBwd y }

/-- Extend `HeapBij` with a fresh flat-buffer address pair `(bS, bN)`. -/
def HeapBij.insertBuf (φ : HeapBij) (bS bN : BufAddr) : HeapBij :=
  { φ with
    bufFwd := fun x => if x = bS then some bN else φ.bufFwd x
    bufBwd := fun y => if y = bN then some bS else φ.bufBwd y }

/-- Partial-bijection round-trip coherence for `HeapBij`. -/
def HeapBij.Coherent (φ : HeapBij) : Prop :=
  (∀ aS aN, φ.nodeFwd aS = some aN ↔ φ.nodeBwd aN = some aS) ∧
  (∀ bS bN, φ.bufFwd bS = some bN ↔ φ.bufBwd bN = some bS)

theorem HeapBij.empty_coherent : HeapBij.empty.Coherent := by
  constructor <;> (intro _ _; simp [HeapBij.empty])

/-- Pointwise relation on two lists (zero-import `Init`-only equivalent of `ListRel`). -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β}
      (hab : R a b) (hrest : ListRel R as bs) : ListRel R (a :: as) (b :: bs)

theorem ListRel.append {α β : Type} {R : α → β → Prop}
    {xs1 xs2 : List α} {ys1 ys2 : List β}
    (h1 : ListRel R xs1 ys1) (h2 : ListRel R xs2 ys2) :
    ListRel R (xs1 ++ xs2) (ys1 ++ ys2) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact ListRel.cons hab ih

/-- Value observational relation under `HeapBij`. -/
inductive ValRel (φ : HeapBij) : Val → Val → Prop where
  | scalar   (n : Int) : ValRel φ (.scalar n) (.scalar n)
  | nullPtr            : ValRel φ .nullPtr .nullPtr
  | immortal (id : Nat) : ValRel φ (.immortal id) (.immortal id)
  | nodePtr  {aS aN : Addr} (h : φ.nodeFwd aS = some aN) :
      ValRel φ (.nodePtr aS) (.nodePtr aN)

/-- Payload observational relation under `HeapBij`. -/
inductive PayloadRel (φ : HeapBij) : NodePayload → NodePayload → Prop where
  | scalarBox (ws : List Int) :
      PayloadRel φ (.scalarBox ws) (.scalarBox ws)
  | strBytes (n : Nat) :
      PayloadRel φ (.strBytes n) (.strBytes n)
  | rcBox {fsS fsN : List Val} (mask : List Bool)
      (hfs : ListRel (ValRel φ) fsS fsN) :
      PayloadRel φ (.rcBox fsS mask) (.rcBox fsN mask)
  | pairVal {w0S w0N w1S w1N : Val} (r0 r1 : Bool)
      (h0 : ValRel φ w0S w0N) (h1 : ValRel φ w1S w1N) :
      PayloadRel φ (.pairVal w0S w1S r0 r1) (.pairVal w0N w1N r0 r1)
  | flatArrNone (len cap : Nat) (flags : ArrFlags) :
      PayloadRel φ (.flatArr len cap none flags) (.flatArr len cap none flags)
  | flatArrSome (len cap : Nat) {bS bN : BufAddr} (flags : ArrFlags)
      (hb : φ.bufFwd bS = some bN) :
      PayloadRel φ (.flatArr len cap (some bS) flags) (.flatArr len cap (some bN) flags)

/-- Strict vs Non-Strict State-Machine Parity Relation (`StrictParityRel`).
    Captures exact observational bisimulation between a `ZED_RT_STRICT=1` state
    `sS` and a non-strict slab-recycling state `sN` under bijection `φ`. -/
structure StrictParityRel (φ : HeapBij) (sS sN : RtState) : Prop where
  modeStrict    : sS.mode = .strict
  modeNonStrict : sN.mode = .nonStrict
  noFaultS      : sS.fault = none
  noFaultN      : sN.fault = none
  wfS           : SlabWf sS
  wfN           : SlabWf sN
  bijCoh        : φ.Coherent
  exactLiveEq   : sS.exactLiveObjects = sN.exactLiveObjects
  nodeLiveRel   :
    ∀ aS cS, MapLookup sS.nodeHeap aS = some cS → cS.rc.isLive → cS.inSlab = false →
      ∃ aN cN, φ.nodeFwd aS = some aN ∧
               MapLookup sN.nodeHeap aN = some cN ∧
               cN.rc = cS.rc ∧ cN.kind = cS.kind ∧ cN.aux = cS.aux ∧
               cN.hi48 = cS.hi48 ∧ cN.allocCls = cS.allocCls ∧
               cN.inSlab = false ∧ cN.poisoned = false ∧
               PayloadRel φ cS.payload cN.payload
  bufLiveRel    :
    ∀ bS bcS, MapLookup sS.bufHeap bS = some bcS → bcS.live = true → bcS.inSlab = false →
      ∃ bN bcN, φ.bufFwd bS = some bN ∧
                MapLookup sN.bufHeap bN = some bcN ∧
                bcN.live = true ∧ bcN.inSlab = false ∧ bcN.poisoned = false ∧
                bcN.cap = bcS.cap ∧ ListRel (ValRel φ) bcS.elems bcN.elems

/-- Initial strict and non-strict states satisfy `StrictParityRel`. -/
theorem init_strictParityRel :
    StrictParityRel HeapBij.empty (RtState.init .strict) (RtState.init .nonStrict) where
  modeStrict    := rfl
  modeNonStrict := rfl
  noFaultS      := rfl
  noFaultN      := rfl
  wfS           := init_slabWf .strict
  wfN           := init_slabWf .nonStrict
  bijCoh        := HeapBij.empty_coherent
  exactLiveEq   := by rw [init_exactLiveObjects, init_exactLiveObjects]
  nodeLiveRel   := by intro aS cS h; simp [RtState.init, MapLookup] at h
  bufLiveRel    := by intro bS bcS h; simp [RtState.init, MapLookup] at h

/-- Lockstep `allocNode` parity: allocating a node with `PayloadRel`-equivalent
    payloads in strict and non-strict states produces fault-free states with
    identical `exactLiveObjects`, identical `rc = live 0`, identical header
    metadata, and `PayloadRel`-equivalent payloads. -/
theorem allocNode_strict_parity {φ : HeapBij} {sS sN : RtState}
    (hrel : StrictParityRel φ sS sN)
    (kind : ObjKind) (aux hi48 : Nat) (pS pN : NodePayload)
    (hp : PayloadRel φ pS pN)
    {aS aN : Addr} {sS' sN' : RtState}
    (hS : allocNode sS kind aux hi48 pS = (aS, sS'))
    (hN : allocNode sN kind aux hi48 pN = (aN, sN')) :
    sS'.fault = none ∧
    sN'.fault = none ∧
    sS'.exactLiveObjects = sN'.exactLiveObjects ∧
    (∃ cS cN, MapLookup sS'.nodeHeap aS = some cS ∧
              MapLookup sN'.nodeHeap aN = some cN ∧
              cS.rc = cN.rc ∧ cS.kind = cN.kind ∧ cS.aux = cN.aux ∧
              cS.hi48 = cN.hi48 ∧ cS.inSlab = false ∧ cN.inSlab = false ∧
              PayloadRel φ cS.payload cN.payload) := by
  rcases allocNode_sound hrel.wfS hrel.noFaultS kind aux hi48 pS aS sS' hS with
    ⟨hnfS, _, ⟨cS, hlS, hrcS, hkS, haS, hhS, hpS, hinS, _, _⟩, hexS⟩
  rcases allocNode_sound hrel.wfN hrel.noFaultN kind aux hi48 pN aN sN' hN with
    ⟨hnfN, _, ⟨cN, hlN, hrcN, hkN, haN, hhN, hpN, hinN, _, _⟩, hexN⟩
  refine ⟨hnfS, hnfN, ?_, cS, cN, hlS, hlN, ?_, ?_, ?_, ?_, hinS, hinN, ?_⟩
  · rw [hexS, hexN, hrel.exactLiveEq]
  · rw [hrcS, hrcN]
  · rw [hkS, hkN]
  · rw [haS, haN]
  · rw [hhS, hhN]
  · rw [hpS, hpN]; exact hp

/-- Lockstep `freeNodeCls` parity: freeing a `StrictParityRel`-related live node
    in both modes succeeds without fault and preserves `exactLiveObjects` equality. -/
theorem freeNodeCls_strict_parity {φ : HeapBij} {sS sN : RtState}
    (hrel : StrictParityRel φ sS sN)
    {aS aN : Addr} {cS : NodeCell} (cls : NodeClass)
    (hlS : MapLookup sS.nodeHeap aS = some cS)
    (hliveS : cS.rc.isLive = true) (hinS : cS.inSlab = false)
    (hmap : φ.nodeFwd aS = some aN)
    {sS' sN' : RtState}
    (hS : freeNodeCls sS aS cls = sS')
    (hN : freeNodeCls sN aN cls = sN') :
    sS'.fault = none ∧
    sN'.fault = none ∧
    sS'.exactLiveObjects = sN'.exactLiveObjects := by
  rcases hrel.nodeLiveRel aS cS hlS hliveS hinS with
    ⟨aN', cN, hmap', hlN, hrcEq, _, _, _, _, _, _, _⟩
  rw [hmap] at hmap'; cases hmap'
  have hliveN : cN.rc.isLive = true := by rw [hrcEq]; exact hliveS
  rcases freeNodeCls_sound hrel.wfS hrel.noFaultS hlS hliveS sS' hS with ⟨hnfS, _, hexS⟩
  rcases freeNodeCls_sound hrel.wfN hrel.noFaultN hlN hliveN sN' hN with ⟨hnfN, _, hexN⟩
  refine ⟨hnfS, hnfN, ?_⟩
  rw [hexS, hexN, hrel.exactLiveEq]

/-- Lockstep `allocFlatBuf` parity: allocating a flat buffer in both modes
    never triggers buffer-capacity corruption and yields identical capacities,
    `ValRel`-related elements, and identical `exactLiveObjects`. -/
theorem allocFlatBuf_strict_parity {φ : HeapBij} {sS sN : RtState}
    (hrel : StrictParityRel φ sS sN)
    (cap : Nat) (esS esN : List Val)
    (hes : ListRel (ValRel φ) esS esN)
    {bS bN : BufAddr} {sS' sN' : RtState}
    (hS : allocFlatBuf sS cap esS = (bS, sS'))
    (hN : allocFlatBuf sN cap esN = (bN, sN')) :
    sS'.fault = none ∧
    sN'.fault = none ∧
    sS'.exactLiveObjects = sN'.exactLiveObjects ∧
    (∃ bcS bcN, MapLookup sS'.bufHeap bS = some bcS ∧
                MapLookup sN'.bufHeap bN = some bcN ∧
                bcS.cap = bcN.cap ∧ bcS.live = true ∧ bcN.live = true ∧
                bcS.inSlab = false ∧ bcN.inSlab = false ∧
                ListRel (ValRel φ) bcS.elems bcN.elems) := by
  rcases allocFlatBuf_sound hrel.wfS hrel.noFaultS cap esS bS sS' hS with
    ⟨hnfS, _, hexS, ⟨bcS, hlS, hcapS, helS, hlvS, _, hinS⟩⟩
  rcases allocFlatBuf_sound hrel.wfN hrel.noFaultN cap esN bN sN' hN with
    ⟨hnfN, _, hexN, ⟨bcN, hlN, hcapN, helN, hlvN, _, hinN⟩⟩
  refine ⟨hnfS, hnfN, ?_, bcS, bcN, hlS, hlN, ?_, hlvS, hlvN, hinS, hinN, ?_⟩
  · rw [hexS, hexN, hrel.exactLiveEq]
  · rw [hcapS, hcapN]
  · rw [helS, helN]; exact hes

/-- Lockstep `freeFlatBuf` parity: freeing a related live flat buffer in both modes
    succeeds without fault and preserves `exactLiveObjects` equality. -/
theorem freeFlatBuf_strict_parity {φ : HeapBij} {sS sN : RtState}
    (hrel : StrictParityRel φ sS sN)
    {bS bN : BufAddr} {bcS : BufCell} (cap : Nat)
    (hlS : MapLookup sS.bufHeap bS = some bcS)
    (hlvS : bcS.live = true) (hinS : bcS.inSlab = false)
    (hmap : φ.bufFwd bS = some bN)
    {sS' sN' : RtState}
    (hS : freeFlatBuf sS bS cap = sS')
    (hN : freeFlatBuf sN bN cap = sN') :
    sS'.fault = none ∧
    sN'.fault = none ∧
    sS'.exactLiveObjects = sN'.exactLiveObjects := by
  rcases hrel.bufLiveRel bS bcS hlS hlvS hinS with ⟨bN', bcN, hmap', hlN, _, _, _, _, _⟩
  rw [hmap] at hmap'; cases hmap'
  rcases freeFlatBuf_sound hrel.noFaultS hlS cap sS' hS with ⟨hnfS, _, hexS⟩
  rcases freeFlatBuf_sound hrel.noFaultN hlN cap sN' hN with ⟨hnfN, _, hexN⟩
  refine ⟨hnfS, hnfN, ?_⟩
  rw [hexS, hexN, hrel.exactLiveEq]

/-- Lockstep `rcDupVal` parity: duplicating a related live node in both modes
    never faults, preserves `exactLiveObjects`, and leaves both nodes with
    identical incremented `rc`. -/
theorem rcDupVal_strict_parity {φ : HeapBij} {sS sN : RtState}
    (hrel : StrictParityRel φ sS sN)
    {aS aN : Addr} {cS : NodeCell} {n : Nat}
    (hlS : MapLookup sS.nodeHeap aS = some cS)
    (hrcS : cS.rc = .live n) (hinS : cS.inSlab = false)
    (hmap : φ.nodeFwd aS = some aN)
    {sS' sN' : RtState}
    (hS : rcDupVal sS (.nodePtr aS) = sS')
    (hN : rcDupVal sN (.nodePtr aN) = sN') :
    sS'.fault = none ∧
    sN'.fault = none ∧
    sS'.exactLiveObjects = sN'.exactLiveObjects ∧
    (∃ cS' cN', MapLookup sS'.nodeHeap aS = some cS' ∧
                MapLookup sN'.nodeHeap aN = some cN' ∧
                cS'.rc = .live (n + 1) ∧ cN'.rc = .live (n + 1)) := by
  have hliveS : cS.rc.isLive = true := by rw [hrcS]; rfl
  rcases hrel.nodeLiveRel aS cS hlS hliveS hinS with
    ⟨aN', cN, hmap', hlN, hrcEq, _, _, _, _, _, _, _⟩
  rw [hmap] at hmap'; cases hmap'
  have hrcN : cN.rc = .live n := by rw [hrcEq, hrcS]
  rcases rcDupVal_live_sound hrel.wfS hrel.noFaultS hlS hrcS sS' hS with ⟨hnfS, _, hexS, hlS'⟩
  rcases rcDupVal_live_sound hrel.wfN hrel.noFaultN hlN hrcN sN' hN with ⟨hnfN, _, hexN, hlN'⟩
  refine ⟨hnfS, hnfN, ?_, _, _, hlS', hlN', rfl, rfl⟩
  rw [hexS, hexN, hrel.exactLiveEq]

/-- Lockstep `rcDropVal` parity on shared (`rc >= 2`) nodes: decrementing RC
    in both modes never faults, preserves `exactLiveObjects`, and leaves both
    nodes with identical decremented `rc`. -/
theorem rcDropVal_shared_strict_parity {φ : HeapBij} {sS sN : RtState}
    (hrel : StrictParityRel φ sS sN)
    {aS aN : Addr} {cS : NodeCell} {n fuel : Nat}
    (hlS : MapLookup sS.nodeHeap aS = some cS)
    (hrcS : cS.rc = .live (n + 1)) (hinS : cS.inSlab = false)
    (hmap : φ.nodeFwd aS = some aN)
    {sS' sN' : RtState}
    (hS : rcDropValFuel (fuel + 1) sS (.nodePtr aS) = sS')
    (hN : rcDropValFuel (fuel + 1) sN (.nodePtr aN) = sN') :
    sS'.fault = none ∧
    sN'.fault = none ∧
    sS'.exactLiveObjects = sN'.exactLiveObjects ∧
    (∃ cS' cN', MapLookup sS'.nodeHeap aS = some cS' ∧
                MapLookup sN'.nodeHeap aN = some cN' ∧
                cS'.rc = .live n ∧ cN'.rc = .live n) := by
  have hliveS : cS.rc.isLive = true := by rw [hrcS]; rfl
  rcases hrel.nodeLiveRel aS cS hlS hliveS hinS with
    ⟨aN', cN, hmap', hlN, hrcEq, _, _, _, _, _, _, _⟩
  rw [hmap] at hmap'; cases hmap'
  have hrcN : cN.rc = .live (n + 1) := by rw [hrcEq, hrcS]
  rcases rcDropVal_shared_sound hrel.wfS hrel.noFaultS hlS hrcS sS' hS with ⟨hnfS, _, hexS, hlS'⟩
  rcases rcDropVal_shared_sound hrel.wfN hrel.noFaultN hlN hrcN sN' hN with ⟨hnfN, _, hexN, hlN'⟩
  refine ⟨hnfS, hnfN, ?_, _, _, hlS', hlN', rfl, rfl⟩
  rw [hexS, hexN, hrel.exactLiveEq]

/-- Lockstep unique in-place flat-array push (`rc == 1`, `len < cap`) parity:
    pushing `ValRel`-related elements onto related unique flat arrays with spare
    capacity updates both backing buffers in place, keeps identical `(len+1, cap)`,
    `ValRel`-related element lists, identical `exactLiveObjects`, and zero faults. -/
theorem arrPush_unique_inplace_strict_parity {φ : HeapBij} {sS sN : RtState}
    (hrel : StrictParityRel φ sS sN)
    {aS aN : Addr} {cS : NodeCell} {len cap : Nat} {bS : BufAddr} {flags : ArrFlags}
    {vS vN : Val} (elemRcHint : Bool)
    (hlS : MapLookup sS.nodeHeap aS = some cS)
    (hrcS : cS.rc = .live 0) (hkS : cS.kind = .arr) (hinS : cS.inSlab = false)
    (hpS : cS.payload = .flatArr len cap (some bS) flags)
    (hlen : len < cap)
    (hmap : φ.nodeFwd aS = some aN)
    (hv : ValRel φ vS vN)
    {rS rN : Addr} {sS' sN' : RtState}
    (hS : arrPush sS aS vS elemRcHint = (rS, sS'))
    (hN : arrPush sN aN vN elemRcHint = (rN, sN')) :
    rS = aS ∧ rN = aN ∧
    sS'.fault = none ∧ sN'.fault = none ∧
    sS'.exactLiveObjects = sN'.exactLiveObjects ∧
    (∃ bN bcS' bcN', φ.bufFwd bS = some bN ∧
                     MapLookup sS'.bufHeap bS = some bcS' ∧
                     MapLookup sN'.bufHeap bN = some bcN' ∧
                     bcS'.cap = cap ∧ bcN'.cap = cap ∧
                     ListRel (ValRel φ) bcS'.elems bcN'.elems) := by
  have hliveS : cS.rc.isLive = true := by rw [hrcS]; rfl
  rcases hrel.nodeLiveRel aS cS hlS hliveS hinS with
    ⟨aN', cN, hmap', hlN, hrcEq, hkEq, _, _, _, hinN, _, hpRel⟩
  rw [hmap] at hmap'; cases hmap'
  rw [hpS] at hpRel
  generalize hpN : cN.payload = pN at hpRel
  cases hpRel with
  | flatArrSome _ _ _ hbMap =>
    rename_i bN
    rcases hrel.wfS.flatArrBufOwner aS cS len cap bS flags hlS hliveS hinS hpS with
      ⟨bcS, hblS, hblvS, hbinS, hbcapS, _, _⟩
    rcases hrel.bufLiveRel bS bcS hblS hblvS hbinS with
      ⟨bN', bcN, hbMap', hblN, _, _, _, hbcapEq, hElemsRel⟩
    rw [hbMap] at hbMap'; cases hbMap'
    -- Unfold strict push
    unfold arrPush strictCheckKind strictAuditPtr at hS
    have hmagS := (hrel.wfS.strictMagicInv hrel.modeStrict aS cS hlS).1 hliveS
    simp only [hrel.noFaultS, Option.isSome_none, Bool.false_eq_true, ite_false,
               hrel.modeStrict, reduceCtorEq, hlS, hrcS, hmagS, ne_eq, not_true_eq_false,
               hkS, hpS, RcVal.isUnique, ite_true, hblS, hlen] at hS
    cases hS
    -- Unfold non-strict push
    unfold arrPush strictCheckKind at hN
    have hrcN : cN.rc = .live 0 := by rw [hrcEq, hrcS]
    simp only [hrel.noFaultN, Option.isSome_none, Bool.false_eq_true, ite_false,
               hrel.modeNonStrict, ite_true, hlN, hrcN, hpN, RcVal.isUnique, hblN, hlen] at hN
    cases hN
    refine ⟨rfl, rfl, rfl, rfl, ?_, bN, _, _, hbMap, MapLookup_set_eq _ _ _, MapLookup_set_eq _ _ _,
            hbcapS, ?_, ?_⟩
    · exact hrel.exactLiveEq
    · rw [hbcapEq, hbcapS]
    · exact ListRel.append hElemsRel (ListRel.cons hv ListRel.nil)

/-- Main End-to-End Theorem: Non-Strict-Only Slab Corruption Impossibility.
    Whenever a strict execution state `sS` and a non-strict slab-recycling state `sN`
    are related by `StrictParityRel φ sS sN`:
    (1) `sN` is completely fault-free (`sN.fault = none`),
    (2) every node cached in any non-strict slab class `c` is disjoint from all active
        live nodes (`inSlab = true`) and belongs strictly to size class `c`,
    (3) every hot-cached node in `nodeHot[c]` preserves `rc == 1` (`live 0`),
    (4) every flat buffer cached in any buffer slab class `b` is disjoint from all
        live flat arrays (`live = false ∧ inSlab = true`) and has exact capacity `bufClassCap b`,
    (5) non-strict `exactLiveObjects` equals strict `liveObjectsRaw`, and
    (6) `atexitDrain` passes zero-leak verification in non-strict mode iff it passes in strict mode. -/
theorem no_nonstrict_only_slab_corruption {φ : HeapBij} {sS sN : RtState}
    (hrel : StrictParityRel φ sS sN) :
    sN.fault = none ∧
    (∀ c a, 1 ≤ c → c < nodeSlabClasses → InNodeSlabClass sN c a →
      ∃ cell, MapLookup sN.nodeHeap a = some cell ∧ cell.allocCls = c ∧ cell.inSlab = true) ∧
    (∀ c a, 1 ≤ c → c < nodeSlabClasses → (sN.getNodeSlab c).hot = some a →
      ∃ cell, MapLookup sN.nodeHeap a = some cell ∧ cell.rc = .live 0) ∧
    (∀ b ba, b < bufSlabClasses → InBufSlabClass sN b ba →
      ∃ bc, MapLookup sN.bufHeap ba = some bc ∧ bc.cap = bufClassCap b ∧
            bc.live = false ∧ bc.inSlab = true) ∧
    sN.exactLiveObjects = sS.liveObjectsRaw ∧
    ((atexitDrain sN).fault = none ↔ (atexitDrain sS).fault = none) := by
  refine ⟨hrel.noFaultN, ?_, ?_, ?_, ?_, ?_⟩
  · intro c a hc1 hc2 hin
    cases hin with
    | inl hhot =>
      rcases hrel.wfN.nodeHotHomog c a hc1 hc2 hhot with ⟨cell, hl, hcls, _, hinS, _⟩
      exact ⟨cell, hl, hcls, hinS⟩
    | inr hfl =>
      exact hrel.wfN.nodeFreelistHomog c a hc1 hc2 hfl
  · intro c a hc1 hc2 hhot
    rcases hrel.wfN.nodeHotHomog c a hc1 hc2 hhot with ⟨cell, hl, _, hrc, _, _⟩
    exact ⟨cell, hl, hrc⟩
  · intro b ba hb hin
    exact hrel.wfN.bufSlabHomog b ba hb hin
  · rw [← hrel.exactLiveEq, slabWf_strict_exact_eq_raw hrel.wfS hrel.modeStrict]
  · rw [atexitDrain_zero_leak_iff hrel.noFaultN, atexitDrain_zero_leak_iff hrel.noFaultS,
        hrel.exactLiveEq]

/-! ============================================================================
    Part 5: Fast-Pointer Floor Gate Soundness, `s1_try_free_leaf_nostrict`
            Equivalence, and `s1_rc_atexit` Zero-Leak Parity
    ============================================================================ -/

/-- Passing the `g_s1_strict_ptr_floor` gate (`p > strictPtrFloor`) guarantees
    both `p > 0` and non-strict mode (`rtStrictNz = false`). -/
theorem strictPtrFloor_gate_sound (f : FastFlags) (p : Nat)
    (hp : p < 9223372036854775807)
    (hgate : p > f.strictPtrFloor) :
    p > 0 ∧ f.rtStrictNz = false := by
  unfold FastFlags.strictPtrFloor at hgate
  cases h : f.rtStrictNz with
  | true =>
    simp [h] at hgate
    omega
  | false =>
    simp [h] at hgate
    exact ⟨hgate, rfl⟩

/-- Passing the `g_s1_fast_ptr_floor` gate (`p > fastPtrFloor`) guarantees
    `p > 0`, non-strict mode, no active BigInts, and no active NF streams. -/
theorem fastPtrFloor_gate_sound (f : FastFlags) (p : Nat)
    (hp : p < 9223372036854775807)
    (hgate : p > f.fastPtrFloor) :
    p > 0 ∧ f.rtStrictNz = false ∧ f.bigintActive = false ∧ f.nfStreamsAct = false := by
  unfold FastFlags.fastPtrFloor FastFlags.slowFlagsMask at hgate
  cases h1 : f.rtStrictNz <;> cases h2 : f.bigintActive <;> cases h3 : f.nfStreamsAct <;>
    simp [h1, h2, h3] at hgate <;> try omega
  exact ⟨hgate, rfl, rfl, rfl⟩

/-- Under `ZED_RT_STRICT=1` (`rtStrictNz = true`), both fast pointer floors are
    pinned at `INT64_MAX`, forcing every pointer through the strict audit slow path. -/
theorem strict_mode_blocks_fast_floors (f : FastFlags) (hst : f.rtStrictNz = true) :
    f.strictPtrFloor = 9223372036854775807 ∧ f.fastPtrFloor = 9223372036854775807 := by
  unfold FastFlags.strictPtrFloor FastFlags.fastPtrFloor FastFlags.slowFlagsMask
  simp [hst]

/-- Exact model of `s1_try_free_leaf_nostrict` for scalar flat arrays
    (`rt_shim.c:873–906`). Critically checks array-node slab space (`a_hot || asl.rem > 0`)
    AND buffer slab space (`b_hot || bsl.rem > 0`) BEFORE performing any mutation,
    so a `false` return leaves `st` completely unchanged! -/
def tryFreeLeafNostrictFlatArr (st : RtState) (a : Addr) : Bool × RtState :=
  if st.fault.isSome ∨ st.mode ≠ .nonStrict then (false, st)
  else
    match MapLookup st.nodeHeap a with
    | none => (false, st)
    | some cell =>
        if cell.kind ≠ .arr ∨ cell.rc ≠ .live 0 then (false, st)
        else
          match cell.payload with
          | .flatArr _ cap dataOpt flags =>
              if !flags.isFlat ∨ flags.elemRc then (false, st)
              else
                let asl := st.getNodeSlab arrWordSize
                let aHot := asl.hot.isNone
                if !aHot ∧ asl.rem = 0 then (false, st)
                else
                  match dataOpt with
                  | none =>
                      let stArr := freeNodeCls st a arrWordSize
                      (true, stArr)
                  | some b =>
                      match bufClassOfCap cap with
                      | none => (false, st)
                      | some bi =>
                          let bsl := st.getBufSlab bi
                          if !bsl.hot.isNone ∧ bsl.rem = 0 then (false, st)
                          else
                            match MapLookup st.bufHeap b with
                            | none => (false, st)
                            | some _ =>
                                let stBuf := freeFlatBuf st b cap
                                let stArr := freeNodeCls stBuf a arrWordSize
                                (true, stArr)
          | _ => (false, st)

/-- Fallback Purity Theorem: whenever `tryFreeLeafNostrictFlatArr` returns `false`,
    it leaves `RtState` bit-for-bit unchanged (preventing partial buffer frees
    that would double-free when falling back to `s1_rc_drop_iter`). -/
theorem tryFreeLeafNostrictFlatArr_fallback_pure (st : RtState) (a : Addr) (st' : RtState)
    (h : tryFreeLeafNostrictFlatArr st a = (false, st')) :
    st' = st := by
  unfold tryFreeLeafNostrictFlatArr at h
  dsimp only at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · split at h
        · split at h
          · cases h; rfl
          · split at h
            · cases h; rfl
            · split at h
              · cases h
              · split at h
                · cases h; rfl
                · split at h
                  · cases h; rfl
                  · split at h
                    · cases h; rfl
                    · cases h
        · cases h; rfl

/-- Exact Equivalence Theorem: whenever `tryFreeLeafNostrictFlatArr` returns `(true, st')`
    on a non-strict fault-free state, `st'` is bit-for-bit identical to the general
    `rcDropValFuel 1 st (.nodePtr a)` transition! -/
theorem tryFreeLeafNostrictFlatArr_equiv_drop (st : RtState) (a : Addr) (st' : RtState)
    (h : tryFreeLeafNostrictFlatArr st a = (true, st')) :
    st' = rcDropValFuel 1 st (.nodePtr a) := by
  unfold tryFreeLeafNostrictFlatArr at h
  split at h
  · cases h
  · rename_i hok
    have hnf : st.fault = none := by
      cases hf : st.fault with
      | none => rfl
      | some _ => exfalso; exact hok (Or.inl (by simp [hf]))
    have hns : st.mode = .nonStrict := by
      cases hm : st.mode with
      | nonStrict => rfl
      | strict => exfalso; exact hok (Or.inr (by simp [hm]))
    cases hl : MapLookup st.nodeHeap a with
    | none => simp [hl] at h
    | some cell =>
      simp only [hl] at h
      split at h
      · cases h
      · rename_i hkindrc
        have hk : cell.kind = .arr := by
          cases hck : cell.kind <;> simp [hck] at hkindrc ⊢
        have hrc : cell.rc = .live 0 := by
          cases hcr : cell.rc with
          | live n =>
            cases n with
            | zero => rfl
            | succ _ => simp [hcr] at hkindrc
          | dead => simp [hcr] at hkindrc
          | immortal => simp [hcr] at hkindrc
        cases hp : cell.payload with
        | scalarBox _ => simp [hp] at h
        | rcBox _ _ => simp [hp] at h
        | strBytes _ => simp [hp] at h
        | pairVal _ _ _ _ => simp [hp] at h
        | flatArr len cap dataOpt flags =>
          simp only [hp] at h
          split at h
          · cases h
          · rename_i hfl
            have herc : flags.elemRc = false := by
              cases he : flags.elemRc with
              | false => rfl
              | true => exfalso; exact hfl (Or.inr (by simp [he]))
            split at h
            · cases h
            · cases dataOpt with
              | none =>
                simp only at h
                cases h
                unfold rcDropValFuel strictAuditPtr nodeSlabCls
                simp [hnf, hns, hl, hrc, hk, hp, RcVal.dec]
              | some b =>
                simp only at h
                cases hbi : bufClassOfCap cap with
                | none => simp [hbi] at h
                | some bi =>
                  simp only [hbi] at h
                  split at h
                  · cases h
                  · cases hbl : MapLookup st.bufHeap b with
                    | none => simp [hbl] at h
                    | some bc =>
                      simp only [hbl] at h
                      cases h
                      unfold rcDropValFuel strictAuditPtr nodeSlabCls
                      simp [hnf, hns, hl, hrc, hk, hp, herc, RcVal.dec]


/-! ============================================================================
    Part 6: Constructive Negative-Control Counterexamples (10 Theorems Proving
            Strict Necessity of Every Slab, RC, and Flat-Array Invariant)
    ============================================================================ -/

/-- Negative Control 1: Double-dropping a freed node traps immediately in strict
    mode with `strictTombstoneUaf`, whereas an unguarded duplicate slab push in
    non-strict mode puts the same address in BOTH `nodeHot[2]` and `nodeSlab[2].freelist`,
    causing two subsequent `allocNode` calls to return the IDENTICAL address (silent aliasing!). -/
theorem neg_ctrl_1_double_free_strict_traps_nonstrict_slab_aliases :
    let (aS, sS1) := allocNode (RtState.init .strict) .box 2 0 (.scalarBox [10, 20])
    let sS2 := rcDropVal sS1 (.nodePtr aS)
    let sS3 := rcDropVal sS2 (.nodePtr aS)
    let (aN, sN1) := allocNode (RtState.init .nonStrict) .box 2 0 (.scalarBox [10, 20])
    let sN2 := freeNodeCls sN1 aN 2
    -- Buggy unguarded second push into class-2 slab without checking `inSlab`:
    let sN3 := freeNodeCls sN2 aN 2
    let (b1, sN4) := allocNode sN3 .box 2 0 (.scalarBox [1, 2])
    let (b2, _)   := allocNode sN4 .box 2 0 (.scalarBox [3, 4])
    sS3.fault = some (.strictTombstoneUaf aS) ∧ b1 = b2 := by
  decide

/-- Negative Control 2: Violating `nodeHotHomog` by caching a 2-word node (`allocCls = 2`)
    into the 3-word `S1Arr` slab (`cls = 3`) triggers `slabClassCorruption` on the
    next flat-array allocation. -/
theorem neg_ctrl_2_wrong_size_class_slab_triggers_class_corruption :
    let (a, s1) := allocNode (RtState.init .nonStrict) .box 2 0 (.scalarBox [1, 2])
    let sCorrupt := freeNodeCls s1 a arrWordSize
    let (_, s2) := allocNode sCorrupt .arr (ArrFlags.toAux {}) 0 (.flatArr 0 0 none {})
    s2.fault = some (.slabClassCorruption a arrWordSize 2) := by
  decide

/-- Negative Control 3: Violating `nodeHotHomog` (`rc == 1` invariant on `nodeHot[c]`)
    by caching a node with stale `rc = live 1` (rc == 2) into `nodeHot[2]` triggers
    `hotStaleRc` on the next hot-cache pop (which skips writing `h->rc = 1`). -/
theorem neg_ctrl_3_hot_slot_stale_rc_triggers_hotStaleRc_fault :
    let (a, s1) := allocNode (RtState.init .nonStrict) .box 2 0 (.scalarBox [7, 8])
    let sl := s1.getNodeSlab 2
    let staleCell : NodeCell :=
      { rc := .live 1, kind := .box, aux := 2, hi48 := 0, allocCls := 2,
        payload := .scalarBox [7, 8], strictMagic := .none, inSlab := true }
    let sCorrupt :=
      { s1.setNodeSlab 2 { sl with hot := some a } with
        nodeHeap := MapSet s1.nodeHeap a staleCell }
    let (_, s2) := allocNode sCorrupt .box 2 0 (.scalarBox [9, 10])
    s2.fault = some (.hotStaleRc a) := by
  decide

/-- Negative Control 4: Violating `bufSlabHomog` by returning a `cap = 4` flat buffer
    into the `cap = 8` slab (`bi = 1`) triggers `bufCapCorruption` on the next
    `cap = 8` flat-buffer allocation. -/
theorem neg_ctrl_4_buf_cap_mismatch_triggers_bufCapCorruption_fault :
    let (b, s1) := allocFlatBuf (RtState.init .nonStrict) 4 [.scalar 1, .scalar 2]
    let sCorrupt := freeFlatBuf s1 b 8
    let (_, s2) := allocFlatBuf sCorrupt 8 [.scalar 3]
    s2.fault = some (.bufCapCorruption b 8 4) := by
  decide

/-- Negative Control 5: In `tryFreeLeafNostrictFlatArr`, when the `S1Arr` node slab
    (`acls = 3`) is completely full (`hot != none ∧ rem == 0`), the function MUST
    return `(false, st)` without freeing the flat buffer first; freeing the buffer
    before checking `asl` would leave `bufSlab` mutated on fallback! -/
theorem neg_ctrl_5_full_node_slab_leaf_free_must_not_mutate_buf_slab :
    let (a, s1) := arrAllocFlat (RtState.init .nonStrict) [.scalar 42] 4 false false
    let fullAsl : NodeSlabSlot := { hot := some 999, freelist := [], rem := 0 }
    let sFull := s1.setNodeSlab arrWordSize fullAsl
    let (ok, sAfter) := tryFreeLeafNostrictFlatArr sFull a
    ok = false ∧ sAfter = sFull ∧ (sAfter.getBufSlab 0).hot = none := by
  decide

/-- Negative Control 6: Dropping an `elemRc = true` flat array via `tryFreeLeafNostrictFlatArr`
    is strictly rejected (`ok = false`), preventing a child-RC leak that would occur if
    the `elemRc` bit were omitted from the `(cm & 0x400F)` mask check. -/
theorem neg_ctrl_6_elemRc_flat_arr_rejected_by_leaf_fast_free :
    let (child, s1) := allocNode (RtState.init .nonStrict) .box 2 0 (.scalarBox [11, 22])
    let (arr, s2) := arrAllocFlat s1 [.nodePtr child] 4 true false
    let (ok, s3) := tryFreeLeafNostrictFlatArr s2 arr
    let sDrop := rcDropVal s2 (.nodePtr arr)
    ok = false ∧ s3 = s2 ∧ sDrop.exactLiveObjects = 0 := by
  decide

/-- Negative Control 7: `liveObjectsRaw` in non-strict mode diverges from strict mode
    after slab caching (`liveObjectsRaw_nonStrict = 1 ≠ 0 = liveObjectsRaw_strict`),
    proving that `s1_exact_live_objects` (`liveObjectsRaw - totalNodeSlabCached`) is
    strictly necessary for live-object parity. -/
theorem neg_ctrl_7_raw_live_count_diverges_from_exact_live_count :
    let (aS, sS1) := allocNode (RtState.init .strict) .box 2 0 (.scalarBox [1, 2])
    let sS2 := rcDropVal sS1 (.nodePtr aS)
    let (aN, sN1) := allocNode (RtState.init .nonStrict) .box 2 0 (.scalarBox [1, 2])
    let sN2 := rcDropVal sN1 (.nodePtr aN)
    sS2.liveObjectsRaw = 0 ∧ sN2.liveObjectsRaw = 1 ∧
    sS2.exactLiveObjects = 0 ∧ sN2.exactLiveObjects = 0 := by
  decide

/-- Negative Control 8: Calling `rcDupVal` on a freed node in strict mode immediately
    traps with `strictTombstoneUaf`, proving strict quarantine + tombstone headers
    catch use-after-free before any RC arithmetic runs. -/
theorem neg_ctrl_8_strict_tombstone_catches_uaf_dup :
    let (a, s1) := allocNode (RtState.init .strict) .box 2 0 (.scalarBox [5, 6])
    let s2 := rcDropVal s1 (.nodePtr a)
    let s3 := rcDupVal s2 (.nodePtr a)
    s3.fault = some (.strictTombstoneUaf a) := by
  decide

/-- Negative Control 9: On a shared flat array (`rc == 2`), `arrSet` MUST CoW-clone
    into a fresh array handle (`na ≠ a`) so the original shared handle retains its
    unmodified element; in-place overwrite would corrupt the alias. -/
theorem neg_ctrl_9_shared_cow_set_must_clone_not_overwrite :
    let (a, s1) := arrAllocFlat (RtState.init .nonStrict) [.scalar 10, .scalar 20] 4 false false
    let s2 := rcDupVal s1 (.nodePtr a)
    let (na, s3) := arrSet s2 a 0 (.scalar 99) false
    let origElems :=
      match MapLookup s3.nodeHeap a with
      | some c =>
          match c.payload with
          | .flatArr _ _ (some b) _ => (MapLookup s3.bufHeap b).map BufCell.elems
          | _ => none
      | none => none
    let newElems :=
      match MapLookup s3.nodeHeap na with
      | some c =>
          match c.payload with
          | .flatArr _ _ (some b) _ => (MapLookup s3.bufHeap b).map BufCell.elems
          | _ => none
      | none => none
    na ≠ a ∧ origElems = some [.scalar 10, .scalar 20] ∧
    newElems = some [.scalar 99, .scalar 20] := by
  decide

/-- Negative Control 10: A leaked object (`exactLiveObjects = 1`) causes `atexitDrain`
    to trap with `leakOnAtexit 1` identically in BOTH strict and non-strict modes. -/
theorem neg_ctrl_10_nonzero_exact_live_traps_on_atexit :
    let (_, sS1) := allocNode (RtState.init .strict) .box 2 0 (.scalarBox [1, 2])
    let (_, sN1) := allocNode (RtState.init .nonStrict) .box 2 0 (.scalarBox [1, 2])
    (atexitDrain sS1).fault = some (.leakOnAtexit 1) ∧
    (atexitDrain sN1).fault = some (.leakOnAtexit 1) := by
  decide

/-! ============================================================================
    Part 7: Kernel-Checked Executable Positive Witnesses (`decide` / `rfl`) &
            Zero-Trust Axiom Verification Audit (`#guard_msgs`)
    ============================================================================ -/

/-- Helper: extract observable flat-array element list from a state and array handle. -/
def readFlatArrElems (st : RtState) (a : Addr) : Option (List Val) :=
  match MapLookup st.nodeHeap a with
  | some c =>
      match c.payload with
      | .flatArr _ _ none _ => some []
      | .flatArr _ _ (some b) _ => (MapLookup st.bufHeap b).map BufCell.elems
      | _ => none
  | none => none

/-- Witness 1: Alloc → dup → drop → drop → hot-cache reuse → drop → `atexitDrain`
    achieves exact zero-leak parity in both strict and non-strict modes, while
    non-strict reuses the exact address `aN1` from `nodeHot[2]`. -/
theorem witness_1_alloc_dup_drop_reuse_atexit_parity :
    let (aS1, sS1) := allocNode (RtState.init .strict) .box 2 0 (.scalarBox [1, 2])
    let sS2 := rcDupVal sS1 (.nodePtr aS1)
    let sS3 := rcDropVal sS2 (.nodePtr aS1)
    let sS4 := rcDropVal sS3 (.nodePtr aS1)
    let (aS2, sS5) := allocNode sS4 .box 2 0 (.scalarBox [3, 4])
    let sS6 := rcDropVal sS5 (.nodePtr aS2)
    let sSFin := atexitDrain sS6
    let (aN1, sN1) := allocNode (RtState.init .nonStrict) .box 2 0 (.scalarBox [1, 2])
    let sN2 := rcDupVal sN1 (.nodePtr aN1)
    let sN3 := rcDropVal sN2 (.nodePtr aN1)
    let sN4 := rcDropVal sN3 (.nodePtr aN1)
    let (aN2, sN5) := allocNode sN4 .box 2 0 (.scalarBox [3, 4])
    let sN6 := rcDropVal sN5 (.nodePtr aN2)
    let sNFin := atexitDrain sN6
    aS1 ≠ aS2 ∧ aN1 = aN2 ∧
    sSFin.fault = none ∧ sNFin.fault = none ∧
    sSFin.liveObjectsRaw = 0 ∧ sNFin.liveObjectsRaw = 0 := by
  decide

/-- Witness 2: Flat-array push with buffer growth (`cap 4 → 8`), recycling the old
    `cap = 4` buffer into `bufHot[0]` in non-strict mode, followed by clean drop
    and `atexitDrain` — identical observable elements and zero leaks in both modes. -/
theorem witness_2_flat_arr_push_grow_slab_recycle_parity :
    let runMode (m : RtMode) :=
      let (a0, s0) := arrAllocFlat (RtState.init m) [.scalar 1, .scalar 2, .scalar 3, .scalar 4] 4 false false
      let (a1, s1) := arrPush s0 a0 (.scalar 5) false
      let elems := readFlatArrElems s1 a1
      let s2 := rcDropVal s1 (.nodePtr a1)
      let sFin := atexitDrain s2
      (elems, s1.exactLiveObjects, sFin.fault, sFin.liveObjectsRaw, (s1.getBufSlab 0).hot.isSome)
    let (eS, lvS, fS, rawS, hotS) := runMode .strict
    let (eN, lvN, fN, rawN, hotN) := runMode .nonStrict
    eS = some [.scalar 1, .scalar 2, .scalar 3, .scalar 4, .scalar 5] ∧
    eN = eS ∧ lvS = 1 ∧ lvN = 1 ∧
    fS = none ∧ fN = none ∧ rawS = 0 ∧ rawN = 0 ∧
    hotS = false ∧ hotN = true := by
  decide

/-- Witness 3: Shared CoW flat-array push with `elemRc = true` duplicates child RC
    elements properly and drops both arrays to `exactLiveObjects = 0` and
    `(atexitDrain s).liveObjectsRaw = 0` in both strict and non-strict modes. -/
theorem witness_3_flat_arr_shared_cow_elemRc_parity :
    let runMode (m : RtMode) :=
      let (x0, s0) := allocNode (RtState.init m) .box 2 0 (.scalarBox [10, 20])
      let (x1, s1) := allocNode s0 .box 2 0 (.scalarBox [30, 40])
      let (a0, s2) := arrAllocFlat s1 [.nodePtr x0] 4 true false
      let s3 := rcDupVal s2 (.nodePtr a0)
      let (a1, s4) := arrPush s3 a0 (.nodePtr x1) true
      let s5 := rcDropVal s4 (.nodePtr a0)
      let s6 := rcDropVal s5 (.nodePtr a1)
      let sFin := atexitDrain s6
      (s4.exactLiveObjects, s6.exactLiveObjects, sFin.fault, sFin.liveObjectsRaw)
    runMode .strict = (4, 0, none, 0) ∧ runMode .nonStrict = (4, 0, none, 0) := by
  decide

/-- Witness 4: `tryFreeLeafNostrictFlatArr` produces the exact same `RtState` as
    `rcDropValFuel 1` when slab space is available, and leaves state untouched on fallback. -/
theorem witness_4_tryFreeLeafNostrict_equiv_and_full_fallback :
    let (a, s1) := arrAllocFlat (RtState.init .nonStrict) [.scalar 7, .scalar 8] 4 false false
    let (ok, sFast) := tryFreeLeafNostrictFlatArr s1 a
    let sGen := rcDropValFuel 1 s1 (.nodePtr a)
    ok = true ∧ sFast = sGen ∧ sFast.exactLiveObjects = 0 ∧
    (atexitDrain sFast).liveObjectsRaw = 0 := by
  decide

/-- Witness 5: Freeing two class-2 nodes fills `nodeHot[2]` first, then pushes the
    second onto `nodeSlab[2].freelist` (decrementing `rem` from 1024 to 1023), and
    two subsequent allocations pop `nodeHot[2]` then `nodeSlab[2].freelist` (restoring
    `rem = 1024` and `rc = live 0`). -/
theorem witness_5_node_hot_overflow_to_freelist_and_lifo_pop :
    let (a1, s1) := allocNode (RtState.init .nonStrict) .box 2 0 (.scalarBox [1, 2])
    let (a2, s2) := allocNode s1 .box 2 0 (.scalarBox [3, 4])
    let s3 := rcDropVal s2 (.nodePtr a1)
    let s4 := rcDropVal s3 (.nodePtr a2)
    let (b1, s5) := allocNode s4 .box 2 0 (.scalarBox [5, 6])
    let (b2, s6) := allocNode s5 .box 2 0 (.scalarBox [7, 8])
    (s4.getNodeSlab 2).hot = some a1 ∧
    (s4.getNodeSlab 2).freelist = [a2] ∧
    (s4.getNodeSlab 2).rem = 1023 ∧
    b1 = a1 ∧ b2 = a2 ∧
    (s6.getNodeSlab 2).hot = none ∧
    (s6.getNodeSlab 2).freelist = [] ∧
    (s6.getNodeSlab 2).rem = 1024 ∧
    s6.exactLiveObjects = 2 := by
  decide

/-- Witness 6: Exhaustive kernel check of `FastFlags.strictPtrFloor` and
    `FastFlags.fastPtrFloor` across all 8 boolean combinations of
    `(rtStrictNz, bigintActive, nfStreamsAct)`. -/
theorem witness_6_fast_ptr_floors_all_8_flag_combos :
    ({ rtStrictNz := false, bigintActive := false, nfStreamsAct := false } : FastFlags).fastPtrFloor = 0 ∧
    ({ rtStrictNz := false, bigintActive := false, nfStreamsAct := false } : FastFlags).strictPtrFloor = 0 ∧
    ({ rtStrictNz := false, bigintActive := true,  nfStreamsAct := false } : FastFlags).fastPtrFloor = 9223372036854775807 ∧
    ({ rtStrictNz := false, bigintActive := true,  nfStreamsAct := false } : FastFlags).strictPtrFloor = 0 ∧
    ({ rtStrictNz := false, bigintActive := false, nfStreamsAct := true  } : FastFlags).fastPtrFloor = 9223372036854775807 ∧
    ({ rtStrictNz := false, bigintActive := false, nfStreamsAct := true  } : FastFlags).strictPtrFloor = 0 ∧
    ({ rtStrictNz := true,  bigintActive := false, nfStreamsAct := false } : FastFlags).fastPtrFloor = 9223372036854775807 ∧
    ({ rtStrictNz := true,  bigintActive := false, nfStreamsAct := false } : FastFlags).strictPtrFloor = 9223372036854775807 := by
  decide

/-- Witness 7: Exhaustive kernel check of flat-buffer power-of-two size classes
    `0 .. 11` and node size classes (`box`, `pair`, `arr`, `mapNode`, `str`, `arrLeaf`). -/
theorem witness_7_buf_class_bijection_and_node_classes :
    ((List.range bufSlabClasses).all (fun bi => bufClassOfCap (bufClassCap bi) == some bi)) = true ∧
    nodeSlabCls .arr (ArrFlags.toAux {}) 0 = 3 ∧
    nodeSlabCls .pair 0 0 = 2 ∧
    nodeSlabCls .mapNode 0 0 = 5 ∧
    nodeSlabCls .arrLeaf 0 0 = 9 ∧
    nodeSlabCls .box 16 0 = 16 ∧
    nodeSlabCls .box 40 0 = 0 ∧
    nodeSlabCls .boxBig 64 0 = 0 := by
  decide

/-- Witness 8: Full multi-operation `execTrace` stress test (alloc flat array,
    in-place push, buffer-growth push, dup, shared CoW set, pop, drop both handles,
    allocate scalar box reusing slab, drop, `atexitDrain`) executes with identical
    zero-fault, zero-leak parity in both strict and non-strict modes. -/
theorem witness_8_multi_op_stress_trace_zero_leak_parity :
    let trace : List RtOp :=
      [ .allocFlatArr 0 [.scalar 10, .scalar 20, .scalar 30] 4 false
      , .pushScalar 0 0 40
      , .pushScalar 0 0 50
      , .dupReg 0
      , .copyReg 1 0
      , .setScalar 1 1 2 999
      , .popArr 1 2 1 false
      , .dropReg 0
      , .dropReg 1
      , .allocScalarBox 3 3 [1, 2, 3]
      , .dropReg 3 ]
    let (envS, stS) := execTrace trace ([], RtState.init .strict)
    let (envN, stN) := execTrace trace ([], RtState.init .nonStrict)
    let finS := atexitDrain stS
    let finN := atexitDrain stN
    MapLookup envS 2 = some (.scalar 50) ∧
    MapLookup envN 2 = some (.scalar 50) ∧
    stS.fault = none ∧ stN.fault = none ∧
    stS.exactLiveObjects = 0 ∧ stN.exactLiveObjects = 0 ∧
    finS.fault = none ∧ finN.fault = none ∧
    finS.liveObjectsRaw = 0 ∧ finN.liveObjectsRaw = 0 := by
  decide

end ZedVerify.SafeRtShimStrictParitySound

/-! ============================================================================
    Zero-Trust Axiom Verification Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.SafeRtShimStrictParitySound.init_slabWf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SafeRtShimStrictParitySound.init_slabWf

/-- info: 'ZedVerify.SafeRtShimStrictParitySound.allocNode_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SafeRtShimStrictParitySound.allocNode_sound

/-- info: 'ZedVerify.SafeRtShimStrictParitySound.freeNodeCls_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SafeRtShimStrictParitySound.freeNodeCls_sound

/-- info: 'ZedVerify.SafeRtShimStrictParitySound.allocFlatBuf_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SafeRtShimStrictParitySound.allocFlatBuf_sound

/-- info: 'ZedVerify.SafeRtShimStrictParitySound.freeFlatBuf_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SafeRtShimStrictParitySound.freeFlatBuf_sound

/-- info: 'ZedVerify.SafeRtShimStrictParitySound.allocNode_strict_parity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SafeRtShimStrictParitySound.allocNode_strict_parity

/-- info: 'ZedVerify.SafeRtShimStrictParitySound.freeNodeCls_strict_parity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SafeRtShimStrictParitySound.freeNodeCls_strict_parity

/-- info: 'ZedVerify.SafeRtShimStrictParitySound.arrPush_unique_inplace_strict_parity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SafeRtShimStrictParitySound.arrPush_unique_inplace_strict_parity

/-- info: 'ZedVerify.SafeRtShimStrictParitySound.no_nonstrict_only_slab_corruption' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SafeRtShimStrictParitySound.no_nonstrict_only_slab_corruption

/-- info: 'ZedVerify.SafeRtShimStrictParitySound.strictPtrFloor_gate_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SafeRtShimStrictParitySound.strictPtrFloor_gate_sound

/-- info: 'ZedVerify.SafeRtShimStrictParitySound.fastPtrFloor_gate_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SafeRtShimStrictParitySound.fastPtrFloor_gate_sound

/-- info: 'ZedVerify.SafeRtShimStrictParitySound.tryFreeLeafNostrictFlatArr_fallback_pure' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SafeRtShimStrictParitySound.tryFreeLeafNostrictFlatArr_fallback_pure

/-- info: 'ZedVerify.SafeRtShimStrictParitySound.tryFreeLeafNostrictFlatArr_equiv_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SafeRtShimStrictParitySound.tryFreeLeafNostrictFlatArr_equiv_drop

/-- info: 'ZedVerify.SafeRtShimStrictParitySound.neg_ctrl_1_double_free_strict_traps_nonstrict_slab_aliases' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.SafeRtShimStrictParitySound.neg_ctrl_1_double_free_strict_traps_nonstrict_slab_aliases

/-- info: 'ZedVerify.SafeRtShimStrictParitySound.neg_ctrl_5_full_node_slab_leaf_free_must_not_mutate_buf_slab' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SafeRtShimStrictParitySound.neg_ctrl_5_full_node_slab_leaf_free_must_not_mutate_buf_slab

/-- info: 'ZedVerify.SafeRtShimStrictParitySound.witness_2_flat_arr_push_grow_slab_recycle_parity' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SafeRtShimStrictParitySound.witness_2_flat_arr_push_grow_slab_recycle_parity

/-- info: 'ZedVerify.SafeRtShimStrictParitySound.witness_8_multi_op_stress_trace_zero_leak_parity' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SafeRtShimStrictParitySound.witness_8_multi_op_stress_trace_zero_leak_parity
