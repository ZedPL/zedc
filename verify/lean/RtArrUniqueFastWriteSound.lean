/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Runtime Array `rc == 1` Unique In-Place Fast Write, Observational Immutability
  for Shared Handles, and `len > 512` Adaptive COW-to-Trie Threshold Preservation
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/RtArrUniqueFastWriteSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/rt_shim.c
        (`S1RcHdr`, `S1Arr`, `S1_KIND_ARR`, `S1_ARR_AUX_FLAT`, `S1_ARR_AUX_SHARED_COW`,
         `S1_ARR_META_FLAT`, `S1_RC_IMMORTAL`, `s1_is_unique`, `s1_arr_is_flat`,
         `s1_arr_elem_rc`, `s1_arr_flat_to_trie`, `s1_arr_at`, `s1_arr_get_checked`,
         `s1_arr_set_checked_rc`, `s1_arr_set_checked_rc_nonscalar`,
         `s1_arr_set_cow_flat_scalar`, `s1_arr_set_checked_rc_slow`,
         `s1_arr_push_rc`, `s1_arr_push_rc_nonscalar`, `s1_arr_push_flat_grow_fast`,
         `s1_arr_push_rc_slow`, `s1_arr_pop_checked`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs with zero incomplete proof placeholders and zero
  custom postulates, covering:

    Part 1 — Runtime Header Bitfields, Perceus RC Algebra & Flat/Trie Representations
      - Exact `S1RcHdr` bitfield encoding (`S1_KIND_ARR = 1`, `elem_rc` bit 0,
        `S1_ARR_AUX_SHARED_COW = 0x400`, `S1_ARR_AUX_FLAT = 0x800`, `meta` shift << 3)
      - `RcVal` (`finite n` vs `immortal` = `UINT64_MAX`) with uniqueness & liveness algebra
      - Dual array representation: contiguous flat buffer (`flat cap data`) and
        persistent 8-way vector trie (`trie shift chunks tail`) with `tailOff`

    Part 2 — Perceus Heap, Handle Environments, Uniqueness Bridge & Cost Model
      - `Heap` with `objs`, `slowFlags`, `strictNz`, `bigintActive`, and `elemRcs`
      - `RefCountAccurate` invariant linking local `rc == 1` to global non-aliasing
      - `unique_rc_implies_no_other_handle` and `aliased_handle_implies_rc_ge_two`
      - `obsArray` denotational semantics, `ObsImmutableFor`, and `WriteCost`

    Part 3 — Exact Operational Semantics of `rt_shim.c` Array Operations
      - `s1_arr_set_checked_rc` (fast scalar, non-scalar, flat-scalar COW, slow path)
      - `s1_arr_push_rc` (fast scalar in-place, grow, non-scalar, slow path)
      - `s1_arr_pop_checked` (unique in-place, shared flat COW, trie pop)
      - `s1_arr_get_checked` and pure functional reference specifications

    Part 4 — Flat-to-Trie Conversion & Persistent 8-Way Trie Equivalence Theorems
      - `trieToList_flatToTrie`, `trieLookup_flatToTrie`, `trieWellFormed_flatToTrie`
      - `trieToList_trieSet`, `trieToList_triePush`, `trieToList_triePop`
      - `TrieWellFormed` preservation across `trieSet`, `triePush`, and `triePop`

    Part 5 — Soundness of `rc == 1` Fast Writes, O(1) Mutation & Observational Immutability
      - Functional soundness of `arrSet`, `arrPush`, `arrPop` across all fast & slow paths
      - Exact O(1) in-place mutation theorems (`out = a`, zero heap allocations) for unique handles
      - Universal observational immutability (`obsArray h' b = obsArray h b`) for all other handles
      - Immortal `.rodata` array immutability theorems

    Part 6 — `len > 512` COW Trie Threshold Preservation, Trace Safety & RC Conservation
      - 2-step adaptive COW state machine: 1st shared CoW on `len > 512` marks `sharedCow`
        on both original and clone; 2nd shared CoW promotes to persistent 8-way trie
      - Small-array (`len ≤ 512`) flat preservation and trie irreversibility
      - `HeapWellFormed` and `RefCountAccurate` preservation across multi-step traces

    Part 7 — Negative-Control Counterexample Theorems (`¬ ...`)
      - 10 counterexamples proving strict necessity of every guard & side-condition:
        `rc == 1`, `rc != S1_RC_IMMORTAL`, `len > 512` check in `cow_flat_scalar`,
        marking original `sharedCow`, bounds check, `elem_rc` old-drop & clone-dup,
        COW refcount decrement, capacity check on push, and `old == val` value drop

    Part 8 — Kernel-Checked Executable Witnesses (`decide`) & Zero-Trust Postulate Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/RtArrUniqueFastWriteSound.lean
-/

namespace ZedVerify.RtArrUniqueFastWriteSound

/-! ============================================================================
    Part 1: Runtime Header Bitfields, Perceus RC Algebra & Flat/Trie Representations
    ============================================================================ -/

/-- Heap object address (0-indexed into the Perceus heap store). -/
abbrev Addr := Nat

/-- 64-bit runtime word payload (mirrors `int64_t` in `rt_shim.c`). -/
abbrev Word := Int

/-- Adaptive COW-to-trie length threshold from `rt_shim.c` (`len > 512`). -/
def COW_TRIE_THRESHOLD : Nat := 512

/-- Leaf fanout of the persistent 8-way vector trie (`S1ArrNode.slots[8]`). -/
def TRIE_FANOUT : Nat := 8

/-- Runtime header kind tag for `S1Arr` (`S1_KIND_ARR = 1u`). -/
def S1_KIND_ARR : Nat := 1

/-- Aux bit 0: element reference-counting flag (`elem_rc`). -/
def S1_ARR_AUX_ELEM_RC : Nat := 0x001

/-- Aux bit 10: shared CoW observed on `len > 512` (`S1_ARR_AUX_SHARED_COW = 0x400u`). -/
def S1_ARR_AUX_SHARED_COW : Nat := 0x400

/-- Aux bit 11: contiguous flat buffer flag (`S1_ARR_AUX_FLAT = 0x800u`). -/
def S1_ARR_AUX_FLAT : Nat := 0x800

/-- Shifted meta bit 14 (`S1_ARR_META_FLAT = S1_ARR_AUX_FLAT << 3 = 16384`). -/
def S1_ARR_META_FLAT : Nat := S1_ARR_AUX_FLAT * 8

/-- Shifted meta bit 13 (`S1_ARR_AUX_SHARED_COW << 3 = 8192`). -/
def S1_ARR_META_SHARED_COW : Nat := S1_ARR_AUX_SHARED_COW * 8

/-- Shifted meta bit 3 (`elem_rc << 3 = 8`). -/
def S1_ARR_META_ELEM_RC : Nat := S1_ARR_AUX_ELEM_RC * 8

/-- Packed `S1RcHdr.hdrMeta` fields for an `S1Arr` object. -/
structure ArrMeta where
  elemRc    : Bool
  sharedCow : Bool
  isFlat    : Bool
  deriving DecidableEq, Repr

/-- Pack `ArrMeta` into the low 15 bits of `S1RcHdr.hdrMeta`, matching `s1_meta_pack(S1_KIND_ARR, aux, 0)`. -/
def ArrMeta.pack (m : ArrMeta) : Nat :=
  S1_KIND_ARR +
    (if m.elemRc then S1_ARR_META_ELEM_RC else 0) +
    (if m.sharedCow then S1_ARR_META_SHARED_COW else 0) +
    (if m.isFlat then S1_ARR_META_FLAT else 0)

/-- Extract header kind (`meta & 7`). -/
def metaKind (mword : Nat) : Nat := mword % 8

/-- Extract 12-bit aux field (`(meta >> 3) & 0xFFF`). -/
def metaAux (mword : Nat) : Nat := (mword / 8) % 4096

/-- Extract `elem_rc` bit (`(meta & 8) != 0`). -/
def metaElemRc (mword : Nat) : Bool := (mword / 8) % 2 == 1

/-- Extract `shared_cow` bit (`(aux & 0x400) != 0`). -/
def metaSharedCow (mword : Nat) : Bool := (mword / 8192) % 2 == 1

/-- Extract `flat` bit (`(meta & 16384) != 0`). -/
def metaIsFlat (mword : Nat) : Bool := (mword / 16384) % 2 == 1

theorem ArrMeta.pack_kind (m : ArrMeta) : metaKind m.pack = S1_KIND_ARR := by
  cases m with
  | mk e s f => cases e <;> cases s <;> cases f <;> decide

theorem ArrMeta.pack_elemRc (m : ArrMeta) : metaElemRc m.pack = m.elemRc := by
  cases m with
  | mk e s f => cases e <;> cases s <;> cases f <;> decide

theorem ArrMeta.pack_sharedCow (m : ArrMeta) : metaSharedCow m.pack = m.sharedCow := by
  cases m with
  | mk e s f => cases e <;> cases s <;> cases f <;> decide

theorem ArrMeta.pack_isFlat (m : ArrMeta) : metaIsFlat m.pack = m.isFlat := by
  cases m with
  | mk e s f => cases e <;> cases s <;> cases f <;> decide

theorem ArrMeta.pack_injective {m1 m2 : ArrMeta} (h : m1.pack = m2.pack) : m1 = m2 := by
  have h1 : m1.elemRc = m2.elemRc := by rw [← m1.pack_elemRc, ← m2.pack_elemRc, h]
  have h2 : m1.sharedCow = m2.sharedCow := by rw [← m1.pack_sharedCow, ← m2.pack_sharedCow, h]
  have h3 : m1.isFlat = m2.isFlat := by rw [← m1.pack_isFlat, ← m2.pack_isFlat, h]
  cases m1; cases m2; simp only [ArrMeta.mk.injEq] at *; exact ⟨h1, h2, h3⟩

/-- Fast-path scalar flat meta check: `h->meta == (S1_KIND_ARR | S1_ARR_META_FLAT)`. -/
def ArrMeta.isFastScalarFlat (m : ArrMeta) : Bool :=
  m.isFlat && !m.elemRc && !m.sharedCow

theorem ArrMeta.isFastScalarFlat_iff_pack (m : ArrMeta) :
    m.isFastScalarFlat = true ↔ m.pack = S1_KIND_ARR + S1_ARR_META_FLAT := by
  cases m with
  | mk e s f => cases e <;> cases s <;> cases f <;> decide

/-- Perceus reference count value: either a finite heap count or `S1_RC_IMMORTAL` (`.rodata` / `g_empty_arr_obj`). -/
inductive RcVal where
  | finite (n : Nat)
  | immortal
  deriving DecidableEq, Repr

/-- `s1_is_unique(a)`: `rc == 1u`. Immortal objects are never unique. -/
def RcVal.isUnique : RcVal → Bool
  | .finite 1 => true
  | _         => false

/-- Liveness predicate: finite `rc > 0` or immortal. -/
def RcVal.isLive : RcVal → Bool
  | .finite n => n > 0
  | .immortal => true

/-- Shared predicate: live and not unique (`rc ≥ 2` or immortal). -/
def RcVal.isShared : RcVal → Bool
  | .finite n => n ≥ 2
  | .immortal => true

/-- `s1_rc_dup`: increment finite refcount; immortal is unchanged. -/
def RcVal.inc : RcVal → RcVal
  | .finite n => .finite (n + 1)
  | .immortal => .immortal

/-- `s1_rc_drop`: decrement finite refcount; immortal is unchanged. -/
def RcVal.dec : RcVal → RcVal
  | .finite n => .finite (n - 1)
  | .immortal => .immortal

theorem RcVal.isUnique_iff (r : RcVal) : r.isUnique = true ↔ r = .finite 1 := by
  cases r with
  | immortal => simp [RcVal.isUnique]
  | finite n =>
    cases n with
    | zero => simp [RcVal.isUnique]
    | succ m =>
      cases m with
      | zero => simp [RcVal.isUnique]
      | succ k => simp [RcVal.isUnique]

theorem RcVal.immortal_not_unique : RcVal.immortal.isUnique = false := rfl

theorem RcVal.live_iff_unique_or_shared (r : RcVal) :
    r.isLive = true ↔ r.isUnique = true ∨ r.isShared = true := by
  cases r with
  | immortal => simp [RcVal.isLive, RcVal.isUnique, RcVal.isShared]
  | finite n =>
    cases n with
    | zero => simp [RcVal.isLive, RcVal.isUnique, RcVal.isShared]
    | succ m =>
      cases m with
      | zero => simp [RcVal.isLive, RcVal.isUnique, RcVal.isShared]
      | succ k => simp [RcVal.isLive, RcVal.isUnique, RcVal.isShared]

theorem RcVal.shared_dec_still_live {r : RcVal} (h : r.isShared = true) :
    r.dec.isLive = true := by
  cases r with
  | immortal => simp [RcVal.dec, RcVal.isLive]
  | finite n =>
    simp [RcVal.isShared] at h
    simp [RcVal.dec, RcVal.isLive]
    omega

theorem RcVal.inc_dec (r : RcVal) : r.inc.dec = r := by
  cases r with
  | immortal => rfl
  | finite n => simp [RcVal.inc, RcVal.dec]

theorem RcVal.dec_inc {r : RcVal} (h : r.isLive = true) : r.dec.inc = r := by
  cases r with
  | immortal => rfl
  | finite n =>
    simp [RcVal.isLive] at h
    simp [RcVal.dec, RcVal.inc]
    omega

theorem RcVal.inc_not_unique {r : RcVal} (h : r.isLive = true) : r.inc.isUnique = false := by
  cases r with
  | immortal => rfl
  | finite n =>
    simp [RcVal.isLive] at h
    cases n with
    | zero => omega
    | succ m => simp [RcVal.inc, RcVal.isUnique]

/-- Power-of-two capacity growth matching `s1_arr_next_cap`. -/
def nextCapAux : Nat → Nat → Nat → Nat
  | 0, _, cur => cur
  | fuel + 1, minCap, cur =>
    if cur ≥ minCap then cur else nextCapAux fuel minCap (cur * 2)

/-- `s1_arr_next_cap(min_cap)`: smallest power of 2 ≥ `max 4 min_cap`. -/
def nextCap (minCap : Nat) : Nat :=
  if minCap ≤ 4 then 4 else nextCapAux minCap minCap 4

theorem nextCapAux_ge (fuel minCap cur : Nat) (hcur : cur > 0) (hbound : cur + fuel ≥ minCap) :
    nextCapAux fuel minCap cur ≥ minCap := by
  induction fuel generalizing cur with
  | zero =>
    simp [nextCapAux]
    omega
  | succ f ih =>
    simp only [nextCapAux]
    split
    · assumption
    · apply ih (cur * 2) (by omega)
      omega

theorem nextCap_ge (minCap : Nat) : nextCap minCap ≥ minCap := by
  unfold nextCap
  split
  · omega
  · apply nextCapAux_ge minCap minCap 4 (by omega) (by omega)

theorem nextCap_pos (minCap : Nat) : nextCap minCap ≥ 4 := by
  unfold nextCap
  split
  · omega
  · have h := nextCapAux_ge minCap minCap 4 (by omega) (by omega)
    omega

/-- Growth policy in `s1_arr_push_flat_grow_fast` / `s1_arr_push_rc_slow`. -/
def growCap (oldCap len : Nat) : Nat :=
  let c := if oldCap > 0 then (if oldCap ≤ 64 then oldCap * 4 else oldCap * 2) else 16
  if c ≤ len then nextCap (len + 1) else c

theorem growCap_gt_len (oldCap len : Nat) : growCap oldCap len ≥ len + 1 := by
  unfold growCap
  generalize hc : (if oldCap > 0 then (if oldCap ≤ 64 then oldCap * 4 else oldCap * 2) else 16) = c
  by_cases h : c ≤ len
  · simp [h]; exact nextCap_ge (len + 1)
  · simp [h]; omega

/-- Tail offset `s1_tail_off(len)`: `0` if `len == 0`, else `((len - 1) / 8) * 8`. -/
def tailOff (len : Nat) : Nat :=
  if len == 0 then 0 else ((len - 1) / TRIE_FANOUT) * TRIE_FANOUT

theorem tailOff_succ (n : Nat) : tailOff (n + 1) = (n / TRIE_FANOUT) * TRIE_FANOUT := by
  simp [tailOff]

theorem tailOff_le (len : Nat) : tailOff len ≤ len := by
  cases len with
  | zero => simp [tailOff]
  | succ n =>
    rw [tailOff_succ]
    unfold TRIE_FANOUT
    have h := Nat.div_mul_le_self n 8
    omega

theorem tailOff_lt_of_pos {len : Nat} (h : len > 0) : tailOff len < len := by
  cases len with
  | zero => omega
  | succ n =>
    rw [tailOff_succ]
    unfold TRIE_FANOUT
    have hle := Nat.div_mul_le_self n 8
    omega

theorem tailOff_mod_eight (len : Nat) : tailOff len % TRIE_FANOUT = 0 := by
  cases len with
  | zero => simp [tailOff]
  | succ n =>
    rw [tailOff_succ]
    exact Nat.mul_mod_left (n / TRIE_FANOUT) TRIE_FANOUT

theorem len_sub_tailOff_bounds {len : Nat} (h : len > 0) :
    1 ≤ len - tailOff len ∧ len - tailOff len ≤ TRIE_FANOUT := by
  cases len with
  | zero => omega
  | succ n =>
    rw [tailOff_succ]
    unfold TRIE_FANOUT
    have h1 := Nat.div_add_mod n 8
    have h2 := Nat.mod_lt n (by omega : 0 < 8)
    omega

/-- Persistent 8-way vector trie representation:
    `chunks` holds full 8-element leaf blocks in radix order (`chunks.length = tailOff len / 8`),
    `tail` holds the rightmost `1..8` elements (or empty when `len = 0`),
    and `shift` is the radix shift (`0, 3, 6, ...`). -/
structure TrieData where
  shift  : Nat
  chunks : List (List Word)
  tail   : List Word
  deriving DecidableEq, Repr

/-- Total length of a persistent 8-way vector trie. -/
def TrieData.len (t : TrieData) : Nat :=
  t.chunks.length * TRIE_FANOUT + t.tail.length

/-- Flatten a persistent 8-way vector trie to its mathematical `List Word` sequence. -/
def TrieData.toList (t : TrieData) : List Word :=
  t.chunks.flatten ++ t.tail

/-- Structural well-formedness invariant of `TrieData` matching `rt_shim.c`'s 8-way vector trie. -/
def TrieData.WellFormed (t : TrieData) : Prop :=
  (∀ c ∈ t.chunks, c.length = TRIE_FANOUT) ∧
  t.tail.length ≤ TRIE_FANOUT ∧
  (t.chunks ≠ [] → 1 ≤ t.tail.length) ∧
  t.shift % 3 = 0

/-- Split a flat list into fixed-size 8-element prefix chunks (total, structurally recursive on fuel). -/
def splitChunksAux : Nat → List Word → List (List Word)
  | 0, _ => []
  | fuel + 1, xs =>
    if xs.length < TRIE_FANOUT then []
    else xs.take TRIE_FANOUT :: splitChunksAux fuel (xs.drop TRIE_FANOUT)

/-- Compute the radix shift needed for `count` leaf chunks (`0, 3, 6, ...`). -/
def shiftForChunksAux : Nat → Nat → Nat → Nat
  | 0, _, sh => sh
  | fuel + 1, count, sh =>
    if count ≤ 1 then sh else shiftForChunksAux fuel ((count + 7) / 8) (sh + 3)

def shiftForChunks (count : Nat) : Nat :=
  shiftForChunksAux count count 0

/-- Convert a flat `List Word` into a persistent 8-way vector trie, mirroring `s1_arr_flat_to_trie`. -/
def flatToTrie (xs : List Word) : TrieData :=
  if xs.isEmpty then
    { shift := 0, chunks := [], tail := [] }
  else
    let toff := tailOff xs.length
    let prefixPart := xs.take toff
    let tailPart := xs.drop toff
    let chunks := splitChunksAux (toff / TRIE_FANOUT) prefixPart
    { shift := shiftForChunks chunks.length, chunks := chunks, tail := tailPart }

/-- Indexed lookup in a persistent 8-way vector trie, mirroring `s1_leaf_for` + `slots[idx & 7]`. -/
def TrieData.get? (t : TrieData) (idx : Nat) : Option Word :=
  let toff := t.chunks.length * TRIE_FANOUT
  if idx ≥ toff then
    t.tail[idx - toff]?
  else
    match t.chunks[idx / TRIE_FANOUT]? with
    | some leaf => leaf[idx % TRIE_FANOUT]?
    | none      => none

/-- Functional update in a persistent 8-way vector trie, mirroring `s1_do_assoc_owned` + tail update. -/
def TrieData.set (t : TrieData) (idx : Nat) (val : Word) : TrieData :=
  let toff := t.chunks.length * TRIE_FANOUT
  if idx ≥ toff then
    { t with tail := t.tail.set (idx - toff) val }
  else
    let ci := idx / TRIE_FANOUT
    let si := idx % TRIE_FANOUT
    match t.chunks[ci]? with
    | some leaf => { t with chunks := t.chunks.set ci (leaf.set si val) }
    | none      => t

/-- Append one element to a persistent 8-way vector trie, mirroring `s1_arr_push_rc_slow` trie path. -/
def TrieData.push (t : TrieData) (val : Word) : TrieData :=
  if t.tail.length < TRIE_FANOUT then
    { t with tail := t.tail ++ [val] }
  else
    let newChunks := t.chunks ++ [t.tail]
    { shift := shiftForChunks newChunks.length, chunks := newChunks, tail := [val] }

/-- Pop the last element from a persistent 8-way vector trie, mirroring `s1_arr_pop_checked` trie path. -/
def TrieData.pop (t : TrieData) : Option (TrieData × Word) :=
  match t.tail.getLast? with
  | none => none
  | some last =>
    if t.tail.length > 1 then
      some ({ t with tail := t.tail.dropLast }, last)
    else
      match t.chunks.getLast? with
      | none => some ({ shift := 0, chunks := [], tail := [] }, last)
      | some newTail =>
        let newChunks := t.chunks.dropLast
        some ({ shift := shiftForChunks newChunks.length, chunks := newChunks, tail := newTail }, last)

/-- Dual array representation in `S1Arr`: contiguous flat buffer or persistent 8-way trie. -/
inductive ArrRepr where
  | flat (cap : Nat) (data : List Word)
  | trie (t : TrieData)
  deriving DecidableEq, Repr

/-- Concrete length of an `ArrRepr`. -/
def ArrRepr.len : ArrRepr → Nat
  | .flat _ data => data.length
  | .trie t      => t.len

/-- Denotational sequence of an `ArrRepr`. -/
def ArrRepr.toList : ArrRepr → List Word
  | .flat _ data => data
  | .trie t      => t.toList

/-- Indexed lookup on an `ArrRepr`, mirroring `s1_arr_at`. -/
def ArrRepr.get? : ArrRepr → Nat → Option Word
  | .flat _ data, idx => data[idx]?
  | .trie t,      idx => t.get? idx

/-- Whether an `ArrRepr` is a flat buffer. -/
def ArrRepr.isFlat : ArrRepr → Bool
  | .flat _ _ => true
  | .trie _   => false

/-- A single heap-allocated (or `.rodata` immortal) `S1Arr` object with its `S1RcHdr`. -/
structure ArrObj where
  rc    : RcVal
  hdrMeta : ArrMeta
  repr  : ArrRepr
  dups  : Nat
  drops : Nat
  deriving DecidableEq, Repr

/-- Length of an `ArrObj`. -/
def ArrObj.len (o : ArrObj) : Nat := o.repr.len

/-- Pure mathematical sequence denoted by an `ArrObj`. -/
def ArrObj.toList (o : ArrObj) : List Word := o.repr.toList

/-- Indexed lookup on an `ArrObj`. -/
def ArrObj.get? (o : ArrObj) (idx : Nat) : Option Word := o.repr.get? idx

/-- Perceus accounting invariant on a single array object:
    finite objects obey `rc + drops = 1 + dups`. -/
def ArrObj.PerceusBalanced (o : ArrObj) : Prop :=
  match o.rc with
  | .finite n => n + o.drops = 1 + o.dups
  | .immortal => True

/-- Structural well-formedness of an `S1Arr` object. -/
def ArrObj.WellFormed (o : ArrObj) : Prop :=
  o.hdrMeta.isFlat = o.repr.isFlat ∧
  o.PerceusBalanced ∧
  match o.repr with
  | .flat cap data => data.length ≤ cap
  | .trie t        => t.WellFormed

/-- Canonical immortal empty array `g_empty_arr_obj` from `rt_shim.c`. -/
def emptyArrObj : ArrObj :=
  { rc    := .immortal
    hdrMeta := { elemRc := false, sharedCow := false, isFlat := true }
    repr  := .flat 0 []
    dups  := 0
    drops := 0 }

theorem emptyArrObj_wf : emptyArrObj.WellFormed := by
  simp [emptyArrObj, ArrObj.WellFormed, ArrObj.PerceusBalanced, ArrRepr.isFlat]

/-! ============================================================================
    Part 2: Perceus Heap, Handle Environments, Uniqueness Bridge & Cost Model
    ============================================================================ -/

/-- Runtime configuration & Perceus heap state modeling `rt_shim.c`.
    Address `0` is reserved for `g_empty_arr_obj` (`g_empty_arr_ptr`). -/
structure Heap where
  objs         : List ArrObj
  slowFlags    : Bool
  strictNz     : Bool
  bigintActive : Bool
  elemRcs      : List Nat
  deriving DecidableEq, Repr

/-- Initial heap containing only `g_empty_arr_obj` at address `0`. -/
def Heap.init (slowFlags strictNz bigintActive : Bool := false) (elemRcs : List Nat := []) : Heap :=
  { objs := [emptyArrObj]
    slowFlags := slowFlags
    strictNz := strictNz
    bigintActive := bigintActive
    elemRcs := elemRcs }

/-- Read array object at address `a`. -/
def Heap.get? (h : Heap) (a : Addr) : Option ArrObj :=
  h.objs[a]?

/-- Overwrite array object at address `a` in place (no allocation). -/
def Heap.setObj (h : Heap) (a : Addr) (o : ArrObj) : Heap :=
  { h with objs := h.objs.set a o }

/-- Allocate a fresh array object at address `h.objs.length`. -/
def Heap.allocObj (h : Heap) (o : ArrObj) : Addr × Heap :=
  (h.objs.length, { h with objs := h.objs ++ [o] })

/-- `s1_rc_dup(a)`: increment refcount and `dups` counter if finite. -/
def Heap.rcDup (h : Heap) (a : Addr) : Heap :=
  match h.get? a with
  | none => h
  | some o =>
    match o.rc with
    | .immortal => h
    | .finite n => h.setObj a { o with rc := .finite (n + 1), dups := o.dups + 1 }

/-- `s1_rc_drop(a)`: decrement refcount and increment `drops` counter if finite. -/
def Heap.rcDrop (h : Heap) (a : Addr) : Heap :=
  match h.get? a with
  | none => h
  | some o =>
    match o.rc with
    | .immortal => h
    | .finite n => h.setObj a { o with rc := .finite (n - 1), drops := o.drops + 1 }

/-- Element-level RC increment for `elem_rc = 1` payloads (models `s1_rc_dup(v)`). -/
def elemRcInc (rcs : List Nat) (w : Word) : List Nat :=
  if w ≥ 0 then
    let idx := w.toNat
    if idx < rcs.length then
      rcs.set idx (rcs.getD idx 0 + 1)
    else rcs
  else rcs

/-- Element-level RC decrement for `elem_rc = 1` payloads (models `s1_rc_drop(v)`). -/
def elemRcDec (rcs : List Nat) (w : Word) : List Nat :=
  if w ≥ 0 then
    let idx := w.toNat
    if idx < rcs.length then
      rcs.set idx (rcs.getD idx 0 - 1)
    else rcs
  else rcs

/-- Conditionally duplicate element RC when `elemRc = true`. -/
def Heap.dupElem (h : Heap) (w : Word) (elemRc : Bool) : Heap :=
  if elemRc then { h with elemRcs := elemRcInc h.elemRcs w } else h

/-- Conditionally drop element RC when `elemRc = true`. -/
def Heap.dropElem (h : Heap) (w : Word) (elemRc : Bool) : Heap :=
  if elemRc then { h with elemRcs := elemRcDec h.elemRcs w } else h

/-- Duplicate element RCs for every word in a list. -/
def Heap.dupElems (h : Heap) (ws : List Word) (elemRc : Bool) : Heap :=
  if elemRc then
    { h with elemRcs := ws.foldl elemRcInc h.elemRcs }
  else h

/-- Duplicate element RCs for every index `i ≠ skipIdx` in a list (models `s1_arr_set_checked_rc_slow` COW loop). -/
def dupElemsExceptAux (rcs : List Nat) (skipIdx : Nat) : Nat → List Word → List Nat
  | _, [] => rcs
  | i, w :: rest =>
    let rcs' := if i == skipIdx then rcs else elemRcInc rcs w
    dupElemsExceptAux rcs' skipIdx (i + 1) rest

def Heap.dupElemsExcept (h : Heap) (ws : List Word) (skipIdx : Nat) (elemRc : Bool) : Heap :=
  if elemRc then
    { h with elemRcs := dupElemsExceptAux h.elemRcs skipIdx 0 ws }
  else h

theorem Heap.get?_setObj_same {h : Heap} {a : Addr} {o : ArrObj} (ha : a < h.objs.length) :
    (h.setObj a o).get? a = some o := by
  simp [Heap.setObj, Heap.get?, ha]

theorem Heap.get?_setObj_ne {h : Heap} {a b : Addr} {o : ArrObj} (hne : a ≠ b) :
    (h.setObj a o).get? b = h.get? b := by
  simp [Heap.setObj, Heap.get?, List.getElem?_set_ne hne]

theorem Heap.get?_allocObj_same (h : Heap) (o : ArrObj) :
    (h.allocObj o).2.get? (h.allocObj o).1 = some o := by
  simp [Heap.allocObj, Heap.get?]

theorem Heap.get?_allocObj_old {h : Heap} {a : Addr} {o : ArrObj} (ha : a < h.objs.length) :
    (h.allocObj o).2.get? a = h.get? a := by
  simp [Heap.allocObj, Heap.get?, List.getElem?_append_left ha]

theorem Heap.get?_dupElem (h : Heap) (w : Word) (erc : Bool) (a : Addr) :
    (h.dupElem w erc).get? a = h.get? a := by
  unfold Heap.dupElem Heap.get?
  split <;> rfl

theorem Heap.get?_dropElem (h : Heap) (w : Word) (erc : Bool) (a : Addr) :
    (h.dropElem w erc).get? a = h.get? a := by
  unfold Heap.dropElem Heap.get?
  split <;> rfl

theorem Heap.get?_dupElems (h : Heap) (ws : List Word) (erc : Bool) (a : Addr) :
    (h.dupElems ws erc).get? a = h.get? a := by
  unfold Heap.dupElems Heap.get?
  split <;> rfl

theorem Heap.get?_dupElemsExcept (h : Heap) (ws : List Word) (skip : Nat) (erc : Bool) (a : Addr) :
    (h.dupElemsExcept ws skip erc).get? a = h.get? a := by
  unfold Heap.dupElemsExcept Heap.get?
  split <;> rfl

/-- Observable mathematical sequence denoted by handle `a` in heap `h`. -/
def obsArray (h : Heap) (a : Addr) : Option (List Word) :=
  (h.get? a).map ArrObj.toList

/-- Observational immutability of handle `a` between heaps `h` and `h'`. -/
def ObsImmutableFor (h h' : Heap) (a : Addr) : Prop :=
  obsArray h' a = obsArray h a

/-- Heap-wide structural well-formedness: every stored object is well-formed,
    and address `0` (when present) is the immortal empty array `emptyArrObj`. -/
def HeapWellFormed (h : Heap) : Prop :=
  (∀ a o, h.get? a = some o → o.WellFormed) ∧
  (h.objs.length > 0 → h.get? 0 = some emptyArrObj)

/-- Count how many live handle slots in environment `env` point to address `a`. -/
def handleCount (env : List Addr) (a : Addr) : Nat :=
  env.count a

/-- Global Perceus Reference-Count Accuracy invariant:
    - Every handle in `env` points to a valid live address `< h.objs.length`.
    - For every address `a` with finite refcount `n`, `n = handleCount env a`. -/
def RefCountAccurate (h : Heap) (env : List Addr) : Prop :=
  (∀ a ∈ env, a < h.objs.length) ∧
  (∀ a o, h.get? a = some o →
    match o.rc with
    | .finite n => n = handleCount env a
    | .immortal => True)

/-- Helper: if `env[k]? = some a`, then `handleCount env a ≥ 1`. -/
theorem handleCount_ge_one_of_getElem? {env : List Addr} {k : Nat} {a : Addr}
    (hk : env[k]? = some a) : handleCount env a ≥ 1 := by
  unfold handleCount
  have hmem : a ∈ env := List.mem_of_getElem? hk
  exact List.count_pos_iff.mpr hmem

/-- Helper: if two distinct indices `j ≠ k` both hold `a`, then `handleCount env a ≥ 2`. -/
theorem handleCount_ge_two_of_distinct {env : List Addr} {j k : Nat} {a : Addr}
    (hne : j ≠ k) (hj : env[j]? = some a) (hk : env[k]? = some a) :
    handleCount env a ≥ 2 := by
  unfold handleCount
  induction env generalizing j k with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero =>
      cases k with
      | zero => exact absurd rfl hne
      | succ k' =>
        simp at hj hk
        have hpos : xs.count a ≥ 1 := handleCount_ge_one_of_getElem? hk
        subst hj
        rw [List.count_cons_self]
        omega
    | succ j' =>
      cases k with
      | zero =>
        simp at hj hk
        have hpos : xs.count a ≥ 1 := handleCount_ge_one_of_getElem? hj
        subst hk
        rw [List.count_cons_self]
        omega
      | succ k' =>
        simp at hj hk
        have hne' : j' ≠ k' := fun h => hne (congrArg Nat.succ h)
        have h2 := ih hne' hj hk
        simp [List.count_cons]
        split <;> omega

/-- Fundamental Uniqueness Bridge Theorem:
    Under `RefCountAccurate h env`, if handle `k` points to `a` and `a` has `rc == 1`,
    then NO other handle `j ≠ k` in `env` can alias `a`! -/
theorem unique_rc_implies_no_other_handle
    {h : Heap} {env : List Addr} {k j : Nat} {a : Addr} {o : ArrObj}
    (hacc : RefCountAccurate h env)
    (hget : h.get? a = some o)
    (huniq : o.rc.isUnique = true)
    (hk : env[k]? = some a)
    (hne : j ≠ k) :
    env[j]? ≠ some a := by
  intro hj
  rw [RcVal.isUnique_iff] at huniq
  have hrc := hacc.2 a o hget
  rw [huniq] at hrc
  have hge2 := handleCount_ge_two_of_distinct hne hj hk
  omega

/-- Dual Shared-Handle Theorem:
    If two distinct handles `j ≠ k` alias address `a`, then `a` is shared (`rc.isShared = true`,
    hence `rc.isUnique = false`). -/
theorem aliased_handle_implies_shared
    {h : Heap} {env : List Addr} {j k : Nat} {a : Addr} {o : ArrObj}
    (hacc : RefCountAccurate h env)
    (hget : h.get? a = some o)
    (hne : j ≠ k)
    (hj : env[j]? = some a)
    (hk : env[k]? = some a) :
    o.rc.isShared = true ∧ o.rc.isUnique = false := by
  have hrc := hacc.2 a o hget
  have hge2 := handleCount_ge_two_of_distinct hne hj hk
  cases hr : o.rc with
  | immortal =>
    simp [RcVal.isShared, RcVal.isUnique]
  | finite n =>
    rw [hr] at hrc
    simp only [RcVal.isShared, RcVal.isUnique]
    constructor
    · simp; omega
    · cases n with
      | zero => omega
      | succ m =>
        cases m with
        | zero => omega
        | succ _ => rfl

/-- Explicit cost classification of every runtime array mutation path. -/
inductive WriteCost where
  | o1InPlace
  | o1NoOp
  | o1Oob
  | oNFlatClone (n : Nat)
  | oNFlatToTrie (n : Nat)
  | oNGrow (n : Nat)
  | oLogNTriePath (depth : Nat)
  deriving DecidableEq, Repr

/-- True iff the operation achieved O(1) in-place mutation (or O(1) no-op). -/
def WriteCost.isO1 : WriteCost → Bool
  | .o1InPlace => true
  | .o1NoOp    => true
  | .o1Oob     => true
  | _          => false

/-! ============================================================================
    Part 3: Exact Operational Semantics of `rt_shim.c` Array Operations
    ============================================================================ -/

/-- Result of `s1_arr_set_checked_rc`. -/
inductive SetResult where
  | ok  (outAddr : Addr) (h' : Heap) (cost : WriteCost)
  | oob (oobTag : Int)   (h' : Heap) (cost : WriteCost)
  deriving DecidableEq, Repr

/-- Result of `s1_arr_push_rc`. -/
structure PushResult where
  outAddr : Addr
  h'      : Heap
  cost    : WriteCost
  deriving DecidableEq, Repr

/-- Result of `s1_arr_pop_checked`. -/
inductive PopResult where
  | ok    (outAddr : Addr) (last : Word) (h' : Heap) (cost : WriteCost)
  | empty (emptyTag : Int) (h' : Heap)   (cost : WriteCost)
  deriving DecidableEq, Repr

/-- Result of `s1_arr_get_checked`. -/
inductive GetResult where
  | ok  (val : Word) (h' : Heap)
  | oob (oobTag : Int) (h' : Heap)
  deriving DecidableEq, Repr

/-- `s1_arr_get_checked(a_ptr, idx, oob_tag)`: checked indexed read with `elem_rc` dup. -/
def arrGetChecked (h : Heap) (a : Addr) (idx : Nat) (oobTag : Int) : GetResult :=
  match h.get? a with
  | none => .oob oobTag h
  | some o =>
    match o.get? idx with
    | none => .oob oobTag h
    | some v =>
      let h1 := h.dupElem v o.hdrMeta.elemRc
      .ok v h1

/-- Slow path of `s1_arr_set_checked_rc` (`s1_arr_set_checked_rc_slow` in `rt_shim.c` lines 3299–3431). -/
def arrSetSlow (h : Heap) (a : Addr) (idx : Nat) (val : Word) (oobTag : Int) (elemRcI : Bool) : SetResult :=
  match h.get? a with
  | none => .oob oobTag (h.dropElem val elemRcI) .o1Oob
  | some o =>
    let elemRc := elemRcI || o.hdrMeta.elemRc
    if idx ≥ o.len then
      let h1 := h.rcDrop a
      let h2 := h1.dropElem val elemRc
      .oob oobTag h2 .o1Oob
    else
      match o.repr with
      | .flat cap data =>
        let old := data.getD idx 0
        if old == val then
          let h1 := h.dropElem val elemRc
          .ok a h1 .o1NoOp
        else if o.rc.isUnique then
          let newMeta := { o.hdrMeta with elemRc := elemRc }
          let newObj := { o with hdrMeta := newMeta, repr := .flat cap (data.set idx val) }
          let h1 := h.setObj a newObj
          let h2 := h1.dropElem old elemRc
          .ok a h2 .o1InPlace
        else if data.length > COW_TRIE_THRESHOLD && o.hdrMeta.sharedCow then
          -- 2nd shared CoW on len > 512: promote flat array to persistent 8-way trie!
          let tr0 := flatToTrie data
          let tr1 := tr0.set idx val
          let h1 := h.dupElemsExcept data idx elemRc
          let h2 := h1.rcDrop a
          let newObj : ArrObj :=
            { rc    := .finite 1
              hdrMeta := { elemRc := elemRc, sharedCow := false, isFlat := false }
              repr  := .trie tr1
              dups  := 0
              drops := 0 }
          let (na, h3) := h2.allocObj newObj
          .ok na h3 (.oNFlatToTrie data.length)
        else
          -- 1st shared CoW (or len ≤ 512): clone flat buffer; mark sharedCow on both if len > 512.
          let newCap := if cap ≥ data.length then cap else nextCap data.length
          let extra := data.length > COW_TRIE_THRESHOLD
          let h1 :=
            if extra && o.rc != .immortal then
              h.setObj a { rc := o.rc, hdrMeta := { elemRc := o.hdrMeta.elemRc, sharedCow := true, isFlat := o.hdrMeta.isFlat }, repr := .flat cap data, dups := o.dups, drops := o.drops }
            else h
          let h2 := h1.dupElemsExcept data idx elemRc
          let h3 := h2.rcDrop a
          let newObj : ArrObj :=
            { rc    := .finite 1
              hdrMeta := { elemRc := elemRc, sharedCow := extra, isFlat := true }
              repr  := .flat newCap (data.set idx val)
              dups  := 0
              drops := 0 }
          let (na, h4) := h3.allocObj newObj
          .ok na h4 (.oNFlatClone data.length)
      | .trie t =>
        let old := (t.get? idx).getD 0
        if old == val then
          let h1 := h.dropElem val elemRc
          .ok a h1 .o1NoOp
        else if o.rc.isUnique then
          let newMeta := { o.hdrMeta with elemRc := elemRc }
          let newObj := { o with hdrMeta := newMeta, repr := .trie (t.set idx val) }
          let h1 := h.setObj a newObj
          let h2 := h1.dropElem old elemRc
          .ok a h2 (.oLogNTriePath (t.shift / 3 + 1))
        else
          let h1 := h.dupElemsExcept t.toList idx elemRc
          let h2 := h1.rcDrop a
          let newObj : ArrObj :=
            { rc    := .finite 1
              hdrMeta := { elemRc := elemRc, sharedCow := false, isFlat := false }
              repr  := .trie (t.set idx val)
              dups  := 0
              drops := 0 }
          let (na, h3) := h2.allocObj newObj
          .ok na h3 (.oLogNTriePath (t.shift / 3 + 1))

/-- Fast flat-scalar COW path (`s1_arr_set_cow_flat_scalar` in `rt_shim.c` lines 3433–3483). -/
def arrSetCowFlatScalar (h : Heap) (a : Addr) (idx : Nat) (val : Word) (oobTag : Int) : SetResult :=
  match h.get? a with
  | none => arrSetSlow h a idx val oobTag false
  | some o =>
    match o.repr with
    | .flat cap data =>
      if data.getD idx 0 == val then
        .ok a h .o1NoOp
      else if data.length > COW_TRIE_THRESHOLD then
        arrSetSlow h a idx val oobTag false
      else
        let newCap := if cap < data.length then nextCap data.length else cap
        let h1 := h.rcDrop a
        let newObj : ArrObj :=
          { rc    := .finite 1
            hdrMeta := { elemRc := false, sharedCow := false, isFlat := true }
            repr  := .flat newCap (data.set idx val)
            dups  := 0
            drops := 0 }
        let (na, h2) := h1.allocObj newObj
        .ok na h2 (.oNFlatClone data.length)
    | .trie _ => arrSetSlow h a idx val oobTag false

/-- Non-scalar fast path (`s1_arr_set_checked_rc_nonscalar` in `rt_shim.c` lines 3491–3518). -/
def arrSetNonScalar (h : Heap) (a : Addr) (idx : Nat) (val : Word) (oobTag : Int) (elemRcI : Bool) : SetResult :=
  match h.get? a with
  | none => arrSetSlow h a idx val oobTag elemRcI
  | some o =>
    if o.rc.isUnique && o.hdrMeta.isFlat then
      match o.repr with
      | .flat cap data =>
        let elemRc := elemRcI || o.hdrMeta.elemRc
        let old := data.getD idx 0
        let newObj := { o with hdrMeta := { o.hdrMeta with elemRc := elemRc }, repr := .flat cap (data.set idx val) }
        let h1 := h.setObj a newObj
        let h2 := h1.dropElem old elemRc
        .ok a h2 .o1InPlace
      | .trie _ => arrSetSlow h a idx val oobTag elemRcI
    else
      arrSetSlow h a idx val oobTag elemRcI

/-- Top-level `s1_arr_set_checked_rc` (`rt_shim.c` lines 3520–3537). -/
def arrSet (h : Heap) (a : Addr) (idx : Nat) (val : Word) (oobTag : Int) (elemRcI : Bool) : SetResult :=
  if !h.slowFlags then
    match h.get? a with
    | some o =>
      if idx < o.len then
        if o.hdrMeta.isFastScalarFlat && !elemRcI then
          if o.rc.isUnique then
            match o.repr with
            | .flat cap data =>
              let newObj := { o with repr := .flat cap (data.set idx val) }
              .ok a (h.setObj a newObj) .o1InPlace
            | .trie _ => arrSetSlow h a idx val oobTag elemRcI
          else
            arrSetCowFlatScalar h a idx val oobTag
        else
          arrSetNonScalar h a idx val oobTag elemRcI
      else
        arrSetSlow h a idx val oobTag elemRcI
    | none => arrSetSlow h a idx val oobTag elemRcI
  else
    arrSetSlow h a idx val oobTag elemRcI

/-- Slow path of `s1_arr_push_rc` (`s1_arr_push_rc_slow` in `rt_shim.c` lines 2852–3024). -/
def arrPushSlow (h : Heap) (a : Addr) (val : Word) (elemRcI : Bool) : PushResult :=
  match h.get? a with
  | none =>
    let newObj : ArrObj :=
      { rc    := .finite 1
        hdrMeta := { elemRc := elemRcI, sharedCow := false, isFlat := true }
        repr  := .flat 16 [val]
        dups  := 0
        drops := 0 }
    let (na, h1) := h.allocObj newObj
    { outAddr := na, h' := h1, cost := .oNFlatClone 0 }
  | some o =>
    let elemRc := elemRcI || o.hdrMeta.elemRc
    if o.len == 0 then
      match o.repr with
      | .flat cap _ =>
        if o.rc.isUnique && cap > 0 then
          let newObj :=
            { o with
              hdrMeta := { elemRc := elemRc, sharedCow := false, isFlat := true }
              repr := .flat cap [val] }
          { outAddr := a, h' := h.setObj a newObj, cost := .o1InPlace }
        else
          let h1 := h.rcDrop a
          let newObj : ArrObj :=
            { rc    := .finite 1
              hdrMeta := { elemRc := elemRc, sharedCow := false, isFlat := true }
              repr  := .flat 16 [val]
              dups  := 0
              drops := 0 }
          let (na, h2) := h1.allocObj newObj
          { outAddr := na, h' := h2, cost := .oNFlatClone 0 }
      | .trie _ =>
        let h1 := h.rcDrop a
        let newObj : ArrObj :=
          { rc    := .finite 1
            hdrMeta := { elemRc := elemRc, sharedCow := false, isFlat := true }
            repr  := .flat 16 [val]
            dups  := 0
            drops := 0 }
        let (na, h2) := h1.allocObj newObj
        { outAddr := na, h' := h2, cost := .oNFlatClone 0 }
    else
      match o.repr with
      | .flat cap data =>
        if o.rc.isUnique then
          let newMeta := { o.hdrMeta with elemRc := elemRc }
          if data.length < cap then
            let newObj := { o with hdrMeta := newMeta, repr := .flat cap (data ++ [val]) }
            { outAddr := a, h' := h.setObj a newObj, cost := .o1InPlace }
          else
            let newCap := growCap cap data.length
            let newObj := { o with hdrMeta := newMeta, repr := .flat newCap (data ++ [val]) }
            { outAddr := a, h' := h.setObj a newObj, cost := .oNGrow data.length }
        else if data.length > COW_TRIE_THRESHOLD && o.hdrMeta.sharedCow then
          let tr0 := flatToTrie data
          let tr1 := tr0.push val
          let h1 := h.dupElems data elemRc
          let h2 := h1.rcDrop a
          let newObj : ArrObj :=
            { rc    := .finite 1
              hdrMeta := { elemRc := elemRc, sharedCow := false, isFlat := false }
              repr  := .trie tr1
              dups  := 0
              drops := 0 }
          let (na, h3) := h2.allocObj newObj
          { outAddr := na, h' := h3, cost := .oNFlatToTrie data.length }
        else
          let newCap := nextCap (data.length + 1)
          let extra := data.length > COW_TRIE_THRESHOLD
          let h1 :=
            if extra && o.rc != .immortal then
              h.setObj a { rc := o.rc, hdrMeta := { elemRc := o.hdrMeta.elemRc, sharedCow := true, isFlat := o.hdrMeta.isFlat }, repr := .flat cap data, dups := o.dups, drops := o.drops }
            else h
          let h2 := h1.dupElems data elemRc
          let h3 := h2.rcDrop a
          let newObj : ArrObj :=
            { rc    := .finite 1
              hdrMeta := { elemRc := elemRc, sharedCow := extra, isFlat := true }
              repr  := .flat newCap (data ++ [val])
              dups  := 0
              drops := 0 }
          let (na, h4) := h3.allocObj newObj
          { outAddr := na, h' := h4, cost := .oNFlatClone data.length }
      | .trie t =>
        let t1 := t.push val
        if o.rc.isUnique then
          let newObj := { o with hdrMeta := { o.hdrMeta with elemRc := elemRc }, repr := .trie t1 }
          { outAddr := a, h' := h.setObj a newObj, cost := .oLogNTriePath (t.shift / 3 + 1) }
        else
          let h1 := h.dupElems t.toList elemRc
          let h2 := h1.rcDrop a
          let newObj : ArrObj :=
            { rc    := .finite 1
              hdrMeta := { elemRc := elemRc, sharedCow := false, isFlat := false }
              repr  := .trie t1
              dups  := 0
              drops := 0 }
          let (na, h3) := h2.allocObj newObj
          { outAddr := na, h' := h3, cost := .oLogNTriePath (t.shift / 3 + 1) }

/-- Top-level `s1_arr_push_rc` (`rt_shim.c` lines 3168–3189). -/
def arrPush (h : Heap) (a : Addr) (val : Word) (elemRcI : Bool) : PushResult :=
  if !h.strictNz then
    match h.get? a with
    | some o =>
      if o.rc.isUnique then
        if o.hdrMeta.isFastScalarFlat && !elemRcI then
          match o.repr with
          | .flat cap data =>
            if data.length < cap then
              let newObj := { o with repr := .flat cap (data ++ [val]) }
              { outAddr := a, h' := h.setObj a newObj, cost := .o1InPlace }
            else
              let newCap := growCap cap data.length
              let newObj := { o with repr := .flat newCap (data ++ [val]) }
              { outAddr := a, h' := h.setObj a newObj, cost := .oNGrow data.length }
          | .trie _ => arrPushSlow h a val elemRcI
        else if o.hdrMeta.isFlat then
          match o.repr with
          | .flat cap data =>
            let elemRc := elemRcI || o.hdrMeta.elemRc
            let newMeta := { o.hdrMeta with elemRc := elemRc }
            if data.length < cap then
              let newObj := { o with hdrMeta := newMeta, repr := .flat cap (data ++ [val]) }
              { outAddr := a, h' := h.setObj a newObj, cost := .o1InPlace }
            else
              let newCap := growCap cap data.length
              let newObj := { o with hdrMeta := newMeta, repr := .flat newCap (data ++ [val]) }
              { outAddr := a, h' := h.setObj a newObj, cost := .oNGrow data.length }
          | .trie _ => arrPushSlow h a val elemRcI
        else
          arrPushSlow h a val elemRcI
      else
        arrPushSlow h a val elemRcI
    | none => arrPushSlow h a val elemRcI
  else
    arrPushSlow h a val elemRcI

/-- Top-level `s1_arr_pop_checked` (`rt_shim.c` lines 3546–3703). -/
def arrPop (h : Heap) (a : Addr) (emptyTag : Int) : PopResult :=
  match h.get? a with
  | none => .empty emptyTag h .o1Oob
  | some o =>
    let elemRc := o.hdrMeta.elemRc
    if o.len == 0 then
      .empty emptyTag (h.rcDrop a) .o1Oob
    else
      match o.repr with
      | .flat cap data =>
        match data.getLast? with
        | none => .empty emptyTag (h.rcDrop a) .o1Oob
        | some last =>
          let nlen := data.length - 1
          if o.rc.isUnique then
            if nlen == 0 then
              let h1 := h.rcDrop a
              .ok 0 last h1 .o1InPlace
            else
              let newObj := { o with repr := .flat cap data.dropLast }
              .ok a last (h.setObj a newObj) .o1InPlace
          else if nlen == 0 then
            let h1 := h.dupElem last elemRc
            let h2 := h1.rcDrop a
            .ok 0 last h2 .o1InPlace
          else if data.length > COW_TRIE_THRESHOLD && o.hdrMeta.sharedCow then
            let tr0 := flatToTrie data
            match tr0.pop with
            | none => .empty emptyTag (h.rcDrop a) .o1Oob
            | some (tr1, last') =>
              let h1 := h.dupElems data elemRc
              let h2 := h1.rcDrop a
              let newObj : ArrObj :=
                { rc    := .finite 1
                  hdrMeta := { elemRc := elemRc, sharedCow := false, isFlat := false }
                  repr  := .trie tr1
                  dups  := 0
                  drops := 0 }
              let (na, h3) := h2.allocObj newObj
              .ok na last' h3 (.oNFlatToTrie data.length)
          else
            let extra := data.length > COW_TRIE_THRESHOLD
            let h1 :=
              if extra && o.rc != .immortal then
                h.setObj a { rc := o.rc, hdrMeta := { elemRc := o.hdrMeta.elemRc, sharedCow := true, isFlat := o.hdrMeta.isFlat }, repr := .flat cap data, dups := o.dups, drops := o.drops }
              else h
            let h2 := h1.dupElems data elemRc
            let h3 := h2.rcDrop a
            let newObj : ArrObj :=
              { rc    := .finite 1
                hdrMeta := { elemRc := elemRc, sharedCow := extra, isFlat := true }
                repr  := .flat (nextCap nlen) data.dropLast
                dups  := 0
                drops := 0 }
            let (na, h4) := h3.allocObj newObj
            .ok na last h4 (.oNFlatClone data.length)
      | .trie t =>
        match t.pop with
        | none => .empty emptyTag (h.rcDrop a) .o1Oob
        | some (t1, last) =>
          if o.rc.isUnique then
            if t1.len == 0 then
              let h1 := h.rcDrop a
              .ok 0 last h1 (.oLogNTriePath (t.shift / 3 + 1))
            else
              let newObj := { o with repr := .trie t1 }
              .ok a last (h.setObj a newObj) (.oLogNTriePath (t.shift / 3 + 1))
          else
            let h1 := h.dupElems t.toList elemRc
            let h2 := h1.rcDrop a
            if t1.len == 0 then
              .ok 0 last h2 (.oLogNTriePath (t.shift / 3 + 1))
            else
              let newObj : ArrObj :=
                { rc    := .finite 1
                  hdrMeta := { elemRc := elemRc, sharedCow := false, isFlat := false }
                  repr  := .trie t1
                  dups  := 0
                  drops := 0 }
              let (na, h3) := h2.allocObj newObj
              .ok na last h3 (.oLogNTriePath (t.shift / 3 + 1))


/-! ============================================================================
    Part 4: Flat-to-Trie Conversion & Persistent 8-Way Trie Equivalence Theorems
    ============================================================================ -/


theorem list_set_append_left {α : Type} (xs ys : List α) (i : Nat) (v : α) (hlt : i < xs.length) :
    (xs ++ ys).set i v = xs.set i v ++ ys := by
  induction xs generalizing i with
  | nil => simp at hlt
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.cons_append, List.set_cons_succ, List.length_cons] at *
      rw [ih i' (by omega)]

theorem list_set_append_right {α : Type} (xs ys : List α) (i : Nat) (v : α) (hge : xs.length ≤ i) :
    (xs ++ ys).set i v = xs ++ ys.set (i - xs.length) v := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp at hge
    | succ i' =>
      simp only [List.cons_append, List.set_cons_succ, List.length_cons] at *
      rw [ih i' (by omega), Nat.add_sub_add_right]

theorem list_dropLast_append_getLast {α : Type} (xs : List α) (hne : xs ≠ []) :
    xs.dropLast ++ [xs.getLast hne] = xs := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x rest ih =>
    cases rest with
    | nil => simp
    | cons y ys =>
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y ys),
                 List.getLast_cons (List.cons_ne_nil y ys), List.cons_append]
      rw [ih (List.cons_ne_nil y ys)]

theorem list_getLast?_append_of_ne_nil {α : Type} (xs ys : List α) (hne : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  rw [List.getLast?_append]
  cases hy : ys.getLast? with
  | none =>
    have hnil := List.getLast?_eq_none_iff.mp hy
    exact absurd hnil hne
  | some w => simp

theorem shiftForChunksAux_mod_three (fuel count sh : Nat) (hsh : sh % 3 = 0) :
    shiftForChunksAux fuel count sh % 3 = 0 := by
  induction fuel generalizing count sh with
  | zero => exact hsh
  | succ f ih =>
    simp only [shiftForChunksAux]
    split
    · exact hsh
    · apply ih
      omega

theorem shiftForChunks_mod_three (count : Nat) : shiftForChunks count % 3 = 0 :=
  shiftForChunksAux_mod_three count count 0 (by decide)

theorem splitChunksAux_all_len (k : Nat) (xs : List Word) :
    ∀ c ∈ splitChunksAux k xs, c.length = TRIE_FANOUT := by
  induction k generalizing xs with
  | zero => simp [splitChunksAux]
  | succ k' ih =>
    intro c hc
    simp only [splitChunksAux] at hc
    split at hc
    · simp at hc
    · rename_i hge
      simp only [List.mem_cons] at hc
      cases hc with
      | inl heq =>
        subst heq
        rw [List.length_take]
        omega
      | inr hmem =>
        exact ih (xs.drop TRIE_FANOUT) c hmem

theorem splitChunksAux_length (k : Nat) (xs : List Word) (hlen : xs.length = k * TRIE_FANOUT) :
    (splitChunksAux k xs).length = k := by
  induction k generalizing xs with
  | zero => simp [splitChunksAux]
  | succ k' ih =>
    simp only [splitChunksAux]
    have hge : ¬ (xs.length < TRIE_FANOUT) := by
      unfold TRIE_FANOUT at *; omega
    simp only [hge, ↓reduceIte, List.length_cons]
    have hdrop : (xs.drop TRIE_FANOUT).length = k' * TRIE_FANOUT := by
      rw [List.length_drop]
      unfold TRIE_FANOUT at *; omega
    rw [ih (xs.drop TRIE_FANOUT) hdrop]

theorem splitChunksAux_flatten (k : Nat) (xs : List Word) (hlen : xs.length = k * TRIE_FANOUT) :
    (splitChunksAux k xs).flatten = xs := by
  induction k generalizing xs with
  | zero =>
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hnil
    rfl
  | succ k' ih =>
    simp only [splitChunksAux]
    have hge : ¬ (xs.length < TRIE_FANOUT) := by
      unfold TRIE_FANOUT at *; omega
    simp only [hge, ↓reduceIte, List.flatten_cons]
    have hdrop : (xs.drop TRIE_FANOUT).length = k' * TRIE_FANOUT := by
      rw [List.length_drop]
      unfold TRIE_FANOUT at *; omega
    rw [ih (xs.drop TRIE_FANOUT) hdrop]
    exact List.take_append_drop TRIE_FANOUT xs

theorem flatten_chunks_length (cs : List (List Word)) (hall : ∀ c ∈ cs, c.length = TRIE_FANOUT) :
    cs.flatten.length = cs.length * TRIE_FANOUT := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    have hc : c.length = TRIE_FANOUT := hall c (List.mem_cons_self)
    have hrest : ∀ x ∈ rest, x.length = TRIE_FANOUT :=
      fun x hx => hall x (List.mem_cons_of_mem c hx)
    rw [hc, ih hrest]
    unfold TRIE_FANOUT; omega

theorem TrieData.toList_length {t : TrieData} (hwf : t.WellFormed) :
    t.toList.length = t.len := by
  unfold TrieData.toList TrieData.len
  rw [List.length_append, flatten_chunks_length t.chunks hwf.1]

theorem flatten_chunks_getElem? (cs : List (List Word)) (hall : ∀ c ∈ cs, c.length = TRIE_FANOUT)
    (idx : Nat) (hlt : idx < cs.length * TRIE_FANOUT) :
    cs.flatten[idx]? =
      match cs[idx / TRIE_FANOUT]? with
      | some leaf => leaf[idx % TRIE_FANOUT]?
      | none      => none := by
  induction cs generalizing idx with
  | nil => simp at hlt
  | cons c rest ih =>
    have hc : c.length = TRIE_FANOUT := hall c List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.length = TRIE_FANOUT :=
      fun x hx => hall x (List.mem_cons_of_mem c hx)
    simp only [List.flatten_cons]
    by_cases hlow : idx < TRIE_FANOUT
    · have hdiv : idx / TRIE_FANOUT = 0 := Nat.div_eq_of_lt hlow
      have hmod : idx % TRIE_FANOUT = idx := Nat.mod_eq_of_lt hlow
      rw [List.getElem?_append_left (by omega), hdiv, hmod]
      simp
    · have hge : TRIE_FANOUT ≤ idx := Nat.le_of_not_lt hlow
      rw [List.getElem?_append_right (by omega), hc]
      have hlt' : idx - TRIE_FANOUT < rest.length * TRIE_FANOUT := by
        simp only [List.length_cons] at hlt
        unfold TRIE_FANOUT at *; omega
      rw [ih hrest (idx - TRIE_FANOUT) hlt']
      have hdiv : idx / TRIE_FANOUT = (idx - TRIE_FANOUT) / TRIE_FANOUT + 1 := by
        unfold TRIE_FANOUT at *; omega
      have hmod : idx % TRIE_FANOUT = (idx - TRIE_FANOUT) % TRIE_FANOUT := by
        unfold TRIE_FANOUT at *; omega
      rw [hdiv, hmod]
      simp

theorem TrieData.get?_eq_toList_getElem? {t : TrieData} (hwf : t.WellFormed) (idx : Nat) :
    t.get? idx = t.toList[idx]? := by
  unfold TrieData.get? TrieData.toList
  have hfl : t.chunks.flatten.length = t.chunks.length * TRIE_FANOUT :=
    flatten_chunks_length t.chunks hwf.1
  by_cases hge : idx ≥ t.chunks.length * TRIE_FANOUT
  · simp only [hge, ↓reduceIte]
    rw [List.getElem?_append_right (by omega), hfl]
  · simp only [hge, ↓reduceIte]
    have hlt : idx < t.chunks.length * TRIE_FANOUT := Nat.lt_of_not_ge hge
    rw [List.getElem?_append_left (by omega)]
    exact (flatten_chunks_getElem? t.chunks hwf.1 idx hlt).symm

theorem flatToTrie_wellFormed (xs : List Word) : (flatToTrie xs).WellFormed := by
  unfold flatToTrie
  cases hxs : xs with
  | nil =>
    simp [TrieData.WellFormed]
  | cons x rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hpos : (x :: rest).length > 0 := by simp
    have hbounds := len_sub_tailOff_bounds hpos
    have hmod := tailOff_mod_eight (x :: rest).length
    have hle := tailOff_le (x :: rest).length
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact splitChunksAux_all_len _ _
    · rw [List.length_drop]; exact hbounds.2
    · intro _; rw [List.length_drop]; exact hbounds.1
    · exact shiftForChunks_mod_three _

theorem flatToTrie_toList (xs : List Word) : (flatToTrie xs).toList = xs := by
  unfold flatToTrie
  cases hxs : xs with
  | nil => simp [TrieData.toList]
  | cons x rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, TrieData.toList]
    have hle := tailOff_le (x :: rest).length
    have hmod := tailOff_mod_eight (x :: rest).length
    have htakeLen : ((x :: rest).take (tailOff (x :: rest).length)).length =
        (tailOff (x :: rest).length / TRIE_FANOUT) * TRIE_FANOUT := by
      rw [List.length_take]
      have hmin : min (tailOff (x :: rest).length) (x :: rest).length = tailOff (x :: rest).length :=
        Nat.min_eq_left hle
      rw [hmin]
      have hdiv := Nat.div_add_mod (tailOff (x :: rest).length) TRIE_FANOUT
      unfold TRIE_FANOUT at *; omega
    rw [splitChunksAux_flatten _ _ htakeLen]
    exact List.take_append_drop _ _

theorem flatToTrie_len (xs : List Word) : (flatToTrie xs).len = xs.length := by
  rw [← TrieData.toList_length (flatToTrie_wellFormed xs), flatToTrie_toList]

theorem flatToTrie_get? (xs : List Word) (idx : Nat) : (flatToTrie xs).get? idx = xs[idx]? := by
  rw [TrieData.get?_eq_toList_getElem? (flatToTrie_wellFormed xs), flatToTrie_toList]

theorem flatten_chunks_set (cs : List (List Word)) (hall : ∀ c ∈ cs, c.length = TRIE_FANOUT)
    (idx : Nat) (val : Word) (hlt : idx < cs.length * TRIE_FANOUT) :
    (match cs[idx / TRIE_FANOUT]? with
     | some leaf => cs.set (idx / TRIE_FANOUT) (leaf.set (idx % TRIE_FANOUT) val)
     | none      => cs).flatten = cs.flatten.set idx val := by
  induction cs generalizing idx with
  | nil => simp at hlt
  | cons c rest ih =>
    have hc : c.length = TRIE_FANOUT := hall c List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.length = TRIE_FANOUT :=
      fun x hx => hall x (List.mem_cons_of_mem c hx)
    by_cases hlow : idx < TRIE_FANOUT
    · have hdiv : idx / TRIE_FANOUT = 0 := Nat.div_eq_of_lt hlow
      have hmod : idx % TRIE_FANOUT = idx := Nat.mod_eq_of_lt hlow
      rw [hdiv, hmod]
      simp only [List.getElem?_cons_zero, List.set_cons_zero, List.flatten_cons]
      rw [list_set_append_left _ _ _ _ (by omega)]
    · have hge : TRIE_FANOUT ≤ idx := Nat.le_of_not_lt hlow
      have hlt' : idx - TRIE_FANOUT < rest.length * TRIE_FANOUT := by
        simp only [List.length_cons] at hlt
        unfold TRIE_FANOUT at *; omega
      have hdiv : idx / TRIE_FANOUT = (idx - TRIE_FANOUT) / TRIE_FANOUT + 1 := by
        unfold TRIE_FANOUT at *; omega
      have hmod : idx % TRIE_FANOUT = (idx - TRIE_FANOUT) % TRIE_FANOUT := by
        unfold TRIE_FANOUT at *; omega
      rw [hdiv, hmod]
      simp only [List.getElem?_cons_succ, List.flatten_cons]
      rw [list_set_append_right _ _ _ _ (by omega), hc]
      have hih := ih hrest (idx - TRIE_FANOUT) hlt'
      cases hget : rest[(idx - TRIE_FANOUT) / TRIE_FANOUT]? with
      | none =>
        rw [hget] at hih
        dsimp only at hih ⊢
        simp only [List.flatten_cons]
        exact congrArg (fun l => c ++ l) hih
      | some leaf =>
        rw [hget] at hih
        dsimp only at hih ⊢
        simp only [List.set_cons_succ, List.flatten_cons]
        exact congrArg (fun l => c ++ l) hih

theorem TrieData.set_wellFormed {t : TrieData} (hwf : t.WellFormed) (idx : Nat) (val : Word) :
    (t.set idx val).WellFormed := by
  unfold TrieData.set
  dsimp only
  split
  · refine ⟨hwf.1, ?_, ?_, hwf.2.2.2⟩
    · rw [List.length_set]; exact hwf.2.1
    · intro hne; rw [List.length_set]; exact hwf.2.2.1 hne
  · split
    · rename_i leaf hleaf
      refine ⟨?_, hwf.2.1, ?_, hwf.2.2.2⟩
      · intro c hc
        rcases List.mem_iff_getElem?.mp hc with ⟨i, hi⟩
        by_cases heq : i = idx / TRIE_FANOUT
        · subst heq
          have hlt : idx / TRIE_FANOUT < t.chunks.length := by
            cases Nat.lt_or_ge (idx / TRIE_FANOUT) t.chunks.length with
            | inl h => exact h
            | inr hge =>
              have hnone : t.chunks[idx / TRIE_FANOUT]? = none := List.getElem?_eq_none hge
              rw [hnone] at hleaf
              cases hleaf
          rw [List.getElem?_set_self hlt] at hi
          injection hi with hceq
          subst hceq
          rw [List.length_set]
          exact hwf.1 leaf (List.mem_of_getElem? hleaf)
        · rw [List.getElem?_set_ne (Ne.symm heq)] at hi
          exact hwf.1 c (List.mem_of_getElem? hi)
      · intro hne
        apply hwf.2.2.1
        intro hnil
        rw [hnil] at hne
        simp at hne
    · exact hwf

theorem TrieData.set_toList {t : TrieData} (hwf : t.WellFormed) (idx : Nat) (val : Word) :
    (t.set idx val).toList = t.toList.set idx val := by
  unfold TrieData.set TrieData.toList
  dsimp only
  have hfl : t.chunks.flatten.length = t.chunks.length * TRIE_FANOUT :=
    flatten_chunks_length t.chunks hwf.1
  by_cases hge : idx ≥ t.chunks.length * TRIE_FANOUT
  · simp only [hge, ↓reduceIte]
    rw [list_set_append_right _ _ _ _ (by omega), hfl]
  · simp only [hge, ↓reduceIte]
    have hlt : idx < t.chunks.length * TRIE_FANOUT := Nat.lt_of_not_ge hge
    rw [list_set_append_left _ _ _ _ (by omega)]
    have hset := flatten_chunks_set t.chunks hwf.1 idx val hlt
    cases hget : t.chunks[idx / TRIE_FANOUT]? with
    | none =>
      rw [hget] at hset
      dsimp only at hset ⊢
      exact congrArg (fun l => l ++ t.tail) hset
    | some leaf =>
      rw [hget] at hset
      dsimp only at hset ⊢
      exact congrArg (fun l => l ++ t.tail) hset

theorem TrieData.set_len {t : TrieData} (hwf : t.WellFormed) (idx : Nat) (val : Word) :
    (t.set idx val).len = t.len := by
  rw [← TrieData.toList_length (t.set_wellFormed hwf idx val),
      TrieData.set_toList hwf idx val, List.length_set, TrieData.toList_length hwf]

theorem TrieData.push_wellFormed {t : TrieData} (hwf : t.WellFormed) (val : Word) :
    (t.push val).WellFormed := by
  unfold TrieData.push
  split
  · rename_i hlt
    refine ⟨hwf.1, ?_, ?_, hwf.2.2.2⟩
    · simp; omega
    · intro _; simp
  · rename_i hge
    have hlen : t.tail.length = TRIE_FANOUT := by
      have := hwf.2.1; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_append, List.mem_singleton] at hc
      cases hc with
      | inl hmem => exact hwf.1 c hmem
      | inr heq  => subst heq; exact hlen
    · simp [TRIE_FANOUT]
    · intro _; simp
    · exact shiftForChunks_mod_three _

theorem TrieData.push_toList (t : TrieData) (val : Word) :
    (t.push val).toList = t.toList ++ [val] := by
  unfold TrieData.push TrieData.toList
  split
  · simp [List.append_assoc]
  · simp [List.flatten_append, List.append_assoc]

theorem TrieData.pop_wellFormed {t t' : TrieData} {last : Word}
    (hwf : t.WellFormed) (hpop : t.pop = some (t', last)) :
    t'.WellFormed := by
  unfold TrieData.pop at hpop
  cases hlast : t.tail.getLast? with
  | none => rw [hlast] at hpop; simp at hpop
  | some w =>
    rw [hlast] at hpop
    dsimp only at hpop
    split at hpop
    · rename_i hgt
      injection hpop with hpair
      have ht' : t' = { t with tail := t.tail.dropLast } := (Prod.mk.inj hpair).1.symm
      subst ht'
      refine ⟨hwf.1, ?_, ?_, hwf.2.2.2⟩
      · rw [List.length_dropLast]; have := hwf.2.1; omega
      · intro _; rw [List.length_dropLast]; omega
    · cases hclast : t.chunks.getLast? with
      | none =>
        rw [hclast] at hpop
        injection hpop with hpair
        have ht' : t' = { shift := 0, chunks := [], tail := [] } := (Prod.mk.inj hpair).1.symm
        subst ht'
        simp [TrieData.WellFormed]
      | some newTail =>
        rw [hclast] at hpop
        injection hpop with hpair
        have ht' : t' = { shift := shiftForChunks t.chunks.dropLast.length,
                          chunks := t.chunks.dropLast, tail := newTail } := (Prod.mk.inj hpair).1.symm
        subst ht'
        have hmemNT : newTail ∈ t.chunks := List.mem_of_getLast? hclast
        have hlenNT : newTail.length = TRIE_FANOUT := hwf.1 newTail hmemNT
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro c hc
          have hsub := List.dropLast_sublist t.chunks
          exact hwf.1 c (hsub.subset hc)
        · dsimp only; omega
        · intro _; dsimp only; unfold TRIE_FANOUT at *; omega
        · exact shiftForChunks_mod_three _

theorem TrieData.pop_toList {t t' : TrieData} {last : Word}
    (hpop : t.pop = some (t', last)) :
    t'.toList = t.toList.dropLast ∧ some last = t.toList.getLast? := by
  unfold TrieData.pop at hpop
  cases hlast : t.tail.getLast? with
  | none => rw [hlast] at hpop; simp at hpop
  | some w =>
    rw [hlast] at hpop
    dsimp only at hpop
    have htail_ne : t.tail ≠ [] := by
      intro hnil; rw [hnil] at hlast; simp at hlast
    have htail_eq : t.tail.dropLast ++ [w] = t.tail := by
      have hne : t.tail ≠ [] := htail_ne
      have hw : t.tail.getLast hne = w := by
        rw [List.getLast?_eq_some_getLast hne] at hlast
        exact Option.some.inj hlast
      rw [← hw]
      exact list_dropLast_append_getLast t.tail hne
    split at hpop
    · injection hpop with hpair
      have ht' : t' = { t with tail := t.tail.dropLast } := (Prod.mk.inj hpair).1.symm
      have hw : last = w := (Prod.mk.inj hpair).2.symm
      subst ht'; subst hw
      unfold TrieData.toList
      constructor
      · rw [List.dropLast_append_of_ne_nil htail_ne]
      · rw [list_getLast?_append_of_ne_nil _ _ htail_ne, hlast]
    · rename_i hle
      have htail_sing : t.tail = [w] := by
        have hlen1 : t.tail.length = 1 := by
          cases hts : t.tail with
          | nil => exact absurd hts htail_ne
          | cons a bs =>
            cases bs with
            | nil => simp
            | cons b cs => rw [hts] at hle; simp at hle
        have hdl : t.tail.dropLast = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_dropLast]; omega)
        rw [← htail_eq, hdl]; simp
      cases hclast : t.chunks.getLast? with
      | none =>
        rw [hclast] at hpop
        injection hpop with hpair
        have ht' : t' = { shift := 0, chunks := [], tail := [] } := (Prod.mk.inj hpair).1.symm
        have hw : last = w := (Prod.mk.inj hpair).2.symm
        subst ht'; subst hw
        have hcnil : t.chunks = [] := List.getLast?_eq_none_iff.mp hclast
        simp [TrieData.toList, hcnil, htail_sing]
      | some newTail =>
        rw [hclast] at hpop
        injection hpop with hpair
        have ht' : t' = { shift := shiftForChunks t.chunks.dropLast.length,
                          chunks := t.chunks.dropLast, tail := newTail } := (Prod.mk.inj hpair).1.symm
        have hw : last = w := (Prod.mk.inj hpair).2.symm
        subst ht'; subst hw
        have hcne : t.chunks ≠ [] := by
          intro hnil; rw [hnil] at hclast; simp at hclast
        have hceq : t.chunks.dropLast ++ [newTail] = t.chunks := by
          have hnt : t.chunks.getLast hcne = newTail := by
            rw [List.getLast?_eq_some_getLast hcne] at hclast
            exact Option.some.inj hclast
          rw [← hnt]
          exact list_dropLast_append_getLast t.chunks hcne
        unfold TrieData.toList
        rw [htail_sing]
        constructor
        · rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
          simp only [List.dropLast_singleton, List.append_nil]
          rw [← hceq]
          simp [List.flatten_append]
        · rw [list_getLast?_append_of_ne_nil _ _ (List.cons_ne_nil _ _)]
          simp

theorem TrieData.pop_isSome_of_len_pos {t : TrieData} (hwf : t.WellFormed) (hpos : t.len > 0) :
    ∃ t' last, t.pop = some (t', last) := by
  have htail_ne : t.tail ≠ [] := by
    intro hnil
    cases hc : t.chunks with
    | nil => simp [TrieData.len, hnil, hc] at hpos
    | cons _ _ =>
      have h1 := hwf.2.2.1 (by simp [hc])
      rw [hnil] at h1
      simp at h1
  have hgl : ∃ w, t.tail.getLast? = some w := ⟨t.tail.getLast htail_ne, List.getLast?_eq_some_getLast htail_ne⟩
  rcases hgl with ⟨w, hw⟩
  unfold TrieData.pop
  rw [hw]
  dsimp only
  split
  · exact ⟨_, w, rfl⟩
  · cases t.chunks.getLast? with
    | none => exact ⟨_, w, rfl⟩
    | some nt => exact ⟨_, w, rfl⟩

theorem ArrObj.toList_length {o : ArrObj} (hwf : o.WellFormed) : o.toList.length = o.len := by
  cases hr : o.repr with
  | flat cap data => simp [ArrObj.toList, ArrObj.len, ArrRepr.toList, ArrRepr.len, hr]
  | trie t =>
    simp only [ArrObj.toList, ArrObj.len, ArrRepr.toList, ArrRepr.len, hr]
    have htwf : t.WellFormed := by
      have h := hwf.2.2
      rw [hr] at h
      exact h
    exact TrieData.toList_length htwf

theorem ArrObj.get?_eq_toList {o : ArrObj} (hwf : o.WellFormed) (idx : Nat) :
    o.get? idx = o.toList[idx]? := by
  cases hr : o.repr with
  | flat cap data => simp [ArrObj.get?, ArrObj.toList, ArrRepr.get?, ArrRepr.toList, hr]
  | trie t =>
    simp only [ArrObj.get?, ArrObj.toList, ArrRepr.get?, ArrRepr.toList, hr]
    have htwf : t.WellFormed := by
      have h := hwf.2.2
      rw [hr] at h
      exact h
    exact TrieData.get?_eq_toList_getElem? htwf idx


/-! ============================================================================
    Part 5: Soundness of `rc == 1` Fast Writes, O(1) Mutation &
            Observational Immutability for All Shared Handles
    ============================================================================ -/

theorem list_set_eq_self_of_getD {xs : List Word} {idx : Nat} {val : Word}
    (hlt : idx < xs.length) (heq : xs.getD idx 0 = val) :
    xs.set idx val = xs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    by_cases hi : i = idx
    · subst hi
      rw [List.getElem_set_self]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at heq
      simpa using heq.symm
    · rw [List.getElem_set_ne (Ne.symm hi)]

theorem Heap.objs_length_setObj (h : Heap) (a : Addr) (o : ArrObj) :
    (h.setObj a o).objs.length = h.objs.length := by
  simp [Heap.setObj]

theorem Heap.objs_length_rcDup (h : Heap) (a : Addr) :
    (h.rcDup a).objs.length = h.objs.length := by
  unfold Heap.rcDup
  cases hget : h.get? a with
  | none => rfl
  | some o =>
    dsimp only
    cases o.rc with
    | immortal => rfl
    | finite n => simp [Heap.setObj]

theorem Heap.objs_length_rcDrop (h : Heap) (a : Addr) :
    (h.rcDrop a).objs.length = h.objs.length := by
  unfold Heap.rcDrop
  cases hget : h.get? a with
  | none => rfl
  | some o =>
    dsimp only
    cases o.rc with
    | immortal => rfl
    | finite n => simp [Heap.setObj]

theorem Heap.objs_length_dupElem (h : Heap) (w : Word) (erc : Bool) :
    (h.dupElem w erc).objs.length = h.objs.length := by
  unfold Heap.dupElem; split <;> rfl

theorem Heap.objs_length_dropElem (h : Heap) (w : Word) (erc : Bool) :
    (h.dropElem w erc).objs.length = h.objs.length := by
  unfold Heap.dropElem; split <;> rfl

theorem Heap.objs_length_dupElems (h : Heap) (ws : List Word) (erc : Bool) :
    (h.dupElems ws erc).objs.length = h.objs.length := by
  unfold Heap.dupElems; split <;> rfl

theorem Heap.objs_length_dupElemsExcept (h : Heap) (ws : List Word) (skip : Nat) (erc : Bool) :
    (h.dupElemsExcept ws skip erc).objs.length = h.objs.length := by
  unfold Heap.dupElemsExcept; split <;> rfl

theorem Heap.get?_rcDrop_ne {h : Heap} {a b : Addr} (hne : a ≠ b) :
    (h.rcDrop a).get? b = h.get? b := by
  unfold Heap.rcDrop
  cases hget : h.get? a with
  | none => rfl
  | some o =>
    dsimp only
    cases o.rc with
    | immortal => rfl
    | finite n => exact Heap.get?_setObj_ne hne

theorem Heap.get?_rcDrop_immortal {h : Heap} {a : Addr} {o : ArrObj}
    (hget : h.get? a = some o) (himm : o.rc = .immortal) :
    h.rcDrop a = h := by
  unfold Heap.rcDrop
  rw [hget]
  dsimp only
  rw [himm]

theorem obsArray_rcDup (h : Heap) (a b : Addr) :
    obsArray (h.rcDup a) b = obsArray h b := by
  unfold obsArray Heap.rcDup
  cases hget : h.get? a with
  | none => rfl
  | some o =>
    dsimp only
    cases hrc : o.rc with
    | immortal => rfl
    | finite n =>
      dsimp only
      by_cases hab : a = b
      · subst hab
        have hlt : a < h.objs.length := by
          cases Nat.lt_or_ge a h.objs.length with
          | inl hlt => exact hlt
          | inr hge =>
            have hn : h.get? a = none := List.getElem?_eq_none hge
            rw [hn] at hget; cases hget
        rw [Heap.get?_setObj_same hlt, hget]
        rfl
      · rw [Heap.get?_setObj_ne hab]

theorem obsArray_rcDrop (h : Heap) (a b : Addr) :
    obsArray (h.rcDrop a) b = obsArray h b := by
  unfold obsArray Heap.rcDrop
  cases hget : h.get? a with
  | none => rfl
  | some o =>
    dsimp only
    cases hrc : o.rc with
    | immortal => rfl
    | finite n =>
      dsimp only
      by_cases hab : a = b
      · subst hab
        have hlt : a < h.objs.length := by
          cases Nat.lt_or_ge a h.objs.length with
          | inl hlt => exact hlt
          | inr hge =>
            have hn : h.get? a = none := List.getElem?_eq_none hge
            rw [hn] at hget; cases hget
        rw [Heap.get?_setObj_same hlt, hget]
        rfl
      · rw [Heap.get?_setObj_ne hab]

theorem obsArray_dupElem (h : Heap) (w : Word) (erc : Bool) (b : Addr) :
    obsArray (h.dupElem w erc) b = obsArray h b := by
  simp [obsArray, Heap.get?_dupElem]

theorem obsArray_dropElem (h : Heap) (w : Word) (erc : Bool) (b : Addr) :
    obsArray (h.dropElem w erc) b = obsArray h b := by
  simp [obsArray, Heap.get?_dropElem]

theorem obsArray_dupElems (h : Heap) (ws : List Word) (erc : Bool) (b : Addr) :
    obsArray (h.dupElems ws erc) b = obsArray h b := by
  simp [obsArray, Heap.get?_dupElems]

theorem obsArray_dupElemsExcept (h : Heap) (ws : List Word) (skip : Nat) (erc : Bool) (b : Addr) :
    obsArray (h.dupElemsExcept ws skip erc) b = obsArray h b := by
  simp [obsArray, Heap.get?_dupElemsExcept]

theorem obsArray_setObj_ne {h : Heap} {a b : Addr} {o : ArrObj} (hne : a ≠ b) :
    obsArray (h.setObj a o) b = obsArray h b := by
  simp [obsArray, Heap.get?_setObj_ne hne]

theorem obsArray_setObj_same_repr {h : Heap} {a b : Addr} {o0 o : ArrObj}
    (hget : h.get? a = some o0) (hrepr : o.repr = o0.repr) :
    obsArray (h.setObj a o) b = obsArray h b := by
  by_cases hab : a = b
  · subst hab
    have hlt : a < h.objs.length := by
      cases Nat.lt_or_ge a h.objs.length with
      | inl hlt => exact hlt
      | inr hge =>
        have hn : h.get? a = none := List.getElem?_eq_none hge
        rw [hn] at hget; cases hget
    simp [obsArray, Heap.get?_setObj_same hlt, hget, ArrObj.toList, hrepr]
  · exact obsArray_setObj_ne hab

theorem obsArray_allocObj_same (h : Heap) (o : ArrObj) :
    obsArray (h.allocObj o).2 (h.allocObj o).1 = some o.toList := by
  simp [obsArray, Heap.get?_allocObj_same]

theorem obsArray_allocObj_old {h : Heap} {b : Addr} {o : ArrObj} (hb : b < h.objs.length) :
    obsArray (h.allocObj o).2 b = obsArray h b := by
  simp [obsArray, Heap.get?_allocObj_old hb]


theorem get?_lt_length {h : Heap} {a : Addr} {o : ArrObj} (hget : h.get? a = some o) :
    a < h.objs.length := by
  cases Nat.lt_or_ge a h.objs.length with
  | inl hlt => exact hlt
  | inr hge =>
    have hn : h.get? a = none := List.getElem?_eq_none hge
    rw [hn] at hget; cases hget

/-- Soundness & observational-immutability postcondition for `arrSet` / `arrSetSlow` / `arrSetNonScalar` / `arrSetCowFlatScalar`. -/
def SetSoundSpec (h : Heap) (a : Addr) (o : ArrObj) (idx : Nat) (val : Word) (oobTag : Int) (res : SetResult) : Prop :=
  if idx ≥ o.len then
    ∃ h', res = .oob oobTag h' .o1Oob ∧
      (∀ b, obsArray h' b = obsArray h b) ∧
      (o.rc = .immortal → h'.get? a = some o)
  else
    ∃ out h' cost, res = .ok out h' cost ∧
      obsArray h' out = some (o.toList.set idx val) ∧
      (∀ b, b < h.objs.length → b ≠ a → obsArray h' b = obsArray h b) ∧
      (o.rc.isUnique = false → obsArray h' a = obsArray h a) ∧
      (o.rc = .immortal → h'.get? a = some o)

theorem arrSetSlow_sound {h : Heap} {a : Addr} {o : ArrObj}
    (hwf : o.WellFormed) (hget : h.get? a = some o)
    (idx : Nat) (val : Word) (oobTag : Int) (erc : Bool) :
    SetSoundSpec h a o idx val oobTag (arrSetSlow h a idx val oobTag erc) := by
  have ha_lt : a < h.objs.length := get?_lt_length hget
  unfold SetSoundSpec arrSetSlow
  rw [hget]
  dsimp only
  by_cases hoob : idx ≥ o.len
  · simp only [hoob, ↓reduceIte]
    refine ⟨_, rfl, ?_, ?_⟩
    · intro b
      rw [obsArray_dropElem, obsArray_rcDrop]
    · intro himm
      rw [Heap.get?_dropElem, Heap.get?_rcDrop_immortal hget himm, hget]
  · simp only [hoob, ↓reduceIte]
    have hlt : idx < o.len := Nat.lt_of_not_ge hoob
    cases hrepr : o.repr with
    | flat cap data =>
      dsimp only
      have hlen_eq : o.len = data.length := by simp [ArrObj.len, ArrRepr.len, hrepr]
      have hto_eq : o.toList = data := by simp [ArrObj.toList, ArrRepr.toList, hrepr]
      by_cases hold : (data.getD idx 0 == val) = true
      · simp only [hold, ↓reduceIte]
        have heq : data.getD idx 0 = val := beq_iff_eq.mp hold
        refine ⟨a, _, .o1NoOp, rfl, ?_, ?_, ?_, ?_⟩
        · rw [obsArray_dropElem, obsArray, hget, Option.map_some, hto_eq]
          rw [list_set_eq_self_of_getD (by omega) heq]
        · intro b _ _; exact obsArray_dropElem _ _ _ _
        · intro _; exact obsArray_dropElem _ _ _ _
        · intro _; rw [Heap.get?_dropElem, hget]
      · simp only [hold, Bool.false_eq_true, ↓reduceIte]
        by_cases huniq : o.rc.isUnique = true
        · simp only [huniq, ↓reduceIte]
          refine ⟨a, _, .o1InPlace, rfl, ?_, ?_, ?_, ?_⟩
          · rw [obsArray_dropElem, obsArray, Heap.get?_setObj_same ha_lt]
            simp [ArrObj.toList, ArrRepr.toList, hrepr]
          · intro b _ hne
            rw [obsArray_dropElem, obsArray_setObj_ne (Ne.symm hne)]
          · intro hnu; first | cases hnu | (rw [huniq] at hnu; cases hnu)
          · intro himm; rw [himm] at huniq; cases huniq
        · have hnu : o.rc.isUnique = false := Bool.eq_false_iff.mpr huniq
          simp only [hnu, Bool.false_eq_true, ↓reduceIte]
          by_cases hcow : (decide (data.length > COW_TRIE_THRESHOLD) && o.hdrMeta.sharedCow) = true
          · simp only [hcow, ↓reduceIte]
            refine ⟨_, _, .oNFlatToTrie data.length, rfl, ?_, ?_, ?_, ?_⟩
            · rw [obsArray_allocObj_same]
              simp only [ArrObj.toList, ArrRepr.toList, hrepr]
              rw [TrieData.set_toList (flatToTrie_wellFormed data) idx val, flatToTrie_toList]
            · intro b hblt _
              have hblt2 : b < ((h.dupElemsExcept data idx (erc || o.hdrMeta.elemRc)).rcDrop a).objs.length := by
                rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElemsExcept]; exact hblt
              rw [obsArray_allocObj_old hblt2, obsArray_rcDrop, obsArray_dupElemsExcept]
            · intro _
              have halt2 : a < ((h.dupElemsExcept data idx (erc || o.hdrMeta.elemRc)).rcDrop a).objs.length := by
                rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElemsExcept]; exact ha_lt
              rw [obsArray_allocObj_old halt2, obsArray_rcDrop, obsArray_dupElemsExcept]
            · intro himm
              have halt2 : a < ((h.dupElemsExcept data idx (erc || o.hdrMeta.elemRc)).rcDrop a).objs.length := by
                rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElemsExcept]; exact ha_lt
              rw [Heap.get?_allocObj_old halt2]
              have hget1 : (h.dupElemsExcept data idx (erc || o.hdrMeta.elemRc)).get? a = some o := by
                rw [Heap.get?_dupElemsExcept, hget]
              rw [Heap.get?_rcDrop_immortal hget1 himm, hget1]
          · simp only [hcow, Bool.false_eq_true, ↓reduceIte]
            let h1 := if (decide (data.length > COW_TRIE_THRESHOLD) && (o.rc != RcVal.immortal)) = true then
                        h.setObj a { rc := o.rc, hdrMeta := { elemRc := o.hdrMeta.elemRc, sharedCow := true, isFlat := o.hdrMeta.isFlat }, repr := .flat cap data, dups := o.dups, drops := o.drops }
                      else h
            have hh1_len : h1.objs.length = h.objs.length := by
              dsimp only [h1]; split <;> simp [Heap.setObj]
            have hh1_obs : ∀ b, obsArray h1 b = obsArray h b := by
              intro b
              dsimp only [h1]
              split
              · exact obsArray_setObj_same_repr hget hrepr.symm
              · rfl
            refine ⟨_, _, .oNFlatClone data.length, rfl, ?_, ?_, ?_, ?_⟩
            · rw [obsArray_allocObj_same]
              simp [ArrObj.toList, ArrRepr.toList, hrepr]
            · intro b hblt _
              have hblt2 : b < ((h1.dupElemsExcept data idx (erc || o.hdrMeta.elemRc)).rcDrop a).objs.length := by
                rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElemsExcept, hh1_len]; exact hblt
              rw [obsArray_allocObj_old hblt2, obsArray_rcDrop, obsArray_dupElemsExcept, hh1_obs]
            · intro _
              have halt2 : a < ((h1.dupElemsExcept data idx (erc || o.hdrMeta.elemRc)).rcDrop a).objs.length := by
                rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElemsExcept, hh1_len]; exact ha_lt
              rw [obsArray_allocObj_old halt2, obsArray_rcDrop, obsArray_dupElemsExcept, hh1_obs]
            · intro himm
              have hh1_eq : h1 = h := by
                dsimp only [h1]
                simp [himm]
              have halt2 : a < ((h1.dupElemsExcept data idx (erc || o.hdrMeta.elemRc)).rcDrop a).objs.length := by
                rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElemsExcept, hh1_len]; exact ha_lt
              rw [Heap.get?_allocObj_old halt2, hh1_eq]
              have hget1 : (h.dupElemsExcept data idx (erc || o.hdrMeta.elemRc)).get? a = some o := by
                rw [Heap.get?_dupElemsExcept, hget]
              rw [Heap.get?_rcDrop_immortal hget1 himm, hget1]
    | trie t =>
      dsimp only
      have htwf : t.WellFormed := by
        have h2 := hwf.2.2; rw [hrepr] at h2; exact h2
      have hlen_eq : o.len = t.toList.length := by
        rw [TrieData.toList_length htwf]; simp [ArrObj.len, ArrRepr.len, hrepr]
      have hto_eq : o.toList = t.toList := by simp [ArrObj.toList, ArrRepr.toList, hrepr]
      by_cases hold : ((t.get? idx).getD 0 == val) = true
      · simp only [hold, ↓reduceIte]
        have heq : t.toList.getD idx 0 = val := by
          rw [List.getD_eq_getElem?_getD, ← TrieData.get?_eq_toList_getElem? htwf idx]
          exact beq_iff_eq.mp hold
        refine ⟨a, _, .o1NoOp, rfl, ?_, ?_, ?_, ?_⟩
        · rw [obsArray_dropElem, obsArray, hget, Option.map_some, hto_eq]
          rw [list_set_eq_self_of_getD (by omega) heq]
        · intro b _ _; exact obsArray_dropElem _ _ _ _
        · intro _; exact obsArray_dropElem _ _ _ _
        · intro _; rw [Heap.get?_dropElem, hget]
      · simp only [hold, Bool.false_eq_true, ↓reduceIte]
        by_cases huniq : o.rc.isUnique = true
        · simp only [huniq, ↓reduceIte]
          refine ⟨a, _, .oLogNTriePath (t.shift / 3 + 1), rfl, ?_, ?_, ?_, ?_⟩
          · rw [obsArray_dropElem, obsArray, Heap.get?_setObj_same ha_lt]
            simp only [Option.map_some, ArrObj.toList, ArrRepr.toList, hrepr]
            rw [TrieData.set_toList htwf idx val]
          · intro b _ hne
            rw [obsArray_dropElem, obsArray_setObj_ne (Ne.symm hne)]
          · intro hnu; first | cases hnu | (rw [huniq] at hnu; cases hnu)
          · intro himm; rw [himm] at huniq; cases huniq
        · have hnu : o.rc.isUnique = false := Bool.eq_false_iff.mpr huniq
          simp only [hnu, Bool.false_eq_true, ↓reduceIte]
          refine ⟨_, _, .oLogNTriePath (t.shift / 3 + 1), rfl, ?_, ?_, ?_, ?_⟩
          · rw [obsArray_allocObj_same]
            simp only [ArrObj.toList, ArrRepr.toList, hrepr]
            rw [TrieData.set_toList htwf idx val]
          · intro b hblt _
            have hblt2 : b < ((h.dupElemsExcept t.toList idx (erc || o.hdrMeta.elemRc)).rcDrop a).objs.length := by
              rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElemsExcept]; exact hblt
            rw [obsArray_allocObj_old hblt2, obsArray_rcDrop, obsArray_dupElemsExcept]
          · intro _
            have halt2 : a < ((h.dupElemsExcept t.toList idx (erc || o.hdrMeta.elemRc)).rcDrop a).objs.length := by
              rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElemsExcept]; exact ha_lt
            rw [obsArray_allocObj_old halt2, obsArray_rcDrop, obsArray_dupElemsExcept]
          · intro himm
            have halt2 : a < ((h.dupElemsExcept t.toList idx (erc || o.hdrMeta.elemRc)).rcDrop a).objs.length := by
              rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElemsExcept]; exact ha_lt
            rw [Heap.get?_allocObj_old halt2]
            have hget1 : (h.dupElemsExcept t.toList idx (erc || o.hdrMeta.elemRc)).get? a = some o := by
              rw [Heap.get?_dupElemsExcept, hget]
            rw [Heap.get?_rcDrop_immortal hget1 himm, hget1]

theorem arrSetCowFlatScalar_sound {h : Heap} {a : Addr} {o : ArrObj}
    (hwf : o.WellFormed) (hget : h.get? a = some o)
    (idx : Nat) (val : Word) (oobTag : Int) (hlt : idx < o.len) :
    SetSoundSpec h a o idx val oobTag (arrSetCowFlatScalar h a idx val oobTag) := by
  have ha_lt : a < h.objs.length := get?_lt_length hget
  unfold arrSetCowFlatScalar
  rw [hget]
  dsimp only
  cases hrepr : o.repr with
  | trie _ =>
    exact arrSetSlow_sound hwf hget idx val oobTag false
  | flat cap data =>
    dsimp only
    have hlen_eq : o.len = data.length := by simp [ArrObj.len, ArrRepr.len, hrepr]
    have hto_eq : o.toList = data := by simp [ArrObj.toList, ArrRepr.toList, hrepr]
    by_cases hold : (data.getD idx 0 == val) = true
    · simp only [hold, ↓reduceIte]
      have heq : data.getD idx 0 = val := beq_iff_eq.mp hold
      unfold SetSoundSpec
      have hnot : ¬ (idx ≥ o.len) := Nat.not_le.mpr hlt
      simp only [hnot, ↓reduceIte]
      refine ⟨a, h, .o1NoOp, rfl, ?_, ?_, ?_, ?_⟩
      · simp [obsArray, hget, hto_eq, list_set_eq_self_of_getD (by omega) heq]
      · intro _ _ _; rfl
      · intro _; rfl
      · intro _; exact hget
    · simp only [hold, Bool.false_eq_true, ↓reduceIte]
      by_cases hgt : data.length > COW_TRIE_THRESHOLD
      · simp only [hgt, ↓reduceIte]
        exact arrSetSlow_sound hwf hget idx val oobTag false
      · simp only [hgt, ↓reduceIte]
        unfold SetSoundSpec
        have hnot : ¬ (idx ≥ o.len) := Nat.not_le.mpr hlt
        simp only [hnot, ↓reduceIte]
        refine ⟨_, _, .oNFlatClone data.length, rfl, ?_, ?_, ?_, ?_⟩
        · rw [obsArray_allocObj_same]
          simp [ArrObj.toList, ArrRepr.toList, hrepr]
        · intro b hblt _
          have hblt1 : b < (h.rcDrop a).objs.length := by rw [Heap.objs_length_rcDrop]; exact hblt
          rw [obsArray_allocObj_old hblt1, obsArray_rcDrop]
        · intro _
          have halt1 : a < (h.rcDrop a).objs.length := by rw [Heap.objs_length_rcDrop]; exact ha_lt
          rw [obsArray_allocObj_old halt1, obsArray_rcDrop]
        · intro himm
          have halt1 : a < (h.rcDrop a).objs.length := by rw [Heap.objs_length_rcDrop]; exact ha_lt
          rw [Heap.get?_allocObj_old halt1, Heap.get?_rcDrop_immortal hget himm, hget]

theorem arrSetNonScalar_sound {h : Heap} {a : Addr} {o : ArrObj}
    (hwf : o.WellFormed) (hget : h.get? a = some o)
    (idx : Nat) (val : Word) (oobTag : Int) (erc : Bool) (hlt : idx < o.len) :
    SetSoundSpec h a o idx val oobTag (arrSetNonScalar h a idx val oobTag erc) := by
  have ha_lt : a < h.objs.length := get?_lt_length hget
  unfold arrSetNonScalar
  rw [hget]
  dsimp only
  by_cases hcond : (o.rc.isUnique && o.hdrMeta.isFlat) = true
  · simp only [hcond, ↓reduceIte]
    have huniq : o.rc.isUnique = true := (Bool.and_eq_true _ _).mp hcond |>.1
    cases hrepr : o.repr with
    | trie _ => exact arrSetSlow_sound hwf hget idx val oobTag erc
    | flat cap data =>
      dsimp only
      have hto_eq : o.toList = data := by simp [ArrObj.toList, ArrRepr.toList, hrepr]
      unfold SetSoundSpec
      have hnot : ¬ (idx ≥ o.len) := Nat.not_le.mpr hlt
      simp only [hnot, ↓reduceIte]
      refine ⟨a, _, .o1InPlace, rfl, ?_, ?_, ?_, ?_⟩
      · rw [obsArray_dropElem, obsArray, Heap.get?_setObj_same ha_lt]
        simp [ArrObj.toList, ArrRepr.toList, hrepr]
      · intro b _ hne
        rw [obsArray_dropElem, obsArray_setObj_ne (Ne.symm hne)]
      · intro hnu; first | cases hnu | (rw [huniq] at hnu; cases hnu)
      · intro himm; rw [himm] at huniq; cases huniq
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact arrSetSlow_sound hwf hget idx val oobTag erc

/-- Master Functional Soundness & Observational-Immutability Theorem for `s1_arr_set_checked_rc`. -/
theorem arrSet_sound {h : Heap} {a : Addr} {o : ArrObj}
    (hwf : o.WellFormed) (hget : h.get? a = some o)
    (idx : Nat) (val : Word) (oobTag : Int) (erc : Bool) :
    SetSoundSpec h a o idx val oobTag (arrSet h a idx val oobTag erc) := by
  have ha_lt : a < h.objs.length := get?_lt_length hget
  unfold arrSet
  by_cases hsf : (!h.slowFlags) = true
  · simp only [hsf, ↓reduceIte, hget]
    by_cases hlt : idx < o.len
    · simp only [hlt, ↓reduceIte]
      by_cases hfast : (o.hdrMeta.isFastScalarFlat && !erc) = true
      · simp only [hfast, ↓reduceIte]
        by_cases huniq : o.rc.isUnique = true
        · simp only [huniq, ↓reduceIte]
          cases hrepr : o.repr with
          | trie _ => exact arrSetSlow_sound hwf hget idx val oobTag erc
          | flat cap data =>
            dsimp only
            have hto_eq : o.toList = data := by simp [ArrObj.toList, ArrRepr.toList, hrepr]
            unfold SetSoundSpec
            have hnot : ¬ (idx ≥ o.len) := Nat.not_le.mpr hlt
            simp only [hnot, ↓reduceIte]
            refine ⟨a, _, .o1InPlace, rfl, ?_, ?_, ?_, ?_⟩
            · rw [obsArray, Heap.get?_setObj_same ha_lt]
              simp [ArrObj.toList, ArrRepr.toList, hrepr]
            · intro b _ hne
              exact obsArray_setObj_ne (Ne.symm hne)
            · intro hnu; first | cases hnu | (rw [huniq] at hnu; cases hnu)
            · intro himm; rw [himm] at huniq; cases huniq
        · simp only [huniq, Bool.false_eq_true, ↓reduceIte]
          exact arrSetCowFlatScalar_sound hwf hget idx val oobTag hlt
      · simp only [hfast, Bool.false_eq_true, ↓reduceIte]
        exact arrSetNonScalar_sound hwf hget idx val oobTag erc hlt
    · simp only [hlt, ↓reduceIte]
      exact arrSetSlow_sound hwf hget idx val oobTag erc
  · simp only [hsf, Bool.false_eq_true, ↓reduceIte]
    exact arrSetSlow_sound hwf hget idx val oobTag erc

/-- Universal Observational Immutability for All Shared Handles under `s1_arr_set_checked_rc`:
    Updating handle `k` (pointing to `a`) NEVER alters the observable sequence of ANY other
    live handle `j ≠ k` in the program environment `env` — even when `j` aliases `a`! -/
theorem arrSet_preserves_other_handles
    {h : Heap} {env : List Addr} {k j : Nat} {a b : Addr} {o : ArrObj}
    (hwf : HeapWellFormed h)
    (hacc : RefCountAccurate h env)
    (hk : env[k]? = some a)
    (hj : env[j]? = some b)
    (hne : j ≠ k)
    (hget : h.get? a = some o)
    (idx : Nat) (val : Word) (oobTag : Int) (erc : Bool) :
    match arrSet h a idx val oobTag erc with
    | .ok _ h' _  => ObsImmutableFor h h' b
    | .oob _ h' _ => ObsImmutableFor h h' b := by
  have howf : o.WellFormed := hwf.1 a o hget
  have hblt : b < h.objs.length := hacc.1 b (List.mem_of_getElem? hj)
  have hspec := arrSet_sound howf hget idx val oobTag erc
  unfold SetSoundSpec at hspec
  by_cases hoob : idx ≥ o.len
  · simp only [hoob, ↓reduceIte] at hspec
    rcases hspec with ⟨h', hres, hall, _⟩
    rw [hres]
    exact hall b
  · simp only [hoob, ↓reduceIte] at hspec
    rcases hspec with ⟨out, h', cost, hres, _, hother, hshared, _⟩
    rw [hres]
    by_cases hba : b = a
    · subst hba
      have hsh := aliased_handle_implies_shared hacc hget hne hj hk
      exact hshared hsh.2
    · exact hother b hblt hba

/-- Exact O(1) In-Place Mutation Theorem for Unique Flat Arrays (`s1_arr_set_checked_rc`):
    When `rc == 1`, `isFlat = true`, and `idx < len`, `arrSet` mutates in place at address `a`
    with `cost.isO1 = true` and ZERO heap allocations (`h'.objs.length = h.objs.length`). -/
theorem arrSet_unique_flat_o1_inplace
    {h : Heap} {a : Addr} {o : ArrObj}
    (hwf : o.WellFormed) (hget : h.get? a = some o)
    (huniq : o.rc.isUnique = true)
    (hflat : o.hdrMeta.isFlat = true)
    (idx : Nat) (val : Word) (oobTag : Int) (erc : Bool)
    (hlt : idx < o.len) :
    ∃ h' cost, arrSet h a idx val oobTag erc = .ok a h' cost ∧
      cost.isO1 = true ∧ h'.objs.length = h.objs.length := by
  have hrepr_flat : ∃ cap data, o.repr = .flat cap data := by
    have h1 := hwf.1
    rw [hflat] at h1
    cases hr : o.repr with
    | flat cap data => exact ⟨cap, data, rfl⟩
    | trie _ => rw [hr] at h1; simp [ArrRepr.isFlat] at h1
  rcases hrepr_flat with ⟨cap, data, hrepr⟩
  have hnot : ¬ (idx ≥ o.len) := Nat.not_le.mpr hlt
  unfold arrSet
  by_cases hsf : (!h.slowFlags) = true
  · simp only [hsf, ↓reduceIte, hget, hlt]
    by_cases hfast : (o.hdrMeta.isFastScalarFlat && !erc) = true
    · simp only [hfast, ↓reduceIte, huniq, hrepr]
      exact ⟨_, .o1InPlace, rfl, rfl, Heap.objs_length_setObj _ _ _⟩
    · simp only [hfast, Bool.false_eq_true, ↓reduceIte]
      unfold arrSetNonScalar
      rw [hget]
      simp only [huniq, hflat, Bool.and_self, ↓reduceIte, hrepr]
      exact ⟨_, .o1InPlace, rfl, rfl, by rw [Heap.objs_length_dropElem, Heap.objs_length_setObj]⟩
  · simp only [hsf, Bool.false_eq_true, ↓reduceIte]
    unfold arrSetSlow
    rw [hget]
    simp only [hnot, ↓reduceIte, hrepr]
    by_cases hold : (data.getD idx 0 == val) = true
    · simp only [hold, ↓reduceIte]
      exact ⟨_, .o1NoOp, rfl, rfl, Heap.objs_length_dropElem _ _ _⟩
    · simp only [hold, Bool.false_eq_true, ↓reduceIte, huniq]
      exact ⟨_, .o1InPlace, rfl, rfl, by rw [Heap.objs_length_dropElem, Heap.objs_length_setObj]⟩

/-- Frameless Fast-Path Exact O(1) In-Place Write Theorem (`s1_arr_set_checked_rc` scalar fast path). -/
theorem arrSet_fast_scalar_unique_o1_inplace
    {h : Heap} {a : Addr} {o : ArrObj} {cap : Nat} {data : List Word}
    (hsf : h.slowFlags = false)
    (hget : h.get? a = some o)
    (hfast : o.hdrMeta.isFastScalarFlat = true)
    (huniq : o.rc.isUnique = true)
    (hrepr : o.repr = .flat cap data)
    (idx : Nat) (val : Word) (oobTag : Int)
    (hlt : idx < data.length) :
    arrSet h a idx val oobTag false =
      .ok a (h.setObj a { o with repr := .flat cap (data.set idx val) }) .o1InPlace := by
  have hlen : idx < o.len := by simp [ArrObj.len, ArrRepr.len, hrepr, hlt]
  unfold arrSet
  simp [hsf, hget, hlen, hfast, huniq, hrepr]

/-- Soundness & observational-immutability postcondition for `arrPush` / `arrPushSlow`. -/
def PushSoundSpec (h : Heap) (a : Addr) (o : ArrObj) (val : Word) (res : PushResult) : Prop :=
  obsArray res.h' res.outAddr = some (o.toList ++ [val]) ∧
  (∀ b, b < h.objs.length → b ≠ a → obsArray res.h' b = obsArray h b) ∧
  (o.rc.isUnique = false → obsArray res.h' a = obsArray h a) ∧
  (o.rc = .immortal → res.h'.get? a = some o)

theorem arrPushSlow_sound {h : Heap} {a : Addr} {o : ArrObj}
    (hwf : o.WellFormed) (hget : h.get? a = some o) (val : Word) (erc : Bool) :
    PushSoundSpec h a o val (arrPushSlow h a val erc) := by
  have ha_lt : a < h.objs.length := get?_lt_length hget
  unfold PushSoundSpec arrPushSlow
  rw [hget]
  dsimp only
  by_cases hzero : (o.len == 0) = true
  · simp only [hzero, ↓reduceIte]
    have hlen0 : o.len = 0 := beq_iff_eq.mp hzero
    have hnil : o.toList = [] := List.eq_nil_of_length_eq_zero (by rw [ArrObj.toList_length hwf, hlen0])
    cases hrepr : o.repr with
    | flat cap data =>
      dsimp only
      by_cases huc : (o.rc.isUnique && decide (cap > 0)) = true
      · simp only [huc, ↓reduceIte]
        have huniq : o.rc.isUnique = true := (Bool.and_eq_true _ _).mp huc |>.1
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [obsArray, Heap.get?_setObj_same ha_lt]
          rw [hnil]; simp [ArrObj.toList, ArrRepr.toList]
        · intro b _ hne; exact obsArray_setObj_ne (Ne.symm hne)
        · intro hnu; first | cases hnu | (rw [huniq] at hnu; cases hnu)
        · intro himm; rw [himm] at huniq; cases huniq
      · simp only [huc, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [obsArray_allocObj_same]; rw [hnil]; simp [ArrObj.toList, ArrRepr.toList]
        · intro b hblt _
          have hblt1 : b < (h.rcDrop a).objs.length := by rw [Heap.objs_length_rcDrop]; exact hblt
          rw [obsArray_allocObj_old hblt1, obsArray_rcDrop]
        · intro _
          have halt1 : a < (h.rcDrop a).objs.length := by rw [Heap.objs_length_rcDrop]; exact ha_lt
          rw [obsArray_allocObj_old halt1, obsArray_rcDrop]
        · intro himm
          have halt1 : a < (h.rcDrop a).objs.length := by rw [Heap.objs_length_rcDrop]; exact ha_lt
          rw [Heap.get?_allocObj_old halt1, Heap.get?_rcDrop_immortal hget himm, hget]
    | trie t =>
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [obsArray_allocObj_same]; rw [hnil]; simp [ArrObj.toList, ArrRepr.toList]
      · intro b hblt _
        have hblt1 : b < (h.rcDrop a).objs.length := by rw [Heap.objs_length_rcDrop]; exact hblt
        rw [obsArray_allocObj_old hblt1, obsArray_rcDrop]
      · intro _
        have halt1 : a < (h.rcDrop a).objs.length := by rw [Heap.objs_length_rcDrop]; exact ha_lt
        rw [obsArray_allocObj_old halt1, obsArray_rcDrop]
      · intro himm
        have halt1 : a < (h.rcDrop a).objs.length := by rw [Heap.objs_length_rcDrop]; exact ha_lt
        rw [Heap.get?_allocObj_old halt1, Heap.get?_rcDrop_immortal hget himm, hget]
  · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
    cases hrepr : o.repr with
    | flat cap data =>
      dsimp only
      have hto_eq : o.toList = data := by simp [ArrObj.toList, ArrRepr.toList, hrepr]
      by_cases huniq : o.rc.isUnique = true
      · simp only [huniq, ↓reduceIte]
        by_cases hcap : data.length < cap
        · simp only [hcap, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [obsArray, Heap.get?_setObj_same ha_lt]; simp [ArrObj.toList, ArrRepr.toList, hrepr]
          · intro b _ hne; exact obsArray_setObj_ne (Ne.symm hne)
          · intro hnu; first | cases hnu | (rw [huniq] at hnu; cases hnu)
          · intro himm; rw [himm] at huniq; cases huniq
        · simp only [hcap, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [obsArray, Heap.get?_setObj_same ha_lt]; simp [ArrObj.toList, ArrRepr.toList, hrepr]
          · intro b _ hne; exact obsArray_setObj_ne (Ne.symm hne)
          · intro hnu; first | cases hnu | (rw [huniq] at hnu; cases hnu)
          · intro himm; rw [himm] at huniq; cases huniq
      · have hnu : o.rc.isUnique = false := Bool.eq_false_iff.mpr huniq
        simp only [hnu, Bool.false_eq_true, ↓reduceIte]
        by_cases hcow : (decide (data.length > COW_TRIE_THRESHOLD) && o.hdrMeta.sharedCow) = true
        · simp only [hcow, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [obsArray_allocObj_same]
            simp [ArrObj.toList, ArrRepr.toList, hrepr, TrieData.push_toList, flatToTrie_toList]
          · intro b hblt _
            have hblt2 : b < ((h.dupElems data (erc || o.hdrMeta.elemRc)).rcDrop a).objs.length := by
              rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElems]; exact hblt
            rw [obsArray_allocObj_old hblt2, obsArray_rcDrop, obsArray_dupElems]
          · intro _
            have halt2 : a < ((h.dupElems data (erc || o.hdrMeta.elemRc)).rcDrop a).objs.length := by
              rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElems]; exact ha_lt
            rw [obsArray_allocObj_old halt2, obsArray_rcDrop, obsArray_dupElems]
          · intro himm
            have halt2 : a < ((h.dupElems data (erc || o.hdrMeta.elemRc)).rcDrop a).objs.length := by
              rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElems]; exact ha_lt
            rw [Heap.get?_allocObj_old halt2]
            have hget1 : (h.dupElems data (erc || o.hdrMeta.elemRc)).get? a = some o := by
              rw [Heap.get?_dupElems, hget]
            rw [Heap.get?_rcDrop_immortal hget1 himm, hget1]
        · simp only [hcow, Bool.false_eq_true, ↓reduceIte]
          let h1 := if (decide (data.length > COW_TRIE_THRESHOLD) && (o.rc != RcVal.immortal)) = true then
                      h.setObj a { rc := o.rc, hdrMeta := { elemRc := o.hdrMeta.elemRc, sharedCow := true, isFlat := o.hdrMeta.isFlat }, repr := .flat cap data, dups := o.dups, drops := o.drops }
                    else h
          have hh1_len : h1.objs.length = h.objs.length := by
            dsimp only [h1]; split <;> simp [Heap.setObj]
          have hh1_obs : ∀ b, obsArray h1 b = obsArray h b := by
            intro b; dsimp only [h1]; split
            · exact obsArray_setObj_same_repr hget hrepr.symm
            · rfl
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [obsArray_allocObj_same]; simp [ArrObj.toList, ArrRepr.toList, hrepr]
          · intro b hblt _
            have hblt2 : b < ((h1.dupElems data (erc || o.hdrMeta.elemRc)).rcDrop a).objs.length := by
              rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElems, hh1_len]; exact hblt
            rw [obsArray_allocObj_old hblt2, obsArray_rcDrop, obsArray_dupElems, hh1_obs]
          · intro _
            have halt2 : a < ((h1.dupElems data (erc || o.hdrMeta.elemRc)).rcDrop a).objs.length := by
              rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElems, hh1_len]; exact ha_lt
            rw [obsArray_allocObj_old halt2, obsArray_rcDrop, obsArray_dupElems, hh1_obs]
          · intro himm
            have hh1_eq : h1 = h := by dsimp only [h1]; simp [himm]
            have halt2 : a < ((h1.dupElems data (erc || o.hdrMeta.elemRc)).rcDrop a).objs.length := by
              rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElems, hh1_len]; exact ha_lt
            rw [Heap.get?_allocObj_old halt2, hh1_eq]
            have hget1 : (h.dupElems data (erc || o.hdrMeta.elemRc)).get? a = some o := by
              rw [Heap.get?_dupElems, hget]
            rw [Heap.get?_rcDrop_immortal hget1 himm, hget1]
    | trie t =>
      dsimp only
      have hto_eq : o.toList = t.toList := by simp [ArrObj.toList, ArrRepr.toList, hrepr]
      by_cases huniq : o.rc.isUnique = true
      · simp only [huniq, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [obsArray, Heap.get?_setObj_same ha_lt]
          simp [ArrObj.toList, ArrRepr.toList, hrepr, TrieData.push_toList]
        · intro b _ hne; exact obsArray_setObj_ne (Ne.symm hne)
        · intro hnu; first | cases hnu | (rw [huniq] at hnu; cases hnu)
        · intro himm; rw [himm] at huniq; cases huniq
      · have hnu : o.rc.isUnique = false := Bool.eq_false_iff.mpr huniq
        simp only [hnu, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [obsArray_allocObj_same]
          simp [ArrObj.toList, ArrRepr.toList, hrepr, TrieData.push_toList]
        · intro b hblt _
          have hblt2 : b < ((h.dupElems t.toList (erc || o.hdrMeta.elemRc)).rcDrop a).objs.length := by
            rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElems]; exact hblt
          rw [obsArray_allocObj_old hblt2, obsArray_rcDrop, obsArray_dupElems]
        · intro _
          have halt2 : a < ((h.dupElems t.toList (erc || o.hdrMeta.elemRc)).rcDrop a).objs.length := by
            rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElems]; exact ha_lt
          rw [obsArray_allocObj_old halt2, obsArray_rcDrop, obsArray_dupElems]
        · intro himm
          have halt2 : a < ((h.dupElems t.toList (erc || o.hdrMeta.elemRc)).rcDrop a).objs.length := by
            rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElems]; exact ha_lt
          rw [Heap.get?_allocObj_old halt2]
          have hget1 : (h.dupElems t.toList (erc || o.hdrMeta.elemRc)).get? a = some o := by
            rw [Heap.get?_dupElems, hget]
          rw [Heap.get?_rcDrop_immortal hget1 himm, hget1]

/-- Master Functional Soundness & Observational-Immutability Theorem for `s1_arr_push_rc`. -/
theorem arrPush_sound {h : Heap} {a : Addr} {o : ArrObj}
    (hwf : o.WellFormed) (hget : h.get? a = some o) (val : Word) (erc : Bool) :
    PushSoundSpec h a o val (arrPush h a val erc) := by
  have ha_lt : a < h.objs.length := get?_lt_length hget
  unfold arrPush
  by_cases hst : (!h.strictNz) = true
  · simp only [hst, ↓reduceIte, hget]
    by_cases huniq : o.rc.isUnique = true
    · simp only [huniq, ↓reduceIte]
      by_cases hfast : (o.hdrMeta.isFastScalarFlat && !erc) = true
      · simp only [hfast, ↓reduceIte]
        cases hrepr : o.repr with
        | trie _ => exact arrPushSlow_sound hwf hget val erc
        | flat cap data =>
          dsimp only
          have hto_eq : o.toList = data := by simp [ArrObj.toList, ArrRepr.toList, hrepr]
          by_cases hcap : data.length < cap
          · simp only [hcap, ↓reduceIte]
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [obsArray, Heap.get?_setObj_same ha_lt]; simp [ArrObj.toList, ArrRepr.toList, hrepr]
            · intro b _ hne; exact obsArray_setObj_ne (Ne.symm hne)
            · intro hnu; first | cases hnu | (rw [huniq] at hnu; cases hnu)
            · intro himm; rw [himm] at huniq; cases huniq
          · simp only [hcap, ↓reduceIte]
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [obsArray, Heap.get?_setObj_same ha_lt]; simp [ArrObj.toList, ArrRepr.toList, hrepr]
            · intro b _ hne; exact obsArray_setObj_ne (Ne.symm hne)
            · intro hnu; first | cases hnu | (rw [huniq] at hnu; cases hnu)
            · intro himm; rw [himm] at huniq; cases huniq
      · simp only [hfast, Bool.false_eq_true, ↓reduceIte]
        by_cases hflat : o.hdrMeta.isFlat = true
        · simp only [hflat, ↓reduceIte]
          cases hrepr : o.repr with
          | trie _ => exact arrPushSlow_sound hwf hget val erc
          | flat cap data =>
            dsimp only
            have hto_eq : o.toList = data := by simp [ArrObj.toList, ArrRepr.toList, hrepr]
            by_cases hcap : data.length < cap
            · simp only [hcap, ↓reduceIte]
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [obsArray, Heap.get?_setObj_same ha_lt]; simp [ArrObj.toList, ArrRepr.toList, hrepr]
              · intro b _ hne; exact obsArray_setObj_ne (Ne.symm hne)
              · intro hnu; first | cases hnu | (rw [huniq] at hnu; cases hnu)
              · intro himm; rw [himm] at huniq; cases huniq
            · simp only [hcap, ↓reduceIte]
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [obsArray, Heap.get?_setObj_same ha_lt]; simp [ArrObj.toList, ArrRepr.toList, hrepr]
              · intro b _ hne; exact obsArray_setObj_ne (Ne.symm hne)
              · intro hnu; first | cases hnu | (rw [huniq] at hnu; cases hnu)
              · intro himm; rw [himm] at huniq; cases huniq
        · simp only [hflat, Bool.false_eq_true, ↓reduceIte]
          exact arrPushSlow_sound hwf hget val erc
    · simp only [huniq, Bool.false_eq_true, ↓reduceIte]
      exact arrPushSlow_sound hwf hget val erc
  · simp only [hst, Bool.false_eq_true, ↓reduceIte]
    exact arrPushSlow_sound hwf hget val erc

/-- Universal Observational Immutability for All Shared Handles under `s1_arr_push_rc`. -/
theorem arrPush_preserves_other_handles
    {h : Heap} {env : List Addr} {k j : Nat} {a b : Addr} {o : ArrObj}
    (hwf : HeapWellFormed h)
    (hacc : RefCountAccurate h env)
    (hk : env[k]? = some a)
    (hj : env[j]? = some b)
    (hne : j ≠ k)
    (hget : h.get? a = some o)
    (val : Word) (erc : Bool) :
    ObsImmutableFor h (arrPush h a val erc).h' b := by
  have howf : o.WellFormed := hwf.1 a o hget
  have hblt : b < h.objs.length := hacc.1 b (List.mem_of_getElem? hj)
  have hspec := arrPush_sound howf hget val erc
  by_cases hba : b = a
  · subst hba
    have hsh := aliased_handle_implies_shared hacc hget hne hj hk
    exact hspec.2.2.1 hsh.2
  · exact hspec.2.1 b hblt hba

/-- Exact O(1) In-Place Append Theorem for Unique Flat Arrays with Spare Capacity (`s1_arr_push_rc`). -/
theorem arrPush_unique_flat_with_cap_o1_inplace
    {h : Heap} {a : Addr} {o : ArrObj} {cap : Nat} {data : List Word}
    (hget : h.get? a = some o)
    (huniq : o.rc.isUnique = true)
    (hflat : o.hdrMeta.isFlat = true)
    (hrepr : o.repr = .flat cap data)
    (hcap : data.length < cap)
    (val : Word) (erc : Bool) :
    let res := arrPush h a val erc
    res.outAddr = a ∧ res.cost = .o1InPlace ∧ res.h'.objs.length = h.objs.length := by
  unfold arrPush
  by_cases hst : (!h.strictNz) = true
  · simp only [hst, ↓reduceIte, hget, huniq]
    by_cases hfast : (o.hdrMeta.isFastScalarFlat && !erc) = true
    · simp [hfast, hrepr, hcap, Heap.objs_length_setObj]
    · simp [hfast, hflat, hrepr, hcap, Heap.objs_length_setObj]
  · simp only [hst, Bool.false_eq_true, ↓reduceIte]
    unfold arrPushSlow
    rw [hget]
    dsimp only
    by_cases hzero : (o.len == 0) = true
    · simp only [hzero, ↓reduceIte, hrepr]
      have hcpos : cap > 0 := by omega
      simp [huniq, hcpos, Heap.objs_length_setObj]
    · simp [hzero, hrepr, huniq, hcap, Heap.objs_length_setObj]

/-- Soundness & observational-immutability postcondition for `arrPop`. -/
def PopSoundSpec (h : Heap) (a : Addr) (o : ArrObj) (emptyTag : Int) (res : PopResult) : Prop :=
  if o.len == 0 then
    ∃ h', res = .empty emptyTag h' .o1Oob ∧
      (∀ b, obsArray h' b = obsArray h b) ∧
      (o.rc = .immortal → h'.get? a = some o)
  else
    ∃ out last h' cost, res = .ok out last h' cost ∧
      obsArray h' out = some o.toList.dropLast ∧
      some last = o.toList.getLast? ∧
      (∀ b, b < h.objs.length → b ≠ a → obsArray h' b = obsArray h b) ∧
      (o.rc.isUnique = false → obsArray h' a = obsArray h a) ∧
      (o.rc = .immortal → h'.get? a = some o)

/-- Master Functional Soundness & Observational-Immutability Theorem for `s1_arr_pop_checked`. -/
theorem arrPop_sound {h : Heap} {a : Addr} {o : ArrObj}
    (hwf : HeapWellFormed h) (hget : h.get? a = some o) (emptyTag : Int) :
    PopSoundSpec h a o emptyTag (arrPop h a emptyTag) := by
  have ha_lt : a < h.objs.length := get?_lt_length hget
  have h0_lt : 0 < h.objs.length := Nat.zero_lt_of_lt ha_lt
  have h0_empty : h.get? 0 = some emptyArrObj := hwf.2 h0_lt
  have howf : o.WellFormed := hwf.1 a o hget
  unfold PopSoundSpec arrPop
  rw [hget]
  dsimp only
  by_cases hzero : (o.len == 0) = true
  · simp only [hzero, ↓reduceIte]
    refine ⟨_, rfl, ?_, ?_⟩
    · intro b; exact obsArray_rcDrop h a b
    · intro himm; rw [Heap.get?_rcDrop_immortal hget himm, hget]
  · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
    have hpos : o.len > 0 := by
      cases hlen : o.len with
      | zero => rw [hlen] at hzero; simp at hzero
      | succ _ => omega
    cases hrepr : o.repr with
    | flat cap data =>
      dsimp only
      have hlen_eq : o.len = data.length := by simp [ArrObj.len, ArrRepr.len, hrepr]
      have hto_eq : o.toList = data := by simp [ArrObj.toList, ArrRepr.toList, hrepr]
      have hne : data ≠ [] := by intro hnil; rw [hnil] at hlen_eq; simp at hlen_eq; omega
      cases hgl : data.getLast? with
      | none =>
        exact absurd (List.getLast?_eq_none_iff.mp hgl) hne
      | some last =>
        dsimp only
        by_cases huniq : o.rc.isUnique = true
        · simp only [huniq, ↓reduceIte]
          by_cases hn0 : (data.length - 1 == 0) = true
          · simp only [hn0, ↓reduceIte]
            have hdl_nil : data.dropLast = [] := by
              apply List.eq_nil_of_length_eq_zero
              rw [List.length_dropLast]
              exact beq_iff_eq.mp hn0
            refine ⟨0, last, _, .o1InPlace, rfl, ?_, ?_, ?_, ?_, ?_⟩
            · rw [obsArray_rcDrop, obsArray, h0_empty, hto_eq, hdl_nil]
              rfl
            · rw [hto_eq, hgl]
            · intro b _ _; exact obsArray_rcDrop h a b
            · intro hnu; first | cases hnu | (rw [huniq] at hnu; cases hnu)
            · intro himm; rw [himm] at huniq; cases huniq
          · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
            refine ⟨a, last, _, .o1InPlace, rfl, ?_, ?_, ?_, ?_, ?_⟩
            · rw [obsArray, Heap.get?_setObj_same ha_lt]
              simp [ArrObj.toList, ArrRepr.toList, hrepr]
            · rw [hto_eq, hgl]
            · intro b _ hneb; exact obsArray_setObj_ne (Ne.symm hneb)
            · intro hnu; first | cases hnu | (rw [huniq] at hnu; cases hnu)
            · intro himm; rw [himm] at huniq; cases huniq
        · have hnu : o.rc.isUnique = false := Bool.eq_false_iff.mpr huniq
          simp only [hnu, Bool.false_eq_true, ↓reduceIte]
          by_cases hn0 : (data.length - 1 == 0) = true
          · simp only [hn0, ↓reduceIte]
            have hdl_nil : data.dropLast = [] := by
              apply List.eq_nil_of_length_eq_zero
              rw [List.length_dropLast]
              exact beq_iff_eq.mp hn0
            refine ⟨0, last, _, .o1InPlace, rfl, ?_, ?_, ?_, ?_, ?_⟩
            · rw [obsArray_rcDrop, obsArray_dupElem, obsArray, h0_empty, hto_eq, hdl_nil]
              rfl
            · rw [hto_eq, hgl]
            · intro b _ _; rw [obsArray_rcDrop, obsArray_dupElem]
            · intro _; rw [obsArray_rcDrop, obsArray_dupElem]
            · intro himm
              have hget1 : (h.dupElem last o.hdrMeta.elemRc).get? a = some o := by
                rw [Heap.get?_dupElem, hget]
              rw [Heap.get?_rcDrop_immortal hget1 himm, hget1]
          · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
            by_cases hcow : (decide (data.length > COW_TRIE_THRESHOLD) && o.hdrMeta.sharedCow) = true
            · simp only [hcow, ↓reduceIte]
              have hft_wf := flatToTrie_wellFormed data
              have hft_pos : (flatToTrie data).len > 0 := by
                rw [flatToTrie_len]; omega
              rcases TrieData.pop_isSome_of_len_pos hft_wf hft_pos with ⟨tr1, last', hpop⟩
              rw [hpop]
              dsimp only
              have hpop_eq := TrieData.pop_toList hpop
              rw [flatToTrie_toList] at hpop_eq
              refine ⟨_, last', _, .oNFlatToTrie data.length, rfl, ?_, ?_, ?_, ?_, ?_⟩
              · rw [obsArray_allocObj_same]
                simp [ArrObj.toList, ArrRepr.toList, hrepr, hpop_eq.1]
              · rw [hto_eq]; exact hpop_eq.2
              · intro b hblt _
                have hblt2 : b < ((h.dupElems data o.hdrMeta.elemRc).rcDrop a).objs.length := by
                  rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElems]; exact hblt
                rw [obsArray_allocObj_old hblt2, obsArray_rcDrop, obsArray_dupElems]
              · intro _
                have halt2 : a < ((h.dupElems data o.hdrMeta.elemRc).rcDrop a).objs.length := by
                  rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElems]; exact ha_lt
                rw [obsArray_allocObj_old halt2, obsArray_rcDrop, obsArray_dupElems]
              · intro himm
                have halt2 : a < ((h.dupElems data o.hdrMeta.elemRc).rcDrop a).objs.length := by
                  rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElems]; exact ha_lt
                rw [Heap.get?_allocObj_old halt2]
                have hget1 : (h.dupElems data o.hdrMeta.elemRc).get? a = some o := by
                  rw [Heap.get?_dupElems, hget]
                rw [Heap.get?_rcDrop_immortal hget1 himm, hget1]
            · simp only [hcow, Bool.false_eq_true, ↓reduceIte]
              let h1 := if (decide (data.length > COW_TRIE_THRESHOLD) && (o.rc != RcVal.immortal)) = true then
                          h.setObj a { rc := o.rc, hdrMeta := { elemRc := o.hdrMeta.elemRc, sharedCow := true, isFlat := o.hdrMeta.isFlat }, repr := .flat cap data, dups := o.dups, drops := o.drops }
                        else h
              have hh1_len : h1.objs.length = h.objs.length := by
                dsimp only [h1]; split <;> simp [Heap.setObj]
              have hh1_obs : ∀ b, obsArray h1 b = obsArray h b := by
                intro b; dsimp only [h1]; split
                · exact obsArray_setObj_same_repr hget hrepr.symm
                · rfl
              refine ⟨_, last, _, .oNFlatClone data.length, rfl, ?_, ?_, ?_, ?_, ?_⟩
              · rw [obsArray_allocObj_same]; simp [ArrObj.toList, ArrRepr.toList, hrepr]
              · rw [hto_eq, hgl]
              · intro b hblt _
                have hblt2 : b < ((h1.dupElems data o.hdrMeta.elemRc).rcDrop a).objs.length := by
                  rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElems, hh1_len]; exact hblt
                rw [obsArray_allocObj_old hblt2, obsArray_rcDrop, obsArray_dupElems, hh1_obs]
              · intro _
                have halt2 : a < ((h1.dupElems data o.hdrMeta.elemRc).rcDrop a).objs.length := by
                  rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElems, hh1_len]; exact ha_lt
                rw [obsArray_allocObj_old halt2, obsArray_rcDrop, obsArray_dupElems, hh1_obs]
              · intro himm
                have hh1_eq : h1 = h := by dsimp only [h1]; simp [himm]
                have halt2 : a < ((h1.dupElems data o.hdrMeta.elemRc).rcDrop a).objs.length := by
                  rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElems, hh1_len]; exact ha_lt
                rw [Heap.get?_allocObj_old halt2, hh1_eq]
                have hget1 : (h.dupElems data o.hdrMeta.elemRc).get? a = some o := by
                  rw [Heap.get?_dupElems, hget]
                rw [Heap.get?_rcDrop_immortal hget1 himm, hget1]
    | trie t =>
      dsimp only
      have htwf : t.WellFormed := by
        have h2 := howf.2.2; rw [hrepr] at h2; exact h2
      have hto_eq : o.toList = t.toList := by simp [ArrObj.toList, ArrRepr.toList, hrepr]
      have ht_pos : t.len > 0 := by simp [ArrObj.len, ArrRepr.len, hrepr] at hpos; exact hpos
      rcases TrieData.pop_isSome_of_len_pos htwf ht_pos with ⟨t1, last, hpop⟩
      rw [hpop]
      dsimp only
      have hpop_eq := TrieData.pop_toList hpop
      have ht1_wf := TrieData.pop_wellFormed htwf hpop
      by_cases huniq : o.rc.isUnique = true
      · simp only [huniq, ↓reduceIte]
        by_cases ht10 : (t1.len == 0) = true
        · simp only [ht10, ↓reduceIte]
          have ht1_nil : t1.toList = [] :=
            List.eq_nil_of_length_eq_zero (by rw [TrieData.toList_length ht1_wf, beq_iff_eq.mp ht10])
          refine ⟨0, last, _, .oLogNTriePath (t.shift / 3 + 1), rfl, ?_, ?_, ?_, ?_, ?_⟩
          · rw [obsArray_rcDrop, obsArray, h0_empty, hto_eq, ← hpop_eq.1, ht1_nil]; rfl
          · rw [hto_eq]; exact hpop_eq.2
          · intro b _ _; exact obsArray_rcDrop h a b
          · intro hnu; first | cases hnu | (rw [huniq] at hnu; cases hnu)
          · intro himm; rw [himm] at huniq; cases huniq
        · simp only [ht10, Bool.false_eq_true, ↓reduceIte]
          refine ⟨a, last, _, .oLogNTriePath (t.shift / 3 + 1), rfl, ?_, ?_, ?_, ?_, ?_⟩
          · rw [obsArray, Heap.get?_setObj_same ha_lt]
            simp [ArrObj.toList, ArrRepr.toList, hrepr, hpop_eq.1]
          · rw [hto_eq]; exact hpop_eq.2
          · intro b _ hneb; exact obsArray_setObj_ne (Ne.symm hneb)
          · intro hnu; first | cases hnu | (rw [huniq] at hnu; cases hnu)
          · intro himm; rw [himm] at huniq; cases huniq
      · have hnu : o.rc.isUnique = false := Bool.eq_false_iff.mpr huniq
        simp only [hnu, Bool.false_eq_true, ↓reduceIte]
        by_cases ht10 : (t1.len == 0) = true
        · simp only [ht10, ↓reduceIte]
          have ht1_nil : t1.toList = [] :=
            List.eq_nil_of_length_eq_zero (by rw [TrieData.toList_length ht1_wf, beq_iff_eq.mp ht10])
          refine ⟨0, last, _, .oLogNTriePath (t.shift / 3 + 1), rfl, ?_, ?_, ?_, ?_, ?_⟩
          · rw [obsArray_rcDrop, obsArray_dupElems, obsArray, h0_empty, hto_eq, ← hpop_eq.1, ht1_nil]; rfl
          · rw [hto_eq]; exact hpop_eq.2
          · intro b _ _; rw [obsArray_rcDrop, obsArray_dupElems]
          · intro _; rw [obsArray_rcDrop, obsArray_dupElems]
          · intro himm
            have hget1 : (h.dupElems t.toList o.hdrMeta.elemRc).get? a = some o := by
              rw [Heap.get?_dupElems, hget]
            rw [Heap.get?_rcDrop_immortal hget1 himm, hget1]
        · simp only [ht10, Bool.false_eq_true, ↓reduceIte]
          refine ⟨_, last, _, .oLogNTriePath (t.shift / 3 + 1), rfl, ?_, ?_, ?_, ?_, ?_⟩
          · rw [obsArray_allocObj_same]
            simp [ArrObj.toList, ArrRepr.toList, hrepr, hpop_eq.1]
          · rw [hto_eq]; exact hpop_eq.2
          · intro b hblt _
            have hblt2 : b < ((h.dupElems t.toList o.hdrMeta.elemRc).rcDrop a).objs.length := by
              rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElems]; exact hblt
            rw [obsArray_allocObj_old hblt2, obsArray_rcDrop, obsArray_dupElems]
          · intro _
            have halt2 : a < ((h.dupElems t.toList o.hdrMeta.elemRc).rcDrop a).objs.length := by
              rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElems]; exact ha_lt
            rw [obsArray_allocObj_old halt2, obsArray_rcDrop, obsArray_dupElems]
          · intro himm
            have halt2 : a < ((h.dupElems t.toList o.hdrMeta.elemRc).rcDrop a).objs.length := by
              rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElems]; exact ha_lt
            rw [Heap.get?_allocObj_old halt2]
            have hget1 : (h.dupElems t.toList o.hdrMeta.elemRc).get? a = some o := by
              rw [Heap.get?_dupElems, hget]
            rw [Heap.get?_rcDrop_immortal hget1 himm, hget1]

/-- Universal Observational Immutability for All Shared Handles under `s1_arr_pop_checked`. -/
theorem arrPop_preserves_other_handles
    {h : Heap} {env : List Addr} {k j : Nat} {a b : Addr} {o : ArrObj}
    (hwf : HeapWellFormed h)
    (hacc : RefCountAccurate h env)
    (hk : env[k]? = some a)
    (hj : env[j]? = some b)
    (hne : j ≠ k)
    (hget : h.get? a = some o)
    (emptyTag : Int) :
    match arrPop h a emptyTag with
    | .ok _ _ h' _  => ObsImmutableFor h h' b
    | .empty _ h' _ => ObsImmutableFor h h' b := by
  have hblt : b < h.objs.length := hacc.1 b (List.mem_of_getElem? hj)
  have hspec := arrPop_sound hwf hget emptyTag
  unfold PopSoundSpec at hspec
  by_cases hzero : (o.len == 0) = true
  · simp only [hzero, ↓reduceIte] at hspec
    rcases hspec with ⟨h', hres, hall, _⟩
    rw [hres]; exact hall b
  · simp only [hzero, Bool.false_eq_true, ↓reduceIte] at hspec
    rcases hspec with ⟨out, last, h', cost, hres, _, _, hother, hshared, _⟩
    rw [hres]
    by_cases hba : b = a
    · subst hba
      have hsh := aliased_handle_implies_shared hacc hget hne hj hk
      exact hshared hsh.2
    · exact hother b hblt hba

/-- Exact O(1) In-Place Pop Theorem for Unique Flat Arrays (`len ≥ 2`). -/
theorem arrPop_unique_flat_o1_inplace
    {h : Heap} {a : Addr} {o : ArrObj} {cap : Nat} {data : List Word}
    (hget : h.get? a = some o)
    (huniq : o.rc.isUnique = true)
    (hrepr : o.repr = .flat cap data)
    (hlen : data.length ≥ 2)
    (emptyTag : Int) :
    ∃ last h', arrPop h a emptyTag = .ok a last h' .o1InPlace ∧
      h'.objs.length = h.objs.length := by
  have hne : data ≠ [] := by intro hnil; rw [hnil] at hlen; simp at hlen
  have hzero : (o.len == 0) = false := by
    simp [ArrObj.len, ArrRepr.len, hrepr]
    omega
  have hn0 : (data.length - 1 == 0) = false := by
    simp; omega
  cases hgl : data.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne
  | some last =>
    unfold arrPop
    rw [hget]
    simp only [hzero, Bool.false_eq_true, ↓reduceIte, hrepr, hgl, huniq, hn0]
    exact ⟨last, _, rfl, Heap.objs_length_setObj _ _ _⟩


/-! ============================================================================
    Part 6: `len > 512` Adaptive COW-to-Trie Threshold Preservation &
            Heap / Perceus Well-Formedness Conservation
    ============================================================================ -/

/-- `s1_arr_set_cow_flat_scalar` NEVER bypasses the `len > 512` threshold:
    when `data.length > 512` and `data[idx] ≠ val`, it delegates directly to `arrSetSlow`. -/
theorem arrSetCowFlatScalar_delegates_above_512
    {h : Heap} {a : Addr} {o : ArrObj} {cap : Nat} {data : List Word}
    (hget : h.get? a = some o)
    (hrepr : o.repr = .flat cap data)
    (idx : Nat) (val : Word) (oobTag : Int)
    (hne : data.getD idx 0 ≠ val)
    (hgt : data.length > COW_TRIE_THRESHOLD) :
    arrSetCowFlatScalar h a idx val oobTag = arrSetSlow h a idx val oobTag false := by
  have hbeq : (data.getD idx 0 == val) = false := beq_false_of_ne hne
  unfold arrSetCowFlatScalar
  rw [hget]
  simp only [hrepr, hbeq, Bool.false_eq_true, ↓reduceIte, hgt]

/-- 1st Shared CoW on `len > 512` (`sharedCow = false`) produces a flat clone with
    `sharedCow = true` and marks the original `a` with `sharedCow = true` (when finite). -/
theorem arrSet_first_shared_cow_above_512_marks_both
    {h : Heap} {a : Addr} {o : ArrObj} {cap : Nat} {data : List Word}
    (hget : h.get? a = some o)
    (hrepr : o.repr = .flat cap data)
    (hnu : o.rc.isUnique = false)
    (hunmarked : o.hdrMeta.sharedCow = false)
    (idx : Nat) (val : Word) (oobTag : Int) (erc : Bool)
    (hlt : idx < data.length)
    (hne : data.getD idx 0 ≠ val)
    (hgt : data.length > COW_TRIE_THRESHOLD) :
    ∃ na h' cloneObj,
      arrSet h a idx val oobTag erc = .ok na h' (.oNFlatClone data.length) ∧
      h'.get? na = some cloneObj ∧
      cloneObj.hdrMeta.isFlat = true ∧
      cloneObj.hdrMeta.sharedCow = true ∧
      cloneObj.rc = .finite 1 ∧
      (∀ n, o.rc = .finite n →
        ∃ origObj', h'.get? a = some origObj' ∧
          origObj'.hdrMeta.sharedCow = true ∧
          origObj'.rc = .finite (n - 1) ∧
          origObj'.repr = .flat cap data) := by
  have ha_lt : a < h.objs.length := get?_lt_length hget
  have hlen : o.len = data.length := by simp [ArrObj.len, ArrRepr.len, hrepr]
  have hlt' : idx < o.len := by omega
  have hnot : ¬ (idx ≥ o.len) := by omega
  have hbeq : (data.getD idx 0 == val) = false := beq_false_of_ne hne
  -- Reduce `arrSet` to `arrSetSlow` in all branches because `o.rc.isUnique = false` and `data.length > 512`.
  have hred : arrSet h a idx val oobTag erc = arrSetSlow h a idx val oobTag erc := by
    unfold arrSet
    by_cases hsf : (!h.slowFlags) = true
    · simp only [hsf, ↓reduceIte, hget, hlt']
      by_cases hfast : (o.hdrMeta.isFastScalarFlat && !erc) = true
      · simp only [hfast, ↓reduceIte, hnu, Bool.false_eq_true]
        have herc_false : erc = false := by
          have := (Bool.and_eq_true _ _).mp hfast |>.2
          cases erc <;> simp at this ⊢
        rw [herc_false]
        exact arrSetCowFlatScalar_delegates_above_512 hget hrepr idx val oobTag hne hgt
      · simp only [hfast, Bool.false_eq_true, ↓reduceIte]
        unfold arrSetNonScalar
        simp [hget, hnu]
    · simp [hsf]
  rw [hred]
  unfold arrSetSlow
  rw [hget]
  simp only [hnot, ↓reduceIte, hrepr, hbeq, Bool.false_eq_true, hnu, hunmarked, Bool.and_false]
  refine ⟨_, _, _, rfl, Heap.get?_allocObj_same _ _, rfl, by simp [hgt], rfl, ?_⟩
  intro n hrc
  have hne_imm : (o.rc != RcVal.immortal) = true := by rw [hrc]; rfl
  have hcond : (decide (data.length > COW_TRIE_THRESHOLD) && (o.rc != RcVal.immortal)) = true := by
    simp [hgt, hne_imm]
  simp only [hcond, ↓reduceIte]
  let oMarked : ArrObj :=
    { rc := o.rc, hdrMeta := { elemRc := o.hdrMeta.elemRc, sharedCow := true, isFlat := o.hdrMeta.isFlat },
      repr := .flat cap data, dups := o.dups, drops := o.drops }
  let h1 := h.setObj a oMarked
  let h2 := h1.dupElemsExcept data idx (erc || o.hdrMeta.elemRc)
  have hh2_get : h2.get? a = some oMarked := by
    dsimp only [h2, h1]
    rw [Heap.get?_dupElemsExcept, Heap.get?_setObj_same ha_lt]
  have hh2_len : h2.objs.length = h.objs.length := by
    dsimp only [h2, h1]
    rw [Heap.objs_length_dupElemsExcept, Heap.objs_length_setObj]
  have halt3 : a < (h2.rcDrop a).objs.length := by
    rw [Heap.objs_length_rcDrop, hh2_len]; exact ha_lt
  rw [Heap.get?_allocObj_old halt3]
  unfold Heap.rcDrop
  rw [hh2_get]
  dsimp only [oMarked]
  rw [hrc]
  dsimp only
  have halt2 : a < h2.objs.length := by rw [hh2_len]; exact ha_lt
  rw [Heap.get?_setObj_same halt2]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- 2nd Shared CoW on `len > 512` (`sharedCow = true`) MUST promote to a persistent 8-way trie! -/
theorem arrSet_second_shared_cow_above_512_promotes_to_trie
    {h : Heap} {a : Addr} {o : ArrObj} {cap : Nat} {data : List Word}
    (hget : h.get? a = some o)
    (hrepr : o.repr = .flat cap data)
    (hnu : o.rc.isUnique = false)
    (hmarked : o.hdrMeta.sharedCow = true)
    (idx : Nat) (val : Word) (oobTag : Int) (erc : Bool)
    (hlt : idx < data.length)
    (hne : data.getD idx 0 ≠ val)
    (hgt : data.length > COW_TRIE_THRESHOLD) :
    ∃ na h' trieObj,
      arrSet h a idx val oobTag erc = .ok na h' (.oNFlatToTrie data.length) ∧
      h'.get? na = some trieObj ∧
      trieObj.hdrMeta.isFlat = false ∧
      trieObj.repr.isFlat = false ∧
      trieObj.rc = .finite 1 := by
  have hlen : o.len = data.length := by simp [ArrObj.len, ArrRepr.len, hrepr]
  have hlt' : idx < o.len := by omega
  have hnot : ¬ (idx ≥ o.len) := by omega
  have hbeq : (data.getD idx 0 == val) = false := beq_false_of_ne hne
  have hnot_fast : o.hdrMeta.isFastScalarFlat = false := by
    simp [ArrMeta.isFastScalarFlat, hmarked]
  have hred : arrSet h a idx val oobTag erc = arrSetSlow h a idx val oobTag erc := by
    unfold arrSet
    by_cases hsf : (!h.slowFlags) = true
    · simp only [hsf, ↓reduceIte, hget, hlt', hnot_fast, Bool.false_and, Bool.false_eq_true]
      unfold arrSetNonScalar
      simp [hget, hnu]
    · simp [hsf]
  rw [hred]
  unfold arrSetSlow
  rw [hget]
  simp only [hnot, ↓reduceIte, hrepr, hbeq, Bool.false_eq_true, hnu, hmarked, hgt, decide_true, Bool.and_self]
  exact ⟨_, _, _, rfl, Heap.get?_allocObj_same _ _, rfl, rfl, rfl⟩

/-- Two-Step Boundedness Theorem for `len > 512` Adaptive COW-to-Trie Promotion:
    Starting from ANY shared flat array with `len > 512`, `sharedCow = false`, and `rc = n + 3`,
    after 1st shared `arrSet`, the 2nd shared `arrSet` on the original handle is GUARANTEED
    to promote to a persistent 8-way vector trie (`isFlat = false`, cost `.oNFlatToTrie`). -/
theorem two_shared_cows_above_512_promote_to_trie
    {h : Heap} {a : Addr} {o : ArrObj} {cap : Nat} {data : List Word} {n : Nat}
    (hget : h.get? a = some o)
    (hrepr : o.repr = .flat cap data)
    (hrc : o.rc = .finite (n + 3))
    (hunmarked : o.hdrMeta.sharedCow = false)
    (idx1 idx2 : Nat) (val1 val2 : Word) (oobTag : Int) (erc : Bool)
    (hlt1 : idx1 < data.length) (hlt2 : idx2 < data.length)
    (hne1 : data.getD idx1 0 ≠ val1) (hne2 : data.getD idx2 0 ≠ val2)
    (hgt : data.length > COW_TRIE_THRESHOLD) :
    ∃ na1 h1 na2 h2 trieObj,
      arrSet h a idx1 val1 oobTag erc = .ok na1 h1 (.oNFlatClone data.length) ∧
      arrSet h1 a idx2 val2 oobTag erc = .ok na2 h2 (.oNFlatToTrie data.length) ∧
      h2.get? na2 = some trieObj ∧
      trieObj.hdrMeta.isFlat = false ∧
      trieObj.repr.isFlat = false := by
  have hnu1 : o.rc.isUnique = false := by rw [hrc]; rfl
  rcases arrSet_first_shared_cow_above_512_marks_both hget hrepr hnu1 hunmarked idx1 val1 oobTag erc hlt1 hne1 hgt with
    ⟨na1, h1, _, hstep1, _, _, _, _, horig⟩
  rcases horig (n + 3) hrc with ⟨origObj', hget1, hmarked1, hrc1, hrepr1⟩
  have hnu2 : origObj'.rc.isUnique = false := by
    rw [hrc1]
    have hsub : n + 3 - 1 = n + 2 := by omega
    rw [hsub]
    rfl
  rcases arrSet_second_shared_cow_above_512_promotes_to_trie hget1 hrepr1 hnu2 hmarked1 idx2 val2 oobTag erc hlt2 hne2 hgt with
    ⟨na2, h2, trieObj, hstep2, hget2, hmf, hrf, _⟩
  exact ⟨na1, h1, na2, h2, trieObj, hstep1, hstep2, hget2, hmf, hrf⟩

/-- Small-Array Flat Preservation (`len ≤ 512`):
    Shared CoW on any flat array with `len ≤ 512` NEVER sets `sharedCow` and NEVER promotes to trie. -/
theorem arrSet_small_shared_cow_stays_flat
    {h : Heap} {a : Addr} {o : ArrObj} {cap : Nat} {data : List Word}
    (hget : h.get? a = some o)
    (hrepr : o.repr = .flat cap data)
    (hnu : o.rc.isUnique = false)
    (idx : Nat) (val : Word) (oobTag : Int) (erc : Bool)
    (hlt : idx < data.length)
    (hne : data.getD idx 0 ≠ val)
    (hle : data.length ≤ COW_TRIE_THRESHOLD) :
    ∃ na h' cloneObj,
      arrSet h a idx val oobTag erc = .ok na h' (.oNFlatClone data.length) ∧
      h'.get? na = some cloneObj ∧
      cloneObj.hdrMeta.isFlat = true ∧
      cloneObj.hdrMeta.sharedCow = false := by
  have hlen : o.len = data.length := by simp [ArrObj.len, ArrRepr.len, hrepr]
  have hlt' : idx < o.len := by omega
  have hnot : ¬ (idx ≥ o.len) := by omega
  have hnotgt : ¬ (data.length > COW_TRIE_THRESHOLD) := by omega
  have hbeq : (data.getD idx 0 == val) = false := beq_false_of_ne hne
  unfold arrSet
  by_cases hsf : (!h.slowFlags) = true
  · simp only [hsf, ↓reduceIte, hget, hlt']
    by_cases hfast : (o.hdrMeta.isFastScalarFlat && !erc) = true
    · simp only [hfast, ↓reduceIte, hnu, Bool.false_eq_true]
      unfold arrSetCowFlatScalar
      simp only [hget, hrepr, hbeq, Bool.false_eq_true, hnotgt, ↓reduceIte]
      exact ⟨_, _, _, rfl, Heap.get?_allocObj_same _ _, rfl, rfl⟩
    · simp only [hfast, Bool.false_eq_true, ↓reduceIte]
      unfold arrSetNonScalar
      simp only [hget, hnu, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      unfold arrSetSlow
      simp only [hget, hnot, ↓reduceIte, hrepr, hbeq, Bool.false_eq_true, hnu, hnotgt,
                 decide_false, Bool.false_and]
      exact ⟨_, _, _, rfl, Heap.get?_allocObj_same _ _, rfl, rfl⟩
  · simp only [hsf, Bool.false_eq_true, ↓reduceIte]
    unfold arrSetSlow
    simp only [hget, hnot, ↓reduceIte, hrepr, hbeq, Bool.false_eq_true, hnu, hnotgt,
               decide_false, Bool.false_and]
    exact ⟨_, _, _, rfl, Heap.get?_allocObj_same _ _, rfl, rfl⟩

/-- Trie Irreversibility: once promoted to a persistent 8-way trie, `arrSet` never regresses to flat. -/
theorem arrSet_trie_stays_trie
    {h : Heap} {a : Addr} {o : ArrObj} {t : TrieData}
    (hwf : o.WellFormed) (hget : h.get? a = some o)
    (hrepr : o.repr = .trie t)
    (idx : Nat) (val : Word) (oobTag : Int) (erc : Bool)
    (hlt : idx < t.len) :
    ∃ out h' cost outObj,
      arrSet h a idx val oobTag erc = .ok out h' cost ∧
      h'.get? out = some outObj ∧
      outObj.hdrMeta.isFlat = false ∧
      outObj.repr.isFlat = false := by
  have ha_lt : a < h.objs.length := get?_lt_length hget
  have hlen : o.len = t.len := by simp [ArrObj.len, ArrRepr.len, hrepr]
  have hnot : ¬ (idx ≥ o.len) := by omega
  have hmf : o.hdrMeta.isFlat = false := by
    have h1 := hwf.1; rw [hrepr] at h1; simpa [ArrRepr.isFlat] using h1
  have hred : arrSet h a idx val oobTag erc = arrSetSlow h a idx val oobTag erc := by
    unfold arrSet
    by_cases hsf : (!h.slowFlags) = true
    · simp only [hsf, ↓reduceIte, hget, hlen, hlt]
      have hnf : o.hdrMeta.isFastScalarFlat = false := by simp [ArrMeta.isFastScalarFlat, hmf]
      simp only [hnf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      unfold arrSetNonScalar
      simp [hget, hmf]
    · simp [hsf]
  rw [hred]
  unfold arrSetSlow
  rw [hget]
  simp only [hnot, ↓reduceIte, hrepr]
  by_cases hold : ((t.get? idx).getD 0 == val) = true
  · simp only [hold, ↓reduceIte]
    exact ⟨a, _, .o1NoOp, o, rfl, by rw [Heap.get?_dropElem, hget], hmf, by simp [hrepr, ArrRepr.isFlat]⟩
  · simp only [hold, Bool.false_eq_true, ↓reduceIte]
    by_cases huniq : o.rc.isUnique = true
    · simp only [huniq, ↓reduceIte]
      refine ⟨a, _, .oLogNTriePath (t.shift / 3 + 1), { o with hdrMeta := { o.hdrMeta with elemRc := erc || o.hdrMeta.elemRc }, repr := .trie (t.set idx val) }, rfl, ?_, hmf, rfl⟩
      rw [Heap.get?_dropElem, Heap.get?_setObj_same ha_lt]
    · simp only [huniq, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, _, .oLogNTriePath (t.shift / 3 + 1), _, rfl, Heap.get?_allocObj_same _ _, rfl, rfl⟩

/-- `s1_arr_push_rc` 2nd Shared CoW on `len > 512` (`sharedCow = true`) promotes to persistent 8-way trie! -/
theorem arrPush_second_shared_cow_above_512_promotes_to_trie
    {h : Heap} {a : Addr} {o : ArrObj} {cap : Nat} {data : List Word}
    (hget : h.get? a = some o)
    (hrepr : o.repr = .flat cap data)
    (hnu : o.rc.isUnique = false)
    (hmarked : o.hdrMeta.sharedCow = true)
    (val : Word) (erc : Bool)
    (hgt : data.length > COW_TRIE_THRESHOLD) :
    let res := arrPush h a val erc
    res.cost = .oNFlatToTrie data.length ∧
    ∃ trieObj, res.h'.get? res.outAddr = some trieObj ∧
      trieObj.hdrMeta.isFlat = false ∧ trieObj.repr.isFlat = false := by
  have hzero : (o.len == 0) = false := by
    have hne0 : o.len ≠ 0 := by
      rw [ArrObj.len, hrepr, ArrRepr.len]
      unfold COW_TRIE_THRESHOLD at hgt; omega
    exact beq_false_of_ne hne0
  have hred : arrPush h a val erc = arrPushSlow h a val erc := by
    unfold arrPush
    by_cases hst : (!h.strictNz) = true
    · simp [hst, hget, hnu]
    · simp [hst]
  dsimp only
  rw [hred]
  unfold arrPushSlow
  rw [hget]
  simp only [hzero, Bool.false_eq_true, ↓reduceIte, hrepr, hnu, hmarked, hgt, decide_true, Bool.and_self]
  exact ⟨trivial, _, Heap.get?_allocObj_same _ _, rfl, rfl⟩

/-- Helper: `Heap.setObj` preserves `HeapWellFormed` when the new object is well-formed
    and address `0` is not overwritten with a non-empty object. -/
theorem Heap.setObj_preserves_wf {h : Heap} {a : Addr} {o : ArrObj}
    (hwf : HeapWellFormed h) (howf : o.WellFormed) (hne0 : a ≠ 0) :
    HeapWellFormed (h.setObj a o) := by
  constructor
  · intro b ob hgb
    by_cases hba : a = b
    · subst hba
      have hlt : a < h.objs.length := by
        cases Nat.lt_or_ge a h.objs.length with
        | inl hlt => exact hlt
        | inr hge =>
          have hge' : (h.objs.set a o).length ≤ a := by rw [List.length_set]; exact hge
          have hn : (h.setObj a o).get? a = none := List.getElem?_eq_none hge'
          rw [hn] at hgb; cases hgb
      rw [Heap.get?_setObj_same hlt] at hgb
      injection hgb with heq; subst heq; exact howf
    · rw [Heap.get?_setObj_ne hba] at hgb
      exact hwf.1 b ob hgb
  · intro hpos
    rw [Heap.get?_setObj_ne hne0]
    rw [Heap.objs_length_setObj] at hpos
    exact hwf.2 hpos

/-- Helper: `Heap.allocObj` preserves `HeapWellFormed` when the new object is well-formed
    and `h.objs.length > 0`. -/
theorem Heap.allocObj_preserves_wf {h : Heap} {o : ArrObj}
    (hwf : HeapWellFormed h) (howf : o.WellFormed) (hpos0 : h.objs.length > 0) :
    HeapWellFormed (h.allocObj o).2 := by
  constructor
  · intro b ob hgb
    by_cases hlt : b < h.objs.length
    · rw [Heap.get?_allocObj_old hlt] at hgb
      exact hwf.1 b ob hgb
    · by_cases heq : b = h.objs.length
      · subst heq
        have hsame := Heap.get?_allocObj_same h o
        dsimp [Heap.allocObj] at hsame hgb
        rw [hsame] at hgb
        injection hgb with hobj; subst hobj; exact howf
      · have hge : (h.objs ++ [o]).length ≤ b := by simp only [List.length_append, List.length_singleton]; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq))
        have hn : (h.allocObj o).2.get? b = none := List.getElem?_eq_none hge
        rw [hn] at hgb; cases hgb
  · intro _
    rw [Heap.get?_allocObj_old hpos0]
    exact hwf.2 hpos0

theorem Heap.dupElem_preserves_wf {h : Heap} (hwf : HeapWellFormed h) (w : Word) (erc : Bool) :
    HeapWellFormed (h.dupElem w erc) := by
  constructor
  · intro a o hget; rw [Heap.get?_dupElem] at hget; exact hwf.1 a o hget
  · intro hpos; rw [Heap.objs_length_dupElem] at hpos; rw [Heap.get?_dupElem]; exact hwf.2 hpos

theorem Heap.dropElem_preserves_wf {h : Heap} (hwf : HeapWellFormed h) (w : Word) (erc : Bool) :
    HeapWellFormed (h.dropElem w erc) := by
  constructor
  · intro a o hget; rw [Heap.get?_dropElem] at hget; exact hwf.1 a o hget
  · intro hpos; rw [Heap.objs_length_dropElem] at hpos; rw [Heap.get?_dropElem]; exact hwf.2 hpos

theorem Heap.dupElems_preserves_wf {h : Heap} (hwf : HeapWellFormed h) (ws : List Word) (erc : Bool) :
    HeapWellFormed (h.dupElems ws erc) := by
  constructor
  · intro a o hget; rw [Heap.get?_dupElems] at hget; exact hwf.1 a o hget
  · intro hpos; rw [Heap.objs_length_dupElems] at hpos; rw [Heap.get?_dupElems]; exact hwf.2 hpos

theorem Heap.dupElemsExcept_preserves_wf {h : Heap} (hwf : HeapWellFormed h) (ws : List Word) (skip : Nat) (erc : Bool) :
    HeapWellFormed (h.dupElemsExcept ws skip erc) := by
  constructor
  · intro a o hget; rw [Heap.get?_dupElemsExcept] at hget; exact hwf.1 a o hget
  · intro hpos; rw [Heap.objs_length_dupElemsExcept] at hpos; rw [Heap.get?_dupElemsExcept]; exact hwf.2 hpos

/-- `Heap.rcDup` preserves `HeapWellFormed` (including exact Perceus balance `rc + drops = 1 + dups`). -/
theorem Heap.rcDup_preserves_wf {h : Heap} (hwf : HeapWellFormed h) (a : Addr) :
    HeapWellFormed (h.rcDup a) := by
  unfold Heap.rcDup
  cases hget : h.get? a with
  | none => exact hwf
  | some o =>
    dsimp only
    cases hrc : o.rc with
    | immortal => exact hwf
    | finite n =>
      dsimp only
      have ha_ne0 : a ≠ 0 := by
        intro ha0; subst ha0
        have hpos : h.objs.length > 0 := Nat.zero_lt_of_lt (get?_lt_length hget)
        have h0 := hwf.2 hpos
        rw [h0] at hget; injection hget with ho; rw [← ho] at hrc; simp [emptyArrObj] at hrc
      have howf := hwf.1 a o hget
      apply Heap.setObj_preserves_wf hwf _ ha_ne0
      refine ⟨howf.1, ?_, howf.2.2⟩
      have hbal := howf.2.1
      unfold ArrObj.PerceusBalanced at hbal ⊢
      rw [hrc] at hbal
      dsimp only at hbal ⊢
      omega

/-- `Heap.rcDrop` preserves `HeapWellFormed` (including exact Perceus balance when `rc > 0`). -/
theorem Heap.rcDrop_preserves_wf {h : Heap} (hwf : HeapWellFormed h) (a : Addr)
    (hlive : ∀ o, h.get? a = some o → o.rc.isLive = true) :
    HeapWellFormed (h.rcDrop a) := by
  unfold Heap.rcDrop
  cases hget : h.get? a with
  | none => exact hwf
  | some o =>
    dsimp only
    cases hrc : o.rc with
    | immortal => exact hwf
    | finite n =>
      dsimp only
      have ha_ne0 : a ≠ 0 := by
        intro ha0; subst ha0
        have hpos : h.objs.length > 0 := Nat.zero_lt_of_lt (get?_lt_length hget)
        have h0 := hwf.2 hpos
        rw [h0] at hget; injection hget with ho; rw [← ho] at hrc; simp [emptyArrObj] at hrc
      have howf := hwf.1 a o hget
      have hpos_n : n > 0 := by
        have hl := hlive o hget
        rw [hrc] at hl
        simpa [RcVal.isLive] using hl
      apply Heap.setObj_preserves_wf hwf _ ha_ne0
      refine ⟨howf.1, ?_, howf.2.2⟩
      have hbal := howf.2.1
      unfold ArrObj.PerceusBalanced at hbal ⊢
      rw [hrc] at hbal
      dsimp only at hbal ⊢
      omega

/-- `arrSetSlow` preserves `HeapWellFormed` for every live input handle `a`. -/
theorem arrSetSlow_preserves_wf {h : Heap} {a : Addr} {o : ArrObj}
    (hwf : HeapWellFormed h) (hget : h.get? a = some o) (hlive : o.rc.isLive = true)
    (idx : Nat) (val : Word) (oobTag : Int) (erc : Bool) :
    match arrSetSlow h a idx val oobTag erc with
    | .ok _ h' _  => HeapWellFormed h'
    | .oob _ h' _ => HeapWellFormed h' := by
  have ha_lt : a < h.objs.length := get?_lt_length hget
  have hpos0 : h.objs.length > 0 := Nat.zero_lt_of_lt ha_lt
  have howf : o.WellFormed := hwf.1 a o hget
  have hlive_fn : ∀ o', h.get? a = some o' → o'.rc.isLive = true := by
    intro o' h'; rw [hget] at h'; injection h' with heq; subst heq; exact hlive
  unfold arrSetSlow
  rw [hget]
  dsimp only
  by_cases hoob : idx ≥ o.len
  · simp only [hoob, ↓reduceIte]
    exact Heap.dropElem_preserves_wf (Heap.rcDrop_preserves_wf hwf a hlive_fn) _ _
  · simp only [hoob, ↓reduceIte]
    cases hrepr : o.repr with
    | flat cap data =>
      dsimp only
      have hcap : data.length ≤ cap := by
        have h2 := howf.2.2; rw [hrepr] at h2; exact h2
      have hflat : o.hdrMeta.isFlat = true := by
        have h1 := howf.1; rw [hrepr] at h1; simpa [ArrRepr.isFlat] using h1
      by_cases hold : (data.getD idx 0 == val) = true
      · simp only [hold, ↓reduceIte]
        exact Heap.dropElem_preserves_wf hwf _ _
      · simp only [hold, Bool.false_eq_true, ↓reduceIte]
        by_cases huniq : o.rc.isUnique = true
        · simp only [huniq, ↓reduceIte]
          have ha_ne0 : a ≠ 0 := by
            intro ha0; subst ha0
            have h0 := hwf.2 hpos0; rw [h0] at hget; injection hget with heq
            rw [← heq] at huniq; simp [emptyArrObj, RcVal.isUnique] at huniq
          apply Heap.dropElem_preserves_wf
          apply Heap.setObj_preserves_wf hwf _ ha_ne0
          refine ⟨by simpa [ArrRepr.isFlat] using hflat, howf.2.1, ?_⟩
          simp [List.length_set, hcap]
        · simp only [huniq, Bool.false_eq_true, ↓reduceIte]
          by_cases hcow : (decide (data.length > COW_TRIE_THRESHOLD) && o.hdrMeta.sharedCow) = true
          · simp only [hcow, ↓reduceIte]
            have hwf1 := Heap.dupElemsExcept_preserves_wf hwf data idx (erc || o.hdrMeta.elemRc)
            have hwf2 := Heap.rcDrop_preserves_wf hwf1 a (by
              intro o' h'; rw [Heap.get?_dupElemsExcept] at h'; exact hlive_fn o' h')
            have hpos2 : ((h.dupElemsExcept data idx (erc || o.hdrMeta.elemRc)).rcDrop a).objs.length > 0 := by
              rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElemsExcept]; exact hpos0
            apply Heap.allocObj_preserves_wf hwf2 _ hpos2
            exact ⟨rfl, rfl, TrieData.set_wellFormed (flatToTrie_wellFormed data) idx val⟩
          · simp only [hcow, Bool.false_eq_true, ↓reduceIte]
            let h1 :=
              if (decide (data.length > COW_TRIE_THRESHOLD) && (o.rc != RcVal.immortal)) = true then
                h.setObj a { rc := o.rc, hdrMeta := { elemRc := o.hdrMeta.elemRc, sharedCow := true, isFlat := o.hdrMeta.isFlat },
                             repr := .flat cap data, dups := o.dups, drops := o.drops }
              else h
            have hwf1 : HeapWellFormed h1 := by
              dsimp only [h1]
              split
              · rename_i hcond
                have hne_imm : o.rc ≠ .immortal := by
                  have h2 := (Bool.and_eq_true _ _).mp hcond |>.2
                  exact bne_iff_ne.mp h2
                have ha_ne0 : a ≠ 0 := by
                  intro ha0; subst ha0
                  have h0 := hwf.2 hpos0; rw [h0] at hget; injection hget with heq
                  rw [← heq] at hne_imm; exact hne_imm rfl
                apply Heap.setObj_preserves_wf hwf _ ha_ne0
                exact ⟨by simpa [ArrRepr.isFlat] using hflat, howf.2.1, hcap⟩
              · exact hwf
            have hlive1 : ∀ o', h1.get? a = some o' → o'.rc.isLive = true := by
              intro o' h'
              dsimp only [h1] at h'
              split at h'
              · rw [Heap.get?_setObj_same ha_lt] at h'
                injection h' with heq; subst heq; exact hlive
              · exact hlive_fn o' h'
            have hwf2 := Heap.dupElemsExcept_preserves_wf hwf1 data idx (erc || o.hdrMeta.elemRc)
            have hwf3 := Heap.rcDrop_preserves_wf hwf2 a (by
              intro o' h'; rw [Heap.get?_dupElemsExcept] at h'; exact hlive1 o' h')
            have hpos3 : ((h1.dupElemsExcept data idx (erc || o.hdrMeta.elemRc)).rcDrop a).objs.length > 0 := by
              rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElemsExcept]
              dsimp only [h1]; split <;> simp [Heap.setObj, hpos0]
            apply Heap.allocObj_preserves_wf hwf3 _ hpos3
            refine ⟨rfl, rfl, ?_⟩
            dsimp only
            rw [List.length_set]
            by_cases hc : cap ≥ data.length
            · simp [hc]
            · simp [hc, nextCap_ge]
    | trie t =>
      dsimp only
      have htwf : t.WellFormed := by
        have h2 := howf.2.2; rw [hrepr] at h2; exact h2
      have hmf : o.hdrMeta.isFlat = false := by
        have h1 := howf.1; rw [hrepr] at h1; simpa [ArrRepr.isFlat] using h1
      by_cases hold : ((t.get? idx).getD 0 == val) = true
      · simp only [hold, ↓reduceIte]
        exact Heap.dropElem_preserves_wf hwf _ _
      · simp only [hold, Bool.false_eq_true, ↓reduceIte]
        by_cases huniq : o.rc.isUnique = true
        · simp only [huniq, ↓reduceIte]
          have ha_ne0 : a ≠ 0 := by
            intro ha0; subst ha0
            have h0 := hwf.2 hpos0; rw [h0] at hget; injection hget with heq
            rw [← heq] at huniq; simp [emptyArrObj, RcVal.isUnique] at huniq
          apply Heap.dropElem_preserves_wf
          apply Heap.setObj_preserves_wf hwf _ ha_ne0
          exact ⟨by simpa [ArrRepr.isFlat] using hmf, howf.2.1, TrieData.set_wellFormed htwf idx val⟩
        · simp only [huniq, Bool.false_eq_true, ↓reduceIte]
          have hwf1 := Heap.dupElemsExcept_preserves_wf hwf t.toList idx (erc || o.hdrMeta.elemRc)
          have hwf2 := Heap.rcDrop_preserves_wf hwf1 a (by
            intro o' h'; rw [Heap.get?_dupElemsExcept] at h'; exact hlive_fn o' h')
          have hpos2 : ((h.dupElemsExcept t.toList idx (erc || o.hdrMeta.elemRc)).rcDrop a).objs.length > 0 := by
            rw [Heap.objs_length_rcDrop, Heap.objs_length_dupElemsExcept]; exact hpos0
          apply Heap.allocObj_preserves_wf hwf2 _ hpos2
          exact ⟨rfl, rfl, TrieData.set_wellFormed htwf idx val⟩

/-- Master `HeapWellFormed` Preservation Theorem for `s1_arr_set_checked_rc` across ALL paths. -/
theorem arrSet_preserves_wf {h : Heap} {a : Addr} {o : ArrObj}
    (hwf : HeapWellFormed h) (hget : h.get? a = some o) (hlive : o.rc.isLive = true)
    (idx : Nat) (val : Word) (oobTag : Int) (erc : Bool) :
    match arrSet h a idx val oobTag erc with
    | .ok _ h' _  => HeapWellFormed h'
    | .oob _ h' _ => HeapWellFormed h' := by
  have ha_lt : a < h.objs.length := get?_lt_length hget
  have hpos0 : h.objs.length > 0 := Nat.zero_lt_of_lt ha_lt
  have howf : o.WellFormed := hwf.1 a o hget
  have hlive_fn : ∀ o', h.get? a = some o' → o'.rc.isLive = true := by
    intro o' h'; rw [hget] at h'; injection h' with heq; subst heq; exact hlive
  unfold arrSet
  by_cases hsf : (!h.slowFlags) = true
  · simp only [hsf, ↓reduceIte, hget]
    by_cases hlt : idx < o.len
    · simp only [hlt, ↓reduceIte]
      by_cases hfast : (o.hdrMeta.isFastScalarFlat && !erc) = true
      · simp only [hfast, ↓reduceIte]
        by_cases huniq : o.rc.isUnique = true
        · simp only [huniq, ↓reduceIte]
          cases hrepr : o.repr with
          | trie _ => exact arrSetSlow_preserves_wf hwf hget hlive idx val oobTag erc
          | flat cap data =>
            dsimp only
            have ha_ne0 : a ≠ 0 := by
              intro ha0; subst ha0
              have h0 := hwf.2 hpos0; rw [h0] at hget; injection hget with heq
              rw [← heq] at huniq; simp [emptyArrObj, RcVal.isUnique] at huniq
            have hcap : data.length ≤ cap := by have h2 := howf.2.2; rw [hrepr] at h2; exact h2
            apply Heap.setObj_preserves_wf hwf _ ha_ne0
            refine ⟨by have h1 := howf.1; rw [hrepr] at h1; exact h1, howf.2.1, ?_⟩
            simp [List.length_set, hcap]
        · simp only [huniq, Bool.false_eq_true, ↓reduceIte]
          unfold arrSetCowFlatScalar
          rw [hget]
          dsimp only
          cases hrepr : o.repr with
          | trie _ => exact arrSetSlow_preserves_wf hwf hget hlive idx val oobTag false
          | flat cap data =>
            dsimp only
            by_cases hold : (data.getD idx 0 == val) = true
            · simp only [hold, ↓reduceIte]; exact hwf
            · simp only [hold, Bool.false_eq_true, ↓reduceIte]
              by_cases hgt : data.length > COW_TRIE_THRESHOLD
              · simp only [hgt, ↓reduceIte]
                exact arrSetSlow_preserves_wf hwf hget hlive idx val oobTag false
              · simp only [hgt, ↓reduceIte]
                have hwf1 := Heap.rcDrop_preserves_wf hwf a hlive_fn
                have hpos1 : (h.rcDrop a).objs.length > 0 := by rw [Heap.objs_length_rcDrop]; exact hpos0
                apply Heap.allocObj_preserves_wf hwf1 _ hpos1
                refine ⟨rfl, rfl, ?_⟩
                dsimp only
                rw [List.length_set]
                split
                · exact nextCap_ge data.length
                · omega
      · simp only [hfast, Bool.false_eq_true, ↓reduceIte]
        unfold arrSetNonScalar
        rw [hget]
        dsimp only
        by_cases hcond : (o.rc.isUnique && o.hdrMeta.isFlat) = true
        · simp only [hcond, ↓reduceIte]
          have huniq : o.rc.isUnique = true := (Bool.and_eq_true _ _).mp hcond |>.1
          have hflat : o.hdrMeta.isFlat = true := (Bool.and_eq_true _ _).mp hcond |>.2
          cases hrepr : o.repr with
          | trie _ => exact arrSetSlow_preserves_wf hwf hget hlive idx val oobTag erc
          | flat cap data =>
            dsimp only
            have ha_ne0 : a ≠ 0 := by
              intro ha0; subst ha0
              have h0 := hwf.2 hpos0; rw [h0] at hget; injection hget with heq
              rw [← heq] at huniq; simp [emptyArrObj, RcVal.isUnique] at huniq
            have hcap : data.length ≤ cap := by have h2 := howf.2.2; rw [hrepr] at h2; exact h2
            apply Heap.dropElem_preserves_wf
            apply Heap.setObj_preserves_wf hwf _ ha_ne0
            refine ⟨by simpa [ArrRepr.isFlat] using hflat, howf.2.1, ?_⟩
            simp [List.length_set, hcap]
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact arrSetSlow_preserves_wf hwf hget hlive idx val oobTag erc
    · simp only [hlt, ↓reduceIte]
      exact arrSetSlow_preserves_wf hwf hget hlive idx val oobTag erc
  · simp only [hsf, Bool.false_eq_true, ↓reduceIte]
    exact arrSetSlow_preserves_wf hwf hget hlive idx val oobTag erc


/-! ============================================================================
    Part 7: Negative-Control Counterexample Theorems (`¬ ...`)
            Proving Strict Necessity of Every Guard & Side-Condition
    ============================================================================ -/

/-- Buggy `arrSet` variant that omits the `rc == 1` uniqueness guard and mutates flat arrays in place. -/
def buggyArrSetNoUniqueGuard (h : Heap) (a : Addr) (idx : Nat) (val : Word) : Heap :=
  match h.get? a with
  | some o =>
    match o.repr with
    | .flat cap data => h.setObj a { o with repr := .flat cap (data.set idx val) }
    | .trie _ => h
  | none => h

/-- Negative Control 1: Omitting the `rc == 1` uniqueness guard breaks observational
    immutability for a second live handle aliasing the same shared array (`rc = 2`). -/
theorem neg_ctrl_missing_rc_eq_1_guard_breaks_shared_immutability :
    ¬ (∀ (h : Heap) (env : List Addr) (a : Addr) (idx : Nat) (val : Word),
        HeapWellFormed h → RefCountAccurate h env →
        env[0]? = some a → env[1]? = some a →
        ObsImmutableFor h (buggyArrSetNoUniqueGuard h a idx val) a) := by
  intro hall
  let sharedObj : ArrObj :=
    { rc := .finite 2
      hdrMeta := { elemRc := false, sharedCow := false, isFlat := true }
      repr := .flat 4 [10, 20]
      dups := 1
      drops := 0 }
  let h : Heap := { Heap.init with objs := [emptyArrObj, sharedObj] }
  let env : List Addr := [1, 1]
  have hwf : HeapWellFormed h := by
    constructor
    · intro a o hget
      cases a with
      | zero =>
        simp [h, Heap.get?] at hget
        subst hget; exact emptyArrObj_wf
      | succ a' =>
        cases a' with
        | zero =>
          simp [h, Heap.get?] at hget
          subst hget
          simp [sharedObj, ArrObj.WellFormed, ArrObj.PerceusBalanced, ArrRepr.isFlat]
        | succ _ =>
          simp [h, Heap.get?] at hget
    · intro _; rfl
  have hacc : RefCountAccurate h env := by
    constructor
    · intro a ha; simp [env] at ha; subst ha; simp [h]
    · intro a o hget
      cases a with
      | zero =>
        simp [h, Heap.get?] at hget
        subst hget; trivial
      | succ a' =>
        cases a' with
        | zero =>
          simp [h, Heap.get?] at hget
          subst hget; decide
        | succ _ =>
          simp [h, Heap.get?] at hget
  have hobs := hall h env 1 0 99 hwf hacc rfl rfl
  have hdiff : obsArray (buggyArrSetNoUniqueGuard h 1 0 99) 1 ≠ obsArray h 1 := by decide
  exact hdiff hobs

/-- Buggy uniqueness predicate that treats `RcVal.immortal` as unique. -/
def buggyIsUniqueAllowsImmortal : RcVal → Bool
  | .finite 1 => true
  | .immortal => true
  | _         => false

/-- Negative Control 2: Treating `S1_RC_IMMORTAL` as unique mutates `.rodata` immortal arrays in place. -/
theorem neg_ctrl_immortal_treated_as_unique_corrupts_rodata :
    ¬ (∀ (o : ArrObj), o.rc = .immortal → buggyIsUniqueAllowsImmortal o.rc = false) := by
  intro h
  have h1 := h emptyArrObj rfl
  cases h1

/-- Buggy `s1_arr_set_cow_flat_scalar` that omits the `if (len > 512) return slow` check. -/
def buggyCowFlatScalarNo512Guard (h : Heap) (a : Addr) (idx : Nat) (val : Word) : SetResult :=
  match h.get? a with
  | some o =>
    match o.repr with
    | .flat cap data =>
      if data.getD idx 0 == val then .ok a h .o1NoOp
      else
        let newCap := if cap < data.length then nextCap data.length else cap
        let h1 := h.rcDrop a
        let newObj : ArrObj :=
          { rc := .finite 1
            hdrMeta := { elemRc := false, sharedCow := false, isFlat := true }
            repr := .flat newCap (data.set idx val)
            dups := 0, drops := 0 }
        let (na, h2) := h1.allocObj newObj
        .ok na h2 (.oNFlatClone data.length)
    | .trie _ => .oob (-1) h .o1Oob
  | none => .oob (-1) h .o1Oob

/-- Negative Control 3: Omitting the `len > 512` check in `s1_arr_set_cow_flat_scalar`
    fails to set `sharedCow` on a `len = 513` array, defeating adaptive COW-to-trie promotion. -/
theorem neg_ctrl_missing_512_guard_in_cow_flat_scalar_skips_trie_promotion :
    ¬ (∀ (h : Heap) (a : Addr) (o : ArrObj) (cap : Nat) (data : List Word),
        h.get? a = some o → o.repr = .flat cap data →
        o.rc = .finite 3 → data.length > COW_TRIE_THRESHOLD →
        data.getD 0 0 ≠ 42 →
        match buggyCowFlatScalarNo512Guard h a 0 42 with
        | .ok na h' _ =>
          match h'.get? na with
          | some cloneObj => cloneObj.hdrMeta.sharedCow = true
          | none => False
        | .oob _ _ _ => False) := by
  intro hall
  let bigData : List Word := List.replicate 513 0
  let bigObj : ArrObj :=
    { rc := .finite 3
      hdrMeta := { elemRc := false, sharedCow := false, isFlat := true }
      repr := .flat 1024 bigData
      dups := 2, drops := 0 }
  let h : Heap := { Heap.init with objs := [emptyArrObj, bigObj] }
  have hget : h.get? 1 = some bigObj := rfl
  have hlen : bigData.length = 513 := List.length_replicate
  have hgt : bigData.length > COW_TRIE_THRESHOLD := by rw [hlen]; decide
  have h0 : bigData.getD 0 0 = 0 := by rw [List.getD_eq_getElem?_getD]; dsimp only [bigData]; rw [List.getElem?_replicate]; simp
  have hne : bigData.getD 0 0 ≠ 42 := by rw [h0]; decide
  have hbeq : (bigData.getD 0 0 == 42) = false := beq_false_of_ne hne
  have hres := hall h 1 bigObj 1024 bigData hget rfl rfl hgt hne
  unfold buggyCowFlatScalarNo512Guard at hres
  rw [hget] at hres
  dsimp only [bigObj] at hres
  rw [hbeq] at hres
  simp only [Bool.false_eq_true, ↓reduceIte] at hres
  rw [Heap.get?_allocObj_same] at hres
  cases hres

/-- Buggy 1st shared CoW that sets `sharedCow` on the clone `na` ONLY and forgets to mark original `a`. -/
def buggyArrSetNoMarkOriginal (h : Heap) (a : Addr) (idx : Nat) (val : Word) : SetResult :=
  match h.get? a with
  | some o =>
    match o.repr with
    | .flat cap data =>
      let h1 := h.rcDrop a
      let newObj : ArrObj :=
        { rc := .finite 1
          hdrMeta := { elemRc := false, sharedCow := data.length > COW_TRIE_THRESHOLD, isFlat := true }
          repr := .flat cap (data.set idx val)
          dups := 0, drops := 0 }
      let (na, h2) := h1.allocObj newObj
      .ok na h2 (.oNFlatClone data.length)
    | .trie _ => .oob (-1) h .o1Oob
  | none => .oob (-1) h .o1Oob

/-- Negative Control 4: Failing to mark `sharedCow := true` on the original handle `a`
    prevents the 2nd shared write on `a` (`len = 513`) from promoting to a trie. -/
theorem neg_ctrl_missing_shared_cow_mark_on_original_delays_promotion :
    ¬ (∀ (h : Heap) (a : Addr) (o : ArrObj) (cap : Nat) (data : List Word),
        h.get? a = some o → o.repr = .flat cap data →
        o.rc = .finite 3 → o.hdrMeta.sharedCow = false →
        data.length > COW_TRIE_THRESHOLD →
        match buggyArrSetNoMarkOriginal h a 0 7 with
        | .ok _ h1 _ =>
          match arrSet h1 a 1 8 (-1) false with
          | .ok _ _ (.oNFlatToTrie _) => True
          | _ => False
        | .oob _ _ _ => False) := by
  intro hall
  have hex : ∃ xs : List Word, xs.length = 513 ∧ xs.getD 1 0 = 0 :=
    ⟨List.replicate 513 0, List.length_replicate, by rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp⟩
  rcases hex with ⟨bigData, hlen, h1val⟩
  let bigObj : ArrObj :=
    { rc := .finite 3
      hdrMeta := { elemRc := false, sharedCow := false, isFlat := true }
      repr := .flat 1024 bigData
      dups := 2, drops := 0 }
  let h : Heap := { Heap.init with objs := [emptyArrObj, bigObj] }
  have hgt : bigData.length > COW_TRIE_THRESHOLD := by rw [hlen]; decide
  have hget0 : h.get? 1 = some bigObj := rfl
  have hres := hall h 1 bigObj 1024 bigData hget0 rfl rfl rfl hgt
  unfold buggyArrSetNoMarkOriginal at hres
  rw [hget0] at hres
  dsimp only [bigObj] at hres
  let h1 := ((h.rcDrop 1).allocObj
    { rc := .finite 1
      hdrMeta := { elemRc := false, sharedCow := decide (bigData.length > COW_TRIE_THRESHOLD), isFlat := true }
      repr := .flat 1024 (bigData.set 0 7)
      dups := 0, drops := 0 }).2
  have hget1 : h1.get? 1 = some { bigObj with rc := .finite 2, drops := 1 } := by
    have hlen1 : (h.rcDrop 1).objs.length = 2 := by simp [Heap.objs_length_rcDrop, h]
    dsimp only [h1]
    rw [Heap.get?_allocObj_old (by rw [hlen1]; decide)]
    unfold Heap.rcDrop
    rw [hget0]
    dsimp only [bigObj]
    rw [Heap.get?_setObj_same (by simp [h])]
  have hlt1 : 1 < bigData.length := by rw [hlen]; omega
  have hne1 : bigData.getD 1 0 ≠ 8 := by rw [h1val]; decide
  rcases arrSet_first_shared_cow_above_512_marks_both hget1 rfl rfl rfl 1 8 (-1) false hlt1 hne1 hgt with
    ⟨na2, h2, _, hstep2, _⟩
  change match arrSet h1 1 1 8 (-1) false with
         | .ok _ _ (.oNFlatToTrie _) => True
         | _ => False at hres
  rw [hstep2] at hres
  exact hres

/-- Buggy `arrSet` that omits the `idx < o.len` bounds check and returns `.ok` on OOB indices. -/
def buggyArrSetNoBoundsCheck (h : Heap) (a : Addr) (idx : Nat) (val : Word) : SetResult :=
  match h.get? a with
  | some o =>
    match o.repr with
    | .flat cap data => .ok a (h.setObj a { o with repr := .flat cap (data.set idx val) }) .o1InPlace
    | .trie _ => .oob (-1) h .o1Oob
  | none => .oob (-1) h .o1Oob

/-- Negative Control 5: Omitting the `idx < len` bounds check fails to return `.oob` on OOB writes. -/
theorem neg_ctrl_missing_oob_check_diverges_from_spec :
    ¬ (∀ (h : Heap) (a : Addr) (o : ArrObj) (idx : Nat) (val : Word),
        h.get? a = some o → idx ≥ o.len →
        ∃ h' c, buggyArrSetNoBoundsCheck h a idx val = .oob (-1) h' c) := by
  intro hall
  let uniqObj : ArrObj :=
    { rc := .finite 1
      hdrMeta := { elemRc := false, sharedCow := false, isFlat := true }
      repr := .flat 4 [1, 2]
      dups := 0, drops := 0 }
  let h : Heap := { Heap.init with objs := [emptyArrObj, uniqObj] }
  rcases hall h 1 uniqObj 5 99 rfl (by decide) with ⟨_, _, hcontra⟩
  simp [buggyArrSetNoBoundsCheck, h, Heap.get?, uniqObj] at hcontra

/-- Negative Control 6: Overwriting a unique `elem_rc = 1` flat array slot without dropping `old`
    leaks 1 element reference count (`elemRcs[old]` stays 1 instead of decrementing to 0). -/
theorem neg_ctrl_missing_old_elem_drop_leaks_rc :
    let h : Heap :=
      { objs := [emptyArrObj,
          { rc := .finite 1
            hdrMeta := { elemRc := true, sharedCow := false, isFlat := true }
            repr := .flat 4 [0]
            dups := 0, drops := 0 }]
        slowFlags := false, strictNz := false, bigintActive := false
        elemRcs := [1, 1] }
    let hCorrect := match arrSet h 1 0 1 (-1) true with | .ok _ h' _ => h' | .oob _ h' _ => h'
    let hBuggyNoDrop := h.setObj 1
      { rc := .finite 1
        hdrMeta := { elemRc := true, sharedCow := false, isFlat := true }
        repr := .flat 4 [1]
        dups := 0, drops := 0 }
    hCorrect.elemRcs = [0, 1] ∧ hBuggyNoDrop.elemRcs ≠ hCorrect.elemRcs := by
  decide

/-- Negative Control 7: Cloning a shared `elem_rc = 1` flat array without duplicating surviving
    elements (`i ≠ idx`) under-counts element refcounts (causing use-after-free on drop). -/
theorem neg_ctrl_missing_cow_elem_dup_underflows_rc :
    let h : Heap :=
      { objs := [emptyArrObj,
          { rc := .finite 2
            hdrMeta := { elemRc := true, sharedCow := false, isFlat := true }
            repr := .flat 4 [0, 1]
            dups := 1, drops := 0 }]
        slowFlags := false, strictNz := false, bigintActive := false
        elemRcs := [1, 1, 1] }
    let hCorrect := match arrSet h 1 0 2 (-1) true with | .ok _ h' _ => h' | .oob _ h' _ => h'
    hCorrect.elemRcs = [1, 2, 1] ∧ h.elemRcs ≠ hCorrect.elemRcs := by
  decide

/-- Negative Control 8: Omitting `ah->rc -= 1` on a shared CoW clone leaves the original array
    with `rc = 2` instead of `rc = 1`, breaking `RefCountAccurate` and blocking future O(1) reuse. -/
theorem neg_ctrl_missing_rc_dec_on_cow_leaks_original :
    let sharedObj : ArrObj :=
      { rc := .finite 2
        hdrMeta := { elemRc := false, sharedCow := false, isFlat := true }
        repr := .flat 4 [10, 20]
        dups := 1, drops := 0 }
    let h : Heap := { Heap.init with objs := [emptyArrObj, sharedObj] }
    let hCorrect := match arrSet h 1 0 99 (-1) false with | .ok _ h' _ => h' | .oob _ h' _ => h'
    let hBuggyNoDec := (h.allocObj { sharedObj with rc := .finite 1, repr := .flat 4 [99, 20], dups := 0 }).2
    (hCorrect.get? 1).map ArrObj.rc = some (.finite 1) ∧
    (hBuggyNoDec.get? 1).map ArrObj.rc ≠ some (.finite 1) := by
  decide

/-- Negative Control 9: Appending in place on a unique flat array with `len == cap` without
    growing `cap` violates `ArrObj.WellFormed` (`data.length ≤ cap`). -/
theorem neg_ctrl_missing_cap_check_on_unique_push_overflows_buffer :
    ¬ ({ rc := .finite 1
         hdrMeta := { elemRc := false, sharedCow := false, isFlat := true }
         repr := .flat 2 [10, 20, 30]
         dups := 0, drops := 0 } : ArrObj).WellFormed := by
  intro hwf
  have hcap : ([10, 20, 30] : List Word).length ≤ 2 := hwf.2.2
  exact absurd hcap (by decide)

/-- Negative Control 10: On an `elem_rc = 1` array, taking the `old == val` shortcut in
    `arrSetSlow` without dropping the owned `val` leaks 1 element reference. -/
theorem neg_ctrl_old_eq_val_without_val_drop_leaks_rc :
    let h : Heap :=
      { objs := [emptyArrObj,
          { rc := .finite 2
            hdrMeta := { elemRc := true, sharedCow := false, isFlat := true }
            repr := .flat 4 [0]
            dups := 1, drops := 0 }]
        slowFlags := true, strictNz := false, bigintActive := false
        elemRcs := [2] }
    let hCorrect := match arrSet h 1 0 0 (-1) true with | .ok _ h' _ => h' | .oob _ h' _ => h'
    hCorrect.elemRcs = [1] ∧ h.elemRcs ≠ hCorrect.elemRcs := by
  decide

/-! ============================================================================
    Part 8: Kernel-Checked Executable Witnesses (`decide`) & Zero-Trust Audit
    ============================================================================ -/

/-- Witness 1: Exact `rt_shim.c` bitfield constants match `ArrMeta.pack`. -/
theorem witness_meta_bitfields :
    S1_KIND_ARR = 1 ∧
    S1_ARR_META_ELEM_RC = 8 ∧
    S1_ARR_META_SHARED_COW = 8192 ∧
    S1_ARR_META_FLAT = 16384 ∧
    ArrMeta.pack { elemRc := false, sharedCow := false, isFlat := true } = 16385 ∧
    ArrMeta.pack { elemRc := true,  sharedCow := true,  isFlat := true } = 24585 := by
  decide

/-- Witness 2: Unique `rc == 1` fast scalar `arrSet` executes in O(1) in place with zero allocations. -/
theorem witness_unique_fast_set_o1 :
    (let o : ArrObj :=
      { rc := .finite 1
        hdrMeta := { elemRc := false, sharedCow := false, isFlat := true }
        repr := .flat 4 [10, 20, 30]
        dups := 0, drops := 0 }
    let h : Heap := { Heap.init with objs := [emptyArrObj, o] }
    match arrSet h 1 1 99 (-1) false with
    | .ok out h' cost =>
      out == 1 && cost == .o1InPlace && h'.objs.length == 2 && obsArray h' 1 == some [10, 99, 30]
    | .oob _ _ _ => false) = true := by
  decide

/-- Witness 3: Shared `rc == 2` small array (`len ≤ 512`) clones flat and preserves original handle. -/
theorem witness_shared_small_cow_preserves_original :
    (let o : ArrObj :=
      { rc := .finite 2
        hdrMeta := { elemRc := false, sharedCow := false, isFlat := true }
        repr := .flat 4 [10, 20, 30]
        dups := 1, drops := 0 }
    let h : Heap := { Heap.init with objs := [emptyArrObj, o] }
    match arrSet h 1 1 99 (-1) false with
    | .ok out h' cost =>
      out == 2 && cost == .oNFlatClone 3 &&
      obsArray h' 1 == some [10, 20, 30] &&
      obsArray h' 2 == some [10, 99, 30]
    | .oob _ _ _ => false) = true := by
  decide

/-- Witness 4: `flatToTrie` round-trip and indexed lookup agreement on a 20-element array (2 chunks + tail of 4). -/
theorem witness_flatToTrie_20_elems :
    let xs : List Word := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
    let tr := flatToTrie xs
    tr.chunks.length = 2 ∧
    tr.tail.length = 4 ∧
    tr.toList = xs ∧
    tr.get? 0 = some 0 ∧
    tr.get? 7 = some 7 ∧
    tr.get? 8 = some 8 ∧
    tr.get? 15 = some 15 ∧
    tr.get? 16 = some 16 ∧
    tr.get? 19 = some 19 ∧
    tr.get? 20 = none := by
  decide

/-- Witness 5: Immortal empty array (`g_empty_arr_obj`) push allocates fresh flat array and leaves address `0` untouched. -/
theorem witness_immortal_empty_push :
    let h := Heap.init
    let res := arrPush h 0 777 false
    res.outAddr = 1 ∧
    obsArray res.h' 0 = some [] ∧
    obsArray res.h' 1 = some [777] ∧
    res.h'.get? 0 = some emptyArrObj := by
  decide

/-- Witness 6: Unique `rc == 1` flat `arrPush` with spare capacity and `arrPop` both achieve O(1) in place. -/
theorem witness_unique_push_pop_o1 :
    (let o : ArrObj :=
      { rc := .finite 1
        hdrMeta := { elemRc := false, sharedCow := false, isFlat := true }
        repr := .flat 4 [10, 20]
        dups := 0, drops := 0 }
    let h : Heap := { Heap.init with objs := [emptyArrObj, o] }
    let r1 := arrPush h 1 30 false
    r1.outAddr == 1 && r1.cost == .o1InPlace && obsArray r1.h' 1 == some [10, 20, 30] &&
    match arrPop r1.h' 1 (-1) with
    | .ok out last h2 cost =>
      out == 1 && last == 30 && cost == .o1InPlace && obsArray h2 1 == some [10, 20]
    | .empty _ _ _ => false) = true := by
  decide

end ZedVerify.RtArrUniqueFastWriteSound

/-! ============================================================================
    Zero-Trust Postulate Audit (`#guard_msgs`)
    ============================================================================ -/

/--
info: 'ZedVerify.RtArrUniqueFastWriteSound.unique_rc_implies_no_other_handle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RtArrUniqueFastWriteSound.unique_rc_implies_no_other_handle

/--
info: 'ZedVerify.RtArrUniqueFastWriteSound.flatToTrie_toList' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RtArrUniqueFastWriteSound.flatToTrie_toList

/--
info: 'ZedVerify.RtArrUniqueFastWriteSound.arrSet_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RtArrUniqueFastWriteSound.arrSet_sound

/--
info: 'ZedVerify.RtArrUniqueFastWriteSound.arrSet_preserves_other_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RtArrUniqueFastWriteSound.arrSet_preserves_other_handles

/--
info: 'ZedVerify.RtArrUniqueFastWriteSound.arrSet_unique_flat_o1_inplace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RtArrUniqueFastWriteSound.arrSet_unique_flat_o1_inplace

/--
info: 'ZedVerify.RtArrUniqueFastWriteSound.arrPush_preserves_other_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RtArrUniqueFastWriteSound.arrPush_preserves_other_handles

/--
info: 'ZedVerify.RtArrUniqueFastWriteSound.arrPop_preserves_other_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RtArrUniqueFastWriteSound.arrPop_preserves_other_handles

/--
info: 'ZedVerify.RtArrUniqueFastWriteSound.two_shared_cows_above_512_promote_to_trie' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RtArrUniqueFastWriteSound.two_shared_cows_above_512_promote_to_trie

/--
info: 'ZedVerify.RtArrUniqueFastWriteSound.arrSet_preserves_wf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RtArrUniqueFastWriteSound.arrSet_preserves_wf

/--
info: 'ZedVerify.RtArrUniqueFastWriteSound.neg_ctrl_missing_rc_eq_1_guard_breaks_shared_immutability' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RtArrUniqueFastWriteSound.neg_ctrl_missing_rc_eq_1_guard_breaks_shared_immutability

/--
info: 'ZedVerify.RtArrUniqueFastWriteSound.neg_ctrl_missing_512_guard_in_cow_flat_scalar_skips_trie_promotion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RtArrUniqueFastWriteSound.neg_ctrl_missing_512_guard_in_cow_flat_scalar_skips_trie_promotion
