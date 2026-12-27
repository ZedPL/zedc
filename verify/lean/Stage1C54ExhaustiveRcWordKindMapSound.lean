/-
  Wave 65 — Stage 1 `CLAUDE_AUDIT C54`: Exhaustive Total `s1_type_word_is_rc`
  Covering `#zset` and `#iset` (Zero `_ -> false` Catch-All Drops) for
  `Map` / `Set` / `Array` Constructor RC Flag Soundness
  (`verify/lean/Stage1C54ExhaustiveRcWordKindMapSound.lean`).

  Aligned with the Stage 1 compiler modules:
    - `zed/selfhost/stage1_driver/s1_types.zed` (`S1Type` with `#iset`, `#zset`)
    - `zed/selfhost/stage1_driver/rc_meta.zed` (`s1_type_word_is_rc`)
    - `zed/selfhost/stage1_driver/lower_agg.zed` (`s1_arr_from_words_rc`, `erc`)
    - `zed/selfhost/stage1_driver/lower_display.zed` (`Map`/`Set` key/val RC flags; kvr lives in lower_rt_s53.zed)
    - `zed/selfhost/stage1_driver/lower_rt_s53.zed` (`s1_map_set_rc`, `Set.insert`)
    - `zed/selfhost/stage1_driver/lower_box_tuple.zed` (`coerce_map_vals_ir`)

  Pure Lean 4.36 core (`Init` only — zero Mathlib, zero proof holes, zero
  postulates, zero escape hatches, zero warnings under
  `lean --trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.Stage1C54ExhaustiveRcWordKindMapSound

/-! ## 1. Stage 1 Type Universe (`S1Type`) & Ground Boxed-Word Representation -/

/-- Struct layout metadata mirroring `StructLayout` in `rc_meta.zed`. -/
structure StructLayout where
  scalarized : Bool
  fieldCount : Nat
  deriving DecidableEq, Repr

/-- Ground-truth 64-bit boxed word representation of a Stage 1 value. -/
inductive WordRep where
  | rawScalar
  | rcHeapPtr
  deriving DecidableEq, Repr

/-- All 23 Stage 1 `S1Type` variants from `s1_types.zed` (with `#iset`, `#zset`). -/
inductive S1Type where
  | tInt | tF64 | tRat | tBool | tStr | tBytes | tUnit | tMainArgs
  | tStruct (id : Nat)
  | tRecord (fieldCount : Nat)
  | tTuple (arity : Nat)
  | tArray (elem : S1Type)
  | tMap (key val : S1Type)
  | tSet (elem : S1Type)
  | tISet | tZSet
  | tFn (arity : Nat)
  | tAtom (tag : Nat)
  | tAtomVal (tag : Nat)
  | tUnion (members : Nat)
  | tAlias (resolved : S1Type)
  | tVoid | tAny
  deriving DecidableEq, Repr

/-- Module environment providing struct layout lookup. -/
structure ModEnv where
  structLayout : Nat → Option StructLayout

/-- Ground-truth struct word representation matching `rc_meta.zed:175-183`. -/
def structWordRep (env : ModEnv) (sid : Nat) : WordRep :=
  match env.structLayout sid with
  | none => .rcHeapPtr
  | some sl => if sl.scalarized && sl.fieldCount != 2 then .rawScalar else .rcHeapPtr

/-- Exhaustive ground-truth 64-bit boxed word representation (zero wildcards). -/
def groundWordRep (env : ModEnv) : S1Type → WordRep
  | .tInt => .rawScalar
  | .tF64 => .rawScalar
  | .tRat => .rcHeapPtr
  | .tBool => .rawScalar
  | .tStr => .rcHeapPtr
  | .tBytes => .rcHeapPtr
  | .tUnit => .rawScalar
  | .tMainArgs => .rcHeapPtr
  | .tStruct sid => structWordRep env sid
  | .tRecord _ => .rcHeapPtr
  | .tTuple n => if n > 0 then .rcHeapPtr else .rawScalar
  | .tArray _ => .rcHeapPtr
  | .tMap _ _ => .rcHeapPtr
  | .tSet _ => .rcHeapPtr
  | .tISet => .rcHeapPtr
  | .tZSet => .rcHeapPtr
  | .tFn _ => .rcHeapPtr
  | .tAtom _ => .rcHeapPtr
  | .tAtomVal _ => .rcHeapPtr
  | .tUnion _ => .rcHeapPtr
  | .tAlias inner => groundWordRep env inner
  | .tVoid => .rawScalar
  | .tAny => .rawScalar

/-! ## 2. Total Exhaustive `s1TypeWordIsRc` (Zero `_ -> false` Catch-All) -/

/-- Total exhaustive `s1_type_word_is_rc` covering every `S1Type` constructor
    explicitly (including `#iset` and `#zset`) with ZERO `_ => false` wildcard. -/
def s1TypeWordIsRc (env : ModEnv) : S1Type → Bool
  | .tInt => false
  | .tF64 => false
  | .tRat => true
  | .tBool => false
  | .tStr => true
  | .tBytes => true
  | .tUnit => false
  | .tMainArgs => true
  | .tStruct sid =>
    match env.structLayout sid with
    | none => true
    | some sl => if sl.scalarized then sl.fieldCount == 2 else true
  | .tRecord _ => true
  | .tTuple n => decide (n > 0)
  | .tArray _ => true
  | .tMap _ _ => true
  | .tSet _ => true
  | .tISet => true
  | .tZSet => true
  | .tFn _ => true
  | .tAtom _ => true
  | .tAtomVal _ => true
  | .tUnion _ => true
  | .tAlias inner => s1TypeWordIsRc env inner
  | .tVoid => false
  | .tAny => false

/-- Exact soundness & completeness of `s1TypeWordIsRc` against `groundWordRep`. -/
theorem s1TypeWordIsRc_iff_groundHeapPtr (env : ModEnv) (ty : S1Type) :
    s1TypeWordIsRc env ty = true ↔ groundWordRep env ty = .rcHeapPtr := by
  induction ty with
  | tStruct sid =>
    simp only [s1TypeWordIsRc, groundWordRep, structWordRep]
    cases h : env.structLayout sid with
    | none => simp
    | some sl =>
      cases sl with
      | mk sc fc =>
        cases sc <;> simp [bne]
  | tTuple n =>
    simp only [s1TypeWordIsRc, groundWordRep]
    by_cases hn : n > 0 <;> simp [hn]
  | tAlias inner ih =>
    simpa [s1TypeWordIsRc, groundWordRep] using ih
  | _ => simp [s1TypeWordIsRc, groundWordRep]

theorem s1TypeWordIsRc_false_iff_rawScalar (env : ModEnv) (ty : S1Type) :
    s1TypeWordIsRc env ty = false ↔ groundWordRep env ty = .rawScalar := by
  have h := s1TypeWordIsRc_iff_groundHeapPtr env ty
  cases hr : groundWordRep env ty <;> cases hb : s1TypeWordIsRc env ty <;> simp_all

theorem s1TypeWordIsRc_zset (env : ModEnv) : s1TypeWordIsRc env .tZSet = true := rfl

theorem s1TypeWordIsRc_iset (env : ModEnv) : s1TypeWordIsRc env .tISet = true := rfl

theorem s1TypeWordIsRc_containers (env : ModEnv) (k v : S1Type) :
    s1TypeWordIsRc env (.tArray k) = true ∧
    s1TypeWordIsRc env (.tSet k) = true ∧
    s1TypeWordIsRc env (.tMap k v) = true := ⟨rfl, rfl, rfl⟩

/-! ## 3. Constructor RC Flag Encoding (`erc` / `kvr`) for Array, Set, Map -/

/-- Parameterized RC classification policy (`s1TypeWordIsRc` vs buggy controls). -/
abbrev RcPolicy := ModEnv → S1Type → Bool

/-- Array constructor `erc` flag (`s1_arr_from_words_rc` / `s1_arr_push_rc`). -/
def arrErcFlag (pol : RcPolicy) (env : ModEnv) (ety : S1Type) : Nat :=
  if pol env ety then 1 else 0

/-- Set constructor `kvr` flag (`s1_map_set_rc` with key RC in bit 0). -/
def setKvrFlag (pol : RcPolicy) (env : ModEnv) (ety : S1Type) : Nat :=
  if pol env ety then 1 else 0

/-- Map constructor `kvr` flag (`krc + 2 * vrc`: key RC in bit 0, val RC in bit 1). -/
def mapKvrFlag (pol : RcPolicy) (env : ModEnv) (kty vty : S1Type) : Nat :=
  (if pol env kty then 1 else 0) + (if pol env vty then 2 else 0)

def bit0 (n : Nat) : Bool := n % 2 == 1
def bit1 (n : Nat) : Bool := (n / 2) % 2 == 1

theorem arrErcFlag_bit0 (pol : RcPolicy) (env : ModEnv) (ety : S1Type) :
    bit0 (arrErcFlag pol env ety) = pol env ety := by
  unfold arrErcFlag; cases pol env ety <;> rfl

theorem setKvrFlag_bit0 (pol : RcPolicy) (env : ModEnv) (ety : S1Type) :
    bit0 (setKvrFlag pol env ety) = pol env ety := by
  unfold setKvrFlag; cases pol env ety <;> rfl

theorem mapKvrFlag_bit0 (pol : RcPolicy) (env : ModEnv) (kty vty : S1Type) :
    bit0 (mapKvrFlag pol env kty vty) = pol env kty := by
  unfold mapKvrFlag; cases pol env kty <;> cases pol env vty <;> rfl

theorem mapKvrFlag_bit1 (pol : RcPolicy) (env : ModEnv) (kty vty : S1Type) :
    bit1 (mapKvrFlag pol env kty vty) = pol env vty := by
  unfold mapKvrFlag; cases pol env kty <;> cases pol env vty <;> rfl

/-! ## 4. Perceus RC Word Lifecycle Semantics (Retain, Caller Drop, Read, Teardown) -/

/-- Runtime 64-bit word: either a raw scalar or an RC heap allocation handle. -/
inductive WordVal where
  | scalar (bits : Nat)
  | heapPtr (rc : Nat) (everFreed : Bool)
  deriving DecidableEq, Repr

/-- Execution state for a single boxed word slot tracked through container ops. -/
structure SlotState where
  word : WordVal
  uafCount : Nat
  scalarRcErr : Nat
  deriving DecidableEq, Repr

/-- Well-typed live slot: heap-RC types hold a live (`rc = 1`, unfreed) `heapPtr`;
    raw scalar types hold a `scalar` word. -/
def LiveWellTyped (env : ModEnv) (ty : S1Type) (s : SlotState) : Prop :=
  s.uafCount = 0 ∧ s.scalarRcErr = 0 ∧
  match groundWordRep env ty with
  | .rcHeapPtr => s.word = .heapPtr 1 false
  | .rawScalar => ∃ n, s.word = .scalar n

/-- Runtime `s1_rc_dup` gated by constructor flag `rcFlag`. -/
def rcDup (rcFlag : Bool) (s : SlotState) : SlotState :=
  if !rcFlag then s
  else match s.word with
  | .scalar _ => { s with scalarRcErr := s.scalarRcErr + 1 }
  | .heapPtr rc freed =>
    if rc == 0 || freed then { s with uafCount := s.uafCount + 1 }
    else { s with word := .heapPtr (rc + 1) false }

/-- Runtime `s1_rc_drop` gated by `rcFlag`. -/
def rcDrop (rcFlag : Bool) (s : SlotState) : SlotState :=
  if !rcFlag then s
  else match s.word with
  | .scalar _ => { s with scalarRcErr := s.scalarRcErr + 1 }
  | .heapPtr rc freed =>
    if rc == 0 || freed then { s with uafCount := s.uafCount + 1 }
    else
      let rc' := rc - 1
      { s with word := .heapPtr rc' (rc' == 0) }

/-- Container read/dereference of a stored word (checks UAF on heap pointers). -/
def readSlot (s : SlotState) : SlotState :=
  match s.word with
  | .scalar _ => s
  | .heapPtr rc freed =>
    if rc == 0 || freed then { s with uafCount := s.uafCount + 1 } else s

/-- Shared-ownership lifecycle:
    1. Container constructor retains word via `rcDup ctorFlag`.
    2. Caller drops its own reference via `rcDrop groundIsRc`.
    3. Container reads/uses the stored word via `readSlot`.
    4. Container teardown drops its reference via `rcDrop ctorFlag`. -/
def runSharedLifecycle (env : ModEnv) (ty : S1Type) (ctorFlag : Bool)
    (s0 : SlotState) : SlotState :=
  let groundIsRc := match groundWordRep env ty with | .rcHeapPtr => true | .rawScalar => false
  let s1 := rcDup ctorFlag s0
  let s2 := rcDrop groundIsRc s1
  let s3 := readSlot s2
  rcDrop ctorFlag s3

/-- Owned-transfer lifecycle: container receives a freshly owned (`rc = 1`) word
    directly and later frees it on teardown via `rcDrop ctorFlag`. -/
def runOwnedTeardown (ctorFlag : Bool) (s0 : SlotState) : SlotState :=
  rcDrop ctorFlag s0

/-- Post-teardown safety invariant: zero UAF, zero scalar-RC errors, and zero
    leaked heap RC (`rc = 0` for heap types). -/
def CleanPostTeardown (env : ModEnv) (ty : S1Type) (s : SlotState) : Prop :=
  s.uafCount = 0 ∧ s.scalarRcErr = 0 ∧
  match groundWordRep env ty with
  | .rcHeapPtr => s.word = .heapPtr 0 true
  | .rawScalar => ∃ n, s.word = .scalar n

/-! ## 5. Universal Soundness Theorems (All Types, All Containers) -/

/-- Single-slot shared-ownership lifecycle is UAF-free, leak-free, and scalar-safe
    whenever `ctorFlag = s1TypeWordIsRc env ty`. -/
theorem sharedLifecycle_sound (env : ModEnv) (ty : S1Type) (s0 : SlotState)
    (hwt : LiveWellTyped env ty s0) :
    CleanPostTeardown env ty (runSharedLifecycle env ty (s1TypeWordIsRc env ty) s0) := by
  rcases hwt with ⟨huaf, hsc, hrep⟩
  cases hr : groundWordRep env ty with
  | rcHeapPtr =>
    have hrc : s1TypeWordIsRc env ty = true := (s1TypeWordIsRc_iff_groundHeapPtr env ty).2 hr
    rw [hr] at hrep
    simp [CleanPostTeardown, runSharedLifecycle, hr, hrc, hrep, huaf, hsc,
      rcDup, rcDrop, readSlot]
  | rawScalar =>
    have hrc : s1TypeWordIsRc env ty = false :=
      (s1TypeWordIsRc_false_iff_rawScalar env ty).2 hr
    rw [hr] at hrep
    rcases hrep with ⟨n, hw⟩
    simp [CleanPostTeardown, runSharedLifecycle, hr, hrc, hw, huaf, hsc,
      rcDup, rcDrop, readSlot]

/-- Single-slot owned-transfer teardown is leak-free, UAF-free, and scalar-safe
    whenever `ctorFlag = s1TypeWordIsRc env ty`. -/
theorem ownedTeardown_sound (env : ModEnv) (ty : S1Type) (s0 : SlotState)
    (hwt : LiveWellTyped env ty s0) :
    CleanPostTeardown env ty (runOwnedTeardown (s1TypeWordIsRc env ty) s0) := by
  rcases hwt with ⟨huaf, hsc, hrep⟩
  cases hr : groundWordRep env ty with
  | rcHeapPtr =>
    have hrc : s1TypeWordIsRc env ty = true := (s1TypeWordIsRc_iff_groundHeapPtr env ty).2 hr
    rw [hr] at hrep
    simp [CleanPostTeardown, runOwnedTeardown, hr, hrc, hrep, huaf, hsc, rcDrop]
  | rawScalar =>
    have hrc : s1TypeWordIsRc env ty = false :=
      (s1TypeWordIsRc_false_iff_rawScalar env ty).2 hr
    rw [hr] at hrep
    rcases hrep with ⟨n, hw⟩
    simp [CleanPostTeardown, runOwnedTeardown, hr, hrc, hw, huaf, hsc, rcDrop]

/-- Array constructor (`erc` bit 0) soundness across an entire element list. -/
theorem arrayCtor_all_sound (env : ModEnv) (ety : S1Type) (elems : List SlotState)
    (hwt : ∀ s ∈ elems, LiveWellTyped env ety s) :
    let erc := arrErcFlag s1TypeWordIsRc env ety
    ∀ s ∈ elems,
      CleanPostTeardown env ety (runSharedLifecycle env ety (bit0 erc) s) ∧
      CleanPostTeardown env ety (runOwnedTeardown (bit0 erc) s) := by
  intro erc s hs
  rw [arrErcFlag_bit0 s1TypeWordIsRc env ety]
  exact ⟨sharedLifecycle_sound env ety s (hwt s hs),
         ownedTeardown_sound env ety s (hwt s hs)⟩

/-- Set constructor (`kvr` bit 0) soundness across an entire key list. -/
theorem setCtor_all_sound (env : ModEnv) (ety : S1Type) (keys : List SlotState)
    (hwt : ∀ s ∈ keys, LiveWellTyped env ety s) :
    let kvr := setKvrFlag s1TypeWordIsRc env ety
    ∀ s ∈ keys,
      CleanPostTeardown env ety (runSharedLifecycle env ety (bit0 kvr) s) ∧
      CleanPostTeardown env ety (runOwnedTeardown (bit0 kvr) s) := by
  intro kvr s hs
  rw [setKvrFlag_bit0 s1TypeWordIsRc env ety]
  exact ⟨sharedLifecycle_sound env ety s (hwt s hs),
         ownedTeardown_sound env ety s (hwt s hs)⟩

/-- Map constructor (`kvr = krc + 2*vrc`) soundness across all `(key, val)` pairs,
    including `Map(#iset, #zset)` and `Map(#zset, #iset)`. -/
theorem mapCtor_all_sound (env : ModEnv) (kty vty : S1Type)
    (entries : List (SlotState × SlotState))
    (hwt : ∀ kv ∈ entries, LiveWellTyped env kty kv.1 ∧ LiveWellTyped env vty kv.2) :
    let kvr := mapKvrFlag s1TypeWordIsRc env kty vty
    ∀ kv ∈ entries,
      CleanPostTeardown env kty (runSharedLifecycle env kty (bit0 kvr) kv.1) ∧
      CleanPostTeardown env vty (runSharedLifecycle env vty (bit1 kvr) kv.2) ∧
      CleanPostTeardown env kty (runOwnedTeardown (bit0 kvr) kv.1) ∧
      CleanPostTeardown env vty (runOwnedTeardown (bit1 kvr) kv.2) := by
  intro kvr kv hkv
  have ⟨h1, h2⟩ := hwt kv hkv
  rw [mapKvrFlag_bit0 s1TypeWordIsRc env kty vty,
      mapKvrFlag_bit1 s1TypeWordIsRc env kty vty]
  exact ⟨sharedLifecycle_sound env kty kv.1 h1,
         sharedLifecycle_sound env vty kv.2 h2,
         ownedTeardown_sound env kty kv.1 h1,
         ownedTeardown_sound env vty kv.2 h2⟩

/-- Master C54 Soundness Theorem uniting exhaustiveness, `#zset`/`#iset` coverage,
    `kvr` flag exactness, and UAF/leak/scalar-corruption absence across all containers. -/
theorem c54_master_soundness (env : ModEnv) :
    (∀ ty, s1TypeWordIsRc env ty = true ↔ groundWordRep env ty = .rcHeapPtr) ∧
    s1TypeWordIsRc env .tZSet = true ∧
    s1TypeWordIsRc env .tISet = true ∧
    mapKvrFlag s1TypeWordIsRc env .tISet .tZSet = 3 ∧
    (∀ ty s, LiveWellTyped env ty s →
      CleanPostTeardown env ty (runSharedLifecycle env ty (s1TypeWordIsRc env ty) s) ∧
      CleanPostTeardown env ty (runOwnedTeardown (s1TypeWordIsRc env ty) s)) :=
  ⟨s1TypeWordIsRc_iff_groundHeapPtr env,
   rfl, rfl, rfl,
   fun ty s hwt => ⟨sharedLifecycle_sound env ty s hwt, ownedTeardown_sound env ty s hwt⟩⟩

/-! ## 6. Concrete Executable Negative Controls & Refutation Theorems -/

def emptyEnv : ModEnv := { structLayout := fun _ => none }
def liveHeapSlot : SlotState := { word := .heapPtr 1 false, uafCount := 0, scalarRcErr := 0 }
def liveScalarSlot : SlotState := { word := .scalar 42, uafCount := 0, scalarRcErr := 0 }

/-- Pre-C54 buggy policy: omits `#iset` and `#zset`, falling into `_ => false`. -/
def buggyCatchAllFalse (env : ModEnv) : S1Type → Bool
  | .tZSet => false
  | .tISet => false
  | ty => s1TypeWordIsRc env ty

/-- Naive over-broad policy: `_ => true` misclassifies scalars as RC pointers. -/
def buggyCatchAllTrue (_env : ModEnv) : S1Type → Bool
  | _ => true

/-- CE1: `[#zset]` array constructor with `_ -> false` causes UAF (`uafCount = 1`). -/
theorem ce1_zset_array_uaf_refutation :
    let bugRes := runSharedLifecycle emptyEnv .tZSet
      (bit0 (arrErcFlag buggyCatchAllFalse emptyEnv .tZSet)) liveHeapSlot
    let fixRes := runSharedLifecycle emptyEnv .tZSet
      (bit0 (arrErcFlag s1TypeWordIsRc emptyEnv .tZSet)) liveHeapSlot
    bugRes.uafCount = 1 ∧ fixRes.uafCount = 0 ∧ fixRes.word = .heapPtr 0 true := by
  decide

/-- CE2: `Set(#iset)` constructor with `_ -> false` causes UAF (`uafCount = 1`). -/
theorem ce2_iset_set_uaf_refutation :
    let bugRes := runSharedLifecycle emptyEnv .tISet
      (bit0 (setKvrFlag buggyCatchAllFalse emptyEnv .tISet)) liveHeapSlot
    let fixRes := runSharedLifecycle emptyEnv .tISet
      (bit0 (setKvrFlag s1TypeWordIsRc emptyEnv .tISet)) liveHeapSlot
    bugRes.uafCount = 1 ∧ fixRes.uafCount = 0 ∧ fixRes.word = .heapPtr 0 true := by
  decide

/-- CE3: `Map(#iset, #zset)` with `_ -> false` emits `kvr = 0` and triggers UAF on
    BOTH key and value, whereas total `s1TypeWordIsRc` emits `kvr = 3` and 0 UAF. -/
theorem ce3_map_iset_zset_dual_uaf_refutation :
    let bugKvr := mapKvrFlag buggyCatchAllFalse emptyEnv .tISet .tZSet
    let fixKvr := mapKvrFlag s1TypeWordIsRc emptyEnv .tISet .tZSet
    let bugK := runSharedLifecycle emptyEnv .tISet (bit0 bugKvr) liveHeapSlot
    let bugV := runSharedLifecycle emptyEnv .tZSet (bit1 bugKvr) liveHeapSlot
    let fixK := runSharedLifecycle emptyEnv .tISet (bit0 fixKvr) liveHeapSlot
    let fixV := runSharedLifecycle emptyEnv .tZSet (bit1 fixKvr) liveHeapSlot
    bugKvr = 0 ∧ bugK.uafCount = 1 ∧ bugV.uafCount = 1 ∧
    fixKvr = 3 ∧ fixK.uafCount = 0 ∧ fixV.uafCount = 0 := by
  decide

/-- CE4: Owned-transfer `#zset` in `Array`/`Map` under `_ -> false` leaks (`rc = 1`). -/
theorem ce4_zset_owned_teardown_leak_refutation :
    let bugRes := runOwnedTeardown
      (bit0 (arrErcFlag buggyCatchAllFalse emptyEnv .tZSet)) liveHeapSlot
    let fixRes := runOwnedTeardown
      (bit0 (arrErcFlag s1TypeWordIsRc emptyEnv .tZSet)) liveHeapSlot
    bugRes.word = .heapPtr 1 false ∧ fixRes.word = .heapPtr 0 true := by
  decide

/-- CE5: Owned-transfer `#iset` in `Set`/`Map` under `_ -> false` leaks (`rc = 1`). -/
theorem ce5_iset_owned_teardown_leak_refutation :
    let bugRes := runOwnedTeardown
      (bit0 (setKvrFlag buggyCatchAllFalse emptyEnv .tISet)) liveHeapSlot
    let fixRes := runOwnedTeardown
      (bit0 (setKvrFlag s1TypeWordIsRc emptyEnv .tISet)) liveHeapSlot
    bugRes.word = .heapPtr 1 false ∧ fixRes.word = .heapPtr 0 true := by
  decide

/-- CE6: Naive `_ -> true` catch-all corrupts raw `#int` / `#tuple 0` scalars. -/
theorem ce6_naive_catchall_true_scalar_corrupt_refutation :
    let bugInt := runSharedLifecycle emptyEnv .tInt
      (bit0 (arrErcFlag buggyCatchAllTrue emptyEnv .tInt)) liveScalarSlot
    let fixInt := runSharedLifecycle emptyEnv .tInt
      (bit0 (arrErcFlag s1TypeWordIsRc emptyEnv .tInt)) liveScalarSlot
    let bugTup0 := runOwnedTeardown
      (bit0 (arrErcFlag buggyCatchAllTrue emptyEnv (.tTuple 0))) liveScalarSlot
    let fixTup0 := runOwnedTeardown
      (bit0 (arrErcFlag s1TypeWordIsRc emptyEnv (.tTuple 0))) liveScalarSlot
    bugInt.scalarRcErr = 2 ∧ fixInt.scalarRcErr = 0 ∧
    bugTup0.scalarRcErr = 1 ∧ fixTup0.scalarRcErr = 0 := by
  decide

end ZedVerify.Stage1C54ExhaustiveRcWordKindMapSound
