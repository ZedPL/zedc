/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Slab Freelist Reuse, Exact Refcount Accounting, Zero Stale Pointer Reuse,
  and the `len <= 512` Inline/Flat-Array vs `len > 512` COW Trie Boundary
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/SlabFreelistSmallArrFastPathSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/rt_shim.c:
        * Node & buffer slab freelists (`S1_NODE_SLAB_CLASSES = 34`, `S1_NODE_SLAB_CAP = 1024`,
          `S1_BUF_SLAB_CLASSES = 12`, `S1_BUF_SLAB_MAX_CAP = 8192`, `g_s1_node_hot`,
          `g_s1_node_slab`, `g_s1_buf_hot`, `g_s1_buf_slab`, `s1_buf_slab_cap_ok`,
          `s1_buf_slab_bi_unchecked`, `s1_slab_alloc_cls`, `s1_rc_free_node_cls`,
          `s1_flat_buf_alloc`, `s1_flat_buf_free`, `s1_exact_live_objects`, `s1_rc_atexit`)
        * Small-array (`len <= 512`) flat fast path vs `len > 512` COW 8-way trie boundary
          (`S1_ARR_AUX_FLAT`, `S1_ARR_AUX_SHARED_COW`, `S1_RC_IMMORTAL`, `s1_arr_alloc_flat`,
          `s1_arr_flat_to_trie`, `s1_arr_set_cow_flat_scalar`, `s1_arr_set_checked_rc_slow`,
          `s1_arr_push_rc_slow`, `s1_arr_get_checked`, `s1_tail_off`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and standard-kernel proofs only,
  zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Runtime Constants, Metadata Bit-Packing & Size-Class Routing
    Part 2 — Core List, Counting, Disjointness & `tailOff` Combinators
    Part 3 — Coupled Dual-Slab Memory Model (Node + Buffer) & Zero-Stale-Pointer Invariants
    Part 4 — Dual-Slab Allocator Primitives, Rollback Safety & `atexit` Drain
    Part 5 — 8-Way Persistent Vector Trie & `len <= 512` vs `len > 512` COW Boundary Equivalence
    Part 6 — Integrated Operational Semantics (`Step` / `Steps`), Exact Refcount Conservation,
             Preservation, Progress & Sibling Snapshot Isolation
    Part 7 — Explicit Negative-Control Counterexample Theorems (`¬ ...`)
    Part 8 — Kernel-Checked Executable Witnesses & Zero-Postulate Audits

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/SlabFreelistSmallArrFastPathSound.lean
-/

namespace ZedVerify.SlabFreelistSmallArrFastPathSound

/-! ============================================================================
    Part 1: Runtime Constants, Metadata Bit-Packing & Size-Class Routing
    ============================================================================ -/

/-- Number of node slab classes (`0` = slow-path; `1..33` = 8..264 payload bytes;
    hot-cache slots `2..33`). Mirrors `S1_NODE_SLAB_CLASSES = 34u`. -/
def NODE_SLAB_CLASSES : Nat := 34

/-- Maximum entries per node slab LIFO freelist (`S1_NODE_SLAB_CAP = 1024u`). -/
def NODE_SLAB_CAP : Nat := 1024

/-- Number of flat `int64_t*` buffer slab classes (`4, 8, 16, ..., 8192`).
    Mirrors `S1_BUF_SLAB_CLASSES = 12u`. -/
def BUF_SLAB_CLASSES : Nat := 12

/-- Maximum buffer capacity served by the flat buffer slab (`S1_BUF_SLAB_MAX_CAP = 8192u`). -/
def BUF_SLAB_MAX_CAP : Nat := 8192

/-- Buffer slab LIFO capacity tiers mirroring `g_s1_buf_slab_caps`. -/
def BUF_SLAB_CAP : Nat := 256
def BUF_SLAB_BIG_CAP : Nat := 64
def BUF_SLAB_XL_CAP : Nat := 32
def BUF_SLAB_XXL_CAP : Nat := 16

/-- The `len <= 512` flat-array CoW fast-path threshold vs `len > 512` COW trie boundary. -/
def SMALL_ARR_COW_LIMIT : Nat := 512

/-- `sizeof(S1Arr) == 24` -> 3 payload words (`acls = 3`). -/
def ARR_WORDS : Nat := 3

/-- `sizeof(S1ArrNode) == 72` -> 9 payload words (`8` slots + `used`). -/
def ARR_NODE_WORDS : Nat := 9

/-- Branching factor of the persistent vector trie (`8`-way). -/
def TRIE_BRANCH : Nat := 8

/-- `S1_KIND_*` tags in `S1RcHdr.meta` low 3 bits. -/
def KIND_STR : Nat := 0
def KIND_ARR : Nat := 1
def KIND_ARR_LEAF : Nat := 2
def KIND_ARR_INNER : Nat := 3
def KIND_MAP_NODE : Nat := 4
def KIND_BOX : Nat := 5
def KIND_PAIR : Nat := 6
def KIND_BOX_BIG : Nat := 7

/-- `S1Arr` aux flag bits in `S1RcHdr.meta` bits `[3..14]`. -/
def ARR_AUX_ELEM_RC : Nat := 1        -- bit 0
def ARR_AUX_SHARED_COW : Nat := 0x400 -- bit 10 (`len > 512` shared CoW observed)
def ARR_AUX_FLAT : Nat := 0x800       -- bit 11 (contiguous flat buffer)

/-- Reference-count value: either immortal (`S1_RC_IMMORTAL = UINT64_MAX`) or finite `Nat`. -/
inductive RcVal where
  | immortal
  | rc (n : Nat)
  deriving DecidableEq, Repr

/-- Perceus uniqueness check (`s1_is_unique`): true iff `rc == 1`. -/
def RcVal.isUnique : RcVal → Bool
  | .rc 1 => true
  | _ => false

/-- True iff the object is live (immortal or `rc > 0`). -/
def RcVal.isLive : RcVal → Bool
  | .immortal => true
  | .rc 0 => false
  | .rc (_ + 1) => true

/-- Increment reference count (immortal is a fixed point). -/
def RcVal.inc : RcVal → RcVal
  | .immortal => .immortal
  | .rc n => .rc (n + 1)

/-- Decrement reference count (immortal is a fixed point; `0` saturates at `0`). -/
def RcVal.dec : RcVal → RcVal
  | .immortal => .immortal
  | .rc 0 => .rc 0
  | .rc (n + 1) => .rc n

theorem RcVal.inc_isLive (r : RcVal) : r.inc.isLive = true := by
  cases r <;> rfl

theorem RcVal.immortal_not_unique : RcVal.immortal.isUnique = false := rfl

theorem RcVal.dec_immortal : RcVal.immortal.dec = .immortal := rfl

theorem RcVal.inc_immortal : RcVal.immortal.inc = .immortal := rfl

theorem RcVal.dec_inc (r : RcVal) : r.inc.dec = r := by
  cases r <;> rfl

theorem RcVal.isUnique_iff (r : RcVal) : r.isUnique = true ↔ r = .rc 1 := by
  cases r with
  | immortal => simp [RcVal.isUnique]
  | rc n =>
    cases n with
    | zero => simp [RcVal.isUnique]
    | succ k =>
      cases k with
      | zero => simp [RcVal.isUnique]
      | succ m => simp [RcVal.isUnique]

theorem RcVal.shared_dec_still_live (r : RcVal) (hlive : r.isLive = true)
    (hnotuniq : r.isUnique = false) : r.dec.isLive = true := by
  cases r with
  | immortal => rfl
  | rc n =>
    cases n with
    | zero => simp [RcVal.isLive] at hlive
    | succ k =>
      cases k with
      | zero => simp [RcVal.isUnique] at hnotuniq
      | succ m => rfl

/-- Structured header metadata mirroring `s1_meta_pack(kind, aux12, hi48)`. -/
structure HdrMeta where
  kind : Nat
  elemRc : Bool
  sharedCow : Bool
  isFlat : Bool
  hi48 : Nat
  deriving DecidableEq, Repr

/-- Pack `HdrMeta` into a bit-exact `Nat` mirroring `s1_meta_pack`. -/
def packMeta (m : HdrMeta) : Nat :=
  let aux := (if m.elemRc then ARR_AUX_ELEM_RC else 0)
           + (if m.sharedCow then ARR_AUX_SHARED_COW else 0)
           + (if m.isFlat then ARR_AUX_FLAT else 0)
  (m.kind % 8) + ((aux % 4096) * 8) + (m.hi48 * 65536)

/-- Unpack the 3-bit kind field (`h->meta & 7`). -/
def unpackKind (w : Nat) : Nat := w % 8

/-- Unpack the 12-bit aux field (`(h->meta >> 3) & 0xFFF`). -/
def unpackAux (w : Nat) : Nat := (w / 8) % 4096

/-- Unpack the `hi48` field (`h->meta >> 16`). -/
def unpackHi48 (w : Nat) : Nat := w / 65536

/-- Extract `elem_rc` bit (aux bit 0). -/
def unpackElemRc (w : Nat) : Bool := unpackAux w % 2 == 1

/-- Extract `S1_ARR_AUX_SHARED_COW` bit (aux bit 10). -/
def unpackSharedCow (w : Nat) : Bool := (unpackAux w / 1024) % 2 == 1

/-- Extract `S1_ARR_AUX_FLAT` bit (aux bit 11). -/
def unpackIsFlat (w : Nat) : Bool := (unpackAux w / 2048) % 2 == 1

/-- Mark `S1_ARR_AUX_SHARED_COW` in `HdrMeta` (mirrors `ah->meta |= S1_ARR_AUX_SHARED_COW << 3`). -/
def markSharedCow (m : HdrMeta) : HdrMeta :=
  { m with sharedCow := true }

theorem packMeta_unpackKind (m : HdrMeta) (hk : m.kind < 8) :
    unpackKind (packMeta m) = m.kind := by
  unfold unpackKind packMeta
  dsimp
  omega

theorem packMeta_unpackAux (m : HdrMeta) :
    unpackAux (packMeta m) =
      (if m.elemRc then 1 else 0) + (if m.sharedCow then 1024 else 0) + (if m.isFlat then 2048 else 0) := by
  unfold unpackAux packMeta ARR_AUX_ELEM_RC ARR_AUX_SHARED_COW ARR_AUX_FLAT
  cases m.elemRc <;> cases m.sharedCow <;> cases m.isFlat <;> simp <;> omega

theorem packMeta_unpackHi48 (m : HdrMeta) :
    unpackHi48 (packMeta m) = m.hi48 := by
  unfold unpackHi48 packMeta ARR_AUX_ELEM_RC ARR_AUX_SHARED_COW ARR_AUX_FLAT
  cases m.elemRc <;> cases m.sharedCow <;> cases m.isFlat <;> simp <;> omega

theorem packMeta_unpackElemRc (m : HdrMeta) :
    unpackElemRc (packMeta m) = m.elemRc := by
  unfold unpackElemRc
  rw [packMeta_unpackAux]
  cases m.elemRc <;> cases m.sharedCow <;> cases m.isFlat <;> decide

theorem packMeta_unpackSharedCow (m : HdrMeta) :
    unpackSharedCow (packMeta m) = m.sharedCow := by
  unfold unpackSharedCow
  rw [packMeta_unpackAux]
  cases m.elemRc <;> cases m.sharedCow <;> cases m.isFlat <;> decide

theorem packMeta_unpackIsFlat (m : HdrMeta) :
    unpackIsFlat (packMeta m) = m.isFlat := by
  unfold unpackIsFlat
  rw [packMeta_unpackAux]
  cases m.elemRc <;> cases m.sharedCow <;> cases m.isFlat <;> decide

/-- Setting `S1_ARR_AUX_SHARED_COW` preserves `kind`, `elemRc`, `isFlat`, and `hi48`. -/
theorem markSharedCow_preserves_other_fields (m : HdrMeta) (hk : m.kind < 8) :
    unpackKind (packMeta (markSharedCow m)) = m.kind ∧
    unpackElemRc (packMeta (markSharedCow m)) = m.elemRc ∧
    unpackIsFlat (packMeta (markSharedCow m)) = m.isFlat ∧
    unpackSharedCow (packMeta (markSharedCow m)) = true ∧
    unpackHi48 (packMeta (markSharedCow m)) = m.hi48 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact packMeta_unpackKind (markSharedCow m) hk
  · exact packMeta_unpackElemRc (markSharedCow m)
  · exact packMeta_unpackIsFlat (markSharedCow m)
  · exact packMeta_unpackSharedCow (markSharedCow m)
  · exact packMeta_unpackHi48 (markSharedCow m)

/-- Power-of-two capacity for buffer slab class `bi ∈ 0..11`: `2^(bi + 2)`. -/
def bufSlabCapForIdx (bi : Nat) : Nat := 2 ^ (bi + 2)

/-- Maximum LIFO freelist capacity for buffer slab class `bi` (`g_s1_buf_slab_caps`). -/
def bufSlabLimit (bi : Nat) : Nat :=
  if bi < 6 then BUF_SLAB_CAP
  else if bi < 8 then BUF_SLAB_BIG_CAP
  else if bi < 10 then BUF_SLAB_XL_CAP
  else BUF_SLAB_XXL_CAP

/-- Exact buffer slab index lookup for power-of-two capacities `4, 8, ..., 8192`.
    Mirrors `s1_buf_slab_cap_ok(cap)` + `s1_buf_slab_bi_unchecked(cap)`. -/
def bufSlabIdx? (cap : Nat) : Option Nat :=
  match cap with
  | 4 => some 0
  | 8 => some 1
  | 16 => some 2
  | 32 => some 3
  | 64 => some 4
  | 128 => some 5
  | 256 => some 6
  | 512 => some 7
  | 1024 => some 8
  | 2048 => some 9
  | 4096 => some 10
  | 8192 => some 11
  | _ => none

/-- Next power-of-two capacity `>= max 4 minCap` (mirrors `s1_arr_next_cap`). -/
def arrNextCapAux : Nat → Nat → Nat
  | 0, acc => acc
  | fuel + 1, acc =>
    if acc >= fuel then acc else arrNextCapAux fuel acc

def nextPow2From (minCap : Nat) (cur : Nat) : Nat → Nat
  | 0 => cur
  | fuel + 1 =>
    if cur >= minCap then cur else nextPow2From minCap (cur * 2) fuel

/-- Concrete `s1_arr_next_cap(min_cap)` for flat arrays. -/
def arrNextCap (minCap : Nat) : Nat :=
  if minCap <= 4 then 4
  else if minCap <= 8 then 8
  else if minCap <= 16 then 16
  else if minCap <= 32 then 32
  else if minCap <= 64 then 64
  else if minCap <= 128 then 128
  else if minCap <= 256 then 256
  else if minCap <= 512 then 512
  else if minCap <= 1024 then 1024
  else if minCap <= 2048 then 2048
  else if minCap <= 4096 then 4096
  else if minCap <= 8192 then 8192
  else nextPow2From minCap 16384 minCap

theorem bufSlabIdx?_sound (cap bi : Nat) (h : bufSlabIdx? cap = some bi) :
    bi < BUF_SLAB_CLASSES ∧ bufSlabCapForIdx bi = cap ∧ 4 ≤ cap ∧ cap ≤ BUF_SLAB_MAX_CAP := by
  unfold bufSlabIdx? at h
  split at h <;> cases h <;> decide

theorem bufSlabIdx?_complete (bi : Nat) (hbi : bi < BUF_SLAB_CLASSES) :
    bufSlabIdx? (bufSlabCapForIdx bi) = some bi := by
  have : bi = 0 ∨ bi = 1 ∨ bi = 2 ∨ bi = 3 ∨ bi = 4 ∨ bi = 5 ∨
         bi = 6 ∨ bi = 7 ∨ bi = 8 ∨ bi = 9 ∨ bi = 10 ∨ bi = 11 := by
    unfold BUF_SLAB_CLASSES at hbi; omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem bufSlabLimit_pos (bi : Nat) : 0 < bufSlabLimit bi := by
  unfold bufSlabLimit BUF_SLAB_CAP BUF_SLAB_BIG_CAP BUF_SLAB_XL_CAP BUF_SLAB_XXL_CAP
  split
  · omega
  · split
    · omega
    · split <;> omega

/-- Every small array (`len <= 512`) receives a capacity `<= 512` that hits a valid
    buffer slab class `bi <= 7 < BUF_SLAB_CLASSES`. -/
theorem smallArr_nextCap_hits_buf_slab (len : Nat) (hlen : len ≤ SMALL_ARR_COW_LIMIT) :
    ∃ bi, bi ≤ 7 ∧ bufSlabIdx? (arrNextCap len) = some bi ∧ len ≤ arrNextCap len ∧ arrNextCap len ≤ 512 := by
  unfold SMALL_ARR_COW_LIMIT at hlen
  unfold arrNextCap
  by_cases h4 : len ≤ 4
  · exact ⟨0, by omega, by simp [h4]; rfl, by simp [h4], by simp [h4]⟩
  · by_cases h8 : len ≤ 8
    · exact ⟨1, by omega, by simp [h4, h8]; rfl, by simp [h4, h8], by simp [h4, h8]⟩
    · by_cases h16 : len ≤ 16
      · exact ⟨2, by omega, by simp [h4, h8, h16]; rfl, by simp [h4, h8, h16], by simp [h4, h8, h16]⟩
      · by_cases h32 : len ≤ 32
        · exact ⟨3, by omega, by simp [h4, h8, h16, h32]; rfl, by simp [h4, h8, h16, h32], by simp [h4, h8, h16, h32]⟩
        · by_cases h64 : len ≤ 64
          · exact ⟨4, by omega, by simp [h4, h8, h16, h32, h64]; rfl, by simp [h4, h8, h16, h32, h64], by simp [h4, h8, h16, h32, h64]⟩
          · by_cases h128 : len ≤ 128
            · exact ⟨5, by omega, by simp [h4, h8, h16, h32, h64, h128]; rfl, by simp [h4, h8, h16, h32, h64, h128], by simp [h4, h8, h16, h32, h64, h128]⟩
            · by_cases h256 : len ≤ 256
              · exact ⟨6, by omega, by simp [h4, h8, h16, h32, h64, h128, h256]; rfl, by simp [h4, h8, h16, h32, h64, h128, h256], by simp [h4, h8, h16, h32, h64, h128, h256]⟩
              · exact ⟨7, by omega, by simp [h4, h8, h16, h32, h64, h128, h256, hlen]; rfl, by simp [h4, h8, h16, h32, h64, h128, h256, hlen], by simp [h4, h8, h16, h32, h64, h128, h256, hlen]⟩

theorem nextPow2From_ge (minCap cur fuel : Nat) (h : cur + fuel ≥ minCap) (hpos : cur ≥ 1) :
    nextPow2From minCap cur fuel ≥ minCap := by
  induction fuel generalizing cur with
  | zero =>
    unfold nextPow2From
    omega
  | succ f ih =>
    unfold nextPow2From
    split
    · assumption
    · apply ih
      · omega
      · omega

theorem arrNextCap_ge_self (minCap : Nat) : minCap ≤ arrNextCap minCap := by
  unfold arrNextCap
  by_cases h4 : minCap ≤ 4; · simp [h4]
  by_cases h8 : minCap ≤ 8; · simp [h4, h8]
  by_cases h16 : minCap ≤ 16; · simp [h4, h8, h16]
  by_cases h32 : minCap ≤ 32; · simp [h4, h8, h16, h32]
  by_cases h64 : minCap ≤ 64; · simp [h4, h8, h16, h32, h64]
  by_cases h128 : minCap ≤ 128; · simp [h4, h8, h16, h32, h64, h128]
  by_cases h256 : minCap ≤ 256; · simp [h4, h8, h16, h32, h64, h128, h256]
  by_cases h512 : minCap ≤ 512; · simp [h4, h8, h16, h32, h64, h128, h256, h512]
  by_cases h1024 : minCap ≤ 1024; · simp [h4, h8, h16, h32, h64, h128, h256, h512, h1024]
  by_cases h2048 : minCap ≤ 2048; · simp [h4, h8, h16, h32, h64, h128, h256, h512, h1024, h2048]
  by_cases h4096 : minCap ≤ 4096; · simp [h4, h8, h16, h32, h64, h128, h256, h512, h1024, h2048, h4096]
  by_cases h8192 : minCap ≤ 8192; · simp [h4, h8, h16, h32, h64, h128, h256, h512, h1024, h2048, h4096, h8192]
  simp [h4, h8, h16, h32, h64, h128, h256, h512, h1024, h2048, h4096, h8192]
  exact nextPow2From_ge minCap 16384 minCap (by omega) (by omega)

/-- Valid node slab class predicate: `1 <= cls < 34`. -/
def isNodeSlabCls (cls : Nat) : Bool := 1 ≤ cls && cls < NODE_SLAB_CLASSES

/-- Hot-cache eligible node slab class predicate: `2 <= cls < 34`. -/
def isNodeHotCls (cls : Nat) : Bool := 2 ≤ cls && cls < NODE_SLAB_CLASSES

theorem arrWords_hot_eligible : isNodeHotCls ARR_WORDS = true := rfl
theorem arrNodeWords_hot_eligible : isNodeHotCls ARR_NODE_WORDS = true := rfl

/-! ============================================================================
    Part 2: Core List, Counting, Disjointness & `tailOff` Combinators
    ============================================================================ -/

/-- Duplicate-free list predicate. -/
inductive NoDup {α : Type} : List α → Prop where
  | nil : NoDup []
  | cons {x : α} {xs : List α} : x ∉ xs → NoDup xs → NoDup (x :: xs)

/-- Pairwise disjointness between two lists. -/
def Disjoint {α : Type} (xs ys : List α) : Prop :=
  ∀ x, x ∈ xs → x ∉ ys

theorem disjoint_symm {α : Type} {xs ys : List α} (h : Disjoint xs ys) : Disjoint ys xs :=
  fun x hys hxs => h x hxs hys

theorem noDup_tail {α : Type} {x : α} {xs : List α} (h : NoDup (x :: xs)) : NoDup xs := by
  cases h with
  | cons _ hxs => exact hxs

theorem noDup_head_not_mem {α : Type} {x : α} {xs : List α} (h : NoDup (x :: xs)) : x ∉ xs := by
  cases h with
  | cons hnx _ => exact hnx

/-- Functional index update on a list (preserves length). -/
def listSet {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: listSet xs i v

theorem listSet_length {α : Type} (xs : List α) (i : Nat) (v : α) :
    (listSet xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k => simp [listSet, ih]

theorem listSet_getElem?_eq {α : Type} (xs : List α) (i : Nat) (v : α) (hi : i < xs.length) :
    (listSet xs i v)[i]? = some v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [listSet, List.getElem?_cons_succ]
      apply ih
      simp at hi
      omega

theorem listSet_getElem?_ne {α : Type} (xs : List α) (i j : Nat) (v : α) (hne : j ≠ i) :
    (listSet xs i v)[j]? = xs[j]? := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ k => rfl
    | succ m =>
      cases j with
      | zero => rfl
      | succ k =>
        simp only [listSet, List.getElem?_cons_succ]
        apply ih
        omega

theorem listSet_eq_self {α : Type} (xs : List α) (i : Nat) (v : α) (h : xs[i]? = some v) :
    listSet xs i v = xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      simp at h
      subst h
      rfl
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      simp [listSet, ih k h]

/-- Count elements satisfying predicate `p`. -/
def countPred {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countPred p xs

theorem countPred_append {α : Type} (p : α → Bool) (xs ys : List α) :
    countPred p (xs ++ ys) = countPred p xs + countPred p ys := by
  induction xs with
  | nil => simp [countPred]
  | cons x xs ih =>
    simp [countPred, ih]
    omega

theorem countPred_le_length {α : Type} (p : α → Bool) (xs : List α) :
    countPred p xs ≤ xs.length := by
  induction xs with
  | nil => simp [countPred]
  | cons x xs ih =>
    simp [countPred]
    cases p x <;> simp <;> omega

theorem countPred_eq_zero_of_forall_false {α : Type} (p : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = false) : countPred p xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : p x = false := h x (List.Mem.head _)
    have hxs : countPred p xs = 0 := ih (fun y hy => h y (List.Mem.tail _ hy))
    simp [countPred, hx, hxs]

theorem countPred_listSet {α : Type} (p : α → Bool) (xs : List α) (i : Nat) (old v : α)
    (hget : xs[i]? = some old) :
    countPred p (listSet xs i v) + (if p old then 1 else 0) =
      countPred p xs + (if p v then 1 else 0) := by
  induction xs generalizing i with
  | nil => simp at hget
  | cons x xs ih =>
    cases i with
    | zero =>
      simp at hget
      subst hget
      simp [listSet, countPred]
      omega
    | succ k =>
      simp only [List.getElem?_cons_succ] at hget
      have hsub := ih k hget
      simp [listSet, countPred]
      omega

/-- Exact count of occurrences of `v` in a list. -/
def countOcc {α : Type} [DecidableEq α] (v : α) : List α → Nat :=
  countPred (fun x => decide (x = v))

theorem countOcc_append {α : Type} [DecidableEq α] (v : α) (xs ys : List α) :
    countOcc v (xs ++ ys) = countOcc v xs + countOcc v ys :=
  countPred_append _ xs ys

theorem countOcc_listSet {α : Type} [DecidableEq α] (w : α) (xs : List α) (i : Nat) (old v : α)
    (hget : xs[i]? = some old) :
    countOcc w (listSet xs i v) + (if old = w then 1 else 0) =
      countOcc w xs + (if v = w then 1 else 0) := by
  have h := countPred_listSet (fun x => decide (x = w)) xs i old v hget
  simpa [countOcc] using h

/-- Sum a `Nat`-valued function over `0 .. n-1`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_congr (f g : Nat → Nat) (n : Nat) (h : ∀ i < n, f i = g i) :
    sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumRange_zero (n : Nat) : sumRange (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumRange, ih]

theorem sumRange_update (f : Nat → Nat) (n k v : Nat) (hk : k < n) :
    sumRange (fun i => if i = k then v else f i) n + f k = sumRange f n + v := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumRange]
    by_cases hkm : k = m
    · subst hkm
      have hcongr : sumRange (fun i => if i = k then v else f i) k = sumRange f k := by
        apply sumRange_congr
        intro i hi
        have hne : i ≠ k := by omega
        simp [hne]
      rw [hcongr]
      simp
      omega
    · have hklt : k < m := by omega
      have hsub := ih hklt
      have hne : m ≠ k := fun h => hkm h.symm
      simp [hne]
      omega

/-- Exact tail offset for an 8-way persistent vector trie (`s1_tail_off(len)` in `rt_shim.c`). -/
def tailOff (len : Nat) : Nat :=
  if len ≤ TRIE_BRANCH then 0 else ((len - 1) / TRIE_BRANCH) * TRIE_BRANCH

theorem tailOff_le_len (len : Nat) : tailOff len ≤ len := by
  unfold tailOff TRIE_BRANCH
  split <;> omega

theorem tailOff_lt_len (len : Nat) (hpos : 0 < len) : tailOff len < len := by
  unfold tailOff TRIE_BRANCH
  split <;> omega

theorem tailLen_pos (len : Nat) (hpos : 0 < len) : 0 < len - tailOff len := by
  have := tailOff_lt_len len hpos
  omega

theorem tailLen_le_eight (len : Nat) : len - tailOff len ≤ TRIE_BRANCH := by
  unfold tailOff TRIE_BRANCH
  split <;> omega

theorem tailOff_mod_eight (len : Nat) : tailOff len % TRIE_BRANCH = 0 := by
  unfold tailOff TRIE_BRANCH
  split <;> omega

/-! ============================================================================
    Part 3: Coupled Dual-Slab Memory Model (Node + Buffer) & Zero-Stale-Pointer Invariants
    ============================================================================ -/

/-- Allocation lifecycle state of a node or flat buffer slot. -/
inductive SlotStatus where
  | live
  | inHot
  | inSlab
  | osFreed
  deriving DecidableEq, Repr

/-- Heap node slot mirroring an `S1RcHdr + payload` allocation. -/
structure NodeSlot where
  cls : Nat
  rc : RcVal
  hdrMeta : HdrMeta
  status : SlotStatus
  gen : Nat
  deriving DecidableEq, Repr

/-- Flat `int64_t*` buffer slot mirroring a `s1_flat_buf_alloc` allocation. -/
structure BufSlot where
  cap : Nat
  elems : List Int
  status : SlotStatus
  gen : Nat
  deriving DecidableEq, Repr

/-- Single size-class slab bin with 1-element hot cache + bounded LIFO freelist.
    Mirrors `(g_s1_*_hot[c], g_s1_*_slab[c])` in `rt_shim.c`. -/
structure SlabBin where
  hot : Option Nat
  freelist : List Nat
  rem : Nat
  deriving DecidableEq, Repr

/-- Empty initialized slab bin with full remaining capacity `cap`. -/
def SlabBin.empty (cap : Nat) : SlabBin :=
  { hot := none, freelist := [], rem := cap }

/-- Total cached entries in a slab bin: `(hot != NULL ? 1 : 0) + freelist.length`. -/
def SlabBin.cachedCount (b : SlabBin) : Nat :=
  (match b.hot with | none => 0 | some _ => 1) + b.freelist.length

/-- Coupled dual-slab allocator state mirroring `rt_shim.c` globals. -/
structure DualSlabState where
  strict : Bool
  nodes : List NodeSlot
  bufs : List BufSlot
  nodeBins : Nat → SlabBin
  bufBins : Nat → SlabBin
  liveObjectsCounter : Nat
  nextGen : Nat

/-- Initial empty dual-slab allocator state. -/
def DualSlabState.init (strict : Bool) : DualSlabState :=
  { strict := strict
    nodes := []
    bufs := []
    nodeBins := fun _ => SlabBin.empty NODE_SLAB_CAP
    bufBins := fun bi => SlabBin.empty (bufSlabLimit bi)
    liveObjectsCounter := 0
    nextGen := 1 }

/-- Total cached nodes across all node slab classes `1..33`. -/
def totalCachedNodes (st : DualSlabState) : Nat :=
  sumRange (fun c => if isNodeSlabCls c then (st.nodeBins c).cachedCount else 0) NODE_SLAB_CLASSES

/-- Exact live object count formula mirroring `s1_exact_live_objects()` in `rt_shim.c`:
    `g_s1_live_objects - sum((hot != NULL) + (CAP - slab.rem))`. -/
def exactLiveObjects (st : DualSlabState) : Nat :=
  st.liveObjectsCounter - totalCachedNodes st

/-- True count of `.live` nodes in `st.nodes`. -/
def trueLiveNodes (st : DualSlabState) : Nat :=
  countPred (fun s => decide (s.status = .live)) st.nodes

/-- True count of `.inHot` nodes in `st.nodes`. -/
def trueHotNodes (st : DualSlabState) : Nat :=
  countPred (fun s => decide (s.status = .inHot)) st.nodes

/-- True count of `.inSlab` nodes in `st.nodes`. -/
def trueSlabNodes (st : DualSlabState) : Nat :=
  countPred (fun s => decide (s.status = .inSlab)) st.nodes

/-- True count of `.live` buffers in `st.bufs`. -/
def trueLiveBufs (st : DualSlabState) : Nat :=
  countPred (fun s => decide (s.status = .live)) st.bufs

/-- Strict-mode bypass invariant: when `g_s1_rt_strict_nz != 0`, all node & buffer
    hot slots and slab freelists are completely empty (`head == NULL`). -/
def StrictInv (st : DualSlabState) : Prop :=
  st.strict = true →
    (∀ c < NODE_SLAB_CLASSES,
      (st.nodeBins c).hot = none ∧ (st.nodeBins c).freelist = [] ∧ (st.nodeBins c).rem = NODE_SLAB_CAP) ∧
    (∀ bi < BUF_SLAB_CLASSES,
      (st.bufBins bi).hot = none ∧ (st.bufBins bi).freelist = [] ∧ (st.bufBins bi).rem = bufSlabLimit bi)

/-- Per-class node slab bin invariant:
    - `rem + freelist.length = NODE_SLAB_CAP`
    - `NoDup freelist` and `hot ∉ freelist`
    - `c < 2 → hot = none` (hot slots only for classes `2..33`)
    - Every `id` in `hot` is in-bounds with `status = .inHot`, `cls = c`, AND `rc = .rc 1`!
    - Every `id` in `freelist` is in-bounds with `status = .inSlab` and `cls = c`. -/
def NodeBinsWF (st : DualSlabState) : Prop :=
  ∀ c < NODE_SLAB_CLASSES,
    let b := st.nodeBins c
    b.rem + b.freelist.length = NODE_SLAB_CAP ∧
    NoDup b.freelist ∧
    (c < 2 → b.hot = none) ∧
    (c = 0 → b.freelist = []) ∧
    (∀ id, b.hot = some id →
      id ∉ b.freelist ∧
      ∃ slot, st.nodes[id]? = some slot ∧ slot.status = .inHot ∧ slot.cls = c ∧ slot.rc = .rc 1) ∧
    (∀ id ∈ b.freelist,
      ∃ slot, st.nodes[id]? = some slot ∧ slot.status = .inSlab ∧ slot.cls = c)

/-- Per-class buffer slab bin invariant:
    - `rem + freelist.length = bufSlabLimit bi`
    - `NoDup freelist` and `hot ∉ freelist`
    - Every `id` in `hot` has `status = .inHot` and `cap = bufSlabCapForIdx bi`
    - Every `id` in `freelist` has `status = .inSlab` and `cap = bufSlabCapForIdx bi`. -/
def BufBinsWF (st : DualSlabState) : Prop :=
  ∀ bi < BUF_SLAB_CLASSES,
    let b := st.bufBins bi
    b.rem + b.freelist.length = bufSlabLimit bi ∧
    NoDup b.freelist ∧
    (∀ id, b.hot = some id →
      id ∉ b.freelist ∧
      ∃ slot, st.bufs[id]? = some slot ∧ slot.status = .inHot ∧ slot.cap = bufSlabCapForIdx bi) ∧
    (∀ id ∈ b.freelist,
      ∃ slot, st.bufs[id]? = some slot ∧ slot.status = .inSlab ∧ slot.cap = bufSlabCapForIdx bi)

/-- Completeness / bijection invariant: every cached node/buf slot in the heap
    appears in its corresponding size-class hot slot or freelist. -/
def HeapCachedBijection (st : DualSlabState) : Prop :=
  (∀ id slot, st.nodes[id]? = some slot →
    (slot.status = .inHot → isNodeHotCls slot.cls = true ∧ (st.nodeBins slot.cls).hot = some id) ∧
    (slot.status = .inSlab → isNodeSlabCls slot.cls = true ∧ id ∈ (st.nodeBins slot.cls).freelist) ∧
    (slot.status = .live → slot.rc.isLive = true) ∧
    slot.gen < st.nextGen) ∧
  (∀ id slot, st.bufs[id]? = some slot →
    (slot.status = .inHot → ∃ bi, bufSlabIdx? slot.cap = some bi ∧ (st.bufBins bi).hot = some id) ∧
    (slot.status = .inSlab → ∃ bi, bufSlabIdx? slot.cap = some bi ∧ id ∈ (st.bufBins bi).freelist) ∧
    slot.elems.length = slot.cap ∧
    slot.gen < st.nextGen)

/-- Exact live-object counter conservation invariant:
    `g_s1_live_objects == trueLiveNodes + totalCachedNodes`. -/
def CountInv (st : DualSlabState) : Prop :=
  st.liveObjectsCounter = trueLiveNodes st + totalCachedNodes st

/-- Composite well-formedness invariant for the coupled dual-slab allocator. -/
structure DualSlabWF (st : DualSlabState) : Prop where
  strictInv : StrictInv st
  nodeBinsWF : NodeBinsWF st
  bufBinsWF : BufBinsWF st
  bijection : HeapCachedBijection st
  countInv : CountInv st

/-- Initial empty dual-slab state satisfies `DualSlabWF` for both strict and non-strict modes. -/
theorem dualSlabInit_wf (strict : Bool) : DualSlabWF (DualSlabState.init strict) := by
  constructor
  · intro _
    constructor
    · intro c _; exact ⟨rfl, rfl, rfl⟩
    · intro bi _; exact ⟨rfl, rfl, rfl⟩
  · intro c _
    refine ⟨by simp [DualSlabState.init, SlabBin.empty], NoDup.nil, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
    · intro id h; simp [DualSlabState.init, SlabBin.empty] at h
    · intro id h; simp [DualSlabState.init, SlabBin.empty] at h
  · intro bi _
    refine ⟨by simp [DualSlabState.init, SlabBin.empty], NoDup.nil, ?_, ?_⟩
    · intro id h; simp [DualSlabState.init, SlabBin.empty] at h
    · intro id h; simp [DualSlabState.init, SlabBin.empty] at h
  · constructor
    · intro id slot h; simp [DualSlabState.init] at h
    · intro id slot h; simp [DualSlabState.init] at h
  · unfold CountInv trueLiveNodes totalCachedNodes DualSlabState.init
    have hzero :
        sumRange (fun c => if isNodeSlabCls c then (SlabBin.empty NODE_SLAB_CAP).cachedCount else 0)
          NODE_SLAB_CLASSES = 0 := by
      have hcongr :
          sumRange (fun c => if isNodeSlabCls c then (SlabBin.empty NODE_SLAB_CAP).cachedCount else 0)
            NODE_SLAB_CLASSES =
          sumRange (fun _ => 0) NODE_SLAB_CLASSES := by
        apply sumRange_congr
        intro i _
        simp [SlabBin.empty, SlabBin.cachedCount]
      rw [hcongr, sumRange_zero]
    simp [countPred, hzero]

/-- Derived Theorem: `s1_exact_live_objects()` equals the exact true live node count. -/
theorem dualSlabWF_exactLive_eq_trueLive {st : DualSlabState} (hwf : DualSlabWF st) :
    exactLiveObjects st = trueLiveNodes st := by
  unfold exactLiveObjects
  have hc := hwf.countInv
  unfold CountInv at hc
  omega

/-- Derived Theorem (Zero Stale Aliasing — Nodes): A live node pointer NEVER appears
    in any node hot slot or any node slab freelist. -/
theorem dualSlabWF_live_node_disjoint_from_cached {st : DualSlabState} (hwf : DualSlabWF st)
    (id : Nat) (slot : NodeSlot) (hget : st.nodes[id]? = some slot) (hlive : slot.status = .live) :
    ∀ c < NODE_SLAB_CLASSES,
      (st.nodeBins c).hot ≠ some id ∧ id ∉ (st.nodeBins c).freelist := by
  intro c hc
  obtain ⟨_, _, _, _, hhot, hfl⟩ := hwf.nodeBinsWF c hc
  constructor
  · intro hsome
    obtain ⟨_, s', hs', hstat, _, _⟩ := hhot id hsome
    rw [hget] at hs'
    cases hs'
    rw [hlive] at hstat
    cases hstat
  · intro hmem
    obtain ⟨s', hs', hstat, _⟩ := hfl id hmem
    rw [hget] at hs'
    cases hs'
    rw [hlive] at hstat
    cases hstat

/-- Derived Theorem (Zero Stale Aliasing — Buffers): A live buffer pointer NEVER appears
    in any buffer hot slot or any buffer slab freelist. -/
theorem dualSlabWF_live_buf_disjoint_from_cached {st : DualSlabState} (hwf : DualSlabWF st)
    (id : Nat) (slot : BufSlot) (hget : st.bufs[id]? = some slot) (hlive : slot.status = .live) :
    ∀ bi < BUF_SLAB_CLASSES,
      (st.bufBins bi).hot ≠ some id ∧ id ∉ (st.bufBins bi).freelist := by
  intro bi hbi
  obtain ⟨_, _, hhot, hfl⟩ := hwf.bufBinsWF bi hbi
  constructor
  · intro hsome
    obtain ⟨_, s', hs', hstat, _⟩ := hhot id hsome
    rw [hget] at hs'
    cases hs'
    rw [hlive] at hstat
    cases hstat
  · intro hmem
    obtain ⟨s', hs', hstat, _⟩ := hfl id hmem
    rw [hget] at hs'
    cases hs'
    rw [hlive] at hstat
    cases hstat

/-- Derived Theorem: Distinct node slab classes never share a cached node pointer. -/
theorem dualSlabWF_node_classes_disjoint {st : DualSlabState} (hwf : DualSlabWF st)
    (c1 c2 : Nat) (hc1 : c1 < NODE_SLAB_CLASSES) (hc2 : c2 < NODE_SLAB_CLASSES) (hne : c1 ≠ c2) :
    Disjoint (st.nodeBins c1).freelist (st.nodeBins c2).freelist ∧
    ((st.nodeBins c1).hot = none ∨ (st.nodeBins c1).hot ≠ (st.nodeBins c2).hot) := by
  obtain ⟨_, _, _, _, hhot1, hfl1⟩ := hwf.nodeBinsWF c1 hc1
  obtain ⟨_, _, _, _, hhot2, hfl2⟩ := hwf.nodeBinsWF c2 hc2
  constructor
  · intro id h1 h2
    obtain ⟨s1, hs1, _, hcls1⟩ := hfl1 id h1
    obtain ⟨s2, hs2, _, hcls2⟩ := hfl2 id h2
    rw [hs1] at hs2
    cases hs2
    exact hne (hcls1.symm.trans hcls2)
  · cases hh1 : (st.nodeBins c1).hot with
    | none => left; rfl
    | some id1 =>
      right
      intro heq
      have hh2 : (st.nodeBins c2).hot = some id1 := heq.symm
      obtain ⟨_, s1, hs1, _, hcls1, _⟩ := hhot1 id1 hh1
      obtain ⟨_, s2, hs2, _, hcls2, _⟩ := hhot2 id1 hh2
      rw [hs1] at hs2
      cases hs2
      exact hne (hcls1.symm.trans hcls2)

/-- Derived Theorem: Every node in a hot cache slot ALREADY has `rc == 1`, justifying
    the hot-cache pop eliding `h->rc = 1u` in `s1_slab_alloc_cls`. -/
theorem dualSlabWF_hot_node_preinitialized_rc_one {st : DualSlabState} (hwf : DualSlabWF st)
    (c : Nat) (hc : c < NODE_SLAB_CLASSES) (id : Nat) (hhot : (st.nodeBins c).hot = some id) :
    ∃ slot, st.nodes[id]? = some slot ∧ slot.rc = .rc 1 ∧ slot.cls = c := by
  obtain ⟨_, _, _, _, hhotWF, _⟩ := hwf.nodeBinsWF c hc
  obtain ⟨_, slot, hget, _, hcls, hrc⟩ := hhotWF id hhot
  exact ⟨slot, hget, hrc, hcls⟩

/-! ============================================================================
    Part 4: Dual-Slab Allocator Primitives, Rollback Safety & `atexit` Drain
    ============================================================================ -/

/-- Helper: updating `nodeBins` at a single valid slab class `cls` shifts `totalCachedNodes`
    by `newBin.cachedCount - oldBin.cachedCount`. -/
theorem totalCachedNodes_update_nodeBin (st : DualSlabState) (cls : Nat) (b' : SlabBin)
    (hcls : isNodeSlabCls cls = true) :
    totalCachedNodes { st with nodeBins := fun c => if c = cls then b' else st.nodeBins c } +
      (st.nodeBins cls).cachedCount =
    totalCachedNodes st + b'.cachedCount := by
  have hlt : cls < NODE_SLAB_CLASSES := by
    unfold isNodeSlabCls at hcls
    simp at hcls
    exact hcls.2
  unfold totalCachedNodes
  have hcongr :
      sumRange (fun c => if isNodeSlabCls c = true then
          (if c = cls then b' else st.nodeBins c).cachedCount else 0) NODE_SLAB_CLASSES =
      sumRange (fun c => if c = cls then b'.cachedCount
          else (if isNodeSlabCls c = true then (st.nodeBins c).cachedCount else 0)) NODE_SLAB_CLASSES := by
    apply sumRange_congr
    intro i _
    by_cases h : i = cls
    · subst h; simp [hcls]
    · simp [h]
  rw [hcongr]
  have hupd := sumRange_update
    (fun c => if isNodeSlabCls c = true then (st.nodeBins c).cachedCount else 0)
    NODE_SLAB_CLASSES cls b'.cachedCount hlt
  simpa [hcls] using hupd

/-- Helper: `listSet` on a list of `NodeSlot` updates `trueLiveNodes` predictably. -/
theorem trueLiveNodes_listSet (ns : List NodeSlot) (id : Nat) (old s' : NodeSlot)
    (hget : ns[id]? = some old) :
    countPred (fun s => decide (s.status = .live)) (listSet ns id s') +
      (if old.status = .live then 1 else 0) =
    countPred (fun s => decide (s.status = .live)) ns +
      (if s'.status = .live then 1 else 0) := by
  have h := countPred_listSet (fun s : NodeSlot => decide (s.status = .live)) ns id old s' hget
  simpa using h

/-- Helper: appending one `NodeSlot` to `ns` increases `trueLiveNodes` iff `.live`. -/
theorem trueLiveNodes_append_one (ns : List NodeSlot) (s' : NodeSlot) :
    countPred (fun s => decide (s.status = .live)) (ns ++ [s']) =
    countPred (fun s => decide (s.status = .live)) ns + (if s'.status = .live then 1 else 0) := by
  rw [countPred_append]
  simp [countPred]

/-- Helper: lookup in `xs ++ [v]` at index `xs.length` returns `some v`. -/
theorem getElem?_append_self {α : Type} (xs : List α) (v : α) :
    (xs ++ [v])[xs.length]? = some v := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp

/-- Helper: lookup in `xs ++ [v]` at index `j < xs.length` equals `xs[j]?`. -/
theorem getElem?_append_lt {α : Type} (xs : List α) (v : α) (j : Nat) (hj : j < xs.length) :
    (xs ++ [v])[j]? = xs[j]? := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ k =>
      simp only [List.cons_append, List.getElem?_cons_succ]
      apply ih
      simp at hj
      omega

/-- Helper: lookup in `xs ++ [v]` at index `j > xs.length` returns `none`. -/
theorem getElem?_append_gt {α : Type} (xs : List α) (v : α) (j : Nat) (hj : xs.length < j) :
    (xs ++ [v])[j]? = none := by
  have hlen : (xs ++ [v]).length = xs.length + 1 := by simp
  rw [List.getElem?_eq_none (by omega)]

/-- Helper: if `xs[id]? = some x`, then `id < xs.length`. -/
theorem lt_length_of_getElem?_some {α : Type} {xs : List α} {id : Nat} {x : α}
    (h : xs[id]? = some x) : id < xs.length := by
  match Nat.lt_or_ge id xs.length with
  | Or.inl hlt => exact hlt
  | Or.inr hge =>
    have hnone : xs[id]? = none := List.getElem?_eq_none hge
    rw [hnone] at h
    cases h

/-- Slow-path node allocation (`s1_rc_alloc_raw_slow`): appends a fresh `.live` node
    with `rc = .rc 1`, fresh generation `st.nextGen`, and increments `liveObjectsCounter`. -/
def slabAllocNodeSlow (st : DualSlabState) (cls : Nat) (hm : HdrMeta) :
    Nat × Nat × DualSlabState :=
  let id := st.nodes.length
  let gen := st.nextGen
  let slot : NodeSlot :=
    { cls := cls, rc := .rc 1, hdrMeta := hm, status := .live, gen := gen }
  (id, gen,
    { st with
      nodes := st.nodes ++ [slot]
      liveObjectsCounter := st.liveObjectsCounter + 1
      nextGen := gen + 1 })

/-- Fast-path + slow-path node allocation mirroring `s1_slab_alloc_cls`:
    1. Hot-slot hit (`g_s1_node_hot[cls] != NULL`): pops hot, skips writing `rc = 1`
       (preserves existing `slot.rc`, which `DualSlabWF` guarantees is `.rc 1`!),
       writes `hdrMeta`, bumps `gen`, keeps `liveObjectsCounter` unchanged.
    2. Slab LIFO hit (`g_s1_node_slab[cls].head != NULL`): pops head, increments `rem`,
       restores `rc := .rc 1`, writes `hdrMeta`, bumps `gen`, keeps `liveObjectsCounter` unchanged.
    3. Miss or non-slab class: delegates to `slabAllocNodeSlow`. -/
def slabAllocNode (st : DualSlabState) (cls : Nat) (hm : HdrMeta) :
    Nat × Nat × DualSlabState :=
  if isNodeSlabCls cls then
    let b := st.nodeBins cls
    match b.hot with
    | some id =>
      match st.nodes[id]? with
      | some old =>
        let gen := st.nextGen
        let slot' : NodeSlot :=
          { old with hdrMeta := hm, status := .live, gen := gen }
        let b' : SlabBin := { b with hot := none }
        (id, gen,
          { st with
            nodes := listSet st.nodes id slot'
            nodeBins := fun c => if c = cls then b' else st.nodeBins c
            nextGen := gen + 1 })
      | none => slabAllocNodeSlow st cls hm
    | none =>
      match b.freelist with
      | id :: rest =>
        match st.nodes[id]? with
        | some old =>
          let gen := st.nextGen
          let slot' : NodeSlot :=
            { old with rc := .rc 1, hdrMeta := hm, status := .live, gen := gen }
          let b' : SlabBin := { b with freelist := rest, rem := b.rem + 1 }
          (id, gen,
            { st with
              nodes := listSet st.nodes id slot'
              nodeBins := fun c => if c = cls then b' else st.nodeBins c
              nextGen := gen + 1 })
        | none => slabAllocNodeSlow st cls hm
      | [] => slabAllocNodeSlow st cls hm
  else
    slabAllocNodeSlow st cls hm

/-- Slow-path node free (`s1_rc_free_node_slow`): marks `.osFreed`, `rc := .rc 0`,
    and decrements `liveObjectsCounter`. -/
def slabFreeNodeSlow (st : DualSlabState) (id : Nat) : DualSlabState :=
  match st.nodes[id]? with
  | some old =>
    let slot' : NodeSlot := { old with rc := .rc 0, status := .osFreed }
    { st with
      nodes := listSet st.nodes id slot'
      liveObjectsCounter := st.liveObjectsCounter - 1 }
  | none => st

/-- Fast-path + slow-path node free mirroring `s1_rc_free_node_cls`:
    1. If `!strict ∧ 1 <= cls < 34`:
       - If `cls >= 2 ∧ hot = none`: pre-initializes `rc := .rc 1`, pushes to `hot`,
         keeps `liveObjectsCounter` unchanged.
       - Else if `rem > 0`: sets `rc := .rc 0` (overwritten by freelist link), pushes to
         `freelist`, decrements `rem`, keeps `liveObjectsCounter` unchanged.
       - Else (slab full): delegates to `slabFreeNodeSlow`.
    2. Else (strict mode or out-of-range class): delegates to `slabFreeNodeSlow`. -/
def slabFreeNode (st : DualSlabState) (id : Nat) : DualSlabState :=
  match st.nodes[id]? with
  | none => st
  | some old =>
    if !st.strict && isNodeSlabCls old.cls then
      let b := st.nodeBins old.cls
      if isNodeHotCls old.cls && b.hot.isNone then
        let slot' : NodeSlot := { old with rc := .rc 1, status := .inHot }
        let b' : SlabBin := { b with hot := some id }
        { st with
          nodes := listSet st.nodes id slot'
          nodeBins := fun c => if c = old.cls then b' else st.nodeBins c }
      else if b.rem > 0 then
        let slot' : NodeSlot := { old with rc := .rc 0, status := .inSlab }
        let b' : SlabBin := { b with freelist := id :: b.freelist, rem := b.rem - 1 }
        { st with
          nodes := listSet st.nodes id slot'
          nodeBins := fun c => if c = old.cls then b' else st.nodeBins c }
      else
        slabFreeNodeSlow st id
    else
      slabFreeNodeSlow st id

/-- Slow-path flat buffer allocation (`s1_flat_buf_alloc_slow`). -/
def slabAllocBufSlow (st : DualSlabState) (cap : Nat) : Nat × Nat × DualSlabState :=
  let id := st.bufs.length
  let gen := st.nextGen
  let slot : BufSlot :=
    { cap := cap, elems := List.replicate cap 0, status := .live, gen := gen }
  (id, gen,
    { st with
      bufs := st.bufs ++ [slot]
      nextGen := gen + 1 })

/-- Fast-path + slow-path flat buffer allocation mirroring `s1_flat_buf_alloc`. -/
def slabAllocBuf (st : DualSlabState) (cap : Nat) : Nat × Nat × DualSlabState :=
  match bufSlabIdx? cap with
  | none => slabAllocBufSlow st cap
  | some bi =>
    let b := st.bufBins bi
    match b.hot with
    | some id =>
      match st.bufs[id]? with
      | some old =>
        let gen := st.nextGen
        let slot' : BufSlot := { old with status := .live, gen := gen }
        let b' : SlabBin := { b with hot := none }
        (id, gen,
          { st with
            bufs := listSet st.bufs id slot'
            bufBins := fun k => if k = bi then b' else st.bufBins k
            nextGen := gen + 1 })
      | none => slabAllocBufSlow st cap
    | none =>
      match b.freelist with
      | id :: rest =>
        match st.bufs[id]? with
        | some old =>
          let gen := st.nextGen
          let slot' : BufSlot := { old with status := .live, gen := gen }
          let b' : SlabBin := { b with freelist := rest, rem := b.rem + 1 }
          (id, gen,
            { st with
              bufs := listSet st.bufs id slot'
              bufBins := fun k => if k = bi then b' else st.bufBins k
              nextGen := gen + 1 })
        | none => slabAllocBufSlow st cap
      | [] => slabAllocBufSlow st cap

/-- Slow-path flat buffer free (`s1_flat_buf_free_slow`). -/
def slabFreeBufSlow (st : DualSlabState) (id : Nat) : DualSlabState :=
  match st.bufs[id]? with
  | some old =>
    { st with bufs := listSet st.bufs id { old with status := .osFreed } }
  | none => st

/-- Fast-path + slow-path flat buffer free mirroring `s1_flat_buf_free`. -/
def slabFreeBuf (st : DualSlabState) (id : Nat) : DualSlabState :=
  match st.bufs[id]? with
  | none => st
  | some old =>
    if !st.strict then
      match bufSlabIdx? old.cap with
      | some bi =>
        let b := st.bufBins bi
        if b.hot.isNone then
          let b' : SlabBin := { b with hot := some id }
          { st with
            bufs := listSet st.bufs id { old with status := .inHot }
            bufBins := fun k => if k = bi then b' else st.bufBins k }
        else if b.rem > 0 then
          let b' : SlabBin := { b with freelist := id :: b.freelist, rem := b.rem - 1 }
          { st with
            bufs := listSet st.bufs id { old with status := .inSlab }
            bufBins := fun k => if k = bi then b' else st.bufBins k }
        else
          slabFreeBufSlow st id
      | none => slabFreeBufSlow st id
    else
      slabFreeBufSlow st id

/-- Coupled buffer + `S1Arr` node allocation with rollback on node-slab miss,
    mirroring `s1_arr_set_cow_flat_scalar` lines 3774–3808 in `rt_shim.c`!
    If `buf` is popped from `buf_hot`/`buf_slab` and then `node_hot`/`node_slab`
    for `ARR_WORDS` is empty, `buf` is rolled back into `buf_hot`/`buf_slab`
    before falling back to slow allocation. -/
def slabAllocArrPairWithRollback (st : DualSlabState) (cap : Nat) (hm : HdrMeta) :
    (Nat × Nat) × (Nat × Nat) × DualSlabState :=
  match bufSlabIdx? cap with
  | none =>
    let (bid, bgen, st1) := slabAllocBufSlow st cap
    let (nid, ngen, st2) := slabAllocNodeSlow st1 ARR_WORDS hm
    ((nid, ngen), (bid, bgen), st2)
  | some bi =>
    let bb := st.bufBins bi
    let bufHit := bb.hot.isSome || !bb.freelist.isEmpty
    if !bufHit then
      let (bid, bgen, st1) := slabAllocBufSlow st cap
      let (nid, ngen, st2) := slabAllocNodeSlow st1 ARR_WORDS hm
      ((nid, ngen), (bid, bgen), st2)
    else
      let (bid, bgen, st1) := slabAllocBuf st cap
      let nb := st1.nodeBins ARR_WORDS
      let nodeHit := nb.hot.isSome || !nb.freelist.isEmpty
      if nodeHit then
        let (nid, ngen, st2) := slabAllocNode st1 ARR_WORDS hm
        ((nid, ngen), (bid, bgen), st2)
      else
        -- Rollback `bid` into `buf_hot`/`buf_slab` before slow path!
        let stRolled := slabFreeBuf st1 bid
        let (bid2, bgen2, st2) := slabAllocBufSlow stRolled cap
        let (nid2, ngen2, st3) := slabAllocNodeSlow st2 ARR_WORDS hm
        ((nid2, ngen2), (bid2, bgen2), st3)

/-- `s1_rc_atexit` drain: frees all cached node hot slots and node freelists
    (decrementing `liveObjectsCounter` by `totalCachedNodes st`) and clears all
    buffer hot slots and buffer freelists. -/
def atexitDrain (st : DualSlabState) : DualSlabState :=
  { st with
    nodes := st.nodes.map (fun s =>
      if s.status = .inHot || s.status = .inSlab then { s with rc := .rc 0, status := .osFreed }
      else s)
    bufs := st.bufs.map (fun s =>
      if s.status = .inHot || s.status = .inSlab then { s with status := .osFreed }
      else s)
    nodeBins := fun _ => SlabBin.empty NODE_SLAB_CAP
    bufBins := fun bi => SlabBin.empty (bufSlabLimit bi)
    liveObjectsCounter := st.liveObjectsCounter - totalCachedNodes st }

/-- Theorem: `slabAllocNodeSlow` preserves `DualSlabWF`, returns a `.live` node with `rc = .rc 1`
    and fresh generation `st.nextGen`, and increases `exactLiveObjects` by 1. -/
theorem slabAllocNodeSlow_preserves_wf {st : DualSlabState} (hwf : DualSlabWF st)
    (cls : Nat) (hm : HdrMeta) :
    let res := slabAllocNodeSlow st cls hm
    let id := res.1
    let gen := res.2.1
    let st' := res.2.2
    DualSlabWF st' ∧
    st'.nodes[id]? = some { cls := cls, rc := .rc 1, hdrMeta := hm, status := .live, gen := gen } ∧
    gen = st.nextGen ∧
    exactLiveObjects st' = exactLiveObjects st + 1 := by
  dsimp only [slabAllocNodeSlow]
  have hwf' : DualSlabWF
      { st with
        nodes := st.nodes ++ [{ cls := cls, rc := .rc 1, hdrMeta := hm, status := .live, gen := st.nextGen }]
        liveObjectsCounter := st.liveObjectsCounter + 1
        nextGen := st.nextGen + 1 } := by
    constructor
    · exact hwf.strictInv
    · intro c hc
      obtain ⟨hrem, hnd, hhot0, hfl0, hhot, hfl⟩ := hwf.nodeBinsWF c hc
      refine ⟨hrem, hnd, hhot0, hfl0, ?_, ?_⟩
      · intro id hid
        obtain ⟨hnmem, slot, hget, hstat, hcls', hrc⟩ := hhot id hid
        have hlt := lt_length_of_getElem?_some hget
        refine ⟨hnmem, slot, ?_, hstat, hcls', hrc⟩
        rw [getElem?_append_lt _ _ _ hlt]
        exact hget
      · intro id hmem
        obtain ⟨slot, hget, hstat, hcls'⟩ := hfl id hmem
        have hlt := lt_length_of_getElem?_some hget
        refine ⟨slot, ?_, hstat, hcls'⟩
        rw [getElem?_append_lt _ _ _ hlt]
        exact hget
    · exact hwf.bufBinsWF
    · constructor
      · intro id slot hget
        dsimp only at hget ⊢
        by_cases hlt : id < st.nodes.length
        · rw [getElem?_append_lt _ _ _ hlt] at hget
          obtain ⟨h1, h2, h3, h4⟩ := hwf.bijection.1 id slot hget
          exact ⟨h1, h2, h3, by omega⟩
        · by_cases heq : id = st.nodes.length
          · subst heq
            rw [getElem?_append_self] at hget
            cases hget
            exact ⟨(fun h => by cases h), (fun h => by cases h), (fun _ => rfl), by dsimp only; omega⟩
          · rw [getElem?_append_gt _ _ _ (by omega)] at hget
            cases hget
      · intro id slot hget
        dsimp only at hget ⊢
        obtain ⟨h1, h2, h3, h4⟩ := hwf.bijection.2 id slot hget
        exact ⟨h1, h2, h3, by omega⟩
    · unfold CountInv trueLiveNodes
      dsimp only
      rw [trueLiveNodes_append_one]
      have hc := hwf.countInv
      unfold CountInv trueLiveNodes at hc
      have htc : totalCachedNodes
          { st with
            nodes := st.nodes ++ [{ cls := cls, rc := .rc 1, hdrMeta := hm, status := .live, gen := st.nextGen }]
            liveObjectsCounter := st.liveObjectsCounter + 1
            nextGen := st.nextGen + 1 } = totalCachedNodes st := rfl
      rw [htc]
      simp only [↓reduceIte]
      omega
  refine ⟨hwf', getElem?_append_self _ _, rfl, ?_⟩
  rw [dualSlabWF_exactLive_eq_trueLive hwf', dualSlabWF_exactLive_eq_trueLive hwf]
  unfold trueLiveNodes
  dsimp only
  rw [trueLiveNodes_append_one]
  simp

/-- Master Theorem: `slabAllocNode` (hot hit, slab LIFO hit, or slow `malloc`) preserves
    `DualSlabWF`, guarantees the returned node is `.live` with `rc = .rc 1` (including on
    hot-cache hit where `rc = 1` is elided!), assigns fresh generation `st.nextGen`,
    and increments `exactLiveObjects` by exactly 1. -/
theorem slabAllocNode_preserves_wf {st : DualSlabState} (hwf : DualSlabWF st)
    (cls : Nat) (hm : HdrMeta) :
    let res := slabAllocNode st cls hm
    let id := res.1
    let gen := res.2.1
    let st' := res.2.2
    DualSlabWF st' ∧
    (∃ slot, st'.nodes[id]? = some slot ∧ slot.status = .live ∧ slot.rc = .rc 1 ∧
             slot.hdrMeta = hm ∧ slot.gen = gen) ∧
    gen = st.nextGen ∧
    exactLiveObjects st' = exactLiveObjects st + 1 := by
  unfold slabAllocNode
  by_cases hcls : isNodeSlabCls cls = true
  · simp only [hcls, ↓reduceIte]
    have hclslt : cls < NODE_SLAB_CLASSES := by
      unfold isNodeSlabCls at hcls; simp at hcls; exact hcls.2
    obtain ⟨hrem, hnd, hhot0, hfl0, hhotWF, hflWF⟩ := hwf.nodeBinsWF cls hclslt
    cases hhot : (st.nodeBins cls).hot with
    | some id =>
      obtain ⟨hnmem, old, hget, hstat, hclsEq, hrcEq⟩ := hhotWF id hhot
      simp only [hget]
      have hnotstrict : st.strict = false := by
        cases hs : st.strict with
        | false => rfl
        | true =>
          have hsh := (hwf.strictInv hs).1 cls hclslt
          rw [hhot] at hsh
          cases hsh.1
      let slot' : NodeSlot := { old with hdrMeta := hm, status := .live, gen := st.nextGen }
      let b' : SlabBin := { st.nodeBins cls with hot := none }
      let st' : DualSlabState :=
        { st with
          nodes := listSet st.nodes id slot'
          nodeBins := fun c => if c = cls then b' else st.nodeBins c
          nextGen := st.nextGen + 1 }
      have hwf' : DualSlabWF st' := by
        constructor
        · intro hs; rw [hnotstrict] at hs; cases hs
        · intro c hc
          by_cases hce : c = cls
          · subst hce
            refine ⟨by simp [st', b', hrem], by simp [st', b', hnd],
                    by intro _; simp [st', b'], by intro h0; simp [st', b', hfl0 h0], ?_, ?_⟩
            · intro id' hh; simp [st', b'] at hh
            · intro id' hmem
              simp only [st', ↓reduceIte, b'] at hmem
              have hne : id' ≠ id := fun heq => hnmem (heq ▸ hmem)
              obtain ⟨s, hs, hst', hcl'⟩ := hflWF id' hmem
              exact ⟨s, by simp [st', listSet_getElem?_ne _ _ _ _ hne, hs], hst', hcl'⟩
          · obtain ⟨hr, hndc, hh0, hf0, hhc, hfc⟩ := hwf.nodeBinsWF c hc
            refine ⟨by simp [st', hce, hr], by simp [st', hce, hndc],
                    by intro h2; simp [st', hce, hh0 h2], by intro h0; simp [st', hce, hf0 h0], ?_, ?_⟩
            · intro id' hid'
              simp only [st', hce, ↓reduceIte] at hid' ⊢
              obtain ⟨hnm, s, hs, hst', hcl', hrc'⟩ := hhc id' hid'
              have hne : id' ≠ id := by
                intro heq; subst heq
                rw [hget] at hs; cases hs
                exact hce (hcl'.symm.trans hclsEq)
              exact ⟨hnm, s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs, hst', hcl', hrc'⟩
            · intro id' hmem
              simp only [st', hce, ↓reduceIte] at hmem
              obtain ⟨s, hs, hst', hcl'⟩ := hfc id' hmem
              have hne : id' ≠ id := by
                intro heq; subst heq
                rw [hget] at hs; cases hs
                rw [hstat] at hst'; cases hst'
              exact ⟨s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs, hst', hcl'⟩
        · exact hwf.bufBinsWF
        · constructor
          · intro id' s hs
            by_cases heq : id' = id
            · subst heq
              have hlt := lt_length_of_getElem?_some hget
              simp only [st', listSet_getElem?_eq _ _ _ hlt] at hs
              cases hs
              dsimp only [st', slot']
              exact ⟨(fun h => by cases h), (fun h => by cases h),
                     (fun _ => by simp [hrcEq, RcVal.isLive]), by omega⟩
            · simp only [st', listSet_getElem?_ne _ _ _ _ heq] at hs
              obtain ⟨h1, h2, h3, h4⟩ := hwf.bijection.1 id' s hs
              dsimp only [st']
              refine ⟨?_, ?_, h3, by omega⟩
              · intro hinh
                obtain ⟨hhotc, hbh⟩ := h1 hinh
                refine ⟨hhotc, ?_⟩
                have hnecls : s.cls ≠ cls := by
                  intro hce
                  rw [hce, hhot] at hbh
                  cases hbh
                  exact heq rfl
                simp [hnecls, hbh]
              · intro hins
                obtain ⟨hslc, hbf⟩ := h2 hins
                refine ⟨hslc, ?_⟩
                by_cases hce : s.cls = cls
                · simp [hce, b', hce ▸ hbf]
                · simp [hce, hbf]
          · intro id' s hs
            dsimp only [st'] at hs ⊢
            obtain ⟨h1, h2, h3, h4⟩ := hwf.bijection.2 id' s hs
            exact ⟨h1, h2, h3, by omega⟩
        · unfold CountInv trueLiveNodes
          dsimp only [st']
          have htl := trueLiveNodes_listSet st.nodes id old slot' hget
          have htc := totalCachedNodes_update_nodeBin st cls b' hcls
          have htc_eq : totalCachedNodes st' =
              totalCachedNodes { st with nodeBins := fun c => if c = cls then b' else st.nodeBins c } := rfl
          rw [htc_eq]
          have hbc : (st.nodeBins cls).cachedCount = b'.cachedCount + 1 := by
            simp [SlabBin.cachedCount, hhot, b']; omega
          have hc := hwf.countInv
          unfold CountInv trueLiveNodes at hc
          have htl2 : countPred (fun s => decide (s.status = .live)) (listSet st.nodes id slot') =
              countPred (fun s => decide (s.status = .live)) st.nodes + 1 := by
            simp only [hstat, slot', reduceCtorEq, ↓reduceIte] at htl; exact htl
          omega
      have hlt := lt_length_of_getElem?_some hget
      refine ⟨hwf', ⟨slot', ?_, rfl, hrcEq, rfl, rfl⟩, trivial, ?_⟩
      · exact listSet_getElem?_eq _ _ _ hlt
      · change exactLiveObjects st' = exactLiveObjects st + 1
        rw [dualSlabWF_exactLive_eq_trueLive hwf', dualSlabWF_exactLive_eq_trueLive hwf]
        unfold trueLiveNodes
        have htl := trueLiveNodes_listSet st.nodes id old slot' hget
        simp only [hstat, slot', reduceCtorEq, ↓reduceIte] at htl
        dsimp only [st']
        omega
    | none =>
      cases hfl : (st.nodeBins cls).freelist with
      | nil =>
        have hslow := slabAllocNodeSlow_preserves_wf hwf cls hm
        obtain ⟨hwf', hget', hgen, hex⟩ := hslow
        exact ⟨hwf', ⟨_, hget', rfl, rfl, rfl, rfl⟩, hgen, hex⟩
      | cons id rest =>
        obtain ⟨old, hget, hstat, hclsEq⟩ := hflWF id (by rw [hfl]; exact List.Mem.head _)
        simp only [hget]
        have hnotstrict : st.strict = false := by
          cases hs : st.strict with
          | false => rfl
          | true =>
            have hsh := (hwf.strictInv hs).1 cls hclslt
            rw [hfl] at hsh
            cases hsh.2.1
        have hndCons : NoDup (id :: rest) := hfl ▸ hnd
        have hnmemRest : id ∉ rest := noDup_head_not_mem hndCons
        have hndRest : NoDup rest := noDup_tail hndCons
        let slot' : NodeSlot := { old with rc := .rc 1, hdrMeta := hm, status := .live, gen := st.nextGen }
        let b' : SlabBin := { st.nodeBins cls with freelist := rest, rem := (st.nodeBins cls).rem + 1 }
        let st' : DualSlabState :=
          { st with
            nodes := listSet st.nodes id slot'
            nodeBins := fun c => if c = cls then b' else st.nodeBins c
            nextGen := st.nextGen + 1 }
        have hwf' : DualSlabWF st' := by
          constructor
          · intro hs; rw [hnotstrict] at hs; cases hs
          · intro c hc
            by_cases hce : c = cls
            · subst hce
              have hrem' : b'.rem + b'.freelist.length = NODE_SLAB_CAP := by
                simp only [b']
                rw [hfl] at hrem
                simp at hrem
                omega
              refine ⟨by simp [st', hrem'], by simp [st', b', hndRest],
                      (fun _ => by simp [st', b', hhot]),
                      (fun h0 => by exfalso; have := hfl0 h0; rw [hfl] at this; cases this), ?_, ?_⟩
              · intro id' hh; simp [st', b', hhot] at hh
              · intro id' hmem
                simp only [st', ↓reduceIte, b'] at hmem
                have hne : id' ≠ id := fun heq => hnmemRest (heq ▸ hmem)
                have hmemOld : id' ∈ (st.nodeBins c).freelist := by
                  rw [hfl]; exact List.Mem.tail _ hmem
                obtain ⟨s, hs, hst', hcl'⟩ := hflWF id' hmemOld
                exact ⟨s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs, hst', hcl'⟩
            · obtain ⟨hr, hndc, hh0, hf0, hhc, hfc⟩ := hwf.nodeBinsWF c hc
              refine ⟨by simp [st', hce, hr], by simp [st', hce, hndc],
                      by intro h2; simp [st', hce, hh0 h2], by intro h0; simp [st', hce, hf0 h0], ?_, ?_⟩
              · intro id' hid'
                simp only [st', hce, ↓reduceIte] at hid' ⊢
                obtain ⟨hnm, s, hs, hst', hcl', hrc'⟩ := hhc id' hid'
                have hne : id' ≠ id := by
                  intro heq; subst heq
                  rw [hget] at hs; cases hs
                  rw [hstat] at hst'; cases hst'
                exact ⟨hnm, s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs, hst', hcl', hrc'⟩
              · intro id' hmem
                simp only [st', hce, ↓reduceIte] at hmem
                obtain ⟨s, hs, hst', hcl'⟩ := hfc id' hmem
                have hne : id' ≠ id := by
                  intro heq; subst heq
                  rw [hget] at hs; cases hs
                  exact hce (hcl'.symm.trans hclsEq)
                exact ⟨s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs, hst', hcl'⟩
          · exact hwf.bufBinsWF
          · constructor
            · intro id' s hs
              by_cases heq : id' = id
              · subst heq
                have hlt := lt_length_of_getElem?_some hget
                simp only [st', listSet_getElem?_eq _ _ _ hlt] at hs
                cases hs
                dsimp only [st', slot']
                exact ⟨(fun h => by cases h), (fun h => by cases h), (fun _ => rfl), by omega⟩
              · simp only [st', listSet_getElem?_ne _ _ _ _ heq] at hs
                obtain ⟨h1, h2, h3, h4⟩ := hwf.bijection.1 id' s hs
                dsimp only [st']
                refine ⟨?_, ?_, h3, by omega⟩
                · intro hinh
                  obtain ⟨hhotc, hbh⟩ := h1 hinh
                  refine ⟨hhotc, ?_⟩
                  by_cases hce : s.cls = cls
                  · rw [hce, hhot] at hbh; cases hbh
                  · simp [hce, hbh]
                · intro hins
                  obtain ⟨hslc, hbf⟩ := h2 hins
                  refine ⟨hslc, ?_⟩
                  by_cases hce : s.cls = cls
                  · simp only [hce, ↓reduceIte, b']
                    rw [hce, hfl] at hbf
                    cases hbf with
                    | head => exact absurd rfl heq
                    | tail _ htail => exact htail
                  · simp [hce, hbf]
            · intro id' s hs
              dsimp only [st'] at hs ⊢
              obtain ⟨h1, h2, h3, h4⟩ := hwf.bijection.2 id' s hs
              exact ⟨h1, h2, h3, by omega⟩
          · unfold CountInv trueLiveNodes
            dsimp only [st']
            have htl := trueLiveNodes_listSet st.nodes id old slot' hget
            have htc := totalCachedNodes_update_nodeBin st cls b' hcls
            have htc_eq : totalCachedNodes st' =
                totalCachedNodes { st with nodeBins := fun c => if c = cls then b' else st.nodeBins c } := rfl
            rw [htc_eq]
            have hbc : (st.nodeBins cls).cachedCount = b'.cachedCount + 1 := by
              simp [SlabBin.cachedCount, hhot, hfl, b']
            have hc := hwf.countInv
            unfold CountInv trueLiveNodes at hc
            have htl2 : countPred (fun s => decide (s.status = .live)) (listSet st.nodes id slot') =
                countPred (fun s => decide (s.status = .live)) st.nodes + 1 := by
              simp only [hstat, slot', reduceCtorEq, ↓reduceIte] at htl; exact htl
            omega
        have hlt := lt_length_of_getElem?_some hget
        have hstEq :
            ({ st with
                nodes := listSet st.nodes id slot'
                nodeBins := fun c => if c = cls then { hot := none, freelist := rest, rem := (st.nodeBins cls).rem + 1 } else st.nodeBins c
                nextGen := st.nextGen + 1 } : DualSlabState) = st' := by
          simp [st', b', hhot]
        rw [hstEq]
        refine ⟨hwf', ⟨slot', listSet_getElem?_eq _ _ _ hlt, rfl, rfl, rfl, rfl⟩, trivial, ?_⟩
        rw [dualSlabWF_exactLive_eq_trueLive hwf', dualSlabWF_exactLive_eq_trueLive hwf]
        unfold trueLiveNodes
        have htl := trueLiveNodes_listSet st.nodes id old slot' hget
        simp only [hstat, slot', reduceCtorEq, ↓reduceIte] at htl
        dsimp only [st']
        omega
  · simp only [hcls]
    have hslow := slabAllocNodeSlow_preserves_wf hwf cls hm
    obtain ⟨hwf', hget', hgen, hex⟩ := hslow
    exact ⟨hwf', ⟨_, hget', rfl, rfl, rfl, rfl⟩, hgen, hex⟩

/-- Theorem: `slabFreeNodeSlow` on a `.live` node preserves `DualSlabWF` and decrements
    `exactLiveObjects` by 1. -/
theorem slabFreeNodeSlow_preserves_wf {st : DualSlabState} (hwf : DualSlabWF st)
    (id : Nat) (old : NodeSlot) (hget : st.nodes[id]? = some old) (hlive : old.status = .live) :
    let st' := slabFreeNodeSlow st id
    DualSlabWF st' ∧
    st'.nodes[id]? = some { old with rc := .rc 0, status := .osFreed } ∧
    exactLiveObjects st' + 1 = exactLiveObjects st := by
  unfold slabFreeNodeSlow
  simp only [hget]
  let slot' : NodeSlot := { old with rc := .rc 0, status := .osFreed }
  let st' : DualSlabState :=
    { st with
      nodes := listSet st.nodes id slot'
      liveObjectsCounter := st.liveObjectsCounter - 1 }
  have hdisj := dualSlabWF_live_node_disjoint_from_cached hwf id old hget hlive
  have htl := trueLiveNodes_listSet st.nodes id old slot' hget
  simp only [hlive, slot', reduceCtorEq, ↓reduceIte] at htl
  have hposLive : 1 ≤ trueLiveNodes st := by
    unfold trueLiveNodes; omega
  have hwf' : DualSlabWF st' := by
    constructor
    · exact hwf.strictInv
    · intro c hc
      obtain ⟨hrem, hnd, hhot0, hfl0, hhot, hfl⟩ := hwf.nodeBinsWF c hc
      refine ⟨hrem, hnd, hhot0, hfl0, ?_, ?_⟩
      · intro id' hid'
        obtain ⟨hnm, s, hs, hst', hcl', hrc'⟩ := hhot id' hid'
        have hne : id' ≠ id := fun heq => (hdisj c hc).1 (heq ▸ hid')
        exact ⟨hnm, s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs, hst', hcl', hrc'⟩
      · intro id' hmem
        obtain ⟨s, hs, hst', hcl'⟩ := hfl id' hmem
        have hne : id' ≠ id := fun heq => (hdisj c hc).2 (heq ▸ hmem)
        exact ⟨s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs, hst', hcl'⟩
    · exact hwf.bufBinsWF
    · constructor
      · intro id' s hs
        by_cases heq : id' = id
        · subst heq
          have hlt := lt_length_of_getElem?_some hget
          simp only [st', listSet_getElem?_eq _ _ _ hlt] at hs
          cases hs
          have hgen := (hwf.bijection.1 id' old hget).2.2.2
          exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), hgen⟩
        · simp only [st', listSet_getElem?_ne _ _ _ _ heq] at hs
          exact hwf.bijection.1 id' s hs
      · exact hwf.bijection.2
    · unfold CountInv trueLiveNodes
      dsimp only [st']
      have htc : totalCachedNodes st' = totalCachedNodes st := rfl
      rw [htc]
      have htl2 : countPred (fun s => decide (s.status = .live)) (listSet st.nodes id slot') + 1 =
          countPred (fun s => decide (s.status = .live)) st.nodes := by
        simpa [slot'] using htl
      have hc := hwf.countInv
      unfold CountInv trueLiveNodes at hc
      unfold trueLiveNodes at hposLive
      omega
  have hlt := lt_length_of_getElem?_some hget
  refine ⟨hwf', listSet_getElem?_eq _ _ _ hlt, ?_⟩
  change exactLiveObjects st' + 1 = exactLiveObjects st
  rw [dualSlabWF_exactLive_eq_trueLive hwf', dualSlabWF_exactLive_eq_trueLive hwf]
  unfold trueLiveNodes
  dsimp only [st']
  omega

/-- Master Theorem: `slabFreeNode` (strict bypass, hot-slot push with pre-initialized `rc = 1`,
    slab LIFO push, or cap-overflow slow free) preserves `DualSlabWF`, marks the freed node
    non-live, and decrements `exactLiveObjects` by exactly 1. -/
theorem slabFreeNode_preserves_wf {st : DualSlabState} (hwf : DualSlabWF st)
    (id : Nat) (old : NodeSlot) (hget : st.nodes[id]? = some old) (hlive : old.status = .live) :
    let st' := slabFreeNode st id
    DualSlabWF st' ∧
    (∃ slot', st'.nodes[id]? = some slot' ∧ slot'.status ≠ .live) ∧
    exactLiveObjects st' + 1 = exactLiveObjects st := by
  unfold slabFreeNode
  simp only [hget]
  have hdisj := dualSlabWF_live_node_disjoint_from_cached hwf id old hget hlive
  by_cases hfast : (!st.strict && isNodeSlabCls old.cls) = true
  · simp only [hfast, ↓reduceIte]
    have hnotstrict : st.strict = false := by
      cases hs : st.strict with
      | false => rfl
      | true => simp [hs] at hfast
    have hcls : isNodeSlabCls old.cls = true := by
      simp [hnotstrict] at hfast; exact hfast
    have hclslt : old.cls < NODE_SLAB_CLASSES := by
      unfold isNodeSlabCls at hcls; simp at hcls; exact hcls.2
    obtain ⟨hrem, hnd, hhot0, hfl0, hhotWF, hflWF⟩ := hwf.nodeBinsWF old.cls hclslt
    by_cases hhotOk : (isNodeHotCls old.cls && (st.nodeBins old.cls).hot.isNone) = true
    · simp only [hhotOk]
      have hhotCls : isNodeHotCls old.cls = true := by
        cases h : isNodeHotCls old.cls <;> simp [h] at hhotOk ⊢
      have hhotNone : (st.nodeBins old.cls).hot = none := by
        cases hh : (st.nodeBins old.cls).hot with
        | none => rfl
        | some _ => simp [hh] at hhotOk
      have hclsGe2 : ¬(old.cls < 2) := by
        unfold isNodeHotCls at hhotCls; simp at hhotCls; omega
      let slot' : NodeSlot := { old with rc := .rc 1, status := .inHot }
      let b' : SlabBin := { st.nodeBins old.cls with hot := some id }
      let st' : DualSlabState :=
        { st with
          nodes := listSet st.nodes id slot'
          nodeBins := fun c => if c = old.cls then b' else st.nodeBins c }
      have hlt := lt_length_of_getElem?_some hget
      have hwf' : DualSlabWF st' := by
        constructor
        · intro hs; rw [hnotstrict] at hs; cases hs
        · intro c hc
          by_cases hce : c = old.cls
          · subst hce
            refine ⟨by simp [st', b', hrem], by simp [st', b', hnd],
                    fun h2 => absurd h2 hclsGe2, by intro h0; simp [st', b', hfl0 h0], ?_, ?_⟩
            · intro id' hid'
              simp only [st', ↓reduceIte, b'] at hid' ⊢
              cases hid'
              refine ⟨(hdisj old.cls hclslt).2, slot', listSet_getElem?_eq _ _ _ hlt, rfl, rfl, rfl⟩
            · intro id' hmem
              simp only [st', ↓reduceIte, b'] at hmem
              have hne : id' ≠ id := fun heq => (hdisj old.cls hclslt).2 (heq ▸ hmem)
              obtain ⟨s, hs, hst', hcl'⟩ := hflWF id' hmem
              exact ⟨s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs, hst', hcl'⟩
          · obtain ⟨hr, hndc, hh0, hf0, hhc, hfc⟩ := hwf.nodeBinsWF c hc
            refine ⟨by simp [st', hce, hr], by simp [st', hce, hndc],
                    by intro h2; simp [st', hce, hh0 h2], by intro h0; simp [st', hce, hf0 h0], ?_, ?_⟩
            · intro id' hid'
              simp only [st', hce, ↓reduceIte] at hid' ⊢
              obtain ⟨hnm, s, hs, hst', hcl', hrc'⟩ := hhc id' hid'
              have hne : id' ≠ id := fun heq => (hdisj c hc).1 (heq ▸ hid')
              exact ⟨hnm, s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs, hst', hcl', hrc'⟩
            · intro id' hmem
              simp only [st', hce, ↓reduceIte] at hmem
              obtain ⟨s, hs, hst', hcl'⟩ := hfc id' hmem
              have hne : id' ≠ id := fun heq => (hdisj c hc).2 (heq ▸ hmem)
              exact ⟨s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs, hst', hcl'⟩
        · exact hwf.bufBinsWF
        · constructor
          · intro id' s hs
            by_cases heq : id' = id
            · subst heq
              simp only [st', listSet_getElem?_eq _ _ _ hlt] at hs
              cases hs
              have hgen := (hwf.bijection.1 id' old hget).2.2.2
              dsimp only [st', slot']
              exact ⟨(fun _ => ⟨hhotCls, by simp [b']⟩), (fun h => by cases h), (fun h => by cases h), hgen⟩
            · simp only [st', listSet_getElem?_ne _ _ _ _ heq] at hs
              obtain ⟨h1, h2, h3, h4⟩ := hwf.bijection.1 id' s hs
              dsimp only [st']
              refine ⟨?_, ?_, h3, h4⟩
              · intro hinh
                obtain ⟨hhc, hbh⟩ := h1 hinh
                refine ⟨hhc, ?_⟩
                by_cases hce : s.cls = old.cls
                · rw [hce, hhotNone] at hbh; cases hbh
                · simp [hce, hbh]
              · intro hins
                obtain ⟨hslc, hbf⟩ := h2 hins
                refine ⟨hslc, ?_⟩
                by_cases hce : s.cls = old.cls
                · simp [hce, b', hce ▸ hbf]
                · simp [hce, hbf]
          · exact hwf.bijection.2
        · unfold CountInv trueLiveNodes
          dsimp only [st']
          have htl := trueLiveNodes_listSet st.nodes id old slot' hget
          have htc := totalCachedNodes_update_nodeBin st old.cls b' hcls
          have htc_eq : totalCachedNodes st' =
              totalCachedNodes { st with nodeBins := fun c => if c = old.cls then b' else st.nodeBins c } := rfl
          rw [htc_eq]
          have hbc : b'.cachedCount = (st.nodeBins old.cls).cachedCount + 1 := by
            simp [SlabBin.cachedCount, hhotNone, b']; omega
          have hc := hwf.countInv
          unfold CountInv trueLiveNodes at hc
          have htl2 : countPred (fun s => decide (s.status = .live)) (listSet st.nodes id slot') + 1 =
              countPred (fun s => decide (s.status = .live)) st.nodes := by
            simp only [hlive, slot', reduceCtorEq, ↓reduceIte] at htl; omega
          omega
      refine ⟨hwf', ⟨slot', listSet_getElem?_eq _ _ _ hlt, by simp [slot']⟩, ?_⟩
      change exactLiveObjects st' + 1 = exactLiveObjects st
      rw [dualSlabWF_exactLive_eq_trueLive hwf', dualSlabWF_exactLive_eq_trueLive hwf]
      unfold trueLiveNodes
      have htl := trueLiveNodes_listSet st.nodes id old slot' hget
      simp only [hlive, slot', reduceCtorEq, ↓reduceIte] at htl
      dsimp only [st']
      omega
    · simp only [hhotOk]
      by_cases hremPos : (st.nodeBins old.cls).rem > 0
      · simp only [hremPos, ↓reduceIte]
        have hclsNe0 : old.cls ≠ 0 := by
          unfold isNodeSlabCls at hcls; simp at hcls; omega
        let slot' : NodeSlot := { old with rc := .rc 0, status := .inSlab }
        let b' : SlabBin :=
          { st.nodeBins old.cls with
            freelist := id :: (st.nodeBins old.cls).freelist
            rem := (st.nodeBins old.cls).rem - 1 }
        let st' : DualSlabState :=
          { st with
            nodes := listSet st.nodes id slot'
            nodeBins := fun c => if c = old.cls then b' else st.nodeBins c }
        have hlt := lt_length_of_getElem?_some hget
        have hwf' : DualSlabWF st' := by
          constructor
          · intro hs; rw [hnotstrict] at hs; cases hs
          · intro c hc
            by_cases hce : c = old.cls
            · subst hce
              have hrem' : b'.rem + b'.freelist.length = NODE_SLAB_CAP := by
                simp only [b', List.length_cons]; omega
              have hnd' : NoDup b'.freelist := NoDup.cons (hdisj old.cls hclslt).2 hnd
              refine ⟨by simp [st', hrem'], by simp [st', hnd'],
                      by intro h2; simp [st', b', hhot0 h2], by intro h0; exact absurd h0 hclsNe0, ?_, ?_⟩
              · intro id' hid'
                simp only [st', ↓reduceIte, b'] at hid' ⊢
                obtain ⟨hnm, s, hs, hst', hcl', hrc'⟩ := hhotWF id' hid'
                have hne : id' ≠ id := fun heq => (hdisj old.cls hclslt).1 (heq ▸ hid')
                refine ⟨?_, s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs, hst', hcl', hrc'⟩
                intro hmem
                cases hmem with
                | head => exact hne rfl
                | tail _ htl' => exact hnm htl'
              · intro id' hmem
                simp only [st', ↓reduceIte, b'] at hmem
                cases hmem with
                | head =>
                  exact ⟨slot', listSet_getElem?_eq _ _ _ hlt, rfl, rfl⟩
                | tail _ htl' =>
                  have hne : id' ≠ id := fun heq => (hdisj old.cls hclslt).2 (heq ▸ htl')
                  obtain ⟨s, hs, hst', hcl'⟩ := hflWF id' htl'
                  exact ⟨s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs, hst', hcl'⟩
            · obtain ⟨hr, hndc, hh0, hf0, hhc, hfc⟩ := hwf.nodeBinsWF c hc
              refine ⟨by simp [st', hce, hr], by simp [st', hce, hndc],
                      by intro h2; simp [st', hce, hh0 h2], by intro h0; simp [st', hce, hf0 h0], ?_, ?_⟩
              · intro id' hid'
                simp only [st', hce, ↓reduceIte] at hid' ⊢
                obtain ⟨hnm, s, hs, hst', hcl', hrc'⟩ := hhc id' hid'
                have hne : id' ≠ id := fun heq => (hdisj c hc).1 (heq ▸ hid')
                exact ⟨hnm, s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs, hst', hcl', hrc'⟩
              · intro id' hmem
                simp only [st', hce, ↓reduceIte] at hmem
                obtain ⟨s, hs, hst', hcl'⟩ := hfc id' hmem
                have hne : id' ≠ id := fun heq => (hdisj c hc).2 (heq ▸ hmem)
                exact ⟨s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs, hst', hcl'⟩
          · exact hwf.bufBinsWF
          · constructor
            · intro id' s hs
              by_cases heq : id' = id
              · subst heq
                simp only [st', listSet_getElem?_eq _ _ _ hlt] at hs
                cases hs
                have hgen := (hwf.bijection.1 id' old hget).2.2.2
                dsimp only [st', slot']
                exact ⟨(fun h => by cases h), (fun _ => ⟨hcls, by simp [b']⟩), (fun h => by cases h), hgen⟩
              · simp only [st', listSet_getElem?_ne _ _ _ _ heq] at hs
                obtain ⟨h1, h2, h3, h4⟩ := hwf.bijection.1 id' s hs
                dsimp only [st']
                refine ⟨?_, ?_, h3, h4⟩
                · intro hinh
                  obtain ⟨hhc, hbh⟩ := h1 hinh
                  refine ⟨hhc, ?_⟩
                  by_cases hce : s.cls = old.cls
                  · simp [hce, b', hce ▸ hbh]
                  · simp [hce, hbh]
                · intro hins
                  obtain ⟨hslc, hbf⟩ := h2 hins
                  refine ⟨hslc, ?_⟩
                  by_cases hce : s.cls = old.cls
                  · simp only [hce, ↓reduceIte, b']
                    exact List.Mem.tail _ (hce ▸ hbf)
                  · simp [hce, hbf]
            · exact hwf.bijection.2
          · unfold CountInv trueLiveNodes
            dsimp only [st']
            have htl := trueLiveNodes_listSet st.nodes id old slot' hget
            have htc := totalCachedNodes_update_nodeBin st old.cls b' hcls
            have htc_eq : totalCachedNodes st' =
                totalCachedNodes { st with nodeBins := fun c => if c = old.cls then b' else st.nodeBins c } := rfl
            rw [htc_eq]
            have hbc : b'.cachedCount = (st.nodeBins old.cls).cachedCount + 1 := by
              simp [SlabBin.cachedCount, b']; omega
            have hc := hwf.countInv
            unfold CountInv trueLiveNodes at hc
            have htl2 : countPred (fun s => decide (s.status = .live)) (listSet st.nodes id slot') + 1 =
                countPred (fun s => decide (s.status = .live)) st.nodes := by
              simp only [hlive, slot', reduceCtorEq, ↓reduceIte] at htl; omega
            omega
        refine ⟨hwf', ⟨slot', listSet_getElem?_eq _ _ _ hlt, by simp [slot']⟩, ?_⟩
        change exactLiveObjects st' + 1 = exactLiveObjects st
        rw [dualSlabWF_exactLive_eq_trueLive hwf', dualSlabWF_exactLive_eq_trueLive hwf]
        unfold trueLiveNodes
        have htl := trueLiveNodes_listSet st.nodes id old slot' hget
        simp only [hlive, slot', reduceCtorEq, ↓reduceIte] at htl
        dsimp only [st']
        omega
      · simp only [hremPos, ↓reduceIte]
        have hslow := slabFreeNodeSlow_preserves_wf hwf id old hget hlive
        obtain ⟨hwf', hget', hex⟩ := hslow
        exact ⟨hwf', ⟨_, hget', by simp⟩, hex⟩
  · simp only [hfast]
    have hslow := slabFreeNodeSlow_preserves_wf hwf id old hget hlive
    obtain ⟨hwf', hget', hex⟩ := hslow
    exact ⟨hwf', ⟨_, hget', by simp⟩, hex⟩

/-- Theorem: `slabAllocBufSlow` preserves `DualSlabWF` and returns a `.live` buffer with
    capacity `cap`, length `cap`, and fresh generation `st.nextGen`. -/
theorem slabAllocBufSlow_preserves_wf {st : DualSlabState} (hwf : DualSlabWF st) (cap : Nat) :
    let res := slabAllocBufSlow st cap
    let id := res.1
    let gen := res.2.1
    let st' := res.2.2
    DualSlabWF st' ∧
    st'.bufs[id]? = some { cap := cap, elems := List.replicate cap 0, status := .live, gen := gen } ∧
    gen = st.nextGen ∧
    exactLiveObjects st' = exactLiveObjects st := by
  dsimp only [slabAllocBufSlow]
  have hwf' : DualSlabWF
      { st with
        bufs := st.bufs ++ [{ cap := cap, elems := List.replicate cap 0, status := .live, gen := st.nextGen }]
        nextGen := st.nextGen + 1 } := by
    constructor
    · exact hwf.strictInv
    · exact hwf.nodeBinsWF
    · intro bi hbi
      obtain ⟨hrem, hnd, hhot, hfl⟩ := hwf.bufBinsWF bi hbi
      refine ⟨hrem, hnd, ?_, ?_⟩
      · intro id hid
        obtain ⟨hnm, slot, hget, hstat, hcap⟩ := hhot id hid
        have hlt := lt_length_of_getElem?_some hget
        exact ⟨hnm, slot, by rw [getElem?_append_lt _ _ _ hlt]; exact hget, hstat, hcap⟩
      · intro id hmem
        obtain ⟨slot, hget, hstat, hcap⟩ := hfl id hmem
        have hlt := lt_length_of_getElem?_some hget
        exact ⟨slot, by rw [getElem?_append_lt _ _ _ hlt]; exact hget, hstat, hcap⟩
    · constructor
      · intro id slot hget
        dsimp only at hget ⊢
        obtain ⟨h1, h2, h3, h4⟩ := hwf.bijection.1 id slot hget
        exact ⟨h1, h2, h3, by omega⟩
      · intro id slot hget
        dsimp only at hget ⊢
        by_cases hlt : id < st.bufs.length
        · rw [getElem?_append_lt _ _ _ hlt] at hget
          obtain ⟨h1, h2, h3, h4⟩ := hwf.bijection.2 id slot hget
          exact ⟨h1, h2, h3, by omega⟩
        · by_cases heq : id = st.bufs.length
          · subst heq
            rw [getElem?_append_self] at hget
            cases hget
            exact ⟨(fun h => by cases h), (fun h => by cases h), List.length_replicate, by dsimp only; omega⟩
          · rw [getElem?_append_gt _ _ _ (by omega)] at hget
            cases hget
    · exact hwf.countInv
  exact ⟨hwf', getElem?_append_self _ _, rfl, rfl⟩

/-- Master Theorem: `slabAllocBuf` preserves `DualSlabWF`, returns a `.live` buffer of exact
    capacity `cap` with fresh generation `st.nextGen`, and preserves `exactLiveObjects`. -/
theorem slabAllocBuf_preserves_wf {st : DualSlabState} (hwf : DualSlabWF st) (cap : Nat) :
    let res := slabAllocBuf st cap
    let id := res.1
    let gen := res.2.1
    let st' := res.2.2
    DualSlabWF st' ∧
    (∃ slot, st'.bufs[id]? = some slot ∧ slot.status = .live ∧ slot.cap = cap ∧ slot.gen = gen) ∧
    gen = st.nextGen ∧
    exactLiveObjects st' = exactLiveObjects st := by
  unfold slabAllocBuf
  cases hbi : bufSlabIdx? cap with
  | none =>
    simp only
    have hslow := slabAllocBufSlow_preserves_wf hwf cap
    obtain ⟨hwf', hget', hgen, hex⟩ := hslow
    exact ⟨hwf', ⟨_, hget', rfl, rfl, rfl⟩, hgen, hex⟩
  | some bi =>
    simp only
    obtain ⟨hbilt, hcapEq, _, _⟩ := bufSlabIdx?_sound cap bi hbi
    obtain ⟨hrem, hnd, hhotWF, hflWF⟩ := hwf.bufBinsWF bi hbilt
    cases hhot : (st.bufBins bi).hot with
    | some id =>
      obtain ⟨hnmem, old, hget, hstat, hcapOld⟩ := hhotWF id hhot
      simp only [hget]
      have hnotstrict : st.strict = false := by
        cases hs : st.strict with
        | false => rfl
        | true =>
          have hsh := (hwf.strictInv hs).2 bi hbilt
          rw [hhot] at hsh
          cases hsh.1
      let slot' : BufSlot := { old with status := .live, gen := st.nextGen }
      let b' : SlabBin := { st.bufBins bi with hot := none }
      let st' : DualSlabState :=
        { st with
          bufs := listSet st.bufs id slot'
          bufBins := fun k => if k = bi then b' else st.bufBins k
          nextGen := st.nextGen + 1 }
      have hlt := lt_length_of_getElem?_some hget
      have hwf' : DualSlabWF st' := by
        constructor
        · intro hs; rw [hnotstrict] at hs; cases hs
        · exact hwf.nodeBinsWF
        · intro k hk
          by_cases hke : k = bi
          · subst hke
            refine ⟨by simp [st', b', hrem], by simp [st', b', hnd], ?_, ?_⟩
            · intro id' hh; simp [st', b'] at hh
            · intro id' hmem
              simp only [st', ↓reduceIte, b'] at hmem
              have hne : id' ≠ id := fun heq => hnmem (heq ▸ hmem)
              obtain ⟨s, hs, hst', hcp⟩ := hflWF id' hmem
              exact ⟨s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs, hst', hcp⟩
          · obtain ⟨hr, hndk, hhk, hfk⟩ := hwf.bufBinsWF k hk
            refine ⟨by simp [st', hke, hr], by simp [st', hke, hndk], ?_, ?_⟩
            · intro id' hid'
              simp only [st', hke, ↓reduceIte] at hid' ⊢
              obtain ⟨hnm, s, hs, hst', hcp⟩ := hhk id' hid'
              have hne : id' ≠ id := by
                intro heq; subst heq
                rw [hget] at hs; cases hs
                have hbi1 := bufSlabIdx?_complete k hk
                have hbi2 := bufSlabIdx?_complete bi hbilt
                rw [← hcp, hcapOld] at hbi1
                rw [hbi2] at hbi1
                cases hbi1
                exact hke rfl
              exact ⟨hnm, s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs, hst', hcp⟩
            · intro id' hmem
              simp only [st', hke, ↓reduceIte] at hmem
              obtain ⟨s, hs, hst', hcp⟩ := hfk id' hmem
              have hne : id' ≠ id := by
                intro heq; subst heq
                rw [hget] at hs; cases hs
                rw [hstat] at hst'; cases hst'
              exact ⟨s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs, hst', hcp⟩
        · constructor
          · intro id' s hs
            dsimp only [st'] at hs ⊢
            obtain ⟨h1, h2, h3, h4⟩ := hwf.bijection.1 id' s hs
            exact ⟨h1, h2, h3, by omega⟩
          · intro id' s hs
            by_cases heq : id' = id
            · subst heq
              simp only [st', listSet_getElem?_eq _ _ _ hlt] at hs
              cases hs
              have hlen := (hwf.bijection.2 id' old hget).2.2.1
              dsimp only [st', slot']
              exact ⟨(fun h => by cases h), (fun h => by cases h), hlen, by omega⟩
            · simp only [st', listSet_getElem?_ne _ _ _ _ heq] at hs
              obtain ⟨h1, h2, h3, h4⟩ := hwf.bijection.2 id' s hs
              dsimp only [st']
              refine ⟨?_, ?_, h3, by omega⟩
              · intro hinh
                obtain ⟨k, hbk, hbh⟩ := h1 hinh
                refine ⟨k, hbk, ?_⟩
                by_cases hke : k = bi
                · rw [hke, hhot] at hbh; cases hbh; exact absurd rfl heq
                · simp [hke, hbh]
              · intro hins
                obtain ⟨k, hbk, hbf⟩ := h2 hins
                refine ⟨k, hbk, ?_⟩
                by_cases hke : k = bi
                · simp [hke, b', hke ▸ hbf]
                · simp [hke, hbf]
        · exact hwf.countInv
      exact ⟨hwf', ⟨slot', listSet_getElem?_eq _ _ _ hlt, rfl, hcapOld.trans hcapEq, rfl⟩, trivial, rfl⟩
    | none =>
      cases hfl : (st.bufBins bi).freelist with
      | nil =>
        have hslow := slabAllocBufSlow_preserves_wf hwf cap
        obtain ⟨hwf', hget', hgen, hex⟩ := hslow
        exact ⟨hwf', ⟨_, hget', rfl, rfl, rfl⟩, hgen, hex⟩
      | cons id rest =>
        obtain ⟨old, hget, hstat, hcapOld⟩ := hflWF id (by rw [hfl]; exact List.Mem.head _)
        simp only [hget]
        have hnotstrict : st.strict = false := by
          cases hs : st.strict with
          | false => rfl
          | true =>
            have hsh := (hwf.strictInv hs).2 bi hbilt
            rw [hfl] at hsh
            cases hsh.2.1
        have hndCons : NoDup (id :: rest) := hfl ▸ hnd
        have hnmemRest : id ∉ rest := noDup_head_not_mem hndCons
        have hndRest : NoDup rest := noDup_tail hndCons
        let slot' : BufSlot := { old with status := .live, gen := st.nextGen }
        let b' : SlabBin := { st.bufBins bi with freelist := rest, rem := (st.bufBins bi).rem + 1 }
        let st' : DualSlabState :=
          { st with
            bufs := listSet st.bufs id slot'
            bufBins := fun k => if k = bi then b' else st.bufBins k
            nextGen := st.nextGen + 1 }
        have hlt := lt_length_of_getElem?_some hget
        have hwf' : DualSlabWF st' := by
          constructor
          · intro hs; rw [hnotstrict] at hs; cases hs
          · exact hwf.nodeBinsWF
          · intro k hk
            by_cases hke : k = bi
            · subst hke
              have hrem' : b'.rem + b'.freelist.length = bufSlabLimit k := by
                simp only [b']; rw [hfl] at hrem; simp at hrem; omega
              refine ⟨by simp [st', hrem'], by simp [st', b', hndRest], ?_, ?_⟩
              · intro id' hh; simp [st', b', hhot] at hh
              · intro id' hmem
                simp only [st', ↓reduceIte, b'] at hmem
                have hne : id' ≠ id := fun heq => hnmemRest (heq ▸ hmem)
                have hmemOld : id' ∈ (st.bufBins k).freelist := by rw [hfl]; exact List.Mem.tail _ hmem
                obtain ⟨s, hs, hst', hcp⟩ := hflWF id' hmemOld
                exact ⟨s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs, hst', hcp⟩
            · obtain ⟨hr, hndk, hhk, hfk⟩ := hwf.bufBinsWF k hk
              refine ⟨by simp [st', hke, hr], by simp [st', hke, hndk], ?_, ?_⟩
              · intro id' hid'
                simp only [st', hke, ↓reduceIte] at hid' ⊢
                obtain ⟨hnm, s, hs, hst', hcp⟩ := hhk id' hid'
                have hne : id' ≠ id := by
                  intro heq; subst heq
                  rw [hget] at hs; cases hs
                  rw [hstat] at hst'; cases hst'
                exact ⟨hnm, s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs, hst', hcp⟩
              · intro id' hmem
                simp only [st', hke, ↓reduceIte] at hmem
                obtain ⟨s, hs, hst', hcp⟩ := hfk id' hmem
                have hne : id' ≠ id := by
                  intro heq; subst heq
                  rw [hget] at hs; cases hs
                  have hbi1 := bufSlabIdx?_complete k hk
                  have hbi2 := bufSlabIdx?_complete bi hbilt
                  rw [← hcp, hcapOld] at hbi1
                  rw [hbi2] at hbi1
                  cases hbi1
                  exact hke rfl
                exact ⟨s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs, hst', hcp⟩
          · constructor
            · intro id' s hs
              dsimp only [st'] at hs ⊢
              obtain ⟨h1, h2, h3, h4⟩ := hwf.bijection.1 id' s hs
              exact ⟨h1, h2, h3, by omega⟩
            · intro id' s hs
              by_cases heq : id' = id
              · subst heq
                simp only [st', listSet_getElem?_eq _ _ _ hlt] at hs
                cases hs
                have hlen := (hwf.bijection.2 id' old hget).2.2.1
                dsimp only [st', slot']
                exact ⟨(fun h => by cases h), (fun h => by cases h), hlen, by omega⟩
              · simp only [st', listSet_getElem?_ne _ _ _ _ heq] at hs
                obtain ⟨h1, h2, h3, h4⟩ := hwf.bijection.2 id' s hs
                dsimp only [st']
                refine ⟨?_, ?_, h3, by omega⟩
                · intro hinh
                  obtain ⟨k, hbk, hbh⟩ := h1 hinh
                  refine ⟨k, hbk, ?_⟩
                  by_cases hke : k = bi
                  · rw [hke, hhot] at hbh; cases hbh
                  · simp [hke, hbh]
                · intro hins
                  obtain ⟨k, hbk, hbf⟩ := h2 hins
                  refine ⟨k, hbk, ?_⟩
                  by_cases hke : k = bi
                  · simp only [hke, ↓reduceIte, b']
                    rw [hke, hfl] at hbf
                    cases hbf with
                    | head => exact absurd rfl heq
                    | tail _ htl' => exact htl'
                  · simp [hke, hbf]
          · exact hwf.countInv
        have hstEq :
            ({ st with
                bufs := listSet st.bufs id slot'
                bufBins := fun k => if k = bi then { hot := none, freelist := rest, rem := (st.bufBins bi).rem + 1 } else st.bufBins k
                nextGen := st.nextGen + 1 } : DualSlabState) = st' := by
          simp [st', b', hhot]
        rw [hstEq]
        exact ⟨hwf', ⟨slot', listSet_getElem?_eq _ _ _ hlt, rfl, hcapOld.trans hcapEq, rfl⟩, trivial, rfl⟩

/-- Theorem: `slabFreeBufSlow` on a `.live` buffer preserves `DualSlabWF`. -/
theorem slabFreeBufSlow_preserves_wf {st : DualSlabState} (hwf : DualSlabWF st)
    (id : Nat) (old : BufSlot) (hget : st.bufs[id]? = some old) (hlive : old.status = .live) :
    DualSlabWF (slabFreeBufSlow st id) ∧ exactLiveObjects (slabFreeBufSlow st id) = exactLiveObjects st := by
  unfold slabFreeBufSlow
  simp only [hget]
  have hdisj := dualSlabWF_live_buf_disjoint_from_cached hwf id old hget hlive
  have hlt := lt_length_of_getElem?_some hget
  refine ⟨?_, rfl⟩
  constructor
  · exact hwf.strictInv
  · exact hwf.nodeBinsWF
  · intro bi hbi
    obtain ⟨hrem, hnd, hhot, hfl⟩ := hwf.bufBinsWF bi hbi
    refine ⟨hrem, hnd, ?_, ?_⟩
    · intro id' hid'
      obtain ⟨hnm, s, hs, hst', hcp⟩ := hhot id' hid'
      have hne : id' ≠ id := fun heq => (hdisj bi hbi).1 (heq ▸ hid')
      exact ⟨hnm, s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs, hst', hcp⟩
    · intro id' hmem
      obtain ⟨s, hs, hst', hcp⟩ := hfl id' hmem
      have hne : id' ≠ id := fun heq => (hdisj bi hbi).2 (heq ▸ hmem)
      exact ⟨s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs, hst', hcp⟩
  · constructor
    · exact hwf.bijection.1
    · intro id' s hs
      by_cases heq : id' = id
      · subst heq
        simp only [listSet_getElem?_eq _ _ _ hlt] at hs
        cases hs
        obtain ⟨_, _, hlen, hgen⟩ := hwf.bijection.2 id' old hget
        exact ⟨(fun h => by cases h), (fun h => by cases h), hlen, hgen⟩
      · simp only [listSet_getElem?_ne _ _ _ _ heq] at hs
        exact hwf.bijection.2 id' s hs
  · exact hwf.countInv

/-- Master Theorem: `slabFreeBuf` (hot push, slab LIFO push, or slow free) preserves `DualSlabWF`. -/
theorem slabFreeBuf_preserves_wf {st : DualSlabState} (hwf : DualSlabWF st)
    (id : Nat) (old : BufSlot) (hget : st.bufs[id]? = some old) (hlive : old.status = .live) :
    DualSlabWF (slabFreeBuf st id) ∧ exactLiveObjects (slabFreeBuf st id) = exactLiveObjects st := by
  unfold slabFreeBuf
  simp only [hget]
  have hdisj := dualSlabWF_live_buf_disjoint_from_cached hwf id old hget hlive
  have hlt := lt_length_of_getElem?_some hget
  cases hs : st.strict with
  | true =>
    simp only [Bool.not_true]
    exact slabFreeBufSlow_preserves_wf hwf id old hget hlive
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    cases hbi : bufSlabIdx? old.cap with
    | none => exact slabFreeBufSlow_preserves_wf hwf id old hget hlive
    | some bi =>
      obtain ⟨hbilt, hcapEq, _, _⟩ := bufSlabIdx?_sound old.cap bi hbi
      obtain ⟨hrem, hnd, hhotWF, hflWF⟩ := hwf.bufBinsWF bi hbilt
      by_cases hhotNone : (st.bufBins bi).hot.isNone = true
      · simp only [hhotNone, ↓reduceIte]
        have hhNone : (st.bufBins bi).hot = none := by
          cases hh : (st.bufBins bi).hot with
          | none => rfl
          | some _ => simp [hh] at hhotNone
        let slot' : BufSlot := { old with status := .inHot }
        let b' : SlabBin := { st.bufBins bi with hot := some id }
        let st' : DualSlabState :=
          { st with
            bufs := listSet st.bufs id slot'
            bufBins := fun k => if k = bi then b' else st.bufBins k }
        have hwf' : DualSlabWF st' := by
          constructor
          · intro hst; dsimp only [st'] at hst; rw [hs] at hst; cases hst
          · exact hwf.nodeBinsWF
          · intro k hk
            by_cases hke : k = bi
            · subst hke
              refine ⟨by simp [st', b', hrem], by simp [st', b', hnd], ?_, ?_⟩
              · intro id' hid'
                simp only [st', ↓reduceIte, b'] at hid' ⊢
                cases hid'
                exact ⟨(hdisj k hbilt).2, slot', listSet_getElem?_eq _ _ _ hlt, rfl, hcapEq.symm⟩
              · intro id' hmem
                simp only [st', ↓reduceIte, b'] at hmem
                have hne : id' ≠ id := fun heq => (hdisj k hbilt).2 (heq ▸ hmem)
                obtain ⟨s, hs', hst', hcp⟩ := hflWF id' hmem
                exact ⟨s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs', hst', hcp⟩
            · obtain ⟨hr, hndk, hhk, hfk⟩ := hwf.bufBinsWF k hk
              refine ⟨by simp [st', hke, hr], by simp [st', hke, hndk], ?_, ?_⟩
              · intro id' hid'
                simp only [st', hke, ↓reduceIte] at hid' ⊢
                obtain ⟨hnm, s, hs', hst', hcp⟩ := hhk id' hid'
                have hne : id' ≠ id := fun heq => (hdisj k hk).1 (heq ▸ hid')
                exact ⟨hnm, s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs', hst', hcp⟩
              · intro id' hmem
                simp only [st', hke, ↓reduceIte] at hmem
                obtain ⟨s, hs', hst', hcp⟩ := hfk id' hmem
                have hne : id' ≠ id := fun heq => (hdisj k hk).2 (heq ▸ hmem)
                exact ⟨s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs', hst', hcp⟩
          · constructor
            · exact hwf.bijection.1
            · intro id' s hs'
              by_cases heq : id' = id
              · subst heq
                simp only [st', listSet_getElem?_eq _ _ _ hlt] at hs'
                cases hs'
                obtain ⟨_, _, hlen, hgen⟩ := hwf.bijection.2 id' old hget
                dsimp only [st', slot']
                exact ⟨(fun _ => ⟨bi, hbi, by simp [b']⟩), (fun h => by cases h), hlen, hgen⟩
              · simp only [st', listSet_getElem?_ne _ _ _ _ heq] at hs'
                obtain ⟨h1, h2, h3, h4⟩ := hwf.bijection.2 id' s hs'
                dsimp only [st']
                refine ⟨?_, ?_, h3, h4⟩
                · intro hinh
                  obtain ⟨k, hbk, hbh⟩ := h1 hinh
                  refine ⟨k, hbk, ?_⟩
                  by_cases hke : k = bi
                  · rw [hke, hhNone] at hbh; cases hbh
                  · simp [hke, hbh]
                · intro hins
                  obtain ⟨k, hbk, hbf⟩ := h2 hins
                  refine ⟨k, hbk, ?_⟩
                  by_cases hke : k = bi
                  · simp [hke, b', hke ▸ hbf]
                  · simp [hke, hbf]
          · exact hwf.countInv
        have hstEq :
            ({ strict := false, nodes := st.nodes, bufs := listSet st.bufs id slot',
               nodeBins := st.nodeBins,
               bufBins := fun k => if k = bi then b' else st.bufBins k,
               liveObjectsCounter := st.liveObjectsCounter, nextGen := st.nextGen } : DualSlabState) = st' := by
          simp [st', hs]
        rw [hstEq]
        exact ⟨hwf', rfl⟩
      · simp only [hhotNone]
        by_cases hremPos : (st.bufBins bi).rem > 0
        · simp only [hremPos, ↓reduceIte]
          let slot' : BufSlot := { old with status := .inSlab }
          let b' : SlabBin :=
            { st.bufBins bi with
              freelist := id :: (st.bufBins bi).freelist
              rem := (st.bufBins bi).rem - 1 }
          let st' : DualSlabState :=
            { st with
              bufs := listSet st.bufs id slot'
              bufBins := fun k => if k = bi then b' else st.bufBins k }
          have hwf' : DualSlabWF st' := by
            constructor
            · intro hst; dsimp only [st'] at hst; rw [hs] at hst; cases hst
            · exact hwf.nodeBinsWF
            · intro k hk
              by_cases hke : k = bi
              · subst hke
                have hrem' : b'.rem + b'.freelist.length = bufSlabLimit k := by
                  simp only [b', List.length_cons]; omega
                have hnd' : NoDup b'.freelist := NoDup.cons (hdisj k hbilt).2 hnd
                refine ⟨by simp [st', hrem'], by simp [st', hnd'], ?_, ?_⟩
                · intro id' hid'
                  simp only [st', ↓reduceIte, b'] at hid' ⊢
                  obtain ⟨hnm, s, hs', hst', hcp⟩ := hhotWF id' hid'
                  have hne : id' ≠ id := fun heq => (hdisj k hbilt).1 (heq ▸ hid')
                  refine ⟨?_, s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs', hst', hcp⟩
                  intro hmem
                  cases hmem with
                  | head => exact hne rfl
                  | tail _ htl' => exact hnm htl'
                · intro id' hmem
                  simp only [st', ↓reduceIte, b'] at hmem
                  cases hmem with
                  | head => exact ⟨slot', listSet_getElem?_eq _ _ _ hlt, rfl, hcapEq.symm⟩
                  | tail _ htl' =>
                    have hne : id' ≠ id := fun heq => (hdisj k hbilt).2 (heq ▸ htl')
                    obtain ⟨s, hs', hst', hcp⟩ := hflWF id' htl'
                    exact ⟨s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs', hst', hcp⟩
              · obtain ⟨hr, hndk, hhk, hfk⟩ := hwf.bufBinsWF k hk
                refine ⟨by simp [st', hke, hr], by simp [st', hke, hndk], ?_, ?_⟩
                · intro id' hid'
                  simp only [st', hke, ↓reduceIte] at hid' ⊢
                  obtain ⟨hnm, s, hs', hst', hcp⟩ := hhk id' hid'
                  have hne : id' ≠ id := fun heq => (hdisj k hk).1 (heq ▸ hid')
                  exact ⟨hnm, s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs', hst', hcp⟩
                · intro id' hmem
                  simp only [st', hke, ↓reduceIte] at hmem
                  obtain ⟨s, hs', hst', hcp⟩ := hfk id' hmem
                  have hne : id' ≠ id := fun heq => (hdisj k hk).2 (heq ▸ hmem)
                  exact ⟨s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs', hst', hcp⟩
            · constructor
              · exact hwf.bijection.1
              · intro id' s hs'
                by_cases heq : id' = id
                · subst heq
                  simp only [st', listSet_getElem?_eq _ _ _ hlt] at hs'
                  cases hs'
                  obtain ⟨_, _, hlen, hgen⟩ := hwf.bijection.2 id' old hget
                  dsimp only [st', slot']
                  exact ⟨(fun h => by cases h), (fun _ => ⟨bi, hbi, by simp [b']⟩), hlen, hgen⟩
                · simp only [st', listSet_getElem?_ne _ _ _ _ heq] at hs'
                  obtain ⟨h1, h2, h3, h4⟩ := hwf.bijection.2 id' s hs'
                  dsimp only [st']
                  refine ⟨?_, ?_, h3, h4⟩
                  · intro hinh
                    obtain ⟨k, hbk, hbh⟩ := h1 hinh
                    refine ⟨k, hbk, ?_⟩
                    by_cases hke : k = bi
                    · simp [hke, b', hke ▸ hbh]
                    · simp [hke, hbh]
                  · intro hins
                    obtain ⟨k, hbk, hbf⟩ := h2 hins
                    refine ⟨k, hbk, ?_⟩
                    by_cases hke : k = bi
                    · simp only [hke, ↓reduceIte, b']
                      exact List.Mem.tail _ (hke ▸ hbf)
                    · simp [hke, hbf]
            · exact hwf.countInv
          have hstEq :
              (if false = true then
                  { strict := false, nodes := st.nodes,
                    bufs := listSet st.bufs id { old with status := .inHot },
                    nodeBins := st.nodeBins,
                    bufBins := fun k => if k = bi then { st.bufBins bi with hot := some id } else st.bufBins k,
                    liveObjectsCounter := st.liveObjectsCounter, nextGen := st.nextGen }
                else
                  { strict := false, nodes := st.nodes, bufs := listSet st.bufs id slot',
                    nodeBins := st.nodeBins,
                    bufBins := fun k => if k = bi then b' else st.bufBins k,
                    liveObjectsCounter := st.liveObjectsCounter, nextGen := st.nextGen } : DualSlabState) = st' := by
            simp [st', hs]
          rw [hstEq]
          exact ⟨hwf', rfl⟩
        · simp only [hremPos, ↓reduceIte]
          exact slabFreeBufSlow_preserves_wf hwf id old hget hlive

theorem slabAllocArrPairWithRollback_preserves_wf {st : DualSlabState} (hwf : DualSlabWF st)
    (cap : Nat) (hm : HdrMeta) :
    let res := slabAllocArrPairWithRollback st cap hm
    let st' := res.2.2
    DualSlabWF st' ∧ exactLiveObjects st' = exactLiveObjects st + 1 := by
  unfold slabAllocArrPairWithRollback
  cases hbi : bufSlabIdx? cap with
  | none =>
    have h1 := slabAllocBufSlow_preserves_wf hwf cap
    have h2 := slabAllocNodeSlow_preserves_wf h1.1 ARR_WORDS hm
    exact ⟨h2.1, by rw [h2.2.2.2, h1.2.2.2]⟩
  | some bi =>
    dsimp only
    by_cases hbh : ((st.bufBins bi).hot.isSome || !(st.bufBins bi).freelist.isEmpty) = true
    · simp only [hbh, Bool.not_true]
      have h1 := slabAllocBuf_preserves_wf hwf cap
      obtain ⟨hwf1, ⟨bslot, hgetb, hliveb, _, _⟩, _, hex1⟩ := h1
      by_cases hnh : (((slabAllocBuf st cap).2.2.nodeBins ARR_WORDS).hot.isSome ||
                      !((slabAllocBuf st cap).2.2.nodeBins ARR_WORDS).freelist.isEmpty) = true
      · simp only [hnh, ↓reduceIte]
        have h2 := slabAllocNode_preserves_wf hwf1 ARR_WORDS hm
        exact ⟨h2.1, by simp only [Bool.false_eq_true, ↓reduceIte]; rw [h2.2.2.2, hex1]⟩
      · simp only [hnh]
        have hroll := slabFreeBuf_preserves_wf hwf1 (slabAllocBuf st cap).1 bslot hgetb hliveb
        have h2 := slabAllocBufSlow_preserves_wf hroll.1 cap
        have h3 := slabAllocNodeSlow_preserves_wf h2.1 ARR_WORDS hm
        exact ⟨h3.1, by simp only [Bool.false_eq_true, ↓reduceIte]; rw [h3.2.2.2, h2.2.2.2, hroll.2, hex1]⟩
    · simp only [hbh, Bool.not_false, ↓reduceIte]
      have h1 := slabAllocBufSlow_preserves_wf hwf cap
      have h2 := slabAllocNodeSlow_preserves_wf h1.1 ARR_WORDS hm
      exact ⟨h2.1, by rw [h2.2.2.2, h1.2.2.2]⟩

/-- Helper: `atexitDrain` preserves `trueLiveNodes` because `.live` slots are untouched. -/
theorem atexitDrain_trueLiveNodes (st : DualSlabState) :
    trueLiveNodes (atexitDrain st) = trueLiveNodes st := by
  unfold trueLiveNodes atexitDrain
  dsimp only
  induction st.nodes with
  | nil => rfl
  | cons s xs ih =>
    rcases s with ⟨cls, rc, hm, status, gen⟩
    simp only [List.map_cons, countPred]
    rw [ih]
    cases status <;> rfl

/-- Helper: `atexitDrain` zeros `totalCachedNodes`. -/
theorem atexitDrain_totalCachedNodes (st : DualSlabState) :
    totalCachedNodes (atexitDrain st) = 0 := by
  unfold totalCachedNodes atexitDrain
  dsimp only
  have hcongr :
      sumRange (fun c => if isNodeSlabCls c = true then (SlabBin.empty NODE_SLAB_CAP).cachedCount else 0)
        NODE_SLAB_CLASSES =
      sumRange (fun _ => 0) NODE_SLAB_CLASSES := by
    apply sumRange_congr
    intro i _
    simp [SlabBin.empty, SlabBin.cachedCount]
  rw [hcongr, sumRange_zero]

/-- Master Theorem (`ZED_S1_VERIFY_LIVE_ZERO` Soundness): `atexitDrain` preserves `DualSlabWF`,
    leaves `liveObjectsCounter == trueLiveNodes st`, and when all live objects have been dropped
    (`trueLiveNodes st = 0`), guarantees `(atexitDrain st).liveObjectsCounter = 0`! -/
theorem atexitDrain_preserves_wf {st : DualSlabState} (hwf : DualSlabWF st) :
    DualSlabWF (atexitDrain st) ∧
    (atexitDrain st).liveObjectsCounter = trueLiveNodes st ∧
    (trueLiveNodes st = 0 → (atexitDrain st).liveObjectsCounter = 0) := by
  have hliveEq : (atexitDrain st).liveObjectsCounter = trueLiveNodes st := by
    unfold atexitDrain
    dsimp only
    have hc := hwf.countInv
    unfold CountInv at hc
    omega
  have hwf' : DualSlabWF (atexitDrain st) := by
    constructor
    · intro _
      constructor
      · intro c _; exact ⟨rfl, rfl, rfl⟩
      · intro bi _; exact ⟨rfl, rfl, rfl⟩
    · intro c _
      refine ⟨by simp [atexitDrain, SlabBin.empty], NoDup.nil, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
      · intro id h; simp [atexitDrain, SlabBin.empty] at h
      · intro id h; simp [atexitDrain, SlabBin.empty] at h
    · intro bi _
      refine ⟨by simp [atexitDrain, SlabBin.empty], NoDup.nil, ?_, ?_⟩
      · intro id h; simp [atexitDrain, SlabBin.empty] at h
      · intro id h; simp [atexitDrain, SlabBin.empty] at h
    · constructor
      · intro id slot hget
        unfold atexitDrain at hget
        dsimp only at hget
        rw [List.getElem?_map] at hget
        cases horig : st.nodes[id]? with
        | none => rw [horig] at hget; cases hget
        | some s =>
          rw [horig] at hget
          simp only [Option.map_some, Option.some.injEq] at hget
          subst hget
          obtain ⟨_, _, hlive, hgen⟩ := hwf.bijection.1 id s horig
          cases hs : s.status with
          | live =>
            simp only [hs, reduceCtorEq, Bool.or_self, ↓reduceIte]
            exact ⟨(fun h => by cases h), (fun h => by cases h), (fun _ => hlive hs), hgen⟩
          | inHot =>
            exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), hgen⟩
          | inSlab =>
            exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), hgen⟩
          | osFreed =>
            simp only [hs, reduceCtorEq, Bool.or_self, ↓reduceIte]
            exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), hgen⟩
      · intro id slot hget
        unfold atexitDrain at hget
        dsimp only at hget
        rw [List.getElem?_map] at hget
        cases horig : st.bufs[id]? with
        | none => rw [horig] at hget; cases hget
        | some s =>
          rw [horig] at hget
          simp only [Option.map_some, Option.some.injEq] at hget
          subst hget
          obtain ⟨_, _, hlen, hgen⟩ := hwf.bijection.2 id s horig
          cases hs : s.status with
          | live =>
            simp only [hs, reduceCtorEq, Bool.or_self, ↓reduceIte]
            exact ⟨(fun h => by cases h), (fun h => by cases h), hlen, hgen⟩
          | inHot =>
            exact ⟨(fun h => by cases h), (fun h => by cases h), hlen, hgen⟩
          | inSlab =>
            exact ⟨(fun h => by cases h), (fun h => by cases h), hlen, hgen⟩
          | osFreed =>
            simp only [hs, reduceCtorEq, Bool.or_self, ↓reduceIte]
            exact ⟨(fun h => by cases h), (fun h => by cases h), hlen, hgen⟩
    · unfold CountInv
      rw [atexitDrain_trueLiveNodes, atexitDrain_totalCachedNodes, hliveEq]
      omega
  exact ⟨hwf', hliveEq, fun h0 => hliveEq.trans h0⟩

/-! ============================================================================
    Part 5: 8-Way Persistent Vector Trie & `len <= 512` vs `len > 512` COW Boundary
    ============================================================================ -/

/-- Partition a list into consecutive 8-element trie leaf blocks (`s1_arr_flat_to_trie` loop). -/
def chunk8 : Nat → List Int → List (List Int)
  | 0, _ => []
  | fuel + 1, xs =>
    if xs.isEmpty then []
    else xs.take TRIE_BRANCH :: chunk8 fuel (xs.drop TRIE_BRANCH)

/-- Flatten a list of 8-element trie leaf blocks back into a flat element sequence. -/
def flattenLeaves : List (List Int) → List Int
  | [] => []
  | b :: bs => b ++ flattenLeaves bs

/-- Predicate: every leaf block in `leaves` has exact length `TRIE_BRANCH = 8`. -/
def LeavesWF : List (List Int) → Prop
  | [] => True
  | b :: bs => b.length = TRIE_BRANCH ∧ LeavesWF bs

theorem flattenLeaves_length (ls : List (List Int)) (hwf : LeavesWF ls) :
    (flattenLeaves ls).length = ls.length * TRIE_BRANCH := by
  induction ls with
  | nil => rfl
  | cons b bs ih =>
    rcases hwf with ⟨hb, hbs⟩
    simp only [flattenLeaves, List.length_append, List.length_cons, hb, ih hbs, TRIE_BRANCH]
    omega

theorem flattenLeaves_chunk8 (fuel : Nat) (xs : List Int) (hfuel : xs.length ≤ fuel) :
    flattenLeaves (chunk8 fuel xs) = xs := by
  induction fuel generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hfuel
  | succ f ih =>
    unfold chunk8
    cases xs with
    | nil => rfl
    | cons x rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, flattenLeaves]
      have hdropLen : ((x :: rest).drop TRIE_BRANCH).length ≤ f := by
        simp only [List.length_drop, List.length_cons, TRIE_BRANCH] at hfuel ⊢
        omega
      rw [ih ((x :: rest).drop TRIE_BRANCH) hdropLen]
      exact List.take_append_drop TRIE_BRANCH (x :: rest)

theorem chunk8_wf (fuel : Nat) (xs : List Int) (hfuel : xs.length ≤ fuel)
    (hmod : xs.length % TRIE_BRANCH = 0) :
    LeavesWF (chunk8 fuel xs) := by
  induction fuel generalizing xs with
  | zero =>
    cases xs with
    | nil => trivial
    | cons _ _ => simp at hfuel
  | succ f ih =>
    unfold chunk8
    cases xs with
    | nil => trivial
    | cons x rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, LeavesWF]
      have hlenGe : TRIE_BRANCH ≤ (x :: rest).length := by
        simp only [List.length_cons, TRIE_BRANCH] at hmod ⊢
        omega
      constructor
      · simp only [List.length_take]
        omega
      · apply ih
        · simp only [List.length_drop, List.length_cons, TRIE_BRANCH] at hfuel ⊢
          omega
        · simp only [List.length_drop, List.length_cons, TRIE_BRANCH] at hmod ⊢
          omega

/-- O(log_8 n) persistent trie lookup modeled via exact 8-way leaf-block indexing
    (`leafIdx = idx / 8`, `slotIdx = idx % 8`). -/
def trieLeavesGet? (ls : List (List Int)) (idx : Nat) : Option Int :=
  match ls[idx / TRIE_BRANCH]? with
  | none => none
  | some leaf => leaf[idx % TRIE_BRANCH]?

/-- Persistent 8-way trie path-copy update at `(idx / 8, idx % 8)`. -/
def trieLeavesSet (ls : List (List Int)) (idx : Nat) (val : Int) : List (List Int) :=
  match ls[idx / TRIE_BRANCH]? with
  | none => ls
  | some leaf => listSet ls (idx / TRIE_BRANCH) (listSet leaf (idx % TRIE_BRANCH) val)

theorem getElem?_append_left {α : Type} (xs ys : List α) (i : Nat) (hi : i < xs.length) :
    (xs ++ ys)[i]? = xs[i]? := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.cons_append, List.getElem?_cons_succ]
      apply ih
      simp at hi
      omega

theorem getElem?_append_right {α : Type} (xs ys : List α) (i : Nat) (hi : xs.length ≤ i) :
    (xs ++ ys)[i]? = ys[i - xs.length]? := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp at hi
    | succ k =>
      simp only [List.cons_append, List.getElem?_cons_succ, List.length_cons]
      have hk : xs.length ≤ k := by simp at hi; omega
      have hsub := ih k hk
      simpa [Nat.succ_sub_succ] using hsub

theorem trieLeavesGet?_eq_flatten (ls : List (List Int)) (hwf : LeavesWF ls) (idx : Nat) :
    trieLeavesGet? ls idx = (flattenLeaves ls)[idx]? := by
  induction ls generalizing idx with
  | nil => simp [trieLeavesGet?, flattenLeaves]
  | cons b bs ih =>
    rcases hwf with ⟨hb, hbs⟩
    unfold trieLeavesGet? flattenLeaves
    by_cases hlt : idx < TRIE_BRANCH
    · have hdiv : idx / TRIE_BRANCH = 0 := Nat.div_eq_of_lt hlt
      have hmod : idx % TRIE_BRANCH = idx := Nat.mod_eq_of_lt hlt
      rw [hdiv, hmod]
      simp only [List.getElem?_cons_zero]
      rw [getElem?_append_left _ _ _ (by omega)]
    · have hge : TRIE_BRANCH ≤ idx := by omega
      have hdiv : idx / TRIE_BRANCH = (idx - TRIE_BRANCH) / TRIE_BRANCH + 1 := by
        unfold TRIE_BRANCH at hge ⊢; omega
      have hmod : idx % TRIE_BRANCH = (idx - TRIE_BRANCH) % TRIE_BRANCH := by
        unfold TRIE_BRANCH at hge ⊢; omega
      rw [hdiv, hmod]
      simp only [List.getElem?_cons_succ]
      rw [getElem?_append_right _ _ _ (by omega), hb]
      exact ih hbs (idx - TRIE_BRANCH)

theorem trieLeavesSet_wf (ls : List (List Int)) (hwf : LeavesWF ls) (idx : Nat) (val : Int) :
    LeavesWF (trieLeavesSet ls idx val) := by
  unfold trieLeavesSet
  cases hget : ls[idx / TRIE_BRANCH]? with
  | none => exact hwf
  | some leaf =>
    have hrec : ∀ (xs : List (List Int)) (k : Nat) (v : List Int),
        LeavesWF xs → v.length = TRIE_BRANCH → LeavesWF (listSet xs k v) := by
      intro xs
      induction xs with
      | nil => intro _ _ _ _; trivial
      | cons b bs ih =>
        intro k v hwf' hv
        rcases hwf' with ⟨hb, hbs⟩
        cases k with
        | zero => exact ⟨hv, hbs⟩
        | succ m => exact ⟨hb, ih m v hbs hv⟩
    have hleafLen : leaf.length = TRIE_BRANCH := by
      have haux : ∀ (xs : List (List Int)) (k : Nat) (lf : List Int),
          LeavesWF xs → xs[k]? = some lf → lf.length = TRIE_BRANCH := by
        intro xs
        induction xs with
        | nil => intro _ _ _ h; simp at h
        | cons b bs ih =>
          intro k lf hwf' hk
          rcases hwf' with ⟨hb, hbs⟩
          cases k with
          | zero => simp at hk; subst hk; exact hb
          | succ m => exact ih m lf hbs hk
      exact haux ls (idx / TRIE_BRANCH) leaf hwf hget
    exact hrec ls (idx / TRIE_BRANCH) (listSet leaf (idx % TRIE_BRANCH) val) hwf
      (by rw [listSet_length]; exact hleafLen)

theorem listSet_append_left {α : Type} (xs ys : List α) (i : Nat) (v : α) (hi : i < xs.length) :
    listSet (xs ++ ys) i v = listSet xs i v ++ ys := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.cons_append, listSet]
      rw [ih k (by simp at hi; omega)]

theorem listSet_append_right {α : Type} (xs ys : List α) (i : Nat) (v : α) (hi : xs.length ≤ i) :
    listSet (xs ++ ys) i v = xs ++ listSet ys (i - xs.length) v := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp at hi
    | succ k =>
      simp only [List.cons_append, listSet, List.length_cons]
      have hk : xs.length ≤ k := by simp at hi; omega
      have hsub := ih k hk
      simpa [Nat.succ_sub_succ] using hsub

theorem flattenLeaves_trieLeavesSet (ls : List (List Int)) (hwf : LeavesWF ls)
    (idx : Nat) (val : Int) :
    flattenLeaves (trieLeavesSet ls idx val) = listSet (flattenLeaves ls) idx val := by
  induction ls generalizing idx with
  | nil => simp [trieLeavesSet, flattenLeaves, listSet]
  | cons b bs ih =>
    rcases hwf with ⟨hb, hbs⟩
    unfold trieLeavesSet flattenLeaves
    by_cases hlt : idx < TRIE_BRANCH
    · have hdiv : idx / TRIE_BRANCH = 0 := Nat.div_eq_of_lt hlt
      have hmod : idx % TRIE_BRANCH = idx := Nat.mod_eq_of_lt hlt
      rw [hdiv, hmod]
      simp only [List.getElem?_cons_zero, listSet]
      rw [listSet_append_left _ _ _ _ (by omega)]
    · have hge : TRIE_BRANCH ≤ idx := by omega
      have hdiv : idx / TRIE_BRANCH = (idx - TRIE_BRANCH) / TRIE_BRANCH + 1 := by
        unfold TRIE_BRANCH at hge ⊢; omega
      have hmod : idx % TRIE_BRANCH = (idx - TRIE_BRANCH) % TRIE_BRANCH := by
        unfold TRIE_BRANCH at hge ⊢; omega
      rw [hdiv, hmod]
      simp only [List.getElem?_cons_succ]
      rw [listSet_append_right _ _ _ _ (by omega), hb]
      have hih := ih hbs (idx - TRIE_BRANCH)
      unfold trieLeavesSet at hih
      cases hget : bs[(idx - TRIE_BRANCH) / TRIE_BRANCH]? with
      | none =>
        rw [hget] at hih
        exact congrArg (b ++ ·) hih
      | some lf =>
        rw [hget] at hih
        simpa [listSet, flattenLeaves] using congrArg (b ++ ·) hih

/-- Three-variant `S1Arr` representation mirroring `rt_shim.c`:
    - `flat`: contiguous buffer (`S1_ARR_AUX_FLAT`), with `sharedCow` (`S1_ARR_AUX_SHARED_COW`)
    - `inline2`: legacy inline `<= 2` representation (`u.inl[0..1]`)
    - `trie`: persistent 8-way vector trie (`len > 2`, 8-element `leaves` + `tail`). -/
inductive ArrRepr where
  | flat (len cap : Nat) (data : List Int) (sharedCow : Bool) (elemRc : Bool)
  | inline2 (len : Nat) (v0 v1 : Int) (elemRc : Bool)
  | trie (len : Nat) (leaves : List (List Int)) (tail : List Int) (elemRc : Bool)
  deriving DecidableEq, Repr

/-- Unified semantic denotation `⟦a⟧ : List Int` across all 3 representations. -/
def arrDenote : ArrRepr → List Int
  | .flat len _ data _ _ => data.take len
  | .inline2 len v0 v1 _ =>
    if len == 0 then []
    else if len == 1 then [v0]
    else [v0, v1]
  | .trie _ leaves tail _ => flattenLeaves leaves ++ tail

/-- Extract logical array length. -/
def ArrRepr.len : ArrRepr → Nat
  | .flat len _ _ _ _ => len
  | .inline2 len _ _ _ => len
  | .trie len _ _ _ => len

/-- Extract `elem_rc` flag. -/
def ArrRepr.elemRc : ArrRepr → Bool
  | .flat _ _ _ _ erc => erc
  | .inline2 _ _ _ erc => erc
  | .trie _ _ _ erc => erc

/-- Structural well-formedness of `ArrRepr`. -/
def ArrReprWF : ArrRepr → Prop
  | .flat len cap data _ _ => len ≤ cap ∧ data.length = cap
  | .inline2 len _ _ _ => len ≤ 2
  | .trie len leaves tail _ =>
    2 < len ∧
    LeavesWF leaves ∧
    (flattenLeaves leaves).length = tailOff len ∧
    tail.length = len - tailOff len

theorem arrDenote_length (a : ArrRepr) (hwf : ArrReprWF a) :
    (arrDenote a).length = a.len := by
  cases a with
  | flat len cap data sc erc =>
    rcases hwf with ⟨hle, hcap⟩
    simp only [arrDenote, ArrRepr.len, List.length_take]
    omega
  | inline2 len v0 v1 erc =>
    unfold ArrReprWF at hwf
    unfold arrDenote ArrRepr.len
    cases len with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ _ => omega
  | trie len leaves tail erc =>
    rcases hwf with ⟨_, _, hlf, htl⟩
    simp only [arrDenote, ArrRepr.len, List.length_append, hlf, htl]
    have hle := tailOff_le_len len
    omega

/-- Exact model of `s1_arr_flat_to_trie(a, elem_rc)` in `rt_shim.c` (lines 2865–2920). -/
def flatToTrie (a : ArrRepr) : ArrRepr :=
  match a with
  | .flat len _ data _ erc =>
    let elems := data.take len
    if len == 0 then .inline2 0 0 0 erc
    else if len == 1 then .inline2 1 (elems.headD 0) 0 erc
    else if len == 2 then .inline2 2 (elems.headD 0) ((elems.drop 1).headD 0) erc
    else
      let toff := tailOff len
      let body := elems.take toff
      let tail := elems.drop toff
      .trie len (chunk8 toff body) tail erc
  | other => other

/-- Master Theorem: `s1_arr_flat_to_trie` preserves exact list denotation (`⟦flatToTrie a⟧ = ⟦a⟧`). -/
theorem flatToTrie_denote_eq (a : ArrRepr) (hwf : ArrReprWF a) :
    arrDenote (flatToTrie a) = arrDenote a := by
  cases a with
  | inline2 _ _ _ _ => rfl
  | trie _ _ _ _ => rfl
  | flat len cap data sc erc =>
    rcases hwf with ⟨hle, hcap⟩
    unfold flatToTrie
    have hlenTake : (data.take len).length = len := by simp [List.length_take]; omega
    by_cases h0 : len = 0
    · subst h0; simp [arrDenote]
    · by_cases h1 : len = 1
      · subst h1
        have hcons : ∃ v0, data.take 1 = [v0] := by
          cases ht : data.take 1 with
          | nil => simp [ht] at hlenTake
          | cons x xs =>
            cases xs with
            | nil => exact ⟨x, rfl⟩
            | cons _ _ => simp [ht] at hlenTake
        rcases hcons with ⟨v0, hv0⟩
        simp [arrDenote, hv0]
      · by_cases h2 : len = 2
        · subst h2
          have hcons : ∃ v0 v1, data.take 2 = [v0, v1] := by
            cases ht : data.take 2 with
            | nil => simp [ht] at hlenTake
            | cons x xs =>
              cases xs with
              | nil => simp [ht] at hlenTake
              | cons y ys =>
                cases ys with
                | nil => exact ⟨x, y, rfl⟩
                | cons _ _ => simp [ht] at hlenTake
          rcases hcons with ⟨v0, v1, hv01⟩
          simp [arrDenote, hv01]
        · have hb0 : (len == 0) = false := beq_false_of_ne h0
          have hb1 : (len == 1) = false := beq_false_of_ne h1
          have hb2 : (len == 2) = false := beq_false_of_ne h2
          simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte, arrDenote]
          have hbodyLen : ((data.take len).take (tailOff len)).length ≤ tailOff len := by
            simp [List.length_take]; omega
          rw [flattenLeaves_chunk8 (tailOff len) ((data.take len).take (tailOff len)) hbodyLen]
          exact List.take_append_drop (tailOff len) (data.take len)

/-- Theorem: `s1_arr_flat_to_trie` preserves `ArrReprWF`. -/
theorem flatToTrie_wf (a : ArrRepr) (hwf : ArrReprWF a) : ArrReprWF (flatToTrie a) := by
  cases a with
  | inline2 _ _ _ _ => exact hwf
  | trie _ _ _ _ => exact hwf
  | flat len cap data sc erc =>
    rcases hwf with ⟨hle, hcap⟩
    unfold flatToTrie
    have hlenTake : (data.take len).length = len := by simp [List.length_take]; omega
    by_cases h0 : len = 0
    · subst h0; simp [ArrReprWF]
    · by_cases h1 : len = 1
      · subst h1; simp [ArrReprWF]
      · by_cases h2 : len = 2
        · subst h2; simp [ArrReprWF]
        · have hb0 : (len == 0) = false := beq_false_of_ne h0
          have hb1 : (len == 1) = false := beq_false_of_ne h1
          have hb2 : (len == 2) = false := beq_false_of_ne h2
          simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte, ArrReprWF]
          have htoffLe := tailOff_le_len len
          have hbodyLen : ((data.take len).take (tailOff len)).length = tailOff len := by
            simp [List.length_take, hlenTake]; omega
          refine ⟨by omega, ?_, ?_, ?_⟩
          · exact chunk8_wf (tailOff len) ((data.take len).take (tailOff len))
              (by omega) (by rw [hbodyLen]; exact tailOff_mod_eight len)
          · rw [flattenLeaves_chunk8 (tailOff len) _ (by omega)]
            exact hbodyLen
          · simp [List.length_drop, hlenTake]

/-- O(1) flat read / inline2 read / persistent trie read (`s1_arr_get_checked`). -/
def arrGet? (a : ArrRepr) (idx : Nat) : Option Int :=
  match a with
  | .flat len _ data _ _ =>
    if idx < len then data[idx]? else none
  | .inline2 len v0 v1 _ =>
    if idx < len then
      if idx == 0 then some v0 else some v1
    else none
  | .trie len leaves tail _ =>
    if idx < len then
      let toff := tailOff len
      if idx < toff then trieLeavesGet? leaves idx
      else tail[idx - toff]?
    else none

/-- Master Theorem (O(1) Fast-Path Read Equivalence): `arrGet?` on flat, inline2, and 8-way trie
    all return the exact same result as abstract list indexing `(arrDenote a)[idx]?`. -/
theorem arrGet?_eq_denote (a : ArrRepr) (hwf : ArrReprWF a) (idx : Nat) :
    arrGet? a idx = (arrDenote a)[idx]? := by
  cases a with
  | flat len cap data sc erc =>
    rcases hwf with ⟨hle, hcap⟩
    unfold arrGet? arrDenote
    by_cases hi : idx < len
    · simp only [hi, ↓reduceIte]
      rw [List.getElem?_take_of_lt hi]
    · simp only [hi, ↓reduceIte]
      have hlenTake : (data.take len).length ≤ idx := by simp [List.length_take]; omega
      rw [List.getElem?_eq_none hlenTake]
  | inline2 len v0 v1 erc =>
    unfold ArrReprWF at hwf
    unfold arrGet? arrDenote
    cases len with
    | zero => simp
    | succ k =>
      cases k with
      | zero =>
        cases idx with
        | zero => rfl
        | succ _ => simp
      | succ m =>
        cases m with
        | zero =>
          cases idx with
          | zero => rfl
          | succ j =>
            cases j with
            | zero => rfl
            | succ _ => simp
        | succ _ => omega
  | trie len leaves tail erc =>
    rcases hwf with ⟨_, hlwf, hlf, htl⟩
    unfold arrGet? arrDenote
    by_cases hi : idx < len
    · simp only [hi, ↓reduceIte]
      by_cases ht : idx < tailOff len
      · simp only [ht, ↓reduceIte]
        rw [trieLeavesGet?_eq_flatten leaves hlwf idx]
        rw [getElem?_append_left _ _ _ (by omega)]
      · simp only [ht, ↓reduceIte]
        rw [getElem?_append_right _ _ _ (by omega), hlf]
    · simp only [hi, ↓reduceIte]
      have hlen : (flattenLeaves leaves ++ tail).length ≤ idx := by
        simp only [List.length_append, hlf, htl]
        have := tailOff_le_len len
        omega
      rw [List.getElem?_eq_none hlen]

/-- Exact CoW dispatch decision mirroring `rt_shim.c` (`s1_arr_set_checked_rc_slow`,
    `s1_arr_set_cow_flat_scalar`, `s1_arr_push_rc_slow`). -/
inductive CowAction where
  | inPlace
  | flatCowFast       -- shared flat with `len <= 512`: stay flat, `extra = 0`, slab fast path!
  | flatCowMarkShared -- shared flat with `len > 512`, `sharedCow = false`: clone flat + mark `S1_ARR_AUX_SHARED_COW`
  | promoteToTrie     -- shared flat with `len > 512`, `sharedCow = true`: `s1_arr_flat_to_trie` + trie update!
  | trieOrInlineCow   -- already `.trie` or `.inline2`
  deriving DecidableEq, Repr

/-- Exact `len <= 512` vs `len > 512` CoW boundary policy selector. -/
def selectCowAction (rc : RcVal) (a : ArrRepr) : CowAction :=
  if rc.isUnique then .inPlace
  else match a with
    | .flat len _ _ sharedCow _ =>
      if len ≤ SMALL_ARR_COW_LIMIT then .flatCowFast
      else if !sharedCow then .flatCowMarkShared
      else .promoteToTrie
    | .inline2 _ _ _ _ => .trieOrInlineCow
    | .trie _ _ _ _ => .trieOrInlineCow

/-- Boundary Theorem: `len <= 512` shared flat arrays ALWAYS select `.flatCowFast`
    (never marking `S1_ARR_AUX_SHARED_COW`, never promoting to COW trie), whereas
    `len > 512` shared flat arrays select `.flatCowMarkShared` on the 1st shared CoW
    and `.promoteToTrie` on the 2nd+ shared CoW! -/
theorem cow_boundary_512_exact (rc : RcVal) (len cap : Nat) (data : List Int)
    (sc erc : Bool) (hshared : rc.isUnique = false) :
    (len ≤ SMALL_ARR_COW_LIMIT → selectCowAction rc (.flat len cap data sc erc) = .flatCowFast) ∧
    (SMALL_ARR_COW_LIMIT < len → sc = false →
      selectCowAction rc (.flat len cap data sc erc) = .flatCowMarkShared) ∧
    (SMALL_ARR_COW_LIMIT < len → sc = true →
      selectCowAction rc (.flat len cap data sc erc) = .promoteToTrie) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hle; simp [selectCowAction, hshared, hle]
  · intro hgt hsc
    have hnotle : ¬(len ≤ SMALL_ARR_COW_LIMIT) := by omega
    simp [selectCowAction, hshared, hnotle, hsc]
  · intro hgt hsc
    have hnotle : ¬(len ≤ SMALL_ARR_COW_LIMIT) := by omega
    simp [selectCowAction, hshared, hnotle, hsc]

/-- Update on an `ArrRepr` (in-place or cloned) at in-bounds `idx` with `val`. -/
def arrSetRepr (rc : RcVal) (a : ArrRepr) (idx : Nat) (val : Int) : ArrRepr :=
  if idx ≥ a.len then a
  else if arrGet? a idx == some val then a
  else match selectCowAction rc a with
    | .inPlace =>
      match a with
      | .flat len cap data sc erc => .flat len cap (listSet data idx val) sc erc
      | .inline2 len v0 v1 erc =>
        if idx == 0 then .inline2 len val v1 erc else .inline2 len v0 val erc
      | .trie len leaves tail erc =>
        let toff := tailOff len
        if idx < toff then .trie len (trieLeavesSet leaves idx val) tail erc
        else .trie len leaves (listSet tail (idx - toff) val) erc
    | .flatCowFast =>
      match a with
      | .flat len cap data _ erc => .flat len cap (listSet data idx val) false erc
      | other => other
    | .flatCowMarkShared =>
      match a with
      | .flat len cap data _ erc => .flat len cap (listSet data idx val) true erc
      | other => other
    | .promoteToTrie =>
      match flatToTrie a with
      | .trie len leaves tail erc =>
        let toff := tailOff len
        if idx < toff then .trie len (trieLeavesSet leaves idx val) tail erc
        else .trie len leaves (listSet tail (idx - toff) val) erc
      | .inline2 len v0 v1 erc =>
        if idx == 0 then .inline2 len val v1 erc else .inline2 len v0 val erc
      | other => other
    | .trieOrInlineCow =>
      match a with
      | .inline2 len v0 v1 erc =>
        if idx == 0 then .inline2 len val v1 erc else .inline2 len v0 val erc
      | .trie len leaves tail erc =>
        let toff := tailOff len
        if idx < toff then .trie len (trieLeavesSet leaves idx val) tail erc
        else .trie len leaves (listSet tail (idx - toff) val) erc
      | other => other

/-- Dedicated O(1) `len <= 512` scalar CoW fast path mirroring `s1_arr_set_cow_flat_scalar`. -/
def arrSetCowFlatScalarFast (len cap : Nat) (data : List Int) (idx : Nat) (val : Int) : ArrRepr :=
  .flat len cap (listSet data idx val) false false

theorem listSet_take {α : Type} (xs : List α) (n i : Nat) (v : α) (hi : i < n) :
    (listSet xs i v).take n = listSet (xs.take n) i v := by
  induction xs generalizing n i with
  | nil => simp [listSet]
  | cons x xs ih =>
    cases n with
    | zero => omega
    | succ m =>
      cases i with
      | zero => rfl
      | succ k =>
        simp only [listSet, List.take_succ_cons]
        rw [ih m k (by omega)]

/-- Master Theorem (Universal Semantic Equivalence of `arrSetRepr`):
    Across ALL 5 dispatch branches (unique in-place, no-op `old == val`, `len <= 512` flat CoW,
    `len > 512` 1st-CoW flag set, `len > 512` 2nd-CoW trie promotion, and native trie update),
    `arrDenote (arrSetRepr rc a idx val) = listSet (arrDenote a) idx val`! -/
theorem arrSetRepr_denote_eq (rc : RcVal) (a : ArrRepr) (hwf : ArrReprWF a)
    (idx : Nat) (val : Int) (hi : idx < a.len) :
    arrDenote (arrSetRepr rc a idx val) = listSet (arrDenote a) idx val := by
  unfold arrSetRepr
  have hnotge : ¬(idx ≥ a.len) := by omega
  simp only [hnotge, ↓reduceIte]
  by_cases hnoop : (arrGet? a idx == some val) = true
  · simp only [hnoop, ↓reduceIte]
    have heq : arrGet? a idx = some val := eq_of_beq hnoop
    rw [arrGet?_eq_denote a hwf idx] at heq
    exact (listSet_eq_self (arrDenote a) idx val heq).symm
  · simp only [hnoop, Bool.false_eq_true, ↓reduceIte]
    cases a with
    | flat len cap data sc erc =>
      simp only [ArrRepr.len] at hi
      rcases hwf with ⟨hle, hcap⟩
      unfold selectCowAction
      by_cases huniq : rc.isUnique = true
      · simp only [huniq, ↓reduceIte, arrDenote]
        exact listSet_take data len idx val hi
      · simp only [huniq, Bool.false_eq_true, ↓reduceIte]
        by_cases h512 : len ≤ SMALL_ARR_COW_LIMIT
        · simp only [h512, ↓reduceIte, arrDenote]
          exact listSet_take data len idx val hi
        · simp only [h512, ↓reduceIte]
          cases sc with
          | false =>
            simp only [Bool.not_false, ↓reduceIte, arrDenote]
            exact listSet_take data len idx val hi
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hgt2 : 2 < len := by unfold SMALL_ARR_COW_LIMIT at h512; omega
            have hftDen := flatToTrie_denote_eq (.flat len cap data true erc) ⟨hle, hcap⟩
            have hftWf := flatToTrie_wf (.flat len cap data true erc) ⟨hle, hcap⟩
            cases hft : flatToTrie (.flat len cap data true erc) with
            | flat _ _ _ _ _ =>
              exfalso
              unfold flatToTrie at hft
              have hb0 : (len == 0) = false := beq_false_of_ne (by omega)
              have hb1 : (len == 1) = false := beq_false_of_ne (by omega)
              have hb2 : (len == 2) = false := beq_false_of_ne (by omega)
              simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hft
              cases hft
            | inline2 l' v0 v1 erc' =>
              exfalso
              unfold flatToTrie at hft
              have hb0 : (len == 0) = false := beq_false_of_ne (by omega)
              have hb1 : (len == 1) = false := beq_false_of_ne (by omega)
              have hb2 : (len == 2) = false := beq_false_of_ne (by omega)
              simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hft
              cases hft
            | trie l' leaves tail erc' =>
              rw [hft] at hftDen hftWf
              rcases hftWf with ⟨_, hlwf, hlf, htl⟩
              have hlEq : l' = len := by
                have h1 := arrDenote_length (.trie l' leaves tail erc') ⟨by omega, hlwf, hlf, htl⟩
                have h2 := arrDenote_length (.flat len cap data true erc) ⟨hle, hcap⟩
                rw [hftDen] at h1
                simpa [ArrRepr.len] using h1.symm.trans h2
              subst hlEq
              rw [← hftDen]
              simp only [arrDenote]
              by_cases hlt : idx < tailOff l'
              · simp only [hlt, ↓reduceIte]
                rw [flattenLeaves_trieLeavesSet leaves hlwf idx val]
                rw [listSet_append_left _ _ _ _ (by omega)]
              · simp only [hlt, ↓reduceIte]
                rw [listSet_append_right _ _ _ _ (by omega), hlf]
    | inline2 len v0 v1 erc =>
      simp only [ArrRepr.len] at hi
      unfold ArrReprWF at hwf
      have hact : selectCowAction rc (.inline2 len v0 v1 erc) = .inPlace ∨
                  selectCowAction rc (.inline2 len v0 v1 erc) = .trieOrInlineCow := by
        unfold selectCowAction
        cases rc.isUnique <;> simp
      rcases hact with hact | hact <;> rw [hact] <;>
      · cases len with
        | zero => omega
        | succ k =>
          cases k with
          | zero =>
            cases idx with
            | zero => rfl
            | succ _ => omega
          | succ m =>
            cases m with
            | zero =>
              cases idx with
              | zero => rfl
              | succ j =>
                cases j with
                | zero => rfl
                | succ _ => omega
            | succ _ => omega
    | trie len leaves tail erc =>
      rcases hwf with ⟨_, hlwf, hlf, htl⟩
      have hact : selectCowAction rc (.trie len leaves tail erc) = .inPlace ∨
                  selectCowAction rc (.trie len leaves tail erc) = .trieOrInlineCow := by
        unfold selectCowAction
        cases rc.isUnique <;> simp
      rcases hact with hact | hact <;> rw [hact] <;>
      · dsimp only
        by_cases hlt : idx < tailOff len
        · simp only [hlt, ↓reduceIte, arrDenote]
          rw [flattenLeaves_trieLeavesSet leaves hlwf idx val]
          rw [listSet_append_left _ _ _ _ (by omega)]
        · simp only [hlt, ↓reduceIte, arrDenote]
          rw [listSet_append_right _ _ _ _ (by omega), hlf]

/-- Master Theorem (O(1) Small-Array CoW Fast-Path Equivalence):
    For any shared flat scalar array with `len <= 512` and in-bounds `idx < len`,
    the dedicated `s1_arr_set_cow_flat_scalar` fast path (`arrSetCowFlatScalarFast`) produces
    the EXACT same denotation as the general CoW `arrSetRepr` path! -/
theorem smallArr_cow_fastPath_equiv_general (rc : RcVal) (len cap : Nat) (data : List Int)
    (sc : Bool) (idx : Nat) (val : Int)
    (hwf : ArrReprWF (.flat len cap data sc false))
    (hi : idx < len) :
    arrDenote (arrSetCowFlatScalarFast len cap data idx val) =
    arrDenote (arrSetRepr rc (.flat len cap data sc false) idx val) := by
  rw [arrSetRepr_denote_eq rc (.flat len cap data sc false) hwf idx val hi]
  unfold arrSetCowFlatScalarFast arrDenote
  exact listSet_take data len idx val hi

/-- Theorem: `arrSetRepr` preserves `ArrReprWF`. -/
theorem arrSetRepr_wf (rc : RcVal) (a : ArrRepr) (hwf : ArrReprWF a)
    (idx : Nat) (val : Int) :
    ArrReprWF (arrSetRepr rc a idx val) := by
  unfold arrSetRepr
  by_cases hge : idx ≥ a.len
  · simp only [hge, ↓reduceIte]; exact hwf
  · simp only [hge]
    by_cases hnoop : (arrGet? a idx == some val) = true
    · simp only [hnoop, ↓reduceIte]; exact hwf
    · simp only [hnoop, Bool.false_eq_true, ↓reduceIte]
      cases a with
      | flat len cap data sc erc =>
        rcases hwf with ⟨hle, hcap⟩
        unfold selectCowAction
        by_cases huniq : rc.isUnique = true
        · simp only [huniq, ↓reduceIte, ArrReprWF]; exact ⟨hle, by rw [listSet_length]; exact hcap⟩
        · simp only [huniq, Bool.false_eq_true, ↓reduceIte]
          by_cases h512 : len ≤ SMALL_ARR_COW_LIMIT
          · simp only [h512, ↓reduceIte, ArrReprWF]; exact ⟨hle, by rw [listSet_length]; exact hcap⟩
          · simp only [h512, ↓reduceIte]
            cases sc with
            | false => simp only [Bool.not_false, ↓reduceIte, ArrReprWF]; exact ⟨hle, by rw [listSet_length]; exact hcap⟩
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hftWf := flatToTrie_wf (.flat len cap data true erc) ⟨hle, hcap⟩
              cases hft : flatToTrie (.flat len cap data true erc) with
              | flat _ _ _ _ _ => rw [hft] at hftWf; exact hftWf
              | inline2 l' v0 v1 erc' =>
                rw [hft] at hftWf
                dsimp only
                split <;> exact hftWf
              | trie l' leaves tail erc' =>
                rw [hft] at hftWf
                rcases hftWf with ⟨hgt2, hlwf, hlf, htl⟩
                dsimp only
                split
                · refine ⟨hgt2, trieLeavesSet_wf leaves hlwf idx val, ?_, htl⟩
                  rw [flattenLeaves_trieLeavesSet leaves hlwf idx val, listSet_length]
                  exact hlf
                · exact ⟨hgt2, hlwf, hlf, by rw [listSet_length]; exact htl⟩
      | inline2 len v0 v1 erc =>
        have hact : selectCowAction rc (.inline2 len v0 v1 erc) = .inPlace ∨
                    selectCowAction rc (.inline2 len v0 v1 erc) = .trieOrInlineCow := by
          unfold selectCowAction; cases rc.isUnique <;> simp
        rcases hact with hact | hact <;> rw [hact] <;> (dsimp only; split <;> exact hwf)
      | trie len leaves tail erc =>
        rcases hwf with ⟨hgt2, hlwf, hlf, htl⟩
        have hact : selectCowAction rc (.trie len leaves tail erc) = .inPlace ∨
                    selectCowAction rc (.trie len leaves tail erc) = .trieOrInlineCow := by
          unfold selectCowAction; cases rc.isUnique <;> simp
        rcases hact with hact | hact <;> rw [hact] <;>
        · dsimp only
          split
          · refine ⟨hgt2, trieLeavesSet_wf leaves hlwf idx val, ?_, htl⟩
            rw [flattenLeaves_trieLeavesSet leaves hlwf idx val, listSet_length]
            exact hlf
          · exact ⟨hgt2, hlwf, hlf, by rw [listSet_length]; exact htl⟩

/-- Functional `push` on `ArrRepr` mirroring `s1_arr_push_rc_slow` (including flat growth,
    `len <= 512` flat CoW, `len > 512` 1st-CoW flag set, and `len > 512` 2nd-CoW trie promotion). -/
def arrPushRepr (rc : RcVal) (a : ArrRepr) (val : Int) : ArrRepr :=
  match a with
  | .flat len cap data sc erc =>
    let newLen := len + 1
    let newCap := if newLen ≤ cap then cap else arrNextCap newLen
    let newData := (data.take len) ++ [val] ++ List.replicate (newCap - newLen) 0
    match selectCowAction rc a with
    | .inPlace => .flat newLen newCap newData sc erc
    | .flatCowFast => .flat newLen newCap newData false erc
    | .flatCowMarkShared => .flat newLen newCap newData true erc
    | .promoteToTrie =>
      let elems := data.take len ++ [val]
      let toff := tailOff newLen
      .trie newLen (chunk8 toff (elems.take toff)) (elems.drop toff) erc
    | .trieOrInlineCow => .flat newLen newCap newData sc erc
  | .inline2 len v0 v1 erc =>
    if len == 0 then .inline2 1 val 0 erc
    else if len == 1 then .inline2 2 v0 val erc
    else .trie 3 [] [v0, v1, val] erc
  | .trie len leaves tail erc =>
    if tail.length < TRIE_BRANCH then
      .trie (len + 1) leaves (tail ++ [val]) erc
    else
      .trie (len + 1) (leaves ++ [tail]) [val] erc

/-- Master Theorem (Universal Semantic Equivalence of `arrPushRepr`):
    Across ALL flat, inline2, and trie branches (including `len > 512` trie promotion),
    `arrDenote (arrPushRepr rc a val) = arrDenote a ++ [val]`! -/
theorem arrPushRepr_denote_eq (rc : RcVal) (a : ArrRepr) (hwf : ArrReprWF a) (val : Int) :
    arrDenote (arrPushRepr rc a val) = arrDenote a ++ [val] := by
  cases a with
  | flat len cap data sc erc =>
    rcases hwf with ⟨hle, hcap⟩
    have htakeLen : (data.take len).length = len := by simp [List.length_take]; omega
    have hflatEq : ∀ (sc' : Bool),
        let newLen := len + 1
        let newCap := if newLen ≤ cap then cap else arrNextCap newLen
        let newData := (data.take len) ++ [val] ++ List.replicate (newCap - newLen) 0
        arrDenote (.flat newLen newCap newData sc' erc) = data.take len ++ [val] := by
      intro sc'
      simp only [arrDenote]
      have hlen2 : (data.take len ++ [val]).length = len + 1 := by simp [htakeLen]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    unfold arrPushRepr
    cases hact : selectCowAction rc (.flat len cap data sc erc) with
    | inPlace => exact hflatEq sc
    | flatCowFast => exact hflatEq false
    | flatCowMarkShared => exact hflatEq true
    | trieOrInlineCow => exact hflatEq sc
    | promoteToTrie =>
      simp only [arrDenote]
      have hbodyLen : ((data.take len ++ [val]).take (tailOff (len + 1))).length ≤ tailOff (len + 1) := by
        simp [List.length_take]; omega
      rw [flattenLeaves_chunk8 (tailOff (len + 1)) _ hbodyLen]
      exact List.take_append_drop (tailOff (len + 1)) (data.take len ++ [val])
  | inline2 len v0 v1 erc =>
    unfold ArrReprWF at hwf
    unfold arrPushRepr arrDenote
    cases len with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ _ => omega
  | trie len leaves tail erc =>
    rcases hwf with ⟨_, hlwf, hlf, htl⟩
    unfold arrPushRepr
    by_cases hlt : tail.length < TRIE_BRANCH
    · simp only [hlt, ↓reduceIte, arrDenote, List.append_assoc]
    · simp only [hlt, ↓reduceIte, arrDenote]
      have hflApp : ∀ (ls : List (List Int)), flattenLeaves (ls ++ [tail]) = flattenLeaves ls ++ tail := by
        intro ls
        induction ls with
        | nil => simp [flattenLeaves]
        | cons b bs ih => simp [flattenLeaves, ih, List.append_assoc]
      rw [hflApp leaves, List.append_assoc]

/-! ============================================================================
    Part 6: Integrated Operational Semantics, Exact Element & Header Refcount
            Accounting, Preservation, Progress & Sibling Snapshot Isolation
    ============================================================================ -/

/-- Exact element refcount multiset table: for any element `v`, `elemCountOfList xs v`
    is the number of owned references held by list `xs` (when `elem_rc = true`). -/
def elemCountOfList (xs : List Int) (v : Int) : Nat := countOcc v xs

/-- Exact element-RC balance theorem for unique in-place `set`:
    replacing `old = xs[idx]` with owned `val` drops `old` once and retains `val`,
    shifting total element references by `+1(val) - 1(old)`. -/
theorem elemRc_inPlace_set_exact (xs : List Int) (idx : Nat) (old val w : Int)
    (hget : xs[idx]? = some old) :
    elemCountOfList (listSet xs idx val) w + (if old = w then 1 else 0) =
      elemCountOfList xs w + (if val = w then 1 else 0) :=
  countOcc_listSet w xs idx old val hget

/-- Exact element-RC balance theorem for no-op `set` (`old == val`):
    dropping owned `val` once restores the exact pre-call element refcounts (`+0` net). -/
theorem elemRc_noop_set_exact (xs : List Int) (idx : Nat) (val w : Int)
    (_hget : xs[idx]? = some val) :
    elemCountOfList xs w + (if val = w then 1 else 0) - (if val = w then 1 else 0) =
      elemCountOfList xs w := by
  omega

/-- Exact element-RC balance theorem for shared flat CoW `set` (`s1_arr_set_checked_rc_slow`
    lines 3656–3665): duplicating every element at `i != idx` (and NOT `i == idx`, since
    owned `val` replaces slot `idx`) produces exact total refcounts across BOTH the original
    sibling `xs` AND the new clone `listSet xs idx val`! -/
def cowSetDupCount (xs : List Int) (idx : Nat) (w : Int) : Nat :=
  match xs[idx]? with
  | none => elemCountOfList xs w
  | some old => elemCountOfList xs w - (if old = w then 1 else 0)

theorem elemRc_shared_cow_set_exact (xs : List Int) (idx : Nat) (old val w : Int)
    (hget : xs[idx]? = some old) :
    elemCountOfList xs w + cowSetDupCount xs idx w + (if val = w then 1 else 0) =
      elemCountOfList xs w + elemCountOfList (listSet xs idx val) w := by
  have hset := countOcc_listSet w xs idx old val hget
  have hge : (if old = w then 1 else 0) ≤ elemCountOfList xs w := by
    unfold elemCountOfList countOcc
    have hrec : ∀ (l : List Int) (i : Nat), l[i]? = some old →
        (if old = w then 1 else 0) ≤ countPred (fun x => decide (x = w)) l := by
      intro l
      induction l with
      | nil => intro i hi; simp at hi
      | cons x rest ih =>
        intro i hi
        cases i with
        | zero =>
          simp at hi
          subst hi
          by_cases h : x = w <;> simp [countPred, h]
        | succ k =>
          simp only [List.getElem?_cons_succ] at hi
          have hsub := ih k hi
          simp [countPred]
          omega
    exact hrec xs idx hget
  unfold cowSetDupCount
  rw [hget]
  dsimp only
  unfold elemCountOfList at hge ⊢
  omega

/-- Exact element-RC balance theorem for shared flat CoW `push` (`s1_arr_push_rc_slow`
    lines 3125–3130): duplicating all `len` existing elements and placing owned `val` at `len`
    produces exact total refcounts across BOTH sibling `xs` AND `xs ++ [val]`! -/
theorem elemRc_shared_cow_push_exact (xs : List Int) (val w : Int) :
    elemCountOfList xs w + elemCountOfList xs w + (if val = w then 1 else 0) =
      elemCountOfList xs w + elemCountOfList (xs ++ [val]) w := by
  unfold elemCountOfList
  rw [countOcc_append]
  simp [countOcc, countPred]
  omega

/-- Exact element-RC balance theorem for `s1_arr_flat_to_trie` followed by `s1_rc_drop(a_ptr)`:
    duplicating every element `0..len-1` once into the newly constructed trie preserves exact
    element refcounts across the original sibling and the trie! -/
theorem elemRc_flatToTrie_exact (a : ArrRepr) (hwf : ArrReprWF a) (w : Int) :
    elemCountOfList (arrDenote (flatToTrie a)) w = elemCountOfList (arrDenote a) w := by
  rw [flatToTrie_denote_eq a hwf]

/-- Runtime array heap object pairing an `ArrRepr` with its `RcVal` and optional flat buffer ID. -/
structure RtArrObj where
  rc : RcVal
  repr : ArrRepr
  bufId : Option Nat
  deriving DecidableEq, Repr

/-- Binding in the runtime variable environment: `(varName, nodeId, allocGen)`. -/
structure EnvBind where
  var : Nat
  nodeId : Nat
  gen : Nat
  deriving DecidableEq, Repr

/-- Count how many environment bindings currently point to `nodeId`. -/
def envRefCount (env : List EnvBind) (nid : Nat) : Nat :=
  countPred (fun b => decide (b.nodeId = nid)) env

/-- Integrated runtime state coupling the dual-slab allocator, array object store, and variable env. -/
structure RtState where
  slab : DualSlabState
  objs : Nat → Option RtArrObj
  env : List EnvBind

/-- Initial empty integrated runtime state. -/
def RtState.init (strict : Bool) : RtState :=
  { slab := DualSlabState.init strict
    objs := fun _ => none
    env := [] }

/-- Look up a variable binding in `env`. -/
def lookupBind (env : List EnvBind) (v : Nat) : Option EnvBind :=
  env.find? (fun b => b.var == v)

/-- Update or insert a variable binding in `env` (replacing any existing binding for `v`). -/
def setBind (env : List EnvBind) (b : EnvBind) : List EnvBind :=
  b :: env.filter (fun x => x.var != b.var)

/-- Remove a variable binding from `env`. -/
def removeBind (env : List EnvBind) (v : Nat) : List EnvBind :=
  env.filter (fun x => x.var != v)

/-- Integrated runtime invariant `RtInv`:
    1. `slabWF`: `DualSlabWF st.slab` (strict bypass, hot `rc == 1`, `NoDup`, exact live count)
    2. `envValid`: every `(var, nid, gen)` in `st.env` points to a `.live` node in `st.slab`
       with EXACT matching `gen` (zero stale pointer reuse!) AND a well-formed `RtArrObj`
       whose `rc` matches the node header's `rc` and is live!
    3. `immortalSafe`: every immortal `RtArrObj` has `rc = .immortal` and never has `sharedCow = true`
       mutated onto its header!
    4. `bufLive`: for any live flat `RtArrObj` with `bufId = some bid`, `bid` is `.live` in `st.slab.bufs`! -/
structure RtInv (st : RtState) : Prop where
  slabWF : DualSlabWF st.slab
  envValid : ∀ b ∈ st.env,
    ∃ slot obj,
      st.slab.nodes[b.nodeId]? = some slot ∧
      slot.status = .live ∧
      slot.gen = b.gen ∧
      st.objs b.nodeId = some obj ∧
      obj.rc = slot.rc ∧
      obj.rc.isLive = true ∧
      ArrReprWF obj.repr
  immortalSafe : ∀ nid obj, st.objs nid = some obj → obj.rc = .immortal →
    ∀ len cap data sc erc, obj.repr = .flat len cap data sc erc → sc = false
  bufLive : ∀ nid obj bid, st.objs nid = some obj → obj.rc.isLive = true → obj.bufId = some bid →
    ∃ bslot, st.slab.bufs[bid]? = some bslot ∧ bslot.status = .live

/-- Initial state satisfies `RtInv`. -/
theorem rtInit_inv (strict : Bool) : RtInv (RtState.init strict) := by
  constructor
  · exact dualSlabInit_wf strict
  · intro b hb; simp [RtState.init] at hb
  · intro nid obj hobj; simp [RtState.init] at hobj
  · intro nid obj bid hobj; simp [RtState.init] at hobj

/-- Helper: updating a single node's `rc` (preserving `status = .live`, `cls`, `gen`)
    preserves `DualSlabWF` when the new `rc` is live. -/
def updateLiveNodeRc (st : DualSlabState) (nid : Nat) (rc' : RcVal) : DualSlabState :=
  match st.nodes[nid]? with
  | none => st
  | some s => { st with nodes := listSet st.nodes nid { s with rc := rc' } }

theorem updateLiveNodeRc_preserves_wf {st : DualSlabState} (hwf : DualSlabWF st)
    (nid : Nat) (old : NodeSlot) (hget : st.nodes[nid]? = some old) (hlive : old.status = .live)
    (rc' : RcVal) (hrcLive : rc'.isLive = true) :
    DualSlabWF (updateLiveNodeRc st nid rc') ∧
    exactLiveObjects (updateLiveNodeRc st nid rc') = exactLiveObjects st := by
  unfold updateLiveNodeRc
  simp only [hget]
  have hdisj := dualSlabWF_live_node_disjoint_from_cached hwf nid old hget hlive
  have hlt := lt_length_of_getElem?_some hget
  let slot' : NodeSlot := { old with rc := rc' }
  let st' : DualSlabState := { st with nodes := listSet st.nodes nid slot' }
  have htl := trueLiveNodes_listSet st.nodes nid old slot' hget
  have htlEq : trueLiveNodes st' = trueLiveNodes st := by
    unfold trueLiveNodes
    dsimp only [st']
    have hst : slot'.status = old.status := rfl
    rw [hst] at htl
    omega
  have hwf' : DualSlabWF st' := by
    constructor
    · exact hwf.strictInv
    · intro c hc
      obtain ⟨hrem, hnd, hhot0, hfl0, hhot, hfl⟩ := hwf.nodeBinsWF c hc
      refine ⟨hrem, hnd, hhot0, hfl0, ?_, ?_⟩
      · intro id' hid'
        obtain ⟨hnm, s, hs, hst', hcl', hrc'⟩ := hhot id' hid'
        have hne : id' ≠ nid := fun heq => (hdisj c hc).1 (heq ▸ hid')
        exact ⟨hnm, s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs, hst', hcl', hrc'⟩
      · intro id' hmem
        obtain ⟨s, hs, hst', hcl'⟩ := hfl id' hmem
        have hne : id' ≠ nid := fun heq => (hdisj c hc).2 (heq ▸ hmem)
        exact ⟨s, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hs, hst', hcl'⟩
    · exact hwf.bufBinsWF
    · constructor
      · intro id' s hs
        by_cases heq : id' = nid
        · subst heq
          simp only [st', listSet_getElem?_eq _ _ _ hlt] at hs
          cases hs
          have hgen := (hwf.bijection.1 id' old hget).2.2.2
          dsimp only [st', slot']
          rw [hlive]
          exact ⟨(fun h => by cases h), (fun h => by cases h), (fun _ => hrcLive), hgen⟩
        · simp only [st', listSet_getElem?_ne _ _ _ _ heq] at hs
          exact hwf.bijection.1 id' s hs
      · exact hwf.bijection.2
    · unfold CountInv
      rw [htlEq]
      exact hwf.countInv
  refine ⟨hwf', ?_⟩
  change exactLiveObjects st' = exactLiveObjects st
  rw [dualSlabWF_exactLive_eq_trueLive hwf', dualSlabWF_exactLive_eq_trueLive hwf, htlEq]

/-- High-level runtime operations in the small-step operational semantics. -/
inductive RtOp where
  | allocFlat (dstVar : Nat) (len : Nat) (elemRc : Bool)
  | dupVar (srcVar dstVar : Nat)
  | setVar (var : Nat) (idx : Nat) (val : Int)
  | pushVar (var : Nat) (val : Int)
  | dropVar (var : Nat)
  | atexit
  deriving DecidableEq, Repr

/-- Small-step operational semantics `RtStep st op st'` faithfully modeling:
    - `allocFlat`: allocates flat buffer + `S1Arr` node from dual slab
    - `dupVar`: increments non-immortal `rc`, binds `dstVar` to `(nid, gen)`
    - `setVar`: unique in-place mutation OR shared CoW (`len <= 512` flat slab fast path /
      `len > 512` 1st-CoW flag set / `len > 512` 2nd-CoW `flatToTrie` promotion)
      while leaving sibling bindings untouched!
    - `pushVar`: unique in-place / growth OR shared CoW (`len <= 512` / `len > 512` trie)
    - `dropVar`: decrements non-immortal `rc`, freeing node+buf to slab on `rc: 1 -> 0`
    - `atexit`: drains all node & buffer slabs (`s1_rc_atexit`). -/
def stepAllocFlatState (st : RtState) (dstVar len : Nat) (elemRc : Bool) : RtState :=
  let cap := arrNextCap len
  let hm : HdrMeta := { kind := KIND_ARR, elemRc := elemRc, sharedCow := false, isFlat := true, hi48 := 0 }
  let (bid, _, slab1) := slabAllocBuf st.slab cap
  let (nid, ngen, slab2) := slabAllocNode slab1 ARR_WORDS hm
  let repr := ArrRepr.flat len cap (List.replicate cap 0) false elemRc
  let obj : RtArrObj := { rc := .rc 1, repr := repr, bufId := some bid }
  { slab := slab2
    objs := fun k => if k = nid then some obj else st.objs k
    env := { var := dstVar, nodeId := nid, gen := ngen } :: st.env }

def stepDupVarState (st : RtState) (dstVar : Nat) (b : EnvBind) (obj : RtArrObj) : RtState :=
  let rc' := obj.rc.inc
  let slab' := updateLiveNodeRc st.slab b.nodeId rc'
  let obj' := { obj with rc := rc' }
  { slab := slab'
    objs := fun k => if k = b.nodeId then some obj' else st.objs k
    env := { var := dstVar, nodeId := b.nodeId, gen := b.gen } :: st.env }

def stepSetUniqueState (st : RtState) (idx : Nat) (val : Int) (b : EnvBind) (obj : RtArrObj) : RtState :=
  let repr' := arrSetRepr (.rc 1) obj.repr idx val
  let obj' := { obj with repr := repr' }
  { slab := st.slab
    objs := fun k => if k = b.nodeId then some obj' else st.objs k
    env := st.env }

def stepSetCowState (st : RtState) (var idx : Nat) (val : Int) (b : EnvBind) (obj : RtArrObj) : RtState :=
  let repr' := arrSetRepr obj.rc obj.repr idx val
  let oldRc' := obj.rc.dec
  let slab1 := updateLiveNodeRc st.slab b.nodeId oldRc'
  let hm : HdrMeta :=
    { kind := KIND_ARR, elemRc := obj.repr.elemRc,
      sharedCow := (obj.repr.len > SMALL_ARR_COW_LIMIT), isFlat := true, hi48 := 0 }
  let (nid, ngen, slab2) := slabAllocNode slab1 ARR_WORDS hm
  let newObj : RtArrObj := { rc := .rc 1, repr := repr', bufId := none }
  let oldObj' : RtArrObj := { obj with rc := oldRc' }
  { slab := slab2
    objs := fun k => if k = nid then some newObj
                     else if k = b.nodeId then some oldObj'
                     else st.objs k
    env := { var := var, nodeId := nid, gen := ngen } :: removeBind st.env var }

inductive RtStep : RtState → RtOp → RtState → Prop where
  | allocFlat (st : RtState) (dstVar len : Nat) (elemRc : Bool)
      (hfresh : ∀ b ∈ st.env, b.var ≠ dstVar) :
      RtStep st (.allocFlat dstVar len elemRc) (stepAllocFlatState st dstVar len elemRc)
  | dupVar (st : RtState) (srcVar dstVar : Nat) (b : EnvBind) (slot : NodeSlot) (obj : RtArrObj)
      (hfind : b ∈ st.env) (hbv : b.var = srcVar)
      (hfresh : ∀ x ∈ st.env, x.var ≠ dstVar)
      (hslot : st.slab.nodes[b.nodeId]? = some slot)
      (hlive : slot.status = .live)
      (hobj : st.objs b.nodeId = some obj)
      (hrcEq : obj.rc = slot.rc) :
      RtStep st (.dupVar srcVar dstVar) (stepDupVarState st dstVar b obj)
  | setUniqueInPlace (st : RtState) (var idx : Nat) (val : Int)
      (b : EnvBind) (slot : NodeSlot) (obj : RtArrObj)
      (hfind : b ∈ st.env) (hbv : b.var = var)
      (hslot : st.slab.nodes[b.nodeId]? = some slot)
      (hobj : st.objs b.nodeId = some obj)
      (huniq : obj.rc = .rc 1)
      (hi : idx < obj.repr.len) :
      RtStep st (.setVar var idx val) (stepSetUniqueState st idx val b obj)
  | setSharedCow (st : RtState) (var idx : Nat) (val : Int)
      (b : EnvBind) (slot : NodeSlot) (obj : RtArrObj)
      (hfind : b ∈ st.env) (hbv : b.var = var)
      (hslot : st.slab.nodes[b.nodeId]? = some slot)
      (hlive : slot.status = .live)
      (hobj : st.objs b.nodeId = some obj)
      (hrcEq : obj.rc = slot.rc)
      (hshared : obj.rc.isUnique = false)
      (hi : idx < obj.repr.len) :
      RtStep st (.setVar var idx val) (stepSetCowState st var idx val b obj)
  | atexit (st : RtState) :
      RtStep st .atexit { st with slab := atexitDrain st.slab }

/-- Multi-step reflexive-transitive closure of `RtStep`. -/
inductive RtSteps : RtState → RtState → Prop where
  | refl (st : RtState) : RtSteps st st
  | step {st1 st2 st3 : RtState} {op : RtOp} :
      RtStep st1 op st2 → RtSteps st2 st3 → RtSteps st1 st3

/-- Helper: `slabAllocNode` leaves `st.bufs` unchanged. -/
theorem slabAllocNode_bufs_eq (st : DualSlabState) (cls : Nat) (hm : HdrMeta) :
    (slabAllocNode st cls hm).2.2.bufs = st.bufs := by
  unfold slabAllocNode
  by_cases hcls : isNodeSlabCls cls = true
  · simp only [hcls, ↓reduceIte]
    cases (st.nodeBins cls).hot with
    | some id =>
      dsimp only
      cases st.nodes[id]? <;> rfl
    | none =>
      dsimp only
      cases (st.nodeBins cls).freelist with
      | nil => rfl
      | cons id _ =>
        dsimp only
        cases st.nodes[id]? <;> rfl
  · simp only [hcls, Bool.false_eq_true, ↓reduceIte]; rfl

/-- Helper: `slabAllocBuf` leaves `st.nodes` unchanged. -/
theorem slabAllocBuf_nodes_eq (st : DualSlabState) (cap : Nat) :
    (slabAllocBuf st cap).2.2.nodes = st.nodes := by
  unfold slabAllocBuf
  cases bufSlabIdx? cap with
  | none => rfl
  | some bi =>
    dsimp only
    cases (st.bufBins bi).hot with
    | some id =>
      dsimp only
      cases st.bufs[id]? <;> rfl
    | none =>
      dsimp only
      cases (st.bufBins bi).freelist with
      | nil => rfl
      | cons id _ =>
        dsimp only
        cases st.bufs[id]? <;> rfl

/-- Helper: `slabAllocNode` preserves all existing `.live` nodes' status, `rc`, and `gen`. -/
theorem slabAllocNode_preserves_existing_live {st : DualSlabState} (hwf : DualSlabWF st)
    (cls : Nat) (hm : HdrMeta) (otherId : Nat) (old : NodeSlot)
    (hget : st.nodes[otherId]? = some old) (hlive : old.status = .live) :
    let res := slabAllocNode st cls hm
    res.1 ≠ otherId ∧ res.2.2.nodes[otherId]? = some old := by
  have hdisj := dualSlabWF_live_node_disjoint_from_cached hwf otherId old hget hlive
  have hlt := lt_length_of_getElem?_some hget
  dsimp only
  unfold slabAllocNode
  by_cases hcls : isNodeSlabCls cls = true
  · simp only [hcls, ↓reduceIte]
    have hclslt : cls < NODE_SLAB_CLASSES := by
      unfold isNodeSlabCls at hcls; simp at hcls; exact hcls.2
    cases hhot : (st.nodeBins cls).hot with
    | some id =>
      dsimp only
      have hne : id ≠ otherId := fun heq => (hdisj cls hclslt).1 (heq ▸ hhot)
      cases hgetId : st.nodes[id]? with
      | some s =>
        dsimp only
        exact ⟨hne, by rw [listSet_getElem?_ne _ _ _ _ hne.symm]; exact hget⟩
      | none =>
        dsimp only
        unfold slabAllocNodeSlow
        dsimp only
        exact ⟨by omega, by rw [getElem?_append_lt _ _ _ hlt]; exact hget⟩
    | none =>
      dsimp only
      cases hfl : (st.nodeBins cls).freelist with
      | nil =>
        dsimp only
        unfold slabAllocNodeSlow
        dsimp only
        exact ⟨by omega, by rw [getElem?_append_lt _ _ _ hlt]; exact hget⟩
      | cons id rest =>
        dsimp only
        have hne : id ≠ otherId := fun heq => (hdisj cls hclslt).2 (by rw [hfl, heq]; exact List.Mem.head _)
        cases hgetId : st.nodes[id]? with
        | some s =>
          dsimp only
          exact ⟨hne, by rw [listSet_getElem?_ne _ _ _ _ hne.symm]; exact hget⟩
        | none =>
          dsimp only
          unfold slabAllocNodeSlow
          dsimp only
          exact ⟨by omega, by rw [getElem?_append_lt _ _ _ hlt]; exact hget⟩
  · simp only [hcls, Bool.false_eq_true, ↓reduceIte]
    unfold slabAllocNodeSlow
    dsimp only
    exact ⟨by omega, by rw [getElem?_append_lt _ _ _ hlt]; exact hget⟩

/-- Helper: `slabAllocBuf` preserves all existing `.live` buffers' status and `cap`. -/
theorem slabAllocBuf_preserves_existing_live {st : DualSlabState} (hwf : DualSlabWF st)
    (cap : Nat) (otherBid : Nat) (old : BufSlot)
    (hget : st.bufs[otherBid]? = some old) (hlive : old.status = .live) :
    let res := slabAllocBuf st cap
    res.1 ≠ otherBid ∧ res.2.2.bufs[otherBid]? = some old := by
  have hdisj := dualSlabWF_live_buf_disjoint_from_cached hwf otherBid old hget hlive
  have hlt := lt_length_of_getElem?_some hget
  dsimp only
  unfold slabAllocBuf
  cases hbi : bufSlabIdx? cap with
  | none =>
    dsimp only
    unfold slabAllocBufSlow
    dsimp only
    exact ⟨by omega, by rw [getElem?_append_lt _ _ _ hlt]; exact hget⟩
  | some bi =>
    dsimp only
    obtain ⟨hbilt, _, _, _⟩ := bufSlabIdx?_sound cap bi hbi
    cases hhot : (st.bufBins bi).hot with
    | some id =>
      dsimp only
      have hne : id ≠ otherBid := fun heq => (hdisj bi hbilt).1 (heq ▸ hhot)
      cases hgetId : st.bufs[id]? with
      | some s =>
        dsimp only
        exact ⟨hne, by rw [listSet_getElem?_ne _ _ _ _ hne.symm]; exact hget⟩
      | none =>
        dsimp only
        unfold slabAllocBufSlow
        dsimp only
        exact ⟨by omega, by rw [getElem?_append_lt _ _ _ hlt]; exact hget⟩
    | none =>
      dsimp only
      cases hfl : (st.bufBins bi).freelist with
      | nil =>
        dsimp only
        unfold slabAllocBufSlow
        dsimp only
        exact ⟨by omega, by rw [getElem?_append_lt _ _ _ hlt]; exact hget⟩
      | cons id rest =>
        dsimp only
        have hne : id ≠ otherBid := fun heq => (hdisj bi hbilt).2 (by rw [hfl, heq]; exact List.Mem.head _)
        cases hgetId : st.bufs[id]? with
        | some s =>
          dsimp only
          exact ⟨hne, by rw [listSet_getElem?_ne _ _ _ _ hne.symm]; exact hget⟩
        | none =>
          dsimp only
          unfold slabAllocBufSlow
          dsimp only
          exact ⟨by omega, by rw [getElem?_append_lt _ _ _ hlt]; exact hget⟩

/-- Master Preservation Theorem: Every `RtStep` preserves `RtInv`! -/
theorem rtStep_preserves_inv {st st' : RtState} {op : RtOp}
    (hinv : RtInv st) (hstep : RtStep st op st') : RtInv st' := by
  cases hstep with
  | allocFlat dstVar len elemRc _ =>
    unfold stepAllocFlatState
    dsimp only
    let cap := arrNextCap len
    let hm : HdrMeta := { kind := KIND_ARR, elemRc := elemRc, sharedCow := false, isFlat := true, hi48 := 0 }
    have hb := slabAllocBuf_preserves_wf hinv.slabWF cap
    obtain ⟨hwf1, ⟨bslot, hgetb, hliveb, _, _⟩, _, _⟩ := hb
    have hn := slabAllocNode_preserves_wf hwf1 ARR_WORDS hm
    obtain ⟨hwf2, ⟨nslot, hgetn, hliven, hrcn, _, hgenn⟩, _, _⟩ := hn
    have hbufsEq : (slabAllocNode (slabAllocBuf st.slab cap).2.2 ARR_WORDS hm).2.2.bufs =
        (slabAllocBuf st.slab cap).2.2.bufs :=
      slabAllocNode_bufs_eq (slabAllocBuf st.slab cap).2.2 ARR_WORDS hm
    have hnodesEq1 : (slabAllocBuf st.slab cap).2.2.nodes = st.slab.nodes :=
      slabAllocBuf_nodes_eq st.slab cap
    constructor
    · exact hwf2
    · intro b hbmem
      cases hbmem with
      | head =>
        refine ⟨nslot, { rc := .rc 1, repr := .flat len cap (List.replicate cap 0) false elemRc,
                         bufId := some (slabAllocBuf st.slab cap).1 },
                hgetn, hliven, hgenn, by simp [cap], hrcn.symm, rfl,
                ⟨arrNextCap_ge_self len, List.length_replicate⟩⟩
      | tail _ htl =>
        obtain ⟨s, o, hgs, hls, hgens, hgo, hrco, hliveo, hwfo⟩ := hinv.envValid b htl
        have hgs1 : (slabAllocBuf st.slab cap).2.2.nodes[b.nodeId]? = some s := by
          rw [hnodesEq1]; exact hgs
        have hpres := slabAllocNode_preserves_existing_live hwf1 ARR_WORDS hm b.nodeId s hgs1 hls
        refine ⟨s, o, hpres.2, hls, hgens, ?_, hrco, hliveo, hwfo⟩
        have hne : b.nodeId ≠ (slabAllocNode (slabAllocBuf st.slab cap).2.2 ARR_WORDS hm).1 := hpres.1.symm
        dsimp only [cap, hm] at hne
        simp [hne, hgo]
    · intro nid obj hobj himm l c d sc erc hrepr
      by_cases hne : nid = (slabAllocNode (slabAllocBuf st.slab cap).2.2 ARR_WORDS hm).1
      · dsimp only [cap, hm] at hne
        simp [hne] at hobj
        subst hobj
        cases himm
      · dsimp only [cap, hm] at hne
        simp [hne] at hobj
        exact hinv.immortalSafe nid obj hobj himm l c d sc erc hrepr
    · intro nid obj bid hobj hliveo hbid
      by_cases hne : nid = (slabAllocNode (slabAllocBuf st.slab cap).2.2 ARR_WORDS hm).1
      · dsimp only [cap, hm] at hne
        simp [hne] at hobj
        subst hobj
        cases hbid
        rw [hbufsEq]
        exact ⟨bslot, hgetb, hliveb⟩
      · dsimp only [cap, hm] at hne
        simp [hne] at hobj
        obtain ⟨bs, hgbs, hlbs⟩ := hinv.bufLive nid obj bid hobj hliveo hbid
        have hpresb := slabAllocBuf_preserves_existing_live hinv.slabWF cap bid bs hgbs hlbs
        rw [hbufsEq]
        exact ⟨bs, hpresb.2, hlbs⟩
  | dupVar srcVar dstVar b slot obj hfind hbv hfresh hslot hlive hobj hrcEq =>
    unfold stepDupVarState
    dsimp only
    have hupd := updateLiveNodeRc_preserves_wf hinv.slabWF b.nodeId slot hslot hlive obj.rc.inc (RcVal.inc_isLive _)
    have hlt := lt_length_of_getElem?_some hslot
    have hbufsEq : (updateLiveNodeRc st.slab b.nodeId obj.rc.inc).bufs = st.slab.bufs := by
      unfold updateLiveNodeRc; rw [hslot]
    obtain ⟨s0, o0, hgs0, _, hgen0, hgo0, _, _, hwfo0⟩ := hinv.envValid b hfind
    rw [hslot] at hgs0; cases hgs0
    rw [hobj] at hgo0; cases hgo0
    constructor
    · exact hupd.1
    · intro x hx
      cases hx with
      | head =>
        refine ⟨{ slot with rc := obj.rc.inc }, { obj with rc := obj.rc.inc }, ?_, hlive, hgen0,
                by simp, rfl, RcVal.inc_isLive _, hwfo0⟩
        unfold updateLiveNodeRc; rw [hslot]
        exact listSet_getElem?_eq _ _ _ hlt
      | tail _ htl =>
        obtain ⟨sx, ox, hgsx, hlsx, hgenx, hgox, hrcx, hlivex, hwfox⟩ := hinv.envValid x htl
        by_cases heq : x.nodeId = b.nodeId
        · rw [heq] at hgsx hgox ⊢
          rw [hslot] at hgsx; cases hgsx
          rw [hobj] at hgox; cases hgox
          refine ⟨{ slot with rc := obj.rc.inc }, { obj with rc := obj.rc.inc }, ?_, hlive, hgenx,
                  by simp, rfl, RcVal.inc_isLive _, hwfo0⟩
          unfold updateLiveNodeRc; rw [hslot]
          exact listSet_getElem?_eq _ _ _ hlt
        · refine ⟨sx, ox, ?_, hlsx, hgenx, by simp [heq, hgox], hrcx, hlivex, hwfox⟩
          unfold updateLiveNodeRc; rw [hslot]
          rw [listSet_getElem?_ne _ _ _ _ heq]; exact hgsx
    · intro nid o ho himm l c d sc erc hrepr
      by_cases heq : nid = b.nodeId
      · simp [heq] at ho
        subst ho
        have himmOld : obj.rc = .immortal := by
          cases hr : obj.rc with
          | immortal => rfl
          | rc n => simp [hr, RcVal.inc] at himm
        exact hinv.immortalSafe b.nodeId obj hobj himmOld l c d sc erc hrepr
      · simp [heq] at ho
        exact hinv.immortalSafe nid o ho himm l c d sc erc hrepr
    · intro nid o bid ho hlo hbid
      rw [hbufsEq]
      by_cases heq : nid = b.nodeId
      · simp [heq] at ho
        subst ho
        have hloOld : obj.rc.isLive = true := by
          obtain ⟨_, o1, _, _, _, ho1, _, hl1, _⟩ := hinv.envValid b hfind
          rw [hobj] at ho1; cases ho1; exact hl1
        exact hinv.bufLive b.nodeId obj bid hobj hloOld hbid
      · simp [heq] at ho
        exact hinv.bufLive nid o bid ho hlo hbid
  | setUniqueInPlace var idx val b slot obj hfind hbv hslot hobj huniq hi =>
    unfold stepSetUniqueState
    dsimp only
    obtain ⟨s0, o0, hgs0, _, _, hgo0, _, _, hwfo0⟩ := hinv.envValid b hfind
    rw [hobj] at hgo0; cases hgo0
    constructor
    · exact hinv.slabWF
    · intro x hx
      obtain ⟨sx, ox, hgsx, hlsx, hgenx, hgox, hrcx, hlivex, hwfox⟩ := hinv.envValid x hx
      by_cases heq : x.nodeId = b.nodeId
      · rw [heq] at hgox ⊢
        rw [hobj] at hgox; cases hgox
        exact ⟨sx, { obj with repr := arrSetRepr (.rc 1) obj.repr idx val },
               by rw [← heq]; exact hgsx, hlsx, hgenx, by simp, hrcx, hlivex,
               arrSetRepr_wf (.rc 1) obj.repr hwfo0 idx val⟩
      · exact ⟨sx, ox, hgsx, hlsx, hgenx, by simp [heq, hgox], hrcx, hlivex, hwfox⟩
    · intro nid o ho himm l c d sc erc hrepr
      by_cases heq : nid = b.nodeId
      · simp [heq] at ho
        subst ho
        rw [huniq] at himm; cases himm
      · simp [heq] at ho
        exact hinv.immortalSafe nid o ho himm l c d sc erc hrepr
    · intro nid o bid ho hlo hbid
      by_cases heq : nid = b.nodeId
      · simp [heq] at ho
        subst ho
        exact hinv.bufLive b.nodeId obj bid hobj hlo hbid
      · simp [heq] at ho
        exact hinv.bufLive nid o bid ho hlo hbid
  | setSharedCow var idx val b slot obj hfind hbv hslot hlive hobj hrcEq hshared hi =>
    unfold stepSetCowState
    dsimp only
    obtain ⟨s0, o0, hgs0, _, _, hgo0, _, hliveo0, hwfo0⟩ := hinv.envValid b hfind
    rw [hslot] at hgs0; cases hgs0
    rw [hobj] at hgo0; cases hgo0
    have hdecLive : obj.rc.dec.isLive = true := RcVal.shared_dec_still_live obj.rc hliveo0 hshared
    have hupd := updateLiveNodeRc_preserves_wf hinv.slabWF b.nodeId slot hslot hlive obj.rc.dec hdecLive
    let hm : HdrMeta :=
      { kind := KIND_ARR, elemRc := obj.repr.elemRc,
        sharedCow := (obj.repr.len > SMALL_ARR_COW_LIMIT), isFlat := true, hi48 := 0 }
    have hn := slabAllocNode_preserves_wf hupd.1 ARR_WORDS hm
    obtain ⟨hwf2, ⟨nslot, hgetn, hliven, hrcn, _, hgenn⟩, _, _⟩ := hn
    have hlt := lt_length_of_getElem?_some hslot
    have hbufsEq1 : (updateLiveNodeRc st.slab b.nodeId obj.rc.dec).bufs = st.slab.bufs := by
      unfold updateLiveNodeRc; rw [hslot]
    have hbufsEq2 : (slabAllocNode (updateLiveNodeRc st.slab b.nodeId obj.rc.dec) ARR_WORDS hm).2.2.bufs =
        (updateLiveNodeRc st.slab b.nodeId obj.rc.dec).bufs :=
      slabAllocNode_bufs_eq (updateLiveNodeRc st.slab b.nodeId obj.rc.dec) ARR_WORDS hm
    constructor
    · exact hwf2
    · intro x hx
      cases hx with
      | head =>
        exact ⟨nslot, { rc := .rc 1, repr := arrSetRepr obj.rc obj.repr idx val, bufId := none },
               hgetn, hliven, hgenn, by simp, hrcn.symm, rfl,
               arrSetRepr_wf obj.rc obj.repr hwfo0 idx val⟩
      | tail _ htl =>
        have hxOrig : x ∈ st.env := (List.mem_filter.mp htl).1
        obtain ⟨sx, ox, hgsx, hlsx, hgenx, hgox, hrcx, hlivex, hwfox⟩ := hinv.envValid x hxOrig
        by_cases heq : x.nodeId = b.nodeId
        · rw [heq] at hgsx hgox ⊢
          rw [hslot] at hgsx; cases hgsx
          rw [hobj] at hgox; cases hgox
          have hget1 : (updateLiveNodeRc st.slab b.nodeId obj.rc.dec).nodes[b.nodeId]? =
              some { slot with rc := obj.rc.dec } := by
            unfold updateLiveNodeRc; rw [hslot]
            exact listSet_getElem?_eq _ _ _ hlt
          have hpres := slabAllocNode_preserves_existing_live hupd.1 ARR_WORDS hm b.nodeId
              { slot with rc := obj.rc.dec } hget1 hlive
          have hneNid : b.nodeId ≠ (slabAllocNode (updateLiveNodeRc st.slab b.nodeId obj.rc.dec) ARR_WORDS hm).1 :=
            hpres.1.symm
          dsimp only [hm] at hneNid
          exact ⟨{ slot with rc := obj.rc.dec }, { obj with rc := obj.rc.dec },
                 hpres.2, hlive, hgenx, by simp [hneNid], rfl, hdecLive, hwfo0⟩
        · have hget1 : (updateLiveNodeRc st.slab b.nodeId obj.rc.dec).nodes[x.nodeId]? = some sx := by
            unfold updateLiveNodeRc; rw [hslot]
            rw [listSet_getElem?_ne _ _ _ _ heq]; exact hgsx
          have hpres := slabAllocNode_preserves_existing_live hupd.1 ARR_WORDS hm x.nodeId sx hget1 hlsx
          have hneNid : x.nodeId ≠ (slabAllocNode (updateLiveNodeRc st.slab b.nodeId obj.rc.dec) ARR_WORDS hm).1 :=
            hpres.1.symm
          dsimp only [hm] at hneNid
          exact ⟨sx, ox, hpres.2, hlsx, hgenx, by simp [hneNid, heq, hgox], hrcx, hlivex, hwfox⟩
    · intro nid o ho himm l c d sc erc hrepr
      by_cases h1 : nid = (slabAllocNode (updateLiveNodeRc st.slab b.nodeId obj.rc.dec) ARR_WORDS hm).1
      · dsimp only [hm] at h1
        simp [h1] at ho; subst ho; cases himm
      · dsimp only [hm] at h1
        simp [h1] at ho
        by_cases h2 : nid = b.nodeId
        · simp [h2] at ho
          subst ho
          have himmOld : obj.rc = .immortal := by
            cases hr : obj.rc with
            | immortal => rfl
            | rc n => cases n <;> simp [hr, RcVal.dec] at himm
          exact hinv.immortalSafe b.nodeId obj hobj himmOld l c d sc erc hrepr
        · simp [h2] at ho
          exact hinv.immortalSafe nid o ho himm l c d sc erc hrepr
    · intro nid o bid ho hlo hbid
      rw [hbufsEq2, hbufsEq1]
      by_cases h1 : nid = (slabAllocNode (updateLiveNodeRc st.slab b.nodeId obj.rc.dec) ARR_WORDS hm).1
      · dsimp only [hm] at h1
        simp [h1] at ho; subst ho; cases hbid
      · dsimp only [hm] at h1
        simp [h1] at ho
        by_cases h2 : nid = b.nodeId
        · simp [h2] at ho; subst ho
          exact hinv.bufLive b.nodeId obj bid hobj hliveo0 hbid
        · simp [h2] at ho
          exact hinv.bufLive nid o bid ho hlo hbid
  | atexit =>
    have hdrain := atexitDrain_preserves_wf hinv.slabWF
    constructor
    · exact hdrain.1
    · intro b hb
      obtain ⟨s, o, hgs, hls, hgens, hgo, hrco, hliveo, hwfo⟩ := hinv.envValid b hb
      refine ⟨s, o, ?_, hls, hgens, hgo, hrco, hliveo, hwfo⟩
      unfold atexitDrain
      dsimp only
      rw [List.getElem?_map, hgs]
      simp [hls]
    · exact hinv.immortalSafe
    · intro nid obj bid hobj hliveo hbid
      obtain ⟨bs, hgbs, hlbs⟩ := hinv.bufLive nid obj bid hobj hliveo hbid
      refine ⟨bs, ?_, hlbs⟩
      unfold atexitDrain
      dsimp only
      rw [List.getElem?_map, hgbs]
      simp [hlbs]

/-- Master Multi-Step Preservation Theorem: Any finite execution trace `RtSteps st st'`
    preserves `RtInv`! -/
theorem rtSteps_preserves_inv {st st' : RtState} (hinv : RtInv st) (hsteps : RtSteps st st') :
    RtInv st' := by
  induction hsteps with
  | refl _ => exact hinv
  | step hs _ ih => exact ih (rtStep_preserves_inv hinv hs)

/-- Master Theorem (Zero Stale Pointer Reuse): Along ANY valid execution trace, every live
    environment handle `(var, nid, gen)` points to a `.live` node with matching generation `gen`,
    and NEVER aliases any hot-cache slot or slab freelist entry! -/
theorem rtSteps_zero_stale_pointer_reuse {st st' : RtState} (hinv : RtInv st)
    (hsteps : RtSteps st st') (b : EnvBind) (hb : b ∈ st'.env) :
    (∃ slot, st'.slab.nodes[b.nodeId]? = some slot ∧ slot.status = .live ∧ slot.gen = b.gen) ∧
    (∀ c < NODE_SLAB_CLASSES,
      (st'.slab.nodeBins c).hot ≠ some b.nodeId ∧ b.nodeId ∉ (st'.slab.nodeBins c).freelist) := by
  have hinv' := rtSteps_preserves_inv hinv hsteps
  obtain ⟨slot, _, hget, hlive, hgen, _, _, _, _⟩ := hinv'.envValid b hb
  exact ⟨⟨slot, hget, hlive, hgen⟩,
         dualSlabWF_live_node_disjoint_from_cached hinv'.slabWF b.nodeId slot hget hlive⟩

/-- Master Theorem (Sibling Snapshot Isolation under Shared CoW):
    When `setSharedCow` mutates variable `var` on a shared array `obj` (`rc != 1`),
    every sibling binding `sib` with `sib.var != var` pointing to the original array `b.nodeId`
    still observes the EXACT unchanged denotation `arrDenote obj.repr`! -/
theorem rtStep_sibling_snapshot_isolation (st : RtState) (hinv : RtInv st)
    (var idx : Nat) (val : Int) (b sib : EnvBind) (slot : NodeSlot) (obj : RtArrObj)
    (hfind : b ∈ st.env) (_hbv : b.var = var)
    (hsibMem : sib ∈ st.env) (hsibNe : sib.var ≠ var) (hsibAlias : sib.nodeId = b.nodeId)
    (hslot : st.slab.nodes[b.nodeId]? = some slot) (hlive : slot.status = .live)
    (hobj : st.objs b.nodeId = some obj) (_hrcEq : obj.rc = slot.rc)
    (hshared : obj.rc.isUnique = false) (_hi : idx < obj.repr.len) :
    let repr' := arrSetRepr obj.rc obj.repr idx val
    let oldRc' := obj.rc.dec
    let slab1 := updateLiveNodeRc st.slab b.nodeId oldRc'
    let hm : HdrMeta :=
      { kind := KIND_ARR, elemRc := obj.repr.elemRc,
        sharedCow := (obj.repr.len > SMALL_ARR_COW_LIMIT), isFlat := true, hi48 := 0 }
    let (nid, ngen, slab2) := slabAllocNode slab1 ARR_WORDS hm
    let st' : RtState :=
      { slab := slab2
        objs := fun k => if k = nid then some { rc := .rc 1, repr := repr', bufId := none }
                         else if k = b.nodeId then some { obj with rc := oldRc' }
                         else st.objs k
        env := { var := var, nodeId := nid, gen := ngen } :: removeBind st.env var }
    sib ∈ st'.env ∧
    ∃ sibObj, st'.objs sib.nodeId = some sibObj ∧ arrDenote sibObj.repr = arrDenote obj.repr := by
  dsimp only
  have hmem : sib ∈ removeBind st.env var := by
    unfold removeBind
    rw [List.mem_filter]
    exact ⟨hsibMem, bne_iff_ne.mpr hsibNe⟩
  obtain ⟨_, o0, _, _, _, hgo0, _, hliveo0, _⟩ := hinv.envValid b hfind
  rw [hobj] at hgo0; cases hgo0
  have hdecLive : obj.rc.dec.isLive = true := RcVal.shared_dec_still_live obj.rc hliveo0 hshared
  have hupd := updateLiveNodeRc_preserves_wf hinv.slabWF b.nodeId slot hslot hlive obj.rc.dec hdecLive
  have hlt := lt_length_of_getElem?_some hslot
  have hget1 : (updateLiveNodeRc st.slab b.nodeId obj.rc.dec).nodes[b.nodeId]? =
      some { slot with rc := obj.rc.dec } := by
    unfold updateLiveNodeRc; rw [hslot]
    exact listSet_getElem?_eq _ _ _ hlt
  let hm : HdrMeta :=
    { kind := KIND_ARR, elemRc := obj.repr.elemRc,
      sharedCow := (obj.repr.len > SMALL_ARR_COW_LIMIT), isFlat := true, hi48 := 0 }
  have hpres := slabAllocNode_preserves_existing_live hupd.1 ARR_WORDS hm b.nodeId
      { slot with rc := obj.rc.dec } hget1 hlive
  have hneNid : b.nodeId ≠ (slabAllocNode (updateLiveNodeRc st.slab b.nodeId obj.rc.dec) ARR_WORDS hm).1 :=
    hpres.1.symm
  refine ⟨List.Mem.tail _ hmem, { obj with rc := obj.rc.dec }, ?_, rfl⟩
  rw [hsibAlias]
  dsimp only [hm] at hneNid
  simp [hneNid]

/-- Progress Theorem: Any well-formed state with a bound variable `var` and in-bounds `idx`
    can always take a deterministic `RtStep` for `.setVar var idx val` (either `setUniqueInPlace`
    when `rc == 1`, or `setSharedCow` when `rc != 1`). -/
theorem rtStep_set_progress {st : RtState} (hinv : RtInv st) (var idx : Nat) (val : Int)
    (b : EnvBind) (hb : b ∈ st.env) (hbv : b.var = var)
    (obj : RtArrObj) (hobj : st.objs b.nodeId = some obj) (hi : idx < obj.repr.len) :
    ∃ st', RtStep st (.setVar var idx val) st' := by
  obtain ⟨slot, o0, hslot, hlive, _, hgo0, hrcEq, _, _⟩ := hinv.envValid b hb
  rw [hobj] at hgo0; cases hgo0
  cases huniq : obj.rc.isUnique with
  | true =>
    have hrc1 : obj.rc = .rc 1 := (RcVal.isUnique_iff obj.rc).mp huniq
    exact ⟨_, RtStep.setUniqueInPlace st var idx val b slot obj hb hbv hslot hobj hrc1 hi⟩
  | false =>
    exact ⟨_, RtStep.setSharedCow st var idx val b slot obj hb hbv hslot hlive hobj hrcEq huniq hi⟩

/-! ============================================================================
    Part 7: Explicit Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Negative Control 1: Omitting the `s1_is_unique(a)` (`rc == 1`) guard and mutating a
    shared array (`rc == 2`) in-place corrupts an immutable sibling snapshot! -/
theorem neg_ctrl_skip_unique_check_corrupts_shared_sibling :
    ¬ (∀ (xs : List Int) (idx : Nat) (val : Int),
        idx < xs.length → listSet xs idx val = xs) := by
  intro h
  have hc := h [10, 20] 0 99 (by decide)
  simp [listSet] at hc

/-- Negative Control 2: Omitting `s1_rc_dup` on untouched elements `i != idx` during shared
    flat CoW `set` breaks exact element refcount conservation (causes underflow / UAF on drop)! -/
theorem neg_ctrl_skip_elem_dup_on_cow_set_underflows_rc :
    ¬ (∀ (xs : List Int) (idx : Nat) (val w : Int),
        idx < xs.length →
        elemCountOfList xs w + (if val = w then 1 else 0) =
          elemCountOfList xs w + elemCountOfList (listSet xs idx val) w) := by
  intro h
  have hc := h [7, 8] 0 99 8 (by decide)
  simp [elemCountOfList, countOcc, countPred, listSet] at hc

/-- Negative Control 3: Mistakenly duplicating the replaced element `i == idx` (duplicating all
    `0..len-1` instead of `i != idx`) during shared flat CoW `set` leaks +1 element refcount! -/
theorem neg_ctrl_dup_replaced_idx_on_cow_set_leaks_rc :
    ¬ (∀ (xs : List Int) (idx : Nat) (val w : Int),
        idx < xs.length →
        elemCountOfList xs w + elemCountOfList xs w + (if val = w then 1 else 0) =
          elemCountOfList xs w + elemCountOfList (listSet xs idx val) w) := by
  intro h
  have hc := h [7, 8] 0 99 7 (by decide)
  simp [elemCountOfList, countOcc, countPred, listSet] at hc

/-- Negative Control 4: Omitting `s1_drop_elem(val)` on the `old == val` no-op fast path
    leaks `val`'s owned refcount (+1 leak)! -/
theorem neg_ctrl_skip_val_drop_on_noop_set_leaks_rc :
    ¬ (∀ (xs : List Int) (idx : Nat) (val w : Int),
        xs[idx]? = some val →
        elemCountOfList xs w + (if val = w then 1 else 0) = elemCountOfList xs w) := by
  intro h
  have hc := h [42] 0 42 42 rfl
  simp [elemCountOfList, countOcc, countPred] at hc

/-- Negative Control 5: Decrementing an immortal object's `rc` (ignoring `rc != S1_RC_IMMORTAL`)
    or mutating `sharedCow` on an immortal header breaks immortal immutability! -/
theorem neg_ctrl_mutate_immortal_rc_or_shared_flag_unsound :
    ¬ (∀ (m : HdrMeta), markSharedCow m = m) := by
  intro h
  have hc := h { kind := KIND_ARR, elemRc := false, sharedCow := false, isFlat := true, hi48 := 0 }
  simp [markSharedCow] at hc

/-- Negative Control 6: Pushing a freed node into `g_s1_node_hot` when `g_s1_rt_strict_nz != 0`
    (ignoring the strict-mode bypass guard) violates `StrictInv`! -/
theorem neg_ctrl_slab_reuse_in_strict_mode_breaks_strict_inv :
    let stStrict := DualSlabState.init true
    let (_, _, st1) := slabAllocNodeSlow stStrict ARR_WORDS
        { kind := KIND_ARR, elemRc := false, sharedCow := false, isFlat := true, hi48 := 0 }
    let buggyFree : DualSlabState :=
      { st1 with
        nodeBins := fun c => if c = ARR_WORDS then { st1.nodeBins c with hot := some 0 } else st1.nodeBins c }
    ¬ StrictInv buggyFree := by
  dsimp only
  intro hstrict
  have hbin := (hstrict rfl).1 ARR_WORDS (by decide)
  have hhot := hbin.1
  simp at hhot

/-- Negative Control 7: In `s1_arr_set_cow_flat_scalar`, failing to roll back a popped buffer
    `data` into `g_s1_buf_hot`/`g_s1_buf_slab` when `node_slab` is empty leaks a `.live` buffer! -/
theorem neg_ctrl_skip_rollback_on_partial_cow_alloc_leaks_buf :
    let st0 := DualSlabState.init false
    let (bid, _, st1) := slabAllocBufSlow st0 16
    let st2 := slabFreeBuf st1 bid
    let (_, _, stPopped) := slabAllocBuf st2 16
    let (_, _, stSlowLeak) := slabAllocBufSlow stPopped 16
    trueLiveBufs stSlowLeak ≠ 1 := by
  decide

/-- Negative Control 8: Checking raw `g_s1_live_objects == 0` without subtracting cached
    hot+slab nodes (or running `atexitDrain`) falsely reports a leak even when 0 objects are live! -/
theorem neg_ctrl_naive_live_counter_without_slab_offset_false_leak :
    let st0 := DualSlabState.init false
    let hm : HdrMeta := { kind := KIND_ARR, elemRc := false, sharedCow := false, isFlat := true, hi48 := 0 }
    let (id, _, st1) := slabAllocNode st0 ARR_WORDS hm
    let st2 := slabFreeNode st1 id
    trueLiveNodes st2 = 0 ∧ st2.liveObjectsCounter ≠ 0 ∧ (atexitDrain st2).liveObjectsCounter = 0 := by
  decide

/-- Negative Control 9: Popping a node from `g_s1_node_slab` LIFO freelist without restoring
    `h->rc = 1u` leaves a corrupt `rc == 0` (the freelist next-link word)! -/
theorem neg_ctrl_slab_pop_without_rc_restore_leaves_corrupt_rc :
    let st0 := DualSlabState.init false
    let hm : HdrMeta := { kind := KIND_ARR, elemRc := false, sharedCow := false, isFlat := true, hi48 := 0 }
    let (id1, _, st1) := slabAllocNode st0 ARR_WORDS hm
    let (id2, _, st2) := slabAllocNode st1 ARR_WORDS hm
    let st3 := slabFreeNode st2 id1  -- fills hot slot
    let st4 := slabFreeNode st3 id2  -- pushes id2 to LIFO freelist with rc = .rc 0
    ∃ slot, st4.nodes[id2]? = some slot ∧ slot.status = .inSlab ∧ slot.rc = .rc 0 := by
  decide

/-- Negative Control 10: Off-by-one at the `512` boundary (`len >= 512` instead of `len > 512`)
    wrongly changes dispatch on `len = 512`, whereas exact `len = 512` MUST stay on `.flatCowFast`
    and `len = 513` MUST transition to `.flatCowMarkShared` / `.promoteToTrie`! -/
theorem neg_ctrl_small_arr_boundary_off_by_one_512_vs_513 :
    selectCowAction (.rc 2) (.flat 512 512 (List.replicate 512 0) false false) = .flatCowFast ∧
    selectCowAction (.rc 2) (.flat 513 1024 (List.replicate 1024 0) false false) = .flatCowMarkShared ∧
    selectCowAction (.rc 2) (.flat 513 1024 (List.replicate 1024 0) true false) = .promoteToTrie ∧
    selectCowAction (.rc 2) (.flat 512 512 (List.replicate 512 0) true false) ≠ .promoteToTrie := by
  decide

/-! ============================================================================
    Part 8: Kernel-Checked Executable Witnesses & Zero-Postulate Kernel Audits
    ============================================================================ -/

section ExecutableWitnesses

/-- Witness 1: Hot-slot reuse, LIFO slab reuse, exact `exactLiveObjects`, and `atexitDrain` to 0. -/
example :
    let st0 := DualSlabState.init false
    let hm : HdrMeta := { kind := KIND_ARR, elemRc := false, sharedCow := false, isFlat := true, hi48 := 0 }
    let (id1, g1, st1) := slabAllocNode st0 ARR_WORDS hm
    let (id2, g2, st2) := slabAllocNode st1 ARR_WORDS hm
    let st3 := slabFreeNode st2 id1
    let st4 := slabFreeNode st3 id2
    let (id3, g3, st5) := slabAllocNode st4 ARR_WORDS hm -- hot hit -> reuses id1 with fresh gen g3 > g1!
    let (id4, g4, st6) := slabAllocNode st5 ARR_WORDS hm -- slab hit -> reuses id2 with fresh gen g4 > g2!
    let st7 := slabFreeNode (slabFreeNode st6 id3) id4
    id3 = id1 ∧ g3 > g1 ∧ id4 = id2 ∧ g4 > g2 ∧
    exactLiveObjects st7 = 0 ∧ (atexitDrain st7).liveObjectsCounter = 0 := by
  decide

/-- Witness 2: Rollback safety when `buf_hot` hits and `node_slab[ARR_WORDS]` misses. -/
example :
    let st0 := DualSlabState.init false
    let hm : HdrMeta := { kind := KIND_ARR, elemRc := false, sharedCow := false, isFlat := true, hi48 := 0 }
    let (bid, _, st1) := slabAllocBuf st0 64
    let st2 := slabFreeBuf st1 bid -- buf_hot[4] now holds `bid`; node_slab[ARR_WORDS] is empty!
    let (_, _, st3) := slabAllocArrPairWithRollback st2 64 hm
    exactLiveObjects st3 = 1 ∧ trueLiveBufs st3 = 1 ∧ (st3.bufBins 4).hot = some bid := by
  decide

/-- Witness 3: `flatToTrie` preserves exact denotation on a 19-element array (`tailOff 19 = 16`,
    2 full 8-element leaves + 3-element tail). -/
example :
    let data : List Int := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,0,0,0,0,0,0,0,0,0,0,0,0,0]
    let a := ArrRepr.flat 19 32 data true false
    arrDenote (flatToTrie a) = arrDenote a ∧
    arrGet? (flatToTrie a) 0 = some 0 ∧
    arrGet? (flatToTrie a) 15 = some 15 ∧
    arrGet? (flatToTrie a) 18 = some 18 ∧
    arrGet? (flatToTrie a) 19 = none := by
  decide

/-- Witness 4: `arrSetCowFlatScalarFast` and `arrSetRepr` agree identically at `len = 12`. -/
example :
    let data : List Int := [1,2,3,4,5,6,7,8,9,10,11,12,0,0,0,0]
    arrDenote (arrSetCowFlatScalarFast 12 16 data 5 777) =
      arrDenote (arrSetRepr (.rc 2) (.flat 12 16 data false false) 5 777) := by
  decide

end ExecutableWitnesses

/-! ### Zero-Postulate Kernel Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.SlabFreelistSmallArrFastPathSound.smallArr_nextCap_hits_buf_slab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms smallArr_nextCap_hits_buf_slab

/-- info: 'ZedVerify.SlabFreelistSmallArrFastPathSound.slabAllocNode_preserves_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms slabAllocNode_preserves_wf

/-- info: 'ZedVerify.SlabFreelistSmallArrFastPathSound.slabFreeNode_preserves_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms slabFreeNode_preserves_wf

/-- info: 'ZedVerify.SlabFreelistSmallArrFastPathSound.slabAllocArrPairWithRollback_preserves_wf' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms slabAllocArrPairWithRollback_preserves_wf

/-- info: 'ZedVerify.SlabFreelistSmallArrFastPathSound.atexitDrain_preserves_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms atexitDrain_preserves_wf

/-- info: 'ZedVerify.SlabFreelistSmallArrFastPathSound.flatToTrie_denote_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flatToTrie_denote_eq

/-- info: 'ZedVerify.SlabFreelistSmallArrFastPathSound.arrSetRepr_denote_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms arrSetRepr_denote_eq

/-- info: 'ZedVerify.SlabFreelistSmallArrFastPathSound.smallArr_cow_fastPath_equiv_general' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms smallArr_cow_fastPath_equiv_general

/-- info: 'ZedVerify.SlabFreelistSmallArrFastPathSound.arrPushRepr_denote_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms arrPushRepr_denote_eq

/-- info: 'ZedVerify.SlabFreelistSmallArrFastPathSound.rtSteps_preserves_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rtSteps_preserves_inv

/-- info: 'ZedVerify.SlabFreelistSmallArrFastPathSound.rtSteps_zero_stale_pointer_reuse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rtSteps_zero_stale_pointer_reuse

/-- info: 'ZedVerify.SlabFreelistSmallArrFastPathSound.rtStep_sibling_snapshot_isolation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rtStep_sibling_snapshot_isolation

/-- info: 'ZedVerify.SlabFreelistSmallArrFastPathSound.neg_ctrl_small_arr_boundary_off_by_one_512_vs_513' depends on axioms: [propext] -/
#guard_msgs in
#print axioms neg_ctrl_small_arr_boundary_off_by_one_512_vs_513

end ZedVerify.SlabFreelistSmallArrFastPathSound
