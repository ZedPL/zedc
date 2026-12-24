/-
  Zero-Trust Lean 4 Proofs (`--trust=0 -DwarningAsError=true`):
  Content-Addressed `.zedi` Export-Hash Cutoff & Bounded LRU Build-Cache Soundness
  (`crates/zed-driver/src/zedi_cache.rs`, `crates/zed-driver/src/zedi_codec.rs`):
  (1) Content-addressed cache keyed by `(unit_source_hash, dep_interface_hashes,
      compiler_config_hash)`: cache-hit bit-equivalence (`cached_compile == cold_compile`),
      hit-path MRU promotion preserving occupancy, and `--no-cache` bypass equivalence.
  (2) `.zedi` interface-hash cutoff soundness: implementation-only edits preserving a
      unit's canonical `.zedi` interface hash preserve downstream cache keys and compiled
      artifacts bit-identically (both full and selective multi-unit cutoffs).
  (3) Deterministic bounded-byte & bounded-entry LRU eviction (`total_bytes <= max_bytes`
      and `length <= max_entries`): capacity invariant preservation across single inserts,
      evictions, removals, touches, and arbitrary operation traces; oversized rejection;
      MRU survival; and deterministic oldest-first (tail) eviction order.
  (4) Fail-closed rejection on digest mismatch, bad magic, unsupported version, and
      oversized frames, with corrupt-entry eviction and cold-compile fallback soundness.
-/
namespace ZedVerify.GlobalCacheLruSound

abbrev ModuleId := Nat
abbrev Digest := Nat
abbrev Artifact := Nat

/-! ## 1. Content-Addressed Key, `.zedi` Wire Frame & Fail-Closed Verification -/

/-- Canonical content-addressed compiler cache key
    `(unit_source_hash, dep_interface_hashes, compiler_config_hash)`. -/
structure CacheKey where
  unitSourceHash : Digest
  depInterfaceHashes : List Digest
  compilerConfigHash : Digest
  deriving DecidableEq, Repr

/-- Fail-closed `.zedi` frame decode errors mirroring `ZediCodecError`. -/
inductive ZediError where
  | badMagic
  | unsupportedVersion
  | frameTooLarge
  | digestMismatch
  deriving DecidableEq, Repr

/-- Framed `.zedi` artifact stored in the content-addressed cache. -/
structure ZediFrame where
  magic : Nat
  version : Nat
  sizeBytes : Nat
  artifact : Artifact
  storedTag : Digest
  deriving DecidableEq, Repr

/-- Deterministic compiler and `.zedi` framing semantics. -/
structure CompilerSem where
  compileUnit : CacheKey → Artifact
  tagOf : CacheKey → Nat → Artifact → Digest
  expectedMagic : Nat
  expectedVersion : Nat
  maxFrameBytes : Nat

/-- Construct a valid, integrity-tagged `.zedi` frame for `k`. -/
def encodeFrame (sem : CompilerSem) (k : CacheKey) (sizeBytes : Nat) (a : Artifact) : ZediFrame :=
  { magic := sem.expectedMagic
    version := sem.expectedVersion
    sizeBytes := sizeBytes
    artifact := a
    storedTag := sem.tagOf k sizeBytes a }

/-- Fail-closed `.zedi` frame verification mirroring `decode_zedi`. -/
def decodeVerifiedFrame (sem : CompilerSem) (k : CacheKey) (f : ZediFrame) :
    Except ZediError Artifact :=
  if f.sizeBytes > sem.maxFrameBytes then
    Except.error ZediError.frameTooLarge
  else if f.magic != sem.expectedMagic then
    Except.error ZediError.badMagic
  else if f.version != sem.expectedVersion then
    Except.error ZediError.unsupportedVersion
  else if f.storedTag != sem.tagOf k f.sizeBytes f.artifact then
    Except.error ZediError.digestMismatch
  else
    Except.ok f.artifact

theorem decode_roundtrip_ok (sem : CompilerSem) (k : CacheKey) (sz : Nat) (a : Artifact)
    (hsz : sz ≤ sem.maxFrameBytes) :
    decodeVerifiedFrame sem k (encodeFrame sem k sz a) = Except.ok a := by
  unfold decodeVerifiedFrame encodeFrame
  have hnot : ¬ (sz > sem.maxFrameBytes) := by omega
  simp [hnot]

theorem decode_rejects_oversized (sem : CompilerSem) (k : CacheKey) (f : ZediFrame)
    (hbig : f.sizeBytes > sem.maxFrameBytes) :
    decodeVerifiedFrame sem k f = Except.error ZediError.frameTooLarge := by
  unfold decodeVerifiedFrame
  simp [hbig]

theorem decode_rejects_bad_magic (sem : CompilerSem) (k : CacheKey) (f : ZediFrame)
    (hsz : f.sizeBytes ≤ sem.maxFrameBytes) (hmag : f.magic ≠ sem.expectedMagic) :
    decodeVerifiedFrame sem k f = Except.error ZediError.badMagic := by
  unfold decodeVerifiedFrame
  have hnot : ¬ (f.sizeBytes > sem.maxFrameBytes) := by omega
  have hne : (f.magic != sem.expectedMagic) = true := bne_iff_ne.mpr hmag
  simp [hnot, hne]

theorem decode_rejects_bad_version (sem : CompilerSem) (k : CacheKey) (f : ZediFrame)
    (hsz : f.sizeBytes ≤ sem.maxFrameBytes) (hmag : f.magic = sem.expectedMagic)
    (hver : f.version ≠ sem.expectedVersion) :
    decodeVerifiedFrame sem k f = Except.error ZediError.unsupportedVersion := by
  unfold decodeVerifiedFrame
  have hnot : ¬ (f.sizeBytes > sem.maxFrameBytes) := by omega
  have hne : (f.version != sem.expectedVersion) = true := bne_iff_ne.mpr hver
  simp [hnot, hmag, hne]

theorem decode_rejects_digest_mismatch (sem : CompilerSem) (k : CacheKey) (f : ZediFrame)
    (hsz : f.sizeBytes ≤ sem.maxFrameBytes) (hmag : f.magic = sem.expectedMagic)
    (hver : f.version = sem.expectedVersion)
    (htag : f.storedTag ≠ sem.tagOf k f.sizeBytes f.artifact) :
    decodeVerifiedFrame sem k f = Except.error ZediError.digestMismatch := by
  unfold decodeVerifiedFrame
  have hnot : ¬ (f.sizeBytes > sem.maxFrameBytes) := by omega
  have hne : (f.storedTag != sem.tagOf k f.sizeBytes f.artifact) = true := bne_iff_ne.mpr htag
  simp [hnot, hmag, hver, hne]

theorem decode_ok_implies_tag_eq (sem : CompilerSem) (k : CacheKey) (f : ZediFrame) (a : Artifact)
    (hok : decodeVerifiedFrame sem k f = Except.ok a) :
    f.sizeBytes ≤ sem.maxFrameBytes ∧
    f.magic = sem.expectedMagic ∧
    f.version = sem.expectedVersion ∧
    f.storedTag = sem.tagOf k f.sizeBytes f.artifact ∧
    a = f.artifact := by
  unfold decodeVerifiedFrame at hok
  split at hok
  · cases hok
  · rename_i h1
    split at hok
    · cases hok
    · rename_i h2
      split at hok
      · cases hok
      · rename_i h3
        split at hok
        · cases hok
        · rename_i h4
          injection hok with ha
          refine ⟨by omega, ?_, ?_, ?_, ha.symm⟩
          · exact of_decide_eq_true (by simpa using h2)
          · exact of_decide_eq_true (by simpa using h3)
          · exact of_decide_eq_true (by simpa using h4)

/-! ## 2. Deterministic Bounded-Byte & Bounded-Entry LRU Cache Model -/

/-- One live entry in the bounded-LRU cache, ordered MRU-at-head to LRU-at-tail. -/
structure CacheEntry where
  key : CacheKey
  frame : ZediFrame
  deriving DecidableEq, Repr

/-- Total byte occupancy of an LRU entry list. -/
def totalBytes : List CacheEntry → Nat
  | [] => 0
  | e :: es => e.frame.sizeBytes + totalBytes es

/-- Distinct-key invariant on an LRU list. -/
def NoDupKeys : List CacheEntry → Prop
  | [] => True
  | e :: es => (∀ x ∈ es, x.key ≠ e.key) ∧ NoDupKeys es

/-- Soundness invariant: every cached entry holds the exact `compileUnit` artifact
    and a valid integrity tag. -/
def EntrySound (sem : CompilerSem) (e : CacheEntry) : Prop :=
  e.frame = encodeFrame sem e.key e.frame.sizeBytes (sem.compileUnit e.key) ∧
  e.frame.sizeBytes ≤ sem.maxFrameBytes

def AllSound (sem : CompilerSem) (es : List CacheEntry) : Prop :=
  ∀ e ∈ es, EntrySound sem e

/-- Linear lookup by `CacheKey`. -/
def lookupKey : List CacheEntry → CacheKey → Option CacheEntry
  | [], _ => none
  | e :: es, k => if e.key == k then some e else lookupKey es k

/-- Remove all occurrences of `k` while preserving relative MRU-to-LRU order. -/
def removeKey : List CacheEntry → CacheKey → List CacheEntry
  | [], _ => []
  | e :: es, k => if e.key == k then removeKey es k else e :: removeKey es k

/-- Drop the single oldest (tail/LRU) entry from a non-empty list. -/
def dropOldest : List CacheEntry → List CacheEntry
  | [] => []
  | [_] => []
  | e :: e2 :: es => e :: dropOldest (e2 :: es)

/-- Deterministic fuel-bounded LRU eviction loop dropping the oldest (tail) entry
    until `totalBytes ≤ maxBytes ∧ length ≤ maxEntries`. -/
def evictFuel (maxBytes maxEntries : Nat) : Nat → List CacheEntry → List CacheEntry
  | 0, es => es
  | fuel + 1, es =>
      if totalBytes es ≤ maxBytes && es.length ≤ maxEntries then
        es
      else
        evictFuel maxBytes maxEntries fuel (dropOldest es)

/-- Top-level deterministic LRU eviction using `es.length` as exact fuel. -/
def evictToCap (maxBytes maxEntries : Nat) (es : List CacheEntry) : List CacheEntry :=
  evictFuel maxBytes maxEntries es.length es

/-- Bounded-LRU build cache state mirroring `ZediLruIndex` / `ZediDiskCache`. -/
structure LruCache where
  maxBytes : Nat
  maxEntries : Nat
  noCache : Bool
  entries : List CacheEntry
  deriving DecidableEq, Repr

/-- Full cache invariant: distinct keys, sound entries, and strict capacity bounds. -/
def WellFormed (sem : CompilerSem) (st : LruCache) : Prop :=
  NoDupKeys st.entries ∧
  AllSound sem st.entries ∧
  totalBytes st.entries ≤ st.maxBytes ∧
  st.entries.length ≤ st.maxEntries

/-- Empty cache with explicit caps. -/
def LruCache.empty (maxBytes maxEntries : Nat) (noCache : Bool := false) : LruCache :=
  { maxBytes := maxBytes, maxEntries := maxEntries, noCache := noCache, entries := [] }

theorem empty_wellFormed (sem : CompilerSem) (maxB maxE : Nat) (nc : Bool) :
    WellFormed sem (LruCache.empty maxB maxE nc) := by
  refine ⟨trivial, ?_, Nat.zero_le _, Nat.zero_le _⟩
  intro e he
  cases he

/-! ### Helper Lemmas on `totalBytes`, `NoDupKeys`, `lookupKey`, `removeKey`, `dropOldest` -/

private theorem totalBytes_append (xs ys : List CacheEntry) :
    totalBytes (xs ++ ys) = totalBytes xs + totalBytes ys := by
  induction xs with
  | nil => simp [totalBytes]
  | cons x xs ih => simp [totalBytes, ih, Nat.add_assoc]

theorem lookupKey_mem {es : List CacheEntry} {k : CacheKey} {e : CacheEntry}
    (h : lookupKey es k = some e) : e ∈ es ∧ e.key = k := by
  induction es with
  | nil => cases h
  | cons x xs ih =>
      unfold lookupKey at h
      cases hkx : (x.key == k) with
      | true =>
          simp [hkx] at h
          subst h
          exact ⟨List.Mem.head _, beq_iff_eq.mp hkx⟩
      | false =>
          simp [hkx] at h
          rcases ih h with ⟨hmem, hkeq⟩
          exact ⟨List.Mem.tail _ hmem, hkeq⟩

theorem removeKey_mem_imp {es : List CacheEntry} {k : CacheKey} {x : CacheEntry}
    (hx : x ∈ removeKey es k) : x ∈ es ∧ x.key ≠ k := by
  induction es with
  | nil => cases hx
  | cons e es ih =>
      unfold removeKey at hx
      cases hke : (e.key == k) with
      | true =>
          simp [hke] at hx
          rcases ih hx with ⟨hmem, hne⟩
          exact ⟨List.Mem.tail _ hmem, hne⟩
      | false =>
          simp [hke] at hx
          rcases hx with rfl | htail
          · exact ⟨List.Mem.head _, beq_eq_false_iff_ne.mp hke⟩
          · rcases ih htail with ⟨hmem, hne⟩
            exact ⟨List.Mem.tail _ hmem, hne⟩

theorem removeKey_preserves_nodup {es : List CacheEntry} (k : CacheKey)
    (hnd : NoDupKeys es) : NoDupKeys (removeKey es k) := by
  induction es with
  | nil => trivial
  | cons e es ih =>
      rcases hnd with ⟨hhead, htail⟩
      unfold removeKey
      cases hke : (e.key == k) with
      | true =>
          simp only [↓reduceIte]
          exact ih htail
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, ih htail⟩
          intro x hx
          exact hhead x (removeKey_mem_imp hx).1

theorem removeKey_preserves_sound {sem : CompilerSem} {es : List CacheEntry} (k : CacheKey)
    (hs : AllSound sem es) : AllSound sem (removeKey es k) := by
  intro x hx
  exact hs x (removeKey_mem_imp hx).1

theorem removeKey_totalBytes_le (es : List CacheEntry) (k : CacheKey) :
    totalBytes (removeKey es k) ≤ totalBytes es := by
  induction es with
  | nil => exact Nat.le_refl 0
  | cons e es ih =>
      simp only [removeKey]
      cases hke : (e.key == k) with
      | true =>
          simp only [↓reduceIte, totalBytes]
          omega
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, totalBytes]
          omega

theorem removeKey_length_le (es : List CacheEntry) (k : CacheKey) :
    (removeKey es k).length ≤ es.length := by
  induction es with
  | nil => exact Nat.le_refl 0
  | cons e es ih =>
      simp only [removeKey]
      cases hke : (e.key == k) with
      | true =>
          simp only [↓reduceIte, List.length_cons]
          omega
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega

theorem removeKey_totalBytes_eq_of_lookup {es : List CacheEntry} {k : CacheKey} {e : CacheEntry}
    (hnd : NoDupKeys es) (hlook : lookupKey es k = some e) :
    e.frame.sizeBytes + totalBytes (removeKey es k) = totalBytes es := by
  induction es with
  | nil => cases hlook
  | cons x xs ih =>
      rcases hnd with ⟨hhead, htail⟩
      unfold lookupKey at hlook
      cases hkx : (x.key == k) with
      | true =>
          simp [hkx] at hlook
          subst hlook
          have hxk : x.key = k := beq_iff_eq.mp hkx
          have hrem : removeKey xs k = xs := by
            clear ih
            induction xs with
            | nil => rfl
            | cons y ys ihy =>
                have hyne : y.key ≠ k := by
                  rw [← hxk]
                  exact hhead y (List.Mem.head _)
                have hbeq : (y.key == k) = false := beq_false_of_ne hyne
                simp only [removeKey, hbeq, Bool.false_eq_true, ↓reduceIte]
                congr 1
                exact ihy (fun z hz => hhead z (List.Mem.tail _ hz)) htail.2
          simp [removeKey, hkx, hrem, totalBytes]
      | false =>
          simp [hkx] at hlook
          have ih' := ih htail hlook
          simp [removeKey, hkx, totalBytes]
          omega

theorem removeKey_length_eq_of_lookup {es : List CacheEntry} {k : CacheKey} {e : CacheEntry}
    (hnd : NoDupKeys es) (hlook : lookupKey es k = some e) :
    (removeKey es k).length + 1 = es.length := by
  induction es with
  | nil => cases hlook
  | cons x xs ih =>
      rcases hnd with ⟨hhead, htail⟩
      unfold lookupKey at hlook
      cases hkx : (x.key == k) with
      | true =>
          simp [hkx] at hlook
          subst hlook
          have hxk : x.key = k := beq_iff_eq.mp hkx
          have hrem : removeKey xs k = xs := by
            clear ih
            induction xs with
            | nil => rfl
            | cons y ys ihy =>
                have hyne : y.key ≠ k := by
                  rw [← hxk]
                  exact hhead y (List.Mem.head _)
                have hbeq : (y.key == k) = false := beq_false_of_ne hyne
                simp only [removeKey, hbeq, Bool.false_eq_true, ↓reduceIte]
                congr 1
                exact ihy (fun z hz => hhead z (List.Mem.tail _ hz)) htail.2
          simp [removeKey, hkx, hrem]
      | false =>
          simp [hkx] at hlook
          have ih' := ih htail hlook
          simp [removeKey, hkx]
          omega

theorem dropOldest_length (es : List CacheEntry) :
    (dropOldest es).length = es.length - 1 := by
  match es with
  | [] => rfl
  | [_] => rfl
  | e :: e2 :: rest =>
      simp only [dropOldest, List.length_cons]
      have ih := dropOldest_length (e2 :: rest)
      simp only [List.length_cons] at ih
      omega

theorem dropOldest_mem_imp {es : List CacheEntry} {x : CacheEntry}
    (hx : x ∈ dropOldest es) : x ∈ es := by
  match es with
  | [] => cases hx
  | [_] => cases hx
  | e :: e2 :: rest =>
      simp only [dropOldest] at hx
      cases hx with
      | head => exact List.Mem.head _
      | tail _ htail => exact List.Mem.tail _ (dropOldest_mem_imp htail)

theorem dropOldest_preserves_nodup {es : List CacheEntry}
    (hnd : NoDupKeys es) : NoDupKeys (dropOldest es) := by
  match es with
  | [] => trivial
  | [_] => trivial
  | e :: e2 :: rest =>
      rcases hnd with ⟨hhead, htail⟩
      simp only [dropOldest, NoDupKeys]
      refine ⟨?_, dropOldest_preserves_nodup htail⟩
      intro x hx
      exact hhead x (dropOldest_mem_imp hx)

theorem dropOldest_preserves_sound {sem : CompilerSem} {es : List CacheEntry}
    (hs : AllSound sem es) : AllSound sem (dropOldest es) := by
  intro x hx
  exact hs x (dropOldest_mem_imp hx)

theorem dropOldest_is_prefix (es : List CacheEntry) :
    ∃ dropped, dropOldest es ++ dropped = es := by
  match es with
  | [] => exact ⟨[], rfl⟩
  | [e] => exact ⟨[e], rfl⟩
  | e :: e2 :: rest =>
      rcases dropOldest_is_prefix (e2 :: rest) with ⟨d, hd⟩
      exact ⟨d, by simp [dropOldest, hd]⟩

theorem dropOldest_totalBytes_le (es : List CacheEntry) :
    totalBytes (dropOldest es) ≤ totalBytes es := by
  rcases dropOldest_is_prefix es with ⟨d, hd⟩
  have h1 : totalBytes (dropOldest es ++ d) = totalBytes es := congrArg totalBytes hd
  rw [totalBytes_append] at h1
  omega

/-! ## 3. Capacity Invariant Preservation (`<= cap`) & Deterministic LRU Eviction -/

theorem evictFuel_cap_of_len_le (maxB maxE : Nat) :
    ∀ (fuel : Nat) (es : List CacheEntry), es.length ≤ fuel →
      totalBytes (evictFuel maxB maxE fuel es) ≤ maxB ∧
      (evictFuel maxB maxE fuel es).length ≤ maxE := by
  intro fuel
  induction fuel with
  | zero =>
      intro es hlen
      cases es with
      | nil => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      | cons _ _ => simp at hlen
  | succ f ih =>
      intro es hlen
      unfold evictFuel
      cases hcond : (totalBytes es ≤ maxB && es.length ≤ maxE) with
      | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          simpa using hcond
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases es with
          | nil => simp [totalBytes] at hcond
          | cons x xs =>
              have hlen' : (dropOldest (x :: xs)).length ≤ f := by
                rw [dropOldest_length]
                simp only [List.length_cons] at hlen ⊢
                omega
              exact ih (dropOldest (x :: xs)) hlen'

theorem evictToCap_cap (maxB maxE : Nat) (es : List CacheEntry) :
    totalBytes (evictToCap maxB maxE es) ≤ maxB ∧
    (evictToCap maxB maxE es).length ≤ maxE :=
  evictFuel_cap_of_len_le maxB maxE es.length es (Nat.le_refl _)

theorem evictFuel_preserves_nodup (maxB maxE : Nat) :
    ∀ (fuel : Nat) (es : List CacheEntry),
      NoDupKeys es → NoDupKeys (evictFuel maxB maxE fuel es) := by
  intro fuel
  induction fuel with
  | zero => intro es hnd; exact hnd
  | succ f ih =>
      intro es hnd
      unfold evictFuel
      split
      · exact hnd
      · exact ih (dropOldest es) (dropOldest_preserves_nodup hnd)

theorem evictToCap_preserves_nodup (maxB maxE : Nat) (es : List CacheEntry)
    (hnd : NoDupKeys es) : NoDupKeys (evictToCap maxB maxE es) :=
  evictFuel_preserves_nodup maxB maxE es.length es hnd

theorem evictFuel_preserves_sound (sem : CompilerSem) (maxB maxE : Nat) :
    ∀ (fuel : Nat) (es : List CacheEntry),
      AllSound sem es → AllSound sem (evictFuel maxB maxE fuel es) := by
  intro fuel
  induction fuel with
  | zero => intro es hs; exact hs
  | succ f ih =>
      intro es hs
      unfold evictFuel
      split
      · exact hs
      · exact ih (dropOldest es) (dropOldest_preserves_sound hs)

theorem evictToCap_preserves_sound (sem : CompilerSem) (maxB maxE : Nat) (es : List CacheEntry)
    (hs : AllSound sem es) : AllSound sem (evictToCap maxB maxE es) :=
  evictFuel_preserves_sound sem maxB maxE es.length es hs

theorem evictFuel_is_prefix (maxB maxE : Nat) :
    ∀ (fuel : Nat) (es : List CacheEntry),
      ∃ dropped, evictFuel maxB maxE fuel es ++ dropped = es := by
  intro fuel
  induction fuel with
  | zero => intro es; exact ⟨[], List.append_nil _⟩
  | succ f ih =>
      intro es
      unfold evictFuel
      split
      · exact ⟨[], List.append_nil _⟩
      · rcases ih (dropOldest es) with ⟨d1, hd1⟩
        rcases dropOldest_is_prefix es with ⟨d2, hd2⟩
        refine ⟨d1 ++ d2, ?_⟩
        rw [← List.append_assoc, hd1, hd2]

theorem evictToCap_drops_lru_suffix (maxB maxE : Nat) (es : List CacheEntry) :
    ∃ dropped, evictToCap maxB maxE es ++ dropped = es :=
  evictFuel_is_prefix maxB maxE es.length es

theorem evictFuel_mru_head_survives (maxB maxE : Nat) (e : CacheEntry)
    (hsz : e.frame.sizeBytes ≤ maxB) (hcap : 0 < maxE) :
    ∀ (fuel : Nat) (rest : List CacheEntry),
      ∃ rest', evictFuel maxB maxE fuel (e :: rest) = e :: rest' := by
  intro fuel
  induction fuel with
  | zero => intro rest; exact ⟨rest, rfl⟩
  | succ f ih =>
      intro rest
      unfold evictFuel
      cases rest with
      | nil =>
          have h1 : totalBytes [e] ≤ maxB := by simpa [totalBytes] using hsz
          have h2 : ([e] : List CacheEntry).length ≤ maxE := by simp; omega
          have hcond : (decide (totalBytes [e] ≤ maxB) && decide ([e].length ≤ maxE)) = true := by
            rw [decide_eq_true h1, decide_eq_true h2]
            rfl
          exact ⟨[], by simp only [hcond, ↓reduceIte]⟩
      | cons e2 tail =>
          split
          · exact ⟨e2 :: tail, rfl⟩
          · simp only [dropOldest]
            exact ih (dropOldest (e2 :: tail))

/-- Bounded-LRU insert/update matching `ZediLruIndex::insert_and_evict`. -/
def insertAndEvict (st : LruCache) (e : CacheEntry) : LruCache :=
  if st.noCache then
    st
  else
    let pruned := removeKey st.entries e.key
    if st.maxEntries == 0 || e.frame.sizeBytes > st.maxBytes then
      { st with entries := pruned }
    else
      { st with entries := evictToCap st.maxBytes st.maxEntries (e :: pruned) }

theorem insertAndEvict_preserves_cap (st : LruCache) (e : CacheEntry)
    (hcap : totalBytes st.entries ≤ st.maxBytes ∧ st.entries.length ≤ st.maxEntries) :
    totalBytes (insertAndEvict st e).entries ≤ st.maxBytes ∧
    (insertAndEvict st e).entries.length ≤ st.maxEntries := by
  unfold insertAndEvict
  cases hnc : st.noCache with
  | true => simpa using hcap
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact ⟨Nat.le_trans (removeKey_totalBytes_le _ _) hcap.1,
               Nat.le_trans (removeKey_length_le _ _) hcap.2⟩
      · exact evictToCap_cap st.maxBytes st.maxEntries _

theorem insertAndEvict_preserves_wellFormed (sem : CompilerSem) (st : LruCache) (e : CacheEntry)
    (hwf : WellFormed sem st) (he : EntrySound sem e) :
    WellFormed sem (insertAndEvict st e) := by
  rcases hwf with ⟨hnd, hs, hbytes, hlen⟩
  unfold insertAndEvict
  cases hnc : st.noCache with
  | true => exact ⟨hnd, hs, hbytes, hlen⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · refine ⟨removeKey_preserves_nodup e.key hnd, removeKey_preserves_sound e.key hs,
                Nat.le_trans (removeKey_totalBytes_le _ _) hbytes,
                Nat.le_trans (removeKey_length_le _ _) hlen⟩
      · have hnd' : NoDupKeys (e :: removeKey st.entries e.key) := by
          refine ⟨?_, removeKey_preserves_nodup e.key hnd⟩
          intro x hx
          exact (removeKey_mem_imp hx).2
        have hs' : AllSound sem (e :: removeKey st.entries e.key) := by
          intro x hx
          cases hx with
          | head => exact he
          | tail _ htail => exact removeKey_preserves_sound e.key hs x htail
        have hcap' := evictToCap_cap st.maxBytes st.maxEntries (e :: removeKey st.entries e.key)
        exact ⟨evictToCap_preserves_nodup _ _ _ hnd',
               evictToCap_preserves_sound _ _ _ _ hs',
               hcap'.1, hcap'.2⟩

theorem insertAndEvict_oversized_rejected (st : LruCache) (e : CacheEntry)
    (hnc : st.noCache = false)
    (hrej : st.maxEntries = 0 ∨ e.frame.sizeBytes > st.maxBytes) :
    lookupKey (insertAndEvict st e).entries e.key = none := by
  unfold insertAndEvict
  have hcond : (st.maxEntries == 0 || e.frame.sizeBytes > st.maxBytes) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact hrej
  simp only [hnc, Bool.false_eq_true, ↓reduceIte, hcond]
  cases hlook : lookupKey (removeKey st.entries e.key) e.key with
  | none => rfl
  | some found =>
      have ⟨hmem, hkeq⟩ := lookupKey_mem hlook
      exact False.elim ((removeKey_mem_imp hmem).2 hkeq)

theorem insertAndEvict_fits_mru_present (st : LruCache) (e : CacheEntry)
    (hnc : st.noCache = false)
    (hcap : 0 < st.maxEntries) (hsz : e.frame.sizeBytes ≤ st.maxBytes) :
    lookupKey (insertAndEvict st e).entries e.key = some e := by
  unfold insertAndEvict
  have hcond : (st.maxEntries == 0 || e.frame.sizeBytes > st.maxBytes) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    exact ⟨by omega, by omega⟩
  simp only [hnc, Bool.false_eq_true, ↓reduceIte, hcond]
  rcases evictFuel_mru_head_survives st.maxBytes st.maxEntries e hsz hcap
    (e :: removeKey st.entries e.key).length (removeKey st.entries e.key) with ⟨rest', hrest'⟩
  unfold evictToCap
  rw [hrest']
  simp [lookupKey]

/-! ## 4. Cache Hit Bit-Equivalence, MRU Touch & Fail-Closed Verified Lookup -/

/-- Promote an existing key to MRU head without changing total bytes or entry count. -/
def touchKey (st : LruCache) (k : CacheKey) : LruCache :=
  match lookupKey st.entries k with
  | none => st
  | some e => { st with entries := e :: removeKey st.entries k }

theorem touchKey_preserves_wellFormed (sem : CompilerSem) (st : LruCache) (k : CacheKey)
    (hwf : WellFormed sem st) : WellFormed sem (touchKey st k) := by
  rcases hwf with ⟨hnd, hs, hbytes, hlen⟩
  unfold touchKey
  cases hlook : lookupKey st.entries k with
  | none => exact ⟨hnd, hs, hbytes, hlen⟩
  | some e =>
      have ⟨hmem, hkeq⟩ := lookupKey_mem hlook
      have hnd' : NoDupKeys (e :: removeKey st.entries k) := by
        refine ⟨?_, removeKey_preserves_nodup k hnd⟩
        intro x hx
        rw [hkeq]
        exact (removeKey_mem_imp hx).2
      have hs' : AllSound sem (e :: removeKey st.entries k) := by
        intro x hx
        cases hx with
        | head => exact hs e hmem
        | tail _ htail => exact removeKey_preserves_sound k hs x htail
      have htb := removeKey_totalBytes_eq_of_lookup hnd hlook
      have hln := removeKey_length_eq_of_lookup hnd hlook
      refine ⟨hnd', hs', ?_, ?_⟩
      · simp only [totalBytes]; omega
      · simp only [List.length_cons]; omega

/-- Result of a verified `.zedi` cache lookup mirroring `ZediCacheLookup`. -/
inductive CacheLookup where
  | hit (a : Artifact)
  | missBypassed
  | missNotFound
  | missCorrupt (err : ZediError)
  deriving DecidableEq, Repr

/-- Fail-closed cache get: checks `--no-cache`, probes key, verifies `.zedi` frame
    integrity, promotes to MRU on hit, or evicts corrupt entries on mismatch. -/
def verifiedGet (sem : CompilerSem) (st : LruCache) (k : CacheKey) : CacheLookup × LruCache :=
  if st.noCache then
    (CacheLookup.missBypassed, st)
  else
    match lookupKey st.entries k with
    | none => (CacheLookup.missNotFound, st)
    | some e =>
        match decodeVerifiedFrame sem k e.frame with
        | Except.ok a => (CacheLookup.hit a, touchKey st k)
        | Except.error err =>
            (CacheLookup.missCorrupt err, { st with entries := removeKey st.entries k })

theorem verifiedGet_hit_bit_equivalent (sem : CompilerSem) (st : LruCache) (k : CacheKey)
    (hwf : WellFormed sem st) (a : Artifact) (st' : LruCache)
    (hhit : verifiedGet sem st k = (CacheLookup.hit a, st')) :
    a = sem.compileUnit k ∧ WellFormed sem st' := by
  unfold verifiedGet at hhit
  cases hnc : st.noCache with
  | true => simp [hnc] at hhit
  | false =>
      simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hhit
      cases hlook : lookupKey st.entries k with
      | none => simp [hlook] at hhit
      | some e =>
          simp only [hlook] at hhit
          cases hdec : decodeVerifiedFrame sem k e.frame with
          | error err => simp [hdec] at hhit
          | ok a0 =>
              simp only [hdec, Prod.mk.injEq, CacheLookup.hit.injEq] at hhit
              rcases hhit with ⟨ha0, hst'⟩
              have ⟨hmem, hkeq⟩ := lookupKey_mem hlook
              have ⟨hframe, _⟩ := hwf.2.1 e hmem
              have ⟨_, _, _, _, haeq⟩ := decode_ok_implies_tag_eq sem k e.frame a0 hdec
              have hart : e.frame.artifact = sem.compileUnit k := by
                rw [hframe, hkeq]
                rfl
              exact ⟨by rw [← ha0, haeq, hart], by rw [← hst']; exact touchKey_preserves_wellFormed sem st k hwf⟩

theorem verifiedGet_failClosed_on_corrupt (sem : CompilerSem) (st : LruCache) (k : CacheKey)
    (hnc : st.noCache = false) (e : CacheEntry) (hlook : lookupKey st.entries k = some e)
    (hsz : e.frame.sizeBytes ≤ sem.maxFrameBytes)
    (hmag : e.frame.magic = sem.expectedMagic) (hver : e.frame.version = sem.expectedVersion)
    (htag : e.frame.storedTag ≠ sem.tagOf k e.frame.sizeBytes e.frame.artifact) :
    verifiedGet sem st k =
      (CacheLookup.missCorrupt ZediError.digestMismatch,
       { st with entries := removeKey st.entries k }) := by
  unfold verifiedGet
  rw [hnc]
  simp only [Bool.false_eq_true, ↓reduceIte, hlook]
  rw [decode_rejects_digest_mismatch sem k e.frame hsz hmag hver htag]

/-- End-to-end cached compilation: returns the verified cached artifact on hit,
    or runs `coldCompile`, frames it, and inserts with bounded-LRU eviction on miss. -/
def cachedCompile (sem : CompilerSem) (st : LruCache) (k : CacheKey) (sizeBytes : Nat) :
    Artifact × LruCache :=
  match verifiedGet sem st k with
  | (CacheLookup.hit a, st') => (a, st')
  | (_, st') =>
      let a := sem.compileUnit k
      let entry : CacheEntry := { key := k, frame := encodeFrame sem k sizeBytes a }
      (a, insertAndEvict st' entry)

theorem cachedCompile_eq_coldCompile (sem : CompilerSem) (st : LruCache) (k : CacheKey)
    (sizeBytes : Nat) (hwf : WellFormed sem st) (hsz : sizeBytes ≤ sem.maxFrameBytes) :
    (cachedCompile sem st k sizeBytes).1 = sem.compileUnit k ∧
    WellFormed sem (cachedCompile sem st k sizeBytes).2 := by
  unfold cachedCompile
  let freshEntry : CacheEntry := { key := k, frame := encodeFrame sem k sizeBytes (sem.compileUnit k) }
  have hfresh : EntrySound sem freshEntry := ⟨rfl, hsz⟩
  cases hget : verifiedGet sem st k with
  | mk res st' =>
      cases res with
      | hit a =>
          exact verifiedGet_hit_bit_equivalent sem st k hwf a st' hget
      | missBypassed =>
          have hst' : st' = st := by
            unfold verifiedGet at hget
            cases hnc : st.noCache with
            | true => simp [hnc] at hget; exact hget.symm
            | false =>
                simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hget
                cases hlook : lookupKey st.entries k with
                | none => simp [hlook] at hget
                | some e =>
                    simp only [hlook] at hget
                    cases hdec : decodeVerifiedFrame sem k e.frame <;> simp [hdec] at hget
          rw [hst']
          exact ⟨rfl, insertAndEvict_preserves_wellFormed sem st freshEntry hwf hfresh⟩
      | missNotFound =>
          have hst' : st' = st := by
            unfold verifiedGet at hget
            cases hnc : st.noCache with
            | true => simp [hnc] at hget
            | false =>
                simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hget
                cases hlook : lookupKey st.entries k with
                | none => simp [hlook] at hget; exact hget.symm
                | some e =>
                    simp only [hlook] at hget
                    cases hdec : decodeVerifiedFrame sem k e.frame <;> simp [hdec] at hget
          rw [hst']
          exact ⟨rfl, insertAndEvict_preserves_wellFormed sem st freshEntry hwf hfresh⟩
      | missCorrupt err =>
          have hwf' : WellFormed sem st' := by
            unfold verifiedGet at hget
            cases hnc : st.noCache with
            | true => simp [hnc] at hget
            | false =>
                simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hget
                cases hlook : lookupKey st.entries k with
                | none => simp [hlook] at hget
                | some e =>
                    simp only [hlook] at hget
                    cases hdec : decodeVerifiedFrame sem k e.frame with
                    | ok a => simp [hdec] at hget
                    | error err' =>
                        simp only [hdec, Prod.mk.injEq, CacheLookup.missCorrupt.injEq] at hget
                        rcases hget with ⟨_, rfl⟩
                        exact ⟨removeKey_preserves_nodup k hwf.1,
                               removeKey_preserves_sound k hwf.2.1,
                               Nat.le_trans (removeKey_totalBytes_le _ _) hwf.2.2.1,
                               Nat.le_trans (removeKey_length_le _ _) hwf.2.2.2⟩
          exact ⟨rfl, insertAndEvict_preserves_wellFormed sem st' freshEntry hwf' hfresh⟩

theorem noCache_bypass_eq_coldCompile (sem : CompilerSem) (st : LruCache) (k : CacheKey)
    (sizeBytes : Nat) (hnc : st.noCache = true) :
    cachedCompile sem st k sizeBytes = (sem.compileUnit k, st) := by
  unfold cachedCompile verifiedGet insertAndEvict
  simp [hnc]

/-- Multi-step cache workload preserving `WellFormed` and capacity bounds across
    arbitrary sequences of compile/get/evict operations. -/
inductive CacheOp where
  | compile (k : CacheKey) (sizeBytes : Nat)
  | remove (k : CacheKey)
  deriving DecidableEq, Repr

def runOps (sem : CompilerSem) (st : LruCache) : List CacheOp → LruCache
  | [] => st
  | CacheOp.compile k sz :: rest => runOps sem (cachedCompile sem st k sz).2 rest
  | CacheOp.remove k :: rest => runOps sem { st with entries := removeKey st.entries k } rest

theorem runOps_preserves_wellFormed (sem : CompilerSem) (ops : List CacheOp)
    (hbound : ∀ k sz, CacheOp.compile k sz ∈ ops → sz ≤ sem.maxFrameBytes) :
    ∀ st, WellFormed sem st → WellFormed sem (runOps sem st ops) := by
  induction ops with
  | nil => intro st hwf; exact hwf
  | cons op rest ih =>
      intro st hwf
      cases op with
      | compile k sz =>
          have hsz := hbound k sz (List.Mem.head _)
          have hwf1 := (cachedCompile_eq_coldCompile sem st k sz hwf hsz).2
          exact ih (fun k' sz' hm => hbound k' sz' (List.Mem.tail _ hm)) _ hwf1
      | remove k =>
          have hwf1 : WellFormed sem { st with entries := removeKey st.entries k } :=
            ⟨removeKey_preserves_nodup k hwf.1,
             removeKey_preserves_sound k hwf.2.1,
             Nat.le_trans (removeKey_totalBytes_le _ _) hwf.2.2.1,
             Nat.le_trans (removeKey_length_le _ _) hwf.2.2.2⟩
          exact ih (fun k' sz' hm => hbound k' sz' (List.Mem.tail _ hm)) _ hwf1

/-! ## 5. `.zedi` Export-Hash Cutoff Soundness on Module DAGs -/

/-- Unit source split into public interface (`pubIface`) and private body (`privBody`),
    mirroring `ZediUnitInput` where `interface_hash` excludes `private_body`. -/
structure UnitSource where
  pubIface : Digest
  privBody : Digest
  deriving DecidableEq, Repr

/-- Workspace module DAG with topological rank. -/
structure DepGraph where
  deps : ModuleId → List ModuleId
  rank : ModuleId → Nat

/-- Strict topological rank ordering ensuring DAG acyclicity. -/
def RankValid (G : DepGraph) : Prop :=
  ∀ m u, u ∈ G.deps m → G.rank u < G.rank m

/-- Workspace `.zedi` interface-hash & source-hash semantics. -/
structure WorkspaceSem where
  compiler : CompilerSem
  configHash : Digest
  sourceHash : UnitSource → Digest
  /-- `.zedi` `interface_hash` depends ONLY on `(pubIface, depInterfaceHashes, configHash)`. -/
  zediInterfaceHash : Digest → List Digest → Digest → Digest

private theorem list_map_congr {α β : Type} {f g : α → β} :
    ∀ (xs : List α), (∀ x ∈ xs, f x = g x) → xs.map f = xs.map g
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.map_cons]
      rw [h x (List.Mem.head _), list_map_congr xs (fun y hy => h y (List.Mem.tail _ hy))]

/-- Fuel-bounded recursive `.zedi` interface hash over the module DAG. -/
def coldIfaceFuel (ws : WorkspaceSem) (G : DepGraph) (src : ModuleId → UnitSource) :
    Nat → ModuleId → Digest
  | 0, m => ws.zediInterfaceHash (src m).pubIface [] ws.configHash
  | k + 1, m =>
      ws.zediInterfaceHash (src m).pubIface
        ((G.deps m).map (coldIfaceFuel ws G src k)) ws.configHash

/-- Canonical `.zedi` interface hash of module `m` using `G.rank m` as exact fuel. -/
def coldIface (ws : WorkspaceSem) (G : DepGraph) (src : ModuleId → UnitSource)
    (m : ModuleId) : Digest :=
  coldIfaceFuel ws G src (G.rank m) m

theorem coldIfaceFuel_rank_invariant (ws : WorkspaceSem) {G : DepGraph} (hval : RankValid G)
    (src : ModuleId → UnitSource) :
    ∀ (r : Nat) (m : ModuleId), G.rank m ≤ r →
      ∀ (k : Nat), G.rank m ≤ k →
        coldIfaceFuel ws G src k m = coldIface ws G src m := by
  intro r
  induction r with
  | zero =>
      intro m hrm k hk
      unfold coldIface
      have hmz : G.rank m = 0 := by omega
      rw [hmz]
      cases k with
      | zero => rfl
      | succ k' =>
          simp only [coldIfaceFuel]
          have hnil : G.deps m = [] := by
            cases hd : G.deps m with
            | nil => rfl
            | cons u _ =>
                have hlt := hval m u (by rw [hd]; exact List.Mem.head _)
                omega
          simp [hnil]
  | succ r' ih =>
      intro m hrm k hk
      unfold coldIface
      cases hr : G.rank m with
      | zero =>
          cases k with
          | zero => rfl
          | succ k' =>
              simp only [coldIfaceFuel]
              have hnil : G.deps m = [] := by
                cases hd : G.deps m with
                | nil => rfl
                | cons u _ =>
                    have hlt := hval m u (by rw [hd]; exact List.Mem.head _)
                    omega
              simp [hnil]
      | succ rm' =>
          cases k with
          | zero => omega
          | succ k' =>
              simp only [coldIfaceFuel]
              congr 1
              apply list_map_congr
              intro u hu
              have hlt := hval m u hu
              have h1 := ih u (by omega) k' (by omega)
              have h2 := ih u (by omega) rm' (by omega)
              rw [h1, h2]

theorem coldIface_unfold (ws : WorkspaceSem) {G : DepGraph} (hval : RankValid G)
    (src : ModuleId → UnitSource) (m : ModuleId) :
    coldIface ws G src m =
      ws.zediInterfaceHash (src m).pubIface
        ((G.deps m).map (coldIface ws G src)) ws.configHash := by
  have hstep := coldIfaceFuel_rank_invariant ws hval src (G.rank m) m (Nat.le_refl _)
    (G.rank m + 1) (Nat.le_succ _)
  rw [← hstep]
  simp only [coldIfaceFuel]
  congr 1
  apply list_map_congr
  intro u hu
  have hlt := hval m u hu
  exact coldIfaceFuel_rank_invariant ws hval src (G.rank u) u (Nat.le_refl _)
    (G.rank m) (Nat.le_of_lt hlt)

/-- Content-addressed cache key for module `m` in workspace `G`. -/
def unitCacheKey (ws : WorkspaceSem) (G : DepGraph) (src : ModuleId → UnitSource)
    (m : ModuleId) : CacheKey :=
  { unitSourceHash := ws.sourceHash (src m)
    depInterfaceHashes := (G.deps m).map (coldIface ws G src)
    compilerConfigHash := ws.configHash }

/-- Cold compilation artifact of module `m`. -/
def coldUnitArtifact (ws : WorkspaceSem) (G : DepGraph) (src : ModuleId → UnitSource)
    (m : ModuleId) : Artifact :=
  ws.compiler.compileUnit (unitCacheKey ws G src m)

/-- Implementation-only edit on edited set `S`: every edited unit keeps its public
    interface unchanged, and every unedited unit keeps its entire source unchanged. -/
theorem ifaceHash_preserved_under_body_edits (ws : WorkspaceSem) {G : DepGraph}
    (hval : RankValid G) (srcOld srcNew : ModuleId → UnitSource)
    (hpub : ∀ m, (srcNew m).pubIface = (srcOld m).pubIface) :
    ∀ (r : Nat) (m : ModuleId), G.rank m ≤ r →
      coldIface ws G srcNew m = coldIface ws G srcOld m := by
  intro r
  induction r with
  | zero =>
      intro m hrm
      rw [coldIface_unfold ws hval srcNew m, coldIface_unfold ws hval srcOld m, hpub m]
      congr 1
      apply list_map_congr
      intro u hu
      have hlt := hval m u hu
      omega
  | succ r' ih =>
      intro m hrm
      rw [coldIface_unfold ws hval srcNew m, coldIface_unfold ws hval srcOld m, hpub m]
      congr 1
      apply list_map_congr
      intro u hu
      have hlt := hval m u hu
      exact ih u (by omega)

/-- General `.zedi` cutoff theorem: whenever an edited set `S` preserves the `.zedi`
    interface hash of every edited unit, every unit in the DAG retains its `.zedi`
    interface hash, and every unedited downstream unit retains an identical cache key
    and bit-identical compiled artifact. -/
theorem cutoff_all_ifaces_preserved (ws : WorkspaceSem) {G : DepGraph} (hval : RankValid G)
    (S : ModuleId → Bool) (srcOld srcNew : ModuleId → UnitSource)
    (hagree : ∀ x, S x = false → srcNew x = srcOld x)
    (hcut : ∀ s, S s = true → coldIface ws G srcNew s = coldIface ws G srcOld s) :
    ∀ (r : Nat) (m : ModuleId), G.rank m ≤ r →
      coldIface ws G srcNew m = coldIface ws G srcOld m := by
  intro r
  induction r with
  | zero =>
      intro m hrm
      cases hsm : S m with
      | true => exact hcut m hsm
      | false =>
          rw [coldIface_unfold ws hval srcNew m, coldIface_unfold ws hval srcOld m,
              hagree m hsm]
          congr 1
          apply list_map_congr
          intro u hu
          have hlt := hval m u hu
          omega
  | succ r' ih =>
      intro m hrm
      cases hsm : S m with
      | true => exact hcut m hsm
      | false =>
          rw [coldIface_unfold ws hval srcNew m, coldIface_unfold ws hval srcOld m,
              hagree m hsm]
          congr 1
          apply list_map_congr
          intro u hu
          have hlt := hval m u hu
          exact ih u (by omega)

theorem cutoff_downstream_cacheKey_identical (ws : WorkspaceSem) {G : DepGraph}
    (hval : RankValid G) (S : ModuleId → Bool) (srcOld srcNew : ModuleId → UnitSource)
    (hagree : ∀ x, S x = false → srcNew x = srcOld x)
    (hcut : ∀ s, S s = true → coldIface ws G srcNew s = coldIface ws G srcOld s)
    {m : ModuleId} (hunedit : S m = false) :
    unitCacheKey ws G srcNew m = unitCacheKey ws G srcOld m := by
  unfold unitCacheKey
  rw [hagree m hunedit]
  congr 1
  apply list_map_congr
  intro u _
  exact cutoff_all_ifaces_preserved ws hval S srcOld srcNew hagree hcut
    (G.rank u) u (Nat.le_refl _)

theorem cutoff_downstream_artifact_identical (ws : WorkspaceSem) {G : DepGraph}
    (hval : RankValid G) (S : ModuleId → Bool) (srcOld srcNew : ModuleId → UnitSource)
    (hagree : ∀ x, S x = false → srcNew x = srcOld x)
    (hcut : ∀ s, S s = true → coldIface ws G srcNew s = coldIface ws G srcOld s)
    {m : ModuleId} (hunedit : S m = false) :
    coldUnitArtifact ws G srcNew m = coldUnitArtifact ws G srcOld m := by
  unfold coldUnitArtifact
  rw [cutoff_downstream_cacheKey_identical ws hval S srcOld srcNew hagree hcut hunedit]

theorem cutoff_downstream_cache_hit_valid (ws : WorkspaceSem) {G : DepGraph}
    (hval : RankValid G) (S : ModuleId → Bool) (srcOld srcNew : ModuleId → UnitSource)
    (hagree : ∀ x, S x = false → srcNew x = srcOld x)
    (hcut : ∀ s, S s = true → coldIface ws G srcNew s = coldIface ws G srcOld s)
    {m : ModuleId} (hunedit : S m = false) (st : LruCache)
    (hwf : WellFormed ws.compiler st) (sz : Nat) (hsz : sz ≤ ws.compiler.maxFrameBytes) :
    (cachedCompile ws.compiler st (unitCacheKey ws G srcNew m) sz).1 =
      coldUnitArtifact ws G srcOld m := by
  have h1 := (cachedCompile_eq_coldCompile ws.compiler st
    (unitCacheKey ws G srcNew m) sz hwf hsz).1
  rw [h1]
  exact cutoff_downstream_artifact_identical ws hval S srcOld srcNew hagree hcut hunedit

/-! ## 6. Concrete Positive & Fail-Closed Negative Control Witnesses -/

def demoSem : CompilerSem :=
  { compileUnit := fun k =>
      k.unitSourceHash * 31 + k.compilerConfigHash * 7 + k.depInterfaceHashes.foldl (· + ·) 0
    tagOf := fun k sz a => k.unitSourceHash * 13 + sz * 5 + a * 3 + 1
    expectedMagic := 0x5A454449
    expectedVersion := 1
    maxFrameBytes := 1024 }

def demoKey (s cfg : Nat) (deps : List Nat) : CacheKey :=
  { unitSourceHash := s, depInterfaceHashes := deps, compilerConfigHash := cfg }

theorem neg_tampered_digest_rejected :
    let k := demoKey 7 1 [11, 22]
    let a := demoSem.compileUnit k
    let f := encodeFrame demoSem k 64 a
    let bad := { f with storedTag := f.storedTag + 1 }
    decodeVerifiedFrame demoSem k bad = Except.error ZediError.digestMismatch :=
  rfl

theorem neg_bad_magic_and_version_rejected :
    let k := demoKey 7 1 []
    let f := encodeFrame demoSem k 64 (demoSem.compileUnit k)
    decodeVerifiedFrame demoSem k { f with magic := 0 } = Except.error ZediError.badMagic ∧
    decodeVerifiedFrame demoSem k { f with version := 99 } =
      Except.error ZediError.unsupportedVersion ∧
    decodeVerifiedFrame demoSem k { f with sizeBytes := 2048 } =
      Except.error ZediError.frameTooLarge :=
  ⟨rfl, rfl, rfl⟩

theorem neg_oversized_entry_rejected :
    let st := LruCache.empty 100 4
    let k := demoKey 5 1 []
    let big : CacheEntry := { key := k, frame := encodeFrame demoSem k 101 (demoSem.compileUnit k) }
    let st' := insertAndEvict st big
    lookupKey st'.entries k = none ∧ totalBytes st'.entries ≤ st.maxBytes := by
  decide

theorem pos_lru_evicts_oldest_not_touched :
    let st0 := LruCache.empty 100 2
    let k1 := demoKey 1 1 []
    let k2 := demoKey 2 1 []
    let k3 := demoKey 3 1 []
    let st1 := (cachedCompile demoSem st0 k1 50).2
    let st2 := (cachedCompile demoSem st1 k2 50).2
    -- Touch k1 (now k1 is MRU, k2 is LRU)
    let st3 := (cachedCompile demoSem st2 k1 50).2
    -- Insert k3 (50 bytes): must evict k2, keeping k3 and k1
    let st4 := (cachedCompile demoSem st3 k3 50).2
    (lookupKey st4.entries k1).isSome = true ∧
    (lookupKey st4.entries k2).isNone = true ∧
    (lookupKey st4.entries k3).isSome = true ∧
    totalBytes st4.entries = 100 := by
  decide

theorem neg_config_or_iface_change_changes_key :
    demoKey 10 1 [100] ≠ demoKey 10 2 [100] ∧
    demoKey 10 1 [100] ≠ demoKey 10 1 [101] := by
  decide

/-! ## 7. Zero-Trust Axiom Guards (`#print axioms` on every public theorem) -/

/-- info: 'ZedVerify.GlobalCacheLruSound.decode_roundtrip_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.decode_roundtrip_ok
/-- info: 'ZedVerify.GlobalCacheLruSound.decode_rejects_oversized' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.decode_rejects_oversized
/-- info: 'ZedVerify.GlobalCacheLruSound.decode_rejects_bad_magic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.decode_rejects_bad_magic
/-- info: 'ZedVerify.GlobalCacheLruSound.decode_rejects_bad_version' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.decode_rejects_bad_version
/-- info: 'ZedVerify.GlobalCacheLruSound.decode_rejects_digest_mismatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.decode_rejects_digest_mismatch
/-- info: 'ZedVerify.GlobalCacheLruSound.decode_ok_implies_tag_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.decode_ok_implies_tag_eq
/-- info: 'ZedVerify.GlobalCacheLruSound.empty_wellFormed' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.empty_wellFormed
/-- info: 'ZedVerify.GlobalCacheLruSound.lookupKey_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.lookupKey_mem
/-- info: 'ZedVerify.GlobalCacheLruSound.removeKey_mem_imp' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.removeKey_mem_imp
/-- info: 'ZedVerify.GlobalCacheLruSound.removeKey_preserves_nodup' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.removeKey_preserves_nodup
/-- info: 'ZedVerify.GlobalCacheLruSound.removeKey_preserves_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.removeKey_preserves_sound
/-- info: 'ZedVerify.GlobalCacheLruSound.removeKey_totalBytes_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.removeKey_totalBytes_le
/-- info: 'ZedVerify.GlobalCacheLruSound.removeKey_length_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.removeKey_length_le
/-- info: 'ZedVerify.GlobalCacheLruSound.removeKey_totalBytes_eq_of_lookup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.removeKey_totalBytes_eq_of_lookup
/-- info: 'ZedVerify.GlobalCacheLruSound.removeKey_length_eq_of_lookup' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.removeKey_length_eq_of_lookup
/-- info: 'ZedVerify.GlobalCacheLruSound.dropOldest_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.dropOldest_length
/-- info: 'ZedVerify.GlobalCacheLruSound.dropOldest_mem_imp' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.dropOldest_mem_imp
/-- info: 'ZedVerify.GlobalCacheLruSound.dropOldest_preserves_nodup' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.dropOldest_preserves_nodup
/-- info: 'ZedVerify.GlobalCacheLruSound.dropOldest_preserves_sound' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.dropOldest_preserves_sound
/-- info: 'ZedVerify.GlobalCacheLruSound.dropOldest_is_prefix' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.dropOldest_is_prefix
/-- info: 'ZedVerify.GlobalCacheLruSound.dropOldest_totalBytes_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.dropOldest_totalBytes_le
/-- info: 'ZedVerify.GlobalCacheLruSound.evictFuel_cap_of_len_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.evictFuel_cap_of_len_le
/-- info: 'ZedVerify.GlobalCacheLruSound.evictToCap_cap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.evictToCap_cap
/-- info: 'ZedVerify.GlobalCacheLruSound.evictFuel_preserves_nodup' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.evictFuel_preserves_nodup
/-- info: 'ZedVerify.GlobalCacheLruSound.evictToCap_preserves_nodup' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.evictToCap_preserves_nodup
/-- info: 'ZedVerify.GlobalCacheLruSound.evictFuel_preserves_sound' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.evictFuel_preserves_sound
/-- info: 'ZedVerify.GlobalCacheLruSound.evictToCap_preserves_sound' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.evictToCap_preserves_sound
/-- info: 'ZedVerify.GlobalCacheLruSound.evictFuel_is_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.evictFuel_is_prefix
/-- info: 'ZedVerify.GlobalCacheLruSound.evictToCap_drops_lru_suffix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.evictToCap_drops_lru_suffix
/-- info: 'ZedVerify.GlobalCacheLruSound.evictFuel_mru_head_survives' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.evictFuel_mru_head_survives
/-- info: 'ZedVerify.GlobalCacheLruSound.insertAndEvict_preserves_cap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.insertAndEvict_preserves_cap
/-- info: 'ZedVerify.GlobalCacheLruSound.insertAndEvict_preserves_wellFormed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.insertAndEvict_preserves_wellFormed
/-- info: 'ZedVerify.GlobalCacheLruSound.insertAndEvict_oversized_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.insertAndEvict_oversized_rejected
/-- info: 'ZedVerify.GlobalCacheLruSound.insertAndEvict_fits_mru_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.insertAndEvict_fits_mru_present
/-- info: 'ZedVerify.GlobalCacheLruSound.touchKey_preserves_wellFormed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.touchKey_preserves_wellFormed
/-- info: 'ZedVerify.GlobalCacheLruSound.verifiedGet_hit_bit_equivalent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.verifiedGet_hit_bit_equivalent
/-- info: 'ZedVerify.GlobalCacheLruSound.verifiedGet_failClosed_on_corrupt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.verifiedGet_failClosed_on_corrupt
/-- info: 'ZedVerify.GlobalCacheLruSound.cachedCompile_eq_coldCompile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.cachedCompile_eq_coldCompile
/-- info: 'ZedVerify.GlobalCacheLruSound.noCache_bypass_eq_coldCompile' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.noCache_bypass_eq_coldCompile
/-- info: 'ZedVerify.GlobalCacheLruSound.runOps_preserves_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.runOps_preserves_wellFormed
/-- info: 'ZedVerify.GlobalCacheLruSound.coldIfaceFuel_rank_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.coldIfaceFuel_rank_invariant
/-- info: 'ZedVerify.GlobalCacheLruSound.coldIface_unfold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.coldIface_unfold
/-- info: 'ZedVerify.GlobalCacheLruSound.ifaceHash_preserved_under_body_edits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.ifaceHash_preserved_under_body_edits
/-- info: 'ZedVerify.GlobalCacheLruSound.cutoff_all_ifaces_preserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.cutoff_all_ifaces_preserved
/-- info: 'ZedVerify.GlobalCacheLruSound.cutoff_downstream_cacheKey_identical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.cutoff_downstream_cacheKey_identical
/-- info: 'ZedVerify.GlobalCacheLruSound.cutoff_downstream_artifact_identical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.cutoff_downstream_artifact_identical
/-- info: 'ZedVerify.GlobalCacheLruSound.cutoff_downstream_cache_hit_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.cutoff_downstream_cache_hit_valid
/-- info: 'ZedVerify.GlobalCacheLruSound.neg_tampered_digest_rejected' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.neg_tampered_digest_rejected
/-- info: 'ZedVerify.GlobalCacheLruSound.neg_bad_magic_and_version_rejected' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.neg_bad_magic_and_version_rejected
/-- info: 'ZedVerify.GlobalCacheLruSound.neg_oversized_entry_rejected' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.neg_oversized_entry_rejected
/-- info: 'ZedVerify.GlobalCacheLruSound.pos_lru_evicts_oldest_not_touched' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.pos_lru_evicts_oldest_not_touched
/-- info: 'ZedVerify.GlobalCacheLruSound.neg_config_or_iface_change_changes_key' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.GlobalCacheLruSound.neg_config_or_iface_change_changes_key

end ZedVerify.GlobalCacheLruSound
