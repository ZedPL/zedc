/-
  CodexC4CacheGcAtomicPersistenceSound.lean

  Zero-trust Lean 4.36.0 formalization for Codex C4 Persistent Cache GC:
  "Bounded-LRU cache eviction index persists exact surviving entries atomically
   and fails closed on truncated/corrupt manifest records."

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:
    1. Bounded-LRU eviction (`gcEvict`) preserves `LruWellFormed`, enforces
       `survivors.totalBytes ≤ targetCap`, conserves exact total bytes
       (`survivors.totalBytes + sumBytes evicted = idx.totalBytes`), partitions
       entries with zero fabrication or loss, and maintains strict key disjointness
       between surviving and evicted entries.
    2. Canonical framed manifest serialization (`serializeManifest`) and fail-closed
       parsing (`parseManifest`) satisfy exact roundtrip soundness on all well-formed
       indexes, establish `LruWellFormed` on every accepted manifest, and universally
       fail closed on empty manifests, ANY strict prefix truncation (`k < len`),
       malformed lines, corrupted headers/tags, tampered byte totals, and duplicate
       key injections.
    3. Atomic temp-file + fsync + rename persistence (`atomicPersistStep`, `gcAndPersist`)
       guarantees all-or-nothing crash atomicity: committed writes recover the exact
       surviving GC entries with zero evicted keys remaining, while crashes at any
       pre-rename stage (including mid-write truncated temp files) leave the prior
       live manifest untouched.
    4. Concrete negative-control theorems demonstrating how non-atomic in-place writes
       corrupt live state on mid-write crashes and how lenient parsers that omit
       commit-trailer / byte-sum checks falsely accept truncated manifests.
-/

namespace CodexC4CacheGcAtomicPersistenceSound

/-! ## Part 1: Bounded-LRU Cache Index & Deterministic Eviction Model -/

/-- One live artifact record tracked by the bounded-LRU cache index. -/
structure CacheEntry where
  key : String
  artifactRelPath : String
  sizeBytes : Nat
  lastUsedTick : Nat
  exportSigHash : String
  compilerVersion : String
  deriving Repr, DecidableEq

/-- Bounded-byte-cap LRU cache index state. -/
structure LruIndex where
  maxBytes : Nat
  tick : Nat
  totalBytes : Nat
  entries : List CacheEntry
  evictions : Nat
  evictedBytes : Nat
  deriving Repr, DecidableEq

/-- Exact sum of `sizeBytes` across a list of cache entries. -/
def sumBytes : List CacheEntry → Nat
  | [] => 0
  | e :: es => e.sizeBytes + sumBytes es

/-- List of cache keys in an entry list. -/
def keysOf (es : List CacheEntry) : List String :=
  es.map (·.key)

/-- No duplicate cache keys appear in `es`. -/
def NoDupKeys (es : List CacheEntry) : Prop :=
  (keysOf es).Nodup

/-- A wire-safe string contains no record/field framing delimiters (`|`, `\n`, `\r`). -/
def isFieldClean (s : String) : Bool :=
  !(s.toList.any (fun c => c == '|' || c == '\n' || c == '\r'))

/-- An entry is wire-safe iff key and relative path are non-empty and all string fields are clean. -/
def isEntryWireSafe (e : CacheEntry) : Bool :=
  !e.key.isEmpty &&
  !e.artifactRelPath.isEmpty &&
  isFieldClean e.key &&
  isFieldClean e.artifactRelPath &&
  isFieldClean e.exportSigHash &&
  isFieldClean e.compilerVersion

/-- Core structural invariant of a well-formed bounded-LRU cache index. -/
structure LruWellFormed (idx : LruIndex) : Prop where
  noDup : NoDupKeys idx.entries
  exactTotal : idx.totalBytes = sumBytes idx.entries
  withinCap : idx.totalBytes ≤ idx.maxBytes
  wireSafe : ∀ e ∈ idx.entries, isEntryWireSafe e = true

/-- Deterministic oldest-entry comparator: smaller `lastUsedTick`, tie-broken by `key`. -/
def entryOlder (a b : CacheEntry) : Bool :=
  (a.lastUsedTick < b.lastUsedTick) ||
  (a.lastUsedTick == b.lastUsedTick && a.key < b.key)

/-- Helper selecting the oldest entry from a non-empty list. -/
def pickOldestAux (best : CacheEntry) : List CacheEntry → CacheEntry
  | [] => best
  | e :: es =>
      if entryOlder e best then pickOldestAux e es else pickOldestAux best es

/-- Select the globally oldest entry for deterministic LRU eviction. -/
def pickOldest : List CacheEntry → Option CacheEntry
  | [] => none
  | e :: es => some (pickOldestAux e es)

/-- Remove the first entry matching key `k` from an entry list. -/
def removeKey (k : String) : List CacheEntry → List CacheEntry
  | [] => []
  | e :: es => if e.key == k then es else e :: removeKey k es

/-- Fuel-bounded LRU eviction loop reclaiming oldest entries until `totalBytes ≤ targetCap`. -/
def evictLoop (fuel : Nat) (targetCap : Nat) (idx : LruIndex) (evicted : List CacheEntry) :
    LruIndex × List CacheEntry :=
  match fuel with
  | 0 => (idx, evicted)
  | fuel' + 1 =>
      if idx.totalBytes ≤ targetCap then
        (idx, evicted)
      else
        match pickOldest idx.entries with
        | none => (idx, evicted)
        | some victim =>
            let nextEntries := removeKey victim.key idx.entries
            let nextIdx : LruIndex :=
              { maxBytes := idx.maxBytes
                tick := idx.tick
                totalBytes := idx.totalBytes - victim.sizeBytes
                entries := nextEntries
                evictions := idx.evictions + 1
                evictedBytes := idx.evictedBytes + victim.sizeBytes }
            evictLoop fuel' targetCap nextIdx (victim :: evicted)

/-- Run bounded-LRU GC eviction down to `targetCap`, returning `(survivors, evicted)`. -/
def gcEvict (idx : LruIndex) (targetCap : Nat) : LruIndex × List CacheEntry :=
  evictLoop idx.entries.length targetCap idx []

/-! ### Helper Lemmas for List Membership, `NoDupKeys`, `sumBytes`, and `removeKey` -/

theorem pickOldestAux_mem (best : CacheEntry) (es : List CacheEntry) :
    pickOldestAux best es = best ∨ pickOldestAux best es ∈ es := by
  induction es generalizing best with
  | nil =>
      left; rfl
  | cons e rest ih =>
      simp only [pickOldestAux]
      split
      · rcases ih e with h | h
        · right; rw [h]; exact List.mem_cons_self
        · right; exact List.mem_cons_of_mem e h
      · rcases ih best with h | h
        · left; exact h
        · right; exact List.mem_cons_of_mem e h

/-- Theorem 1: `pickOldest` always returns an entry present in the input list. -/
theorem pickOldest_mem {es : List CacheEntry} {v : CacheEntry}
    (h : pickOldest es = some v) : v ∈ es := by
  cases es with
  | nil => simp [pickOldest] at h
  | cons e rest =>
      simp only [pickOldest, Option.some.injEq] at h
      rcases pickOldestAux_mem e rest with h1 | h2
      · rw [← h, h1]; exact List.mem_cons_self
      · rw [← h]; exact List.mem_cons_of_mem e h2

theorem mem_keysOf_of_mem {e : CacheEntry} {es : List CacheEntry}
    (h : e ∈ es) : e.key ∈ keysOf es :=
  List.mem_map_of_mem h

theorem key_unique_of_noDup {es : List CacheEntry} {a b : CacheEntry}
    (hnd : NoDupKeys es) (ha : a ∈ es) (hb : b ∈ es) (hkey : a.key = b.key) :
    a = b := by
  induction es with
  | nil => cases ha
  | cons e rest ih =>
      simp only [NoDupKeys, keysOf, List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exfalso
          apply hnd.1
          rw [hkey]
          exact mem_keysOf_of_mem hb'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exfalso
          apply hnd.1
          rw [← hkey]
          exact mem_keysOf_of_mem ha'
        · exact ih hnd.2 ha' hb'

theorem removeKey_sublist (k : String) (es : List CacheEntry) :
    List.Sublist (removeKey k es) es := by
  induction es with
  | nil => simp [removeKey]
  | cons e rest ih =>
      simp only [removeKey]
      split
      · exact List.Sublist.cons e (List.Sublist.refl rest)
      · exact List.Sublist.cons_cons e ih

theorem removeKey_noDup (k : String) {es : List CacheEntry} (hnd : NoDupKeys es) :
    NoDupKeys (removeKey k es) :=
  List.Nodup.sublist (List.Sublist.map _ (removeKey_sublist k es)) hnd

theorem removeKey_mem_iff {es : List CacheEntry} {v x : CacheEntry}
    (hnd : NoDupKeys es) (hv : v ∈ es) :
    x ∈ removeKey v.key es ↔ x ∈ es ∧ x.key ≠ v.key := by
  induction es with
  | nil => cases hv
  | cons e rest ih =>
      simp only [NoDupKeys, keysOf, List.map_cons, List.nodup_cons] at hnd
      simp only [removeKey]
      by_cases hev : e.key = v.key
      · have heq : e = v := key_unique_of_noDup (by
          simp only [NoDupKeys, keysOf, List.map_cons, List.nodup_cons]
          exact hnd) List.mem_cons_self hv hev
        subst heq
        simp only [beq_self_eq_true, ↓reduceIte]
        constructor
        · intro hx
          refine ⟨List.mem_cons_of_mem e hx, ?_⟩
          intro hxk
          apply hnd.1
          rw [← hxk]
          exact mem_keysOf_of_mem hx
        · rintro ⟨hx, hxk⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact absurd rfl hxk
          · exact hx'
      · have hbeq : (e.key == v.key) = false := beq_false_of_ne hev
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hv' : v ∈ rest := by
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact absurd rfl hev
          · exact hv'
        constructor
        · intro hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨List.mem_cons_self, hev⟩
          · have ⟨h1, h2⟩ := (ih hnd.2 hv').mp hx'
            exact ⟨List.mem_cons_of_mem e h1, h2⟩
        · rintro ⟨hx, hxk⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem e ((ih hnd.2 hv').mpr ⟨hx', hxk⟩)

theorem removeKey_sumBytes {es : List CacheEntry} {v : CacheEntry}
    (hnd : NoDupKeys es) (hv : v ∈ es) :
    sumBytes (removeKey v.key es) + v.sizeBytes = sumBytes es := by
  induction es with
  | nil => cases hv
  | cons e rest ih =>
      simp only [NoDupKeys, keysOf, List.map_cons, List.nodup_cons] at hnd
      simp only [removeKey]
      by_cases hev : e.key = v.key
      · have heq : e = v := key_unique_of_noDup (by
          simp only [NoDupKeys, keysOf, List.map_cons, List.nodup_cons]
          exact hnd) List.mem_cons_self hv hev
        subst heq
        simp only [beq_self_eq_true, ↓reduceIte, sumBytes]
        omega
      · have hbeq : (e.key == v.key) = false := beq_false_of_ne hev
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, sumBytes]
        have hv' : v ∈ rest := by
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact absurd rfl hev
          · exact hv'
        have hrec := ih hnd.2 hv'
        omega

theorem removeKey_length {es : List CacheEntry} {v : CacheEntry}
    (hnd : NoDupKeys es) (hv : v ∈ es) :
    (removeKey v.key es).length + 1 = es.length := by
  induction es with
  | nil => cases hv
  | cons e rest ih =>
      simp only [NoDupKeys, keysOf, List.map_cons, List.nodup_cons] at hnd
      simp only [removeKey]
      by_cases hev : e.key = v.key
      · have heq : e = v := key_unique_of_noDup (by
          simp only [NoDupKeys, keysOf, List.map_cons, List.nodup_cons]
          exact hnd) List.mem_cons_self hv hev
        subst heq
        simp only [beq_self_eq_true, ↓reduceIte, List.length_cons]
      · have hbeq : (e.key == v.key) = false := beq_false_of_ne hev
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have hv' : v ∈ rest := by
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact absurd rfl hev
          · exact hv'
        have hrec := ih hnd.2 hv'
        omega

/-- Inductive invariant for `evictLoop`. -/
theorem evictLoop_sound
    (fuel targetCap : Nat) (idx : LruIndex) (evicted : List CacheEntry)
    (hwf : LruWellFormed idx)
    (hfuel : idx.entries.length ≤ fuel)
    (hdisj : ∀ s ∈ idx.entries, ∀ v ∈ evicted, s.key ≠ v.key) :
    let res := evictLoop fuel targetCap idx evicted
    LruWellFormed res.1 ∧
    res.1.totalBytes ≤ targetCap ∧
    res.1.totalBytes + sumBytes res.2 = idx.totalBytes + sumBytes evicted ∧
    (∀ e, (e ∈ res.1.entries ∨ e ∈ res.2) ↔ (e ∈ idx.entries ∨ e ∈ evicted)) ∧
    (∀ s ∈ res.1.entries, ∀ v ∈ res.2, s.key ≠ v.key) := by
  induction fuel generalizing idx evicted with
  | zero =>
      have hempty : idx.entries = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hfuel)
      have hzero : idx.totalBytes = 0 := by rw [hwf.exactTotal, hempty]; rfl
      dsimp only [evictLoop]
      refine ⟨hwf, by omega, rfl, fun _ => Iff.rfl, hdisj⟩
  | succ fuel' ih =>
      dsimp only [evictLoop]
      split
      · rename_i hle
        exact ⟨hwf, hle, rfl, fun _ => Iff.rfl, hdisj⟩
      · rename_i hgt
        cases hpick : pickOldest idx.entries with
        | none =>
            have hempty : idx.entries = [] := by
              cases h : idx.entries with
              | nil => rfl
              | cons _ _ => simp [pickOldest, h] at hpick
            have hzero : idx.totalBytes = 0 := by rw [hwf.exactTotal, hempty]; rfl
            exact ⟨hwf, by omega, rfl, fun _ => Iff.rfl, hdisj⟩
        | some victim =>
            have hv_mem : victim ∈ idx.entries := pickOldest_mem hpick
            have hsum := removeKey_sumBytes hwf.noDup hv_mem
            have hlen := removeKey_length hwf.noDup hv_mem
            have hnext_wf : LruWellFormed
                { maxBytes := idx.maxBytes
                  tick := idx.tick
                  totalBytes := idx.totalBytes - victim.sizeBytes
                  entries := removeKey victim.key idx.entries
                  evictions := idx.evictions + 1
                  evictedBytes := idx.evictedBytes + victim.sizeBytes } := by
              refine ⟨removeKey_noDup victim.key hwf.noDup, ?_, ?_, ?_⟩
              · dsimp only; rw [hwf.exactTotal]; omega
              · dsimp only; have := hwf.withinCap; omega
              · intro e he
                have he_in := ((removeKey_mem_iff hwf.noDup hv_mem).mp he).1
                exact hwf.wireSafe e he_in
            have hnext_fuel : (removeKey victim.key idx.entries).length ≤ fuel' := by omega
            have hnext_disj : ∀ s ∈ removeKey victim.key idx.entries,
                ∀ v ∈ victim :: evicted, s.key ≠ v.key := by
              intro s hs v hv
              have ⟨hs_in, hs_ne⟩ := (removeKey_mem_iff hwf.noDup hv_mem).mp hs
              rcases List.mem_cons.mp hv with rfl | hv'
              · exact hs_ne
              · exact hdisj s hs_in v hv'
            have hrec := ih _ (victim :: evicted) hnext_wf hnext_fuel hnext_disj
            rcases hrec with ⟨hwf', hcap', hcons', hpart', hdisj'⟩
            refine ⟨hwf', hcap', ?_, ?_, hdisj'⟩
            · simp only [sumBytes] at hcons' ⊢
              have hle_v : victim.sizeBytes ≤ idx.totalBytes := by
                rw [hwf.exactTotal]; omega
              omega
            · intro e
              rw [hpart']
              constructor
              · rintro (he | he)
                · left; exact ((removeKey_mem_iff hwf.noDup hv_mem).mp he).1
                · rcases List.mem_cons.mp he with rfl | he'
                  · left; exact hv_mem
                  · right; exact he'
              · rintro (he | he)
                · by_cases hek : e.key = victim.key
                  · have heq : e = victim := key_unique_of_noDup hwf.noDup he hv_mem hek
                    right; rw [heq]; exact List.mem_cons_self
                  · left; exact (removeKey_mem_iff hwf.noDup hv_mem).mpr ⟨he, hek⟩
                · right; exact List.mem_cons_of_mem victim he

/-- Theorem 2 (Bounded-LRU Eviction Soundness, Byte Conservation & Exact Partition):
    `gcEvict` preserves `LruWellFormed`, enforces `survivors.totalBytes ≤ targetCap`,
    conserves exact bytes, partitions entries without loss or fabrication, and keeps
    surviving and evicted keys strictly disjoint. -/
theorem gcEvict_sound (idx : LruIndex) (targetCap : Nat) (hwf : LruWellFormed idx) :
    let res := gcEvict idx targetCap
    LruWellFormed res.1 ∧
    res.1.totalBytes ≤ targetCap ∧
    res.1.totalBytes + sumBytes res.2 = idx.totalBytes ∧
    (∀ e, (e ∈ res.1.entries ∨ e ∈ res.2) ↔ e ∈ idx.entries) ∧
    (∀ s ∈ res.1.entries, ∀ v ∈ res.2, s.key ≠ v.key) := by
  dsimp only [gcEvict]
  have h := evictLoop_sound idx.entries.length targetCap idx [] hwf (Nat.le_refl _)
    (fun _ _ _ hv => nomatch hv)
  rcases h with ⟨hwf', hcap', hcons', hpart', hdisj'⟩
  refine ⟨hwf', hcap', ?_, ?_, hdisj'⟩
  · simp only [sumBytes, Nat.add_zero] at hcons'
    exact hcons'
  · intro e
    simpa [List.not_mem_nil, or_false] using hpart' e

/-! ## Part 2: Canonical Manifest Wire Format & Fail-Closed Parser -/

/-- Canonical manifest header magic matching `zed/selfhost/driver/global_cache/lru_index.zed`. -/
def INDEX_HEADER_MAGIC : String := "ZED_LRU_INDEX_V1"

/-- Canonical entry row tag. -/
def ENTRY_ROW_TAG : String := "E"

/-- One framed line in a serialized cache manifest file. -/
inductive RawLine where
  | header (magic : String) (maxBytes tick totalBytes expectedCount : Nat)
  | entry (tag key artifactRelPath : String) (sizeBytes lastUsedTick : Nat)
          (exportSigHash compilerVersion : String)
  | commit (magic : String) (expectedCount expectedTotalBytes : Nat)
  | malformed (raw : String)
  deriving Repr, DecidableEq

/-- Explicit fail-closed manifest parse error taxonomy. -/
inductive ManifestError where
  | emptyManifest
  | badHeader
  | badEntryLine
  | unsafeEntryField
  | duplicateKey
  | missingCommitTrailer
  | trailingGarbage
  | countMismatch
  | byteTotalMismatch
  | capExceeded
  deriving Repr, DecidableEq

/-- Encode a single `CacheEntry` as a canonical manifest entry row. -/
def encodeEntry (e : CacheEntry) : RawLine :=
  .entry ENTRY_ROW_TAG e.key e.artifactRelPath e.sizeBytes e.lastUsedTick
    e.exportSigHash e.compilerVersion

/-- Canonical framed serialization of an `LruIndex`: header + entry rows + commit trailer. -/
def serializeManifest (idx : LruIndex) : List RawLine :=
  [.header INDEX_HEADER_MAGIC idx.maxBytes idx.tick idx.totalBytes idx.entries.length] ++
  idx.entries.map encodeEntry ++
  [.commit INDEX_HEADER_MAGIC idx.entries.length idx.totalBytes]

/-- Parse entry rows until the terminating `.commit` trailer; fails closed on any anomaly. -/
def parseEntriesAndCommit (seenKeys : List String) (accRev : List CacheEntry) :
    List RawLine → Except ManifestError (List CacheEntry × Nat × Nat)
  | [] => .error .missingCommitTrailer
  | .commit magic cnt tot :: rest =>
      if magic != INDEX_HEADER_MAGIC then
        .error .badHeader
      else if !rest.isEmpty then
        .error .trailingGarbage
      else
        .ok (accRev.reverse, cnt, tot)
  | .entry tag key relPath sz tk sigHash ver :: rest =>
      if tag != ENTRY_ROW_TAG then
        .error .badEntryLine
      else
        let e : CacheEntry :=
          { key := key
            artifactRelPath := relPath
            sizeBytes := sz
            lastUsedTick := tk
            exportSigHash := sigHash
            compilerVersion := ver }
        if !isEntryWireSafe e then
          .error .unsafeEntryField
        else if seenKeys.contains key then
          .error .duplicateKey
        else
          parseEntriesAndCommit (key :: seenKeys) (e :: accRev) rest
  | .header _ _ _ _ _ :: _ => .error .badEntryLine
  | .malformed _ :: _ => .error .badEntryLine

/-- Fail-closed parser for a serialized cache manifest. -/
def parseManifest : List RawLine → Except ManifestError LruIndex
  | [] => .error .emptyManifest
  | .header magic maxB tk totB expCnt :: rest =>
      if magic != INDEX_HEADER_MAGIC then
        .error .badHeader
      else
        match parseEntriesAndCommit [] [] rest with
        | .error err => .error err
        | .ok (entries, commitCnt, commitTot) =>
            if entries.length != expCnt || expCnt != commitCnt then
              .error .countMismatch
            else if sumBytes entries != totB || totB != commitTot then
              .error .byteTotalMismatch
            else if totB > maxB then
              .error .capExceeded
            else
              .ok { maxBytes := maxB
                    tick := tk
                    totalBytes := totB
                    entries := entries
                    evictions := 0
                    evictedBytes := 0 }
  | _ :: _ => .error .badHeader

/-- Reset volatile runtime telemetry counters (`evictions`, `evictedBytes`) to their persisted view. -/
def persistedView (idx : LruIndex) : LruIndex :=
  { idx with evictions := 0, evictedBytes := 0 }

/-! ### Roundtrip & Invariant-Establishment Proofs for `parseManifest` -/

theorem list_contains_eq_false_of_not_mem {a : String} {xs : List String}
    (h : a ∉ xs) : xs.contains a = false := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      have hne : a ≠ x := fun heq => h (heq ▸ List.mem_cons_self)
      have hrest : a ∉ rest := fun hmem => h (List.mem_cons_of_mem x hmem)
      exact ⟨hne, ih hrest⟩

theorem list_contains_eq_true_of_mem {a : String} {xs : List String}
    (h : a ∈ xs) : xs.contains a = true := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
      simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq]
      rcases List.mem_cons.mp h with rfl | hrest
      · left; rfl
      · right; exact ih hrest

theorem parseEntriesAndCommit_roundtrip
    (es : List CacheEntry) (seen : List String) (accRev : List CacheEntry)
    (cnt tot : Nat)
    (hnd : NoDupKeys es)
    (hdisj : ∀ e ∈ es, e.key ∉ seen)
    (hsafe : ∀ e ∈ es, isEntryWireSafe e = true) :
    parseEntriesAndCommit seen accRev
      (es.map encodeEntry ++ [.commit INDEX_HEADER_MAGIC cnt tot]) =
    .ok (accRev.reverse ++ es, cnt, tot) := by
  induction es generalizing seen accRev with
  | nil =>
      simp [parseEntriesAndCommit, INDEX_HEADER_MAGIC]
  | cons e rest ih =>
      simp only [NoDupKeys, keysOf, List.map_cons, List.nodup_cons] at hnd
      have he_safe : isEntryWireSafe e = true := hsafe e List.mem_cons_self
      have he_not_seen : seen.contains e.key = false :=
        list_contains_eq_false_of_not_mem (hdisj e List.mem_cons_self)
      simp only [List.map_cons, List.cons_append, encodeEntry, parseEntriesAndCommit,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, he_safe, Bool.not_true,
        he_not_seen]
      have hdisj' : ∀ x ∈ rest, x.key ∉ e.key :: seen := by
        intro x hx hmem
        rcases List.mem_cons.mp hmem with hxk | hxs
        · apply hnd.1
          rw [← hxk]
          exact mem_keysOf_of_mem hx
        · exact hdisj x (List.mem_cons_of_mem e hx) hxs
      have hsafe' : ∀ x ∈ rest, isEntryWireSafe x = true :=
        fun x hx => hsafe x (List.mem_cons_of_mem e hx)
      rw [ih (e.key :: seen) (e :: accRev) hnd.2 hdisj' hsafe']
      simp [List.reverse_cons, List.append_assoc]

/-- Theorem 3 (Exact Manifest Roundtrip Soundness):
    Serializing and re-parsing any well-formed `LruIndex` recovers the exact surviving
    entries, `maxBytes`, `tick`, and `totalBytes` with zero loss or mutation. -/
theorem parseManifest_serializeManifest_roundtrip (idx : LruIndex) (hwf : LruWellFormed idx) :
    parseManifest (serializeManifest idx) = .ok (persistedView idx) := by
  simp only [serializeManifest, List.cons_append, List.nil_append, parseManifest,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [parseEntriesAndCommit_roundtrip idx.entries [] [] idx.entries.length idx.totalBytes
    hwf.noDup (fun _ _ => List.not_mem_nil) hwf.wireSafe]
  simp only [List.reverse_nil, List.nil_append, bne_self_eq_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  have hsum : (sumBytes idx.entries != idx.totalBytes) = false := by
    rw [hwf.exactTotal]; simp
  have hcap : ¬(idx.totalBytes > idx.maxBytes) := Nat.not_lt.mpr hwf.withinCap
  simp only [hsum, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hcap]
  rfl

theorem nodup_reverse_aux {α : Type} : ∀ {xs : List α}, xs.Nodup → xs.reverse.Nodup
  | [], _ => List.nodup_nil
  | x :: rest, h => by
      simp only [List.nodup_cons] at h
      simp only [List.reverse_cons, List.nodup_append, List.nodup_cons, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_self, true_and]
      refine ⟨nodup_reverse_aux h.2, ?_⟩
      intro a ha b hb heq
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact h.1 (heq ▸ List.mem_reverse.mp ha)
      · cases hb'

theorem parseEntriesAndCommit_ok_invariants
    (seen : List String) (accRev : List CacheEntry) (lines : List RawLine)
    (out : List CacheEntry) (cnt tot : Nat)
    (hseen_eq : ∀ k, k ∈ seen ↔ k ∈ keysOf accRev)
    (hacc_nd : NoDupKeys accRev)
    (hacc_safe : ∀ e ∈ accRev, isEntryWireSafe e = true)
    (hok : parseEntriesAndCommit seen accRev lines = .ok (out, cnt, tot)) :
    NoDupKeys out ∧ ∀ e ∈ out, isEntryWireSafe e = true := by
  induction lines generalizing seen accRev with
  | nil => simp [parseEntriesAndCommit] at hok
  | cons ln rest ih =>
      cases ln with
      | header _ _ _ _ _ => simp [parseEntriesAndCommit] at hok
      | malformed _ => simp [parseEntriesAndCommit] at hok
      | commit magic c t =>
          simp only [parseEntriesAndCommit] at hok
          split at hok
          · cases hok
          · split at hok
            · cases hok
            · simp only [Except.ok.injEq, Prod.mk.injEq] at hok
              rcases hok with ⟨rfl, _, _⟩
              refine ⟨?_, ?_⟩
              · simp only [NoDupKeys, keysOf, List.map_reverse]
                exact nodup_reverse_aux hacc_nd
              · intro e he
                exact hacc_safe e (List.mem_reverse.mp he)
      | entry tag key relPath sz tk sigHash ver =>
          simp only [parseEntriesAndCommit] at hok
          split at hok
          · cases hok
          · split at hok
            · cases hok
            · split at hok
              · cases hok
              · rename_i htag hsafe_not hdup_not
                let e : CacheEntry :=
                  { key := key, artifactRelPath := relPath, sizeBytes := sz,
                    lastUsedTick := tk, exportSigHash := sigHash, compilerVersion := ver }
                have he_safe : isEntryWireSafe e = true := by
                  cases h : isEntryWireSafe e <;> simp_all [e]
                have he_not_seen : key ∉ seen := by
                  intro hmem
                  have := list_contains_eq_true_of_mem hmem
                  simp_all
                have he_not_acc : key ∉ keysOf accRev := fun h => he_not_seen ((hseen_eq key).mpr h)
                have hacc_nd' : NoDupKeys (e :: accRev) := by
                  simp only [NoDupKeys, keysOf, List.map_cons, List.nodup_cons]
                  exact ⟨he_not_acc, hacc_nd⟩
                have hseen_eq' : ∀ k, k ∈ key :: seen ↔ k ∈ keysOf (e :: accRev) := by
                  intro k
                  simp only [List.mem_cons, keysOf, List.map_cons, hseen_eq, e]
                have hacc_safe' : ∀ x ∈ e :: accRev, isEntryWireSafe x = true := by
                  intro x hx
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact he_safe
                  · exact hacc_safe x hx'
                exact ih (key :: seen) (e :: accRev) hseen_eq' hacc_nd' hacc_safe' hok

/-- Theorem 4 (Fail-Closed Well-Formedness Enforcement):
    Every manifest accepted by `parseManifest` is guaranteed to satisfy `LruWellFormed`. -/
theorem parseManifest_ok_implies_wf {lines : List RawLine} {idx : LruIndex}
    (hok : parseManifest lines = .ok idx) : LruWellFormed idx := by
  cases lines with
  | nil => simp [parseManifest] at hok
  | cons hd rest =>
      cases hd with
      | entry _ _ _ _ _ _ _ => simp [parseManifest] at hok
      | commit _ _ _ => simp [parseManifest] at hok
      | malformed _ => simp [parseManifest] at hok
      | header magic maxB tk totB expCnt =>
          simp only [parseManifest] at hok
          split at hok
          · cases hok
          · cases hparse : parseEntriesAndCommit [] [] rest with
            | error err => simp [hparse] at hok
            | ok triple =>
                rcases triple with ⟨entries, commitCnt, commitTot⟩
                simp only [hparse] at hok
                split at hok
                · cases hok
                · split at hok
                  · cases hok
                  · split at hok
                    · cases hok
                    · rename_i _ _ hsum_ne hcap_gt
                      simp only [Except.ok.injEq] at hok
                      subst hok
                      have ⟨hnd, hsafe⟩ := parseEntriesAndCommit_ok_invariants [] [] rest
                        entries commitCnt commitTot
                        (fun k => by simp [keysOf])
                        (by simp [NoDupKeys, keysOf])
                        (fun _ h => nomatch h) hparse
                      have hsum_eq : sumBytes entries = totB := by
                        simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hsum_ne
                        exact hsum_ne.1
                      have hcap_le : totB ≤ maxB := Nat.le_of_not_lt hcap_gt
                      exact ⟨hnd, hsum_eq.symm, hcap_le, hsafe⟩

/-! ### Universal Fail-Closed Truncation & Corruption Theorems -/

/-- Helper: a list of raw lines containing no `.commit` record never parses as `.ok`
    under `parseEntriesAndCommit`. -/
theorem parseEntriesAndCommit_no_commit_fails
    (seen : List String) (accRev : List CacheEntry) (lines : List RawLine)
    (hno : ∀ ln ∈ lines, ∀ m c t, ln ≠ .commit m c t) :
    ∃ err, parseEntriesAndCommit seen accRev lines = .error err := by
  induction lines generalizing seen accRev with
  | nil => exact ⟨.missingCommitTrailer, rfl⟩
  | cons ln rest ih =>
      cases ln with
      | header _ _ _ _ _ => exact ⟨.badEntryLine, rfl⟩
      | malformed _ => exact ⟨.badEntryLine, rfl⟩
      | commit m c t =>
          exact absurd rfl (hno (.commit m c t) List.mem_cons_self m c t)
      | entry tag key relPath sz tk sigHash ver =>
          simp only [parseEntriesAndCommit]
          split
          · exact ⟨.badEntryLine, rfl⟩
          · split
            · exact ⟨.unsafeEntryField, rfl⟩
            · split
              · exact ⟨.duplicateKey, rfl⟩
              · exact ih _ _ (fun x hx => hno x (List.mem_cons_of_mem _ hx))

/-- Theorem 5 (Universal Fail-Closed Truncation Soundness):
    For EVERY `LruIndex` and EVERY strict truncation length
    `k < (serializeManifest idx).length`, `parseManifest` fails closed (never returns `.ok`). -/
theorem parseManifest_fails_on_any_truncation
    (idx : LruIndex) (k : Nat) (hk : k < (serializeManifest idx).length) :
    ∃ err, parseManifest ((serializeManifest idx).take k) = .error err := by
  cases k with
  | zero =>
      exact ⟨.emptyManifest, rfl⟩
  | succ k' =>
      have hlen : (serializeManifest idx).length = idx.entries.length + 2 := by
        simp [serializeManifest]
      have hk' : k' ≤ idx.entries.length := by omega
      have htake : (serializeManifest idx).take (k' + 1) =
          .header INDEX_HEADER_MAGIC idx.maxBytes idx.tick idx.totalBytes idx.entries.length ::
          (idx.entries.map encodeEntry).take k' := by
        simp only [serializeManifest, List.cons_append, List.nil_append, List.take_succ_cons]
        congr 1
        rw [List.take_append_of_le_length (by simp [hk'])]
      rw [htake]
      simp only [parseManifest, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hno_commit : ∀ ln ∈ (idx.entries.map encodeEntry).take k',
          ∀ m c t, ln ≠ .commit m c t := by
        intro ln hmem m c t hEq
        have hmem_map : ln ∈ idx.entries.map encodeEntry := List.mem_of_mem_take hmem
        rcases List.mem_map.mp hmem_map with ⟨e, _, heq⟩
        rw [← heq] at hEq
        cases hEq
      rcases parseEntriesAndCommit_no_commit_fails [] [] ((idx.entries.map encodeEntry).take k')
        hno_commit with ⟨err, herr⟩
      exact ⟨err, by simp [herr]⟩

/-- Helper: inserting a `.malformed` line anywhere in a body stream fails closed. -/
theorem parseEntriesAndCommit_malformed_fails
    (seen : List String) (accRev : List CacheEntry)
    (pre suf : List RawLine) (raw : String)
    (hpre_no_commit : ∀ ln ∈ pre, ∀ m c t, ln ≠ .commit m c t) :
    ∃ err, parseEntriesAndCommit seen accRev (pre ++ .malformed raw :: suf) = .error err := by
  induction pre generalizing seen accRev with
  | nil => exact ⟨.badEntryLine, rfl⟩
  | cons ln rest ih =>
      cases ln with
      | header _ _ _ _ _ => exact ⟨.badEntryLine, rfl⟩
      | malformed _ => exact ⟨.badEntryLine, rfl⟩
      | commit m c t =>
          exact absurd rfl (hpre_no_commit (.commit m c t) List.mem_cons_self m c t)
      | entry tag key relPath sz tk sigHash ver =>
          simp only [List.cons_append, parseEntriesAndCommit]
          split
          · exact ⟨.badEntryLine, rfl⟩
          · split
            · exact ⟨.unsafeEntryField, rfl⟩
            · split
              · exact ⟨.duplicateKey, rfl⟩
              · exact ih _ _ (fun x hx => hpre_no_commit x (List.mem_cons_of_mem _ hx))

/-- Theorem 6 (Universal Fail-Closed Body Corruption Soundness):
    Injecting a `.malformed` record anywhere among the entry rows of a serialized manifest
    always fails closed. -/
theorem parseManifest_fails_on_malformed_body_record
    (idx : LruIndex) (pre suf : List CacheEntry) (raw : String) :
    let corrupted :=
      [.header INDEX_HEADER_MAGIC idx.maxBytes idx.tick idx.totalBytes idx.entries.length] ++
      pre.map encodeEntry ++ [.malformed raw] ++ suf.map encodeEntry ++
      [.commit INDEX_HEADER_MAGIC idx.entries.length idx.totalBytes]
    ∃ err, parseManifest corrupted = .error err := by
  intro corrupted
  have hshape : corrupted =
      .header INDEX_HEADER_MAGIC idx.maxBytes idx.tick idx.totalBytes idx.entries.length ::
      (pre.map encodeEntry ++ .malformed raw ::
        (suf.map encodeEntry ++ [.commit INDEX_HEADER_MAGIC idx.entries.length idx.totalBytes])) := by
    simp [corrupted, List.append_assoc]
  rw [hshape]
  simp only [parseManifest, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hpre_no : ∀ ln ∈ pre.map encodeEntry, ∀ m c t, ln ≠ .commit m c t := by
    intro ln hmem m c t hEq
    rcases List.mem_map.mp hmem with ⟨e, _, heq⟩
    rw [← heq] at hEq
    cases hEq
  rcases parseEntriesAndCommit_malformed_fails [] [] (pre.map encodeEntry)
    (suf.map encodeEntry ++ [.commit INDEX_HEADER_MAGIC idx.entries.length idx.totalBytes])
    raw hpre_no with ⟨err, herr⟩
  exact ⟨err, by simp [herr]⟩

/-- Theorem 7 (Universal Fail-Closed Commit Byte-Total Tampering):
    Tampering with `expectedTotalBytes` in the commit trailer of any well-formed manifest
    fails closed with `.byteTotalMismatch`. -/
theorem parseManifest_fails_on_tampered_commit_bytes
    (idx : LruIndex) (hwf : LruWellFormed idx) (badTot : Nat) (hne : badTot ≠ idx.totalBytes) :
    let tampered :=
      [.header INDEX_HEADER_MAGIC idx.maxBytes idx.tick idx.totalBytes idx.entries.length] ++
      idx.entries.map encodeEntry ++
      [.commit INDEX_HEADER_MAGIC idx.entries.length badTot]
    parseManifest tampered = .error .byteTotalMismatch := by
  intro tampered
  simp only [tampered, List.cons_append, List.nil_append, parseManifest,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [parseEntriesAndCommit_roundtrip idx.entries [] [] idx.entries.length badTot
    hwf.noDup (fun _ _ => List.not_mem_nil) hwf.wireSafe]
  simp only [List.reverse_nil, List.nil_append, bne_self_eq_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  have hbad : (idx.totalBytes != badTot) = true := bne_iff_ne.mpr (Ne.symm hne)
  simp [hbad]

/-- Theorem 8 (Universal Fail-Closed Header Magic Corruption):
    Corrupting the manifest header magic to any string other than `INDEX_HEADER_MAGIC`
    fails closed with `.badHeader`. -/
theorem parseManifest_fails_on_bad_header_magic
    (badMagic : String) (maxB tk totB expCnt : Nat) (rest : List RawLine)
    (hne : badMagic ≠ INDEX_HEADER_MAGIC) :
    parseManifest (.header badMagic maxB tk totB expCnt :: rest) = .error .badHeader := by
  simp [parseManifest, bne_iff_ne.mpr hne]

/-! ## Part 3: Atomic Temp-File + fsync + Rename Persistence State Machine -/

/-- Filesystem state modeling the live manifest path and staging temp-file path. -/
structure DiskState where
  liveManifest : Option (List RawLine)
  tmpManifest : Option (List RawLine)
  tmpSynced : Bool
  deriving Repr, DecidableEq

/-- Execution / crash-injection stages of the atomic temp-file + fsync + rename protocol. -/
inductive PersistStage where
  | crashBeforeTmpWrite
  | crashMidTmpWrite (prefixLen : Nat)
  | crashAfterTmpWriteBeforeSync
  | crashAfterSyncBeforeRename
  | committed
  deriving Repr, DecidableEq

/-- Atomic persistence transition: only `.committed` swaps `liveManifest`; every prior crash
    stage touches at most `tmpManifest` and leaves `liveManifest` untouched. -/
def atomicPersistStep (ds : DiskState) (newIdx : LruIndex) (stage : PersistStage) : DiskState :=
  let wire := serializeManifest newIdx
  match stage with
  | .crashBeforeTmpWrite => ds
  | .crashMidTmpWrite k =>
      { ds with tmpManifest := some (wire.take k), tmpSynced := false }
  | .crashAfterTmpWriteBeforeSync =>
      { ds with tmpManifest := some wire, tmpSynced := false }
  | .crashAfterSyncBeforeRename =>
      { ds with tmpManifest := some wire, tmpSynced := true }
  | .committed =>
      { liveManifest := some wire, tmpManifest := none, tmpSynced := false }

/-- Startup recovery reads exclusively from `liveManifest`, ignoring any uncommitted temp file. -/
def recoverFromDisk (ds : DiskState) : Except ManifestError LruIndex :=
  match ds.liveManifest with
  | none => .error .emptyManifest
  | some lines => parseManifest lines

/-- Combined bounded-LRU GC + atomic manifest persistence operation. -/
def gcAndPersist (ds : DiskState) (idx : LruIndex) (targetCap : Nat) (stage : PersistStage) :
    DiskState × LruIndex × List CacheEntry :=
  let (survivors, evicted) := gcEvict idx targetCap
  let ds' := atomicPersistStep ds survivors stage
  (ds', survivors, evicted)

/-- Theorem 9 (End-to-End Committed GC Persistence Soundness):
    When `gcAndPersist` reaches `.committed`, startup recovery loads the exact surviving
    entries, exact `totalBytes ≤ targetCap`, satisfies `LruWellFormed`, and contains zero
    evicted keys. -/
theorem gcAndPersist_committed_recovers_exact_survivors
    (ds : DiskState) (idx : LruIndex) (targetCap : Nat) (hwf : LruWellFormed idx) :
    let (ds', survivors, evicted) := gcAndPersist ds idx targetCap .committed
    ∃ recIdx,
      recoverFromDisk ds' = .ok recIdx ∧
      recIdx = persistedView survivors ∧
      recIdx.entries = survivors.entries ∧
      recIdx.totalBytes ≤ targetCap ∧
      LruWellFormed recIdx ∧
      (∀ v ∈ evicted, v.key ∉ keysOf recIdx.entries) := by
  have hgc := gcEvict_sound idx targetCap hwf
  rcases hgc with ⟨hwf_s, hcap_s, _, _, hdisj_s⟩
  dsimp only [gcAndPersist, atomicPersistStep, recoverFromDisk]
  refine ⟨persistedView (gcEvict idx targetCap).1, ?_, rfl, rfl, hcap_s, ?_, ?_⟩
  · exact parseManifest_serializeManifest_roundtrip (gcEvict idx targetCap).1 hwf_s
  · exact ⟨hwf_s.noDup, hwf_s.exactTotal, hwf_s.withinCap, hwf_s.wireSafe⟩
  · intro v hv hmem
    rcases List.mem_map.mp hmem with ⟨s, hs_mem, hs_key⟩
    exact hdisj_s s hs_mem v hv hs_key

/-- Theorem 10 (Pre-Rename Crash Preservation):
    Any crash before the atomic rename leaves `liveManifest` byte-for-byte identical and
    preserves exact recovery of the prior disk state (even if `tmpManifest` is truncated). -/
theorem gcAndPersist_pre_rename_crash_preserves_live
    (ds : DiskState) (idx : LruIndex) (targetCap : Nat) (stage : PersistStage)
    (hnot : stage ≠ .committed) :
    let (ds', _, _) := gcAndPersist ds idx targetCap stage
    ds'.liveManifest = ds.liveManifest ∧
    recoverFromDisk ds' = recoverFromDisk ds := by
  cases stage with
  | committed => exact absurd rfl hnot
  | crashBeforeTmpWrite => simp [gcAndPersist, atomicPersistStep, recoverFromDisk]
  | crashMidTmpWrite k => simp [gcAndPersist, atomicPersistStep, recoverFromDisk]
  | crashAfterTmpWriteBeforeSync => simp [gcAndPersist, atomicPersistStep, recoverFromDisk]
  | crashAfterSyncBeforeRename => simp [gcAndPersist, atomicPersistStep, recoverFromDisk]

/-- Theorem 11 (All-or-Nothing Crash Atomicity):
    Starting from a valid prior live manifest for `oldIdx`, after `gcAndPersist` at ANY
    `PersistStage`, `recoverFromDisk` yields EITHER the exact prior `oldIdx` OR the exact
    post-GC `survivors` — never a torn, hybrid, or corrupt state. -/
theorem gcAndPersist_all_or_nothing_atomicity
    (ds : DiskState) (oldIdx curIdx : LruIndex) (targetCap : Nat) (stage : PersistStage)
    (hold_wf : LruWellFormed oldIdx)
    (hcur_wf : LruWellFormed curIdx)
    (hlive : ds.liveManifest = some (serializeManifest oldIdx)) :
    let (ds', survivors, _) := gcAndPersist ds curIdx targetCap stage
    recoverFromDisk ds' = .ok (persistedView oldIdx) ∨
    recoverFromDisk ds' = .ok (persistedView survivors) := by
  cases stage with
  | committed =>
      right
      have hwf_s := (gcEvict_sound curIdx targetCap hcur_wf).1
      dsimp only [gcAndPersist, atomicPersistStep, recoverFromDisk]
      exact parseManifest_serializeManifest_roundtrip (gcEvict curIdx targetCap).1 hwf_s
  | crashBeforeTmpWrite =>
      left
      dsimp only [gcAndPersist, atomicPersistStep, recoverFromDisk]
      rw [hlive]
      exact parseManifest_serializeManifest_roundtrip oldIdx hold_wf
  | crashMidTmpWrite _ =>
      left
      dsimp only [gcAndPersist, atomicPersistStep, recoverFromDisk]
      rw [hlive]
      exact parseManifest_serializeManifest_roundtrip oldIdx hold_wf
  | crashAfterTmpWriteBeforeSync =>
      left
      dsimp only [gcAndPersist, atomicPersistStep, recoverFromDisk]
      rw [hlive]
      exact parseManifest_serializeManifest_roundtrip oldIdx hold_wf
  | crashAfterSyncBeforeRename =>
      left
      dsimp only [gcAndPersist, atomicPersistStep, recoverFromDisk]
      rw [hlive]
      exact parseManifest_serializeManifest_roundtrip oldIdx hold_wf

/-! ## Part 4: Fail-Closed Negative Controls (Concrete Counterexamples) -/

/-- Concrete sample entry A (older tick = 10, size = 60 bytes). -/
def sampleEntryA : CacheEntry :=
  { key := "k_alpha"
    artifactRelPath := "objects/aa/alpha.zedi"
    sizeBytes := 60
    lastUsedTick := 10
    exportSigHash := "sig_aaa"
    compilerVersion := "0.0.1-dev" }

/-- Concrete sample entry B (newer tick = 25, size = 40 bytes). -/
def sampleEntryB : CacheEntry :=
  { key := "k_beta"
    artifactRelPath := "objects/bb/beta.zedi"
    sizeBytes := 40
    lastUsedTick := 25
    exportSigHash := "sig_bbb"
    compilerVersion := "0.0.1-dev" }

/-- Concrete well-formed 2-entry LRU index (100 bytes total, 128-byte cap). -/
def sampleIdx : LruIndex :=
  { maxBytes := 128
    tick := 25
    totalBytes := 100
    entries := [sampleEntryA, sampleEntryB]
    evictions := 0
    evictedBytes := 0 }

/-- Buggy non-atomic persistence that overwrites `liveManifest` in place with a truncated prefix. -/
def buggyInPlaceTruncatedWrite (ds : DiskState) (newIdx : LruIndex) (k : Nat) : DiskState :=
  { ds with liveManifest := some ((serializeManifest newIdx).take k) }

/-- Theorem 12 (Negative Control 1 — Non-Atomic In-Place Crash Destroys Live Manifest):
    Overwriting `liveManifest` directly and crashing after 2 lines corrupts recovery into
    `.error .missingCommitTrailer`, whereas atomic staging at the same mid-write crash point
    preserves exact recovery of `sampleIdx`. -/
theorem neg_ctrl_inplace_truncated_write_corrupts_live :
    let ds0 : DiskState :=
      { liveManifest := some (serializeManifest sampleIdx), tmpManifest := none, tmpSynced := false }
    let survivors := (gcEvict sampleIdx 50).1
    let dsBuggy := buggyInPlaceTruncatedWrite ds0 survivors 2
    let dsAtomic := atomicPersistStep ds0 survivors (.crashMidTmpWrite 2)
    recoverFromDisk dsBuggy = .error .missingCommitTrailer ∧
    recoverFromDisk dsAtomic = .ok (persistedView sampleIdx) :=
  ⟨rfl, rfl⟩

/-- Buggy lenient parser that ignores missing commit trailers and skips count/byte-sum validation. -/
def buggyLenientParse : List RawLine → Except ManifestError LruIndex
  | .header _ maxB tk totB _ :: rest =>
      let entries := rest.filterMap (fun ln =>
        match ln with
        | .entry _ k rel sz t sig ver =>
            some { key := k, artifactRelPath := rel, sizeBytes := sz,
                   lastUsedTick := t, exportSigHash := sig, compilerVersion := ver }
        | _ => none)
      .ok { maxBytes := maxB, tick := tk, totalBytes := totB,
            entries := entries, evictions := 0, evictedBytes := 0 }
  | _ => .error .badHeader

/-- Theorem 13 (Negative Control 2 — Lenient Parser Falsely Accepts Truncated Manifest):
    On a 2-line truncation of `serializeManifest sampleIdx` (header + 1 of 2 entries, no commit
    trailer), `parseManifest` fails closed with `.error .missingCommitTrailer`, while
    `buggyLenientParse` falsely succeeds with a corrupt index where `totalBytes = 100 ≠ 60 = sumBytes`. -/
theorem neg_ctrl_lenient_parser_admits_truncated_manifest :
    let truncated := (serializeManifest sampleIdx).take 2
    parseManifest truncated = .error .missingCommitTrailer ∧
    ∃ badIdx, buggyLenientParse truncated = .ok badIdx ∧
      badIdx.totalBytes ≠ sumBytes badIdx.entries := by
  refine ⟨rfl, ?_⟩
  refine ⟨{ maxBytes := 128, tick := 25, totalBytes := 100, entries := [sampleEntryA],
            evictions := 0, evictedBytes := 0 }, rfl, by decide⟩

/-- Theorem 14 (Negative Control 3 — Duplicate-Key & Corrupt-Record Injection Fail Closed):
    Injecting a duplicate key, a malformed row, a bad header magic, or trailing garbage
    after the commit trailer all fail closed with their exact expected errors. -/
theorem neg_ctrl_duplicate_and_corrupt_manifests_fail_closed :
    let dupManifest :=
      [.header INDEX_HEADER_MAGIC 128 25 120 2,
       encodeEntry sampleEntryA,
       encodeEntry sampleEntryA,
       .commit INDEX_HEADER_MAGIC 2 120]
    let badTagManifest :=
      [.header INDEX_HEADER_MAGIC 128 25 60 1,
       .entry "X" "k_alpha" "objects/aa/alpha.zedi" 60 10 "sig_aaa" "0.0.1-dev",
       .commit INDEX_HEADER_MAGIC 1 60]
    let trailingGarbageManifest :=
      serializeManifest sampleIdx ++ [.malformed "trailing"]
    parseManifest dupManifest = .error .duplicateKey ∧
    parseManifest badTagManifest = .error .badEntryLine ∧
    parseManifest trailingGarbageManifest = .error .trailingGarbage :=
  ⟨rfl, rfl, rfl⟩

end CodexC4CacheGcAtomicPersistenceSound

/-! ## Part 5: Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'CodexC4CacheGcAtomicPersistenceSound.gcEvict_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CodexC4CacheGcAtomicPersistenceSound.gcEvict_sound

/-- info: 'CodexC4CacheGcAtomicPersistenceSound.parseManifest_serializeManifest_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CodexC4CacheGcAtomicPersistenceSound.parseManifest_serializeManifest_roundtrip

/-- info: 'CodexC4CacheGcAtomicPersistenceSound.parseManifest_ok_implies_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CodexC4CacheGcAtomicPersistenceSound.parseManifest_ok_implies_wf

/-- info: 'CodexC4CacheGcAtomicPersistenceSound.parseManifest_fails_on_any_truncation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CodexC4CacheGcAtomicPersistenceSound.parseManifest_fails_on_any_truncation

/-- info: 'CodexC4CacheGcAtomicPersistenceSound.parseManifest_fails_on_malformed_body_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CodexC4CacheGcAtomicPersistenceSound.parseManifest_fails_on_malformed_body_record

/-- info: 'CodexC4CacheGcAtomicPersistenceSound.parseManifest_fails_on_tampered_commit_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CodexC4CacheGcAtomicPersistenceSound.parseManifest_fails_on_tampered_commit_bytes

/-- info: 'CodexC4CacheGcAtomicPersistenceSound.gcAndPersist_committed_recovers_exact_survivors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CodexC4CacheGcAtomicPersistenceSound.gcAndPersist_committed_recovers_exact_survivors

/-- info: 'CodexC4CacheGcAtomicPersistenceSound.gcAndPersist_pre_rename_crash_preserves_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CodexC4CacheGcAtomicPersistenceSound.gcAndPersist_pre_rename_crash_preserves_live

/-- info: 'CodexC4CacheGcAtomicPersistenceSound.gcAndPersist_all_or_nothing_atomicity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CodexC4CacheGcAtomicPersistenceSound.gcAndPersist_all_or_nothing_atomicity

/-- info: 'CodexC4CacheGcAtomicPersistenceSound.neg_ctrl_inplace_truncated_write_corrupts_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CodexC4CacheGcAtomicPersistenceSound.neg_ctrl_inplace_truncated_write_corrupts_live

/-- info: 'CodexC4CacheGcAtomicPersistenceSound.neg_ctrl_lenient_parser_admits_truncated_manifest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CodexC4CacheGcAtomicPersistenceSound.neg_ctrl_lenient_parser_admits_truncated_manifest

/-- info: 'CodexC4CacheGcAtomicPersistenceSound.neg_ctrl_duplicate_and_corrupt_manifests_fail_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CodexC4CacheGcAtomicPersistenceSound.neg_ctrl_duplicate_and_corrupt_manifests_fail_closed
