/-
  Zed Global Build Cache — Bounded-LRU & Content-Addressed Key Soundness (Wave 92)
  ===============================================================================
  Standalone zero-import, zero-trust Lean 4 formalization of:
    1. Canonical content-addressed cache key collision freedom & domain separation
       (mirroring `zed/selfhost/driver/global_cache/cache_key.zed`).
    2. Bounded-LRU cache index invariants (`total_bytes <= max_bytes`),
       strictly deterministic `(last_used_tick, key)` eviction order,
       MRU survival, signed-size / oversized rejection, and corrupt invalidation
       (mirroring `zed/selfhost/driver/global_cache/lru_index.zed`).
    3. Concrete executable witnesses verified by kernel reduction (`decide`/`rfl`).
    4. Negative counterexample theorems proving each mechanism is strictly necessary.

  Zero-trust discipline:
    - ZERO external imports (pure Lean 4 core only)
    - ZERO `sorry`, `admit`, `axiom`, `unsafe`, `partial`, `native_decide`
    - Verified with `lean --trust=0 -DwarningAsError=true`
-/

namespace GlobalCacheBoundedLruDeterministicSound

/-! =========================================================================
    PART 1: CONTENT-ADDRESSED CACHE KEY COLLISION FREEDOM & CANONICALITY
    ========================================================================= -/

/-- A byte sequence modeled as a list of natural numbers (byte values). -/
abbrev ByteSeq := List Nat

/-- Field separator matching `cache_key.zed` (`#field_sep = 0x1F`). -/
def fieldSep : Nat := 31

/-- List separator matching `cache_key.zed` (`#list_sep = 0x1E`). -/
def listSep : Nat := 30

/-- Strict lexicographic order on byte sequences. -/
def byteSeqLt : ByteSeq → ByteSeq → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a < b then true
    else if b < a then false
    else byteSeqLt as bs

/-- Non-strict lexicographic order on byte sequences. -/
def byteSeqLe (x y : ByteSeq) : Bool :=
  !byteSeqLt y x

theorem byteSeqLt_irrefl (x : ByteSeq) : byteSeqLt x x = false := by
  induction x with
  | nil => rfl
  | cons a as ih =>
    simp [byteSeqLt, ih]

theorem byteSeqLt_asymm (x y : ByteSeq) :
    byteSeqLt x y = true → byteSeqLt y x = false := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp [byteSeqLt]
    | cons _ _ => simp [byteSeqLt]
  | cons a as ih =>
    cases y with
    | nil => simp [byteSeqLt]
    | cons b bs =>
      simp only [byteSeqLt]
      by_cases hab : a < b
      · have hba : ¬(b < a) := Nat.lt_asymm hab
        simp [hab, hba]
      · by_cases hba : b < a
        · simp [hab, hba]
        · simp only [hab, hba, ↓reduceIte]
          exact ih bs

theorem byteSeqLt_trans (x y z : ByteSeq) :
    byteSeqLt x y = true → byteSeqLt y z = true → byteSeqLt x z = true := by
  induction x generalizing y z with
  | nil =>
    cases y with
    | nil => simp [byteSeqLt]
    | cons _ _ =>
      cases z with
      | nil => simp [byteSeqLt]
      | cons _ _ => simp [byteSeqLt]
  | cons a as ih =>
    cases y with
    | nil => simp [byteSeqLt]
    | cons b bs =>
      cases z with
      | nil => simp [byteSeqLt]
      | cons c cs =>
        simp only [byteSeqLt]
        by_cases hab : a < b
        · simp only [hab, ↓reduceIte]
          by_cases hbc : b < c
          · have hac : a < c := Nat.lt_trans hab hbc
            simp [hac]
          · by_cases hcb : c < b
            · simp [hbc, hcb]
            · have hbeq : b = c := Nat.le_antisymm (Nat.not_lt.mp hcb) (Nat.not_lt.mp hbc)
              subst hbeq
              simp [hab]
        · by_cases hba : b < a
          · simp [hab, hba]
          · have habeq : a = b := Nat.le_antisymm (Nat.not_lt.mp hba) (Nat.not_lt.mp hab)
            subst habeq
            simp only [hab, ↓reduceIte]
            by_cases hac : a < c
            · simp [hac]
            · by_cases hca : c < a
              · simp [hac, hca]
              · simp only [hac, hca, ↓reduceIte]
                exact ih bs cs

theorem byteSeqLt_trichotomy (x y : ByteSeq) :
    byteSeqLt x y = true ∨ x = y ∨ byteSeqLt y x = true := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inl rfl
  | cons a as ih =>
    cases y with
    | nil => exact Or.inr (Or.inr rfl)
    | cons b bs =>
      by_cases hab : a < b
      · exact Or.inl (by simp [byteSeqLt, hab])
      · by_cases hba : b < a
        · exact Or.inr (Or.inr (by simp [byteSeqLt, hba]))
        · have heq : a = b := Nat.le_antisymm (Nat.not_lt.mp hba) (Nat.not_lt.mp hab)
          subst heq
          rcases ih bs with h1 | h2 | h3
          · exact Or.inl (by simp [byteSeqLt, h1])
          · subst h2; exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (by simp [byteSeqLt, h3]))

theorem byteSeqLe_refl (x : ByteSeq) : byteSeqLe x x = true := by
  simp [byteSeqLe, byteSeqLt_irrefl]

theorem byteSeqLe_total (x y : ByteSeq) :
    byteSeqLe x y = true ∨ byteSeqLe y x = true := by
  rcases byteSeqLt_trichotomy x y with h | h | h
  · exact Or.inl (by simp [byteSeqLe, byteSeqLt_asymm x y h])
  · subst h; exact Or.inl (byteSeqLe_refl x)
  · exact Or.inr (by simp [byteSeqLe, byteSeqLt_asymm y x h])

theorem byteSeqLe_trans (x y z : ByteSeq) :
    byteSeqLe x y = true → byteSeqLe y z = true → byteSeqLe x z = true := by
  simp only [byteSeqLe, Bool.not_eq_true']
  intro hxy hyz
  cases hzx : byteSeqLt z x with
  | false => rfl
  | true =>
    rcases byteSeqLt_trichotomy x y with h1 | h2 | h3
    · have hzy : byteSeqLt z y = true := byteSeqLt_trans z x y hzx h1
      rw [hzy] at hyz
      cases hyz
    · subst h2
      rw [hzx] at hyz
      cases hyz
    · rw [h3] at hxy
      cases hxy

/-- Canonical insertion sort for byte sequences (`sort(#asc)` in `cache_key.zed`). -/
def insertByteSeq (x : ByteSeq) : List ByteSeq → List ByteSeq
  | [] => [x]
  | y :: ys =>
    if byteSeqLe x y then x :: y :: ys
    else y :: insertByteSeq x ys

def sortByteSeqs : List ByteSeq → List ByteSeq
  | [] => []
  | x :: xs => insertByteSeq x (sortByteSeqs xs)

/-- Predicate stating that a list of byte sequences is sorted ascending. -/
inductive SortedByteSeqs : List ByteSeq → Prop where
  | nil : SortedByteSeqs []
  | single (x : ByteSeq) : SortedByteSeqs [x]
  | cons {x y : ByteSeq} {ys : List ByteSeq} :
      byteSeqLe x y = true → SortedByteSeqs (y :: ys) → SortedByteSeqs (x :: y :: ys)

theorem insertByteSeq_sorted (x : ByteSeq) (xs : List ByteSeq)
    (h : SortedByteSeqs xs) : SortedByteSeqs (insertByteSeq x xs) := by
  induction h with
  | nil => exact SortedByteSeqs.single x
  | single y =>
    simp only [insertByteSeq]
    cases hxy : byteSeqLe x y with
    | true =>
      exact SortedByteSeqs.cons hxy (SortedByteSeqs.single y)
    | false =>
      have hyx : byteSeqLe y x = true := by
        rcases byteSeqLe_total x y with h1 | h2
        · rw [h1] at hxy; cases hxy
        · exact h2
      exact SortedByteSeqs.cons hyx (SortedByteSeqs.single x)
  | @cons y z zs hyz htail ih =>
    simp only [insertByteSeq]
    cases hxy : byteSeqLe x y with
    | true =>
      exact SortedByteSeqs.cons hxy (SortedByteSeqs.cons hyz htail)
    | false =>
      have hyx : byteSeqLe y x = true := by
        rcases byteSeqLe_total x y with h1 | h2
        · rw [h1] at hxy; cases hxy
        · exact h2
      simp only [insertByteSeq] at ih ⊢
      cases hxz : byteSeqLe x z with
      | true =>
        simp only [hxz] at ih ⊢
        exact SortedByteSeqs.cons hyx ih
      | false =>
        simp only [hxz] at ih ⊢
        exact SortedByteSeqs.cons hyz ih

theorem sortByteSeqs_sorted (xs : List ByteSeq) : SortedByteSeqs (sortByteSeqs xs) := by
  induction xs with
  | nil => exact SortedByteSeqs.nil
  | cons x xs ih => exact insertByteSeq_sorted x (sortByteSeqs xs) ih

theorem insertByteSeq_of_le (x : ByteSeq) (xs : List ByteSeq)
    (h : SortedByteSeqs (x :: xs)) : insertByteSeq x xs = x :: xs := by
  cases h with
  | single => rfl
  | cons hxy _ => simp [insertByteSeq, hxy]

theorem sortByteSeqs_of_sorted (xs : List ByteSeq) (h : SortedByteSeqs xs) :
    sortByteSeqs xs = xs := by
  induction h with
  | nil => rfl
  | single _ => rfl
  | @cons x y ys hxy htail ih =>
    change insertByteSeq x (sortByteSeqs (y :: ys)) = x :: y :: ys
    rw [ih]
    exact insertByteSeq_of_le x (y :: ys) (SortedByteSeqs.cons hxy htail)

theorem sortByteSeqs_idempotent (xs : List ByteSeq) :
    sortByteSeqs (sortByteSeqs xs) = sortByteSeqs xs :=
  sortByteSeqs_of_sorted (sortByteSeqs xs) (sortByteSeqs_sorted xs)

/-- Length-framed field encoding matching `absorb_field` in `cache_key.zed`. -/
def encodeField (b : ByteSeq) : List Nat :=
  b.length :: (b ++ [fieldSep])

/-- Length-framed list encoding matching `absorb_field_list` in `cache_key.zed`. -/
def encodeFieldList (bs : List ByteSeq) : List Nat :=
  bs.length :: (bs.foldr (fun b acc => encodeField b ++ acc) [listSep])

/-- Helper: if two lists of equal length agree on a prefix after appending, both parts agree. -/
theorem list_append_inj_of_len_eq {α : Type} {a b c d : List α}
    (hlen : a.length = b.length) (heq : a ++ c = b ++ d) : a = b ∧ c = d := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl, heq⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨hxy, htail⟩ := heq
      obtain ⟨hxs, hcd⟩ := ih hlen htail
      exact ⟨by rw [hxy, hxs], hcd⟩

/-- Prefix-free injectivity of length-framed field encoding. -/
theorem encodeField_append_injective (b1 b2 : ByteSeq) (r1 r2 : List Nat)
    (h : encodeField b1 ++ r1 = encodeField b2 ++ r2) :
    b1 = b2 ∧ r1 = r2 := by
  simp only [encodeField, List.cons_append, List.cons.injEq, List.append_assoc] at h
  obtain ⟨hlen, hrest⟩ := h
  obtain ⟨hb, hsep⟩ := list_append_inj_of_len_eq hlen hrest
  simp only [List.nil_append, List.cons.injEq] at hsep
  exact ⟨hb, hsep.2⟩

/-- Helper: foldr of `encodeField` is prefix-free injective when counts match. -/
theorem encodeFieldListBody_append_injective :
    ∀ (xs1 xs2 : List ByteSeq) (r1 r2 : List Nat),
      xs1.length = xs2.length →
      xs1.foldr (fun b acc => encodeField b ++ acc) (listSep :: r1) =
      xs2.foldr (fun b acc => encodeField b ++ acc) (listSep :: r2) →
      xs1 = xs2 ∧ r1 = r2
  | [], [], r1, r2, _, h => by
    simp only [List.foldr_nil, List.cons.injEq] at h
    exact ⟨rfl, h.2⟩
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | x :: xs1, y :: xs2, r1, r2, hlen, h => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.foldr_cons] at h
    obtain ⟨hxy, htail⟩ := encodeField_append_injective x y _ _ h
    obtain ⟨hxs, hr⟩ := encodeFieldListBody_append_injective xs1 xs2 r1 r2 hlen htail
    exact ⟨by rw [hxy, hxs], hr⟩

/-- Prefix-free injectivity of length-framed list encoding. -/
theorem encodeFieldList_append_injective (xs1 xs2 : List ByteSeq) (r1 r2 : List Nat)
    (h : encodeFieldList xs1 ++ r1 = encodeFieldList xs2 ++ r2) :
    xs1 = xs2 ∧ r1 = r2 := by
  simp only [encodeFieldList, List.cons_append, List.cons.injEq] at h
  obtain ⟨hlen, hbody⟩ := h
  have hfold : ∀ (xs : List ByteSeq) (r : List Nat),
      xs.foldr (fun b acc => encodeField b ++ acc) [listSep] ++ r =
      xs.foldr (fun b acc => encodeField b ++ acc) (listSep :: r) := by
    intro xs r
    induction xs with
    | nil => rfl
    | cons a as ih =>
      simp only [List.foldr_cons, List.append_assoc, ih]
  rw [hfold xs1 r1, hfold xs2 r2] at hbody
  exact encodeFieldListBody_append_injective xs1 xs2 r1 r2 hlen hbody

/-- Structured cache key input mirroring `CacheKeyInput` in `cache_key.zed`. -/
structure CacheKeyInput where
  compilerVersion : ByteSeq
  targetTriple : ByteSeq
  optTier : ByteSeq
  flags : List ByteSeq
  sourceHash : ByteSeq
  transitiveExportSigHashes : List ByteSeq
  deriving DecidableEq, Repr

/-- Canonicalize a `CacheKeyInput` by sorting `flags` and `transitiveExportSigHashes`. -/
def canonicalizeInput (inp : CacheKeyInput) : CacheKeyInput :=
  { inp with
    flags := sortByteSeqs inp.flags
    transitiveExportSigHashes := sortByteSeqs inp.transitiveExportSigHashes }

/-- Domain tags mirroring `KEY_DOMAIN`, `EXPORT_SIG_DOMAIN`, `FULL_FP_DOMAIN`. -/
def keyDomain : ByteSeq := [1]
def exportSigDomain : ByteSeq := [2]
def fullFpDomain : ByteSeq := [3]

/-- Domain-separated canonical encoding of a `CacheKeyInput`. -/
def encodeDomainPayload (domain : ByteSeq) (inp : CacheKeyInput) : List Nat :=
  let c := canonicalizeInput inp
  encodeField domain ++
  encodeField c.compilerVersion ++
  encodeField c.targetTriple ++
  encodeField c.optTier ++
  encodeFieldList c.flags ++
  encodeField c.sourceHash ++
  encodeFieldList c.transitiveExportSigHashes

/-- Canonical cache key byte stream (`KEY_DOMAIN`). -/
def encodeCacheKeyInput (inp : CacheKeyInput) : List Nat :=
  encodeDomainPayload keyDomain inp

/-- Cross-domain collision freedom: distinct domain tags can never collide on any inputs. -/
theorem domain_separated_no_collision (d1 d2 : ByteSeq) (a b : CacheKeyInput)
    (hne : d1 ≠ d2) :
    encodeDomainPayload d1 a ≠ encodeDomainPayload d2 b := by
  intro heq
  simp only [encodeDomainPayload, List.append_assoc] at heq
  obtain ⟨hd, _⟩ := encodeField_append_injective d1 d2 _ _ heq
  exact hne hd

/-- Injectivity of `encodeCacheKeyInput` up to canonicalization. -/
theorem encodeCacheKeyInput_injective (a b : CacheKeyInput)
    (h : encodeCacheKeyInput a = encodeCacheKeyInput b) :
    canonicalizeInput a = canonicalizeInput b := by
  simp only [encodeCacheKeyInput, encodeDomainPayload, List.append_assoc] at h
  obtain ⟨_, h1⟩ := encodeField_append_injective keyDomain keyDomain _ _ h
  obtain ⟨hcv, h2⟩ := encodeField_append_injective _ _ _ _ h1
  obtain ⟨htt, h3⟩ := encodeField_append_injective _ _ _ _ h2
  obtain ⟨hot, h4⟩ := encodeField_append_injective _ _ _ _ h3
  obtain ⟨hfl, h5⟩ := encodeFieldList_append_injective _ _ _ _ h4
  obtain ⟨hsh, h6⟩ := encodeField_append_injective _ _ _ _ h5
  have h6' : encodeFieldList (canonicalizeInput a).transitiveExportSigHashes ++ [] =
             encodeFieldList (canonicalizeInput b).transitiveExportSigHashes ++ [] := by
    simpa using h6
  obtain ⟨htx, _⟩ := encodeFieldList_append_injective _ _ _ _ h6'
  cases ca : canonicalizeInput a with
  | mk cv1 tt1 ot1 fl1 sh1 tx1 =>
    cases cb : canonicalizeInput b with
    | mk cv2 tt2 ot2 fl2 sh2 tx2 =>
      rw [ca, cb] at hcv htt hot hfl hsh htx
      simp only at hcv htt hot hfl hsh htx
      subst hcv; subst htt; subst hot; subst hfl; subst hsh; subst htx
      rfl

/-- End-to-end key collision freedom under any injective digest function `H`. -/
theorem cache_key_collision_free {Digest : Type} (H : List Nat → Digest)
    (hInj : ∀ x y, H x = H y → x = y) (a b : CacheKeyInput)
    (hEq : H (encodeCacheKeyInput a) = H (encodeCacheKeyInput b)) :
    canonicalizeInput a = canonicalizeInput b :=
  encodeCacheKeyInput_injective a b (hInj _ _ hEq)

/-- Canonical order-invariance: canonically equivalent inputs produce identical key streams. -/
theorem canonical_equiv_same_encoding (a b : CacheKeyInput)
    (h : canonicalizeInput a = canonicalizeInput b) :
    encodeCacheKeyInput a = encodeCacheKeyInput b := by
  simp only [encodeCacheKeyInput, encodeDomainPayload, h]


/-! =========================================================================
    PART 2: BOUNDED-LRU CACHE INDEX INVARIANTS & DETERMINISTIC EVICTION ORDER
    ========================================================================= -/

/-- A cache entry mirroring `CacheEntry` in `lru_index.zed`. -/
structure CacheEntry where
  key : Nat
  sizeBytes : Nat
  lastUsedTick : Nat
  deriving DecidableEq, Repr

/-- Eviction priority strict total order: older `lastUsedTick` first, lower `key` tiebreak. -/
def victimLt (a b : CacheEntry) : Prop :=
  a.lastUsedTick < b.lastUsedTick ∨ (a.lastUsedTick = b.lastUsedTick ∧ a.key < b.key)

/-- Executable boolean version matching `pick_lru_victim` in `lru_index.zed`. -/
def victimLtBool (a b : CacheEntry) : Bool :=
  (a.lastUsedTick < b.lastUsedTick) || (a.lastUsedTick == b.lastUsedTick && a.key < b.key)

theorem victimLtBool_eq_true_iff (a b : CacheEntry) :
    victimLtBool a b = true ↔ victimLt a b := by
  simp [victimLtBool, victimLt, Bool.or_eq_true, Bool.and_eq_true]

theorem victimLtBool_eq_false_iff (a b : CacheEntry) :
    victimLtBool a b = false ↔ ¬victimLt a b := by
  constructor
  · intro h hlt
    have ht := (victimLtBool_eq_true_iff a b).mpr hlt
    rw [ht] at h; cases h
  · intro hnot
    cases h : victimLtBool a b with
    | false => rfl
    | true => exact False.elim (hnot ((victimLtBool_eq_true_iff a b).mp h))

theorem victimLt_irrefl (a : CacheEntry) : ¬victimLt a a := by
  intro h
  rcases h with h1 | ⟨_, h2⟩
  · exact Nat.lt_irrefl _ h1
  · exact Nat.lt_irrefl _ h2

theorem victimLt_asymm (a b : CacheEntry) (h : victimLt a b) : ¬victimLt b a := by
  intro hba
  rcases h with h1 | ⟨heq1, hk1⟩
  · rcases hba with h2 | ⟨heq2, _⟩
    · exact Nat.lt_asymm h1 h2
    · rw [heq2] at h1; exact Nat.lt_irrefl _ h1
  · rcases hba with h2 | ⟨_, hk2⟩
    · rw [heq1] at h2; exact Nat.lt_irrefl _ h2
    · exact Nat.lt_asymm hk1 hk2

theorem victimLt_trans (a b c : CacheEntry) (hab : victimLt a b) (hbc : victimLt b c) :
    victimLt a c := by
  rcases hab with h1 | ⟨heq1, hk1⟩
  · rcases hbc with h2 | ⟨heq2, _⟩
    · exact Or.inl (Nat.lt_trans h1 h2)
    · exact Or.inl (heq2 ▸ h1)
  · rcases hbc with h2 | ⟨heq2, hk2⟩
    · exact Or.inl (heq1.symm ▸ h2)
    · exact Or.inr ⟨heq1.trans heq2, Nat.lt_trans hk1 hk2⟩

theorem victimLt_trichotomy_of_ne_key (a b : CacheEntry) (hne : a.key ≠ b.key) :
    victimLt a b ∨ victimLt b a := by
  by_cases h1 : a.lastUsedTick < b.lastUsedTick
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : b.lastUsedTick < a.lastUsedTick
    · exact Or.inr (Or.inl h2)
    · have ht : a.lastUsedTick = b.lastUsedTick :=
        Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1)
      by_cases hk : a.key < b.key
      · exact Or.inl (Or.inr ⟨ht, hk⟩)
      · have hk2 : b.key < a.key :=
          Nat.lt_of_le_of_ne (Nat.not_lt.mp hk) (Ne.symm hne)
        exact Or.inr (Or.inr ⟨ht.symm, hk2⟩)

/-- Sum of `sizeBytes` over an entry list. -/
def sumBytes : List CacheEntry → Nat
  | [] => 0
  | e :: es => e.sizeBytes + sumBytes es

/-- Uniqueness of keys in an entry list. -/
def NoDupKeys : List CacheEntry → Prop
  | [] => True
  | e :: es => (∀ x ∈ es, x.key ≠ e.key) ∧ NoDupKeys es

/-- Every entry's `lastUsedTick` is at most `t`. -/
def AllTicksLe (t : Nat) (es : List CacheEntry) : Prop :=
  ∀ e ∈ es, e.lastUsedTick ≤ t

/-- Remove all entries matching `k`. -/
def removeKey (k : Nat) : List CacheEntry → List CacheEntry
  | [] => []
  | e :: es => if e.key == k then removeKey k es else e :: removeKey k es

/-- Find an entry by key. -/
def findKey (k : Nat) : List CacheEntry → Option CacheEntry
  | [] => none
  | e :: es => if e.key == k then some e else findKey k es

theorem mem_removeKey_iff {k : Nat} {e : CacheEntry} {es : List CacheEntry} :
    e ∈ removeKey k es ↔ e ∈ es ∧ e.key ≠ k := by
  induction es with
  | nil => simp [removeKey]
  | cons x xs ih =>
    simp only [removeKey]
    by_cases hxk : x.key = k
    · simp only [hxk, beq_self_eq_true, ↓reduceIte, List.mem_cons]
      rw [ih]
      constructor
      · intro ⟨hm, hne⟩; exact ⟨Or.inr hm, hne⟩
      · intro ⟨hm, hne⟩
        rcases hm with rfl | hm'
        · exact False.elim (hne hxk)
        · exact ⟨hm', hne⟩
    · have hbeq : (x.key == k) = false := beq_false_of_ne hxk
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rw [ih]
      constructor
      · intro h
        rcases h with rfl | ⟨hm, hne⟩
        · exact ⟨Or.inl rfl, hxk⟩
        · exact ⟨Or.inr hm, hne⟩
      · intro ⟨hm, hne⟩
        rcases hm with rfl | hm'
        · exact Or.inl rfl
        · exact Or.inr ⟨hm', hne⟩

theorem noDupKeys_removeKey (k : Nat) (es : List CacheEntry) (h : NoDupKeys es) :
    NoDupKeys (removeKey k es) := by
  induction es with
  | nil => trivial
  | cons x xs ih =>
    rcases h with ⟨hfresh, htail⟩
    simp only [removeKey]
    by_cases hxk : x.key = k
    · simp only [hxk, beq_self_eq_true, ↓reduceIte]
      exact ih htail
    · have hbeq : (x.key == k) = false := beq_false_of_ne hxk
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ih htail⟩
      intro y hy
      exact hfresh y (mem_removeKey_iff.mp hy).1

theorem removeKey_length_lt {e : CacheEntry} {es : List CacheEntry} (hmem : e ∈ es) :
    (removeKey e.key es).length < es.length := by
  induction es with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [removeKey, List.length_cons]
    by_cases hxk : x.key = e.key
    · simp only [hxk, beq_self_eq_true, ↓reduceIte]
      have hle : (removeKey e.key xs).length ≤ xs.length := by
        clear ih hmem hxk x
        induction xs with
        | nil => exact Nat.le_refl 0
        | cons y ys ihy =>
          simp only [removeKey]
          split
          · exact Nat.le_trans ihy (Nat.le_succ _)
          · exact Nat.succ_le_succ ihy
      exact Nat.lt_succ_of_le hle
    · have hbeq : (x.key == e.key) = false := beq_false_of_ne hxk
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact False.elim (hxk rfl)
      · exact Nat.succ_lt_succ (ih htail)

theorem removeKey_of_not_mem (k : Nat) (es : List CacheEntry)
    (h : ∀ x ∈ es, x.key ≠ k) : removeKey k es = es := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    have hxk : x.key ≠ k := h x (List.mem_cons_self ..)
    have hbeq : (x.key == k) = false := beq_false_of_ne hxk
    simp only [removeKey, hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumBytes_removeKey_add (e : CacheEntry) (es : List CacheEntry)
    (hnd : NoDupKeys es) (hmem : e ∈ es) :
    sumBytes (removeKey e.key es) + e.sizeBytes = sumBytes es := by
  induction es with
  | nil => cases hmem
  | cons x xs ih =>
    rcases hnd with ⟨hfresh, htail⟩
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp only [removeKey, beq_self_eq_true, ↓reduceIte, sumBytes]
      rw [removeKey_of_not_mem e.key xs hfresh]
      exact Nat.add_comm _ _
    · have hne : x.key ≠ e.key := Ne.symm (hfresh e hmem')
      have hbeq : (x.key == e.key) = false := beq_false_of_ne hne
      simp only [removeKey, hbeq, Bool.false_eq_true, ↓reduceIte, sumBytes]
      have hsub := ih htail hmem'
      omega

theorem noDupKeys_eq_of_same_key {a b : CacheEntry} {es : List CacheEntry}
    (hnd : NoDupKeys es) (ha : a ∈ es) (hb : b ∈ es) (hk : a.key = b.key) :
    a = b := by
  induction es with
  | nil => cases ha
  | cons x xs ih =>
    rcases hnd with ⟨hfresh, htail⟩
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact False.elim (hfresh b hb' hk.symm)
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact False.elim (hfresh a ha' hk)
      · exact ih htail ha' hb'

theorem findKey_some_mem {k : Nat} {e : CacheEntry} {es : List CacheEntry}
    (h : findKey k es = some e) : e ∈ es ∧ e.key = k := by
  induction es with
  | nil => simp [findKey] at h
  | cons x xs ih =>
    simp only [findKey] at h
    by_cases hxk : x.key = k
    · simp only [hxk, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self .., hxk⟩
    · have hbeq : (x.key == k) = false := beq_false_of_ne hxk
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hm, hk⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, hk⟩

theorem findKey_none_not_mem {k : Nat} {es : List CacheEntry}
    (h : findKey k es = none) : ∀ e ∈ es, e.key ≠ k := by
  induction es with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
    simp only [findKey] at h
    by_cases hxk : x.key = k
    · simp [hxk] at h
    · have hbeq : (x.key == k) = false := beq_false_of_ne hxk
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
      intro e hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact hxk
      · exact ih h e hm'

/-- Deterministic LRU victim selection mirroring `pick_lru_victim` in `lru_index.zed`. -/
def pickLruVictimAux (best : CacheEntry) : List CacheEntry → CacheEntry
  | [] => best
  | e :: es =>
    if victimLtBool e best then pickLruVictimAux e es
    else pickLruVictimAux best es

def pickLruVictim : List CacheEntry → Option CacheEntry
  | [] => none
  | e :: es => some (pickLruVictimAux e es)

theorem pickLruVictimAux_mem (best : CacheEntry) (es : List CacheEntry) :
    pickLruVictimAux best es = best ∨ pickLruVictimAux best es ∈ es := by
  induction es generalizing best with
  | nil => exact Or.inl rfl
  | cons e es ih =>
    simp only [pickLruVictimAux]
    split
    · rcases ih e with h1 | h2
      · exact Or.inr (by rw [h1]; exact List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem _ h2)
    · rcases ih best with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem _ h2)

theorem pickLruVictim_some_mem {es : List CacheEntry} {v : CacheEntry}
    (h : pickLruVictim es = some v) : v ∈ es := by
  cases es with
  | nil => simp [pickLruVictim] at h
  | cons e es =>
    simp only [pickLruVictim, Option.some.injEq] at h
    subst h
    rcases pickLruVictimAux_mem e es with h1 | h2
    · rw [h1]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ h2

theorem pickLruVictimAux_le_best (best : CacheEntry) (es : List CacheEntry) :
    ¬victimLt best (pickLruVictimAux best es) := by
  induction es generalizing best with
  | nil => exact victimLt_irrefl best
  | cons e es ih =>
    simp only [pickLruVictimAux]
    cases h : victimLtBool e best with
    | true =>
      simp only [↓reduceIte]
      have heb : victimLt e best := (victimLtBool_eq_true_iff e best).mp h
      intro hbv
      have hev : victimLt e (pickLruVictimAux e es) := victimLt_trans e best _ heb hbv
      exact ih e hev
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih best

theorem pickLruVictimAux_min (best : CacheEntry) (es : List CacheEntry) :
    ∀ x ∈ es, ¬victimLt x (pickLruVictimAux best es) := by
  induction es generalizing best with
  | nil => intro _ hm; cases hm
  | cons e es ih =>
    intro x hx
    simp only [pickLruVictimAux]
    rcases List.mem_cons.mp hx with rfl | htail
    · cases h : victimLtBool x best with
      | true =>
        simp only [↓reduceIte]
        exact pickLruVictimAux_le_best x es
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnot : ¬victimLt x best := (victimLtBool_eq_false_iff x best).mp h
        intro hxv
        have hbv := pickLruVictimAux_le_best best es
        by_cases hkeq : x.key = best.key
        · by_cases ht : x.lastUsedTick < best.lastUsedTick
          · exact hnot (Or.inl ht)
          · by_cases ht2 : best.lastUsedTick < x.lastUsedTick
            · exact hbv (victimLt_trans best x _ (Or.inl ht2) hxv)
            · have hteq : x.lastUsedTick = best.lastUsedTick :=
                Nat.le_antisymm (Nat.not_lt.mp ht2) (Nat.not_lt.mp ht)
              have hbv' : victimLt best (pickLruVictimAux best es) := by
                rcases hxv with h1 | ⟨h2, h3⟩
                · exact Or.inl (hteq ▸ h1)
                · exact Or.inr ⟨hteq.symm.trans h2, hkeq ▸ h3⟩
              exact hbv hbv'
        · rcases victimLt_trichotomy_of_ne_key x best hkeq with h1 | h2
          · exact hnot h1
          · exact hbv (victimLt_trans best x _ h2 hxv)
    · cases h : victimLtBool e best with
      | true =>
        simp only [↓reduceIte]
        exact ih e x htail
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih best x htail

/-- Under `NoDupKeys`, `pickLruVictim` strictly minimizes `victimLt` over all other entries. -/
theorem pickLruVictim_min {es : List CacheEntry} {v : CacheEntry}
    (hnd : NoDupKeys es) (hp : pickLruVictim es = some v) :
    ∀ e ∈ es, e ≠ v → victimLt v e := by
  cases es with
  | nil => simp [pickLruVictim] at hp
  | cons x xs =>
    simp only [pickLruVictim, Option.some.injEq] at hp
    subst hp
    intro e he hne
    have hnot : ¬victimLt e (pickLruVictimAux x xs) := by
      rcases List.mem_cons.mp he with rfl | htail
      · exact pickLruVictimAux_le_best e xs
      · exact pickLruVictimAux_min x xs e htail
    have hvmem : pickLruVictimAux x xs ∈ x :: xs :=
      pickLruVictim_some_mem (by simp [pickLruVictim])
    have hkne : e.key ≠ (pickLruVictimAux x xs).key := by
      intro hkeq
      exact hne (noDupKeys_eq_of_same_key hnd he hvmem hkeq)
    rcases victimLt_trichotomy_of_ne_key e (pickLruVictimAux x xs) hkne with h1 | h2
    · exact False.elim (hnot h1)
    · exact h2

/-- Determinism & list-order independence: any two deduplicated entry lists with the same
    entries select the exact same LRU victim. -/
theorem pickLruVictim_deterministic_order_independent
    (es1 es2 : List CacheEntry)
    (hnd1 : NoDupKeys es1) (hnd2 : NoDupKeys es2)
    (hequiv : ∀ e, e ∈ es1 ↔ e ∈ es2) :
    pickLruVictim es1 = pickLruVictim es2 := by
  cases h1 : pickLruVictim es1 with
  | none =>
    cases es1 with
    | nil =>
      cases es2 with
      | nil => rfl
      | cons y _ =>
        have : y ∈ ([] : List CacheEntry) := (hequiv y).mpr (List.mem_cons_self ..)
        cases this
    | cons _ _ => simp [pickLruVictim] at h1
  | some v1 =>
    cases h2 : pickLruVictim es2 with
    | none =>
      cases es2 with
      | nil =>
        have hv1 : v1 ∈ es1 := pickLruVictim_some_mem h1
        have : v1 ∈ ([] : List CacheEntry) := (hequiv v1).mp hv1
        cases this
      | cons _ _ => simp [pickLruVictim] at h2
    | some v2 =>
      congr 1
      by_cases heq : v1 = v2
      · exact heq
      · have hv1_in_2 : v1 ∈ es2 := (hequiv v1).mp (pickLruVictim_some_mem h1)
        have hv2_in_1 : v2 ∈ es1 := (hequiv v2).mpr (pickLruVictim_some_mem h2)
        have hlt12 : victimLt v1 v2 := pickLruVictim_min hnd1 h1 v2 hv2_in_1 (Ne.symm heq)
        have hlt21 : victimLt v2 v1 := pickLruVictim_min hnd2 h2 v1 hv1_in_2 heq
        exact False.elim (victimLt_asymm v1 v2 hlt12 hlt21)

/-- Structurally recursive deterministic eviction loop returning `(remaining, evicted_in_order)`.
    Structurally recursive on `fuel` so kernel `decide` reduces it directly. -/
def evictLoopFuel : Nat → Nat → List CacheEntry → List CacheEntry × List CacheEntry
  | 0, _, es => (es, [])
  | fuel + 1, maxBytes, es =>
    if sumBytes es ≤ maxBytes then
      (es, [])
    else
      match pickLruVictim es with
      | none => (es, [])
      | some v =>
        let res := evictLoopFuel fuel maxBytes (removeKey v.key es)
        (res.1, v :: res.2)

/-- Top-level deterministic eviction loop with `fuel := es.length` (always sufficient). -/
def evictLoop (maxBytes : Nat) (es : List CacheEntry) : List CacheEntry × List CacheEntry :=
  evictLoopFuel es.length maxBytes es

theorem evictLoopFuel_sumBytes_le (fuel maxBytes : Nat) (es : List CacheEntry)
    (hlen : es.length ≤ fuel) :
    sumBytes (evictLoopFuel fuel maxBytes es).1 ≤ maxBytes := by
  induction fuel generalizing es with
  | zero =>
    cases es with
    | nil => simp [evictLoopFuel, sumBytes]
    | cons _ _ => simp at hlen
  | succ f ih =>
    simp only [evictLoopFuel]
    split
    · assumption
    · cases hp : pickLruVictim es with
      | none =>
        rename_i hgt
        cases es with
        | nil => simp [sumBytes] at hgt
        | cons _ _ => simp [pickLruVictim] at hp
      | some v =>
        have hlt : (removeKey v.key es).length < es.length :=
          removeKey_length_lt (pickLruVictim_some_mem hp)
        have hle : (removeKey v.key es).length ≤ f := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hlen)
        exact ih (removeKey v.key es) hle

/-- Unconditional byte-bound guarantee of `evictLoop`: `sumBytes remaining ≤ maxBytes`. -/
theorem evictLoop_sumBytes_le (maxBytes : Nat) (es : List CacheEntry) :
    sumBytes (evictLoop maxBytes es).1 ≤ maxBytes :=
  evictLoopFuel_sumBytes_le es.length maxBytes es (Nat.le_refl _)

theorem evictLoopFuel_noDupKeys (fuel maxBytes : Nat) (es : List CacheEntry)
    (hnd : NoDupKeys es) :
    NoDupKeys (evictLoopFuel fuel maxBytes es).1 := by
  induction fuel generalizing es with
  | zero => exact hnd
  | succ f ih =>
    simp only [evictLoopFuel]
    split
    · exact hnd
    · cases pickLruVictim es with
      | none => exact hnd
      | some v => exact ih (removeKey v.key es) (noDupKeys_removeKey v.key es hnd)

theorem evictLoop_noDupKeys (maxBytes : Nat) (es : List CacheEntry) (hnd : NoDupKeys es) :
    NoDupKeys (evictLoop maxBytes es).1 :=
  evictLoopFuel_noDupKeys es.length maxBytes es hnd

theorem evictLoopFuel_subset (fuel maxBytes : Nat) (es : List CacheEntry) :
    ∀ e ∈ (evictLoopFuel fuel maxBytes es).1, e ∈ es := by
  induction fuel generalizing es with
  | zero => intro e hm; exact hm
  | succ f ih =>
    simp only [evictLoopFuel]
    split
    · intro e hm; exact hm
    · cases pickLruVictim es with
      | none => intro e hm; exact hm
      | some v =>
        intro e hm
        have hm' : e ∈ removeKey v.key es := ih (removeKey v.key es) e hm
        exact (mem_removeKey_iff.mp hm').1

theorem evictLoop_subset (maxBytes : Nat) (es : List CacheEntry) :
    ∀ e ∈ (evictLoop maxBytes es).1, e ∈ es :=
  evictLoopFuel_subset es.length maxBytes es

theorem evictLoopFuel_evicted_subset (fuel maxBytes : Nat) (es : List CacheEntry) :
    ∀ e ∈ (evictLoopFuel fuel maxBytes es).2, e ∈ es := by
  induction fuel generalizing es with
  | zero => intro _ hm; cases hm
  | succ f ih =>
    simp only [evictLoopFuel]
    split
    · intro _ hm; cases hm
    · cases hp : pickLruVictim es with
      | none => intro _ hm; cases hm
      | some v =>
        intro e hm
        rcases List.mem_cons.mp hm with rfl | htail
        · exact pickLruVictim_some_mem hp
        · have hm' : e ∈ removeKey v.key es := ih (removeKey v.key es) e htail
          exact (mem_removeKey_iff.mp hm').1

theorem evictLoopFuel_byte_conservation (fuel maxBytes : Nat) (es : List CacheEntry)
    (hnd : NoDupKeys es) :
    sumBytes (evictLoopFuel fuel maxBytes es).1 + sumBytes (evictLoopFuel fuel maxBytes es).2 =
    sumBytes es := by
  induction fuel generalizing es with
  | zero => simp [evictLoopFuel, sumBytes]
  | succ f ih =>
    simp only [evictLoopFuel]
    split
    · simp [sumBytes]
    · cases hp : pickLruVictim es with
      | none => simp [sumBytes]
      | some v =>
        have hrec := ih (removeKey v.key es) (noDupKeys_removeKey v.key es hnd)
        have hrm := sumBytes_removeKey_add v es hnd (pickLruVictim_some_mem hp)
        simp only [sumBytes]
        omega

/-- Exact byte conservation: surviving bytes + evicted bytes = initial bytes. -/
theorem evictLoop_byte_conservation (maxBytes : Nat) (es : List CacheEntry) (hnd : NoDupKeys es) :
    sumBytes (evictLoop maxBytes es).1 + sumBytes (evictLoop maxBytes es).2 = sumBytes es :=
  evictLoopFuel_byte_conservation es.length maxBytes es hnd

/-- Strictly increasing predicate for `victimLt`. -/
inductive StrictlyIncreasingVictims : List CacheEntry → Prop where
  | nil : StrictlyIncreasingVictims []
  | single (x : CacheEntry) : StrictlyIncreasingVictims [x]
  | cons {x y : CacheEntry} {ys : List CacheEntry} :
      victimLt x y → StrictlyIncreasingVictims (y :: ys) → StrictlyIncreasingVictims (x :: y :: ys)

theorem evictLoopFuel_strictly_increasing_victims (fuel maxBytes : Nat) (es : List CacheEntry)
    (hnd : NoDupKeys es) :
    StrictlyIncreasingVictims (evictLoopFuel fuel maxBytes es).2 := by
  induction fuel generalizing es with
  | zero => exact StrictlyIncreasingVictims.nil
  | succ f ih =>
    simp only [evictLoopFuel]
    split
    · exact StrictlyIncreasingVictims.nil
    · cases hp : pickLruVictim es with
      | none => exact StrictlyIncreasingVictims.nil
      | some v =>
        have hrec := ih (removeKey v.key es) (noDupKeys_removeKey v.key es hnd)
        simp only
        cases hevs : (evictLoopFuel f maxBytes (removeKey v.key es)).2 with
        | nil =>
          exact StrictlyIncreasingVictims.single v
        | cons w ws =>
          rw [hevs] at hrec
          have hw_in_rest : w ∈ removeKey v.key es :=
            evictLoopFuel_evicted_subset f maxBytes (removeKey v.key es) w
              (by rw [hevs]; exact List.mem_cons_self ..)
          obtain ⟨hw_in_es, hw_ne_key⟩ := mem_removeKey_iff.mp hw_in_rest
          have hw_ne_v : w ≠ v := fun h => hw_ne_key (h ▸ rfl)
          have hlt : victimLt v w := pickLruVictim_min hnd hp w hw_in_es hw_ne_v
          exact StrictlyIncreasingVictims.cons hlt hrec

/-- Every victim evicted by `evictLoop` is strictly ordered in `victimLt` (deterministic order). -/
theorem evictLoop_strictly_increasing_victims (maxBytes : Nat) (es : List CacheEntry)
    (hnd : NoDupKeys es) :
    StrictlyIncreasingVictims (evictLoop maxBytes es).2 :=
  evictLoopFuel_strictly_increasing_victims es.length maxBytes es hnd

theorem evictLoop_noop_of_le (maxBytes : Nat) (es : List CacheEntry)
    (hle : sumBytes es ≤ maxBytes) :
    evictLoop maxBytes es = (es, []) := by
  cases es with
  | nil => rfl
  | cons _ _ => simp [evictLoop, evictLoopFuel, hle]

theorem sumBytes_eq_of_singleton_mem (m : CacheEntry) (es : List CacheEntry)
    (hnd : NoDupKeys es) (hm : m ∈ es) (honly : ∀ e ∈ es, e = m) :
    sumBytes es = m.sizeBytes := by
  cases es with
  | nil => cases hm
  | cons x xs =>
    have hxm : x = m := honly x (List.mem_cons_self ..)
    subst hxm
    rcases hnd with ⟨hfresh, _⟩
    cases xs with
    | nil => simp [sumBytes]
    | cons y ys =>
      have hym : y = x := honly y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact False.elim (hfresh y (List.mem_cons_self ..) (hym ▸ rfl))

theorem evictLoopFuel_mru_survives (fuel maxBytes : Nat) (es : List CacheEntry) (m : CacheEntry)
    (hnd : NoDupKeys es) (hm : m ∈ es) (hfit : m.sizeBytes ≤ maxBytes)
    (hmru : ∀ e ∈ es, e ≠ m → victimLt e m) :
    m ∈ (evictLoopFuel fuel maxBytes es).1 := by
  induction fuel generalizing es with
  | zero => exact hm
  | succ f ih =>
    simp only [evictLoopFuel]
    split
    · exact hm
    · cases hp : pickLruVictim es with
      | none => exact hm
      | some v =>
        rename_i hgt
        have hv_ne_m : v ≠ m := by
          intro hvm
          subst hvm
          by_cases honly : ∀ e ∈ es, e = v
          · have hsum := sumBytes_eq_of_singleton_mem v es hnd hm honly
            omega
          · have hex : ∃ e ∈ es, e ≠ v := by
              clear hgt hp hfit hmru hnd hm ih f
              induction es with
              | nil => exact False.elim (honly (fun _ h => by cases h))
              | cons x xs ihx =>
                by_cases hxv : x = v
                · have hnotxs : ¬(∀ e ∈ xs, e = v) := by
                    intro hxs
                    apply honly
                    intro e he
                    rcases List.mem_cons.mp he with rfl | ht
                    · exact hxv
                    · exact hxs e ht
                  obtain ⟨e, he, hne⟩ := ihx hnotxs
                  exact ⟨e, List.mem_cons_of_mem _ he, hne⟩
                · exact ⟨x, List.mem_cons_self .., hxv⟩
            obtain ⟨e, he, hne⟩ := hex
            have h1 : victimLt v e := pickLruVictim_min hnd hp e he hne
            have h2 : victimLt e v := hmru e he hne
            exact victimLt_asymm v e h1 h2
        have hm_ne_vkey : m.key ≠ v.key := by
          intro hkeq
          exact hv_ne_m (noDupKeys_eq_of_same_key hnd (pickLruVictim_some_mem hp) hm hkeq.symm)
        have hm_rest : m ∈ removeKey v.key es := mem_removeKey_iff.mpr ⟨hm, hm_ne_vkey⟩
        have hmru_rest : ∀ e ∈ removeKey v.key es, e ≠ m → victimLt e m :=
          fun e he hne => hmru e (mem_removeKey_iff.mp he).1 hne
        exact ih (removeKey v.key es) (noDupKeys_removeKey v.key es hnd) hm_rest hmru_rest

/-- MRU survival: if `m` fits in `maxBytes` and is strictly newer than all other entries,
    `evictLoop` never evicts `m`. -/
theorem evictLoop_mru_survives (maxBytes : Nat) (es : List CacheEntry) (m : CacheEntry)
    (hnd : NoDupKeys es) (hm : m ∈ es) (hfit : m.sizeBytes ≤ maxBytes)
    (hmru : ∀ e ∈ es, e ≠ m → victimLt e m) :
    m ∈ (evictLoop maxBytes es).1 :=
  evictLoopFuel_mru_survives es.length maxBytes es m hnd hm hfit hmru

/-- Full bounded-LRU index state mirroring `LruIndex` in `lru_index.zed`. -/
structure LruIndex where
  maxBytes : Nat
  tick : Nat
  totalBytes : Nat
  entries : List CacheEntry
  hits : Nat
  misses : Nat
  evictions : Nat
  evictedBytes : Nat
  corruptInvalidations : Nat
  deriving DecidableEq, Repr

/-- Core soundness invariant for `LruIndex`. -/
structure LruInv (idx : LruIndex) : Prop where
  totalBytes_eq : idx.totalBytes = sumBytes idx.entries
  bounded : idx.totalBytes ≤ idx.maxBytes
  noDupKeys : NoDupKeys idx.entries
  ticksLe : AllTicksLe idx.tick idx.entries

/-- Constructor `lru_new`. -/
def lruNew (maxBytes : Nat) : LruIndex :=
  { maxBytes := maxBytes
    tick := 0
    totalBytes := 0
    entries := []
    hits := 0
    misses := 0
    evictions := 0
    evictedBytes := 0
    corruptInvalidations := 0 }

theorem lruNew_inv (maxBytes : Nat) : LruInv (lruNew maxBytes) :=
  { totalBytes_eq := rfl
    bounded := Nat.zero_le maxBytes
    noDupKeys := trivial
    ticksLe := fun _ hm => by cases hm }

/-- Refresh the `lastUsedTick` of key `k` to `newTick`. -/
def refreshKey (k newTick : Nat) : List CacheEntry → List CacheEntry
  | [] => []
  | e :: es =>
    if e.key == k then { e with lastUsedTick := newTick } :: refreshKey k newTick es
    else e :: refreshKey k newTick es

theorem sumBytes_refreshKey (k newTick : Nat) (es : List CacheEntry) :
    sumBytes (refreshKey k newTick es) = sumBytes es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [refreshKey]
    split <;> simp [sumBytes, ih]

theorem mem_refreshKey_key (k newTick : Nat) (es : List CacheEntry) {x : CacheEntry}
    (hx : x ∈ refreshKey k newTick es) :
    ∃ y ∈ es, y.key = x.key ∧ (x = y ∨ (y.key = k ∧ x = { y with lastUsedTick := newTick })) := by
  induction es with
  | nil => simp [refreshKey] at hx
  | cons e es ih =>
    simp only [refreshKey] at hx
    by_cases hek : e.key = k
    · simp only [hek, beq_self_eq_true, ↓reduceIte, List.mem_cons] at hx
      rcases hx with hx0 | htail
      · exact ⟨e, List.mem_cons_self .., by rw [hx0]; exact hek, Or.inr ⟨hek, by rw [hx0, hek]⟩⟩
      · obtain ⟨y, hy, hky, hcase⟩ := ih htail
        exact ⟨y, List.mem_cons_of_mem _ hy, hky, hcase⟩
    · have hbeq : (e.key == k) = false := beq_false_of_ne hek
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hx
      rcases hx with hx0 | htail
      · exact ⟨e, List.mem_cons_self .., by rw [hx0], Or.inl hx0⟩
      · obtain ⟨y, hy, hky, hcase⟩ := ih htail
        exact ⟨y, List.mem_cons_of_mem _ hy, hky, hcase⟩

theorem noDupKeys_refreshKey (k newTick : Nat) (es : List CacheEntry) (hnd : NoDupKeys es) :
    NoDupKeys (refreshKey k newTick es) := by
  induction es with
  | nil => trivial
  | cons e es ih =>
    rcases hnd with ⟨hfresh, htail⟩
    simp only [refreshKey]
    split
    · refine ⟨?_, ih htail⟩
      intro x hx
      obtain ⟨y, hy, hky, _⟩ := mem_refreshKey_key k newTick es hx
      exact hky ▸ hfresh y hy
    · refine ⟨?_, ih htail⟩
      intro x hx
      obtain ⟨y, hy, hky, _⟩ := mem_refreshKey_key k newTick es hx
      exact hky ▸ hfresh y hy

/-- `lru_lookup` mirroring `lru_index.zed`. -/
def lruLookup (idx : LruIndex) (k : Nat) : LruIndex × Option CacheEntry :=
  match findKey k idx.entries with
  | none => ({ idx with misses := idx.misses + 1 }, none)
  | some e =>
    let nextTick := idx.tick + 1
    let updated := { e with lastUsedTick := nextTick }
    ({ idx with
       tick := nextTick
       entries := refreshKey k nextTick idx.entries
       hits := idx.hits + 1 }, some updated)

theorem lruLookup_preserves_inv (idx : LruIndex) (k : Nat) (h : LruInv idx) :
    LruInv (lruLookup idx k).1 := by
  simp only [lruLookup]
  cases hf : findKey k idx.entries with
  | none =>
    exact { totalBytes_eq := h.totalBytes_eq
            bounded := h.bounded
            noDupKeys := h.noDupKeys
            ticksLe := h.ticksLe }
  | some e =>
    refine { totalBytes_eq := ?_
             bounded := h.bounded
             noDupKeys := noDupKeys_refreshKey k (idx.tick + 1) idx.entries h.noDupKeys
             ticksLe := ?_ }
    · rw [sumBytes_refreshKey]; exact h.totalBytes_eq
    · intro x hx
      obtain ⟨y, hy, _, hcase⟩ := mem_refreshKey_key k (idx.tick + 1) idx.entries hx
      rcases hcase with hxy | ⟨_, hxy⟩
      · rw [hxy]; exact Nat.le_succ_of_le (h.ticksLe y hy)
      · rw [hxy]; exact Nat.le_refl _

/-- On a hit, the refreshed entry is strictly newer (`lastUsedTick`) than every other entry. -/
theorem lruLookup_hit_is_strictly_mru (idx : LruIndex) (k : Nat) (e : CacheEntry)
    (h : LruInv idx) (hhit : (lruLookup idx k).2 = some e) :
    ∀ x ∈ (lruLookup idx k).1.entries, x.key ≠ e.key → x.lastUsedTick < e.lastUsedTick := by
  simp only [lruLookup] at hhit ⊢
  cases hf : findKey k idx.entries with
  | none => simp [hf] at hhit
  | some orig =>
    simp only [hf, Option.some.injEq] at hhit ⊢
    subst hhit
    intro x hx hne
    obtain ⟨_, hok⟩ := findKey_some_mem hf
    obtain ⟨y, hy, hky, hcase⟩ := mem_refreshKey_key k (idx.tick + 1) idx.entries hx
    rcases hcase with hxy | ⟨hyk, hxy⟩
    · rw [hxy]; exact Nat.lt_succ_of_le (h.ticksLe y hy)
    · exact False.elim (hne (by rw [hxy, hyk, hok]))

/-- Insert outcome matching `lru_index.zed` error tags. -/
inductive InsertStatus where
  | ok
  | oversizedEntry
  | invalidSize
  deriving DecidableEq, Repr

/-- `lru_insert` (unsigned `sizeBytes : Nat`) mirroring `lru_index.zed`. -/
def lruInsert (idx : LruIndex) (k sizeBytes : Nat) : LruIndex × InsertStatus × List CacheEntry :=
  if sizeBytes > idx.maxBytes then
    (idx, InsertStatus.oversizedEntry, [])
  else
    let nextTick := idx.tick + 1
    let withoutOld := removeKey k idx.entries
    let newEntry : CacheEntry := { key := k, sizeBytes := sizeBytes, lastUsedTick := nextTick }
    let withNew := newEntry :: withoutOld
    let res := evictLoop idx.maxBytes withNew
    ({ idx with
       tick := nextTick
       totalBytes := sumBytes res.1
       entries := res.1
       evictions := idx.evictions + res.2.length
       evictedBytes := idx.evictedBytes + sumBytes res.2 },
     InsertStatus.ok, res.2)

/-- Signed `sizeBytes : Int` wrapper rejecting negative sizes (`#invalidSize`). -/
def lruInsertSigned (idx : LruIndex) (k : Nat) (sizeBytes : Int) :
    LruIndex × InsertStatus × List CacheEntry :=
  if sizeBytes < 0 then
    (idx, InsertStatus.invalidSize, [])
  else
    lruInsert idx k sizeBytes.toNat

theorem lruInsert_preserves_inv (idx : LruIndex) (k sizeBytes : Nat) (h : LruInv idx) :
    LruInv (lruInsert idx k sizeBytes).1 := by
  simp only [lruInsert]
  split
  · exact h
  · have hnd_new : NoDupKeys ({ key := k, sizeBytes := sizeBytes, lastUsedTick := idx.tick + 1 } :: removeKey k idx.entries) := by
      refine ⟨?_, noDupKeys_removeKey k idx.entries h.noDupKeys⟩
      intro x hx
      exact (mem_removeKey_iff.mp hx).2
    refine { totalBytes_eq := rfl
             bounded := evictLoop_sumBytes_le idx.maxBytes _
             noDupKeys := evictLoop_noDupKeys idx.maxBytes _ hnd_new
             ticksLe := ?_ }
    intro x hx
    have hm := evictLoop_subset idx.maxBytes _ x hx
    rcases List.mem_cons.mp hm with rfl | hrest
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (h.ticksLe x (mem_removeKey_iff.mp hrest).1)

theorem lruInsert_total_bytes_le_max (idx : LruIndex) (k sizeBytes : Nat) (h : LruInv idx) :
    (lruInsert idx k sizeBytes).1.totalBytes ≤ (lruInsert idx k sizeBytes).1.maxBytes :=
  (lruInsert_preserves_inv idx k sizeBytes h).bounded

theorem lruInsertSigned_preserves_inv (idx : LruIndex) (k : Nat) (sizeBytes : Int) (h : LruInv idx) :
    LruInv (lruInsertSigned idx k sizeBytes).1 := by
  simp only [lruInsertSigned]
  split
  · exact h
  · exact lruInsert_preserves_inv idx k sizeBytes.toNat h

theorem lruInsert_oversized_noop (idx : LruIndex) (k sizeBytes : Nat)
    (hgt : sizeBytes > idx.maxBytes) :
    lruInsert idx k sizeBytes = (idx, InsertStatus.oversizedEntry, []) := by
  simp [lruInsert, hgt]

/-- Newly inserted entry (that fits in `maxBytes`) always survives eviction. -/
theorem lruInsert_newly_inserted_survives (idx : LruIndex) (k sizeBytes : Nat)
    (h : LruInv idx) (hfit : sizeBytes ≤ idx.maxBytes) :
    { key := k, sizeBytes := sizeBytes, lastUsedTick := idx.tick + 1 } ∈
      (lruInsert idx k sizeBytes).1.entries := by
  have hnotgt : ¬(sizeBytes > idx.maxBytes) := Nat.not_lt.mpr hfit
  simp only [lruInsert, hnotgt, ↓reduceIte]
  let m : CacheEntry := { key := k, sizeBytes := sizeBytes, lastUsedTick := idx.tick + 1 }
  let es := m :: removeKey k idx.entries
  have hnd : NoDupKeys es :=
    ⟨fun x hx => (mem_removeKey_iff.mp hx).2, noDupKeys_removeKey k idx.entries h.noDupKeys⟩
  have hmru : ∀ e ∈ es, e ≠ m → victimLt e m := by
    intro e he hne
    rcases List.mem_cons.mp he with rfl | hrest
    · exact False.elim (hne rfl)
    · exact Or.inl (Nat.lt_succ_of_le (h.ticksLe e (mem_removeKey_iff.mp hrest).1))
  exact evictLoop_mru_survives idx.maxBytes es m hnd (List.mem_cons_self ..) hfit hmru

/-- `lru_invalidate_corrupt` mirroring `lru_index.zed`. -/
def lruInvalidateCorrupt (idx : LruIndex) (k : Nat) : LruIndex :=
  match findKey k idx.entries with
  | none => idx
  | some _ =>
    let rest := removeKey k idx.entries
    { idx with
      totalBytes := sumBytes rest
      entries := rest
      corruptInvalidations := idx.corruptInvalidations + 1 }

theorem lruInvalidateCorrupt_preserves_inv (idx : LruIndex) (k : Nat) (h : LruInv idx) :
    LruInv (lruInvalidateCorrupt idx k) := by
  simp only [lruInvalidateCorrupt]
  cases hf : findKey k idx.entries with
  | none => exact h
  | some e =>
    obtain ⟨hemem, hek⟩ := findKey_some_mem hf
    have hsum := sumBytes_removeKey_add e idx.entries h.noDupKeys hemem
    rw [hek] at hsum
    have hle : sumBytes (removeKey k idx.entries) ≤ idx.maxBytes := by
      have htot := h.totalBytes_eq
      have hbnd := h.bounded
      omega
    exact { totalBytes_eq := rfl
            bounded := hle
            noDupKeys := noDupKeys_removeKey k idx.entries h.noDupKeys
            ticksLe := fun x hx => h.ticksLe x (mem_removeKey_iff.mp hx).1 }

theorem lruInvalidateCorrupt_removes_key (idx : LruIndex) (k : Nat) :
    ∀ e ∈ (lruInvalidateCorrupt idx k).entries, e.key ≠ k := by
  simp only [lruInvalidateCorrupt]
  cases hf : findKey k idx.entries with
  | none => exact findKey_none_not_mem hf
  | some _ =>
    intro e he
    exact (mem_removeKey_iff.mp he).2

/-- Cache operations for arbitrary multi-step trace verification. -/
inductive CacheOp where
  | lookup (key : Nat)
  | insert (key : Nat) (sizeBytes : Int)
  | invalidateCorrupt (key : Nat)
  deriving DecidableEq, Repr

def applyOp (idx : LruIndex) : CacheOp → LruIndex
  | CacheOp.lookup k => (lruLookup idx k).1
  | CacheOp.insert k sz => (lruInsertSigned idx k sz).1
  | CacheOp.invalidateCorrupt k => lruInvalidateCorrupt idx k

def applyTrace (idx : LruIndex) : List CacheOp → LruIndex
  | [] => idx
  | op :: ops => applyTrace (applyOp idx op) ops

theorem applyOp_preserves_inv (idx : LruIndex) (op : CacheOp) (h : LruInv idx) :
    LruInv (applyOp idx op) := by
  cases op with
  | lookup k => exact lruLookup_preserves_inv idx k h
  | insert k sz => exact lruInsertSigned_preserves_inv idx k sz h
  | invalidateCorrupt k => exact lruInvalidateCorrupt_preserves_inv idx k h

/-- Multi-step soundness: any finite trace of operations preserves `LruInv`. -/
theorem applyTrace_preserves_inv (idx : LruIndex) (ops : List CacheOp) (h : LruInv idx) :
    LruInv (applyTrace idx ops) := by
  induction ops generalizing idx with
  | nil => exact h
  | cons op ops ih => exact ih (applyOp idx op) (applyOp_preserves_inv idx op h)

/-- Corollary: starting from an empty cache of capacity `maxBytes`, every reachable state
    satisfies `totalBytes ≤ maxBytes`. -/
theorem applyTrace_from_empty_bounded (maxBytes : Nat) (ops : List CacheOp) :
    (applyTrace (lruNew maxBytes) ops).totalBytes ≤ maxBytes := by
  have hinv := applyTrace_preserves_inv (lruNew maxBytes) ops (lruNew_inv maxBytes)
  have hmax : ∀ (i : LruIndex) (os : List CacheOp), (applyTrace i os).maxBytes = i.maxBytes := by
    intro i os
    induction os generalizing i with
    | nil => rfl
    | cons o os ih =>
      simp only [applyTrace]
      rw [ih]
      cases o with
      | lookup k =>
        simp only [applyOp, lruLookup]
        cases findKey k i.entries <;> rfl
      | insert k sz =>
        simp only [applyOp, lruInsertSigned]
        split
        · rfl
        · simp only [lruInsert]; split <;> rfl
      | invalidateCorrupt k =>
        simp only [applyOp, lruInvalidateCorrupt]
        cases findKey k i.entries <;> rfl
  have hmb := hmax (lruNew maxBytes) ops
  have hb := hinv.bounded
  rw [hmb] at hb
  exact hb


/-! =========================================================================
    PART 3: CONCRETE EXECUTABLE WITNESSES (`decide` / `rfl`)
    ========================================================================= -/

/-- Witness 1: Tie-breaking on equal `lastUsedTick` deterministically evicts the lower key
    regardless of entry list order. -/
theorem witness_tiebreak_eviction_order_independent :
    let eA : CacheEntry := { key := 10, sizeBytes := 60, lastUsedTick := 5 }
    let eB : CacheEntry := { key := 20, sizeBytes := 60, lastUsedTick := 5 }
    (evictLoop 80 [eA, eB]).2 = [eA] ∧
    (evictLoop 80 [eB, eA]).2 = [eA] ∧
    (evictLoop 80 [eA, eB]).1 = [eB] ∧
    (evictLoop 80 [eB, eA]).1 = [eB] := by
  decide

/-- Witness 2: Lookup refresh promotes key 1 to MRU so key 2 is evicted on insertion of key 3. -/
theorem witness_lookup_promotes_mru :
    let s0 := lruNew 100
    let s1 := (lruInsert s0 1 40).1
    let s2 := (lruInsert s1 2 40).1
    let s3 := (lruLookup s2 1).1
    let res := lruInsert s3 3 50
    res.1.totalBytes = 90 ∧
    res.1.totalBytes ≤ res.1.maxBytes ∧
    res.2.2.map (·.key) = [2] ∧
    (findKey 1 res.1.entries).isSome = true ∧
    (findKey 3 res.1.entries).isSome = true ∧
    (findKey 2 res.1.entries).isNone = true := by
  decide

/-- Witness 3: Replacing an existing key updates its bytes without double-counting. -/
theorem witness_replace_existing_key :
    let s0 := lruNew 100
    let s1 := (lruInsert s0 7 60).1
    let s2 := (lruInsert s1 8 30).1
    let res := lruInsert s2 7 70
    res.1.totalBytes = 100 ∧
    res.2.2 = [] ∧
    res.1.entries.length = 2 := by
  decide

/-- Witness 4: Oversized and negative-size inserts are rejected as strict no-ops. -/
theorem witness_oversized_and_negative_noop :
    let s0 := (lruInsert (lruNew 100) 1 50).1
    let rOver := lruInsertSigned s0 2 101
    let rNeg := lruInsertSigned s0 3 (-5)
    rOver.1 = s0 ∧ rOver.2.1 = InsertStatus.oversizedEntry ∧
    rNeg.1 = s0 ∧ rNeg.2.1 = InsertStatus.invalidSize := by
  decide

/-- Witness 5: Canonical flag & dependency sorting produces identical encoded key streams. -/
theorem witness_canonical_key_order_invariant :
    let a : CacheKeyInput :=
      { compilerVersion := [1, 0]
        targetTriple := [88, 54, 52]
        optTier := [79, 51]
        flags := [[45, 79, 51], [45, 103]]
        sourceHash := [9, 9]
        transitiveExportSigHashes := [[20, 1], [10, 2]] }
    let b : CacheKeyInput :=
      { compilerVersion := [1, 0]
        targetTriple := [88, 54, 52]
        optTier := [79, 51]
        flags := [[45, 103], [45, 79, 51]]
        sourceHash := [9, 9]
        transitiveExportSigHashes := [[10, 2], [20, 1]] }
    encodeCacheKeyInput a = encodeCacheKeyInput b := by
  decide

/-- Witness 6: Corrupt invalidation removes the target entry, decrements bytes, and bumps counter. -/
theorem witness_corrupt_invalidation :
    let s0 := lruNew 100
    let s1 := (lruInsert s0 1 40).1
    let s2 := (lruInsert s1 2 35).1
    let s3 := lruInvalidateCorrupt s2 1
    s3.totalBytes = 35 ∧
    s3.corruptInvalidations = 1 ∧
    (findKey 1 s3.entries).isNone = true ∧
    (findKey 2 s3.entries).isSome = true := by
  decide


/-! =========================================================================
    PART 4: NEGATIVE COUNTEREXAMPLE THEOREMS (`decide`)
    ========================================================================= -/

/-- Counterexample 1: Naive unframed concatenation (`a ++ b`) collides across field boundaries,
    whereas length-framed `encodeField` separates them cleanly. -/
def naiveConcat2 (a b : ByteSeq) : List Nat := a ++ b

theorem counterexample_unframed_concat_collides :
    let a1 : ByteSeq := [1, 2]
    let b1 : ByteSeq := [3]
    let a2 : ByteSeq := [1]
    let b2 : ByteSeq := [2, 3]
    naiveConcat2 a1 b1 = naiveConcat2 a2 b2 ∧
    (a1 ≠ a2 ∨ b1 ≠ b2) ∧
    encodeField a1 ++ encodeField b1 ≠ encodeField a2 ++ encodeField b2 := by
  decide

/-- Counterexample 2: Without domain separation, two different artifact domains with identical
    payloads produce identical byte streams; with `encodeDomainPayload`, they are disjoint. -/
theorem counterexample_missing_domain_sep_collides :
    let inp : CacheKeyInput :=
      { compilerVersion := [1]
        targetTriple := [2]
        optTier := [3]
        flags := []
        sourceHash := [4]
        transitiveExportSigHashes := [] }
    encodeDomainPayload keyDomain inp ≠ encodeDomainPayload exportSigDomain inp ∧
    encodeDomainPayload keyDomain inp ≠ encodeDomainPayload fullFpDomain inp ∧
    encodeDomainPayload exportSigDomain inp ≠ encodeDomainPayload fullFpDomain inp := by
  decide

/-- Counterexample 3: Omitting canonical flag sorting causes semantically identical flag sets
    to encode to different cache keys (spurious cache miss). -/
def encodeFlagsUnsorted (fs : List ByteSeq) : List Nat := encodeFieldList fs

theorem counterexample_unsorted_flags_drift :
    let f1 : List ByteSeq := [[45, 103], [45, 79]]
    let f2 : List ByteSeq := [[45, 79], [45, 103]]
    encodeFlagsUnsorted f1 ≠ encodeFlagsUnsorted f2 ∧
    encodeFieldList (sortByteSeqs f1) = encodeFieldList (sortByteSeqs f2) := by
  decide

/-- Counterexample 4: A broken victim selector that ignores key tie-breaking (`lastUsedTick <` only)
    is non-deterministic across entry list permutations. -/
def brokenPickVictimAux (best : CacheEntry) : List CacheEntry → CacheEntry
  | [] => best
  | e :: es =>
    if e.lastUsedTick < best.lastUsedTick then brokenPickVictimAux e es
    else brokenPickVictimAux best es

def brokenPickVictim : List CacheEntry → Option CacheEntry
  | [] => none
  | e :: es => some (brokenPickVictimAux e es)

theorem counterexample_broken_tiebreak_nondeterministic :
    let eA : CacheEntry := { key := 10, sizeBytes := 50, lastUsedTick := 3 }
    let eB : CacheEntry := { key := 20, sizeBytes := 50, lastUsedTick := 3 }
    brokenPickVictim [eA, eB] ≠ brokenPickVictim [eB, eA] ∧
    pickLruVictim [eA, eB] = pickLruVictim [eB, eA] := by
  decide

/-- Counterexample 5: A broken insert that omits the `sizeBytes > maxBytes` guard violates
    `totalBytes ≤ maxBytes`. -/
def brokenInsertNoGuard (idx : LruIndex) (k sizeBytes : Nat) : LruIndex :=
  let nextTick := idx.tick + 1
  let newEntry : CacheEntry := { key := k, sizeBytes := sizeBytes, lastUsedTick := nextTick }
  let withNew := newEntry :: removeKey k idx.entries
  { idx with
    tick := nextTick
    totalBytes := sumBytes withNew
    entries := withNew }

theorem counterexample_unguarded_oversized_overflows :
    let s0 := (lruInsert (lruNew 100) 1 40).1
    let bad := brokenInsertNoGuard s0 2 120
    let good := (lruInsert s0 2 120).1
    bad.totalBytes > bad.maxBytes ∧
    good.totalBytes ≤ good.maxBytes := by
  decide

/-- Counterexample 6: A broken key replacement that forgets to subtract/remove the prior entry
    double-counts bytes and creates duplicate keys. -/
def brokenInsertNoDedup (idx : LruIndex) (k sizeBytes : Nat) : LruIndex :=
  let nextTick := idx.tick + 1
  let newEntry : CacheEntry := { key := k, sizeBytes := sizeBytes, lastUsedTick := nextTick }
  let withNew := newEntry :: idx.entries
  { idx with
    tick := nextTick
    totalBytes := sumBytes withNew
    entries := withNew }

theorem counterexample_nondedup_replace_corrupts_bytes :
    let s0 := (lruInsert (lruNew 100) 7 60).1
    let bad := brokenInsertNoDedup s0 7 60
    let good := (lruInsert s0 7 60).1
    bad.totalBytes = 120 ∧ bad.totalBytes > bad.maxBytes ∧
    good.totalBytes = 60 ∧ good.totalBytes ≤ good.maxBytes := by
  decide

end GlobalCacheBoundedLruDeterministicSound
