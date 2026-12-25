/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Bounded-Memory LRU Eviction & `textDocument/didClose` Coherence for `McpLspBridge`
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/McpLruDidCloseBoundedSound.lean
  Mirrors:
    - zed/selfhost/zedc/mcp_lsp_bridge.zed
    - zed/selfhost/zedc/mcp_lsp_bridge_rpc.zed

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Association-List Map Primitives (`lookupKey`, `hasKey`, `eraseKey`,
             `setKeyEnd`, `NoDupKeys`), Bijection Cardinality, & Bounded-Domain Lemma
    Part 2 — `McpLspBridge` Model with LRU Capacity `K > 0` (`docs`, `lspOpen`,
             `respCache`), `textDocument/didClose` Eviction, & Backing Store Semantics
    Part 3 — Core Invariant `BridgeInv`, Single-Step Preservation, & `respCache` `K * M` Bound
    Part 4 — Universal `O(1)` Memory Bound for ANY Sequence of `N` Arbitrary Queries
             (including explicit `N = 100,000` specialization & mixed ops)
    Part 5 — Eviction `didClose` Completeness & Seamless Re-Open Diagnostic Identity
             (every evicted URI receives `didClose`, and re-querying an evicted URI
             seamlessly re-opens from backing store producing identical diagnostics)
    Part 6 — Kernel-Decidable Negative-Control Counterexamples (`¬ ...`) & Concrete Witnesses
-/

namespace ZedVerify.McpLruDidCloseBoundedSound

-- ============================================================================
-- Part 1: Association-List Map Primitives & Cardinality Laws
-- ============================================================================

section AssocMapBasic

variable {α β : Type} [BEq α]

/-- Lookup the first value associated with key `k`. -/
def lookupKey (k : α) : List (α × β) → Option β
  | [] => none
  | (k', v) :: rest => if k == k' then some v else lookupKey k rest

/-- Boolean membership test for key `k`. -/
def hasKey (k : α) (m : List (α × β)) : Bool :=
  (lookupKey k m).isSome

/-- Remove all entries with key `k`. -/
def eraseKey (k : α) : List (α × β) → List (α × β)
  | [] => []
  | (k', v) :: rest => if k == k' then eraseKey k rest else (k', v) :: eraseKey k rest

/-- Upsert `(k, v)` at the tail (Most Recently Used position). -/
def setKeyEnd (k : α) (v : β) (m : List (α × β)) : List (α × β) :=
  eraseKey k m ++ [(k, v)]

/-- Structural invariant: no duplicate keys in the association list. -/
def NoDupKeys : List (α × β) → Prop
  | [] => True
  | (k, _) :: rest => hasKey k rest = false ∧ NoDupKeys rest

theorem lookupKey_nil (k : α) : lookupKey (β := β) k [] = none := rfl

theorem hasKey_nil (k : α) : hasKey (β := β) k [] = false := rfl

theorem hasKey_eq_true_iff (k : α) (m : List (α × β)) :
    hasKey k m = true ↔ ∃ v, lookupKey k m = some v := by
  unfold hasKey
  cases h : lookupKey k m with
  | none => simp
  | some v => simp

theorem hasKey_eq_false_iff (k : α) (m : List (α × β)) :
    hasKey k m = false ↔ lookupKey k m = none := by
  unfold hasKey
  cases h : lookupKey k m with
  | none => simp
  | some v => simp

theorem lookupKey_append (k : α) (m1 m2 : List (α × β)) :
    lookupKey k (m1 ++ m2) =
      match lookupKey k m1 with
      | some v => some v
      | none => lookupKey k m2 := by
  induction m1 with
  | nil => simp [lookupKey]
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    simp only [List.cons_append, lookupKey]
    by_cases h : k == k'
    · simp [h]
    · simp [h, ih]

theorem lookupKey_eraseKey_self (k : α) (m : List (α × β)) :
    lookupKey k (eraseKey k m) = none := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    simp only [eraseKey]
    by_cases h : k == k'
    · simp [h, ih]
    · simp [h, lookupKey, ih]

theorem hasKey_eraseKey_self (k : α) (m : List (α × β)) :
    hasKey k (eraseKey k m) = false := by
  simp [hasKey, lookupKey_eraseKey_self]

theorem eraseKey_length_of_not_hasKey {k : α} {m : List (α × β)} (hnot : hasKey k m = false) :
    (eraseKey k m).length = m.length := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    have hbeq : (k == k') = false := by
      cases hc : (k == k') with
      | false => rfl
      | true => simp [hasKey, lookupKey, hc] at hnot
    have htl : hasKey k tl = false := by
      simpa [hasKey, lookupKey, hbeq] using hnot
    simp [eraseKey, hbeq, ih htl]

theorem eraseKey_length_le (k : α) (m : List (α × β)) :
    (eraseKey k m).length ≤ m.length := by
  induction m with
  | nil => simp [eraseKey]
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    simp only [eraseKey]
    by_cases h : k == k'
    · simp only [h, ↓reduceIte, List.length_cons]
      omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega

theorem setKeyEnd_length_of_not_hasKey {k : α} {v : β} {m : List (α × β)}
    (hnot : hasKey k m = false) :
    (setKeyEnd k v m).length = m.length + 1 := by
  simp only [setKeyEnd, List.length_append, List.length_singleton]
  rw [eraseKey_length_of_not_hasKey hnot]

end AssocMapBasic

section AssocMapLawful

variable {α β γ : Type} [BEq α] [LawfulBEq α]

theorem lookupKey_eraseKey_ne {k k' : α} (hne : k ≠ k') (m : List (α × β)) :
    lookupKey k (eraseKey k' m) = lookupKey k m := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k2, v⟩
    simp only [eraseKey, lookupKey]
    by_cases h1 : k' == k2
    · have hk2 : k' = k2 := eq_of_beq h1
      subst hk2
      have h2 : (k == k') = false := beq_false_of_ne hne
      simp [h2, ih]
    · by_cases h2 : k == k2
      · simp [h1, h2, lookupKey]
      · simp [h1, h2, lookupKey, ih]

theorem hasKey_eraseKey_ne {k k' : α} (hne : k ≠ k') (m : List (α × β)) :
    hasKey k (eraseKey k' m) = hasKey k m := by
  simp [hasKey, lookupKey_eraseKey_ne hne]

theorem lookupKey_setKeyEnd_self (k : α) (v : β) (m : List (α × β)) :
    lookupKey k (setKeyEnd k v m) = some v := by
  simp [setKeyEnd, lookupKey_append, lookupKey_eraseKey_self, lookupKey]

theorem lookupKey_setKeyEnd_ne {k k' : α} (hne : k ≠ k') (v : β) (m : List (α × β)) :
    lookupKey k (setKeyEnd k' v m) = lookupKey k m := by
  have hbeq : (k == k') = false := beq_false_of_ne hne
  simp only [setKeyEnd, lookupKey_append, lookupKey_eraseKey_ne hne]
  cases h : lookupKey k m with
  | some w => rfl
  | none => simp [lookupKey, hbeq]

theorem hasKey_setKeyEnd_self (k : α) (v : β) (m : List (α × β)) :
    hasKey k (setKeyEnd k v m) = true := by
  simp [hasKey, lookupKey_setKeyEnd_self]

theorem hasKey_setKeyEnd_ne {k k' : α} (hne : k ≠ k') (v : β) (m : List (α × β)) :
    hasKey k (setKeyEnd k' v m) = hasKey k m := by
  simp [hasKey, lookupKey_setKeyEnd_ne hne]

theorem noDupKeys_eraseKey (k : α) (m : List (α × β)) (hnd : NoDupKeys m) :
    NoDupKeys (eraseKey k m) := by
  induction m with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    rcases hnd with ⟨hnot, htl⟩
    simp only [eraseKey]
    by_cases h : k == k'
    · simp only [h, ↓reduceIte]
      exact ih htl
    · simp only [h, Bool.false_eq_true, ↓reduceIte, NoDupKeys]
      have hne : k' ≠ k := fun heq => h (beq_iff_eq.mpr heq.symm)
      exact ⟨by rw [hasKey_eraseKey_ne hne]; exact hnot, ih htl⟩

theorem noDupKeys_append_single {k : α} {v : β} {m : List (α × β)}
    (hnd : NoDupKeys m) (hnot : hasKey k m = false) :
    NoDupKeys (m ++ [(k, v)]) := by
  induction m with
  | nil =>
    simp [NoDupKeys, hasKey, lookupKey]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    rcases hnd with ⟨hnot_hd, htl⟩
    have hneq : k ≠ k' := by
      intro heq
      subst heq
      simp [hasKey, lookupKey] at hnot
    have hnot_tl : hasKey k tl = false := by
      have hbeq : (k == k') = false := beq_false_of_ne hneq
      simpa [hasKey, lookupKey, hbeq] using hnot
    simp only [List.cons_append, NoDupKeys]
    refine ⟨?_, ih htl hnot_tl⟩
    have hnot_hd_none : lookupKey k' tl = none := (hasKey_eq_false_iff k' tl).mp hnot_hd
    have hbeq' : (k' == k) = false := beq_false_of_ne hneq.symm
    rw [hasKey_eq_false_iff, lookupKey_append, hnot_hd_none]
    simp [lookupKey, hbeq']

theorem noDupKeys_setKeyEnd (k : α) (v : β) (m : List (α × β)) (hnd : NoDupKeys m) :
    NoDupKeys (setKeyEnd k v m) := by
  exact noDupKeys_append_single (noDupKeys_eraseKey k m hnd) (hasKey_eraseKey_self k m)

theorem eraseKey_length_of_hasKey {k : α} {m : List (α × β)}
    (hnd : NoDupKeys m) (hhas : hasKey k m = true) :
    (eraseKey k m).length + 1 = m.length := by
  induction m with
  | nil => simp [hasKey, lookupKey] at hhas
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    rcases hnd with ⟨hnot_hd, htl⟩
    simp only [eraseKey]
    by_cases h : k == k'
    · have hk : k = k' := eq_of_beq h
      subst hk
      simp only [h, ↓reduceIte, List.length_cons]
      rw [eraseKey_length_of_not_hasKey hnot_hd]
    · have hhas_tl : hasKey k tl = true := by
        simpa [hasKey, lookupKey, h] using hhas
      simp only [h, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hlen := ih htl hhas_tl
      omega

theorem setKeyEnd_length_of_hasKey {k : α} {v : β} {m : List (α × β)}
    (hnd : NoDupKeys m) (hhas : hasKey k m = true) :
    (setKeyEnd k v m).length = m.length := by
  simp only [setKeyEnd, List.length_append, List.length_singleton]
  exact eraseKey_length_of_hasKey hnd hhas

/-- Two duplicate-free association lists with identical key sets have identical length. -/
theorem length_eq_of_keySync {m1 : List (α × β)} {m2 : List (α × γ)}
    (hnd1 : NoDupKeys m1) (hnd2 : NoDupKeys m2)
    (hsync : ∀ k, hasKey k m1 = hasKey k m2) :
    m1.length = m2.length := by
  induction m1 generalizing m2 with
  | nil =>
    cases m2 with
    | nil => rfl
    | cons hd tl =>
      have h := hsync hd.1
      simp [hasKey, lookupKey] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rcases hnd1 with ⟨hnot, hnd_tl⟩
    have hhas2 : hasKey k m2 = true := by
      have h := hsync k
      rw [← h]
      simp [hasKey, lookupKey]
    have hlen2 := eraseKey_length_of_hasKey hnd2 hhas2
    have hnd2' := noDupKeys_eraseKey k m2 hnd2
    have hsync' : ∀ k', hasKey k' tl = hasKey k' (eraseKey k m2) := by
      intro k'
      by_cases hEq : k' = k
      · subst hEq
        rw [hnot, hasKey_eraseKey_self]
      · rw [hasKey_eraseKey_ne hEq, ← hsync k']
        have hbeq : (k' == k) = false := beq_false_of_ne hEq
        simp [hasKey, lookupKey, hbeq]
    have hih := ih hnd_tl hnd2' hsync'
    simp only [List.length_cons]
    omega

end AssocMapLawful

/-- Any duplicate-free association list with `Nat` keys all `< M` has length `≤ M`. -/
theorem noDupKeys_nat_lt_length_le {β : Type} (M : Nat) (m : List (Nat × β))
    (hnd : NoDupKeys m) (hbound : ∀ k, hasKey k m = true → k < M) :
    m.length ≤ M := by
  induction M generalizing m with
  | zero =>
    cases m with
    | nil => simp
    | cons hd tl =>
      have hlt := hbound hd.1 (by simp [hasKey, lookupKey])
      omega
  | succ n ih =>
    by_cases hhas : hasKey n m = true
    · have hlen := eraseKey_length_of_hasKey hnd hhas
      have hnd' := noDupKeys_eraseKey n m hnd
      have hbound' : ∀ k, hasKey k (eraseKey n m) = true → k < n := by
        intro k hk
        by_cases hEq : k = n
        · subst hEq
          rw [hasKey_eraseKey_self] at hk
          exact absurd hk (by decide)
        · rw [hasKey_eraseKey_ne hEq] at hk
          have hlt := hbound k hk
          omega
      have hih := ih (eraseKey n m) hnd' hbound'
      omega
    · have hbound' : ∀ k, hasKey k m = true → k < n := by
        intro k hk
        have hlt := hbound k hk
        have hne : k ≠ n := by
          intro heq
          subst heq
          exact hhas hk
        omega
      have hih := ih m hnd hbound'
      omega

-- ============================================================================
-- Part 2: McpLspBridge Model with LRU Capacity K > 0 & didClose Eviction
-- ============================================================================

abbrev Uri := Nat
abbrev Method := Nat
abbrev DocText := Nat
abbrev DocHash := Nat
abbrev DiagPayload := Nat

/-- Deterministic backing store (`virtual_files` / filesystem). -/
abbrev BackingStore := Uri → Option DocText

/-- Cached document metadata stored in `McpLspBridge.docs`. -/
structure CachedDoc where
  hash : DocHash
  text : DocText
  deriving DecidableEq, Repr

/-- LSP wire notifications emitted by `McpLspBridge` to the embedded `LspServer`. -/
inductive LspNotif where
  | didOpen (uri : Uri) (text : DocText)
  | didChange (uri : Uri) (text : DocText)
  | didClose (uri : Uri)
  deriving DecidableEq, Repr

/-- Apply a single LSP notification to the server's live open-document table `lspOpen`. -/
def applyLspNotif (lspOpen : List (Uri × DocText)) : LspNotif → List (Uri × DocText)
  | .didOpen u text => setKeyEnd u text lspOpen
  | .didChange u text => setKeyEnd u text lspOpen
  | .didClose u => eraseKey u lspOpen

/-- Purge all cached LSP responses belonging to `u` (mirrors `retain_resp_cache_without_uri`). -/
def purgeUri (u : Uri) :
    List ((Uri × Method) × (DocHash × DiagPayload)) →
    List ((Uri × Method) × (DocHash × DiagPayload))
  | [] => []
  | ((u', m), v) :: rest =>
      if u == u' then purgeUri u rest else ((u', m), v) :: purgeUri u rest

/-- Extract all cached `(method, (hash, resp))` entries belonging to `u`. -/
def entriesForUri (u : Uri) :
    List ((Uri × Method) × (DocHash × DiagPayload)) →
    List (Method × (DocHash × DiagPayload))
  | [] => []
  | ((u', m), v) :: rest =>
      if u == u' then (m, v) :: entriesForUri u rest else entriesForUri u rest

theorem lookupKey_purgeUri_self (u : Uri) (m : Method)
    (rc : List ((Uri × Method) × (DocHash × DiagPayload))) :
    lookupKey (u, m) (purgeUri u rc) = none := by
  induction rc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨u', m'⟩, v⟩
    simp only [purgeUri]
    by_cases h : u == u'
    · simp [h, ih]
    · have hne : ((u, m) == (u', m')) = false := by
        cases hc : ((u, m) == (u', m')) with
        | false => rfl
        | true =>
          have heq := eq_of_beq hc
          cases heq
          simp at h
      simp [h, lookupKey, hne, ih]

theorem lookupKey_purgeUri_ne {u u' : Uri} (hne : u ≠ u') (m : Method)
    (rc : List ((Uri × Method) × (DocHash × DiagPayload))) :
    lookupKey (u, m) (purgeUri u' rc) = lookupKey (u, m) rc := by
  induction rc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨u2, m2⟩, v⟩
    simp only [purgeUri, lookupKey]
    by_cases h1 : u' == u2
    · have hu2 : u' = u2 := eq_of_beq h1
      subst hu2
      have h2 : ((u, m) == (u', m2)) = false := by
        cases hc : ((u, m) == (u', m2)) with
        | false => rfl
        | true =>
          have heq := eq_of_beq hc
          exact absurd (congrArg Prod.fst heq) hne
      simp [h2, ih]
    · by_cases h2 : (u, m) == (u2, m2)
      · simp [h1, h2, lookupKey]
      · simp [h1, h2, lookupKey, ih]

theorem hasKey_purgeUri_self (u : Uri) (m : Method)
    (rc : List ((Uri × Method) × (DocHash × DiagPayload))) :
    hasKey (u, m) (purgeUri u rc) = false := by
  simp [hasKey, lookupKey_purgeUri_self]

theorem hasKey_purgeUri_ne {u u' : Uri} (hne : u ≠ u') (m : Method)
    (rc : List ((Uri × Method) × (DocHash × DiagPayload))) :
    hasKey (u, m) (purgeUri u' rc) = hasKey (u, m) rc := by
  simp [hasKey, lookupKey_purgeUri_ne hne]

theorem noDupKeys_purgeUri (u : Uri)
    (rc : List ((Uri × Method) × (DocHash × DiagPayload))) (hnd : NoDupKeys rc) :
    NoDupKeys (purgeUri u rc) := by
  induction rc with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨⟨u', m'⟩, v⟩
    rcases hnd with ⟨hnot, htl⟩
    simp only [purgeUri]
    by_cases h : u == u'
    · simp only [h, ↓reduceIte]
      exact ih htl
    · simp only [h, Bool.false_eq_true, ↓reduceIte, NoDupKeys]
      have hne : u' ≠ u := fun heq => h (beq_iff_eq.mpr heq.symm)
      exact ⟨by rw [hasKey_purgeUri_ne hne]; exact hnot, ih htl⟩

theorem lookupKey_entriesForUri (u : Uri) (m : Method)
    (rc : List ((Uri × Method) × (DocHash × DiagPayload))) :
    lookupKey m (entriesForUri u rc) = lookupKey (u, m) rc := by
  induction rc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨u', m'⟩, v⟩
    simp only [entriesForUri, lookupKey]
    by_cases hu : u == u'
    · have hueq : u = u' := eq_of_beq hu
      subst hueq
      simp only [hu, ↓reduceIte, lookupKey]
      by_cases hm : m == m'
      · have hmeq : m = m' := eq_of_beq hm
        subst hmeq
        simp
      · have hpair : ((u, m) == (u, m')) = false := by
          cases hc : ((u, m) == (u, m')) with
          | false => rfl
          | true =>
            have heq := eq_of_beq hc
            cases heq
            simp at hm
        simp [hm, hpair, ih]
    · have hpair : ((u, m) == (u', m')) = false := by
        cases hc : ((u, m) == (u', m')) with
        | false => rfl
        | true =>
          have heq := eq_of_beq hc
          cases heq
          simp at hu
      simp [hu, hpair, ih]

theorem hasKey_entriesForUri (u : Uri) (m : Method)
    (rc : List ((Uri × Method) × (DocHash × DiagPayload))) :
    hasKey m (entriesForUri u rc) = hasKey (u, m) rc := by
  simp [hasKey, lookupKey_entriesForUri]

theorem noDupKeys_entriesForUri (u : Uri)
    (rc : List ((Uri × Method) × (DocHash × DiagPayload))) (hnd : NoDupKeys rc) :
    NoDupKeys (entriesForUri u rc) := by
  induction rc with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨⟨u', m'⟩, v⟩
    rcases hnd with ⟨hnot, htl⟩
    simp only [entriesForUri]
    by_cases hu : u == u'
    · have hueq : u = u' := eq_of_beq hu
      subst hueq
      simp only [hu, ↓reduceIte, NoDupKeys]
      exact ⟨by rw [hasKey_entriesForUri]; exact hnot, ih htl⟩
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      exact ih htl

theorem length_partition_uri (u : Uri)
    (rc : List ((Uri × Method) × (DocHash × DiagPayload))) :
    rc.length = (entriesForUri u rc).length + (purgeUri u rc).length := by
  induction rc with
  | nil => simp [entriesForUri, purgeUri]
  | cons hd tl ih =>
    rcases hd with ⟨⟨u', m'⟩, v⟩
    simp only [entriesForUri, purgeUri, List.length_cons]
    by_cases hu : u == u'
    · simp only [hu, ↓reduceIte, List.length_cons]
      omega
    · simp only [hu, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega

/--
  Pure deterministic semantics of `McpLspBridge`:
  - `hashOf`: content hash function (mirrors `hash_source_hex`)
  - `computeResp`: pure LSP analyzer (mirrors `textDocument/diagnostic`, etc.)
-/
structure BridgeSemantics where
  hashOf : DocText → DocHash
  computeResp : Method → DocText → DiagPayload

/--
  Formal state of `McpLspBridge` with bounded LRU capacity `capacity = K > 0`.
  - `docs`: LRU-ordered document cache (`head` = LRU victim, `tail` = MRU)
  - `lspOpen`: live open documents inside the embedded `LspServer`, updated exclusively
    via `applyLspNotif` (`didOpen` / `didChange` / `didClose`)
  - `respCache`: hash-keyed per-(URI, method) response cache
  - `lspLog`: append-only audit log of all LSP notifications emitted by the bridge
  - `evictedUris`: audit list of all URIs evicted due to LRU capacity overflow
-/
structure McpLspBridge where
  capacity : Nat
  docs : List (Uri × CachedDoc)
  lspOpen : List (Uri × DocText)
  respCache : List ((Uri × Method) × (DocHash × DiagPayload))
  lspLog : List LspNotif
  evictedUris : List Uri
  deriving DecidableEq, Repr

/-- Empty initial `McpLspBridge` with LRU capacity `K`. -/
def emptyBridge (K : Nat) : McpLspBridge :=
  { capacity := K
    docs := []
    lspOpen := []
    respCache := []
    lspLog := []
    evictedUris := [] }

/--
  Synchronize `(uri, text)` into `McpLspBridge` with LRU eviction on overflow.
  Returns `(bridge', emittedNotifs, evictedOpt)`.
-/
def syncDoc (sem : BridgeSemantics) (b : McpLspBridge) (u : Uri) (text : DocText) :
    McpLspBridge × List LspNotif × Option Uri :=
  let h := sem.hashOf text
  let doc : CachedDoc := ⟨h, text⟩
  match lookupKey u b.docs with
  | some existing =>
    let docs' := setKeyEnd u doc b.docs
    if existing.text == text then
      ({ b with docs := docs' }, [], none)
    else
      let notif := LspNotif.didChange u text
      let lsp' := applyLspNotif b.lspOpen notif
      let rc' := purgeUri u b.respCache
      ({ b with
          docs := docs'
          lspOpen := lsp'
          respCache := rc'
          lspLog := b.lspLog ++ [notif] }, [notif], none)
  | none =>
    if b.docs.length < b.capacity then
      let notif := LspNotif.didOpen u text
      let docs' := setKeyEnd u doc b.docs
      let lsp' := applyLspNotif b.lspOpen notif
      let rc' := purgeUri u b.respCache
      ({ b with
          docs := docs'
          lspOpen := lsp'
          respCache := rc'
          lspLog := b.lspLog ++ [notif] }, [notif], none)
    else
      match b.docs with
      | [] => (b, [], none)
      | (evUri, _) :: rest =>
        let closeNotif := LspNotif.didClose evUri
        let openNotif := LspNotif.didOpen u text
        let docs' := setKeyEnd u doc rest
        let lsp1 := applyLspNotif b.lspOpen closeNotif
        let lsp2 := applyLspNotif lsp1 openNotif
        let rc1 := purgeUri evUri b.respCache
        let rc2 := purgeUri u rc1
        ({ b with
            docs := docs'
            lspOpen := lsp2
            respCache := rc2
            lspLog := b.lspLog ++ [closeNotif, openNotif]
            evictedUris := b.evictedUris ++ [evUri] },
          [closeNotif, openNotif], some evUri)

/--
  Execute a document-level LSP query `(u, m)` (e.g. `textDocument/diagnostic`)
  against `store` using hash-validated `respCache`.
  Returns `(bridge', respOpt, emittedNotifs, evictedOpt)`.
-/
def stepQueryDetailed (sem : BridgeSemantics) (store : BackingStore)
    (b : McpLspBridge) (u : Uri) (m : Method) :
    McpLspBridge × Option DiagPayload × List LspNotif × Option Uri :=
  match store u with
  | none => (b, none, [], none)
  | some text =>
    let (b1, notifs, evOpt) := syncDoc sem b u text
    let h := sem.hashOf text
    match lookupKey (u, m) b1.respCache with
    | some (cachedH, cachedR) =>
      if cachedH == h then
        (b1, some cachedR, notifs, evOpt)
      else
        let resp := sem.computeResp m text
        let rc' := setKeyEnd (u, m) (h, resp) b1.respCache
        ({ b1 with respCache := rc' }, some resp, notifs, evOpt)
    | none =>
      let resp := sem.computeResp m text
      let rc' := setKeyEnd (u, m) (h, resp) b1.respCache
      ({ b1 with respCache := rc' }, some resp, notifs, evOpt)

/-- Simplified single-query step returning `(bridge', respOpt)`. -/
def stepQuery (sem : BridgeSemantics) (store : BackingStore)
    (b : McpLspBridge) (q : Uri × Method) : McpLspBridge × Option DiagPayload :=
  let (b', r, _, _) := stepQueryDetailed sem store b q.1 q.2
  (b', r)

/-- Run an arbitrary sequence of `N` document queries. -/
def runQueries (sem : BridgeSemantics) (store : BackingStore)
    (b : McpLspBridge) : List (Uri × Method) → McpLspBridge × List (Option DiagPayload)
  | [] => (b, [])
  | q :: qs =>
    let (b1, r1) := stepQuery sem store b q
    let (b2, rs) := runQueries sem store b1 qs
    (b2, r1 :: rs)

/-- General bridge operations including overrides and explicit file invalidation. -/
inductive BridgeOp where
  | queryDoc (uri : Uri) (method : Method)
  | queryOverride (uri : Uri) (method : Method) (overrideText : DocText)
  | invalidate (uri : Uri)
  deriving DecidableEq, Repr

/-- Explicit file invalidation (closes open doc via `didClose` and purges `respCache`). -/
def stepInvalidate (b : McpLspBridge) (u : Uri) : McpLspBridge :=
  if hasKey u b.docs then
    let closeNotif := LspNotif.didClose u
    { b with
        docs := eraseKey u b.docs
        lspOpen := applyLspNotif b.lspOpen closeNotif
        respCache := purgeUri u b.respCache
        lspLog := b.lspLog ++ [closeNotif]
        evictedUris := b.evictedUris ++ [u] }
  else
    b

/-- Execute a single general `BridgeOp`. -/
def stepOp (sem : BridgeSemantics) (store : BackingStore)
    (b : McpLspBridge) : BridgeOp → McpLspBridge × Option DiagPayload
  | .queryDoc u m => stepQuery sem store b (u, m)
  | .queryOverride u m text =>
    let (b1, _, _) := syncDoc sem b u text
    let h := sem.hashOf text
    match lookupKey (u, m) b1.respCache with
    | some (cachedH, cachedR) =>
      if cachedH == h then (b1, some cachedR)
      else
        let resp := sem.computeResp m text
        ({ b1 with respCache := setKeyEnd (u, m) (h, resp) b1.respCache }, some resp)
    | none =>
      let resp := sem.computeResp m text
      ({ b1 with respCache := setKeyEnd (u, m) (h, resp) b1.respCache }, some resp)
  | .invalidate u => (stepInvalidate b u, none)

/-- Execute an arbitrary sequence of general `BridgeOp`s. -/
def runOps (sem : BridgeSemantics) (store : BackingStore)
    (b : McpLspBridge) : List BridgeOp → McpLspBridge × List (Option DiagPayload)
  | [] => (b, [])
  | op :: ops =>
    let (b1, r1) := stepOp sem store b op
    let (b2, rs) := runOps sem store b1 ops
    (b2, r1 :: rs)

-- ============================================================================
-- Part 3: Core Invariant `BridgeInv` & Preservation Theorems
-- ============================================================================

/--
  Full state invariant for `McpLspBridge` at capacity `K > 0`:
  1. `capPos` & `capEq`: `0 < K` and `b.capacity = K`.
  2. `docsNoDup`, `lspNoDup`, `respNoDup`: all three maps have unique keys.
  3. `docsBounded`: `b.docs.length ≤ K` (strict `O(1)` bound in `N`).
  4. `lspBounded`: `b.lspOpen.length ≤ K` (strict `O(1)` bound in `N`).
  5. `docsLspKeySync`: `docs` and `lspOpen` have identical open URI sets.
  6. `docsLspTextSync`: every URI in `docs` has identical text in `lspOpen`.
  7. `docsHashValid`: every cached doc's stored hash equals `sem.hashOf doc.text`.
  8. `respSubsetDocs`: every cached `(u, m)` response belongs to an open URI `u ∈ docs`.
  9. `respSound`: every hash-matching cached response equals `sem.computeResp m doc.text`.
  10. `evictedGotDidClose`: every URI in `evictedUris` has a `LspNotif.didClose` in `lspLog`.
-/
structure BridgeInv (sem : BridgeSemantics) (K : Nat) (b : McpLspBridge) : Prop where
  capPos : 0 < K
  capEq : b.capacity = K
  docsNoDup : NoDupKeys b.docs
  lspNoDup : NoDupKeys b.lspOpen
  respNoDup : NoDupKeys b.respCache
  docsBounded : b.docs.length ≤ K
  lspBounded : b.lspOpen.length ≤ K
  docsLspKeySync : ∀ u, hasKey u b.docs = hasKey u b.lspOpen
  docsLspTextSync : ∀ u doc, lookupKey u b.docs = some doc → lookupKey u b.lspOpen = some doc.text
  docsHashValid : ∀ u doc, lookupKey u b.docs = some doc → doc.hash = sem.hashOf doc.text
  respSubsetDocs : ∀ u m, hasKey (u, m) b.respCache = true → hasKey u b.docs = true
  respSound : ∀ u m h r doc,
    lookupKey (u, m) b.respCache = some (h, r) →
    lookupKey u b.docs = some doc →
    h = doc.hash →
    r = sem.computeResp m doc.text
  evictedGotDidClose : ∀ ev, ev ∈ b.evictedUris → LspNotif.didClose ev ∈ b.lspLog

/-- Exact cardinality lockstep: `b.lspOpen.length = b.docs.length` under `BridgeInv`. -/
theorem BridgeInv.lspOpen_length_eq_docs_length {sem : BridgeSemantics} {K : Nat}
    {b : McpLspBridge} (hinv : BridgeInv sem K b) :
    b.lspOpen.length = b.docs.length :=
  (length_eq_of_keySync hinv.docsNoDup hinv.lspNoDup hinv.docsLspKeySync).symm

/-- The empty bridge satisfies `BridgeInv` for any `K > 0`. -/
theorem emptyBridge_inv (sem : BridgeSemantics) {K : Nat} (hK : 0 < K) :
    BridgeInv sem K (emptyBridge K) where
  capPos := hK
  capEq := rfl
  docsNoDup := trivial
  lspNoDup := trivial
  respNoDup := trivial
  docsBounded := Nat.zero_le K
  lspBounded := Nat.zero_le K
  docsLspKeySync _ := rfl
  docsLspTextSync _ _ h := by simp [emptyBridge, lookupKey] at h
  docsHashValid _ _ h := by simp [emptyBridge, lookupKey] at h
  respSubsetDocs _ _ h := by simp [emptyBridge, hasKey, lookupKey] at h
  respSound _ _ _ _ _ h := by simp [emptyBridge, lookupKey] at h
  evictedGotDidClose _ h := by simp [emptyBridge] at h

/-- `syncDoc` preserves `BridgeInv` and guarantees `u` is open in both `docs` and `lspOpen`. -/
theorem syncDoc_preserves_inv (sem : BridgeSemantics) {K : Nat} {b : McpLspBridge}
    (hinv : BridgeInv sem K b) (u : Uri) (text : DocText) :
    let res := syncDoc sem b u text
    BridgeInv sem K res.1 ∧
    lookupKey u res.1.docs = some ⟨sem.hashOf text, text⟩ ∧
    lookupKey u res.1.lspOpen = some text := by
  unfold syncDoc
  cases hlu : lookupKey u b.docs with
  | some existing =>
    have hhasU : hasKey u b.docs = true := (hasKey_eq_true_iff u b.docs).mpr ⟨existing, hlu⟩
    have hhasULsp : hasKey u b.lspOpen = true := by rw [← hinv.docsLspKeySync]; exact hhasU
    by_cases htxt : existing.text == text
    · have hteq : existing.text = text := eq_of_beq htxt
      simp only [htxt, ↓reduceIte]
      have hexHash : existing.hash = sem.hashOf text := by
        rw [← hteq]
        exact hinv.docsHashValid u existing hlu
      refine ⟨?_, lookupKey_setKeyEnd_self u _ b.docs, ?_⟩
      · refine
          { capPos := hinv.capPos
            capEq := hinv.capEq
            docsNoDup := noDupKeys_setKeyEnd u _ b.docs hinv.docsNoDup
            lspNoDup := hinv.lspNoDup
            respNoDup := hinv.respNoDup
            docsBounded := by
              rw [setKeyEnd_length_of_hasKey hinv.docsNoDup hhasU]
              exact hinv.docsBounded
            lspBounded := hinv.lspBounded
            docsLspKeySync := fun u' => by
              by_cases hEq : u' = u
              · subst u'
                rw [hasKey_setKeyEnd_self, hhasULsp]
              · rw [hasKey_setKeyEnd_ne hEq, hinv.docsLspKeySync]
            docsLspTextSync := fun u' doc hdoc => by
              by_cases hEq : u' = u
              · subst u'
                rw [lookupKey_setKeyEnd_self] at hdoc
                injection hdoc with hdocEq
                subst hdocEq
                rw [← hteq]
                exact hinv.docsLspTextSync u existing hlu
              · rw [lookupKey_setKeyEnd_ne hEq] at hdoc
                exact hinv.docsLspTextSync u' doc hdoc
            docsHashValid := fun u' doc hdoc => by
              by_cases hEq : u' = u
              · subst u'
                rw [lookupKey_setKeyEnd_self] at hdoc
                injection hdoc with hdocEq
                subst hdocEq
                rfl
              · rw [lookupKey_setKeyEnd_ne hEq] at hdoc
                exact hinv.docsHashValid u' doc hdoc
            respSubsetDocs := fun u' m hr => by
              by_cases hEq : u' = u
              · subst u'; exact hasKey_setKeyEnd_self u _ b.docs
              · rw [hasKey_setKeyEnd_ne hEq]; exact hinv.respSubsetDocs u' m hr
            respSound := fun u' m h r doc hrc hdoc hh => by
              by_cases hEq : u' = u
              · subst u'
                rw [lookupKey_setKeyEnd_self] at hdoc
                injection hdoc with hdocEq
                subst hdocEq
                rw [← hteq]
                exact hinv.respSound u m h r existing hrc hlu (by simpa [hexHash] using hh)
              · rw [lookupKey_setKeyEnd_ne hEq] at hdoc
                exact hinv.respSound u' m h r doc hrc hdoc hh
            evictedGotDidClose := hinv.evictedGotDidClose }
      · rw [← hteq]
        exact hinv.docsLspTextSync u existing hlu
    · simp only [htxt, Bool.false_eq_true, ↓reduceIte, applyLspNotif]
      refine ⟨?_, lookupKey_setKeyEnd_self u _ b.docs, lookupKey_setKeyEnd_self u text b.lspOpen⟩
      refine
        { capPos := hinv.capPos
          capEq := hinv.capEq
          docsNoDup := noDupKeys_setKeyEnd u _ b.docs hinv.docsNoDup
          lspNoDup := noDupKeys_setKeyEnd u text b.lspOpen hinv.lspNoDup
          respNoDup := noDupKeys_purgeUri u b.respCache hinv.respNoDup
          docsBounded := by
            rw [setKeyEnd_length_of_hasKey hinv.docsNoDup hhasU]
            exact hinv.docsBounded
          lspBounded := by
            rw [setKeyEnd_length_of_hasKey hinv.lspNoDup hhasULsp]
            exact hinv.lspBounded
          docsLspKeySync := fun u' => by
            by_cases hEq : u' = u
            · subst u'
              rw [hasKey_setKeyEnd_self, hasKey_setKeyEnd_self]
            · rw [hasKey_setKeyEnd_ne hEq, hasKey_setKeyEnd_ne hEq, hinv.docsLspKeySync]
          docsLspTextSync := fun u' doc hdoc => by
            by_cases hEq : u' = u
            · subst u'
              rw [lookupKey_setKeyEnd_self] at hdoc
              injection hdoc with hdocEq
              subst hdocEq
              exact lookupKey_setKeyEnd_self u text b.lspOpen
            · rw [lookupKey_setKeyEnd_ne hEq] at hdoc
              rw [lookupKey_setKeyEnd_ne hEq]
              exact hinv.docsLspTextSync u' doc hdoc
          docsHashValid := fun u' doc hdoc => by
            by_cases hEq : u' = u
            · subst u'
              rw [lookupKey_setKeyEnd_self] at hdoc
              injection hdoc with hdocEq
              subst hdocEq
              rfl
            · rw [lookupKey_setKeyEnd_ne hEq] at hdoc
              exact hinv.docsHashValid u' doc hdoc
          respSubsetDocs := fun u' m hr => by
            by_cases hEq : u' = u
            · subst u'
              rw [hasKey_purgeUri_self] at hr
              exact absurd hr (by decide)
            · rw [hasKey_purgeUri_ne hEq] at hr
              rw [hasKey_setKeyEnd_ne hEq]
              exact hinv.respSubsetDocs u' m hr
          respSound := fun u' m h r doc hrc hdoc hh => by
            by_cases hEq : u' = u
            · subst u'
              rw [lookupKey_purgeUri_self] at hrc
              cases hrc
            · rw [lookupKey_purgeUri_ne hEq] at hrc
              rw [lookupKey_setKeyEnd_ne hEq] at hdoc
              exact hinv.respSound u' m h r doc hrc hdoc hh
          evictedGotDidClose := fun ev hev =>
            List.mem_append_left _ (hinv.evictedGotDidClose ev hev) }
  | none =>
    have hnotU : hasKey u b.docs = false := (hasKey_eq_false_iff u b.docs).mpr hlu
    have hnotULsp : hasKey u b.lspOpen = false := by rw [← hinv.docsLspKeySync]; exact hnotU
    have hlenEq : b.lspOpen.length = b.docs.length := hinv.lspOpen_length_eq_docs_length
    by_cases hlt : b.docs.length < b.capacity
    · simp only [hlt, ↓reduceIte, applyLspNotif]
      refine ⟨?_, lookupKey_setKeyEnd_self u _ b.docs, lookupKey_setKeyEnd_self u text b.lspOpen⟩
      refine
        { capPos := hinv.capPos
          capEq := hinv.capEq
          docsNoDup := noDupKeys_setKeyEnd u _ b.docs hinv.docsNoDup
          lspNoDup := noDupKeys_setKeyEnd u text b.lspOpen hinv.lspNoDup
          respNoDup := noDupKeys_purgeUri u b.respCache hinv.respNoDup
          docsBounded := by
            rw [setKeyEnd_length_of_not_hasKey hnotU]
            have := hinv.capEq
            omega
          lspBounded := by
            rw [setKeyEnd_length_of_not_hasKey hnotULsp]
            have := hinv.capEq
            omega
          docsLspKeySync := fun u' => by
            by_cases hEq : u' = u
            · subst u'
              rw [hasKey_setKeyEnd_self, hasKey_setKeyEnd_self]
            · rw [hasKey_setKeyEnd_ne hEq, hasKey_setKeyEnd_ne hEq, hinv.docsLspKeySync]
          docsLspTextSync := fun u' doc hdoc => by
            by_cases hEq : u' = u
            · subst u'
              rw [lookupKey_setKeyEnd_self] at hdoc
              injection hdoc with hdocEq
              subst hdocEq
              exact lookupKey_setKeyEnd_self u text b.lspOpen
            · rw [lookupKey_setKeyEnd_ne hEq] at hdoc
              rw [lookupKey_setKeyEnd_ne hEq]
              exact hinv.docsLspTextSync u' doc hdoc
          docsHashValid := fun u' doc hdoc => by
            by_cases hEq : u' = u
            · subst u'
              rw [lookupKey_setKeyEnd_self] at hdoc
              injection hdoc with hdocEq
              subst hdocEq
              rfl
            · rw [lookupKey_setKeyEnd_ne hEq] at hdoc
              exact hinv.docsHashValid u' doc hdoc
          respSubsetDocs := fun u' m hr => by
            by_cases hEq : u' = u
            · subst u'
              rw [hasKey_purgeUri_self] at hr
              exact absurd hr (by decide)
            · rw [hasKey_purgeUri_ne hEq] at hr
              rw [hasKey_setKeyEnd_ne hEq]
              exact hinv.respSubsetDocs u' m hr
          respSound := fun u' m h r doc hrc hdoc hh => by
            by_cases hEq : u' = u
            · subst u'
              rw [lookupKey_purgeUri_self] at hrc
              cases hrc
            · rw [lookupKey_purgeUri_ne hEq] at hrc
              rw [lookupKey_setKeyEnd_ne hEq] at hdoc
              exact hinv.respSound u' m h r doc hrc hdoc hh
          evictedGotDidClose := fun ev hev =>
            List.mem_append_left _ (hinv.evictedGotDidClose ev hev) }
    · simp only [hlt, ↓reduceIte]
      cases hdocs : b.docs with
      | nil =>
        exfalso
        have hpos := hinv.capPos
        have hcap := hinv.capEq
        rw [hdocs, List.length_nil] at hlt
        omega
      | cons hd rest =>
        rcases hd with ⟨evUri, evDoc⟩
        simp only [applyLspNotif]
        have hndCons : NoDupKeys ((evUri, evDoc) :: rest) := by rw [← hdocs]; exact hinv.docsNoDup
        rcases hndCons with ⟨hnotEvRest, hndRest⟩
        have huNeEv : u ≠ evUri := by
          intro heq
          subst heq
          rw [hdocs] at hlu
          simp [lookupKey] at hlu
        have hnotURest : hasKey u rest = false := by
          rw [hdocs] at hnotU
          have hbeq : (u == evUri) = false := beq_false_of_ne huNeEv
          simpa [hasKey, lookupKey, hbeq] using hnotU
        have hhasEvLsp : hasKey evUri b.lspOpen = true := by
          rw [← hinv.docsLspKeySync, hdocs]
          simp [hasKey, lookupKey]
        have hnotULspAfterEv : hasKey u (eraseKey evUri b.lspOpen) = false := by
          rw [hasKey_eraseKey_ne huNeEv]
          exact hnotULsp
        have hlenDocsBound : rest.length + 1 ≤ K := by
          have := hinv.docsBounded
          rw [hdocs, List.length_cons] at this
          exact this
        have hlenLspAfterEv : (eraseKey evUri b.lspOpen).length + 1 = b.lspOpen.length :=
          eraseKey_length_of_hasKey hinv.lspNoDup hhasEvLsp
        refine ⟨?_, lookupKey_setKeyEnd_self u _ rest,
          lookupKey_setKeyEnd_self u text (eraseKey evUri b.lspOpen)⟩
        refine
          { capPos := hinv.capPos
            capEq := hinv.capEq
            docsNoDup := noDupKeys_setKeyEnd u _ rest hndRest
            lspNoDup := noDupKeys_setKeyEnd u text (eraseKey evUri b.lspOpen)
              (noDupKeys_eraseKey evUri b.lspOpen hinv.lspNoDup)
            respNoDup := noDupKeys_purgeUri u (purgeUri evUri b.respCache)
              (noDupKeys_purgeUri evUri b.respCache hinv.respNoDup)
            docsBounded := by
              rw [setKeyEnd_length_of_not_hasKey hnotURest]
              exact hlenDocsBound
            lspBounded := by
              rw [setKeyEnd_length_of_not_hasKey hnotULspAfterEv, hlenLspAfterEv]
              exact hinv.lspBounded
            docsLspKeySync := fun u' => by
              by_cases hEqU : u' = u
              · subst u'
                rw [hasKey_setKeyEnd_self, hasKey_setKeyEnd_self]
              · rw [hasKey_setKeyEnd_ne hEqU, hasKey_setKeyEnd_ne hEqU]
                by_cases hEqEv : u' = evUri
                · subst u'
                  rw [hnotEvRest, hasKey_eraseKey_self]
                · rw [hasKey_eraseKey_ne hEqEv, ← hinv.docsLspKeySync, hdocs]
                  have hbeq : (u' == evUri) = false := beq_false_of_ne hEqEv
                  simp [hasKey, lookupKey, hbeq]
            docsLspTextSync := fun u' doc hdoc => by
              by_cases hEqU : u' = u
              · subst u'
                rw [lookupKey_setKeyEnd_self] at hdoc
                injection hdoc with hdocEq
                subst hdocEq
                exact lookupKey_setKeyEnd_self u text (eraseKey evUri b.lspOpen)
              · rw [lookupKey_setKeyEnd_ne hEqU] at hdoc
                rw [lookupKey_setKeyEnd_ne hEqU]
                have hNeEv : u' ≠ evUri := by
                  intro heq
                  subst u'
                  have hnone := (hasKey_eq_false_iff evUri rest).mp hnotEvRest
                  rw [hnone] at hdoc
                  cases hdoc
                rw [lookupKey_eraseKey_ne hNeEv]
                have hdocOld : lookupKey u' b.docs = some doc := by
                  rw [hdocs]
                  have hbeq : (u' == evUri) = false := beq_false_of_ne hNeEv
                  simpa [lookupKey, hbeq] using hdoc
                exact hinv.docsLspTextSync u' doc hdocOld
            docsHashValid := fun u' doc hdoc => by
              by_cases hEqU : u' = u
              · subst u'
                rw [lookupKey_setKeyEnd_self] at hdoc
                injection hdoc with hdocEq
                subst hdocEq
                rfl
              · rw [lookupKey_setKeyEnd_ne hEqU] at hdoc
                have hNeEv : u' ≠ evUri := by
                  intro heq
                  subst u'
                  have hnone := (hasKey_eq_false_iff evUri rest).mp hnotEvRest
                  rw [hnone] at hdoc
                  cases hdoc
                have hdocOld : lookupKey u' b.docs = some doc := by
                  rw [hdocs]
                  have hbeq : (u' == evUri) = false := beq_false_of_ne hNeEv
                  simpa [lookupKey, hbeq] using hdoc
                exact hinv.docsHashValid u' doc hdocOld
            respSubsetDocs := fun u' m hr => by
              by_cases hEqU : u' = u
              · subst u'
                rw [hasKey_purgeUri_self] at hr
                exact absurd hr (by decide)
              · rw [hasKey_purgeUri_ne hEqU] at hr
                by_cases hEqEv : u' = evUri
                · subst u'
                  rw [hasKey_purgeUri_self] at hr
                  exact absurd hr (by decide)
                · rw [hasKey_purgeUri_ne hEqEv] at hr
                  rw [hasKey_setKeyEnd_ne hEqU]
                  have hOld := hinv.respSubsetDocs u' m hr
                  rw [hdocs] at hOld
                  have hbeq : (u' == evUri) = false := beq_false_of_ne hEqEv
                  simpa [hasKey, lookupKey, hbeq] using hOld
            respSound := fun u' m h r doc hrc hdoc hh => by
              by_cases hEqU : u' = u
              · subst u'
                rw [lookupKey_purgeUri_self] at hrc
                cases hrc
              · rw [lookupKey_purgeUri_ne hEqU] at hrc
                by_cases hEqEv : u' = evUri
                · subst u'
                  rw [lookupKey_purgeUri_self] at hrc
                  cases hrc
                · rw [lookupKey_purgeUri_ne hEqEv] at hrc
                  rw [lookupKey_setKeyEnd_ne hEqU] at hdoc
                  have hdocOld : lookupKey u' b.docs = some doc := by
                    rw [hdocs]
                    have hbeq : (u' == evUri) = false := beq_false_of_ne hEqEv
                    simpa [lookupKey, hbeq] using hdoc
                  exact hinv.respSound u' m h r doc hrc hdocOld hh
            evictedGotDidClose := fun ev hev => by
              rcases List.mem_append.mp hev with hOld | hNew
              · exact List.mem_append_left _ (hinv.evictedGotDidClose ev hOld)
              · simp only [List.mem_singleton] at hNew
                subst hNew
                exact List.mem_append_right _ (by simp) }

/-- Helper: inserting a sound `(u, m) ↦ (sem.hashOf text, sem.computeResp m text)` preserves `BridgeInv`. -/
private theorem cacheResp_preserves_inv (sem : BridgeSemantics) {K : Nat} {b : McpLspBridge}
    (hinv : BridgeInv sem K b) {u : Uri} {text : DocText}
    (hopen : lookupKey u b.docs = some ⟨sem.hashOf text, text⟩) (m : Method) :
    BridgeInv sem K
      { b with respCache := setKeyEnd (u, m) (sem.hashOf text, sem.computeResp m text) b.respCache } :=
  { capPos := hinv.capPos
    capEq := hinv.capEq
    docsNoDup := hinv.docsNoDup
    lspNoDup := hinv.lspNoDup
    respNoDup := noDupKeys_setKeyEnd (u, m) _ b.respCache hinv.respNoDup
    docsBounded := hinv.docsBounded
    lspBounded := hinv.lspBounded
    docsLspKeySync := hinv.docsLspKeySync
    docsLspTextSync := hinv.docsLspTextSync
    docsHashValid := hinv.docsHashValid
    respSubsetDocs := fun u' m' hr => by
      by_cases hEq : (u', m') = (u, m)
      · injection hEq with hu _
        subst u'
        exact (hasKey_eq_true_iff u b.docs).mpr ⟨⟨sem.hashOf text, text⟩, hopen⟩
      · rw [hasKey_setKeyEnd_ne hEq] at hr
        exact hinv.respSubsetDocs u' m' hr
    respSound := fun u' m' h r doc hrc hdoc hh => by
      by_cases hEq : (u', m') = (u, m)
      · injection hEq with hu hm
        subst u'; subst m'
        rw [lookupKey_setKeyEnd_self] at hrc
        injection hrc with hpair
        injection hpair with _ hrEq
        rw [hopen] at hdoc
        injection hdoc with hdocEq
        subst hdocEq
        exact hrEq.symm
      · rw [lookupKey_setKeyEnd_ne hEq] at hrc
        exact hinv.respSound u' m' h r doc hrc hdoc hh
    evictedGotDidClose := hinv.evictedGotDidClose }

/-- `stepQueryDetailed` preserves `BridgeInv` and computes exact diagnostics for any present file. -/
theorem stepQueryDetailed_preserves_inv (sem : BridgeSemantics) (store : BackingStore)
    {K : Nat} {b : McpLspBridge} (hinv : BridgeInv sem K b) (u : Uri) (m : Method) :
    let res := stepQueryDetailed sem store b u m
    BridgeInv sem K res.1 ∧
    (∀ text, store u = some text →
      res.2.1 = some (sem.computeResp m text) ∧
      lookupKey u res.1.docs = some ⟨sem.hashOf text, text⟩ ∧
      lookupKey u res.1.lspOpen = some text) := by
  unfold stepQueryDetailed
  cases hst : store u with
  | none =>
    refine ⟨hinv, fun _ h => by cases h⟩
  | some text =>
    have hsync := syncDoc_preserves_inv sem hinv u text
    rcases hsync with ⟨hinv1, hdoc1, hlsp1⟩
    simp only
    cases hrc : lookupKey (u, m) (syncDoc sem b u text).1.respCache with
    | none =>
      refine ⟨cacheResp_preserves_inv sem hinv1 hdoc1 m, fun t ht => ?_⟩
      injection ht with hteq
      subst hteq
      exact ⟨rfl, hdoc1, hlsp1⟩
    | some pair =>
      rcases pair with ⟨cachedH, cachedR⟩
      by_cases hheq : cachedH == sem.hashOf text
      · simp only [hheq, ↓reduceIte]
        have hh : cachedH = sem.hashOf text := eq_of_beq hheq
        have hrEq : cachedR = sem.computeResp m text :=
          hinv1.respSound u m cachedH cachedR ⟨sem.hashOf text, text⟩ hrc hdoc1 hh
        refine ⟨hinv1, fun t ht => ?_⟩
        injection ht with hteq
        subst hteq
        exact ⟨congrArg some hrEq, hdoc1, hlsp1⟩
      · simp only [hheq, Bool.false_eq_true, ↓reduceIte]
        refine ⟨cacheResp_preserves_inv sem hinv1 hdoc1 m, fun t ht => ?_⟩
        injection ht with hteq
        subst hteq
        exact ⟨rfl, hdoc1, hlsp1⟩

/-- `stepQuery` preserves `BridgeInv`. -/
theorem stepQuery_preserves_inv (sem : BridgeSemantics) (store : BackingStore)
    {K : Nat} {b : McpLspBridge} (hinv : BridgeInv sem K b) (q : Uri × Method) :
    BridgeInv sem K (stepQuery sem store b q).1 :=
  (stepQueryDetailed_preserves_inv sem store hinv q.1 q.2).1

/-- `stepInvalidate` preserves `BridgeInv` and emits `didClose` when `u` was open. -/
theorem stepInvalidate_preserves_inv (sem : BridgeSemantics) {K : Nat} {b : McpLspBridge}
    (hinv : BridgeInv sem K b) (u : Uri) :
    BridgeInv sem K (stepInvalidate b u) := by
  unfold stepInvalidate
  by_cases hhas : hasKey u b.docs = true
  · simp only [hhas, ↓reduceIte, applyLspNotif]
    refine
      { capPos := hinv.capPos
        capEq := hinv.capEq
        docsNoDup := noDupKeys_eraseKey u b.docs hinv.docsNoDup
        lspNoDup := noDupKeys_eraseKey u b.lspOpen hinv.lspNoDup
        respNoDup := noDupKeys_purgeUri u b.respCache hinv.respNoDup
        docsBounded := Nat.le_trans (eraseKey_length_le u b.docs) hinv.docsBounded
        lspBounded := Nat.le_trans (eraseKey_length_le u b.lspOpen) hinv.lspBounded
        docsLspKeySync := fun u' => by
          by_cases hEq : u' = u
          · subst u'; rw [hasKey_eraseKey_self, hasKey_eraseKey_self]
          · rw [hasKey_eraseKey_ne hEq, hasKey_eraseKey_ne hEq, hinv.docsLspKeySync]
        docsLspTextSync := fun u' doc hdoc => by
          by_cases hEq : u' = u
          · subst u'
            rw [lookupKey_eraseKey_self] at hdoc
            cases hdoc
          · rw [lookupKey_eraseKey_ne hEq] at hdoc
            rw [lookupKey_eraseKey_ne hEq]
            exact hinv.docsLspTextSync u' doc hdoc
        docsHashValid := fun u' doc hdoc => by
          by_cases hEq : u' = u
          · subst u'
            rw [lookupKey_eraseKey_self] at hdoc
            cases hdoc
          · rw [lookupKey_eraseKey_ne hEq] at hdoc
            exact hinv.docsHashValid u' doc hdoc
        respSubsetDocs := fun u' m hr => by
          by_cases hEq : u' = u
          · subst u'
            rw [hasKey_purgeUri_self] at hr
            exact absurd hr (by decide)
          · rw [hasKey_purgeUri_ne hEq] at hr
            rw [hasKey_eraseKey_ne hEq]
            exact hinv.respSubsetDocs u' m hr
        respSound := fun u' m h r doc hrc hdoc hh => by
          by_cases hEq : u' = u
          · subst u'
            rw [lookupKey_purgeUri_self] at hrc
            cases hrc
          · rw [lookupKey_purgeUri_ne hEq] at hrc
            rw [lookupKey_eraseKey_ne hEq] at hdoc
            exact hinv.respSound u' m h r doc hrc hdoc hh
        evictedGotDidClose := fun ev hev => by
          rcases List.mem_append.mp hev with hOld | hNew
          · exact List.mem_append_left _ (hinv.evictedGotDidClose ev hOld)
          · simp only [List.mem_singleton] at hNew
            subst hNew
            exact List.mem_append_right _ (by simp) }
  · simp only [hhas]
    exact hinv

/-- `stepOp` preserves `BridgeInv` for all operation kinds (`queryDoc`, `queryOverride`, `invalidate`). -/
theorem stepOp_preserves_inv (sem : BridgeSemantics) (store : BackingStore)
    {K : Nat} {b : McpLspBridge} (hinv : BridgeInv sem K b) (op : BridgeOp) :
    BridgeInv sem K (stepOp sem store b op).1 := by
  cases op with
  | queryDoc u m => exact stepQuery_preserves_inv sem store hinv (u, m)
  | invalidate u => exact stepInvalidate_preserves_inv sem hinv u
  | queryOverride u m text =>
    simp only [stepOp]
    have hsync := syncDoc_preserves_inv sem hinv u text
    rcases hsync with ⟨hinv1, hdoc1, _⟩
    cases hrc : lookupKey (u, m) (syncDoc sem b u text).1.respCache with
    | none => exact cacheResp_preserves_inv sem hinv1 hdoc1 m
    | some pair =>
      rcases pair with ⟨cachedH, cachedR⟩
      by_cases hheq : cachedH == sem.hashOf text
      · simp only [hheq, ↓reduceIte]; exact hinv1
      · simp only [hheq, Bool.false_eq_true, ↓reduceIte]
        exact cacheResp_preserves_inv sem hinv1 hdoc1 m

/--
  Auxiliary cardinality bound for `respCache`:
  If `rc` has unique keys and every entry `(u, m)` in `rc` has `u ∈ docs` and `m < M`,
  then `rc.length ≤ docs.length * M`.
-/
theorem respCache_length_le_docs_mul_M
    (M : Nat)
    (docs : List (Uri × CachedDoc))
    (rc : List ((Uri × Method) × (DocHash × DiagPayload)))
    (hndRc : NoDupKeys rc)
    (hsub : ∀ u m, hasKey (u, m) rc = true → hasKey u docs = true ∧ m < M) :
    rc.length ≤ docs.length * M := by
  induction docs generalizing rc with
  | nil =>
    cases rc with
    | nil => simp
    | cons hd tl =>
      rcases hd with ⟨⟨u, m⟩, v⟩
      have ⟨hdoc, _⟩ := hsub u m (by simp [hasKey, lookupKey])
      simp [hasKey, lookupKey] at hdoc
  | cons hd rest ih =>
    rcases hd with ⟨u0, _⟩
    have hpart := length_partition_uri u0 rc
    have hndEnt := noDupKeys_entriesForUri u0 rc hndRc
    have hEntBound : ∀ m, hasKey m (entriesForUri u0 rc) = true → m < M := by
      intro m hm
      rw [hasKey_entriesForUri] at hm
      exact (hsub u0 m hm).2
    have hEntLen : (entriesForUri u0 rc).length ≤ M :=
      noDupKeys_nat_lt_length_le M (entriesForUri u0 rc) hndEnt hEntBound
    have hndPurge := noDupKeys_purgeUri u0 rc hndRc
    have hPurgeSub : ∀ u m, hasKey (u, m) (purgeUri u0 rc) = true →
        hasKey u rest = true ∧ m < M := by
      intro u m hm
      by_cases hEq : u = u0
      · subst u
        rw [hasKey_purgeUri_self] at hm
        exact absurd hm (by decide)
      · rw [hasKey_purgeUri_ne hEq] at hm
        have ⟨hInCons, hmLt⟩ := hsub u m hm
        have hbeq : (u == u0) = false := beq_false_of_ne hEq
        have hInRest : hasKey u rest = true := by
          simpa [hasKey, lookupKey, hbeq] using hInCons
        exact ⟨hInRest, hmLt⟩
    have hPurgeLen := ih (purgeUri u0 rc) hndPurge hPurgeSub
    simp only [List.length_cons, Nat.succ_mul]
    omega

/--
  Under `BridgeInv sem K b`, if all cached methods satisfy `m < M`,
  then `b.respCache.length ≤ K * M` (strict `O(1)` bound in `N` for fixed LSP method set `M`).
-/
theorem BridgeInv.respCache_bounded {sem : BridgeSemantics} {K M : Nat} {b : McpLspBridge}
    (hinv : BridgeInv sem K b)
    (hmBound : ∀ u m, hasKey (u, m) b.respCache = true → m < M) :
    b.respCache.length ≤ K * M := by
  have h1 : b.respCache.length ≤ b.docs.length * M :=
    respCache_length_le_docs_mul_M M b.docs b.respCache hinv.respNoDup
      (fun u m h => ⟨hinv.respSubsetDocs u m h, hmBound u m h⟩)
  exact Nat.le_trans h1 (Nat.mul_le_mul_right M hinv.docsBounded)

-- ============================================================================
-- Part 4: Universal O(1) Memory Bound for ANY Sequence of N Arbitrary Queries
-- ============================================================================

/-- Requirement 1 (Inductive Core): `runQueries` preserves `BridgeInv` for ANY list `qs`. -/
theorem runQueries_preserves_inv (sem : BridgeSemantics) (store : BackingStore)
    {K : Nat} {b : McpLspBridge} (hinv : BridgeInv sem K b) (qs : List (Uri × Method)) :
    BridgeInv sem K (runQueries sem store b qs).1 := by
  induction qs generalizing b with
  | nil => exact hinv
  | cons q rest ih =>
    simp only [runQueries]
    exact ih (stepQuery_preserves_inv sem store hinv q)

/--
  Requirement 1 (Main Theorem):
  Starting from an empty `McpLspBridge` of capacity `K > 0`, for ANY sequence `qs`
  of `N` arbitrary document queries (arbitrary URIs, arbitrary methods, arbitrary `N`),
  BOTH `docs.length ≤ K` and `lspOpen.length ≤ K` hold strictly — an exact `O(1)`
  memory bound completely independent of `N`.
-/
theorem emptyBridge_runQueries_bounded (sem : BridgeSemantics) (store : BackingStore)
    {K : Nat} (hK : 0 < K) (qs : List (Uri × Method)) :
    let bFinal := (runQueries sem store (emptyBridge K) qs).1
    bFinal.docs.length ≤ K ∧
    bFinal.lspOpen.length ≤ K ∧
    bFinal.lspOpen.length = bFinal.docs.length := by
  have hinv := runQueries_preserves_inv sem store (emptyBridge_inv sem hK) qs
  exact ⟨hinv.docsBounded, hinv.lspBounded, hinv.lspOpen_length_eq_docs_length⟩

/--
  Explicit specialization for `N = 100,000` arbitrary queries:
  `docs.length ≤ K` and `lspOpen.length ≤ K` never grow linearly with `N`.
-/
theorem bounded_at_100000_queries (sem : BridgeSemantics) (store : BackingStore)
    {K : Nat} (hK : 0 < K) (qs : List (Uri × Method)) (_hN : qs.length = 100000) :
    let bFinal := (runQueries sem store (emptyBridge K) qs).1
    bFinal.docs.length ≤ K ∧ bFinal.lspOpen.length ≤ K := by
  have h := emptyBridge_runQueries_bounded sem store hK qs
  exact ⟨h.1, h.2.1⟩

/-- Mixed workloads (`queryDoc`, `queryOverride`, `invalidate`) also preserve `BridgeInv`. -/
theorem runOps_preserves_inv (sem : BridgeSemantics) (store : BackingStore)
    {K : Nat} {b : McpLspBridge} (hinv : BridgeInv sem K b) (ops : List BridgeOp) :
    BridgeInv sem K (runOps sem store b ops).1 := by
  induction ops generalizing b with
  | nil => exact hinv
  | cons op rest ih =>
    simp only [runOps]
    exact ih (stepOp_preserves_inv sem store hinv op)

/-- Mixed-op `O(1)` memory bound starting from `emptyBridge K`. -/
theorem emptyBridge_runOps_bounded (sem : BridgeSemantics) (store : BackingStore)
    {K : Nat} (hK : 0 < K) (ops : List BridgeOp) :
    let bFinal := (runOps sem store (emptyBridge K) ops).1
    bFinal.docs.length ≤ K ∧ bFinal.lspOpen.length ≤ K := by
  have hinv := runOps_preserves_inv sem store (emptyBridge_inv sem hK) ops
  exact ⟨hinv.docsBounded, hinv.lspBounded⟩

/-- Method-boundedness of `respCache` is preserved by `stepQuery`. -/
private theorem stepQuery_preserves_method_bound (sem : BridgeSemantics) (store : BackingStore)
    {M : Nat} {b : McpLspBridge}
    (hmB : ∀ u m, hasKey (u, m) b.respCache = true → m < M)
    (q : Uri × Method) (hq : q.2 < M) :
    ∀ u m, hasKey (u, m) (stepQuery sem store b q).1.respCache = true → m < M := by
  rcases q with ⟨qu, qm⟩
  have hsyncM : ∀ text u m,
      hasKey (u, m) (syncDoc sem b qu text).1.respCache = true → m < M := by
    intro text u m hr
    unfold syncDoc at hr
    cases hlu : lookupKey qu b.docs with
    | some existing =>
      simp only [hlu] at hr
      by_cases htxt : existing.text == text
      · simp only [htxt, ↓reduceIte] at hr
        exact hmB u m hr
      · simp only [htxt, Bool.false_eq_true, ↓reduceIte] at hr
        by_cases hEq : u = qu
        · subst u; rw [hasKey_purgeUri_self] at hr; exact absurd hr (by decide)
        · rw [hasKey_purgeUri_ne hEq] at hr; exact hmB u m hr
    | none =>
      simp only [hlu] at hr
      by_cases hlt : b.docs.length < b.capacity
      · simp only [hlt, ↓reduceIte] at hr
        by_cases hEq : u = qu
        · subst u; rw [hasKey_purgeUri_self] at hr; exact absurd hr (by decide)
        · rw [hasKey_purgeUri_ne hEq] at hr; exact hmB u m hr
      · simp only [hlt, ↓reduceIte] at hr
        cases hdocs : b.docs with
        | nil => simp only [hdocs] at hr; exact hmB u m hr
        | cons hd rest =>
          rcases hd with ⟨evUri, _⟩
          simp only [hdocs] at hr
          by_cases hEq1 : u = qu
          · subst u; rw [hasKey_purgeUri_self] at hr; exact absurd hr (by decide)
          · rw [hasKey_purgeUri_ne hEq1] at hr
            by_cases hEq2 : u = evUri
            · subst u; rw [hasKey_purgeUri_self] at hr; exact absurd hr (by decide)
            · rw [hasKey_purgeUri_ne hEq2] at hr; exact hmB u m hr
  intro u m hr
  simp only [stepQuery, stepQueryDetailed] at hr
  cases hst : store qu with
  | none =>
    simp only [hst] at hr
    exact hmB u m hr
  | some text =>
    simp only [hst] at hr
    cases hrc : lookupKey (qu, qm) (syncDoc sem b qu text).1.respCache with
    | none =>
      simp only [hrc] at hr
      by_cases hEq : (u, m) = (qu, qm)
      · injection hEq with _ hmEq; subst hmEq; exact hq
      · rw [hasKey_setKeyEnd_ne hEq] at hr; exact hsyncM text u m hr
    | some pair =>
      rcases pair with ⟨cachedH, cachedR⟩
      simp only [hrc] at hr
      by_cases hheq : cachedH == sem.hashOf text
      · simp only [hheq, ↓reduceIte] at hr
        exact hsyncM text u m hr
      · simp only [hheq, Bool.false_eq_true, ↓reduceIte] at hr
        by_cases hEq : (u, m) = (qu, qm)
        · injection hEq with _ hmEq; subst hmEq; exact hq
        · rw [hasKey_setKeyEnd_ne hEq] at hr; exact hsyncM text u m hr

/--
  Full 3-map `O(1)` memory bound: when all queries draw from `M` LSP methods (`∀ q ∈ qs, q.2 < M`),
  `docs.length ≤ K`, `lspOpen.length ≤ K`, AND `respCache.length ≤ K * M` for ANY `N` queries!
-/
theorem emptyBridge_runQueries_all_three_maps_bounded (sem : BridgeSemantics) (store : BackingStore)
    {K M : Nat} (hK : 0 < K) (qs : List (Uri × Method))
    (hMethods : ∀ q, q ∈ qs → q.2 < M) :
    let bFinal := (runQueries sem store (emptyBridge K) qs).1
    bFinal.docs.length ≤ K ∧
    bFinal.lspOpen.length ≤ K ∧
    bFinal.respCache.length ≤ K * M := by
  have haux : ∀ (b : McpLspBridge) (l : List (Uri × Method)),
      BridgeInv sem K b →
      (∀ u m, hasKey (u, m) b.respCache = true → m < M) →
      (∀ q, q ∈ l → q.2 < M) →
      BridgeInv sem K (runQueries sem store b l).1 ∧
      (∀ u m, hasKey (u, m) (runQueries sem store b l).1.respCache = true → m < M) := by
    intro b l
    induction l generalizing b with
    | nil =>
      intro hinv hmB _
      exact ⟨hinv, hmB⟩
    | cons q rest ih =>
      intro hinv hmB hqs
      simp only [runQueries]
      exact ih (stepQuery sem store b q).1
        (stepQuery_preserves_inv sem store hinv q)
        (stepQuery_preserves_method_bound sem store hmB q (hqs q (by simp)))
        (fun q' hq' => hqs q' (List.mem_cons_of_mem q hq'))
  have ⟨hinvF, hmBF⟩ := haux (emptyBridge K) qs (emptyBridge_inv sem hK)
    (fun _ _ h => by simp [emptyBridge, hasKey, lookupKey] at h) hMethods
  exact ⟨hinvF.docsBounded, hinvF.lspBounded, hinvF.respCache_bounded hmBF⟩

-- ============================================================================
-- Part 5: Eviction `didClose` Completeness & Re-Open Diagnostic Identity
-- ============================================================================

/-- Monotonicity of `lspLog`: `syncDoc` only appends to `lspLog`. -/
theorem syncDoc_lspLog_mono (sem : BridgeSemantics) (b : McpLspBridge) (u : Uri) (text : DocText) :
    ∀ n, n ∈ b.lspLog → n ∈ (syncDoc sem b u text).1.lspLog := by
  intro n hn
  unfold syncDoc
  cases lookupKey u b.docs with
  | some existing =>
    by_cases htxt : existing.text == text
    · simp [htxt, hn]
    · simp [htxt, List.mem_append, hn]
  | none =>
    by_cases hlt : b.docs.length < b.capacity
    · simp [hlt, List.mem_append, hn]
    · simp only [hlt, ↓reduceIte]
      cases b.docs with
      | nil => exact hn
      | cons hd rest =>
        simp [List.mem_append, hn]

/-- Monotonicity of `lspLog` across `stepQuery`. -/
theorem stepQuery_lspLog_mono (sem : BridgeSemantics) (store : BackingStore)
    (b : McpLspBridge) (q : Uri × Method) :
    ∀ n, n ∈ b.lspLog → n ∈ (stepQuery sem store b q).1.lspLog := by
  intro n hn
  simp only [stepQuery, stepQueryDetailed]
  cases hst : store q.1 with
  | none => exact hn
  | some text =>
    simp only
    have h1 := syncDoc_lspLog_mono sem b q.1 text n hn
    cases lookupKey (q.1, q.2) (syncDoc sem b q.1 text).1.respCache with
    | none => exact h1
    | some pair =>
      by_cases hheq : pair.1 == sem.hashOf text
      · simp [hheq, h1]
      · simp [hheq, h1]

/-- Monotonicity of `lspLog` across any sequence of queries `runQueries`. -/
theorem runQueries_lspLog_mono (sem : BridgeSemantics) (store : BackingStore)
    (b : McpLspBridge) (qs : List (Uri × Method)) :
    ∀ n, n ∈ b.lspLog → n ∈ (runQueries sem store b qs).1.lspLog := by
  induction qs generalizing b with
  | nil => intro n hn; exact hn
  | cons q rest ih =>
    intro n hn
    simp only [runQueries]
    exact ih (stepQuery sem store b q).1 n (stepQuery_lspLog_mono sem store b q n hn)

/--
  Requirement 2a (Single-Step `didClose` Completeness):
  Whenever `ev` was present in `b.docs` before `syncDoc` and is absent in `b'.docs` afterward,
  `syncDoc` MUST have:
    1. Emitted `LspNotif.didClose ev` in `notifs`,
    2. Recorded `LspNotif.didClose ev` in `b'.lspLog`,
    3. Reported `evOpt = some ev`,
    4. Closed `ev` in `b'.lspOpen` (`hasKey ev b'.lspOpen = false`),
    5. Purged all `(ev, m)` entries from `b'.respCache`.
-/
theorem syncDoc_eviction_emits_didClose (sem : BridgeSemantics) {K : Nat} {b : McpLspBridge}
    (hinv : BridgeInv sem K b) (u : Uri) (text : DocText) (ev : Uri)
    (hBefore : hasKey ev b.docs = true)
    (hAfter : hasKey ev (syncDoc sem b u text).1.docs = false) :
    let res := syncDoc sem b u text
    LspNotif.didClose ev ∈ res.2.1 ∧
    LspNotif.didClose ev ∈ res.1.lspLog ∧
    res.2.2 = some ev ∧
    hasKey ev res.1.lspOpen = false ∧
    (∀ m, hasKey (ev, m) res.1.respCache = false) := by
  have _ := hinv
  unfold syncDoc at hAfter ⊢
  cases hlu : lookupKey u b.docs with
  | some existing =>
    simp only [hlu] at hAfter
    by_cases htxt : existing.text == text
    · simp only [htxt, ↓reduceIte] at hAfter
      exfalso
      by_cases hEq : ev = u
      · subst ev; rw [hasKey_setKeyEnd_self] at hAfter; exact Bool.noConfusion hAfter
      · rw [hasKey_setKeyEnd_ne hEq, hBefore] at hAfter; exact Bool.noConfusion hAfter
    · simp only [htxt, Bool.false_eq_true, ↓reduceIte] at hAfter
      exfalso
      by_cases hEq : ev = u
      · subst ev; rw [hasKey_setKeyEnd_self] at hAfter; exact Bool.noConfusion hAfter
      · rw [hasKey_setKeyEnd_ne hEq, hBefore] at hAfter; exact Bool.noConfusion hAfter
  | none =>
    simp only [hlu] at hAfter
    by_cases hlt : b.docs.length < b.capacity
    · simp only [hlt, ↓reduceIte] at hAfter
      exfalso
      by_cases hEq : ev = u
      · subst ev; rw [hasKey_setKeyEnd_self] at hAfter; exact Bool.noConfusion hAfter
      · rw [hasKey_setKeyEnd_ne hEq, hBefore] at hAfter; exact Bool.noConfusion hAfter
    · simp only [hlt, ↓reduceIte] at hAfter ⊢
      cases hdocs : b.docs with
      | nil =>
        rw [hdocs] at hBefore
        simp [hasKey, lookupKey] at hBefore
      | cons hd rest =>
        rcases hd with ⟨evUri, evDoc⟩
        simp only [hdocs] at hAfter
        have hEvEq : ev = evUri := by
          by_cases hEq : ev = evUri
          · exact hEq
          · exfalso
            have hEvInRest : hasKey ev rest = true := by
              rw [hdocs] at hBefore
              have hbeq : (ev == evUri) = false := beq_false_of_ne hEq
              simpa [hasKey, lookupKey, hbeq] using hBefore
            by_cases hEqU : ev = u
            · subst ev; rw [hasKey_setKeyEnd_self] at hAfter; exact Bool.noConfusion hAfter
            · rw [hasKey_setKeyEnd_ne hEqU, hEvInRest] at hAfter; exact Bool.noConfusion hAfter
        subst hEvEq
        have hEvNeU : ev ≠ u := by
          intro heq
          subst heq
          rw [hdocs] at hlu
          simp [lookupKey] at hlu
        simp only [applyLspNotif]
        refine ⟨by simp, List.mem_append_right _ (by simp), trivial, ?_, ?_⟩
        · rw [hasKey_setKeyEnd_ne hEvNeU, hasKey_eraseKey_self]
        · intro m
          rw [hasKey_purgeUri_ne hEvNeU, hasKey_purgeUri_self]

/--
  Requirement 2a (Single-Query `didClose` Completeness):
  Lifts `syncDoc_eviction_emits_didClose` to `stepQueryDetailed`.
-/
theorem stepQueryDetailed_eviction_emits_didClose (sem : BridgeSemantics) (store : BackingStore)
    {K : Nat} {b : McpLspBridge} (hinv : BridgeInv sem K b) (u : Uri) (m : Method) (ev : Uri)
    (hBefore : hasKey ev b.docs = true)
    (hAfter : hasKey ev (stepQueryDetailed sem store b u m).1.docs = false) :
    let res := stepQueryDetailed sem store b u m
    LspNotif.didClose ev ∈ res.2.2.1 ∧
    LspNotif.didClose ev ∈ res.1.lspLog ∧
    res.2.2.2 = some ev ∧
    hasKey ev res.1.lspOpen = false ∧
    (∀ m', hasKey (ev, m') res.1.respCache = false) := by
  have hinv' := (stepQueryDetailed_preserves_inv sem store hinv u m).1
  unfold stepQueryDetailed at hAfter ⊢
  cases hst : store u with
  | none =>
    simp only [hst] at hAfter
    rw [hBefore] at hAfter
    exact Bool.noConfusion hAfter
  | some text =>
    simp only [hst] at hAfter ⊢
    have hAfterSync : hasKey ev (syncDoc sem b u text).1.docs = false := by
      cases hrc : lookupKey (u, m) (syncDoc sem b u text).1.respCache with
      | none => simpa [hrc] using hAfter
      | some pair =>
        by_cases hheq : pair.1 == sem.hashOf text
        · simpa [hrc, hheq] using hAfter
        · simpa [hrc, hheq] using hAfter
    have hEv := syncDoc_eviction_emits_didClose sem hinv u text ev hBefore hAfterSync
    have hAfterFull : hasKey ev (stepQueryDetailed sem store b u m).1.docs = false := by
      simpa [stepQueryDetailed, hst] using hAfter
    have hRcAll : ∀ m', hasKey (ev, m') (stepQueryDetailed sem store b u m).1.respCache = false := by
      intro m'
      cases hc : hasKey (ev, m') (stepQueryDetailed sem store b u m).1.respCache with
      | false => rfl
      | true =>
        have hIn := hinv'.respSubsetDocs ev m' hc
        rw [hAfterFull] at hIn
        exact Bool.noConfusion hIn
    cases hrc : lookupKey (u, m) (syncDoc sem b u text).1.respCache with
    | none =>
      refine ⟨hEv.1, hEv.2.1, hEv.2.2.1, hEv.2.2.2.1, ?_⟩
      intro m'; simpa [stepQueryDetailed, hst, hrc] using hRcAll m'
    | some pair =>
      by_cases hheq : pair.1 == sem.hashOf text
      · simp only [hheq, ↓reduceIte]
        exact ⟨hEv.1, hEv.2.1, hEv.2.2.1, hEv.2.2.2.1, hEv.2.2.2.2⟩
      · simp only [hheq, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hEv.1, hEv.2.1, hEv.2.2.1, hEv.2.2.2.1, ?_⟩
        intro m'; simpa [stepQueryDetailed, hst, hrc, hheq] using hRcAll m'

/--
  Requirement 2a (Multi-Step `didClose` Completeness):
  Across ANY sequence of `N` queries `qs`, if URI `ev` was open before `runQueries`
  and is no longer open after `runQueries`, then `LspNotif.didClose ev` MUST appear
  in `bFinal.lspLog`, `ev` is closed in `bFinal.lspOpen`, and `ev` has zero entries
  in `bFinal.respCache`.
-/
theorem runQueries_evicted_received_didClose (sem : BridgeSemantics) (store : BackingStore)
    {K : Nat} {b : McpLspBridge} (hinv : BridgeInv sem K b)
    (qs : List (Uri × Method)) (ev : Uri)
    (hBefore : hasKey ev b.docs = true)
    (hAfter : hasKey ev (runQueries sem store b qs).1.docs = false) :
    let bFinal := (runQueries sem store b qs).1
    LspNotif.didClose ev ∈ bFinal.lspLog ∧
    hasKey ev bFinal.lspOpen = false ∧
    (∀ m, hasKey (ev, m) bFinal.respCache = false) := by
  induction qs generalizing b with
  | nil =>
    simp only [runQueries] at hAfter
    rw [hBefore] at hAfter
    exact Bool.noConfusion hAfter
  | cons q rest ih =>
    simp only [runQueries] at hAfter ⊢
    have hinv1 := stepQuery_preserves_inv sem store hinv q
    have hinvF := runQueries_preserves_inv sem store hinv1 rest
    cases hMid : hasKey ev (stepQuery sem store b q).1.docs with
    | false =>
      have hEvStep := stepQueryDetailed_eviction_emits_didClose sem store hinv q.1 q.2 ev hBefore hMid
      have hLogF : LspNotif.didClose ev ∈ (runQueries sem store (stepQuery sem store b q).1 rest).1.lspLog :=
        runQueries_lspLog_mono sem store (stepQuery sem store b q).1 rest
          (LspNotif.didClose ev) hEvStep.2.1
      have hLspF : hasKey ev (runQueries sem store (stepQuery sem store b q).1 rest).1.lspOpen = false := by
        rw [← hinvF.docsLspKeySync]; exact hAfter
      have hRcF : ∀ m, hasKey (ev, m) (runQueries sem store (stepQuery sem store b q).1 rest).1.respCache = false := by
        intro m
        cases hc : hasKey (ev, m) (runQueries sem store (stepQuery sem store b q).1 rest).1.respCache with
        | false => rfl
        | true =>
          have hIn := hinvF.respSubsetDocs ev m hc
          rw [hAfter] at hIn
          exact Bool.noConfusion hIn
      exact ⟨hLogF, hLspF, hRcF⟩
    | true =>
      exact ih hinv1 hMid hAfter

/-- Every URI in `evictedUris` after any sequence of queries received `LspNotif.didClose`. -/
theorem runQueries_all_recorded_evictions_got_didClose (sem : BridgeSemantics) (store : BackingStore)
    {K : Nat} (hK : 0 < K) (qs : List (Uri × Method)) :
    let bFinal := (runQueries sem store (emptyBridge K) qs).1
    ∀ ev, ev ∈ bFinal.evictedUris → LspNotif.didClose ev ∈ bFinal.lspLog :=
  (runQueries_preserves_inv sem store (emptyBridge_inv sem hK) qs).evictedGotDidClose

/-- Helper: `syncDoc` on an absent URI `u` (when `K > 0`) ALWAYS emits `LspNotif.didOpen u text`. -/
theorem syncDoc_absent_emits_didOpen (sem : BridgeSemantics) {K : Nat} {b : McpLspBridge}
    (hinv : BridgeInv sem K b) (u : Uri) (text : DocText)
    (hAbsent : hasKey u b.docs = false) :
    let res := syncDoc sem b u text
    LspNotif.didOpen u text ∈ res.2.1 ∧
    LspNotif.didOpen u text ∈ res.1.lspLog := by
  have hlu : lookupKey u b.docs = none := (hasKey_eq_false_iff u b.docs).mp hAbsent
  unfold syncDoc
  simp only [hlu]
  by_cases hlt : b.docs.length < b.capacity
  · simp only [hlt, ↓reduceIte]
    exact ⟨by simp, List.mem_append_right _ (by simp)⟩
  · simp only [hlt, ↓reduceIte]
    cases hdocs : b.docs with
    | nil =>
      exfalso
      have hpos := hinv.capPos
      have hcap := hinv.capEq
      rw [hdocs, List.length_nil] at hlt
      omega
    | cons hd rest =>
      exact ⟨by simp, List.mem_append_right _ (by simp)⟩

/--
  Requirement 2b (Main End-to-End Theorem — Eviction `didClose` + Seamless Re-Open
  Producing Identical Diagnostics):
  Let `store u = some text`, and start from any valid `McpLspBridge` `b0` with capacity `K > 0`:
    1. Query `(u, m)` on `b0` produces `(b1, r1)` where `r1 = some (sem.computeResp m text)`.
    2. Run ANY sequence of `N` arbitrary queries `qs` on `b1` producing `b2`.
       Suppose `u` was evicted during `qs` (i.e. `hasKey u b2.docs = false`).
       Then:
         - `LspNotif.didClose u ∈ b2.lspLog` (received `didClose`),
         - `hasKey u b2.lspOpen = false` (closed in LSP server),
         - `∀ m', hasKey (u, m') b2.respCache = false` (response cache purged).
    3. Re-query `(u, m)` on `b2` producing `(b3, r2, notifs, _)`.
       Then:
         - `LspNotif.didOpen u text ∈ notifs` (seamlessly re-opens `u` from backing store),
         - `lookupKey u b3.docs = some ⟨sem.hashOf text, text⟩`,
         - `lookupKey u b3.lspOpen = some text`,
         - `r2 = r1` (produces IDENTICAL diagnostics!),
         - `b3.docs.length ≤ K ∧ b3.lspOpen.length ≤ K` (strict `O(1)` bound preserved!).
-/
theorem evict_then_requery_reopens_identical_diagnostics
    (sem : BridgeSemantics) (store : BackingStore)
    {K : Nat} {b0 : McpLspBridge} (hinv0 : BridgeInv sem K b0)
    (u : Uri) (m : Method) (text : DocText) (hStore : store u = some text)
    (qs : List (Uri × Method))
    (hEvicted : hasKey u (runQueries sem store (stepQuery sem store b0 (u, m)).1 qs).1.docs = false) :
    let q1 := stepQuery sem store b0 (u, m)
    let b1 := q1.1
    let r1 := q1.2
    let b2 := (runQueries sem store b1 qs).1
    let q2 := stepQueryDetailed sem store b2 u m
    let b3 := q2.1
    let r2 := q2.2.1
    let notifs := q2.2.2.1
    -- (a) Evicted URI received `didClose`, was closed in `lspOpen`, and purged from `respCache`:
    LspNotif.didClose u ∈ b2.lspLog ∧
    hasKey u b2.lspOpen = false ∧
    (∀ m', hasKey (u, m') b2.respCache = false) ∧
    -- (b) Re-querying seamlessly re-opens via `didOpen` from backing store:
    LspNotif.didOpen u text ∈ notifs ∧
    lookupKey u b3.docs = some ⟨sem.hashOf text, text⟩ ∧
    lookupKey u b3.lspOpen = some text ∧
    -- (c) Produces identical diagnostics:
    r2 = r1 ∧
    r2 = some (sem.computeResp m text) ∧
    -- (d) Strict `O(1)` memory bound preserved:
    b3.docs.length ≤ K ∧
    b3.lspOpen.length ≤ K := by
  have hq1 := stepQueryDetailed_preserves_inv sem store hinv0 u m
  have hinv1 : BridgeInv sem K (stepQuery sem store b0 (u, m)).1 := hq1.1
  have ⟨hr1, hdoc1, _⟩ := hq1.2 text hStore
  have hOpenB1 : hasKey u (stepQuery sem store b0 (u, m)).1.docs = true :=
    (hasKey_eq_true_iff u _).mpr ⟨⟨sem.hashOf text, text⟩, hdoc1⟩
  have hEv := runQueries_evicted_received_didClose sem store hinv1 qs u hOpenB1 hEvicted
  have hinv2 := runQueries_preserves_inv sem store hinv1 qs
  have hq2 := stepQueryDetailed_preserves_inv sem store hinv2 u m
  have hinv3 := hq2.1
  have ⟨hr2, hdoc3, hlsp3⟩ := hq2.2 text hStore
  have hDidOpen : LspNotif.didOpen u text ∈ (stepQueryDetailed sem store
      (runQueries sem store (stepQuery sem store b0 (u, m)).1 qs).1 u m).2.2.1 := by
    have hsyncOpen := (syncDoc_absent_emits_didOpen sem hinv2 u text hEvicted).1
    unfold stepQueryDetailed
    simp only [hStore]
    cases hrc : lookupKey (u, m) (syncDoc sem _ u text).1.respCache with
    | none => exact hsyncOpen
    | some pair =>
      by_cases hheq : pair.1 == sem.hashOf text
      · simp [hheq, hsyncOpen]
      · simp [hheq, hsyncOpen]
  refine ⟨hEv.1, hEv.2.1, hEv.2.2, hDidOpen, hdoc3, hlsp3, ?_, hr2, hinv3.docsBounded, hinv3.lspBounded⟩
  rw [hr2]
  exact hr1.symm

-- ============================================================================
-- Part 6: Kernel-Decidable Negative-Control Counterexamples & Concrete Witnesses
-- ============================================================================

section CounterexamplesAndWitnesses

/-- Concrete deterministic test semantics (`hash(t) = t * 31 + 7`, `diag(m, t) = m * 1000 + t`). -/
private def testSem : BridgeSemantics :=
  { hashOf := fun t => t * 31 + 7
    computeResp := fun m t => m * 1000 + t }

/-- Concrete deterministic backing store mapping every URI `u` to text `u + 100`. -/
private def testStore : BackingStore := fun u => some (u + 100)

/--
  Buggy bridge variant #1: NO LRU eviction (unbounded growth).
  Demonstrates why LRU eviction is strictly required for `O(1)` memory.
-/
private def buggyUnboundedSync (sem : BridgeSemantics) (b : McpLspBridge) (u : Uri) (text : DocText) :
    McpLspBridge :=
  let doc : CachedDoc := ⟨sem.hashOf text, text⟩
  let notif := LspNotif.didOpen u text
  { b with
      docs := setKeyEnd u doc b.docs
      lspOpen := applyLspNotif b.lspOpen notif
      lspLog := b.lspLog ++ [notif] }

/-- Negative Control 1: Without LRU eviction, 3 distinct queries exceed capacity `K = 2`. -/
theorem neg_control_no_eviction_violates_bound :
    let b0 := emptyBridge 2
    let b1 := buggyUnboundedSync testSem b0 1 101
    let b2 := buggyUnboundedSync testSem b1 2 102
    let b3 := buggyUnboundedSync testSem b2 3 103
    ¬ (b3.docs.length ≤ 2 ∧ b3.lspOpen.length ≤ 2) := by
  decide

/--
  Buggy bridge variant #2: Evicts from `docs` on overflow but FORGETS to emit `didClose`
  to the embedded `LspServer`.
-/
private def buggyEvictNoDidClose (sem : BridgeSemantics) (b : McpLspBridge) (u : Uri) (text : DocText) :
    McpLspBridge :=
  let doc : CachedDoc := ⟨sem.hashOf text, text⟩
  match b.docs with
  | [] => { b with docs := [(u, doc)], lspOpen := setKeyEnd u text b.lspOpen }
  | (_, _) :: rest =>
    if b.docs.length < b.capacity then
      { b with docs := setKeyEnd u doc b.docs, lspOpen := setKeyEnd u text b.lspOpen }
    else
      -- BUG: drops LRU head from `docs` without emitting `didClose` to `lspOpen`!
      { b with docs := setKeyEnd u doc rest, lspOpen := setKeyEnd u text b.lspOpen }

/-- Negative Control 2: Forgetting `didClose` leaks `lspOpen` beyond `K = 2` and breaks key sync. -/
theorem neg_control_missing_didClose_leaks_lspOpen :
    let b0 := emptyBridge 2
    let b1 := buggyEvictNoDidClose testSem b0 1 101
    let b2 := buggyEvictNoDidClose testSem b1 2 102
    let b3 := buggyEvictNoDidClose testSem b2 3 103
    b3.docs.length = 2 ∧ ¬ (b3.lspOpen.length ≤ 2) ∧ hasKey 1 b3.docs ≠ hasKey 1 b3.lspOpen := by
  decide

/--
  Buggy bridge variant #3: Evicts from `docs` and `lspOpen`, but FORGETS to purge `respCache`.
-/
private def buggyEvictNoRespPurge (sem : BridgeSemantics) (b : McpLspBridge) (u : Uri) (text : DocText) :
    McpLspBridge :=
  let doc : CachedDoc := ⟨sem.hashOf text, text⟩
  match b.docs with
  | [] => b
  | (evUri, _) :: rest =>
    { b with
        docs := setKeyEnd u doc rest
        lspOpen := setKeyEnd u text (eraseKey evUri b.lspOpen) }

/-- Negative Control 3: Forgetting `respCache` purge leaves orphan entries for evicted URIs. -/
theorem neg_control_missing_resp_purge_leaves_orphan :
    let (b1, _) := stepQuery testSem testStore (emptyBridge 1) (1, 0)
    let b2 := buggyEvictNoRespPurge testSem b1 2 102
    hasKey 1 b2.docs = false ∧ hasKey (1, 0) b2.respCache = true := by
  decide

/--
  Concrete Witness 1 (`K = 2`):
  Query URIs `[1, 2, 3, 4, 1, 2]` with method `0` (`textDocument/diagnostic`):
  - `docs.length = 2 ≤ 2` and `lspOpen.length = 2 ≤ 2`
  - Evicted URIs `1, 2, 3, 4` all received `didClose`
  - Re-querying evicted URI `1` and `2` produces IDENTICAL diagnostics to their first queries!
-/
theorem witness_k2_evict_didClose_and_reopen_identical :
    let qs : List (Uri × Method) := [(1, 0), (2, 0), (3, 0), (4, 0), (1, 0), (2, 0)]
    let (bFinal, resps) := runQueries testSem testStore (emptyBridge 2) qs
    bFinal.docs.length = 2 ∧
    bFinal.lspOpen.length = 2 ∧
    bFinal.evictedUris = [1, 2, 3, 4] ∧
    (LspNotif.didClose 1 ∈ bFinal.lspLog) ∧
    (LspNotif.didClose 2 ∈ bFinal.lspLog) ∧
    (LspNotif.didClose 3 ∈ bFinal.lspLog) ∧
    (LspNotif.didClose 4 ∈ bFinal.lspLog) ∧
    resps = [some 101, some 102, some 103, some 104, some 101, some 102] := by
  decide

/--
  Concrete Witness 2 (`K = 3`, LRU recency refresh):
  Query `[1, 2, 3, 1, 4, 2]`:
  - Touching `1` refreshes `1` to MRU so `2` (not `1`!) is evicted when `4` arrives,
  - `didClose 2` is emitted,
  - Re-querying `2` seamlessly re-opens `2` via `didOpen 2 102` (evicting `3` via `didClose 3`)
    and returns identical diagnostics `some 102`!
-/
theorem witness_k3_lru_refresh_and_reopen :
    let qs : List (Uri × Method) := [(1, 0), (2, 0), (3, 0), (1, 0), (4, 0), (2, 0)]
    let (bFinal, resps) := runQueries testSem testStore (emptyBridge 3) qs
    bFinal.docs.length = 3 ∧
    bFinal.lspOpen.length = 3 ∧
    bFinal.evictedUris = [2, 3] ∧
    (LspNotif.didClose 2 ∈ bFinal.lspLog) ∧
    (LspNotif.didClose 3 ∈ bFinal.lspLog) ∧
    resps = [some 101, some 102, some 103, some 101, some 104, some 102] := by
  decide

end CounterexamplesAndWitnesses

end ZedVerify.McpLruDidCloseBoundedSound
