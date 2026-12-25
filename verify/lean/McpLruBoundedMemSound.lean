/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof:
  Bounded-Memory Open-Document LRU Cache (`cap = 64`), `didClose` Eviction,
  and Re-Open Semantic Transparency for `McpLspBridge`.

  Repository: ZedPL/zedc
  Module: verify/lean/McpLruBoundedMemSound.lean
  Mirrors:
    - zed/selfhost/zedc/mcp_lsp_bridge.zed
    - zed/selfhost/zedc/mcp_lsp_bridge_rpc.zed

  Verification Guarantees (zero external imports — `Init` only; zero `sorry`,
  zero `admit`, zero custom `axiom`, zero `unsafe`, zero `implemented_by`,
  zero `extern`, zero `partial`, zero `native_decide`, zero `Lean.ofReduceBool`;
  verified with `lean --trust=0 -DwarningAsError=true`):

    Part 1 — Keyed LRU Entry List & Structural Primitives (`hasKey`, `lookupKey`,
             `eraseKey`, `NoDupKeys`, `filterOutKey`, cardinality & membership laws)
    Part 2 — `McpLspBridge` Formal Operational Model (`DEFAULT_LRU_CAP = 64`,
             `LspNotif` trace, `didOpen`/`didChange`/`didClose` transitions,
             `openDocs` LRU queue, `lspOpen` server mirror, `respCache` response cache,
             `invalidateFile`, `queryDoc`, and `runQueries`)
    Part 3 — Core Bridge Invariant `BridgeInv` & Single-Step Preservation
             (`|openDocs| ≤ cap`, `NoDupKeys`, `lspOpen` exact mirror,
             cache-store coherence, `respCache` coherence, balanced open/close trace)
    Part 4 — Universal Bounded Memory for ANY Finite Sequence of `N` Queries
             (arbitrary `cap ≥ 1`, specialized to `cap = 64`, arbitrary `N` distinct
             URIs, plus `respCache` `≤ cap * M` bound)
    Part 5 — Eviction `didClose` Completeness & Balanced Protocol Lifecycle
             (every evicted URI received `didClose`, exact open/close accounting,
             and `N > cap` distinct-query eviction guarantee)
    Part 6 — Re-Open Transparency & Observational Equivalence with Ideal Unbounded
             Oracle (re-accessing any evicted URI yields identical semantic results;
             post-mutation invalidation freshness)
    Part 7 — Fail-Closed Negative Controls & Concrete Kernel-Checked Witnesses
-/

namespace ZedVerify.McpLruBoundedMemSound

-- ============================================================================
-- Part 1: Keyed LRU List Primitives & Structural Lemmas
-- ============================================================================

section KeyedList

variable {K V : Type} [DecidableEq K]

/-- Lookup the first value associated with key `k`. -/
def lookupKey (k : K) : List (K × V) → Option V
  | [] => none
  | (k', v) :: rest => if k = k' then some v else lookupKey k rest

/-- Boolean membership test for key `k`. -/
def hasKey (k : K) (xs : List (K × V)) : Bool :=
  (lookupKey k xs).isSome

/-- Remove all entries matching key `k`, preserving relative order of other keys. -/
def eraseKey (k : K) : List (K × V) → List (K × V)
  | [] => []
  | (k', v) :: rest => if k = k' then eraseKey k rest else (k', v) :: eraseKey k rest

/-- Structural invariant: every key appears at most once. -/
def NoDupKeys : List (K × V) → Prop
  | [] => True
  | (k, _) :: rest => hasKey k rest = false ∧ NoDupKeys rest

/-- Promote or insert `(k, v)` at the tail (Most Recently Used position). -/
def pushMru (k : K) (v : V) (xs : List (K × V)) : List (K × V) :=
  eraseKey k xs ++ [(k, v)]

theorem lookupKey_nil (k : K) : lookupKey k ([] : List (K × V)) = none := rfl

theorem hasKey_nil (k : K) : hasKey k ([] : List (K × V)) = false := rfl

theorem lookupKey_cons_eq (k : K) (v : V) (rest : List (K × V)) :
    lookupKey k ((k, v) :: rest) = some v := by
  simp [lookupKey]

theorem lookupKey_cons_ne {k k' : K} (hne : k ≠ k') (v : V) (rest : List (K × V)) :
    lookupKey k ((k', v) :: rest) = lookupKey k rest := by
  simp [lookupKey, hne]

theorem hasKey_cons_eq (k : K) (v : V) (rest : List (K × V)) :
    hasKey k ((k, v) :: rest) = true := by
  simp [hasKey, lookupKey]

theorem hasKey_cons_ne {k k' : K} (hne : k ≠ k') (v : V) (rest : List (K × V)) :
    hasKey k ((k', v) :: rest) = hasKey k rest := by
  simp [hasKey, lookupKey, hne]

theorem hasKey_iff_exists_lookup (k : K) (xs : List (K × V)) :
    hasKey k xs = true ↔ ∃ v, lookupKey k xs = some v := by
  unfold hasKey
  cases h : lookupKey k xs with
  | none => simp
  | some v => simp

theorem hasKey_false_iff_lookup_none (k : K) (xs : List (K × V)) :
    hasKey k xs = false ↔ lookupKey k xs = none := by
  unfold hasKey
  cases h : lookupKey k xs with
  | none => simp
  | some v => simp

theorem lookupKey_erase_eq (k : K) (xs : List (K × V)) :
    lookupKey k (eraseKey k xs) = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    by_cases h : k = k'
    · subst h; simp [eraseKey, ih]
    · simp [eraseKey, lookupKey, h, ih]

theorem hasKey_erase_eq (k : K) (xs : List (K × V)) :
    hasKey k (eraseKey k xs) = false := by
  rw [hasKey_false_iff_lookup_none]
  exact lookupKey_erase_eq k xs

theorem lookupKey_erase_ne {k k0 : K} (hne : k ≠ k0) (xs : List (K × V)) :
    lookupKey k (eraseKey k0 xs) = lookupKey k xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    by_cases h0 : k0 = k'
    · subst h0
      simp [eraseKey, lookupKey, hne, ih]
    · by_cases h1 : k = k'
      · subst h1
        simp [eraseKey, lookupKey, h0]
      · simp [eraseKey, lookupKey, h0, h1, ih]

theorem hasKey_erase_ne {k k0 : K} (hne : k ≠ k0) (xs : List (K × V)) :
    hasKey k (eraseKey k0 xs) = hasKey k xs := by
  unfold hasKey
  rw [lookupKey_erase_ne hne]

theorem lookupKey_append_left {k : K} {xs ys : List (K × V)} {v : V}
    (h : lookupKey k xs = some v) :
    lookupKey k (xs ++ ys) = some v := by
  induction xs with
  | nil => simp [lookupKey] at h
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases heq : k = k'
    · subst heq
      simp [lookupKey] at h ⊢
      exact h
    · simp [lookupKey, heq] at h ⊢
      exact ih h

theorem lookupKey_append_none {k : K} {xs ys : List (K × V)}
    (h : lookupKey k xs = none) :
    lookupKey k (xs ++ ys) = lookupKey k ys := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases heq : k = k'
    · subst heq; simp [lookupKey] at h
    · simp [lookupKey, heq] at h ⊢
      exact ih h

theorem lookupKey_pushMru_eq (k : K) (v : V) (xs : List (K × V)) :
    lookupKey k (pushMru k v xs) = some v := by
  unfold pushMru
  rw [lookupKey_append_none (lookupKey_erase_eq k xs)]
  simp [lookupKey]

theorem lookupKey_pushMru_ne {k k0 : K} (hne : k ≠ k0) (v : V) (xs : List (K × V)) :
    lookupKey k (pushMru k0 v xs) = lookupKey k xs := by
  unfold pushMru
  cases h : lookupKey k (eraseKey k0 xs) with
  | some w =>
    rw [lookupKey_append_left h]
    rw [lookupKey_erase_ne hne] at h
    exact h.symm
  | none =>
    rw [lookupKey_append_none h]
    rw [lookupKey_erase_ne hne] at h
    simp [lookupKey, hne, h]

theorem hasKey_pushMru_eq (k : K) (v : V) (xs : List (K × V)) :
    hasKey k (pushMru k v xs) = true := by
  unfold hasKey
  rw [lookupKey_pushMru_eq]
  rfl

theorem hasKey_pushMru_ne {k k0 : K} (hne : k ≠ k0) (v : V) (xs : List (K × V)) :
    hasKey k (pushMru k0 v xs) = hasKey k xs := by
  unfold hasKey
  rw [lookupKey_pushMru_ne hne]

theorem eraseKey_nodup (k : K) (xs : List (K × V)) (hnd : NoDupKeys xs) :
    NoDupKeys (eraseKey k xs) := by
  induction xs with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    rcases hnd with ⟨hnot, hnd_tl⟩
    by_cases h : k = k'
    · subst h
      simp [eraseKey]
      exact ih hnd_tl
    · simp [eraseKey, h]
      refine ⟨?_, ih hnd_tl⟩
      rw [hasKey_erase_ne (Ne.symm h)]
      exact hnot

theorem nodup_append_singleton (k : K) (v : V) (xs : List (K × V))
    (hnd : NoDupKeys xs) (habs : hasKey k xs = false) :
    NoDupKeys (xs ++ [(k, v)]) := by
  induction xs with
  | nil =>
    simp [NoDupKeys, hasKey, lookupKey]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    rcases hnd with ⟨hnot, hnd_tl⟩
    have hne : k ≠ k' := by
      intro heq
      subst heq
      rw [hasKey_cons_eq] at habs
      contradiction
    rw [hasKey_cons_ne hne] at habs
    simp only [List.cons_append, NoDupKeys]
    refine ⟨?_, ih hnd_tl habs⟩
    rw [hasKey_false_iff_lookup_none] at hnot ⊢
    rw [lookupKey_append_none hnot]
    simp [lookupKey, Ne.symm hne]

theorem pushMru_nodup (k : K) (v : V) (xs : List (K × V)) (hnd : NoDupKeys xs) :
    NoDupKeys (pushMru k v xs) :=
  nodup_append_singleton k v (eraseKey k xs) (eraseKey_nodup k xs hnd) (hasKey_erase_eq k xs)

theorem eraseKey_length_le (k : K) (xs : List (K × V)) :
    (eraseKey k xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [eraseKey]
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    by_cases h : k = k'
    · subst h; simp [eraseKey]; omega
    · simp [eraseKey, h]; omega

theorem eraseKey_length_of_hasKey_true (k : K) (xs : List (K × V))
    (hnd : NoDupKeys xs) (hhas : hasKey k xs = true) :
    (eraseKey k xs).length + 1 = xs.length := by
  induction xs with
  | nil => simp [hasKey, lookupKey] at hhas
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    rcases hnd with ⟨hnot, hnd_tl⟩
    by_cases h : k = k'
    · subst h
      simp only [eraseKey, ↓reduceIte, List.length_cons]
      have hsame : eraseKey k tl = tl := by
        clear ih hhas
        induction tl with
        | nil => rfl
        | cons hd2 tl2 ih2 =>
          rcases hd2 with ⟨k2, v2⟩
          rcases hnd_tl with ⟨_, hnd_tl2⟩
          have hne2 : k ≠ k2 := by
            intro heq; subst heq; rw [hasKey_cons_eq] at hnot; contradiction
          rw [hasKey_cons_ne hne2] at hnot
          simp [eraseKey, hne2, ih2 hnd_tl2 hnot]
      rw [hsame]
    · rw [hasKey_cons_ne h] at hhas
      simp only [eraseKey, h, ↓reduceIte, List.length_cons]
      have := ih hnd_tl hhas
      omega

theorem eraseKey_eq_of_hasKey_false (k : K) (xs : List (K × V))
    (habs : hasKey k xs = false) :
    eraseKey k xs = xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    have hne : k ≠ k' := by
      intro heq; subst heq; rw [hasKey_cons_eq] at habs; contradiction
    rw [hasKey_cons_ne hne] at habs
    simp [eraseKey, hne, ih habs]

theorem pushMru_length_of_hasKey_true (k : K) (v : V) (xs : List (K × V))
    (hnd : NoDupKeys xs) (hhas : hasKey k xs = true) :
    (pushMru k v xs).length = xs.length := by
  unfold pushMru
  rw [List.length_append, List.length_singleton]
  exact eraseKey_length_of_hasKey_true k xs hnd hhas

theorem pushMru_length_of_hasKey_false (k : K) (v : V) (xs : List (K × V))
    (habs : hasKey k xs = false) :
    (pushMru k v xs).length = xs.length + 1 := by
  unfold pushMru
  rw [eraseKey_eq_of_hasKey_false k xs habs, List.length_append, List.length_singleton]

end KeyedList

-- ============================================================================
-- Part 2: `McpLspBridge` Operational Model (`cap = 64` LRU + LSP Protocol)
-- ============================================================================

/-- Document URI identifier (abstracted cleanly as `Nat` for zero-import decidability). -/
abbrev Uri := Nat

/-- Document source content (abstracted as `Nat` hash/content token). -/
abbrev Content := Nat

/-- LSP query method identifier (e.g., diagnostics, hover, goto-def, symbols). -/
abbrev Method := Nat

/-- LSP semantic query response value. -/
abbrev Resp := Nat

/-- Default LRU open-document capacity for `McpLspBridge`. -/
def DEFAULT_LRU_CAP : Nat := 64

/-- LSP textDocument lifecycle notifications emitted by `McpLspBridge`. -/
inductive LspNotif where
  | didOpen (u : Uri) (c : Content)
  | didChange (u : Uri) (c : Content)
  | didClose (u : Uri)
  deriving DecidableEq, Repr

/-- Backing file store (virtual files / workspace disk): total map `Uri → Content`. -/
abbrev BackingStore := Uri → Content

/-- Pure deterministic LSP semantic evaluator `Content → Method → Resp`. -/
abbrev SemEval := Content → Method → Resp

/-- Bridge operations issued by MCP clients or file-mutation hooks. -/
inductive BridgeOp where
  | query (u : Uri) (m : Method)
  | invalidate (u : Uri)
  | close (u : Uri)
  deriving DecidableEq, Repr

/-- Apply a single LSP notification to the server's open-document table. -/
def applyNotif (lspOpen : List (Uri × Content)) : LspNotif → List (Uri × Content)
  | .didOpen u c => pushMru u c lspOpen
  | .didChange u c => pushMru u c lspOpen
  | .didClose u => eraseKey u lspOpen

/-- Remove all cached responses belonging to URI `u` (mirrors `retain_resp_cache_without_uri`). -/
def dropRespForUri (u : Uri) : List ((Uri × Method) × Resp) → List ((Uri × Method) × Resp)
  | [] => []
  | ((u', m), r) :: rest =>
      if u = u' then dropRespForUri u rest else ((u', m), r) :: dropRespForUri u rest

/-- Full state of `McpLspBridge` with LRU open-document cache and LSP server mirror. -/
structure BridgeState where
  /-- LRU-ordered open documents (head = Least Recently Used, tail = Most Recently Used). -/
  openDocs : List (Uri × Content)
  /-- Live LSP server's open-document table (updated solely via `LspNotif`). -/
  lspOpen : List (Uri × Content)
  /-- Document-level LSP response cache keyed by `(Uri, Method)`. -/
  respCache : List ((Uri × Method) × Resp)
  /-- Chronological log of all LSP notifications emitted (`didOpen`/`didChange`/`didClose`). -/
  trace : List LspNotif
  /-- Chronological log of all URIs evicted due to LRU capacity overflow. -/
  evicted : List Uri

/-- Initial empty `McpLspBridge` state. -/
def BridgeState.empty : BridgeState :=
  { openDocs := [], lspOpen := [], respCache := [], trace := [], evicted := [] }

/-- Emit one notification into `lspOpen` and `trace`. -/
def emitNotif (st : BridgeState) (n : LspNotif) : BridgeState :=
  { st with
    lspOpen := applyNotif st.lspOpen n
    trace := st.trace ++ [n] }

/-- Evict the least-recently-used document (list head) if `openDocs.length ≥ cap`. -/
def evictIfFull (cap : Nat) (st : BridgeState) : BridgeState :=
  if st.openDocs.length ≥ cap then
    match st.openDocs with
    | [] => st
    | (lruUri, _) :: rest =>
        let st1 : BridgeState :=
          { st with
            openDocs := rest
            respCache := dropRespForUri lruUri st.respCache
            evicted := st.evicted ++ [lruUri] }
        emitNotif st1 (.didClose lruUri)
  else
    st

/-- Synchronize document `u` from `store` into `McpLspBridge` (LRU hit / change / miss+evict). -/
def syncDoc (cap : Nat) (store : BackingStore) (st : BridgeState) (u : Uri) : BridgeState :=
  let c := store u
  match lookupKey u st.openDocs with
  | some cached =>
      if cached = c then
        -- Cache hit with unchanged content: promote to MRU, no LSP notification needed.
        { st with openDocs := pushMru u c st.openDocs }
      else
        -- Already open but content changed: send `didChange`, invalidate respCache for `u`.
        let st1 : BridgeState :=
          { st with
            openDocs := pushMru u c st.openDocs
            respCache := dropRespForUri u st.respCache }
        emitNotif st1 (.didChange u c)
  | none =>
      -- Cache miss: evict LRU if at capacity (sending `didClose`), then open via `didOpen`.
      let stEv := evictIfFull cap st
      let st1 : BridgeState :=
        { stEv with
          openDocs := pushMru u c stEv.openDocs
          respCache := dropRespForUri u stEv.respCache }
      emitNotif st1 (.didOpen u c)

/-- Query semantic method `m` on document `u`, populating `respCache` after `syncDoc`. -/
def queryDoc (cap : Nat) (store : BackingStore) (sem : SemEval) (st : BridgeState)
    (u : Uri) (m : Method) : BridgeState × Resp :=
  let st1 := syncDoc cap store st u
  match lookupKey (u, m) st1.respCache with
  | some r => (st1, r)
  | none =>
      let r := sem (store u) m
      let st2 := { st1 with respCache := pushMru (u, m) r st1.respCache }
      (st2, r)

/-- Explicit document invalidation (e.g. after `patch_apply`): drop stale responses and sync if open. -/
def invalidateDoc (store : BackingStore) (st : BridgeState) (u : Uri) : BridgeState :=
  let c := store u
  match lookupKey u st.openDocs with
  | some _ =>
      let st1 : BridgeState :=
        { st with
          openDocs := pushMru u c st.openDocs
          respCache := dropRespForUri u st.respCache }
      emitNotif st1 (.didChange u c)
  | none =>
      { st with respCache := dropRespForUri u st.respCache }

/-- Explicit close of document `u` (if currently open, sends `didClose` and drops cache). -/
def closeDoc (st : BridgeState) (u : Uri) : BridgeState :=
  if hasKey u st.openDocs then
    let st1 : BridgeState :=
      { st with
        openDocs := eraseKey u st.openDocs
        respCache := dropRespForUri u st.respCache }
    emitNotif st1 (.didClose u)
  else
    st

/-- Execute one bridge operation. -/
def stepOp (cap : Nat) (store : BackingStore) (sem : SemEval) (st : BridgeState) :
    BridgeOp → BridgeState
  | .query u m => (queryDoc cap store sem st u m).1
  | .invalidate u => invalidateDoc store st u
  | .close u => closeDoc st u

/-- Execute any finite sequence of document queries `(Uri × Method)`. -/
def runQueries (cap : Nat) (store : BackingStore) (sem : SemEval) (st : BridgeState) :
    List (Uri × Method) → BridgeState
  | [] => st
  | (u, m) :: rest => runQueries cap store sem (queryDoc cap store sem st u m).1 rest

/-- Execute any finite sequence of mixed `BridgeOp`s. -/
def runOps (cap : Nat) (store : BackingStore) (sem : SemEval) (st : BridgeState) :
    List BridgeOp → BridgeState
  | [] => st
  | op :: rest => runOps cap store sem (stepOp cap store sem st op) rest

-- ============================================================================
-- Part 3: Helper Lemmas on `dropRespForUri`, Trace Accounting, & `BridgeInv`
-- ============================================================================

/-- Count `didOpen u` notifications in a trace. -/
def countDidOpen (u : Uri) : List LspNotif → Nat
  | [] => 0
  | .didOpen u' _ :: rest => (if u = u' then 1 else 0) + countDidOpen u rest
  | _ :: rest => countDidOpen u rest

/-- Count `didClose u` notifications in a trace. -/
def countDidClose (u : Uri) : List LspNotif → Nat
  | [] => 0
  | .didClose u' :: rest => (if u = u' then 1 else 0) + countDidClose u rest
  | _ :: rest => countDidClose u rest

theorem countDidOpen_append (u : Uri) (t1 t2 : List LspNotif) :
    countDidOpen u (t1 ++ t2) = countDidOpen u t1 + countDidOpen u t2 := by
  induction t1 with
  | nil => simp [countDidOpen]
  | cons n rest ih =>
    cases n <;> simp [countDidOpen, ih, Nat.add_assoc]

theorem countDidClose_append (u : Uri) (t1 t2 : List LspNotif) :
    countDidClose u (t1 ++ t2) = countDidClose u t1 + countDidClose u t2 := by
  induction t1 with
  | nil => simp [countDidClose]
  | cons n rest ih =>
    cases n <;> simp [countDidClose, ih, Nat.add_assoc]

theorem mem_didClose_of_count_pos {u : Uri} {t : List LspNotif}
    (h : countDidClose u t ≥ 1) :
    LspNotif.didClose u ∈ t := by
  induction t with
  | nil => simp [countDidClose] at h
  | cons n rest ih =>
    cases n with
    | didOpen _ _ =>
      simp [countDidClose] at h
      exact List.mem_cons_of_mem _ (ih h)
    | didChange _ _ =>
      simp [countDidClose] at h
      exact List.mem_cons_of_mem _ (ih h)
    | didClose u' =>
      by_cases heq : u = u'
      · subst heq; exact List.mem_cons_self
      · simp [countDidClose, heq] at h
        exact List.mem_cons_of_mem _ (ih h)

theorem lookupKey_dropResp_eq (u : Uri) (m : Method)
    (rc : List ((Uri × Method) × Resp)) :
    lookupKey (u, m) (dropRespForUri u rc) = none := by
  induction rc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨u', m'⟩, r⟩
    by_cases h : u = u'
    · subst h; simp [dropRespForUri, ih]
    · have hpair : (u, m) ≠ (u', m') := by
        intro heq; cases heq; exact h rfl
      simp [dropRespForUri, lookupKey, h, hpair, ih]

theorem lookupKey_dropResp_ne {u u0 : Uri} (hne : u ≠ u0) (m : Method)
    (rc : List ((Uri × Method) × Resp)) :
    lookupKey (u, m) (dropRespForUri u0 rc) = lookupKey (u, m) rc := by
  induction rc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨u', m'⟩, r⟩
    by_cases h0 : u0 = u'
    · subst h0
      have hpair : (u, m) ≠ (u0, m') := by
        intro heq; cases heq; exact hne rfl
      simp [dropRespForUri, lookupKey, hpair, ih]
    · by_cases hpair : (u, m) = (u', m')
      · simp [dropRespForUri, lookupKey, h0, hpair]
      · simp [dropRespForUri, lookupKey, h0, hpair, ih]

theorem dropResp_nodup (u : Uri) (rc : List ((Uri × Method) × Resp))
    (hnd : NoDupKeys rc) :
    NoDupKeys (dropRespForUri u rc) := by
  induction rc with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨⟨u', m'⟩, r⟩
    rcases hnd with ⟨hnot, hnd_tl⟩
    by_cases h : u = u'
    · subst h; simp [dropRespForUri]; exact ih hnd_tl
    · simp only [dropRespForUri, h, ↓reduceIte, NoDupKeys]
      refine ⟨?_, ih hnd_tl⟩
      rw [hasKey_false_iff_lookup_none] at hnot ⊢
      rw [lookupKey_dropResp_ne (Ne.symm h)]
      exact hnot

/-- Every entry in `respCache` belongs to a currently open URI and matches `sem (store u) m`. -/
def RespCacheCoherent (store : BackingStore) (sem : SemEval)
    (openDocs : List (Uri × Content)) (rc : List ((Uri × Method) × Resp)) : Prop :=
  ∀ u m r, lookupKey (u, m) rc = some r →
    hasKey u openDocs = true ∧ r = sem (store u) m

/-- Core structural & semantic invariant of `McpLspBridge`. -/
structure BridgeInv (cap : Nat) (store : BackingStore) (sem : SemEval) (st : BridgeState) : Prop where
  /-- Capacity is positive (`cap ≥ 1`). -/
  cap_pos : cap ≥ 1
  /-- Open-document cache never exceeds capacity `cap`. -/
  len_le_cap : st.openDocs.length ≤ cap
  /-- No duplicate URIs in `openDocs`. -/
  open_nodup : NoDupKeys st.openDocs
  /-- No duplicate URIs in `lspOpen`. -/
  lsp_nodup : NoDupKeys st.lspOpen
  /-- Exact 1-to-1 key/content coherence between `openDocs` and `lspOpen`. -/
  lsp_sync : ∀ u, lookupKey u st.lspOpen = lookupKey u st.openDocs
  /-- Every open document's cached content matches the backing store. -/
  store_sync : ∀ u c, lookupKey u st.openDocs = some c → c = store u
  /-- No duplicate `(Uri, Method)` entries in `respCache`. -/
  resp_nodup : NoDupKeys st.respCache
  /-- Every cached LSP response belongs to an open URI and equals `sem (store u) m`. -/
  resp_coherent : RespCacheCoherent store sem st.openDocs st.respCache
  /-- Exact balanced open/close accounting in the LSP notification trace. -/
  trace_balanced : ∀ u,
    countDidOpen u st.trace =
      countDidClose u st.trace + (if hasKey u st.openDocs then 1 else 0)
  /-- Every URI recorded in `evicted` received a `didClose` notification in `trace`. -/
  evicted_closed : ∀ u, u ∈ st.evicted → LspNotif.didClose u ∈ st.trace

/-- Empty bridge satisfies `BridgeInv` for any `cap ≥ 1`. -/
theorem bridgeInv_empty (cap : Nat) (hcap : cap ≥ 1) (store : BackingStore) (sem : SemEval) :
    BridgeInv cap store sem BridgeState.empty where
  cap_pos := hcap
  len_le_cap := by simp [BridgeState.empty]
  open_nodup := by simp [BridgeState.empty, NoDupKeys]
  lsp_nodup := by simp [BridgeState.empty, NoDupKeys]
  lsp_sync := fun _ => rfl
  store_sync := fun _ _ h => by simp [BridgeState.empty, lookupKey] at h
  resp_nodup := by simp [BridgeState.empty, NoDupKeys]
  resp_coherent := fun _ _ _ h => by simp [BridgeState.empty, lookupKey] at h
  trace_balanced := fun _ => by simp [BridgeState.empty, countDidOpen, countDidClose, hasKey, lookupKey]
  evicted_closed := fun _ h => by simp [BridgeState.empty] at h

/-- `evictIfFull` preserves `BridgeInv` and guarantees strictly `< cap` open docs when `cap ≥ 1`. -/
theorem evictIfFull_inv (cap : Nat) (store : BackingStore) (sem : SemEval)
    (st : BridgeState) (hinv : BridgeInv cap store sem st) :
    BridgeInv cap store sem (evictIfFull cap st) ∧
    (evictIfFull cap st).openDocs.length < cap := by
  unfold evictIfFull
  by_cases hfull : st.openDocs.length ≥ cap
  · simp only [hfull, ↓reduceIte]
    cases hopen : st.openDocs with
    | nil =>
      have := hinv.cap_pos
      rw [hopen] at hfull
      simp at hfull
      omega
    | cons hd rest =>
      rcases hd with ⟨lruUri, lruContent⟩
      have hnd_open := hinv.open_nodup
      rw [hopen] at hnd_open
      rcases hnd_open with ⟨hlru_not_in_rest, hrest_nodup⟩
      have hlen_le := hinv.len_le_cap
      rw [hopen, List.length_cons] at hlen_le
      have hrest_lt : rest.length < cap := by omega
      dsimp only [emitNotif]
      refine ⟨?_, hrest_lt⟩
      refine
        { cap_pos := hinv.cap_pos
          len_le_cap := by dsimp only; omega
          open_nodup := hrest_nodup
          lsp_nodup := eraseKey_nodup lruUri st.lspOpen hinv.lsp_nodup
          lsp_sync := ?_
          store_sync := ?_
          resp_nodup := dropResp_nodup lruUri st.respCache hinv.resp_nodup
          resp_coherent := ?_
          trace_balanced := ?_
          evicted_closed := ?_ }
      · intro u
        simp only [applyNotif]
        by_cases hu : u = lruUri
        · subst hu
          rw [lookupKey_erase_eq]
          rw [hasKey_false_iff_lookup_none] at hlru_not_in_rest
          exact hlru_not_in_rest.symm
        · rw [lookupKey_erase_ne hu, hinv.lsp_sync u, hopen, lookupKey_cons_ne hu]
      · intro u c hlu
        have hne : u ≠ lruUri := by
          intro heq; subst heq
          rw [hasKey_false_iff_lookup_none] at hlru_not_in_rest
          rw [hlru_not_in_rest] at hlu
          contradiction
        have hlu' : lookupKey u st.openDocs = some c := by
          rw [hopen, lookupKey_cons_ne hne]; exact hlu
        exact hinv.store_sync u c hlu'
      · intro u m r hlu
        by_cases hu : u = lruUri
        · subst hu
          rw [lookupKey_dropResp_eq] at hlu
          contradiction
        · rw [lookupKey_dropResp_ne hu] at hlu
          have ⟨hhas, hsem⟩ := hinv.resp_coherent u m r hlu
          rw [hopen, hasKey_cons_ne hu] at hhas
          exact ⟨hhas, hsem⟩
      · intro u
        dsimp only
        rw [countDidOpen_append, countDidClose_append]
        have hbal := hinv.trace_balanced u
        rw [hopen] at hbal
        by_cases hu : u = lruUri
        · subst hu
          simp [countDidOpen, countDidClose, hasKey_cons_eq, hlru_not_in_rest] at hbal ⊢
          omega
        · simp [countDidOpen, countDidClose, hu, hasKey_cons_ne hu] at hbal ⊢
          exact hbal
      · intro u hu_mem
        simp only [List.mem_append, List.mem_singleton] at hu_mem ⊢
        cases hu_mem with
        | inl hprev => exact Or.inl (hinv.evicted_closed u hprev)
        | inr heq => subst heq; exact Or.inr rfl
  · simp only [hfull, ↓reduceIte]
    exact ⟨hinv, by omega⟩

/-- `syncDoc` preserves `BridgeInv` and guarantees `u` is open with content `store u`. -/
theorem syncDoc_inv (cap : Nat) (store : BackingStore) (sem : SemEval)
    (st : BridgeState) (hinv : BridgeInv cap store sem st) (u : Uri) :
    BridgeInv cap store sem (syncDoc cap store st u) ∧
    lookupKey u (syncDoc cap store st u).openDocs = some (store u) := by
  unfold syncDoc
  cases hlu : lookupKey u st.openDocs with
  | some cached =>
    have hhas : hasKey u st.openDocs = true := by
      rw [hasKey_iff_exists_lookup]; exact ⟨cached, hlu⟩
    have hcached_eq : cached = store u := hinv.store_sync u cached hlu
    simp only [hcached_eq, ↓reduceIte]
    refine ⟨?_, lookupKey_pushMru_eq u (store u) st.openDocs⟩
    refine
      { cap_pos := hinv.cap_pos
        len_le_cap := by
          rw [pushMru_length_of_hasKey_true u (store u) st.openDocs hinv.open_nodup hhas]
          exact hinv.len_le_cap
        open_nodup := pushMru_nodup u (store u) st.openDocs hinv.open_nodup
        lsp_nodup := hinv.lsp_nodup
        lsp_sync := ?_
        store_sync := ?_
        resp_nodup := hinv.resp_nodup
        resp_coherent := ?_
        trace_balanced := ?_
        evicted_closed := hinv.evicted_closed }
    · intro u'
      by_cases heq : u' = u
      · subst heq
        rw [lookupKey_pushMru_eq, hinv.lsp_sync u', hlu, hcached_eq]
      · rw [lookupKey_pushMru_ne heq, hinv.lsp_sync u']
    · intro u' c hlu'
      by_cases heq : u' = u
      · subst heq
        rw [lookupKey_pushMru_eq] at hlu'
        cases hlu'; rfl
      · rw [lookupKey_pushMru_ne heq] at hlu'
        exact hinv.store_sync u' c hlu'
    · intro u' m r hlr
      have ⟨hhas', hsem⟩ := hinv.resp_coherent u' m r hlr
      refine ⟨?_, hsem⟩
      by_cases heq : u' = u
      · subst heq; exact hasKey_pushMru_eq u' (store u') st.openDocs
      · rw [hasKey_pushMru_ne heq]; exact hhas'
    · intro u'
      have hbal := hinv.trace_balanced u'
      by_cases heq : u' = u
      · subst heq
        dsimp only
        rw [hasKey_pushMru_eq]
        rw [hhas] at hbal
        exact hbal
      · dsimp only
        rw [hasKey_pushMru_ne heq]
        exact hbal
  | none =>
    have ⟨hinv_ev, hlt_ev⟩ := evictIfFull_inv cap store sem st hinv
    have habs_ev : hasKey u (evictIfFull cap st).openDocs = false := by
      rw [hasKey_false_iff_lookup_none]
      -- If u was not in st.openDocs, evictIfFull can only remove the head, so u is still absent.
      unfold evictIfFull
      by_cases hfull : st.openDocs.length ≥ cap
      · simp only [hfull, ↓reduceIte]
        cases hopen : st.openDocs with
        | nil => dsimp only; rw [hopen] at hlu; rw [hopen]; exact hlu
        | cons hd rest =>
          rcases hd with ⟨lruUri, lruContent⟩
          simp only [emitNotif]
          rw [hopen] at hlu
          by_cases heq : u = lruUri
          · subst heq; simp [lookupKey] at hlu
          · simp [lookupKey, heq] at hlu; exact hlu
      · simp only [hfull, ↓reduceIte]; exact hlu
    refine ⟨?_, lookupKey_pushMru_eq u (store u) (evictIfFull cap st).openDocs⟩
    refine
      { cap_pos := hinv_ev.cap_pos
        len_le_cap := by
          simp only [emitNotif]
          rw [pushMru_length_of_hasKey_false u (store u) (evictIfFull cap st).openDocs habs_ev]
          omega
        open_nodup := pushMru_nodup u (store u) (evictIfFull cap st).openDocs hinv_ev.open_nodup
        lsp_nodup := pushMru_nodup u (store u) (evictIfFull cap st).lspOpen hinv_ev.lsp_nodup
        lsp_sync := ?_
        store_sync := ?_
        resp_nodup := dropResp_nodup u (evictIfFull cap st).respCache hinv_ev.resp_nodup
        resp_coherent := ?_
        trace_balanced := ?_
        evicted_closed := ?_ }
    · intro u'
      simp only [emitNotif, applyNotif]
      by_cases heq : u' = u
      · subst heq; rw [lookupKey_pushMru_eq, lookupKey_pushMru_eq]
      · rw [lookupKey_pushMru_ne heq, lookupKey_pushMru_ne heq, hinv_ev.lsp_sync u']
    · intro u' c hlu'
      simp only [emitNotif] at hlu'
      by_cases heq : u' = u
      · subst heq; rw [lookupKey_pushMru_eq] at hlu'; cases hlu'; rfl
      · rw [lookupKey_pushMru_ne heq] at hlu'; exact hinv_ev.store_sync u' c hlu'
    · intro u' m r hlr
      simp only [emitNotif] at hlr ⊢
      by_cases heq : u' = u
      · subst heq; rw [lookupKey_dropResp_eq] at hlr; contradiction
      · rw [lookupKey_dropResp_ne heq] at hlr
        have ⟨hhas', hsem⟩ := hinv_ev.resp_coherent u' m r hlr
        rw [hasKey_pushMru_ne heq]
        exact ⟨hhas', hsem⟩
    · intro u'
      simp only [emitNotif]
      rw [countDidOpen_append, countDidClose_append]
      have hbal := hinv_ev.trace_balanced u'
      by_cases heq : u' = u
      · subst heq
        simp [countDidOpen, countDidClose, hasKey_pushMru_eq, habs_ev] at hbal ⊢
        omega
      · simp [countDidOpen, countDidClose, heq, hasKey_pushMru_ne heq] at hbal ⊢
        exact hbal
    · intro u' hu_mem
      simp only [emitNotif, List.mem_append] at hu_mem ⊢
      exact Or.inl (hinv_ev.evicted_closed u' hu_mem)

/-- `queryDoc` preserves `BridgeInv` and always returns the exact semantic result `sem (store u) m`. -/
theorem queryDoc_inv_and_result (cap : Nat) (store : BackingStore) (sem : SemEval)
    (st : BridgeState) (hinv : BridgeInv cap store sem st) (u : Uri) (m : Method) :
    BridgeInv cap store sem (queryDoc cap store sem st u m).1 ∧
    (queryDoc cap store sem st u m).2 = sem (store u) m := by
  have ⟨hinv1, hopen1⟩ := syncDoc_inv cap store sem st hinv u
  have hhas1 : hasKey u (syncDoc cap store st u).openDocs = true := by
    rw [hasKey_iff_exists_lookup]; exact ⟨store u, hopen1⟩
  dsimp only [queryDoc]
  cases hrc : lookupKey (u, m) (syncDoc cap store st u).respCache with
  | some r =>
    dsimp only
    have ⟨_, hsem⟩ := hinv1.resp_coherent u m r hrc
    exact ⟨hinv1, hsem⟩
  | none =>
    dsimp only
    refine ⟨?_, rfl⟩
    refine
      { cap_pos := hinv1.cap_pos
        len_le_cap := hinv1.len_le_cap
        open_nodup := hinv1.open_nodup
        lsp_nodup := hinv1.lsp_nodup
        lsp_sync := hinv1.lsp_sync
        store_sync := hinv1.store_sync
        resp_nodup := pushMru_nodup (u, m) (sem (store u) m) _ hinv1.resp_nodup
        resp_coherent := ?_
        trace_balanced := hinv1.trace_balanced
        evicted_closed := hinv1.evicted_closed }
    intro u' m' r' hlr
    by_cases hpair : (u', m') = (u, m)
    · cases hpair
      rw [lookupKey_pushMru_eq] at hlr
      cases hlr
      exact ⟨hhas1, rfl⟩
    · rw [lookupKey_pushMru_ne hpair] at hlr
      exact hinv1.resp_coherent u' m' r' hlr

/-- `invalidateDoc` preserves `BridgeInv` (also valid right after `store` changes at `u`!). -/
theorem invalidateDoc_inv (cap : Nat) (store store' : BackingStore) (sem : SemEval)
    (st : BridgeState) (hinv : BridgeInv cap store sem st)
    (u : Uri) (hstore_other : ∀ u', u' ≠ u → store' u' = store u') :
    BridgeInv cap store' sem (invalidateDoc store' st u) := by
  unfold invalidateDoc
  cases hlu : lookupKey u st.openDocs with
  | some cached =>
    have hhas : hasKey u st.openDocs = true := by
      rw [hasKey_iff_exists_lookup]; exact ⟨cached, hlu⟩
    refine
      { cap_pos := hinv.cap_pos
        len_le_cap := by
          simp only [emitNotif]
          rw [pushMru_length_of_hasKey_true u (store' u) st.openDocs hinv.open_nodup hhas]
          exact hinv.len_le_cap
        open_nodup := pushMru_nodup u (store' u) st.openDocs hinv.open_nodup
        lsp_nodup := pushMru_nodup u (store' u) st.lspOpen hinv.lsp_nodup
        lsp_sync := ?_
        store_sync := ?_
        resp_nodup := dropResp_nodup u st.respCache hinv.resp_nodup
        resp_coherent := ?_
        trace_balanced := ?_
        evicted_closed := ?_ }
    · intro u'
      simp only [emitNotif, applyNotif]
      by_cases heq : u' = u
      · subst heq; rw [lookupKey_pushMru_eq, lookupKey_pushMru_eq]
      · rw [lookupKey_pushMru_ne heq, lookupKey_pushMru_ne heq, hinv.lsp_sync u']
    · intro u' c hlu'
      simp only [emitNotif] at hlu'
      by_cases heq : u' = u
      · subst heq; rw [lookupKey_pushMru_eq] at hlu'; cases hlu'; rfl
      · rw [lookupKey_pushMru_ne heq] at hlu'
        rw [hstore_other u' heq]
        exact hinv.store_sync u' c hlu'
    · intro u' m r hlr
      simp only [emitNotif] at hlr ⊢
      by_cases heq : u' = u
      · subst heq; rw [lookupKey_dropResp_eq] at hlr; contradiction
      · rw [lookupKey_dropResp_ne heq] at hlr
        have ⟨hhas', hsem⟩ := hinv.resp_coherent u' m r hlr
        rw [hasKey_pushMru_ne heq, hstore_other u' heq]
        exact ⟨hhas', hsem⟩
    · intro u'
      simp only [emitNotif]
      rw [countDidOpen_append, countDidClose_append]
      have hbal := hinv.trace_balanced u'
      by_cases heq : u' = u
      · subst heq
        simp [countDidOpen, countDidClose, hasKey_pushMru_eq, hhas] at hbal ⊢
        exact hbal
      · simp [countDidOpen, countDidClose, hasKey_pushMru_ne heq] at hbal ⊢
        exact hbal
    · intro u' hu_mem
      simp only [emitNotif, List.mem_append] at hu_mem ⊢
      exact Or.inl (hinv.evicted_closed u' hu_mem)
  | none =>
    refine
      { cap_pos := hinv.cap_pos
        len_le_cap := hinv.len_le_cap
        open_nodup := hinv.open_nodup
        lsp_nodup := hinv.lsp_nodup
        lsp_sync := hinv.lsp_sync
        store_sync := ?_
        resp_nodup := dropResp_nodup u st.respCache hinv.resp_nodup
        resp_coherent := ?_
        trace_balanced := hinv.trace_balanced
        evicted_closed := hinv.evicted_closed }
    · intro u' c hlu'
      have hne : u' ≠ u := by
        intro heq; subst heq; rw [hlu] at hlu'; contradiction
      rw [hstore_other u' hne]
      exact hinv.store_sync u' c hlu'
    · intro u' m r hlr
      by_cases heq : u' = u
      · subst heq; rw [lookupKey_dropResp_eq] at hlr; contradiction
      · rw [lookupKey_dropResp_ne heq] at hlr
        have ⟨hhas', hsem⟩ := hinv.resp_coherent u' m r hlr
        rw [hstore_other u' heq]
        exact ⟨hhas', hsem⟩

/-- `closeDoc` preserves `BridgeInv`. -/
theorem closeDoc_inv (cap : Nat) (store : BackingStore) (sem : SemEval)
    (st : BridgeState) (hinv : BridgeInv cap store sem st) (u : Uri) :
    BridgeInv cap store sem (closeDoc st u) := by
  unfold closeDoc
  by_cases hhas : hasKey u st.openDocs = true
  · simp only [hhas, ↓reduceIte]
    refine
      { cap_pos := hinv.cap_pos
        len_le_cap := by
          simp only [emitNotif]
          have := eraseKey_length_le u st.openDocs
          have := hinv.len_le_cap
          omega
        open_nodup := eraseKey_nodup u st.openDocs hinv.open_nodup
        lsp_nodup := eraseKey_nodup u st.lspOpen hinv.lsp_nodup
        lsp_sync := ?_
        store_sync := ?_
        resp_nodup := dropResp_nodup u st.respCache hinv.resp_nodup
        resp_coherent := ?_
        trace_balanced := ?_
        evicted_closed := ?_ }
    · intro u'
      simp only [emitNotif, applyNotif]
      by_cases heq : u' = u
      · subst heq; rw [lookupKey_erase_eq, lookupKey_erase_eq]
      · rw [lookupKey_erase_ne heq, lookupKey_erase_ne heq, hinv.lsp_sync u']
    · intro u' c hlu'
      simp only [emitNotif] at hlu'
      by_cases heq : u' = u
      · subst heq; rw [lookupKey_erase_eq] at hlu'; contradiction
      · rw [lookupKey_erase_ne heq] at hlu'; exact hinv.store_sync u' c hlu'
    · intro u' m r hlr
      simp only [emitNotif] at hlr ⊢
      by_cases heq : u' = u
      · subst heq; rw [lookupKey_dropResp_eq] at hlr; contradiction
      · rw [lookupKey_dropResp_ne heq] at hlr
        have ⟨hhas', hsem⟩ := hinv.resp_coherent u' m r hlr
        rw [hasKey_erase_ne heq]
        exact ⟨hhas', hsem⟩
    · intro u'
      simp only [emitNotif]
      rw [countDidOpen_append, countDidClose_append]
      have hbal := hinv.trace_balanced u'
      by_cases heq : u' = u
      · subst heq
        simp [countDidOpen, countDidClose, hasKey_erase_eq, hhas] at hbal ⊢
        omega
      · simp [countDidOpen, countDidClose, heq, hasKey_erase_ne heq] at hbal ⊢
        exact hbal
    · intro u' hu_mem
      simp only [emitNotif, List.mem_append] at hu_mem ⊢
      exact Or.inl (hinv.evicted_closed u' hu_mem)
  · simp only [hhas]
    exact hinv

/-- `stepOp` preserves `BridgeInv`. -/
theorem stepOp_inv (cap : Nat) (store : BackingStore) (sem : SemEval)
    (st : BridgeState) (hinv : BridgeInv cap store sem st) (op : BridgeOp) :
    BridgeInv cap store sem (stepOp cap store sem st op) := by
  cases op with
  | query u m => exact (queryDoc_inv_and_result cap store sem st hinv u m).1
  | invalidate u => exact invalidateDoc_inv cap store store sem st hinv u (fun _ _ => rfl)
  | close u => exact closeDoc_inv cap store sem st hinv u

/-- Multi-step preservation of `BridgeInv` over ANY finite sequence of queries. -/
theorem runQueries_inv (cap : Nat) (store : BackingStore) (sem : SemEval)
    (st : BridgeState) (hinv : BridgeInv cap store sem st)
    (qs : List (Uri × Method)) :
    BridgeInv cap store sem (runQueries cap store sem st qs) := by
  induction qs generalizing st with
  | nil => exact hinv
  | cons q rest ih =>
    rcases q with ⟨u, m⟩
    exact ih _ (queryDoc_inv_and_result cap store sem st hinv u m).1

/-- Multi-step preservation of `BridgeInv` over ANY finite sequence of mixed operations. -/
theorem runOps_inv (cap : Nat) (store : BackingStore) (sem : SemEval)
    (st : BridgeState) (hinv : BridgeInv cap store sem st)
    (ops : List BridgeOp) :
    BridgeInv cap store sem (runOps cap store sem st ops) := by
  induction ops generalizing st with
  | nil => exact hinv
  | cons op rest ih =>
    exact ih _ (stepOp_inv cap store sem st hinv op)

-- ============================================================================
-- Part 4: Universal Bounded Memory (`|openDocs| ≤ cap`, `cap = 64`) for ANY `N`
-- ============================================================================

/-- Exact cardinality equality between `lspOpen` and `openDocs` under key-wise bijection. -/
theorem length_le_of_subset_nodup {K V W : Type} [DecidableEq K]
    (xs : List (K × V)) (ys : List (K × W))
    (hnd : NoDupKeys xs)
    (hsub : ∀ k, hasKey k xs = true → hasKey k ys = true) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rcases hnd with ⟨hnot, hnd_tl⟩
    have hky : hasKey k ys = true := hsub k (hasKey_cons_eq k v tl)
    have hsub_tl : ∀ k', hasKey k' tl = true → hasKey k' (eraseKey k ys) = true := by
      intro k' hk'
      have hne : k' ≠ k := by
        intro heq; subst heq; rw [hnot] at hk'; contradiction
      rw [hasKey_erase_ne hne]
      exact hsub k' (by rw [hasKey_cons_ne hne]; exact hk')
    have htl_le := ih (eraseKey k ys) hnd_tl hsub_tl
    have hlt_ys : (eraseKey k ys).length < ys.length := by
      clear ih hsub_tl hsub htl_le hnd_tl hnot
      induction ys with
      | nil => simp [hasKey, lookupKey] at hky
      | cons yhd ytl yih =>
        rcases yhd with ⟨yk, yv⟩
        by_cases heq : k = yk
        · subst heq
          simp only [eraseKey, ↓reduceIte, List.length_cons]
          have := eraseKey_length_le k ytl
          omega
        · rw [hasKey_cons_ne heq] at hky
          simp only [eraseKey, heq, ↓reduceIte, List.length_cons]
          have := yih hky
          omega
    simp only [List.length_cons]
    omega

/-- Under `BridgeInv`, `lspOpen.length = openDocs.length ≤ cap`. -/
theorem lspOpen_length_eq_openDocs {cap : Nat} {store : BackingStore} {sem : SemEval}
    {st : BridgeState} (hinv : BridgeInv cap store sem st) :
    st.lspOpen.length = st.openDocs.length := by
  have h1 : st.lspOpen.length ≤ st.openDocs.length :=
    length_le_of_subset_nodup st.lspOpen st.openDocs hinv.lsp_nodup (fun k hk => by
      unfold hasKey at hk ⊢; rw [hinv.lsp_sync k] at hk; exact hk)
  have h2 : st.openDocs.length ≤ st.lspOpen.length :=
    length_le_of_subset_nodup st.openDocs st.lspOpen hinv.open_nodup (fun k hk => by
      unfold hasKey at hk ⊢; rw [hinv.lsp_sync k]; exact hk)
  omega

/-- Generate a sequence of `N` pairwise-distinct document queries `[(0, m), (1, m), ..., (N-1, m)]`. -/
def distinctQueries (N : Nat) (m : Method) : List (Uri × Method) :=
  (List.range N).map (fun i => (i, m))

theorem distinctQueries_length (N : Nat) (m : Method) :
    (distinctQueries N m).length = N := by
  simp [distinctQueries]

/-- **Main Theorem 1A (Universal Bounded Open-Document Memory for ANY `N` and `cap ≥ 1`)**:
    After executing ANY finite sequence of queries `qs` (of arbitrary length `N`),
    both the bridge's `openDocs` and the LSP server's `lspOpen` satisfy `≤ cap`. -/
theorem bounded_open_docs_any_queries (cap : Nat) (hcap : cap ≥ 1)
    (store : BackingStore) (sem : SemEval) (qs : List (Uri × Method)) :
    let st := runQueries cap store sem BridgeState.empty qs
    st.openDocs.length ≤ cap ∧ st.lspOpen.length ≤ cap := by
  have hinv := runQueries_inv cap store sem BridgeState.empty (bridgeInv_empty cap hcap store sem) qs
  refine ⟨hinv.len_le_cap, ?_⟩
  rw [lspOpen_length_eq_openDocs hinv]
  exact hinv.len_le_cap

/-- **Main Theorem 1B (`cap = 64` Bounded Memory for ANY `N` Distinct Document Queries)**:
    For ANY `N : Nat` (arbitrarily large: `N = 65`, `10_000`, `1_000_000`, ...),
    running `N` distinct document queries against `McpLspBridge` with `cap = 64`
    maintains `|open_docs| ≤ 64` and `|lsp_open| ≤ 64`. -/
theorem bounded_open_docs_cap64_any_N (N : Nat) (m : Method)
    (store : BackingStore) (sem : SemEval) :
    let st := runQueries DEFAULT_LRU_CAP store sem BridgeState.empty (distinctQueries N m)
    st.openDocs.length ≤ 64 ∧ st.lspOpen.length ≤ 64 :=
  bounded_open_docs_any_queries DEFAULT_LRU_CAP (by decide) store sem (distinctQueries N m)

/-- **Main Theorem 1C (`respCache` `cap * M` Memory Bound)**:
    If every queried method lies in a finite method set `methods` of size `M`,
    then `respCache.length ≤ cap * M` (so `≤ 64 * M` for `cap = 64`). -/
def cartesianPairs (xs : List (Uri × Content)) (ms : List Method) : List ((Uri × Method) × Unit) :=
  xs.flatMap (fun (u, _) => ms.map (fun m => ((u, m), ())))

theorem cartesianPairs_length (xs : List (Uri × Content)) (ms : List Method) :
    (cartesianPairs xs ms).length = xs.length * ms.length := by
  induction xs with
  | nil => simp [cartesianPairs]
  | cons hd tl ih =>
    rcases hd with ⟨u, c⟩
    simp only [cartesianPairs, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons]
    change ms.length + (cartesianPairs tl ms).length = (tl.length + 1) * ms.length
    rw [ih, Nat.succ_mul, Nat.add_comm]

theorem hasKey_cartesianPairs {u : Uri} {m : Method}
    {xs : List (Uri × Content)} {ms : List Method}
    (hu : hasKey u xs = true) (hm : m ∈ ms) :
    hasKey (u, m) (cartesianPairs xs ms) = true := by
  induction xs with
  | nil => simp [hasKey, lookupKey] at hu
  | cons hd tl ih =>
    rcases hd with ⟨u', c'⟩
    by_cases heq : u = u'
    · subst heq
      simp only [cartesianPairs, List.flatMap_cons]
      have hleft : hasKey (u, m) (ms.map (fun m' => ((u, m'), ()))) = true := by
        clear ih hu
        induction ms with
        | nil => simp at hm
        | cons mhd mtl mih =>
          simp only [List.map_cons]
          cases List.mem_cons.mp hm with
          | inl hmeq => subst hmeq; exact hasKey_cons_eq (u, m) () _
          | inr hmtl =>
            by_cases hmeq : m = mhd
            · subst hmeq; exact hasKey_cons_eq (u, m) () _
            · have hpair : (u, m) ≠ (u, mhd) := by intro h; cases h; exact hmeq rfl
              rw [hasKey_cons_ne hpair]
              exact mih hmtl
      rw [hasKey_iff_exists_lookup] at hleft ⊢
      rcases hleft with ⟨v, hv⟩
      exact ⟨v, lookupKey_append_left hv⟩
    · rw [hasKey_cons_ne heq] at hu
      have hright := ih hu
      simp only [cartesianPairs, List.flatMap_cons]
      have hnone : lookupKey (u, m) (ms.map (fun m' => ((u', m'), ()))) = none := by
        clear ih hu hright hm
        induction ms with
        | nil => rfl
        | cons mhd mtl mih =>
          have hpair : (u, m) ≠ (u', mhd) := by intro h; cases h; exact heq rfl
          simp [List.map_cons, lookupKey, hpair, mih]
      unfold hasKey at hright ⊢
      rw [lookupKey_append_none hnone]
      exact hright

theorem respCache_bounded_by_cap_mul_M (cap : Nat) (store : BackingStore) (sem : SemEval)
    (st : BridgeState) (hinv : BridgeInv cap store sem st)
    (ms : List Method)
    (hmethods : ∀ u m r, lookupKey (u, m) st.respCache = some r → m ∈ ms) :
    st.respCache.length ≤ cap * ms.length := by
  have hle : st.respCache.length ≤ (cartesianPairs st.openDocs ms).length := by
    refine length_le_of_subset_nodup st.respCache (cartesianPairs st.openDocs ms) hinv.resp_nodup ?_
    intro ⟨u, m⟩ hhas
    rw [hasKey_iff_exists_lookup] at hhas
    rcases hhas with ⟨r, hr⟩
    have ⟨hopen, _⟩ := hinv.resp_coherent u m r hr
    have hmem := hmethods u m r hr
    exact hasKey_cartesianPairs hopen hmem
  rw [cartesianPairs_length] at hle
  have hcap := hinv.len_le_cap
  exact Nat.le_trans hle (Nat.mul_le_mul_right ms.length hcap)

-- ============================================================================
-- Part 5: Eviction `didClose` Completeness & Balanced Protocol Lifecycle
-- ============================================================================

/-- **Main Theorem 2A (Eviction `didClose` Completeness)**:
    After ANY finite sequence of queries `qs` (or mixed ops `ops`), every URI
    evicted from `openDocs` received a `LspNotif.didClose` notification in `trace`. -/
theorem every_evicted_uri_received_didClose (cap : Nat) (hcap : cap ≥ 1)
    (store : BackingStore) (sem : SemEval) (ops : List BridgeOp) :
    let st := runOps cap store sem BridgeState.empty ops
    ∀ u, u ∈ st.evicted → LspNotif.didClose u ∈ st.trace := by
  have hinv := runOps_inv cap store sem BridgeState.empty (bridgeInv_empty cap hcap store sem) ops
  exact hinv.evicted_closed

/-- **Main Theorem 2B (Closed-or-Open Exact Accounting)**:
    For ANY URI `u` that was ever opened (`countDidOpen u st.trace ≥ 1`) and is
    currently NOT in `openDocs` (evicted or explicitly closed), `countDidClose u st.trace ≥ 1`
    and `LspNotif.didClose u ∈ st.trace`. -/
theorem closed_if_opened_and_absent {cap : Nat} {store : BackingStore} {sem : SemEval}
    {st : BridgeState} (hinv : BridgeInv cap store sem st)
    {u : Uri} (hopened : countDidOpen u st.trace ≥ 1) (habs : hasKey u st.openDocs = false) :
    countDidClose u st.trace = countDidOpen u st.trace ∧ LspNotif.didClose u ∈ st.trace := by
  have hbal := hinv.trace_balanced u
  rw [habs] at hbal
  simp at hbal
  have hpos : countDidClose u st.trace ≥ 1 := by omega
  exact ⟨hbal.symm, mem_didClose_of_count_pos hpos⟩

/-- `countDidOpen` is monotone across `evictIfFull`, `syncDoc`, `queryDoc`, and `runQueries`. -/
theorem countDidOpen_evictIfFull (cap : Nat) (st : BridgeState) (u : Uri) :
    countDidOpen u (evictIfFull cap st).trace = countDidOpen u st.trace := by
  unfold evictIfFull
  by_cases hfull : st.openDocs.length ≥ cap
  · simp only [hfull, ↓reduceIte]
    cases st.openDocs with
    | nil => rfl
    | cons hd rest =>
      rcases hd with ⟨lruUri, _⟩
      simp [emitNotif, countDidOpen_append, countDidOpen]
  · simp [hfull]

theorem countDidOpen_syncDoc_ge (cap : Nat) (store : BackingStore) (st : BridgeState) (u v : Uri) :
    countDidOpen v st.trace ≤ countDidOpen v (syncDoc cap store st u).trace := by
  unfold syncDoc
  cases hlu : lookupKey u st.openDocs with
  | some cached =>
    by_cases hEq : cached = store u
    · simp [hEq]
    · simp [hEq, emitNotif, countDidOpen_append, countDidOpen]
  | none =>
    simp [emitNotif, countDidOpen_append, countDidOpen, countDidOpen_evictIfFull]

theorem countDidOpen_queryDoc_ge (cap : Nat) (store : BackingStore) (sem : SemEval)
    (st : BridgeState) (u v : Uri) (m : Method) :
    countDidOpen v st.trace ≤ countDidOpen v (queryDoc cap store sem st u m).1.trace := by
  dsimp only [queryDoc]
  cases lookupKey (u, m) (syncDoc cap store st u).respCache <;>
    exact countDidOpen_syncDoc_ge cap store st u v

theorem countDidOpen_runQueries_ge (cap : Nat) (store : BackingStore) (sem : SemEval)
    (st : BridgeState) (qs : List (Uri × Method)) (v : Uri) :
    countDidOpen v st.trace ≤ countDidOpen v (runQueries cap store sem st qs).trace := by
  induction qs generalizing st with
  | nil => exact Nat.le_refl _
  | cons q rest ih =>
    rcases q with ⟨u, m⟩
    exact Nat.le_trans
      (countDidOpen_queryDoc_ge cap store sem st u v m)
      (ih (queryDoc cap store sem st u m).1)

/-- Querying `u` guarantees `countDidOpen u ≥ 1` afterwards (under `BridgeInv`). -/
theorem countDidOpen_after_query_pos (cap : Nat) (store : BackingStore) (sem : SemEval)
    (st : BridgeState) (hinv : BridgeInv cap store sem st) (u : Uri) (m : Method) :
    countDidOpen u (queryDoc cap store sem st u m).1.trace ≥ 1 := by
  have ⟨hinv1, _⟩ := queryDoc_inv_and_result cap store sem st hinv u m
  have hbal := hinv1.trace_balanced u
  have hopen : hasKey u (queryDoc cap store sem st u m).1.openDocs = true := by
    have ⟨_, hlu⟩ := syncDoc_inv cap store sem st hinv u
    have hh : hasKey u (syncDoc cap store st u).openDocs = true := by
      rw [hasKey_iff_exists_lookup]; exact ⟨store u, hlu⟩
    dsimp only [queryDoc]
    cases lookupKey (u, m) (syncDoc cap store st u).respCache <;> exact hh
  rw [hopen] at hbal
  simp at hbal
  omega

/-- **Main Theorem 2C (Any Previously Queried URI Later Absent Received `didClose`)**:
    If URI `u` appears anywhere in a finite query sequence `qs`, and after running `qs`
    `u` is no longer in `openDocs` (i.e. it was evicted), then `LspNotif.didClose u ∈ st.trace`! -/
theorem queried_then_absent_received_didClose (cap : Nat) (hcap : cap ≥ 1)
    (store : BackingStore) (sem : SemEval) (qs : List (Uri × Method))
    (u : Uri) (m : Method) (hmem : (u, m) ∈ qs)
    (habs : hasKey u (runQueries cap store sem BridgeState.empty qs).openDocs = false) :
    LspNotif.didClose u ∈ (runQueries cap store sem BridgeState.empty qs).trace := by
  have hinv_end :=
    runQueries_inv cap store sem BridgeState.empty (bridgeInv_empty cap hcap store sem) qs
  have hopened : countDidOpen u (runQueries cap store sem BridgeState.empty qs).trace ≥ 1 := by
    suffices ∀ st, BridgeInv cap store sem st →
        ∀ l, (u, m) ∈ l → countDidOpen u (runQueries cap store sem st l).trace ≥ 1 from
      this BridgeState.empty (bridgeInv_empty cap hcap store sem) qs hmem
    intro st hinv l hl
    induction l generalizing st with
    | nil => simp at hl
    | cons hd tl ih =>
      rcases hd with ⟨u', m'⟩
      cases List.mem_cons.mp hl with
      | inl heq =>
        cases heq
        have hpos := countDidOpen_after_query_pos cap store sem st hinv u m
        have hmono := countDidOpen_runQueries_ge cap store sem
          (queryDoc cap store sem st u m).1 tl u
        exact Nat.le_trans hpos hmono
      | inr htl =>
        exact ih _ (queryDoc_inv_and_result cap store sem st hinv u' m').1 htl
  exact (closed_if_opened_and_absent hinv_end hopened habs).2

-- ============================================================================
-- Part 6: Re-Open Transparency & Ideal Unbounded Oracle Equivalence
-- ============================================================================

/-- Ideal unbounded LSP oracle (never evicts any document; evaluates directly on backing store). -/
def idealQuery (store : BackingStore) (sem : SemEval) (u : Uri) (m : Method) : Resp :=
  sem (store u) m

/-- **Main Theorem 3A (Observational Equivalence with Ideal Unbounded Oracle)**:
    After ANY finite sequence of operations `ops` under capacity `cap ≥ 1`,
    querying any `(u, m)` on `McpLspBridge` returns the EXACT same semantic result
    as the unbounded ideal oracle `idealQuery store sem u m`. -/
theorem bridge_equiv_ideal_oracle (cap : Nat) (hcap : cap ≥ 1)
    (store : BackingStore) (sem : SemEval) (ops : List BridgeOp) (u : Uri) (m : Method) :
    let st := runOps cap store sem BridgeState.empty ops
    (queryDoc cap store sem st u m).2 = idealQuery store sem u m := by
  have hinv := runOps_inv cap store sem BridgeState.empty (bridgeInv_empty cap hcap store sem) ops
  exact (queryDoc_inv_and_result cap store sem _ hinv u m).2

/-- **Main Theorem 3B (Re-Open Transparency After Eviction)**:
    Suppose `u` is queried (yielding result `r1`), then ANY finite sequence of
    intervening queries `intervening` executes (possibly evicting `u` with `didClose u`),
    and then `u` is re-accessed (re-opening `u` via `didOpen u` if evicted, yielding `r2`).
    Then:
      1. `r2 = r1` (identical semantic results!),
      2. If `u` was evicted during `intervening`, `LspNotif.didClose u` was emitted,
      3. `u` is open again after re-access with `|openDocs| ≤ cap`. -/
theorem hasKey_queryDoc_self (cap : Nat) (store : BackingStore) (sem : SemEval)
    (st : BridgeState) (hinv : BridgeInv cap store sem st) (u : Uri) (m : Method) :
    hasKey u (queryDoc cap store sem st u m).1.openDocs = true := by
  have ⟨_, hlu⟩ := syncDoc_inv cap store sem st hinv u
  have hh : hasKey u (syncDoc cap store st u).openDocs = true := by
    rw [hasKey_iff_exists_lookup]; exact ⟨store u, hlu⟩
  dsimp only [queryDoc]
  cases lookupKey (u, m) (syncDoc cap store st u).respCache <;> exact hh

theorem reopen_transparency_after_eviction (cap : Nat)
    (store : BackingStore) (sem : SemEval)
    (st0 : BridgeState) (hinv0 : BridgeInv cap store sem st0)
    (u : Uri) (m : Method) (intervening : List (Uri × Method)) :
    let st1 := (queryDoc cap store sem st0 u m).1
    let r1 := (queryDoc cap store sem st0 u m).2
    let st2 := runQueries cap store sem st1 intervening
    let st3 := (queryDoc cap store sem st2 u m).1
    let r2 := (queryDoc cap store sem st2 u m).2
    r2 = r1 ∧
    st3.openDocs.length ≤ cap ∧
    hasKey u st3.openDocs = true ∧
    (hasKey u st2.openDocs = false → LspNotif.didClose u ∈ st2.trace) := by
  have ⟨hinv1, hr1⟩ := queryDoc_inv_and_result cap store sem st0 hinv0 u m
  have hinv2 := runQueries_inv cap store sem (queryDoc cap store sem st0 u m).1 hinv1 intervening
  have ⟨hinv3, hr2⟩ := queryDoc_inv_and_result cap store sem
    (runQueries cap store sem (queryDoc cap store sem st0 u m).1 intervening) hinv2 u m
  refine ⟨by rw [hr2, hr1], hinv3.len_le_cap, hasKey_queryDoc_self cap store sem _ hinv2 u m, ?_⟩
  · intro habs
    have hpos1 := countDidOpen_after_query_pos cap store sem st0 hinv0 u m
    have hpos2 := Nat.le_trans hpos1
      (countDidOpen_runQueries_ge cap store sem (queryDoc cap store sem st0 u m).1 intervening u)
    exact (closed_if_opened_and_absent hinv2 hpos2 habs).2

/-- **Main Theorem 3C (`cap = 64` Specialized End-to-End Master Theorem)**:
    Combines bounded memory (`|openDocs| ≤ 64`, `|lspOpen| ≤ 64`), `didClose`
    completeness for every evicted URI, and re-open semantic transparency for
    ANY `N` distinct document queries. -/
theorem mcp_lru_cap64_master_sound (N : Nat) (u : Uri) (m : Method)
    (store : BackingStore) (sem : SemEval) :
    let st1 := (queryDoc DEFAULT_LRU_CAP store sem BridgeState.empty u m).1
    let r1 := (queryDoc DEFAULT_LRU_CAP store sem BridgeState.empty u m).2
    let st2 := runQueries DEFAULT_LRU_CAP store sem st1 (distinctQueries N m)
    let st3 := (queryDoc DEFAULT_LRU_CAP store sem st2 u m).1
    let r2 := (queryDoc DEFAULT_LRU_CAP store sem st2 u m).2
    st2.openDocs.length ≤ 64 ∧
    st2.lspOpen.length ≤ 64 ∧
    st3.openDocs.length ≤ 64 ∧
    (∀ v, v ∈ st2.evicted → LspNotif.didClose v ∈ st2.trace) ∧
    (hasKey u st2.openDocs = false → LspNotif.didClose u ∈ st2.trace) ∧
    r2 = r1 := by
  have hinv0 := bridgeInv_empty DEFAULT_LRU_CAP (by decide) store sem
  have ⟨hinv1, _⟩ := queryDoc_inv_and_result DEFAULT_LRU_CAP store sem BridgeState.empty hinv0 u m
  have hinv2 := runQueries_inv DEFAULT_LRU_CAP store sem
    (queryDoc DEFAULT_LRU_CAP store sem BridgeState.empty u m).1 hinv1 (distinctQueries N m)
  have ⟨hr_eq, hlen3, _, hclosed⟩ :=
    reopen_transparency_after_eviction DEFAULT_LRU_CAP store sem
      BridgeState.empty hinv0 u m (distinctQueries N m)
  refine ⟨hinv2.len_le_cap, ?_, hlen3, hinv2.evicted_closed, hclosed, hr_eq⟩
  rw [lspOpen_length_eq_openDocs hinv2]
  exact hinv2.len_le_cap

/-- **Main Theorem 3D (Post-Mutation Freshness After `patch_apply` / Store Update)**:
    Updating the backing store at `u` from `store` to `store'` and calling `invalidateDoc`
    guarantees that querying `u` (whether `u` was evicted or stayed open) returns the
    fresh semantic result `sem (store' u) m`. -/
theorem post_mutation_freshness (cap : Nat) (store store' : BackingStore) (sem : SemEval)
    (st : BridgeState) (hinv : BridgeInv cap store sem st)
    (u : Uri) (m : Method) (hother : ∀ u', u' ≠ u → store' u' = store u') :
    let st1 := invalidateDoc store' st u
    (queryDoc cap store' sem st1 u m).2 = sem (store' u) m := by
  have hinv1 := invalidateDoc_inv cap store store' sem st hinv u hother
  exact (queryDoc_inv_and_result cap store' sem _ hinv1 u m).2

-- ============================================================================
-- Part 7: Fail-Closed Negative Controls & Concrete Kernel-Checked Witnesses
-- ============================================================================

/-- Negative Control 1: A naive unbounded bridge without LRU eviction violates `≤ 64`
    after `N = 65` distinct document queries (`|openDocs| = 65 > 64`). -/
def naiveUnboundedOpen (store : BackingStore) (openDocs : List (Uri × Content)) (u : Uri) :
    List (Uri × Content) :=
  pushMru u (store u) openDocs

def runNaiveUnbounded (store : BackingStore) (openDocs : List (Uri × Content)) :
    List Uri → List (Uri × Content)
  | [] => openDocs
  | u :: rest => runNaiveUnbounded store (naiveUnboundedOpen store openDocs u) rest

theorem runNaiveUnbounded_length_of_fresh (store : BackingStore)
    (openDocs : List (Uri × Content)) (us : List Uri)
    (hnd : us.Nodup) (hfresh : ∀ u ∈ us, hasKey u openDocs = false) :
    (runNaiveUnbounded store openDocs us).length = openDocs.length + us.length := by
  induction us generalizing openDocs with
  | nil => simp [runNaiveUnbounded]
  | cons u rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hu_not_in_rest, hnd_rest⟩
    have hu_abs : hasKey u openDocs = false := hfresh u List.mem_cons_self
    have hfresh_rest : ∀ u' ∈ rest, hasKey u' (naiveUnboundedOpen store openDocs u) = false := by
      intro u' hu'
      have hne : u' ≠ u := fun heq => hu_not_in_rest (heq ▸ hu')
      unfold naiveUnboundedOpen
      rw [hasKey_pushMru_ne hne]
      exact hfresh u' (List.mem_cons_of_mem u hu')
    simp only [runNaiveUnbounded, List.length_cons]
    rw [ih (naiveUnboundedOpen store openDocs u) hnd_rest hfresh_rest]
    unfold naiveUnboundedOpen
    rw [pushMru_length_of_hasKey_false u (store u) openDocs hu_abs]
    omega

theorem neg_control_unbounded_exceeds_cap64 (store : BackingStore) :
    ¬ ((runNaiveUnbounded store [] (List.range 65)).length ≤ DEFAULT_LRU_CAP) := by
  have hlen := runNaiveUnbounded_length_of_fresh store [] (List.range 65)
    List.nodup_range (fun _ _ => rfl)
  simp [DEFAULT_LRU_CAP] at hlen ⊢
  omega

/-- Negative Control 2: Evicting from `openDocs` WITHOUT emitting `didClose` to the LSP
    server desynchronizes `lspOpen` from `openDocs` (`|lspOpen| = 3 > 2 = cap`). -/
theorem neg_control_missing_didClose_leaks_lsp :
    let stNoClose : BridgeState :=
      { openDocs := [(1, 10), (2, 20)]
        lspOpen := [(0, 0), (1, 10), (2, 20)]
        respCache := []
        trace := [.didOpen 0 0, .didOpen 1 10, .didOpen 2 20]
        evicted := [0] }
    ¬ (stNoClose.lspOpen.length ≤ 2) ∧ ¬ (LspNotif.didClose 0 ∈ stNoClose.trace) := by
  decide

/-- Negative Control 3: Failing to drop `respCache` on backing-store mutation returns a
    stale cached result (`10 ≠ 99`). -/
theorem neg_control_stale_resp_cache_without_invalidation :
    let staleCache : List ((Uri × Method) × Resp) := [((0, 0), 10)]
    let newStore : BackingStore := fun _ => 99
    let sem : SemEval := fun c _ => c
    lookupKey (0, 0) staleCache ≠ some (sem (newStore 0) 0) := by
  decide

/-- Concrete Kernel-Checked Witness: `cap = 2`, 4 distinct documents (`0, 1, 2, 3`),
    then re-open evicted URI `0` — verifies `|openDocs| = 2 ≤ 2`, `didClose 0 ∈ trace`,
    `didClose 1 ∈ trace`, and re-open result `r2 = r1 = 107`. -/
theorem witness_cap2_evict_and_reopen :
    let store : BackingStore := fun u => u * 10 + 100
    let sem : SemEval := fun c m => c + m
    let st1 := (queryDoc 2 store sem BridgeState.empty 0 7).1
    let r1 := (queryDoc 2 store sem BridgeState.empty 0 7).2
    let st2 := runQueries 2 store sem st1 [(1, 7), (2, 7), (3, 7)]
    let st3 := (queryDoc 2 store sem st2 0 7).1
    let r2 := (queryDoc 2 store sem st2 0 7).2
    st2.openDocs.length = 2 ∧
    st3.openDocs.length = 2 ∧
    LspNotif.didClose 0 ∈ st2.trace ∧
    LspNotif.didClose 1 ∈ st2.trace ∧
    r1 = 107 ∧
    r2 = r1 := by
  decide

/-- Concrete Symbolic Witness for `cap = 64` with `N = 100_000` distinct URIs:
    verifies `|openDocs| ≤ 64`, `|lspOpen| ≤ 64`, every evicted URI received `didClose`,
    and re-opening URI `0` produces the exact same semantic result. -/
theorem witness_cap64_100k_distinct_uris (store : BackingStore) (sem : SemEval) :
    let st1 := (queryDoc DEFAULT_LRU_CAP store sem BridgeState.empty 0 5).1
    let r1 := (queryDoc DEFAULT_LRU_CAP store sem BridgeState.empty 0 5).2
    let st2 := runQueries DEFAULT_LRU_CAP store sem st1 (distinctQueries 100000 5)
    let st3 := (queryDoc DEFAULT_LRU_CAP store sem st2 0 5).1
    let r2 := (queryDoc DEFAULT_LRU_CAP store sem st2 0 5).2
    st2.openDocs.length ≤ 64 ∧
    st2.lspOpen.length ≤ 64 ∧
    st3.openDocs.length ≤ 64 ∧
    (∀ v, v ∈ st2.evicted → LspNotif.didClose v ∈ st2.trace) ∧
    (hasKey 0 st2.openDocs = false → LspNotif.didClose 0 ∈ st2.trace) ∧
    r2 = r1 :=
  mcp_lru_cap64_master_sound 100000 0 5 store sem

end ZedVerify.McpLruBoundedMemSound
