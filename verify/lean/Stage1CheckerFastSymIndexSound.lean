/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Stage 1 Checker O(1) Symbol / Module / Struct / Enum Lookup Index
  Semantic Equivalence to Linear Scan and Shadowing Order Preservation

  Mirrors:
    - `zed/selfhost/check/env.zed` (`type_env_bind_scope_sym`, `type_env_lookup_scope_sym`)
    - `zed/selfhost/check/env/tx_ops.zed` (`TrialTx` undo log & rollback)
    - `zed/selfhost/check/s5a_core/types.zed` (`TypeEnv.scope_syms`, `struct_by_name`, `TrialTx`)
    - `zed/selfhost/check/erased/type_scope.zed` (`ScopedStructMap`, `scoped_struct_push`,
      `scoped_struct_bind`, `scoped_struct_pop`, `scoped_struct_get`)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Stage1CheckerFastSymIndexSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    1. **Linear-Scan Reference Semantics & Multi-Frame Lexical Shadowing**:
       - Append-order linear scan (`linLookupRev`) where the newest (rightmost) binding
         for a key shadows all earlier bindings, matching lexical shadowing.
       - Multi-frame lexical scope stack (`LinearScopeEnv`) supporting `push`, `bind`,
         and `pop`, proved equivalent to linear scan over flattened outer-to-inner bindings.

    2. **Concrete O(1) Hash-Bucketed Index (`HashBucketIndex`)**:
       - Parameterized by any bucket count `numBuckets > 0` and any deterministic hash
         function `hashFn : K → Nat` (including adversarial colliding hashes).
       - Proves `HashBucketIndex.build_lookup_eq_linLookupRev`: building the hash index over
         any declaration list yields exact lookup equivalence to `linLookupRev` for every key,
         preserving shadowing order and isolating distinct colliding keys.

    3. **Undo-Logged Scoped O(1) Overlay Index (`ScopedFastIndex`)**:
       - Models Stage 1 / `ScopedStructMap` & `TrialTx` with top-level `base`, active
         `overlay`, LIFO `undo` journal `List (K × Option V)`, and frame `marks`.
       - Proves full simulation invariant (`ScopedIndexWF`) across `fromBase`, `pushScope`,
         `bind`, and `popScope` (LIFO undo replay), guaranteeing that every O(1) `get`
         matches `linearScopeLookup` over `base` + active lexical frames, and that exiting
         a scope restores outer shadowed bindings or unbinds inner-only bindings.

    4. **Four-Namespace Checker State (`FastCheckerIndex` vs `LinearCheckerState`)**:
       - Simultaneously tracks all four Stage 1 checker namespaces:
         - `syms`    (lexical value / function symbols: `SymId → Option DeclId`)
         - `mods`    (module bindings: `SymId → Option ModId`)
         - `structs` (struct declarations: `SymId → Option DeclId`)
         - `enums`   (enum declarations: `SymId → Option DeclId`)
       - Proves arbitrary-length operation trace simulation (`execOps_preserves_wf`),
         exact lookup equivalence for all four namespaces, shadowing & scope-exit
         restoration, and strict cross-namespace isolation.

    5. **Five Constructive Negative Controls & Master Theorem**:
       - Counterexamples proving necessity of:
         (1) last-wins overwrite (vs first-wins insert-if-absent),
         (2) removing newly-bound keys on scope pop (vs leaking inner bindings),
         (3) key-checked collision chaining (vs direct bucket overwrite),
         (4) separate namespace tables (vs merged sym/struct crosstalk),
         (5) LIFO undo replay (vs FIFO replay corrupting double-shadowed bindings).
-/

namespace ZedVerify.Stage1CheckerFastSymIndexSound

-- ============================================================================
-- Section 1: Core Identifiers, Namespaces, and Linear-Scan Reference Semantics
-- ============================================================================

/-- Interned symbol identifier (`SymId.raw`). -/
abbrev SymId := Nat

/-- Unique declaration/definition identifier (`DefId.raw` / `DeclId.raw`). -/
abbrev DeclId := Nat

/-- Unique module identifier (`ModId.raw`). -/
abbrev ModId := Nat

/-- The four distinct Stage 1 checker lookup namespaces. -/
inductive NamespaceKind where
  | sym
  | mod
  | structDecl
  | enumDecl
  deriving DecidableEq, Repr

/-- Head-first (LIFO) linear scan over an association list: the leftmost matching key wins. -/
def linLookupHead {K V : Type} [DecidableEq K] : List (K × V) → K → Option V
  | [], _ => none
  | (k', v) :: rest, k => if k' = k then some v else linLookupHead rest k

/-- Append-order (last-wins) linear scan over a declaration log: the rightmost matching key
    shadows all earlier bindings of the same key. -/
def linLookupRev {K V : Type} [DecidableEq K] : List (K × V) → K → Option V
  | [], _ => none
  | (k', v) :: rest, k =>
      match linLookupRev rest k with
      | some vLater => some vLater
      | none => if k' = k then some v else none

/-- First-wins linear scan (contrasted with last-wins lexical shadowing in negative controls). -/
def linLookupFirst {K V : Type} [DecidableEq K] : List (K × V) → K → Option V
  | [], _ => none
  | (k', v) :: rest, k => if k' = k then some v else linLookupFirst rest k

theorem linLookupRev_nil {K V : Type} [DecidableEq K] (k : K) :
    linLookupRev ([] : List (K × V)) k = none := rfl

theorem linLookupRev_append {K V : Type} [DecidableEq K]
    (xs ys : List (K × V)) (k : K) :
    linLookupRev (xs ++ ys) k =
      match linLookupRev ys k with
      | some v => some v
      | none => linLookupRev xs k := by
  induction xs with
  | nil =>
      simp only [List.nil_append, linLookupRev]
      cases linLookupRev ys k <;> rfl
  | cons hd tl ih =>
      rcases hd with ⟨k', v⟩
      simp only [List.cons_append, linLookupRev, ih]
      cases linLookupRev ys k with
      | some vLater => rfl
      | none => rfl

theorem linLookupRev_snoc {K V : Type} [DecidableEq K]
    (xs : List (K × V)) (k' : K) (v : V) (k : K) :
    linLookupRev (xs ++ [(k', v)]) k =
      if k' = k then some v else linLookupRev xs k := by
  rw [linLookupRev_append]
  simp only [linLookupRev]
  by_cases h : k' = k
  · simp [h]
  · simp [h]

theorem linLookupHead_reverse_eq_linLookupRev {K V : Type} [DecidableEq K]
    (xs : List (K × V)) (k : K) :
    linLookupHead xs.reverse k = linLookupRev xs k := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k', v⟩
      rw [List.reverse_cons]
      have h_app : ∀ (as : List (K × V)),
          linLookupHead (as ++ [(k', v)]) k =
            match linLookupHead as k with
            | some vEarlier => some vEarlier
            | none => if k' = k then some v else none := by
        intro as
        induction as with
        | nil => simp [linLookupHead]
        | cons a rest iha =>
            rcases a with ⟨ak, av⟩
            simp only [List.cons_append, linLookupHead]
            by_cases h : ak = k
            · simp [h]
            · simp [h, iha]
      rw [h_app, ih]
      rfl

-- ============================================================================
-- Section 2: Multi-Frame Lexical Scope Stack (Linear Reference Semantics)
-- ============================================================================

/-- A single lexical scope frame storing bindings in append order (last binding shadows earlier). -/
abbrev ScopeFrame (K V : Type) := List (K × V)

/-- A lexical scope environment with a top-level base declaration list
    and a stack of nested lexical frames (head = innermost active frame). -/
structure LinearScopeEnv (K V : Type) where
  base   : List (K × V)
  frames : List (ScopeFrame K V)
  deriving Repr

/-- Lookup in a list of nested frames (head = innermost frame), falling back to outer frames. -/
def framesLinearLookup {K V : Type} [DecidableEq K] :
    List (ScopeFrame K V) → K → Option V
  | [], _ => none
  | f :: outer, k =>
      match linLookupRev f k with
      | some v => some v
      | none => framesLinearLookup outer k

/-- Reference linear lookup over base declarations + nested lexical frames. -/
def linearScopeLookup {K V : Type} [DecidableEq K]
    (env : LinearScopeEnv K V) (k : K) : Option V :=
  match framesLinearLookup env.frames k with
  | some v => some v
  | none => linLookupRev env.base k

/-- Flatten nested frames into a single outer-to-inner append-order declaration list. -/
def flattenFrames {K V : Type} : List (ScopeFrame K V) → List (K × V)
  | [] => []
  | f :: outer => flattenFrames outer ++ f

/-- Flatten a `LinearScopeEnv` into a single outer-to-inner append-order declaration list. -/
def flattenLinearEnv {K V : Type} (env : LinearScopeEnv K V) : List (K × V) :=
  env.base ++ flattenFrames env.frames

theorem framesLinearLookup_eq_flatten {K V : Type} [DecidableEq K]
    (frames : List (ScopeFrame K V)) (k : K) :
    framesLinearLookup frames k = linLookupRev (flattenFrames frames) k := by
  induction frames with
  | nil => rfl
  | cons f outer ih =>
      simp only [framesLinearLookup, flattenFrames, linLookupRev_append, ih]

/-- Multi-frame lexical lookup is identically equal to linear scan over the flattened
    outer-to-inner declaration sequence. -/
theorem linearScopeLookup_eq_flatten {K V : Type} [DecidableEq K]
    (env : LinearScopeEnv K V) (k : K) :
    linearScopeLookup env k = linLookupRev (flattenLinearEnv env) k := by
  simp only [linearScopeLookup, flattenLinearEnv, linLookupRev_append,
             framesLinearLookup_eq_flatten]

/-- Construct a `LinearScopeEnv` from top-level base declarations with no nested frames. -/
def linearScopeFromBase {K V : Type} (base : List (K × V)) : LinearScopeEnv K V :=
  { base := base, frames := [] }

/-- Push a fresh empty lexical scope frame. -/
def linearScopePush {K V : Type} (env : LinearScopeEnv K V) : LinearScopeEnv K V :=
  { env with frames := [] :: env.frames }

/-- Bind `(k, v)` in the innermost active scope frame (or in `base` if no frame is open). -/
def linearScopeBind {K V : Type} (env : LinearScopeEnv K V) (k : K) (v : V) :
    LinearScopeEnv K V :=
  match env.frames with
  | [] => { env with base := env.base ++ [(k, v)] }
  | f :: outer => { env with frames := (f ++ [(k, v)]) :: outer }

/-- Pop the innermost active scope frame (no-op if no frame is open). -/
def linearScopePop {K V : Type} (env : LinearScopeEnv K V) : LinearScopeEnv K V :=
  match env.frames with
  | [] => env
  | _ :: outer => { env with frames := outer }

theorem linearScopeLookup_push {K V : Type} [DecidableEq K]
    (env : LinearScopeEnv K V) (k : K) :
    linearScopeLookup (linearScopePush env) k = linearScopeLookup env k := by
  simp [linearScopePush, linearScopeLookup, framesLinearLookup, linLookupRev]

theorem linearScopeLookup_bind {K V : Type} [DecidableEq K]
    (env : LinearScopeEnv K V) (k' : K) (v : V) (k : K) :
    linearScopeLookup (linearScopeBind env k' v) k =
      if k' = k then some v else linearScopeLookup env k := by
  cases hf : env.frames with
  | nil =>
      simp only [linearScopeBind, hf, linearScopeLookup, framesLinearLookup, linLookupRev_snoc]
  | cons f outer =>
      simp only [linearScopeBind, hf, linearScopeLookup, framesLinearLookup, linLookupRev_snoc]
      by_cases h : k' = k
      · simp [h]
      · simp [h]

theorem linearScopePop_push {K V : Type} (env : LinearScopeEnv K V) :
    linearScopePop (linearScopePush env) = env := rfl

-- ============================================================================
-- Section 3: Concrete O(1) Hash-Bucketed Lookup Index (`HashBucketIndex`)
-- ============================================================================

/-- Concrete O(1) hash-bucketed lookup index parameterized by:
    - `numBuckets`: number of hash buckets (`> 0`)
    - `hashFn`: arbitrary deterministic hash function `K → Nat`
    - `buckets`: bucket array storing newest-first deduplicated collision chains. -/
structure HashBucketIndex (K V : Type) where
  numBuckets : Nat
  hPos       : numBuckets > 0
  hashFn     : K → Nat
  buckets    : Nat → List (K × V)

/-- Compute the bucket slot in `[0, numBuckets)` for key `k`. -/
def HashBucketIndex.slot {K V : Type} (idx : HashBucketIndex K V) (k : K) : Nat :=
  idx.hashFn k % idx.numBuckets

theorem HashBucketIndex.slot_lt {K V : Type} (idx : HashBucketIndex K V) (k : K) :
    idx.slot k < idx.numBuckets :=
  Nat.mod_lt (idx.hashFn k) idx.hPos

/-- Empty O(1) hash-bucketed index. -/
def HashBucketIndex.empty {K V : Type} (numBuckets : Nat) (hPos : numBuckets > 0)
    (hashFn : K → Nat) : HashBucketIndex K V :=
  { numBuckets := numBuckets
    hPos := hPos
    hashFn := hashFn
    buckets := fun _ => [] }

/-- O(1) bucket-scoped lookup: probes only `buckets (slot k)`. -/
def HashBucketIndex.lookup {K V : Type} [DecidableEq K]
    (idx : HashBucketIndex K V) (k : K) : Option V :=
  linLookupHead (idx.buckets (idx.slot k)) k

/-- Remove all occurrences of key `k` from a bucket chain. -/
def chainRemove {K V : Type} [DecidableEq K] (k : K) : List (K × V) → List (K × V)
  | [] => []
  | (k', v) :: rest =>
      if k' = k then chainRemove k rest else (k', v) :: chainRemove k rest

/-- O(1) bucket-scoped overwrite insert (last-wins shadowing):
    replaces any existing binding for `k` in `slot k` with `(k, v)` at the bucket head,
    keeping bucket chains deduplicated per key. -/
def HashBucketIndex.set {K V : Type} [DecidableEq K]
    (idx : HashBucketIndex K V) (k : K) (v : V) : HashBucketIndex K V :=
  let s := idx.slot k
  { idx with
    buckets := fun b =>
      if b = s then (k, v) :: chainRemove k (idx.buckets s) else idx.buckets b }

/-- O(1) bucket-scoped key removal. -/
def HashBucketIndex.remove {K V : Type} [DecidableEq K]
    (idx : HashBucketIndex K V) (k : K) : HashBucketIndex K V :=
  let s := idx.slot k
  { idx with
    buckets := fun b =>
      if b = s then chainRemove k (idx.buckets s) else idx.buckets b }

/-- Build an O(1) hash-bucketed index by folding `set` over an append-order declaration list. -/
def HashBucketIndex.build {K V : Type} [DecidableEq K]
    (numBuckets : Nat) (hPos : numBuckets > 0) (hashFn : K → Nat)
    (decls : List (K × V)) : HashBucketIndex K V :=
  decls.foldl (fun acc kv => acc.set kv.1 kv.2) (HashBucketIndex.empty numBuckets hPos hashFn)

theorem linLookupHead_chainRemove_self {K V : Type} [DecidableEq K]
    (chain : List (K × V)) (k : K) :
    linLookupHead (chainRemove k chain) k = none := by
  induction chain with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k', v⟩
      simp only [chainRemove]
      by_cases h : k' = k
      · simp [h, ih]
      · simp [h, linLookupHead, ih]

theorem linLookupHead_chainRemove_ne {K V : Type} [DecidableEq K]
    (chain : List (K × V)) {k1 k2 : K} (hne : k1 ≠ k2) :
    linLookupHead (chainRemove k1 chain) k2 = linLookupHead chain k2 := by
  induction chain with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k', v⟩
      simp only [chainRemove]
      by_cases h1 : k' = k1
      · subst h1
        simp only [↓reduceIte, linLookupHead, hne]
        exact ih
      · by_cases h2 : k' = k2
        · subst h2
          simp [h1, linLookupHead]
        · simp [h1, h2, linLookupHead, ih]

/-- Core `HashBucketIndex.set` lookup law: works regardless of hash collisions. -/
theorem HashBucketIndex.lookup_set {K V : Type} [DecidableEq K]
    (idx : HashBucketIndex K V) (k' : K) (v : V) (k : K) :
    (idx.set k' v).lookup k = if k' = k then some v else idx.lookup k := by
  simp only [HashBucketIndex.lookup, HashBucketIndex.set, HashBucketIndex.slot]
  by_cases heq : k' = k
  · subst heq
    simp [linLookupHead]
  · by_cases hsl : idx.hashFn k % idx.numBuckets = idx.hashFn k' % idx.numBuckets
    · simp only [heq, ↓reduceIte, hsl, linLookupHead]
      rw [linLookupHead_chainRemove_ne _ heq]
    · simp [heq, hsl]

/-- Core `HashBucketIndex.remove` lookup law: removes only `k'`, preserving colliding siblings. -/
theorem HashBucketIndex.lookup_remove {K V : Type} [DecidableEq K]
    (idx : HashBucketIndex K V) (k' : K) (k : K) :
    (idx.remove k').lookup k = if k' = k then none else idx.lookup k := by
  simp only [HashBucketIndex.lookup, HashBucketIndex.remove, HashBucketIndex.slot]
  by_cases heq : k' = k
  · subst heq
    simp [linLookupHead_chainRemove_self]
  · by_cases hsl : idx.hashFn k % idx.numBuckets = idx.hashFn k' % idx.numBuckets
    · simp only [heq, ↓reduceIte, hsl]
      rw [linLookupHead_chainRemove_ne _ heq]
    · simp [heq, hsl]

/-- Helper: folding `set` from any starting index `acc` matches `linLookupRev` with fallback `acc`. -/
theorem HashBucketIndex.foldl_set_lookup {K V : Type} [DecidableEq K]
    (decls : List (K × V)) (acc : HashBucketIndex K V) (k : K) :
    (decls.foldl (fun a kv => a.set kv.1 kv.2) acc).lookup k =
      match linLookupRev decls k with
      | some v => some v
      | none => acc.lookup k := by
  induction decls generalizing acc with
  | nil =>
      simp [linLookupRev]
  | cons hd tl ih =>
      rcases hd with ⟨k', v⟩
      simp only [List.foldl_cons, linLookupRev]
      rw [ih]
      cases linLookupRev tl k with
      | some vLater => rfl
      | none =>
          rw [HashBucketIndex.lookup_set]
          by_cases h : k' = k
          · simp [h]
          · simp [h]

/-- **Theorem 1 (O(1) Hash-Bucketed Build Equivalence to Linear Scan)**:
    For any `numBuckets > 0`, any hash function `hashFn`, and any append-order declaration list
    `decls`, the O(1) hash index lookup equals `linLookupRev decls k` for every key `k`. -/
theorem HashBucketIndex.build_lookup_eq_linLookupRev {K V : Type} [DecidableEq K]
    (numBuckets : Nat) (hPos : numBuckets > 0) (hashFn : K → Nat)
    (decls : List (K × V)) (k : K) :
    (HashBucketIndex.build numBuckets hPos hashFn decls).lookup k = linLookupRev decls k := by
  unfold HashBucketIndex.build
  rw [HashBucketIndex.foldl_set_lookup]
  have hempty : (HashBucketIndex.empty (V := V) numBuckets hPos hashFn).lookup k = none := by
    simp [HashBucketIndex.empty, HashBucketIndex.lookup, linLookupHead]
  rw [hempty]
  cases linLookupRev decls k <;> rfl

/-- **Theorem 2 (Hash-Collision Isolation & Shadowing Preservation)**:
    Even when `k1 ≠ k2` collide into the exact same bucket (`slot k1 = slot k2`),
    inserting `(k2, v2)` preserves `k1`'s binding, and subsequently shadowing `k1` with `v1'`
    updates `k1` while preserving `k2`. -/
theorem HashBucketIndex.collision_isolation_and_shadow {K V : Type} [DecidableEq K]
    (idx : HashBucketIndex K V) {k1 k2 : K} (hne : k1 ≠ k2)
    (v1 v2 v1' : V) :
    let idx1 := ((idx.set k1 v1).set k2 v2)
    let idx2 := idx1.set k1 v1'
    idx1.lookup k1 = some v1 ∧
    idx1.lookup k2 = some v2 ∧
    idx2.lookup k1 = some v1' ∧
    idx2.lookup k2 = some v2 := by
  have hne' : k2 ≠ k1 := fun h => hne h.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [HashBucketIndex.lookup_set, hne']
  · simp [HashBucketIndex.lookup_set]
  · simp [HashBucketIndex.lookup_set]
  · simp [HashBucketIndex.lookup_set, hne]

-- ============================================================================
-- Section 4: Undo-Logged Scoped O(1) Index (`ScopedFastIndex` / `TrialTx`)
-- ============================================================================

/-- Undo-logged O(1) scoped lookup index mirroring Stage 1 `ScopedStructMap` and `TrialTx`:
    - `base`: top-level O(1) hash-bucketed index
    - `overlay`: active lexical scope O(1) hash-bucketed index
    - `undo`: LIFO undo journal (head = most recent binding), storing `(key, prevOverlayVal)`
    - `marks`: LIFO stack of frame checkpoints (`undo.length` at each `pushScope`) -/
structure ScopedFastIndex (K V : Type) where
  base    : HashBucketIndex K V
  overlay : HashBucketIndex K V
  undo    : List (K × Option V)
  marks   : List Nat

/-- Construct a `ScopedFastIndex` from a top-level declaration list `baseDecls`. -/
def ScopedFastIndex.fromBase {K V : Type} [DecidableEq K]
    (numBuckets : Nat) (hPos : numBuckets > 0) (hashFn : K → Nat)
    (baseDecls : List (K × V)) : ScopedFastIndex K V :=
  { base    := HashBucketIndex.build numBuckets hPos hashFn baseDecls
    overlay := HashBucketIndex.empty numBuckets hPos hashFn
    undo    := []
    marks   := [] }

/-- O(1) scoped lookup: probes `overlay` first, then falls back to `base`.
    Mirrors `scoped_struct_get` in `zed/selfhost/check/erased/type_scope.zed`. -/
def ScopedFastIndex.get {K V : Type} [DecidableEq K]
    (m : ScopedFastIndex K V) (k : K) : Option V :=
  match m.overlay.lookup k with
  | some v => some v
  | none   => m.base.lookup k

/-- Push a new lexical scope frame by recording the current `undo.length` mark. -/
def ScopedFastIndex.pushScope {K V : Type} (m : ScopedFastIndex K V) : ScopedFastIndex K V :=
  { m with marks := m.undo.length :: m.marks }

/-- Bind `(k, v)` in the active lexical scope:
    - If a lexical frame is open (`marks ≠ []`), records `(k, overlay.lookup k)` in `undo`
      and updates `overlay` in O(1).
    - If no lexical frame is open (`marks = []`), updates `base` in O(1). -/
def ScopedFastIndex.bind {K V : Type} [DecidableEq K]
    (m : ScopedFastIndex K V) (k : K) (v : V) : ScopedFastIndex K V :=
  match m.marks with
  | [] => { m with base := m.base.set k v }
  | _ :: _ =>
      let prev := m.overlay.lookup k
      { m with
        overlay := m.overlay.set k v
        undo    := (k, prev) :: m.undo }

/-- Replay `n` entries from the head of the LIFO `undo` journal onto `overlay`. -/
def replayUndoSteps {K V : Type} [DecidableEq K] :
    Nat → HashBucketIndex K V → List (K × Option V) →
      (HashBucketIndex K V × List (K × Option V))
  | 0, ov, u => (ov, u)
  | _ + 1, ov, [] => (ov, [])
  | n + 1, ov, (k, prev) :: rest =>
      let ov' := match prev with
        | none   => ov.remove k
        | some p => ov.set k p
      replayUndoSteps n ov' rest

/-- Pop the innermost lexical scope frame by replaying the LIFO `undo` journal back to `mark`.
    Mirrors `scoped_struct_pop` and `type_env_rollback_tx`. -/
def ScopedFastIndex.popScope {K V : Type} [DecidableEq K]
    (m : ScopedFastIndex K V) : ScopedFastIndex K V :=
  match m.marks with
  | [] => m
  | mark :: restMarks =>
      let steps := m.undo.length - mark
      let res := replayUndoSteps steps m.overlay m.undo
      { m with
        overlay := res.1
        undo    := res.2
        marks   := restMarks }

/-- Inductive invariant relating the linear frame stack `frames` to the LIFO undo journal `u`
    and frame checkpoint marks `ms`. Decoupled from concrete hash-bucket layout so that
    pointwise-equivalent overlays after undo replay satisfy the invariant directly. -/
inductive UndoJournalWF {K V : Type} [DecidableEq K] :
    List (ScopeFrame K V) → List (K × Option V) → List Nat → Prop where
  | nil :
      UndoJournalWF [] [] []
  | push (outer : List (ScopeFrame K V)) (u : List (K × Option V)) (ms : List Nat)
      (hOuter : UndoJournalWF outer u ms) :
      UndoJournalWF ([] :: outer) u (u.length :: ms)
  | bind (f : ScopeFrame K V) (outer : List (ScopeFrame K V))
      (u : List (K × Option V)) (m0 : Nat) (ms : List Nat) (k : K) (v : V)
      (hPrev : UndoJournalWF (f :: outer) u (m0 :: ms)) :
      UndoJournalWF ((f ++ [(k, v)]) :: outer)
        ((k, framesLinearLookup (f :: outer) k) :: u) (m0 :: ms)

/-- Full well-formedness invariant relating `LinearScopeEnv` and `ScopedFastIndex`. -/
structure ScopedIndexWF {K V : Type} [DecidableEq K]
    (lin : LinearScopeEnv K V) (fast : ScopedFastIndex K V) : Prop where
  baseEq    : ∀ k, fast.base.lookup k = linLookupRev lin.base k
  overlayEq : ∀ k, fast.overlay.lookup k = framesLinearLookup lin.frames k
  journalWF : UndoJournalWF lin.frames fast.undo fast.marks

theorem UndoJournalWF.marks_nil_iff {K V : Type} [DecidableEq K]
    {frames : List (ScopeFrame K V)} {u : List (K × Option V)} {ms : List Nat}
    (hwf : UndoJournalWF frames u ms) :
    ms = [] ↔ frames = [] := by
  cases hwf <;> simp

theorem UndoJournalWF.mark_le_len {K V : Type} [DecidableEq K]
    {f : ScopeFrame K V} {outer : List (ScopeFrame K V)}
    {u : List (K × Option V)} {m0 : Nat} {ms : List Nat}
    (hwf : UndoJournalWF (f :: outer) u (m0 :: ms)) :
    m0 ≤ u.length := by
  generalize hfr : (f :: outer) = fr at hwf
  generalize hms : (m0 :: ms) = ms' at hwf
  induction hwf generalizing f outer m0 ms with
  | nil => cases hfr
  | push outer' u' ms'' _ _ =>
      cases hms
      exact Nat.le_refl _
  | bind f' outer' u' m0' ms'' k' v' _ ih =>
      cases hms
      exact Nat.le_succ_of_le (ih rfl rfl)

/-- Applying the single head undo entry `(k', framesLinearLookup (f' :: outer) k')` to an
    overlay matching `(f' ++ [(k', v')]) :: outer` restores `framesLinearLookup (f' :: outer)`
    on every key `x`. -/
theorem undo_step_restores_frame {K V : Type} [DecidableEq K]
    (f' : ScopeFrame K V) (outer : List (ScopeFrame K V))
    (ov : HashBucketIndex K V) (k' : K) (v' : V)
    (hov : ∀ x, ov.lookup x = framesLinearLookup ((f' ++ [(k', v')]) :: outer) x) :
    ∀ x,
      (match framesLinearLookup (f' :: outer) k' with
       | none   => ov.remove k'
       | some p => ov.set k' p).lookup x = framesLinearLookup (f' :: outer) x := by
  intro x
  cases hprev : framesLinearLookup (f' :: outer) k' with
  | none =>
      rw [HashBucketIndex.lookup_remove]
      by_cases h : k' = x
      · subst h; simp [hprev]
      · simp only [h, ↓reduceIte, hov x, framesLinearLookup, linLookupRev_snoc]
  | some p =>
      rw [HashBucketIndex.lookup_set]
      by_cases h : k' = x
      · subst h; simp [hprev]
      · simp only [h, ↓reduceIte, hov x, framesLinearLookup, linLookupRev_snoc]

/-- Replaying `u.length - m0` LIFO undo steps on a well-formed frame restores an overlay
    matching `framesLinearLookup outer` on every key and yields the exact outer undo log `uOuter`
    satisfying `UndoJournalWF outer uOuter ms`. -/
theorem UndoJournalWF.replay_pop_restores {K V : Type} [DecidableEq K]
    {f : ScopeFrame K V} {outer : List (ScopeFrame K V)}
    {u : List (K × Option V)} {m0 : Nat} {ms : List Nat}
    (hwf : UndoJournalWF (f :: outer) u (m0 :: ms)) :
    ∀ (ov : HashBucketIndex K V),
      (∀ x, ov.lookup x = framesLinearLookup (f :: outer) x) →
      let res := replayUndoSteps (u.length - m0) ov u
      (∀ x, res.1.lookup x = framesLinearLookup outer x) ∧
      UndoJournalWF outer res.2 ms := by
  generalize hfr : (f :: outer) = fr at hwf
  generalize hms : (m0 :: ms) = ms' at hwf
  induction hwf generalizing f outer m0 ms with
  | nil => cases hfr
  | push outer' u' ms'' hOuter _ =>
      cases hfr
      cases hms
      intro ov hov
      simp only [Nat.sub_self, replayUndoSteps]
      refine ⟨?_, hOuter⟩
      intro x
      have hx := hov x
      simp only [framesLinearLookup, linLookupRev] at hx
      exact hx
  | bind f' outer' u' m0' ms'' k' v' hPrev ih =>
      cases hfr
      cases hms
      intro ov hov
      have hle : m0' ≤ u'.length := hPrev.mark_le_len
      have hsub : (u'.length + 1) - m0' = (u'.length - m0') + 1 := Nat.succ_sub hle
      simp only [List.length_cons, hsub, replayUndoSteps]
      have hov1 := undo_step_restores_frame f' outer' ov k' v' hov
      exact ih rfl rfl _ hov1

/-- **Theorem 3 (O(1) Scoped Lookup Equivalence to Linear Scan)**:
    Under `ScopedIndexWF`, O(1) `fast.get k` equals `linearScopeLookup lin k` (and therefore
    `linLookupRev (flattenLinearEnv lin) k`) for every key `k`. -/
theorem ScopedIndexWF.lookup_eq_linear {K V : Type} [DecidableEq K]
    {lin : LinearScopeEnv K V} {fast : ScopedFastIndex K V}
    (hwf : ScopedIndexWF lin fast) (k : K) :
    fast.get k = linearScopeLookup lin k := by
  simp only [ScopedFastIndex.get, linearScopeLookup, hwf.overlayEq k, hwf.baseEq k]

theorem ScopedIndexWF.lookup_eq_flatten {K V : Type} [DecidableEq K]
    {lin : LinearScopeEnv K V} {fast : ScopedFastIndex K V}
    (hwf : ScopedIndexWF lin fast) (k : K) :
    fast.get k = linLookupRev (flattenLinearEnv lin) k := by
  rw [hwf.lookup_eq_linear, linearScopeLookup_eq_flatten]

/-- Preservation of `ScopedIndexWF` for `fromBase`. -/
theorem ScopedIndexWF.fromBase {K V : Type} [DecidableEq K]
    (numBuckets : Nat) (hPos : numBuckets > 0) (hashFn : K → Nat)
    (baseDecls : List (K × V)) :
    ScopedIndexWF (linearScopeFromBase baseDecls)
      (ScopedFastIndex.fromBase numBuckets hPos hashFn baseDecls) := by
  refine ⟨?_, ?_, UndoJournalWF.nil⟩
  · intro k
    exact HashBucketIndex.build_lookup_eq_linLookupRev numBuckets hPos hashFn baseDecls k
  · intro k
    simp [ScopedFastIndex.fromBase, HashBucketIndex.empty, HashBucketIndex.lookup,
          linLookupHead, linearScopeFromBase, framesLinearLookup]

/-- Preservation of `ScopedIndexWF` for `pushScope`. -/
theorem ScopedIndexWF.pushScope {K V : Type} [DecidableEq K]
    {lin : LinearScopeEnv K V} {fast : ScopedFastIndex K V}
    (hwf : ScopedIndexWF lin fast) :
    ScopedIndexWF (linearScopePush lin) fast.pushScope := by
  refine ⟨hwf.baseEq, ?_, UndoJournalWF.push lin.frames fast.undo fast.marks hwf.journalWF⟩
  intro k
  simp only [ScopedFastIndex.pushScope, linearScopePush, framesLinearLookup, linLookupRev]
  exact hwf.overlayEq k

/-- Preservation of `ScopedIndexWF` for `bind`. -/
theorem ScopedIndexWF.bind {K V : Type} [DecidableEq K]
    {lin : LinearScopeEnv K V} {fast : ScopedFastIndex K V}
    (hwf : ScopedIndexWF lin fast) (k : K) (v : V) :
    ScopedIndexWF (linearScopeBind lin k v) (fast.bind k v) := by
  cases hm : fast.marks with
  | nil =>
      have hfr : lin.frames = [] := (hwf.journalWF.marks_nil_iff).mp hm
      refine ⟨?_, ?_, ?_⟩
      · intro x
        simp only [ScopedFastIndex.bind, hm, linearScopeBind, hfr,
                   HashBucketIndex.lookup_set, linLookupRev_snoc, hwf.baseEq x]
      · intro x
        simp only [ScopedFastIndex.bind, hm, linearScopeBind, hfr]
        rw [← hfr]
        exact hwf.overlayEq x
      · simp only [ScopedFastIndex.bind, hm, linearScopeBind, hfr]
        rw [← hfr, ← hm]
        exact hwf.journalWF
  | cons m0 ms =>
      cases hfr : lin.frames with
      | nil =>
          have hmNil : fast.marks = [] := (hwf.journalWF.marks_nil_iff).mpr hfr
          rw [hm] at hmNil
          cases hmNil
      | cons f outer =>
          have hJ : UndoJournalWF (f :: outer) fast.undo (m0 :: ms) := by
            rw [← hfr, ← hm]
            exact hwf.journalWF
          have hPrevEq : fast.overlay.lookup k = framesLinearLookup (f :: outer) k := by
            rw [← hfr]
            exact hwf.overlayEq k
          refine ⟨?_, ?_, ?_⟩
          · intro x
            simp only [ScopedFastIndex.bind, hm, linearScopeBind, hfr]
            exact hwf.baseEq x
          · intro x
            simp only [ScopedFastIndex.bind, hm, linearScopeBind, hfr,
                       HashBucketIndex.lookup_set, framesLinearLookup, linLookupRev_snoc]
            by_cases h : k = x
            · simp [h]
            · have hx := hwf.overlayEq x
              rw [hfr] at hx
              simp only [framesLinearLookup] at hx
              simp [h, hx]
          · simp only [ScopedFastIndex.bind, hm, linearScopeBind, hfr, hPrevEq]
            exact UndoJournalWF.bind f outer fast.undo m0 ms k v hJ

/-- Preservation of `ScopedIndexWF` for `popScope`. -/
theorem ScopedIndexWF.popScope {K V : Type} [DecidableEq K]
    {lin : LinearScopeEnv K V} {fast : ScopedFastIndex K V}
    (hwf : ScopedIndexWF lin fast) :
    ScopedIndexWF (linearScopePop lin) fast.popScope := by
  cases hm : fast.marks with
  | nil =>
      have hfr : lin.frames = [] := (hwf.journalWF.marks_nil_iff).mp hm
      simp only [ScopedFastIndex.popScope, hm, linearScopePop, hfr]
      exact hwf
  | cons m0 ms =>
      cases hfr : lin.frames with
      | nil =>
          have hmNil : fast.marks = [] := (hwf.journalWF.marks_nil_iff).mpr hfr
          rw [hm] at hmNil
          cases hmNil
      | cons f outer =>
          have hJ : UndoJournalWF (f :: outer) fast.undo (m0 :: ms) := by
            rw [← hfr, ← hm]
            exact hwf.journalWF
          have hOv : ∀ x, fast.overlay.lookup x = framesLinearLookup (f :: outer) x := by
            intro x
            rw [← hfr]
            exact hwf.overlayEq x
          have hPop := hJ.replay_pop_restores fast.overlay hOv
          simp only [ScopedFastIndex.popScope, hm, linearScopePop, hfr]
          exact ⟨hwf.baseEq, hPop.1, hPop.2⟩

/-- **Theorem 4 (Shadowing & Scope-Exit Restoration Theorem)**:
    Starting from any well-formed `ScopedFastIndex`, pushing a scope, shadowing `k` with
    `vInner` (even multiple times: `vMid` then `vInner`), and then popping the scope:
    - While inside the inner scope: `fast.get k = some vInner` (inner shadows outer).
    - After `popScope`: `fast.get k` is restored to the exact pre-push value
      (`some vOuter` if previously bound, or `none` if previously unbound), matching
      the linear reference at every point! -/
theorem ScopedIndexWF.shadow_and_restore {K V : Type} [DecidableEq K]
    {lin : LinearScopeEnv K V} {fast : ScopedFastIndex K V}
    (hwf : ScopedIndexWF lin fast) (k : K) (vMid vInner : V) :
    let fastIn1 := (fast.pushScope).bind k vMid
    let fastIn2 := fastIn1.bind k vInner
    let fastOut := fastIn2.popScope
    fastIn1.get k = some vMid ∧
    fastIn2.get k = some vInner ∧
    (∀ x, fastOut.get x = fast.get x) := by
  have hwfP := hwf.pushScope
  have hwf1 := hwfP.bind k vMid
  have hwf2 := hwf1.bind k vInner
  have hwfOut := hwf2.popScope
  refine ⟨?_, ?_, ?_⟩
  · simp [hwf1.lookup_eq_linear, linearScopeLookup_bind]
  · simp [hwf2.lookup_eq_linear, linearScopeLookup_bind]
  · intro x
    rw [hwfOut.lookup_eq_linear, hwf.lookup_eq_linear]
    simp [linearScopePop, linearScopeBind, linearScopePush]

-- ============================================================================
-- Section 5: Four-Namespace Stage 1 Checker State & Trace Bisimulation
-- ============================================================================

/-- Reference linear-scan Stage 1 checker state holding all four namespaces:
    `syms`, `mods`, `structs`, and `enums`. -/
structure LinearCheckerState where
  syms    : LinearScopeEnv SymId DeclId
  mods    : LinearScopeEnv SymId ModId
  structs : LinearScopeEnv SymId DeclId
  enums   : LinearScopeEnv SymId DeclId
  deriving Repr

/-- Fast O(1) Stage 1 checker lookup index holding four independent `ScopedFastIndex` tables. -/
structure FastCheckerIndex where
  syms    : ScopedFastIndex SymId DeclId
  mods    : ScopedFastIndex SymId ModId
  structs : ScopedFastIndex SymId DeclId
  enums   : ScopedFastIndex SymId DeclId

/-- Stage 1 checker scope & declaration operations across all four namespaces. -/
inductive CheckerOp where
  | pushScope
  | popScope
  | bindSym    (name : SymId) (decl : DeclId)
  | bindMod    (name : SymId) (modId : ModId)
  | bindStruct (name : SymId) (decl : DeclId)
  | bindEnum   (name : SymId) (decl : DeclId)
  deriving DecidableEq, Repr

/-- Initialize linear checker state from top-level declarations. -/
def linearCheckerInit
    (baseSyms : List (SymId × DeclId))
    (baseMods : List (SymId × ModId))
    (baseStructs : List (SymId × DeclId))
    (baseEnums : List (SymId × DeclId)) : LinearCheckerState :=
  { syms    := linearScopeFromBase baseSyms
    mods    := linearScopeFromBase baseMods
    structs := linearScopeFromBase baseStructs
    enums   := linearScopeFromBase baseEnums }

/-- Initialize O(1) fast checker index from top-level declarations with arbitrary hash configs. -/
def fastCheckerInit
    (bSym : Nat) (hSym : bSym > 0) (fSym : SymId → Nat)
    (bMod : Nat) (hMod : bMod > 0) (fMod : SymId → Nat)
    (bStr : Nat) (hStr : bStr > 0) (fStr : SymId → Nat)
    (bEnm : Nat) (hEnm : bEnm > 0) (fEnm : SymId → Nat)
    (baseSyms : List (SymId × DeclId))
    (baseMods : List (SymId × ModId))
    (baseStructs : List (SymId × DeclId))
    (baseEnums : List (SymId × DeclId)) : FastCheckerIndex :=
  { syms    := ScopedFastIndex.fromBase bSym hSym fSym baseSyms
    mods    := ScopedFastIndex.fromBase bMod hMod fMod baseMods
    structs := ScopedFastIndex.fromBase bStr hStr fStr baseStructs
    enums   := ScopedFastIndex.fromBase bEnm hEnm fEnm baseEnums }

/-- Execute one `CheckerOp` on the linear reference state. -/
def stepLinearChecker (st : LinearCheckerState) : CheckerOp → LinearCheckerState
  | .pushScope =>
      { syms    := linearScopePush st.syms
        mods    := linearScopePush st.mods
        structs := linearScopePush st.structs
        enums   := linearScopePush st.enums }
  | .popScope =>
      { syms    := linearScopePop st.syms
        mods    := linearScopePop st.mods
        structs := linearScopePop st.structs
        enums   := linearScopePop st.enums }
  | .bindSym name decl =>
      { st with syms := linearScopeBind st.syms name decl }
  | .bindMod name modId =>
      { st with mods := linearScopeBind st.mods name modId }
  | .bindStruct name decl =>
      { st with structs := linearScopeBind st.structs name decl }
  | .bindEnum name decl =>
      { st with enums := linearScopeBind st.enums name decl }

/-- Execute one `CheckerOp` on the O(1) fast checker index. -/
def stepFastChecker (idx : FastCheckerIndex) : CheckerOp → FastCheckerIndex
  | .pushScope =>
      { syms    := idx.syms.pushScope
        mods    := idx.mods.pushScope
        structs := idx.structs.pushScope
        enums   := idx.enums.pushScope }
  | .popScope =>
      { syms    := idx.syms.popScope
        mods    := idx.mods.popScope
        structs := idx.structs.popScope
        enums   := idx.enums.popScope }
  | .bindSym name decl =>
      { idx with syms := idx.syms.bind name decl }
  | .bindMod name modId =>
      { idx with mods := idx.mods.bind name modId }
  | .bindStruct name decl =>
      { idx with structs := idx.structs.bind name decl }
  | .bindEnum name decl =>
      { idx with enums := idx.enums.bind name decl }

/-- Execute an arbitrary sequence of `CheckerOp`s on the linear reference state. -/
def execLinearOps (st : LinearCheckerState) (ops : List CheckerOp) : LinearCheckerState :=
  ops.foldl stepLinearChecker st

/-- Execute an arbitrary sequence of `CheckerOp`s on the O(1) fast checker index. -/
def execFastOps (idx : FastCheckerIndex) (ops : List CheckerOp) : FastCheckerIndex :=
  ops.foldl stepFastChecker idx

/-- Full four-namespace well-formedness relation between `LinearCheckerState` and `FastCheckerIndex`. -/
structure CheckerIndexWF (lin : LinearCheckerState) (fast : FastCheckerIndex) : Prop where
  symsWF    : ScopedIndexWF lin.syms fast.syms
  modsWF    : ScopedIndexWF lin.mods fast.mods
  structsWF : ScopedIndexWF lin.structs fast.structs
  enumsWF   : ScopedIndexWF lin.enums fast.enums

theorem CheckerIndexWF.init
    (bSym : Nat) (hSym : bSym > 0) (fSym : SymId → Nat)
    (bMod : Nat) (hMod : bMod > 0) (fMod : SymId → Nat)
    (bStr : Nat) (hStr : bStr > 0) (fStr : SymId → Nat)
    (bEnm : Nat) (hEnm : bEnm > 0) (fEnm : SymId → Nat)
    (baseSyms : List (SymId × DeclId))
    (baseMods : List (SymId × ModId))
    (baseStructs : List (SymId × DeclId))
    (baseEnums : List (SymId × DeclId)) :
    CheckerIndexWF
      (linearCheckerInit baseSyms baseMods baseStructs baseEnums)
      (fastCheckerInit bSym hSym fSym bMod hMod fMod bStr hStr fStr bEnm hEnm fEnm
        baseSyms baseMods baseStructs baseEnums) :=
  ⟨ ScopedIndexWF.fromBase bSym hSym fSym baseSyms
  , ScopedIndexWF.fromBase bMod hMod fMod baseMods
  , ScopedIndexWF.fromBase bStr hStr fStr baseStructs
  , ScopedIndexWF.fromBase bEnm hEnm fEnm baseEnums ⟩

/-- Single-step preservation of `CheckerIndexWF` for every `CheckerOp`. -/
theorem CheckerIndexWF.step
    {lin : LinearCheckerState} {fast : FastCheckerIndex}
    (hwf : CheckerIndexWF lin fast) (op : CheckerOp) :
    CheckerIndexWF (stepLinearChecker lin op) (stepFastChecker fast op) := by
  cases op with
  | pushScope =>
      exact ⟨hwf.symsWF.pushScope, hwf.modsWF.pushScope,
             hwf.structsWF.pushScope, hwf.enumsWF.pushScope⟩
  | popScope =>
      exact ⟨hwf.symsWF.popScope, hwf.modsWF.popScope,
             hwf.structsWF.popScope, hwf.enumsWF.popScope⟩
  | bindSym name decl =>
      exact ⟨hwf.symsWF.bind name decl, hwf.modsWF, hwf.structsWF, hwf.enumsWF⟩
  | bindMod name modId =>
      exact ⟨hwf.symsWF, hwf.modsWF.bind name modId, hwf.structsWF, hwf.enumsWF⟩
  | bindStruct name decl =>
      exact ⟨hwf.symsWF, hwf.modsWF, hwf.structsWF.bind name decl, hwf.enumsWF⟩
  | bindEnum name decl =>
      exact ⟨hwf.symsWF, hwf.modsWF, hwf.structsWF, hwf.enumsWF.bind name decl⟩

/-- **Theorem 5 (Arbitrary-Length Checker Trace Simulation)**:
    Executing any sequence of push/pop/bind operations preserves `CheckerIndexWF`. -/
theorem CheckerIndexWF.execOps
    {lin : LinearCheckerState} {fast : FastCheckerIndex}
    (hwf : CheckerIndexWF lin fast) (ops : List CheckerOp) :
    CheckerIndexWF (execLinearOps lin ops) (execFastOps fast ops) := by
  induction ops generalizing lin fast with
  | nil => exact hwf
  | cons op rest ih =>
      exact ih (hwf.step op)

/-- **Theorem 6 (All-4-Namespaces O(1) Lookup Equivalence After Arbitrary Trace)**:
    After initializing from any top-level declarations and executing any sequence of
    scope and binding operations, O(1) lookup in all four namespaces (`syms`, `mods`,
    `structs`, `enums`) agrees identically with linear scan over the flattened
    outer-to-inner declaration history! -/
theorem checker_fast_index_equiv_linear_all_namespaces
    {lin : LinearCheckerState} {fast : FastCheckerIndex}
    (hwf : CheckerIndexWF lin fast) (ops : List CheckerOp) (k : SymId) :
    let lin'  := execLinearOps lin ops
    let fast' := execFastOps fast ops
    fast'.syms.get k    = linLookupRev (flattenLinearEnv lin'.syms) k ∧
    fast'.mods.get k    = linLookupRev (flattenLinearEnv lin'.mods) k ∧
    fast'.structs.get k = linLookupRev (flattenLinearEnv lin'.structs) k ∧
    fast'.enums.get k   = linLookupRev (flattenLinearEnv lin'.enums) k := by
  have hwf' := hwf.execOps ops
  exact ⟨ hwf'.symsWF.lookup_eq_flatten k
        , hwf'.modsWF.lookup_eq_flatten k
        , hwf'.structsWF.lookup_eq_flatten k
        , hwf'.enumsWF.lookup_eq_flatten k ⟩

/-- **Theorem 7 (Strict Four-Namespace Isolation)**:
    Binding in any one namespace (`sym`, `mod`, `struct`, `enum`) leaves lookup results in
    the other three namespaces identically unchanged for every `SymId`. -/
theorem checker_namespace_isolation (idx : FastCheckerIndex)
    (name : SymId) (decl : DeclId) (modId : ModId) (q : SymId) :
    -- bindSym preserves mods, structs, enums
    ((stepFastChecker idx (.bindSym name decl)).mods.get q = idx.mods.get q ∧
     (stepFastChecker idx (.bindSym name decl)).structs.get q = idx.structs.get q ∧
     (stepFastChecker idx (.bindSym name decl)).enums.get q = idx.enums.get q) ∧
    -- bindMod preserves syms, structs, enums
    ((stepFastChecker idx (.bindMod name modId)).syms.get q = idx.syms.get q ∧
     (stepFastChecker idx (.bindMod name modId)).structs.get q = idx.structs.get q ∧
     (stepFastChecker idx (.bindMod name modId)).enums.get q = idx.enums.get q) ∧
    -- bindStruct preserves syms, mods, enums
    ((stepFastChecker idx (.bindStruct name decl)).syms.get q = idx.syms.get q ∧
     (stepFastChecker idx (.bindStruct name decl)).mods.get q = idx.mods.get q ∧
     (stepFastChecker idx (.bindStruct name decl)).enums.get q = idx.enums.get q) ∧
    -- bindEnum preserves syms, mods, structs
    ((stepFastChecker idx (.bindEnum name decl)).syms.get q = idx.syms.get q ∧
     (stepFastChecker idx (.bindEnum name decl)).mods.get q = idx.mods.get q ∧
     (stepFastChecker idx (.bindEnum name decl)).structs.get q = idx.structs.get q) := by
  exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/-- **Theorem 8 (Explicit Outer-vs-Inner Shadowing Order Preservation)**:
    If an outer scope binds `k ↦ vOuter` and an inner scope shadows `k ↦ vInner` (while
    binding an unrelated key `kOther ≠ k`), then:
    1. Inside the inner scope, both linear scan and O(1) lookup resolve `k` to `some vInner`
       and `kOther` to `some vOther`.
    2. After exiting the inner scope (`popScope`), both resolve `k` back to `some vOuter`
       and unbind `kOther` (restoring its prior outer value). -/
theorem shadow_order_outer_vs_inner_preserved
    {lin : LinearScopeEnv SymId DeclId} {fast : ScopedFastIndex SymId DeclId}
    (hwf : ScopedIndexWF lin fast)
    {k kOther : SymId} (hne : kOther ≠ k)
    (vOuter vInner vOther : DeclId) :
    let lin1  := linearScopeBind (linearScopePush lin) k vOuter
    let fast1 := (fast.pushScope).bind k vOuter
    let lin2  := linearScopeBind (linearScopeBind (linearScopePush lin1) k vInner) kOther vOther
    let fast2 := ((fast1.pushScope).bind k vInner).bind kOther vOther
    let lin3  := linearScopePop lin2
    let fast3 := fast2.popScope
    fast2.get k = some vInner ∧
    linearScopeLookup lin2 k = some vInner ∧
    fast2.get kOther = some vOther ∧
    fast3.get k = some vOuter ∧
    linearScopeLookup lin3 k = some vOuter ∧
    fast3.get kOther = fast1.get kOther := by
  have h1 := (hwf.pushScope).bind k vOuter
  have h2a := (h1.pushScope).bind k vInner
  have h2 := h2a.bind kOther vOther
  have h3 := h2.popScope
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h2.lookup_eq_linear, linearScopeLookup_bind]
    simp [hne, linearScopeLookup_bind]
  · rw [linearScopeLookup_bind]
    simp [hne, linearScopeLookup_bind]
  · rw [h2.lookup_eq_linear, linearScopeLookup_bind]
    simp
  · rw [h3.lookup_eq_linear]
    simp [linearScopePop, linearScopeBind, linearScopePush, linearScopeLookup, framesLinearLookup, linLookupRev]
  · simp [linearScopePop, linearScopeBind, linearScopePush, linearScopeLookup, framesLinearLookup, linLookupRev]
  · rw [h3.lookup_eq_linear, h1.lookup_eq_linear]
    simp [linearScopePop, linearScopeBind, linearScopePush]

/-- **Theorem 9 (Module-Qualified `(ModId × SymId)` O(1) Lookup Equivalence)**:
    Instantiating `HashBucketIndex` over composite `(ModId × SymId)` keys (e.g.,
    qualified `mod::struct`, `mod::enum`, or `mod::sym` lookups) preserves exact
    equivalence to append-order linear scan `linLookupRev` for all `(m, s)` pairs. -/
theorem qualified_mod_sym_lookup_equiv_linear
    (numBuckets : Nat) (hPos : numBuckets > 0) (hashFn : (ModId × SymId) → Nat)
    (decls : List ((ModId × SymId) × DeclId)) (m : ModId) (s : SymId) :
    (HashBucketIndex.build numBuckets hPos hashFn decls).lookup (m, s) =
      linLookupRev decls (m, s) :=
  HashBucketIndex.build_lookup_eq_linLookupRev numBuckets hPos hashFn decls (m, s)

-- ============================================================================
-- Section 6: Constructive Negative Controls (Refutation Counterexamples)
-- ============================================================================

/-- Buggy insert-if-absent (first-wins) hash index that refuses to overwrite an existing key. -/
def buggySetFirstWins {K V : Type} [DecidableEq K]
    (idx : HashBucketIndex K V) (k : K) (v : V) : HashBucketIndex K V :=
  match idx.lookup k with
  | some _ => idx
  | none   => idx.set k v

def buggyBuildFirstWins {K V : Type} [DecidableEq K]
    (numBuckets : Nat) (hPos : numBuckets > 0) (hashFn : K → Nat)
    (decls : List (K × V)) : HashBucketIndex K V :=
  decls.foldl (fun acc kv => buggySetFirstWins acc kv.1 kv.2)
    (HashBucketIndex.empty numBuckets hPos hashFn)

/-- **Negative Control 1 (`neg_ctrl_1_first_wins_breaks_shadowing`)**:
    An O(1) index using insert-if-absent (first-wins) instead of overwrite (last-wins)
    returns the shadowed outer declaration `10` instead of the inner declaration `20`,
    violating equivalence to `linLookupRev`. -/
theorem neg_ctrl_1_first_wins_breaks_shadowing :
    let decls : List (SymId × DeclId) := [(1, 10), (1, 20)]
    let buggy := buggyBuildFirstWins 4 (by decide) id decls
    buggy.lookup 1 = some 10 ∧
    linLookupRev decls 1 = some 20 ∧
    buggy.lookup 1 ≠ linLookupRev decls 1 := by
  decide

/-- Buggy `popScope` that restores `some p` entries but forgets to `remove` keys whose
    previous overlay entry was `none`. -/
def buggyReplayNoRemove {K V : Type} [DecidableEq K] :
    Nat → HashBucketIndex K V → List (K × Option V) →
      (HashBucketIndex K V × List (K × Option V))
  | 0, ov, u => (ov, u)
  | _ + 1, ov, [] => (ov, [])
  | n + 1, ov, (k, prev) :: rest =>
      let ov' := match prev with
        | none   => ov
        | some p => ov.set k p
      buggyReplayNoRemove n ov' rest

def buggyPopNoRemove {K V : Type} [DecidableEq K]
    (m : ScopedFastIndex K V) : ScopedFastIndex K V :=
  match m.marks with
  | [] => m
  | mark :: restMarks =>
      let res := buggyReplayNoRemove (m.undo.length - mark) m.overlay m.undo
      { m with overlay := res.1, undo := res.2, marks := restMarks }

/-- **Negative Control 2 (`neg_ctrl_2_stale_undo_missing_remove_leaks_inner`)**:
    If `popScope` omits `overlay.remove k` when `prev = none`, an inner-scope symbol `7 -> 99`
    leaks into the enclosing scope after `popScope`, diverging from the linear reference (`none`). -/
theorem neg_ctrl_2_stale_undo_missing_remove_leaks_inner :
    let lin0  : LinearScopeEnv SymId DeclId := linearScopeFromBase []
    let fast0 : ScopedFastIndex SymId DeclId := ScopedFastIndex.fromBase 4 (by decide) id []
    let linAfter  := linearScopePop (linearScopeBind (linearScopePush lin0) 7 99)
    let fastBuggy := buggyPopNoRemove ((fast0.pushScope).bind 7 99)
    fastBuggy.get 7 = some 99 ∧
    linearScopeLookup linAfter 7 = none ∧
    fastBuggy.get 7 ≠ linearScopeLookup linAfter 7 := by
  decide

/-- Buggy direct-slot hash table that overwrites the entire bucket on collision without chaining. -/
def buggySetCollisionOverwrite {K V : Type}
    (idx : HashBucketIndex K V) (k : K) (v : V) : HashBucketIndex K V :=
  let s := idx.slot k
  { idx with buckets := fun b => if b = s then [(k, v)] else idx.buckets b }

/-- **Negative Control 3 (`neg_ctrl_3_collision_overwrite_corrupts_sibling`)**:
    When `k1 = 1` and `k2 = 5` hash to the same bucket modulo `4` (`1 % 4 = 5 % 4 = 1`),
    overwriting the bucket directly erases `k1`'s binding, whereas `linLookupRev` and the
    sound `HashBucketIndex` both preserve `k1 -> some 100`. -/
theorem neg_ctrl_3_collision_overwrite_corrupts_sibling :
    let decls : List (SymId × DeclId) := [(1, 100), (5, 200)]
    let empty0 : HashBucketIndex SymId DeclId := HashBucketIndex.empty 4 (by decide) id
    let buggy := buggySetCollisionOverwrite (buggySetCollisionOverwrite empty0 1 100) 5 200
    let sound := HashBucketIndex.build 4 (by decide) id decls
    buggy.lookup 1 = none ∧
    sound.lookup 1 = some 100 ∧
    linLookupRev decls 1 = some 100 ∧
    buggy.lookup 1 ≠ linLookupRev decls 1 := by
  decide

/-- **Negative Control 4 (`neg_ctrl_4_merged_namespace_crosstalk`)**:
    Merging the `sym` and `structDecl` namespaces into a single flat table causes a local
    value symbol `x = 3 -> 500` to shadow struct `x = 3 -> 42`, diverging from the
    4-namespace linear reference where `structs` still resolves `3 -> some 42`. -/
theorem neg_ctrl_4_merged_namespace_crosstalk :
    let lin0 := linearCheckerInit [] [] [(3, 42)] []
    let lin1 := stepLinearChecker lin0 (.bindSym 3 500)
    -- Buggy single merged table receives struct (3, 42) then sym (3, 500):
    let mergedBuggy := HashBucketIndex.build 4 (by decide) id [(3, 42), (3, 500)]
    mergedBuggy.lookup 3 = some 500 ∧
    linearScopeLookup lin1.structs 3 = some 42 ∧
    mergedBuggy.lookup 3 ≠ linearScopeLookup lin1.structs 3 := by
  decide

/-- Buggy `popScope` that replays the frame's undo entries in FIFO (reversed) order
    instead of LIFO order. -/
def buggyPopFifoUndo {K V : Type} [DecidableEq K]
    (m : ScopedFastIndex K V) : ScopedFastIndex K V :=
  match m.marks with
  | [] => m
  | mark :: restMarks =>
      let steps := m.undo.length - mark
      let frameUndoFifo := (m.undo.take steps).reverse
      let res := replayUndoSteps steps m.overlay frameUndoFifo
      { m with overlay := res.1, undo := m.undo.drop steps, marks := restMarks }

/-- **Negative Control 5 (`neg_ctrl_5_fifo_undo_corrupts_double_shadow`)**:
    When a single lexical scope frame shadows the same symbol `k = 2` twice
    (outer `2 -> 10`, inner first `2 -> 20`, inner second `2 -> 30`), replaying the undo
    journal in FIFO order instead of LIFO order leaves `2 -> some 20` on scope exit instead
    of restoring the enclosing binding `some 10`! -/
theorem neg_ctrl_5_fifo_undo_corrupts_double_shadow :
    let lin0  : LinearScopeEnv SymId DeclId := linearScopeFromBase []
    let fast0 : ScopedFastIndex SymId DeclId := ScopedFastIndex.fromBase 4 (by decide) id []
    -- Outer scope binds 2 -> 10
    let linOuter  := linearScopeBind (linearScopePush lin0) 2 10
    let fastOuter := (fast0.pushScope).bind 2 10
    -- Inner scope shadows 2 -> 20, then 2 -> 30
    let linInner  := linearScopeBind (linearScopeBind (linearScopePush linOuter) 2 20) 2 30
    let fastInner := ((fastOuter.pushScope).bind 2 20).bind 2 30
    -- Pop inner scope: sound LIFO restores 10; buggy FIFO leaves stale 20!
    let linPopped   := linearScopePop linInner
    let fastSound   := fastInner.popScope
    let fastBuggy   := buggyPopFifoUndo fastInner
    fastSound.get 2 = some 10 ∧
    linearScopeLookup linPopped 2 = some 10 ∧
    fastBuggy.get 2 = some 20 ∧
    fastBuggy.get 2 ≠ linearScopeLookup linPopped 2 := by
  decide

-- ============================================================================
-- Section 7: Master Soundness Theorem & Zero-Trust Axiom Audit
-- ============================================================================

/-- **Master Soundness Theorem (`stage1_checker_fast_sym_index_master_sound`)**:
    Unifies all pillars of Stage 1 Checker O(1) Symbol / Module / Struct / Enum Lookup Index
    Soundness and Shadowing Order Preservation:
    1. O(1) hash-bucketed index build equivalence to append-order linear scan (`linLookupRev`)
       for arbitrary `numBuckets > 0`, arbitrary hash function `hashFn`, and all keys.
    2. Collision isolation and last-wins shadowing preservation under arbitrary hash collisions.
    3. Arbitrary-length trace equivalence across all 4 namespaces (`syms`, `mods`, `structs`,
       `enums`) between `FastCheckerIndex` and flattened `LinearCheckerState`.
    4. Exact inner-shadowing and scope-exit restoration (`ScopedIndexWF.shadow_and_restore`).
    5. Strict cross-namespace isolation across `sym`, `mod`, `structDecl`, and `enumDecl`.
    6. Five constructive negative controls proving necessity of overwrite-on-shadow,
       undo removal on `none`, collision chaining, namespace separation, and LIFO undo order. -/
theorem stage1_checker_fast_sym_index_master_sound :
    -- (1) O(1) Hash-Bucketed build equivalence to linear scan
    (∀ (numBuckets : Nat) (hPos : numBuckets > 0) (hashFn : SymId → Nat)
       (decls : List (SymId × DeclId)) (k : SymId),
       (HashBucketIndex.build numBuckets hPos hashFn decls).lookup k = linLookupRev decls k) ∧
    -- (2) Arbitrary-length 4-namespace checker trace bisimulation & flattened linear equivalence
    (∀ (lin : LinearCheckerState) (fast : FastCheckerIndex),
       CheckerIndexWF lin fast →
       ∀ (ops : List CheckerOp) (k : SymId),
         (execFastOps fast ops).syms.get k    = linLookupRev (flattenLinearEnv (execLinearOps lin ops).syms) k ∧
         (execFastOps fast ops).mods.get k    = linLookupRev (flattenLinearEnv (execLinearOps lin ops).mods) k ∧
         (execFastOps fast ops).structs.get k = linLookupRev (flattenLinearEnv (execLinearOps lin ops).structs) k ∧
         (execFastOps fast ops).enums.get k   = linLookupRev (flattenLinearEnv (execLinearOps lin ops).enums) k) ∧
    -- (3) Double-shadowing and scope-exit restoration
    (∀ (lin : LinearScopeEnv SymId DeclId) (fast : ScopedFastIndex SymId DeclId),
       ScopedIndexWF lin fast →
       ∀ (k : SymId) (vMid vInner : DeclId),
         let f1 := (fast.pushScope).bind k vMid
         let f2 := f1.bind k vInner
         let fOut := f2.popScope
         f1.get k = some vMid ∧ f2.get k = some vInner ∧ (∀ x, fOut.get x = fast.get x)) ∧
    -- (4) Strict cross-namespace isolation
    (∀ (idx : FastCheckerIndex) (name : SymId) (decl : DeclId) (modId : ModId) (q : SymId),
       ((stepFastChecker idx (.bindSym name decl)).mods.get q = idx.mods.get q ∧
        (stepFastChecker idx (.bindSym name decl)).structs.get q = idx.structs.get q ∧
        (stepFastChecker idx (.bindSym name decl)).enums.get q = idx.enums.get q) ∧
       ((stepFastChecker idx (.bindMod name modId)).syms.get q = idx.syms.get q ∧
        (stepFastChecker idx (.bindMod name modId)).structs.get q = idx.structs.get q ∧
        (stepFastChecker idx (.bindMod name modId)).enums.get q = idx.enums.get q) ∧
       ((stepFastChecker idx (.bindStruct name decl)).syms.get q = idx.syms.get q ∧
        (stepFastChecker idx (.bindStruct name decl)).mods.get q = idx.mods.get q ∧
        (stepFastChecker idx (.bindStruct name decl)).enums.get q = idx.enums.get q) ∧
       ((stepFastChecker idx (.bindEnum name decl)).syms.get q = idx.syms.get q ∧
        (stepFastChecker idx (.bindEnum name decl)).mods.get q = idx.mods.get q ∧
        (stepFastChecker idx (.bindEnum name decl)).structs.get q = idx.structs.get q)) ∧
    -- (5) Five constructive negative controls
    ((buggyBuildFirstWins 4 (by decide) id [(1, 10), (1, 20)]).lookup 1 ≠
       linLookupRev [(1, 10), (1, 20)] 1) ∧
    ((buggyPopNoRemove ((ScopedFastIndex.fromBase 4 (by decide) id []).pushScope.bind 7 99)).get 7 ≠
       linearScopeLookup (linearScopePop (linearScopeBind (linearScopePush (linearScopeFromBase [])) 7 99)) 7) ∧
    ((buggySetCollisionOverwrite
        (buggySetCollisionOverwrite (HashBucketIndex.empty 4 (by decide) id) 1 100) 5 200).lookup 1 ≠
       linLookupRev [(1, 100), (5, 200)] 1) ∧
    ((HashBucketIndex.build 4 (by decide) id [(3, 42), (3, 500)]).lookup 3 ≠
       linearScopeLookup (stepLinearChecker (linearCheckerInit [] [] [(3, 42)] []) (.bindSym 3 500)).structs 3) ∧
    ((buggyPopFifoUndo ((((ScopedFastIndex.fromBase 4 (by decide) id []).pushScope.bind 2 10).pushScope.bind 2 20).bind 2 30)).get 2 ≠
       linearScopeLookup
         (linearScopePop (linearScopeBind (linearScopeBind (linearScopePush (linearScopeBind (linearScopePush (linearScopeFromBase [])) 2 10)) 2 20) 2 30)) 2) := by
  exact ⟨ fun b hp hfn d k => HashBucketIndex.build_lookup_eq_linLookupRev b hp hfn d k
        , fun lin fast hwf ops k => checker_fast_index_equiv_linear_all_namespaces hwf ops k
        , fun lin fast hwf k vm vi => hwf.shadow_and_restore k vm vi
        , fun idx n d m q => checker_namespace_isolation idx n d m q
        , neg_ctrl_1_first_wins_breaks_shadowing.2.2
        , neg_ctrl_2_stale_undo_missing_remove_leaks_inner.2.2
        , neg_ctrl_3_collision_overwrite_corrupts_sibling.2.2.2
        , neg_ctrl_4_merged_namespace_crosstalk.2.2
        , neg_ctrl_5_fifo_undo_corrupts_double_shadow.2.2.2 ⟩

#print axioms stage1_checker_fast_sym_index_master_sound

end ZedVerify.Stage1CheckerFastSymIndexSound
