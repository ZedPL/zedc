/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  O(1) Direct-Indexed Immutable Constant-Array Caching (`s1_const_cache_get` / `s1_const_cache_put`),
  Referential Transparency, Immutability Under Shared Reads & COW Writes, and Zero RC Corruption
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ConstCacheDirectIdxSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/rt_shim.c
        (`S1_CONST_IMM_CAP`, `S1_RC_IMMORTAL`, `S1_MAP_FLAG_CONST_CACHED`,
         `g_const_cache`, `g_const_cache_imm`, `g_const_immortal`,
         `s1_const_is_immortal_leaf`, `s1_const_cache_get`, `s1_const_cache_get_slow`,
         `s1_const_cache_put`, `s1_rc_dup`, `s1_rc_drop`, `s1_rc_atexit`,
         `s1_arr_set`, `s1_arr_push`)
    - zed/selfhost/stage1_driver/lower_ret.zed
        (`is_cacheable_const_getter`, `emit_const_cache_prologue`,
         `emit_cached_const_return_em`)
    - zed/selfhost/stage1_driver/tests/rt_shim_fastpath_pmu_tests.zed
        (`test_const_cache_and_immortal_cow`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Runtime Heap, Perceus RC States, Constant-Cache Architecture & List Algebra
      - `S1_CONST_IMM_CAP = 256`
      - `RcState` (`.live n` vs `.immortal` mirroring `S1_RC_IMMORTAL`)
      - `ObjKind` (`.arrFlat`, `.arrTrie`, `.str`, `.box`, `.pair`, `.mapNode`)
      - `isImmortalLeaf` mirroring `s1_const_is_immortal_leaf`
      - `HeapObj` with exact `dups`/`drops`/`netRc` ledger
      - `ConstCacheState` (`strictMode`, `slowFlags`, `backing`, `imm`, `immortalLog`, `strictAuditLog`)
      - `RuntimeState` and verified list update/growth/counting lemmas

    Part 2 — Operational Semantics of RC, Direct-Indexed Cache, and COW Array Primitives
      - `rcDup`, `rcDrop`, `constCacheGetSlow`, `constCacheGet`, `constCachePut`
      - `arrAlloc`, `arrRead`, `arrLen`, `arrSetCow`, `arrPushCow`
      - Exact zero-mutation purity of immortal `rcDup`/`rcDrop` and `g_const_cache_imm` hits
      - Write-once monotonicity of `constCachePut`

    Part 3 — Cache Well-Formedness (`CacheWf`), Preservation & O(1) Fast/Slow Bisimulation
      - `CacheWf` (backing validity, `g_const_cache_imm` coherence, `immortalLog` validity & `Nodup`,
        non-immortal cache-owned RC lower bound)
      - Preservation of `CacheWf` across `rcDup`, `rcDrop`, `constCacheGet`, `constCachePut`,
        `arrAlloc`, `arrSetCow`, and `arrPushCow`
      - Master Equivalence Theorem `constCacheGet_eq_constCacheGetSlow`:
        O(1) direct-indexed `g_const_cache_imm[slot]` is 100% state- and result-identical to
        `s1_const_cache_get_slow(slot)`

    Part 4 — Multi-Step Operational Semantics, Referential Transparency & Lazy Memoization
      - Inductive instruction set `ConstOp` and trace evaluator `evalTrace`
      - `evalTrace_preserves_cached_slot_and_payload`: arbitrary shared reads, dups, drops,
        and COW updates never alter a cached slot binding or its array payload
      - Master Theorem `referential_transparency_under_shared_trace`
      - Lazy constant-getter equivalence (`lazy_getter_vs_direct_equiv`) mirroring
        `emit_const_cache_prologue` + `emit_cached_const_return_em`

    Part 5 — Zero RC Corruption, Perceus Conservation & `s1_rc_atexit` Deterministic Teardown
      - `immortal_arbitrary_dup_drop_zero_drift`: arbitrary unbalanced dup/drop traces
        produce zero RC drift on immortal cached constants
      - `non_immortal_get_drop_exact_rc_balance` & `repeated_get_read_drop_conservation`
      - `atexitTeardown` mirroring `s1_rc_atexit`: `atexit_teardown_zero_double_free`
        and `atexit_teardown_frees_all_immortal`

    Part 6 — Executable Decidable Negative-Control Counterexamples (`¬ ...`, `by decide`)
      - 7 concrete counterexamples proving that dropping any single precondition
        (COW uniqueness check, immortal-only `g_const_cache_imm` gate, leaf-only immortal
        promotion, non-strict `g_const_cache_imm` gate, write-once slot guard, `Nodup` on
        `g_const_immortal`, or cache-owned `s1_rc_dup` on non-immortal put) breaks soundness

    Part 7 — Executable Kernel-Checked Positive Witnesses (`by decide`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/ConstCacheDirectIdxSound.lean
-/

namespace ZedVerify.ConstCacheDirectIdxSound

/-! ============================================================================
    Part 1: Runtime Heap, Perceus RC States, Constant-Cache Architecture & List Algebra
    ============================================================================ -/

/-- Direct-indexed immortal fast-path table capacity (`#define S1_CONST_IMM_CAP 256u`). -/
def S1_CONST_IMM_CAP : Nat := 256

/-- Heap object address (index into `RuntimeState.heap`). -/
abbrev Addr := Nat

/-- Constant-cache slot index (`ro.cur_fn_idx` passed to `s1_const_cache_get`/`put`). -/
abbrev ConstSlot := Nat

/-- Virtual register identifier for multi-step operational traces. -/
abbrev Reg := Nat

/-- Perceus reference count state on an `S1RcHdr`.
    `.live 0` models a freed cell; `.live (n + 1)` models a live RC-managed cell;
    `.immortal` models `S1_RC_IMMORTAL` (`UINT64_MAX`), which is immune to `dup`/`drop`
    and never mutated in place. -/
inductive RcState where
  | live (n : Nat) : RcState
  | immortal : RcState
  deriving DecidableEq, Repr

/-- Increment RC (`s1_rc_dup`); immortal headers are untouched. -/
def RcState.inc : RcState → RcState
  | .live n => .live (n + 1)
  | .immortal => .immortal

/-- Decrement RC (`s1_rc_drop`); immortal headers are untouched. -/
def RcState.dec : RcState → RcState
  | .live (n + 1) => .live n
  | .live 0 => .live 0
  | .immortal => .immortal

/-- True iff the object is live (`rc ≥ 1` or `.immortal`). -/
def RcState.isAlive : RcState → Bool
  | .live n => n > 0
  | .immortal => true

/-- True iff the object is uniquely owned (`rc == 1`, eligible for in-place COW). -/
def RcState.isUnique : RcState → Bool
  | .live 1 => true
  | _ => false

/-- True iff the object carries `S1_RC_IMMORTAL`. -/
def RcState.isImmortal : RcState → Bool
  | .immortal => true
  | .live _ => false

theorem RcState.inc_dec_live (n : Nat) : (RcState.live n).inc.dec = .live n := rfl

theorem RcState.dec_inc_live (n : Nat) : (RcState.live (n + 1)).dec.inc = .live (n + 1) := rfl

theorem RcState.immortal_not_unique : RcState.immortal.isUnique = false := rfl

theorem RcState.immortal_alive : RcState.immortal.isAlive = true := rfl

theorem RcState.live_succ_alive (n : Nat) : (RcState.live (n + 1)).isAlive = true := by
  simp [RcState.isAlive]

/-- Heap object kind mirroring `S1RcHdr` kind & aux bits in `rt_shim.c`. -/
inductive ObjKind where
  | arrFlat (elemRc : Bool) : ObjKind
  | arrTrie (elemRc : Bool) : ObjKind
  | str (isSlice : Bool) : ObjKind
  | box (rcMask : Nat) : ObjKind
  | pair (rcMask : Nat) : ObjKind
  | mapNode (constCached : Bool) : ObjKind
  deriving DecidableEq, Repr

/-- Exact mirror of `s1_const_is_immortal_leaf` in `rt_shim.c`:
    returns `true` iff `h->rc != S1_RC_IMMORTAL` and the object is a leaf with no
    RC-managed children (flat non-RC array, owned non-slice string, 0-RC-mask box,
    or `S1_PAIR_NONE` pair). -/
def isImmortalLeaf (rc : RcState) (k : ObjKind) : Bool :=
  match rc with
  | .immortal => false
  | .live _ =>
    match k with
    | .arrFlat false => true
    | .str false => true
    | .box 0 => true
    | .pair 0 => true
    | _ => false

theorem isImmortalLeaf_arrFlat_nonRc (n : Nat) :
    isImmortalLeaf (.live n) (.arrFlat false) = true := rfl

theorem isImmortalLeaf_arrFlat_rc (n : Nat) :
    isImmortalLeaf (.live n) (.arrFlat true) = false := rfl

theorem isImmortalLeaf_already_immortal (k : ObjKind) :
    isImmortalLeaf .immortal k = false := rfl

/-- A heap-allocated runtime object with exact Perceus `dups`/`drops` ledger. -/
structure HeapObj where
  kind : ObjKind
  payload : List Int
  rc : RcState
  dups : Nat
  drops : Nat
  deriving DecidableEq, Repr

/-- Net Perceus RC delta (`dups - drops`). -/
def HeapObj.netRc (o : HeapObj) : Int :=
  (o.dups : Int) - (o.drops : Int)

/-- Mark a map node with `S1_MAP_FLAG_CONST_CACHED` (`rt_shim.c` lines 930-934). -/
def ObjKind.markConstCached : ObjKind → ObjKind
  | .mapNode _ => .mapNode true
  | k => k

/-- State of the constant-cache subsystem in `rt_shim.c`:
    - `strictMode`: `g_s1_rt_strict != 0`
    - `slowFlags`: `g_s1_slow_flags` (`0` iff fast non-strict mode with no active BigInt/NF streams)
    - `backing`: `g_const_cache[0..cap-1]` (growable table for all cached slots)
    - `imm`: `g_const_cache_imm[0..S1_CONST_IMM_CAP-1]` (O(1) direct-indexed immortal fast-path table)
    - `immortalLog`: `g_const_immortal[0..len-1]` (unique list of promoted immortal pointers for `s1_rc_atexit`)
    - `strictAuditLog`: audit trace recorded by `s1_strict_audit_ptr` under `strictMode = true` -/
structure ConstCacheState where
  strictMode : Bool
  slowFlags : Nat
  backing : List (Option Addr)
  imm : List (Option Addr)
  immortalLog : List Addr
  strictAuditLog : List Addr
  deriving DecidableEq, Repr

/-- Complete runtime state combining the heap and constant-cache tables. -/
structure RuntimeState where
  heap : List HeapObj
  cache : ConstCacheState
  deriving DecidableEq, Repr

/-- Initial empty runtime state in normal fast mode (`strictMode = false`, `slowFlags = 0`). -/
def RuntimeState.init (strictMode : Bool := false) (slowFlags : Nat := 0) : RuntimeState :=
  { heap := []
    cache := {
      strictMode := strictMode
      slowFlags := if strictMode then slowFlags ||| 1 else slowFlags
      backing := []
      imm := []
      immortalLog := []
      strictAuditLog := []
    } }

/-! ### List & Table Primitives and Algebraic Lemmas -/

/-- Safe lookup in an `Option`-valued slot table; out-of-bounds returns `none`. -/
def listGetOpt (xs : List (Option α)) (i : Nat) : Option α :=
  match xs[i]? with
  | some v => v
  | none => none

/-- Growable slot-table write (`realloc` + zero-fill `none` up to `i + 1`, then write `v`). -/
def listSetGrow (xs : List (Option α)) (i : Nat) (v : Option α) : List (Option α) :=
  if i < xs.length then
    xs.set i v
  else
    xs ++ List.replicate (i - xs.length) none ++ [v]

/-- Update element `p` of a heap list with `f`; out-of-bounds is a no-op. -/
def heapUpdate (h : List HeapObj) (p : Addr) (f : HeapObj → HeapObj) : List HeapObj :=
  match h[p]? with
  | some obj => h.set p (f obj)
  | none => h

/-- Count how many slots in a table hold `some p`. -/
def countSlotRef (xs : List (Option Addr)) (p : Addr) : Nat :=
  match xs with
  | [] => 0
  | none :: rest => countSlotRef rest p
  | some q :: rest => (if q = p then 1 else 0) + countSlotRef rest p

/-- Zero-import decidable duplicate-free predicate on a list of addresses. -/
def NoDup : List Addr → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

theorem listGetOpt_nil (i : Nat) : listGetOpt ([] : List (Option α)) i = none := by
  simp [listGetOpt]

theorem listGetOpt_ge_length {xs : List (Option α)} {i : Nat} (h : xs.length ≤ i) :
    listGetOpt xs i = none := by
  unfold listGetOpt
  rw [List.getElem?_eq_none h]

theorem listGetOpt_some_lt {xs : List (Option α)} {i : Nat} {v : α}
    (h : listGetOpt xs i = some v) : i < xs.length := by
  unfold listGetOpt at h
  cases hget : xs[i]? with
  | none => simp [hget] at h
  | some w =>
    exact (List.getElem?_eq_some_iff.mp hget).1

theorem listSetGrow_length (xs : List (Option α)) (i : Nat) (v : Option α) :
    (listSetGrow xs i v).length = max xs.length (i + 1) := by
  unfold listSetGrow
  split
  · rename_i hlt
    simp [List.length_set]
    omega
  · rename_i hge
    simp [List.length_append, List.length_replicate]
    omega

theorem listGetOpt_listSetGrow_eq (xs : List (Option α)) (i : Nat) (v : Option α) :
    listGetOpt (listSetGrow xs i v) i = v := by
  unfold listSetGrow listGetOpt
  by_cases hlt : i < xs.length
  · simp only [hlt, ↓reduceIte, List.getElem?_set_self hlt]
  · simp only [hlt, ↓reduceIte]
    have hlen : (xs ++ List.replicate (i - xs.length) none).length = i := by
      simp [List.length_append, List.length_replicate]
      omega
    rw [List.getElem?_append_right (by omega)]
    simp [hlen]

theorem listGetOpt_listSetGrow_ne (xs : List (Option α)) {i j : Nat} (v : Option α)
    (hne : j ≠ i) :
    listGetOpt (listSetGrow xs i v) j = listGetOpt xs j := by
  unfold listSetGrow listGetOpt
  by_cases hlt : i < xs.length
  · simp only [hlt, ↓reduceIte, List.getElem?_set_ne (Ne.symm hne)]
  · simp only [hlt, ↓reduceIte]
    by_cases hj : j < xs.length
    · have hlt1 : j < (xs ++ List.replicate (i - xs.length) none).length := by
        simp [List.length_append, List.length_replicate]; omega
      rw [List.getElem?_append_left hlt1, List.getElem?_append_left hj]
    · have hnone : xs[j]? = none := List.getElem?_eq_none (by omega)
      rw [hnone]
      by_cases hj2 : j < i
      · have hlt1 : j < (xs ++ List.replicate (i - xs.length) none).length := by
          simp [List.length_append, List.length_replicate]; omega
        rw [List.getElem?_append_left hlt1, List.getElem?_append_right (by omega)]
        have hltRep : j - xs.length < i - xs.length := by omega
        rw [List.getElem?_replicate]
        simp [hltRep]
      · have hlen : (xs ++ List.replicate (i - xs.length) none).length = i := by
          simp [List.length_append, List.length_replicate]; omega
        rw [List.getElem?_append_right (by omega), hlen]
        have hgt : 1 ≤ j - i := by omega
        rw [List.getElem?_eq_none (by simp; omega)]

theorem heapUpdate_length (h : List HeapObj) (p : Addr) (f : HeapObj → HeapObj) :
    (heapUpdate h p f).length = h.length := by
  unfold heapUpdate
  cases h[p]? with
  | none => rfl
  | some obj => simp [List.length_set]

theorem heapUpdate_getElem?_eq (h : List HeapObj) (p : Addr) (f : HeapObj → HeapObj)
    {obj : HeapObj} (hp : h[p]? = some obj) :
    (heapUpdate h p f)[p]? = some (f obj) := by
  unfold heapUpdate
  rw [hp]
  have hlt : p < h.length := (List.getElem?_eq_some_iff.mp hp).1
  rw [List.getElem?_set_self hlt]

theorem heapUpdate_getElem?_ne (h : List HeapObj) {p q : Addr} (f : HeapObj → HeapObj)
    (hne : q ≠ p) :
    (heapUpdate h p f)[q]? = h[q]? := by
  unfold heapUpdate
  cases h[p]? with
  | none => rfl
  | some obj =>
    rw [List.getElem?_set_ne (Ne.symm hne)]

theorem list_set_eq_self {α : Type} : ∀ (xs : List α) (i : Nat) (v : α),
    xs[i]? = some v → xs.set i v = xs
  | [], _, _, h => by simp at h
  | x :: rest, 0, v, h => by
    simp at h; subst h; rfl
  | x :: rest, i + 1, v, h => by
    simp at h
    simp [List.set, list_set_eq_self rest i v h]

theorem heapUpdate_noop_of_eq (h : List HeapObj) (p : Addr) (f : HeapObj → HeapObj)
    (hfix : ∀ obj, h[p]? = some obj → f obj = obj) :
    heapUpdate h p f = h := by
  unfold heapUpdate
  cases hp : h[p]? with
  | none => rfl
  | some obj =>
    dsimp only
    rw [hfix obj hp]
    exact list_set_eq_self h p obj hp

theorem countSlotRef_append (xs ys : List (Option Addr)) (p : Addr) :
    countSlotRef (xs ++ ys) p = countSlotRef xs p + countSlotRef ys p := by
  induction xs with
  | nil => simp [countSlotRef]
  | cons x rest ih =>
    cases x with
    | none => simp [countSlotRef, ih]
    | some q => simp [countSlotRef, ih]; omega

theorem countSlotRef_replicate_none (n : Nat) (p : Addr) :
    countSlotRef (List.replicate n none) p = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, countSlotRef, ih]

theorem countSlotRef_set_of_none (xs : List (Option Addr)) (i : Nat) (p q : Addr)
    (hnone : xs[i]? = some none) :
    countSlotRef (xs.set i (some q)) p = countSlotRef xs p + (if q = p then 1 else 0) := by
  induction xs generalizing i with
  | nil => simp at hnone
  | cons x rest ih =>
    cases i with
    | zero =>
      simp at hnone
      subst hnone
      simp [List.set, countSlotRef]
      omega
    | succ k =>
      simp at hnone
      simp only [List.set]
      cases x with
      | none =>
        simp [countSlotRef, ih k hnone]
      | some r =>
        simp [countSlotRef, ih k hnone]
        omega

theorem countSlotRef_listSetGrow_of_none (xs : List (Option Addr)) (i : Nat) (p q : Addr)
    (hnone : listGetOpt xs i = none) :
    countSlotRef (listSetGrow xs i (some q)) p = countSlotRef xs p + (if q = p then 1 else 0) := by
  unfold listSetGrow
  split
  · rename_i hlt
    have hget : xs[i]? = some none := by
      unfold listGetOpt at hnone
      cases h : xs[i]? with
      | none =>
        have hge := List.getElem?_eq_none_iff.mp h
        omega
      | some v =>
        simp [h] at hnone
        subst hnone
        rfl
    exact countSlotRef_set_of_none xs i p q hget
  · simp [countSlotRef_append, countSlotRef_replicate_none, countSlotRef]

theorem countSlotRef_pos_of_getElem {xs : List (Option Addr)} {i : Nat} {p : Addr}
    (h : listGetOpt xs i = some p) : 1 ≤ countSlotRef xs p := by
  induction xs generalizing i with
  | nil => simp [listGetOpt] at h
  | cons x rest ih =>
    cases i with
    | zero =>
      simp [listGetOpt] at h
      subst h
      simp [countSlotRef]
    | succ k =>
      have hk : listGetOpt rest k = some p := by
        simpa [listGetOpt] using h
      have hpos := ih hk
      cases x with
      | none => simp [countSlotRef]; omega
      | some q => simp [countSlotRef]; omega

theorem noDup_append_singleton {xs : List Addr} {p : Addr}
    (hnd : NoDup xs) (hnot : p ∉ xs) : NoDup (xs ++ [p]) := by
  induction xs with
  | nil => simp [NoDup]
  | cons x rest ih =>
    simp only [List.cons_append, NoDup]
    have ⟨hx, hrest⟩ := hnd
    have hne : p ≠ x := by
      intro heq
      apply hnot
      simp [heq]
    have hnotRest : p ∉ rest := by
      intro hmem
      apply hnot
      exact List.mem_cons_of_mem x hmem
    refine ⟨?_, ih hrest hnotRest⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hx h1
    · simp at h2
      exact hne h2.symm

/-! ============================================================================
    Part 2: Operational Semantics of RC, Direct-Indexed Cache & COW Array Primitives
    ============================================================================ -/

/-- Exact operational semantics of `s1_rc_dup(p)` in `rt_shim.c`:
    - If `strictMode = true`, appends `p` to `strictAuditLog`.
    - If `obj.rc = .immortal`, leaves `obj` completely unchanged (zero RC write).
    - If `obj.rc = .live n`, increments `rc` to `.live (n + 1)` and `dups` to `dups + 1`. -/
def rcDup (st : RuntimeState) (p : Addr) : RuntimeState :=
  let c' :=
    if st.cache.strictMode then
      { st.cache with strictAuditLog := st.cache.strictAuditLog ++ [p] }
    else
      st.cache
  let h' := heapUpdate st.heap p fun obj =>
    match obj.rc with
    | .immortal => obj
    | .live n => { obj with rc := .live (n + 1), dups := obj.dups + 1 }
  { heap := h', cache := c' }

/-- Exact operational semantics of `s1_rc_drop(p)` in `rt_shim.c`:
    - If `obj.rc = .immortal`, exact no-op (never decrements, never frees).
    - If `obj.rc = .live (n + 1)`, decrements `rc` to `.live n` and increments `drops`.
    - If `obj.rc = .live 0` (already freed), leaves `.live 0` and records `drops + 1` (double-free fault). -/
def rcDrop (st : RuntimeState) (p : Addr) : RuntimeState :=
  let h' := heapUpdate st.heap p fun obj =>
    match obj.rc with
    | .immortal => obj
    | .live (n + 1) => { obj with rc := .live n, drops := obj.drops + 1 }
    | .live 0 => { obj with rc := .live 0, drops := obj.drops + 1 }
  { st with heap := h' }

/-- Exact operational semantics of `s1_const_cache_get_slow(slot)` in `rt_shim.c`:
    looks up `g_const_cache[slot]`; on hit `some p`, if `strictMode = false`, increments
    `rc` only when `rc != S1_RC_IMMORTAL`; if `strictMode = true`, invokes full `s1_rc_dup(p)`. -/
def constCacheGetSlow (st : RuntimeState) (slot : ConstSlot) : Option Addr × RuntimeState :=
  match listGetOpt st.cache.backing slot with
  | none => (none, st)
  | some p => (some p, rcDup st p)

/-- Exact operational semantics of `s1_const_cache_get(slot)` in `rt_shim.c`:
    1. O(1) direct-indexed fast path: if `slot < S1_CONST_IMM_CAP` and
       `g_const_cache_imm[slot] = some p`, returns `(some p, st)` with ZERO RC writes
       and ZERO heap/audit mutations.
    2. Otherwise falls through to `constCacheGetSlow st slot`. -/
def constCacheGet (st : RuntimeState) (slot : ConstSlot) : Option Addr × RuntimeState :=
  if slot < S1_CONST_IMM_CAP then
    match listGetOpt st.cache.imm slot with
    | some p => (some p, st)
    | none => constCacheGetSlow st slot
  else
    constCacheGetSlow st slot

/-- Exact operational semantics of `s1_const_cache_put(slot, p)` in `rt_shim.c`:
    - Write-once guard: if `g_const_cache[slot]` is already populated, returns `(p, st)` unchanged.
    - If `p` is not a valid live heap pointer, returns `(p, st)` unchanged.
    - Otherwise, if `slowFlags == 0 ∧ strictMode == false ∧ isImmortalLeaf obj.rc obj.kind`:
        promotes `obj.rc := .immortal`, appends `p` to `immortalLog` (since `obj.rc != .immortal`
        guarantees `p ∉ immortalLog` under `CacheWf`), writes `backing[slot] := some p`,
        and if `slot < S1_CONST_IMM_CAP` writes `imm[slot] := some p`.
    - Otherwise (non-immortal path):
        calls `rcDup st p`, writes `backing[slot] := some p`, and marks `S1_MAP_FLAG_CONST_CACHED`
        if `obj.kind` is `.mapNode`. -/
def constCachePut (st : RuntimeState) (slot : ConstSlot) (p : Addr) : Addr × RuntimeState :=
  match listGetOpt st.cache.backing slot with
  | some _ => (p, st)
  | none =>
    match st.heap[p]? with
    | none => (p, st)
    | some obj =>
      if !obj.rc.isAlive then
        (p, st)
      else if st.cache.slowFlags == 0 && !st.cache.strictMode && isImmortalLeaf obj.rc obj.kind then
        let h' := heapUpdate st.heap p fun o => { o with rc := .immortal }
        let backing' := listSetGrow st.cache.backing slot (some p)
        let imm' :=
          if slot < S1_CONST_IMM_CAP then
            listSetGrow st.cache.imm slot (some p)
          else
            st.cache.imm
        let immLog' := st.cache.immortalLog ++ [p]
        (p, { heap := h'
              cache := { st.cache with
                backing := backing'
                imm := imm'
                immortalLog := immLog' } })
      else
        let st1 := rcDup st p
        let h2 := heapUpdate st1.heap p fun o => { o with kind := o.kind.markConstCached }
        let backing' := listSetGrow st1.cache.backing slot (some p)
        (p, { heap := h2
              cache := { st1.cache with backing := backing' } })

/-- Allocate a fresh flat array with `rc = .live 1`, `dups = 0`, `drops = 0`. -/
def arrAlloc (st : RuntimeState) (elemRc : Bool) (elems : List Int) : Addr × RuntimeState :=
  let p := st.heap.length
  let obj : HeapObj := {
    kind := .arrFlat elemRc
    payload := elems
    rc := .live 1
    dups := 0
    drops := 0
  }
  (p, { st with heap := st.heap ++ [obj] })

/-- Pure element read `arr[idx]`. Returns `none` if freed, invalid, or out-of-bounds. -/
def arrRead (st : RuntimeState) (p : Addr) (idx : Nat) : Option Int :=
  match st.heap[p]? with
  | some obj =>
    if obj.rc.isAlive then obj.payload[idx]? else none
  | none => none

/-- Pure length read `arr.len`. Returns `none` if freed or invalid. -/
def arrLen (st : RuntimeState) (p : Addr) : Option Nat :=
  match st.heap[p]? with
  | some obj =>
    if obj.rc.isAlive then some obj.payload.length else none
  | none => none

/-- Exact COW semantics of `s1_arr_set(p, idx, v)`:
    - If `p` is uniquely owned (`obj.rc == .live 1`), updates `obj.payload[idx] := v` in place.
    - If `p` is shared (`rc = .live (n + 2)`) or `.immortal`, allocates a fresh clone with
      `rc = .live 1`, applies the write to the clone, and `rcDrop`s `p` (which is a no-op if
      `.immortal`, or decrements `rc` by 1 if shared). -/
def arrSetCow (st : RuntimeState) (p : Addr) (idx : Nat) (v : Int) : Option Addr × RuntimeState :=
  match st.heap[p]? with
  | none => (none, st)
  | some obj =>
    if !obj.rc.isAlive || !(idx < obj.payload.length) then
      (none, st)
    else if obj.rc.isUnique then
      let h' := heapUpdate st.heap p fun o => { o with payload := o.payload.set idx v }
      (some p, { st with heap := h' })
    else
      let newPayload := obj.payload.set idx v
      let newObj : HeapObj := {
        kind := obj.kind
        payload := newPayload
        rc := .live 1
        dups := 0
        drops := 0
      }
      let newAddr := st.heap.length
      let st1 : RuntimeState := { st with heap := st.heap ++ [newObj] }
      let st2 := rcDrop st1 p
      (some newAddr, st2)

/-- Exact COW semantics of `s1_arr_push(p, v)`:
    - Unique (`rc == .live 1`): appends `v` in place.
    - Shared or `.immortal`: clones into a fresh `.live 1` object with `payload ++ [v]`
      and calls `rcDrop` on `p`. -/
def arrPushCow (st : RuntimeState) (p : Addr) (v : Int) : Option Addr × RuntimeState :=
  match st.heap[p]? with
  | none => (none, st)
  | some obj =>
    if !obj.rc.isAlive then
      (none, st)
    else if obj.rc.isUnique then
      let h' := heapUpdate st.heap p fun o => { o with payload := o.payload ++ [v] }
      (some p, { st with heap := h' })
    else
      let newObj : HeapObj := {
        kind := obj.kind
        payload := obj.payload ++ [v]
        rc := .live 1
        dups := 0
        drops := 0
      }
      let newAddr := st.heap.length
      let st1 : RuntimeState := { st with heap := st.heap ++ [newObj] }
      let st2 := rcDrop st1 p
      (some newAddr, st2)

/-! ### Foundational Operational Lemmas -/

theorem rcDup_immortal_noop (st : RuntimeState) (p : Addr) {obj : HeapObj}
    (hstrict : st.cache.strictMode = false)
    (hp : st.heap[p]? = some obj)
    (himm : obj.rc = .immortal) :
    rcDup st p = st := by
  unfold rcDup
  simp only [hstrict, Bool.false_eq_true, ↓reduceIte]
  have hfix : heapUpdate st.heap p (fun o =>
      match o.rc with
      | .immortal => o
      | .live n => { o with rc := .live (n + 1), dups := o.dups + 1 }) = st.heap := by
    apply heapUpdate_noop_of_eq
    intro o ho
    rw [hp] at ho
    cases ho
    simp [himm]
  rw [hfix]

theorem rcDrop_immortal_noop (st : RuntimeState) (p : Addr) {obj : HeapObj}
    (hp : st.heap[p]? = some obj)
    (himm : obj.rc = .immortal) :
    rcDrop st p = st := by
  unfold rcDrop
  have hfix : heapUpdate st.heap p (fun o =>
      match o.rc with
      | .immortal => o
      | .live (n + 1) => { o with rc := .live n, drops := o.drops + 1 }
      | .live 0 => { o with rc := .live 0, drops := o.drops + 1 }) = st.heap := by
    apply heapUpdate_noop_of_eq
    intro o ho
    rw [hp] at ho
    cases ho
    simp [himm]
  rw [hfix]

theorem rcDup_preserves_cache_tables (st : RuntimeState) (p : Addr) :
    (rcDup st p).cache.backing = st.cache.backing ∧
    (rcDup st p).cache.imm = st.cache.imm ∧
    (rcDup st p).cache.immortalLog = st.cache.immortalLog ∧
    (rcDup st p).cache.strictMode = st.cache.strictMode ∧
    (rcDup st p).cache.slowFlags = st.cache.slowFlags := by
  unfold rcDup
  cases h : st.cache.strictMode <;> simp [h]

theorem rcDrop_preserves_cache (st : RuntimeState) (p : Addr) :
    (rcDrop st p).cache = st.cache := rfl

theorem rcDup_heap_length (st : RuntimeState) (p : Addr) :
    (rcDup st p).heap.length = st.heap.length := by
  unfold rcDup
  exact heapUpdate_length _ _ _

theorem rcDrop_heap_length (st : RuntimeState) (p : Addr) :
    (rcDrop st p).heap.length = st.heap.length := by
  unfold rcDrop
  exact heapUpdate_length _ _ _

theorem rcDup_preserves_payload (st : RuntimeState) (p q : Addr) :
    ((rcDup st p).heap[q]?.map (·.payload)) = (st.heap[q]?.map (·.payload)) := by
  unfold rcDup
  by_cases h : q = p
  · subst h
    cases hp : st.heap[q]? with
    | none =>
      unfold heapUpdate
      simp [hp]
    | some obj =>
      rw [heapUpdate_getElem?_eq _ _ _ hp]
      cases obj.rc <;> rfl
  · rw [heapUpdate_getElem?_ne _ _ h]

theorem rcDrop_preserves_payload (st : RuntimeState) (p q : Addr) :
    ((rcDrop st p).heap[q]?.map (·.payload)) = (st.heap[q]?.map (·.payload)) := by
  unfold rcDrop
  by_cases h : q = p
  · subst h
    cases hp : st.heap[q]? with
    | none =>
      unfold heapUpdate
      simp [hp]
    | some obj =>
      rw [heapUpdate_getElem?_eq _ _ _ hp]
      cases hrc : obj.rc with
      | immortal => rfl
      | live n => cases n <;> rfl
  · rw [heapUpdate_getElem?_ne _ _ h]

/-- O(1) direct-indexed hit purity: when `slot < S1_CONST_IMM_CAP` and
    `g_const_cache_imm[slot] = some p`, `constCacheGet` returns `(some p, st)` with
    strictly identical state (zero heap writes, zero RC writes, zero allocations). -/
theorem constCacheGet_imm_hit_pure (st : RuntimeState) (slot : ConstSlot) (p : Addr)
    (hlt : slot < S1_CONST_IMM_CAP)
    (himm : listGetOpt st.cache.imm slot = some p) :
    constCacheGet st slot = (some p, st) := by
  unfold constCacheGet
  simp [hlt, himm]

/-- Write-once monotonicity: calling `constCachePut` on an already-populated slot
    is a strict no-op on `RuntimeState`. -/
theorem constCachePut_write_once (st : RuntimeState) (slot : ConstSlot) (p q : Addr)
    (hpop : listGetOpt st.cache.backing slot = some q) :
    constCachePut st slot p = (p, st) := by
  unfold constCachePut
  simp [hpop]

/-! ============================================================================
    Part 3: Cache Well-Formedness (`CacheWf`), Preservation & O(1) Fast/Slow Bisimulation
    ============================================================================ -/

/-- Global well-formedness invariant for the direct-indexed constant cache (`rt_shim.c`):
    1. `backingValid`: every populated `g_const_cache[s] = some p` is a live/immortal heap object.
    2. `immCoherent`: every populated `g_const_cache_imm[s] = some p` satisfies:
       `s < S1_CONST_IMM_CAP`, `strictMode = false`, `g_const_cache[s] = some p`,
       `heap[p].rc = .immortal`, and `p ∈ immortalLog`.
    3. `immLenBound`: `imm.length ≤ S1_CONST_IMM_CAP`.
    4. `immortalLogValid`: every `p ∈ immortalLog` is in bounds and has `rc = .immortal`.
    5. `immortalLogNoDup`: `immortalLog` has no duplicates (guaranteeing zero double-free at exit).
    6. `backingRcBound`: every non-immortal heap object `p` has `rc ≥ countSlotRef backing p`
       (the cache owns at least one reference per backing slot holding `p`, preventing UAF). -/
structure CacheWf (st : RuntimeState) : Prop where
  backingValid :
    ∀ s p, listGetOpt st.cache.backing s = some p →
      ∃ obj, st.heap[p]? = some obj ∧ obj.rc.isAlive = true
  immCoherent :
    ∀ s p, listGetOpt st.cache.imm s = some p →
      s < S1_CONST_IMM_CAP ∧
      st.cache.strictMode = false ∧
      listGetOpt st.cache.backing s = some p ∧
      ∃ obj, st.heap[p]? = some obj ∧ obj.rc = .immortal ∧ p ∈ st.cache.immortalLog
  immLenBound :
    st.cache.imm.length ≤ S1_CONST_IMM_CAP
  immortalLogValid :
    ∀ p, p ∈ st.cache.immortalLog →
      ∃ obj, st.heap[p]? = some obj ∧ obj.rc = .immortal
  immortalLogNoDup :
    NoDup st.cache.immortalLog
  backingRcBound :
    ∀ p obj n, st.heap[p]? = some obj → obj.rc = .live n →
      countSlotRef st.cache.backing p ≤ n

/-- Initial empty state satisfies `CacheWf`. -/
theorem cacheWf_init (strictMode : Bool) (slowFlags : Nat) :
    CacheWf (RuntimeState.init strictMode slowFlags) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s p h; simp [RuntimeState.init, listGetOpt] at h
  · intro s p h; simp [RuntimeState.init, listGetOpt] at h
  · simp [RuntimeState.init, S1_CONST_IMM_CAP]
  · intro p h; simp [RuntimeState.init] at h
  · simp [RuntimeState.init, NoDup]
  · intro p obj n h; simp [RuntimeState.init] at h

/-- MASTER EQUIVALENCE THEOREM (Part 3):
    Under `CacheWf st`, the O(1) direct-indexed `s1_const_cache_get(slot)` is
    **100% result- and state-identical** to `s1_const_cache_get_slow(slot)` for EVERY slot! -/
theorem constCacheGet_eq_constCacheGetSlow (st : RuntimeState) (hwf : CacheWf st)
    (slot : ConstSlot) :
    constCacheGet st slot = constCacheGetSlow st slot := by
  unfold constCacheGet
  by_cases hlt : slot < S1_CONST_IMM_CAP
  · simp only [hlt, ↓reduceIte]
    cases himm : listGetOpt st.cache.imm slot with
    | none => rfl
    | some p =>
      have ⟨_, hstrict, hback, obj, hp, hrc, _⟩ := hwf.immCoherent slot p himm
      unfold constCacheGetSlow
      simp only [hback, rcDup_immortal_noop st p hstrict hp hrc]
  · simp only [hlt, ↓reduceIte]

/-- `rcDup` preserves `CacheWf`. -/
theorem rcDup_preserves_wf (st : RuntimeState) (hwf : CacheWf st) (p : Addr) :
    CacheWf (rcDup st p) := by
  have htabs := rcDup_preserves_cache_tables st p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s q hq
    rw [htabs.1] at hq
    have ⟨obj, hobj, halive⟩ := hwf.backingValid s q hq
    by_cases hqp : q = p
    · subst hqp
      refine ⟨_, heapUpdate_getElem?_eq _ _ _ hobj, ?_⟩
      cases hrc : obj.rc with
      | immortal => simp [hrc, RcState.isAlive]
      | live n => simp [RcState.isAlive]
    · exact ⟨obj, by simpa [rcDup] using (heapUpdate_getElem?_ne st.heap _ hqp).trans hobj, halive⟩
  · intro s q hq
    rw [htabs.2.1] at hq
    have ⟨hlt, hstrict, hback, obj, hobj, hrc, hmem⟩ := hwf.immCoherent s q hq
    refine ⟨hlt, by rw [htabs.2.2.2.1]; exact hstrict, by rw [htabs.1]; exact hback, ?_⟩
    by_cases hqp : q = p
    · subst hqp
      refine ⟨obj, ?_, hrc, by rw [htabs.2.2.1]; exact hmem⟩
      unfold rcDup
      rw [heapUpdate_getElem?_eq st.heap q _ hobj]
      simp [hrc]
    · exact ⟨obj, by simpa [rcDup] using (heapUpdate_getElem?_ne st.heap _ hqp).trans hobj,
             hrc, by rw [htabs.2.2.1]; exact hmem⟩
  · rw [htabs.2.1]; exact hwf.immLenBound
  · intro q hq
    rw [htabs.2.2.1] at hq
    have ⟨obj, hobj, hrc⟩ := hwf.immortalLogValid q hq
    by_cases hqp : q = p
    · subst hqp
      refine ⟨obj, ?_, hrc⟩
      unfold rcDup
      rw [heapUpdate_getElem?_eq st.heap q _ hobj]
      simp [hrc]
    · exact ⟨obj, by simpa [rcDup] using (heapUpdate_getElem?_ne st.heap _ hqp).trans hobj, hrc⟩
  · rw [htabs.2.2.1]; exact hwf.immortalLogNoDup
  · intro q obj n hobj hrc
    rw [htabs.1]
    by_cases hqp : q = p
    · subst hqp
      cases hprev : st.heap[q]? with
      | none =>
        unfold rcDup heapUpdate at hobj
        simp [hprev] at hobj
      | some o0 =>
        have heq := heapUpdate_getElem?_eq st.heap q (fun o =>
          match o.rc with
          | .immortal => o
          | .live m => { o with rc := .live (m + 1), dups := o.dups + 1 }) hprev
        unfold rcDup at hobj
        simp only [heq, Option.some.injEq] at hobj
        subst hobj
        cases hrc0 : o0.rc with
        | immortal => simp [hrc0] at hrc
        | live m =>
          simp [hrc0] at hrc
          subst hrc
          have hle := hwf.backingRcBound q o0 m hprev hrc0
          omega
    · have hprev : st.heap[q]? = some obj := by
        unfold rcDup at hobj
        rwa [heapUpdate_getElem?_ne st.heap _ hqp] at hobj
      exact hwf.backingRcBound q obj n hprev hrc

/-- `constCacheGetSlow` preserves `CacheWf`. -/
theorem constCacheGetSlow_preserves_wf (st : RuntimeState) (hwf : CacheWf st) (slot : ConstSlot) :
    CacheWf (constCacheGetSlow st slot).2 := by
  unfold constCacheGetSlow
  cases listGetOpt st.cache.backing slot with
  | none => exact hwf
  | some p => exact rcDup_preserves_wf st hwf p

/-- `constCacheGet` preserves `CacheWf`. -/
theorem constCacheGet_preserves_wf (st : RuntimeState) (hwf : CacheWf st) (slot : ConstSlot) :
    CacheWf (constCacheGet st slot).2 := by
  rw [constCacheGet_eq_constCacheGetSlow st hwf slot]
  exact constCacheGetSlow_preserves_wf st hwf slot

/-- Dropping an immortal object preserves `CacheWf` trivially (exact no-op). -/
theorem rcDrop_immortal_preserves_wf (st : RuntimeState) (hwf : CacheWf st) (p : Addr)
    {obj : HeapObj} (hp : st.heap[p]? = some obj) (himm : obj.rc = .immortal) :
    CacheWf (rcDrop st p) := by
  rw [rcDrop_immortal_noop st p hp himm]
  exact hwf

/-- Dropping a live object `p` when the caller holds a ref above the cache's owned count
    (`countSlotRef backing p + 1 ≤ n`) preserves `CacheWf`. -/
theorem rcDrop_protected_preserves_wf (st : RuntimeState) (hwf : CacheWf st) (p : Addr)
    (hprot : ∀ obj n, st.heap[p]? = some obj → obj.rc = .live n →
      countSlotRef st.cache.backing p + 1 ≤ n) :
    CacheWf (rcDrop st p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s q hq
    have ⟨obj, hobj, halive⟩ := hwf.backingValid s q hq
    by_cases hqp : q = p
    · subst hqp
      refine ⟨_, heapUpdate_getElem?_eq _ _ _ hobj, ?_⟩
      cases hrc : obj.rc with
      | immortal => simp [hrc, RcState.isAlive]
      | live n =>
        have hpos : 1 ≤ countSlotRef st.cache.backing q := countSlotRef_pos_of_getElem hq
        have hge := hprot obj n hobj hrc
        cases n with
        | zero => omega
        | succ m =>
          simp only [RcState.isAlive, decide_eq_true_eq]
          omega
    · exact ⟨obj, by simpa [rcDrop] using (heapUpdate_getElem?_ne st.heap _ hqp).trans hobj, halive⟩
  · intro s q hq
    have ⟨hlt, hstrict, hback, obj, hobj, hrc, hmem⟩ := hwf.immCoherent s q hq
    refine ⟨hlt, hstrict, hback, ?_⟩
    by_cases hqp : q = p
    · subst hqp
      refine ⟨obj, ?_, hrc, hmem⟩
      unfold rcDrop
      rw [heapUpdate_getElem?_eq st.heap q _ hobj]
      simp [hrc]
    · exact ⟨obj, by simpa [rcDrop] using (heapUpdate_getElem?_ne st.heap _ hqp).trans hobj, hrc, hmem⟩
  · exact hwf.immLenBound
  · intro q hq
    have ⟨obj, hobj, hrc⟩ := hwf.immortalLogValid q hq
    by_cases hqp : q = p
    · subst hqp
      refine ⟨obj, ?_, hrc⟩
      unfold rcDrop
      rw [heapUpdate_getElem?_eq st.heap q _ hobj]
      simp [hrc]
    · exact ⟨obj, by simpa [rcDrop] using (heapUpdate_getElem?_ne st.heap _ hqp).trans hobj, hrc⟩
  · exact hwf.immortalLogNoDup
  · intro q obj n hobj hrc
    by_cases hqp : q = p
    · subst hqp
      cases hprev : st.heap[q]? with
      | none =>
        unfold rcDrop heapUpdate at hobj
        simp [hprev] at hobj
      | some o0 =>
        have heq := heapUpdate_getElem?_eq st.heap q (fun o =>
          match o.rc with
          | .immortal => o
          | .live (m + 1) => { o with rc := .live m, drops := o.drops + 1 }
          | .live 0 => { o with rc := .live 0, drops := o.drops + 1 }) hprev
        unfold rcDrop at hobj
        simp only [heq, Option.some.injEq] at hobj
        subst hobj
        cases hrc0 : o0.rc with
        | immortal => simp [hrc0] at hrc
        | live m =>
          have hge := hprot o0 m hprev hrc0
          cases m with
          | zero => omega
          | succ k =>
            simp [hrc0] at hrc
            subst hrc
            change countSlotRef st.cache.backing q ≤ k
            omega
    · have hprev : st.heap[q]? = some obj := by
        unfold rcDrop at hobj
        rwa [heapUpdate_getElem?_ne st.heap _ hqp] at hobj
      exact hwf.backingRcBound q obj n hprev hrc

/-- `arrAlloc` preserves `CacheWf`. -/
theorem arrAlloc_preserves_wf (st : RuntimeState) (hwf : CacheWf st)
    (elemRc : Bool) (elems : List Int) :
    CacheWf (arrAlloc st elemRc elems).2 := by
  unfold arrAlloc
  dsimp only
  let newObj : HeapObj := { kind := .arrFlat elemRc, payload := elems, rc := .live 1, dups := 0, drops := 0 }
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s q hq
    have ⟨obj, hobj, halive⟩ := hwf.backingValid s q hq
    have hlt : q < st.heap.length := (List.getElem?_eq_some_iff.mp hobj).1
    exact ⟨obj, by rw [List.getElem?_append_left hlt]; exact hobj, halive⟩
  · intro s q hq
    have ⟨hltC, hstrict, hback, obj, hobj, hrc, hmem⟩ := hwf.immCoherent s q hq
    have hlt : q < st.heap.length := (List.getElem?_eq_some_iff.mp hobj).1
    exact ⟨hltC, hstrict, hback, obj, by rw [List.getElem?_append_left hlt]; exact hobj, hrc, hmem⟩
  · exact hwf.immLenBound
  · intro q hq
    have ⟨obj, hobj, hrc⟩ := hwf.immortalLogValid q hq
    have hlt : q < st.heap.length := (List.getElem?_eq_some_iff.mp hobj).1
    exact ⟨obj, by rw [List.getElem?_append_left hlt]; exact hobj, hrc⟩
  · exact hwf.immortalLogNoDup
  · intro q obj n hobj hrc
    by_cases hlt : q < st.heap.length
    · rw [List.getElem?_append_left hlt] at hobj
      exact hwf.backingRcBound q obj n hobj hrc
    · have hge : st.heap.length ≤ q := Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right hge] at hobj
      have hqlen : q = st.heap.length := by
        by_cases heq : q = st.heap.length
        · exact heq
        · have hgt : st.heap.length < q := Nat.lt_of_le_of_ne hge (Ne.symm heq)
          have hpos : 1 ≤ q - st.heap.length := Nat.sub_pos_of_lt hgt
          rw [List.getElem?_eq_none (by simpa using hpos)] at hobj
          cases hobj
      subst hqlen
      simp at hobj
      subst hobj
      simp at hrc
      subst hrc
      change countSlotRef st.cache.backing st.heap.length ≤ 1
      have hzero : countSlotRef st.cache.backing st.heap.length = 0 := by
        -- No slot in backing can point to `st.heap.length` since all backing pointers are `< st.heap.length`.
        suffices ∀ (xs : List (Option Addr)),
            (∀ i, listGetOpt xs i ≠ some st.heap.length) → countSlotRef xs st.heap.length = 0 by
          apply this st.cache.backing
          intro i hi
          have ⟨o, ho, _⟩ := hwf.backingValid i st.heap.length hi
          have hlt' := (List.getElem?_eq_some_iff.mp ho).1
          omega
        intro xs hne
        induction xs with
        | nil => rfl
        | cons x rest ih =>
          cases x with
          | none =>
            simp only [countSlotRef]
            apply ih
            intro i hi
            exact hne (i + 1) (by simpa [listGetOpt] using hi)
          | some r =>
            have hr : r ≠ st.heap.length := by
              intro heq
              subst heq
              exact hne 0 (by simp [listGetOpt])
            simp only [countSlotRef, hr, ↓reduceIte, Nat.zero_add]
            apply ih
            intro i hi
            exact hne (i + 1) (by simpa [listGetOpt] using hi)
      omega

/-- `constCachePut` preserves `CacheWf` on both the immortal-promotion fast path
    and the non-immortal RC-dup path. -/
theorem constCachePut_preserves_wf (st : RuntimeState) (hwf : CacheWf st)
    (slot : ConstSlot) (p : Addr) :
    CacheWf (constCachePut st slot p).2 := by
  unfold constCachePut
  cases hback : listGetOpt st.cache.backing slot with
  | some q => exact hwf
  | none =>
    cases hp : st.heap[p]? with
    | none => exact hwf
    | some obj =>
      dsimp only
      split
      · exact hwf
      · rename_i hnotDead
        have halive : obj.rc.isAlive = true := by
          cases h : obj.rc.isAlive <;> simp_all
        split
        · -- Immortal promotion branch
          rename_i hcond
          have hstrict : st.cache.strictMode = false := by
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
            exact hcond.1.2
          have hleaf : isImmortalLeaf obj.rc obj.kind = true := by
            simp only [Bool.and_eq_true] at hcond
            exact hcond.2
          have hnotImm : obj.rc ≠ .immortal := by
            intro himm
            rw [himm, isImmortalLeaf_already_immortal] at hleaf
            cases hleaf
          have hnotInLog : p ∉ st.cache.immortalLog := by
            intro hmem
            have ⟨o0, ho0, hrc0⟩ := hwf.immortalLogValid p hmem
            rw [hp] at ho0
            cases ho0
            exact hnotImm hrc0
          dsimp only
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro s q hq
            by_cases hs : s = slot
            · subst hs
              rw [listGetOpt_listSetGrow_eq] at hq
              cases hq
              exact ⟨{ obj with rc := .immortal }, heapUpdate_getElem?_eq _ _ _ hp, rfl⟩
            · rw [listGetOpt_listSetGrow_ne _ _ hs] at hq
              have ⟨o0, ho0, hal0⟩ := hwf.backingValid s q hq
              by_cases hqp : q = p
              · subst hqp
                exact ⟨{ obj with rc := .immortal }, heapUpdate_getElem?_eq _ _ _ hp, rfl⟩
              · exact ⟨o0, (heapUpdate_getElem?_ne st.heap _ hqp).trans ho0, hal0⟩
          · intro s q hq
            by_cases hltSlot : slot < S1_CONST_IMM_CAP
            · simp only [hltSlot, ↓reduceIte] at hq
              by_cases hs : s = slot
              · subst hs
                rw [listGetOpt_listSetGrow_eq] at hq
                cases hq
                refine ⟨hltSlot, hstrict, listGetOpt_listSetGrow_eq _ _ _,
                        { obj with rc := .immortal }, heapUpdate_getElem?_eq _ _ _ hp, rfl,
                        List.mem_append.mpr (Or.inr (by simp))⟩
              · rw [listGetOpt_listSetGrow_ne _ _ hs] at hq
                have ⟨hltS, _, hbackS, o0, ho0, hrc0, hmem0⟩ := hwf.immCoherent s q hq
                have hqp : q ≠ p := by
                  intro heq; subst heq; exact hnotInLog hmem0
                refine ⟨hltS, hstrict, ?_, o0, (heapUpdate_getElem?_ne st.heap _ hqp).trans ho0,
                        hrc0, List.mem_append.mpr (Or.inl hmem0)⟩
                rw [listGetOpt_listSetGrow_ne _ _ hs]
                exact hbackS
            · simp only [hltSlot, ↓reduceIte] at hq
              have ⟨hltS, _, hbackS, o0, ho0, hrc0, hmem0⟩ := hwf.immCoherent s q hq
              have hne : s ≠ slot := by
                intro heq; subst heq; exact hltSlot hltS
              have hqp : q ≠ p := by
                intro heq; subst heq; exact hnotInLog hmem0
              refine ⟨hltS, hstrict, ?_, o0, (heapUpdate_getElem?_ne st.heap _ hqp).trans ho0,
                      hrc0, List.mem_append.mpr (Or.inl hmem0)⟩
              rw [listGetOpt_listSetGrow_ne _ _ hne]
              exact hbackS
          · by_cases hltSlot : slot < S1_CONST_IMM_CAP
            · simp only [hltSlot, ↓reduceIte, listSetGrow_length]
              exact Nat.max_le.mpr ⟨hwf.immLenBound, Nat.succ_le_of_lt hltSlot⟩
            · simp only [hltSlot, ↓reduceIte]
              exact hwf.immLenBound
          · intro q hq
            rcases List.mem_append.mp hq with h1 | h2
            · have ⟨o0, ho0, hrc0⟩ := hwf.immortalLogValid q h1
              have hqp : q ≠ p := by
                intro heq; subst heq; exact hnotInLog h1
              exact ⟨o0, (heapUpdate_getElem?_ne st.heap _ hqp).trans ho0, hrc0⟩
            · simp at h2
              subst h2
              exact ⟨{ obj with rc := .immortal }, heapUpdate_getElem?_eq _ _ _ hp, rfl⟩
          · exact noDup_append_singleton hwf.immortalLogNoDup hnotInLog
          · intro q o0 n ho0 hrc0
            have hqp : q ≠ p := by
              intro heq
              subst heq
              rw [heapUpdate_getElem?_eq _ _ _ hp] at ho0
              cases ho0
              cases hrc0
            rw [heapUpdate_getElem?_ne st.heap _ hqp] at ho0
            rw [countSlotRef_listSetGrow_of_none _ _ _ _ hback]
            have hneq : p ≠ q := Ne.symm hqp
            simp only [hneq, ↓reduceIte, Nat.add_zero]
            exact hwf.backingRcBound q o0 n ho0 hrc0
        · -- Non-immortal branch (`rcDup st p`, mark mapNode, store in backing only)
          dsimp only
          have hwf1 : CacheWf (rcDup st p) := rcDup_preserves_wf st hwf p
          have htabs := rcDup_preserves_cache_tables st p
          have hback1 : listGetOpt (rcDup st p).cache.backing slot = none := by
            rw [htabs.1]; exact hback
          -- Look up `p` after `rcDup st p`
          have hp1 : ∃ obj1, (rcDup st p).heap[p]? = some obj1 ∧
              obj1.rc = obj.rc.inc ∧ obj1.rc.isAlive = true := by
            refine ⟨_, heapUpdate_getElem?_eq st.heap p _ hp, ?_, ?_⟩
            · cases hrc0 : obj.rc <;> simp [hrc0, RcState.inc]
            · cases hrc0 : obj.rc <;> simp [hrc0, RcState.isAlive]
          rcases hp1 with ⟨obj1, hobj1, hrc1, halive1⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro s q hq
            by_cases hs : s = slot
            · subst hs
              rw [listGetOpt_listSetGrow_eq] at hq
              cases hq
              exact ⟨{ obj1 with kind := obj1.kind.markConstCached },
                     heapUpdate_getElem?_eq _ _ _ hobj1, halive1⟩
            · rw [listGetOpt_listSetGrow_ne _ _ hs] at hq
              have ⟨o0, ho0, hal0⟩ := hwf1.backingValid s q hq
              by_cases hqp : q = p
              · subst hqp
                exact ⟨{ obj1 with kind := obj1.kind.markConstCached },
                       heapUpdate_getElem?_eq _ _ _ hobj1, halive1⟩
              · exact ⟨o0, (heapUpdate_getElem?_ne _ _ hqp).trans ho0, hal0⟩
          · intro s q hq
            have ⟨hltS, hstrictS, hbackS, o0, ho0, hrc0, hmem0⟩ := hwf1.immCoherent s q hq
            have hne : s ≠ slot := by
              intro heq; subst heq; rw [hback1] at hbackS; cases hbackS
            refine ⟨hltS, hstrictS, ?_, ?_⟩
            · rw [listGetOpt_listSetGrow_ne _ _ hne]; exact hbackS
            · by_cases hqp : q = p
              · subst hqp
                rw [hobj1] at ho0; cases ho0
                exact ⟨{ obj1 with kind := obj1.kind.markConstCached },
                       heapUpdate_getElem?_eq _ _ _ hobj1, hrc0, hmem0⟩
              · exact ⟨o0, (heapUpdate_getElem?_ne _ _ hqp).trans ho0, hrc0, hmem0⟩
          · exact hwf1.immLenBound
          · intro q hq
            have ⟨o0, ho0, hrc0⟩ := hwf1.immortalLogValid q hq
            by_cases hqp : q = p
            · subst hqp
              rw [hobj1] at ho0; cases ho0
              exact ⟨{ obj1 with kind := obj1.kind.markConstCached },
                     heapUpdate_getElem?_eq _ _ _ hobj1, hrc0⟩
            · exact ⟨o0, (heapUpdate_getElem?_ne _ _ hqp).trans ho0, hrc0⟩
          · exact hwf1.immortalLogNoDup
          · intro q o0 n ho0 hrc0
            rw [countSlotRef_listSetGrow_of_none _ _ _ _ hback1]
            by_cases hqp : q = p
            · subst hqp
              rw [heapUpdate_getElem?_eq _ _ _ hobj1] at ho0
              cases ho0
              simp only [↓reduceIte]
              cases hrcOrig : obj.rc with
              | immortal =>
                rw [hrcOrig] at hrc1
                simp [RcState.inc] at hrc1
                rw [hrc1] at hrc0
                cases hrc0
              | live m =>
                rw [hrcOrig] at hrc1
                simp [RcState.inc] at hrc1
                rw [hrc1] at hrc0
                cases hrc0
                have hle := hwf.backingRcBound q obj m hp hrcOrig
                rw [htabs.1]
                omega
            · rw [heapUpdate_getElem?_ne _ _ hqp] at ho0
              have hneq : p ≠ q := Ne.symm hqp
              simp only [hneq, ↓reduceIte, Nat.add_zero]
              exact hwf1.backingRcBound q o0 n ho0 hrc0

/-- Helper: appending a fresh `.live 1` object at `st.heap.length` preserves `CacheWf`
    (used by both `arrSetCow` and `arrPushCow` on the COW clone path). -/
theorem append_fresh_live_preserves_wf (st : RuntimeState) (hwf : CacheWf st)
    (k : ObjKind) (payload : List Int) :
    CacheWf { st with heap := st.heap ++ [{ kind := k, payload := payload, rc := .live 1, dups := 0, drops := 0 }] } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s q hq
    have ⟨obj, hobj, halive⟩ := hwf.backingValid s q hq
    have hlt : q < st.heap.length := (List.getElem?_eq_some_iff.mp hobj).1
    exact ⟨obj, by rw [List.getElem?_append_left hlt]; exact hobj, halive⟩
  · intro s q hq
    have ⟨hltC, hstrict, hback, obj, hobj, hrc, hmem⟩ := hwf.immCoherent s q hq
    have hlt : q < st.heap.length := (List.getElem?_eq_some_iff.mp hobj).1
    exact ⟨hltC, hstrict, hback, obj, by rw [List.getElem?_append_left hlt]; exact hobj, hrc, hmem⟩
  · exact hwf.immLenBound
  · intro q hq
    have ⟨obj, hobj, hrc⟩ := hwf.immortalLogValid q hq
    have hlt : q < st.heap.length := (List.getElem?_eq_some_iff.mp hobj).1
    exact ⟨obj, by rw [List.getElem?_append_left hlt]; exact hobj, hrc⟩
  · exact hwf.immortalLogNoDup
  · intro q obj n hobj hrc
    by_cases hlt : q < st.heap.length
    · rw [List.getElem?_append_left hlt] at hobj
      exact hwf.backingRcBound q obj n hobj hrc
    · have hge : st.heap.length ≤ q := Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right hge] at hobj
      have hqlen : q = st.heap.length := by
        by_cases heq : q = st.heap.length
        · exact heq
        · have hgt : st.heap.length < q := Nat.lt_of_le_of_ne hge (Ne.symm heq)
          have hpos : 1 ≤ q - st.heap.length := Nat.sub_pos_of_lt hgt
          rw [List.getElem?_eq_none (by simpa using hpos)] at hobj
          cases hobj
      subst hqlen
      simp at hobj; subst hobj; simp at hrc; subst hrc
      change countSlotRef st.cache.backing st.heap.length ≤ 1
      suffices ∀ (xs : List (Option Addr)),
          (∀ i, listGetOpt xs i ≠ some st.heap.length) → countSlotRef xs st.heap.length = 0 by
        have hz := this st.cache.backing (fun i hi => by
          have ⟨o, ho, _⟩ := hwf.backingValid i st.heap.length hi
          have hlt' := (List.getElem?_eq_some_iff.mp ho).1
          omega)
        omega
      intro xs hne
      induction xs with
      | nil => rfl
      | cons x rest ih =>
        cases x with
        | none =>
          simp only [countSlotRef]
          exact ih (fun i hi => hne (i + 1) (by simpa [listGetOpt] using hi))
        | some r =>
          have hr : r ≠ st.heap.length := fun heq => hne 0 (by simp [listGetOpt, heq])
          simp only [countSlotRef, hr, ↓reduceIte, Nat.zero_add]
          exact ih (fun i hi => hne (i + 1) (by simpa [listGetOpt] using hi))

/-- `arrSetCow` preserves `CacheWf` whenever any live non-immortal `p` being COW-dropped
    has a caller-owned reference above the cache's owned count (`countSlotRef backing p + 1 ≤ n`). -/
theorem arrSetCow_preserves_wf (st : RuntimeState) (hwf : CacheWf st)
    (p : Addr) (idx : Nat) (v : Int)
    (hcaller : ∀ obj n, st.heap[p]? = some obj → obj.rc = .live n →
      countSlotRef st.cache.backing p + 1 ≤ n) :
    CacheWf (arrSetCow st p idx v).2 := by
  unfold arrSetCow
  cases hp : st.heap[p]? with
  | none => exact hwf
  | some obj =>
    dsimp only
    split
    · exact hwf
    · split
      · -- Unique in-place path: `obj.rc = .live 1`
        rename_i _ huniq
        dsimp only
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro s q hq
          have ⟨o0, ho0, hal0⟩ := hwf.backingValid s q hq
          by_cases hqp : q = p
          · subst hqp
            rw [hp] at ho0; cases ho0
            exact ⟨{ obj with payload := obj.payload.set idx v },
                   heapUpdate_getElem?_eq _ _ _ hp, hal0⟩
          · exact ⟨o0, (heapUpdate_getElem?_ne _ _ hqp).trans ho0, hal0⟩
        · intro s q hq
          have ⟨hltS, hstrictS, hbackS, o0, ho0, hrc0, hmem0⟩ := hwf.immCoherent s q hq
          have hqp : q ≠ p := by
            intro heq; subst heq; rw [hp] at ho0; cases ho0; rw [hrc0] at huniq; cases huniq
          exact ⟨hltS, hstrictS, hbackS, o0, (heapUpdate_getElem?_ne _ _ hqp).trans ho0, hrc0, hmem0⟩
        · exact hwf.immLenBound
        · intro q hq
          have ⟨o0, ho0, hrc0⟩ := hwf.immortalLogValid q hq
          have hqp : q ≠ p := by
            intro heq; subst heq; rw [hp] at ho0; cases ho0; rw [hrc0] at huniq; cases huniq
          exact ⟨o0, (heapUpdate_getElem?_ne _ _ hqp).trans ho0, hrc0⟩
        · exact hwf.immortalLogNoDup
        · intro q o0 n ho0 hrc0
          by_cases hqp : q = p
          · subst hqp
            rw [heapUpdate_getElem?_eq _ _ _ hp] at ho0
            cases ho0
            exact hwf.backingRcBound q obj n hp hrc0
          · rw [heapUpdate_getElem?_ne _ _ hqp] at ho0
            exact hwf.backingRcBound q o0 n ho0 hrc0
      · -- COW clone + drop path
        dsimp only
        have hwf1 := append_fresh_live_preserves_wf st hwf obj.kind (obj.payload.set idx v)
        apply rcDrop_protected_preserves_wf _ hwf1 p
        intro o0 n ho0 hrc0
        have hlt : p < st.heap.length := (List.getElem?_eq_some_iff.mp hp).1
        rw [List.getElem?_append_left hlt] at ho0
        exact hcaller o0 n ho0 hrc0

/-- `arrPushCow` preserves `CacheWf` under the same caller-owned reference precondition. -/
theorem arrPushCow_preserves_wf (st : RuntimeState) (hwf : CacheWf st)
    (p : Addr) (v : Int)
    (hcaller : ∀ obj n, st.heap[p]? = some obj → obj.rc = .live n →
      countSlotRef st.cache.backing p + 1 ≤ n) :
    CacheWf (arrPushCow st p v).2 := by
  unfold arrPushCow
  cases hp : st.heap[p]? with
  | none => exact hwf
  | some obj =>
    dsimp only
    split
    · exact hwf
    · split
      · rename_i _ huniq
        dsimp only
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro s q hq
          have ⟨o0, ho0, hal0⟩ := hwf.backingValid s q hq
          by_cases hqp : q = p
          · subst hqp
            rw [hp] at ho0; cases ho0
            exact ⟨{ obj with payload := obj.payload ++ [v] },
                   heapUpdate_getElem?_eq _ _ _ hp, hal0⟩
          · exact ⟨o0, (heapUpdate_getElem?_ne _ _ hqp).trans ho0, hal0⟩
        · intro s q hq
          have ⟨hltS, hstrictS, hbackS, o0, ho0, hrc0, hmem0⟩ := hwf.immCoherent s q hq
          have hqp : q ≠ p := by
            intro heq; subst heq; rw [hp] at ho0; cases ho0; rw [hrc0] at huniq; cases huniq
          exact ⟨hltS, hstrictS, hbackS, o0, (heapUpdate_getElem?_ne _ _ hqp).trans ho0, hrc0, hmem0⟩
        · exact hwf.immLenBound
        · intro q hq
          have ⟨o0, ho0, hrc0⟩ := hwf.immortalLogValid q hq
          have hqp : q ≠ p := by
            intro heq; subst heq; rw [hp] at ho0; cases ho0; rw [hrc0] at huniq; cases huniq
          exact ⟨o0, (heapUpdate_getElem?_ne _ _ hqp).trans ho0, hrc0⟩
        · exact hwf.immortalLogNoDup
        · intro q o0 n ho0 hrc0
          by_cases hqp : q = p
          · subst hqp
            rw [heapUpdate_getElem?_eq _ _ _ hp] at ho0
            cases ho0
            exact hwf.backingRcBound q obj n hp hrc0
          · rw [heapUpdate_getElem?_ne _ _ hqp] at ho0
            exact hwf.backingRcBound q o0 n ho0 hrc0
      · dsimp only
        have hwf1 := append_fresh_live_preserves_wf st hwf obj.kind (obj.payload ++ [v])
        apply rcDrop_protected_preserves_wf _ hwf1 p
        intro o0 n ho0 hrc0
        have hlt : p < st.heap.length := (List.getElem?_eq_some_iff.mp hp).1
        rw [List.getElem?_append_left hlt] at ho0
        exact hcaller o0 n ho0 hrc0


/-! ============================================================================
    Part 4: Multi-Step Operational Semantics, Referential Transparency & Lazy Memoization
    ============================================================================ -/

/-- Deep Immutability Lemma 1 (`arrSetCow`):
    Under `CacheWf st`, if slot `s` is cached with pointer `q` and any live non-immortal `p`
    passed to `arrSetCow` carries a caller-owned reference (`countSlotRef backing p + 1 ≤ n`),
    then `arrSetCow st p idx v` NEVER mutates `q`'s payload — even when `p = q`!
    (If `q` is `.immortal`, `rc.isUnique = false`; if `q` is `.live n`, `countSlotRef ≥ 1`
    plus the caller ref forces `n ≥ 2`, so `rc.isUnique = false` — COW cloning is mandatory.) -/
theorem arrSetCow_preserves_cached_payload (st : RuntimeState) (hwf : CacheWf st)
    (s : ConstSlot) (q : Addr) (hback : listGetOpt st.cache.backing s = some q)
    (p : Addr) (idx : Nat) (v : Int)
    (hcaller : ∀ obj n, st.heap[p]? = some obj → obj.rc = .live n →
      countSlotRef st.cache.backing p + 1 ≤ n) :
    ((arrSetCow st p idx v).2.heap[q]?.map (·.payload)) = (st.heap[q]?.map (·.payload)) ∧
    listGetOpt (arrSetCow st p idx v).2.cache.backing s = some q := by
  have ⟨qObj, hqObj, _⟩ := hwf.backingValid s q hback
  have hqLt : q < st.heap.length := (List.getElem?_eq_some_iff.mp hqObj).1
  unfold arrSetCow
  cases hp : st.heap[p]? with
  | none => exact ⟨rfl, hback⟩
  | some obj =>
    dsimp only
    split
    · exact ⟨rfl, hback⟩
    · split
      · -- Unique in-place path: `obj.rc = .live 1`, which forces `q ≠ p`!
        rename_i _ huniq
        have hqp : q ≠ p := by
          intro heq
          subst heq
          cases hrc : obj.rc with
          | immortal => rw [hrc] at huniq; cases huniq
          | live n =>
            rw [hrc] at huniq
            have hn1 : n = 1 := by
              cases n with
              | zero => cases huniq
              | succ m =>
                cases m with
                | zero => rfl
                | succ _ => cases huniq
            have hpos : 1 ≤ countSlotRef st.cache.backing q := countSlotRef_pos_of_getElem hback
            have hge := hcaller obj n hp hrc
            omega
        dsimp only
        refine ⟨?_, hback⟩
        rw [heapUpdate_getElem?_ne _ _ hqp]
      · -- COW clone + drop path: original `q < st.heap.length` payload is untouched
        dsimp only
        refine ⟨?_, hback⟩
        rw [rcDrop_preserves_payload]
        rw [List.getElem?_append_left hqLt]

/-- Deep Immutability Lemma 2 (`arrPushCow`):
    Under `CacheWf st` and caller-ref protection, `arrPushCow st p v` NEVER mutates any
    cached constant array `q`'s payload (even when `p = q`) and preserves `backing[s] = some q`. -/
theorem arrPushCow_preserves_cached_payload (st : RuntimeState) (hwf : CacheWf st)
    (s : ConstSlot) (q : Addr) (hback : listGetOpt st.cache.backing s = some q)
    (p : Addr) (v : Int)
    (hcaller : ∀ obj n, st.heap[p]? = some obj → obj.rc = .live n →
      countSlotRef st.cache.backing p + 1 ≤ n) :
    ((arrPushCow st p v).2.heap[q]?.map (·.payload)) = (st.heap[q]?.map (·.payload)) ∧
    listGetOpt (arrPushCow st p v).2.cache.backing s = some q := by
  have ⟨qObj, hqObj, _⟩ := hwf.backingValid s q hback
  have hqLt : q < st.heap.length := (List.getElem?_eq_some_iff.mp hqObj).1
  unfold arrPushCow
  cases hp : st.heap[p]? with
  | none => exact ⟨rfl, hback⟩
  | some obj =>
    dsimp only
    split
    · exact ⟨rfl, hback⟩
    · split
      · rename_i _ huniq
        have hqp : q ≠ p := by
          intro heq
          subst heq
          cases hrc : obj.rc with
          | immortal => rw [hrc] at huniq; cases huniq
          | live n =>
            rw [hrc] at huniq
            have hn1 : n = 1 := by
              cases n with
              | zero => cases huniq
              | succ m =>
                cases m with
                | zero => rfl
                | succ _ => cases huniq
            have hpos : 1 ≤ countSlotRef st.cache.backing q := countSlotRef_pos_of_getElem hback
            have hge := hcaller obj n hp hrc
            omega
        dsimp only
        refine ⟨?_, hback⟩
        rw [heapUpdate_getElem?_ne _ _ hqp]
      · dsimp only
        refine ⟨?_, hback⟩
        rw [rcDrop_preserves_payload]
        rw [List.getElem?_append_left hqLt]

/-- `constCachePut` preserves every already-populated slot binding and every heap object's payload. -/
theorem constCachePut_preserves_cached_slot_and_payload (st : RuntimeState)
    (s : ConstSlot) (q : Addr) (hback : listGetOpt st.cache.backing s = some q)
    (slot : ConstSlot) (p : Addr) :
    ((constCachePut st slot p).2.heap[q]?.map (·.payload)) = (st.heap[q]?.map (·.payload)) ∧
    listGetOpt (constCachePut st slot p).2.cache.backing s = some q := by
  unfold constCachePut
  cases hslot : listGetOpt st.cache.backing slot with
  | some _ => exact ⟨rfl, hback⟩
  | none =>
    have hne : s ≠ slot := by
      intro heq; subst heq; rw [hslot] at hback; cases hback
    cases hp : st.heap[p]? with
    | none => exact ⟨rfl, hback⟩
    | some obj =>
      dsimp only
      split
      · exact ⟨rfl, hback⟩
      · split
        · -- Immortal promotion: only modifies `rc`, never `payload`; writes `slot ≠ s`
          dsimp only
          refine ⟨?_, ?_⟩
          · by_cases hqp : q = p
            · subst hqp
              rw [heapUpdate_getElem?_eq _ _ _ hp]
              simp [hp]
            · rw [heapUpdate_getElem?_ne _ _ hqp]
          · rw [listGetOpt_listSetGrow_ne _ _ hne]; exact hback
        · -- Non-immortal put: `rcDup` + `markConstCached`, never modifies `payload`; writes `slot ≠ s`
          dsimp only
          have htabs := rcDup_preserves_cache_tables st p
          refine ⟨?_, ?_⟩
          · by_cases hqp : q = p
            · subst hqp
              cases hp1 : (rcDup st q).heap[q]? with
              | none =>
                unfold heapUpdate
                rw [hp1]
                dsimp only
                rw [hp1]
                have := rcDup_preserves_payload st q q
                rw [hp1] at this
                exact this
              | some o1 =>
                rw [heapUpdate_getElem?_eq _ _ _ hp1]
                have := rcDup_preserves_payload st q q
                rw [hp1] at this
                simpa using this
            · rw [heapUpdate_getElem?_ne _ _ hqp]
              exact rcDup_preserves_payload st p q
          · rw [listGetOpt_listSetGrow_ne _ _ hne, htabs.1]; exact hback

/-- `constCacheGet` preserves every populated slot binding and every heap object's payload. -/
theorem constCacheGet_preserves_cached_slot_and_payload (st : RuntimeState) (hwf : CacheWf st)
    (s : ConstSlot) (q : Addr) (hback : listGetOpt st.cache.backing s = some q)
    (slot : ConstSlot) :
    ((constCacheGet st slot).2.heap[q]?.map (·.payload)) = (st.heap[q]?.map (·.payload)) ∧
    listGetOpt (constCacheGet st slot).2.cache.backing s = some q := by
  rw [constCacheGet_eq_constCacheGetSlow st hwf slot]
  unfold constCacheGetSlow
  cases listGetOpt st.cache.backing slot with
  | none => exact ⟨rfl, hback⟩
  | some p =>
    refine ⟨rcDup_preserves_payload st p q, ?_⟩
    rw [(rcDup_preserves_cache_tables st p).1]
    exact hback

/-- `arrAlloc` preserves every populated slot binding and every existing heap object's payload. -/
theorem arrAlloc_preserves_cached_slot_and_payload (st : RuntimeState) (hwf : CacheWf st)
    (s : ConstSlot) (q : Addr) (hback : listGetOpt st.cache.backing s = some q)
    (elemRc : Bool) (elems : List Int) :
    ((arrAlloc st elemRc elems).2.heap[q]?.map (·.payload)) = (st.heap[q]?.map (·.payload)) ∧
    listGetOpt (arrAlloc st elemRc elems).2.cache.backing s = some q := by
  have ⟨qObj, hqObj, _⟩ := hwf.backingValid s q hback
  have hqLt : q < st.heap.length := (List.getElem?_eq_some_iff.mp hqObj).1
  unfold arrAlloc
  dsimp only
  rw [List.getElem?_append_left hqLt]
  exact ⟨rfl, hback⟩

/-- Multi-step operational instruction set over `RuntimeState` and a register file,
    modeling shared constant-cache reads, element reads, COW updates, and RC operations. -/
inductive ConstOp where
  | getConst (dst : Reg) (slot : ConstSlot) : ConstOp
  | readElem (dstS : Reg) (srcA : Reg) (idx : Nat) : ConstOp
  | cowSet (dstA : Reg) (srcA : Reg) (idx : Nat) (val : Int) : ConstOp
  | cowPush (dstA : Reg) (srcA : Reg) (val : Int) : ConstOp
  | dupReg (r : Reg) : ConstOp
  | dropReg (r : Reg) : ConstOp
  | allocArr (dstA : Reg) (elemRc : Bool) (elems : List Int) : ConstOp
  | putConst (slot : ConstSlot) (srcA : Reg) : ConstOp
  deriving DecidableEq, Repr

/-- Register file mapping virtual registers to optional heap pointers and scalar values. -/
structure RegFile where
  ptrs : Reg → Option Addr
  scalars : Reg → Option Int

/-- Empty register file. -/
def RegFile.empty : RegFile :=
  { ptrs := fun _ => none, scalars := fun _ => none }

/-- Update pointer register `r`. -/
def RegFile.setPtr (rf : RegFile) (r : Reg) (v : Option Addr) : RegFile :=
  { rf with ptrs := fun x => if x = r then v else rf.ptrs x }

/-- Update scalar register `r`. -/
def RegFile.setScalar (rf : RegFile) (r : Reg) (v : Option Int) : RegFile :=
  { rf with scalars := fun x => if x = r then v else rf.scalars x }

/-- Execution state combining `RuntimeState` and `RegFile`. -/
structure ExecState where
  rt : RuntimeState
  rf : RegFile

/-- Single-step small-step operational semantics for `ConstOp`. -/
def stepOp (es : ExecState) : ConstOp → ExecState
  | .getConst dst slot =>
    let (res, rt') := constCacheGet es.rt slot
    { rt := rt', rf := es.rf.setPtr dst res }
  | .readElem dstS srcA idx =>
    let v := match es.rf.ptrs srcA with
      | some p => arrRead es.rt p idx
      | none => none
    { es with rf := es.rf.setScalar dstS v }
  | .cowSet dstA srcA idx val =>
    match es.rf.ptrs srcA with
    | some p =>
      let (res, rt') := arrSetCow es.rt p idx val
      { rt := rt', rf := es.rf.setPtr dstA res }
    | none => { es with rf := es.rf.setPtr dstA none }
  | .cowPush dstA srcA val =>
    match es.rf.ptrs srcA with
    | some p =>
      let (res, rt') := arrPushCow es.rt p val
      { rt := rt', rf := es.rf.setPtr dstA res }
    | none => { es with rf := es.rf.setPtr dstA none }
  | .dupReg r =>
    match es.rf.ptrs r with
    | some p => { es with rt := rcDup es.rt p }
    | none => es
  | .dropReg r =>
    match es.rf.ptrs r with
    | some p => { rt := rcDrop es.rt p, rf := es.rf.setPtr r none }
    | none => es
  | .allocArr dstA elemRc elems =>
    let (p, rt') := arrAlloc es.rt elemRc elems
    { rt := rt', rf := es.rf.setPtr dstA (some p) }
  | .putConst slot srcA =>
    match es.rf.ptrs srcA with
    | some p =>
      let (_, rt') := constCachePut es.rt slot p
      { es with rt := rt' }
    | none => es

/-- Big-step multi-operation trace evaluator (`evalTrace`). -/
def evalTrace (es : ExecState) : List ConstOp → ExecState
  | [] => es
  | op :: rest => evalTrace (stepOp es op) rest

/-- Caller-ownership guard for a single step: whenever a step consumes a caller reference
    (`cowSet`, `cowPush`, `dropReg`) on a live non-immortal object `p`, the caller indeed
    holds at least one reference above the cache's owned count (`countSlotRef backing p + 1 ≤ n`). -/
def StepCallerSafe (es : ExecState) : ConstOp → Prop
  | .cowSet _ srcA _ _ =>
    ∀ p obj n, es.rf.ptrs srcA = some p → es.rt.heap[p]? = some obj → obj.rc = .live n →
      countSlotRef es.rt.cache.backing p + 1 ≤ n
  | .cowPush _ srcA _ =>
    ∀ p obj n, es.rf.ptrs srcA = some p → es.rt.heap[p]? = some obj → obj.rc = .live n →
      countSlotRef es.rt.cache.backing p + 1 ≤ n
  | .dropReg r =>
    ∀ p obj n, es.rf.ptrs r = some p → es.rt.heap[p]? = some obj → obj.rc = .live n →
      countSlotRef es.rt.cache.backing p + 1 ≤ n
  | _ => True

/-- Trace-level caller-ownership safety predicate. -/
def TraceCallerSafe : ExecState → List ConstOp → Prop
  | _, [] => True
  | es, op :: rest => StepCallerSafe es op ∧ TraceCallerSafe (stepOp es op) rest

/-- Single-step preservation of `CacheWf`, cached slot binding, and cached array payload. -/
theorem stepOp_preserves_wf_and_cached_payload (es : ExecState) (op : ConstOp)
    (hwf : CacheWf es.rt) (hsafe : StepCallerSafe es op)
    (s : ConstSlot) (q : Addr) (hback : listGetOpt es.rt.cache.backing s = some q) :
    CacheWf (stepOp es op).rt ∧
    listGetOpt (stepOp es op).rt.cache.backing s = some q ∧
    ((stepOp es op).rt.heap[q]?.map (·.payload)) = (es.rt.heap[q]?.map (·.payload)) := by
  cases op with
  | getConst dst slot =>
    dsimp only [stepOp]
    have h1 := constCacheGet_preserves_wf es.rt hwf slot
    have ⟨hp, hb⟩ := constCacheGet_preserves_cached_slot_and_payload es.rt hwf s q hback slot
    exact ⟨h1, hb, hp⟩
  | readElem dstS srcA idx =>
    dsimp only [stepOp]
    exact ⟨hwf, hback, rfl⟩
  | cowSet dstA srcA idx val =>
    dsimp only [stepOp]
    cases hptr : es.rf.ptrs srcA with
    | none => exact ⟨hwf, hback, rfl⟩
    | some p =>
      dsimp only
      have hprot : ∀ obj n, es.rt.heap[p]? = some obj → obj.rc = .live n →
          countSlotRef es.rt.cache.backing p + 1 ≤ n :=
        fun obj n ho hrc => hsafe p obj n hptr ho hrc
      have h1 := arrSetCow_preserves_wf es.rt hwf p idx val hprot
      have ⟨hp, hb⟩ := arrSetCow_preserves_cached_payload es.rt hwf s q hback p idx val hprot
      exact ⟨h1, hb, hp⟩
  | cowPush dstA srcA val =>
    dsimp only [stepOp]
    cases hptr : es.rf.ptrs srcA with
    | none => exact ⟨hwf, hback, rfl⟩
    | some p =>
      dsimp only
      have hprot : ∀ obj n, es.rt.heap[p]? = some obj → obj.rc = .live n →
          countSlotRef es.rt.cache.backing p + 1 ≤ n :=
        fun obj n ho hrc => hsafe p obj n hptr ho hrc
      have h1 := arrPushCow_preserves_wf es.rt hwf p val hprot
      have ⟨hp, hb⟩ := arrPushCow_preserves_cached_payload es.rt hwf s q hback p val hprot
      exact ⟨h1, hb, hp⟩
  | dupReg r =>
    dsimp only [stepOp]
    cases hptr : es.rf.ptrs r with
    | none => exact ⟨hwf, hback, rfl⟩
    | some p =>
      dsimp only
      exact ⟨rcDup_preserves_wf es.rt hwf p,
             by rw [(rcDup_preserves_cache_tables es.rt p).1]; exact hback,
             rcDup_preserves_payload es.rt p q⟩
  | dropReg r =>
    dsimp only [stepOp]
    cases hptr : es.rf.ptrs r with
    | none => exact ⟨hwf, hback, rfl⟩
    | some p =>
      dsimp only
      have hprot : ∀ obj n, es.rt.heap[p]? = some obj → obj.rc = .live n →
          countSlotRef es.rt.cache.backing p + 1 ≤ n :=
        fun obj n ho hrc => hsafe p obj n hptr ho hrc
      exact ⟨rcDrop_protected_preserves_wf es.rt hwf p hprot,
             hback,
             rcDrop_preserves_payload es.rt p q⟩
  | allocArr dstA elemRc elems =>
    dsimp only [stepOp]
    have h1 := arrAlloc_preserves_wf es.rt hwf elemRc elems
    have ⟨hp, hb⟩ := arrAlloc_preserves_cached_slot_and_payload es.rt hwf s q hback elemRc elems
    exact ⟨h1, hb, hp⟩
  | putConst slot srcA =>
    dsimp only [stepOp]
    cases hptr : es.rf.ptrs srcA with
    | none => exact ⟨hwf, hback, rfl⟩
    | some p =>
      dsimp only
      have h1 := constCachePut_preserves_wf es.rt hwf slot p
      have ⟨hp, hb⟩ := constCachePut_preserves_cached_slot_and_payload es.rt s q hback slot p
      exact ⟨h1, hb, hp⟩

/-- Multi-step inductive preservation of `CacheWf`, cached slot binding, and cached array payload
    across an arbitrary trace `ops : List ConstOp` of shared reads, COW writes, and RC ops. -/
theorem evalTrace_preserves_cached_slot_and_payload (ops : List ConstOp) (es : ExecState)
    (hwf : CacheWf es.rt) (hsafe : TraceCallerSafe es ops)
    (s : ConstSlot) (q : Addr) (hback : listGetOpt es.rt.cache.backing s = some q) :
    CacheWf (evalTrace es ops).rt ∧
    listGetOpt (evalTrace es ops).rt.cache.backing s = some q ∧
    ((evalTrace es ops).rt.heap[q]?.map (·.payload)) = (es.rt.heap[q]?.map (·.payload)) := by
  induction ops generalizing es with
  | nil => exact ⟨hwf, hback, rfl⟩
  | cons op rest ih =>
    have ⟨hs1, hsRest⟩ := hsafe
    have ⟨hwf1, hback1, hpay1⟩ := stepOp_preserves_wf_and_cached_payload es op hwf hs1 s q hback
    have ⟨hwf2, hback2, hpay2⟩ := ih (stepOp es op) hwf1 hsRest hback1
    exact ⟨hwf2, hback2, hpay2.trans hpay1⟩

/-- MASTER THEOREM (Part 4 — Referential Transparency & Shared-Read Immutability):
    Given any well-formed state where constant slot `s` is populated with address `q`,
    and ANY caller-safe trace `ops` of arbitrary shared reads, `cowSet`s, `cowPush`es,
    `dupReg`s, `dropReg`s, allocations, and other cache puts:
    1. Calling `constCacheGet` on slot `s` before `ops` and after `ops` returns the
       EXACT SAME address `some q`.
    2. For EVERY index `idx`, `arrRead` on the returned array after `ops` yields the
       EXACT SAME element as before `ops`. -/
theorem referential_transparency_under_shared_trace (ops : List ConstOp) (es : ExecState)
    (hwf : CacheWf es.rt) (hsafe : TraceCallerSafe es ops)
    (s : ConstSlot) (q : Addr) (hback : listGetOpt es.rt.cache.backing s = some q) :
    let es' := evalTrace es ops
    (constCacheGet es.rt s).1 = some q ∧
    (constCacheGet es'.rt s).1 = some q ∧
    ∀ idx, arrRead es'.rt q idx = arrRead es.rt q idx := by
  have ⟨hwf', hback', hpay'⟩ :=
    evalTrace_preserves_cached_slot_and_payload ops es hwf hsafe s q hback
  have hget0 : (constCacheGet es.rt s).1 = some q := by
    rw [constCacheGet_eq_constCacheGetSlow es.rt hwf s]
    simp [constCacheGetSlow, hback]
  have hget1 : (constCacheGet (evalTrace es ops).rt s).1 = some q := by
    rw [constCacheGet_eq_constCacheGetSlow (evalTrace es ops).rt hwf' s]
    simp [constCacheGetSlow, hback']
  refine ⟨hget0, hget1, ?_⟩
  intro idx
  have ⟨o0, ho0, hal0⟩ := hwf.backingValid s q hback
  have ⟨o1, ho1, hal1⟩ := hwf'.backingValid s q hback'
  rw [ho0, ho1] at hpay'
  simp only [Option.map_some, Option.some.injEq] at hpay'
  unfold arrRead
  rw [ho0, ho1]
  simp only [hal0, hal1, ↓reduceIte, hpay']

/-! ### Lazy Constant-Getter Memoization Equivalence (`lower_ret.zed`) -/

/-- Exact operational model of a memoized 0-arg constant getter lowered by
    `emit_const_cache_prologue` + `emit_cached_const_return_em` in `lower_ret.zed`:
    calls `s1_const_cache_get(slot)`; on hit returns cached pointer; on miss allocates
    the constant flat array `elems` and installs it via `s1_const_cache_put(slot, p)`. -/
def evalLazyGetter (st : RuntimeState) (slot : ConstSlot) (elemRc : Bool) (elems : List Int) :
    Addr × RuntimeState :=
  match constCacheGet st slot with
  | (some p, st1) => (p, st1)
  | (none, st1) =>
    let (p, st2) := arrAlloc st1 elemRc elems
    constCachePut st2 slot p

/-- Uncached reference getter: allocates a fresh flat array `elems` on every call. -/
def evalDirectGetter (st : RuntimeState) (elemRc : Bool) (elems : List Int) :
    Addr × RuntimeState :=
  arrAlloc st elemRc elems

/-- `evalLazyGetter` preserves `CacheWf`. -/
theorem evalLazyGetter_preserves_wf (st : RuntimeState) (hwf : CacheWf st)
    (slot : ConstSlot) (elemRc : Bool) (elems : List Int) :
    CacheWf (evalLazyGetter st slot elemRc elems).2 := by
  unfold evalLazyGetter
  cases hget : constCacheGet st slot with
  | mk res st1 =>
    have hwf1 : CacheWf st1 := by
      have := constCacheGet_preserves_wf st hwf slot
      rw [hget] at this
      exact this
    cases res with
    | some p => exact hwf1
    | none =>
      dsimp only
      have hwf2 := arrAlloc_preserves_wf st1 hwf1 elemRc elems
      exact constCachePut_preserves_wf _ hwf2 slot _

/-- After a cold miss on `slot`, `evalLazyGetter` populates `backing[slot]` with the newly
    allocated array whose payload is `elems` (and on immortal fast mode also populates
    `g_const_cache_imm[slot]` when `slot < S1_CONST_IMM_CAP`). -/
theorem evalLazyGetter_cold_populates (st : RuntimeState) (hwf : CacheWf st)
    (slot : ConstSlot) (elemRc : Bool) (elems : List Int)
    (hmiss : listGetOpt st.cache.backing slot = none) :
    let (p, st') := evalLazyGetter st slot elemRc elems
    listGetOpt st'.cache.backing slot = some p ∧
    (∀ idx, arrRead st' p idx = elems[idx]?) ∧
    (st.cache.slowFlags = 0 → st.cache.strictMode = false → elemRc = false →
      slot < S1_CONST_IMM_CAP → listGetOpt st'.cache.imm slot = some p) := by
  have hget : constCacheGet st slot = (none, st) := by
    rw [constCacheGet_eq_constCacheGetSlow st hwf slot]
    simp [constCacheGetSlow, hmiss]
  unfold evalLazyGetter
  rw [hget]
  dsimp only [arrAlloc]
  let p := st.heap.length
  let obj : HeapObj := { kind := .arrFlat elemRc, payload := elems, rc := .live 1, dups := 0, drops := 0 }
  let st2 : RuntimeState := { st with heap := st.heap ++ [obj] }
  have hp2 : st2.heap[p]? = some obj := by
    simp [st2, p]
  have halive : obj.rc.isAlive = true := by simp [obj, RcState.isAlive]
  change (let (p', st') := constCachePut st2 slot p
    listGetOpt st'.cache.backing slot = some p' ∧
    (∀ idx, arrRead st' p' idx = elems[idx]?) ∧
    (st.cache.slowFlags = 0 → st.cache.strictMode = false → elemRc = false →
      slot < S1_CONST_IMM_CAP → listGetOpt st'.cache.imm slot = some p'))
  unfold constCachePut
  simp only [st2, hmiss, hp2, halive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hcond : (st.cache.slowFlags == 0 && !st.cache.strictMode && isImmortalLeaf obj.rc obj.kind) = true
  · simp only [hcond, ↓reduceIte]
    refine ⟨listGetOpt_listSetGrow_eq _ _ _, ?_, ?_⟩
    · intro idx
      unfold arrRead
      rw [heapUpdate_getElem?_eq _ _ _ hp2]
      rfl
    · intro _ _ _ hlt
      simp only [hlt, ↓reduceIte, listGetOpt_listSetGrow_eq]
  · have hcondF : (st.cache.slowFlags == 0 && !st.cache.strictMode && isImmortalLeaf obj.rc obj.kind) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
    have hp3 : (rcDup st2 p).heap[p]? = some { obj with rc := .live 2, dups := 1 } := by
      unfold rcDup
      exact heapUpdate_getElem?_eq _ _ _ hp2
    refine ⟨listGetOpt_listSetGrow_eq _ _ _, ?_, ?_⟩
    · intro idx
      unfold arrRead
      rw [heapUpdate_getElem?_eq _ _ _ hp3]
      simp [obj, RcState.isAlive]
    · intro hsf hsm herc _
      exfalso
      apply hcond
      simp [hsf, hsm, obj, herc, isImmortalLeaf]

/-- Once `slot` is cached with `p` having payload `elems`, `evalLazyGetter` returns the
    exact same element `arrRead` as `evalDirectGetter` — AND when `imm[slot] = some p`,
    performs ZERO allocations and ZERO RC writes (`st' = st`)! -/
theorem evalLazyGetter_warm_equiv_direct (st : RuntimeState) (hwf : CacheWf st)
    (slot : ConstSlot) (elemRc : Bool) (elems : List Int) (p : Addr)
    (hback : listGetOpt st.cache.backing slot = some p)
    (hpay : ∃ obj, st.heap[p]? = some obj ∧ obj.payload = elems) :
    let (pL, stL) := evalLazyGetter st slot elemRc elems
    let (pD, stD) := evalDirectGetter st elemRc elems
    pL = p ∧
    (∀ idx, arrRead stL pL idx = arrRead stD pD idx) ∧
    (slot < S1_CONST_IMM_CAP → listGetOpt st.cache.imm slot = some p → stL = st) := by
  have hget : constCacheGet st slot = (some p, (constCacheGet st slot).2) := by
    rw [constCacheGet_eq_constCacheGetSlow st hwf slot]
    simp [constCacheGetSlow, hback]
  unfold evalLazyGetter
  rw [hget]
  dsimp only
  refine ⟨rfl, ?_, ?_⟩
  · intro idx
    have hwfL := constCacheGet_preserves_wf st hwf slot
    have ⟨hpayL, hbackL⟩ := constCacheGet_preserves_cached_slot_and_payload st hwf slot p hback slot
    have ⟨oL, hoL, halL⟩ := hwfL.backingValid slot p hbackL
    rcases hpay with ⟨o0, ho0, hpeq⟩
    rw [hoL, ho0] at hpayL
    simp only [Option.map_some, Option.some.injEq] at hpayL
    have hreadL : arrRead (constCacheGet st slot).2 p idx = elems[idx]? := by
      unfold arrRead
      rw [hoL]
      simp only [halL, ↓reduceIte, hpayL, hpeq]
    have hreadD : arrRead (evalDirectGetter st elemRc elems).2 (evalDirectGetter st elemRc elems).1 idx = elems[idx]? := by
      unfold evalDirectGetter arrAlloc arrRead
      simp [RcState.isAlive]
    rw [hreadL, hreadD]
  · intro hlt himm
    rw [constCacheGet_imm_hit_pure st slot p hlt himm]

/-! ============================================================================
    Part 5: Zero RC Corruption, Perceus Conservation & `s1_rc_atexit` Teardown
    ============================================================================ -/

/-- Apply an arbitrary sequence of `rcDup` (`true`) and `rcDrop` (`false`) operations to `p`. -/
def applyDupDropSeq (st : RuntimeState) (p : Addr) : List Bool → RuntimeState
  | [] => st
  | true :: rest => applyDupDropSeq (rcDup st p) p rest
  | false :: rest => applyDupDropSeq (rcDrop st p) p rest

/-- MASTER ZERO-RC-CORRUPTION THEOREM 1 (Immortal Zero-Drift Under Arbitrary Unbalanced Traces):
    For any immortal cached object `p` in non-strict mode (`strictMode = false`),
    ANY sequence `ops : List Bool` of `rcDup` and `rcDrop` operations — even wildly
    unbalanced (e.g., 1000 drops with 0 dups) — leaves the ENTIRE `RuntimeState`
    strictly unchanged (`applyDupDropSeq st p ops = st`): zero RC overflow, zero underflow,
    zero premature free, zero payload corruption! -/
theorem immortal_arbitrary_dup_drop_zero_drift (ops : List Bool) (st : RuntimeState) (p : Addr)
    {obj : HeapObj}
    (hstrict : st.cache.strictMode = false)
    (hp : st.heap[p]? = some obj)
    (himm : obj.rc = .immortal) :
    applyDupDropSeq st p ops = st := by
  induction ops with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | true =>
      dsimp only [applyDupDropSeq]
      rw [rcDup_immortal_noop st p hstrict hp himm]
      exact ih
    | false =>
      dsimp only [applyDupDropSeq]
      rw [rcDrop_immortal_noop st p hp himm]
      exact ih

/-- MASTER ZERO-RC-CORRUPTION THEOREM 2 (Non-Immortal Exact Perceus RC Conservation):
    For a non-immortal cached object `p` (`rc = .live n`, `n ≥ 1`), executing
    `constCacheGet st slot` followed by caller `rcDrop` restores `rc` to `.live n`
    identically, increments `dups` and `drops` by 1 each, preserves `netRc`,
    and preserves `CacheWf`. -/
theorem non_immortal_get_drop_exact_rc_balance (st : RuntimeState) (hwf : CacheWf st)
    (slot : ConstSlot) (p : Addr) (obj : HeapObj) (n : Nat)
    (hback : listGetOpt st.cache.backing slot = some p)
    (hp : st.heap[p]? = some obj)
    (hrc : obj.rc = .live n) :
    let (_, st1) := constCacheGet st slot
    let st2 := rcDrop st1 p
    CacheWf st2 ∧
    st2.heap[p]? = some { obj with rc := .live n, dups := obj.dups + 1, drops := obj.drops + 1 } ∧
    (st2.heap[p]?.map (·.netRc)) = some obj.netRc := by
  have hget : constCacheGet st slot = (some p, rcDup st p) := by
    rw [constCacheGet_eq_constCacheGetSlow st hwf slot]
    simp [constCacheGetSlow, hback]
  rw [hget]
  dsimp only
  have hwf1 := rcDup_preserves_wf st hwf p
  have htabs := rcDup_preserves_cache_tables st p
  have hp1 : (rcDup st p).heap[p]? = some { obj with rc := .live (n + 1), dups := obj.dups + 1 } := by
    unfold rcDup
    rw [heapUpdate_getElem?_eq _ _ _ hp]
    simp [hrc]
  have hprot : ∀ o m, (rcDup st p).heap[p]? = some o → o.rc = .live m →
      countSlotRef (rcDup st p).cache.backing p + 1 ≤ m := by
    intro o m ho hrcm
    rw [hp1] at ho; cases ho
    simp at hrcm; subst hrcm
    rw [htabs.1]
    have hle := hwf.backingRcBound p obj n hp hrc
    omega
  have hwf2 := rcDrop_protected_preserves_wf (rcDup st p) hwf1 p hprot
  have hp2 : (rcDrop (rcDup st p) p).heap[p]? =
      some { obj with rc := .live n, dups := obj.dups + 1, drops := obj.drops + 1 } := by
    unfold rcDrop
    exact heapUpdate_getElem?_eq _ _ _ hp1
  refine ⟨hwf2, hp2, ?_⟩
  rw [hp2]
  simp only [Option.map_some, Option.some.injEq, HeapObj.netRc]
  omega

/-- Repeated `k`-iteration `(constCacheGet, arrRead, rcDrop)` loop on slot `slot` at index `idx`,
    collecting all observed element reads. -/
def repeatedGetReadDrop (k : Nat) (st : RuntimeState) (slot : ConstSlot) (idx : Nat) :
    List (Option Int) × RuntimeState :=
  match k with
  | 0 => ([], st)
  | m + 1 =>
    match constCacheGet st slot with
    | (some p, st1) =>
      let v := arrRead st1 p idx
      let st2 := rcDrop st1 p
      let (vs, stFinal) := repeatedGetReadDrop m st2 slot idx
      (v :: vs, stFinal)
    | (none, st1) =>
      let (vs, stFinal) := repeatedGetReadDrop m st1 slot idx
      (none :: vs, stFinal)

/-- MASTER ZERO-RC-CORRUPTION THEOREM 3 (Repeated `k`-Read Immortal Conservation):
    For any immortal direct-indexed slot (`slot < S1_CONST_IMM_CAP`, `imm[slot] = some p`),
    `k` iterations of `(get, read, drop)` leave `st` **100% unchanged** (`st' = st`) and
    every single read returns `obj.payload[idx]?` (`List.replicate k obj.payload[idx]?`). -/
theorem repeated_get_read_drop_immortal_exact (k : Nat) (st : RuntimeState) (hwf : CacheWf st)
    (slot : ConstSlot) (idx : Nat) (p : Addr) (obj : HeapObj)
    (hlt : slot < S1_CONST_IMM_CAP)
    (himm : listGetOpt st.cache.imm slot = some p)
    (hp : st.heap[p]? = some obj) :
    repeatedGetReadDrop k st slot idx = (List.replicate k obj.payload[idx]?, st) := by
  have ⟨_, _, _, o0, ho0, hrc0, _⟩ := hwf.immCoherent slot p himm
  rw [hp] at ho0; cases ho0
  induction k with
  | zero => rfl
  | succ m ih =>
    unfold repeatedGetReadDrop
    rw [constCacheGet_imm_hit_pure st slot p hlt himm]
    dsimp only
    have hread : arrRead st p idx = obj.payload[idx]? := by
      unfold arrRead; rw [hp]; simp [hrc0, RcState.isAlive]
    rw [hread, rcDrop_immortal_noop st p hp hrc0, ih]
    rfl

/-- MASTER ZERO-RC-CORRUPTION THEOREM 4 (Repeated `k`-Read Non-Immortal Conservation):
    For any non-immortal cached slot (`backing[slot] = some p`, `rc = .live n`),
    `k` iterations of `(get, read, drop)` preserve `CacheWf`, preserve `rc = .live n`
    identically, advance `dups` and `drops` by `+k` each (preserving `netRc`), and
    return `List.replicate k obj.payload[idx]?`. -/
theorem repeated_get_read_drop_live_exact (k : Nat) (st : RuntimeState) (hwf : CacheWf st)
    (slot : ConstSlot) (idx : Nat) (p : Addr) (obj : HeapObj) (n : Nat)
    (hback : listGetOpt st.cache.backing slot = some p)
    (hp : st.heap[p]? = some obj)
    (hrc : obj.rc = .live n) :
    let (vs, st') := repeatedGetReadDrop k st slot idx
    vs = List.replicate k obj.payload[idx]? ∧
    CacheWf st' ∧
    st'.heap[p]? = some { obj with rc := .live n, dups := obj.dups + k, drops := obj.drops + k } := by
  induction k generalizing st obj with
  | zero =>
    have hobj : { obj with rc := .live n, dups := obj.dups + 0, drops := obj.drops + 0 } = obj := by
      cases obj; simp at hrc; subst hrc; rfl
    exact ⟨rfl, hwf, by rw [hobj]; exact hp⟩
  | succ m ih =>
    have hget : constCacheGet st slot = (some p, rcDup st p) := by
      rw [constCacheGet_eq_constCacheGetSlow st hwf slot]
      simp [constCacheGetSlow, hback]
    have hbal := non_immortal_get_drop_exact_rc_balance st hwf slot p obj n hback hp hrc
    rw [hget] at hbal
    rcases hbal with ⟨hwf2, hp2, _⟩
    have hback2 : listGetOpt (rcDrop (rcDup st p) p).cache.backing slot = some p := by
      rw [rcDrop_preserves_cache, (rcDup_preserves_cache_tables st p).1]
      exact hback
    have hread1 : arrRead (rcDup st p) p idx = obj.payload[idx]? := by
      unfold arrRead rcDup
      rw [heapUpdate_getElem?_eq _ _ _ hp]
      simp [hrc, RcState.isAlive]
    unfold repeatedGetReadDrop
    rw [hget]
    dsimp only
    rw [hread1]
    have hrec := ih (rcDrop (rcDup st p) p) hwf2
      { obj with rc := .live n, dups := obj.dups + 1, drops := obj.drops + 1 }
      hback2 hp2 rfl
    rcases hrec with ⟨hvs, hwfEnd, hpEnd⟩
    rw [hvs]
    refine ⟨rfl, hwfEnd, ?_⟩
    rw [hpEnd]
    dsimp only
    congr 2 <;> omega

/-! ### Deterministic `s1_rc_atexit` Teardown & Zero Double-Free Conservation -/

/-- Phase 2 of `s1_rc_atexit` (`rt_shim.c` lines 505-515): drop each non-null `g_const_cache[i]`. -/
def drainBacking (st : RuntimeState) : List (Option Addr) → RuntimeState
  | [] => st
  | none :: rest => drainBacking st rest
  | some p :: rest => drainBacking (rcDrop st p) rest

/-- Phase 3 of `s1_rc_atexit` (`rt_shim.c` lines 537-549): for each `p ∈ g_const_immortal`,
    reset `rc := .live 1` and call `s1_rc_drop(p)` (transitioning `.immortal → .live 1 → .live 0`). -/
def drainImmortalLog (st : RuntimeState) : List Addr → RuntimeState
  | [] => st
  | p :: rest =>
    let h1 := heapUpdate st.heap p fun o => { o with rc := .live 1 }
    let st1 := { st with heap := h1 }
    let st2 := rcDrop st1 p
    drainImmortalLog st2 rest

/-- Complete `s1_rc_atexit` constant-cache teardown:
    1. Clear `g_const_cache_imm`.
    2. Drain `g_const_cache` (no-op on immortal entries, decrements non-immortal entries).
    3. Drain `g_const_immortal` (resets each unique immortal entry to `.live 1` and drops it to `.live 0`).
    4. Reset cache tables to empty. -/
def atexitTeardown (st : RuntimeState) : RuntimeState :=
  let st1 : RuntimeState := { st with cache := { st.cache with imm := [] } }
  let st2 := drainBacking st1 st.cache.backing
  let st3 := drainImmortalLog st2 st.cache.immortalLog
  { st3 with cache := { st3.cache with backing := [], imm := [], immortalLog := [] } }

/-- `drainBacking` never modifies any immortal object (`rc = .immortal`). -/
theorem drainBacking_preserves_immortal (xs : List (Option Addr)) (st : RuntimeState)
    (p : Addr) {obj : HeapObj}
    (hp : st.heap[p]? = some obj) (himm : obj.rc = .immortal) :
    (drainBacking st xs).heap[p]? = some obj := by
  induction xs generalizing st with
  | nil => exact hp
  | cons x rest ih =>
    cases x with
    | none => exact ih st hp
    | some q =>
      dsimp only [drainBacking]
      apply ih (rcDrop st q)
      by_cases hqp : p = q
      · subst hqp
        rw [rcDrop_immortal_noop st p hp himm]
        exact hp
      · unfold rcDrop
        rw [heapUpdate_getElem?_ne _ _ hqp]
        exact hp

/-- `drainImmortalLog` does not touch any address `q ∉ xs`. -/
theorem drainImmortalLog_preserves_not_mem (xs : List Addr) (st : RuntimeState) (q : Addr)
    (hnot : q ∉ xs) :
    (drainImmortalLog st xs).heap[q]? = st.heap[q]? := by
  induction xs generalizing st with
  | nil => rfl
  | cons p rest ih =>
    have hne : q ≠ p := fun heq => hnot (by simp [heq])
    have hnotRest : q ∉ rest := fun hmem => hnot (List.mem_cons_of_mem p hmem)
    dsimp only [drainImmortalLog]
    rw [ih _ hnotRest]
    unfold rcDrop
    rw [heapUpdate_getElem?_ne _ _ hne, heapUpdate_getElem?_ne _ _ hne]

/-- MASTER TEARDOWN THEOREM (`atexit_drainImmortalLog_zero_double_free`):
    Given `NoDup xs` where every `p ∈ xs` is currently immortal, `drainImmortalLog st xs`
    transitions EVERY `p ∈ xs` to `rc = .live 0` (cleanly freed) with `drops` incremented
    by **EXACTLY 1** (proving zero double-free and zero leaked immortal constants!). -/
theorem drainImmortalLog_zero_double_free (xs : List Addr) (st : RuntimeState)
    (hnd : NoDup xs)
    (hall : ∀ p, p ∈ xs → ∃ obj, st.heap[p]? = some obj ∧ obj.rc = .immortal) :
    ∀ p obj, p ∈ xs → st.heap[p]? = some obj →
      (drainImmortalLog st xs).heap[p]? = some { obj with rc := .live 0, drops := obj.drops + 1 } := by
  induction xs generalizing st with
  | nil =>
    intro p obj hmem; simp at hmem
  | cons hd rest ih =>
    have ⟨hnotInRest, hndRest⟩ := hnd
    intro p obj hmem hp
    dsimp only [drainImmortalLog]
    let st1 : RuntimeState := { st with heap := heapUpdate st.heap hd fun o => { o with rc := .live 1 } }
    let st2 := rcDrop st1 hd
    change (drainImmortalLog st2 rest).heap[p]? =
      some { obj with rc := .live 0, drops := obj.drops + 1 }
    have hhd : ∃ o0, st.heap[hd]? = some o0 ∧ o0.rc = .immortal := hall hd (by simp)
    rcases hhd with ⟨o0, ho0, _⟩
    have hst2_hd : st2.heap[hd]? = some { o0 with rc := .live 0, drops := o0.drops + 1 } := by
      have h1 : st1.heap[hd]? = some { o0 with rc := .live 1 } := heapUpdate_getElem?_eq _ _ _ ho0
      unfold st2 rcDrop
      exact heapUpdate_getElem?_eq _ _ _ h1
    have hst2_ne : ∀ q, q ≠ hd → st2.heap[q]? = st.heap[q]? := by
      intro q hne
      unfold st2 rcDrop st1
      rw [heapUpdate_getElem?_ne _ _ hne, heapUpdate_getElem?_ne _ _ hne]
    rcases List.mem_cons.mp hmem with rfl | hmemRest
    · -- `p = hd`: because `hd ∉ rest`, `rest` never touches `hd` again (ZERO double-free!)
      rw [hp] at ho0; cases ho0
      rw [drainImmortalLog_preserves_not_mem rest st2 p hnotInRest]
      exact hst2_hd
    · -- `p ∈ rest`: `p ≠ hd`, so `st2` leaves `p` intact and IH applies cleanly
      have hne : p ≠ hd := fun heq => hnotInRest (heq ▸ hmemRest)
      have hallRest : ∀ q, q ∈ rest → ∃ o, st2.heap[q]? = some o ∧ o.rc = .immortal := by
        intro q hq
        have hqne : q ≠ hd := fun heq => hnotInRest (heq ▸ hq)
        have ⟨o, ho, hrc⟩ := hall q (List.mem_cons_of_mem hd hq)
        exact ⟨o, by rw [hst2_ne q hqne]; exact ho, hrc⟩
      exact ih st2 hndRest hallRest p obj hmemRest (by rw [hst2_ne p hne]; exact hp)

/-- Complete `atexitTeardown` Soundness Theorem:
    Under `CacheWf st`, `atexitTeardown st` empties all cache tables (`backing = []`, `imm = []`,
    `immortalLog = []`) and frees every promoted immortal object with **exact single drop**
    (`rc = .live 0`, `drops' = drops + 1`, zero double-free, zero leaks). -/
theorem atexit_teardown_sound (st : RuntimeState) (hwf : CacheWf st) :
    let stEnd := atexitTeardown st
    stEnd.cache.backing = [] ∧
    stEnd.cache.imm = [] ∧
    stEnd.cache.immortalLog = [] ∧
    (∀ p obj, p ∈ st.cache.immortalLog → st.heap[p]? = some obj →
      stEnd.heap[p]? = some { obj with rc := .live 0, drops := obj.drops + 1 }) := by
  unfold atexitTeardown
  dsimp only
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro p obj hmem hp
  let st1 : RuntimeState := { st with cache := { st.cache with imm := [] } }
  let st2 := drainBacking st1 st.cache.backing
  change (drainImmortalLog st2 st.cache.immortalLog).heap[p]? =
    some { obj with rc := .live 0, drops := obj.drops + 1 }
  have hall2 : ∀ q, q ∈ st.cache.immortalLog → ∃ o, st2.heap[q]? = some o ∧ o.rc = .immortal := by
    intro q hq
    have ⟨o, ho, hrc⟩ := hwf.immortalLogValid q hq
    exact ⟨o, drainBacking_preserves_immortal st.cache.backing st1 q ho hrc, hrc⟩
  have hp2 : st2.heap[p]? = some obj := by
    have ⟨o, ho, hrc⟩ := hwf.immortalLogValid p hmem
    rw [hp] at ho; cases ho
    exact drainBacking_preserves_immortal st.cache.backing st1 p hp hrc
  exact drainImmortalLog_zero_double_free st.cache.immortalLog st2 hwf.immortalLogNoDup hall2 p obj hmem hp2

/-! ============================================================================
    Part 6: Executable Decidable Negative-Control Counterexamples (`¬ ...`, `by decide`)
    ============================================================================ -/

/-- Broken COW-elided `arrSet` that omits the `rc == .live 1` uniqueness check and mutates
    in place unconditionally (used in Negative Control 1). -/
def brokenArrSetNoCow (st : RuntimeState) (p : Addr) (idx : Nat) (v : Int) : RuntimeState :=
  { st with heap := heapUpdate st.heap p fun o => { o with payload := o.payload.set idx v } }

/-- Negative Control 1: Bypassing the `rc == .live 1` COW check on an immortal cached
    constant array corrupts the cached array in place, violating referential transparency
    for subsequent `s1_const_cache_get(0)` callers (`999 ≠ 10`)! -/
theorem neg_ctrl_immortal_cow_bypass_corrupts_cache :
    ¬ ((let (p, st1) := arrAlloc (RuntimeState.init) false [10, 20, 30]
        let (_, st2) := constCachePut st1 0 p
        let stBroken := brokenArrSetNoCow st2 p 0 999
        let (res, st3) := constCacheGet stBroken 0
        match res with
        | some q => arrRead st3 q 0 == some 10
        | none => false) = true) := by
  decide

/-- Negative Control 2: Placing a NON-immortal (`rc = .live 1`) object into
    `g_const_cache_imm` skips `s1_rc_dup` on hit; a single caller `rcDrop` frees the
    cached object (`rc = .live 0`), causing Use-After-Free (`arrRead = none`) on the
    next `s1_const_cache_get(0)`! -/
theorem neg_ctrl_non_immortal_in_imm_table_uaf :
    ¬ ((let (p, st1) := arrAlloc (RuntimeState.init) true [100, 200]
        let stBroken : RuntimeState :=
          { st1 with cache := { st1.cache with backing := [some p], imm := [some p] } }
        let (res1, st2) := constCacheGet stBroken 0
        let st3 := match res1 with | some q => rcDrop st2 q | none => st2
        let (res2, st4) := constCacheGet st3 0
        match res2 with
        | some q => arrRead st4 q 0 == some 100
        | none => false) = true) := by
  decide

/-- Negative Control 3: An array with RC-managed elements (`elemRc = true`, e.g. `[Utf8String]`)
    MUST NOT be promoted to `.immortal` by `s1_const_is_immortal_leaf` / `constCachePut`
    (its `g_const_cache_imm` slot stays `none` and `rc` stays `.live 2`). -/
theorem neg_ctrl_rc_elem_array_rejected_from_immortal :
    ¬ ((let (p, st1) := arrAlloc (RuntimeState.init) true [1, 2, 3]
        let (_, st2) := constCachePut st1 0 p
        (listGetOpt st2.cache.imm 0 == some p) ||
        (match st2.heap[p]? with
         | some o => o.rc == .immortal
         | none => false)) = true) := by
  decide

/-- Negative Control 4: Populating `g_const_cache_imm` when `strictMode = true` breaks
    exact parity between `constCacheGet` (which skips `strictAuditLog`) and
    `constCacheGetSlow` (which records `p` in `strictAuditLog`). -/
theorem neg_ctrl_strict_mode_imm_fastpath_breaks_audit_parity :
    ¬ (let (p, st1) := arrAlloc (RuntimeState.init true 1) false [7, 8]
       let hImm := heapUpdate st1.heap p fun o => { o with rc := .immortal }
       let stBroken : RuntimeState := {
         heap := hImm
         cache := { st1.cache with backing := [some p], imm := [some p], immortalLog := [p] }
       }
       constCacheGet stBroken 0 = constCacheGetSlow stBroken 0) := by
  decide

/-- Broken `constCachePut` without the write-once guard (`if (g_const_cache[s] == 0)`). -/
def brokenConstCachePutOverwrite (st : RuntimeState) (slot : ConstSlot) (p : Addr) : RuntimeState :=
  { st with cache := { st.cache with backing := listSetGrow st.cache.backing slot (some p) } }

/-- Negative Control 5: Dropping the write-once guard in `s1_const_cache_put` allows a second
    put on slot `0` to overwrite `[10, 20]` with `[99, 88]`, breaking referential transparency! -/
theorem neg_ctrl_overwrite_slot_breaks_ref_transparency :
    ¬ ((let (p1, st1) := arrAlloc (RuntimeState.init) false [10, 20]
        let (_, st2) := constCachePut st1 0 p1
        let (p2, st3) := arrAlloc st2 false [99, 88]
        let stBroken := brokenConstCachePutOverwrite st3 0 p2
        let (res, st4) := constCacheGetSlow stBroken 0
        match res with
        | some q => arrRead st4 q 0 == some 10
        | none => false) = true) := by
  decide

/-- Negative Control 6: Allowing duplicate addresses in `g_const_immortal` (`[0, 0]`)
    causes a DOUBLE-FREE (`drops = 2` instead of `1`) during `s1_rc_atexit` teardown! -/
theorem neg_ctrl_duplicate_immortal_log_double_free :
    ¬ ((let (p, st1) := arrAlloc (RuntimeState.init) false [42]
        let (_, st2) := constCachePut st1 0 p
        let stBroken : RuntimeState :=
          { st2 with cache := { st2.cache with immortalLog := [p, p] } }
        let stEnd := atexitTeardown stBroken
        match stEnd.heap[p]? with
        | some o => o.drops == 1
        | none => false) = true) := by
  decide

/-- Negative Control 7: Omitting `s1_rc_dup(val)` when caching a non-immortal object in
    `s1_const_cache_put` leaves `rc = .live 1`; when the caller drops its reference,
    the cached object is freed (`rc = .live 0`) and `backing[0]` becomes a dangling pointer! -/
theorem neg_ctrl_missing_dup_on_non_immortal_put_uaf :
    ¬ ((let (p, st1) := arrAlloc (RuntimeState.init) true [5, 6, 7]
        let stBroken : RuntimeState :=
          { st1 with cache := { st1.cache with backing := [some p] } }
        let stAfterCallerDrop := rcDrop stBroken p
        match stAfterCallerDrop.heap[p]? with
        | some o => o.rc.isAlive
        | none => false) = true) := by
  decide

/-! ============================================================================
    Part 7: Executable Kernel-Checked Positive Witnesses (`by decide`)
    ============================================================================ -/

/-- Positive Witness 1 (Mirrors `test_const_cache_and_immortal_cow` in
    `rt_shim_fastpath_pmu_tests.zed`):
    Immortal flat int array `[10, 20, 30, 40, 50, 60, 70, 80]` cached at slot `0`:
    - Promoted to `.immortal` and installed in `g_const_cache_imm[0]`.
    - O(1) `constCacheGet` hits perform 0 RC writes (`dups = 0, drops = 0`).
    - `arrSetCow` (`idx 0 := 999`) and `arrPushCow` (`90`) allocate fresh clones
      without mutating the cached constant array (`[10, ..., 80]` intact!). -/
theorem witness_immortal_flat_arr_fastpath_and_cow :
    let initArr := [10, 20, 30, 40, 50, 60, 70, 80]
    let (p, st1) := arrAlloc (RuntimeState.init) false initArr
    let (_, st2) := constCachePut st1 0 p
    let (r1, st3) := constCacheGet st2 0
    let (r2, st4) := constCacheGet st3 0
    let (m1, st5) := arrSetCow st4 p 0 999
    let (m2, st6) := arrPushCow st5 p 90
    (r1 == some p && r2 == some p && st3 == st2 && st4 == st2 &&
     listGetOpt st6.cache.imm 0 == some p &&
     arrRead st6 p 0 == some 10 && arrLen st6 p == some 8 &&
     (match m1 with | some q1 => arrRead st6 q1 0 == some 999 && arrRead st6 q1 7 == some 80 | none => false) &&
     (match m2 with | some q2 => arrLen st6 q2 == some 9 && arrRead st6 q2 8 == some 90 | none => false) &&
     (match st6.heap[p]? with
      | some o => o.rc == .immortal && o.dups == 0 && o.drops == 0
      | none => false)) = true := by
  decide

/-- Positive Witness 2 (Non-Immortal RC-Element Array Exact Perceus Balance):
    `CONST_RC_STRS` (`elemRc = true`) is cached in `g_const_cache[1]` (NOT `g_const_cache_imm`),
    bumps `rc` from `.live 1` to `.live 2`, and 3 cycles of `(constCacheGet, arrRead, rcDrop)`
    return `[some 20, some 20, some 20]` with exact `rc = .live 2`, `dups = 4`, `drops = 3`,
    and `netRc = 1` (the cache's single owned reference). -/
theorem witness_non_immortal_rc_arr_get_drop_balance :
    let (p, st1) := arrAlloc (RuntimeState.init) true [10, 20, 30, 40]
    let (_, st2) := constCachePut st1 1 p
    let (vs, st3) := repeatedGetReadDrop 3 st2 1 1
    let (m1, st4) := arrSetCow st3 p 1 777
    (listGetOpt st2.cache.imm 1 == none &&
     listGetOpt st2.cache.backing 1 == some p &&
     vs == [some 20, some 20, some 20] &&
     arrRead st4 p 1 == some 20 &&
     (match m1 with | some q => arrRead st4 q 1 == some 777 | none => false) &&
     (match st3.heap[p]? with
      | some o => o.rc == .live 2 && o.dups == 4 && o.drops == 3 && o.netRc == 1
      | none => false)) = true := by
  decide

/-- Positive Witness 3 (High Slot `slot = 300 ≥ S1_CONST_IMM_CAP = 256` Slow-Path Parity):
    A constant array cached at slot `300` is promoted to `.immortal` in `g_const_cache[300]`
    (without touching `g_const_cache_imm`), and `constCacheGet st 300 == constCacheGetSlow st 300`
    returns `(some p, st)` with 0 RC writes! -/
theorem witness_high_slot_ge_256_slowpath_parity (slot : ConstSlot)
    (hge : S1_CONST_IMM_CAP ≤ slot) :
    let (p, st1) := arrAlloc (RuntimeState.init) false [5, 10, 15]
    let (_, st2) := constCachePut st1 slot p
    constCacheGet st2 slot = constCacheGetSlow st2 slot ∧
    constCacheGet st2 slot = (some p, st2) ∧
    listGetOpt st2.cache.imm slot = none ∧
    listGetOpt st2.cache.backing slot = some p ∧
    st2.cache.imm.length ≤ S1_CONST_IMM_CAP ∧
    arrRead st2 p 2 = some 15 := by
  have hwf0 : CacheWf (RuntimeState.init) := cacheWf_init false 0
  have hwf1 : CacheWf (arrAlloc (RuntimeState.init) false [5, 10, 15]).2 :=
    arrAlloc_preserves_wf _ hwf0 false [5, 10, 15]
  have hwf2 : CacheWf (constCachePut (arrAlloc (RuntimeState.init) false [5, 10, 15]).2 slot
      (arrAlloc (RuntimeState.init) false [5, 10, 15]).1).2 :=
    constCachePut_preserves_wf _ hwf1 slot _
  have hnotLt : ¬ slot < S1_CONST_IMM_CAP := Nat.not_lt.mpr hge
  have hback : listGetOpt (constCachePut (arrAlloc (RuntimeState.init) false [5, 10, 15]).2 slot
      (arrAlloc (RuntimeState.init) false [5, 10, 15]).1).2.cache.backing slot = some 0 := by
    simp only [arrAlloc, RuntimeState.init, constCachePut, listGetOpt_nil, List.length_nil,
               List.nil_append, List.getElem?_cons_zero, RcState.isAlive, isImmortalLeaf,
               Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.not_false,
               Bool.and_self]
    exact listGetOpt_listSetGrow_eq [] slot (some 0)
  have himmNone : listGetOpt (constCachePut (arrAlloc (RuntimeState.init) false [5, 10, 15]).2 slot
      (arrAlloc (RuntimeState.init) false [5, 10, 15]).1).2.cache.imm slot = none := by
    simp [arrAlloc, RuntimeState.init, constCachePut, listGetOpt, isImmortalLeaf, RcState.isAlive,
          hnotLt]
  have hread : arrRead (constCachePut (arrAlloc (RuntimeState.init) false [5, 10, 15]).2 slot
      (arrAlloc (RuntimeState.init) false [5, 10, 15]).1).2 0 2 = some 15 := by
    simp [arrAlloc, RuntimeState.init, constCachePut, listGetOpt, isImmortalLeaf, RcState.isAlive,
          arrRead, heapUpdate]
  have hhp : (constCachePut (arrAlloc (RuntimeState.init) false [5, 10, 15]).2 slot
      (arrAlloc (RuntimeState.init) false [5, 10, 15]).1).2.heap[0]? =
      some { kind := .arrFlat false, payload := [5, 10, 15], rc := .immortal, dups := 0, drops := 0 } := by
    simp [arrAlloc, RuntimeState.init, constCachePut, listGetOpt, isImmortalLeaf, RcState.isAlive,
          heapUpdate]
  have hstrict : (constCachePut (arrAlloc (RuntimeState.init) false [5, 10, 15]).2 slot
      (arrAlloc (RuntimeState.init) false [5, 10, 15]).1).2.cache.strictMode = false := by
    simp [arrAlloc, RuntimeState.init, constCachePut, listGetOpt, isImmortalLeaf, RcState.isAlive]
  dsimp only
  refine ⟨constCacheGet_eq_constCacheGetSlow _ hwf2 slot, ?_, himmNone, hback, hwf2.immLenBound, hread⟩
  rw [constCacheGet_eq_constCacheGetSlow _ hwf2 slot]
  unfold constCacheGetSlow
  rw [hback]
  simp only [rcDup_immortal_noop _ 0 hstrict hhp rfl]
  rfl

/-- Positive Witness 4 (Full Lifecycle + `s1_rc_atexit` Deterministic Teardown):
    Caches both an immortal flat array (slot 0) and a non-immortal RC array (slot 1),
    performs shared reads and COW updates, drops the caller's handle to slot 1, and runs
    `atexitTeardown`: both cached objects end at `rc = .live 0` (zero leaks, zero double-free)
    and all cache tables are empty. -/
theorem witness_full_lifecycle_and_atexit_teardown :
    let (pImm, st1) := arrAlloc (RuntimeState.init) false [1, 2, 3]
    let (_, st2) := constCachePut st1 0 pImm
    let (pRc, st3) := arrAlloc st2 true [4, 5]
    let (_, st4) := constCachePut st3 1 pRc
    let st5 := rcDrop st4 pRc
    let (_, st6) := repeatedGetReadDrop 4 st5 0 2
    let (_, st7) := repeatedGetReadDrop 2 st6 1 0
    let stEnd := atexitTeardown st7
    (stEnd.cache.backing == [] &&
     stEnd.cache.imm == [] &&
     stEnd.cache.immortalLog == [] &&
     (match stEnd.heap[pImm]? with
      | some o => o.rc == .live 0 && o.drops == 1
      | none => false) &&
     (match stEnd.heap[pRc]? with
      | some o => o.rc == .live 0 && o.dups == 3 && o.drops == 4
      | none => false)) = true := by
  decide

end ZedVerify.ConstCacheDirectIdxSound
