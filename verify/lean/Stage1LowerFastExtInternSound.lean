/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Stage 1 Lowering O(1) Map-Indexed Extern / `.rodata` / Slot Interning vs. Linear Scan:
  Determinism, Index & Offset Preservation, Byte-for-Byte `.rodata` Parity, and Zero-Collision Soundness

  Mirrors:
    - `zed/selfhost/stage1_driver/lower_fast_ext_intern.zed`
      (`FastInternTable`, `fast_intern_table_intern`, `fast_ext_intern_parts`,
       `fast_rodata_insert_decoded`, `fast_rodata_intern_parts`,
       `fast_build_slot_index`, `fast_linear_slot_lookup`, `fast_slot_index_lookup`)
    - `zed/selfhost/stage1_driver/lower_frames.zed` (`ExtPool`, `ext_pool_intern`, `LowerSt`)
    - `zed/selfhost/stage1_driver/rodata.zed` (`RodataPool`, `rodata_intern_str`)
    - `zed/selfhost/stage1_driver/tests/perf_stage1_lower_fast_intern_rtg_tests.zed`
      (differential linear-scan reference `lin_ext_intern`, `lin_rodata_intern`, negative controls)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Stage1LowerFastExtInternSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    1. **Byte-Exact Key & Map Semantics**:
       - `Bytes := List UInt8` preserving arbitrary UTF-8 bytes and embedded NUL (`0x00`) bytes
         with zero C-string truncation.
       - Pure `KeyMap` with exact key equality and algebraic lookup/update laws.

    2. **Generic `FastInternTable` vs. Reference Linear Scan**:
       - Exact bijection invariant `FastInternWF` tying `byName` lookups to first-seen
         `linFindIdx` positions and `names.Nodup`.
       - Single-step and arbitrary-trace equivalence (`fastInternTrace_parity`), idempotence
         on cache hits, monotonic prefix preservation, determinism, and zero-collision injectivity.

    3. **External Symbol Pool (`ExtPool`) Global Indexing**:
       - `global_sym_idx = fn_count + local_idx` parity with linear scan across arbitrary call
         streams, strict disjointness from defined function indices `[0, fn_count)`, and
         injectivity across distinct external symbol names.

    4. **`.rodata` String Pool (`RodataPool`) Byte-Exact Parity & Alignment**:
       - Exact 8-byte-aligned immortal `S1RcHdr` (`rc = UINT64_MAX`, `meta = 0`) + `S1Str`
         (`[u64 byte_len, payload..., 0, pad8]`) layout.
       - Proofs of 8-byte alignment of returned offsets and pool length, prefix immutability,
         exact byte-payload recoverability (including embedded NULs), strict offset monotonicity,
         zero offset collision, and byte-for-byte `.rodata` trace parity against linear scan.

    5. **`O(1)` Slot Index (`fast_build_slot_index` / `fast_slot_index_lookup`)**:
       - Exact first-hit equivalence with `linFindIdx` even in the presence of duplicate slot names,
         including the empty-map fallback path.

    6. **Stage 1 Driver Lowering IR Parity & Determinism**:
       - Full lowering trace bisimulation proving that `O(1)` map-indexed lowering emits
         instruction-for-instruction, symbol-for-symbol, and byte-for-byte identical Low-ZIR IR
         (preserving `@cryptosafe` metadata and `IR_WIPE` instructions) compared to linear-scan
         lowering.

    7. **Constructive Negative-Control Refutation Theorems**:
       - Four concrete counterexamples refuting (a) NUL-truncating string interning on `"a\0b"` vs
         `"a\0c"`, (b) hash-only interning on polynomial-31 colliding keys `"Aa"` vs `"BB"`,
         (c) last-write-wins slot indexing on duplicate names `["x", "x"]`, and (d) missing
         `fn_count` offset causing external symbols to collide with defined functions.
-/

namespace ZedVerify.Stage1LowerFastExtInternSound

-- ============================================================================
-- Section 1: Byte-Exact Keys & Association-List Map Model
-- ============================================================================

/-- Exact UTF-8 byte sequence (preserving embedded NUL `0x00` bytes). -/
abbrev Bytes := List UInt8

/-- Pure functional key-value map keyed by exact byte sequences. -/
abbrev KeyMap (V : Type) := List (Bytes × V)

/-- Empty map. -/
def mapEmpty {V : Type} : KeyMap V := []

/-- `O(1)`-modeled exact-key lookup returning the most recent binding for `k`. -/
def mapGet {V : Type} : KeyMap V → Bytes → Option V
  | [], _ => none
  | (k', v) :: rest, k => if k == k' then some v else mapGet rest k

/-- Exact-key update inserting `(k, v)`. -/
def mapSet {V : Type} (m : KeyMap V) (k : Bytes) (v : V) : KeyMap V :=
  (k, v) :: m

/-- Membership predicate matching `Map.contains`. -/
def mapContains {V : Type} (m : KeyMap V) (k : Bytes) : Bool :=
  (mapGet m k).isSome

@[simp]
theorem mapGet_empty {V : Type} (k : Bytes) :
    mapGet (mapEmpty : KeyMap V) k = none := rfl

@[simp]
theorem mapGet_set_same {V : Type} (m : KeyMap V) (k : Bytes) (v : V) :
    mapGet (mapSet m k v) k = some v := by
  simp [mapSet, mapGet]

theorem mapGet_set_ne {V : Type} (m : KeyMap V) (k₁ k₂ : Bytes) (v : V) (hne : k₂ ≠ k₁) :
    mapGet (mapSet m k₁ v) k₂ = mapGet m k₂ := by
  simp [mapSet, mapGet, hne]

theorem mapContains_eq_true_iff {V : Type} (m : KeyMap V) (k : Bytes) :
    mapContains m k = true ↔ (mapGet m k).isSome = true := Iff.rfl

theorem mapContains_eq_false_iff {V : Type} (m : KeyMap V) (k : Bytes) :
    mapContains m k = false ↔ mapGet m k = none := by
  unfold mapContains
  cases h : mapGet m k <;> simp

-- ============================================================================
-- Section 2: Reference Linear-Scan Lookup (`fast_linear_slot_lookup`)
-- ============================================================================

/-- Reference linear-scan first-hit index lookup in `names` (mirrors `fast_linear_slot_lookup`). -/
def linFindIdx : List Bytes → Bytes → Option Nat
  | [], _ => none
  | x :: xs, k =>
    if k == x then some 0
    else (linFindIdx xs k).map (· + 1)

theorem linFindIdx_lt_length :
    ∀ (names : List Bytes) (k : Bytes) (i : Nat),
      linFindIdx names k = some i → i < names.length
  | [], _, _, h => by simp [linFindIdx] at h
  | x :: xs, k, i, h => by
    unfold linFindIdx at h
    by_cases hkx : k == x
    · simp [hkx] at h
      subst h
      simp
    · simp [hkx] at h
      rcases h with ⟨j, hj, rfl⟩
      exact Nat.succ_lt_succ (linFindIdx_lt_length xs k j hj)

theorem linFindIdx_getElem?_eq :
    ∀ (names : List Bytes) (k : Bytes) (i : Nat),
      linFindIdx names k = some i → names[i]? = some k
  | [], _, _, h => by simp [linFindIdx] at h
  | x :: xs, k, i, h => by
    unfold linFindIdx at h
    by_cases hkx : k == x
    · simp [hkx] at h
      subst h
      have hkeq : k = x := beq_iff_eq.mp hkx
      simp [hkeq]
    · simp [hkx] at h
      rcases h with ⟨j, hj, rfl⟩
      simpa using linFindIdx_getElem?_eq xs k j hj

theorem linFindIdx_minimal :
    ∀ (names : List Bytes) (k : Bytes) (i j : Nat),
      linFindIdx names k = some i → j < i → names[j]? ≠ some k
  | [], _, _, _, h, _ => by simp [linFindIdx] at h
  | x :: xs, k, i, j, h, hlt => by
    unfold linFindIdx at h
    by_cases hkx : k == x
    · simp [hkx] at h
      subst h
      omega
    · simp [hkx] at h
      rcases h with ⟨i', hi', rfl⟩
      cases j with
      | zero =>
        intro hEq
        simp at hEq
        exact hkx (beq_iff_eq.mpr hEq.symm)
      | succ j' =>
        have hlt' : j' < i' := Nat.lt_of_succ_lt_succ hlt
        simpa using linFindIdx_minimal xs k i' j' hi' hlt'

theorem linFindIdx_none_of_not_mem :
    ∀ (names : List Bytes) (k : Bytes), k ∉ names → linFindIdx names k = none
  | [], _, _ => rfl
  | x :: xs, k, hnot => by
    have hne : k ≠ x := fun heq => hnot (by simp [heq])
    have hnot' : k ∉ xs := fun hmem => hnot (by simp [hmem])
    have hbeq : (k == x) = false := beq_false_of_ne hne
    simp [linFindIdx, hbeq, linFindIdx_none_of_not_mem xs k hnot']

theorem linFindIdx_none_iff :
    ∀ (names : List Bytes) (k : Bytes), linFindIdx names k = none ↔ k ∉ names
  | [], k => by simp [linFindIdx]
  | x :: xs, k => by
    unfold linFindIdx
    by_cases hkx : k = x
    · subst hkx
      simp
    · have hbeq : (k == x) = false := beq_false_of_ne hkx
      simp [hbeq, hkx, linFindIdx_none_iff xs k]

theorem linFindIdx_append_some :
    ∀ (names : List Bytes) (x k : Bytes) (i : Nat),
      linFindIdx names k = some i → linFindIdx (names ++ [x]) k = some i
  | [], _, _, _, h => by simp [linFindIdx] at h
  | y :: ys, x, k, i, h => by
    unfold linFindIdx at h ⊢
    by_cases hky : k == y
    · simp [hky] at h ⊢
      exact h
    · simp [hky] at h ⊢
      rcases h with ⟨j, hj, rfl⟩
      exact ⟨j, linFindIdx_append_some ys x k j hj, rfl⟩

theorem linFindIdx_append_none_same :
    ∀ (names : List Bytes) (k : Bytes),
      linFindIdx names k = none → linFindIdx (names ++ [k]) k = some names.length
  | [], k, _ => by simp [linFindIdx]
  | y :: ys, k, h => by
    unfold linFindIdx at h ⊢
    by_cases hky : k == y
    · simp [hky] at h
    · simp [hky] at h ⊢
      exact linFindIdx_append_none_same ys k h

theorem linFindIdx_append_none_ne :
    ∀ (names : List Bytes) (x k : Bytes),
      linFindIdx names k = none → k ≠ x → linFindIdx (names ++ [x]) k = none
  | [], x, k, _, hne => by
    have hbeq : (k == x) = false := beq_false_of_ne hne
    simp [linFindIdx, hbeq]
  | y :: ys, x, k, h, hne => by
    unfold linFindIdx at h ⊢
    by_cases hky : k == y
    · simp [hky] at h
    · simp [hky] at h ⊢
      exact linFindIdx_append_none_ne ys x k h hne

theorem getElem?_append_left_eq {α : Type} (xs ys : List α) (i : Nat) (hlt : i < xs.length) :
    (xs ++ ys)[i]? = xs[i]? := by
  rw [List.getElem?_append_left hlt]

theorem getElem?_append_right_eq {α : Type} (xs ys : List α) (i : Nat) (hle : xs.length ≤ i) :
    (xs ++ ys)[i]? = ys[i - xs.length]? := by
  rw [List.getElem?_append_right hle]

-- ============================================================================
-- Section 3: Generic `FastInternTable` vs. Linear-Scan Interner
-- ============================================================================

/-- Mirrors `struct FastInternTable` / `struct ExtPool` in `lower_fast_ext_intern.zed`. -/
structure FastInternTable where
  names  : List Bytes
  byName : KeyMap Nat
  deriving Repr

/-- Mirrors `fast_intern_table_new()`. -/
def fastInternEmpty : FastInternTable :=
  { names := [], byName := mapEmpty }

/-- Mirrors `fast_intern_table_lookup`. -/
def fastInternLookup (tbl : FastInternTable) (name : Bytes) : Option Nat :=
  mapGet tbl.byName name

/-- Mirrors `fast_intern_table_intern`. -/
def fastInternStep (tbl : FastInternTable) (name : Bytes) : FastInternTable × Nat :=
  match mapGet tbl.byName name with
  | some idx => (tbl, idx)
  | none =>
    let idx := tbl.names.length
    ({ names := tbl.names ++ [name], byName := mapSet tbl.byName name idx }, idx)

/-- Reference O(N) linear-scan interner step. -/
def linInternStep (names : List Bytes) (name : Bytes) : List Bytes × Nat :=
  match linFindIdx names name with
  | some idx => (names, idx)
  | none => (names ++ [name], names.length)

/-- Well-formedness invariant linking `O(1)` `byName` map to the linear-scan array `names`. -/
structure FastInternWF (tbl : FastInternTable) : Prop where
  nodup     : tbl.names.Nodup
  map_exact : ∀ k : Bytes, mapGet tbl.byName k = linFindIdx tbl.names k

theorem fastInternEmpty_wf : FastInternWF fastInternEmpty where
  nodup := List.nodup_nil
  map_exact _ := rfl

/-- Zero-collision injectivity derived from `FastInternWF`: distinct keys never share an index. -/
theorem fastInternWF_zero_collision {tbl : FastInternTable} (hwf : FastInternWF tbl)
    {k₁ k₂ : Bytes} {i : Nat}
    (h₁ : fastInternLookup tbl k₁ = some i)
    (h₂ : fastInternLookup tbl k₂ = some i) :
    k₁ = k₂ := by
  have hl₁ : linFindIdx tbl.names k₁ = some i := by
    simpa [fastInternLookup, hwf.map_exact k₁] using h₁
  have hl₂ : linFindIdx tbl.names k₂ = some i := by
    simpa [fastInternLookup, hwf.map_exact k₂] using h₂
  have hg₁ := linFindIdx_getElem?_eq tbl.names k₁ i hl₁
  have hg₂ := linFindIdx_getElem?_eq tbl.names k₂ i hl₂
  rw [hg₁] at hg₂
  exact Option.some.inj hg₂

/-- Bounds and round-trip lookup property derived from `FastInternWF`. -/
theorem fastInternWF_bounds {tbl : FastInternTable} (hwf : FastInternWF tbl)
    {k : Bytes} {i : Nat} (h : fastInternLookup tbl k = some i) :
    i < tbl.names.length ∧ tbl.names[i]? = some k := by
  have hl : linFindIdx tbl.names k = some i := by
    simpa [fastInternLookup, hwf.map_exact k] using h
  exact ⟨linFindIdx_lt_length tbl.names k i hl, linFindIdx_getElem?_eq tbl.names k i hl⟩

/-- `fastInternStep` preserves `FastInternWF`. -/
theorem fastInternStep_preserves_wf {tbl : FastInternTable} (hwf : FastInternWF tbl) (name : Bytes) :
    FastInternWF (fastInternStep tbl name).1 := by
  unfold fastInternStep
  cases hget : mapGet tbl.byName name with
  | some idx =>
    exact hwf
  | none =>
    have hlinNone : linFindIdx tbl.names name = none := by
      rw [← hwf.map_exact name, hget]
    have hnotMem : name ∉ tbl.names := (linFindIdx_none_iff tbl.names name).mp hlinNone
    refine ⟨?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hwf.nodup, by simp, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      intro heq
      subst heq
      exact hnotMem ha
    · intro k
      by_cases hkn : k = name
      · subst hkn
        rw [mapGet_set_same, linFindIdx_append_none_same tbl.names k hlinNone]
      · rw [mapGet_set_ne tbl.byName name k tbl.names.length hkn]
        rw [hwf.map_exact k]
        cases hlk : linFindIdx tbl.names k with
        | some j =>
          exact (linFindIdx_append_some tbl.names name k j hlk).symm
        | none =>
          exact (linFindIdx_append_none_ne tbl.names name k hlk hkn).symm

/-- Exact single-step parity between `fastInternStep` and `linInternStep`. -/
theorem fastInternStep_parity {tbl : FastInternTable} (hwf : FastInternWF tbl) (name : Bytes) :
    (fastInternStep tbl name).1.names = (linInternStep tbl.names name).1 ∧
    (fastInternStep tbl name).2 = (linInternStep tbl.names name).2 := by
  unfold fastInternStep linInternStep
  rw [hwf.map_exact name]
  cases linFindIdx tbl.names name with
  | some idx => exact ⟨rfl, rfl⟩
  | none => exact ⟨rfl, rfl⟩

/-- Cache-hit idempotence: re-interning an existing key leaves `tbl` unchanged and returns its index. -/
theorem fastInternStep_idempotent {tbl : FastInternTable} {name : Bytes} {idx : Nat}
    (h : fastInternLookup tbl name = some idx) :
    fastInternStep tbl name = (tbl, idx) := by
  unfold fastInternStep
  simp [fastInternLookup] at h
  simp [h]

/-- Monotonic prefix preservation: existing `(index, name)` bindings never shift or mutate. -/
theorem fastInternStep_prefix_preserved (tbl : FastInternTable) (name : Bytes)
    (j : Nat) (hj : j < tbl.names.length) :
    (fastInternStep tbl name).1.names[j]? = tbl.names[j]? := by
  unfold fastInternStep
  cases mapGet tbl.byName name with
  | some _ => rfl
  | none => exact getElem?_append_left_eq tbl.names [name] j hj

/-- After interning `name`, looking up `name` returns the exact index just returned. -/
theorem fastInternStep_lookup_self (tbl : FastInternTable) (name : Bytes) :
    fastInternLookup (fastInternStep tbl name).1 name = some (fastInternStep tbl name).2 := by
  unfold fastInternStep fastInternLookup
  cases hget : mapGet tbl.byName name with
  | some idx => simp [hget]
  | none => simp

/-- Interning `k₂` preserves any existing lookup binding for `k₁`. -/
theorem fastInternStep_preserves_lookup {tbl : FastInternTable} (hwf : FastInternWF tbl)
    {k₁ k₂ : Bytes} {i₁ : Nat} (h₁ : fastInternLookup tbl k₁ = some i₁) :
    fastInternLookup (fastInternStep tbl k₂).1 k₁ = some i₁ := by
  have hwf' := fastInternStep_preserves_wf hwf k₂
  have hlin1 : linFindIdx tbl.names k₁ = some i₁ := by
    simpa [fastInternLookup, hwf.map_exact k₁] using h₁
  rw [fastInternLookup, hwf'.map_exact k₁]
  unfold fastInternStep
  cases mapGet tbl.byName k₂ with
  | some _ => exact hlin1
  | none => exact linFindIdx_append_some tbl.names k₂ k₁ i₁ hlin1

/-- Multi-step trace execution for `FastInternTable`. -/
def fastInternTrace (tbl : FastInternTable) : List Bytes → FastInternTable × List Nat
  | [] => (tbl, [])
  | k :: ks =>
    let (tbl1, i) := fastInternStep tbl k
    let (tbl2, is) := fastInternTrace tbl1 ks
    (tbl2, i :: is)

/-- Multi-step trace execution for reference linear scan. -/
def linInternTrace (names : List Bytes) : List Bytes → List Bytes × List Nat
  | [] => (names, [])
  | k :: ks =>
    let (names1, i) := linInternStep names k
    let (names2, is) := linInternTrace names1 ks
    (names2, i :: is)

/-- Trace-level preservation of `FastInternWF`. -/
theorem fastInternTrace_preserves_wf :
    ∀ (ks : List Bytes) (tbl : FastInternTable),
      FastInternWF tbl → FastInternWF (fastInternTrace tbl ks).1
  | [], _, hwf => hwf
  | k :: ks, tbl, hwf =>
    fastInternTrace_preserves_wf ks (fastInternStep tbl k).1 (fastInternStep_preserves_wf hwf k)

/-- Exact trace-level parity between `O(1)` `fastInternTrace` and `O(N)` `linInternTrace`. -/
theorem fastInternTrace_parity :
    ∀ (ks : List Bytes) (tbl : FastInternTable),
      FastInternWF tbl →
      (fastInternTrace tbl ks).1.names = (linInternTrace tbl.names ks).1 ∧
      (fastInternTrace tbl ks).2 = (linInternTrace tbl.names ks).2
  | [], _, _ => ⟨rfl, rfl⟩
  | k :: ks, tbl, hwf => by
    simp only [fastInternTrace, linInternTrace]
    have hstep := fastInternStep_parity hwf k
    have hwf1 := fastInternStep_preserves_wf hwf k
    have hrec := fastInternTrace_parity ks (fastInternStep tbl k).1 hwf1
    rw [hstep.1] at hrec
    exact ⟨hrec.1, by rw [hstep.2, hrec.2]⟩

/-- Zero-collision theorem across any pair of distinct keys interned in sequence. -/
theorem fastInternStep_distinct_keys_distinct_indices
    {tbl : FastInternTable} (hwf : FastInternWF tbl)
    {k₁ k₂ : Bytes} (hne : k₁ ≠ k₂) :
    (fastInternStep tbl k₁).2 ≠ (fastInternStep (fastInternStep tbl k₁).1 k₂).2 := by
  intro hEq
  have hwf1 := fastInternStep_preserves_wf hwf k₁
  have hwf2 := fastInternStep_preserves_wf hwf1 k₂
  have h1_in_1 : fastInternLookup (fastInternStep tbl k₁).1 k₁ = some (fastInternStep tbl k₁).2 :=
    fastInternStep_lookup_self tbl k₁
  have h1_in_2 : fastInternLookup (fastInternStep (fastInternStep tbl k₁).1 k₂).1 k₁ =
      some (fastInternStep tbl k₁).2 :=
    fastInternStep_preserves_lookup hwf1 h1_in_1
  have h2_in_2 : fastInternLookup (fastInternStep (fastInternStep tbl k₁).1 k₂).1 k₂ =
      some (fastInternStep (fastInternStep tbl k₁).1 k₂).2 :=
    fastInternStep_lookup_self (fastInternStep tbl k₁).1 k₂
  rw [← hEq] at h2_in_2
  exact hne (fastInternWF_zero_collision hwf2 h1_in_2 h2_in_2)

-- ============================================================================
-- Section 4: External Symbol Pool (`ExtPool`, `fn_count + local_idx`)
-- ============================================================================

/-- Mirrors `fast_ext_intern_parts` / `ext_pool_intern` (`global_sym_idx = fnCount + local_idx`). -/
def fastExtIntern (tbl : FastInternTable) (fnCount : Nat) (name : Bytes) : FastInternTable × Nat :=
  let r := fastInternStep tbl name
  (r.1, fnCount + r.2)

/-- Mirrors reference linear-scan `lin_ext_intern`. -/
def linExtIntern (names : List Bytes) (fnCount : Nat) (name : Bytes) : List Bytes × Nat :=
  let r := linInternStep names name
  (r.1, fnCount + r.2)

/-- Multi-step external symbol interning trace (`O(1)` map-indexed). -/
def fastExtTrace (tbl : FastInternTable) (fnCount : Nat) : List Bytes → FastInternTable × List Nat
  | [] => (tbl, [])
  | nm :: nms =>
    let (tbl1, gsym) := fastExtIntern tbl fnCount nm
    let (tbl2, gsyms) := fastExtTrace tbl1 fnCount nms
    (tbl2, gsym :: gsyms)

/-- Multi-step external symbol interning trace (reference linear scan). -/
def linExtTrace (names : List Bytes) (fnCount : Nat) : List Bytes → List Bytes × List Nat
  | [] => (names, [])
  | nm :: nms =>
    let (names1, gsym) := linExtIntern names fnCount nm
    let (names2, gsyms) := linExtTrace names1 fnCount nms
    (names2, gsym :: gsyms)

theorem fastExtIntern_disjoint_from_defined_fns (tbl : FastInternTable) (fnCount : Nat) (name : Bytes) :
    fnCount ≤ (fastExtIntern tbl fnCount name).2 := by
  unfold fastExtIntern
  exact Nat.le_add_right fnCount _

theorem fastExtIntern_parity {tbl : FastInternTable} (hwf : FastInternWF tbl)
    (fnCount : Nat) (name : Bytes) :
    (fastExtIntern tbl fnCount name).1.names = (linExtIntern tbl.names fnCount name).1 ∧
    (fastExtIntern tbl fnCount name).2 = (linExtIntern tbl.names fnCount name).2 := by
  have h := fastInternStep_parity hwf name
  exact ⟨h.1, congrArg (fnCount + ·) h.2⟩

theorem fastExtTrace_parity :
    ∀ (nms : List Bytes) (tbl : FastInternTable) (fnCount : Nat),
      FastInternWF tbl →
      (fastExtTrace tbl fnCount nms).1.names = (linExtTrace tbl.names fnCount nms).1 ∧
      (fastExtTrace tbl fnCount nms).2 = (linExtTrace tbl.names fnCount nms).2
  | [], _, _, _ => ⟨rfl, rfl⟩
  | nm :: nms, tbl, fnCount, hwf => by
    simp only [fastExtTrace, linExtTrace]
    have hstep := fastExtIntern_parity hwf fnCount nm
    have hwf1 : FastInternWF (fastExtIntern tbl fnCount nm).1 := by
      unfold fastExtIntern
      exact fastInternStep_preserves_wf hwf nm
    have hrec := fastExtTrace_parity nms (fastExtIntern tbl fnCount nm).1 fnCount hwf1
    rw [hstep.1] at hrec
    exact ⟨hrec.1, by rw [hstep.2, hrec.2]⟩

theorem fastExtIntern_distinct_keys_distinct_gsyms
    {tbl : FastInternTable} (hwf : FastInternWF tbl) (fnCount : Nat)
    {k₁ k₂ : Bytes} (hne : k₁ ≠ k₂) :
    (fastExtIntern tbl fnCount k₁).2 ≠ (fastExtIntern (fastExtIntern tbl fnCount k₁).1 fnCount k₂).2 := by
  intro hEq
  have hloc : (fastInternStep tbl k₁).2 = (fastInternStep (fastInternStep tbl k₁).1 k₂).2 :=
    Nat.add_left_cancel hEq
  exact fastInternStep_distinct_keys_distinct_indices hwf hne hloc

-- ============================================================================
-- Section 5: `.rodata` String Pool (`S1RcHdr` + `S1Str` 8-Byte-Aligned Layout)
-- ============================================================================

/-- Mirrors `align_pad(len, 8)` in `bytes_util.zed`. -/
def alignPad8 (n : Nat) : Nat :=
  (8 - n % 8) % 8

theorem alignPad8_lt_8 (n : Nat) : alignPad8 n < 8 := by
  unfold alignPad8
  omega

theorem add_alignPad8_mod_8 (n : Nat) : (n + alignPad8 n) % 8 = 0 := by
  unfold alignPad8
  omega

/-- Little-endian 8-byte encoding of a `Nat` (mirrors `push_u64`). -/
def encodeU64LE (v : Nat) : List UInt8 :=
  [ UInt8.ofNat (v % 256),
    UInt8.ofNat ((v / 256) % 256),
    UInt8.ofNat ((v / 65536) % 256),
    UInt8.ofNat ((v / 16777216) % 256),
    UInt8.ofNat ((v / 4294967296) % 256),
    UInt8.ofNat ((v / 1099511627776) % 256),
    UInt8.ofNat ((v / 281474976710656) % 256),
    UInt8.ofNat ((v / 72057594037927936) % 256) ]

/-- Immortal RC header `rc = UINT64_MAX` (`-1` in two's complement: eight `0xFF` bytes). -/
def immortalRcBytes : List UInt8 :=
  List.replicate 8 (255 : UInt8)

/-- Zero-word header `meta = 0` (`S1_KIND_STR = 0`: eight `0x00` bytes). -/
def zeroWordBytes : List UInt8 :=
  List.replicate 8 (0 : UInt8)

@[simp]
theorem encodeU64LE_length (v : Nat) : (encodeU64LE v).length = 8 := rfl

@[simp]
theorem immortalRcBytes_length : immortalRcBytes.length = 8 := rfl

@[simp]
theorem zeroWordBytes_length : zeroWordBytes.length = 8 := rfl

/-- Appends one unseen decoded UTF-8 string in exact 8-byte-aligned immortal
    `S1RcHdr` (16 bytes) + `S1Str` (`[u64 byte_len, payload..., 0, pad8]`) layout.
    Mirrors `fast_rodata_insert_decoded` and `rodata_intern_str`. -/
def rodataAppendStr (bytes : List UInt8) (decoded : Bytes) : List UInt8 × Nat :=
  let b0 := bytes ++ List.replicate (alignPad8 bytes.length) (0 : UInt8)
  let bHdr := b0 ++ immortalRcBytes ++ zeroWordBytes
  let off := bHdr.length
  let b1 := bHdr ++ encodeU64LE decoded.length
  let b2 := b1 ++ decoded
  let b3 := b2 ++ [(0 : UInt8)]
  let b4 := b3 ++ List.replicate (alignPad8 b3.length) (0 : UInt8)
  (b4, off)

theorem rodataAppendStr_off_eq (bytes : List UInt8) (decoded : Bytes) :
    (rodataAppendStr bytes decoded).2 = bytes.length + alignPad8 bytes.length + 16 := by
  unfold rodataAppendStr
  simp [List.length_append, List.length_replicate]
  omega

theorem rodataAppendStr_off_aligned (bytes : List UInt8) (decoded : Bytes) :
    (rodataAppendStr bytes decoded).2 % 8 = 0 := by
  rw [rodataAppendStr_off_eq]
  have h := add_alignPad8_mod_8 bytes.length
  omega

theorem rodataAppendStr_len_aligned (bytes : List UInt8) (decoded : Bytes) :
    (rodataAppendStr bytes decoded).1.length % 8 = 0 := by
  unfold rodataAppendStr
  simp only [List.length_append, List.length_replicate]
  exact add_alignPad8_mod_8 _

theorem rodataAppendStr_off_bounds (bytes : List UInt8) (decoded : Bytes) :
    bytes.length + 16 ≤ (rodataAppendStr bytes decoded).2 ∧
    (rodataAppendStr bytes decoded).2 + 8 + decoded.length + 1 ≤ (rodataAppendStr bytes decoded).1.length := by
  unfold rodataAppendStr
  simp only [List.length_append, List.length_replicate, immortalRcBytes_length,
             zeroWordBytes_length, encodeU64LE_length, List.length_singleton]
  omega

theorem rodataAppendStr_strictly_grows (bytes : List UInt8) (decoded : Bytes) :
    bytes.length < (rodataAppendStr bytes decoded).1.length := by
  have h := rodataAppendStr_off_bounds bytes decoded
  omega

/-- Appending a new string never mutates any existing byte in `.rodata`. -/
theorem rodataAppendStr_prefix_preserved (bytes : List UInt8) (decoded : Bytes)
    (i : Nat) (hi : i < bytes.length) :
    (rodataAppendStr bytes decoded).1[i]? = bytes[i]? := by
  unfold rodataAppendStr
  simp only [List.append_assoc]
  exact getElem?_append_left_eq bytes _ i hi

/-- Helper for indexing into the middle segment of a 3-part concatenation. -/
theorem getElem?_middle_segment {α : Type} (pfx mid sfx : List α) (k : Nat) (hk : k < mid.length) :
    (pfx ++ mid ++ sfx)[pfx.length + k]? = mid[k]? := by
  rw [List.append_assoc]
  rw [getElem?_append_right_eq pfx (mid ++ sfx) (pfx.length + k) (Nat.le_add_right pfx.length k)]
  have hsub : pfx.length + k - pfx.length = k := Nat.add_sub_cancel_left pfx.length k
  rw [hsub]
  exact getElem?_append_left_eq mid sfx k hk

/-- Exact payload byte recoverability: every byte `decoded[k]` (including embedded NUL `0x00`)
    is stored verbatim at `off + 8 + k`. -/
theorem rodataAppendStr_payload_byte (bytes : List UInt8) (decoded : Bytes)
    (k : Nat) (hk : k < decoded.length) :
    (rodataAppendStr bytes decoded).1[(rodataAppendStr bytes decoded).2 + 8 + k]? = decoded[k]? := by
  unfold rodataAppendStr
  dsimp only
  let b0 := bytes ++ List.replicate (alignPad8 bytes.length) (0 : UInt8)
  let bHdr := b0 ++ immortalRcBytes ++ zeroWordBytes
  let b1 := bHdr ++ encodeU64LE decoded.length
  let sfx := [(0 : UInt8)] ++ List.replicate (alignPad8 (b1 ++ decoded ++ [(0 : UInt8)]).length) (0 : UInt8)
  have hb1Len : b1.length = bHdr.length + 8 := by
    simp [b1, List.length_append]
  have hlist :
      b1 ++ decoded ++ [(0 : UInt8)] ++ List.replicate (alignPad8 (b1 ++ decoded ++ [(0 : UInt8)]).length) (0 : UInt8) =
      b1 ++ decoded ++ sfx := by
    simp [sfx, List.append_assoc]
  change (b1 ++ decoded ++ [(0 : UInt8)] ++
    List.replicate (alignPad8 (b1 ++ decoded ++ [(0 : UInt8)]).length) (0 : UInt8))[bHdr.length + 8 + k]? = decoded[k]?
  rw [hlist, ← hb1Len]
  exact getElem?_middle_segment b1 decoded sfx k hk

/-- Mirrors `FastRodataPool` (`bytes`, `str_offs`) in `lower_fast_ext_intern.zed`. -/
structure FastRodataPool where
  bytes   : List UInt8
  strOffs : KeyMap Nat
  deriving Repr

/-- Mirrors reference `LinRodata` in `perf_stage1_lower_fast_intern_rtg_tests.zed`. -/
structure LinRodataPool where
  strs  : List Bytes
  offs  : List Nat
  bytes : List UInt8
  deriving Repr

def fastRodataEmpty : FastRodataPool :=
  { bytes := [], strOffs := mapEmpty }

def linRodataEmpty : LinRodataPool :=
  { strs := [], offs := [], bytes := [] }

/-- Mirrors `fast_rodata_intern_parts`. -/
def fastRodataIntern (fr : FastRodataPool) (decoded : Bytes) : FastRodataPool × Nat :=
  match mapGet fr.strOffs decoded with
  | some off => (fr, off)
  | none =>
    let r := rodataAppendStr fr.bytes decoded
    ({ bytes := r.1, strOffs := mapSet fr.strOffs decoded r.2 }, r.2)

/-- Mirrors reference linear-scan `lin_rodata_intern`. -/
def linRodataIntern (lr : LinRodataPool) (decoded : Bytes) : LinRodataPool × Nat :=
  match linFindIdx lr.strs decoded with
  | some idx => (lr, lr.offs[idx]?.getD 0)
  | none =>
    let r := rodataAppendStr lr.bytes decoded
    ({ strs := lr.strs ++ [decoded], offs := lr.offs ++ [r.2], bytes := r.1 }, r.2)

/-- Joint simulation invariant between `FastRodataPool` and `LinRodataPool`. -/
structure RodataPoolRel (fr : FastRodataPool) (lr : LinRodataPool) : Prop where
  bytes_eq    : fr.bytes = lr.bytes
  len_aligned : fr.bytes.length % 8 = 0
  strs_nodup  : lr.strs.Nodup
  len_eq      : lr.strs.length = lr.offs.length
  map_exact   : ∀ k : Bytes, mapGet fr.strOffs k = (linFindIdx lr.strs k).bind (fun i => lr.offs[i]?)
  offs_valid  : ∀ (i off : Nat), lr.offs[i]? = some off → off % 8 = 0 ∧ off < fr.bytes.length
  offs_mono   : ∀ (i j off₁ off₂ : Nat), i < j → lr.offs[i]? = some off₁ → lr.offs[j]? = some off₂ → off₁ < off₂

theorem rodataPoolRel_empty : RodataPoolRel fastRodataEmpty linRodataEmpty where
  bytes_eq := rfl
  len_aligned := by simp [fastRodataEmpty]
  strs_nodup := List.nodup_nil
  len_eq := rfl
  map_exact _ := rfl
  offs_valid i off h := by simp [linRodataEmpty] at h
  offs_mono i j off₁ off₂ _ h₁ _ := by simp [linRodataEmpty] at h₁

/-- Helper: if `i < xs.length`, then `xs[i]?` is `some`. -/
theorem getElem?_some_of_lt {α : Type} (xs : List α) {i : Nat} (h : i < xs.length) :
    ∃ v, xs[i]? = some v :=
  ⟨xs[i], List.getElem?_eq_getElem h⟩

/-- Zero-collision injectivity for `.rodata` offsets: distinct strings never share an offset. -/
theorem rodataPoolRel_zero_collision {fr : FastRodataPool} {lr : LinRodataPool}
    (hrel : RodataPoolRel fr lr) {s₁ s₂ : Bytes} {off : Nat}
    (h₁ : mapGet fr.strOffs s₁ = some off)
    (h₂ : mapGet fr.strOffs s₂ = some off) :
    s₁ = s₂ := by
  rw [hrel.map_exact s₁] at h₁
  rw [hrel.map_exact s₂] at h₂
  cases hl₁ : linFindIdx lr.strs s₁ with
  | none => simp [hl₁] at h₁
  | some i₁ =>
    cases hl₂ : linFindIdx lr.strs s₂ with
    | none => simp [hl₂] at h₂
    | some i₂ =>
      simp [hl₁] at h₁
      simp [hl₂] at h₂
      have hiEq : i₁ = i₂ := by
        rcases Nat.lt_trichotomy i₁ i₂ with hlt | heq | hgt
        · exfalso
          have hltOff := hrel.offs_mono i₁ i₂ off off hlt h₁ h₂
          omega
        · exact heq
        · exfalso
          have hltOff := hrel.offs_mono i₂ i₁ off off hgt h₂ h₁
          omega
      subst hiEq
      have hg₁ := linFindIdx_getElem?_eq lr.strs s₁ i₁ hl₁
      have hg₂ := linFindIdx_getElem?_eq lr.strs s₂ i₁ hl₂
      rw [hg₁] at hg₂
      exact Option.some.inj hg₂

/-- Single-step `.rodata` parity: `fastRodataIntern` preserves `RodataPoolRel` and returns the
    exact same 8-byte-aligned offset and byte buffer as `linRodataIntern`. -/
theorem rodataIntern_step_parity {fr : FastRodataPool} {lr : LinRodataPool}
    (hrel : RodataPoolRel fr lr) (decoded : Bytes) :
    RodataPoolRel (fastRodataIntern fr decoded).1 (linRodataIntern lr decoded).1 ∧
    (fastRodataIntern fr decoded).2 = (linRodataIntern lr decoded).2 := by
  unfold fastRodataIntern linRodataIntern
  have hmap := hrel.map_exact decoded
  cases hlin : linFindIdx lr.strs decoded with
  | some idx =>
    have hltStr : idx < lr.strs.length := linFindIdx_lt_length lr.strs decoded idx hlin
    have hltOff : idx < lr.offs.length := by rw [← hrel.len_eq]; exact hltStr
    rcases getElem?_some_of_lt lr.offs hltOff with ⟨off, hoff⟩
    have hget : mapGet fr.strOffs decoded = some off := by
      rw [hmap, hlin]
      simpa using hoff
    simp [hget, hoff]
    exact hrel
  | none =>
    have hget : mapGet fr.strOffs decoded = none := by
      rw [hmap, hlin]
      rfl
    have hnotMem : decoded ∉ lr.strs := (linFindIdx_none_iff lr.strs decoded).mp hlin
    simp only [hget, hrel.bytes_eq]
    have hres_off_aligned : (rodataAppendStr lr.bytes decoded).2 % 8 = 0 :=
      rodataAppendStr_off_aligned lr.bytes decoded
    have hres_len_aligned : (rodataAppendStr lr.bytes decoded).1.length % 8 = 0 :=
      rodataAppendStr_len_aligned lr.bytes decoded
    have hres_bounds := rodataAppendStr_off_bounds lr.bytes decoded
    have hres_grows : lr.bytes.length < (rodataAppendStr lr.bytes decoded).1.length :=
      rodataAppendStr_strictly_grows lr.bytes decoded
    refine ⟨?_, trivial⟩
    refine
      { bytes_eq := rfl
        len_aligned := hres_len_aligned
        strs_nodup := ?_
        len_eq := by simp [List.length_append, hrel.len_eq]
        map_exact := ?_
        offs_valid := ?_
        offs_mono := ?_ }
    · rw [List.nodup_append]
      refine ⟨hrel.strs_nodup, by simp, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      intro heq
      subst heq
      exact hnotMem ha
    · intro k
      by_cases hkd : k = decoded
      · subst hkd
        rw [mapGet_set_same, linFindIdx_append_none_same lr.strs k hlin]
        simp [hrel.len_eq]
      · rw [mapGet_set_ne fr.strOffs decoded k (rodataAppendStr lr.bytes decoded).2 hkd]
        rw [hrel.map_exact k]
        cases hlk : linFindIdx lr.strs k with
        | some j =>
          have hltJ : j < lr.strs.length := linFindIdx_lt_length lr.strs k j hlk
          have hltOffJ : j < lr.offs.length := by rw [← hrel.len_eq]; exact hltJ
          rw [linFindIdx_append_some lr.strs decoded k j hlk]
          simp [getElem?_append_left_eq lr.offs [(rodataAppendStr lr.bytes decoded).2] j hltOffJ]
        | none =>
          rw [linFindIdx_append_none_ne lr.strs decoded k hlk hkd]
          rfl
    · intro i off hi
      by_cases hlt : i < lr.offs.length
      · rw [getElem?_append_left_eq lr.offs [(rodataAppendStr lr.bytes decoded).2] i hlt] at hi
        have hv := hrel.offs_valid i off hi
        rw [hrel.bytes_eq] at hv
        exact ⟨hv.1, Nat.lt_trans hv.2 hres_grows⟩
      · rw [getElem?_append_right_eq lr.offs [(rodataAppendStr lr.bytes decoded).2] i (Nat.le_of_not_lt hlt)] at hi
        have hiEq : i - lr.offs.length = 0 := by
          cases hdiff : i - lr.offs.length with
          | zero => rfl
          | succ m =>
            rw [hdiff] at hi
            simp at hi
        rw [hiEq] at hi
        simp at hi
        subst hi
        exact ⟨hres_off_aligned, by dsimp only; omega⟩
    · intro i j off₁ off₂ hlt hij₁ hij₂
      by_cases hjlt : j < lr.offs.length
      · have hilt : i < lr.offs.length := Nat.lt_trans hlt hjlt
        rw [getElem?_append_left_eq lr.offs [(rodataAppendStr lr.bytes decoded).2] i hilt] at hij₁
        rw [getElem?_append_left_eq lr.offs [(rodataAppendStr lr.bytes decoded).2] j hjlt] at hij₂
        exact hrel.offs_mono i j off₁ off₂ hlt hij₁ hij₂
      · have hjge : lr.offs.length ≤ j := Nat.le_of_not_lt hjlt
        rw [getElem?_append_right_eq lr.offs [(rodataAppendStr lr.bytes decoded).2] j hjge] at hij₂
        have hjDiff : j - lr.offs.length = 0 := by
          cases hdiff : j - lr.offs.length with
          | zero => rfl
          | succ m =>
            rw [hdiff] at hij₂
            simp at hij₂
        have hjEq : j = lr.offs.length := by omega
        rw [hjDiff] at hij₂
        simp at hij₂
        subst hij₂
        have hilt : i < lr.offs.length := by omega
        rw [getElem?_append_left_eq lr.offs [(rodataAppendStr lr.bytes decoded).2] i hilt] at hij₁
        have hv := hrel.offs_valid i off₁ hij₁
        rw [hrel.bytes_eq] at hv
        omega

/-- Multi-step `.rodata` interning trace (`O(1)` map-indexed). -/
def fastRodataTrace (fr : FastRodataPool) : List Bytes → FastRodataPool × List Nat
  | [] => (fr, [])
  | s :: ss =>
    let (fr1, off) := fastRodataIntern fr s
    let (fr2, offs) := fastRodataTrace fr1 ss
    (fr2, off :: offs)

/-- Multi-step `.rodata` interning trace (reference linear scan). -/
def linRodataTrace (lr : LinRodataPool) : List Bytes → LinRodataPool × List Nat
  | [] => (lr, [])
  | s :: ss =>
    let (lr1, off) := linRodataIntern lr s
    let (lr2, offs) := linRodataTrace lr1 ss
    (lr2, off :: offs)

/-- Exact trace-level `.rodata` parity: byte-for-byte identical `.rodata` sections and
    identical offset sequences across arbitrary literal streams. -/
theorem rodataIntern_trace_parity :
    ∀ (ss : List Bytes) (fr : FastRodataPool) (lr : LinRodataPool),
      RodataPoolRel fr lr →
      RodataPoolRel (fastRodataTrace fr ss).1 (linRodataTrace lr ss).1 ∧
      (fastRodataTrace fr ss).1.bytes = (linRodataTrace lr ss).1.bytes ∧
      (fastRodataTrace fr ss).2 = (linRodataTrace lr ss).2
  | [], _, _, hrel => ⟨hrel, hrel.bytes_eq, rfl⟩
  | s :: ss, fr, lr, hrel => by
    simp only [fastRodataTrace, linRodataTrace]
    have hstep := rodataIntern_step_parity hrel s
    have hrec := rodataIntern_trace_parity ss (fastRodataIntern fr s).1 (linRodataIntern lr s).1 hstep.1
    exact ⟨hrec.1, hrec.2.1, by rw [hstep.2, hrec.2.2]⟩

/-- After interning `s` into `fr`, `mapGet fr'.strOffs s = some off`. -/
theorem fastRodataIntern_lookup_self (fr : FastRodataPool) (s : Bytes) :
    mapGet (fastRodataIntern fr s).1.strOffs s = some (fastRodataIntern fr s).2 := by
  unfold fastRodataIntern
  cases hget : mapGet fr.strOffs s with
  | some off => simp [hget]
  | none => simp

/-- Interning `s₂` preserves any existing offset binding for `s₁` when `s₁ ≠ s₂`. -/
theorem fastRodataIntern_preserves_other (fr : FastRodataPool)
    {s₁ s₂ : Bytes} {off₁ : Nat} (hne : s₁ ≠ s₂) (h₁ : mapGet fr.strOffs s₁ = some off₁) :
    mapGet (fastRodataIntern fr s₂).1.strOffs s₁ = some off₁ := by
  unfold fastRodataIntern
  cases mapGet fr.strOffs s₂ with
  | some _ => exact h₁
  | none =>
    rw [mapGet_set_ne _ s₂ s₁ _ hne]
    exact h₁

/-- Distinct decoded strings interned in sequence always receive strictly distinct `.rodata` offsets. -/
theorem fastRodataIntern_distinct_strings_distinct_offs
    {fr : FastRodataPool} {lr : LinRodataPool} (hrel : RodataPoolRel fr lr)
    {s₁ s₂ : Bytes} (hne : s₁ ≠ s₂) :
    (fastRodataIntern fr s₁).2 ≠ (fastRodataIntern (fastRodataIntern fr s₁).1 s₂).2 := by
  intro hEq
  have hstep1 := rodataIntern_step_parity hrel s₁
  have hstep2 := rodataIntern_step_parity hstep1.1 s₂
  have h1_in_1 : mapGet (fastRodataIntern fr s₁).1.strOffs s₁ = some (fastRodataIntern fr s₁).2 :=
    fastRodataIntern_lookup_self fr s₁
  have h1_in_2 : mapGet (fastRodataIntern (fastRodataIntern fr s₁).1 s₂).1.strOffs s₁ =
      some (fastRodataIntern fr s₁).2 :=
    fastRodataIntern_preserves_other (fastRodataIntern fr s₁).1 hne h1_in_1
  have h2_in_2 : mapGet (fastRodataIntern (fastRodataIntern fr s₁).1 s₂).1.strOffs s₂ =
      some (fastRodataIntern (fastRodataIntern fr s₁).1 s₂).2 :=
    fastRodataIntern_lookup_self (fastRodataIntern fr s₁).1 s₂
  rw [← hEq] at h2_in_2
  exact hne (rodataPoolRel_zero_collision hstep2.1 h1_in_2 h2_in_2)

-- ============================================================================
-- Section 6: `O(1)` Slot Index (`fast_build_slot_index` & `fast_slot_index_lookup`)
-- ============================================================================

/-- Auxiliary loop mirroring `fast_build_slot_index`: records first-seen index `k` for each name. -/
def buildSlotIndexAux (acc : KeyMap Nat) (k : Nat) : List Bytes → KeyMap Nat
  | [] => acc
  | nm :: rest =>
    let acc' := if mapContains acc nm then acc else mapSet acc nm k
    buildSlotIndexAux acc' (k + 1) rest

/-- Mirrors `fast_build_slot_index(names)`. -/
def buildSlotIndex (names : List Bytes) : KeyMap Nat :=
  buildSlotIndexAux mapEmpty 0 names

/-- Mirrors `fast_slot_index_lookup(idx_map, names, key)`. -/
def fastSlotIndexLookup (idxMap : KeyMap Nat) (names : List Bytes) (key : Bytes) : Option Nat :=
  if idxMap.isEmpty then linFindIdx names key else mapGet idxMap key

/-- Auxiliary invariant: `buildSlotIndexAux` preserves existing bindings in `acc` and maps
    unseen keys to `k + linFindIdx rest key`. -/
theorem buildSlotIndexAux_get :
    ∀ (rest : List Bytes) (acc : KeyMap Nat) (k : Nat) (key : Bytes),
      mapGet (buildSlotIndexAux acc k rest) key =
        match mapGet acc key with
        | some i => some i
        | none => (linFindIdx rest key).map (· + k)
  | [], acc, _, key => by
    unfold buildSlotIndexAux linFindIdx
    cases mapGet acc key <;> rfl
  | nm :: rest, acc, k, key => by
    unfold buildSlotIndexAux
    by_cases hcont : mapContains acc nm = true
    · simp only [hcont, ↓reduceIte]
      rw [buildSlotIndexAux_get rest acc (k + 1) key]
      cases hacc : mapGet acc key with
      | some i => rfl
      | none =>
        have hne : key ≠ nm := by
          intro heq
          subst heq
          rw [mapContains_eq_true_iff, hacc] at hcont
          simp at hcont
        have hbeq : (key == nm) = false := beq_false_of_ne hne
        simp only [linFindIdx, hbeq, Bool.false_eq_true, ↓reduceIte]
        cases linFindIdx rest key with
        | none => rfl
        | some j =>
          simp only [Option.map_some]
          exact congrArg some (by omega)
    · have hcontF : mapContains acc nm = false := Bool.eq_false_iff.mpr hcont
      simp only [hcontF, Bool.false_eq_true, ↓reduceIte]
      rw [buildSlotIndexAux_get rest (mapSet acc nm k) (k + 1) key]
      by_cases hkeyNm : key = nm
      · subst hkeyNm
        have haccNone : mapGet acc key = none := (mapContains_eq_false_iff acc key).mp hcontF
        rw [mapGet_set_same, haccNone]
        simp [linFindIdx]
      · rw [mapGet_set_ne acc nm key k hkeyNm]
        cases hacc : mapGet acc key with
        | some i => rfl
        | none =>
          have hbeq : (key == nm) = false := beq_false_of_ne hkeyNm
          simp only [linFindIdx, hbeq, Bool.false_eq_true, ↓reduceIte]
          cases linFindIdx rest key with
          | none => rfl
          | some j =>
            simp only [Option.map_some]
            exact congrArg some (by omega)

/-- Exact first-hit parity: `buildSlotIndex` agrees with `linFindIdx` on EVERY list (including duplicates). -/
theorem buildSlotIndex_exact (names : List Bytes) (key : Bytes) :
    mapGet (buildSlotIndex names) key = linFindIdx names key := by
  unfold buildSlotIndex
  rw [buildSlotIndexAux_get names mapEmpty 0 key]
  simp only [mapGet_empty]
  cases linFindIdx names key with
  | none => rfl
  | some j => simp

/-- Exact parity of `fastSlotIndexLookup` (covering both populated map and empty-map fallback). -/
theorem fastSlotIndexLookup_parity (names : List Bytes) (key : Bytes) :
    fastSlotIndexLookup (buildSlotIndex names) names key = linFindIdx names key := by
  unfold fastSlotIndexLookup
  by_cases hempty : (buildSlotIndex names).isEmpty = true
  · simp [hempty]
  · simp [hempty, buildSlotIndex_exact names key]

-- ============================================================================
-- Section 7: Stage 1 Lowering IR Determinism & `@cryptosafe` Isolation
-- ============================================================================

/-- Compact Low-ZIR instruction subset exercising extern calls, `.rodata` addresses,
    slot reads, and `@cryptosafe` stack wipes. -/
inductive LowerInst where
  | callExt (symIdx : Nat)
  | rodataAddr (off : Nat)
  | loadSlot (slotIdx : Option Nat)
  | wipe (vreg : Nat)
  deriving DecidableEq, Repr

/-- High-level lowering actions driven by `stage1_driver/lower_*.zed`. -/
inductive LowerAction where
  | emitExtCall (symName : Bytes)
  | emitStrLit (decoded : Bytes)
  | emitSlotRead (varName : Bytes)
  | emitWipe (vreg : Nat)
  deriving DecidableEq, Repr

/-- Fast `O(1)` map-indexed lowering state (mirrors `LowerSt`). -/
structure LowerStateFast where
  fnCount    : Nat
  exts       : FastInternTable
  rodata     : FastRodataPool
  loopVars   : List Bytes
  loopVarIdx : KeyMap Nat
  insts      : List LowerInst
  cryptosafe : Bool
  deriving Repr

/-- Reference `O(N)` linear-scan lowering state. -/
structure LowerStateLin where
  fnCount    : Nat
  extNames   : List Bytes
  rodata     : LinRodataPool
  loopVars   : List Bytes
  insts      : List LowerInst
  cryptosafe : Bool
  deriving Repr

def lowerStateFastInit (fnCount : Nat) (loopVars : List Bytes) (cryptosafe : Bool) : LowerStateFast :=
  { fnCount := fnCount
    exts := fastInternEmpty
    rodata := fastRodataEmpty
    loopVars := loopVars
    loopVarIdx := buildSlotIndex loopVars
    insts := []
    cryptosafe := cryptosafe }

def lowerStateLinInit (fnCount : Nat) (loopVars : List Bytes) (cryptosafe : Bool) : LowerStateLin :=
  { fnCount := fnCount
    extNames := []
    rodata := linRodataEmpty
    loopVars := loopVars
    insts := []
    cryptosafe := cryptosafe }

def lowerStepFast (st : LowerStateFast) (act : LowerAction) : LowerStateFast :=
  match act with
  | .emitExtCall nm =>
    let (exts', gsym) := fastExtIntern st.exts st.fnCount nm
    { st with exts := exts', insts := st.insts ++ [.callExt gsym] }
  | .emitStrLit dec =>
    let (rd', off) := fastRodataIntern st.rodata dec
    { st with rodata := rd', insts := st.insts ++ [.rodataAddr off] }
  | .emitSlotRead var =>
    let slot := fastSlotIndexLookup st.loopVarIdx st.loopVars var
    { st with insts := st.insts ++ [.loadSlot slot] }
  | .emitWipe v =>
    { st with insts := st.insts ++ [.wipe v] }

def lowerStepLin (st : LowerStateLin) (act : LowerAction) : LowerStateLin :=
  match act with
  | .emitExtCall nm =>
    let (exts', gsym) := linExtIntern st.extNames st.fnCount nm
    { st with extNames := exts', insts := st.insts ++ [.callExt gsym] }
  | .emitStrLit dec =>
    let (rd', off) := linRodataIntern st.rodata dec
    { st with rodata := rd', insts := st.insts ++ [.rodataAddr off] }
  | .emitSlotRead var =>
    let slot := linFindIdx st.loopVars var
    { st with insts := st.insts ++ [.loadSlot slot] }
  | .emitWipe v =>
    { st with insts := st.insts ++ [.wipe v] }

def lowerProgramFast (st : LowerStateFast) : List LowerAction → LowerStateFast
  | [] => st
  | a :: as => lowerProgramFast (lowerStepFast st a) as

def lowerProgramLin (st : LowerStateLin) : List LowerAction → LowerStateLin
  | [] => st
  | a :: as => lowerProgramLin (lowerStepLin st a) as

/-- Full bisimulation relation between `LowerStateFast` and `LowerStateLin`. -/
structure LowerStateRel (sf : LowerStateFast) (sl : LowerStateLin) : Prop where
  fnCount_eq    : sf.fnCount = sl.fnCount
  exts_wf       : FastInternWF sf.exts
  exts_eq       : sf.exts.names = sl.extNames
  rodata_rel    : RodataPoolRel sf.rodata sl.rodata
  loopVars_eq   : sf.loopVars = sl.loopVars
  loopVarIdx_eq : sf.loopVarIdx = buildSlotIndex sf.loopVars
  insts_eq      : sf.insts = sl.insts
  cryptosafe_eq : sf.cryptosafe = sl.cryptosafe

theorem lowerStateRel_init (fnCount : Nat) (loopVars : List Bytes) (cryptosafe : Bool) :
    LowerStateRel (lowerStateFastInit fnCount loopVars cryptosafe)
                  (lowerStateLinInit fnCount loopVars cryptosafe) where
  fnCount_eq := rfl
  exts_wf := fastInternEmpty_wf
  exts_eq := rfl
  rodata_rel := rodataPoolRel_empty
  loopVars_eq := rfl
  loopVarIdx_eq := rfl
  insts_eq := rfl
  cryptosafe_eq := rfl

theorem lowerStep_preserves_rel {sf : LowerStateFast} {sl : LowerStateLin}
    (hrel : LowerStateRel sf sl) (act : LowerAction) :
    LowerStateRel (lowerStepFast sf act) (lowerStepLin sl act) := by
  cases act with
  | emitExtCall nm =>
    simp only [lowerStepFast, lowerStepLin]
    have hstep := fastExtIntern_parity hrel.exts_wf sf.fnCount nm
    have hwf' : FastInternWF (fastExtIntern sf.exts sf.fnCount nm).1 := by
      unfold fastExtIntern
      exact fastInternStep_preserves_wf hrel.exts_wf nm
    refine
      { fnCount_eq := hrel.fnCount_eq
        exts_wf := hwf'
        exts_eq := by rw [hstep.1, hrel.exts_eq, hrel.fnCount_eq]
        rodata_rel := hrel.rodata_rel
        loopVars_eq := hrel.loopVars_eq
        loopVarIdx_eq := hrel.loopVarIdx_eq
        insts_eq := by rw [hrel.insts_eq, hstep.2, hrel.exts_eq, hrel.fnCount_eq]
        cryptosafe_eq := hrel.cryptosafe_eq }
  | emitStrLit dec =>
    simp only [lowerStepFast, lowerStepLin]
    have hstep := rodataIntern_step_parity hrel.rodata_rel dec
    refine
      { fnCount_eq := hrel.fnCount_eq
        exts_wf := hrel.exts_wf
        exts_eq := hrel.exts_eq
        rodata_rel := hstep.1
        loopVars_eq := hrel.loopVars_eq
        loopVarIdx_eq := hrel.loopVarIdx_eq
        insts_eq := by rw [hrel.insts_eq, hstep.2]
        cryptosafe_eq := hrel.cryptosafe_eq }
  | emitSlotRead var =>
    simp only [lowerStepFast, lowerStepLin]
    have hslot : fastSlotIndexLookup sf.loopVarIdx sf.loopVars var = linFindIdx sl.loopVars var := by
      rw [hrel.loopVarIdx_eq, fastSlotIndexLookup_parity sf.loopVars var, hrel.loopVars_eq]
    refine
      { fnCount_eq := hrel.fnCount_eq
        exts_wf := hrel.exts_wf
        exts_eq := hrel.exts_eq
        rodata_rel := hrel.rodata_rel
        loopVars_eq := hrel.loopVars_eq
        loopVarIdx_eq := hrel.loopVarIdx_eq
        insts_eq := by rw [hrel.insts_eq, hslot]
        cryptosafe_eq := hrel.cryptosafe_eq }
  | emitWipe v =>
    simp only [lowerStepFast, lowerStepLin]
    refine
      { fnCount_eq := hrel.fnCount_eq
        exts_wf := hrel.exts_wf
        exts_eq := hrel.exts_eq
        rodata_rel := hrel.rodata_rel
        loopVars_eq := hrel.loopVars_eq
        loopVarIdx_eq := hrel.loopVarIdx_eq
        insts_eq := by rw [hrel.insts_eq]
        cryptosafe_eq := hrel.cryptosafe_eq }

theorem lowerProgram_preserves_rel :
    ∀ (acts : List LowerAction) (sf : LowerStateFast) (sl : LowerStateLin),
      LowerStateRel sf sl →
      LowerStateRel (lowerProgramFast sf acts) (lowerProgramLin sl acts)
  | [], _, _, hrel => hrel
  | a :: as, sf, sl, hrel =>
    lowerProgram_preserves_rel as (lowerStepFast sf a) (lowerStepLin sl a) (lowerStep_preserves_rel hrel a)

/-- Full program lowering parity: `O(1)` map-indexed lowering emits identical Low-ZIR instructions,
    identical external symbol table, byte-for-byte identical `.rodata`, and identical `@cryptosafe`
    status as linear-scan lowering. -/
theorem lowerProgram_full_parity (fnCount : Nat) (loopVars : List Bytes) (cryptosafe : Bool)
    (acts : List LowerAction) :
    let sf := lowerProgramFast (lowerStateFastInit fnCount loopVars cryptosafe) acts
    let sl := lowerProgramLin (lowerStateLinInit fnCount loopVars cryptosafe) acts
    sf.insts = sl.insts ∧
    sf.exts.names = sl.extNames ∧
    sf.rodata.bytes = sl.rodata.bytes ∧
    sf.cryptosafe = sl.cryptosafe := by
  have hrel := lowerProgram_preserves_rel acts _ _ (lowerStateRel_init fnCount loopVars cryptosafe)
  exact ⟨hrel.insts_eq, hrel.exts_eq, hrel.rodata_rel.bytes_eq, hrel.cryptosafe_eq⟩

-- ============================================================================
-- Section 8: Constructive Negative-Control Counterexample / Refutation Theorems
-- ============================================================================

/-- Negative Control 1: Buggy C-string NUL-truncating interner vs. exact byte-length interner.
    `"a\0b"` (`[97, 0, 98]`) and `"a\0c"` (`[97, 0, 99]`) are distinct strings; a NUL-truncating
    interner unsoundly collapses them to the same index `0`, whereas `fastInternStep` and
    `fastRodataIntern` keep them strictly distinct. -/
def buggyNulTruncKey (bs : Bytes) : Bytes :=
  bs.takeWhile (fun b => b != (0 : UInt8))

def strA0B : Bytes := [97, 0, 98]
def strA0C : Bytes := [97, 0, 99]

theorem neg_ctrl_1_nul_truncation_collides_but_fast_intern_separates :
    strA0B ≠ strA0C ∧
    buggyNulTruncKey strA0B = buggyNulTruncKey strA0C ∧
    (let (t1, i1) := fastInternStep fastInternEmpty strA0B
     let (_, i2) := fastInternStep t1 strA0C
     i1 ≠ i2) ∧
    (let (r1, o1) := fastRodataIntern fastRodataEmpty strA0B
     let (_, o2) := fastRodataIntern r1 strA0C
     o1 ≠ o2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

/-- Negative Control 2: Hash-only interner (polynomial hash `h * 31 + b` without exact key equality)
    suffers a collision on `"Aa"` (`[65, 97]`) vs `"BB"` (`[66, 66]`) (`65*31+97 = 2112 = 66*31+66`),
    whereas `fastInternStep` and `fastRodataIntern` assign strictly distinct indices and offsets. -/
def poly31Hash (bs : Bytes) : Nat :=
  bs.foldl (fun h b => h * 31 + b.toNat) 0

def strAa : Bytes := [65, 97]
def strBB : Bytes := [66, 66]

theorem neg_ctrl_2_hash_only_collides_but_fast_intern_separates :
    strAa ≠ strBB ∧
    poly31Hash strAa = poly31Hash strBB ∧
    (let (t1, i1) := fastInternStep fastInternEmpty strAa
     let (_, i2) := fastInternStep t1 strBB
     i1 ≠ i2) ∧
    (let (r1, o1) := fastRodataIntern fastRodataEmpty strAa
     let (_, o2) := fastRodataIntern r1 strBB
     o1 ≠ o2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

/-- Negative Control 3: Last-write-wins slot index builder breaks linear-scan first-hit semantics
    on duplicate slot names `["x", "x"]`, whereas `buildSlotIndex` matches `linFindIdx`. -/
def buggyLastWriteSlotIndexAux (acc : KeyMap Nat) (k : Nat) : List Bytes → KeyMap Nat
  | [] => acc
  | nm :: rest => buggyLastWriteSlotIndexAux (mapSet acc nm k) (k + 1) rest

def buggyLastWriteSlotIndex (names : List Bytes) : KeyMap Nat :=
  buggyLastWriteSlotIndexAux mapEmpty 0 names

def symX : Bytes := [120]

theorem neg_ctrl_3_last_write_slot_index_refuted :
    mapGet (buggyLastWriteSlotIndex [symX, symX]) symX ≠ linFindIdx [symX, symX] symX ∧
    mapGet (buildSlotIndex [symX, symX]) symX = linFindIdx [symX, symX] symX := by
  constructor <;> decide

/-- Negative Control 4: Omitting `fnCount` offset in external symbol indexing causes external
    symbol `0` to collide with defined function `0` (when `fnCount > 0`), whereas `fastExtIntern`
    strictly separates external symbols (`≥ fnCount`) from defined functions (`< fnCount`). -/
def buggyExtInternNoOffset (tbl : FastInternTable) (name : Bytes) : FastInternTable × Nat :=
  fastInternStep tbl name

theorem neg_ctrl_4_missing_fn_count_offset_collides_with_defined_fn :
    let fnCount := 12842
    let symAlloc : Bytes := [122, 101, 100, 95, 115, 49, 95, 97, 108, 108, 111, 99]
    (buggyExtInternNoOffset fastInternEmpty symAlloc).2 < fnCount ∧
    fnCount ≤ (fastExtIntern fastInternEmpty fnCount symAlloc).2 := by
  constructor <;> decide

-- ============================================================================
-- Section 9: Master Soundness Theorem & Kernel Axiom Audit
-- ============================================================================

/-- Master soundness theorem for `stage1_driver` `O(1)` map-indexed extern, `.rodata`, and slot
    interning vs. linear scan. -/
theorem stage1_lower_fast_ext_intern_master_sound
    (fnCount : Nat) (loopVars : List Bytes) (cryptosafe : Bool)
    (extStream strStream : List Bytes) (acts : List LowerAction) :
    -- 1. External symbol trace parity & zero-duplicate well-formedness
    ((fastExtTrace fastInternEmpty fnCount extStream).1.names =
       (linExtTrace [] fnCount extStream).1 ∧
     (fastExtTrace fastInternEmpty fnCount extStream).2 =
       (linExtTrace [] fnCount extStream).2 ∧
     (fastExtTrace fastInternEmpty fnCount extStream).1.names.Nodup) ∧
    -- 2. `.rodata` string pool trace parity (byte-for-byte & offset-for-offset) & 8-byte alignment
    ((fastRodataTrace fastRodataEmpty strStream).1.bytes =
       (linRodataTrace linRodataEmpty strStream).1.bytes ∧
     (fastRodataTrace fastRodataEmpty strStream).2 =
       (linRodataTrace linRodataEmpty strStream).2 ∧
     (fastRodataTrace fastRodataEmpty strStream).1.bytes.length % 8 = 0) ∧
    -- 3. `O(1)` slot-index exact first-hit parity for every key
    (∀ key : Bytes,
      fastSlotIndexLookup (buildSlotIndex loopVars) loopVars key = linFindIdx loopVars key) ∧
    -- 4. Full Stage 1 lowering IR parity (instructions, externs, `.rodata`, `@cryptosafe`)
    (let sf := lowerProgramFast (lowerStateFastInit fnCount loopVars cryptosafe) acts
     let sl := lowerProgramLin (lowerStateLinInit fnCount loopVars cryptosafe) acts
     sf.insts = sl.insts ∧
     sf.exts.names = sl.extNames ∧
     sf.rodata.bytes = sl.rodata.bytes ∧
     sf.cryptosafe = sl.cryptosafe) := by
  have hext := fastExtTrace_parity extStream fastInternEmpty fnCount fastInternEmpty_wf
  have hextNodup : (fastExtTrace fastInternEmpty fnCount extStream).1.names.Nodup := by
    have hwf : ∀ (nms : List Bytes) (tbl : FastInternTable),
        FastInternWF tbl → FastInternWF (fastExtTrace tbl fnCount nms).1 := by
      intro nms
      induction nms with
      | nil => intro tbl h; exact h
      | cons nm rest ih =>
        intro tbl h
        exact ih _ (fastInternStep_preserves_wf h nm)
    exact (hwf extStream fastInternEmpty fastInternEmpty_wf).nodup
  have hrd := rodataIntern_trace_parity strStream fastRodataEmpty linRodataEmpty rodataPoolRel_empty
  have hlow := lowerProgram_full_parity fnCount loopVars cryptosafe acts
  exact ⟨⟨hext.1, hext.2, hextNodup⟩,
         ⟨hrd.2.1, hrd.2.2, hrd.1.len_aligned⟩,
         fun key => fastSlotIndexLookup_parity loopVars key,
         hlow⟩

end ZedVerify.Stage1LowerFastExtInternSound

#print axioms ZedVerify.Stage1LowerFastExtInternSound.stage1_lower_fast_ext_intern_master_sound
#print axioms ZedVerify.Stage1LowerFastExtInternSound.neg_ctrl_1_nul_truncation_collides_but_fast_intern_separates
#print axioms ZedVerify.Stage1LowerFastExtInternSound.neg_ctrl_2_hash_only_collides_but_fast_intern_separates
#print axioms ZedVerify.Stage1LowerFastExtInternSound.neg_ctrl_3_last_write_slot_index_refuted
#print axioms ZedVerify.Stage1LowerFastExtInternSound.neg_ctrl_4_missing_fn_count_offset_collides_with_defined_fn
