/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Dense Consecutive-Integer-Key Display Map & Bijective `.inv` Lookup Soundness
  (CLAUDE_AUDIT S87)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler & runtime)
  Module: verify/lean/DenseIntMapNotFoundTagSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/rt_shim.c (`s1_map_get`, `s1_map_index_get`,
        `s1_map_mark_display`, `s1_map_invert`, `S1_MAP_FLAG_DISPLAY`)
    - zed/selfhost/stage1_driver/lower_surface.zed (`lower_map_index`)
    - zed/selfhost/stage1_driver/lower_rt_coll.zed (`s1_map_invert` lowering)
    - zed/selfhost/check/bimap.zed (`check_dup_bimap_entries`, `try_check_bimap_field`)
    - zed/selfhost/check/coll_ops.zed (`#notFound` on `Map`/`Morphism`/`Set`,
        `#outOfBounds` on `Array`/`Bytes`/`Range`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Tagged Runtime Words (`S1Word`), Atom Tags, & Tag Separation
    Part 2 — Sparse Integer-Key Map Semantics & `s1_map_index_get` Tag Contract
    Part 3 — Dense Consecutive-Integer-Key Display Map Semantics & Sparse Bisimulation
    Part 4 — Unified Runtime Map Representation & Uniform `#notFound` Guarantee
    Part 5 — Bijective Map (`BiIntMap`) & `.inv` Lookup / Dense-Inverse Soundness
    Part 6 — Master S87 Soundness Theorem
    Part 7 — Concrete Negative-Control Refutations (6 `¬ ...` counterexample theorems)
    Part 8 — Executable `rfl` / `decide` Witnesses (6 witnesses)
    Part 9 — `#print axioms` Kernel Trust Verification
-/

namespace ZedVerify.DenseIntMapNotFoundTagSound

-- ============================================================================
-- Part 1: Tagged Runtime Words (`S1Word`), Atom Tags, & Tag Separation
-- ============================================================================

abbrev TagId := Nat
abbrev Payload := Int

/-- Runtime atom-tag environment assigning distinct non-zero tags to `#notFound`
    and `#outOfBounds`, while tag `0` denotes an untagged/hit value payload. -/
structure TagEnv where
  nfTag : TagId
  oobTag : TagId
  deriving DecidableEq, Repr

/-- Well-formedness of a tag environment: `#notFound` and `#outOfBounds` are
    non-zero and strictly distinct (`atom_tag_id("notFound") ≠ atom_tag_id("outOfBounds")`). -/
def TagEnv.WellFormed (env : TagEnv) : Prop :=
  env.nfTag ≠ 0 ∧ env.oobTag ≠ 0 ∧ env.nfTag ≠ env.oobTag

/-- Runtime 2-word tagged value matching `S1Word { int64_t tag; int64_t val; }`
    in `zed/selfhost/stage1_driver/rt_shim.c`. -/
structure S1Word where
  tag : TagId
  payload : Payload
  deriving DecidableEq, Repr

/-- Successful lookup hit (`tag = 0`, carrying the mapped value payload). -/
def S1Word.ok (v : Payload) : S1Word :=
  { tag := 0, payload := v }

/-- Uniform missing-key failure word (`#notFound`, payload `0`). -/
def S1Word.notFound (env : TagEnv) : S1Word :=
  { tag := env.nfTag, payload := 0 }

/-- Sequence out-of-bounds failure word (`#outOfBounds`, payload `0`). -/
def S1Word.outOfBounds (env : TagEnv) : S1Word :=
  { tag := env.oobTag, payload := 0 }

/-- Models a caller's `else #notFound -> ...` / `match ... { #notFound -> ... }`
    tag-dispatch predicate. -/
def matchesNotFoundBranch (env : TagEnv) (w : S1Word) : Bool :=
  w.tag == env.nfTag

/-- Theorem 1: In any well-formed tag environment, `#notFound` is strictly
    distinct from `#outOfBounds`. -/
theorem notFound_ne_outOfBounds (env : TagEnv) (hwf : env.WellFormed) :
    S1Word.notFound env ≠ S1Word.outOfBounds env := by
  intro h
  have htag : env.nfTag = env.oobTag := congrArg S1Word.tag h
  exact hwf.2.2 htag

/-- Theorem 2: In any well-formed tag environment, `#notFound` is strictly
    distinct from any successful hit `S1Word.ok v`. -/
theorem notFound_ne_ok (env : TagEnv) (hwf : env.WellFormed) (v : Payload) :
    S1Word.notFound env ≠ S1Word.ok v := by
  intro h
  have htag : env.nfTag = 0 := congrArg S1Word.tag h
  exact hwf.1 htag

/-- Theorem 3: In any well-formed tag environment, `#notFound` is strictly
    distinct from untagged scalar `0` (`S1Word.ok 0`). -/
theorem notFound_ne_scalar_zero (env : TagEnv) (hwf : env.WellFormed) :
    S1Word.notFound env ≠ S1Word.ok 0 :=
  notFound_ne_ok env hwf 0

/-- Theorem 4: `#notFound` always matches the caller's `#notFound` handler branch. -/
theorem notFound_matches_branch (env : TagEnv) :
    matchesNotFoundBranch env (S1Word.notFound env) = true := by
  simp [matchesNotFoundBranch, S1Word.notFound]

/-- Theorem 5: `#outOfBounds` never matches the caller's `#notFound` handler branch. -/
theorem outOfBounds_fails_notFound_branch (env : TagEnv) (hwf : env.WellFormed) :
    matchesNotFoundBranch env (S1Word.outOfBounds env) = false := by
  simp only [matchesNotFoundBranch, S1Word.outOfBounds, beq_eq_false_iff_ne]
  exact Ne.symm hwf.2.2

/-- Theorem 6: Untagged scalar `0` never matches the caller's `#notFound` handler branch. -/
theorem scalar_zero_fails_notFound_branch (env : TagEnv) (hwf : env.WellFormed) :
    matchesNotFoundBranch env (S1Word.ok 0) = false := by
  simp only [matchesNotFoundBranch, S1Word.ok, beq_eq_false_iff_ne]
  exact Ne.symm hwf.1

-- ============================================================================
-- Part 2: Sparse Integer-Key Map Semantics & `s1_map_index_get` Tag Contract
-- ============================================================================

/-- Reference association-list lookup for sparse integer-key maps. -/
def sparseFind : List (Int × Payload) → Int → Option Payload
  | [], _ => none
  | (k', v) :: rest, k => if k == k' then some v else sparseFind rest k

/-- Sparse integer-key map carrying the `S1_MAP_FLAG_DISPLAY` metadata bit. -/
structure SparseIntMap where
  entries : List (Int × Payload)
  isDisplay : Bool := false
  deriving DecidableEq, Repr

/-- Boolean membership test matching `s1_map_contains`. -/
def sparseContains (m : SparseIntMap) (k : Int) : Bool :=
  (sparseFind m.entries k).isSome

/-- Tagged lookup matching `s1_map_get(m_ptr, k, kkind, nf_tag)`. -/
def sparseLookup (env : TagEnv) (m : SparseIntMap) (k : Int) : S1Word :=
  match sparseFind m.entries k with
  | some v => S1Word.ok v
  | none => S1Word.notFound env

/-- Tagged indexing matching `s1_map_index_get(m_ptr, k, kkind, oob_tag, nf_tag)`,
    which ignores `oobTag` and delegates directly to `s1_map_get`. -/
def sparseIndexGet (env : TagEnv) (m : SparseIntMap) (k : Int) (_oobTag : TagId) : S1Word :=
  sparseLookup env m k

/-- Marks a sparse map with `S1_MAP_FLAG_DISPLAY` (matching `s1_map_mark_display`). -/
def sparseMarkDisplay (m : SparseIntMap) : SparseIntMap :=
  { m with isDisplay := true }

/-- Theorem 7: Present keys in a sparse map return `S1Word.ok v`. -/
theorem sparseLookup_hit (env : TagEnv) (m : SparseIntMap) (k : Int) (v : Payload)
    (h : sparseFind m.entries k = some v) :
    sparseLookup env m k = S1Word.ok v := by
  simp [sparseLookup, h]

/-- Theorem 8: Missing keys in a sparse map always return `S1Word.notFound env`. -/
theorem sparseLookup_miss_returns_notFound (env : TagEnv) (m : SparseIntMap) (k : Int)
    (h : sparseFind m.entries k = none) :
    sparseLookup env m k = S1Word.notFound env := by
  simp [sparseLookup, h]

/-- Theorem 9: Missing keys in a sparse map never return `#outOfBounds`. -/
theorem sparseLookup_miss_never_outOfBounds (env : TagEnv) (hwf : env.WellFormed)
    (m : SparseIntMap) (k : Int) (h : sparseFind m.entries k = none) :
    sparseLookup env m k ≠ S1Word.outOfBounds env := by
  rw [sparseLookup_miss_returns_notFound env m k h]
  exact notFound_ne_outOfBounds env hwf

/-- Theorem 10: Missing keys in a sparse map never return untagged scalar `0`. -/
theorem sparseLookup_miss_never_scalar_zero (env : TagEnv) (hwf : env.WellFormed)
    (m : SparseIntMap) (k : Int) (h : sparseFind m.entries k = none) :
    sparseLookup env m k ≠ S1Word.ok 0 := by
  rw [sparseLookup_miss_returns_notFound env m k h]
  exact notFound_ne_scalar_zero env hwf

/-- Theorem 11: Setting `S1_MAP_FLAG_DISPLAY` does not alter sparse lookup results. -/
theorem sparseLookup_display_flag_invariant (env : TagEnv) (m : SparseIntMap) (k : Int) :
    sparseLookup env (sparseMarkDisplay m) k = sparseLookup env m k := by
  rfl

/-- Theorem 12: `sparseIndexGet` is completely invariant to the ignored `oobTag` argument. -/
theorem sparseIndexGet_ignores_oobTag (env : TagEnv) (m : SparseIntMap) (k : Int)
    (oob1 oob2 : TagId) :
    sparseIndexGet env m k oob1 = sparseIndexGet env m k oob2 := by
  rfl

-- ============================================================================
-- Part 3: Dense Consecutive-Integer-Key Display Map & Sparse Bisimulation
-- ============================================================================

/-- Dense consecutive-integer-key display map storing values in a contiguous table
    indexed by `k - base` for `base ≤ k < base + values.length`. -/
structure DenseIntMap where
  base : Int
  values : List Payload
  isDisplay : Bool := true
  deriving DecidableEq, Repr

/-- Exact in-range domain predicate for a dense consecutive-integer map. -/
def DenseIntMap.inRange (d : DenseIntMap) (k : Int) : Prop :=
  d.base ≤ k ∧ k < d.base + (d.values.length : Int)

/-- Executable boolean membership test for a dense consecutive-integer map. -/
def denseContains (d : DenseIntMap) (k : Int) : Bool :=
  decide (d.base ≤ k ∧ k < d.base + (d.values.length : Int))

/-- Sound executable lookup on a dense consecutive-integer-key display map:
    in-range keys return `S1Word.ok values[k - base]`; any out-of-range key
    (below `base` or at/above `base + len`) returns `S1Word.notFound env`. -/
def denseLookup (env : TagEnv) (d : DenseIntMap) (k : Int) : S1Word :=
  if d.base ≤ k then
    match d.values[(k - d.base).toNat]? with
    | some v => S1Word.ok v
    | none => S1Word.notFound env
  else
    S1Word.notFound env

/-- Converts a dense table starting at `b` into its canonical consecutive sparse entry list. -/
def denseEntries : Int → List Payload → List (Int × Payload)
  | _, [] => []
  | b, v :: vs => (b, v) :: denseEntries (b + 1) vs

/-- Canonical sparse map denotation of a `DenseIntMap`. -/
def DenseIntMap.toSparse (d : DenseIntMap) : SparseIntMap :=
  { entries := denseEntries d.base d.values, isDisplay := d.isDisplay }

/-- Theorem 13: In-range dense lookup returns the exact mapped value at index `(k - base).toNat`. -/
theorem denseLookup_inRange_exact (env : TagEnv) (d : DenseIntMap) (k : Int)
    (hr : d.inRange k) :
    ∃ (hidx : (k - d.base).toNat < d.values.length),
      denseLookup env d k = S1Word.ok (d.values[(k - d.base).toNat]'hidx) := by
  rcases hr with ⟨hlo, hhi⟩
  have hidx : (k - d.base).toNat < d.values.length := by omega
  refine ⟨hidx, ?_⟩
  simp [denseLookup, hlo, hidx]

/-- Theorem 14: Dense lookup strictly below `base` always returns `#notFound`. -/
theorem denseLookup_below_base_notFound (env : TagEnv) (d : DenseIntMap) (k : Int)
    (hlt : k < d.base) :
    denseLookup env d k = S1Word.notFound env := by
  have hnot : ¬ (d.base ≤ k) := by omega
  simp [denseLookup, hnot]

/-- Theorem 15: Dense lookup at or above `base + values.length` always returns `#notFound`. -/
theorem denseLookup_above_upper_notFound (env : TagEnv) (d : DenseIntMap) (k : Int)
    (hge : d.base + (d.values.length : Int) ≤ k) :
    denseLookup env d k = S1Word.notFound env := by
  by_cases hlo : d.base ≤ k
  · have hgeNat : d.values.length ≤ (k - d.base).toNat := by omega
    have hnone : d.values[(k - d.base).toNat]? = none := List.getElem?_eq_none hgeNat
    simp [denseLookup, hlo, hnone]
  · simp [denseLookup, hlo]

/-- Theorem 16: Any out-of-range key in a dense map returns `#notFound`. -/
theorem denseLookup_outOfRange_notFound (env : TagEnv) (d : DenseIntMap) (k : Int)
    (hout : ¬ d.inRange k) :
    denseLookup env d k = S1Word.notFound env := by
  by_cases hlo : d.base ≤ k
  · have hge : d.base + (d.values.length : Int) ≤ k := by
      unfold DenseIntMap.inRange at hout
      omega
    exact denseLookup_above_upper_notFound env d k hge
  · have hlt : k < d.base := by omega
    exact denseLookup_below_base_notFound env d k hlt

/-- Theorem 17: Missing-key lookup on a dense map never returns `#outOfBounds`. -/
theorem denseLookup_miss_never_outOfBounds (env : TagEnv) (hwf : env.WellFormed)
    (d : DenseIntMap) (k : Int) (hout : ¬ d.inRange k) :
    denseLookup env d k ≠ S1Word.outOfBounds env := by
  rw [denseLookup_outOfRange_notFound env d k hout]
  exact notFound_ne_outOfBounds env hwf

/-- Theorem 18: Missing-key lookup on a dense map never returns untagged scalar `0`. -/
theorem denseLookup_miss_never_scalar_zero (env : TagEnv) (hwf : env.WellFormed)
    (d : DenseIntMap) (k : Int) (hout : ¬ d.inRange k) :
    denseLookup env d k ≠ S1Word.ok 0 := by
  rw [denseLookup_outOfRange_notFound env d k hout]
  exact notFound_ne_scalar_zero env hwf

/-- Theorem 19: Structural correspondence between `sparseFind (denseEntries b vs) k`
    and indexed access `vs[(k - b).toNat]?`. -/
theorem denseEntries_find_eq (vs : List Payload) :
    ∀ (b k : Int),
      sparseFind (denseEntries b vs) k =
        if b ≤ k then vs[(k - b).toNat]? else none := by
  induction vs with
  | nil =>
    intro b k
    by_cases h : b ≤ k <;> simp [denseEntries, sparseFind, h]
  | cons v rest ih =>
    intro b k
    simp only [denseEntries, sparseFind]
    by_cases heq : k = b
    · subst heq
      simp
    · have hbeq : (k == b) = false := beq_eq_false_iff_ne.mpr heq
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (b + 1) k]
      by_cases hle : b ≤ k
      · have hle1 : b + 1 ≤ k := by omega
        have hpos : (k - b).toNat = (k - (b + 1)).toNat + 1 := by omega
        simp [hle, hle1, hpos]
      · have hnot1 : ¬ (b + 1 ≤ k) := by omega
        simp [hle, hnot1]

/-- Theorem 20 (Dense-Sparse Bisimulation): For EVERY key `k : Int` (in-range or
    out-of-range), `denseLookup env d k` is observationally identical to
    `sparseLookup env d.toSparse k`. -/
theorem dense_sparse_lookup_bisimulation (env : TagEnv) (d : DenseIntMap) (k : Int) :
    denseLookup env d k = sparseLookup env d.toSparse k := by
  unfold denseLookup sparseLookup DenseIntMap.toSparse
  rw [denseEntries_find_eq d.values d.base k]
  by_cases hlo : d.base ≤ k
  · simp [hlo]
  · simp [hlo]

-- ============================================================================
-- Part 4: Unified Runtime Map Representation & Uniform `#notFound` Guarantee
-- ============================================================================

/-- Unified runtime map value: either a sparse hash/tree map or a dense
    consecutive-integer-key display map. -/
inductive RuntimeMap where
  | sparse (m : SparseIntMap)
  | dense (d : DenseIntMap)
  deriving DecidableEq, Repr

/-- Unified membership predicate over `RuntimeMap`. -/
def runtimeMapContains : RuntimeMap → Int → Bool
  | .sparse m, k => sparseContains m k
  | .dense d, k => denseContains d k

/-- Unified `s1_map_index_get` dispatch across both sparse and dense maps,
    always ignoring `oobTag` and using `env.nfTag` for missing keys. -/
def runtimeMapIndexGet (env : TagEnv) (m : RuntimeMap) (k : Int) (_oobTag : TagId) : S1Word :=
  match m with
  | .sparse sm => sparseLookup env sm k
  | .dense dm => denseLookup env dm k

/-- Theorem 21: Absent-key lookup on ANY `RuntimeMap` (sparse or dense) ALWAYS
    returns `S1Word.notFound env`. -/
theorem runtimeMapIndexGet_absent_always_notFound (env : TagEnv) (m : RuntimeMap) (k : Int)
    (oobTag : TagId) (habs : runtimeMapContains m k = false) :
    runtimeMapIndexGet env m k oobTag = S1Word.notFound env := by
  cases m with
  | sparse sm =>
    simp only [runtimeMapContains, sparseContains, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at habs
    exact sparseLookup_miss_returns_notFound env sm k habs
  | dense dm =>
    simp only [runtimeMapContains, denseContains, decide_eq_false_iff_not] at habs
    exact denseLookup_outOfRange_notFound env dm k habs

/-- Theorem 22: Absent-key lookup on ANY `RuntimeMap` NEVER returns `#outOfBounds`. -/
theorem runtimeMapIndexGet_absent_never_outOfBounds (env : TagEnv) (hwf : env.WellFormed)
    (m : RuntimeMap) (k : Int) (oobTag : TagId) (habs : runtimeMapContains m k = false) :
    runtimeMapIndexGet env m k oobTag ≠ S1Word.outOfBounds env := by
  rw [runtimeMapIndexGet_absent_always_notFound env m k oobTag habs]
  exact notFound_ne_outOfBounds env hwf

/-- Theorem 23: Absent-key lookup on ANY `RuntimeMap` NEVER returns untagged scalar `0`. -/
theorem runtimeMapIndexGet_absent_never_scalar_zero (env : TagEnv) (hwf : env.WellFormed)
    (m : RuntimeMap) (k : Int) (oobTag : TagId) (habs : runtimeMapContains m k = false) :
    runtimeMapIndexGet env m k oobTag ≠ S1Word.ok 0 := by
  rw [runtimeMapIndexGet_absent_always_notFound env m k oobTag habs]
  exact notFound_ne_scalar_zero env hwf

/-- Theorem 24: Every absent-key lookup on ANY `RuntimeMap` satisfies the caller's
    `#notFound` branch dispatch predicate. -/
theorem runtimeMapIndexGet_absent_matches_branch (env : TagEnv) (m : RuntimeMap) (k : Int)
    (oobTag : TagId) (habs : runtimeMapContains m k = false) :
    matchesNotFoundBranch env (runtimeMapIndexGet env m k oobTag) = true := by
  rw [runtimeMapIndexGet_absent_always_notFound env m k oobTag habs]
  exact notFound_matches_branch env

-- ============================================================================
-- Part 5: Bijective Map (`BiIntMap`) & `.inv` Lookup / Dense-Inverse Soundness
-- ============================================================================

/-- Swaps every `(k, v)` pair to `(v, k)`, mirroring `s1_m_inv_walk` in `rt_shim.c`. -/
def invertEntries (es : List (Int × Int)) : List (Int × Int) :=
  es.map (fun p => (p.2, p.1))

/-- Bijective integer map enforcing duplicate-free keys and duplicate-free values
    (mirroring `check_dup_bimap_entries` in `zed/selfhost/check/bimap.zed`),
    plus the `S1_MAP_FLAG_DISPLAY` metadata flag. -/
structure BiIntMap where
  entries : List (Int × Int)
  isDisplay : Bool := false
  keyUnique : (entries.map Prod.fst).Nodup
  valUnique : (entries.map Prod.snd).Nodup

/-- View a `BiIntMap` as a `SparseIntMap`. -/
def BiIntMap.toSparse (bm : BiIntMap) : SparseIntMap :=
  { entries := bm.entries, isDisplay := bm.isDisplay }

/-- Theorem 25: `invertEntries` is strictly involutive. -/
theorem invertEntries_involutive (es : List (Int × Int)) :
    invertEntries (invertEntries es) = es := by
  induction es with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp [invertEntries] at ih ⊢
    exact ih

/-- Helper: keys of `invertEntries es` equal values of `es`. -/
theorem invertEntries_map_fst (es : List (Int × Int)) :
    (invertEntries es).map Prod.fst = es.map Prod.snd := by
  simp [invertEntries]

/-- Helper: values of `invertEntries es` equal keys of `es`. -/
theorem invertEntries_map_snd (es : List (Int × Int)) :
    (invertEntries es).map Prod.snd = es.map Prod.fst := by
  simp [invertEntries]

/-- Bijective inverse `.inv` operation preserving `isDisplay` (mirroring `was_disp`
    propagation in `s1_map_invert` in `rt_shim.c`). -/
def BiIntMap.inv (bm : BiIntMap) : BiIntMap where
  entries := invertEntries bm.entries
  isDisplay := bm.isDisplay
  keyUnique := by
    rw [invertEntries_map_fst]
    exact bm.valUnique
  valUnique := by
    rw [invertEntries_map_snd]
    exact bm.keyUnique

/-- Theorem 26: `.inv` is strictly involutive on `BiIntMap`. -/
theorem biMap_inv_involutive (bm : BiIntMap) :
    bm.inv.inv = bm := by
  cases bm with
  | mk es disp hk hv =>
    simp only [BiIntMap.inv]
    congr 1
    exact invertEntries_involutive es

/-- Theorem 27: `.inv` preserves the `S1_MAP_FLAG_DISPLAY` metadata bit. -/
theorem biMap_inv_preserves_display (bm : BiIntMap) :
    bm.inv.isDisplay = bm.isDisplay := by
  rfl

/-- Helper: If `sparseFind es k = some v`, then `(k, v) ∈ es`. -/
theorem mem_of_sparseFind_eq_some :
    ∀ (es : List (Int × Payload)) (k : Int) (v : Payload),
      sparseFind es k = some v → (k, v) ∈ es
  | [], _, _, h => by simp [sparseFind] at h
  | (k', v') :: rest, k, v, h => by
    simp only [sparseFind] at h
    by_cases heq : k = k'
    · subst heq
      simp at h
      subst h
      exact List.mem_cons_self
    · have hbeq : (k == k') = false := beq_eq_false_iff_ne.mpr heq
      rw [hbeq] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (mem_of_sparseFind_eq_some rest k v h)

/-- Helper: If keys are duplicate-free and `(k, v) ∈ es`, then `sparseFind es k = some v`. -/
theorem sparseFind_eq_some_of_mem_nodup :
    ∀ (es : List (Int × Payload)) (k : Int) (v : Payload),
      (es.map Prod.fst).Nodup → (k, v) ∈ es → sparseFind es k = some v
  | [], _, _, _, hmem => by cases hmem
  | (k', v') :: rest, k, v, hnd, hmem => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hnotmem, hndRest⟩
    simp only [sparseFind]
    cases hmem with
    | head =>
      simp
    | tail _ htail =>
      have hne : k ≠ k' := by
        intro heq
        subst heq
        apply hnotmem
        exact List.mem_map.mpr ⟨(k, v), htail, rfl⟩
      have hbeq : (k == k') = false := beq_eq_false_iff_ne.mpr hne
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact sparseFind_eq_some_of_mem_nodup rest k v hndRest htail

/-- Helper: If no pair with key `k` is in `es`, then `sparseFind es k = none`. -/
theorem sparseFind_eq_none_of_not_mem :
    ∀ (es : List (Int × Payload)) (k : Int),
      (∀ v, (k, v) ∉ es) → sparseFind es k = none
  | [], _, _ => rfl
  | (k', v') :: rest, k, hnot => by
    have hne : k ≠ k' := by
      intro heq
      subst heq
      exact hnot v' List.mem_cons_self
    have hbeq : (k == k') = false := beq_eq_false_iff_ne.mpr hne
    simp only [sparseFind, hbeq, Bool.false_eq_true, ↓reduceIte]
    exact sparseFind_eq_none_of_not_mem rest k (fun v hm => hnot v (List.mem_cons_of_mem _ hm))

/-- Theorem 28 (Bijective Forward-to-Inverse Round-Trip): If `bm[k]` maps to `v`,
    then `bm.inv[v]` returns `S1Word.ok k`. -/
theorem biMap_forward_then_inv_roundtrip (env : TagEnv) (bm : BiIntMap) (k v : Int)
    (h : sparseFind bm.entries k = some v) :
    sparseLookup env bm.inv.toSparse v = S1Word.ok k := by
  have hmem : (k, v) ∈ bm.entries := mem_of_sparseFind_eq_some bm.entries k v h
  have hmemInv : (v, k) ∈ bm.inv.entries := by
    simp only [BiIntMap.inv, invertEntries]
    exact List.mem_map.mpr ⟨(k, v), hmem, rfl⟩
  have hfindInv : sparseFind bm.inv.entries v = some k :=
    sparseFind_eq_some_of_mem_nodup bm.inv.entries v k bm.inv.keyUnique hmemInv
  exact sparseLookup_hit env bm.inv.toSparse v k hfindInv

/-- Theorem 29 (Bijective Inverse-to-Forward Round-Trip): If `bm.inv[v]` maps to `k`,
    then `bm[k]` returns `S1Word.ok v`. -/
theorem biMap_inv_then_forward_roundtrip (env : TagEnv) (bm : BiIntMap) (v k : Int)
    (h : sparseFind bm.inv.entries v = some k) :
    sparseLookup env bm.toSparse k = S1Word.ok v := by
  have h1 := biMap_forward_then_inv_roundtrip env bm.inv v k h
  rw [biMap_inv_involutive] at h1
  exact h1

/-- Theorem 30 (Bijective `.inv` Missing-Key Soundness): Looking up any `v` absent
    from `bm`'s codomain on `bm.inv` ALWAYS returns `S1Word.notFound env`. -/
theorem biMap_inv_miss_returns_notFound (env : TagEnv) (bm : BiIntMap) (v : Int)
    (hmiss : ∀ k, (k, v) ∉ bm.entries) :
    sparseLookup env bm.inv.toSparse v = S1Word.notFound env := by
  have hnone : sparseFind bm.inv.entries v = none := by
    apply sparseFind_eq_none_of_not_mem
    intro k hmem
    simp only [BiIntMap.inv, invertEntries, List.mem_map] at hmem
    rcases hmem with ⟨⟨k', v'⟩, hm, hp⟩
    have hv : v' = v := congrArg Prod.fst hp
    have hk : k' = k := congrArg Prod.snd hp
    subst hv
    subst hk
    exact hmiss k' hm
  exact sparseLookup_miss_returns_notFound env bm.inv.toSparse v hnone

/-- Predicate asserting that a `DenseIntMap` faithfully realizes the inverse map `bm.inv`
    (e.g., when `bm`'s values form a consecutive integer range `base .. base + n - 1`). -/
def DenseRealizesInv (d : DenseIntMap) (bm : BiIntMap) : Prop :=
  ∀ v : Int, sparseFind d.toSparse.entries v = sparseFind bm.inv.entries v

/-- Theorem 31 (Dense `.inv` Exact Round-Trip & Uniform `#notFound` Soundness):
    When `bm.inv` is lowered to a dense consecutive-integer display map `d`:
    (a) every mapped `(k, v)` satisfies `denseLookup env d v = S1Word.ok k`,
    (b) every missing `v` returns `S1Word.notFound env`,
    (c) missing `v` NEVER returns `#outOfBounds` or untagged scalar `0`. -/
theorem dense_inv_soundness (env : TagEnv) (hwf : env.WellFormed)
    (bm : BiIntMap) (d : DenseIntMap) (hreal : DenseRealizesInv d bm) :
    (∀ k v, sparseFind bm.entries k = some v → denseLookup env d v = S1Word.ok k) ∧
    (∀ v, (∀ k, (k, v) ∉ bm.entries) →
      denseLookup env d v = S1Word.notFound env ∧
      denseLookup env d v ≠ S1Word.outOfBounds env ∧
      denseLookup env d v ≠ S1Word.ok 0) := by
  constructor
  · intro k v h
    rw [dense_sparse_lookup_bisimulation env d v]
    unfold sparseLookup
    rw [hreal v]
    exact biMap_forward_then_inv_roundtrip env bm k v h
  · intro v hmiss
    have hnf : denseLookup env d v = S1Word.notFound env := by
      rw [dense_sparse_lookup_bisimulation env d v]
      unfold sparseLookup
      rw [hreal v]
      exact biMap_inv_miss_returns_notFound env bm v hmiss
    refine ⟨hnf, ?_, ?_⟩
    · rw [hnf]; exact notFound_ne_outOfBounds env hwf
    · rw [hnf]; exact notFound_ne_scalar_zero env hwf

-- ============================================================================
-- Part 6: Master S87 Soundness Theorem
-- ============================================================================

/-- Theorem 32 (CLAUDE_AUDIT S87 Master Soundness Theorem):
    For any well-formed tag environment `env`, any sparse or dense runtime map `m`,
    any dense consecutive-integer display map `d`, and any bijective map `bm` whose
    `.inv` is realized by `dInv`:
    1. Dense lookup is observationally bisimilar to sparse lookup on all keys `k : Int`.
    2. In-range dense lookup returns the exact mapped value `S1Word.ok values[k - base]`.
    3. Every missing-key lookup on any sparse or dense map returns `S1Word.notFound env`,
       NEVER `S1Word.outOfBounds env` and NEVER untagged scalar `0`.
    4. Bijective `.inv` lowered to a dense map preserves exact round-trip hits and
       uniform `#notFound` misses. -/
theorem s87_dense_map_notfound_master_soundness
    (env : TagEnv) (hwf : env.WellFormed)
    (m : RuntimeMap) (d : DenseIntMap)
    (bm : BiIntMap) (dInv : DenseIntMap) (hreal : DenseRealizesInv dInv bm) :
    (∀ k, denseLookup env d k = sparseLookup env d.toSparse k) ∧
    (∀ k, d.inRange k →
      ∃ hidx : (k - d.base).toNat < d.values.length,
        denseLookup env d k = S1Word.ok (d.values[(k - d.base).toNat]'hidx)) ∧
    (∀ k oobTag, runtimeMapContains m k = false →
      runtimeMapIndexGet env m k oobTag = S1Word.notFound env ∧
      runtimeMapIndexGet env m k oobTag ≠ S1Word.outOfBounds env ∧
      runtimeMapIndexGet env m k oobTag ≠ S1Word.ok 0) ∧
    ((∀ k v, sparseFind bm.entries k = some v → denseLookup env dInv v = S1Word.ok k) ∧
     (∀ v, (∀ k, (k, v) ∉ bm.entries) →
       denseLookup env dInv v = S1Word.notFound env ∧
       denseLookup env dInv v ≠ S1Word.outOfBounds env ∧
       denseLookup env dInv v ≠ S1Word.ok 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    exact dense_sparse_lookup_bisimulation env d k
  · intro k hr
    exact denseLookup_inRange_exact env d k hr
  · intro k oobTag habs
    exact ⟨runtimeMapIndexGet_absent_always_notFound env m k oobTag habs,
           runtimeMapIndexGet_absent_never_outOfBounds env hwf m k oobTag habs,
           runtimeMapIndexGet_absent_never_scalar_zero env hwf m k oobTag habs⟩
  · exact dense_inv_soundness env hwf bm dInv hreal

-- ============================================================================
-- Part 7: Concrete Negative-Control Refutations (6 `¬ ...` counterexamples)
-- ============================================================================

/-- Concrete well-formed tag environment (`nfTag = 17`, `oobTag = 29`). -/
def sampleEnv : TagEnv := { nfTag := 17, oobTag := 29 }

/-- Concrete dense consecutive-integer display map `{ 0 -> 10, 1 -> 20, 2 -> 30 }`. -/
def sampleDense : DenseIntMap := { base := 0, values := [10, 20, 30], isDisplay := true }

/-- Concrete dense map whose valid value at key `0` is scalar `0` (`{ 0 -> 0, 1 -> 42 }`). -/
def sampleZeroValDense : DenseIntMap := { base := 0, values := [0, 42], isDisplay := true }

/-- Concrete bijective map `{ 100 <-> 0, 200 <-> 1, 300 <-> 2 }` whose `.inv` is dense. -/
def sampleBiMap : BiIntMap where
  entries := [(100, 0), (200, 1), (300, 2)]
  isDisplay := true
  keyUnique := by decide
  valUnique := by decide

/-- Dense table realizing `sampleBiMap.inv` (`{ 0 -> 100, 1 -> 200, 2 -> 300 }`). -/
def sampleInvDense : DenseIntMap := { base := 0, values := [100, 200, 300], isDisplay := true }

/-- Buggy S87 variant A: dense display map falls through to array-style `#outOfBounds`
    instead of `#notFound`. -/
def buggyDenseLookupOob (env : TagEnv) (d : DenseIntMap) (k : Int) : S1Word :=
  if d.base ≤ k then
    match d.values[(k - d.base).toNat]? with
    | some v => S1Word.ok v
    | none => S1Word.outOfBounds env
  else
    S1Word.outOfBounds env

/-- Buggy S87 variant B: dense display map returns untagged scalar `0` on miss,
    silently masquerading as a valid hit carrying payload `0`. -/
def buggyDenseLookupZero (d : DenseIntMap) (k : Int) : S1Word :=
  if d.base ≤ k then
    match d.values[(k - d.base).toNat]? with
    | some v => S1Word.ok v
    | none => S1Word.ok 0
  else
    S1Word.ok 0

/-- Buggy S87 variant C: `s1_map_index_get` forwards `oobTag` on dense maps instead
    of ignoring `oobTag` and returning `nfTag`. -/
def buggyIndexGetForwardsOob (d : DenseIntMap) (k : Int) (oobTag : TagId) : S1Word :=
  if d.base ≤ k then
    match d.values[(k - d.base).toNat]? with
    | some v => S1Word.ok v
    | none => { tag := oobTag, payload := 0 }
  else
    { tag := oobTag, payload := 0 }

/-- **Negative Control 1**: Returning `#outOfBounds` for an above-range key (`k = 3`)
    fails the uniform `#notFound` contract. -/
theorem neg_control_buggy_oob_above_upper_mismatch :
    ¬ (buggyDenseLookupOob sampleEnv sampleDense 3 = S1Word.notFound sampleEnv) := by
  decide

/-- **Negative Control 2**: Returning `#outOfBounds` for a below-base negative key
    (`k = -1`) fails the uniform `#notFound` contract. -/
theorem neg_control_buggy_oob_below_base_mismatch :
    ¬ (buggyDenseLookupOob sampleEnv sampleDense (-1) = S1Word.notFound sampleEnv) := by
  decide

/-- **Negative Control 3**: Returning `#outOfBounds` breaks dense-sparse observational
    bisimulation (sparse lookup yields `#notFound`, buggy dense lookup yields `#outOfBounds`). -/
theorem neg_control_buggy_oob_breaks_sparse_bisimulation :
    ¬ (∀ k : Int, buggyDenseLookupOob sampleEnv sampleDense k =
        sparseLookup sampleEnv sampleDense.toSparse k) := by
  intro h
  have h3 := h 3
  revert h3
  decide

/-- **Negative Control 4**: Returning `#outOfBounds` fails the caller's `else #notFound`
    tag-dispatch branch, causing a runtime tag mismatch / unhandled failure. -/
theorem neg_control_buggy_oob_fails_caller_notFound_branch :
    ¬ (matchesNotFoundBranch sampleEnv (buggyDenseLookupOob sampleEnv sampleDense 99) = true) := by
  decide

/-- **Negative Control 5**: Returning untagged scalar `0` on a missing key (`k = 5`)
    fails `#notFound` and collides indistinguishably with a legitimate `0` value at key `0`. -/
theorem neg_control_buggy_scalar_zero_collides_with_valid_hit :
    ¬ (buggyDenseLookupZero sampleZeroValDense 5 = S1Word.notFound sampleEnv) ∧
    buggyDenseLookupZero sampleZeroValDense 5 = buggyDenseLookupZero sampleZeroValDense 0 := by
  decide

/-- **Negative Control 6**: Forwarding `oobTag` on a dense `.inv` table (`sampleInvDense`)
    causes a tag mismatch against sparse `sampleBiMap.inv` on missing key `42`. -/
theorem neg_control_buggy_inv_dense_forwards_oob_mismatch :
    ¬ (buggyIndexGetForwardsOob sampleInvDense 42 sampleEnv.oobTag =
        sparseLookup sampleEnv sampleBiMap.inv.toSparse 42) := by
  decide

-- ============================================================================
-- Part 8: Executable `rfl` / `decide` Witnesses (6 witnesses)
-- ============================================================================

/-- Witness 1: Exact in-range hits on `sampleDense` (`0 -> 10`, `1 -> 20`, `2 -> 30`). -/
theorem witness_dense_in_range_hits :
    denseLookup sampleEnv sampleDense 0 = S1Word.ok 10 ∧
    denseLookup sampleEnv sampleDense 1 = S1Word.ok 20 ∧
    denseLookup sampleEnv sampleDense 2 = S1Word.ok 30 := by
  decide

/-- Witness 2: Out-of-range keys (`-1`, `3`, `100`) on `sampleDense` uniformly return `#notFound`. -/
theorem witness_dense_missing_keys_notFound :
    denseLookup sampleEnv sampleDense (-1) = S1Word.notFound sampleEnv ∧
    denseLookup sampleEnv sampleDense 3 = S1Word.notFound sampleEnv ∧
    denseLookup sampleEnv sampleDense 100 = S1Word.notFound sampleEnv := by
  decide

/-- Witness 3: Non-zero base dense display map (`base = 10`, values `[100, 200, 300]`)
    returns exact hits on `10..=12` and `#notFound` on `9` and `13`. -/
theorem witness_dense_nonzero_base_lookup :
    let d : DenseIntMap := { base := 10, values := [100, 200, 300], isDisplay := true }
    denseLookup sampleEnv d 9 = S1Word.notFound sampleEnv ∧
    denseLookup sampleEnv d 10 = S1Word.ok 100 ∧
    denseLookup sampleEnv d 11 = S1Word.ok 200 ∧
    denseLookup sampleEnv d 12 = S1Word.ok 300 ∧
    denseLookup sampleEnv d 13 = S1Word.notFound sampleEnv := by
  decide

/-- Witness 4: Concrete sparse-vs-dense agreement across negative, in-range, and upper keys. -/
theorem witness_sparse_dense_agreement :
    ([-5, -1, 0, 1, 2, 3, 10] : List Int).all
      (fun k => denseLookup sampleEnv sampleDense k ==
                sparseLookup sampleEnv sampleDense.toSparse k) = true := by
  rfl

/-- Witness 5: Bijective `.inv` round-trip hits and uniform `#notFound` miss on dense inverse. -/
theorem witness_bimap_inv_roundtrip_and_miss :
    sparseLookup sampleEnv sampleBiMap.toSparse 200 = S1Word.ok 1 ∧
    denseLookup sampleEnv sampleInvDense 1 = S1Word.ok 200 ∧
    sparseLookup sampleEnv sampleBiMap.inv.toSparse 1 = S1Word.ok 200 ∧
    denseLookup sampleEnv sampleInvDense 42 = S1Word.notFound sampleEnv ∧
    sparseLookup sampleEnv sampleBiMap.inv.toSparse 42 = S1Word.notFound sampleEnv := by
  decide

/-- Witness 6: Unified `runtimeMapIndexGet` ignores `oobTag` on both sparse and dense maps. -/
theorem witness_runtime_index_get_ignores_oob_tag :
    runtimeMapIndexGet sampleEnv (.dense sampleDense) 99 29 = S1Word.notFound sampleEnv ∧
    runtimeMapIndexGet sampleEnv (.dense sampleDense) 99 999 = S1Word.notFound sampleEnv ∧
    runtimeMapIndexGet sampleEnv (.sparse sampleDense.toSparse) 99 29 = S1Word.notFound sampleEnv := by
  exact ⟨rfl, rfl, rfl⟩

-- ============================================================================
-- Part 9: `#print axioms` Kernel Trust Verification
-- ============================================================================

#print axioms ZedVerify.DenseIntMapNotFoundTagSound.s87_dense_map_notfound_master_soundness
#print axioms ZedVerify.DenseIntMapNotFoundTagSound.dense_sparse_lookup_bisimulation
#print axioms ZedVerify.DenseIntMapNotFoundTagSound.denseLookup_inRange_exact
#print axioms ZedVerify.DenseIntMapNotFoundTagSound.denseLookup_outOfRange_notFound
#print axioms ZedVerify.DenseIntMapNotFoundTagSound.runtimeMapIndexGet_absent_always_notFound
#print axioms ZedVerify.DenseIntMapNotFoundTagSound.biMap_forward_then_inv_roundtrip
#print axioms ZedVerify.DenseIntMapNotFoundTagSound.dense_inv_soundness
#print axioms ZedVerify.DenseIntMapNotFoundTagSound.neg_control_buggy_oob_above_upper_mismatch
#print axioms ZedVerify.DenseIntMapNotFoundTagSound.neg_control_buggy_oob_breaks_sparse_bisimulation
#print axioms ZedVerify.DenseIntMapNotFoundTagSound.neg_control_buggy_scalar_zero_collides_with_valid_hit
#print axioms ZedVerify.DenseIntMapNotFoundTagSound.neg_control_buggy_inv_dense_forwards_oob_mismatch

end ZedVerify.DenseIntMapNotFoundTagSound
