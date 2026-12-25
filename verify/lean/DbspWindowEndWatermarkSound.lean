/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs (Issue #15):
  DBSP Event-Time Tumbling `.window(wsize, lateness)` and Sliding
  `.sliding_window(wsize, slide)` 3-Tuple `(start, end, ZSet)` Soundness,
  Monotonic Window-End Watermark Late-Drop, and Cancelled-Weight Bucket Omission

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/DbspWindowEndWatermarkSound.lean
  Related issue: GitHub Issue #15

  Complete zero-trust, zero-import formal proofs covering:

    Part 1 — Event Stream & Canonical Finite-Support Z-Set Algebra
      - `Event` 4-tuple `(ts, key, val, weight)` and `KV := Int × Int`
      - Canonical finite-support `ZSet := List (KV × Int)` with `zsetEval`, `zsetInsert`,
        and invariant `ZSetCanon` (`AllNonZero` + `NoDupKeys`)
      - Unconditional weight law `zsetEval_zsetInsert`
      - Exact zero-ZSet equivalence `zsetIsZero_iff_eval_zero` (for canonical Z-sets)
      - Exact weight cancellation (`+w` then `-w` yields empty/zero Z-set)

    Part 2 — Sorted Bucket Table & `(start, end, ZSet)` 3-Tuple Emission
      - `WindowTuple` (`wstart`, `wend`, `zset`) with `toTriple : Int × Int × ZSet`
      - Strictly ascending bucket map `bucketAdd` preserving `StrictlyAscending`,
        `ZSetCanon`, and exact per-bucket weight evaluation `bucketEval`
      - `finishBuckets wsize` emitting `(start, start + wsize, ZSet)` 3-tuples while
        omitting all cancelled-weight (`ZSet == 0`) buckets

    Part 3 — Euclidean Floor Division, Tumbling `.window(wsize, lateness)`,
             and Monotonic Window-End Watermark Late-Drop
      - `tumblingStart ts wsize := (ts / wsize) * wsize`,
        `tumblingEnd ts wsize := tumblingStart ts wsize + wsize`
      - Exact half-open containment `tumblingStart ts wsize ≤ ts < tumblingEnd ts wsize`
      - Uniqueness of floor-aligned tumbling windows
      - Monotonic `maxTs` and watermark `wm = max_ts - lateness`
      - Window-end late-drop `isLateDrop maxTs lateness (tumblingEnd ts wsize)`
        (`end ≤ max_ts - lateness`) NEVER drops any event in an open window (`end > wm`)
      - Closed windows stay closed under monotonic watermark progression
      - Full tumbling window soundness (`tumblingWindow_sound`):
        1. `wt.wend = wt.wstart + wsize`
        2. `wt.wstart ≤ ev.ts < wt.wend` for every event in `wt` (and every non-zero
           Z-set entry is witnessed by an accepted event in `[wt.wstart, wt.wend)`)
        3. Strictly ascending `wstart`
        4. Cancelled-weight buckets (`ZSet == 0`) cleanly omitted

    Part 4 — Sliding `.sliding_window(wsize, slide)` 3-Tuple Soundness
      - `slidingIndices ts wsize slide` enumerating `[⌊(ts - wsize + 1)/slide⌋, ⌊ts/slide⌋]`
      - Exact soundness & completeness: `j ∈ slidingIndices ts wsize slide ↔ j * slide ≤ ts < j * slide + wsize`
      - Exact per-window Z-set weight characterization `bucketEval_slidingAccum`
      - Full sliding window soundness (`slidingWindow_sound`):
        1. `wt.wend = wt.wstart + wsize`
        2. `wt.wstart ≤ ev.ts < wt.wend` for every event in `wt`
        3. Strictly ascending `wstart`
        4. Cancelled-weight buckets (`ZSet == 0`) cleanly omitted
      - Equivalence of `.sliding_window(wsize, wsize)` and tumbling bucket alignment

    Part 5 — Concrete Regression Witnesses & Fail-Closed Negative Controls
      - Concrete tumbling witness with out-of-order open-window event kept, closed-window
        late event dropped, and cancelled-weight bucket omitted
      - Concrete sliding witness matching Zed's test suite + cancelled-weight omission
      - Negative Control 1: Naive timestamp late-drop (`ts < max_ts - lateness`) wrongly
        drops an event belonging to an open window (`end > wm`)
      - Negative Control 2: Omitting the non-zero filter emits a cancelled-weight (`ZSet == 0`) bucket
      - Negative Control 3: Non-positive `wsize ≤ 0` makes `start ≤ ts < start + wsize` impossible

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/DbspWindowEndWatermarkSound.lean
-/

namespace ZedVerify.DbspWindowEndWatermarkSound

/-! ============================================================================
    Part 1: Event Stream & Canonical Finite-Support Z-Set Algebra
    ============================================================================ -/

/-- A 4-tuple event `(ts, key, val, weight)` in a Zed DBSP event-time stream. -/
structure Event where
  ts : Int
  key : Int
  val : Int
  weight : Int
  deriving Repr, DecidableEq

/-- A `(key, val)` pair stored in a window Z-set. -/
abbrev KV := Int × Int

/-- Extract the `(key, val)` pair of an event. -/
def Event.kv (ev : Event) : KV :=
  (ev.key, ev.val)

/-- Finite-support Z-set represented as an association list of `(KV, weight)` entries. -/
abbrev ZSet := List (KV × Int)

/-- Pointwise evaluation of a finite-support Z-set at key-value pair `q`. -/
def zsetEval (z : ZSet) (q : KV) : Int :=
  match z with
  | [] => 0
  | (p, w) :: rest => (if p = q then w else 0) + zsetEval rest q

/-- Canonical insertion of `(kv, w)` into a finite-support Z-set, coalescing equal keys
    and removing entries whose summed weight cancels to `0`. -/
def zsetInsert (z : ZSet) (kv : KV) (w : Int) : ZSet :=
  if w = 0 then z
  else
    match z with
    | [] => [(kv, w)]
    | (p, w0) :: rest =>
      if p = kv then
        let w' := w0 + w
        if w' = 0 then rest else (p, w') :: rest
      else
        (p, w0) :: zsetInsert rest kv w

/-- Decidable emptiness test for a canonical Z-set (`ZSet == 0`). -/
def zsetIsZero (z : ZSet) : Bool :=
  z.isEmpty

/-- Every stored entry in `z` has a non-zero integer weight. -/
def AllNonZero (z : ZSet) : Prop :=
  ∀ e ∈ z, e.2 ≠ 0

/-- No two entries in `z` share the same `KV` key. -/
def NoDupKeys {α β : Type} (xs : List (α × β)) : Prop :=
  (xs.map Prod.fst).Nodup

/-- Canonical Z-set invariant: all stored weights are non-zero and all keys are distinct. -/
structure ZSetCanon (z : ZSet) : Prop where
  nonZero : AllNonZero z
  noDup : NoDupKeys z

theorem zsetCanon_nil : ZSetCanon [] :=
  { nonZero := (fun _ h => nomatch h), noDup := List.nodup_nil }

theorem zsetEval_nil (q : KV) : zsetEval [] q = 0 := rfl

theorem zsetEval_eq_zero_of_not_mem {z : ZSet} {q : KV} (h : q ∉ z.map Prod.fst) :
    zsetEval z q = 0 := by
  induction z with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, w⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rcases h with ⟨hneq, hnot⟩
    have hne : p ≠ q := fun heq => hneq heq.symm
    simp [zsetEval, hne, ih hnot]

/-- Unconditional weight-addition law for `zsetInsert`. -/
theorem zsetEval_zsetInsert (z : ZSet) (kv : KV) (w : Int) (q : KV) :
    zsetEval (zsetInsert z kv w) q = zsetEval z q + (if kv = q then w else 0) := by
  by_cases hw : w = 0
  · subst hw
    unfold zsetInsert
    simp
  · induction z with
    | nil =>
      simp [zsetInsert, hw, zsetEval]
    | cons hd tl ih =>
      rcases hd with ⟨p, w0⟩
      simp only [zsetInsert, hw, ↓reduceIte]
      by_cases hp : p = kv
      · subst hp
        simp only [↓reduceIte]
        by_cases hsum : w0 + w = 0
        · simp only [hsum, ↓reduceIte, zsetEval]
          by_cases hq : p = q <;> simp [hq] <;> omega
        · simp only [hsum, ↓reduceIte, zsetEval]
          by_cases hq : p = q <;> simp [hq] <;> omega
      · simp only [hp, ↓reduceIte, zsetEval, ih]
        omega

theorem mem_map_fst_zsetInsert {z : ZSet} {kv q : KV} {w : Int}
    (h : q ∈ (zsetInsert z kv w).map Prod.fst) :
    q = kv ∨ q ∈ z.map Prod.fst := by
  by_cases hw : w = 0
  · subst hw
    unfold zsetInsert at h
    simp only [↓reduceIte] at h
    exact Or.inr h
  · induction z with
    | nil =>
      simp only [zsetInsert, hw, ↓reduceIte, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h
      exact Or.inl h
    | cons hd tl ih =>
      rcases hd with ⟨p, w0⟩
      simp only [zsetInsert, hw, ↓reduceIte] at h
      by_cases hp : p = kv
      · subst hp
        simp only [↓reduceIte] at h
        by_cases hsum : w0 + w = 0
        · simp only [hsum, ↓reduceIte] at h
          exact Or.inr (List.mem_cons_of_mem p h)
        · simp only [hsum, ↓reduceIte, List.map_cons, List.mem_cons] at h
          rcases h with rfl | htl
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem p htl)
      · simp only [hp, ↓reduceIte, List.map_cons, List.mem_cons] at h
        rcases h with rfl | htl
        · exact Or.inr (List.mem_cons_self ..)
        · rcases ih htl with rfl | hin
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem p hin)

theorem zsetCanon_zsetInsert {z : ZSet} (hz : ZSetCanon z) (kv : KV) (w : Int) :
    ZSetCanon (zsetInsert z kv w) := by
  by_cases hw : w = 0
  · subst hw
    unfold zsetInsert
    simpa using hz
  · induction z with
    | nil =>
      refine ⟨?_, ?_⟩
      · intro e he
        simp only [zsetInsert, hw, ↓reduceIte, List.mem_singleton] at he
        subst he
        exact hw
      · simp [zsetInsert, hw, NoDupKeys]
    | cons hd tl ih =>
      rcases hd with ⟨p, w0⟩
      have htl_nz : AllNonZero tl := fun e he => hz.nonZero e (List.mem_cons_of_mem _ he)
      have hnd := hz.noDup
      simp only [NoDupKeys, List.map_cons, List.nodup_cons] at hnd
      rcases hnd with ⟨hp_not_tl, htl_nd⟩
      have htl_canon : ZSetCanon tl := ⟨htl_nz, htl_nd⟩
      simp only [zsetInsert, hw, ↓reduceIte]
      by_cases hp : p = kv
      · subst hp
        simp only [↓reduceIte]
        by_cases hsum : w0 + w = 0
        · simp only [hsum, ↓reduceIte]
          exact htl_canon
        · simp only [hsum, ↓reduceIte]
          refine ⟨?_, ?_⟩
          · intro e he
            simp only [List.mem_cons] at he
            rcases he with rfl | he
            · exact hsum
            · exact htl_nz e he
          · simp [NoDupKeys, List.nodup_cons, hp_not_tl, htl_nd]
      · simp only [hp, ↓reduceIte]
        have hrec := ih htl_canon
        refine ⟨?_, ?_⟩
        · intro e he
          simp only [List.mem_cons] at he
          rcases he with rfl | he
          · exact hz.nonZero (p, w0) (List.mem_cons_self ..)
          · exact hrec.nonZero e he
        · simp only [NoDupKeys, List.map_cons, List.nodup_cons]
          refine ⟨?_, hrec.noDup⟩
          intro hmem
          rcases mem_map_fst_zsetInsert hmem with heq | htl_mem
          · exact hp heq
          · exact hp_not_tl htl_mem

/-- Exact equivalence: a canonical Z-set is empty (`zsetIsZero z = true`) if and only if
    its weight is `0` at every key-value pair. -/
theorem zsetIsZero_iff_eval_zero {z : ZSet} (hz : ZSetCanon z) :
    zsetIsZero z = true ↔ ∀ q : KV, zsetEval z q = 0 := by
  constructor
  · intro h q
    cases z with
    | nil => rfl
    | cons _ _ => simp [zsetIsZero] at h
  · intro hall
    cases z with
    | nil => rfl
    | cons hd tl =>
      rcases hd with ⟨p, w⟩
      have hw : w ≠ 0 := hz.nonZero (p, w) (List.mem_cons_self ..)
      have hnd := hz.noDup
      simp only [NoDupKeys, List.map_cons, List.nodup_cons] at hnd
      have htl0 : zsetEval tl p = 0 := zsetEval_eq_zero_of_not_mem hnd.1
      have hp0 := hall p
      simp only [zsetEval, ↓reduceIte, htl0, Int.add_zero] at hp0
      exact absurd hp0 hw

/-- Contrapositive: a non-empty canonical Z-set has at least one key with non-zero weight. -/
theorem exists_nonzero_of_not_zsetIsZero {z : ZSet} (hz : ZSetCanon z)
    (hne : zsetIsZero z = false) :
    ∃ q : KV, zsetEval z q ≠ 0 := by
  cases z with
  | nil => simp [zsetIsZero] at hne
  | cons hd tl =>
    rcases hd with ⟨p, w⟩
    have hw : w ≠ 0 := hz.nonZero (p, w) (List.mem_cons_self ..)
    have hnd := hz.noDup
    simp only [NoDupKeys, List.map_cons, List.nodup_cons] at hnd
    have htl0 : zsetEval tl p = 0 := zsetEval_eq_zero_of_not_mem hnd.1
    refine ⟨p, ?_⟩
    simp [zsetEval, htl0, hw]

/-- Inserting `(kv, w)` and then `(kv, -w)` into the empty Z-set cancels cleanly to `[]`. -/
theorem zsetInsert_cancel_empty (kv : KV) (w : Int) :
    zsetIsZero (zsetInsert (zsetInsert [] kv w) kv (-w)) = true := by
  have hc : ZSetCanon (zsetInsert (zsetInsert [] kv w) kv (-w)) :=
    zsetCanon_zsetInsert (zsetCanon_zsetInsert zsetCanon_nil kv w) kv (-w)
  rw [zsetIsZero_iff_eval_zero hc]
  intro q
  rw [zsetEval_zsetInsert, zsetEval_zsetInsert, zsetEval_nil]
  by_cases hq : kv = q <;> simp [hq] <;> omega

/-! ============================================================================
    Part 2: Sorted Bucket Table & `(start, end, ZSet)` 3-Tuple Emission
    ============================================================================ -/

/-- Emitted DBSP window 3-tuple `(start, end, ZSet)`. -/
structure WindowTuple where
  wstart : Int
  wend : Int
  zset : ZSet
  deriving Repr, DecidableEq

/-- Projection to a raw Lean 3-tuple `(start, end, ZSet)`. -/
def WindowTuple.toTriple (wt : WindowTuple) : Int × Int × ZSet :=
  (wt.wstart, wt.wend, wt.zset)

/-- Strictly ascending predicate on a list of integers. -/
def StrictlyAscending (xs : List Int) : Prop :=
  xs.Pairwise (· < ·)

/-- Accumulator bucket map associating window starts `wstart` to canonical Z-sets. -/
abbrev BucketMap := List (Int × ZSet)

/-- Ordered insertion into a bucket map, maintaining strictly ascending window starts. -/
def bucketAdd (bs : BucketMap) (bstart : Int) (kv : KV) (w : Int) : BucketMap :=
  match bs with
  | [] => [(bstart, zsetInsert [] kv w)]
  | (s, z) :: rest =>
    if bstart < s then
      (bstart, zsetInsert [] kv w) :: (s, z) :: rest
    else if bstart = s then
      (s, zsetInsert z kv w) :: rest
    else
      (s, z) :: bucketAdd rest bstart kv w

/-- Pointwise evaluation of a bucket map at window start `s` and key-value `q`. -/
def bucketEval (bs : BucketMap) (s : Int) (q : KV) : Int :=
  match bs with
  | [] => 0
  | (s0, z) :: rest => (if s0 = s then zsetEval z q else 0) + bucketEval rest s q

/-- Finalize buckets into `(start, start + wsize, ZSet)` 3-tuples, omitting any
    bucket whose net Z-set has cancelled to `0`. -/
def finishBuckets (wsize : Int) (bs : BucketMap) : List WindowTuple :=
  (bs.filter (fun b => !zsetIsZero b.2)).map (fun b =>
    { wstart := b.1, wend := b.1 + wsize, zset := b.2 })

/-- Evaluation of an emitted window list at window start `s` and key-value `q`. -/
def windowsEval (ws : List WindowTuple) (s : Int) (q : KV) : Int :=
  match ws with
  | [] => 0
  | wt :: rest => (if wt.wstart = s then zsetEval wt.zset q else 0) + windowsEval rest s q

/-- Well-formedness invariant on a `BucketMap`: strictly ascending starts and canonical Z-sets. -/
structure BucketWF (bs : BucketMap) : Prop where
  asc : StrictlyAscending (bs.map Prod.fst)
  canon : ∀ b ∈ bs, ZSetCanon b.2

theorem bucketWF_nil : BucketWF [] :=
  { asc := List.Pairwise.nil, canon := fun _ h => nomatch h }

theorem mem_map_fst_bucketAdd {bs : BucketMap} {bstart s : Int} {kv : KV} {w : Int}
    (h : s ∈ (bucketAdd bs bstart kv w).map Prod.fst) :
    s = bstart ∨ s ∈ bs.map Prod.fst := by
  induction bs with
  | nil =>
    simp only [bucketAdd, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at h
    exact Or.inl h
  | cons hd tl ih =>
    rcases hd with ⟨s0, z0⟩
    simp only [bucketAdd] at h
    by_cases hlt : bstart < s0
    · simp only [hlt, ↓reduceIte, List.map_cons, List.mem_cons] at h
      rcases h with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons.mpr hrest)
    · simp only [hlt, ↓reduceIte] at h
      by_cases heq : bstart = s0
      · simp only [heq, ↓reduceIte, List.map_cons, List.mem_cons] at h
        exact Or.inr (List.mem_cons.mpr h)
      · simp only [heq, ↓reduceIte, List.map_cons, List.mem_cons] at h
        rcases h with rfl | htl
        · exact Or.inr (List.mem_cons_self ..)
        · rcases ih htl with rfl | hin
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem s0 hin)

theorem bucketWF_bucketAdd {bs : BucketMap} (hwf : BucketWF bs) (bstart : Int) (kv : KV) (w : Int) :
    BucketWF (bucketAdd bs bstart kv w) := by
  induction bs with
  | nil =>
    refine ⟨?_, ?_⟩
    · simp [bucketAdd, StrictlyAscending]
    · intro b hb
      simp only [bucketAdd, List.mem_singleton] at hb
      subst hb
      exact zsetCanon_zsetInsert zsetCanon_nil kv w
  | cons hd tl ih =>
    rcases hd with ⟨s0, z0⟩
    have hasc := hwf.asc
    simp only [StrictlyAscending, List.map_cons, List.pairwise_cons] at hasc
    rcases hasc with ⟨hs0_lt, htl_asc⟩
    have htl_wf : BucketWF tl := ⟨htl_asc, fun b hb => hwf.canon b (List.mem_cons_of_mem _ hb)⟩
    have hz0 : ZSetCanon z0 := hwf.canon (s0, z0) (List.mem_cons_self ..)
    simp only [bucketAdd]
    by_cases hlt : bstart < s0
    · simp only [hlt, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · simp only [StrictlyAscending, List.map_cons, List.pairwise_cons]
        refine ⟨?_, hs0_lt, htl_asc⟩
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hlt
        · exact Int.lt_trans hlt (hs0_lt y hy)
      · intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact zsetCanon_zsetInsert zsetCanon_nil kv w
        · exact hwf.canon b (List.mem_cons.mpr hb)
    · simp only [hlt, ↓reduceIte]
      by_cases heq : bstart = s0
      · simp only [heq, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · simp only [StrictlyAscending, List.map_cons, List.pairwise_cons]
          exact ⟨hs0_lt, htl_asc⟩
        · intro b hb
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact zsetCanon_zsetInsert hz0 kv w
          · exact hwf.canon b (List.mem_cons_of_mem _ hb)
      · simp only [heq, ↓reduceIte]
        have hgt : s0 < bstart := by omega
        have hrec := ih htl_wf
        refine ⟨?_, ?_⟩
        · simp only [StrictlyAscending, List.map_cons, List.pairwise_cons]
          refine ⟨?_, hrec.asc⟩
          intro y hy
          rcases mem_map_fst_bucketAdd hy with rfl | htl_mem
          · exact hgt
          · exact hs0_lt y htl_mem
        · intro b hb
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact hz0
          · exact hrec.canon b hb

/-- Unconditional weight-addition law for `bucketAdd`. -/
theorem bucketEval_bucketAdd (bs : BucketMap) (bstart : Int) (kv : KV) (w : Int)
    (s : Int) (q : KV) :
    bucketEval (bucketAdd bs bstart kv w) s q =
      bucketEval bs s q + (if bstart = s ∧ kv = q then w else 0) := by
  induction bs with
  | nil =>
    simp only [bucketAdd, bucketEval, zsetEval_zsetInsert, zsetEval_nil]
    by_cases hs : bstart = s <;> by_cases hq : kv = q <;> simp [hs, hq]
  | cons hd tl ih =>
    rcases hd with ⟨s0, z0⟩
    simp only [bucketAdd]
    by_cases hlt : bstart < s0
    · simp only [hlt, ↓reduceIte, bucketEval, zsetEval_zsetInsert, zsetEval_nil]
      by_cases hs : bstart = s <;> by_cases hq : kv = q <;> simp [hs, hq] <;> omega
    · simp only [hlt, ↓reduceIte]
      by_cases heq : bstart = s0
      · subst heq
        simp only [↓reduceIte, bucketEval, zsetEval_zsetInsert]
        by_cases hs : bstart = s <;> by_cases hq : kv = q <;> simp [hs, hq] <;> omega
      · simp only [heq, ↓reduceIte, bucketEval, ih]
        omega

/-- Filtering a list preserves `StrictlyAscending` on its keys. -/
theorem pairwise_filter_map_fst {bs : BucketMap} (p : Int × ZSet → Bool)
    (h : StrictlyAscending (bs.map Prod.fst)) :
    StrictlyAscending ((bs.filter p).map Prod.fst) := by
  induction bs with
  | nil => exact List.Pairwise.nil
  | cons hd tl ih =>
    simp only [StrictlyAscending, List.map_cons, List.pairwise_cons] at h
    rcases h with ⟨hlt, htl⟩
    simp only [List.filter_cons]
    cases hp : p hd
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih htl
    · simp only [↓reduceIte, StrictlyAscending, List.map_cons, List.pairwise_cons]
      refine ⟨?_, ih htl⟩
      intro y hy
      simp only [List.mem_map, List.mem_filter] at hy
      rcases hy with ⟨b, ⟨hb_tl, _⟩, rfl⟩
      exact hlt b.1 (List.mem_map.mpr ⟨b, hb_tl, rfl⟩)

/-- Helper: in a strictly ascending window list, `windowsEval` at an emitted window's
    start equals that window's Z-set evaluation. -/
theorem windowsEval_at_mem {ws : List WindowTuple}
    (hasc : StrictlyAscending (ws.map WindowTuple.wstart))
    {wt : WindowTuple} (hwt : wt ∈ ws) (q : KV) :
    windowsEval ws wt.wstart q = zsetEval wt.zset q := by
  induction ws with
  | nil => nomatch hwt
  | cons hd tl ih =>
    simp only [StrictlyAscending, List.map_cons, List.pairwise_cons] at hasc
    rcases hasc with ⟨hlt, htl_asc⟩
    simp only [List.mem_cons] at hwt
    rcases hwt with rfl | htl_mem
    · have htl0 : windowsEval tl wt.wstart q = 0 := by
        clear ih htl_asc
        induction tl with
        | nil => rfl
        | cons hd2 tl2 ih2 =>
          simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at hlt
          have hne : hd2.wstart ≠ wt.wstart := by omega
          simp [windowsEval, hne, ih2 hlt.2]
      simp [windowsEval, htl0]
    · have hlt_wt : hd.wstart < wt.wstart := hlt wt.wstart (List.mem_map.mpr ⟨wt, htl_mem, rfl⟩)
      have hne : hd.wstart ≠ wt.wstart := by omega
      simp [windowsEval, hne, ih htl_asc htl_mem]

/-- Helper: in a strictly ascending bucket map, `bucketEval` at a present bucket's start
    equals that bucket's Z-set evaluation. -/
theorem bucketEval_at_mem {bs : BucketMap}
    (hasc : StrictlyAscending (bs.map Prod.fst))
    {b : Int × ZSet} (hb : b ∈ bs) (q : KV) :
    bucketEval bs b.1 q = zsetEval b.2 q := by
  induction bs with
  | nil => nomatch hb
  | cons hd tl ih =>
    simp only [StrictlyAscending, List.map_cons, List.pairwise_cons] at hasc
    rcases hasc with ⟨hlt, htl_asc⟩
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb_tl
    · have hrest0 : bucketEval tl b.1 q = 0 := by
        clear ih htl_asc
        induction tl with
        | nil => rfl
        | cons hd2 tl2 ih2 =>
          simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at hlt
          have hne : hd2.1 ≠ b.1 := by omega
          simp [bucketEval, hne, ih2 hlt.2]
      simp [bucketEval, hrest0]
    · have hlt_b : hd.1 < b.1 := hlt b.1 (List.mem_map.mpr ⟨b, hb_tl, rfl⟩)
      have hne : hd.1 ≠ b.1 := by omega
      simp [bucketEval, hne, ih htl_asc hb_tl]

/-- Property 1a: Every window emitted by `finishBuckets` satisfies `wend = wstart + wsize`. -/
theorem finishBuckets_end_eq (wsize : Int) (bs : BucketMap) :
    ∀ wt ∈ finishBuckets wsize bs, wt.wend = wt.wstart + wsize := by
  intro wt hwt
  simp only [finishBuckets, List.mem_map, List.mem_filter] at hwt
  rcases hwt with ⟨b, _, rfl⟩
  rfl

/-- Property 1c: Window starts emitted by `finishBuckets` are strictly ascending. -/
theorem finishBuckets_strictly_ascending (wsize : Int) {bs : BucketMap} (hwf : BucketWF bs) :
    StrictlyAscending ((finishBuckets wsize bs).map WindowTuple.wstart) := by
  have hmap : (finishBuckets wsize bs).map WindowTuple.wstart =
      (bs.filter (fun b => !zsetIsZero b.2)).map Prod.fst := by
    simp [finishBuckets, List.map_map, Function.comp]
  rw [hmap]
  exact pairwise_filter_map_fst _ hwf.asc

/-- Property 2b (soundness): Every window emitted by `finishBuckets` has non-zero Z-set
    (at least one `(k, v)` with non-zero weight); cancelled-weight buckets are omitted. -/
theorem finishBuckets_nonzero (wsize : Int) {bs : BucketMap} (hwf : BucketWF bs) :
    ∀ wt ∈ finishBuckets wsize bs,
      zsetIsZero wt.zset = false ∧ ∃ q : KV, zsetEval wt.zset q ≠ 0 := by
  intro wt hwt
  simp only [finishBuckets, List.mem_map, List.mem_filter] at hwt
  rcases hwt with ⟨b, ⟨hb_mem, hb_nz⟩, rfl⟩
  have hfalse : zsetIsZero b.2 = false := by
    cases h : zsetIsZero b.2
    · rfl
    · simp [h] at hb_nz
  exact ⟨hfalse, exists_nonzero_of_not_zsetIsZero (hwf.canon b hb_mem) hfalse⟩

/-- Property 2b (omission): If a bucket's accumulated weight is identically zero, no window
    with that start is emitted by `finishBuckets`. -/
theorem finishBuckets_omits_zero_bucket (wsize : Int) {bs : BucketMap} (hwf : BucketWF bs)
    {s : Int} (hzero : ∀ q : KV, bucketEval bs s q = 0) :
    ∀ wt ∈ finishBuckets wsize bs, wt.wstart ≠ s := by
  intro wt hwt heq
  simp only [finishBuckets, List.mem_map, List.mem_filter] at hwt
  rcases hwt with ⟨b, ⟨hb_mem, hb_nz⟩, rfl⟩
  dsimp at heq
  subst heq
  have hfalse : zsetIsZero b.2 = false := by
    cases h : zsetIsZero b.2
    · rfl
    · simp [h] at hb_nz
  rcases exists_nonzero_of_not_zsetIsZero (hwf.canon b hb_mem) hfalse with ⟨q, hq⟩
  have hev := bucketEval_at_mem hwf.asc hb_mem q
  rw [hzero q] at hev
  exact hq hev.symm

/-- Weight preservation: `finishBuckets` preserves `bucketEval` identically at every `(s, q)`
    (omitted buckets have zero weight everywhere). -/
theorem windowsEval_finishBuckets (wsize : Int) {bs : BucketMap} (hwf : BucketWF bs)
    (s : Int) (q : KV) :
    windowsEval (finishBuckets wsize bs) s q = bucketEval bs s q := by
  induction bs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨s0, z0⟩
    have hasc := hwf.asc
    simp only [StrictlyAscending, List.map_cons, List.pairwise_cons] at hasc
    have htl_wf : BucketWF tl := ⟨hasc.2, fun b hb => hwf.canon b (List.mem_cons_of_mem _ hb)⟩
    have hz0 : ZSetCanon z0 := hwf.canon (s0, z0) (List.mem_cons_self ..)
    simp only [finishBuckets, List.filter_cons]
    cases hz : zsetIsZero z0
    · simp only [Bool.not_false, ↓reduceIte, List.map_cons, windowsEval, bucketEval]
      have hrec := ih htl_wf
      simp only [finishBuckets] at hrec
      rw [hrec]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bucketEval]
      have hzero : zsetEval z0 q = 0 := (zsetIsZero_iff_eval_zero hz0).mp hz q
      have hrec := ih htl_wf
      simp only [finishBuckets] at hrec
      rw [hrec, hzero]
      simp

/-! ============================================================================
    Part 3: Tumbling `.window(wsize, lateness)` & Monotonic Window-End Watermark
    ============================================================================ -/

/-- Floor-aligned tumbling window start: `⌊ts / wsize⌋ * wsize` (Euclidean division). -/
def tumblingStart (ts wsize : Int) : Int :=
  (ts / wsize) * wsize

/-- Tumbling window end: `start + wsize`. -/
def tumblingEnd (ts wsize : Int) : Int :=
  tumblingStart ts wsize + wsize

/-- Exact half-open containment: for `wsize > 0`, `tumblingStart ts wsize ≤ ts < tumblingEnd ts wsize`. -/
theorem tumbling_bounds {ts wsize : Int} (hw : wsize > 0) :
    tumblingStart ts wsize ≤ ts ∧ ts < tumblingEnd ts wsize := by
  unfold tumblingEnd
  unfold tumblingStart
  have hdiv : ts / wsize * wsize + ts % wsize = ts := Int.ediv_mul_add_emod ts wsize
  have hne : wsize ≠ 0 := by omega
  have hmod_ge : 0 ≤ ts % wsize := Int.emod_nonneg ts hne
  have hmod_lt : ts % wsize < wsize := Int.emod_lt_of_pos ts hw
  omega

/-- Uniqueness of the floor-aligned tumbling bucket index. -/
theorem tumblingStart_unique {ts wsize k : Int} (hw : wsize > 0)
    (hlo : k * wsize ≤ ts) (hhi : ts < k * wsize + wsize) :
    tumblingStart ts wsize = k * wsize := by
  have hb := tumbling_bounds (ts := ts) hw
  unfold tumblingEnd at hb
  unfold tumblingStart at hb ⊢
  have h1 : (ts / wsize) * wsize < (k + 1) * wsize := by
    have : (k + 1) * wsize = k * wsize + wsize := by rw [Int.add_mul, Int.one_mul]
    omega
  have h2 : k * wsize < (ts / wsize + 1) * wsize := by
    have : (ts / wsize + 1) * wsize = (ts / wsize) * wsize + wsize := by rw [Int.add_mul, Int.one_mul]
    omega
  have hq_le : ts / wsize ≤ k := by
    by_cases h : ts / wsize ≤ k
    · exact h
    · have hge : k + 1 ≤ ts / wsize := by omega
      have hmul : (k + 1) * wsize ≤ (ts / wsize) * wsize := Int.mul_le_mul_of_nonneg_right hge (by omega)
      omega
  have hk_le : k ≤ ts / wsize := by
    by_cases h : k ≤ ts / wsize
    · exact h
    · have hge : ts / wsize + 1 ≤ k := by omega
      have hmul : (ts / wsize + 1) * wsize ≤ k * wsize := Int.mul_le_mul_of_nonneg_right hge (by omega)
      omega
  have hqk : ts / wsize = k := by omega
  rw [hqk]

/-- Window-end watermark late-drop predicate:
    when `maxTs = some m` and `lateness ≥ 0`, the watermark is `wm = m - lateness`,
    and an event's window is closed (late-dropped) iff `wend ≤ m - lateness`. -/
def isLateDrop (maxTs : Option Int) (lateness : Int) (wend : Int) : Bool :=
  match maxTs with
  | none => false
  | some m => decide (lateness ≥ 0 ∧ wend ≤ m - lateness)

/-- Watermark value `wm = max_ts - lateness` when at least one event has been observed. -/
def watermark (maxTs : Option Int) (lateness : Int) : Option Int :=
  maxTs.map (fun m => m - lateness)

/-- Monotonic update of `maxTs`. -/
def updateMaxTs (maxTs : Option Int) (ts : Int) : Option Int :=
  match maxTs with
  | none => some ts
  | some m => some (if ts > m then ts else m)

/-- Ordering relation on `Option Int` (`none` is bottom, `some a ≤ some b ↔ a ≤ b`). -/
def optLe (a b : Option Int) : Prop :=
  match a, b with
  | none, _ => True
  | some _, none => False
  | some x, some y => x ≤ y

theorem optLe_refl (a : Option Int) : optLe a a := by
  cases a <;> simp [optLe]

theorem optLe_trans {a b c : Option Int} (h1 : optLe a b) (h2 : optLe b c) : optLe a c := by
  cases a <;> cases b <;> cases c <;> simp [optLe] at h1 h2 ⊢
  omega

/-- `updateMaxTs` is monotonically non-decreasing. -/
theorem updateMaxTs_monotone (maxTs : Option Int) (ts : Int) :
    optLe maxTs (updateMaxTs maxTs ts) := by
  cases maxTs with
  | none => trivial
  | some m =>
    simp only [updateMaxTs, optLe]
    split <;> omega

/-- The watermark `wm = max_ts - lateness` is monotonically non-decreasing. -/
theorem watermark_monotone (maxTs : Option Int) (lateness ts : Int) :
    optLe (watermark maxTs lateness) (watermark (updateMaxTs maxTs ts) lateness) := by
  cases maxTs with
  | none => trivial
  | some m =>
    simp only [watermark, updateMaxTs, Option.map, optLe]
    split <;> omega

/-- Property 2a (core open-window safety):
    If an event belongs to an open window (`end > wm`, i.e., `wend > m - lateness`),
    monotonic watermark late-drop NEVER drops it! -/
theorem lateDrop_never_drops_open_window (m lateness wend : Int)
    (hopen : wend > m - lateness) :
    isLateDrop (some m) lateness wend = false := by
  simp only [isLateDrop, decide_eq_false_iff_not, not_and]
  intro _
  omega

/-- Equivalent exact characterization of late-drop when `lateness ≥ 0`. -/
theorem isLateDrop_iff (m lateness wend : Int) (hlat : lateness ≥ 0) :
    isLateDrop (some m) lateness wend = true ↔ wend ≤ m - lateness := by
  simp [isLateDrop, hlat]

/-- Any event late-dropped by window-end watermark (`lateness ≥ 0`, `wsize > 0`) has `ts < max_ts`,
    so `max_ts` (and hence the watermark) is unchanged by late-dropped events. -/
theorem lateDrop_preserves_maxTs {m lateness ts wsize : Int} (hw : wsize > 0)
    (hdrop : isLateDrop (some m) lateness (tumblingEnd ts wsize) = true) :
    ts < m ∧ updateMaxTs (some m) ts = some m := by
  simp only [isLateDrop, decide_eq_true_eq] at hdrop
  have hb := tumbling_bounds (ts := ts) hw
  have hlt : ts < m := by omega
  refine ⟨hlt, ?_⟩
  simp only [updateMaxTs]
  have hng : ¬ (ts > m) := by omega
  simp [hng]

/-- Monotonicity of window closure: once a window is closed (`wend ≤ wm1`), it remains
    closed under any subsequent watermark `wm2 ≥ wm1`. -/
theorem closed_window_stays_closed {m1 m2 lateness wend : Int} (hm : m1 ≤ m2)
    (hclosed : isLateDrop (some m1) lateness wend = true) :
    isLateDrop (some m2) lateness wend = true := by
  simp only [isLateDrop, decide_eq_true_eq] at hclosed ⊢
  exact ⟨hclosed.1, by omega⟩

/-- Stateful accumulator for tumbling `.window(wsize, lateness)`:
    tracks `(maxTs, acceptedEvents, buckets)` across the event stream. -/
structure TumblingState where
  maxTs : Option Int
  accepted : List Event
  buckets : BucketMap

/-- Single-step transition of tumbling `.window(wsize, lateness)`. -/
def tumblingStep (wsize lateness : Int) (st : TumblingState) (ev : Event) : TumblingState :=
  let bstart := tumblingStart ev.ts wsize
  let bend := bstart + wsize
  if isLateDrop st.maxTs lateness bend then
    st
  else
    { maxTs := updateMaxTs st.maxTs ev.ts
      accepted := ev :: st.accepted
      buckets := bucketAdd st.buckets bstart ev.kv ev.weight }

/-- Fold `tumblingStep` over an event stream from the initial empty state. -/
def tumblingRun (events : List Event) (wsize lateness : Int) : TumblingState :=
  events.foldl (tumblingStep wsize lateness) { maxTs := none, accepted := [], buckets := [] }

/-- Full DBSP tumbling `.window(wsize, lateness)` operator returning `(start, end, ZSet)` 3-tuples. -/
def tumblingWindow (events : List Event) (wsize lateness : Int) : List WindowTuple :=
  if wsize ≤ 0 then []
  else finishBuckets wsize (tumblingRun events wsize lateness).buckets

/-- Sum of weights of events in `evs` whose tumbling start is `s` and `(key, val) = q`. -/
def tumblingWeightSum (evs : List Event) (wsize s : Int) (q : KV) : Int :=
  match evs with
  | [] => 0
  | ev :: rest =>
    (if tumblingStart ev.ts wsize = s ∧ ev.kv = q then ev.weight else 0) +
      tumblingWeightSum rest wsize s q

/-- Invariant maintained by `tumblingStep` across the entire event stream. -/
structure TumblingInv (wsize : Int) (st : TumblingState) : Prop where
  wf : BucketWF st.buckets
  eval_eq : ∀ s q, bucketEval st.buckets s q = tumblingWeightSum st.accepted wsize s q

theorem tumblingInv_init (wsize : Int) :
    TumblingInv wsize { maxTs := none, accepted := [], buckets := [] } :=
  ⟨bucketWF_nil, fun _ _ => rfl⟩

theorem tumblingInv_step (wsize lateness : Int) {st : TumblingState}
    (hinv : TumblingInv wsize st) (ev : Event) :
    TumblingInv wsize (tumblingStep wsize lateness st ev) := by
  unfold tumblingStep
  dsimp only
  split
  · exact hinv
  · refine ⟨bucketWF_bucketAdd hinv.wf _ _ _, ?_⟩
    intro s q
    rw [bucketEval_bucketAdd, hinv.eval_eq]
    simp only [tumblingWeightSum]
    omega

theorem tumblingRun_inv (events : List Event) (wsize lateness : Int) :
    TumblingInv wsize (tumblingRun events wsize lateness) := by
  unfold tumblingRun
  suffices ∀ (evs : List Event) (st : TumblingState),
      TumblingInv wsize st → TumblingInv wsize (evs.foldl (tumblingStep wsize lateness) st) by
    exact this events _ (tumblingInv_init wsize)
  intro evs
  induction evs with
  | nil => intro st h; exact h
  | cons ev rest ih =>
    intro st h
    exact ih (tumblingStep wsize lateness st ev) (tumblingInv_step wsize lateness h ev)

/-- Monotonicity of `maxTs` across a single `tumblingStep`. -/
theorem tumblingStep_maxTs_monotone (wsize lateness : Int) (st : TumblingState) (ev : Event) :
    optLe st.maxTs (tumblingStep wsize lateness st ev).maxTs := by
  unfold tumblingStep
  dsimp only
  split
  · exact optLe_refl _
  · exact updateMaxTs_monotone st.maxTs ev.ts

/-- Open-window acceptance theorem: if `ev`'s window is open relative to the current watermark
    (`tumblingEnd ev.ts wsize > m - lateness`), `tumblingStep` ALWAYS accepts `ev`. -/
theorem tumblingStep_accepts_open_window (wsize lateness : Int) (st : TumblingState) (ev : Event)
    (hopen : ∀ m, st.maxTs = some m → tumblingEnd ev.ts wsize > m - lateness) :
    ev ∈ (tumblingStep wsize lateness st ev).accepted := by
  unfold tumblingStep
  dsimp only
  have hnd : isLateDrop st.maxTs lateness (tumblingStart ev.ts wsize + wsize) = false := by
    cases hst : st.maxTs with
    | none => rfl
    | some m =>
      exact lateDrop_never_drops_open_window m lateness (tumblingEnd ev.ts wsize) (hopen m hst)
  rw [hnd]
  simp

/-- Every accepted event in `tumblingRun` came from the input `events` list. -/
theorem tumblingRun_accepted_subset (events : List Event) (wsize lateness : Int) :
    ∀ ev ∈ (tumblingRun events wsize lateness).accepted, ev ∈ events := by
  unfold tumblingRun
  suffices ∀ (evs : List Event) (st : TumblingState),
      (∀ e ∈ st.accepted, e ∈ events) →
      (∀ e ∈ evs, e ∈ events) →
      ∀ e ∈ (evs.foldl (tumblingStep wsize lateness) st).accepted, e ∈ events by
    exact this events _ (fun _ h => nomatch h) (fun _ h => h)
  intro evs
  induction evs with
  | nil => intro st hst _; exact hst
  | cons ev rest ih =>
    intro st hst hevs
    apply ih (tumblingStep wsize lateness st ev)
    · intro e he
      unfold tumblingStep at he
      dsimp only at he
      split at he
      · exact hst e he
      · simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact hevs e (List.mem_cons_self ..)
        · exact hst e he
    · intro e he
      exact hevs e (List.mem_cons_of_mem _ he)

/-- If `tumblingWeightSum evs wsize s q ≠ 0`, then there exists an event `ev ∈ evs` with
    `tumblingStart ev.ts wsize = s` and `ev.kv = q` (and thus `s ≤ ev.ts < s + wsize`). -/
theorem exists_event_of_tumblingWeightSum_ne_zero {evs : List Event} {wsize s : Int} {q : KV}
    (h : tumblingWeightSum evs wsize s q ≠ 0) :
    ∃ ev ∈ evs, tumblingStart ev.ts wsize = s ∧ ev.kv = q := by
  induction evs with
  | nil => simp [tumblingWeightSum] at h
  | cons ev rest ih =>
    simp only [tumblingWeightSum] at h
    by_cases hc : tumblingStart ev.ts wsize = s ∧ ev.kv = q
    · exact ⟨ev, List.mem_cons_self .., hc⟩
    · simp only [hc, ↓reduceIte, Int.zero_add] at h
      rcases ih h with ⟨e, he, hcond⟩
      exact ⟨e, List.mem_cons_of_mem _ he, hcond⟩

/-- Master Theorem 1 (Tumbling `.window(wsize, lateness)` Soundness):
    For `wsize > 0` and any event stream `events`, the emitted `(start, end, ZSet)` 3-tuples satisfy:
    1. `wt.wend = wt.wstart + wsize` for every emitted window `wt`.
    2. For every event `ev` routed to `wt` (`tumblingStart ev.ts wsize = wt.wstart`),
       `wt.wstart ≤ ev.ts ∧ ev.ts < wt.wend`; and every non-zero entry `(k, v)` in `wt.zset`
       is witnessed by an accepted event `ev ∈ events` with `wt.wstart ≤ ev.ts ∧ ev.ts < wt.wend`.
    3. Emitted window starts are strictly ascending.
    4. Every emitted window has a non-zero Z-set, and every cancelled-weight bucket (`ZSet == 0`)
       is cleanly omitted. -/
theorem tumblingWindow_sound (events : List Event) {wsize : Int} (hw : wsize > 0) (lateness : Int) :
    let out := tumblingWindow events wsize lateness
    let st := tumblingRun events wsize lateness
    (∀ wt ∈ out, wt.wend = wt.wstart + wsize) ∧
    (∀ wt ∈ out, ∀ ev : Event, tumblingStart ev.ts wsize = wt.wstart →
      wt.wstart ≤ ev.ts ∧ ev.ts < wt.wend) ∧
    (∀ wt ∈ out, ∀ q : KV, zsetEval wt.zset q ≠ 0 →
      ∃ ev ∈ st.accepted, ev ∈ events ∧ ev.kv = q ∧ wt.wstart ≤ ev.ts ∧ ev.ts < wt.wend) ∧
    StrictlyAscending (out.map WindowTuple.wstart) ∧
    (∀ wt ∈ out, zsetIsZero wt.zset = false ∧ ∃ q : KV, zsetEval wt.zset q ≠ 0) ∧
    (∀ s : Int, (∀ q : KV, tumblingWeightSum st.accepted wsize s q = 0) →
      ∀ wt ∈ out, wt.wstart ≠ s) := by
  have hinv := tumblingRun_inv events wsize lateness
  have hnotle : ¬ (wsize ≤ 0) := by omega
  dsimp only
  simp only [tumblingWindow, hnotle, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact finishBuckets_end_eq wsize _
  · intro wt hwt ev heq
    have hend := finishBuckets_end_eq wsize _ wt hwt
    have hb := tumbling_bounds (ts := ev.ts) hw
    unfold tumblingEnd at hb
    rw [heq] at hb
    omega
  · intro wt hwt q hq
    have hend := finishBuckets_end_eq wsize _ wt hwt
    have hwe := windowsEval_at_mem (finishBuckets_strictly_ascending wsize hinv.wf) hwt q
    rw [windowsEval_finishBuckets wsize hinv.wf, hinv.eval_eq] at hwe
    have hsum_ne : tumblingWeightSum (tumblingRun events wsize lateness).accepted wsize wt.wstart q ≠ 0 := by
      rw [hwe]
      exact hq
    rcases exists_event_of_tumblingWeightSum_ne_zero hsum_ne with ⟨ev, hev_acc, hstart, hkv⟩
    have hev_in : ev ∈ events := tumblingRun_accepted_subset events wsize lateness ev hev_acc
    have hb := tumbling_bounds (ts := ev.ts) hw
    unfold tumblingEnd at hb
    rw [hstart] at hb
    exact ⟨ev, hev_acc, hev_in, hkv, hb.1, by omega⟩
  · exact finishBuckets_strictly_ascending wsize hinv.wf
  · exact finishBuckets_nonzero wsize hinv.wf
  · intro s hzero
    apply finishBuckets_omits_zero_bucket wsize hinv.wf
    intro q
    rw [hinv.eval_eq]
    exact hzero q

/-! ============================================================================
    Part 4: Sliding `.sliding_window(wsize, slide)` 3-Tuple Soundness
    ============================================================================ -/

/-- Enumerate `n` consecutive integers starting at `lo`: `[lo, lo+1, ..., lo+n-1]`. -/
def intRange (lo : Int) : Nat → List Int
  | 0 => []
  | n + 1 => lo :: intRange (lo + 1) n

theorem mem_intRange_iff (lo : Int) (n : Nat) (j : Int) :
    j ∈ intRange lo n ↔ lo ≤ j ∧ j < lo + (n : Int) := by
  induction n generalizing lo with
  | zero =>
    simp only [intRange, List.not_mem_nil, false_iff]
    omega
  | succ k ih =>
    simp only [intRange, List.mem_cons, ih]
    constructor
    · intro h
      rcases h with rfl | ⟨h1, h2⟩ <;> omega
    · intro ⟨h1, h2⟩
      by_cases h : j = lo
      · exact Or.inl h
      · exact Or.inr ⟨by omega, by omega⟩

theorem nodup_intRange (lo : Int) (n : Nat) : (intRange lo n).Nodup := by
  induction n generalizing lo with
  | zero => exact List.nodup_nil
  | succ k ih =>
    simp only [intRange, List.nodup_cons]
    refine ⟨?_, ih (lo + 1)⟩
    rw [mem_intRange_iff]
    omega

theorem nodup_filter {α : Type} {xs : List α} (p : α → Bool) (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons hd tl ih =>
    simp only [List.nodup_cons] at h
    rcases h with ⟨hnot, htl⟩
    simp only [List.filter_cons]
    cases hp : p hd
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih htl
    · simp only [↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih htl⟩
      intro hmem
      simp only [List.mem_filter] at hmem
      exact hnot hmem.1

/-- All sliding window indices `j` whose window `[j * slide, j * slide + wsize)` contains `ts`. -/
def slidingIndices (ts wsize slide : Int) : List Int :=
  let firstIdx := (ts - wsize + 1) / slide
  let lastIdx := ts / slide
  let count := (lastIdx - firstIdx + 1).toNat
  (intRange firstIdx count).filter (fun j => decide (j * slide ≤ ts ∧ ts < j * slide + wsize))

/-- Exact soundness AND completeness of `slidingIndices`:
    for `wsize > 0` and `slide > 0`, `j ∈ slidingIndices ts wsize slide` iff
    `j * slide ≤ ts ∧ ts < j * slide + wsize`. -/
theorem mem_slidingIndices_iff {ts wsize slide : Int} (hs : slide > 0) (j : Int) :
    j ∈ slidingIndices ts wsize slide ↔ j * slide ≤ ts ∧ ts < j * slide + wsize := by
  unfold slidingIndices
  simp only [List.mem_filter, mem_intRange_iff, decide_eq_true_eq]
  constructor
  · intro ⟨_, h⟩
    exact h
  · intro ⟨hlo, hhi⟩
    refine ⟨?_, hlo, hhi⟩
    have hne : slide ≠ 0 := by omega
    -- Show `firstIdx ≤ j`:
    have hfirst_le : (ts - wsize + 1) / slide ≤ j := by
      have hdiv : (ts - wsize + 1) / slide * slide + (ts - wsize + 1) % slide = ts - wsize + 1 :=
        Int.ediv_mul_add_emod (ts - wsize + 1) slide
      have hmod := Int.emod_nonneg (ts - wsize + 1) hne
      have hmul : (ts - wsize + 1) / slide * slide ≤ j * slide := by omega
      by_cases h : (ts - wsize + 1) / slide ≤ j
      · exact h
      · have hstep : j + 1 ≤ (ts - wsize + 1) / slide := by omega
        have hcontra : (j + 1) * slide ≤ (ts - wsize + 1) / slide * slide :=
          Int.mul_le_mul_of_nonneg_right hstep (by omega)
        have hexp : (j + 1) * slide = j * slide + slide := by rw [Int.add_mul, Int.one_mul]
        omega
    -- Show `j ≤ lastIdx`:
    have hj_le_last : j ≤ ts / slide := by
      have hdiv : ts / slide * slide + ts % slide = ts := Int.ediv_mul_add_emod ts slide
      have hmod_lt := Int.emod_lt_of_pos ts hs
      have hmul : j * slide < (ts / slide + 1) * slide := by
        have hexp : (ts / slide + 1) * slide = ts / slide * slide + slide := by
          rw [Int.add_mul, Int.one_mul]
        omega
      by_cases h : j ≤ ts / slide
      · exact h
      · have hstep : ts / slide + 1 ≤ j := by omega
        have hcontra : (ts / slide + 1) * slide ≤ j * slide :=
          Int.mul_le_mul_of_nonneg_right hstep (by omega)
        omega
    exact ⟨hfirst_le, by omega⟩

theorem nodup_slidingIndices (ts wsize slide : Int) :
    (slidingIndices ts wsize slide).Nodup :=
  nodup_filter _ (nodup_intRange _ _)

/-- Add a single event to every sliding window `[j * slide, j * slide + wsize)` containing `ev.ts`. -/
def slidingAddEvent (wsize slide : Int) (bs : BucketMap) (ev : Event) : BucketMap :=
  (slidingIndices ev.ts wsize slide).foldl
    (fun acc j => bucketAdd acc (j * slide) ev.kv ev.weight) bs

/-- Accumulate all events into sliding window buckets. -/
def slidingAccum (events : List Event) (wsize slide : Int) : BucketMap :=
  events.foldl (slidingAddEvent wsize slide) []

/-- Full DBSP sliding `.sliding_window(wsize, slide)` operator returning `(start, end, ZSet)` 3-tuples. -/
def slidingWindow (events : List Event) (wsize slide : Int) : List WindowTuple :=
  if wsize ≤ 0 ∨ slide ≤ 0 then []
  else finishBuckets wsize (slidingAccum events wsize slide)

/-- Helper: cancellation of positive right factor on `Int`. -/
theorem int_mul_right_cancel_of_pos {a b c : Int} (hc : c > 0) (h : a * c = b * c) : a = b := by
  rcases Int.lt_trichotomy a b with hlt | heq | hgt
  · have : a * c < b * c := Int.mul_lt_mul_of_pos_right hlt hc
    omega
  · exact heq
  · have : b * c < a * c := Int.mul_lt_mul_of_pos_right hgt hc
    omega

/-- Helper: fold `bucketAdd` over a nodup list of window indices `js`. -/
theorem bucketEval_foldl_indices {js : List Int} (hnd : js.Nodup) {slide : Int} (hs : slide > 0)
    (bs : BucketMap) (kv : KV) (w s : Int) (q : KV) :
    bucketEval (js.foldl (fun acc j => bucketAdd acc (j * slide) kv w) bs) s q =
      bucketEval bs s q + (if (∃ j ∈ js, j * slide = s) ∧ kv = q then w else 0) := by
  induction js generalizing bs with
  | nil =>
    simp
  | cons j0 rest ih =>
    simp only [List.nodup_cons] at hnd
    rcases hnd with ⟨hj0_not, hrest_nd⟩
    simp only [List.foldl_cons]
    rw [ih hrest_nd (bucketAdd bs (j0 * slide) kv w)]
    rw [bucketEval_bucketAdd]
    by_cases hhit : j0 * slide = s
    · have hnot_rest : ¬ (∃ j ∈ rest, j * slide = s) := by
        intro ⟨j, hj, hjeq⟩
        have hjeq0 : j = j0 := int_mul_right_cancel_of_pos hs (hjeq.trans hhit.symm)
        exact hj0_not (hjeq0 ▸ hj)
      simp [hhit, hnot_rest]
    · by_cases hrest : ∃ j ∈ rest, j * slide = s
      · simp [hhit, hrest]
      · simp [hhit, hrest]

theorem bucketWF_slidingAddEvent (wsize slide : Int) {bs : BucketMap} (hwf : BucketWF bs) (ev : Event) :
    BucketWF (slidingAddEvent wsize slide bs ev) := by
  unfold slidingAddEvent
  suffices ∀ (js : List Int) (acc : BucketMap),
      BucketWF acc → BucketWF (js.foldl (fun a j => bucketAdd a (j * slide) ev.kv ev.weight) acc) by
    exact this _ bs hwf
  intro js
  induction js with
  | nil => intro acc h; exact h
  | cons j rest ih =>
    intro acc h
    exact ih (bucketAdd acc (j * slide) ev.kv ev.weight) (bucketWF_bucketAdd h _ _ _)

theorem bucketWF_slidingAccum (events : List Event) (wsize slide : Int) :
    BucketWF (slidingAccum events wsize slide) := by
  unfold slidingAccum
  suffices ∀ (evs : List Event) (acc : BucketMap),
      BucketWF acc → BucketWF (evs.foldl (slidingAddEvent wsize slide) acc) by
    exact this events [] bucketWF_nil
  intro evs
  induction evs with
  | nil => intro acc h; exact h
  | cons ev rest ih =>
    intro acc h
    exact ih (slidingAddEvent wsize slide acc ev) (bucketWF_slidingAddEvent wsize slide h ev)

/-- Exact weight sum of events in `evs` whose sliding window `[s, s + wsize)` covers `ev.ts`
    (with `s` aligned to `slide`) and `ev.kv = q`. -/
def slidingWeightSum (evs : List Event) (wsize slide s : Int) (q : KV) : Int :=
  match evs with
  | [] => 0
  | ev :: rest =>
    (if (∃ j ∈ slidingIndices ev.ts wsize slide, j * slide = s) ∧ ev.kv = q then ev.weight else 0) +
      slidingWeightSum rest wsize slide s q

theorem bucketEval_slidingAccum (events : List Event) {wsize slide : Int}
    (hs : slide > 0) (s : Int) (q : KV) :
    bucketEval (slidingAccum events wsize slide) s q =
      slidingWeightSum events wsize slide s q := by
  unfold slidingAccum
  suffices ∀ (evs : List Event) (acc : BucketMap),
      bucketEval (evs.foldl (slidingAddEvent wsize slide) acc) s q =
        bucketEval acc s q + slidingWeightSum evs wsize slide s q by
    have h := this events []
    simp only [bucketEval, Int.zero_add] at h
    exact h
  intro evs
  induction evs with
  | nil => intro acc; simp [slidingWeightSum]
  | cons ev rest ih =>
    intro acc
    simp only [List.foldl_cons, slidingWeightSum]
    rw [ih (slidingAddEvent wsize slide acc ev)]
    unfold slidingAddEvent
    rw [bucketEval_foldl_indices (nodup_slidingIndices ev.ts wsize slide) hs]
    omega

theorem exists_event_of_slidingWeightSum_ne_zero {evs : List Event} {wsize slide s : Int} {q : KV}
    (h : slidingWeightSum evs wsize slide s q ≠ 0) :
    ∃ ev ∈ evs, (∃ j ∈ slidingIndices ev.ts wsize slide, j * slide = s) ∧ ev.kv = q := by
  induction evs with
  | nil => simp [slidingWeightSum] at h
  | cons ev rest ih =>
    simp only [slidingWeightSum] at h
    by_cases hc : (∃ j ∈ slidingIndices ev.ts wsize slide, j * slide = s) ∧ ev.kv = q
    · exact ⟨ev, List.mem_cons_self .., hc⟩
    · simp only [hc, ↓reduceIte, Int.zero_add] at h
      rcases ih h with ⟨e, he, hcond⟩
      exact ⟨e, List.mem_cons_of_mem _ he, hcond⟩

/-- Master Theorem 2 (Sliding `.sliding_window(wsize, slide)` Soundness):
    For `wsize > 0`, `slide > 0`, and any event stream `events`, the emitted `(start, end, ZSet)` 3-tuples satisfy:
    1. `wt.wend = wt.wstart + wsize` for every emitted window `wt`.
    2. For every event `ev` and index `j ∈ slidingIndices ev.ts wsize slide` with `j * slide = wt.wstart`,
       `wt.wstart ≤ ev.ts ∧ ev.ts < wt.wend`; and every non-zero entry `(k, v)` in `wt.zset`
       is witnessed by an event `ev ∈ events` with `wt.wstart ≤ ev.ts ∧ ev.ts < wt.wend`.
    3. Emitted window starts are strictly ascending.
    4. Every emitted window has a non-zero Z-set, and every cancelled-weight bucket (`ZSet == 0`)
       is cleanly omitted. -/
theorem slidingWindow_sound (events : List Event) {wsize slide : Int}
    (hw : wsize > 0) (hs : slide > 0) :
    let out := slidingWindow events wsize slide
    (∀ wt ∈ out, wt.wend = wt.wstart + wsize) ∧
    (∀ wt ∈ out, ∀ ev : Event, ∀ j : Int,
      j ∈ slidingIndices ev.ts wsize slide → j * slide = wt.wstart →
      wt.wstart ≤ ev.ts ∧ ev.ts < wt.wend) ∧
    (∀ wt ∈ out, ∀ q : KV, zsetEval wt.zset q ≠ 0 →
      ∃ ev ∈ events, ev.kv = q ∧ wt.wstart ≤ ev.ts ∧ ev.ts < wt.wend) ∧
    StrictlyAscending (out.map WindowTuple.wstart) ∧
    (∀ wt ∈ out, zsetIsZero wt.zset = false ∧ ∃ q : KV, zsetEval wt.zset q ≠ 0) ∧
    (∀ s : Int, (∀ q : KV, slidingWeightSum events wsize slide s q = 0) →
      ∀ wt ∈ out, wt.wstart ≠ s) := by
  have hwf := bucketWF_slidingAccum events wsize slide
  have hnotle : ¬ (wsize ≤ 0 ∨ slide ≤ 0) := by omega
  dsimp only
  simp only [slidingWindow, hnotle, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact finishBuckets_end_eq wsize _
  · intro wt hwt ev j hj hstart
    have hend := finishBuckets_end_eq wsize _ wt hwt
    have hb := (mem_slidingIndices_iff hs j).mp hj
    rw [hstart] at hb
    exact ⟨hb.1, by omega⟩
  · intro wt hwt q hq
    have hend := finishBuckets_end_eq wsize _ wt hwt
    have hwe := windowsEval_at_mem (finishBuckets_strictly_ascending wsize hwf) hwt q
    rw [windowsEval_finishBuckets wsize hwf, bucketEval_slidingAccum events hs] at hwe
    have hsum_ne : slidingWeightSum events wsize slide wt.wstart q ≠ 0 := by
      rw [hwe]
      exact hq
    rcases exists_event_of_slidingWeightSum_ne_zero hsum_ne with ⟨ev, hev, ⟨j, hj, hstart⟩, hkv⟩
    have hb := (mem_slidingIndices_iff hs j).mp hj
    rw [hstart] at hb
    exact ⟨ev, hev, hkv, hb.1, by omega⟩
  · exact finishBuckets_strictly_ascending wsize hwf
  · exact finishBuckets_nonzero wsize hwf
  · intro s hzero
    apply finishBuckets_omits_zero_bucket wsize hwf
    intro q
    rw [bucketEval_slidingAccum events hs]
    exact hzero q

/-- Special case: when `slide = wsize > 0`, `slidingIndices ts wsize wsize` contains
    uniquely the single tumbling bucket index `ts / wsize`. -/
theorem slidingIndices_eq_tumbling_of_slide_eq_wsize {ts wsize : Int} (hw : wsize > 0) :
    ∀ j : Int, j ∈ slidingIndices ts wsize wsize ↔ j * wsize = tumblingStart ts wsize := by
  intro j
  rw [mem_slidingIndices_iff hw]
  constructor
  · intro ⟨hlo, hhi⟩
    exact (tumblingStart_unique hw hlo hhi).symm
  · intro heq
    rw [heq]
    exact tumbling_bounds hw

/-! ============================================================================
    Part 5: Concrete Regression Witnesses & Fail-Closed Negative Controls
    ============================================================================ -/

/-- Regression Witness 1 (Tumbling `.window(10, 5)`):
    - `ev1 = (15, 1, 100, +1)` -> `max_ts = 15`, `wm = 10`, window `[10, 20)`.
    - `ev2 = (12, 2, 200, +1)` -> out-of-order, `end = 20 > 10 = wm` (OPEN -> KEPT in `[10, 20)`!).
    - `ev3 = (9, 3, 300, +1)` -> `end = 10 ≤ 10 = wm` (CLOSED -> DROPPED!).
    - `ev4 = (25, 4, 400, +1)` & `ev5 = (27, 4, 400, -1)` -> window `[20, 30)` cancels to `0` (OMITTED!).
    Result is strictly the single 3-tuple `(10, 20, [((1, 100), 1), ((2, 200), 1)])`. -/
theorem witness_tumbling_watermark_and_cancel :
    let evs : List Event :=
      [ { ts := 15, key := 1, val := 100, weight := 1 }
      , { ts := 12, key := 2, val := 200, weight := 1 }
      , { ts := 9,  key := 3, val := 300, weight := 1 }
      , { ts := 25, key := 4, val := 400, weight := 1 }
      , { ts := 27, key := 4, val := 400, weight := -1 } ]
    tumblingWindow evs 10 5 =
      [ { wstart := 10, wend := 20, zset := [((1, 100), 1), ((2, 200), 1)] } ] := by
  decide

/-- Regression Witness 2 (Sliding `.sliding_window(10, 5)`):
    Matches Zed's DBSP test `[(2, 1, 10, 1), (7, 2, 20, 1)].sliding_window(10, 5)` plus
    a cancelling pair in `[15, 25)`/`[20, 30)` that is cleanly omitted. -/
theorem witness_sliding_window_and_cancel :
    let evs : List Event :=
      [ { ts := 2,  key := 1, val := 10, weight := 1 }
      , { ts := 7,  key := 2, val := 20, weight := 1 }
      , { ts := 22, key := 9, val := 99, weight := 1 }
      , { ts := 22, key := 9, val := 99, weight := -1 } ]
    slidingWindow evs 10 5 =
      [ { wstart := -5, wend := 5,  zset := [((1, 10), 1)] }
      , { wstart := 0,  wend := 10, zset := [((1, 10), 1), ((2, 20), 1)] }
      , { wstart := 5,  wend := 15, zset := [((2, 20), 1)] } ] := by
  decide

/-- Negative Control 1: Naive event-timestamp late-drop (`ts < max_ts - lateness`)
    ERRONEOUSLY drops an event (`ts = 12`) whose tumbling window `[10, 20)` is still OPEN
    at `max_ts = 15, lateness = 0` (`wm = 15 < 20 = end`), whereas window-end late-drop keeps it. -/
def legacyTsLateDrop (maxTs : Int) (lateness ts : Int) : Bool :=
  decide (lateness ≥ 0 ∧ ts < maxTs - lateness)

theorem neg_ctrl_legacy_ts_late_drop_drops_open_window :
    let wsize : Int := 10
    let maxTs : Int := 15
    let lateness : Int := 0
    let ts : Int := 12
    tumblingEnd ts wsize > maxTs - lateness ∧
    legacyTsLateDrop maxTs lateness ts = true ∧
    isLateDrop (some maxTs) lateness (tumblingEnd ts wsize) = false := by
  decide

/-- Negative Control 2: Omitting the non-zero filter emits a cancelled-weight (`ZSet == 0`)
    phantom window tuple when `+1` and `-1` cancel inside `[0, 10)`. -/
def buggyFinishWithoutFilter (wsize : Int) (bs : BucketMap) : List WindowTuple :=
  bs.map (fun b => { wstart := b.1, wend := b.1 + wsize, zset := b.2 })

theorem neg_ctrl_unfiltered_finish_emits_zero_bucket :
    let bs := bucketAdd (bucketAdd [] 0 (1, 10) 1) 0 (1, 10) (-1)
    (∃ wt ∈ buggyFinishWithoutFilter 10 bs, zsetIsZero wt.zset = true) ∧
    finishBuckets 10 bs = [] := by
  decide

/-- Negative Control 3: For `wsize ≤ 0`, no `(start, ts)` can satisfy `start ≤ ts < start + wsize`. -/
theorem neg_ctrl_nonpositive_wsize_empty_interval {wsize start ts : Int} (hw : wsize ≤ 0) :
    ¬ (start ≤ ts ∧ ts < start + wsize) := by
  omega

end ZedVerify.DbspWindowEndWatermarkSound
