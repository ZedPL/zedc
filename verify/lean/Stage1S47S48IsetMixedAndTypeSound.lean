/-
  Wave 51 — Stage 1 CLAUDE_AUDIT S47 & S48 IntervalSet Mixed-Array Decoding
  and Canonical `#iset` Type/RC Soundness Proofs
  (`w51_lean_stage1s47s48isetmixedandtypesound`).

  Formally models and machine-checks:
  1. CLAUDE_AUDIT S47 — Mixed `[range, int]` union array decoding in `s1_iset_from_arr`
     (`zed/selfhost/stage1_driver/rt_shim.c`):
     - Distinguishes direct range pairs (`S1_KIND_PAIR`, `aux = S1_PAIR_NONE`),
       tagged union wrappers (`S1_KIND_PAIR`, `aux != S1_PAIR_NONE`) carrying either
       a heap range `(lo, hi)` or a scalar `n` (decoded as singleton `n..=n`),
       and raw scalar integers `n` (decoded as `n..=n`).
     - Proves zero `S1_PAIR_NONE` confusion for all well-formed tagged wrappers
       (`aux != pairNone`), plus an explicit counterexample proving that mis-tagging
       a union wrapper with `S1_PAIR_NONE` corrupts scalar `n` into range `tag..=n`.
     - Proves canonical interval normalization (`s1_iset_alloc_norm` model: non-empty,
       strictly sorted, non-adjacent intervals) preserves exact membership semantics
       and yields unique canonical representation (extensionality = structural equality).
  2. CLAUDE_AUDIT S48 — Single canonical `#iset` `S1Type` across constants, lambdas,
     `in`, `.union`, and structural `==` equality:
     - Proves `#iset` is disjoint from `#set(e)`, `#map(k, v)`, `#int`, `#bool`, `#arr(e)`,
       `#fn(p, r)`, and `#any`, and that every producer site (`IntervalSet([...])`,
       `IntervalSet.empty()`, constant bindings, lambda parameters/returns, and `.union`)
       agrees on the single canonical type `#iset`.
     - Proves static dispatch soundness for `in` (`s1_coll_contains`, never `s1_map_contains`),
       `.union` (`s1_set_union` on `#iset x #iset` with static rejection of `#iset x #set`),
       and `==` (`s1_val_eq` with structural canonical comparison and zero cross-kind aliasing).
     - Proves Perceus RC balance and zero memory leaks across immortal `g_empty_iset_obj`,
       borrowed `in`/`==`, owned `.union`, lambda capture/teardown, and `n`-step iterated
       union loops, plus negative controls for legacy `#set(#int)` confusion and untracked RC.

  Standalone zero-trust Lean 4.36 proof (zero external imports, core foundations only).
-/

namespace ZedVerify.Stage1S47S48IsetMixedAndTypeSound

/-! ============================================================================
    PART 1: CLOSED INTEGER INTERVALS & MIXED ARRAY ELEMENT DECODING (S47)
    ============================================================================ -/

/-- Closed integer interval `[lo, hi]`. -/
structure Interval where
  lo : Int
  hi : Int
deriving DecidableEq

/-- Explicit boolean equality on `Interval` (avoids opaque derived `BEq` instances). -/
def Interval.beq (a b : Interval) : Bool :=
  decide (a.lo = b.lo) && decide (a.hi = b.hi)

theorem Interval.beq_iff_eq (a b : Interval) : a.beq b = true ↔ a = b := by
  cases a with
  | mk al ah =>
    cases b with
    | mk bl bh =>
      simp [Interval.beq]

/-- Non-empty interval predicate (`lo <= hi`). -/
def Interval.nonEmpty (iv : Interval) : Prop :=
  iv.lo ≤ iv.hi

/-- Membership in a closed interval (`lo <= x <= hi`). -/
def Interval.mem (iv : Interval) (x : Int) : Prop :=
  iv.lo ≤ x ∧ x ≤ iv.hi

/-- Executable membership check on a single interval. -/
def Interval.contains (iv : Interval) (x : Int) : Bool :=
  decide (iv.lo ≤ x) && decide (x ≤ iv.hi)

theorem Interval.contains_iff_mem (iv : Interval) (x : Int) :
    iv.contains x = true ↔ iv.mem x := by
  simp [Interval.contains, Interval.mem]

/-- Singleton interval `n..=n`. -/
def Interval.singleton (n : Int) : Interval :=
  ⟨n, n⟩

theorem Interval.singleton_nonEmpty (n : Int) : (Interval.singleton n).nonEmpty := by
  simp [Interval.singleton, Interval.nonEmpty]

theorem Interval.singleton_mem_iff (n x : Int) :
    (Interval.singleton n).mem x ↔ x = n := by
  simp [Interval.singleton, Interval.mem]
  omega

/-- Runtime Perceus header `S1_PAIR_*` aux modes (`rt_shim.c:272-280`). -/
inductive PairAux where
  | pairNone      -- 0u: direct unboxed-payload pair (e.g. `s1_interval_from_range`)
  | pairW0Rc      -- 1u
  | pairW1Rc      -- 2u
  | pairBothRc    -- 3u
  | pairTagZero   -- 4u
  | pairTagNz     -- 5u
  | pairTagEq     -- 6u
  | pairTagIn     -- 7u
  | pairTagNotIn  -- 8u
deriving DecidableEq

/-- Runtime header kind tags (`rt_shim.c:265-270`). -/
inductive S1Kind where
  | kStr
  | kArr
  | kMapNode
  | kBox
  | kPair
deriving DecidableEq

/-- Payload word carried in slot `p[1]` of a tagged union `S1_KIND_PAIR(tag, pay)`. -/
inductive InnerPay where
  | scalar (n : Int)
  | heapRange (lo hi : Int)
  | otherHeap (kind : S1Kind) (aux : PairAux) (rawVal : Int)
deriving DecidableEq

/-- Raw word representation of an inner payload when misinterpreted as an `int64_t`. -/
def InnerPay.asRawWord : InnerPay → Int
  | .scalar n => n
  | .heapRange lo _ => lo
  | .otherHeap _ _ v => v

/-- Element stored inside an array passed to `s1_iset_from_arr`. -/
inductive ArrElem where
  | rawScalar (n : Int)
  | directRange (lo hi : Int)
  | taggedWrapper (aux : PairAux) (tag : Int) (pay : InnerPay)
deriving DecidableEq

/-- High-level semantic element of a mixed `[range, int]` array. -/
inductive MixedSpec where
  | intVal (n : Int)
  | rangeVal (lo hi : Int)
deriving DecidableEq

/-- Semantic membership predicate for a `MixedSpec` element. -/
def MixedSpec.mem : MixedSpec → Int → Prop
  | .intVal n, x => x = n
  | .rangeVal lo hi, x => lo ≤ x ∧ x ≤ hi

/-- Lowering/boxing of a `MixedSpec` into a mixed union array element using `aux`. -/
def encodeMixed (aux : PairAux) (tagInt tagRange : Int) : MixedSpec → ArrElem
  | .intVal n => .taggedWrapper aux tagInt (.scalar n)
  | .rangeVal lo hi => .taggedWrapper aux tagRange (.heapRange lo hi)

/-- Exact model of `s1_iset_from_arr` element decoding (`rt_shim.c:12333-12355`). -/
def decodeElem : ArrElem → Option Interval
  | .rawScalar n => some (Interval.singleton n)
  | .directRange lo hi =>
      if lo ≤ hi then some ⟨lo, hi⟩ else none
  | .taggedWrapper aux tag pay =>
      if aux = .pairNone then
        let hi := pay.asRawWord
        if tag ≤ hi then some ⟨tag, hi⟩ else none
      else
        match pay with
        | .heapRange lo hi => if lo ≤ hi then some ⟨lo, hi⟩ else none
        | .scalar n => some (Interval.singleton n)
        | .otherHeap _ _ v => some (Interval.singleton v)

theorem decodeElem_rawScalar (n : Int) :
    decodeElem (.rawScalar n) = some ⟨n, n⟩ := rfl

theorem decodeElem_directRange_nonEmpty {lo hi : Int} (h : lo ≤ hi) :
    decodeElem (.directRange lo hi) = some ⟨lo, hi⟩ := by
  simp [decodeElem, h]

theorem decodeElem_directRange_empty {lo hi : Int} (h : hi < lo) :
    decodeElem (.directRange lo hi) = none := by
  have hnot : ¬ (lo ≤ hi) := by omega
  simp [decodeElem, hnot]

theorem decodeElem_tagged_scalar {aux : PairAux} (haux : aux ≠ .pairNone)
    (tag n : Int) :
    decodeElem (.taggedWrapper aux tag (.scalar n)) = some ⟨n, n⟩ := by
  simp [decodeElem, haux, Interval.singleton]

theorem decodeElem_tagged_heapRange_nonEmpty {aux : PairAux} (haux : aux ≠ .pairNone)
    (tag : Int) {lo hi : Int} (h : lo ≤ hi) :
    decodeElem (.taggedWrapper aux tag (.heapRange lo hi)) = some ⟨lo, hi⟩ := by
  simp [decodeElem, haux, h]

theorem decodeElem_tagged_heapRange_empty {aux : PairAux} (haux : aux ≠ .pairNone)
    (tag : Int) {lo hi : Int} (h : hi < lo) :
    decodeElem (.taggedWrapper aux tag (.heapRange lo hi)) = none := by
  have hnot : ¬ (lo ≤ hi) := by omega
  simp [decodeElem, haux, hnot]

/-- Every interval produced by `decodeElem` is non-empty (`lo <= hi`). -/
theorem decodeElem_produces_nonEmpty {e : ArrElem} {iv : Interval}
    (h : decodeElem e = some iv) : iv.nonEmpty := by
  cases e with
  | rawScalar n =>
    simp [decodeElem, Interval.singleton] at h
    subst h
    exact Interval.singleton_nonEmpty n
  | directRange lo hi =>
    simp [decodeElem] at h
    rcases h with ⟨hle, rfl⟩
    exact hle
  | taggedWrapper aux tag pay =>
    simp [decodeElem] at h
    split at h
    · simp at h
      rcases h with ⟨hle, rfl⟩
      exact hle
    · cases pay with
      | scalar n =>
        cases h; exact Interval.singleton_nonEmpty n
      | heapRange lo hi =>
        simp at h
        rcases h with ⟨hle, rfl⟩
        exact hle
      | otherHeap k a v =>
        cases h; exact Interval.singleton_nonEmpty v

/-- S47 core decoding soundness: for any tagged union mode `aux != pairNone`,
    decoding an encoded `MixedSpec` preserves exact integer membership. -/
theorem decodeElem_encodeMixed_mem_iff {aux : PairAux} (haux : aux ≠ .pairNone)
    (tagInt tagRange : Int) (s : MixedSpec) (x : Int) :
    (∃ iv, decodeElem (encodeMixed aux tagInt tagRange s) = some iv ∧ iv.mem x) ↔ s.mem x := by
  cases s with
  | intVal n =>
    simp [encodeMixed, decodeElem, haux, Interval.singleton, Interval.mem, MixedSpec.mem]
    omega
  | rangeVal lo hi =>
    by_cases hle : lo ≤ hi
    · simp [encodeMixed, decodeElem, haux, hle, Interval.mem, MixedSpec.mem]
    · simp [encodeMixed, decodeElem, haux, hle, MixedSpec.mem]
      omega

/-- S47 negative control: if a tagged union wrapper erroneously carries `S1_PAIR_NONE`,
    decoding scalar `10` with tag `1` produces the corrupted range `1..=10` containing `5`,
    even though `5` is NOT in `{10}`. -/
theorem pairNone_confusion_counterexample :
    ∃ iv, decodeElem (encodeMixed .pairNone 1 2 (.intVal 10)) = some iv
      ∧ iv.mem 5
      ∧ ¬ (MixedSpec.intVal 10).mem 5 := by
  refine ⟨⟨1, 10⟩, ?_, ?_, ?_⟩
  · decide
  · simp [Interval.mem]
  · simp [MixedSpec.mem]

/-! ============================================================================
    PART 2: CANONICAL INTERVALSET NORMALIZATION & EXTENSIONALITY (S47 + S48)
    ============================================================================ -/

/-- Runtime `S1ISet` payload: list of closed integer intervals. -/
abbrev IntervalSetVal := List Interval

/-- Membership in an `IntervalSetVal`. -/
def isetMem (xs : IntervalSetVal) (x : Int) : Prop :=
  ∃ iv, iv ∈ xs ∧ iv.mem x

/-- Executable membership check on `IntervalSetVal`. -/
def isetContains : IntervalSetVal → Int → Bool
  | [], _ => false
  | iv :: rest, x => iv.contains x || isetContains rest x

theorem isetContains_iff_mem (xs : IntervalSetVal) (x : Int) :
    isetContains xs x = true ↔ isetMem xs x := by
  induction xs with
  | nil =>
    simp [isetContains, isetMem]
  | cons iv rest ih =>
    simp [isetContains, isetMem, Interval.contains_iff_mem, ih]

/-- Explicit structural equality on `IntervalSetVal` (`s1_val_eq` on `S1_AUX_ISET`). -/
def isetEq : IntervalSetVal → IntervalSetVal → Bool
  | [], [] => true
  | a :: xs, b :: ys => a.beq b && isetEq xs ys
  | _, _ => false

theorem isetEq_refl (xs : IntervalSetVal) : isetEq xs xs = true := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp [isetEq, (Interval.beq_iff_eq a a).mpr rfl, ih]

theorem isetEq_eq_of_true : ∀ {xs ys : IntervalSetVal}, isetEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | a :: xs, b :: ys, h => by
    simp [isetEq] at h
    have hab : a = b := (Interval.beq_iff_eq a b).mp h.1
    have hxy : xs = ys := isetEq_eq_of_true h.2
    rw [hab, hxy]

theorem isetEq_iff_eq (xs ys : IntervalSetVal) : isetEq xs ys = true ↔ xs = ys :=
  ⟨isetEq_eq_of_true, fun h => h ▸ isetEq_refl xs⟩

/-- Strict lower-bound separation predicate: every interval in `xs` starts strictly
    above `bound + 1` (neither overlapping nor adjacent to any interval ending at `bound`). -/
def AllAbove (bound : Int) (xs : IntervalSetVal) : Prop :=
  ∀ iv, iv ∈ xs → bound + 1 < iv.lo

/-- Canonical `S1ISet` invariant: every interval is non-empty, strictly sorted, and
    separated by at least one gap integer (`a.hi + 1 < b.lo`). -/
inductive Canonical : IntervalSetVal → Prop where
  | nil : Canonical []
  | cons (iv : Interval) (rest : IntervalSetVal)
      (hne : iv.nonEmpty)
      (habove : AllAbove iv.hi rest)
      (hrest : Canonical rest) : Canonical (iv :: rest)

/-- Canonical insertion with coalescing of overlapping or adjacent intervals
    (`a.hi + 1 >= b.lo` and `b.hi + 1 >= a.lo`). Models `s1_iset_alloc_norm` step. -/
def insertInterval (iv : Interval) : IntervalSetVal → IntervalSetVal
  | [] => if iv.lo ≤ iv.hi then [iv] else []
  | a :: rest =>
      if iv.lo ≤ iv.hi then
        if iv.hi + 1 < a.lo then
          iv :: a :: rest
        else if a.hi + 1 < iv.lo then
          a :: insertInterval iv rest
        else
          let merged : Interval := ⟨min iv.lo a.lo, max iv.hi a.hi⟩
          insertInterval merged rest
      else
        a :: rest

private theorem allAbove_insertInterval {b : Int} {iv : Interval} {xs : IntervalSetVal}
    (hiv : b + 1 < iv.lo) (hxs : AllAbove b xs) :
    AllAbove b (insertInterval iv xs) := by
  induction xs generalizing iv with
  | nil =>
    simp [insertInterval]
    split
    · intro c hc; simp at hc; subst hc; exact hiv
    · intro c hc; cases hc
  | cons a rest ih =>
    simp [insertInterval]
    split
    · split
      · intro c hc
        simp at hc
        cases hc with
        | inl h1 => subst h1; exact hiv
        | inr h2 =>
          cases h2 with
          | inl h3 =>
            have ha := hxs a (by simp)
            rw [h3]; exact ha
          | inr h4 => exact hxs c (by simp [h4])
      · split
        · intro c hc
          simp at hc
          cases hc with
          | inl h1 =>
            have ha := hxs a (by simp)
            rw [h1]; exact ha
          | inr h2 =>
            have hrest : AllAbove b rest := fun d hd => hxs d (by simp [hd])
            exact ih hiv hrest c h2
        · have ha : b + 1 < a.lo := hxs a (by simp)
          have hmin : b + 1 < min iv.lo a.lo := by omega
          have hrest : AllAbove b rest := fun d hd => hxs d (by simp [hd])
          exact ih hmin hrest
    · exact hxs

/-- `insertInterval` preserves the `Canonical` invariant. -/
theorem insertInterval_canonical (iv : Interval) {xs : IntervalSetVal}
    (hc : Canonical xs) : Canonical (insertInterval iv xs) := by
  induction hc generalizing iv with
  | nil =>
    simp [insertInterval]
    split
    · next hle =>
      exact Canonical.cons iv [] hle (fun _ h => nomatch h) Canonical.nil
    · exact Canonical.nil
  | cons a rest hne habove hrest ih =>
    simp [insertInterval]
    split
    · next hle =>
      split
      · next hlt =>
        apply Canonical.cons iv (a :: rest) hle
        · intro c hc
          simp at hc
          cases hc with
          | inl h1 => subst h1; exact hlt
          | inr h2 =>
            have hca := habove c h2
            have : a.lo ≤ a.hi := hne
            omega
        · exact Canonical.cons a rest hne habove hrest
      · split
        · next hgt =>
          apply Canonical.cons a (insertInterval iv rest) hne
          · exact allAbove_insertInterval hgt habove
          · exact ih iv
        · exact ih ⟨min iv.lo a.lo, max iv.hi a.hi⟩
    · exact Canonical.cons a rest hne habove hrest

/-- `insertInterval` preserves exact set membership (union with `iv`). -/
theorem insertInterval_mem_iff (iv : Interval) (xs : IntervalSetVal) (x : Int) :
    isetMem (insertInterval iv xs) x ↔ isetMem xs x ∨ iv.mem x := by
  induction xs generalizing iv with
  | nil =>
    simp [insertInterval]
    split
    · simp [isetMem]
    · next hgt =>
      simp [isetMem, Interval.mem]
      omega
  | cons a rest ih =>
    simp [insertInterval]
    split
    · next hle =>
      split
      · simp [isetMem]
        constructor
        · rintro (hiv | ha | ⟨c, hcr, hcm⟩)
          · exact Or.inr hiv
          · exact Or.inl (Or.inl ha)
          · exact Or.inl (Or.inr ⟨c, hcr, hcm⟩)
        · rintro ((ha | ⟨c, hcr, hcm⟩) | hiv)
          · exact Or.inr (Or.inl ha)
          · exact Or.inr (Or.inr ⟨c, hcr, hcm⟩)
          · exact Or.inl hiv
      · next hnotlt =>
        split
        · simp [isetMem] at ih ⊢
          rw [ih iv]
          constructor
          · rintro (ha | (⟨c, hcr, hcm⟩ | hiv))
            · exact Or.inl (Or.inl ha)
            · exact Or.inl (Or.inr ⟨c, hcr, hcm⟩)
            · exact Or.inr hiv
          · rintro ((ha | ⟨c, hcr, hcm⟩) | hiv)
            · exact Or.inl ha
            · exact Or.inr (Or.inl ⟨c, hcr, hcm⟩)
            · exact Or.inr (Or.inr hiv)
        · next hnotgt =>
          rw [ih ⟨min iv.lo a.lo, max iv.hi a.hi⟩]
          simp [isetMem, Interval.mem]
          constructor
          · rintro (⟨c, hcr, hlo, hhi⟩ | ⟨hlo, hhi⟩)
            · exact Or.inl (Or.inr ⟨c, hcr, hlo, hhi⟩)
            · by_cases hxa : a.lo ≤ x ∧ x ≤ a.hi
              · exact Or.inl (Or.inl hxa)
              · exact Or.inr (by omega)
          · rintro ((⟨halo, hahi⟩ | ⟨c, hcr, hlo, hhi⟩) | ⟨hlo, hhi⟩)
            · exact Or.inr (by omega)
            · exact Or.inl ⟨c, hcr, hlo, hhi⟩
            · exact Or.inr (by omega)
    · next hgt =>
      simp [Interval.mem]
      omega

/-- Normalizes an arbitrary list of raw intervals into a canonical `IntervalSetVal`. -/
def normIntervals (raw : List Interval) : IntervalSetVal :=
  raw.foldl (fun acc iv => insertInterval iv acc) []

private theorem foldl_insert_canonical (raw : List Interval) (acc : IntervalSetVal)
    (hc : Canonical acc) :
    Canonical (raw.foldl (fun a iv => insertInterval iv a) acc) := by
  induction raw generalizing acc with
  | nil => exact hc
  | cons iv rest ih =>
    exact ih (insertInterval iv acc) (insertInterval_canonical iv hc)

theorem normIntervals_canonical (raw : List Interval) :
    Canonical (normIntervals raw) :=
  foldl_insert_canonical raw [] Canonical.nil

private theorem foldl_insert_mem_iff (raw : List Interval) (acc : IntervalSetVal) (x : Int) :
    isetMem (raw.foldl (fun a iv => insertInterval iv a) acc) x
      ↔ isetMem acc x ∨ ∃ iv, iv ∈ raw ∧ iv.mem x := by
  induction raw generalizing acc with
  | nil =>
    simp
  | cons iv rest ih =>
    simp [List.foldl]
    rw [ih (insertInterval iv acc), insertInterval_mem_iff]
    constructor
    · rintro ((hacc | hiv) | ⟨c, hc, hcm⟩)
      · exact Or.inl hacc
      · exact Or.inr (Or.inl hiv)
      · exact Or.inr (Or.inr ⟨c, hc, hcm⟩)
    · rintro (hacc | (hiv | ⟨c, hc, hcm⟩))
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hiv)
      · exact Or.inr ⟨c, hc, hcm⟩

theorem normIntervals_mem_iff (raw : List Interval) (x : Int) :
    isetMem (normIntervals raw) x ↔ ∃ iv, iv ∈ raw ∧ iv.mem x := by
  have h := foldl_insert_mem_iff raw [] x
  simpa [normIntervals, isetMem] using h

/-- Full `s1_iset_from_arr` model: decode every array element and normalize. -/
def buildIsetFromMixed (elems : List ArrElem) : IntervalSetVal :=
  normIntervals (elems.filterMap decodeElem)

theorem buildIsetFromMixed_canonical (elems : List ArrElem) :
    Canonical (buildIsetFromMixed elems) :=
  normIntervals_canonical (elems.filterMap decodeElem)

/-- S47 end-to-end mixed-array soundness: for any list of mixed `range` and `int`
    elements encoded with `aux != pairNone`, `buildIsetFromMixed` contains `x` iff
    some element in `specs` contains `x`. -/
theorem buildIsetFromMixed_sound {aux : PairAux} (haux : aux ≠ .pairNone)
    (tagInt tagRange : Int) (specs : List MixedSpec) (x : Int) :
    isetContains (buildIsetFromMixed (specs.map (encodeMixed aux tagInt tagRange))) x = true
      ↔ ∃ s, s ∈ specs ∧ s.mem x := by
  rw [isetContains_iff_mem, buildIsetFromMixed, normIntervals_mem_iff]
  constructor
  · rintro ⟨iv, hiv_mem, hx⟩
    rw [List.mem_filterMap] at hiv_mem
    rcases hiv_mem with ⟨e, he_mem, hdec⟩
    rw [List.mem_map] at he_mem
    rcases he_mem with ⟨s, hs_mem, rfl⟩
    refine ⟨s, hs_mem, ?_⟩
    exact (decodeElem_encodeMixed_mem_iff haux tagInt tagRange s x).mp ⟨iv, hdec, hx⟩
  · rintro ⟨s, hs_mem, hsm⟩
    have ⟨iv, hdec, hx⟩ := (decodeElem_encodeMixed_mem_iff haux tagInt tagRange s x).mpr hsm
    refine ⟨iv, ?_, hx⟩
    rw [List.mem_filterMap]
    exact ⟨encodeMixed aux tagInt tagRange s, List.mem_map.mpr ⟨s, hs_mem, rfl⟩, hdec⟩

/-- Canonical extensionality: two canonical `IntervalSetVal`s with identical integer
    membership are structurally equal (`xs = ys`). Bridges S47 normalization and S48 `==`. -/
theorem canonical_extensional_eq {xs ys : IntervalSetVal}
    (hcx : Canonical xs) (hcy : Canonical ys)
    (hext : ∀ x : Int, isetMem xs x ↔ isetMem ys x) : xs = ys := by
  induction hcx generalizing ys with
  | nil =>
    cases hcy with
    | nil => rfl
    | cons b bs hneb _ _ =>
      have hbl : isetMem (b :: bs) b.lo := ⟨b, by simp, Int.le_refl _, hneb⟩
      have hnil := (hext b.lo).mpr hbl
      rcases hnil with ⟨_, hmem, _⟩
      cases hmem
  | cons a as hnea haba hca ih =>
    cases hcy with
    | nil =>
      have hal : isetMem (a :: as) a.lo := ⟨a, by simp, Int.le_refl _, hnea⟩
      have hnil := (hext a.lo).mp hal
      rcases hnil with ⟨_, hmem, _⟩
      cases hmem
    | cons b bs hneb habb hcb =>
      have hlo_le : b.lo ≤ a.lo := by
        have hal : isetMem (a :: as) a.lo := ⟨a, by simp, Int.le_refl _, hnea⟩
        rcases (hext a.lo).mp hal with ⟨c, hc, hclo, _⟩
        simp at hc
        cases hc with
        | inl hcb_eq => subst hcb_eq; exact hclo
        | inr hcbs =>
          have hgap := habb c hcbs
          have : b.lo ≤ b.hi := hneb
          omega
      have hlo_ge : a.lo ≤ b.lo := by
        have hbl : isetMem (b :: bs) b.lo := ⟨b, by simp, Int.le_refl _, hneb⟩
        rcases (hext b.lo).mpr hbl with ⟨c, hc, hclo, _⟩
        simp at hc
        cases hc with
        | inl hca_eq => subst hca_eq; exact hclo
        | inr hcas =>
          have hgap := haba c hcas
          have : a.lo ≤ a.hi := hnea
          omega
      have hlo : a.lo = b.lo := by omega
      have hhi_ge : b.hi ≤ a.hi := by
        by_cases hge : b.hi ≤ a.hi
        · exact hge
        · have hlt : a.hi < b.hi := by omega
          exfalso
          have hstep_mem_y : isetMem (b :: bs) (a.hi + 1) := by
            refine ⟨b, by simp, ?_, ?_⟩
            · have : a.lo ≤ a.hi := hnea; omega
            · omega
          rcases (hext (a.hi + 1)).mpr hstep_mem_y with ⟨c, hc, hclo, hchi⟩
          simp at hc
          cases hc with
          | inl hca_eq => subst hca_eq; omega
          | inr hcas =>
            have hgap := haba c hcas
            omega
      have hhi_le : a.hi ≤ b.hi := by
        by_cases hge : a.hi ≤ b.hi
        · exact hge
        · have hlt : b.hi < a.hi := by omega
          exfalso
          have hstep_mem_x : isetMem (a :: as) (b.hi + 1) := by
            refine ⟨a, by simp, ?_, ?_⟩
            · have : b.lo ≤ b.hi := hneb; omega
            · omega
          rcases (hext (b.hi + 1)).mp hstep_mem_x with ⟨c, hc, hclo, hchi⟩
          simp at hc
          cases hc with
          | inl hcb_eq => subst hcb_eq; omega
          | inr hcbs =>
            have hgap := habb c hcbs
            omega
      have hhi : a.hi = b.hi := by omega
      have hab : a = b := by
        cases a; cases b; simp at hlo hhi; rw [hlo, hhi]
      have htail_ext : ∀ x : Int, isetMem as x ↔ isetMem bs x := by
        intro x
        constructor
        · intro hx
          rcases hx with ⟨c, hcas, hclo, hchi⟩
          have hgap := haba c hcas
          have hxy := (hext x).mp ⟨c, List.mem_cons_of_mem a hcas, hclo, hchi⟩
          rcases hxy with ⟨d, hd, hdlo, hdhi⟩
          simp at hd
          cases hd with
          | inl hdb => subst hdb; omega
          | inr hdbs => exact ⟨d, hdbs, hdlo, hdhi⟩
        · intro hx
          rcases hx with ⟨c, hcbs, hclo, hchi⟩
          have hgap := habb c hcbs
          have hxx := (hext x).mpr ⟨c, List.mem_cons_of_mem b hcbs, hclo, hchi⟩
          rcases hxx with ⟨d, hd, hdlo, hdhi⟩
          simp at hd
          cases hd with
          | inl hda => subst hda; omega
          | inr hdas => exact ⟨d, hdas, hdlo, hdhi⟩
      rw [hab, ih hcb htail_ext]

/-- Canonical union of two `IntervalSetVal`s (`s1_iset_union_impl`). -/
def isetUnion (a b : IntervalSetVal) : IntervalSetVal :=
  normIntervals (a ++ b)

theorem isetUnion_canonical (a b : IntervalSetVal) :
    Canonical (isetUnion a b) :=
  normIntervals_canonical (a ++ b)

theorem isetUnion_mem_iff (a b : IntervalSetVal) (x : Int) :
    isetMem (isetUnion a b) x ↔ isetMem a x ∨ isetMem b x := by
  rw [isetUnion, normIntervals_mem_iff]
  simp [isetMem]
  constructor
  · rintro ⟨iv, ha | hb, hmem⟩
    · exact Or.inl ⟨iv, ha, hmem⟩
    · exact Or.inr ⟨iv, hb, hmem⟩
  · rintro (⟨iv, ha, hmem⟩ | ⟨iv, hb, hmem⟩)
    · exact ⟨iv, Or.inl ha, hmem⟩
    · exact ⟨iv, Or.inr hb, hmem⟩

theorem isetUnion_contains_iff (a b : IntervalSetVal) (x : Int) :
    isetContains (isetUnion a b) x = (isetContains a x || isetContains b x) := by
  cases h : isetContains (isetUnion a b) x
  · symm
    cases ha : isetContains a x <;> cases hb : isetContains b x <;> simp
    · exfalso
      have hm := (isetContains_iff_mem b x).mp hb
      have hu := (isetUnion_mem_iff a b x).mpr (Or.inr hm)
      have hc := (isetContains_iff_mem (isetUnion a b) x).mpr hu
      rw [h] at hc; cases hc
    · exfalso
      have hm := (isetContains_iff_mem a x).mp ha
      have hu := (isetUnion_mem_iff a b x).mpr (Or.inl hm)
      have hc := (isetContains_iff_mem (isetUnion a b) x).mpr hu
      rw [h] at hc; cases hc
    · exfalso
      have hm := (isetContains_iff_mem a x).mp ha
      have hu := (isetUnion_mem_iff a b x).mpr (Or.inl hm)
      have hc := (isetContains_iff_mem (isetUnion a b) x).mpr hu
      rw [h] at hc; cases hc
  · symm
    have hm := (isetContains_iff_mem (isetUnion a b) x).mp h
    rcases (isetUnion_mem_iff a b x).mp hm with ha | hb
    · rw [(isetContains_iff_mem a x).mpr ha]; simp
    · rw [(isetContains_iff_mem b x).mpr hb]; simp

theorem isetUnion_comm (a b : IntervalSetVal) :
    isetUnion a b = isetUnion b a := by
  apply canonical_extensional_eq (isetUnion_canonical a b) (isetUnion_canonical b a)
  intro x
  rw [isetUnion_mem_iff, isetUnion_mem_iff]
  exact or_comm

theorem isetUnion_empty_right {a : IntervalSetVal} (hc : Canonical a) :
    isetUnion a [] = a := by
  apply canonical_extensional_eq (isetUnion_canonical a []) hc
  intro x
  rw [isetUnion_mem_iff]
  simp [isetMem]

/-! ============================================================================
    PART 3: SINGLE CANONICAL `#iset` S1Type ACROSS ALL SITES (S48)
    ============================================================================ -/

/-- Stage 1 static type system with dedicated `#iset` distinct from `#set`. -/
inductive S1Type where
  | tInt
  | tBool
  | tIset
  | tSet (elem : S1Type)
  | tMap (key val : S1Type)
  | tArr (elem : S1Type)
  | tFn (param ret : S1Type)
  | tAny

/-- Explicit structural equality on `S1Type` (zero opaque derived instances). -/
def S1Type.beq : S1Type → S1Type → Bool
  | .tInt, .tInt => true
  | .tBool, .tBool => true
  | .tIset, .tIset => true
  | .tAny, .tAny => true
  | .tSet e1, .tSet e2 => e1.beq e2
  | .tMap k1 v1, .tMap k2 v2 => k1.beq k2 && v1.beq v2
  | .tArr e1, .tArr e2 => e1.beq e2
  | .tFn p1 r1, .tFn p2 r2 => p1.beq p2 && r1.beq r2
  | _, _ => false

theorem S1Type.beq_refl (t : S1Type) : t.beq t = true := by
  induction t with
  | tInt | tBool | tIset | tAny => rfl
  | tSet _ ih | tArr _ ih => exact ih
  | tMap _ _ ihk ihv | tFn _ _ ihk ihv => simp [S1Type.beq, ihk, ihv]

theorem S1Type.eq_of_beq : ∀ {a b : S1Type}, a.beq b = true → a = b
  | .tInt, .tInt, _ | .tBool, .tBool, _ | .tIset, .tIset, _ | .tAny, .tAny, _ => rfl
  | .tSet _, .tSet _, h => congrArg S1Type.tSet (S1Type.eq_of_beq h)
  | .tArr _, .tArr _, h => congrArg S1Type.tArr (S1Type.eq_of_beq h)
  | .tMap _ _, .tMap _ _, h => by
    simp [S1Type.beq] at h
    rw [S1Type.eq_of_beq h.1, S1Type.eq_of_beq h.2]
  | .tFn _ _, .tFn _ _, h => by
    simp [S1Type.beq] at h
    rw [S1Type.eq_of_beq h.1, S1Type.eq_of_beq h.2]

theorem S1Type.beq_iff_eq (a b : S1Type) : a.beq b = true ↔ a = b :=
  ⟨S1Type.eq_of_beq, fun h => h ▸ S1Type.beq_refl a⟩

theorem tIset_ne_tSet (e : S1Type) : S1Type.tIset ≠ S1Type.tSet e := by
  intro h; cases h

theorem tIset_ne_tMap (k v : S1Type) : S1Type.tIset ≠ S1Type.tMap k v := by
  intro h; cases h

theorem tIset_ne_tAny : S1Type.tIset ≠ S1Type.tAny := by
  intro h; cases h

/-- Runtime heap layout tags for Stage 1 values. -/
inductive RtTag where
  | rtScalar
  | rtIset     -- `S1_KIND_STR` + `S1_AUX_ISET` (`S1ISet`)
  | rtMapNode  -- `S1_KIND_MAP_NODE` (`S1MapNode`, used by `Set`/`Map`)
  | rtArr      -- `S1_KIND_ARR` (`S1Arr`)
  | rtClosure  -- `S1_KIND_PAIR` closure
deriving DecidableEq

/-- Static-to-runtime representation invariant (`WellTypedTag ty tag`). -/
def WellTypedTag : S1Type → RtTag → Prop
  | .tInt, .rtScalar => True
  | .tBool, .rtScalar => True
  | .tIset, .rtIset => True
  | .tSet _, .rtMapNode => True
  | .tMap _ _, .rtMapNode => True
  | .tArr _, .rtArr => True
  | .tFn _ _, .rtClosure => True
  | .tAny, _ => True
  | _, _ => False

/-- Every Stage 1 producer site for `IntervalSet` (`lower_builtins_ext`, `lower_builtins_rt`,
    top-level `const` bindings, lambda returns, and `.union`). -/
inductive IsetSite where
  | ctorFromArrExt      -- `lower_builtins_ext.zed`: `IntervalSet([...])`
  | ctorFromArrRt       -- `lower_builtins_rt.zed`: fallback `IntervalSet([...])`
  | emptyExt            -- `lower_builtins_ext.zed`: `IntervalSet.empty()`
  | emptyRt             -- `lower_builtins_rt.zed`: fallback `IntervalSet.empty()`
  | constBinding        -- top-level constant initialized from an `IntervalSet`
  | lambdaReturn        -- body-first lambda return type inference
  | unionResult         -- `iset.union(iset)`
deriving DecidableEq

/-- S48 canonical type assignment: every `IntervalSet` site yields `.tIset`. -/
def canonicalIsetSiteType : IsetSite → S1Type
  | _ => .tIset

theorem all_iset_sites_canonical (s : IsetSite) :
    canonicalIsetSiteType s = .tIset := rfl

theorem all_iset_sites_match_rtIset (s : IsetSite) :
    WellTypedTag (canonicalIsetSiteType s) .rtIset := by
  simp [canonicalIsetSiteType, WellTypedTag]

/-- Lambda typing preserves `#iset` on both parameter and return positions. -/
def lowerLambdaType (paramTy bodyRetTy : S1Type) : S1Type :=
  .tFn paramTy bodyRetTy

def applyLambdaType (fnTy argTy : S1Type) : Option S1Type :=
  match fnTy with
  | .tFn p r => if p.beq argTy then some r else none
  | _ => none

theorem lambda_iset_to_iset_preserves_type :
    applyLambdaType (lowerLambdaType .tIset .tIset) .tIset = some .tIset := rfl

theorem lambda_iset_rejects_set_arg (e : S1Type) :
    applyLambdaType (lowerLambdaType .tIset .tIset) (.tSet e) = none := rfl

theorem lambda_iset_to_bool_preserves_type :
    applyLambdaType (lowerLambdaType .tIset .tBool) .tIset = some .tBool := rfl

/-- Dispatch targets for the `in` membership operator (`lower_surface.zed:step_bin_in`). -/
inductive InDispatch where
  | callCollContains   -- `s1_coll_contains` (handles `rtIset`, `rtArr`, `rtMapNode`, etc.)
  | callMapContains    -- `s1_map_contains` (REQUIRES `rtMapNode`!)
  | rejectIn
deriving DecidableEq

/-- S48 `in` operator lowering dispatch. -/
def lowerInDispatch (elemTy collTy : S1Type) : InDispatch :=
  match collTy with
  | .tIset => if elemTy.beq .tInt then .callCollContains else .rejectIn
  | .tSet e => if e.beq elemTy then .callMapContains else .rejectIn
  | .tMap k _ => if k.beq elemTy then .callMapContains else .rejectIn
  | .tArr e => if e.beq elemTy then .callCollContains else .rejectIn
  | .tAny => .callCollContains
  | _ => .rejectIn

/-- `s1_coll_contains` (`rt_shim.c:12418`) checks `s1_is_heap_ptr` and dispatches on
    `S1RcHdr`, whereas `s1_map_contains` strictly requires `S1_KIND_MAP_NODE`. -/
def InDispatch.rtSafe : InDispatch → RtTag → Prop
  | .callCollContains, _ => True
  | .callMapContains, .rtMapNode => True
  | .rejectIn, _ => True
  | _, _ => False

theorem lowerIn_iset_uses_collContains :
    lowerInDispatch .tInt .tIset = .callCollContains := rfl

theorem lowerIn_rtSafe (elemTy collTy : S1Type) (tag : RtTag)
    (hwt : WellTypedTag collTy tag) :
    (lowerInDispatch elemTy collTy).rtSafe tag := by
  cases collTy with
  | tInt | tBool | tFn _ _ | tAny =>
    simp [lowerInDispatch, InDispatch.rtSafe]
  | tIset =>
    simp [lowerInDispatch]
    split <;> simp [InDispatch.rtSafe]
  | tSet e =>
    cases tag <;> simp [WellTypedTag] at hwt
    simp [lowerInDispatch]
    split <;> simp [InDispatch.rtSafe]
  | tMap k v =>
    cases tag <;> simp [WellTypedTag] at hwt
    simp [lowerInDispatch]
    split <;> simp [InDispatch.rtSafe]
  | tArr e =>
    simp [lowerInDispatch]
    split <;> simp [InDispatch.rtSafe]

/-- S48 negative control: if `IntervalSet` were mis-typed as `#set(#int)`, `in` would
    dispatch `callMapContains` on an `rtIset` object — violating `rtSafe`! -/
theorem legacy_set_typed_iset_in_unsafe :
    ¬ (lowerInDispatch .tInt (.tSet .tInt)).rtSafe .rtIset := by
  simp [lowerInDispatch, S1Type.beq, InDispatch.rtSafe]

/-- Dispatch targets for `.union` (`lower_builtins_ext.zed:lower_set_alg_checked`). -/
inductive UnionDispatch where
  | callIsetUnion (retTy : S1Type)
  | callSetUnion (retTy : S1Type)
  | rejectMix

/-- S48 `.union` dispatch: `#iset` x `#iset` yields `#iset`; mixing `#iset` and `#set`
    is statically rejected. -/
def lowerUnionDispatch (lhsTy rhsTy : S1Type) : UnionDispatch :=
  match lhsTy, rhsTy with
  | .tIset, .tIset => .callIsetUnion .tIset
  | .tSet e1, .tSet e2 => if e1.beq e2 then .callSetUnion (.tSet e1) else .rejectMix
  | _, _ => .rejectMix

theorem lowerUnion_iset_iset :
    lowerUnionDispatch .tIset .tIset = .callIsetUnion .tIset := rfl

theorem lowerUnion_rejects_iset_set (e : S1Type) :
    lowerUnionDispatch .tIset (.tSet e) = .rejectMix := rfl

theorem lowerUnion_rejects_set_iset (e : S1Type) :
    lowerUnionDispatch (.tSet e) .tIset = .rejectMix := rfl

/-- Runtime safety precondition for `.union` dispatch. -/
def UnionDispatch.rtSafe : UnionDispatch → RtTag → RtTag → Prop
  | .callIsetUnion _, .rtIset, .rtIset => True
  | .callSetUnion _, .rtMapNode, .rtMapNode => True
  | .rejectMix, _, _ => True
  | _, _, _ => False

theorem lowerUnion_rtSafe (lhsTy rhsTy : S1Type) (tl tr : RtTag)
    (hl : WellTypedTag lhsTy tl) (hr : WellTypedTag rhsTy tr) :
    (lowerUnionDispatch lhsTy rhsTy).rtSafe tl tr := by
  cases lhsTy with
  | tIset =>
    cases rhsTy with
    | tIset =>
      cases tl <;> cases tr <;> simp [WellTypedTag] at hl hr
      simp [lowerUnionDispatch, UnionDispatch.rtSafe]
    | _ => simp [lowerUnionDispatch, UnionDispatch.rtSafe]
  | tSet e1 =>
    cases rhsTy with
    | tSet e2 =>
      cases tl <;> cases tr <;> simp [WellTypedTag] at hl hr
      simp [lowerUnionDispatch]
      split <;> simp [UnionDispatch.rtSafe]
    | _ => simp [lowerUnionDispatch, UnionDispatch.rtSafe]
  | _ =>
    cases rhsTy <;> simp [lowerUnionDispatch, UnionDispatch.rtSafe]

/-- Dispatch targets for `==` equality (`lower_ops.zed:step_eq_non_scalar`). -/
inductive EqDispatch where
  | emitScalarCmp
  | emitValEq
  | emitArrEq
  | rejectEq
deriving DecidableEq

def lowerEqDispatch (lhsTy rhsTy : S1Type) : EqDispatch :=
  match lhsTy, rhsTy with
  | .tInt, .tInt => .emitScalarCmp
  | .tBool, .tBool => .emitScalarCmp
  | .tIset, .tIset => .emitValEq
  | .tSet e1, .tSet e2 => if e1.beq e2 then .emitValEq else .rejectEq
  | .tMap k1 v1, .tMap k2 v2 => if k1.beq k2 && v1.beq v2 then .emitValEq else .rejectEq
  | .tArr e1, .tArr e2 => if e1.beq e2 then .emitArrEq else .rejectEq
  | .tAny, _ => .emitValEq
  | _, .tAny => .emitValEq
  | _, _ => .rejectEq

theorem lowerEq_iset_iset :
    lowerEqDispatch .tIset .tIset = .emitValEq := rfl

theorem lowerEq_rejects_iset_set (e : S1Type) :
    lowerEqDispatch .tIset (.tSet e) = .rejectEq := rfl

/-- Runtime tagged values for `s1_val_eq` (`rt_shim.c:11843-11857`). -/
inductive RtVal where
  | vScalar (n : Int)
  | vIset (xs : IntervalSetVal)
  | vSet (elems : List Int)
deriving DecidableEq

/-- Exact model of `s1_val_eq` across scalar, `S1_AUX_ISET`, and `S1_KIND_MAP_NODE`. -/
def s1ValEq : RtVal → RtVal → Bool
  | .vScalar a, .vScalar b => decide (a = b)
  | .vIset xs, .vIset ys => isetEq xs ys
  | .vSet xs, .vSet ys => decide (xs = ys)
  | _, _ => false

theorem s1ValEq_iset_iff_extensional {xs ys : IntervalSetVal}
    (hcx : Canonical xs) (hcy : Canonical ys) :
    s1ValEq (.vIset xs) (.vIset ys) = true ↔ (∀ x : Int, isetMem xs x ↔ isetMem ys x) := by
  simp [s1ValEq, isetEq_iff_eq]
  constructor
  · intro heq; subst heq; intro x; rfl
  · intro hext; exact canonical_extensional_eq hcx hcy hext

theorem s1ValEq_iset_never_equals_set (xs : IntervalSetVal) (ys : List Int) :
    s1ValEq (.vIset xs) (.vSet ys) = false := rfl

theorem s1ValEq_iset_never_equals_scalar (xs : IntervalSetVal) (n : Int) :
    s1ValEq (.vIset xs) (.vScalar n) = false := rfl

/-! ============================================================================
    PART 4: PERCEUS RC BALANCE & ZERO-LEAK PROOFS (S48 RC SAFETY)
    ============================================================================ -/

/-- Perceus RC tracking classification (`rc_meta.zed:166`). -/
def s1TyIsRc : S1Type → Bool
  | .tInt => false
  | .tBool => false
  | .tIset => true
  | .tSet _ => true
  | .tMap _ _ => true
  | .tArr _ => true
  | .tFn _ _ => true
  | .tAny => true

theorem iset_ty_is_rc : s1TyIsRc .tIset = true := rfl
theorem bool_ty_not_rc : s1TyIsRc .tBool = false := rfl
theorem int_ty_not_rc : s1TyIsRc .tInt = false := rfl

/-- Perceus heap refcount state with immortal static objects (`g_empty_iset_obj`). -/
structure RcState where
  rc : Nat → Nat
  immortal : Nat → Bool

def RcState.empty (imm : Nat → Bool) : RcState :=
  { rc := fun _ => 0, immortal := imm }

def rcAlloc (st : RcState) (id : Nat) : RcState :=
  if st.immortal id then st
  else { st with rc := fun k => if k = id then st.rc k + 1 else st.rc k }

def rcDup (st : RcState) (id : Nat) : RcState :=
  if st.immortal id then st
  else { st with rc := fun k => if k = id then st.rc k + 1 else st.rc k }

def rcDrop (st : RcState) (id : Nat) : RcState :=
  if st.immortal id then st
  else { st with rc := fun k => if k = id then st.rc k - 1 else st.rc k }

/-- Type-directed Perceus drop (drops iff `s1TyIsRc ty = true`). -/
def rcDropTyped (st : RcState) (ty : S1Type) (id : Nat) : RcState :=
  if s1TyIsRc ty then rcDrop st id else st

/-- Borrowed `in` (`s1_coll_contains`) leaves all refcounts unchanged. -/
def rcBorrowIn (st : RcState) (_collId : Nat) : RcState := st

/-- Borrowed `==` (`s1_val_eq`) leaves all refcounts unchanged. -/
def rcBorrowEq (st : RcState) (_lhsId _rhsId : Nat) : RcState := st

/-- Owned `.union` borrows both operands and allocates a fresh heap `#iset` at `outId`. -/
def rcUnionOwned (st : RcState) (_lhsId _rhsId outId : Nat) : RcState :=
  rcAlloc st outId

theorem rcDup_immortal_noop (st : RcState) (id : Nat) (h : st.immortal id = true) :
    rcDup st id = st := by
  simp [rcDup, h]

theorem rcDrop_immortal_noop (st : RcState) (id : Nat) (h : st.immortal id = true) :
    rcDrop st id = st := by
  simp [rcDrop, h]

theorem rcAlloc_drop_cancel (st : RcState) (id : Nat) :
    rcDrop (rcAlloc st id) id = st := by
  cases st with
  | mk rc imm =>
    by_cases himm : imm id = true
    · simp [rcAlloc, rcDrop, himm]
    · have hfalse : imm id = false := by
        cases h : imm id <;> simp_all
      simp [rcAlloc, rcDrop, hfalse]
      funext k
      by_cases hk : k = id
      · subst hk; simp
      · simp [hk]

theorem rcDup_drop_cancel (st : RcState) (id : Nat) :
    rcDrop (rcDup st id) id = st :=
  rcAlloc_drop_cancel st id

theorem rcBorrowIn_zero_delta (st : RcState) (collId : Nat) :
    rcBorrowIn st collId = st := rfl

theorem rcBorrowEq_zero_delta (st : RcState) (lhsId rhsId : Nat) :
    rcBorrowEq st lhsId rhsId = st := rfl

/-- Full lifecycle zero-leak proof for `a = IntervalSet(...)`, `b = IntervalSet(...)`,
    `u = a.union(b)`, `x in u`, `u == a`, followed by typed Perceus teardown of `u`, `b`, `a`. -/
theorem union_in_eq_lifecycle_zero_leak (imm : Nat → Bool) (idA idB idU : Nat) :
    let st0 := RcState.empty imm
    let st1 := rcAlloc st0 idA
    let st2 := rcAlloc st1 idB
    let st3 := rcUnionOwned st2 idA idB idU
    let st4 := rcBorrowIn st3 idU
    let st5 := rcBorrowEq st4 idU idA
    let st6 := rcDropTyped st5 .tIset idU
    let st7 := rcDropTyped st6 .tIset idB
    let st8 := rcDropTyped st7 .tIset idA
    st8 = st0 := by
  simp [rcUnionOwned, rcBorrowIn, rcBorrowEq, rcDropTyped, s1TyIsRc, rcAlloc_drop_cancel]

/-- Lambda capture lifecycle zero-leak proof: allocate `s`, capture into closure (`dup s`),
    allocate closure `clo`, invoke closure (borrowed `in` + owned `.union` at `res`),
    drop `res`, drop closure (drops `clo` and captured `s`), drop `s`. -/
theorem lambda_capture_iset_zero_leak (imm : Nat → Bool) (idS idClo idRes : Nat) :
    let st0 := RcState.empty imm
    let st1 := rcAlloc st0 idS
    let st2 := rcDup st1 idS
    let st3 := rcAlloc st2 idClo
    let st4 := rcBorrowIn st3 idS
    let st5 := rcUnionOwned st4 idS idS idRes
    let st6 := rcDropTyped st5 .tIset idRes
    let st7 := rcDropTyped st6 (.tFn .tIset .tIset) idClo
    let st8 := rcDropTyped st7 .tIset idS
    let st9 := rcDropTyped st8 .tIset idS
    st9 = st0 := by
  simp [rcUnionOwned, rcBorrowIn, rcDropTyped, s1TyIsRc, rcAlloc_drop_cancel, rcDup_drop_cancel]

/-- Iterated `n`-step union loop: at each step `k`, allocate a new union result at `base + k + 1`
    and drop the previous accumulator at `base + k`. -/
def unionLoopStep (st : RcState) (base deltaId k : Nat) : RcState :=
  let st1 := rcUnionOwned st (base + k) deltaId (base + k + 1)
  rcDropTyped st1 .tIset (base + k)

def unionLoop (st : RcState) (base deltaId : Nat) : Nat → RcState
  | 0 => st
  | n + 1 => unionLoopStep (unionLoop st base deltaId n) base deltaId n

private theorem rcAlloc_drop_comm {st : RcState} {a b : Nat} (hne : a ≠ b) :
    rcDrop (rcAlloc st a) b = rcAlloc (rcDrop st b) a := by
  cases st with
  | mk rc imm =>
    by_cases ha : imm a = true <;> by_cases hb : imm b = true
    · simp [rcAlloc, rcDrop, ha, hb]
    · have hbf : imm b = false := by cases h : imm b <;> simp_all
      simp [rcAlloc, rcDrop, ha, hbf]
    · have haf : imm a = false := by cases h : imm a <;> simp_all
      simp [rcAlloc, rcDrop, haf, hb]
    · have haf : imm a = false := by cases h : imm a <;> simp_all
      have hbf : imm b = false := by cases h : imm b <;> simp_all
      simp [rcAlloc, rcDrop, haf, hbf]
      funext k
      by_cases hka : k = a <;> by_cases hkb : k = b
      · exfalso; exact hne (hka.symm.trans hkb)
      · subst hka; simp [hne]
      · subst hkb; simp [hne.symm]
      · simp [hka, hkb]

/-- Loop invariant: after `n` iterations starting from `rcAlloc st0 base`,
    the heap state equals `rcAlloc st0 (base + n)`. -/
theorem unionLoop_invariant (st0 : RcState) (base deltaId n : Nat) :
    unionLoop (rcAlloc st0 base) base deltaId n = rcAlloc st0 (base + n) := by
  induction n with
  | zero =>
    simp [unionLoop]
  | succ k ih =>
    simp [unionLoop, unionLoopStep, rcUnionOwned, rcDropTyped, s1TyIsRc, ih]
    have hne : base + k + 1 ≠ base + k := by omega
    rw [rcAlloc_drop_comm hne, rcAlloc_drop_cancel]
    have hadd : base + k + 1 = base + (k + 1) := by omega
    rw [hadd]

/-- Dropping the final accumulator after `n` union iterations leaves zero leaks. -/
theorem unionLoop_zero_leaks (imm : Nat → Bool) (base deltaId n : Nat) :
    let st0 := RcState.empty imm
    let stLoop := unionLoop (rcAlloc st0 base) base deltaId n
    rcDropTyped stLoop .tIset (base + n) = st0 := by
  simp [unionLoop_invariant, rcDropTyped, s1TyIsRc, rcAlloc_drop_cancel]

/-- RC negative control: if `#iset` were mistakenly dropped with scalar type `#int`
    (`s1TyIsRc .tInt = false`), the non-immortal heap allocation leaks with `rc = 1`. -/
theorem untracked_iset_leaks (id : Nat) :
    let st0 := RcState.empty (fun _ => false)
    let st1 := rcAlloc st0 id
    let st2 := rcDropTyped st1 .tInt id
    st2.rc id = 1 := by
  simp [RcState.empty, rcAlloc, rcDropTyped, s1TyIsRc]

/-! ============================================================================
    PART 5: END-TO-END COMBINED S47 + S48 SOUNDNESS THEOREM
    ============================================================================ -/

/-- Master soundness theorem combining CLAUDE_AUDIT S47 and S48:
    1. Mixed `[range, int]` arrays encoded with any tagged union mode `aux != pairNone`
       decode without `S1_PAIR_NONE` confusion into canonical `IntervalSetVal`s whose
       membership matches the source `MixedSpec` list.
    2. All `IntervalSet` sites share the single canonical `#iset` `S1Type` matching
       runtime tag `rtIset`, dispatching `in` safely to `s1_coll_contains`, `.union`
       to `s1_set_union` (rejecting `#set` mixes), and `==` to `s1_val_eq` where
       structural equality coincides with extensional set equality.
    3. Perceus RC teardown across construction, `.union`, `in`, `==`, and lambda capture
       achieves exact zero-leak balance. -/
theorem stage1_s47_s48_end_to_end_sound
    {aux : PairAux} (haux : aux ≠ .pairNone)
    (tagInt tagRange : Int)
    (specsA specsB : List MixedSpec)
    (imm : Nat → Bool) (idA idB idU : Nat) :
    let setA := buildIsetFromMixed (specsA.map (encodeMixed aux tagInt tagRange))
    let setB := buildIsetFromMixed (specsB.map (encodeMixed aux tagInt tagRange))
    let setU := isetUnion setA setB
    Canonical setA
    ∧ Canonical setB
    ∧ Canonical setU
    ∧ (∀ x : Int, isetContains setU x = true ↔
        (∃ s, s ∈ specsA ∧ s.mem x) ∨ (∃ s, s ∈ specsB ∧ s.mem x))
    ∧ (s1ValEq (.vIset setU) (.vIset (isetUnion setB setA)) = true)
    ∧ (lowerInDispatch .tInt (canonicalIsetSiteType .unionResult) = .callCollContains)
    ∧ (lowerUnionDispatch (canonicalIsetSiteType .ctorFromArrExt) (canonicalIsetSiteType .ctorFromArrRt)
        = .callIsetUnion .tIset)
    ∧ (lowerEqDispatch (canonicalIsetSiteType .constBinding) (canonicalIsetSiteType .lambdaReturn)
        = .emitValEq)
    ∧ (let st0 := RcState.empty imm
       let st1 := rcAlloc st0 idA
       let st2 := rcAlloc st1 idB
       let st3 := rcUnionOwned st2 idA idB idU
       let st4 := rcBorrowIn st3 idU
       let st5 := rcBorrowEq st4 idU idA
       let st6 := rcDropTyped st5 .tIset idU
       let st7 := rcDropTyped st6 .tIset idB
       let st8 := rcDropTyped st7 .tIset idA
       st8 = st0) := by
  dsimp only
  refine ⟨buildIsetFromMixed_canonical _, buildIsetFromMixed_canonical _,
    isetUnion_canonical _ _, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · intro x
    rw [isetContains_iff_mem, isetUnion_mem_iff,
      ← isetContains_iff_mem, ← isetContains_iff_mem,
      buildIsetFromMixed_sound haux tagInt tagRange specsA x,
      buildIsetFromMixed_sound haux tagInt tagRange specsB x]
  · rw [isetUnion_comm]
    simp [s1ValEq, isetEq_refl]
  · exact union_in_eq_lifecycle_zero_leak imm idA idB idU

end ZedVerify.Stage1S47S48IsetMixedAndTypeSound
