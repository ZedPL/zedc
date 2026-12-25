/-
  Wave 57b — Stage 1 S47/S48 IntervalSet `S1_PAIR_HI_RANGE` Disambiguation &
  Canonical Coalescing Soundness (`w57b_lean_s47_s48_iset_hdr`).
  Formally models and machine-checks against `zed/selfhost/stage1_driver/rt_shim.c`:
  1. `S1RcHdr` 64-bit metadata packing (`s1_meta_pack`, `s1_hdr_kind`, `s1_hdr_aux`,
     `s1_hdr_hi48`) and exact header-driven disambiguation between direct ranges
     (`S1_PAIR_NONE` + `S1_PAIR_HI_RANGE`), union-wrapped ranges (`S1_PAIR_W1_RC` /
     `s1_pair_w1_is_rc`), and union-wrapped singleton integers without pointer
     sniffing (`s1_is_heap_ptr`), proving zero confusion even for aligned integers
     `n >= 65536` divisible by 8 (plus a negative control showing pointer sniffing
     corrupts every `65536 + 8 * k`).
  2. Canonical `IntervalSet` representation: sorted disjoint non-empty closed intervals
     `[lo_i, hi_i]` with `hi_i + 1 < lo_{i+1}`, canonical coalescing (`s1_iset_alloc_norm`),
     structural extensionality, and idempotence.
  3. Exact binary-search membership (`s1_iset_contains`) equivalence with semantic
     membership and linear scan on canonical `IntervalSet`s.
  4. Exact membership equivalence, canonical preservation, and Boolean algebra laws
     for `.union` (`s1_iset_union_impl`) and two-pointer `.intersect`
     (`s1_iset_intersect_impl`), plus end-to-end mixed-array construction soundness.
  Standalone zero-trust Lean 4.36 proof (pure Lean 4 core + `Init`, zero external imports).
-/
namespace ZedVerify.Stage1S47S48IsetTaggedRangeHeaderSound

/-! ### PART 1: S1RcHdr BIT-PACKING & S1_PAIR_HI_RANGE VS S1_PAIR_W1_RC DISAMBIGUATION -/
def s1KindBox      : Nat := 5
def s1KindPair     : Nat := 6
def s1PairNone     : Nat := 0
def s1PairW0Rc     : Nat := 1
def s1PairW1Rc     : Nat := 2
def s1PairBothRc   : Nat := 3
def s1PairTagZero  : Nat := 4
def s1PairTagNz    : Nat := 5
def s1PairTagEq    : Nat := 6
def s1PairHiRange  : Nat := 1

/-- Exact model of `s1_meta_pack(kind, aux12, hi48)` from `rt_shim.c`. -/
def metaPack (kind aux12 hi48 : Nat) : Nat :=
  (kind % 8) + ((aux12 % 4096) * 8) + (hi48 * 65536)
def hdrKind (hdrMeta : Nat) : Nat := hdrMeta % 8
def hdrAux  (hdrMeta : Nat) : Nat := (hdrMeta / 8) % 4096
def hdrHi48 (hdrMeta : Nat) : Nat := hdrMeta / 65536
theorem metaPack_kind_roundtrip (kind aux12 hi48 : Nat) (hk : kind < 8) :
    hdrKind (metaPack kind aux12 hi48) = kind := by
  unfold hdrKind metaPack; omega
theorem metaPack_aux_roundtrip (kind aux12 hi48 : Nat) (ha : aux12 < 4096) :
    hdrAux (metaPack kind aux12 hi48) = aux12 := by
  unfold hdrAux metaPack; omega
theorem metaPack_hi48_roundtrip (kind aux12 hi48 : Nat) :
    hdrHi48 (metaPack kind aux12 hi48) = hi48 := by
  unfold hdrHi48 metaPack; omega

/-- Direct range header check from `s1_iset_from_arr` and `s1_coll_contains_typed`. -/
def isDirectRangeHdr (hdrMeta : Nat) : Bool :=
  decide (hdrKind hdrMeta = s1KindPair ∧ hdrAux hdrMeta = s1PairNone ∧
          hdrHi48 hdrMeta = s1PairHiRange)

/-- Exact model of `s1_pair_w1_is_rc(h, ws)` for pair RC policies (`0..6`). -/
def pairW1IsRc (hdrMeta : Nat) (w0 : Int) : Bool :=
  let aux := hdrAux hdrMeta
  decide (aux = s1PairW1Rc ∨ aux = s1PairBothRc ∨
    (aux = s1PairTagZero ∧ w0 = 0) ∨
    (aux = s1PairTagNz ∧ w0 ≠ 0) ∨
    (aux = s1PairTagEq ∧ w0 = (hdrHi48 hdrMeta : Int)))
def rangePairMeta   : Nat := metaPack s1KindPair s1PairNone s1PairHiRange
def unionRangeMeta  : Nat := metaPack s1KindPair s1PairW1Rc 0
def unionScalarMeta : Nat := metaPack s1KindPair s1PairNone 0
def unionTagNzMeta  : Nat := metaPack s1KindPair s1PairTagNz 0
theorem directRange_disjoint_w1Rc (hdrMeta : Nat) (w0 : Int)
    (h : isDirectRangeHdr hdrMeta = true) :
    pairW1IsRc hdrMeta w0 = false := by
  simp only [isDirectRangeHdr, decide_eq_true_eq] at h
  simp [pairW1IsRc, h.2.1, s1PairNone, s1PairW1Rc, s1PairBothRc,
        s1PairTagZero, s1PairTagNz, s1PairTagEq]
theorem rangePairMeta_isDirectRange : isDirectRangeHdr rangePairMeta = true := by decide
theorem unionRangeMeta_disjoint_directRange (w0 : Int) :
    isDirectRangeHdr unionRangeMeta = false ∧ pairW1IsRc unionRangeMeta w0 = true := by
  refine ⟨by decide, ?_⟩
  have haux : hdrAux unionRangeMeta = s1PairW1Rc := by decide
  simp [pairW1IsRc, haux]
theorem unionScalarMeta_neither_range_nor_rc (w0 : Int) :
    isDirectRangeHdr unionScalarMeta = false ∧ pairW1IsRc unionScalarMeta w0 = false := by
  refine ⟨by decide, ?_⟩
  have haux : hdrAux unionScalarMeta = s1PairNone := by decide
  simp [pairW1IsRc, haux, s1PairNone, s1PairW1Rc, s1PairBothRc,
        s1PairTagZero, s1PairTagNz, s1PairTagEq]
theorem rangePairMeta_ne_unionRangeMeta : rangePairMeta ≠ unionRangeMeta := by decide
theorem rangePairMeta_ne_unionScalarMeta : rangePairMeta ≠ unionScalarMeta := by decide

/-! ### PART 2: CLOSED INTERVALS & ZERO POINTER-SNIFFING CONFUSION (S47) -/
structure Interval where
  lo : Int
  hi : Int
deriving DecidableEq
def Interval.nonEmpty (iv : Interval) : Prop := iv.lo ≤ iv.hi
def Interval.mem (iv : Interval) (x : Int) : Prop := iv.lo ≤ x ∧ x ≤ iv.hi
def Interval.contains (iv : Interval) (x : Int) : Bool := decide (iv.lo ≤ x ∧ x ≤ iv.hi)
def Interval.singleton (n : Int) : Interval := ⟨n, n⟩
theorem Interval.contains_iff_mem (iv : Interval) (x : Int) :
    iv.contains x = true ↔ iv.mem x := by
  simp [Interval.contains, Interval.mem]

/-- Pointer-sniffing heuristic from `s1_is_heap_ptr(w)` (`w ≥ 65536` and 8-byte aligned). -/
def looksLikeHeapPtr (w : Int) : Bool := decide (65536 ≤ w ∧ w % 8 = 0)
theorem aligned_int_ge_65536_looksLikeHeapPtr (k : Nat) :
    looksLikeHeapPtr (65536 + 8 * (k : Int)) = true := by
  simp only [looksLikeHeapPtr, decide_eq_true_eq]
  omega
structure HeapRangePayload where
  lo : Int
  hi : Int
deriving DecidableEq

/-- A 2-word heap pair element stored in an `IntervalSet([...])` input array. -/
structure PairObj where
  hdrMeta : Nat
  w0      : Int
  w1      : Int
  w1Range : Option HeapRangePayload
deriving DecidableEq

/-- Exact header-driven element decoder matching `s1_iset_from_arr` (zero pointer sniffing). -/
def decodePairObj (obj : PairObj) : List Interval :=
  if isDirectRangeHdr obj.hdrMeta then
    if obj.w0 ≤ obj.w1 then [⟨obj.w0, obj.w1⟩] else []
  else if pairW1IsRc obj.hdrMeta obj.w0 then
    match obj.w1Range with
    | some r => if r.lo ≤ r.hi then [⟨r.lo, r.hi⟩] else []
    | none   => []
  else
    [Interval.singleton obj.w1]

/-- Negative-control legacy decoder that sniffs `looksLikeHeapPtr w1` instead of header bits. -/
def naivePtrSniffDecode (obj : PairObj) : List Interval :=
  if looksLikeHeapPtr obj.w1 then
    match obj.w1Range with
    | some r => if r.lo ≤ r.hi then [⟨r.lo, r.hi⟩] else []
    | none   => []
  else
    [Interval.singleton obj.w1]
def mkDirectRangeObj (lo hi : Int) : PairObj :=
  { hdrMeta := rangePairMeta, w0 := lo, w1 := hi, w1Range := none }
def mkUnionRangeObj (tag lo hi : Int) : PairObj :=
  { hdrMeta := unionRangeMeta, w0 := tag, w1 := 0x20000, w1Range := some ⟨lo, hi⟩ }
def mkUnionIntObj (tag n : Int) : PairObj :=
  { hdrMeta := unionScalarMeta, w0 := tag, w1 := n, w1Range := none }
def mkUnionTagNzIntObj (n : Int) : PairObj :=
  { hdrMeta := unionTagNzMeta, w0 := 0, w1 := n, w1Range := none }
theorem decodePairObj_directRange_exact (lo hi : Int) :
    decodePairObj (mkDirectRangeObj lo hi) = if lo ≤ hi then [⟨lo, hi⟩] else [] := by
  unfold decodePairObj mkDirectRangeObj
  rw [rangePairMeta_isDirectRange]; rfl
theorem decodePairObj_unionRange_exact (tag lo hi : Int) :
    decodePairObj (mkUnionRangeObj tag lo hi) = if lo ≤ hi then [⟨lo, hi⟩] else [] := by
  have h := unionRangeMeta_disjoint_directRange tag
  simp [decodePairObj, mkUnionRangeObj, h.1, h.2]
theorem decodePairObj_unionInt_exact (tag n : Int) :
    decodePairObj (mkUnionIntObj tag n) = [Interval.singleton n] := by
  have h := unionScalarMeta_neither_range_nor_rc tag
  simp [decodePairObj, mkUnionIntObj, h.1, h.2]
theorem decodePairObj_unionTagNzInt_exact (n : Int) :
    decodePairObj (mkUnionTagNzIntObj n) = [Interval.singleton n] := by
  have h1 : isDirectRangeHdr unionTagNzMeta = false := by decide
  have h2 : pairW1IsRc unionTagNzMeta 0 = false := by decide
  simp [decodePairObj, mkUnionTagNzIntObj, h1, h2]

/-- Zero confusion between singleton ints (`≥ 65536` div by 8) and ranges under header decoding. -/
theorem zero_confusion_aligned_int_ge_65536 (tag : Int) (k : Nat) :
    let n : Int := 65536 + 8 * (k : Int)
    looksLikeHeapPtr n = true ∧
    decodePairObj (mkUnionIntObj tag n) = [Interval.singleton n] ∧
    decodePairObj (mkUnionTagNzIntObj n) = [Interval.singleton n] :=
  ⟨aligned_int_ge_65536_looksLikeHeapPtr k,
   decodePairObj_unionInt_exact tag _,
   decodePairObj_unionTagNzInt_exact _⟩

/-- Negative control: pointer sniffing corrupts every aligned int `65536 + 8 * k`. -/
theorem naivePtrSniff_corrupts_aligned_int (tag : Int) (k : Nat) :
    let n : Int := 65536 + 8 * (k : Int)
    naivePtrSniffDecode (mkUnionIntObj tag n) = [] ∧
    naivePtrSniffDecode (mkUnionIntObj tag n) ≠ decodePairObj (mkUnionIntObj tag n) := by
  intro n
  have hptr : looksLikeHeapPtr n = true := aligned_int_ge_65536_looksLikeHeapPtr k
  have hnaive : naivePtrSniffDecode (mkUnionIntObj tag n) = [] := by
    simp [naivePtrSniffDecode, mkUnionIntObj, hptr]
  have hgood : decodePairObj (mkUnionIntObj tag n) = [Interval.singleton n] :=
    decodePairObj_unionInt_exact tag n
  refine ⟨hnaive, ?_⟩
  rw [hnaive, hgood]; intro h; cases h

/-- Model of `s1_coll_contains_typed` on `S1_KIND_PAIR` (`mode = 0`):
    `S1_PAIR_HI_RANGE` checks closed interval membership, while plain 2-tuples check endpoints. -/
def collContainsPair (hdrMeta : Nat) (w0 w1 x : Int) : Bool :=
  if isDirectRangeHdr hdrMeta then decide (w0 ≤ x ∧ x ≤ w1)
  else decide (x = w0 ∨ x = w1)
theorem collContainsPair_range_vs_tuple_disjoint (lo hi x : Int)
    (hlt1 : lo < x) (hlt2 : x < hi) :
    collContainsPair rangePairMeta lo hi x = true ∧
    collContainsPair unionScalarMeta lo hi x = false := by
  have h1 : isDirectRangeHdr rangePairMeta = true := rangePairMeta_isDirectRange
  have h2 : isDirectRangeHdr unionScalarMeta = false := (unionScalarMeta_neither_range_nor_rc lo).1
  constructor
  · simp only [collContainsPair, h1, ite_true, decide_eq_true_eq]; omega
  · simp only [collContainsPair, h2, Bool.false_eq_true, ite_false, decide_eq_false_iff_not]; omega

/-! ### PART 3: CANONICAL INTERVALSET INVARIANT & STRUCTURAL EXTENSIONALITY -/
def memList (xs : List Interval) (x : Int) : Prop :=
  ∃ iv ∈ xs, iv.mem x
theorem memList_nil (x : Int) : ¬ memList [] x := by
  intro ⟨_, h, _⟩; cases h
theorem memList_cons (a : Interval) (rest : List Interval) (x : Int) :
    memList (a :: rest) x ↔ a.mem x ∨ memList rest x :=
  ⟨fun ⟨iv, hm, hx⟩ => by cases hm with | head => exact Or.inl hx | tail _ t => exact Or.inr ⟨iv, t, hx⟩,
   fun h => by rcases h with ha | ⟨iv, t, hx⟩; exact ⟨a, List.Mem.head _, ha⟩; exact ⟨iv, List.Mem.tail _ t, hx⟩⟩
theorem memList_append (a b : List Interval) (x : Int) :
    memList (a ++ b) x ↔ memList a x ∨ memList b x := by
  induction a with
  | nil => simp [memList_nil]
  | cons hd tl ih =>
    simp only [List.cons_append, memList_cons, ih, or_assoc]

/-- Canonical `IntervalSet`: non-empty closed intervals, strictly sorted and non-adjacent
    (`hi_i + 1 < lo_{i+1}`). -/
inductive Canonical : List Interval → Prop where
  | nil : Canonical []
  | single {iv : Interval} : iv.nonEmpty → Canonical [iv]
  | cons {a b : Interval} {rest : List Interval} :
      a.nonEmpty → a.hi + 1 < b.lo → Canonical (b :: rest) → Canonical (a :: b :: rest)
theorem Canonical.tail {a : Interval} {rest : List Interval}
    (hc : Canonical (a :: rest)) : Canonical rest := by
  cases hc with
  | single _ => exact Canonical.nil
  | cons _ _ hrest => exact hrest
theorem Canonical.all_nonEmpty {xs : List Interval} (hc : Canonical xs) :
    ∀ iv ∈ xs, iv.nonEmpty := by
  induction hc with
  | nil => intro _ h; cases h
  | single hne => intro _ h; cases h with | head => exact hne | tail _ t => cases t
  | cons hne _ _ ih => intro _ h; cases h with | head => exact hne | tail _ t => exact ih _ t
theorem Canonical.head_sep_tail {a : Interval} {rest : List Interval}
    (hc : Canonical (a :: rest)) :
    ∀ b ∈ rest, a.hi + 1 < b.lo := by
  induction rest generalizing a with
  | nil => intro _ hb; cases hb
  | cons c cs ih =>
    cases hc with
    | cons _ hsep hrest =>
      have hcne : c.nonEmpty := hrest.all_nonEmpty c (List.Mem.head _)
      intro b hb
      cases hb with
      | head => exact hsep
      | tail _ htl => have hcb := ih hrest b htl; unfold Interval.nonEmpty at hcne; omega
theorem Canonical.head_not_mem_tail {a : Interval} {rest : List Interval}
    (hc : Canonical (a :: rest)) {x : Int} (hx : x ≤ a.hi + 1) :
    ¬ memList rest x := by
  intro ⟨b, hb, hbx⟩
  have hsep := hc.head_sep_tail b hb
  unfold Interval.mem at hbx; omega
theorem Canonical.index_sep {xs : List Interval} (hc : Canonical xs)
    {i j : Nat} (hij : i < j) (hj : j < xs.length) :
    (xs[i]'(Nat.lt_trans hij hj)).hi + 1 < (xs[j]'hj).lo := by
  induction xs generalizing i j with
  | nil => simp at hj
  | cons a rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < rest.length := by simpa using hj
        exact hc.head_sep_tail (rest[j']'hj') (List.getElem_mem hj')
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact ih hc.tail (Nat.lt_of_succ_lt_succ hij) (by simpa using hj)

/-- Structural extensionality: two canonical `IntervalSet`s with the same members are equal. -/
theorem Canonical.ext {xs ys : List Interval}
    (hx : Canonical xs) (hy : Canonical ys)
    (heq : ∀ z, memList xs z ↔ memList ys z) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs =>
      have hne : b.nonEmpty := hy.all_nonEmpty b (List.Mem.head _)
      exact False.elim (memList_nil b.lo ((heq b.lo).mpr ⟨b, List.Mem.head _, ⟨Int.le_refl _, hne⟩⟩))
  | cons a as ih =>
    cases ys with
    | nil =>
      have hne : a.nonEmpty := hx.all_nonEmpty a (List.Mem.head _)
      exact False.elim (memList_nil a.lo ((heq a.lo).mp ⟨a, List.Mem.head _, ⟨Int.le_refl _, hne⟩⟩))
    | cons b bs =>
      have hane : a.nonEmpty := hx.all_nonEmpty a (List.Mem.head _)
      have hbne : b.nonEmpty := hy.all_nonEmpty b (List.Mem.head _)
      have hlo_eq : a.lo = b.lo := by
        have h1 : b.lo ≤ a.lo := by
          rcases (heq a.lo).mp ⟨a, List.Mem.head _, ⟨Int.le_refl _, hane⟩⟩ with ⟨iv, hiv, hmem⟩
          cases hiv with
          | head => exact hmem.1
          | tail _ htl =>
            have hsep := hy.head_sep_tail iv htl
            unfold Interval.nonEmpty at hbne; unfold Interval.mem at hmem; omega
        have h2 : a.lo ≤ b.lo := by
          rcases (heq b.lo).mpr ⟨b, List.Mem.head _, ⟨Int.le_refl _, hbne⟩⟩ with ⟨iv, hiv, hmem⟩
          cases hiv with
          | head => exact hmem.1
          | tail _ htl =>
            have hsep := hx.head_sep_tail iv htl
            unfold Interval.nonEmpty at hane; unfold Interval.mem at hmem; omega
        omega
      have hhi_eq : a.hi = b.hi := by
        apply Classical.byContradiction; intro hne_hi
        cases Int.lt_or_gt_of_ne hne_hi with
        | inl hlt =>
          have hy1 : memList (b :: bs) (a.hi + 1) :=
            ⟨b, List.Mem.head _, by unfold Interval.nonEmpty at hane; unfold Interval.mem; omega⟩
          rcases (memList_cons a as (a.hi + 1)).mp ((heq (a.hi + 1)).mpr hy1) with h1 | h2
          · unfold Interval.mem at h1; omega
          · exact hx.head_not_mem_tail (Int.le_refl _) h2
        | inr hgt =>
          have hx1 : memList (a :: as) (b.hi + 1) :=
            ⟨a, List.Mem.head _, by unfold Interval.nonEmpty at hbne; unfold Interval.mem; omega⟩
          rcases (memList_cons b bs (b.hi + 1)).mp ((heq (b.hi + 1)).mp hx1) with h1 | h2
          · unfold Interval.mem at h1; omega
          · exact hy.head_not_mem_tail (Int.le_refl _) h2
      have hab : a = b := by
        cases a; cases b; simp only at hlo_eq hhi_eq; subst hlo_eq; subst hhi_eq; rfl
      subst hab
      have htail_eq : ∀ z, memList as z ↔ memList bs z := by
        intro z
        by_cases hz : z ≤ a.hi + 1
        · exact ⟨fun h => False.elim (hx.head_not_mem_tail hz h),
                 fun h => False.elim (hy.head_not_mem_tail hz h)⟩
        · have hna : ¬ a.mem z := by unfold Interval.mem; omega
          have h1 := heq z
          rw [memList_cons, memList_cons] at h1
          exact ⟨fun h => (h1.mp (Or.inr h)).resolve_left hna,
                 fun h => (h1.mpr (Or.inr h)).resolve_left hna⟩
      rw [ih hx.tail hy.tail htail_eq]

/-! ### PART 4: CANONICAL SORTING, COALESCING & NORMALIZATION (`s1_iset_alloc_norm`) -/
def ivLe (a b : Interval) : Bool :=
  decide (a.lo < b.lo ∨ (a.lo = b.lo ∧ a.hi ≤ b.hi))
def insertSorted (iv : Interval) : List Interval → List Interval
  | [] => [iv]
  | b :: bs => if ivLe iv b then iv :: b :: bs else b :: insertSorted iv bs
def sortIntervals : List Interval → List Interval
  | [] => []
  | a :: as => insertSorted a (sortIntervals as)
inductive SortedLo : List Interval → Prop where
  | nil : SortedLo []
  | single {iv : Interval} : iv.nonEmpty → SortedLo [iv]
  | cons {a b : Interval} {rest : List Interval} :
      a.nonEmpty → a.lo ≤ b.lo → SortedLo (b :: rest) → SortedLo (a :: b :: rest)
theorem insertSorted_sortedLo {iv : Interval} {xs : List Interval}
    (hne : iv.nonEmpty) (hs : SortedLo xs) :
    SortedLo (insertSorted iv xs) := by
  induction hs with
  | nil => exact SortedLo.single hne
  | @single b hb =>
    unfold insertSorted
    cases hle : ivLe iv b with
    | true =>
      simp only [ite_true]; simp only [ivLe, decide_eq_true_eq] at hle
      exact SortedLo.cons hne (by omega) (SortedLo.single hb)
    | false =>
      simp only [Bool.false_eq_true, ite_false]; simp only [ivLe, decide_eq_false_iff_not] at hle
      exact SortedLo.cons hb (by omega) (SortedLo.single hne)
  | @cons a b rest ha hab hrest ih =>
    unfold insertSorted
    cases hle : ivLe iv a with
    | true =>
      simp only [ite_true]; simp only [ivLe, decide_eq_true_eq] at hle
      exact SortedLo.cons hne (by omega) (SortedLo.cons ha hab hrest)
    | false =>
      simp only [Bool.false_eq_true, ite_false]; simp only [ivLe, decide_eq_false_iff_not] at hle
      have hia : a.lo ≤ iv.lo := by omega
      cases hrest with
      | single _ =>
        unfold insertSorted at ih ⊢
        cases hle2 : ivLe iv b <;> simp only [hle2, ite_true, Bool.false_eq_true, ite_false] at ih ⊢
        · exact SortedLo.cons ha hab ih
        · exact SortedLo.cons ha hia ih
      | cons _ _ _ =>
        unfold insertSorted at ih ⊢
        cases hle2 : ivLe iv b <;> simp only [hle2, ite_true, Bool.false_eq_true, ite_false] at ih ⊢
        · exact SortedLo.cons ha hab ih
        · exact SortedLo.cons ha hia ih
theorem insertSorted_mem_iff (iv : Interval) (xs : List Interval) (x : Int) :
    memList (insertSorted iv xs) x ↔ iv.mem x ∨ memList xs x := by
  induction xs with
  | nil => simp [insertSorted, memList_cons, memList_nil]
  | cons b bs ih =>
    unfold insertSorted
    cases hle : ivLe iv b with
    | true => simp only [ite_true, memList_cons]
    | false =>
      simp only [Bool.false_eq_true, ite_false, memList_cons, ih]
      exact ⟨fun h => by rcases h with hb | hiv | hbs; exact Or.inr (Or.inl hb); exact Or.inl hiv; exact Or.inr (Or.inr hbs),
             fun h => by rcases h with hiv | hb | hbs; exact Or.inr (Or.inl hiv); exact Or.inl hb; exact Or.inr (Or.inr hbs)⟩
theorem sortIntervals_mem_iff (xs : List Interval) (x : Int) :
    memList (sortIntervals xs) x ↔ memList xs x := by
  induction xs with
  | nil => simp [sortIntervals]
  | cons a as ih => simp only [sortIntervals, insertSorted_mem_iff, memList_cons, ih]
theorem filter_nonEmpty_sortedLo (xs : List Interval) :
    SortedLo (sortIntervals (xs.filter (fun iv => decide (iv.lo ≤ iv.hi)))) := by
  induction xs with
  | nil => exact SortedLo.nil
  | cons a as ih =>
    simp only [List.filter]
    by_cases hne : decide (a.lo ≤ a.hi) = true
    · simp only [hne, sortIntervals]
      exact insertSorted_sortedLo (by simpa [Interval.nonEmpty] using hne) ih
    · have hf : decide (a.lo ≤ a.hi) = false := Bool.eq_false_iff.mpr hne
      simp only [hf]; exact ih
theorem filter_nonEmpty_mem_iff (xs : List Interval) (x : Int) :
    memList (xs.filter (fun iv => decide (iv.lo ≤ iv.hi))) x ↔ memList xs x := by
  induction xs with
  | nil => simp [List.filter]
  | cons a as ih =>
    simp only [List.filter]
    by_cases hne : decide (a.lo ≤ a.hi) = true
    · simp only [hne, memList_cons, ih]
    · have hf : decide (a.lo ≤ a.hi) = false := Bool.eq_false_iff.mpr hne
      simp only [hf, memList_cons, ih]
      have hnot : ¬ a.mem x := by
        simp only [decide_eq_true_eq] at hne; unfold Interval.mem; omega
      exact ⟨fun h => Or.inr h, fun h => h.resolve_left hnot⟩
def coalesceAcc (cur : Interval) : List Interval → List Interval
  | [] => [cur]
  | b :: bs =>
    if b.lo ≤ cur.hi + 1 then
      coalesceAcc ⟨cur.lo, if cur.hi < b.hi then b.hi else cur.hi⟩ bs
    else
      cur :: coalesceAcc b bs
def coalesceSorted : List Interval → List Interval
  | [] => []
  | a :: as => coalesceAcc a as

/-- Full normalization pipeline matching `s1_iset_alloc_norm`. -/
def normalize (xs : List Interval) : List Interval :=
  coalesceSorted (sortIntervals (xs.filter (fun iv => decide (iv.lo ≤ iv.hi))))
theorem coalesceAcc_head_lo (cur : Interval) (rest : List Interval) :
    ∃ r rs, coalesceAcc cur rest = r :: rs ∧ r.lo = cur.lo ∧ cur.hi ≤ r.hi := by
  induction rest generalizing cur with
  | nil => exact ⟨cur, [], rfl, rfl, Int.le_refl _⟩
  | cons b bs ih =>
    unfold coalesceAcc
    by_cases h : b.lo ≤ cur.hi + 1
    · simp only [h, ite_true]
      rcases ih ⟨cur.lo, if cur.hi < b.hi then b.hi else cur.hi⟩ with ⟨r, rs, heq, hlo, hhi⟩
      refine ⟨r, rs, heq, hlo, ?_⟩
      simp only at hhi
      split at hhi <;> omega
    · simp only [h, ite_false]
      exact ⟨cur, coalesceAcc b bs, rfl, rfl, Int.le_refl _⟩
private theorem SortedLo.mergeHead {cur b : Interval} {bs : List Interval}
    (hcur : cur.nonEmpty) (hle : cur.lo ≤ b.lo) (hrest : SortedLo (b :: bs)) :
    let cur' : Interval := ⟨cur.lo, if cur.hi < b.hi then b.hi else cur.hi⟩
    cur'.nonEmpty ∧ SortedLo (cur' :: bs) := by
  have hbne : b.nonEmpty := by cases hrest with | single h => exact h | cons h _ _ => exact h
  have hne' : (⟨cur.lo, if cur.hi < b.hi then b.hi else cur.hi⟩ : Interval).nonEmpty := by
    simp only [Interval.nonEmpty]; unfold Interval.nonEmpty at hcur hbne; split <;> omega
  refine ⟨hne', ?_⟩
  cases hrest with
  | single _ => exact SortedLo.single hne'
  | cons _ hbc hrest' => exact SortedLo.cons hne' (by simp only; omega) hrest'
theorem coalesceAcc_canonical (cur : Interval) (rest : List Interval)
    (hcur : cur.nonEmpty) (hs : SortedLo (cur :: rest)) :
    Canonical (coalesceAcc cur rest) := by
  induction rest generalizing cur with
  | nil => exact Canonical.single hcur
  | cons b bs ih =>
    cases hs with
    | cons _ hle hrest =>
      have hbne : b.nonEmpty := by cases hrest with | single h => exact h | cons h _ _ => exact h
      unfold coalesceAcc
      by_cases h : b.lo ≤ cur.hi + 1
      · simp only [h, ite_true]
        have hm := SortedLo.mergeHead hcur hle hrest
        exact ih _ hm.1 hm.2
      · simp only [h, ite_false]
        have hrec := ih b hbne hrest
        rcases coalesceAcc_head_lo b bs with ⟨r, rs, heq, hlo, _⟩
        rw [heq] at hrec ⊢; exact Canonical.cons hcur (by omega) hrec
theorem coalesceAcc_mem_iff (cur : Interval) (rest : List Interval)
    (hcur : cur.nonEmpty) (hs : SortedLo (cur :: rest)) (x : Int) :
    memList (coalesceAcc cur rest) x ↔ cur.mem x ∨ memList rest x := by
  induction rest generalizing cur with
  | nil => simp [coalesceAcc, memList_cons, memList_nil]
  | cons b bs ih =>
    cases hs with
    | cons _ hle hrest =>
      have hbne : b.nonEmpty := by cases hrest with | single h => exact h | cons h _ _ => exact h
      unfold coalesceAcc
      by_cases h : b.lo ≤ cur.hi + 1
      · simp only [h, ite_true]
        have hm := SortedLo.mergeHead hcur hle hrest
        rw [ih _ hm.1 hm.2, memList_cons]
        have hmerge : (⟨cur.lo, if cur.hi < b.hi then b.hi else cur.hi⟩ : Interval).mem x ↔
            cur.mem x ∨ b.mem x := by
          simp only [Interval.mem]; unfold Interval.nonEmpty at hcur hbne; split <;> omega
        rw [hmerge, or_assoc]
      · simp only [h, ite_false, memList_cons]; rw [ih b hbne hrest]
theorem coalesceSorted_canonical {xs : List Interval} (hs : SortedLo xs) :
    Canonical (coalesceSorted xs) := by
  cases hs with
  | nil => exact Canonical.nil
  | single hne => exact coalesceAcc_canonical _ [] hne (SortedLo.single hne)
  | cons hne hle hrest => exact coalesceAcc_canonical _ _ hne (SortedLo.cons hne hle hrest)
theorem coalesceSorted_mem_iff {xs : List Interval} (hs : SortedLo xs) (x : Int) :
    memList (coalesceSorted xs) x ↔ memList xs x := by
  cases hs with
  | nil => simp [coalesceSorted]
  | single hne =>
    simpa [coalesceSorted, memList_cons] using coalesceAcc_mem_iff _ [] hne (SortedLo.single hne) x
  | cons hne hle hrest =>
    simpa [coalesceSorted, memList_cons] using coalesceAcc_mem_iff _ _ hne (SortedLo.cons hne hle hrest) x
theorem normalize_canonical (xs : List Interval) : Canonical (normalize xs) :=
  coalesceSorted_canonical (filter_nonEmpty_sortedLo xs)
theorem normalize_mem_iff (xs : List Interval) (x : Int) :
    memList (normalize xs) x ↔ memList xs x := by
  unfold normalize
  rw [coalesceSorted_mem_iff (filter_nonEmpty_sortedLo xs),
      sortIntervals_mem_iff, filter_nonEmpty_mem_iff]
theorem normalize_eq_self_of_canonical {xs : List Interval} (hc : Canonical xs) :
    normalize xs = xs :=
  Canonical.ext (normalize_canonical xs) hc (normalize_mem_iff xs)
theorem normalize_idempotent (xs : List Interval) :
    normalize (normalize xs) = normalize xs :=
  normalize_eq_self_of_canonical (normalize_canonical xs)

/-! ### PART 5: BINARY-SEARCH MEMBERSHIP SOUNDNESS (`s1_iset_contains`) -/

/-- Exact total binary-search loop matching `s1_iset_contains` in `rt_shim.c`. -/
def binSearchAux (arr : Array Interval) (x : Int) (lo hi : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if h : lo ≤ hi ∧ hi < arr.size then
      let mid := lo + (hi - lo) / 2
      have hmid : mid < arr.size := by omega
      let iv := arr[mid]
      if x < iv.lo then
        if mid = 0 then false else binSearchAux arr x lo (mid - 1) fuel
      else if iv.hi < x then
        binSearchAux arr x (mid + 1) hi fuel
      else
        true
    else
      false
def isetContains (xs : List Interval) (x : Int) : Bool :=
  let arr := xs.toArray
  if arr.size = 0 then false
  else binSearchAux arr x 0 (arr.size - 1) arr.size
theorem binSearchAux_sound (arr : Array Interval) (x : Int) (lo hi fuel : Nat)
    (hres : binSearchAux arr x lo hi fuel = true) :
    ∃ i, lo ≤ i ∧ i ≤ hi ∧ ∃ (hlt : i < arr.size), (arr[i]'hlt).mem x := by
  induction fuel generalizing lo hi with
  | zero => simp [binSearchAux] at hres
  | succ fuel' ih =>
    unfold binSearchAux at hres
    split at hres
    · rename_i hbounds
      dsimp only at hres
      split at hres
      · split at hres
        · cases hres
        · rcases ih lo (lo + (hi - lo) / 2 - 1) hres with ⟨i, h1, h2, hlt, hmem⟩
          exact ⟨i, h1, by omega, hlt, hmem⟩
      · split at hres
        · rcases ih (lo + (hi - lo) / 2 + 1) hi hres with ⟨i, h1, h2, hlt, hmem⟩
          exact ⟨i, by omega, h2, hlt, hmem⟩
        · rename_i hnotlt hnotgt
          exact ⟨lo + (hi - lo) / 2, by omega, by omega, by omega, ⟨by omega, by omega⟩⟩
    · cases hres
theorem binSearchAux_complete (arr : Array Interval) (x : Int) (lo hi fuel : Nat)
    (hc : Canonical arr.toList)
    (hfuel : hi - lo + 1 ≤ fuel)
    (i : Nat) (hlo : lo ≤ i) (hhi : i ≤ hi) (hbound : hi < arr.size)
    (hmem : (arr[i]'(Nat.lt_of_le_of_lt hhi hbound)).mem x) :
    binSearchAux arr x lo hi fuel = true := by
  induction fuel generalizing lo hi with
  | zero => omega
  | succ fuel' ih =>
    unfold binSearchAux
    have hbounds : lo ≤ hi ∧ hi < arr.size := ⟨Nat.le_trans hlo hhi, hbound⟩
    rw [dite_eq_left hbounds]
    dsimp only
    have hmid : lo + (hi - lo) / 2 < arr.size := by omega
    have hlen : arr.toList.length = arr.size := Array.length_toList
    by_cases hlt : x < (arr[lo + (hi - lo) / 2]'hmid).lo
    · rw [ite_eq_left hlt]
      have hi_lt_mid : i < lo + (hi - lo) / 2 := by
        apply Classical.byContradiction; intro hge
        have hle : lo + (hi - lo) / 2 ≤ i := Nat.le_of_not_lt hge
        cases Nat.eq_or_lt_of_le hle with
        | inl heq =>
          subst heq; unfold Interval.mem at hmem; omega
        | inr hmlt =>
          have hsep := hc.index_sep hmlt (by rw [hlen]; exact Nat.lt_of_le_of_lt hhi hbound)
          simp only [Array.getElem_toList] at hsep
          have hmne : (arr[lo + (hi - lo) / 2]'hmid).nonEmpty :=
            hc.all_nonEmpty _ (by
              have : arr[lo + (hi - lo) / 2]'hmid =
                  arr.toList[lo + (hi - lo) / 2]'(by rw [hlen]; exact hmid) := by simp
              rw [this]; exact List.getElem_mem _)
          unfold Interval.nonEmpty at hmne; unfold Interval.mem at hmem; omega
      have hmid_ne : lo + (hi - lo) / 2 ≠ 0 := by omega
      rw [ite_eq_right hmid_ne]
      exact ih lo (lo + (hi - lo) / 2 - 1) (by omega) hlo (by omega) (by omega) hmem
    · rw [ite_eq_right hlt]
      by_cases hgt : (arr[lo + (hi - lo) / 2]'hmid).hi < x
      · rw [ite_eq_left hgt]
        have hmid_lt_i : lo + (hi - lo) / 2 < i := by
          apply Classical.byContradiction; intro hge
          have hle : i ≤ lo + (hi - lo) / 2 := Nat.le_of_not_lt hge
          cases Nat.eq_or_lt_of_le hle with
          | inl heq =>
            subst heq; unfold Interval.mem at hmem; omega
          | inr hilt =>
            have hsep := hc.index_sep hilt (by rw [hlen]; exact hmid)
            simp only [Array.getElem_toList] at hsep
            unfold Interval.mem at hmem; omega
        exact ih (lo + (hi - lo) / 2 + 1) hi (by omega) (by omega) hhi hbound hmem
      · rw [ite_eq_right hgt]

/-- Exact equivalence between binary-search `.contains` and semantic membership. -/
theorem isetContains_iff_mem {xs : List Interval} (hc : Canonical xs) (x : Int) :
    isetContains xs x = true ↔ memList xs x := by
  unfold isetContains
  constructor
  · intro h
    by_cases hsz : xs.toArray.size = 0
    · simp [hsz] at h
    · simp only [hsz, ite_false] at h
      rcases binSearchAux_sound xs.toArray x 0 (xs.toArray.size - 1) xs.toArray.size h with
        ⟨i, _, _, hlt, hmem⟩
      have hlt' : i < xs.length := by simpa using hlt
      exact ⟨xs[i]'hlt', List.getElem_mem hlt', by simpa using hmem⟩
  · intro ⟨iv, hiv, hmem⟩
    rcases List.getElem_of_mem hiv with ⟨i, hlt, heq⟩
    have hsz : xs.toArray.size ≠ 0 := by
      have : xs.length ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le i) hlt)
      simpa using this
    simp only [hsz, ite_false]
    have hltA : i < xs.toArray.size := by simpa using hlt
    have hcA : Canonical xs.toArray.toList := by simpa using hc
    have hmemA : (xs.toArray[i]'hltA).mem x := by simpa [heq] using hmem
    exact binSearchAux_complete xs.toArray x 0 (xs.toArray.size - 1) xs.toArray.size
      hcA (by omega) i (Nat.zero_le i) (by omega) (by omega) hmemA
theorem isetContains_eq_linear {xs : List Interval} (hc : Canonical xs) (x : Int) :
    isetContains xs x = xs.any (fun iv => iv.contains x) := by
  apply Bool.eq_iff_iff.mpr
  rw [isetContains_iff_mem hc x, List.any_eq_true]
  exact ⟨fun ⟨iv, hiv, hm⟩ => ⟨iv, hiv, (Interval.contains_iff_mem iv x).mpr hm⟩,
         fun ⟨iv, hiv, hc'⟩ => ⟨iv, hiv, (Interval.contains_iff_mem iv x).mp hc'⟩⟩

/-! ### PART 6: `.union` AND TWO-POINTER `.intersect` SOUNDNESS & ALGEBRA -/
def isetUnion (a b : List Interval) : List Interval := normalize (a ++ b)
theorem isetUnion_canonical (a b : List Interval) : Canonical (isetUnion a b) :=
  normalize_canonical (a ++ b)
theorem isetUnion_mem_iff (a b : List Interval) (x : Int) :
    memList (isetUnion a b) x ↔ memList a x ∨ memList b x := by
  unfold isetUnion; rw [normalize_mem_iff, memList_append]
theorem isetUnion_contains_iff {a b : List Interval}
    (ha : Canonical a) (hb : Canonical b) (x : Int) :
    isetContains (isetUnion a b) x = (isetContains a x || isetContains b x) := by
  apply Bool.eq_iff_iff.mpr
  rw [isetContains_iff_mem (isetUnion_canonical a b) x, isetUnion_mem_iff,
      Bool.or_eq_true, isetContains_iff_mem ha x, isetContains_iff_mem hb x]
theorem isetUnion_comm (a b : List Interval) : isetUnion a b = isetUnion b a :=
  Canonical.ext (isetUnion_canonical a b) (isetUnion_canonical b a) (fun x => by
    rw [isetUnion_mem_iff, isetUnion_mem_iff, Or.comm])
theorem isetUnion_assoc (a b c : List Interval) :
    isetUnion (isetUnion a b) c = isetUnion a (isetUnion b c) :=
  Canonical.ext (isetUnion_canonical _ _) (isetUnion_canonical _ _) (fun x => by
    simp only [isetUnion_mem_iff, or_assoc])
theorem isetUnion_idem {a : List Interval} (ha : Canonical a) : isetUnion a a = a :=
  Canonical.ext (isetUnion_canonical a a) ha (fun x => by
    rw [isetUnion_mem_iff, or_self])
theorem isetUnion_nil_left {a : List Interval} (ha : Canonical a) : isetUnion [] a = a :=
  Canonical.ext (isetUnion_canonical [] a) ha (fun x => by
    rw [isetUnion_mem_iff]; simp [memList_nil])

/-- Exact two-pointer sweep matching `s1_iset_intersect_impl` in `rt_shim.c`. -/
def intersectSweep : List Interval → List Interval → List Interval
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs =>
    let lo := if a.lo < b.lo then b.lo else a.lo
    let hi := if a.hi < b.hi then a.hi else b.hi
    let rest := if a.hi < b.hi then intersectSweep as (b :: bs) else intersectSweep (a :: as) bs
    if lo ≤ hi then ⟨lo, hi⟩ :: rest else rest
termination_by a b => a.length + b.length
def isetIntersect (a b : List Interval) : List Interval :=
  normalize (intersectSweep a b)
theorem intersectSweep_mem_iff {a b : List Interval}
    (ha : Canonical a) (hb : Canonical b) (x : Int) :
    memList (intersectSweep a b) x ↔ memList a x ∧ memList b x := by
  match a, b with
  | [], _ => simp [intersectSweep, memList_nil]
  | _ :: _, [] => simp [intersectSweep, memList_nil]
  | a :: as, b :: bs =>
    unfold intersectSweep
    dsimp only
    let lo := if a.lo < b.lo then b.lo else a.lo
    let hi := if a.hi < b.hi then a.hi else b.hi
    let rest := if a.hi < b.hi then intersectSweep as (b :: bs) else intersectSweep (a :: as) bs
    have hcur_mem : (if lo ≤ hi then memList (⟨lo, hi⟩ :: rest) x else memList rest x) ↔
        (a.mem x ∧ b.mem x) ∨ memList rest x := by
      by_cases hle : lo ≤ hi
      · rw [ite_eq_left hle, memList_cons]
        have hlo : (⟨lo, hi⟩ : Interval).mem x ↔ a.mem x ∧ b.mem x := by
          simp only [Interval.mem, lo, hi]; split <;> split <;> omega
        rw [hlo]
      · rw [ite_eq_right hle]
        have hdisj : ¬ (a.mem x ∧ b.mem x) := by
          simp only [Interval.mem]; simp only [lo, hi] at hle
          split at hle <;> split at hle <;> omega
        exact ⟨fun h => Or.inr h, fun h => h.resolve_left hdisj⟩
    have hsplit : memList (if lo ≤ hi then ⟨lo, hi⟩ :: rest else rest) x ↔
        (a.mem x ∧ b.mem x) ∨ memList rest x := by
      by_cases hle : lo ≤ hi
      · rw [ite_eq_left hle]; simpa [hle] using hcur_mem
      · rw [ite_eq_right hle]; simpa [hle] using hcur_mem
    rw [hsplit]
    by_cases hab : a.hi < b.hi
    · have hrest : memList rest x ↔ memList as x ∧ memList (b :: bs) x := by
        simpa [rest, hab] using intersectSweep_mem_iff ha.tail hb x
      rw [hrest, memList_cons, memList_cons]
      refine ⟨?_, ?_⟩
      · rintro (⟨hax, hbx⟩ | ⟨hasx, hbx | hbsx⟩)
        · exact ⟨Or.inl hax, Or.inl hbx⟩
        · exact ⟨Or.inr hasx, Or.inl hbx⟩
        · exact ⟨Or.inr hasx, Or.inr hbsx⟩
      · rintro ⟨hax | hasx, hbx | hbsx⟩
        · exact Or.inl ⟨hax, hbx⟩
        · exact False.elim (hb.head_not_mem_tail (by unfold Interval.mem at hax; omega) hbsx)
        · exact Or.inr ⟨hasx, Or.inl hbx⟩
        · exact Or.inr ⟨hasx, Or.inr hbsx⟩
    · have hrest : memList rest x ↔ memList (a :: as) x ∧ memList bs x := by
        simpa [rest, hab] using intersectSweep_mem_iff ha hb.tail x
      rw [hrest, memList_cons, memList_cons]
      constructor
      · rintro (⟨hax, hbx⟩ | ⟨hax | hasx, hbsx⟩)
        · exact ⟨Or.inl hax, Or.inl hbx⟩
        · exact ⟨Or.inl hax, Or.inr hbsx⟩
        · exact ⟨Or.inr hasx, Or.inr hbsx⟩
      · rintro ⟨hax | hasx, hbx | hbsx⟩
        · exact Or.inl ⟨hax, hbx⟩
        · exact Or.inr ⟨Or.inl hax, hbsx⟩
        · exact False.elim (ha.head_not_mem_tail (by unfold Interval.mem at hbx; omega) hasx)
        · exact Or.inr ⟨Or.inr hasx, hbsx⟩
termination_by a.length + b.length
theorem isetIntersect_canonical (a b : List Interval) : Canonical (isetIntersect a b) :=
  normalize_canonical (intersectSweep a b)
theorem isetIntersect_mem_iff {a b : List Interval}
    (ha : Canonical a) (hb : Canonical b) (x : Int) :
    memList (isetIntersect a b) x ↔ memList a x ∧ memList b x := by
  unfold isetIntersect; rw [normalize_mem_iff, intersectSweep_mem_iff ha hb]
theorem isetIntersect_contains_iff {a b : List Interval}
    (ha : Canonical a) (hb : Canonical b) (x : Int) :
    isetContains (isetIntersect a b) x = (isetContains a x && isetContains b x) := by
  apply Bool.eq_iff_iff.mpr
  rw [isetContains_iff_mem (isetIntersect_canonical a b) x, isetIntersect_mem_iff ha hb,
      Bool.and_eq_true, isetContains_iff_mem ha x, isetContains_iff_mem hb x]
theorem isetIntersect_comm {a b : List Interval} (ha : Canonical a) (hb : Canonical b) :
    isetIntersect a b = isetIntersect b a :=
  Canonical.ext (isetIntersect_canonical a b) (isetIntersect_canonical b a) (fun x => by
    rw [isetIntersect_mem_iff ha hb, isetIntersect_mem_iff hb ha, And.comm])
theorem isetIntersect_assoc {a b c : List Interval}
    (ha : Canonical a) (hb : Canonical b) (hc : Canonical c) :
    isetIntersect (isetIntersect a b) c = isetIntersect a (isetIntersect b c) :=
  Canonical.ext (isetIntersect_canonical _ _) (isetIntersect_canonical _ _) (fun x => by
    rw [isetIntersect_mem_iff (isetIntersect_canonical a b) hc, isetIntersect_mem_iff ha hb,
        isetIntersect_mem_iff ha (isetIntersect_canonical b c), isetIntersect_mem_iff hb hc,
        and_assoc])
theorem isetIntersect_idem {a : List Interval} (ha : Canonical a) : isetIntersect a a = a :=
  Canonical.ext (isetIntersect_canonical a a) ha (fun x => by
    rw [isetIntersect_mem_iff ha ha, and_self])
theorem isetIntersect_distrib_union {a b c : List Interval}
    (ha : Canonical a) (hb : Canonical b) (hc : Canonical c) :
    isetIntersect a (isetUnion b c) = isetUnion (isetIntersect a b) (isetIntersect a c) :=
  Canonical.ext (isetIntersect_canonical _ _) (isetUnion_canonical _ _) (fun x => by
    rw [isetIntersect_mem_iff ha (isetUnion_canonical b c), isetUnion_mem_iff,
        isetUnion_mem_iff, isetIntersect_mem_iff ha hb, isetIntersect_mem_iff ha hc,
        and_or_left])

/-! ### PART 7: END-TO-END MIXED-ARRAY `IntervalSet` CONSTRUCTION SOUNDNESS -/

/-- Full `s1_iset_from_arr` model: header-decode every pair element and canonically coalesce. -/
def isetFromPairs (elems : List PairObj) : List Interval :=
  normalize (elems.flatMap decodePairObj)
theorem memList_flatMap_iff {α : Type} (f : α → List Interval) (xs : List α) (x : Int) :
    memList (xs.flatMap f) x ↔ ∃ a ∈ xs, memList (f a) x := by
  induction xs with
  | nil => simp [memList_nil]
  | cons a as ih =>
    simp only [List.flatMap_cons, memList_append, ih]
    exact ⟨fun h => by rcases h with h | ⟨b, hb, hm⟩; exact ⟨a, List.Mem.head _, h⟩; exact ⟨b, List.Mem.tail _ hb, hm⟩,
           fun ⟨b, hb, hm⟩ => by cases hb with | head => exact Or.inl hm | tail _ t => exact Or.inr ⟨b, t, hm⟩⟩

/-- End-to-end S47/S48 soundness: `isetFromPairs` produces a canonical `IntervalSet` whose
    binary-search `.contains` matches exact header-decoded membership with zero pointer sniffing. -/
theorem isetFromPairs_end_to_end_sound (elems : List PairObj) (x : Int) :
    Canonical (isetFromPairs elems) ∧
    (isetContains (isetFromPairs elems) x = true ↔
      ∃ obj ∈ elems, memList (decodePairObj obj) x) := by
  have hc : Canonical (isetFromPairs elems) := normalize_canonical _
  refine ⟨hc, ?_⟩
  rw [isetContains_iff_mem hc x]
  unfold isetFromPairs
  rw [normalize_mem_iff, memList_flatMap_iff]

/-- Concrete witness: a mixed array containing a direct range `[10, 20]`, a `S1_PAIR_W1_RC`
    range `[21, 30]`, and an aligned singleton int `65536` coalesces `[10, 20]` + `[21, 30]`
    into `[10, 30]` while preserving `[65536, 65536]` without pointer sniffing. -/
theorem s47_s48_mixed_array_coalesce_and_aligned_int_witness :
    let elems : List PairObj := [
      mkDirectRangeObj 10 20,
      mkUnionRangeObj 1 21 30,
      mkUnionIntObj 0 65536
    ]
    isetFromPairs elems = [⟨10, 30⟩, ⟨65536, 65536⟩] ∧
    isetContains (isetFromPairs elems) 21 = true ∧
    isetContains (isetFromPairs elems) 65536 = true ∧
    isetContains (isetFromPairs elems) 65537 = false := by
  decide

end ZedVerify.Stage1S47S48IsetTaggedRangeHeaderSound
