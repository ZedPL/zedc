/-
  Wave 60 — Stage 1 Y3/Y5 Typed `GuardFactTable` & `BceFactTable` on `LowerSt`
  Zero-Aliasing and Bounds-Check Elision Soundness
  (`verify/lean/Stage1Y3Y5TypedGuardBceTableSound.lean`).

  NOTE ON SCOPE: This file is a formal soundness proof about a self-contained
  Lean 4 model of the Zed compiler invariant/pass (`CLAUDE_AUDIT Y3/Y5`),
  modeling the typed `GuardFactTable` and `BceFactTable` fields stored directly
  on `LowerSt` in `zed/selfhost/stage1_driver/lower_frames.zed`,
  `lower_guard_facts_types.zed`, `lower_guard_facts.zed`,
  `lower_bce_types.zed`, and `lower_bce.zed`.

  What this file formalizes and proves (zero external dependencies, pure Lean 4
  `Init` only, zero trust, zero classical choice):
  1. Typed `GuardFactTable` (Y3): affine aliases (`aff`), container length
     aliases (`len_of`), inclusive lower/upper bounds (`lo`, `ge0`, `hi`),
     minimum collection/byte lengths (`min_len`, `min_blen`), upper-bound
     margins (`lt_margin`, `blt_margin`), symmetric length equalities
     (`len_eq`, `blen_eq`), map membership (`map_contains`), interval range
     checks (`int_ranges_in_bounds`, `int_ranges_ge0`, `int_ranges_within_len`),
     and base/shifted bound merging (`merge_lo_hi`, `gft_lookup_lo_hi`).
     Proves monotonicity, empty-signature no-op safety, symmetry of `len_eq`,
     byte-vs-element channel isolation, and runtime semantic soundness.
  2. Typed `BceFactTable` (Y5): SSA integer lower bounds (`lo`), direct array
     length relations (`len_lt`, reverse index `len_by_idx`, `proved`), and
     boxed struct/record array field relations (`field_len_lt`, reverse index
     `field_by_idx`, `field_proved`).
     Proves preservation of the full reverse-index coherence and promotion
     invariant (`BceTableWf`), bidirectional order-independent promotion
     (`lo` then `len_lt` and `len_lt` then `lo`), negative-vreg rejection,
     and end-to-end memory-safety soundness (`0 <= val(idx) < len(arr)`).
  3. `LowerSt` Strict Separation & Zero Aliasing: proves that user variable
     bindings in `LowerSt.env` (even with adversarial synthetic-looking names
     such as `"__bce_proved_1_2"` or `"__gf_lo_i"`) can never forge, mutate,
     or observe `guard_facts` or `bce_facts`; conversely, compiler fact
     updates can never clobber or shadow user variables in `LowerSt.env`.
     Extends to full trace-level non-interference across arbitrary interleaved
     lowering steps.
  4. CFG Branch & Short-Circuit Scoping (`IfThenFrame`, `IfElseFrame`,
     `#restoreFacts`): proves zero branch-fact leakage between `then`, `else`,
     and post-join states while preserving `BceTableWf`, `BceTableSound`, and
     `GuardTableSound`.
  5. Pre-Y3/Y5 Legacy Synthetic-Env Counterexamples: formalizes the legacy
     single-map `env` packing synthetic keys and proves both forgery
     (unsound BCE from a user variable) and clobbering (compiler fact
     overwriting a user variable), paired with executable `decide` witnesses
     contrasting legacy failure against Y3/Y5 immunity.
-/

namespace ZedVerify.Stage1Y3Y5TypedGuardBceTableSound

/-! ## 1. Core Identifiers, Association-Map Helpers, and Basic Lemmas -/

abbrev Sig := String
abbrev VarName := String
abbrev VReg := Int

/-- Constructive lookup in an association list keyed by `K` with `DecidableEq K`. -/
def alistGet {K V : Type} [DecidableEq K] (k : K) : List (K × V) → Option V
  | [] => none
  | (k', v) :: rest => if k = k' then some v else alistGet k rest

/-- Constructive update/insert in an association list keyed by `K` with `DecidableEq K`. -/
def alistSet {K V : Type} [DecidableEq K] (k : K) (v : V) : List (K × V) → List (K × V)
  | [] => [(k, v)]
  | (k', v') :: rest => if k = k' then (k, v) :: rest else (k', v') :: alistSet k v rest

/-- Constructive removal in an association list keyed by `K` with `DecidableEq K`. -/
def alistRemove {K V : Type} [DecidableEq K] (k : K) : List (K × V) → List (K × V)
  | [] => []
  | (k', v') :: rest => if k = k' then alistRemove k rest else (k', v') :: alistRemove k rest

/-- Constructive boolean membership in a list with `DecidableEq K`. -/
def listHas {K : Type} [DecidableEq K] (k : K) : List K → Bool
  | [] => false
  | x :: xs => if k = x then true else listHas k xs

/-- Constructive set insertion avoiding duplicate entries. -/
def listInsert {K : Type} [DecidableEq K] (k : K) (xs : List K) : List K :=
  if listHas k xs then xs else k :: xs

theorem listHas_nil {K : Type} [DecidableEq K] (k : K) :
    listHas k ([] : List K) = false := rfl

theorem listHas_cons {K : Type} [DecidableEq K] (k x : K) (xs : List K) :
    listHas k (x :: xs) = if k = x then true else listHas k xs := rfl

theorem listHas_insert_self {K : Type} [DecidableEq K] (k : K) (xs : List K) :
    listHas k (listInsert k xs) = true := by
  unfold listInsert
  cases h : listHas k xs
  · simp [listHas]
  · exact h

theorem listHas_insert_of_ne {K : Type} [DecidableEq K]
    (k1 k2 : K) (xs : List K) (hne : k1 ≠ k2) :
    listHas k1 (listInsert k2 xs) = listHas k1 xs := by
  unfold listInsert
  cases h : listHas k2 xs
  · simp [listHas, hne]
  · rfl

theorem listHas_insert_iff {K : Type} [DecidableEq K] (k1 k2 : K) (xs : List K) :
    listHas k1 (listInsert k2 xs) = true ↔ k1 = k2 ∨ listHas k1 xs = true := by
  by_cases h : k1 = k2
  · subst h
    simp [listHas_insert_self]
  · rw [listHas_insert_of_ne k1 k2 xs h]
    simp [h]

theorem alistGet_nil {K V : Type} [DecidableEq K] (k : K) :
    alistGet k ([] : List (K × V)) = none := rfl

theorem alistGet_set_self {K V : Type} [DecidableEq K]
    (k : K) (v : V) (m : List (K × V)) :
    alistGet k (alistSet k v m) = some v := by
  induction m with
  | nil => simp [alistSet, alistGet]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [alistSet]
    by_cases h : k = k'
    · simp [h, alistGet]
    · simp [h, alistGet, ih]

theorem alistGet_set_ne {K V : Type} [DecidableEq K]
    (k1 k2 : K) (v : V) (m : List (K × V)) (hne : k1 ≠ k2) :
    alistGet k1 (alistSet k2 v m) = alistGet k1 m := by
  induction m with
  | nil => simp [alistSet, alistGet, hne]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [alistSet]
    by_cases h2 : k2 = k'
    · subst h2
      simp [alistGet, hne]
    · simp only [h2, ↓reduceIte, alistGet]
      by_cases h1 : k1 = k'
      · simp [h1]
      · simp [h1, ih]

theorem alistGet_remove_self {K V : Type} [DecidableEq K]
    (k : K) (m : List (K × V)) :
    alistGet k (alistRemove k m) = none := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [alistRemove]
    by_cases h : k = k'
    · subst h; simp [ih]
    · simp [h, alistGet, ih]

theorem alistGet_remove_ne {K V : Type} [DecidableEq K]
    (k1 k2 : K) (m : List (K × V)) (hne : k1 ≠ k2) :
    alistGet k1 (alistRemove k2 m) = alistGet k1 m := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [alistRemove]
    by_cases h2 : k2 = k'
    · subst h2
      simp [alistGet, hne, ih]
    · simp only [h2, ↓reduceIte, alistGet]
      by_cases h1 : k1 = k'
      · simp [h1]
      · simp [h1, ih]

theorem listHas_append {K : Type} [DecidableEq K] (k : K) (xs ys : List K) :
    listHas k (xs ++ ys) = (listHas k xs || listHas k ys) := by
  induction xs with
  | nil => simp [listHas]
  | cons x rest ih =>
    simp only [List.cons_append, listHas]
    by_cases h : k = x
    · simp [h]
    · simp [h, ih]

/-! ## 2. Typed `GuardFactTable` (CLAUDE_AUDIT Y3) -/

/-- Maximum signed 64-bit integer bound matching `GF_I64_MAX` in `lower_guard_facts_types.zed`. -/
def gfI64Max : Int := 9223372036854775807

/-- Safe magnitude ceiling for tracked affine offsets matching `AFF_OFF_LIM`. -/
def affOffLim : Int := 1073741824

/-- Affine alias payload (`sig = base + off`), matching `struct AffFact`. -/
structure AffFact where
  base : Sig
  off : Int
  deriving DecidableEq, Repr

/-- Container length alias payload (`sig = coll.len + off` or `coll.byte_len + off`),
    matching `struct LenAliasFact`. -/
structure LenAliasFact where
  isByte : Bool
  coll : Sig
  off : Int
  deriving DecidableEq, Repr

/-- Dedicated typed table storing flow-sensitive guard facts separately from
    lexical variable bindings, matching `struct GuardFactTable`. -/
structure GuardFactTable where
  aff : List (Sig × AffFact)
  lenOf : List (Sig × LenAliasFact)
  lo : List (Sig × Int)
  ge0 : List Sig
  hi : List (Sig × Int)
  minLen : List (Sig × Int)
  minBlen : List (Sig × Int)
  ltMargin : List ((Sig × Sig) × Int)
  bltMargin : List ((Sig × Sig) × Int)
  lenEq : List (Sig × Sig)
  blenEq : List (Sig × Sig)
  mapContains : List (Sig × Sig)
  deriving DecidableEq, Repr

/-- Empty `GuardFactTable` matching `guard_fact_table_empty()`. -/
def GuardFactTable.empty : GuardFactTable :=
  { aff := []
    lenOf := []
    lo := []
    ge0 := []
    hi := []
    minLen := []
    minBlen := []
    ltMargin := []
    bltMargin := []
    lenEq := []
    blenEq := []
    mapContains := [] }

/-- Records affine alias `sig = base + off`, matching `gft_set_aff`. -/
def gftSetAff (tbl : GuardFactTable) (sig base : Sig) (off : Int) : GuardFactTable :=
  if sig = "" ∨ base = "" then tbl
  else { tbl with aff := alistSet sig { base := base, off := off } tbl.aff }

/-- Reads affine alias for `sig`, matching `gft_get_aff`. -/
def gftGetAff (tbl : GuardFactTable) (sig : Sig) : Option AffFact :=
  if sig = "" then none else alistGet sig tbl.aff

/-- Records length alias `sig = coll.len + off` (or `byte_len`), matching `gft_set_len_of`. -/
def gftSetLenOf (tbl : GuardFactTable) (sig : Sig) (isByte : Bool) (coll : Sig) (off : Int) :
    GuardFactTable :=
  if sig = "" ∨ coll = "" then tbl
  else { tbl with lenOf := alistSet sig { isByte := isByte, coll := coll, off := off } tbl.lenOf }

/-- Reads length alias for `sig`, matching `gft_get_len_of`. -/
def gftGetLenOf (tbl : GuardFactTable) (sig : Sig) : Option LenAliasFact :=
  if sig = "" then none else alistGet sig tbl.lenOf

/-- Tightens proven inclusive lower bound `sig >= lo` (and sets `ge0` when `lo >= 0`),
    matching `gft_record_lo`. -/
def gftRecordLo (tbl : GuardFactTable) (sig : Sig) (lo : Int) : GuardFactTable :=
  if sig = "" then tbl
  else
    let lo2 := match alistGet sig tbl.lo with
      | none => alistSet sig lo tbl.lo
      | some prev => if lo > prev then alistSet sig lo tbl.lo else tbl.lo
    let ge02 := if lo >= 0 then listInsert sig tbl.ge0 else tbl.ge0
    { tbl with lo := lo2, ge0 := ge02 }

/-- Reads proven inclusive lower bound for `sig`, matching `gft_get_lo`. -/
def gftGetLo (tbl : GuardFactTable) (sig : Sig) : Option Int :=
  if sig = "" then none else alistGet sig tbl.lo

/-- Returns `true` iff `sig` is proven `>= 0`, matching `gft_has_ge0`. -/
def gftHasGe0 (tbl : GuardFactTable) (sig : Sig) : Bool :=
  decide (sig ≠ "") && listHas sig tbl.ge0

/-- Tightens proven inclusive upper bound `sig <= hi`, matching `gft_record_hi`. -/
def gftRecordHi (tbl : GuardFactTable) (sig : Sig) (hi : Int) : GuardFactTable :=
  if sig = "" then tbl
  else
    let hi2 := match alistGet sig tbl.hi with
      | none => alistSet sig hi tbl.hi
      | some prev => if hi < prev then alistSet sig hi tbl.hi else tbl.hi
    { tbl with hi := hi2 }

/-- Reads proven inclusive upper bound for `sig`, matching `gft_get_hi`. -/
def gftGetHi (tbl : GuardFactTable) (sig : Sig) : Option Int :=
  if sig = "" then none else alistGet sig tbl.hi

/-- Tightens proven minimum collection length `csig.len >= minK`, matching `gft_record_min_len`. -/
def gftRecordMinLen (tbl : GuardFactTable) (isByte : Bool) (csig : Sig) (minK : Int) :
    GuardFactTable :=
  if csig = "" ∨ minK ≤ 0 then tbl
  else if isByte then
    let prev := match alistGet csig tbl.minBlen with | none => 0 | some n => n
    if minK > prev then { tbl with minBlen := alistSet csig minK tbl.minBlen } else tbl
  else
    let prev := match alistGet csig tbl.minLen with | none => 0 | some n => n
    if minK > prev then { tbl with minLen := alistSet csig minK tbl.minLen } else tbl

/-- Reads proven minimum collection length (`0` when absent), matching `gft_get_min_len`. -/
def gftGetMinLen (tbl : GuardFactTable) (isByte : Bool) (csig : Sig) : Int :=
  if csig = "" then 0
  else
    let m := if isByte then tbl.minBlen else tbl.minLen
    match alistGet csig m with
    | none => 0
    | some n => n

/-- Tightens proven upper-bound margin (`bsig + off < csig.len` for `off <= margin`),
    matching `gft_record_lt_margin`. -/
def gftRecordLtMargin (tbl : GuardFactTable) (isB : Bool) (csig bsig : Sig) (margin : Int) :
    GuardFactTable :=
  if csig = "" ∨ bsig = "" then tbl
  else if isB then
    match alistGet (csig, bsig) tbl.bltMargin with
    | none => { tbl with bltMargin := alistSet (csig, bsig) margin tbl.bltMargin }
    | some prev =>
      if margin > prev then { tbl with bltMargin := alistSet (csig, bsig) margin tbl.bltMargin }
      else tbl
  else
    match alistGet (csig, bsig) tbl.ltMargin with
    | none => { tbl with ltMargin := alistSet (csig, bsig) margin tbl.ltMargin }
    | some prev =>
      if margin > prev then { tbl with ltMargin := alistSet (csig, bsig) margin tbl.ltMargin }
      else tbl

/-- Reads proven upper-bound margin for `(isB, csig, bsig)`, matching `gft_get_lt_margin`. -/
def gftGetLtMargin (tbl : GuardFactTable) (isB : Bool) (csig bsig : Sig) : Option Int :=
  if csig = "" ∨ bsig = "" then none
  else alistGet (csig, bsig) (if isB then tbl.bltMargin else tbl.ltMargin)

/-- Records symmetric container length equality `a.len == b.len` (or `byte_len`),
    matching `gft_set_len_eq`. -/
def gftSetLenEq (tbl : GuardFactTable) (isB : Bool) (a b : Sig) : GuardFactTable :=
  if a = "" ∨ b = "" ∨ a = b then tbl
  else if isB then
    { tbl with blenEq := alistSet b a (alistSet a b tbl.blenEq) }
  else
    { tbl with lenEq := alistSet b a (alistSet a b tbl.lenEq) }

/-- Reads peer container signature with equal length, matching `gft_get_len_eq`. -/
def gftGetLenEq (tbl : GuardFactTable) (isB : Bool) (s : Sig) : Sig :=
  if s = "" then ""
  else
    match alistGet s (if isB then tbl.blenEq else tbl.lenEq) with
    | none => ""
    | some ps => ps

/-- Records map membership fact `ms.contains(ks)`, matching `gft_add_map_contains`. -/
def gftAddMapContains (tbl : GuardFactTable) (ms ks : Sig) : GuardFactTable :=
  if ms = "" ∨ ks = "" then tbl
  else { tbl with mapContains := listInsert (ms, ks) tbl.mapContains }

/-- Checks map membership fact `ms.contains(ks)`, matching `gft_has_map_contains`. -/
def gftHasMapContains (tbl : GuardFactTable) (ms ks : Sig) : Bool :=
  decide (ms ≠ "") && decide (ks ≠ "") && listHas (ms, ks) tbl.mapContains

/-- Merged lower/upper bound summary matching the 4-tuple returned by `merge_lo_hi`. -/
structure MergedBounds where
  hasLo : Bool
  lo : Int
  hasHi : Bool
  hi : Int
  deriving DecidableEq, Repr

/-- Merges base-path and shifted-path bounds for `(bsig, off)`, matching `merge_lo_hi`. -/
def mergeLoHi
    (bLo : Option Int) (bGe0 : Bool)
    (fLo : Option Int) (fGe0 : Bool)
    (bHi fHi : Option Int) (off : Int) : MergedBounds :=
  let (hlo0, lo0) := match bLo with
    | none => if bGe0 then (true, off) else (false, 0)
    | some lv => (true, lv + off)
  let (hlo, lo) := match fLo with
    | none => if fGe0 && (!hlo0 || 0 > lo0) then (true, 0) else (hlo0, lo0)
    | some fv => if !hlo0 || fv > lo0 then (true, fv) else (hlo0, lo0)
  let (hhi0, hi0) := match bHi with
    | none => (false, 0)
    | some hv => (true, hv + off)
  let (hhi, hi) := match fHi with
    | none => (hhi0, hi0)
    | some fv => if !hhi0 || fv < hi0 then (true, fv) else (hhi0, hi0)
  { hasLo := hlo, lo := lo, hasHi := hhi, hi := hi }

/-- Checks that every `(lo, hi)` interval pair satisfies `0 <= lo <= hi <= maxHi`,
    matching `int_ranges_in_bounds`. -/
def intRangesInBoundsAux (maxHi : Int) : List (Int × Int) → Bool
  | [] => true
  | (lo, hi) :: rest =>
    if lo < 0 ∨ hi > maxHi ∨ lo > hi then false
    else intRangesInBoundsAux maxHi rest

def intRangesInBounds (intervals : List (Int × Int)) (maxHi : Int) : Bool :=
  !intervals.isEmpty && maxHi >= 0 && intRangesInBoundsAux maxHi intervals

def intRangesGe0 (intervals : List (Int × Int)) : Bool :=
  intRangesInBounds intervals gfI64Max

def intRangesWithinLen (intervals : List (Int × Int)) (maxLen : Int) : Bool :=
  maxLen > 0 && intRangesInBounds intervals (maxLen - 1)

/-! ### 2.1 Algebraic & Monotonicity Properties of `GuardFactTable` -/

theorem gftGetLo_empty (sig : Sig) : gftGetLo GuardFactTable.empty sig = none := by
  unfold gftGetLo GuardFactTable.empty
  by_cases h : sig = "" <;> simp [h, alistGet]

theorem gftGetHi_empty (sig : Sig) : gftGetHi GuardFactTable.empty sig = none := by
  unfold gftGetHi GuardFactTable.empty
  by_cases h : sig = "" <;> simp [h, alistGet]

theorem gftHasGe0_empty (sig : Sig) : gftHasGe0 GuardFactTable.empty sig = false := by
  unfold gftHasGe0 GuardFactTable.empty
  simp [listHas]

theorem gftGetMinLen_empty (isB : Bool) (csig : Sig) :
    gftGetMinLen GuardFactTable.empty isB csig = 0 := by
  unfold gftGetMinLen GuardFactTable.empty
  by_cases h : csig = "" <;> cases isB <;> simp [h, alistGet]

theorem gftGetLtMargin_empty (isB : Bool) (csig bsig : Sig) :
    gftGetLtMargin GuardFactTable.empty isB csig bsig = none := by
  unfold gftGetLtMargin GuardFactTable.empty
  by_cases h : csig = "" ∨ bsig = "" <;> cases isB <;> simp [h, alistGet]

theorem gftHasMapContains_empty (ms ks : Sig) :
    gftHasMapContains GuardFactTable.empty ms ks = false := by
  unfold gftHasMapContains GuardFactTable.empty
  simp [listHas]

theorem gftRecordLo_empty_sig (tbl : GuardFactTable) (lo : Int) :
    gftRecordLo tbl "" lo = tbl := by
  simp [gftRecordLo]

theorem gftRecordHi_empty_sig (tbl : GuardFactTable) (hi : Int) :
    gftRecordHi tbl "" hi = tbl := by
  simp [gftRecordHi]

/-- `gftRecordLo` monotonically tightens the recorded lower bound for `sig`. -/
theorem gftRecordLo_tightens (tbl : GuardFactTable) (sig : Sig) (lo : Int)
    (hne : sig ≠ "") :
    ∃ lo', gftGetLo (gftRecordLo tbl sig lo) sig = some lo' ∧
      lo ≤ lo' ∧
      (∀ prev, gftGetLo tbl sig = some prev → prev ≤ lo') := by
  unfold gftRecordLo gftGetLo
  simp only [hne, ↓reduceIte]
  cases hget : alistGet sig tbl.lo with
  | none =>
    refine ⟨lo, ?_, Int.le_refl lo, ?_⟩
    · simp [alistGet_set_self]
    · intro prev hp
      simp at hp
  | some prev =>
    by_cases hgt : lo > prev
    · refine ⟨lo, ?_, Int.le_refl lo, ?_⟩
      · simp [hgt, alistGet_set_self]
      · intro p hp
        have heq : prev = p := Option.some.inj hp
        subst heq
        omega
    · refine ⟨prev, ?_, ?_, ?_⟩
      · simp [hgt, hget]
      · omega
      · intro p hp
        have heq : prev = p := Option.some.inj hp
        subst heq
        exact Int.le_refl prev

/-- `gftRecordLo` preserves `ge0` for all signatures and establishes `ge0` whenever `lo >= 0`. -/
theorem gftRecordLo_ge0_of_nonneg (tbl : GuardFactTable) (sig : Sig) (lo : Int)
    (hne : sig ≠ "") (hnn : lo ≥ 0) :
    gftHasGe0 (gftRecordLo tbl sig lo) sig = true := by
  unfold gftRecordLo gftHasGe0
  simp only [hne, ↓reduceIte, hnn, decide_eq_true hne, Bool.true_and]
  exact listHas_insert_self sig tbl.ge0

/-- `gftRecordLo` never drops an existing `ge0` fact. -/
theorem gftRecordLo_preserves_ge0 (tbl : GuardFactTable) (sig1 sig2 : Sig) (lo : Int)
    (h : gftHasGe0 tbl sig1 = true) :
    gftHasGe0 (gftRecordLo tbl sig2 lo) sig1 = true := by
  unfold gftRecordLo
  by_cases h2 : sig2 = ""
  · simp [h2, h]
  · simp only [h2, ↓reduceIte]
    unfold gftHasGe0 at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    by_cases hnn : lo ≥ 0
    · simp only [hnn, ↓reduceIte]
      exact (listHas_insert_iff sig1 sig2 tbl.ge0).2 (Or.inr h.2)
    · simp [hnn, h.2]

/-- `gftRecordHi` monotonically tightens the recorded upper bound for `sig`. -/
theorem gftRecordHi_tightens (tbl : GuardFactTable) (sig : Sig) (hi : Int)
    (hne : sig ≠ "") :
    ∃ hi', gftGetHi (gftRecordHi tbl sig hi) sig = some hi' ∧
      hi' ≤ hi ∧
      (∀ prev, gftGetHi tbl sig = some prev → hi' ≤ prev) := by
  unfold gftRecordHi gftGetHi
  simp only [hne, ↓reduceIte]
  cases hget : alistGet sig tbl.hi with
  | none =>
    refine ⟨hi, ?_, Int.le_refl hi, ?_⟩
    · simp [alistGet_set_self]
    · intro prev hp
      simp at hp
  | some prev =>
    by_cases hlt : hi < prev
    · refine ⟨hi, ?_, Int.le_refl hi, ?_⟩
      · simp [hlt, alistGet_set_self]
      · intro p hp
        have heq : prev = p := Option.some.inj hp
        subst heq
        omega
    · refine ⟨prev, ?_, ?_, ?_⟩
      · simp [hlt, hget]
      · omega
      · intro p hp
        have heq : prev = p := Option.some.inj hp
        subst heq
        exact Int.le_refl prev

/-- `gftSetLenEq` records symmetric equal-length peers `a ↔ b`. -/
theorem gftSetLenEq_symm (tbl : GuardFactTable) (isB : Bool) (a b : Sig)
    (ha : a ≠ "") (hb : b ≠ "") (hab : a ≠ b) :
    gftGetLenEq (gftSetLenEq tbl isB a b) isB a = b ∧
    gftGetLenEq (gftSetLenEq tbl isB a b) isB b = a := by
  unfold gftSetLenEq gftGetLenEq
  cases isB <;> simp [ha, hb, hab, alistGet_set_self, alistGet_set_ne a b a _ hab]

/-- Byte-length and element-length channels in `GuardFactTable` are completely disjoint. -/
theorem gftRecordMinLen_channel_disjoint (tbl : GuardFactTable) (isB : Bool)
    (csig qsig : Sig) (minK : Int) :
    gftGetMinLen (gftRecordMinLen tbl isB csig minK) (!isB) qsig =
    gftGetMinLen tbl (!isB) qsig := by
  unfold gftRecordMinLen gftGetMinLen
  cases isB <;> simp only [Bool.not_true, Bool.not_false]
  · by_cases hcond : csig = "" ∨ minK ≤ 0
    · simp [hcond]
    · simp only [hcond, ↓reduceIte]
      by_cases hgt : minK > match alistGet csig tbl.minLen with | none => 0 | some n => n
      · simp [hgt]
      · simp [hgt]
  · by_cases hcond : csig = "" ∨ minK ≤ 0
    · simp [hcond]
    · simp only [hcond, ↓reduceIte]
      by_cases hgt : minK > match alistGet csig tbl.minBlen with | none => 0 | some n => n
      · simp [hgt]
      · simp [hgt]

theorem gftRecordLtMargin_channel_disjoint (tbl : GuardFactTable) (isB : Bool)
    (csig bsig qcsig qbsig : Sig) (margin : Int) :
    gftGetLtMargin (gftRecordLtMargin tbl isB csig bsig margin) (!isB) qcsig qbsig =
    gftGetLtMargin tbl (!isB) qcsig qbsig := by
  unfold gftRecordLtMargin gftGetLtMargin
  cases isB <;> simp only [Bool.not_true, Bool.not_false]
  · by_cases hcond : csig = "" ∨ bsig = ""
    · simp [hcond]
    · simp only [hcond, ↓reduceIte]
      cases hget : alistGet (csig, bsig) tbl.ltMargin with
      | none => simp
      | some prev =>
        by_cases hgt : margin > prev <;> simp [hgt]
  · by_cases hcond : csig = "" ∨ bsig = ""
    · simp [hcond]
    · simp only [hcond, ↓reduceIte]
      cases hget : alistGet (csig, bsig) tbl.bltMargin with
      | none => simp
      | some prev =>
        by_cases hgt : margin > prev <;> simp [hgt]

/-- Soundness of `intRangesInBoundsAux`: every interval `(lo, hi)` in the list lies
    within `0 ≤ lo ≤ hi ≤ maxHi`. -/
theorem intRangesInBoundsAux_sound (maxHi : Int) (intervals : List (Int × Int))
    (hok : intRangesInBoundsAux maxHi intervals = true) :
    ∀ p, p ∈ intervals → 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ maxHi := by
  induction intervals with
  | nil =>
    intro p hp
    cases hp
  | cons hd tl ih =>
    rcases hd with ⟨lo, hi⟩
    unfold intRangesInBoundsAux at hok
    by_cases h1 : lo < 0
    · simp [h1] at hok
    · by_cases h2 : hi > maxHi
      · simp [h2] at hok
      · by_cases h3 : lo > hi
        · simp [h3] at hok
        · simp only [h1, h2, h3, or_self, ↓reduceIte] at hok
          intro p hp
          cases hp with
          | head =>
            exact ⟨Int.not_lt.mp h1, Int.not_lt.mp h3, Int.not_lt.mp h2⟩
          | tail _ hmem =>
            exact ih hok p hmem

theorem intRangesWithinLen_sound (intervals : List (Int × Int)) (maxLen : Int)
    (hok : intRangesWithinLen intervals maxLen = true) :
    ∀ p, p ∈ intervals → ∀ x : Int, p.1 ≤ x → x ≤ p.2 → 0 ≤ x ∧ x < maxLen := by
  unfold intRangesWithinLen intRangesInBounds at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨hpos, ⟨_, _⟩, haux⟩
  intro p hp x hx1 hx2
  have hb := intRangesInBoundsAux_sound (maxLen - 1) intervals haux p hp
  have hlt : x < maxLen := by have hle := Int.le_trans hx2 hb.2.2; omega
  exact ⟨Int.le_trans hb.1 hx1, hlt⟩

/-! ## 3. Typed `BceFactTable` (CLAUDE_AUDIT Y5) & Reverse-Index Promotion -/

/-- Dedicated structured BCE fact table separating SSA lower bounds, `idx < arr.len`
    length relations, reverse indices, and proven in-bounds direct and boxed-field
    accesses from lexical variable names, matching `struct BceFactTable`. -/
structure BceFactTable where
  lo : List (Int × Int)
  lenLt : List (Int × Int)
  lenByIdx : List (Int × List Int)
  proved : List (Int × Int)
  fieldLenLt : List (Int × Int × Int)
  fieldByIdx : List (Int × List (Int × Int))
  fieldProved : List (Int × Int × Int)
  deriving DecidableEq, Repr

/-- Empty `BceFactTable` matching `bce_fact_table_empty()`. -/
def BceFactTable.empty : BceFactTable :=
  { lo := []
    lenLt := []
    lenByIdx := []
    proved := []
    fieldLenLt := []
    fieldByIdx := []
    fieldProved := [] }

/-- Returns `true` iff SSA vreg `vreg` is proven non-negative, matching `bce_is_nonneg`. -/
def bceIsNonneg (tbl : BceFactTable) (vreg : Int) : Bool :=
  decide (vreg >= 0) &&
    match alistGet vreg tbl.lo with
    | none => false
    | some lv => decide (lv >= 0)

/-- Returns `true` iff `idxVreg < arrPtr.len` is recorded, matching `bce_facts_has_len_lt`. -/
def bceFactsHasLenLt (tbl : BceFactTable) (arrPtr idxVreg : Int) : Bool :=
  decide (arrPtr >= 0) && decide (idxVreg >= 0) && listHas (arrPtr, idxVreg) tbl.lenLt

/-- Returns `true` iff `(arrPtr, idxVreg)` is proven in-bounds, matching `bce_facts_is_proved`. -/
def bceFactsIsProved (tbl : BceFactTable) (arrPtr idxVreg : Int) : Bool :=
  decide (arrPtr >= 0) && decide (idxVreg >= 0) && listHas (arrPtr, idxVreg) tbl.proved

/-- Returns `true` iff boxed-field `idxVreg < basePtr.fieldPos.len` is recorded,
    matching `bce_facts_has_field_len_lt`. -/
def bceFactsHasFieldLenLt (tbl : BceFactTable) (basePtr fieldPos idxVreg : Int) : Bool :=
  decide (basePtr >= 0) && decide (fieldPos >= 0) && decide (idxVreg >= 0) &&
    listHas (basePtr, fieldPos, idxVreg) tbl.fieldLenLt

/-- Returns `true` iff boxed-field `(basePtr, fieldPos, idxVreg)` is proven in-bounds,
    matching `bce_facts_is_field_proved`. -/
def bceFactsIsFieldProved (tbl : BceFactTable) (basePtr fieldPos idxVreg : Int) : Bool :=
  decide (basePtr >= 0) && decide (fieldPos >= 0) && decide (idxVreg >= 0) &&
    listHas (basePtr, fieldPos, idxVreg) tbl.fieldProved

/-- Promotes every `arrPtr` in `arrs` into `proved` for index `vreg`. -/
def promoteArrs (vreg : Int) : List Int → List (Int × Int) → List (Int × Int)
  | [], pm => pm
  | arr :: rest, pm => promoteArrs vreg rest (listInsert (arr, vreg) pm)

/-- Promotes every `(bp, fp)` in `flds` into `fieldProved` for index `vreg`. -/
def promoteFields (vreg : Int) : List (Int × Int) → List (Int × Int × Int) → List (Int × Int × Int)
  | [], fm => fm
  | (bp, fp) :: rest, fm => promoteFields vreg rest (listInsert (bp, fp, vreg) fm)

/-- Records proven inclusive lower bound `vreg >= lo` and promotes matching length
    facts via the reverse indices `lenByIdx` and `fieldByIdx`, matching
    `bce_record_lo_bound`. -/
def bceRecordLoBound (tbl : BceFactTable) (vreg lo : Int) : BceFactTable :=
  if vreg < 0 then tbl
  else
    let newLo := match alistGet vreg tbl.lo with
      | none => lo
      | some prev => if prev > lo then prev else lo
    let lo2 := alistSet vreg newLo tbl.lo
    if newLo < 0 then { tbl with lo := lo2 }
    else
      let arrs := match alistGet vreg tbl.lenByIdx with | none => [] | some xs => xs
      let p2 := promoteArrs vreg arrs tbl.proved
      let flds := match alistGet vreg tbl.fieldByIdx with | none => [] | some fs => fs
      let fp2 := promoteFields vreg flds tbl.fieldProved
      { tbl with lo := lo2, proved := p2, fieldProved := fp2 }

/-- Records proven strict length relation `idxVreg < arrPtr.len`, updating `lenByIdx`
    and immediately promoting to `proved` when `bceIsNonneg`, matching
    `bce_record_len_lt`. -/
def bceRecordLenLt (tbl : BceFactTable) (arrPtr idxVreg : Int) : BceFactTable :=
  if arrPtr < 0 ∨ idxVreg < 0 then tbl
  else
    let key := (arrPtr, idxVreg)
    let isNn := bceIsNonneg tbl idxVreg
    if listHas key tbl.lenLt then
      if isNn && !listHas key tbl.proved then
        { tbl with proved := listInsert key tbl.proved }
      else tbl
    else
      let prev := match alistGet idxVreg tbl.lenByIdx with | none => [] | some xs => xs
      { tbl with
          lenLt := listInsert key tbl.lenLt
          lenByIdx := alistSet idxVreg (arrPtr :: prev) tbl.lenByIdx
          proved := if isNn then listInsert key tbl.proved else tbl.proved }

/-- Records proven strict length relation `idxVreg < basePtr.fieldPos.len` for a
    boxed struct/record array field, updating `fieldByIdx` and promoting to
    `fieldProved` when `bceIsNonneg`, matching `bce_record_field_len_lt`. -/
def bceRecordFieldLenLt (tbl : BceFactTable) (basePtr fieldPos idxVreg : Int) : BceFactTable :=
  if basePtr < 0 ∨ fieldPos < 0 ∨ idxVreg < 0 then tbl
  else
    let key := (basePtr, fieldPos, idxVreg)
    let isNn := bceIsNonneg tbl idxVreg
    if listHas key tbl.fieldLenLt then
      if isNn && !listHas key tbl.fieldProved then
        { tbl with fieldProved := listInsert key tbl.fieldProved }
      else tbl
    else
      let prev := match alistGet idxVreg tbl.fieldByIdx with | none => [] | some fs => fs
      { tbl with
          fieldLenLt := listInsert key tbl.fieldLenLt
          fieldByIdx := alistSet idxVreg ((basePtr, fieldPos) :: prev) tbl.fieldByIdx
          fieldProved := if isNn then listInsert key tbl.fieldProved else tbl.fieldProved }

/-! ### 3.1 Helper Lemmas for `promoteArrs` and `promoteFields` -/

theorem listHas_promoteArrs_iff (vreg : Int) (arrs : List Int) (pm : List (Int × Int))
    (a i : Int) :
    listHas (a, i) (promoteArrs vreg arrs pm) = true ↔
      (i = vreg ∧ listHas a arrs = true) ∨ listHas (a, i) pm = true := by
  induction arrs generalizing pm with
  | nil =>
    simp [promoteArrs, listHas]
  | cons x xs ih =>
    simp only [promoteArrs]
    rw [ih (listInsert (x, vreg) pm)]
    rw [listHas_insert_iff (a, i) (x, vreg) pm]
    simp only [listHas]
    constructor
    · intro h
      rcases h with ⟨hi, hxs⟩ | hpair | hpm
      · left
        refine ⟨hi, ?_⟩
        by_cases hax : a = x <;> simp [hax, hxs]
      · cases hpair
        left
        exact ⟨rfl, by simp⟩
      · exact Or.inr hpm
    · intro h
      rcases h with ⟨hi, hax⟩ | hpm
      · by_cases heq : a = x
        · subst heq
          subst hi
          exact Or.inr (Or.inl rfl)
        · simp only [heq, ↓reduceIte] at hax
          exact Or.inl ⟨hi, hax⟩
      · exact Or.inr (Or.inr hpm)

theorem listHas_promoteFields_iff (vreg : Int) (flds : List (Int × Int))
    (fm : List (Int × Int × Int)) (bp fp i : Int) :
    listHas (bp, fp, i) (promoteFields vreg flds fm) = true ↔
      (i = vreg ∧ listHas (bp, fp) flds = true) ∨ listHas (bp, fp, i) fm = true := by
  induction flds generalizing fm with
  | nil =>
    simp [promoteFields, listHas]
  | cons hd xs ih =>
    rcases hd with ⟨b0, f0⟩
    simp only [promoteFields]
    rw [ih (listInsert (b0, f0, vreg) fm)]
    rw [listHas_insert_iff (bp, fp, i) (b0, f0, vreg) fm]
    simp only [listHas]
    constructor
    · intro h
      rcases h with ⟨hi, hxs⟩ | htrp | hfm
      · left
        refine ⟨hi, ?_⟩
        by_cases hbf : (bp, fp) = (b0, f0) <;> simp [hbf, hxs]
      · cases htrp
        left
        exact ⟨rfl, by simp⟩
      · exact Or.inr hfm
    · intro h
      rcases h with ⟨hi, hbf⟩ | hfm
      · by_cases heq : (bp, fp) = (b0, f0)
        · cases heq
          subst hi
          exact Or.inr (Or.inl rfl)
        · simp only [heq, ↓reduceIte] at hbf
          exact Or.inl ⟨hi, hbf⟩
      · exact Or.inr (Or.inr hfm)

/-! ### 3.2 Reverse-Index Coherence & Exact Promotion Invariant (`BceTableWf`) -/

/-- Structural well-formedness invariant for `BceFactTable`:
    1. Reverse index `lenByIdx` exactly mirrors `lenLt`.
    2. Reverse index `fieldByIdx` exactly mirrors `fieldLenLt`.
    3. `proved` holds iff the index is proven non-negative and `lenLt` holds.
    4. `fieldProved` holds iff the index is proven non-negative and `fieldLenLt` holds.
    5. All stored entries have non-negative vreg/field coordinates. -/
structure BceTableWf (tbl : BceFactTable) : Prop where
  lenLt_nonneg :
    ∀ a i, listHas (a, i) tbl.lenLt = true → a ≥ 0 ∧ i ≥ 0
  fieldLenLt_nonneg :
    ∀ bp fp i, listHas (bp, fp, i) tbl.fieldLenLt = true → bp ≥ 0 ∧ fp ≥ 0 ∧ i ≥ 0
  lenByIdx_coh :
    ∀ a i, listHas (a, i) tbl.lenLt = true ↔
      (match alistGet i tbl.lenByIdx with | none => false | some xs => listHas a xs) = true
  fieldByIdx_coh :
    ∀ bp fp i, listHas (bp, fp, i) tbl.fieldLenLt = true ↔
      (match alistGet i tbl.fieldByIdx with | none => false | some fs => listHas (bp, fp) fs) = true
  proved_iff :
    ∀ a i, listHas (a, i) tbl.proved = true ↔
      bceIsNonneg tbl i = true ∧ listHas (a, i) tbl.lenLt = true
  fieldProved_iff :
    ∀ bp fp i, listHas (bp, fp, i) tbl.fieldProved = true ↔
      bceIsNonneg tbl i = true ∧ listHas (bp, fp, i) tbl.fieldLenLt = true

theorem BceTableWf_empty : BceTableWf BceFactTable.empty := by
  refine
    { lenLt_nonneg := by intro a i h; simp [BceFactTable.empty, listHas] at h
      fieldLenLt_nonneg := by intro bp fp i h; simp [BceFactTable.empty, listHas] at h
      lenByIdx_coh := by intro a i; simp [BceFactTable.empty, listHas, alistGet]
      fieldByIdx_coh := by intro bp fp i; simp [BceFactTable.empty, listHas, alistGet]
      proved_iff := by intro a i; simp [BceFactTable.empty, listHas]
      fieldProved_iff := by intro bp fp i; simp [BceFactTable.empty, listHas] }

/-- `bceIsNonneg` characterization after updating `lo` at `vreg`. -/
theorem bceIsNonneg_after_lo (tbl : BceFactTable) (vreg lo q : Int) (hv : vreg ≥ 0) :
    let newLo := match alistGet vreg tbl.lo with
      | none => lo
      | some prev => if prev > lo then prev else lo
    let tbl' := { tbl with lo := alistSet vreg newLo tbl.lo }
    bceIsNonneg tbl' q = true ↔
      (q = vreg ∧ newLo ≥ 0) ∨ (q ≠ vreg ∧ bceIsNonneg tbl q = true) := by
  intro newLo tbl'
  by_cases hq : q = vreg
  · subst hq
    have hnn : decide (q ≥ 0) = true := decide_eq_true hv
    simp [tbl', bceIsNonneg, hnn, alistGet_set_self]
  · simp [tbl', bceIsNonneg, alistGet_set_ne q vreg newLo tbl.lo hq, hq]

/-- If `vreg` was already non-negative in `tbl`, tightening its lower bound keeps `newLo ≥ 0`. -/
theorem bce_newLo_nonneg_of_prev (tbl : BceFactTable) (vreg lo : Int)
    (hprev : bceIsNonneg tbl vreg = true) :
    (match alistGet vreg tbl.lo with
      | none => lo
      | some prev => if prev > lo then prev else lo) ≥ 0 := by
  unfold bceIsNonneg at hprev
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hprev
  cases hget : alistGet vreg tbl.lo with
  | none => rw [hget] at hprev; simp at hprev
  | some prev =>
    rw [hget] at hprev
    simp only [decide_eq_true_eq] at hprev
    by_cases hgt : prev > lo
    · simp [hgt]; omega
    · simp [hgt]; omega

/-- `bceRecordLoBound` preserves `BceTableWf`! -/
theorem bceRecordLoBound_wf (tbl : BceFactTable) (vreg lo : Int) (hwf : BceTableWf tbl) :
    BceTableWf (bceRecordLoBound tbl vreg lo) := by
  unfold bceRecordLoBound
  by_cases hv : vreg < 0
  · simp [hv, hwf]
  · have hv0 : vreg ≥ 0 := by omega
    simp only [hv, ↓reduceIte]
    by_cases hneg : (match alistGet vreg tbl.lo with
      | none => lo
      | some prev => if prev > lo then prev else lo) < 0
    · simp only [hneg, ↓reduceIte]
      have hnotprev : bceIsNonneg tbl vreg = false := by
        cases hnn : bceIsNonneg tbl vreg
        · rfl
        · exfalso
          have hge := bce_newLo_nonneg_of_prev tbl vreg lo hnn
          omega
      refine
        { lenLt_nonneg := hwf.lenLt_nonneg
          fieldLenLt_nonneg := hwf.fieldLenLt_nonneg
          lenByIdx_coh := hwf.lenByIdx_coh
          fieldByIdx_coh := hwf.fieldByIdx_coh
          proved_iff := ?_
          fieldProved_iff := ?_ }
      · intro a i
        rw [hwf.proved_iff a i]
        have hbn := bceIsNonneg_after_lo tbl vreg lo i hv0
        dsimp only at hbn
        rw [hbn]
        constructor
        · rintro ⟨hnn, hlt⟩
          refine ⟨Or.inr ⟨?_, hnn⟩, hlt⟩
          intro hi
          subst hi
          rw [hnotprev] at hnn
          cases hnn
        · rintro ⟨⟨hi, hge⟩ | ⟨_, hnn⟩, hlt⟩
          · omega
          · exact ⟨hnn, hlt⟩
      · intro bp fp i
        rw [hwf.fieldProved_iff bp fp i]
        have hbn := bceIsNonneg_after_lo tbl vreg lo i hv0
        dsimp only at hbn
        rw [hbn]
        constructor
        · rintro ⟨hnn, hlt⟩
          refine ⟨Or.inr ⟨?_, hnn⟩, hlt⟩
          intro hi
          subst hi
          rw [hnotprev] at hnn
          cases hnn
        · rintro ⟨⟨hi, hge⟩ | ⟨_, hnn⟩, hlt⟩
          · omega
          · exact ⟨hnn, hlt⟩
    · have hge0 : (match alistGet vreg tbl.lo with
        | none => lo
        | some prev => if prev > lo then prev else lo) ≥ 0 := by omega
      simp only [hneg, ↓reduceIte]
      refine
        { lenLt_nonneg := hwf.lenLt_nonneg
          fieldLenLt_nonneg := hwf.fieldLenLt_nonneg
          lenByIdx_coh := hwf.lenByIdx_coh
          fieldByIdx_coh := hwf.fieldByIdx_coh
          proved_iff := ?_
          fieldProved_iff := ?_ }
      · intro a i
        rw [listHas_promoteArrs_iff]
        rw [hwf.proved_iff a i]
        have hbn := bceIsNonneg_after_lo tbl vreg lo i hv0
        have hbn' : bceIsNonneg
            { tbl with
              lo := alistSet vreg (match alistGet vreg tbl.lo with
                | none => lo
                | some prev => if prev > lo then prev else lo) tbl.lo
              proved := promoteArrs vreg (match alistGet vreg tbl.lenByIdx with | none => [] | some xs => xs) tbl.proved
              fieldProved := promoteFields vreg (match alistGet vreg tbl.fieldByIdx with | none => [] | some fs => fs) tbl.fieldProved }
            i = true ↔ (i = vreg ∧ (match alistGet vreg tbl.lo with | none => lo | some prev => if prev > lo then prev else lo) ≥ 0) ∨ (i ≠ vreg ∧ bceIsNonneg tbl i = true) := hbn
        rw [hbn']
        constructor
        · rintro (⟨hi, hxs⟩ | ⟨hnn, hlt⟩)
          · subst hi
            refine ⟨Or.inl ⟨rfl, hge0⟩, (hwf.lenByIdx_coh a i).2 ?_⟩
            cases hget : alistGet i tbl.lenByIdx with
            | none => rw [hget] at hxs; simp [listHas] at hxs
            | some xs => rw [hget] at hxs; exact hxs
          · by_cases hi : i = vreg
            · subst hi; exact ⟨Or.inl ⟨rfl, hge0⟩, hlt⟩
            · exact ⟨Or.inr ⟨hi, hnn⟩, hlt⟩
        · rintro ⟨⟨hi, _⟩ | ⟨_, hnn⟩, hlt⟩
          · subst hi
            left
            refine ⟨rfl, ?_⟩
            have hcoh := (hwf.lenByIdx_coh a i).1 hlt
            cases hget : alistGet i tbl.lenByIdx with
            | none => rw [hget] at hcoh; simp at hcoh
            | some xs => rw [hget] at hcoh; exact hcoh
          · exact Or.inr ⟨hnn, hlt⟩
      · intro bp fp i
        rw [listHas_promoteFields_iff]
        rw [hwf.fieldProved_iff bp fp i]
        have hbn := bceIsNonneg_after_lo tbl vreg lo i hv0
        have hbn' : bceIsNonneg
            { tbl with
              lo := alistSet vreg (match alistGet vreg tbl.lo with
                | none => lo
                | some prev => if prev > lo then prev else lo) tbl.lo
              proved := promoteArrs vreg (match alistGet vreg tbl.lenByIdx with | none => [] | some xs => xs) tbl.proved
              fieldProved := promoteFields vreg (match alistGet vreg tbl.fieldByIdx with | none => [] | some fs => fs) tbl.fieldProved }
            i = true ↔ (i = vreg ∧ (match alistGet vreg tbl.lo with | none => lo | some prev => if prev > lo then prev else lo) ≥ 0) ∨ (i ≠ vreg ∧ bceIsNonneg tbl i = true) := hbn
        rw [hbn']
        constructor
        · rintro (⟨hi, hfs⟩ | ⟨hnn, hlt⟩)
          · subst hi
            refine ⟨Or.inl ⟨rfl, hge0⟩, (hwf.fieldByIdx_coh bp fp i).2 ?_⟩
            cases hget : alistGet i tbl.fieldByIdx with
            | none => rw [hget] at hfs; simp [listHas] at hfs
            | some fs => rw [hget] at hfs; exact hfs
          · by_cases hi : i = vreg
            · subst hi; exact ⟨Or.inl ⟨rfl, hge0⟩, hlt⟩
            · exact ⟨Or.inr ⟨hi, hnn⟩, hlt⟩
        · rintro ⟨⟨hi, _⟩ | ⟨_, hnn⟩, hlt⟩
          · subst hi
            left
            refine ⟨rfl, ?_⟩
            have hcoh := (hwf.fieldByIdx_coh bp fp i).1 hlt
            cases hget : alistGet i tbl.fieldByIdx with
            | none => rw [hget] at hcoh; simp at hcoh
            | some fs => rw [hget] at hcoh; exact hcoh
          · exact Or.inr ⟨hnn, hlt⟩

/-- `bceRecordLenLt` preserves `BceTableWf`! -/
theorem bceRecordLenLt_wf (tbl : BceFactTable) (arrPtr idxVreg : Int) (hwf : BceTableWf tbl) :
    BceTableWf (bceRecordLenLt tbl arrPtr idxVreg) := by
  unfold bceRecordLenLt
  by_cases hneg : arrPtr < 0 ∨ idxVreg < 0
  · simp [hneg, hwf]
  · simp only [hneg, ↓reduceIte]
    have hnn_args : arrPtr ≥ 0 ∧ idxVreg ≥ 0 := by
      exact ⟨Int.not_lt.mp (fun h => hneg (Or.inl h)), Int.not_lt.mp (fun h => hneg (Or.inr h))⟩
    cases hhas : listHas (arrPtr, idxVreg) tbl.lenLt
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine
        { lenLt_nonneg := ?_
          fieldLenLt_nonneg := hwf.fieldLenLt_nonneg
          lenByIdx_coh := ?_
          fieldByIdx_coh := hwf.fieldByIdx_coh
          proved_iff := ?_
          fieldProved_iff := hwf.fieldProved_iff }
      · intro a i h
        rw [listHas_insert_iff] at h
        rcases h with heq | hold
        · cases heq; exact hnn_args
        · exact hwf.lenLt_nonneg a i hold
      · intro a i
        rw [listHas_insert_iff]
        by_cases hi : i = idxVreg
        · subst hi
          rw [alistGet_set_self]
          simp only [listHas]
          by_cases ha : a = arrPtr
          · subst ha; simp
          · simp only [ha, ↓reduceIte]
            have hpair_ne : (a, i) ≠ (arrPtr, i) := by
              intro h; cases h; exact ha rfl
            constructor
            · rintro (heq | hold)
              · exact absurd heq hpair_ne
              · have hcoh := (hwf.lenByIdx_coh a i).1 hold
                cases hget : alistGet i tbl.lenByIdx with
                | none => rw [hget] at hcoh; simp at hcoh
                | some xs => rw [hget] at hcoh; exact hcoh
            · intro hmem
              right
              apply (hwf.lenByIdx_coh a i).2
              cases hget : alistGet i tbl.lenByIdx with
              | none => rw [hget] at hmem; simp [listHas] at hmem
              | some xs => rw [hget] at hmem; exact hmem
        · rw [alistGet_set_ne i idxVreg _ tbl.lenByIdx hi]
          have hpair_ne : (a, i) ≠ (arrPtr, idxVreg) := by
            intro h; cases h; exact hi rfl
          constructor
          · rintro (heq | hold)
            · exact absurd heq hpair_ne
            · exact (hwf.lenByIdx_coh a i).1 hold
          · intro hmem
            exact Or.inr ((hwf.lenByIdx_coh a i).2 hmem)
      · intro a i
        rw [listHas_insert_iff]
        cases hnn : bceIsNonneg tbl idxVreg
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hbn : bceIsNonneg
              { tbl with
                lenLt := listInsert (arrPtr, idxVreg) tbl.lenLt
                lenByIdx := alistSet idxVreg (arrPtr :: match alistGet idxVreg tbl.lenByIdx with | none => [] | some xs => xs) tbl.lenByIdx }
              i = bceIsNonneg tbl i := rfl
          rw [hbn, hwf.proved_iff a i]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
          · rintro ⟨h1, heq | h2⟩
            · cases heq; rw [hnn] at h1; cases h1
            · exact ⟨h1, h2⟩
        · simp only [↓reduceIte]
          have hbn : bceIsNonneg
              { tbl with
                lenLt := listInsert (arrPtr, idxVreg) tbl.lenLt
                lenByIdx := alistSet idxVreg (arrPtr :: match alistGet idxVreg tbl.lenByIdx with | none => [] | some xs => xs) tbl.lenByIdx
                proved := listInsert (arrPtr, idxVreg) tbl.proved }
              i = bceIsNonneg tbl i := rfl
          rw [hbn, listHas_insert_iff, hwf.proved_iff a i]
          constructor
          · rintro (heq | ⟨h1, h2⟩)
            · cases heq; exact ⟨hnn, Or.inl rfl⟩
            · exact ⟨h1, Or.inr h2⟩
          · rintro ⟨h1, heq | h2⟩
            · exact Or.inl heq
            · exact Or.inr ⟨h1, h2⟩
    · simp only [↓reduceIte]
      by_cases hprom : bceIsNonneg tbl idxVreg && !listHas (arrPtr, idxVreg) tbl.proved
      · simp only [hprom, ↓reduceIte]
        have hnn : bceIsNonneg tbl idxVreg = true := by simp only [Bool.and_eq_true] at hprom; exact hprom.1
        refine
          { lenLt_nonneg := hwf.lenLt_nonneg
            fieldLenLt_nonneg := hwf.fieldLenLt_nonneg
            lenByIdx_coh := hwf.lenByIdx_coh
            fieldByIdx_coh := hwf.fieldByIdx_coh
            proved_iff := ?_
            fieldProved_iff := hwf.fieldProved_iff }
        intro a i
        have hbn : bceIsNonneg { tbl with proved := listInsert (arrPtr, idxVreg) tbl.proved } i =
            bceIsNonneg tbl i := rfl
        rw [hbn, listHas_insert_iff, hwf.proved_iff a i]
        constructor
        · rintro (heq | h)
          · cases heq; exact ⟨hnn, hhas⟩
          · exact h
        · intro h; exact Or.inr h
      · simp [hprom, hwf]

/-- `bceRecordFieldLenLt` preserves `BceTableWf`! -/
theorem bceRecordFieldLenLt_wf (tbl : BceFactTable) (bp fp idxVreg : Int)
    (hwf : BceTableWf tbl) :
    BceTableWf (bceRecordFieldLenLt tbl bp fp idxVreg) := by
  unfold bceRecordFieldLenLt
  by_cases hneg : bp < 0 ∨ fp < 0 ∨ idxVreg < 0
  · simp [hneg, hwf]
  · simp only [hneg, ↓reduceIte]
    have hnn_args : bp ≥ 0 ∧ fp ≥ 0 ∧ idxVreg ≥ 0 := by
      exact ⟨Int.not_lt.mp (fun h => hneg (Or.inl h)),
             Int.not_lt.mp (fun h => hneg (Or.inr (Or.inl h))),
             Int.not_lt.mp (fun h => hneg (Or.inr (Or.inr h)))⟩
    cases hhas : listHas (bp, fp, idxVreg) tbl.fieldLenLt
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine
        { lenLt_nonneg := hwf.lenLt_nonneg
          fieldLenLt_nonneg := ?_
          lenByIdx_coh := hwf.lenByIdx_coh
          fieldByIdx_coh := ?_
          proved_iff := hwf.proved_iff
          fieldProved_iff := ?_ }
      · intro b f i h
        rw [listHas_insert_iff] at h
        rcases h with heq | hold
        · cases heq; exact hnn_args
        · exact hwf.fieldLenLt_nonneg b f i hold
      · intro b f i
        rw [listHas_insert_iff]
        by_cases hi : i = idxVreg
        · subst hi
          rw [alistGet_set_self]
          simp only [listHas]
          by_cases hbf : (b, f) = (bp, fp)
          · cases hbf; simp
          · simp only [hbf, ↓reduceIte]
            have htrp_ne : (b, f, i) ≠ (bp, fp, i) := by
              intro h; cases h; exact hbf rfl
            constructor
            · rintro (heq | hold)
              · exact absurd heq htrp_ne
              · have hcoh := (hwf.fieldByIdx_coh b f i).1 hold
                cases hget : alistGet i tbl.fieldByIdx with
                | none => rw [hget] at hcoh; simp at hcoh
                | some fs => rw [hget] at hcoh; exact hcoh
            · intro hmem
              right
              apply (hwf.fieldByIdx_coh b f i).2
              cases hget : alistGet i tbl.fieldByIdx with
              | none => rw [hget] at hmem; simp [listHas] at hmem
              | some fs => rw [hget] at hmem; exact hmem
        · rw [alistGet_set_ne i idxVreg _ tbl.fieldByIdx hi]
          have htrp_ne : (b, f, i) ≠ (bp, fp, idxVreg) := by
            intro h; cases h; exact hi rfl
          constructor
          · rintro (heq | hold)
            · exact absurd heq htrp_ne
            · exact (hwf.fieldByIdx_coh b f i).1 hold
          · intro hmem
            exact Or.inr ((hwf.fieldByIdx_coh b f i).2 hmem)
      · intro b f i
        rw [listHas_insert_iff]
        cases hnn : bceIsNonneg tbl idxVreg
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hbn : bceIsNonneg
              { tbl with
                fieldLenLt := listInsert (bp, fp, idxVreg) tbl.fieldLenLt
                fieldByIdx := alistSet idxVreg ((bp, fp) :: match alistGet idxVreg tbl.fieldByIdx with | none => [] | some fs => fs) tbl.fieldByIdx }
              i = bceIsNonneg tbl i := rfl
          rw [hbn, hwf.fieldProved_iff b f i]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
          · rintro ⟨h1, heq | h2⟩
            · cases heq; rw [hnn] at h1; cases h1
            · exact ⟨h1, h2⟩
        · simp only [↓reduceIte]
          have hbn : bceIsNonneg
              { tbl with
                fieldLenLt := listInsert (bp, fp, idxVreg) tbl.fieldLenLt
                fieldByIdx := alistSet idxVreg ((bp, fp) :: match alistGet idxVreg tbl.fieldByIdx with | none => [] | some fs => fs) tbl.fieldByIdx
                fieldProved := listInsert (bp, fp, idxVreg) tbl.fieldProved }
              i = bceIsNonneg tbl i := rfl
          rw [hbn, listHas_insert_iff, hwf.fieldProved_iff b f i]
          constructor
          · rintro (heq | ⟨h1, h2⟩)
            · cases heq; exact ⟨hnn, Or.inl rfl⟩
            · exact ⟨h1, Or.inr h2⟩
          · rintro ⟨h1, heq | h2⟩
            · exact Or.inl heq
            · exact Or.inr ⟨h1, h2⟩
    · simp only [↓reduceIte]
      by_cases hprom : bceIsNonneg tbl idxVreg && !listHas (bp, fp, idxVreg) tbl.fieldProved
      · simp only [hprom, ↓reduceIte]
        have hnn : bceIsNonneg tbl idxVreg = true := by simp only [Bool.and_eq_true] at hprom; exact hprom.1
        refine
          { lenLt_nonneg := hwf.lenLt_nonneg
            fieldLenLt_nonneg := hwf.fieldLenLt_nonneg
            lenByIdx_coh := hwf.lenByIdx_coh
            fieldByIdx_coh := hwf.fieldByIdx_coh
            proved_iff := hwf.proved_iff
            fieldProved_iff := ?_ }
        intro b f i
        have hbn : bceIsNonneg { tbl with fieldProved := listInsert (bp, fp, idxVreg) tbl.fieldProved } i =
            bceIsNonneg tbl i := rfl
        rw [hbn, listHas_insert_iff, hwf.fieldProved_iff b f i]
        constructor
        · rintro (heq | h)
          · cases heq; exact ⟨hnn, hhas⟩
          · exact h
        · intro h; exact Or.inr h
      · simp [hprom, hwf]

/-! ### 3.3 Bidirectional (Order-Independent) Promotion Theorems -/

/-- Recording `vreg >= lo` with `vreg >= 0` and `lo >= 0` makes `bceIsNonneg` true for `vreg`. -/
theorem bceIsNonneg_recordLoBound_self (tbl : BceFactTable) (vreg lo : Int)
    (hv : vreg ≥ 0) (hlo : lo ≥ 0) :
    bceIsNonneg (bceRecordLoBound tbl vreg lo) vreg = true := by
  unfold bceRecordLoBound
  have hnotneg : ¬ (vreg < 0) := by omega
  simp only [hnotneg, ↓reduceIte]
  have hnewGe : (match alistGet vreg tbl.lo with
      | none => lo
      | some prev => if prev > lo then prev else lo) ≥ 0 := by
    cases hget : alistGet vreg tbl.lo with
    | none => omega
    | some prev =>
      by_cases hgt : prev > lo <;> simp [hgt] <;> omega
  have hnotnew : ¬ ((match alistGet vreg tbl.lo with
      | none => lo
      | some prev => if prev > lo then prev else lo) < 0) := by omega
  simp only [hnotnew, ↓reduceIte, bceIsNonneg, alistGet_set_self,
             Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hv, hnewGe⟩

/-- `bceRecordLenLt` preserves `bceIsNonneg` for every vreg. -/
theorem bceIsNonneg_recordLenLt (tbl : BceFactTable) (arr idx q : Int) :
    bceIsNonneg (bceRecordLenLt tbl arr idx) q = bceIsNonneg tbl q := by
  unfold bceRecordLenLt
  by_cases hcond : arr < 0 ∨ idx < 0
  · simp [hcond]
  · simp only [hcond, ↓reduceIte]
    cases listHas (arr, idx) tbl.lenLt
    · rfl
    · simp only [↓reduceIte]
      by_cases hp : bceIsNonneg tbl idx && !listHas (arr, idx) tbl.proved <;> simp only [hp, ↓reduceIte] <;> rfl

/-- `bceRecordLenLt` establishes `listHas (arr, idx) lenLt = true` for non-negative args. -/
theorem lenLt_recordLenLt_self (tbl : BceFactTable) (arr idx : Int)
    (ha : arr ≥ 0) (hi : idx ≥ 0) :
    listHas (arr, idx) (bceRecordLenLt tbl arr idx).lenLt = true := by
  unfold bceRecordLenLt
  have hcond : ¬ (arr < 0 ∨ idx < 0) := by
    rintro (h | h)
    · exact Int.not_lt.mpr ha h
    · exact Int.not_lt.mpr hi h
  simp only [hcond, ↓reduceIte]
  cases h : listHas (arr, idx) tbl.lenLt
  · simp [listHas_insert_self]
  · simp only [↓reduceIte]
    by_cases hp : bceIsNonneg tbl idx && !listHas (arr, idx) tbl.proved <;> simp [hp, h]

/-- `bceRecordFieldLenLt` establishes `listHas (bp, fp, idx) fieldLenLt = true` for non-negative args. -/
theorem fieldLenLt_recordFieldLenLt_self (tbl : BceFactTable) (bp fp idx : Int)
    (hb : bp ≥ 0) (hf : fp ≥ 0) (hi : idx ≥ 0) :
    listHas (bp, fp, idx) (bceRecordFieldLenLt tbl bp fp idx).fieldLenLt = true := by
  unfold bceRecordFieldLenLt
  have hcond : ¬ (bp < 0 ∨ fp < 0 ∨ idx < 0) := by
    rintro (h | h | h)
    · exact Int.not_lt.mpr hb h
    · exact Int.not_lt.mpr hf h
    · exact Int.not_lt.mpr hi h
  simp only [hcond, ↓reduceIte]
  cases h : listHas (bp, fp, idx) tbl.fieldLenLt
  · simp [listHas_insert_self]
  · simp only [↓reduceIte]
    by_cases hp : bceIsNonneg tbl idx && !listHas (bp, fp, idx) tbl.fieldProved <;> simp [hp, h]

/-- Promotion order 1: recording `idx >= lo >= 0` FIRST, then `idx < arr.len`
    immediately promotes `(arr, idx)` into `proved`. -/
theorem bce_promote_lo_then_lenLt (tbl : BceFactTable) (arr idx lo : Int)
    (hwf : BceTableWf tbl) (ha : arr ≥ 0) (hi : idx ≥ 0) (hlo : lo ≥ 0) :
    bceFactsIsProved (bceRecordLenLt (bceRecordLoBound tbl idx lo) arr idx) arr idx = true := by
  have hwf1 := bceRecordLoBound_wf tbl idx lo hwf
  have hwf2 := bceRecordLenLt_wf (bceRecordLoBound tbl idx lo) arr idx hwf1
  have hnn2 : bceIsNonneg (bceRecordLenLt (bceRecordLoBound tbl idx lo) arr idx) idx = true := by
    rw [bceIsNonneg_recordLenLt]
    exact bceIsNonneg_recordLoBound_self tbl idx lo hi hlo
  have hlt2 := lenLt_recordLenLt_self (bceRecordLoBound tbl idx lo) arr idx ha hi
  unfold bceFactsIsProved
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨ha, hi⟩, (hwf2.proved_iff arr idx).2 ⟨hnn2, hlt2⟩⟩

/-- Promotion order 2: recording `idx < arr.len` FIRST, then `idx >= lo >= 0`
    promotes `(arr, idx)` into `proved` via the `lenByIdx` reverse index! -/
theorem bce_promote_lenLt_then_lo (tbl : BceFactTable) (arr idx lo : Int)
    (hwf : BceTableWf tbl) (ha : arr ≥ 0) (hi : idx ≥ 0) (hlo : lo ≥ 0) :
    bceFactsIsProved (bceRecordLoBound (bceRecordLenLt tbl arr idx) idx lo) arr idx = true := by
  have hwf1 := bceRecordLenLt_wf tbl arr idx hwf
  have hwf2 := bceRecordLoBound_wf (bceRecordLenLt tbl arr idx) idx lo hwf1
  have hlt1 := lenLt_recordLenLt_self tbl arr idx ha hi
  have hlt2 : listHas (arr, idx) (bceRecordLoBound (bceRecordLenLt tbl arr idx) idx lo).lenLt = true := by
    unfold bceRecordLoBound
    have hnotneg : ¬ (idx < 0) := by omega
    simp only [hnotneg, ↓reduceIte]
    by_cases hneg : (match alistGet idx (bceRecordLenLt tbl arr idx).lo with
        | none => lo
        | some prev => if prev > lo then prev else lo) < 0 <;> simp [hneg, hlt1]
  have hnn2 := bceIsNonneg_recordLoBound_self (bceRecordLenLt tbl arr idx) idx lo hi hlo
  unfold bceFactsIsProved
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨ha, hi⟩, (hwf2.proved_iff arr idx).2 ⟨hnn2, hlt2⟩⟩

/-- Boxed-field promotion order 2: recording `idx < base.field.len` FIRST, then
    `idx >= lo >= 0` promotes `(base, field, idx)` into `fieldProved` via `fieldByIdx`. -/
theorem bce_promote_fieldLenLt_then_lo (tbl : BceFactTable) (bp fp idx lo : Int)
    (hwf : BceTableWf tbl) (hb : bp ≥ 0) (hf : fp ≥ 0) (hi : idx ≥ 0) (hlo : lo ≥ 0) :
    bceFactsIsFieldProved
      (bceRecordLoBound (bceRecordFieldLenLt tbl bp fp idx) idx lo) bp fp idx = true := by
  have hwf1 := bceRecordFieldLenLt_wf tbl bp fp idx hwf
  have hwf2 := bceRecordLoBound_wf (bceRecordFieldLenLt tbl bp fp idx) idx lo hwf1
  have hlt1 := fieldLenLt_recordFieldLenLt_self tbl bp fp idx hb hf hi
  have hlt2 : listHas (bp, fp, idx)
      (bceRecordLoBound (bceRecordFieldLenLt tbl bp fp idx) idx lo).fieldLenLt = true := by
    unfold bceRecordLoBound
    have hnotneg : ¬ (idx < 0) := by omega
    simp only [hnotneg, ↓reduceIte]
    by_cases hneg : (match alistGet idx (bceRecordFieldLenLt tbl bp fp idx).lo with
        | none => lo
        | some prev => if prev > lo then prev else lo) < 0 <;> simp [hneg, hlt1]
  have hnn2 := bceIsNonneg_recordLoBound_self (bceRecordFieldLenLt tbl bp fp idx) idx lo hi hlo
  unfold bceFactsIsFieldProved
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hb, hf⟩, hi⟩, (hwf2.fieldProved_iff bp fp idx).2 ⟨hnn2, hlt2⟩⟩

/-! ## 4. Runtime Semantic Soundness of `GuardFactTable` & `BceFactTable` -/

/-- Concrete runtime valuation at a program point for semantic soundness proofs. -/
structure RuntimeState where
  vregVal : Int → Int
  arrLen : Int → Int
  fieldArrLen : Int → Int → Int
  arrLen_nonneg : ∀ p, arrLen p ≥ 0
  fieldArrLen_nonneg : ∀ bp fp, fieldArrLen bp fp ≥ 0
  sigVal : Sig → Int
  collLen : Sig → Int
  collBlen : Sig → Int
  mapMem : Sig → Sig → Bool

/-- Semantic soundness of `GuardFactTable` relative to runtime state `rt`. -/
structure GuardTableSound (rt : RuntimeState) (tbl : GuardFactTable) : Prop where
  aff_sound :
    ∀ sig af, alistGet sig tbl.aff = some af →
      rt.sigVal sig = rt.sigVal af.base + af.off
  lenOf_sound :
    ∀ sig lf, alistGet sig tbl.lenOf = some lf →
      rt.sigVal sig = (if lf.isByte then rt.collBlen lf.coll else rt.collLen lf.coll) + lf.off
  lo_sound :
    ∀ sig lv, alistGet sig tbl.lo = some lv → rt.sigVal sig ≥ lv
  ge0_sound :
    ∀ sig, listHas sig tbl.ge0 = true → rt.sigVal sig ≥ 0
  hi_sound :
    ∀ sig hv, alistGet sig tbl.hi = some hv → rt.sigVal sig ≤ hv
  minLen_sound :
    ∀ c k, alistGet c tbl.minLen = some k → rt.collLen c ≥ k
  minBlen_sound :
    ∀ c k, alistGet c tbl.minBlen = some k → rt.collBlen c ≥ k
  ltMargin_sound :
    ∀ c b m, alistGet (c, b) tbl.ltMargin = some m → rt.sigVal b + m < rt.collLen c
  bltMargin_sound :
    ∀ c b m, alistGet (c, b) tbl.bltMargin = some m → rt.sigVal b + m < rt.collBlen c
  lenEq_sound :
    ∀ a b, alistGet a tbl.lenEq = some b → rt.collLen a = rt.collLen b
  blenEq_sound :
    ∀ a b, alistGet a tbl.blenEq = some b → rt.collBlen a = rt.collBlen b
  mapContains_sound :
    ∀ ms ks, listHas (ms, ks) tbl.mapContains = true → rt.mapMem ms ks = true

theorem GuardTableSound_empty (rt : RuntimeState) :
    GuardTableSound rt GuardFactTable.empty := by
  refine
    { aff_sound := by intro _ _ h; simp [GuardFactTable.empty, alistGet] at h
      lenOf_sound := by intro _ _ h; simp [GuardFactTable.empty, alistGet] at h
      lo_sound := by intro _ _ h; simp [GuardFactTable.empty, alistGet] at h
      ge0_sound := by intro _ h; simp [GuardFactTable.empty, listHas] at h
      hi_sound := by intro _ _ h; simp [GuardFactTable.empty, alistGet] at h
      minLen_sound := by intro _ _ h; simp [GuardFactTable.empty, alistGet] at h
      minBlen_sound := by intro _ _ h; simp [GuardFactTable.empty, alistGet] at h
      ltMargin_sound := by intro _ _ _ h; simp [GuardFactTable.empty, alistGet] at h
      bltMargin_sound := by intro _ _ _ h; simp [GuardFactTable.empty, alistGet] at h
      lenEq_sound := by intro _ _ h; simp [GuardFactTable.empty, alistGet] at h
      blenEq_sound := by intro _ _ h; simp [GuardFactTable.empty, alistGet] at h
      mapContains_sound := by intro _ _ h; simp [GuardFactTable.empty, listHas] at h }

/-- Recording a valid lower bound preserves `GuardTableSound`. -/
theorem gftRecordLo_sound (rt : RuntimeState) (tbl : GuardFactTable) (sig : Sig) (lo : Int)
    (hs : GuardTableSound rt tbl) (hfact : rt.sigVal sig ≥ lo) :
    GuardTableSound rt (gftRecordLo tbl sig lo) := by
  unfold gftRecordLo
  by_cases hempty : sig = ""
  · simp [hempty, hs]
  · simp only [hempty, ↓reduceIte]
    refine
      { aff_sound := hs.aff_sound
        lenOf_sound := hs.lenOf_sound
        lo_sound := ?_
        ge0_sound := ?_
        hi_sound := hs.hi_sound
        minLen_sound := hs.minLen_sound
        minBlen_sound := hs.minBlen_sound
        ltMargin_sound := hs.ltMargin_sound
        bltMargin_sound := hs.bltMargin_sound
        lenEq_sound := hs.lenEq_sound
        blenEq_sound := hs.blenEq_sound
        mapContains_sound := hs.mapContains_sound }
    · intro q lv hq
      cases hget : alistGet sig tbl.lo with
      | none =>
        rw [hget] at hq
        by_cases hqs : q = sig
        · subst hqs
          rw [alistGet_set_self] at hq
          cases hq; exact hfact
        · rw [alistGet_set_ne q sig lo tbl.lo hqs] at hq
          exact hs.lo_sound q lv hq
      | some prev =>
        rw [hget] at hq
        by_cases hgt : lo > prev
        · simp only [hgt, ↓reduceIte] at hq
          by_cases hqs : q = sig
          · subst hqs
            rw [alistGet_set_self] at hq
            cases hq; exact hfact
          · rw [alistGet_set_ne q sig lo tbl.lo hqs] at hq
            exact hs.lo_sound q lv hq
        · simp only [hgt, ↓reduceIte] at hq
          exact hs.lo_sound q lv hq
    · intro q hq
      by_cases hnn : lo ≥ 0
      · simp only [hnn, ↓reduceIte] at hq
        rw [listHas_insert_iff] at hq
        rcases hq with rfl | hold
        · omega
        · exact hs.ge0_sound q hold
      · simp only [hnn, ↓reduceIte] at hq
        exact hs.ge0_sound q hq

/-- Recording a valid upper bound preserves `GuardTableSound`. -/
theorem gftRecordHi_sound (rt : RuntimeState) (tbl : GuardFactTable) (sig : Sig) (hi : Int)
    (hs : GuardTableSound rt tbl) (hfact : rt.sigVal sig ≤ hi) :
    GuardTableSound rt (gftRecordHi tbl sig hi) := by
  unfold gftRecordHi
  by_cases hempty : sig = ""
  · simp [hempty, hs]
  · simp only [hempty, ↓reduceIte]
    refine
      { aff_sound := hs.aff_sound
        lenOf_sound := hs.lenOf_sound
        lo_sound := hs.lo_sound
        ge0_sound := hs.ge0_sound
        hi_sound := ?_
        minLen_sound := hs.minLen_sound
        minBlen_sound := hs.minBlen_sound
        ltMargin_sound := hs.ltMargin_sound
        bltMargin_sound := hs.bltMargin_sound
        lenEq_sound := hs.lenEq_sound
        blenEq_sound := hs.blenEq_sound
        mapContains_sound := hs.mapContains_sound }
    intro q hv hq
    cases hget : alistGet sig tbl.hi with
    | none =>
      rw [hget] at hq
      by_cases hqs : q = sig
      · subst hqs
        rw [alistGet_set_self] at hq
        cases hq; exact hfact
      · rw [alistGet_set_ne q sig hi tbl.hi hqs] at hq
        exact hs.hi_sound q hv hq
    | some prev =>
      rw [hget] at hq
      by_cases hlt : hi < prev
      · simp only [hlt, ↓reduceIte] at hq
        by_cases hqs : q = sig
        · subst hqs
          rw [alistGet_set_self] at hq
          cases hq; exact hfact
        · rw [alistGet_set_ne q sig hi tbl.hi hqs] at hq
          exact hs.hi_sound q hv hq
      · simp only [hlt, ↓reduceIte] at hq
        exact hs.hi_sound q hv hq

/-- Recording a valid upper-bound margin preserves `GuardTableSound`. -/
theorem gftRecordLtMargin_sound (rt : RuntimeState) (tbl : GuardFactTable)
    (isB : Bool) (csig bsig : Sig) (margin : Int)
    (hs : GuardTableSound rt tbl)
    (hfact : rt.sigVal bsig + margin < (if isB then rt.collBlen csig else rt.collLen csig)) :
    GuardTableSound rt (gftRecordLtMargin tbl isB csig bsig margin) := by
  unfold gftRecordLtMargin
  by_cases hempty : csig = "" ∨ bsig = ""
  · simp [hempty, hs]
  · simp only [hempty, ↓reduceIte]
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte] at hfact ⊢
      cases hget : alistGet (csig, bsig) tbl.ltMargin with
      | none =>
        refine { hs with ltMargin_sound := ?_ }
        intro c b m hq
        by_cases heq : (c, b) = (csig, bsig)
        · cases heq
          rw [alistGet_set_self] at hq
          cases hq; exact hfact
        · rw [alistGet_set_ne (c, b) (csig, bsig) margin tbl.ltMargin heq] at hq
          exact hs.ltMargin_sound c b m hq
      | some prev =>
        by_cases hgt : margin > prev
        · simp only [hgt, ↓reduceIte]
          refine { hs with ltMargin_sound := ?_ }
          intro c b m hq
          by_cases heq : (c, b) = (csig, bsig)
          · cases heq
            rw [alistGet_set_self] at hq
            cases hq; exact hfact
          · rw [alistGet_set_ne (c, b) (csig, bsig) margin tbl.ltMargin heq] at hq
            exact hs.ltMargin_sound c b m hq
        · simp [hgt, hs]
    · simp only [↓reduceIte] at hfact ⊢
      cases hget : alistGet (csig, bsig) tbl.bltMargin with
      | none =>
        refine { hs with bltMargin_sound := ?_ }
        intro c b m hq
        by_cases heq : (c, b) = (csig, bsig)
        · cases heq
          rw [alistGet_set_self] at hq
          cases hq; exact hfact
        · rw [alistGet_set_ne (c, b) (csig, bsig) margin tbl.bltMargin heq] at hq
          exact hs.bltMargin_sound c b m hq
      | some prev =>
        by_cases hgt : margin > prev
        · simp only [hgt, ↓reduceIte]
          refine { hs with bltMargin_sound := ?_ }
          intro c b m hq
          by_cases heq : (c, b) = (csig, bsig)
          · cases heq
            rw [alistGet_set_self] at hq
            cases hq; exact hfact
          · rw [alistGet_set_ne (c, b) (csig, bsig) margin tbl.bltMargin heq] at hq
            exact hs.bltMargin_sound c b m hq
        · simp [hgt, hs]

/-- Soundness of `mergeLoHi`: if base bounds hold for `bv` and shifted bounds hold for
    `bv + off`, then the merged bounds hold for `bv + off`. -/
theorem mergeLoHi_sound
    (bv off : Int)
    (bLo : Option Int) (bGe0 : Bool)
    (fLo : Option Int) (fGe0 : Bool)
    (bHi fHi : Option Int)
    (hbLo : ∀ lv, bLo = some lv → bv ≥ lv)
    (hbGe0 : bGe0 = true → bv ≥ 0)
    (hfLo : ∀ fv, fLo = some fv → bv + off ≥ fv)
    (hfGe0 : fGe0 = true → bv + off ≥ 0)
    (hbHi : ∀ hv, bHi = some hv → bv ≤ hv)
    (hfHi : ∀ fv, fHi = some fv → bv + off ≤ fv) :
    let res := mergeLoHi bLo bGe0 fLo fGe0 bHi fHi off
    (res.hasLo = true → bv + off ≥ res.lo) ∧
    (res.hasHi = true → bv + off ≤ res.hi) := by
  unfold mergeLoHi
  dsimp only
  constructor
  · intro hlo
    cases bLo with
    | none =>
      cases bGe0 with
      | false =>
        cases fLo with
        | none =>
          cases fGe0 with
          | false => simp at hlo
          | true => exact hfGe0 rfl
        | some fv => exact hfLo fv rfl
      | true =>
        have hbv0 : bv ≥ 0 := hbGe0 rfl
        cases fLo with
        | none =>
          cases fGe0 with
          | false =>
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            omega
          | true =>
            have h0 : bv + off ≥ 0 := hfGe0 rfl
            by_cases hgt : 0 > off
            · simp [hgt]; exact h0
            · simp [hgt]; omega
        | some fv =>
          have hfv : bv + off ≥ fv := hfLo fv rfl
          by_cases hgt : fv > off
          · simp [hgt]; exact hfv
          · simp [hgt]; omega
    | some lv =>
      have hbv : bv ≥ lv := hbLo lv rfl
      cases fLo with
      | none =>
        cases fGe0 with
        | false =>
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          omega
        | true =>
          have h0 : bv + off ≥ 0 := hfGe0 rfl
          by_cases hgt : 0 > lv + off
          · simp [hgt]; exact h0
          · simp [hgt]; omega
      | some fv =>
        have hfv : bv + off ≥ fv := hfLo fv rfl
        by_cases hgt : fv > lv + off
        · simp [hgt]; exact hfv
        · simp [hgt]; omega
  · intro hhi
    cases bHi with
    | none =>
      cases fHi with
      | none => simp at hhi
      | some fv =>
        simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
        exact hfHi fv rfl
    | some hv =>
      have hbv : bv ≤ hv := hbHi hv rfl
      cases fHi with
      | none =>
        dsimp only
        omega
      | some fv =>
        have hfv : bv + off ≤ fv := hfHi fv rfl
        by_cases hlt : fv < hv + off
        · simp [hlt]; exact hfv
        · simp [hlt]; omega

/-- Semantic soundness of `BceFactTable` relative to runtime state `rt`. -/
structure BceTableSound (rt : RuntimeState) (tbl : BceFactTable) : Prop where
  lo_sound :
    ∀ v lv, alistGet v tbl.lo = some lv → rt.vregVal v ≥ lv
  lenLt_sound :
    ∀ a i, listHas (a, i) tbl.lenLt = true → rt.vregVal i < rt.arrLen a
  fieldLenLt_sound :
    ∀ bp fp i, listHas (bp, fp, i) tbl.fieldLenLt = true →
      rt.vregVal i < rt.fieldArrLen bp fp

theorem BceTableSound_empty (rt : RuntimeState) :
    BceTableSound rt BceFactTable.empty := by
  refine
    { lo_sound := by intro _ _ h; simp [BceFactTable.empty, alistGet] at h
      lenLt_sound := by intro _ _ h; simp [BceFactTable.empty, listHas] at h
      fieldLenLt_sound := by intro _ _ _ h; simp [BceFactTable.empty, listHas] at h }

theorem bceRecordLoBound_sound (rt : RuntimeState) (tbl : BceFactTable) (vreg lo : Int)
    (hs : BceTableSound rt tbl) (hfact : rt.vregVal vreg ≥ lo) :
    BceTableSound rt (bceRecordLoBound tbl vreg lo) := by
  unfold bceRecordLoBound
  by_cases hv : vreg < 0
  · simp [hv, hs]
  · simp only [hv, ↓reduceIte]
    have hnew : rt.vregVal vreg ≥ (match alistGet vreg tbl.lo with
        | none => lo
        | some prev => if prev > lo then prev else lo) := by
      cases hget : alistGet vreg tbl.lo with
      | none => exact hfact
      | some prev =>
        have hprev := hs.lo_sound vreg prev hget
        by_cases hgt : prev > lo
        · simp [hgt]; exact hprev
        · simp [hgt]; exact hfact
    have hlo_sound : ∀ v lv, alistGet v (alistSet vreg (match alistGet vreg tbl.lo with
        | none => lo
        | some prev => if prev > lo then prev else lo) tbl.lo) = some lv →
        rt.vregVal v ≥ lv := by
      intro v lv hq
      by_cases hvv : v = vreg
      · subst hvv
        rw [alistGet_set_self] at hq
        have hlv := Option.some.inj hq
        subst hlv
        exact hnew
      · rw [alistGet_set_ne v vreg _ tbl.lo hvv] at hq
        exact hs.lo_sound v lv hq
    by_cases hneg : (match alistGet vreg tbl.lo with
        | none => lo
        | some prev => if prev > lo then prev else lo) < 0
    · simp only [hneg, ↓reduceIte]
      exact { lo_sound := hlo_sound, lenLt_sound := hs.lenLt_sound,
              fieldLenLt_sound := hs.fieldLenLt_sound }
    · simp only [hneg, ↓reduceIte]
      exact { lo_sound := hlo_sound, lenLt_sound := hs.lenLt_sound,
              fieldLenLt_sound := hs.fieldLenLt_sound }

theorem bceRecordLenLt_sound (rt : RuntimeState) (tbl : BceFactTable) (arr idx : Int)
    (hs : BceTableSound rt tbl) (hfact : rt.vregVal idx < rt.arrLen arr) :
    BceTableSound rt (bceRecordLenLt tbl arr idx) := by
  unfold bceRecordLenLt
  by_cases hneg : arr < 0 ∨ idx < 0
  · simp [hneg, hs]
  · simp only [hneg, ↓reduceIte]
    cases listHas (arr, idx) tbl.lenLt
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine { lo_sound := hs.lo_sound, lenLt_sound := ?_, fieldLenLt_sound := hs.fieldLenLt_sound }
      intro a i h
      rw [listHas_insert_iff] at h
      rcases h with heq | hold
      · cases heq; exact hfact
      · exact hs.lenLt_sound a i hold
    · simp only [↓reduceIte]
      split
      · exact { lo_sound := hs.lo_sound, lenLt_sound := hs.lenLt_sound,
                fieldLenLt_sound := hs.fieldLenLt_sound }
      · exact hs

theorem bceRecordFieldLenLt_sound (rt : RuntimeState) (tbl : BceFactTable) (bp fp idx : Int)
    (hs : BceTableSound rt tbl) (hfact : rt.vregVal idx < rt.fieldArrLen bp fp) :
    BceTableSound rt (bceRecordFieldLenLt tbl bp fp idx) := by
  unfold bceRecordFieldLenLt
  by_cases hneg : bp < 0 ∨ fp < 0 ∨ idx < 0
  · simp [hneg, hs]
  · simp only [hneg, ↓reduceIte]
    cases listHas (bp, fp, idx) tbl.fieldLenLt
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine { lo_sound := hs.lo_sound, lenLt_sound := hs.lenLt_sound, fieldLenLt_sound := ?_ }
      intro b f i h
      rw [listHas_insert_iff] at h
      rcases h with heq | hold
      · cases heq; exact hfact
      · exact hs.fieldLenLt_sound b f i hold
    · simp only [↓reduceIte]
      split
      · exact { lo_sound := hs.lo_sound, lenLt_sound := hs.lenLt_sound,
                fieldLenLt_sound := hs.fieldLenLt_sound }
      · exact hs

/-- **Main Direct-Array BCE Memory-Safety Theorem**:
    Whenever `BceFactTable` is well-formed and semantically sound at runtime state `rt`,
    `bceFactsIsProved tbl arrPtr idxVreg = true` guarantees `0 ≤ rt.vregVal idxVreg < rt.arrLen arrPtr`. -/
theorem bce_direct_access_safe (rt : RuntimeState) (tbl : BceFactTable)
    (arrPtr idxVreg : Int)
    (hwf : BceTableWf tbl) (hs : BceTableSound rt tbl)
    (hproved : bceFactsIsProved tbl arrPtr idxVreg = true) :
    0 ≤ rt.vregVal idxVreg ∧ rt.vregVal idxVreg < rt.arrLen arrPtr := by
  unfold bceFactsIsProved at hproved
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hproved
  rcases hproved with ⟨_, hmem⟩
  rcases (hwf.proved_iff arrPtr idxVreg).1 hmem with ⟨hnn, hlt⟩
  unfold bceIsNonneg at hnn
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnn
  cases hget : alistGet idxVreg tbl.lo with
  | none => rw [hget] at hnn; simp at hnn
  | some lv =>
    rw [hget] at hnn
    simp only [decide_eq_true_eq] at hnn
    have hge := hs.lo_sound idxVreg lv hget
    have hlt_rt := hs.lenLt_sound arrPtr idxVreg hlt
    exact ⟨Int.le_trans hnn.2 hge, hlt_rt⟩

/-- **Main Boxed-Field BCE Memory-Safety Theorem**:
    Whenever `BceFactTable` is well-formed and semantically sound at runtime state `rt`,
    `bceFactsIsFieldProved tbl bp fp idxVreg = true` guarantees
    `0 ≤ rt.vregVal idxVreg < rt.fieldArrLen bp fp`. -/
theorem bce_field_access_safe (rt : RuntimeState) (tbl : BceFactTable)
    (bp fp idxVreg : Int)
    (hwf : BceTableWf tbl) (hs : BceTableSound rt tbl)
    (hproved : bceFactsIsFieldProved tbl bp fp idxVreg = true) :
    0 ≤ rt.vregVal idxVreg ∧ rt.vregVal idxVreg < rt.fieldArrLen bp fp := by
  unfold bceFactsIsFieldProved at hproved
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hproved
  rcases hproved with ⟨_, hmem⟩
  rcases (hwf.fieldProved_iff bp fp idxVreg).1 hmem with ⟨hnn, hlt⟩
  unfold bceIsNonneg at hnn
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnn
  cases hget : alistGet idxVreg tbl.lo with
  | none => rw [hget] at hnn; simp at hnn
  | some lv =>
    rw [hget] at hnn
    simp only [decide_eq_true_eq] at hnn
    have hge := hs.lo_sound idxVreg lv hget
    have hlt_rt := hs.fieldLenLt_sound bp fp idxVreg hlt
    exact ⟨Int.le_trans hnn.2 hge, hlt_rt⟩

/-! ## 5. `LowerSt` Strict Separation & Zero Aliasing (Core CLAUDE_AUDIT Y3/Y5) -/

/-- Value stored in `LowerSt.env` for a lexical user variable, matching `LowerVal`. -/
inductive LowerVal where
  | scalar (vreg : Int)
  | arr (ptr : Int) (elemTag : Nat)
  | boxedStruct (basePtr : Int) (structId : Nat)
  deriving DecidableEq, Repr

/-- Model of `LowerSt` from `zed/selfhost/stage1_driver/lower_frames.zed` holding
    lexical user variables (`env`), typed `guardFacts`, and typed `bceFacts` as
    strictly separate fields. -/
structure LowerSt where
  env : List (VarName × LowerVal)
  guardFacts : GuardFactTable
  bceFacts : BceFactTable
  terminated : Bool
  deriving DecidableEq, Repr

/-- Initial `LowerSt` with empty environment and empty typed fact tables. -/
def LowerSt.empty : LowerSt :=
  { env := []
    guardFacts := GuardFactTable.empty
    bceFacts := BceFactTable.empty
    terminated := false }

/-- Lexical user-variable binding in `LowerSt.env`. -/
def lowerBindVar (st : LowerSt) (name : VarName) (v : LowerVal) : LowerSt :=
  { st with env := alistSet name v st.env }

/-- Lexical user-variable lookup in `LowerSt.env`. -/
def lowerLookupVar (st : LowerSt) (name : VarName) : Option LowerVal :=
  alistGet name st.env

/-- Lexical user-variable removal (scope exit). -/
def lowerDropVar (st : LowerSt) (name : VarName) : LowerSt :=
  { st with env := alistRemove name st.env }

/-- Compiler guard-fact update on `LowerSt.guardFacts`. -/
def lowerUpdateGuardFacts (st : LowerSt) (f : GuardFactTable → GuardFactTable) : LowerSt :=
  { st with guardFacts := f st.guardFacts }

/-- Compiler BCE-fact update on `LowerSt.bceFacts`. -/
def lowerUpdateBceFacts (st : LowerSt) (f : BceFactTable → BceFactTable) : LowerSt :=
  { st with bceFacts := f st.bceFacts }

/-- Simultaneous branch/loop fact update matching `apply_branch_facts` / `apply_loop_facts`. -/
def lowerApplyBranchFacts (st : LowerSt)
    (fg : GuardFactTable → GuardFactTable)
    (fb : BceFactTable → BceFactTable) : LowerSt :=
  { st with guardFacts := fg st.guardFacts, bceFacts := fb st.bceFacts }

/-! ### 5.1 Single-Step Zero-Aliasing & Non-Interference Theorems -/

/-- **Zero-Aliasing (User → Guard)**: Binding ANY user variable name `x` (including
    names like `"__gf_lo_i"` or `"__guard_len_xs"`) leaves `guardFacts` identically unchanged. -/
theorem lowerBindVar_preserves_guardFacts (st : LowerSt) (x : VarName) (v : LowerVal) :
    (lowerBindVar st x v).guardFacts = st.guardFacts := rfl

/-- **Zero-Aliasing (User → BCE)**: Binding ANY user variable name `x` (including
    names like `"__bce_proved_1_2"`) leaves `bceFacts` identically unchanged. -/
theorem lowerBindVar_preserves_bceFacts (st : LowerSt) (x : VarName) (v : LowerVal) :
    (lowerBindVar st x v).bceFacts = st.bceFacts := rfl

theorem lowerDropVar_preserves_guardFacts (st : LowerSt) (x : VarName) :
    (lowerDropVar st x).guardFacts = st.guardFacts := rfl

theorem lowerDropVar_preserves_bceFacts (st : LowerSt) (x : VarName) :
    (lowerDropVar st x).bceFacts = st.bceFacts := rfl

/-- **Zero-Aliasing (Guard → User)**: Recording any guard fact leaves `env` and
    every user-variable lookup identically unchanged. -/
theorem lowerUpdateGuardFacts_preserves_env (st : LowerSt)
    (f : GuardFactTable → GuardFactTable) :
    (lowerUpdateGuardFacts st f).env = st.env := rfl

theorem lowerUpdateGuardFacts_preserves_lookup (st : LowerSt)
    (f : GuardFactTable → GuardFactTable) (x : VarName) :
    lowerLookupVar (lowerUpdateGuardFacts st f) x = lowerLookupVar st x := rfl

/-- **Zero-Aliasing (BCE → User)**: Recording any BCE fact leaves `env` and
    every user-variable lookup identically unchanged. -/
theorem lowerUpdateBceFacts_preserves_env (st : LowerSt)
    (f : BceFactTable → BceFactTable) :
    (lowerUpdateBceFacts st f).env = st.env := rfl

theorem lowerUpdateBceFacts_preserves_lookup (st : LowerSt)
    (f : BceFactTable → BceFactTable) (x : VarName) :
    lowerLookupVar (lowerUpdateBceFacts st f) x = lowerLookupVar st x := rfl

/-- **Cross-Table Isolation**: Guard-fact updates never disturb `bceFacts`, and
    BCE-fact updates never disturb `guardFacts`. -/
theorem lowerUpdateGuardFacts_preserves_bceFacts (st : LowerSt)
    (f : GuardFactTable → GuardFactTable) :
    (lowerUpdateGuardFacts st f).bceFacts = st.bceFacts := rfl

theorem lowerUpdateBceFacts_preserves_guardFacts (st : LowerSt)
    (f : BceFactTable → BceFactTable) :
    (lowerUpdateBceFacts st f).guardFacts = st.guardFacts := rfl

/-- **Commutativity of User Variable Binding with Compiler Fact Updates**:
    Binding any user variable commutes with both guard-fact and BCE-fact updates. -/
theorem lowerBindVar_commutes_guardFacts (st : LowerSt) (x : VarName) (v : LowerVal)
    (f : GuardFactTable → GuardFactTable) :
    lowerUpdateGuardFacts (lowerBindVar st x v) f =
    lowerBindVar (lowerUpdateGuardFacts st f) x v := rfl

theorem lowerBindVar_commutes_bceFacts (st : LowerSt) (x : VarName) (v : LowerVal)
    (f : BceFactTable → BceFactTable) :
    lowerUpdateBceFacts (lowerBindVar st x v) f =
    lowerBindVar (lowerUpdateBceFacts st f) x v := rfl

/-- Binding any user variable cannot forge a direct-array BCE proof. -/
theorem user_var_cannot_forge_bce_direct (st : LowerSt) (x : VarName) (v : LowerVal)
    (arr idx : Int) :
    bceFactsIsProved (lowerBindVar st x v).bceFacts arr idx =
    bceFactsIsProved st.bceFacts arr idx := rfl

/-- Binding any user variable cannot forge a boxed-field BCE proof. -/
theorem user_var_cannot_forge_bce_field (st : LowerSt) (x : VarName) (v : LowerVal)
    (bp fp idx : Int) :
    bceFactsIsFieldProved (lowerBindVar st x v).bceFacts bp fp idx =
    bceFactsIsFieldProved st.bceFacts bp fp idx := rfl

/-- Binding any user variable cannot forge a guard lower bound or `ge0` fact. -/
theorem user_var_cannot_forge_guard_lo (st : LowerSt) (x : VarName) (v : LowerVal) (sig : Sig) :
    gftGetLo (lowerBindVar st x v).guardFacts sig = gftGetLo st.guardFacts sig ∧
    gftHasGe0 (lowerBindVar st x v).guardFacts sig = gftHasGe0 st.guardFacts sig :=
  ⟨rfl, rfl⟩

/-! ### 5.2 Trace-Level Non-Interference Across Interleaved Lowering Steps -/

/-- Atomic lowering step modifying one of the three orthogonal state channels. -/
inductive LowerAction where
  | bindVar (name : VarName) (val : LowerVal)
  | dropVar (name : VarName)
  | guardLo (sig : Sig) (lo : Int)
  | guardHi (sig : Sig) (hi : Int)
  | guardLtMargin (isB : Bool) (csig bsig : Sig) (margin : Int)
  | guardLenEq (isB : Bool) (a b : Sig)
  | guardMapContains (ms ks : Sig)
  | bceLo (vreg lo : Int)
  | bceLenLt (arrPtr idxVreg : Int)
  | bceFieldLenLt (basePtr fieldPos idxVreg : Int)
  deriving DecidableEq, Repr

/-- Executes a single `LowerAction` on `LowerSt`. -/
def execLowerAction (st : LowerSt) : LowerAction → LowerSt
  | .bindVar x v => lowerBindVar st x v
  | .dropVar x => lowerDropVar st x
  | .guardLo s lo => lowerUpdateGuardFacts st (fun g => gftRecordLo g s lo)
  | .guardHi s hi => lowerUpdateGuardFacts st (fun g => gftRecordHi g s hi)
  | .guardLtMargin isB c b m => lowerUpdateGuardFacts st (fun g => gftRecordLtMargin g isB c b m)
  | .guardLenEq isB a b => lowerUpdateGuardFacts st (fun g => gftSetLenEq g isB a b)
  | .guardMapContains ms ks => lowerUpdateGuardFacts st (fun g => gftAddMapContains g ms ks)
  | .bceLo v lo => lowerUpdateBceFacts st (fun b => bceRecordLoBound b v lo)
  | .bceLenLt a i => lowerUpdateBceFacts st (fun b => bceRecordLenLt b a i)
  | .bceFieldLenLt bp fp i => lowerUpdateBceFacts st (fun b => bceRecordFieldLenLt b bp fp i)

/-- Executes a trace of lowering actions left-to-right. -/
def execLowerTrace (st : LowerSt) : List LowerAction → LowerSt
  | [] => st
  | act :: rest => execLowerTrace (execLowerAction st act) rest

def isEnvAction : LowerAction → Bool
  | .bindVar _ _ => true
  | .dropVar _ => true
  | _ => false

def isGuardAction : LowerAction → Bool
  | .guardLo _ _ => true
  | .guardHi _ _ => true
  | .guardLtMargin _ _ _ _ => true
  | .guardLenEq _ _ _ => true
  | .guardMapContains _ _ => true
  | _ => false

def isBceAction : LowerAction → Bool
  | .bceLo _ _ => true
  | .bceLenLt _ _ => true
  | .bceFieldLenLt _ _ _ => true
  | _ => false

/-- Trace-level non-interference for `env`: the final user environment depends ONLY
    on the env-actions in the trace; all guard and BCE actions are completely invisible to `env`. -/
theorem execLowerTrace_env_projection (st : LowerSt) (trace : List LowerAction) :
    (execLowerTrace st trace).env =
    (execLowerTrace st (trace.filter isEnvAction)).env := by
  induction trace generalizing st with
  | nil => rfl
  | cons act rest ih =>
    cases act with
    | bindVar x v =>
      simp only [execLowerTrace, List.filter, isEnvAction]
      exact ih (lowerBindVar st x v)
    | dropVar x =>
      simp only [execLowerTrace, List.filter, isEnvAction]
      exact ih (lowerDropVar st x)
    | guardLo s lo =>
      simp only [execLowerTrace, List.filter, isEnvAction]
      rw [ih]
      -- `execLowerTrace` on `env` depends only on `st.env`
      have hsame : ∀ t (s1 s2 : LowerSt), s1.env = s2.env →
          (execLowerTrace s1 t).env = (execLowerTrace s2 t).env := by
        intro t
        induction t with
        | nil => intro s1 s2 h; exact h
        | cons a tl iht =>
          intro s1 s2 h
          apply iht
          cases a <;> simp [execLowerAction, lowerBindVar, lowerDropVar,
                            lowerUpdateGuardFacts, lowerUpdateBceFacts, h]
      exact hsame _ _ _ rfl
    | guardHi s hi =>
      simp only [execLowerTrace, List.filter, isEnvAction]
      rw [ih]
      have hsame : ∀ t (s1 s2 : LowerSt), s1.env = s2.env →
          (execLowerTrace s1 t).env = (execLowerTrace s2 t).env := by
        intro t; induction t with
        | nil => intro s1 s2 h; exact h
        | cons a tl iht =>
          intro s1 s2 h; apply iht
          cases a <;> simp [execLowerAction, lowerBindVar, lowerDropVar,
                            lowerUpdateGuardFacts, lowerUpdateBceFacts, h]
      exact hsame _ _ _ rfl
    | guardLtMargin isB c b m =>
      simp only [execLowerTrace, List.filter, isEnvAction]
      rw [ih]
      have hsame : ∀ t (s1 s2 : LowerSt), s1.env = s2.env →
          (execLowerTrace s1 t).env = (execLowerTrace s2 t).env := by
        intro t; induction t with
        | nil => intro s1 s2 h; exact h
        | cons a tl iht =>
          intro s1 s2 h; apply iht
          cases a <;> simp [execLowerAction, lowerBindVar, lowerDropVar,
                            lowerUpdateGuardFacts, lowerUpdateBceFacts, h]
      exact hsame _ _ _ rfl
    | guardLenEq isB a b =>
      simp only [execLowerTrace, List.filter, isEnvAction]
      rw [ih]
      have hsame : ∀ t (s1 s2 : LowerSt), s1.env = s2.env →
          (execLowerTrace s1 t).env = (execLowerTrace s2 t).env := by
        intro t; induction t with
        | nil => intro s1 s2 h; exact h
        | cons a tl iht =>
          intro s1 s2 h; apply iht
          cases a <;> simp [execLowerAction, lowerBindVar, lowerDropVar,
                            lowerUpdateGuardFacts, lowerUpdateBceFacts, h]
      exact hsame _ _ _ rfl
    | guardMapContains ms ks =>
      simp only [execLowerTrace, List.filter, isEnvAction]
      rw [ih]
      have hsame : ∀ t (s1 s2 : LowerSt), s1.env = s2.env →
          (execLowerTrace s1 t).env = (execLowerTrace s2 t).env := by
        intro t; induction t with
        | nil => intro s1 s2 h; exact h
        | cons a tl iht =>
          intro s1 s2 h; apply iht
          cases a <;> simp [execLowerAction, lowerBindVar, lowerDropVar,
                            lowerUpdateGuardFacts, lowerUpdateBceFacts, h]
      exact hsame _ _ _ rfl
    | bceLo v lo =>
      simp only [execLowerTrace, List.filter, isEnvAction]
      rw [ih]
      have hsame : ∀ t (s1 s2 : LowerSt), s1.env = s2.env →
          (execLowerTrace s1 t).env = (execLowerTrace s2 t).env := by
        intro t; induction t with
        | nil => intro s1 s2 h; exact h
        | cons a tl iht =>
          intro s1 s2 h; apply iht
          cases a <;> simp [execLowerAction, lowerBindVar, lowerDropVar,
                            lowerUpdateGuardFacts, lowerUpdateBceFacts, h]
      exact hsame _ _ _ rfl
    | bceLenLt a i =>
      simp only [execLowerTrace, List.filter, isEnvAction]
      rw [ih]
      have hsame : ∀ t (s1 s2 : LowerSt), s1.env = s2.env →
          (execLowerTrace s1 t).env = (execLowerTrace s2 t).env := by
        intro t; induction t with
        | nil => intro s1 s2 h; exact h
        | cons a tl iht =>
          intro s1 s2 h; apply iht
          cases a <;> simp [execLowerAction, lowerBindVar, lowerDropVar,
                            lowerUpdateGuardFacts, lowerUpdateBceFacts, h]
      exact hsame _ _ _ rfl
    | bceFieldLenLt bp fp i =>
      simp only [execLowerTrace, List.filter, isEnvAction]
      rw [ih]
      have hsame : ∀ t (s1 s2 : LowerSt), s1.env = s2.env →
          (execLowerTrace s1 t).env = (execLowerTrace s2 t).env := by
        intro t; induction t with
        | nil => intro s1 s2 h; exact h
        | cons a tl iht =>
          intro s1 s2 h; apply iht
          cases a <;> simp [execLowerAction, lowerBindVar, lowerDropVar,
                            lowerUpdateGuardFacts, lowerUpdateBceFacts, h]
      exact hsame _ _ _ rfl

/-- Helper: `execLowerTrace` on `bceFacts` depends solely on the initial `bceFacts`. -/
theorem execLowerTrace_bceFacts_congr (trace : List LowerAction) (s1 s2 : LowerSt)
    (h : s1.bceFacts = s2.bceFacts) :
    (execLowerTrace s1 trace).bceFacts = (execLowerTrace s2 trace).bceFacts := by
  induction trace generalizing s1 s2 with
  | nil => exact h
  | cons act rest ih =>
    apply ih
    cases act <;> simp [execLowerAction, lowerBindVar, lowerDropVar,
                        lowerUpdateGuardFacts, lowerUpdateBceFacts, h]

/-- Helper: `execLowerTrace` on `guardFacts` depends solely on the initial `guardFacts`. -/
theorem execLowerTrace_guardFacts_congr (trace : List LowerAction) (s1 s2 : LowerSt)
    (h : s1.guardFacts = s2.guardFacts) :
    (execLowerTrace s1 trace).guardFacts = (execLowerTrace s2 trace).guardFacts := by
  induction trace generalizing s1 s2 with
  | nil => exact h
  | cons act rest ih =>
    apply ih
    cases act <;> simp [execLowerAction, lowerBindVar, lowerDropVar,
                        lowerUpdateGuardFacts, lowerUpdateBceFacts, h]

/-- Trace-level non-interference for `bceFacts`: the final BCE table depends ONLY
    on the BCE actions in the trace; arbitrary user variable bindings and guard facts
    have zero effect on `bceFacts`. -/
theorem execLowerTrace_bce_projection (st : LowerSt) (trace : List LowerAction) :
    (execLowerTrace st trace).bceFacts =
    (execLowerTrace st (trace.filter isBceAction)).bceFacts := by
  induction trace generalizing st with
  | nil => rfl
  | cons act rest ih =>
    cases act with
    | bceLo v lo =>
      simp only [execLowerTrace, List.filter, isBceAction]
      exact ih _
    | bceLenLt a i =>
      simp only [execLowerTrace, List.filter, isBceAction]
      exact ih _
    | bceFieldLenLt bp fp i =>
      simp only [execLowerTrace, List.filter, isBceAction]
      exact ih _
    | bindVar x v =>
      simp only [execLowerTrace, List.filter, isBceAction]
      rw [ih]; exact execLowerTrace_bceFacts_congr _ _ _ rfl
    | dropVar x =>
      simp only [execLowerTrace, List.filter, isBceAction]
      rw [ih]; exact execLowerTrace_bceFacts_congr _ _ _ rfl
    | guardLo s lo =>
      simp only [execLowerTrace, List.filter, isBceAction]
      rw [ih]; exact execLowerTrace_bceFacts_congr _ _ _ rfl
    | guardHi s hi =>
      simp only [execLowerTrace, List.filter, isBceAction]
      rw [ih]; exact execLowerTrace_bceFacts_congr _ _ _ rfl
    | guardLtMargin isB c b m =>
      simp only [execLowerTrace, List.filter, isBceAction]
      rw [ih]; exact execLowerTrace_bceFacts_congr _ _ _ rfl
    | guardLenEq isB a b =>
      simp only [execLowerTrace, List.filter, isBceAction]
      rw [ih]; exact execLowerTrace_bceFacts_congr _ _ _ rfl
    | guardMapContains ms ks =>
      simp only [execLowerTrace, List.filter, isBceAction]
      rw [ih]; exact execLowerTrace_bceFacts_congr _ _ _ rfl

/-- Trace-level non-interference for `guardFacts`: the final guard table depends ONLY
    on the guard actions in the trace. -/
theorem execLowerTrace_guard_projection (st : LowerSt) (trace : List LowerAction) :
    (execLowerTrace st trace).guardFacts =
    (execLowerTrace st (trace.filter isGuardAction)).guardFacts := by
  induction trace generalizing st with
  | nil => rfl
  | cons act rest ih =>
    cases act with
    | guardLo s lo =>
      simp only [execLowerTrace, List.filter, isGuardAction]; exact ih _
    | guardHi s hi =>
      simp only [execLowerTrace, List.filter, isGuardAction]; exact ih _
    | guardLtMargin isB c b m =>
      simp only [execLowerTrace, List.filter, isGuardAction]; exact ih _
    | guardLenEq isB a b =>
      simp only [execLowerTrace, List.filter, isGuardAction]; exact ih _
    | guardMapContains ms ks =>
      simp only [execLowerTrace, List.filter, isGuardAction]; exact ih _
    | bindVar x v =>
      simp only [execLowerTrace, List.filter, isGuardAction]
      rw [ih]; exact execLowerTrace_guardFacts_congr _ _ _ rfl
    | dropVar x =>
      simp only [execLowerTrace, List.filter, isGuardAction]
      rw [ih]; exact execLowerTrace_guardFacts_congr _ _ _ rfl
    | bceLo v lo =>
      simp only [execLowerTrace, List.filter, isGuardAction]
      rw [ih]; exact execLowerTrace_guardFacts_congr _ _ _ rfl
    | bceLenLt a i =>
      simp only [execLowerTrace, List.filter, isGuardAction]
      rw [ih]; exact execLowerTrace_guardFacts_congr _ _ _ rfl
    | bceFieldLenLt bp fp i =>
      simp only [execLowerTrace, List.filter, isGuardAction]
      rw [ih]; exact execLowerTrace_guardFacts_congr _ _ _ rfl

/-- Every trace of lowering actions preserves `BceTableWf`! -/
theorem execLowerTrace_preserves_bceWf (st : LowerSt) (trace : List LowerAction)
    (hwf : BceTableWf st.bceFacts) :
    BceTableWf (execLowerTrace st trace).bceFacts := by
  induction trace generalizing st with
  | nil => exact hwf
  | cons act rest ih =>
    apply ih
    cases act with
    | bindVar _ _ => exact hwf
    | dropVar _ => exact hwf
    | guardLo _ _ => exact hwf
    | guardHi _ _ => exact hwf
    | guardLtMargin _ _ _ _ => exact hwf
    | guardLenEq _ _ _ => exact hwf
    | guardMapContains _ _ => exact hwf
    | bceLo v lo => exact bceRecordLoBound_wf st.bceFacts v lo hwf
    | bceLenLt a i => exact bceRecordLenLt_wf st.bceFacts a i hwf
    | bceFieldLenLt bp fp i => exact bceRecordFieldLenLt_wf st.bceFacts bp fp i hwf

/-! ## 6. CFG Branch & Short-Circuit Scoping (`IfThenFrame`, `IfElseFrame`, `#restoreFacts`) -/

/-- Snapshot frame saved before entering an `if`/`else` or short-circuit `&&`/`||`,
    matching `base_env`, `base_gf`, `base_bce` on `IfThenFrame` and `IfElseFrame`
    in `zed/selfhost/stage1_driver/lower_frames.zed`. -/
structure FactScopeSnapshot where
  baseEnv : List (VarName × LowerVal)
  baseGf : GuardFactTable
  baseBce : BceFactTable
  deriving DecidableEq, Repr

/-- Captures the pre-branch snapshot from `LowerSt`. -/
def captureScope (st : LowerSt) : FactScopeSnapshot :=
  { baseEnv := st.env, baseGf := st.guardFacts, baseBce := st.bceFacts }

/-- Restores `env`, `guardFacts`, and `bceFacts` from a snapshot (used at `else` entry
    and at `if`/`else` join). -/
def restoreFullScope (st : LowerSt) (snap : FactScopeSnapshot) : LowerSt :=
  { st with env := snap.baseEnv, guardFacts := snap.baseGf, bceFacts := snap.baseBce }

/-- Restores ONLY `guardFacts` and `bceFacts` (matching `#restoreFacts` after
    short-circuit `&&`/`||` RHS lowering in `lower_bce.zed`). -/
def restoreFactsOnly (st : LowerSt) (snap : FactScopeSnapshot) : LowerSt :=
  { st with guardFacts := snap.baseGf, bceFacts := snap.baseBce }

/-- Full `if`/`else` lowering step:
    1. Capture `snap = captureScope st0`.
    2. Lower `then` branch starting from `st0` with positive condition facts + `thenTrace`.
    3. Restore `snap`, propagate negated condition facts, lower `else` branch with `elseTrace`.
    4. Restore `snap` at the post-join block so branch-local facts never leak. -/
def lowerIfElse
    (st0 : LowerSt)
    (thenTrace elseTrace : List LowerAction) :
    LowerSt × LowerSt × LowerSt :=
  let snap := captureScope st0
  let stThen := execLowerTrace st0 thenTrace
  let stElseEntry := restoreFullScope stThen snap
  let stElse := execLowerTrace stElseEntry elseTrace
  let stJoin := restoreFullScope stElse snap
  (stThen, stElse, stJoin)

/-- **Zero Then-to-Else Leakage**: The `else` branch starts with the exact pre-branch
    `env`, `guardFacts`, and `bceFacts`, completely isolated from `thenTrace`. -/
theorem lowerIfElse_else_isolated_from_then
    (st0 : LowerSt) (thenTrace elseTrace : List LowerAction) :
    let (_, stElse, _) := lowerIfElse st0 thenTrace elseTrace
    stElse.env = (execLowerTrace st0 elseTrace).env ∧
    stElse.guardFacts = (execLowerTrace st0 elseTrace).guardFacts ∧
    stElse.bceFacts = (execLowerTrace st0 elseTrace).bceFacts := by
  unfold lowerIfElse captureScope restoreFullScope
  dsimp only
  have h1 : (execLowerTrace { execLowerTrace st0 thenTrace with
      env := st0.env, guardFacts := st0.guardFacts, bceFacts := st0.bceFacts } elseTrace).env =
      (execLowerTrace st0 elseTrace).env := by
    have hsame : ∀ t (s1 s2 : LowerSt), s1.env = s2.env →
        (execLowerTrace s1 t).env = (execLowerTrace s2 t).env := by
      intro t; induction t with
      | nil => intro s1 s2 h; exact h
      | cons a tl iht =>
        intro s1 s2 h; apply iht
        cases a <;> simp [execLowerAction, lowerBindVar, lowerDropVar,
                          lowerUpdateGuardFacts, lowerUpdateBceFacts, h]
    exact hsame elseTrace _ _ rfl
  refine ⟨h1, execLowerTrace_guardFacts_congr elseTrace _ _ rfl,
          execLowerTrace_bceFacts_congr elseTrace _ _ rfl⟩

/-- **Zero Branch-to-Join Leakage**: Post-join state has the exact pre-branch
    `env`, `guardFacts`, and `bceFacts`, so neither `then` nor `else` facts leak. -/
theorem lowerIfElse_join_no_leak
    (st0 : LowerSt) (thenTrace elseTrace : List LowerAction) :
    let (_, _, stJoin) := lowerIfElse st0 thenTrace elseTrace
    stJoin.env = st0.env ∧
    stJoin.guardFacts = st0.guardFacts ∧
    stJoin.bceFacts = st0.bceFacts := by
  unfold lowerIfElse captureScope restoreFullScope
  exact ⟨rfl, rfl, rfl⟩

/-- Post-join state preserves `BceTableWf`, `BceTableSound`, and `GuardTableSound`. -/
theorem lowerIfElse_join_preserves_invariants
    (rt : RuntimeState) (st0 : LowerSt) (thenTrace elseTrace : List LowerAction)
    (hwf : BceTableWf st0.bceFacts)
    (hbce : BceTableSound rt st0.bceFacts)
    (hgf : GuardTableSound rt st0.guardFacts) :
    let (_, _, stJoin) := lowerIfElse st0 thenTrace elseTrace
    BceTableWf stJoin.bceFacts ∧
    BceTableSound rt stJoin.bceFacts ∧
    GuardTableSound rt stJoin.guardFacts := by
  unfold lowerIfElse captureScope restoreFullScope
  exact ⟨hwf, hbce, hgf⟩

/-- `#restoreFacts` restores both typed fact tables while leaving any new
    lexical variable bindings intact. -/
theorem restoreFactsOnly_spec (st0 : LowerSt) (rhsTrace : List LowerAction) :
    let snap := captureScope st0
    let stRhs := execLowerTrace st0 rhsTrace
    let stAfter := restoreFactsOnly stRhs snap
    stAfter.guardFacts = st0.guardFacts ∧
    stAfter.bceFacts = st0.bceFacts ∧
    stAfter.env = stRhs.env := by
  unfold captureScope restoreFactsOnly
  exact ⟨rfl, rfl, rfl⟩

/-! ## 7. Pre-Y3/Y5 Legacy Synthetic-Env Unsoundness Counterexamples & `decide` Witnesses -/

/-- Legacy pre-Y3/Y5 single-map `LowerSt.env` packing both user variables and
    synthetic compiler keys (`"__bce_proved_..."`, `"__gf_lo_..."`). -/
inductive LegacyEnvVal where
  | userScalar (vreg : Int)
  | syntheticFlag (flag : Bool)
  | syntheticInt (bound : Int)
  deriving DecidableEq, Repr

abbrev LegacyEnv := List (String × LegacyEnvVal)

def legacySyntheticBceProvedKey (arr idx : Nat) : String :=
  "__bce_proved_" ++ toString arr ++ "_" ++ toString idx

def legacySyntheticGuardLoKey (sig : String) : String :=
  "__gf_lo_" ++ sig

def legacyBindUserVar (env : LegacyEnv) (name : String) (vreg : Int) : LegacyEnv :=
  alistSet name (.userScalar vreg) env

def legacyRecordGuardLo (env : LegacyEnv) (sig : String) (lo : Int) : LegacyEnv :=
  alistSet (legacySyntheticGuardLoKey sig) (.syntheticInt lo) env

/-- Legacy lookup treats any entry under `__bce_proved_<arr>_<idx>` (including a
    colliding user variable!) as a recorded fact. -/
def legacyBceIsProved (env : LegacyEnv) (arr idx : Nat) : Bool :=
  match alistGet (legacySyntheticBceProvedKey arr idx) env with
  | some _ => true
  | none => false

/-- **Legacy Failure Mode 1 (User-to-Compiler Forgery)**:
    In the pre-Y3/Y5 legacy design, a user binding a variable named
    `"__bce_proved_1_2"` forges a BCE proof out of thin air even on an empty
    compiler fact table! -/
theorem legacy_user_var_forges_bce_proof :
    legacyBceIsProved (legacyBindUserVar [] "__bce_proved_1_2" 42) 1 2 = true := by
  decide

/-- **Legacy Failure Mode 2 (Compiler-to-User Clobbering)**:
    In the pre-Y3/Y5 legacy design, recording a compiler guard lower bound for
    `sig = "i"` overwrites a legitimate user variable named `"__gf_lo_i"`. -/
theorem legacy_compiler_fact_clobbers_user_var :
    alistGet "__gf_lo_i"
      (legacyRecordGuardLo (legacyBindUserVar [] "__gf_lo_i" 7) "i" 0)
    = some (.syntheticInt 0) := by
  decide

/-- **Y3/Y5 Immunity Witness 1 (Zero Forgery)**:
    On the exact same adversarial user variable `"__bce_proved_1_2"`, the typed
    `LowerSt` model rejects the forged BCE query (`false`). -/
theorem y3y5_immune_to_bce_forgery :
    bceFactsIsProved
      (lowerBindVar LowerSt.empty "__bce_proved_1_2" (.scalar 42)).bceFacts 1 2
    = false := by
  decide

/-- **Y3/Y5 Immunity Witness 2 (Zero Clobbering)**:
    On the exact same adversarial user variable `"__gf_lo_i"`, recording a
    compiler guard lower bound `i >= 0` leaves the user variable binding
    intact (`some (.scalar 7)`) AND records the guard fact (`some 0`). -/
theorem y3y5_immune_to_user_clobbering :
    let st1 := lowerBindVar LowerSt.empty "__gf_lo_i" (.scalar 7)
    let st2 := lowerUpdateGuardFacts st1 (fun g => gftRecordLo g "i" 0)
    lowerLookupVar st2 "__gf_lo_i" = some (.scalar 7) ∧
    gftGetLo st2.guardFacts "i" = some 0 ∧
    gftHasGe0 st2.guardFacts "i" = true := by
  decide

/-- Executable `decide` witness: bidirectional BCE promotion for direct arrays
    (`lo` then `lenLt` AND `lenLt` then `lo`). -/
theorem y5_decide_bidirectional_direct_promotion :
    let tA := bceRecordLenLt (bceRecordLoBound BceFactTable.empty 5 0) 3 5
    let tB := bceRecordLoBound (bceRecordLenLt BceFactTable.empty 3 5) 5 0
    bceFactsIsProved tA 3 5 = true ∧
    bceFactsIsProved tB 3 5 = true ∧
    bceFactsIsProved BceFactTable.empty 3 5 = false := by
  decide

/-- Executable `decide` witness: bidirectional BCE promotion for boxed struct/record
    array fields via `fieldByIdx`. -/
theorem y5_decide_bidirectional_field_promotion :
    let tA := bceRecordFieldLenLt (bceRecordLoBound BceFactTable.empty 9 0) 4 2 9
    let tB := bceRecordLoBound (bceRecordFieldLenLt BceFactTable.empty 4 2 9) 9 0
    bceFactsIsFieldProved tA 4 2 9 = true ∧
    bceFactsIsFieldProved tB 4 2 9 = true ∧
    bceFactsIsFieldProved (bceRecordFieldLenLt BceFactTable.empty 4 2 9) 4 2 9 = false := by
  decide

/-- Executable `decide` witness: negative lower bound (`lo = -1`) does NOT
    promote a recorded `lenLt` fact into `proved`. -/
theorem y5_decide_negative_lo_blocks_promotion :
    let t1 := bceRecordLenLt BceFactTable.empty 3 5
    let t2 := bceRecordLoBound t1 5 (-1)
    bceFactsHasLenLt t2 3 5 = true ∧
    bceIsNonneg t2 5 = false ∧
    bceFactsIsProved t2 3 5 = false := by
  decide

/-- Executable `decide` witness: `GuardFactTable` tightening, `lenEq` symmetry,
    `mergeLoHi`, and `intRangesWithinLen`. -/
theorem y3_decide_guard_table_operations :
    let g1 := gftRecordLo GuardFactTable.empty "i" 2
    let g2 := gftRecordLo g1 "i" 1
    let g3 := gftRecordHi g2 "i" 10
    let g4 := gftRecordHi g3 "i" 15
    let g5 := gftSetLenEq g4 false "xs" "ys"
    let g6 := gftAddMapContains g5 "m" "k"
    let mb := mergeLoHi (gftGetLo g6 "i") (gftHasGe0 g6 "i") none false
                        (gftGetHi g6 "i") none 3
    gftGetLo g6 "i" = some 2 ∧
    gftGetHi g6 "i" = some 10 ∧
    gftGetLenEq g6 false "xs" = "ys" ∧
    gftGetLenEq g6 false "ys" = "xs" ∧
    gftHasMapContains g6 "m" "k" = true ∧
    mb = { hasLo := true, lo := 5, hasHi := true, hi := 13 } ∧
    intRangesWithinLen [(0, 2), (4, 7)] 8 = true ∧
    intRangesWithinLen [(0, 2), (4, 8)] 8 = false := by
  decide

/-- Executable `decide` witness: CFG `if`/`else` scoping isolates `then` facts
    from `else` and post-join states. -/
theorem y3y5_decide_if_else_no_leak :
    let st0 := lowerBindVar LowerSt.empty "xs" (.arr 1 0)
    let thenTr : List LowerAction := [.bceLo 2 0, .bceLenLt 1 2, .guardLo "i" 0]
    let elseTr : List LowerAction := [.guardHi "i" (-1)]
    let (stThen, stElse, stJoin) := lowerIfElse st0 thenTr elseTr
    bceFactsIsProved stThen.bceFacts 1 2 = true ∧
    bceFactsIsProved stElse.bceFacts 1 2 = false ∧
    bceFactsIsProved stJoin.bceFacts 1 2 = false ∧
    gftGetLo stElse.guardFacts "i" = none ∧
    gftGetHi stElse.guardFacts "i" = some (-1) ∧
    gftGetHi stJoin.guardFacts "i" = none ∧
    lowerLookupVar stJoin "xs" = some (.arr 1 0) := by
  decide

end ZedVerify.Stage1Y3Y5TypedGuardBceTableSound
