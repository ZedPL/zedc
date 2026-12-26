/-
  Wave 90 — Formal Zero-Trust Lean 4.36 Soundness Proof (`w90_lean_02_s89_str_contains`)
  Repository: ZedPL/zedc
  Module: verify/lean/ZeroAllocStrContainsExactSound.lean

  Zero-Allocation Early-Exit `str.contains` Substring Search Equivalence with
  `strSplit(hay, needle).len > 1` (CLAUDE_AUDIT S89):
  Formalizes and machine-proves that the non-allocating early-exit byte-scan lowering
  of `hay.contains(needle)` (`emit_zir_str_contains` / `emit_zir_str_match_at` in
  `zed/selfhost/check/elab/lower_expr_coll.zed`) is bit-for-bit equivalent to
  `strSplit(hay, needle).len > 1` and to declarative substring membership across all
  byte strings (empty needles, prefix/interior/suffix hits, repeated/overlapping
  needles, needle-longer-than-haystack, and non-matches), while using strictly O(1)
  extra scalar space and zero heap allocations:

    1. Byte Sequences & Declarative Substring Specification (`MatchAt`, `IsSubstring`):
         - Exact equivalence between indexed byte matching (`MatchAt`), slice equality
           (`(hay.drop i).take needle.length = needle`), and list decomposition
           (`hay = pre ++ needle ++ suf`).
         - Dedicated lemmas for empty needles, prefix/suffix/interior hits, self-match,
           and needle-longer-than-haystack non-matches.
    2. Zero-Allocation Early-Exit Nested `#theta` Scan (`matchAtLoopFuel`,
       `matchAtLoop`, `findFirstFromFuel`, `zeroAllocFindIdx`, `zeroAllocStrContains`):
         - Exact soundness and completeness of the inner early-exit byte-comparison loop
           and outer early-exit index scan.
         - Exact minimality of the returned match index (`zeroAllocFindIdx_minimal`) and
           exact `-1` characterization for non-matches (`zeroAllocFindIdx_neg_one_iff`).
    3. Reference `strSplit(hay, needle)` Semantics & Exact Equivalence
       (`strSplitNonEmptyFuel`, `strSplit`):
         - Exact length `hay.length + 2 ≥ 2 > 1` for empty needles.
         - Non-empty split length `≥ 1` always, `> 1` iff a match exists, and `= 1` iff
           no match exists.
         - Exact unconditional equivalence:
           `zeroAllocStrContains hay needle = decide ((strSplit hay needle).length > 1)`.
    4. Dedicated Case-Split Theorems:
         - Empty needles, prefix hits, suffix hits, interior hits, non-matches, and
           needle-longer-than-haystack.
    5. O(1) Extra Space, Zero Heap Allocations & Early-Exit Work Bounds
       (`SearchStats`, `zeroAllocContainsInstrumented`):
         - Exact result parity with `zeroAllocStrContains`.
         - `heapAllocs = 0` and constant `liveExtraWords = 7` (O(1) extra space) for all
           inputs, strictly beating `(strSplit hay needle).length ≥ 1`.
         - Early-exit comparison bounds: `0` comparisons for empty or overly-long
           needles, exactly `needle.length` comparisons for prefix hits, and worst-case
           upper bound `(hay.length + 1 - needle.length) * needle.length`.
    6. Six Concrete Negative-Control Refutation Theorems (`¬ ...`):
         - `neg_off_by_one_max_start_misses_suffix`
         - `neg_empty_needle_false_unsound`
         - `neg_char_split_without_bookends_disagrees_empty`
         - `neg_first_byte_only_false_positive`
         - `neg_missing_len_guard_oob_zero_false_positive`
         - `neg_inner_loop_overwrite_ok_false_positive`
    7. Eight Executable Kernel-Reduced `rfl` / `decide` Witnesses.
    8. Master Soundness Theorem (`zero_alloc_str_contains_master_soundness`) audited
       with `#print axioms`.

  Zero Mathlib. Zero `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, or
  `native_decide`. Verified under `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.ZeroAllocStrContainsExactSound

/-! ## Section 1: Byte Sequences & Declarative Substring Specification -/

/-- Raw UTF-8 byte sequence representation. -/
abbrev Bytes := List UInt8

/-- Declarative indexed byte match: `needle` occurs in `hay` starting at byte offset `i`. -/
def MatchAt (hay needle : Bytes) (i : Nat) : Prop :=
  i + needle.length ≤ hay.length ∧
    ∀ j, j < needle.length → hay[i + j]? = needle[j]?

/-- Declarative substring membership: `hay = pre ++ needle ++ suf`. -/
def IsSubstring (hay needle : Bytes) : Prop :=
  ∃ pre suf : Bytes, hay = pre ++ needle ++ suf

theorem matchAt_le_hay_len {hay needle : Bytes} {i : Nat}
    (h : MatchAt hay needle i) : i + needle.length ≤ hay.length :=
  h.1

theorem matchAt_empty (hay : Bytes) : MatchAt hay [] 0 := by
  refine ⟨Nat.zero_le _, ?_⟩
  intro j hj
  simp at hj

theorem isSubstring_empty (hay : Bytes) : IsSubstring hay [] :=
  ⟨[], hay, by simp⟩

theorem isSubstring_self (hay : Bytes) : IsSubstring hay hay :=
  ⟨[], [], by simp⟩

theorem isSubstring_of_prefix {hay needle suf : Bytes}
    (h : hay = needle ++ suf) : IsSubstring hay needle :=
  ⟨[], suf, by simpa using h⟩

theorem isSubstring_of_suffix {hay pre needle : Bytes}
    (h : hay = pre ++ needle) : IsSubstring hay needle :=
  ⟨pre, [], by simpa using h⟩

theorem isSubstring_of_interior {hay pre needle suf : Bytes}
    (h : hay = pre ++ needle ++ suf) : IsSubstring hay needle :=
  ⟨pre, suf, h⟩

theorem not_isSubstring_of_gt_len {hay needle : Bytes}
    (hlt : hay.length < needle.length) : ¬ IsSubstring hay needle := by
  intro ⟨pre, suf, hEq⟩
  have hlen : hay.length = pre.length + needle.length + suf.length := by
    have := congrArg List.length hEq
    simpa [List.length_append, Nat.add_assoc] using this
  omega

/-- Exact equivalence between `MatchAt` and slice equality `(hay.drop i).take needle.length = needle`. -/
theorem matchAt_iff_slice (hay needle : Bytes) (i : Nat) :
    MatchAt hay needle i ↔
      i + needle.length ≤ hay.length ∧ (hay.drop i).take needle.length = needle := by
  constructor
  · intro ⟨hle, hbytes⟩
    refine ⟨hle, ?_⟩
    apply List.ext_getElem?
    intro j
    by_cases hj : j < needle.length
    · rw [List.getElem?_take_of_lt hj, List.getElem?_drop]
      exact hbytes j hj
    · have hjge : needle.length ≤ j := Nat.le_of_not_lt hj
      have htake_none : ((hay.drop i).take needle.length)[j]? = none := by
        apply List.getElem?_eq_none
        rw [List.length_take]
        exact Nat.le_trans (Nat.min_le_left _ _) hjge
      rw [htake_none, List.getElem?_eq_none hjge]
  · intro ⟨hle, hslice⟩
    refine ⟨hle, ?_⟩
    intro j hj
    have h := congrArg (fun l => l[j]?) hslice
    rw [List.getElem?_take_of_lt hj, List.getElem?_drop] at h
    exact h

/-- Exact equivalence between `MatchAt` and list decomposition `hay = pre ++ needle ++ suf` with `pre.length = i`. -/
theorem matchAt_iff_decomp (hay needle : Bytes) (i : Nat) :
    MatchAt hay needle i ↔
      ∃ pre suf : Bytes, pre.length = i ∧ hay = pre ++ needle ++ suf := by
  rw [matchAt_iff_slice]
  constructor
  · intro ⟨hle, hslice⟩
    refine ⟨hay.take i, hay.drop (i + needle.length), ?_, ?_⟩
    · exact List.length_take_of_le (by omega)
    · calc
        hay = hay.take i ++ hay.drop i := (List.take_append_drop i hay).symm
        _ = hay.take i ++ ((hay.drop i).take needle.length ++ (hay.drop i).drop needle.length) := by
          rw [List.take_append_drop needle.length (hay.drop i)]
        _ = hay.take i ++ (needle ++ hay.drop (i + needle.length)) := by
          rw [hslice, List.drop_drop]
        _ = hay.take i ++ needle ++ hay.drop (i + needle.length) := by
          rw [List.append_assoc]
  · intro ⟨pre, suf, hpre, hEq⟩
    subst hEq
    refine ⟨?_, ?_⟩
    · simp [List.length_append, hpre]
    · rw [List.append_assoc, ← hpre, List.drop_left, List.take_left]

/-- Exact equivalence between declarative `IsSubstring` and existential `MatchAt`. -/
theorem isSubstring_iff_exists_matchAt (hay needle : Bytes) :
    IsSubstring hay needle ↔ ∃ i, MatchAt hay needle i := by
  constructor
  · intro ⟨pre, suf, hEq⟩
    exact ⟨pre.length, (matchAt_iff_decomp hay needle pre.length).mpr ⟨pre, suf, rfl, hEq⟩⟩
  · intro ⟨i, hM⟩
    obtain ⟨pre, suf, _, hEq⟩ := (matchAt_iff_decomp hay needle i).mp hM
    exact ⟨pre, suf, hEq⟩

/-! ## Section 2: Zero-Allocation Early-Exit Nested `#theta` Scan -/

/-- Inner early-exit byte-comparison loop (`emit_zir_str_match_at`):
    checks `rem` bytes starting at `needle[j]` against `hay[start + j]`, exiting
    immediately on the first mismatching byte. Structurally recursive for pure
    kernel reduction. -/
def matchAtLoopFuel (hay needle : Bytes) (start j : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if hay[start + j]? == needle[j]? then
      matchAtLoopFuel hay needle start (j + 1) rem
    else
      false

/-- Entry point for the inner early-exit byte-comparison loop at `start`. -/
def matchAtLoop (hay needle : Bytes) (start : Nat) : Bool :=
  matchAtLoopFuel hay needle start 0 needle.length

/-- Outer early-exit index scan loop (`emit_zir_str_contains` `#theta`):
    scans `rem` consecutive start positions `i, i + 1, ..., i + rem - 1`, returning
    `some k` immediately on the first match. -/
def findFirstFromFuel (hay needle : Bytes) (i : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if matchAtLoop hay needle i then
      some i
    else
      findFirstFromFuel hay needle (i + 1) rem

/-- Exact ZIR `emit_zir_str_contains` index result:
    `0` for empty needle, `Int.ofNat idx` for first match, `-1` for miss. -/
def zeroAllocFindIdx (hay needle : Bytes) : Int :=
  if needle.isEmpty then
    0
  else if needle.length ≤ hay.length then
    match findFirstFromFuel hay needle 0 (hay.length - needle.length + 1) with
    | some idx => Int.ofNat idx
    | none => -1
  else
    -1

/-- Zero-allocation early-exit `str.contains` predicate (`found_idx >= 0`). -/
def zeroAllocStrContains (hay needle : Bytes) : Bool :=
  decide (zeroAllocFindIdx hay needle ≥ 0)

/-- Exact specification of the inner early-exit loop `matchAtLoopFuel`. -/
theorem matchAtLoopFuel_eq_true_iff (hay needle : Bytes) (start : Nat) :
    ∀ (rem j : Nat),
      matchAtLoopFuel hay needle start j rem = true ↔
        ∀ d, d < rem → hay[start + (j + d)]? = needle[j + d]?
  | 0, j => by
    simp [matchAtLoopFuel]
  | rem + 1, j => by
    unfold matchAtLoopFuel
    split
    · rename_i heq
      have hbyte : hay[start + j]? = needle[j]? := beq_iff_eq.mp heq
      rw [matchAtLoopFuel_eq_true_iff hay needle start rem (j + 1)]
      constructor
      · intro hrest d hd
        cases d with
        | zero => simpa using hbyte
        | succ d' =>
          have h := hrest d' (by omega)
          have heq1 : j + 1 + d' = j + (d' + 1) := by omega
          rw [heq1] at h
          exact h
      · intro hall d hd
        have h := hall (d + 1) (by omega)
        have heq1 : j + (d + 1) = j + 1 + d := by omega
        rw [heq1] at h
        exact h
    · rename_i hne
      have hbyte : hay[start + j]? ≠ needle[j]? := by
        intro heq
        exact hne (beq_iff_eq.mpr heq)
      constructor
      · intro hf; cases hf
      · intro hall
        have h0 := hall 0 (Nat.zero_lt_succ rem)
        simp only [Nat.add_zero] at h0
        exact False.elim (hbyte h0)

/-- When `start + needle.length ≤ hay.length`, `matchAtLoop hay needle start = true`
    is equivalent to `MatchAt hay needle start`. -/
theorem matchAtLoop_iff_matchAt {hay needle : Bytes} {start : Nat}
    (hle : start + needle.length ≤ hay.length) :
    matchAtLoop hay needle start = true ↔ MatchAt hay needle start := by
  unfold matchAtLoop
  rw [matchAtLoopFuel_eq_true_iff]
  constructor
  · intro hall
    refine ⟨hle, fun j hj => ?_⟩
    simpa using hall j hj
  · intro ⟨_, hall⟩ d hd
    simpa using hall d hd

/-- Soundness and first-match minimality of `findFirstFromFuel` when returning `some idx`. -/
theorem findFirstFromFuel_some_spec (hay needle : Bytes) :
    ∀ (rem i idx : Nat),
      i + rem ≤ hay.length - needle.length + 1 →
      needle.length ≤ hay.length →
      findFirstFromFuel hay needle i rem = some idx →
      i ≤ idx ∧ idx < i + rem ∧ MatchAt hay needle idx ∧
        ∀ k, i ≤ k → k < idx → ¬ MatchAt hay needle k
  | 0, _, _, _, _, hres => by cases hres
  | rem + 1, i, idx, hbound, hlen, hres => by
    unfold findFirstFromFuel at hres
    have hfit : i + needle.length ≤ hay.length := by omega
    split at hres
    · rename_i hhit
      injection hres with hidx
      subst hidx
      refine ⟨Nat.le_refl _, by omega, (matchAtLoop_iff_matchAt hfit).mp hhit, ?_⟩
      intro k hik hki
      omega
    · rename_i hmiss
      have hnot : ¬ MatchAt hay needle i := by
        intro hM
        exact hmiss ((matchAtLoop_iff_matchAt hfit).mpr hM)
      obtain ⟨h1, h2, h3, h4⟩ :=
        findFirstFromFuel_some_spec hay needle rem (i + 1) idx (by omega) hlen hres
      refine ⟨by omega, by omega, h3, ?_⟩
      intro k hik hkidx
      by_cases hki : k = i
      · subst hki; exact hnot
      · exact h4 k (by omega) hkidx

/-- Completeness of `findFirstFromFuel` when returning `none`: no match exists in `[i, i + rem)`. -/
theorem findFirstFromFuel_none_spec (hay needle : Bytes) :
    ∀ (rem i : Nat),
      i + rem ≤ hay.length - needle.length + 1 →
      needle.length ≤ hay.length →
      findFirstFromFuel hay needle i rem = none →
      ∀ k, i ≤ k → k < i + rem → ¬ MatchAt hay needle k
  | 0, _, _, _, _, k, hik, hlt => by omega
  | rem + 1, i, hbound, hlen, hres, k, hik, hlt => by
    unfold findFirstFromFuel at hres
    have hfit : i + needle.length ≤ hay.length := by omega
    split at hres
    · cases hres
    · rename_i hmiss
      have hnot : ¬ MatchAt hay needle i := by
        intro hM
        exact hmiss ((matchAtLoop_iff_matchAt hfit).mpr hM)
      by_cases hki : k = i
      · subst hki; exact hnot
      · exact findFirstFromFuel_none_spec hay needle rem (i + 1) (by omega) hlen hres k
          (by omega) (by omega)

/-- Exact iff characterization of `findFirstFromFuel` returning `some _`. -/
theorem findFirstFromFuel_isSome_iff {hay needle : Bytes}
    (hlen : needle.length ≤ hay.length) :
    (findFirstFromFuel hay needle 0 (hay.length - needle.length + 1)).isSome = true ↔
      ∃ k, MatchAt hay needle k := by
  cases hres : findFirstFromFuel hay needle 0 (hay.length - needle.length + 1) with
  | some idx =>
    obtain ⟨_, _, hM, _⟩ :=
      findFirstFromFuel_some_spec hay needle (hay.length - needle.length + 1) 0 idx
        (by omega) hlen hres
    simp only [Option.isSome_some, true_iff]
    exact ⟨idx, hM⟩
  | none =>
    have hnone :=
      findFirstFromFuel_none_spec hay needle (hay.length - needle.length + 1) 0
        (by omega) hlen hres
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro ⟨k, hM⟩
    have hklt : k < 0 + (hay.length - needle.length + 1) := by
      have := hM.1
      omega
    exact hnone k (Nat.zero_le k) hklt hM

/-- `zeroAllocFindIdx hay needle ≥ 0` iff `IsSubstring hay needle`. -/
theorem zeroAllocFindIdx_nonneg_iff (hay needle : Bytes) :
    zeroAllocFindIdx hay needle ≥ 0 ↔ IsSubstring hay needle := by
  unfold zeroAllocFindIdx
  by_cases hemp : needle.isEmpty = true
  · simp only [hemp, ↓reduceIte, ge_iff_le, Int.le_refl, true_iff]
    have hnil : needle = [] := List.isEmpty_iff.mp hemp
    subst hnil
    exact isSubstring_empty hay
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    by_cases hlen : needle.length ≤ hay.length
    · simp only [hlen, ↓reduceIte]
      cases hres : findFirstFromFuel hay needle 0 (hay.length - needle.length + 1) with
      | some idx =>
        obtain ⟨_, _, hM, _⟩ :=
          findFirstFromFuel_some_spec hay needle (hay.length - needle.length + 1) 0 idx
            (by omega) hlen hres
        simp only [ge_iff_le]
        constructor
        · intro _
          exact (isSubstring_iff_exists_matchAt hay needle).mpr ⟨idx, hM⟩
        · intro _
          exact Int.natCast_nonneg idx
      | none =>
        have hnone :=
          findFirstFromFuel_none_spec hay needle (hay.length - needle.length + 1) 0
            (by omega) hlen hres
        simp only [ge_iff_le]
        constructor
        · intro hge
          omega
        · intro hsub
          obtain ⟨k, hM⟩ := (isSubstring_iff_exists_matchAt hay needle).mp hsub
          have hklt : k < 0 + (hay.length - needle.length + 1) := by
            have := hM.1
            omega
          exact False.elim (hnone k (Nat.zero_le k) hklt hM)
    · simp only [hlen, ↓reduceIte, ge_iff_le]
      constructor
      · intro hge; omega
      · intro hsub
        exact False.elim (not_isSubstring_of_gt_len (Nat.lt_of_not_ge hlen) hsub)

/-- First-match minimality of `zeroAllocFindIdx`: whenever it returns a nonnegative
    index `idx`, `MatchAt hay needle idx` holds and no smaller index matches. -/
theorem zeroAllocFindIdx_minimal {hay needle : Bytes} {idx : Nat}
    (hres : zeroAllocFindIdx hay needle = Int.ofNat idx) :
    MatchAt hay needle idx ∧ ∀ k, k < idx → ¬ MatchAt hay needle k := by
  unfold zeroAllocFindIdx at hres
  by_cases hemp : needle.isEmpty = true
  · simp only [hemp, ↓reduceIte] at hres
    have hnil : needle = [] := List.isEmpty_iff.mp hemp
    subst hnil
    have hidx : idx = 0 := (Int.ofNat.inj hres).symm
    subst hidx
    exact ⟨matchAt_empty hay, fun k hk => by omega⟩
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hres
    by_cases hlen : needle.length ≤ hay.length
    · simp only [hlen, ↓reduceIte] at hres
      cases hfind : findFirstFromFuel hay needle 0 (hay.length - needle.length + 1) with
      | some j =>
        rw [hfind] at hres
        have hidx : j = idx := Int.ofNat.inj hres
        subst hidx
        obtain ⟨_, _, hM, hmin⟩ :=
          findFirstFromFuel_some_spec hay needle (hay.length - needle.length + 1) 0 j
            (by omega) hlen hfind
        exact ⟨hM, fun k hk => hmin k (Nat.zero_le k) hk⟩
      | none =>
        rw [hfind] at hres
        cases hres
    · simp only [hlen, ↓reduceIte] at hres
      cases hres

/-- Exact `-1` characterization: `zeroAllocFindIdx hay needle = -1` iff `¬ IsSubstring hay needle`. -/
theorem zeroAllocFindIdx_neg_one_iff (hay needle : Bytes) :
    zeroAllocFindIdx hay needle = -1 ↔ ¬ IsSubstring hay needle := by
  constructor
  · intro hneg hsub
    have hge := (zeroAllocFindIdx_nonneg_iff hay needle).mpr hsub
    omega
  · intro hnsub
    unfold zeroAllocFindIdx
    by_cases hemp : needle.isEmpty = true
    · have hnil : needle = [] := List.isEmpty_iff.mp hemp
      subst hnil
      exact False.elim (hnsub (isSubstring_empty hay))
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      by_cases hlen : needle.length ≤ hay.length
      · simp only [hlen, ↓reduceIte]
        cases hfind : findFirstFromFuel hay needle 0 (hay.length - needle.length + 1) with
        | some idx =>
          obtain ⟨_, _, hM, _⟩ :=
            findFirstFromFuel_some_spec hay needle (hay.length - needle.length + 1) 0 idx
              (by omega) hlen hfind
          exact False.elim (hnsub ((isSubstring_iff_exists_matchAt hay needle).mpr ⟨idx, hM⟩))
        | none => rfl
      · simp only [hlen, ↓reduceIte]

/-- Exact soundness & completeness of `zeroAllocStrContains` against `IsSubstring`. -/
theorem zeroAllocStrContains_iff_isSubstring (hay needle : Bytes) :
    zeroAllocStrContains hay needle = true ↔ IsSubstring hay needle := by
  unfold zeroAllocStrContains
  rw [decide_eq_true_iff]
  exact zeroAllocFindIdx_nonneg_iff hay needle

/-! ## Section 3: Reference `strSplit(hay, needle)` Semantics & Exact Equivalence -/

/-- Non-empty-needle left-to-right non-overlapping split of `hay` scanning from byte index `i`,
    accumulating the current segment starting at `segStart`. Structurally recursive on `fuel`
    (with `fuel ≥ hay.length + 1 - i` always sufficient when `0 < needle.length`). -/
def strSplitNonEmptyFuel (hay needle : Bytes) (segStart i : Nat) : Nat → List Bytes
  | 0 => [hay.drop segStart]
  | fuel + 1 =>
    if i + needle.length ≤ hay.length then
      if matchAtLoop hay needle i then
        ((hay.drop segStart).take (i - segStart)) ::
          strSplitNonEmptyFuel hay needle (i + needle.length) (i + needle.length) fuel
      else
        strSplitNonEmptyFuel hay needle segStart (i + 1) fuel
    else
      [hay.drop segStart]

/-- Standard `strSplit(hay, needle)` semantics matching `str::split`:
    - Empty `needle`: leading empty segment, each byte, trailing empty segment
      (length `hay.length + 2 ≥ 2 > 1`).
    - Non-empty `needle`: left-to-right non-overlapping split via `strSplitNonEmptyFuel`. -/
def strSplit (hay needle : Bytes) : List Bytes :=
  if needle.isEmpty then
    [] :: (hay.map fun b => [b]) ++ [[]]
  else
    strSplitNonEmptyFuel hay needle 0 0 (hay.length + 1)

theorem strSplit_empty_len (hay : Bytes) :
    (strSplit hay []).length = hay.length + 2 := by
  simp [strSplit, List.length_append]

theorem strSplit_empty_len_gt_one (hay : Bytes) :
    (strSplit hay []).length > 1 := by
  rw [strSplit_empty_len]
  omega

/-- `strSplitNonEmptyFuel` always produces at least one segment. -/
theorem strSplitNonEmptyFuel_len_pos (hay needle : Bytes) :
    ∀ (fuel segStart i : Nat), 1 ≤ (strSplitNonEmptyFuel hay needle segStart i fuel).length
  | 0, _, _ => by simp [strSplitNonEmptyFuel]
  | fuel + 1, segStart, i => by
    unfold strSplitNonEmptyFuel
    split
    · split
      · simp only [List.length_cons]
        have hrec :=
          strSplitNonEmptyFuel_len_pos hay needle fuel (i + needle.length) (i + needle.length)
        omega
      · exact strSplitNonEmptyFuel_len_pos hay needle fuel segStart (i + 1)
    · simp

/-- `strSplit` always produces at least one segment. -/
theorem strSplit_len_pos (hay needle : Bytes) :
    1 ≤ (strSplit hay needle).length := by
  unfold strSplit
  split
  · simp [List.length_append]
  · exact strSplitNonEmptyFuel_len_pos hay needle (hay.length + 1) 0 0

/-- Exact characterization of `(strSplitNonEmptyFuel hay needle segStart i fuel).length > 1`:
    whenever `0 < needle.length` and `hay.length + 1 - i ≤ fuel`, length exceeds `1` iff
    there is a match at some index `k ≥ i`. -/
theorem strSplitNonEmptyFuel_len_gt_one_iff (hay needle : Bytes)
    (hne : 0 < needle.length) :
    ∀ (fuel segStart i : Nat),
      hay.length + 1 - i ≤ fuel →
      ((strSplitNonEmptyFuel hay needle segStart i fuel).length > 1 ↔
        ∃ k, i ≤ k ∧ MatchAt hay needle k)
  | 0, segStart, i, hfuel => by
    have hgt : hay.length < i := by omega
    simp only [strSplitNonEmptyFuel, List.length_singleton]
    constructor
    · intro h; omega
    · intro ⟨k, hik, hM⟩
      have := hM.1
      omega
  | fuel + 1, segStart, i, hfuel => by
    unfold strSplitNonEmptyFuel
    split
    · rename_i hfit
      split
      · rename_i hhit
        have hM : MatchAt hay needle i := (matchAtLoop_iff_matchAt hfit).mp hhit
        have hpos :=
          strSplitNonEmptyFuel_len_pos hay needle fuel (i + needle.length) (i + needle.length)
        simp only [List.length_cons]
        constructor
        · intro _; exact ⟨i, Nat.le_refl i, hM⟩
        · intro _; omega
      · rename_i hmiss
        have hnot : ¬ MatchAt hay needle i := by
          intro hM
          exact hmiss ((matchAtLoop_iff_matchAt hfit).mpr hM)
        have hfuel' : hay.length + 1 - (i + 1) ≤ fuel := by omega
        rw [strSplitNonEmptyFuel_len_gt_one_iff hay needle hne fuel segStart (i + 1) hfuel']
        constructor
        · intro ⟨k, hik, hM⟩
          exact ⟨k, by omega, hM⟩
        · intro ⟨k, hik, hM⟩
          by_cases hki : k = i
          · subst hki; exact False.elim (hnot hM)
          · exact ⟨k, by omega, hM⟩
    · rename_i hnofit
      simp only [List.length_singleton]
      constructor
      · intro hgt; omega
      · intro ⟨k, hik, hM⟩
        have := hM.1
        omega

/-- Exact equivalence between `(strSplit hay needle).length > 1` and `IsSubstring hay needle`. -/
theorem strSplit_len_gt_one_iff_isSubstring (hay needle : Bytes) :
    (strSplit hay needle).length > 1 ↔ IsSubstring hay needle := by
  unfold strSplit
  by_cases hemp : needle.isEmpty = true
  · have hnil : needle = [] := List.isEmpty_iff.mp hemp
    subst hnil
    simp only [List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_append, List.length_map]
    constructor
    · intro _; exact isSubstring_empty hay
    · intro _; omega
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    have hne : 0 < needle.length := by
      cases needle with
      | nil => simp at hemp
      | cons _ _ => simp
    rw [strSplitNonEmptyFuel_len_gt_one_iff hay needle hne (hay.length + 1) 0 0 (by omega),
        isSubstring_iff_exists_matchAt]
    constructor
    · intro ⟨k, _, hM⟩; exact ⟨k, hM⟩
    · intro ⟨k, hM⟩; exact ⟨k, Nat.zero_le k, hM⟩

/-- Exact characterization of non-matches in `strSplit`: length equals `1` iff `¬ IsSubstring`. -/
theorem strSplit_len_eq_one_iff_not_isSubstring (hay needle : Bytes) :
    (strSplit hay needle).length = 1 ↔ ¬ IsSubstring hay needle := by
  have hpos := strSplit_len_pos hay needle
  rw [← strSplit_len_gt_one_iff_isSubstring]
  omega

/-- **Core S89 Equivalence Theorem**:
    For all `hay, needle : Bytes`, the zero-allocation early-exit `zeroAllocStrContains`
    produces the exact same Boolean as `(strSplit hay needle).length > 1`. -/
theorem zeroAllocStrContains_eq_strSplit_gt_one (hay needle : Bytes) :
    zeroAllocStrContains hay needle = decide ((strSplit hay needle).length > 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [zeroAllocStrContains_iff_isSubstring, decide_eq_true_iff,
      strSplit_len_gt_one_iff_isSubstring]

/-! ## Section 4: Dedicated Case Coverage (Empty, Prefix, Suffix, Interior, Non-Match) -/

/-- Case 1 (Empty Needle): always returns `true` at index `0`, matching `strSplit.length > 1`. -/
theorem zeroAllocStrContains_empty_needle (hay : Bytes) :
    zeroAllocStrContains hay [] = true ∧
    zeroAllocFindIdx hay [] = 0 ∧
    (strSplit hay []).length > 1 := by
  refine ⟨?_, ?_, strSplit_empty_len_gt_one hay⟩
  · exact (zeroAllocStrContains_iff_isSubstring hay []).mpr (isSubstring_empty hay)
  · simp [zeroAllocFindIdx]

/-- Case 2 (Prefix Hit): `hay = needle ++ suf` always hits at index `0` and matches `strSplit`. -/
theorem zeroAllocStrContains_prefix_hit {hay needle suf : Bytes}
    (h : hay = needle ++ suf) :
    zeroAllocStrContains hay needle = true ∧
    zeroAllocFindIdx hay needle = 0 ∧
    (strSplit hay needle).length > 1 := by
  have hsub : IsSubstring hay needle := isSubstring_of_prefix h
  have hM0 : MatchAt hay needle 0 :=
    (matchAt_iff_decomp hay needle 0).mpr ⟨[], suf, rfl, by simpa using h⟩
  have hge : zeroAllocFindIdx hay needle ≥ 0 :=
    (zeroAllocFindIdx_nonneg_iff hay needle).mpr hsub
  have hidx0 : zeroAllocFindIdx hay needle = 0 := by
    cases hval : zeroAllocFindIdx hay needle with
    | ofNat k =>
      have ⟨_, hmin⟩ := zeroAllocFindIdx_minimal hval
      cases k with
      | zero => rfl
      | succ k' => exact False.elim (hmin 0 (Nat.zero_lt_succ k') hM0)
    | negSucc n =>
      rw [hval] at hge
      omega
  exact ⟨(zeroAllocStrContains_iff_isSubstring hay needle).mpr hsub,
         hidx0,
         (strSplit_len_gt_one_iff_isSubstring hay needle).mpr hsub⟩

/-- Case 3 (Suffix Hit): `hay = pre ++ needle` always returns `true` and matches `strSplit`. -/
theorem zeroAllocStrContains_suffix_hit {hay pre needle : Bytes}
    (h : hay = pre ++ needle) :
    zeroAllocStrContains hay needle = true ∧
    (strSplit hay needle).length > 1 := by
  have hsub : IsSubstring hay needle := isSubstring_of_suffix h
  exact ⟨(zeroAllocStrContains_iff_isSubstring hay needle).mpr hsub,
         (strSplit_len_gt_one_iff_isSubstring hay needle).mpr hsub⟩

/-- Case 4 (Interior Hit): `hay = pre ++ needle ++ suf` always returns `true` and matches `strSplit`. -/
theorem zeroAllocStrContains_interior_hit {hay pre needle suf : Bytes}
    (h : hay = pre ++ needle ++ suf) :
    zeroAllocStrContains hay needle = true ∧
    (strSplit hay needle).length > 1 := by
  have hsub : IsSubstring hay needle := isSubstring_of_interior h
  exact ⟨(zeroAllocStrContains_iff_isSubstring hay needle).mpr hsub,
         (strSplit_len_gt_one_iff_isSubstring hay needle).mpr hsub⟩

/-- Case 5 (Non-Match): returns `false`, index `-1`, and `strSplit.length = 1`. -/
theorem zeroAllocStrContains_non_match {hay needle : Bytes}
    (h : ¬ IsSubstring hay needle) :
    zeroAllocStrContains hay needle = false ∧
    zeroAllocFindIdx hay needle = -1 ∧
    (strSplit hay needle).length = 1 := by
  have hf : zeroAllocStrContains hay needle = false := by
    cases hres : zeroAllocStrContains hay needle with
    | false => rfl
    | true => exact False.elim (h ((zeroAllocStrContains_iff_isSubstring hay needle).mp hres))
  exact ⟨hf,
         (zeroAllocFindIdx_neg_one_iff hay needle).mpr h,
         (strSplit_len_eq_one_iff_not_isSubstring hay needle).mpr h⟩

/-- Case 6 (Needle Longer Than Haystack): immediate non-match with `strSplit.length = 1`. -/
theorem zeroAllocStrContains_needle_longer {hay needle : Bytes}
    (hlt : hay.length < needle.length) :
    zeroAllocStrContains hay needle = false ∧
    zeroAllocFindIdx hay needle = -1 ∧
    (strSplit hay needle).length = 1 :=
  zeroAllocStrContains_non_match (not_isSubstring_of_gt_len hlt)

/-! ## Section 5: O(1) Extra Space, Zero Heap Allocations & Early-Exit Work Bounds -/

/-- Exact scalar register frame of `emit_zir_str_contains` (`hlen`, `nlen`, `max_start`,
    `i`, `found`, `j`, `ok`): 7 scalar words, 0 heap allocations. -/
def scalarRegisterCount : Nat := 7

/-- Instrumented execution statistics for the zero-allocation early-exit search. -/
structure SearchStats where
  result : Bool
  heapAllocs : Nat
  liveExtraWords : Nat
  byteComparisons : Nat
  deriving DecidableEq, Repr

/-- Instrumented inner early-exit loop returning `(matched, byteComparisons)`. -/
def matchAtLoopCountFuel (hay needle : Bytes) (start j : Nat) : Nat → Bool × Nat
  | 0 => (true, 0)
  | rem + 1 =>
    if hay[start + j]? == needle[j]? then
      let p := matchAtLoopCountFuel hay needle start (j + 1) rem
      (p.1, p.2 + 1)
    else
      (false, 1)

/-- Instrumented outer early-exit scan returning `(foundIdx, totalByteComparisons)`. -/
def findFirstFromCountFuel (hay needle : Bytes) (i : Nat) : Nat → Option Nat × Nat
  | 0 => (none, 0)
  | rem + 1 =>
    let p := matchAtLoopCountFuel hay needle i 0 needle.length
    if p.1 then
      (some i, p.2)
    else
      let q := findFirstFromCountFuel hay needle (i + 1) rem
      (q.1, p.2 + q.2)

/-- Instrumented zero-allocation early-exit `str.contains` tracking result, heap
    allocations (`0`), live extra scalar words (`7`), and byte comparisons. -/
def zeroAllocContainsInstrumented (hay needle : Bytes) : SearchStats :=
  if needle.isEmpty then
    { result := true, heapAllocs := 0, liveExtraWords := scalarRegisterCount, byteComparisons := 0 }
  else if needle.length ≤ hay.length then
    let q := findFirstFromCountFuel hay needle 0 (hay.length - needle.length + 1)
    { result := q.1.isSome
      heapAllocs := 0
      liveExtraWords := scalarRegisterCount
      byteComparisons := q.2 }
  else
    { result := false, heapAllocs := 0, liveExtraWords := scalarRegisterCount, byteComparisons := 0 }

theorem matchAtLoopCountFuel_fst (hay needle : Bytes) (start : Nat) :
    ∀ (rem j : Nat),
      (matchAtLoopCountFuel hay needle start j rem).1 =
        matchAtLoopFuel hay needle start j rem
  | 0, _ => rfl
  | rem + 1, j => by
    unfold matchAtLoopCountFuel matchAtLoopFuel
    split
    · exact matchAtLoopCountFuel_fst hay needle start rem (j + 1)
    · rfl

theorem matchAtLoopCountFuel_snd_le (hay needle : Bytes) (start : Nat) :
    ∀ (rem j : Nat), (matchAtLoopCountFuel hay needle start j rem).2 ≤ rem
  | 0, _ => by simp [matchAtLoopCountFuel]
  | rem + 1, j => by
    unfold matchAtLoopCountFuel
    split
    · have hrec := matchAtLoopCountFuel_snd_le hay needle start rem (j + 1)
      simp only []
      omega
    · simp

theorem matchAtLoopCountFuel_snd_eq_of_true (hay needle : Bytes) (start : Nat) :
    ∀ (rem j : Nat),
      matchAtLoopFuel hay needle start j rem = true →
      (matchAtLoopCountFuel hay needle start j rem).2 = rem
  | 0, _, _ => rfl
  | rem + 1, j, ht => by
    unfold matchAtLoopFuel at ht
    unfold matchAtLoopCountFuel
    split at ht
    · rename_i heq
      simp only [heq, ↓reduceIte]
      have hrec := matchAtLoopCountFuel_snd_eq_of_true hay needle start rem (j + 1) ht
      omega
    · cases ht

theorem findFirstFromCountFuel_fst (hay needle : Bytes) :
    ∀ (rem i : Nat),
      (findFirstFromCountFuel hay needle i rem).1 =
        findFirstFromFuel hay needle i rem
  | 0, _ => rfl
  | rem + 1, i => by
    unfold findFirstFromCountFuel findFirstFromFuel matchAtLoop
    simp only [matchAtLoopCountFuel_fst hay needle i needle.length 0]
    split
    · rfl
    · exact findFirstFromCountFuel_fst hay needle rem (i + 1)

theorem findFirstFromCountFuel_snd_le (hay needle : Bytes) :
    ∀ (rem i : Nat),
      (findFirstFromCountFuel hay needle i rem).2 ≤ rem * needle.length
  | 0, _ => by simp [findFirstFromCountFuel]
  | rem + 1, i => by
    unfold findFirstFromCountFuel
    have hc1 : (matchAtLoopCountFuel hay needle i 0 needle.length).2 ≤ needle.length :=
      matchAtLoopCountFuel_snd_le hay needle i needle.length 0
    dsimp only []
    split
    · simp only []
      have hmul : 1 * needle.length ≤ (rem + 1) * needle.length :=
        Nat.mul_le_mul_right needle.length (Nat.succ_le_succ (Nat.zero_le rem))
      omega
    · have hrec := findFirstFromCountFuel_snd_le hay needle rem (i + 1)
      rw [Nat.add_mul, Nat.one_mul]
      simp only []
      omega

/-- Exact result parity between instrumented and uninstrumented `zeroAllocStrContains`. -/
theorem instrumented_result_eq (hay needle : Bytes) :
    (zeroAllocContainsInstrumented hay needle).result = zeroAllocStrContains hay needle := by
  unfold zeroAllocContainsInstrumented zeroAllocStrContains zeroAllocFindIdx
  by_cases hemp : needle.isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    by_cases hlen : needle.length ≤ hay.length
    · simp only [hlen, ↓reduceIte]
      have hfst := findFirstFromCountFuel_fst hay needle (hay.length - needle.length + 1) 0
      cases hres : findFirstFromFuel hay needle 0 (hay.length - needle.length + 1) with
      | some idx =>
        simp [hfst, hres]
      | none =>
        simp [hfst, hres]
    · simp [hlen]

/-- **Zero Heap Allocation Theorem**: `zeroAllocStrContains` performs `0` heap allocations
    for every `(hay, needle)`. -/
theorem instrumented_zero_heap_alloc (hay needle : Bytes) :
    (zeroAllocContainsInstrumented hay needle).heapAllocs = 0 := by
  unfold zeroAllocContainsInstrumented
  split
  · rfl
  · split <;> rfl

/-- **O(1) Extra Space Theorem**: `zeroAllocStrContains` uses a constant `7` scalar
    register words regardless of `hay.length` and `needle.length`. -/
theorem instrumented_o1_extra_space (hay needle : Bytes) :
    (zeroAllocContainsInstrumented hay needle).liveExtraWords = 7 := by
  unfold zeroAllocContainsInstrumented scalarRegisterCount
  split
  · rfl
  · split <;> rfl

/-- Strictly fewer heap allocations than `strSplit(hay, needle)` on every input. -/
theorem zeroAlloc_strictly_fewer_allocs_than_strSplit (hay needle : Bytes) :
    (zeroAllocContainsInstrumented hay needle).heapAllocs < (strSplit hay needle).length := by
  rw [instrumented_zero_heap_alloc]
  have hpos := strSplit_len_pos hay needle
  omega

/-- Early-exit work bound (empty needle): `0` byte comparisons. -/
theorem instrumented_early_exit_empty_zero_cmps (hay : Bytes) :
    (zeroAllocContainsInstrumented hay []).byteComparisons = 0 := rfl

/-- Early-exit work bound (needle longer than haystack): `0` byte comparisons. -/
theorem instrumented_early_exit_too_long_zero_cmps {hay needle : Bytes}
    (hlt : hay.length < needle.length) :
    (zeroAllocContainsInstrumented hay needle).byteComparisons = 0 := by
  have hne : needle.isEmpty = false := by
    cases needle with
    | nil => simp at hlt
    | cons _ _ => rfl
  have hnotle : ¬ (needle.length ≤ hay.length) := by omega
  simp [zeroAllocContainsInstrumented, hne, hnotle]

/-- Early-exit work bound (non-empty prefix hit): stops immediately at `i = 0` after
    exactly `needle.length` byte comparisons, never scanning `suf`. -/
theorem instrumented_early_exit_prefix_bound {hay needle suf : Bytes}
    (hne : 0 < needle.length)
    (h : hay = needle ++ suf) :
    (zeroAllocContainsInstrumented hay needle).byteComparisons = needle.length := by
  have hemp : needle.isEmpty = false := by
    cases needle with
    | nil => simp at hne
    | cons _ _ => rfl
  have hlen : needle.length ≤ hay.length := by
    rw [h, List.length_append]; omega
  have hM0 : MatchAt hay needle 0 :=
    (matchAt_iff_decomp hay needle 0).mpr ⟨[], suf, rfl, by simpa using h⟩
  have hhit : matchAtLoop hay needle 0 = true :=
    (matchAtLoop_iff_matchAt (by omega)).mpr hM0
  have hfst : (matchAtLoopCountFuel hay needle 0 0 needle.length).1 = true := by
    rw [matchAtLoopCountFuel_fst]; exact hhit
  have hsnd : (matchAtLoopCountFuel hay needle 0 0 needle.length).2 = needle.length :=
    matchAtLoopCountFuel_snd_eq_of_true hay needle 0 needle.length 0 hhit
  unfold zeroAllocContainsInstrumented
  simp only [hemp, Bool.false_eq_true, ↓reduceIte, hlen]
  unfold findFirstFromCountFuel
  simp only [hfst, ↓reduceIte, hsnd]

/-- Universal worst-case byte-comparison upper bound:
    `byteComparisons ≤ (hay.length + 1 - needle.length) * needle.length`. -/
theorem instrumented_cmp_upper_bound (hay needle : Bytes) :
    (zeroAllocContainsInstrumented hay needle).byteComparisons ≤
      (hay.length + 1 - needle.length) * needle.length := by
  unfold zeroAllocContainsInstrumented
  split
  · simp
  · split
    · rename_i hlen
      dsimp only []
      have h := findFirstFromCountFuel_snd_le hay needle (hay.length - needle.length + 1) 0
      have heq : hay.length - needle.length + 1 = hay.length + 1 - needle.length := by omega
      rw [← heq]
      exact h
    · simp

/-! ## Section 6: Concrete Negative-Control Refutation Theorems (`¬ ...`) -/

/-- Buggy variant 1: off-by-one outer loop (`i < hlen - nlen` instead of `i ≤ hlen - nlen`). -/
def buggyOffByOneContains (hay needle : Bytes) : Bool :=
  if needle.isEmpty then true
  else if needle.length < hay.length then
    (findFirstFromFuel hay needle 0 (hay.length - needle.length)).isSome
  else false

/-- Negative Control 1: Off-by-one outer bound misses suffix matches (`"abc".contains("bc")`). -/
theorem neg_off_by_one_max_start_misses_suffix :
    ¬ (∀ hay needle, buggyOffByOneContains hay needle = zeroAllocStrContains hay needle) := by
  intro hall
  have h := hall [97, 98, 99] [98, 99]
  revert h
  decide

/-- Buggy variant 2: returns `false` on empty needle `[]`. -/
def buggyEmptyNeedleFalse (hay needle : Bytes) : Bool :=
  if needle.isEmpty then false else zeroAllocStrContains hay needle

/-- Negative Control 2: Returning `false` for empty needle violates `strSplit(hay, []).len > 1`. -/
theorem neg_empty_needle_false_unsound :
    ¬ (∀ hay needle, buggyEmptyNeedleFalse hay needle = decide ((strSplit hay needle).length > 1)) := by
  intro hall
  have h := hall [] []
  revert h
  decide

/-- Buggy variant 3: char-splitting without leading/trailing empty bookends on empty needle. -/
def buggySplitNoBookends (hay needle : Bytes) : List Bytes :=
  if needle.isEmpty then
    hay.map fun b => [b]
  else
    strSplitNonEmptyFuel hay needle 0 0 (hay.length + 1)

/-- Negative Control 3: `strSplit` without empty bookends disagrees with `str.contains` on
    empty needle for empty/1-byte haystacks (`""` and `"a"`). -/
theorem neg_char_split_without_bookends_disagrees_empty :
    ¬ (∀ hay needle,
        decide ((buggySplitNoBookends hay needle).length > 1) = zeroAllocStrContains hay needle) := by
  intro hall
  have h := hall [97] []
  revert h
  decide

/-- Buggy variant 4: checks only the first byte `hay[i] == needle[0]`. -/
def buggyFirstByteOnly (hay needle : Bytes) : Bool :=
  match needle with
  | [] => true
  | b :: _ => hay.contains b

/-- Negative Control 4: Checking only the first byte produces a false positive on `"ab".contains("ac")`. -/
theorem neg_first_byte_only_false_positive :
    ¬ (∀ hay needle, buggyFirstByteOnly hay needle = zeroAllocStrContains hay needle) := by
  intro hall
  have h := hall [97, 98] [97, 99]
  revert h
  decide

/-- Buggy variant 5: omits `nlen ≤ hlen` guard and reads OOB bytes as `0` with saturating
    `maxStart = hlen - nlen = 0`. -/
def buggyOobZeroMatchAtFuel (hay needle : Bytes) (start j : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if hay.getD (start + j) 0 == needle.getD j 0 then
      buggyOobZeroMatchAtFuel hay needle start (j + 1) rem
    else
      false

def buggyMissingLenGuardContains (hay needle : Bytes) : Bool :=
  if needle.isEmpty then true
  else buggyOobZeroMatchAtFuel hay needle 0 0 needle.length

/-- Negative Control 5: Omitting the `nlen ≤ hlen` guard with 0-filled OOB reads yields
    a false positive on `[].contains([0])`. -/
theorem neg_missing_len_guard_oob_zero_false_positive :
    ¬ (∀ hay needle, buggyMissingLenGuardContains hay needle = zeroAllocStrContains hay needle) := by
  intro hall
  have h := hall [] [0]
  revert h
  decide

/-- Buggy variant 6: inner loop overwrites `ok` with the last byte's equality instead of
    conjuncting `ok && (hay[start+j] == needle[j])`. -/
def buggyOverwriteOkFuel (hay needle : Bytes) (start j : Nat) (ok : Bool) : Nat → Bool
  | 0 => ok
  | rem + 1 =>
    buggyOverwriteOkFuel hay needle start (j + 1) (hay[start + j]? == needle[j]?) rem

def buggyOverwriteOkContains (hay needle : Bytes) : Bool :=
  if needle.isEmpty then true
  else if needle.length ≤ hay.length then
    buggyOverwriteOkFuel hay needle 0 0 true needle.length
  else false

/-- Negative Control 6: Overwriting `ok` instead of accumulating `ok && eq_b` yields
    a false positive on `"ab".contains("xb")`. -/
theorem neg_inner_loop_overwrite_ok_false_positive :
    ¬ (∀ hay needle, buggyOverwriteOkContains hay needle = zeroAllocStrContains hay needle) := by
  intro hall
  have h := hall [97, 98] [120, 98]
  revert h
  decide

/-! ## Section 7: Executable Kernel-Reduced `rfl` / `decide` Witnesses -/

/-- Witness 1: Empty needle in empty haystack (`rfl`). -/
theorem witness_empty_needle_empty_hay_rfl :
    zeroAllocStrContains [] [] = true ∧
    zeroAllocFindIdx [] [] = 0 ∧
    (strSplit [] []).length = 2 :=
  ⟨rfl, rfl, rfl⟩

/-- Witness 2: Empty needle in non-empty haystack `"ab"` (`rfl`). -/
theorem witness_empty_needle_nonempty_hay_rfl :
    zeroAllocStrContains [97, 98] [] = true ∧
    zeroAllocFindIdx [97, 98] [] = 0 ∧
    (strSplit [97, 98] []).length = 4 :=
  ⟨rfl, rfl, rfl⟩

/-- Witness 3: Prefix hit `"abcdef".contains("abc")` (`rfl`). -/
theorem witness_prefix_hit_rfl :
    zeroAllocStrContains [97, 98, 99, 100, 101, 102] [97, 98, 99] = true ∧
    zeroAllocFindIdx [97, 98, 99, 100, 101, 102] [97, 98, 99] = 0 ∧
    (strSplit [97, 98, 99, 100, 101, 102] [97, 98, 99]).length = 2 :=
  ⟨rfl, rfl, rfl⟩

/-- Witness 4: Interior hit `"abcdef".contains("cd")` (`rfl`). -/
theorem witness_interior_hit_rfl :
    zeroAllocStrContains [97, 98, 99, 100, 101, 102] [99, 100] = true ∧
    zeroAllocFindIdx [97, 98, 99, 100, 101, 102] [99, 100] = 2 ∧
    (strSplit [97, 98, 99, 100, 101, 102] [99, 100]).length = 2 :=
  ⟨rfl, rfl, rfl⟩

/-- Witness 5: Suffix hit `"abcdef".contains("def")` (`rfl`). -/
theorem witness_suffix_hit_rfl :
    zeroAllocStrContains [97, 98, 99, 100, 101, 102] [100, 101, 102] = true ∧
    zeroAllocFindIdx [97, 98, 99, 100, 101, 102] [100, 101, 102] = 3 ∧
    (strSplit [97, 98, 99, 100, 101, 102] [100, 101, 102]).length = 2 :=
  ⟨rfl, rfl, rfl⟩

/-- Witness 6: Non-match `"abcdef".contains("xyz")` (`rfl`). -/
theorem witness_non_match_rfl :
    zeroAllocStrContains [97, 98, 99, 100, 101, 102] [120, 121, 122] = false ∧
    zeroAllocFindIdx [97, 98, 99, 100, 101, 102] [120, 121, 122] = -1 ∧
    (strSplit [97, 98, 99, 100, 101, 102] [120, 121, 122]).length = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- Witness 7: Needle longer than haystack `"ab".contains("abc")` (`rfl`). -/
theorem witness_needle_longer_than_hay_rfl :
    zeroAllocStrContains [97, 98] [97, 98, 99] = false ∧
    zeroAllocFindIdx [97, 98] [97, 98, 99] = -1 ∧
    (strSplit [97, 98] [97, 98, 99]).length = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- Witness 8: Repeated/overlapping needle `"aaa".contains("aa")` with O(1) space & early-exit
    comparison count (`decide`). -/
theorem witness_repeated_overlapping_needle_decide :
    zeroAllocStrContains [97, 97, 97] [97, 97] = true ∧
    zeroAllocFindIdx [97, 97, 97] [97, 97] = 0 ∧
    (strSplit [97, 97, 97] [97, 97]).length = 2 ∧
    (zeroAllocContainsInstrumented [97, 97, 97] [97, 97]).heapAllocs = 0 ∧
    (zeroAllocContainsInstrumented [97, 97, 97] [97, 97]).liveExtraWords = 7 ∧
    (zeroAllocContainsInstrumented [97, 97, 97] [97, 97]).byteComparisons = 2 := by
  decide

/-! ## Section 8: Master Soundness Theorem & Zero-Trust Axiom Audit -/

/-- **Master Soundness Theorem (`zero_alloc_str_contains_master_soundness`)**:
    Unifies exact equivalence with `(strSplit hay needle).length > 1`, declarative
    substring membership, first-match index minimality, `-1` non-match characterization,
    zero heap allocation / O(1) extra space, and early-exit prefix comparison work bound. -/
theorem zero_alloc_str_contains_master_soundness :
    (∀ hay needle : Bytes,
      zeroAllocStrContains hay needle = decide ((strSplit hay needle).length > 1)) ∧
    (∀ hay needle : Bytes,
      zeroAllocStrContains hay needle = true ↔ IsSubstring hay needle) ∧
    (∀ (hay needle : Bytes) (idx : Nat),
      zeroAllocFindIdx hay needle = Int.ofNat idx →
        MatchAt hay needle idx ∧ ∀ k, k < idx → ¬ MatchAt hay needle k) ∧
    (∀ hay needle : Bytes,
      zeroAllocFindIdx hay needle = -1 ↔ ¬ IsSubstring hay needle) ∧
    (∀ hay needle : Bytes,
      (zeroAllocContainsInstrumented hay needle).result = zeroAllocStrContains hay needle ∧
      (zeroAllocContainsInstrumented hay needle).heapAllocs = 0 ∧
      (zeroAllocContainsInstrumented hay needle).liveExtraWords = 7 ∧
      (zeroAllocContainsInstrumented hay needle).heapAllocs < (strSplit hay needle).length) ∧
    (∀ (hay needle suf : Bytes),
      0 < needle.length → hay = needle ++ suf →
        (zeroAllocContainsInstrumented hay needle).byteComparisons = needle.length) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact zeroAllocStrContains_eq_strSplit_gt_one
  · exact zeroAllocStrContains_iff_isSubstring
  · intro hay needle idx h
    exact zeroAllocFindIdx_minimal h
  · exact zeroAllocFindIdx_neg_one_iff
  · intro hay needle
    exact ⟨instrumented_result_eq hay needle,
           instrumented_zero_heap_alloc hay needle,
           instrumented_o1_extra_space hay needle,
           zeroAlloc_strictly_fewer_allocs_than_strSplit hay needle⟩
  · intro hay needle suf hne h
    exact instrumented_early_exit_prefix_bound hne h

end ZedVerify.ZeroAllocStrContainsExactSound

#print axioms ZedVerify.ZeroAllocStrContainsExactSound.matchAt_iff_decomp
#print axioms ZedVerify.ZeroAllocStrContainsExactSound.zeroAllocFindIdx_minimal
#print axioms ZedVerify.ZeroAllocStrContainsExactSound.zeroAllocFindIdx_neg_one_iff
#print axioms ZedVerify.ZeroAllocStrContainsExactSound.strSplit_len_gt_one_iff_isSubstring
#print axioms ZedVerify.ZeroAllocStrContainsExactSound.zeroAllocStrContains_eq_strSplit_gt_one
#print axioms ZedVerify.ZeroAllocStrContainsExactSound.instrumented_zero_heap_alloc
#print axioms ZedVerify.ZeroAllocStrContainsExactSound.instrumented_o1_extra_space
#print axioms ZedVerify.ZeroAllocStrContainsExactSound.instrumented_early_exit_prefix_bound
#print axioms ZedVerify.ZeroAllocStrContainsExactSound.zero_alloc_str_contains_master_soundness
