/-!
# Boyer-Moore-Horspool Bad-Character Skip Shift & Search Soundness

Standalone zero-trust Lean 4 formalization (`Init` only, no Mathlib, zero custom
axioms, zero `sorry`/`admit`/`partial`) of the Boyer-Moore-Horspool (BMH)
bad-character skip shift `skip(pat, c)` and full BMH substring search.

Proves:
1. **Shift bounds & progress**: for non-empty `pat`, `1 ≤ skip pat c ≤ pat.length`.
2. **Forward-table equivalence**: imperative left-to-right `buildTable pat` equals
   `skip pat c` pointwise.
3. **Skip safety**: at any valid window `pos` with aligned right-end character
   `c = haystack[pos + pat.length - 1]`, no occurrence exists at `pos < p < pos + skip pat c`.
4. **Earliest-occurrence preservation**: `pos + skip pat c ≤ e` for the earliest
   occurrence `e` whenever no occurrence exists at or before `pos`.
5. **Shift optimality**: whenever `skip pat c < pat.length`, `c` occurs at
   `j = pat.length - 1 - skip pat c < pat.length - 1`.
6. **End-to-end BMH search**: `bmhSearch pat haystack = some pos ↔ IsEarliestOccurrence pat haystack pos`.
7. **Negative controls**: over-shifting by `skip + 1` skips past the earliest
   occurrence, and scanning `pat[pat.length - 1]` produces a zero shift.
-/

namespace W103BmhSearchSoundness

/-! ## 1. Substring Occurrence & Earliest-Occurrence Semantics -/

/-- `pat` occurs in `haystack` starting at index `pos`. -/
def OccursAt {α : Type} (pat haystack : List α) (pos : Nat) : Prop :=
  ∃ (_ : pos + pat.length ≤ haystack.length),
    ∀ i (hi : i < pat.length), haystack[pos + i]'(by omega) = pat[i]'hi

/-- `pos` is the earliest (smallest-index) occurrence of `pat` in `haystack`. -/
def IsEarliestOccurrence {α : Type} (pat haystack : List α) (pos : Nat) : Prop :=
  OccursAt pat haystack pos ∧ ∀ p, p < pos → ¬ OccursAt pat haystack p

theorem isEarliestOccurrence_unique {α : Type} {pat haystack : List α} {p1 p2 : Nat}
    (h1 : IsEarliestOccurrence pat haystack p1)
    (h2 : IsEarliestOccurrence pat haystack p2) : p1 = p2 := by
  rcases h1 with ⟨ho1, hm1⟩
  rcases h2 with ⟨ho2, hm2⟩
  by_cases hlt : p1 < p2
  · exact absurd ho1 (hm2 p1 hlt)
  · by_cases hgt : p2 < p1
    · exact absurd ho2 (hm1 p2 hgt)
    · omega

/-! ## 2. Right-to-Left Window Matcher (`matchAtBool`) -/

/-- Check `pat[0 .. k - 1]` against `haystack[pos .. pos + k - 1]` right-to-left. -/
def matchPrefixBool {α : Type} [DecidableEq α]
    (pat haystack : List α) (pos : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
      if h : k < pat.length ∧ pos + k < haystack.length then
        if haystack[pos + k]'h.2 = pat[k]'h.1 then matchPrefixBool pat haystack pos k
        else false
      else false

/-- Decidable check whether `pat` occurs at `pos` in `haystack`. -/
def matchAtBool {α : Type} [DecidableEq α] (pat haystack : List α) (pos : Nat) : Bool :=
  if pos + pat.length ≤ haystack.length then matchPrefixBool pat haystack pos pat.length
  else false

private theorem matchPrefixBool_eq_true_iff {α : Type} [DecidableEq α]
    (pat haystack : List α) (pos k : Nat)
    (hk : k ≤ pat.length) (hwin : pos + k ≤ haystack.length) :
    matchPrefixBool pat haystack pos k = true ↔
      ∀ i (hi : i < k), haystack[pos + i]'(by omega) = pat[i]'(by omega) := by
  induction k with
  | zero => simp [matchPrefixBool]
  | succ k ih =>
      have hk' : k < pat.length := by omega
      have hposk : pos + k < haystack.length := by omega
      unfold matchPrefixBool
      simp only [hk', hposk, and_self, ↓reduceDIte]
      split
      · rename_i heq
        rw [ih (by omega) (by omega)]
        constructor
        · intro h i hi
          by_cases hik : i = k
          · subst hik; exact heq
          · exact h i (by omega)
        · intro h i hi; exact h i (by omega)
      · rename_i hne
        constructor
        · intro h; cases h
        · intro h; exact absurd (h k (by omega)) hne

theorem matchAtBool_eq_true_iff {α : Type} [DecidableEq α]
    (pat haystack : List α) (pos : Nat) :
    matchAtBool pat haystack pos = true ↔ OccursAt pat haystack pos := by
  unfold matchAtBool OccursAt
  split
  · rename_i hwin
    rw [matchPrefixBool_eq_true_iff pat haystack pos pat.length (Nat.le_refl _) hwin]
    exact ⟨fun h => ⟨hwin, h⟩, fun ⟨_, h⟩ => h⟩
  · rename_i hwin
    constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; exact False.elim (hwin h)

theorem matchAtBool_eq_false_iff {α : Type} [DecidableEq α]
    (pat haystack : List α) (pos : Nat) :
    matchAtBool pat haystack pos = false ↔ ¬ OccursAt pat haystack pos := by
  rw [← matchAtBool_eq_true_iff]
  cases matchAtBool pat haystack pos <;> simp

/-! ## 3. Boyer-Moore-Horspool Bad-Character Skip Shift `skip(pat, c)` -/

/-- Backward scan of `pat[0 .. k - 1]` for the rightmost occurrence of `c`. -/
def skipAux {α : Type} [DecidableEq α] (pat : List α) (c : α) : Nat → Nat
  | 0 => pat.length
  | j + 1 =>
      if h : j < pat.length then
        if pat[j]'h = c then pat.length - 1 - j else skipAux pat c j
      else skipAux pat c j

/-- Boyer-Moore-Horspool bad-character skip shift `skip(pat, c)`.
    Excludes the final index `pat.length - 1` so every shift is `≥ 1`. -/
def skip {α : Type} [DecidableEq α] (pat : List α) (c : α) : Nat :=
  skipAux pat c (pat.length - 1)

private theorem skipAux_bounds {α : Type} [DecidableEq α]
    (pat : List α) (c : α) (hpat : 0 < pat.length) :
    ∀ k (_ : k ≤ pat.length - 1), 1 ≤ skipAux pat c k ∧ skipAux pat c k ≤ pat.length := by
  intro k hk
  induction k with
  | zero => simp only [skipAux]; omega
  | succ j ih =>
      have hj : j < pat.length := by omega
      unfold skipAux
      simp only [hj, ↓reduceDIte]
      split
      · omega
      · exact ih (by omega)

theorem skip_pos {α : Type} [DecidableEq α] (pat : List α) (c : α) (hpat : 0 < pat.length) :
    1 ≤ skip pat c :=
  (skipAux_bounds pat c hpat (pat.length - 1) (Nat.le_refl _)).1

theorem skip_le_length {α : Type} [DecidableEq α] (pat : List α) (c : α) (hpat : 0 < pat.length) :
    skip pat c ≤ pat.length :=
  (skipAux_bounds pat c hpat (pat.length - 1) (Nat.le_refl _)).2

private theorem skipAux_no_match {α : Type} [DecidableEq α] (pat : List α) (c : α) :
    ∀ k (hk : k ≤ pat.length - 1),
      ∀ i (hi : i < k), pat.length - 1 < i + skipAux pat c k → pat[i]'(by omega) ≠ c := by
  intro k hk
  induction k with
  | zero => intro i hi; omega
  | succ j ih =>
      intro i hi hgt
      have hj : j < pat.length := by omega
      unfold skipAux at hgt
      simp only [hj, ↓reduceDIte] at hgt
      split at hgt
      · omega
      · rename_i hne
        by_cases hij : i = j
        · subst hij; exact hne
        · exact ih (by omega) i (by omega) hgt

theorem skip_no_match {α : Type} [DecidableEq α] (pat : List α) (c : α) (i : Nat)
    (hi : i < pat.length - 1) (hgt : pat.length - 1 < i + skip pat c) :
    pat[i]'(by omega) ≠ c :=
  skipAux_no_match pat c (pat.length - 1) (Nat.le_refl _) i hi hgt

private theorem skipAux_witness_lt {α : Type} [DecidableEq α] (pat : List α) (c : α) :
    ∀ k (hk : k ≤ pat.length - 1),
      skipAux pat c k < pat.length →
      ∃ j, ∃ (_ : j < k), j + skipAux pat c k = pat.length - 1 ∧ pat[j]'(by omega) = c := by
  intro k hk hlt
  induction k with
  | zero => simp [skipAux] at hlt
  | succ j ih =>
      have hj : j < pat.length := by omega
      unfold skipAux at hlt ⊢
      simp only [hj, ↓reduceDIte] at hlt ⊢
      split at hlt
      · rename_i heq
        simp only [heq, ↓reduceIte]
        exact ⟨j, by omega, by omega, heq⟩
      · rename_i hne
        simp only [hne, ↓reduceIte]
        rcases ih (by omega) hlt with ⟨j', hj', hsum, hpatj⟩
        exact ⟨j', by omega, hsum, hpatj⟩

/-- Tightness: if `skip pat c < pat.length`, `c` occurs at `pat.length - 1 - skip pat c`. -/
theorem skip_optimal_witness {α : Type} [DecidableEq α] (pat : List α) (c : α)
    (hlt : skip pat c < pat.length) :
    ∃ j, ∃ (_ : j < pat.length - 1),
      j + skip pat c = pat.length - 1 ∧ pat[j]'(by omega) = c :=
  skipAux_witness_lt pat c (pat.length - 1) (Nat.le_refl _) hlt

/-! ## 4. Equivalence with Imperative Forward Table Construction -/

/-- Left-to-right bad-character table: initialize to `pat.length`, overwrite `pat[j] ↦ m - 1 - j`. -/
def buildTableAux {α : Type} [DecidableEq α] (pat : List α) : Nat → α → Nat
  | 0 => fun _ => pat.length
  | j + 1 =>
      let prev := buildTableAux pat j
      if h : j < pat.length then
        fun c => if c = pat[j]'h then pat.length - 1 - j else prev c
      else prev

def buildTable {α : Type} [DecidableEq α] (pat : List α) : α → Nat :=
  buildTableAux pat (pat.length - 1)

private theorem buildTableAux_eq_skipAux {α : Type} [DecidableEq α] (pat : List α) (c : α) :
    ∀ k, buildTableAux pat k c = skipAux pat c k := by
  intro k
  induction k with
  | zero => rfl
  | succ j ih =>
      unfold buildTableAux skipAux
      by_cases h : j < pat.length
      · simp only [h, ↓reduceDIte]
        split
        · rename_i heq
          simp only [heq.symm, ↓reduceIte]
        · rename_i hne
          have hne' : pat[j]'h ≠ c := fun hc => hne hc.symm
          simp only [hne', ↓reduceIte]
          exact ih
      · simp only [h, ↓reduceDIte]; exact ih

theorem buildTable_eq_skip {α : Type} [DecidableEq α] (pat : List α) (c : α) :
    buildTable pat c = skip pat c :=
  buildTableAux_eq_skipAux pat c (pat.length - 1)

/-! ## 5. Main Shift-Safety Theorems -/

/-- **BMH Safe-Shift Theorem**: at valid window `pos`, no occurrence of `pat`
    can start strictly between `pos` and `pos + skip pat (haystack[pos + m - 1])`. -/
theorem skip_safe_no_occurrence_between {α : Type} [DecidableEq α]
    (pat haystack : List α) (pos : Nat)
    (hpat : 0 < pat.length) (hwin : pos + pat.length ≤ haystack.length) :
    ∀ p, pos < p → p < pos + skip pat (haystack[pos + pat.length - 1]'(by omega)) →
      ¬ OccursAt pat haystack p := by
  intro p hlt1 hlt2 hocc
  rcases hocc with ⟨_, hmatch⟩
  have hs_le : skip pat (haystack[pos + pat.length - 1]'(by omega)) ≤ pat.length :=
    skip_le_length pat _ hpat
  have hi_lt : pos + pat.length - 1 - p < pat.length - 1 := by omega
  have hi_pat : pos + pat.length - 1 - p < pat.length := by omega
  have hgt : pat.length - 1 <
      (pos + pat.length - 1 - p) + skip pat (haystack[pos + pat.length - 1]'(by omega)) := by
    omega
  have hne : pat[pos + pat.length - 1 - p]'hi_pat ≠ haystack[pos + pat.length - 1]'(by omega) :=
    skip_no_match pat _ (pos + pat.length - 1 - p) hi_lt hgt
  have hpi : p + (pos + pat.length - 1 - p) = pos + pat.length - 1 := by omega
  have heq : haystack[p + (pos + pat.length - 1 - p)]'(by omega) =
      pat[pos + pat.length - 1 - p]'hi_pat := hmatch (pos + pat.length - 1 - p) hi_pat
  have hc_eq : haystack[pos + pat.length - 1]'(by omega) =
      pat[pos + pat.length - 1 - p]'hi_pat := by
    have : haystack[pos + pat.length - 1]'(by omega) =
        haystack[p + (pos + pat.length - 1 - p)]'(by omega) := by
      congr 1; exact hpi.symm
    exact this.trans heq
  exact hne hc_eq.symm

/-- **Loop Invariant Preservation**: no occurrence exists strictly before `pos + skip pat c`. -/
theorem skip_preserves_no_prior_occurrence {α : Type} [DecidableEq α]
    (pat haystack : List α) (pos : Nat)
    (hpat : 0 < pat.length) (hwin : pos + pat.length ≤ haystack.length)
    (hprior : ∀ p, p < pos → ¬ OccursAt pat haystack p)
    (hcur : ¬ OccursAt pat haystack pos) :
    ∀ p, p < pos + skip pat (haystack[pos + pat.length - 1]'(by omega)) →
      ¬ OccursAt pat haystack p := by
  intro p hp
  by_cases hlt : p < pos
  · exact hprior p hlt
  · by_cases heq : p = pos
    · subst heq; exact hcur
    · exact skip_safe_no_occurrence_between pat haystack pos hpat hwin p (by omega) hp

/-- **Never Skips Past the Earliest Occurrence**: shifting by `skip(pat, c)` lands
    at or before the earliest occurrence `e` of `pat` in `haystack`. -/
theorem skip_never_skips_earliest {α : Type} [DecidableEq α]
    (pat haystack : List α) (pos e : Nat)
    (hpat : 0 < pat.length) (hwin : pos + pat.length ≤ haystack.length)
    (hprior : ∀ p, p < pos → ¬ OccursAt pat haystack p)
    (hcur : ¬ OccursAt pat haystack pos)
    (hearliest : IsEarliestOccurrence pat haystack e) :
    pos + skip pat (haystack[pos + pat.length - 1]'(by omega)) ≤ e := by
  by_cases hle : pos + skip pat (haystack[pos + pat.length - 1]'(by omega)) ≤ e
  · exact hle
  · exact absurd hearliest.1
      (skip_preserves_no_prior_occurrence pat haystack pos hpat hwin hprior hcur e (by omega))

/-! ## 6. Total Executable BMH Search & End-to-End Correctness -/

/-- Structurally recursive BMH search loop with explicit step budget `fuel`. -/
def bmhLoop {α : Type} [DecidableEq α]
    (pat haystack : List α) (hpat : 0 < pat.length) (pos : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
      if hwin : pos + pat.length ≤ haystack.length then
        if matchAtBool pat haystack pos then some pos
        else bmhLoop pat haystack hpat
          (pos + skip pat (haystack[pos + pat.length - 1]'(by omega))) fuel
      else none

/-- Full Boyer-Moore-Horspool substring search returning the earliest match index. -/
def bmhSearch {α : Type} [DecidableEq α] (pat haystack : List α) : Option Nat :=
  if hpat : 0 < pat.length then bmhLoop pat haystack hpat 0 (haystack.length + 1)
  else some 0

private theorem bmhLoop_sound_earliest {α : Type} [DecidableEq α]
    (pat haystack : List α) (hpat : 0 < pat.length) :
    ∀ fuel pos,
      haystack.length - pos < fuel →
      (∀ p, p < pos → ¬ OccursAt pat haystack p) →
      match bmhLoop pat haystack hpat pos fuel with
      | some r => IsEarliestOccurrence pat haystack r
      | none => ∀ p, ¬ OccursAt pat haystack p := by
  intro fuel
  induction fuel with
  | zero => intro pos hfuel; omega
  | succ fuel ih =>
      intro pos hfuel hprior
      unfold bmhLoop
      by_cases hwin : pos + pat.length ≤ haystack.length
      · simp only [hwin, ↓reduceDIte]
        cases hmatch : matchAtBool pat haystack pos
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hcur : ¬ OccursAt pat haystack pos :=
            (matchAtBool_eq_false_iff pat haystack pos).mp hmatch
          have hnext := skip_preserves_no_prior_occurrence pat haystack pos hpat hwin hprior hcur
          have hs : 1 ≤ skip pat (haystack[pos + pat.length - 1]'(by omega)) :=
            skip_pos pat _ hpat
          exact ih (pos + skip pat (haystack[pos + pat.length - 1]'(by omega))) (by omega) hnext
        · simp only [↓reduceIte]
          exact ⟨(matchAtBool_eq_true_iff pat haystack pos).mp hmatch, hprior⟩
      · simp only [hwin, ↓reduceDIte]
        intro p hocc
        by_cases hlt : p < pos
        · exact hprior p hlt hocc
        · rcases hocc with ⟨hpwin, _⟩; omega

theorem bmhSearch_some_earliest {α : Type} [DecidableEq α]
    (pat haystack : List α) {pos : Nat} (h : bmhSearch pat haystack = some pos) :
    IsEarliestOccurrence pat haystack pos := by
  unfold bmhSearch at h
  by_cases hpat : 0 < pat.length
  · simp only [hpat, ↓reduceDIte] at h
    have hloop := bmhLoop_sound_earliest pat haystack hpat (haystack.length + 1) 0
      (by omega) (fun p hp => by omega)
    rw [h] at hloop; exact hloop
  · simp only [hpat, ↓reduceDIte, Option.some.injEq] at h
    subst h
    exact ⟨⟨by omega, fun i hi => by omega⟩, fun p hp => by omega⟩

theorem bmhSearch_none_no_occurrence {α : Type} [DecidableEq α]
    (pat haystack : List α) (h : bmhSearch pat haystack = none) :
    ∀ p, ¬ OccursAt pat haystack p := by
  unfold bmhSearch at h
  by_cases hpat : 0 < pat.length
  · simp only [hpat, ↓reduceDIte] at h
    have hloop := bmhLoop_sound_earliest pat haystack hpat (haystack.length + 1) 0
      (by omega) (fun p hp => by omega)
    rw [h] at hloop; exact hloop
  · simp [hpat] at h

theorem bmhSearch_eq_some_iff_earliest {α : Type} [DecidableEq α]
    (pat haystack : List α) (pos : Nat) :
    bmhSearch pat haystack = some pos ↔ IsEarliestOccurrence pat haystack pos := by
  constructor
  · exact bmhSearch_some_earliest pat haystack
  · intro hearliest
    cases hres : bmhSearch pat haystack with
    | none => exact absurd hearliest.1 (bmhSearch_none_no_occurrence pat haystack hres pos)
    | some r =>
        have hr := bmhSearch_some_earliest pat haystack hres
        rw [isEarliestOccurrence_unique hr hearliest]

theorem bmhSearch_complete {α : Type} [DecidableEq α]
    (pat haystack : List α) {e : Nat} (hocc : OccursAt pat haystack e) :
    ∃ pos, bmhSearch pat haystack = some pos ∧ IsEarliestOccurrence pat haystack pos ∧ pos ≤ e := by
  cases hres : bmhSearch pat haystack with
  | none => exact absurd hocc (bmhSearch_none_no_occurrence pat haystack hres e)
  | some pos =>
      have hearliest := bmhSearch_some_earliest pat haystack hres
      have hle : pos ≤ e := by
        by_cases h : pos ≤ e
        · exact h
        · exact absurd hocc (hearliest.2 e (by omega))
      exact ⟨pos, rfl, hearliest, hle⟩

/-! ## 7. Negative / Necessity Controls & Executable Checks -/

/-- Negative Control 1: Shifting by `skip(pat, c) + 1` skips past the earliest
    occurrence (`pat = "aba"`, `haystack = "xaba"`, `pos = 0`, `e = 1`). -/
theorem neg_control_over_shift_skips_earliest :
    let pat : List UInt8 := [0x61, 0x62, 0x61]
    let haystack : List UInt8 := [0x78, 0x61, 0x62, 0x61]
    let c : UInt8 := haystack[2]'(by decide)
    skip pat c = 1 ∧ IsEarliestOccurrence pat haystack 1 ∧ 1 < 0 + (skip pat c + 1) := by
  refine ⟨by decide, ?_, by decide⟩
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · intro i hi
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  · intro p hp hocc
    have hp0 : p = 0 := by omega
    subst hp0
    have h0 := hocc.2 0 (by decide)
    cases h0

/-- Negative Control 2: Scanning index `pat.length - 1` produces a zero shift. -/
theorem neg_control_including_last_char_breaks_progress :
    let pat : List UInt8 := [0x61, 0x62]
    skipAux pat 0x62 pat.length = 0 ∧ skip pat 0x62 = 2 := by
  decide

theorem test_skip_and_bmhSearch :
    skip ([0x61, 0x62, 0x61] : List UInt8) 0x61 = 2 ∧
    skip ([0x61, 0x62, 0x61] : List UInt8) 0x62 = 1 ∧
    skip ([0x61, 0x62, 0x61] : List UInt8) 0x7a = 3 ∧
    bmhSearch ([0x61, 0x62, 0x61] : List UInt8) [0x78, 0x61, 0x62, 0x61, 0x62, 0x61] = some 1 ∧
    bmhSearch ([0x61, 0x62, 0x61] : List UInt8) [0x61, 0x62, 0x63, 0x64] = none ∧
    bmhSearch ([] : List UInt8) [0x61, 0x62] = some 0 := by
  decide

/-! ## 8. End-to-End Certificate & Zero-Trust Axiom Audit -/

/-- Complete Boyer-Moore-Horspool bad-character skip & search soundness certificate. -/
theorem bmh_search_soundness_certificate :
    (∀ {α : Type} [DecidableEq α] (pat : List α) (c : α),
      0 < pat.length → 1 ≤ skip pat c ∧ skip pat c ≤ pat.length) ∧
    (∀ {α : Type} [DecidableEq α] (pat : List α) (c : α),
      buildTable pat c = skip pat c) ∧
    (∀ {α : Type} [DecidableEq α] (pat haystack : List α) (pos e : Nat)
      (hpat : 0 < pat.length) (hwin : pos + pat.length ≤ haystack.length),
      (∀ p, p < pos → ¬ OccursAt pat haystack p) →
      ¬ OccursAt pat haystack pos →
      IsEarliestOccurrence pat haystack e →
      pos + skip pat (haystack[pos + pat.length - 1]'(by omega)) ≤ e) ∧
    (∀ {α : Type} [DecidableEq α] (pat haystack : List α) (pos : Nat),
      bmhSearch pat haystack = some pos ↔ IsEarliestOccurrence pat haystack pos) :=
  ⟨fun pat c hpat => ⟨skip_pos pat c hpat, skip_le_length pat c hpat⟩,
   fun pat c => buildTable_eq_skip pat c,
   fun pat haystack pos e hpat hwin hprior hcur he =>
     skip_never_skips_earliest pat haystack pos e hpat hwin hprior hcur he,
   fun pat haystack pos => bmhSearch_eq_some_iff_earliest pat haystack pos⟩

/-- info: 'W103BmhSearchSoundness.skip_safe_no_occurrence_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skip_safe_no_occurrence_between

/-- info: 'W103BmhSearchSoundness.skip_never_skips_earliest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skip_never_skips_earliest

/-- info: 'W103BmhSearchSoundness.buildTable_eq_skip' depends on axioms: [propext] -/
#guard_msgs in #print axioms buildTable_eq_skip

/-- info: 'W103BmhSearchSoundness.bmhSearch_eq_some_iff_earliest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bmhSearch_eq_some_iff_earliest

/-- info: 'W103BmhSearchSoundness.bmh_search_soundness_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bmh_search_soundness_certificate

/-- info: 'W103BmhSearchSoundness.neg_control_over_shift_skips_earliest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms neg_control_over_shift_skips_earliest

/-- info: 'W103BmhSearchSoundness.neg_control_including_last_char_breaks_progress' does not depend on any axioms -/
#guard_msgs in #print axioms neg_control_including_last_char_breaks_progress

end W103BmhSearchSoundness
