/-
  Wave 62 — Stage 1 S70 (`0^0 = 1` Power Upper Bound `max(lhi, 1)`),
  S71 (Type-Alias Range Intersection `T[a..b] = [max(lo1,a)..min(hi1,b)]`
  with Empty-Range `E_INVALID_RANGE` Rejection), and
  S72 (`[len lo..hi]` Length-Constraint Checking & Lower-Bound Index Facts)
  Soundness (`verify/lean/Stage1S70S71S72AliasLenPowRangeSound.lean`).

  NOTE ON SCOPE (per `CLAUDE_AUDIT L1`):
  This file is a mechanized Lean 4.36 formal soundness model proof of the Zed
  Stage 1 compiler invariants corresponding to `CLAUDE_AUDIT S70`, `S71`, and `S72`:
    1. S70 (`0^0 = 1` power upper bound):
       Exact integer exponentiation semantics `zpow` matching `checked_pow` in
       `static_range_const.zed` (where `0^0 = 1`), and soundness of the S70-fixed
       interval transfer function `evalPowRange` in `static_range_types.zed`
       using upper bound `max(lhi, 1)` when `0 ≤ llo ≤ lhi ≤ 1` and `rlo ≥ 0`.
       Proves full soundness across all three branches (power-of-2 shift,
       unit-interval base `[0..1]`, and unbounded upper bound), zero-exclusion
       for positive bases (`llo ≥ 1`), and fail-closed `none` on negative or
       open lower bounds.
    2. S71 (type-alias range intersection & `E_INVALID_RANGE` rejection):
       Exact lattice meet `intersectRange` for refining a type alias `T` with
       range `am` by a bracket range `tm` (`[max(lo1, a)..min(hi1, b)]`,
       respecting open half-bounds and exclusive upper bounds), with fail-closed
       `E_INVALID_RANGE` rejection whenever the intersection is empty.
       Proves exact membership biconditional (`contains (a ∩ b) x ↔ contains a x ∧ contains b x`),
       exact emptiness characterization, refinement monotonicity (`subrange`),
       greatest-lower-bound property, commutativity, idempotence, associativity,
       and inductive multi-step alias chain resolution soundness.
    3. S72 (`[len lo..hi]` length-constraint checking & lower-bound index facts):
       Dedicated `LenRange` model separate from integer value ranges, `E_INVALID_RANGE`
       rejection for empty or negative-only length ranges, length-constraint
       checking for literals, variables/calls (fail-closed on unknown length),
       concatenation, and push operations, alias length intersection, `.len`
       value-range extraction (enabling `#divByZero`-free division by `.len`
       when `lo ≥ 1`), and lower-bound index facts proving `#outOfBounds`-free
       indexing whenever `0 ≤ idxR.lo` and `idxR.hi < guaranteedMinLen lr`.
    4. Unified S70 + S71 + S72 `StaticMeta` non-interference & end-to-end
       joint `#outOfBounds`-freedom and `#divByZero`-freedom composition.
    5. Executable negative counterexample refutation suite proving why the
       pre-S70 (`lhi` instead of `max(lhi, 1)`), pre-S71 (alias range overwrite),
       and pre-S72 (using `hi` instead of `lo`, open lower bound, negative index,
       and string-only length check) variants are unsound and reach runtime traps.

  Aligned with the real Stage 1 implementation in:
    - `zed/selfhost/stage1_driver/static_range_types.zed`
      (`eval_bin_meta` `#pow` branch, `MAX_LEN_BND = 1099511627776`)
    - `zed/selfhost/stage1_driver/static_facets.zed`
      (`StaticTypeMeta`, `meta_hi_incl`, `interval_in_range`, `meta_in_range`,
       `#measure`, `extract_type_meta_aliased_with_consts`;
       former helpers apply_rg, apply_brackets were removed/refactored)
    - `zed/selfhost/stage1_driver/static_range_const.zed`
      (`checked_pow` with `exp == 0 -> (true, 1)`)
    - `zed/selfhost/stage1_driver/static_ext_calls.zed`
      (`check_fn_ret_facets` `has_len_range` check)

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib imports).
  Zero trust assumptions: zero `sorry`, zero `admit`, zero `axiom`, zero
  `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`, zero
  `native_decide`, zero `Lean.ofReduceBool`. Verified under
  `lean --trust=0 -DwarningAsError=true` and `leanchecker --fresh`.
-/

namespace ZedVerify.Stage1S70S71S72AliasLenPowRangeSound

/-! ## 1. Core Constants, Errors, and Signed Integer Intervals (`IntRange`) -/

/-- Minimum signed 64-bit integer (`-2^63`), matching `static_facets.zed`. -/
def I64_MIN : Int := -9223372036854775808

/-- Maximum signed 64-bit integer (`2^63 - 1`), matching `static_facets.zed`. -/
def I64_MAX : Int := 9223372036854775807

/-- Maximum built-in collection length bound (`2^40`), matching `MAX_LEN_BND`
    in `static_range_types.zed` and `static_range_eval_ext.zed`. -/
def MAX_LEN_BND : Int := 1099511627776

/-- Static checking diagnostic codes modeled for S70/S71/S72. -/
inductive RangeError where
  | invalidRangeEmpty
  | invalidRangeBound
  | rangeViolation
  | lenViolation
  | unprovedLen
  | aliasDepthExceeded
  deriving DecidableEq, Repr

instance [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .error e1, .error e2 =>
    if h : e1 = e2 then isTrue (by subst h; rfl) else isFalse (by intro heq; cases heq; exact h rfl)
  | .ok a1, .ok a2 =>
    if h : a1 = a2 then isTrue (by subst h; rfl) else isFalse (by intro heq; cases heq; exact h rfl)
  | .error _, .ok _ => isFalse (by intro heq; cases heq)
  | .ok _, .error _ => isFalse (by intro heq; cases heq)

/-- Runtime division outcome for `#divByZero` safety proofs. -/
inductive DivOutcome where
  | ok (q : Int)
  | divByZeroTrap
  deriving DecidableEq, Repr

/-- Checked runtime integer division. -/
def checkedDiv (n d : Int) : DivOutcome :=
  if d == 0 then .divByZeroTrap else .ok (n / d)

theorem checkedDiv_ok_of_ne_zero (n d : Int) (hd : d ≠ 0) :
    checkedDiv n d = .ok (n / d) := by
  unfold checkedDiv
  have hbeq : (d == 0) = false := beq_false_of_ne hd
  simp [hbeq]

/-- Runtime collection indexing outcome for `#outOfBounds` safety proofs. -/
inductive IndexOutcome where
  | ok (idx : Nat)
  | outOfBoundsTrap
  deriving DecidableEq, Repr

/-- Checked runtime indexing against concrete collection length `arrLen`. -/
def runtimeIndex (arrLen : Nat) (idx : Int) : IndexOutcome :=
  if decide (0 ≤ idx) && decide (idx < Int.ofNat arrLen) then
    .ok idx.toNat
  else
    .outOfBoundsTrap

theorem runtimeIndex_ok_of_bounds (arrLen : Nat) (idx : Int)
    (hlo : 0 ≤ idx) (hhi : idx < Int.ofNat arrLen) :
    runtimeIndex arrLen idx = .ok idx.toNat := by
  unfold runtimeIndex
  have hcond : (decide (0 ≤ idx) && decide (idx < Int.ofNat arrLen)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hlo, hhi⟩
  rw [hcond]
  rfl

theorem runtimeIndex_trap_of_neg (arrLen : Nat) (idx : Int) (hneg : idx < 0) :
    runtimeIndex arrLen idx = .outOfBoundsTrap := by
  unfold runtimeIndex
  have hnot : ¬ (0 ≤ idx) := Int.not_le.mpr hneg
  simp [hnot]

theorem runtimeIndex_trap_of_ge (arrLen : Nat) (idx : Int) (hge : Int.ofNat arrLen ≤ idx) :
    runtimeIndex arrLen idx = .outOfBoundsTrap := by
  unfold runtimeIndex
  have hnot : decide (idx < Int.ofNat arrLen) = false :=
    decide_eq_false (Int.not_lt.mpr hge)
  rw [hnot, Bool.and_false]
  rfl

/-- Inclusive integer interval with optional open lower/upper ends, modeling
    `StaticTypeMeta`'s `(range_lo, meta_hi_incl, lo_open, hi_open)` fields
    in `zed/selfhost/stage1_driver/static_facets.zed`. -/
structure IntRange where
  lo : Int
  hi : Int
  loOpen : Bool := false
  hiOpen : Bool := false
  deriving DecidableEq, Repr

/-- Exact semantic membership of integer `x` in interval `r`. -/
def IntRange.contains (r : IntRange) (x : Int) : Bool :=
  (r.loOpen || decide (r.lo ≤ x)) && (r.hiOpen || decide (x ≤ r.hi))

/-- Exact interval inclusion `src ⊆ tgt`, mirroring `meta_in_range` in
    `zed/selfhost/stage1_driver/static_facets.zed`. -/
def IntRange.subrange (src tgt : IntRange) : Bool :=
  (tgt.loOpen || (!src.loOpen && decide (tgt.lo ≤ src.lo))) &&
  (tgt.hiOpen || (!src.hiOpen && decide (src.hi ≤ tgt.hi)))

/-- `true` iff interval `r` is syntactically empty (both bounds closed and `lo > hi`). -/
def IntRange.isEmpty (r : IntRange) : Bool :=
  !r.loOpen && !r.hiOpen && decide (r.hi < r.lo)

/-- `true` iff interval `r` provably excludes `0` (either `0 < lo` with closed
    lower bound, or `hi < 0` with closed upper bound). -/
def IntRange.excludesZero (r : IntRange) : Bool :=
  (!r.loOpen && decide (0 < r.lo)) || (!r.hiOpen && decide (r.hi < 0))

/-- Sound interval join (least upper bound in the interval lattice), mirroring
    `join_meta` in `zed/selfhost/stage1_driver/static_range_eval_ext.zed`. -/
def IntRange.join (a b : IntRange) : IntRange :=
  { lo := if a.lo ≤ b.lo then a.lo else b.lo
    hi := if a.hi ≥ b.hi then a.hi else b.hi
    loOpen := a.loOpen || b.loOpen
    hiOpen := a.hiOpen || b.hiOpen }

/-- Unbounded open-both-sides interval (equivalent to `int`). -/
def IntRange.unbounded : IntRange :=
  { lo := I64_MIN, hi := I64_MAX, loOpen := true, hiOpen := true }

/-- Closed interval constructor `[lo..=hi]`. -/
def IntRange.closed (lo hi : Int) : IntRange :=
  { lo := lo, hi := hi, loOpen := false, hiOpen := false }

/-- Singleton closed interval `[v..=v]`. -/
def IntRange.singleton (v : Int) : IntRange :=
  IntRange.closed v v

/-- Half-open lower-bounded interval `[lo..)` (`lo..`). -/
def IntRange.atLeast (lo : Int) : IntRange :=
  { lo := lo, hi := I64_MAX, loOpen := false, hiOpen := true }

/-- Half-open upper-bounded interval `(..hi]` (`..=hi`). -/
def IntRange.atMost (hi : Int) : IntRange :=
  { lo := I64_MIN, hi := hi, loOpen := true, hiOpen := false }

def IntRange.rawHiIncl (hi : Int) (incl hiOpen : Bool) : Int :=
  if hiOpen || incl then hi else hi - 1

/-- Normalizes raw range bounds `(lo, hi, incl, loOpen, hiOpen)` into an
    inclusive `IntRange` or rejects with `E_INVALID_RANGE` (`.invalidRangeEmpty`),
    mirroring `apply_rg` and `meta_hi_incl` in `static_facets.zed`. -/
def IntRange.fromRawBound (lo hi : Int) (incl loOpen hiOpen : Bool) :
    Except RangeError IntRange :=
  if !(hiOpen || incl) && decide (hi == I64_MIN) then
    .error .invalidRangeEmpty
  else if !loOpen && !hiOpen && decide (IntRange.rawHiIncl hi incl hiOpen < lo) then
    .error .invalidRangeEmpty
  else
    .ok { lo := if loOpen then I64_MIN else lo
          hi := if hiOpen then I64_MAX else IntRange.rawHiIncl hi incl hiOpen
          loOpen := loOpen
          hiOpen := hiOpen }

theorem IntRange.contains_iff (r : IntRange) (x : Int) :
    r.contains x = true ↔
      (r.loOpen = true ∨ r.lo ≤ x) ∧ (r.hiOpen = true ∨ x ≤ r.hi) := by
  simp [IntRange.contains, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

theorem IntRange.contains_closed_iff (lo hi x : Int) :
    (IntRange.closed lo hi).contains x = true ↔ lo ≤ x ∧ x ≤ hi := by
  simp [IntRange.closed, IntRange.contains_iff]

theorem IntRange.contains_singleton_iff (v x : Int) :
    (IntRange.singleton v).contains x = true ↔ x = v := by
  rw [IntRange.singleton, IntRange.contains_closed_iff]
  constructor
  · intro ⟨h1, h2⟩; omega
  · intro h; subst h; omega

theorem IntRange.contains_unbounded (x : Int) :
    IntRange.unbounded.contains x = true := by
  simp [IntRange.unbounded, IntRange.contains]

theorem IntRange.contains_atLeast_iff (lo x : Int) :
    (IntRange.atLeast lo).contains x = true ↔ lo ≤ x := by
  simp [IntRange.atLeast, IntRange.contains_iff]

theorem IntRange.contains_atMost_iff (hi x : Int) :
    (IntRange.atMost hi).contains x = true ↔ x ≤ hi := by
  simp [IntRange.atMost, IntRange.contains_iff]

theorem IntRange.subrange_iff (src tgt : IntRange) :
    src.subrange tgt = true ↔
      (tgt.loOpen = true ∨ (src.loOpen = false ∧ tgt.lo ≤ src.lo)) ∧
      (tgt.hiOpen = true ∨ (src.hiOpen = false ∧ src.hi ≤ tgt.hi)) := by
  simp [IntRange.subrange, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

theorem IntRange.subrange_sound (src tgt : IntRange) (x : Int)
    (hsub : src.subrange tgt = true) (hmem : src.contains x = true) :
    tgt.contains x = true := by
  rw [IntRange.subrange_iff] at hsub
  rw [IntRange.contains_iff] at hmem ⊢
  rcases hsub with ⟨hlo, hhi⟩
  rcases hmem with ⟨hxlo, hxhi⟩
  constructor
  · rcases hlo with hopen | ⟨hsrcOpen, hle⟩
    · exact Or.inl hopen
    · rcases hxlo with hso | hxle
      · rw [hsrcOpen] at hso; cases hso
      · exact Or.inr (Int.le_trans hle hxle)
  · rcases hhi with hopen | ⟨hsrcOpen, hle⟩
    · exact Or.inl hopen
    · rcases hxhi with hso | hxle
      · rw [hsrcOpen] at hso; cases hso
      · exact Or.inr (Int.le_trans hxle hle)

theorem IntRange.subrange_refl (r : IntRange) : r.subrange r = true := by
  rw [IntRange.subrange_iff]
  constructor
  · cases h : r.loOpen
    · exact Or.inr ⟨rfl, Int.le_refl r.lo⟩
    · exact Or.inl rfl
  · cases h : r.hiOpen
    · exact Or.inr ⟨rfl, Int.le_refl r.hi⟩
    · exact Or.inl rfl

theorem IntRange.subrange_trans (a b c : IntRange)
    (hab : a.subrange b = true) (hbc : b.subrange c = true) :
    a.subrange c = true := by
  rw [IntRange.subrange_iff] at hab hbc ⊢
  rcases hab with ⟨habLo, habHi⟩
  rcases hbc with ⟨hbcLo, hbcHi⟩
  constructor
  · rcases hbcLo with hco | ⟨hbo, hle1⟩
    · exact Or.inl hco
    · rcases habLo with hbo2 | ⟨hao, hle2⟩
      · rw [hbo] at hbo2; cases hbo2
      · exact Or.inr ⟨hao, Int.le_trans hle1 hle2⟩
  · rcases hbcHi with hco | ⟨hbo, hle1⟩
    · exact Or.inl hco
    · rcases habHi with hbo2 | ⟨hao, hle2⟩
      · rw [hbo] at hbo2; cases hbo2
      · exact Or.inr ⟨hao, Int.le_trans hle2 hle1⟩

theorem IntRange.isEmpty_iff (r : IntRange) :
    r.isEmpty = true ↔ r.loOpen = false ∧ r.hiOpen = false ∧ r.hi < r.lo := by
  simp [IntRange.isEmpty, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem IntRange.not_isEmpty_iff_inhabited (r : IntRange) :
    r.isEmpty = false ↔ ∃ x : Int, r.contains x = true := by
  constructor
  · intro hne
    cases hlo : r.loOpen <;> cases hhi : r.hiOpen
    · have hle : r.lo ≤ r.hi := by
        by_cases h1 : r.hi < r.lo
        · have he : r.isEmpty = true := by
            rw [IntRange.isEmpty_iff]; exact ⟨hlo, hhi, h1⟩
          rw [he] at hne; cases hne
        · omega
      exact ⟨r.lo, by rw [IntRange.contains_iff]; exact ⟨Or.inr (Int.le_refl _), Or.inr hle⟩⟩
    · exact ⟨r.lo, by rw [IntRange.contains_iff]; exact ⟨Or.inr (Int.le_refl _), Or.inl hhi⟩⟩
    · exact ⟨r.hi, by rw [IntRange.contains_iff]; exact ⟨Or.inl hlo, Or.inr (Int.le_refl _)⟩⟩
    · exact ⟨0, by rw [IntRange.contains_iff]; exact ⟨Or.inl hlo, Or.inl hhi⟩⟩
  · rintro ⟨x, hx⟩
    rw [IntRange.contains_iff] at hx
    rcases hx with ⟨hxlo, hxhi⟩
    cases h : r.isEmpty
    · rfl
    · rw [IntRange.isEmpty_iff] at h
      rcases h with ⟨hlo, hhi, hlt⟩
      rw [hlo] at hxlo; rw [hhi] at hxhi
      simp at hxlo hxhi
      omega

theorem IntRange.excludesZero_sound (r : IntRange) (x : Int)
    (hex : r.excludesZero = true) (hmem : r.contains x = true) :
    x ≠ 0 := by
  rw [IntRange.contains_iff] at hmem
  rcases hmem with ⟨hxlo, hxhi⟩
  simp [IntRange.excludesZero, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hex
  rcases hex with ⟨hlo, hpos⟩ | ⟨hhi, hneg⟩
  · rw [hlo] at hxlo; simp at hxlo; omega
  · rw [hhi] at hxhi; simp at hxhi; omega

theorem IntRange.excludesZero_subrange (src tgt : IntRange)
    (hsub : src.subrange tgt = true) (hex : tgt.excludesZero = true) :
    src.excludesZero = true := by
  rw [IntRange.subrange_iff] at hsub
  simp [IntRange.excludesZero, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hex ⊢
  rcases hsub with ⟨hlo, hhi⟩
  rcases hex with ⟨htlo, hpos⟩ | ⟨hthi, hneg⟩
  · rw [htlo] at hlo; simp at hlo
    exact Or.inl ⟨hlo.1, Int.lt_of_lt_of_le hpos hlo.2⟩
  · rw [hthi] at hhi; simp at hhi
    exact Or.inr ⟨hhi.1, Int.lt_of_le_of_lt hhi.2 hneg⟩

theorem IntRange.fromRawBound_nonempty (lo hi : Int) (incl loOpen hiOpen : Bool)
    (r : IntRange) (hok : IntRange.fromRawBound lo hi incl loOpen hiOpen = .ok r) :
    r.isEmpty = false := by
  unfold IntRange.fromRawBound at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · rename_i hnotempty
      cases hok
      rw [Bool.eq_false_iff]
      intro hemp
      rw [IntRange.isEmpty_iff] at hemp
      rcases hemp with ⟨hloF, hhiF, hlt⟩
      simp only at hloF hhiF hlt
      simp [hloF, hhiF] at hnotempty hlt
      omega

theorem IntRange.fromRawBound_contains_iff (lo hi : Int) (incl loOpen hiOpen : Bool)
    (r : IntRange) (hok : IntRange.fromRawBound lo hi incl loOpen hiOpen = .ok r) (x : Int) :
    r.contains x = true ↔
      (loOpen = true ∨ lo ≤ x) ∧
      (hiOpen = true ∨ (if incl then x ≤ hi else x < hi)) := by
  unfold IntRange.fromRawBound at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · cases hok
      rw [IntRange.contains_iff]
      cases hlo : loOpen <;> cases hhi : hiOpen <;> cases hincl : incl <;>
        simp [IntRange.rawHiIncl] <;> omega

theorem IntRange.fromRawBound_rejects_empty_closed (lo hi : Int) (hlt : hi < lo) :
    IntRange.fromRawBound lo hi true false false = .error .invalidRangeEmpty := by
  unfold IntRange.fromRawBound IntRange.rawHiIncl
  simp [hlt]

theorem IntRange.fromRawBound_rejects_empty_excl (lo hi : Int) (hle : hi ≤ lo) :
    IntRange.fromRawBound lo hi false false false = .error .invalidRangeEmpty := by
  unfold IntRange.fromRawBound IntRange.rawHiIncl
  by_cases hmin : hi = I64_MIN
  · simp [hmin]
  · have hbeq : (hi == I64_MIN) = false := beq_false_of_ne hmin
    have hlt : hi - 1 < lo := by omega
    simp [hbeq, hlt]

/-- Sound interval subtraction `[a.lo - b.hi .. a.hi - b.lo]` (for closed intervals). -/
def evalSubRangeClosed (a b : IntRange) : IntRange :=
  IntRange.closed (a.lo - b.hi) (a.hi - b.lo)

theorem evalSubRangeClosed_sound (a b : IntRange) (x y : Int)
    (haLo : a.loOpen = false) (haHi : a.hiOpen = false)
    (hbLo : b.loOpen = false) (hbHi : b.hiOpen = false)
    (hx : a.contains x = true) (hy : b.contains y = true) :
    (evalSubRangeClosed a b).contains (x - y) = true := by
  rw [IntRange.contains_iff] at hx hy
  rw [evalSubRangeClosed, IntRange.contains_closed_iff]
  simp [haLo, haHi, hbLo, hbHi] at hx hy
  omega

/-! ## 2. S70 — Integer Exponentiation (`zpow`) & Sound Power Interval Transfer (`evalPowRange`) -/

/-- Exact integer exponentiation semantics for non-negative exponents `e : Nat`,
    matching `checked_pow` in `zed/selfhost/stage1_driver/static_range_const.zed`
    where `exp == 0` yields `1` (including `0^0 = 1`). -/
def zpow (base : Int) : Nat → Int
  | 0 => 1
  | n + 1 => base * zpow base n

@[simp] theorem zpow_zero (b : Int) : zpow b 0 = 1 := rfl

@[simp] theorem zpow_succ (b : Int) (n : Nat) : zpow b (n + 1) = b * zpow b n := rfl

theorem zpow_zero_zero : zpow 0 0 = 1 := rfl

theorem zpow_zero_pos (n : Nat) : zpow 0 (n + 1) = 0 := by
  simp [zpow]

theorem zpow_one (n : Nat) : zpow 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [zpow, ih]

theorem zpow_nonneg (b : Int) (hb : 0 ≤ b) (n : Nat) : 0 ≤ zpow b n := by
  induction n with
  | zero => simp [zpow]
  | succ k ih =>
    rw [zpow_succ]
    exact Int.mul_nonneg hb ih

theorem zpow_pos_of_pos (b : Int) (hb : 1 ≤ b) (n : Nat) : 1 ≤ zpow b n := by
  induction n with
  | zero => simp [zpow]
  | succ k ih =>
    rw [zpow_succ]
    have h1 : 1 * 1 ≤ b * zpow b k := by
      have hmul1 : 1 * zpow b k ≤ b * zpow b k :=
        Int.mul_le_mul_of_nonneg_right hb (Int.le_trans (by decide) ih)
      omega
    omega

theorem zpow_le_one_of_unit (b : Int) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (n : Nat) :
    zpow b n ≤ 1 := by
  have hcases : b = 0 ∨ b = 1 := by omega
  rcases hcases with rfl | rfl
  · cases n with
    | zero => decide
    | succ k => rw [zpow_zero_pos]; decide
  · rw [zpow_one]; decide

theorem zpow_unit_bounds (b : Int) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (n : Nat) :
    0 ≤ zpow b n ∧ zpow b n ≤ 1 :=
  ⟨zpow_nonneg b hb0 n, zpow_le_one_of_unit b hb0 hb1 n⟩

theorem zpow_two_eq_natPow (n : Nat) : zpow 2 n = Int.ofNat (2 ^ n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [zpow_succ, ih, Nat.pow_succ]
    have hmul : (2 : Int) * Int.ofNat (2 ^ k) = Int.ofNat (2 * 2 ^ k) := rfl
    rw [hmul, Nat.mul_comm]

theorem zpow_two_mono {m n : Nat} (h : m ≤ n) : zpow 2 m ≤ zpow 2 n := by
  rw [zpow_two_eq_natPow, zpow_two_eq_natPow]
  exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) h)

theorem zpow_two_le_i64_max (n : Nat) (hn : n ≤ 62) : zpow 2 n ≤ I64_MAX := by
  have hle : zpow 2 n ≤ zpow 2 62 := zpow_two_mono hn
  have h62 : zpow 2 62 ≤ I64_MAX := by decide
  exact Int.le_trans hle h62

theorem zpow_mono_exp (b : Int) (hb : 1 ≤ b) {m n : Nat} (h : m ≤ n) :
    zpow b m ≤ zpow b n := by
  induction h with
  | refl => exact Int.le_refl _
  | @step k hmk ih =>
    rw [zpow_succ]
    have hpos : 0 ≤ zpow b k := zpow_nonneg b (by omega) k
    have hmul : 1 * zpow b k ≤ b * zpow b k := Int.mul_le_mul_of_nonneg_right hb hpos
    omega

theorem zpow_mono_base {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    zpow a n ≤ zpow b n := by
  induction n with
  | zero => exact Int.le_refl 1
  | succ k ih =>
    rw [zpow_succ, zpow_succ]
    have hb : 0 ≤ b := Int.le_trans ha hab
    have h1 : a * zpow a k ≤ b * zpow a k :=
      Int.mul_le_mul_of_nonneg_right hab (zpow_nonneg a ha k)
    have h2 : b * zpow a k ≤ b * zpow b k :=
      Int.mul_le_mul_of_nonneg_left ih hb
    exact Int.le_trans h1 h2

theorem zpow_zero_iff (b : Int) (n : Nat) :
    zpow b n = 0 ↔ b = 0 ∧ 0 < n := by
  induction n with
  | zero =>
    simp [zpow]
  | succ k ih =>
    rw [zpow_succ]
    constructor
    · intro h
      have hmul := Int.mul_eq_zero.mp h
      rcases hmul with hb | hk
      · exact ⟨hb, Nat.succ_pos k⟩
      · exact ⟨(ih.mp hk).1, Nat.succ_pos k⟩
    · rintro ⟨rfl, _⟩
      simp

/-- S70-fixed power interval transfer function mirroring `eval_bin_meta` (`#pow`)
    in `zed/selfhost/stage1_driver/static_range_types.zed`:
    - Requires closed non-negative lower bounds on both `l` and `r`.
    - Branch 1: `l = [2..=2]`, closed `r` with `r.lo ≤ r.hi ≤ 62` → `[2^r.lo ..= 2^r.hi]`.
    - Branch 2 (S70 fix): closed `l.hi ≤ 1` → `[if l.lo ≥ 1 then 1 else 0 ..= max l.hi 1]`.
      Using `max l.hi 1` accounts for `0^0 = 1` even when `l = [0..=0]`!
    - Branch 3: general non-negative base → `[if l.lo ≥ 1 then 1 else 0 .. +∞)`. -/
def evalPowRange (l r : IntRange) : Option IntRange :=
  if !l.loOpen && decide (0 ≤ l.lo) && !r.loOpen && decide (0 ≤ r.lo) then
    if !l.hiOpen && !r.hiOpen && decide (l.lo = 2) && decide (l.hi = 2) &&
       decide (r.lo ≤ r.hi) && decide (r.hi ≤ 62) then
      some (IntRange.closed (zpow 2 r.lo.toNat) (zpow 2 r.hi.toNat))
    else if !l.hiOpen && decide (l.hi ≤ 1) then
      let outLo : Int := if 1 ≤ l.lo then 1 else 0
      let outHi : Int := if l.hi ≤ 1 then 1 else l.hi
      some (IntRange.closed outLo outHi)
    else
      let outLo : Int := if 1 ≤ l.lo then 1 else 0
      some { lo := outLo, hi := I64_MAX, loOpen := false, hiOpen := true }
  else
    none

/-- Pre-S70 BUGGY power interval transfer function from `static_range_types.zed`
    line 155, which used `l.hi` instead of `max l.hi 1` in Branch 2. -/
def evalPowRangeBuggy (l r : IntRange) : Option IntRange :=
  if !l.loOpen && decide (0 ≤ l.lo) && !r.loOpen && decide (0 ≤ r.lo) then
    if !l.hiOpen && !r.hiOpen && decide (l.lo = 2) && decide (l.hi = 2) &&
       decide (r.lo ≤ r.hi) && decide (r.hi ≤ 62) then
      some (IntRange.closed (zpow 2 r.lo.toNat) (zpow 2 r.hi.toNat))
    else if !l.hiOpen && decide (l.hi ≤ 1) then
      let outLo : Int := if 1 ≤ l.lo then 1 else 0
      some (IntRange.closed outLo l.hi)
    else
      let outLo : Int := if 1 ≤ l.lo then 1 else 0
      some { lo := outLo, hi := I64_MAX, loOpen := false, hiOpen := true }
  else
    none

/-- Helper: `max l.hi 1 = 1` whenever `l.hi ≤ 1`. -/
theorem max_lhi_one_eq (lhi : Int) (h : lhi ≤ 1) :
    max lhi 1 = 1 := by
  exact Int.max_eq_right h

/-- S70 MAIN SOUNDNESS THEOREM:
    For any base `b ∈ l` and non-negative exponent `e : Nat` with `↑e ∈ r`,
    if `evalPowRange l r = some out`, then `zpow b e ∈ out`. -/
theorem evalPowRange_sound (l r out : IntRange) (b : Int) (e : Nat)
    (hb : l.contains b = true)
    (he : r.contains (Int.ofNat e) = true)
    (heval : evalPowRange l r = some out) :
    out.contains (zpow b e) = true := by
  rw [IntRange.contains_iff] at hb he
  rcases hb with ⟨hblo, hbhi⟩
  rcases he with ⟨helo, hehi⟩
  unfold evalPowRange at heval
  split at heval
  · rename_i hpre
    simp [Bool.and_eq_true, decide_eq_true_eq] at hpre
    rcases hpre with ⟨⟨⟨hlloOpen, hllo0⟩, hrloOpen⟩, hrlo0⟩
    rw [hlloOpen] at hblo; simp at hblo
    rw [hrloOpen] at helo; simp at helo
    have hb0 : 0 ≤ b := Int.le_trans hllo0 hblo
    split at heval
    · rename_i hpow2
      simp [Bool.and_eq_true, decide_eq_true_eq] at hpow2
      rcases hpow2 with ⟨⟨⟨⟨⟨hlhiOpen, hrhiOpen⟩, hllo2⟩, hlhi2⟩, _⟩, _⟩
      rw [hlhiOpen] at hbhi; simp at hbhi
      rw [hrhiOpen] at hehi; simp at hehi
      have hbEq2 : b = 2 := by omega
      subst hbEq2
      cases heval
      rw [IntRange.contains_closed_iff]
      have hloNat : r.lo.toNat ≤ e := by omega
      have hhiNat : e ≤ r.hi.toNat := by omega
      exact ⟨zpow_two_mono hloNat, zpow_two_mono hhiNat⟩
    · split at heval
      · rename_i hunit
        simp [Bool.and_eq_true, decide_eq_true_eq] at hunit
        rcases hunit with ⟨hlhiOpen, hlhi1⟩
        rw [hlhiOpen] at hbhi; simp at hbhi
        have hb1 : b ≤ 1 := Int.le_trans hbhi hlhi1
        cases heval
        rw [IntRange.contains_closed_iff]
        constructor
        · split
          · rename_i hge1
            exact zpow_pos_of_pos b (Int.le_trans hge1 hblo) e
          · exact zpow_nonneg b hb0 e
        · simp [hlhi1]
          exact zpow_le_one_of_unit b hb0 hb1 e
      · cases heval
        rw [IntRange.contains_iff]
        constructor
        · right
          split
          · rename_i hge1
            exact zpow_pos_of_pos b (Int.le_trans hge1 hblo) e
          · exact zpow_nonneg b hb0 e
        · left; rfl
  · cases heval

/-- S70 Positive-Base Zero-Exclusion Theorem:
    When `l` has a closed positive lower bound `l.lo ≥ 1` and `evalPowRange l r = some out`,
    `out` provably excludes `0`, so `zpow b e` is a safe unchecked divisor. -/
theorem evalPowRange_pos_base_excludes_zero (l r out : IntRange)
    (_hloOpen : l.loOpen = false) (hloPos : 1 ≤ l.lo)
    (heval : evalPowRange l r = some out) :
    out.excludesZero = true := by
  unfold evalPowRange at heval
  split at heval
  · split at heval
    · cases heval
      simp only [IntRange.closed, IntRange.excludesZero, Bool.not_false, Bool.true_and,
                 Bool.or_eq_true]
      left
      have h1 : 1 ≤ zpow 2 r.lo.toNat := zpow_pos_of_pos 2 (by decide) r.lo.toNat
      exact decide_eq_true (by omega)
    · split at heval
      · cases heval
        simp only [IntRange.closed, IntRange.excludesZero, Bool.not_false, Bool.true_and,
                   Bool.or_eq_true]
        left
        exact decide_eq_true (by simp)
      · cases heval
        simp only [IntRange.excludesZero, Bool.not_false, Bool.true_and,
                   Bool.or_eq_true]
        left
        exact decide_eq_true (by simp)
  · cases heval

/-- S70 Positive-Base Unchecked Division Safety:
    For any `b ∈ l` (`l.lo ≥ 1`, closed) and `e ∈ r`, `checkedDiv n (zpow b e)` never traps. -/
theorem evalPowRange_pos_base_div_safe (l r out : IntRange) (n b : Int) (e : Nat)
    (hloOpen : l.loOpen = false) (hloPos : 1 ≤ l.lo)
    (hb : l.contains b = true) (he : r.contains (Int.ofNat e) = true)
    (heval : evalPowRange l r = some out) :
    checkedDiv n (zpow b e) = .ok (n / zpow b e) := by
  have hmem := evalPowRange_sound l r out b e hb he heval
  have hex := evalPowRange_pos_base_excludes_zero l r out hloOpen hloPos heval
  have hne := IntRange.excludesZero_sound out (zpow b e) hex hmem
  exact checkedDiv_ok_of_ne_zero n (zpow b e) hne

/-- S70 Fail-Closed on Negative Base Lower Bound. -/
theorem evalPowRange_fail_closed_neg_base (l r : IntRange) (hneg : l.lo < 0) :
    evalPowRange l r = none := by
  unfold evalPowRange
  have hnot : ¬ (0 ≤ l.lo) := Int.not_le.mpr hneg
  simp [hnot]

/-- S70 Fail-Closed on Negative Exponent Lower Bound. -/
theorem evalPowRange_fail_closed_neg_exp (l r : IntRange) (hneg : r.lo < 0) :
    evalPowRange l r = none := by
  unfold evalPowRange
  have hnot : ¬ (0 ≤ r.lo) := Int.not_le.mpr hneg
  simp [hnot]

/-- S70 Fail-Closed on Open Base Lower Bound. -/
theorem evalPowRange_fail_closed_open_base (l r : IntRange) (hopen : l.loOpen = true) :
    evalPowRange l r = none := by
  unfold evalPowRange
  simp [hopen]

/-- S70 Fail-Closed on Open Exponent Lower Bound. -/
theorem evalPowRange_fail_closed_open_exp (l r : IntRange) (hopen : r.loOpen = true) :
    evalPowRange l r = none := by
  unfold evalPowRange
  simp [hopen]

/-- S70 Exactness for `0^0 = 1`: `[0..=0] ** [0..=0]` yields `[0..=1]` which contains `zpow 0 0 = 1`. -/
theorem evalPowRange_zero_zero_sound :
    evalPowRange (IntRange.closed 0 0) (IntRange.closed 0 0) = some (IntRange.closed 0 1) ∧
    (IntRange.closed 0 1).contains (zpow 0 0) = true := by
  decide

/-- S70 Exactness for `[1..=1] ** [0..=100]`: yields singleton `[1..=1]`. -/
theorem evalPowRange_one_singleton (r : IntRange)
    (hrOpen : r.loOpen = false) (hr0 : 0 ≤ r.lo) :
    evalPowRange (IntRange.closed 1 1) r = some (IntRange.closed 1 1) := by
  unfold evalPowRange
  simp [IntRange.closed, hrOpen, hr0]

/-- S70 Exactness for `2 ** [rlo..=rhi]` when `0 ≤ rlo ≤ rhi ≤ 62`:
    both endpoints are attained and fit inside `I64_MAX`. -/
theorem evalPowRange_pow2_endpoints (rlo rhi : Nat) (hle : rlo ≤ rhi) (h62 : rhi ≤ 62) :
    evalPowRange (IntRange.closed 2 2) (IntRange.closed (Int.ofNat rlo) (Int.ofNat rhi)) =
      some (IntRange.closed (zpow 2 rlo) (zpow 2 rhi)) ∧
    zpow 2 rhi ≤ I64_MAX := by
  constructor
  · unfold evalPowRange
    simp only [IntRange.closed]
    simp
    exact ⟨hle, decide_eq_true (by omega)⟩
  · exact zpow_two_le_i64_max rhi h62

/-- S70 Tighter variant when exponent is strictly positive (`r.lo ≥ 1`):
    `0 ** e = 0` for all `e ≥ 1`, so `lhi = 0` is ONLY sound when `r.lo ≥ 1`. -/
def evalPowRangeExpAware (l r : IntRange) : Option IntRange :=
  if !l.loOpen && decide (0 ≤ l.lo) && !r.loOpen && decide (0 ≤ r.lo) then
    if !l.hiOpen && !r.hiOpen && decide (l.lo = 2) && decide (l.hi = 2) &&
       decide (r.lo ≤ r.hi) && decide (r.hi ≤ 62) then
      some (IntRange.closed (zpow 2 r.lo.toNat) (zpow 2 r.hi.toNat))
    else if !l.hiOpen && decide (l.hi ≤ 1) then
      let outLo : Int := if 1 ≤ l.lo then 1 else 0
      let outHi : Int := if 1 ≤ r.lo then l.hi else (if l.hi ≤ 1 then 1 else l.hi)
      some (IntRange.closed outLo outHi)
    else
      let outLo : Int := if 1 ≤ l.lo then 1 else 0
      some { lo := outLo, hi := I64_MAX, loOpen := false, hiOpen := true }
  else
    none

theorem evalPowRangeExpAware_sound (l r out : IntRange) (b : Int) (e : Nat)
    (hb : l.contains b = true) (he : r.contains (Int.ofNat e) = true)
    (heval : evalPowRangeExpAware l r = some out) :
    out.contains (zpow b e) = true := by
  rw [IntRange.contains_iff] at hb he
  rcases hb with ⟨hblo, hbhi⟩
  rcases he with ⟨helo, hehi⟩
  unfold evalPowRangeExpAware at heval
  split at heval
  · rename_i hpre
    simp [Bool.and_eq_true, decide_eq_true_eq] at hpre
    rcases hpre with ⟨⟨⟨hlloOpen, hllo0⟩, hrloOpen⟩, hrlo0⟩
    rw [hlloOpen] at hblo; simp at hblo
    rw [hrloOpen] at helo; simp at helo
    have hb0 : 0 ≤ b := Int.le_trans hllo0 hblo
    split at heval
    · rename_i hpow2
      simp [Bool.and_eq_true, decide_eq_true_eq] at hpow2
      rcases hpow2 with ⟨⟨⟨⟨⟨hlhiOpen, hrhiOpen⟩, hllo2⟩, hlhi2⟩, _⟩, _⟩
      rw [hlhiOpen] at hbhi; simp at hbhi
      rw [hrhiOpen] at hehi; simp at hehi
      have hbEq2 : b = 2 := by omega
      subst hbEq2
      cases heval
      rw [IntRange.contains_closed_iff]
      exact ⟨zpow_two_mono (by omega), zpow_two_mono (by omega)⟩
    · split at heval
      · rename_i hunit
        simp [Bool.and_eq_true, decide_eq_true_eq] at hunit
        rcases hunit with ⟨hlhiOpen, hlhi1⟩
        rw [hlhiOpen] at hbhi; simp at hbhi
        have hb1 : b ≤ 1 := Int.le_trans hbhi hlhi1
        cases heval
        rw [IntRange.contains_closed_iff]
        constructor
        · split
          · rename_i hge1; exact zpow_pos_of_pos b (Int.le_trans hge1 hblo) e
          · exact zpow_nonneg b hb0 e
        · split
          · rename_i hr1
            have hePos : 0 < e := by omega
            cases e with
            | zero => omega
            | succ k =>
              have hcases : b = 0 ∨ b = 1 := by omega
              rcases hcases with rfl | rfl
              · rw [zpow_zero_pos]; omega
              · rw [zpow_one]; omega
          · exact zpow_le_one_of_unit b hb0 hb1 e
      · cases heval
        rw [IntRange.contains_iff]
        constructor
        · right
          split
          · rename_i hge1; exact zpow_pos_of_pos b (Int.le_trans hge1 hblo) e
          · exact zpow_nonneg b hb0 e
        · left; rfl
  · cases heval

/-! ## 3. S71 — Type-Alias Range Intersection (`intersectRange`) & Multi-Step Resolution -/

def intersectLo (am tm : IntRange) : Int :=
  if am.loOpen then tm.lo
  else if tm.loOpen then am.lo
  else if am.lo ≤ tm.lo then tm.lo else am.lo

def intersectHi (am tm : IntRange) : Int :=
  if am.hiOpen then tm.hi
  else if tm.hiOpen then am.hi
  else if am.hi ≤ tm.hi then am.hi else tm.hi

/-- Exact lattice meet (range intersection) for S71:
    Given an alias's existing range `am` and a bracket refinement `tm`, computes
    `[max(am.lo, tm.lo) .. min(am.hi, tm.hi)]` honoring open half-bounds.
    Rejects empty intersections fail-closed with `.error .invalidRangeEmpty`
    (`E_INVALID_RANGE`). -/
def intersectRange (am tm : IntRange) : Except RangeError IntRange :=
  if !(am.loOpen && tm.loOpen) && !(am.hiOpen && tm.hiOpen) &&
     decide (intersectHi am tm < intersectLo am tm) then
    .error .invalidRangeEmpty
  else
    .ok { lo := intersectLo am tm
          hi := intersectHi am tm
          loOpen := am.loOpen && tm.loOpen
          hiOpen := am.hiOpen && tm.hiOpen }

/-- Option-lifted range intersection for merging `Option IntRange` on type aliases:
    - `(none, none) => .ok none`
    - `(some a, none) => .ok (some a)`
    - `(none, some t) => .ok (some t)`
    - `(some a, some t) => (intersectRange a t).map some` -/
def mergeAliasRangeOpt (am tm : Option IntRange) : Except RangeError (Option IntRange) :=
  match am, tm with
  | none, none => .ok none
  | some a, none => .ok (some a)
  | none, some t => .ok (some t)
  | some a, some t =>
    match intersectRange a t with
    | .error e => .error e
    | .ok c => .ok (some c)

/-- Pre-S71 BUGGY alias range merge from `static_facets.zed` lines 333-338:
    overwrites the alias's range `am` with `tm` whenever `tm` is present,
    allowing widening (e.g. `Pos[-5..50]`) and ignoring disjointness (`Byte[300..400]`). -/
def mergeAliasRangeOptBuggy (am tm : Option IntRange) : Except RangeError (Option IntRange) :=
  match tm with
  | some t => .ok (some t)
  | none => .ok am

/-- S71 MAIN SEMANTIC INTERSECTION BICONDITIONAL:
    Whenever `intersectRange a b = .ok c`, `c` contains `x` IF AND ONLY IF
    both `a` and `b` contain `x`. -/
theorem intersectRange_contains_iff (a b c : IntRange)
    (hok : intersectRange a b = .ok c) (x : Int) :
    c.contains x = true ↔ a.contains x = true ∧ b.contains x = true := by
  unfold intersectRange at hok
  split at hok
  · cases hok
  · cases hok
    rw [IntRange.contains_iff, IntRange.contains_iff, IntRange.contains_iff]
    unfold intersectLo intersectHi
    cases haLo : a.loOpen <;> cases hbLo : b.loOpen <;>
    cases haHi : a.hiOpen <;> cases hbHi : b.hiOpen <;>
    simp <;> (try split) <;> (try split) <;> first | exact And.comm | omega

/-- S71 SOUNDNESS COROLLARY (Left & Right Containment). -/
theorem intersectRange_sound (a b c : IntRange) (x : Int)
    (hok : intersectRange a b = .ok c) (hmem : c.contains x = true) :
    a.contains x = true ∧ b.contains x = true :=
  (intersectRange_contains_iff a b c hok x).mp hmem

/-- S71 COMPLETENESS COROLLARY (Both-Contains Implies Intersection-Contains). -/
theorem intersectRange_complete (a b c : IntRange) (x : Int)
    (hok : intersectRange a b = .ok c)
    (ha : a.contains x = true) (hb : b.contains x = true) :
    c.contains x = true :=
  (intersectRange_contains_iff a b c hok x).mpr ⟨ha, hb⟩

/-- S71 Non-Emptiness of Accepted Intersections. -/
theorem intersectRange_ok_nonempty (a b c : IntRange)
    (hok : intersectRange a b = .ok c) :
    c.isEmpty = false := by
  unfold intersectRange at hok
  split at hok
  · cases hok
  · rename_i hne
    cases hok
    rw [Bool.eq_false_iff]
    intro hemp
    rw [IntRange.isEmpty_iff] at hemp
    simp [Bool.and_eq_true, decide_eq_true_eq] at hne
    rcases hemp with ⟨hlo, hhi, hlt⟩
    simp only at hlo hhi hlt
    simp only [Bool.and_eq_false_iff] at hlo hhi
    have hle := hne hlo hhi
    omega

/-- S71 EXACT EMPTINESS CHARACTERIZATION (`E_INVALID_RANGE` Soundness & Completeness):
    `intersectRange a b` returns `.error .invalidRangeEmpty` IF AND ONLY IF
    no integer `x` belongs to both `a` and `b`. -/
theorem intersectRange_error_iff_disjoint (a b : IntRange) :
    intersectRange a b = .error .invalidRangeEmpty ↔
      ∀ x : Int, ¬ (a.contains x = true ∧ b.contains x = true) := by
  constructor
  · intro herr x ⟨ha, hb⟩
    unfold intersectRange at herr
    split at herr
    · rename_i hemp
      simp [Bool.and_eq_true, decide_eq_true_eq] at hemp
      rcases hemp with ⟨⟨hloO, hhiO⟩, hlt⟩
      unfold intersectLo intersectHi at hlt
      rw [IntRange.contains_iff] at ha hb
      cases haLo : a.loOpen <;> cases hbLo : b.loOpen <;>
      cases haHi : a.hiOpen <;> cases hbHi : b.hiOpen <;>
      simp [haLo, hbLo, haHi, hbHi] at hloO hhiO hlt ha hb
      all_goals try (split at hlt <;> try split at hlt <;> omega)
      all_goals omega
    · cases herr
  · intro hdisj
    cases hres : intersectRange a b with
    | error e =>
      unfold intersectRange at hres
      split at hres
      · cases hres; rfl
      · cases hres
    | ok c =>
      have hne := intersectRange_ok_nonempty a b c hres
      rw [IntRange.not_isEmpty_iff_inhabited] at hne
      rcases hne with ⟨x, hx⟩
      exact False.elim (hdisj x ((intersectRange_contains_iff a b c hres x).mp hx))

/-- S71 Refinement Monotonicity (Left): `c = a ∩ b` is always a subrange of `a`. -/
theorem intersectRange_subrange_left (a b c : IntRange)
    (hok : intersectRange a b = .ok c) :
    c.subrange a = true := by
  unfold intersectRange at hok
  split at hok
  · cases hok
  · cases hok
    rw [IntRange.subrange_iff]
    unfold intersectLo intersectHi
    cases haLo : a.loOpen <;> cases hbLo : b.loOpen <;>
    cases haHi : a.hiOpen <;> cases hbHi : b.hiOpen <;>
    simp <;> (try split) <;> (try split) <;> omega

/-- S71 Refinement Monotonicity (Right): `c = a ∩ b` is always a subrange of `b`. -/
theorem intersectRange_subrange_right (a b c : IntRange)
    (hok : intersectRange a b = .ok c) :
    c.subrange b = true := by
  unfold intersectRange at hok
  split at hok
  · cases hok
  · cases hok
    rw [IntRange.subrange_iff]
    unfold intersectLo intersectHi
    cases haLo : a.loOpen <;> cases hbLo : b.loOpen <;>
    cases haHi : a.hiOpen <;> cases hbHi : b.hiOpen <;>
    simp <;> (try split) <;> (try split) <;> omega

/-- S71 Greatest-Lower-Bound (Lattice Meet) Property:
    Any interval `w` that is a subrange of both `a` and `b` is a subrange of `c = a ∩ b`. -/
theorem intersectRange_glb (a b c w : IntRange)
    (hok : intersectRange a b = .ok c)
    (hwa : w.subrange a = true) (hwb : w.subrange b = true) :
    w.subrange c = true := by
  unfold intersectRange at hok
  split at hok
  · cases hok
  · cases hok
    rw [IntRange.subrange_iff] at hwa hwb ⊢
    unfold intersectLo intersectHi
    cases haLo : a.loOpen <;> cases hbLo : b.loOpen <;>
    cases haHi : a.hiOpen <;> cases hbHi : b.hiOpen <;>
    simp_all <;> try (split <;> try split <;> omega) <;> omega

/-- S71 Preservation of `excludesZero` (Left): if the base alias excludes `0`,
    any valid refinement also excludes `0`. -/
theorem intersectRange_preserves_excludesZero_left (a b c : IntRange)
    (hok : intersectRange a b = .ok c) (hex : a.excludesZero = true) :
    c.excludesZero = true :=
  IntRange.excludesZero_subrange c a (intersectRange_subrange_left a b c hok) hex

/-- S71 Preservation of `excludesZero` (Right): if the refinement excludes `0`,
    the intersection also excludes `0`. -/
theorem intersectRange_preserves_excludesZero_right (a b c : IntRange)
    (hok : intersectRange a b = .ok c) (hex : b.excludesZero = true) :
    c.excludesZero = true :=
  IntRange.excludesZero_subrange c b (intersectRange_subrange_right a b c hok) hex

/-- S71 Closed-Interval Exact Formula:
    `[lo1..=hi1] ∩ [lo2..=hi2] = [max lo1 lo2 ..= min hi1 hi2]` when `max lo1 lo2 ≤ min hi1 hi2`. -/
theorem intersectRange_closed_ok (lo1 hi1 lo2 hi2 : Int)
    (hle : max lo1 lo2 ≤ min hi1 hi2) :
    intersectRange (IntRange.closed lo1 hi1) (IntRange.closed lo2 hi2) =
      .ok (IntRange.closed (max lo1 lo2) (min hi1 hi2)) := by
  unfold intersectRange intersectLo intersectHi IntRange.closed
  dsimp only
  have h1 : (if lo1 ≤ lo2 then lo2 else lo1) = max lo1 lo2 := by omega
  have h2 : (if hi1 ≤ hi2 then hi1 else hi2) = min hi1 hi2 := by omega
  simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, h1, h2]
  have hnot : ¬ (min hi1 hi2 < max lo1 lo2) := Int.not_lt.mpr hle
  simp [hnot]

/-- S71 Closed-Interval Empty-Range Rejection:
    `[lo1..=hi1] ∩ [lo2..=hi2] = .error .invalidRangeEmpty` whenever `min hi1 hi2 < max lo1 lo2`. -/
theorem intersectRange_closed_err (lo1 hi1 lo2 hi2 : Int)
    (hlt : min hi1 hi2 < max lo1 lo2) :
    intersectRange (IntRange.closed lo1 hi1) (IntRange.closed lo2 hi2) =
      .error .invalidRangeEmpty := by
  unfold intersectRange intersectLo intersectHi IntRange.closed
  dsimp only
  have h1 : (if lo1 ≤ lo2 then lo2 else lo1) = max lo1 lo2 := by omega
  have h2 : (if hi1 ≤ hi2 then hi1 else hi2) = min hi1 hi2 := by omega
  simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, h1, h2]
  simp [hlt]

/-- S71 Commutativity (Semantic Equivalence & Error Agreement):
    `intersectRange a b` and `intersectRange b a` agree on error vs. ok and
    have identical membership predicates. -/
theorem intersectRange_comm_equiv (a b : IntRange) :
    (intersectRange a b = .error .invalidRangeEmpty ↔
     intersectRange b a = .error .invalidRangeEmpty) ∧
    (∀ c1 c2, intersectRange a b = .ok c1 → intersectRange b a = .ok c2 →
      ∀ x, c1.contains x = c2.contains x) := by
  constructor
  · rw [intersectRange_error_iff_disjoint, intersectRange_error_iff_disjoint]
    constructor <;> intro h x ⟨h1, h2⟩ <;> exact h x ⟨h2, h1⟩
  · intro c1 c2 h1 h2 x
    apply Bool.eq_iff_iff.mpr
    rw [intersectRange_contains_iff a b c1 h1 x, intersectRange_contains_iff b a c2 h2 x]
    exact And.comm

/-- S71 Idempotence on Non-Empty Ranges: `a ∩ a = .ok a` whenever `a.isEmpty = false`. -/
theorem intersectRange_idem (a : IntRange) (hne : a.isEmpty = false) :
    intersectRange a a = .ok a := by
  unfold intersectRange intersectLo intersectHi
  cases hlo : a.loOpen <;> cases hhi : a.hiOpen
  · have hle : a.lo ≤ a.hi := by
      by_cases h1 : a.hi < a.lo
      · have he : a.isEmpty = true := by rw [IntRange.isEmpty_iff]; exact ⟨hlo, hhi, h1⟩
        rw [he] at hne; cases hne
      · omega
    have hnot : ¬ (a.hi < a.lo) := Int.not_lt.mpr hle
    cases a; simp_all
  · cases a; simp_all
  · cases a; simp_all
  · cases a; simp_all

/-- S71 Associativity (3-Level Alias Chain Equivalence):
    `(a ∩ b) ∩ c` and `a ∩ (b ∩ c)` agree on emptiness and exact membership. -/
theorem intersectRange_assoc_equiv (a b c : IntRange) :
    ((do let ab ← intersectRange a b; intersectRange ab c) = .error .invalidRangeEmpty ↔
     (do let bc ← intersectRange b c; intersectRange a bc) = .error .invalidRangeEmpty) ∧
    (∀ r1 r2,
      (do let ab ← intersectRange a b; intersectRange ab c) = .ok r1 →
      (do let bc ← intersectRange b c; intersectRange a bc) = .ok r2 →
      ∀ x, r1.contains x = r2.contains x) := by
  have hL : (do let ab ← intersectRange a b; intersectRange ab c) = .error .invalidRangeEmpty ↔
            ∀ x, ¬ (a.contains x = true ∧ b.contains x = true ∧ c.contains x = true) := by
    cases hab : intersectRange a b with
    | error e =>
      have he : e = .invalidRangeEmpty := by
        unfold intersectRange at hab; split at hab <;> cases hab; rfl
      subst he
      have hdisj := (intersectRange_error_iff_disjoint a b).mp hab
      simp only [Bind.bind, Except.bind, true_iff]
      intro x ⟨ha, hb, _⟩
      exact hdisj x ⟨ha, hb⟩
    | ok ab =>
      simp only [Bind.bind, Except.bind]
      rw [intersectRange_error_iff_disjoint]
      constructor
      · intro h x ⟨ha, hb, hc⟩
        exact h x ⟨(intersectRange_contains_iff a b ab hab x).mpr ⟨ha, hb⟩, hc⟩
      · intro h x ⟨habx, hc⟩
        have ⟨ha, hb⟩ := (intersectRange_contains_iff a b ab hab x).mp habx
        exact h x ⟨ha, hb, hc⟩
  have hR : (do let bc ← intersectRange b c; intersectRange a bc) = .error .invalidRangeEmpty ↔
            ∀ x, ¬ (a.contains x = true ∧ b.contains x = true ∧ c.contains x = true) := by
    cases hbc : intersectRange b c with
    | error e =>
      have he : e = .invalidRangeEmpty := by
        unfold intersectRange at hbc; split at hbc <;> cases hbc; rfl
      subst he
      have hdisj := (intersectRange_error_iff_disjoint b c).mp hbc
      simp only [Bind.bind, Except.bind, true_iff]
      intro x ⟨_, hb, hc⟩
      exact hdisj x ⟨hb, hc⟩
    | ok bc =>
      simp only [Bind.bind, Except.bind]
      rw [intersectRange_error_iff_disjoint]
      constructor
      · intro h x ⟨ha, hb, hc⟩
        exact h x ⟨ha, (intersectRange_contains_iff b c bc hbc x).mpr ⟨hb, hc⟩⟩
      · intro h x ⟨ha, hbcx⟩
        have ⟨hb, hc⟩ := (intersectRange_contains_iff b c bc hbc x).mp hbcx
        exact h x ⟨ha, hb, hc⟩
  constructor
  · rw [hL, hR]
  · intro r1 r2 hr1 hr2 x
    cases hab : intersectRange a b with
    | error e => simp [hab, Bind.bind, Except.bind] at hr1
    | ok ab =>
      simp [hab, Bind.bind, Except.bind] at hr1
      cases hbc : intersectRange b c with
      | error e => simp [hbc, Bind.bind, Except.bind] at hr2
      | ok bc =>
        simp [hbc, Bind.bind, Except.bind] at hr2
        apply Bool.eq_iff_iff.mpr
        rw [intersectRange_contains_iff ab c r1 hr1 x,
            intersectRange_contains_iff a b ab hab x,
            intersectRange_contains_iff a bc r2 hr2 x,
            intersectRange_contains_iff b c bc hbc x]
        exact and_assoc

/-- S71 Option-Lifted Merge Soundness:
    Whenever `mergeAliasRangeOpt am tm = .ok out`, any `x` satisfying `out`
    satisfies both `am` (if present) and `tm` (if present). -/
def optContains (r : Option IntRange) (x : Int) : Bool :=
  match r with
  | none => true
  | some iv => iv.contains x

theorem mergeAliasRangeOpt_contains_iff (am tm out : Option IntRange)
    (hok : mergeAliasRangeOpt am tm = .ok out) (x : Int) :
    optContains out x = true ↔ optContains am x = true ∧ optContains tm x = true := by
  cases am <;> cases tm
  · simp [mergeAliasRangeOpt] at hok; subst hok; simp [optContains]
  · simp [mergeAliasRangeOpt] at hok; subst hok; simp [optContains]
  · simp [mergeAliasRangeOpt] at hok; subst hok; simp [optContains]
  · rename_i a t
    simp [mergeAliasRangeOpt] at hok
    cases hi : intersectRange a t with
    | error e => rw [hi] at hok; cases hok
    | ok c =>
      rw [hi] at hok; cases hok
      simp [optContains]
      exact intersectRange_contains_iff a t c hi x

/-! ### 3.1 Multi-Step Type-Alias Resolution Engine -/

abbrev AliasId := Nat

/-- Type expression for S71 alias range resolution. -/
inductive AliasTypeExpr where
  | primInt (range : Option IntRange)
  | aliasRef (id : AliasId) (refine : Option IntRange)
  deriving DecidableEq, Repr

abbrev AliasTable := List (AliasId × AliasTypeExpr)

def lookupAlias (tbl : AliasTable) (id : AliasId) : Option AliasTypeExpr :=
  match tbl with
  | [] => none
  | (k, v) :: rest => if k == id then some v else lookupAlias rest id

/-- Recursive multi-step alias range resolver mirroring
    `extract_type_meta_aliased_with_consts` (with fuel `d : Nat`).
    Fail-closed: returns `.error .aliasDepthExceeded` when fuel runs out on an
    alias reference, and `.error .invalidRangeEmpty` on any empty intersection. -/
def resolveAliasRange (tbl : AliasTable) (ty : AliasTypeExpr) :
    Nat → Except RangeError (Option IntRange)
  | 0 =>
    match ty with
    | .primInt r => .ok r
    | .aliasRef _ _ => .error .aliasDepthExceeded
  | fuel + 1 =>
    match ty with
    | .primInt r => .ok r
    | .aliasRef id ref =>
      match lookupAlias tbl id with
      | none => .ok ref
      | some rhs =>
        match resolveAliasRange tbl rhs fuel with
        | .error e => .error e
        | .ok baseR => mergeAliasRangeOpt baseR ref

/-- Inductive semantics of satisfying an `AliasTypeExpr` chain within `fuel` steps:
    `x` must satisfy the outer refinement AND recursively satisfy the target alias. -/
def satisfiesAliasChain (tbl : AliasTable) (ty : AliasTypeExpr) (x : Int) : Nat → Prop
  | 0 =>
    match ty with
    | .primInt r => optContains r x = true
    | .aliasRef _ _ => False
  | fuel + 1 =>
    match ty with
    | .primInt r => optContains r x = true
    | .aliasRef id ref =>
      optContains ref x = true ∧
      match lookupAlias tbl id with
      | none => True
      | some rhs => satisfiesAliasChain tbl rhs x fuel

/-- S71 MULTI-STEP ALIAS RESOLUTION SOUNDNESS & COMPLETENESS:
    Whenever `resolveAliasRange tbl ty fuel = .ok out`, an integer `x` belongs
    to `out` IF AND ONLY IF `x` satisfies every constraint along the entire
    alias chain. -/
theorem resolveAliasRange_sound_iff (tbl : AliasTable) (ty : AliasTypeExpr)
    (fuel : Nat) (out : Option IntRange)
    (hok : resolveAliasRange tbl ty fuel = .ok out) (x : Int) :
    optContains out x = true ↔ satisfiesAliasChain tbl ty x fuel := by
  induction fuel generalizing ty out with
  | zero =>
    cases ty with
    | primInt r =>
      simp [resolveAliasRange] at hok; subst hok
      simp [satisfiesAliasChain]
    | aliasRef id ref =>
      simp [resolveAliasRange] at hok
  | succ k ih =>
    cases ty with
    | primInt r =>
      simp [resolveAliasRange] at hok; subst hok
      simp [satisfiesAliasChain]
    | aliasRef id ref =>
      simp [resolveAliasRange] at hok
      cases hlu : lookupAlias tbl id with
      | none =>
        rw [hlu] at hok; cases hok
        simp [satisfiesAliasChain, hlu]
      | some rhs =>
        rw [hlu] at hok
        dsimp only at hok
        cases hrec : resolveAliasRange tbl rhs k with
        | error e => rw [hrec] at hok; cases hok
        | ok baseR =>
          rw [hrec] at hok
          simp only [satisfiesAliasChain, hlu]
          rw [mergeAliasRangeOpt_contains_iff baseR ref out hok x]
          rw [ih rhs baseR hrec]
          exact And.comm

/-- S71 Fail-Closed on Cyclic / Exhausted Alias Chain. -/
theorem resolveAliasRange_cyclic_fails_closed (id : AliasId) (ref : Option IntRange) (fuel : Nat) :
    let tbl : AliasTable := [(id, .aliasRef id ref)]
    resolveAliasRange tbl (.aliasRef id ref) fuel = .error .aliasDepthExceeded := by
  intro tbl
  induction fuel with
  | zero => rfl
  | succ k ih =>
    simp only [resolveAliasRange, tbl, lookupAlias, beq_self_eq_true, ↓reduceIte]
    rw [ih]

/-! ## 4. S72 — `[len lo..hi]` Length-Constraint Checking & Lower-Bound Index Facts -/

/-- Dedicated length range constraint `[len lo..hi]`, kept structurally separate
    from integer value ranges so array/string length bounds never collide with
    element or scalar value bounds. -/
structure LenRange where
  range : IntRange
  deriving DecidableEq, Repr

/-- Well-formedness invariant for a `LenRange`:
    not empty, closed upper bound (if present) is `≥ 0`, and closed lower bound
    (if present) is `≥ 0`. -/
def LenRange.wf (lr : LenRange) : Prop :=
  lr.range.isEmpty = false ∧
  (lr.range.hiOpen = true ∨ 0 ≤ lr.range.hi) ∧
  (lr.range.loOpen = true ∨ 0 ≤ lr.range.lo)

/-- Exact membership of a concrete collection length `n : Nat` in `lr`. -/
def LenRange.containsNat (lr : LenRange) (n : Nat) : Bool :=
  lr.range.contains (Int.ofNat n)

/-- Exact subrange inclusion for length constraints. -/
def LenRange.subrange (src tgt : LenRange) : Bool :=
  src.range.subrange tgt.range

/-- Guaranteed minimum runtime length extractable from `lr` for lower-bound index facts:
    - If `loOpen = true` (e.g. `[len ..=10]`), guaranteed minimum length is `0`.
    - If `loOpen = false` and `lo > 0`, guaranteed minimum length is `lo.toNat`.
    - If `loOpen = false` and `lo ≤ 0`, guaranteed minimum length is `0`. -/
def LenRange.guaranteedMinLen (lr : LenRange) : Nat :=
  if lr.range.loOpen then 0
  else if lr.range.lo ≤ 0 then 0
  else lr.range.lo.toNat

/-- Smart constructor for `[len lo..hi]` matching `E_INVALID_RANGE` rejection:
    1. Normalizes raw `(lo, hi, incl, loOpen, hiOpen)` via `IntRange.fromRawBound`.
    2. Rejects negative-only length ranges (`!hiOpen && hi < 0`) with `E_INVALID_RANGE`
       because no collection can have negative length.
    3. Clamps any negative finite lower bound up to `0` (since `∀ n : Nat, 0 ≤ ↑n`),
       preserving exact membership on all `n : Nat`. -/
def mkLenRange (lo hi : Int) (incl loOpen hiOpen : Bool) : Except RangeError LenRange :=
  match IntRange.fromRawBound lo hi incl loOpen hiOpen with
  | .error e => .error e
  | .ok r =>
    if !r.hiOpen && decide (r.hi < 0) then
      .error .invalidRangeEmpty
    else
      let effLo := if !r.loOpen && decide (r.lo < 0) then 0 else r.lo
      .ok { range := { r with lo := effLo } }

theorem mkLenRange_wf (lo hi : Int) (incl loOpen hiOpen : Bool) (lr : LenRange)
    (hok : mkLenRange lo hi incl loOpen hiOpen = .ok lr) :
    lr.wf := by
  unfold mkLenRange at hok
  cases hfb : IntRange.fromRawBound lo hi incl loOpen hiOpen with
  | error e => rw [hfb] at hok; cases hok
  | ok r =>
    rw [hfb] at hok
    have hne := IntRange.fromRawBound_nonempty lo hi incl loOpen hiOpen r hfb
    dsimp only at hok
    split at hok
    · cases hok
    · rename_i hnotneg
      cases hok
      simp [Bool.and_eq_true, decide_eq_true_eq] at hnotneg
      refine ⟨?_, ?_, ?_⟩
      · rw [Bool.eq_false_iff]
        intro hemp
        rw [IntRange.isEmpty_iff] at hemp
        rcases hemp with ⟨hloF, hhiF, hlt⟩
        simp only at hloF hhiF hlt
        have hhi0 : 0 ≤ r.hi := by
          have := hnotneg hhiF; omega
        by_cases hneg : r.lo < 0
        · simp [hloF, hneg] at hlt; omega
        · simp [hloF, hneg] at hlt
          have he : r.isEmpty = true := by
            rw [IntRange.isEmpty_iff]; exact ⟨hloF, hhiF, hlt⟩
          rw [he] at hne; cases hne
      · cases hhiF : r.hiOpen
        · right; have := hnotneg hhiF; omega
        · left; rfl
      · cases hloF : r.loOpen
        · right
          by_cases hneg : r.lo < 0
          · simp [hneg]
          · simp [hneg]; omega
        · left; rfl

theorem mkLenRange_containsNat_iff (lo hi : Int) (incl loOpen hiOpen : Bool) (lr : LenRange)
    (hok : mkLenRange lo hi incl loOpen hiOpen = .ok lr) (n : Nat) :
    lr.containsNat n = true ↔
      (loOpen = true ∨ lo ≤ Int.ofNat n) ∧
      (hiOpen = true ∨ (if incl then Int.ofNat n ≤ hi else Int.ofNat n < hi)) := by
  unfold mkLenRange at hok
  cases hfb : IntRange.fromRawBound lo hi incl loOpen hiOpen with
  | error e => rw [hfb] at hok; cases hok
  | ok r =>
    rw [hfb] at hok
    dsimp only at hok
    split at hok
    · cases hok
    · cases hok
      have hspec := IntRange.fromRawBound_contains_iff lo hi incl loOpen hiOpen r hfb (Int.ofNat n)
      rw [← hspec]
      simp only [LenRange.containsNat, IntRange.contains_iff]
      have hn0 : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
      cases hlo : r.loOpen
      · by_cases hneg : r.lo < 0
        · simp [hneg]; omega
        · simp [hneg]
      · simp

theorem mkLenRange_rejects_negative_only (lo hi : Int) (hhiNeg : hi < 0) :
    mkLenRange lo hi true false false = .error .invalidRangeEmpty := by
  unfold mkLenRange IntRange.fromRawBound IntRange.rawHiIncl
  by_cases hlt : hi < lo
  · simp [hlt]
  · simp [hlt, hhiNeg]

/-- S72 Guaranteed Minimum Length Soundness:
    Every concrete length `n : Nat` satisfying `lr` is `≥ lr.guaranteedMinLen`. -/
theorem LenRange.guaranteedMinLen_sound (lr : LenRange) (n : Nat)
    (hmem : lr.containsNat n = true) :
    lr.guaranteedMinLen ≤ n := by
  unfold LenRange.guaranteedMinLen
  rw [LenRange.containsNat, IntRange.contains_iff] at hmem
  rcases hmem with ⟨hlo, _⟩
  cases hopen : lr.range.loOpen
  · rw [hopen] at hlo; simp at hlo
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · exact Nat.zero_le n
    · omega
  · simp only [↓reduceIte]; exact Nat.zero_le n

/-- S72 Lower-Bound Index Fact Predicate:
    `provenIndexInBounds idxR arrLen` holds iff:
    1. `arrLen = some lr`,
    2. `idxR` has a closed lower bound `≥ 0`,
    3. `idxR` has a closed upper bound strictly less than `lr.guaranteedMinLen`. -/
def provenIndexInBounds (idxR : IntRange) (arrLen : Option LenRange) : Bool :=
  match arrLen with
  | none => false
  | some lr =>
    !idxR.loOpen && decide (0 ≤ idxR.lo) &&
    !idxR.hiOpen && decide (idxR.hi < Int.ofNat lr.guaranteedMinLen)

/-- Pre-S72 BUGGY index bounds check that erroneously uses `lr.range.hi` (the upper
    bound of the length range) instead of `lr.guaranteedMinLen` (the lower bound). -/
def provenIndexInBoundsBuggyHi (idxR : IntRange) (arrLen : Option LenRange) : Bool :=
  match arrLen with
  | none => false
  | some lr =>
    !idxR.loOpen && decide (0 ≤ idxR.lo) &&
    !idxR.hiOpen && !lr.range.hiOpen && decide (idxR.hi < lr.range.hi)

/-- S72 MAIN LOWER-BOUND INDEX SOUNDNESS THEOREM:
    If collection `xs` has concrete length `actualLen` satisfying `lr`,
    index `idx` satisfies `idxR`, and `provenIndexInBounds idxR (some lr) = true`,
    then `0 ≤ idx < actualLen` and `runtimeIndex actualLen idx = .ok idx.toNat`
    (guaranteed `#outOfBounds`-free!). -/
theorem provenIndexInBounds_no_oob_trap (lr : LenRange) (idxR : IntRange)
    (actualLen : Nat) (idx : Int)
    (hlen : lr.containsNat actualLen = true)
    (hidx : idxR.contains idx = true)
    (hchk : provenIndexInBounds idxR (some lr) = true) :
    0 ≤ idx ∧ idx < Int.ofNat actualLen ∧
    runtimeIndex actualLen idx = .ok idx.toNat := by
  simp [provenIndexInBounds, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hloO, hlo0⟩, hhiO⟩, hhiLt⟩
  rw [IntRange.contains_iff] at hidx
  rcases hidx with ⟨hidxLo, hidxHi⟩
  rw [hloO] at hidxLo; simp at hidxLo
  rw [hhiO] at hidxHi; simp at hidxHi
  have hmin : lr.guaranteedMinLen ≤ actualLen :=
    LenRange.guaranteedMinLen_sound lr actualLen hlen
  have hminInt : Int.ofNat lr.guaranteedMinLen ≤ Int.ofNat actualLen :=
    Int.ofNat_le.mpr hmin
  have h0 : 0 ≤ idx := Int.le_trans hlo0 hidxLo
  have hlt : idx < Int.ofNat actualLen :=
    Int.lt_of_le_of_lt hidxHi (Int.lt_of_lt_of_le hhiLt hminInt)
  exact ⟨h0, hlt, runtimeIndex_ok_of_bounds actualLen idx h0 hlt⟩

/-- S72 Open-Lower-Bound Fail-Closed Theorem:
    When `lr.range.loOpen = true` (e.g. `[len ..=10]`), `guaranteedMinLen = 0`,
    so NO non-empty index interval `idxR` can ever be proven in-bounds from `lr` alone. -/
theorem provenIndexInBounds_open_lo_rejects (lr : LenRange) (idxR : IntRange)
    (hopen : lr.range.loOpen = true) (hne : idxR.isEmpty = false) :
    provenIndexInBounds idxR (some lr) = false := by
  unfold provenIndexInBounds LenRange.guaranteedMinLen
  simp [hopen]
  cases hlo : idxR.loOpen <;> cases hhi : idxR.hiOpen <;> simp
  intro h0
  have hle : idxR.lo ≤ idxR.hi := by
    by_cases h1 : idxR.hi < idxR.lo
    · have he : idxR.isEmpty = true := by rw [IntRange.isEmpty_iff]; exact ⟨hlo, hhi, h1⟩
      rw [he] at hne; cases hne
    · omega
  omega

/-- S72 Unknown-Length Fail-Closed Theorem:
    When no length constraint is known (`none`), `provenIndexInBounds` is always `false`. -/
theorem provenIndexInBounds_none_rejects (idxR : IntRange) :
    provenIndexInBounds idxR none = false := rfl

/-- S72 Negative-Index Fail-Closed Theorem:
    When `idxR.lo < 0`, `provenIndexInBounds` is always `false`. -/
theorem provenIndexInBounds_neg_idx_rejects (idxR : IntRange) (arrLen : Option LenRange)
    (hneg : idxR.lo < 0) :
    provenIndexInBounds idxR arrLen = false := by
  cases arrLen with
  | none => rfl
  | some lr =>
    unfold provenIndexInBounds
    have hnot : ¬ (0 ≤ idxR.lo) := Int.not_le.mpr hneg
    simp [hnot]

/-- S72 Monotonicity of Index Safety under Index Narrowing:
    If `idxSub ⊆ idxR` and `idxR` is proven in-bounds, then `idxSub` is also proven in-bounds. -/
theorem provenIndexInBounds_mono_idx (idxSub idxR : IntRange) (arrLen : Option LenRange)
    (hsub : idxSub.subrange idxR = true)
    (hchk : provenIndexInBounds idxR arrLen = true) :
    provenIndexInBounds idxSub arrLen = true := by
  cases arrLen with
  | none => simp [provenIndexInBounds] at hchk
  | some lr =>
    simp [provenIndexInBounds, Bool.and_eq_true, decide_eq_true_eq] at hchk ⊢
    rw [IntRange.subrange_iff] at hsub
    rcases hchk with ⟨⟨⟨hloO, hlo0⟩, hhiO⟩, hhiLt⟩
    rcases hsub with ⟨hsubLo, hsubHi⟩
    rw [hloO] at hsubLo; simp at hsubLo
    rw [hhiO] at hsubHi; simp at hsubHi
    exact ⟨⟨⟨hsubLo.1, Int.le_trans hlo0 hsubLo.2⟩, hsubHi.1⟩,
           Int.lt_of_le_of_lt hsubHi.2 hhiLt⟩

/-- S72 Monotonicity of Index Safety under Length Tightening:
    If `lrSub ⊆ lr` (length constraint is narrowed, e.g. via alias intersection)
    and `idxR` is proven in-bounds for `lr`, then `idxR` remains proven in-bounds for `lrSub`. -/
theorem provenIndexInBounds_mono_len (idxR : IntRange) (lrSub lr : LenRange)
    (hsub : lrSub.subrange lr = true)
    (hchk : provenIndexInBounds idxR (some lr) = true) :
    provenIndexInBounds idxR (some lrSub) = true := by
  simp [provenIndexInBounds, Bool.and_eq_true, decide_eq_true_eq] at hchk ⊢
  rcases hchk with ⟨⟨⟨hloO, hlo0⟩, hhiO⟩, hhiLt⟩
  refine ⟨⟨⟨hloO, hlo0⟩, hhiO⟩, ?_⟩
  have hminLe : lr.guaranteedMinLen ≤ lrSub.guaranteedMinLen := by
    unfold LenRange.guaranteedMinLen
    rw [LenRange.subrange, IntRange.subrange_iff] at hsub
    rcases hsub with ⟨hsubLo, _⟩
    cases hopen : lr.range.loOpen
    · rw [hopen] at hsubLo; simp at hsubLo
      rcases hsubLo with ⟨hsubOpen, hle⟩
      simp [hsubOpen]
      split
      · exact Nat.zero_le _
      · rename_i hpos
        have hposSub : ¬ (lrSub.range.lo ≤ 0) := by omega
        simp [hposSub]
        omega
    · exact Nat.zero_le _
  have hminInt : Int.ofNat lr.guaranteedMinLen ≤ Int.ofNat lrSub.guaranteedMinLen :=
    Int.ofNat_le.mpr hminLe
  exact Int.lt_of_lt_of_le hhiLt hminInt

/-! ### 4.1 S72 Length-Constraint Checking (`checkLenLiteral`, `checkLenMeta`, Concat/Push, `.len`) -/

/-- Checks a concrete literal (string, array, or bytes) of length `n` against
    optional target length constraint `tgt`. -/
def checkLenLiteral (n : Nat) (tgt : Option LenRange) : Except RangeError Unit :=
  match tgt with
  | none => .ok ()
  | some lr =>
    if lr.containsNat n then .ok () else .error .lenViolation

theorem checkLenLiteral_sound (n : Nat) (lr : LenRange)
    (hok : checkLenLiteral n (some lr) = .ok ()) :
    lr.containsNat n = true := by
  simp only [checkLenLiteral] at hok
  split at hok
  · assumption
  · cases hok

theorem checkLenLiteral_rejects_violation (n : Nat) (lr : LenRange)
    (hbad : lr.containsNat n = false) :
    checkLenLiteral n (some lr) = .error .lenViolation := by
  unfold checkLenLiteral
  simp [hbad]

/-- Checks an expression with static length metadata `src` against target `tgt`.
    Fail-closed: returns `.error .unprovedLen` if `tgt = some _` and `src = none`. -/
def checkLenMeta (src tgt : Option LenRange) : Except RangeError Unit :=
  match tgt with
  | none => .ok ()
  | some tlr =>
    match src with
    | none => .error .unprovedLen
    | some slr =>
      if slr.subrange tlr then .ok () else .error .lenViolation

theorem checkLenMeta_sound (slr tlr : LenRange) (n : Nat)
    (hok : checkLenMeta (some slr) (some tlr) = .ok ())
    (hmem : slr.containsNat n = true) :
    tlr.containsNat n = true := by
  simp only [checkLenMeta] at hok
  split at hok
  · rename_i hsub
    exact IntRange.subrange_sound slr.range tlr.range (Int.ofNat n) hsub hmem
  · cases hok

theorem checkLenMeta_fail_closed_unknown (tlr : LenRange) :
    checkLenMeta none (some tlr) = .error .unprovedLen := rfl

/-- Expression kind for modeling the pre-S72 string-only length check bug
    (`static_ext_calls.zed` lines 440-448) vs. the S72 uniform collection check. -/
inductive CollKind where
  | strLit
  | arrLit
  | bytesLit
  deriving DecidableEq, Repr

/-- Pre-S72 BUGGY length check: only validates `#string` literals and silently
    accepts `#array` and `#bytes` literals regardless of length. -/
def checkLenLiteralBuggyStringOnly (kind : CollKind) (n : Nat) (tgt : Option LenRange) :
    Except RangeError Unit :=
  match kind with
  | .strLit => checkLenLiteral n tgt
  | .arrLit => .ok ()
  | .bytesLit => .ok ()

/-- S72 Uniform length check: validates string, array, and bytes literals uniformly. -/
def checkLenLiteralUniform (_kind : CollKind) (n : Nat) (tgt : Option LenRange) :
    Except RangeError Unit :=
  checkLenLiteral n tgt

theorem checkLenLiteralUniform_sound (kind : CollKind) (n : Nat) (lr : LenRange)
    (hok : checkLenLiteralUniform kind n (some lr) = .ok ()) :
    lr.containsNat n = true :=
  checkLenLiteral_sound n lr hok

/-- S72 Length-Range Intersection for Type-Alias Refinement (`T[len a..b]`):
    intersects two `LenRange` constraints and rejects disjoint length ranges
    with `.error .invalidRangeEmpty` (`E_INVALID_RANGE`). -/
def intersectLenRange (a b : LenRange) : Except RangeError LenRange :=
  match intersectRange a.range b.range with
  | .error e => .error e
  | .ok c =>
    if !c.hiOpen && decide (c.hi < 0) then
      .error .invalidRangeEmpty
    else
      let effLo := if !c.loOpen && decide (c.lo < 0) then 0 else c.lo
      .ok { range := { c with lo := effLo } }

theorem intersectLenRange_containsNat_iff (a b c : LenRange)
    (hok : intersectLenRange a b = .ok c) (n : Nat) :
    c.containsNat n = true ↔ a.containsNat n = true ∧ b.containsNat n = true := by
  unfold intersectLenRange at hok
  cases hi : intersectRange a.range b.range with
  | error e => rw [hi] at hok; cases hok
  | ok r =>
    rw [hi] at hok
    dsimp only at hok
    split at hok
    · cases hok
    · cases hok
      have hspec := intersectRange_contains_iff a.range b.range r hi (Int.ofNat n)
      simp only [LenRange.containsNat]
      rw [← hspec]
      simp only [IntRange.contains_iff]
      have hn0 : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
      cases hlo : r.loOpen
      · by_cases hneg : r.lo < 0
        · simp [hneg]; omega
        · simp [hneg]
      · simp

theorem intersectLenRange_wf (a b c : LenRange)
    (hok : intersectLenRange a b = .ok c) :
    c.wf := by
  unfold intersectLenRange at hok
  cases hi : intersectRange a.range b.range with
  | error e => rw [hi] at hok; cases hok
  | ok r =>
    rw [hi] at hok
    have hne := intersectRange_ok_nonempty a.range b.range r hi
    dsimp only at hok
    split at hok
    · cases hok
    · rename_i hnotneg
      cases hok
      simp [Bool.and_eq_true, decide_eq_true_eq] at hnotneg
      refine ⟨?_, ?_, ?_⟩
      · rw [Bool.eq_false_iff]
        intro hemp
        rw [IntRange.isEmpty_iff] at hemp
        rcases hemp with ⟨hloF, hhiF, hlt⟩
        simp only at hloF hhiF hlt
        have hhi0 : 0 ≤ r.hi := by have := hnotneg hhiF; omega
        by_cases hneg : r.lo < 0
        · simp [hloF, hneg] at hlt; omega
        · simp [hloF, hneg] at hlt
          have he : r.isEmpty = true := by rw [IntRange.isEmpty_iff]; exact ⟨hloF, hhiF, hlt⟩
          rw [he] at hne; cases hne
      · cases hhiF : r.hiOpen
        · right; have := hnotneg hhiF; omega
        · left; rfl
      · cases hloF : r.loOpen
        · right
          by_cases hneg : r.lo < 0
          · simp [hneg]
          · simp [hneg]; omega
        · left; rfl

/-- S72 Length Transfer for Concatenation `xs ++ ys`:
    `[lo1 + lo2 .. hi1 + hi2]` with open-bound propagation. -/
def evalConcatLen (a b : LenRange) : LenRange :=
  let loOpen := a.range.loOpen && b.range.loOpen
  let lo := (if a.range.loOpen then 0 else if a.range.lo < 0 then 0 else a.range.lo) +
            (if b.range.loOpen then 0 else if b.range.lo < 0 then 0 else b.range.lo)
  let hiOpen := a.range.hiOpen || b.range.hiOpen
  let hi := if hiOpen then MAX_LEN_BND else a.range.hi + b.range.hi
  { range := { lo := lo, hi := hi, loOpen := loOpen, hiOpen := hiOpen } }

theorem evalConcatLen_sound (a b : LenRange) (n m : Nat)
    (ha : a.containsNat n = true) (hb : b.containsNat m = true) :
    (evalConcatLen a b).containsNat (n + m) = true := by
  rw [LenRange.containsNat, IntRange.contains_iff] at ha hb ⊢
  unfold evalConcatLen
  rcases ha with ⟨haLo, haHi⟩
  rcases hb with ⟨hbLo, hbHi⟩
  constructor
  · right
    have hn0 : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
    have hm0 : (0 : Int) ≤ Int.ofNat m := Int.natCast_nonneg m
    have hsum : Int.ofNat (n + m) = Int.ofNat n + Int.ofNat m := Int.natCast_add n m
    rw [hsum]
    cases h1 : a.range.loOpen <;> cases h2 : b.range.loOpen <;>
    simp [h1, h2] at haLo hbLo ⊢
    · split <;> split <;> omega
    · split <;> omega
    · split <;> omega
    · omega
  · cases h1 : a.range.hiOpen <;> cases h2 : b.range.hiOpen <;>
    simp [h1, h2] at haHi hbHi ⊢
    have hsum : Int.ofNat (n + m) = Int.ofNat n + Int.ofNat m := Int.natCast_add n m
    omega

/-- S72 Length Transfer for `xs.push(v)`:
    `[max(0, lo) + 1 .. hi + 1]` (always guaranteed `guaranteedMinLen ≥ 1`!). -/
def evalPushLen (a : LenRange) : LenRange :=
  let baseLo := if a.range.loOpen || decide (a.range.lo < 0) then 0 else a.range.lo
  let hi := if a.range.hiOpen then MAX_LEN_BND else a.range.hi + 1
  { range := { lo := baseLo + 1, hi := hi, loOpen := false, hiOpen := a.range.hiOpen } }

theorem evalPushLen_sound (a : LenRange) (n : Nat)
    (ha : a.containsNat n = true) :
    (evalPushLen a).containsNat (n + 1) = true := by
  rw [LenRange.containsNat, IntRange.contains_iff] at ha ⊢
  unfold evalPushLen
  rcases ha with ⟨haLo, haHi⟩
  have hsum : Int.ofNat (n + 1) = Int.ofNat n + 1 := Int.natCast_add n 1
  rw [hsum]
  constructor
  · right
    cases hlo : a.range.loOpen
    · rw [hlo] at haLo; simp at haLo
      by_cases hneg : a.range.lo < 0
      · simp [hneg]; omega
      · simp [hneg]; omega
    · simp; omega
  · cases hhi : a.range.hiOpen
    · rw [hhi] at haHi; simp at haHi
      right; simp; omega
    · left; simp

theorem evalPushLen_guarantees_index_zero (a : LenRange) :
    provenIndexInBounds (IntRange.singleton 0) (some (evalPushLen a)) = true := by
  unfold provenIndexInBounds evalPushLen LenRange.guaranteedMinLen
  simp [IntRange.singleton, IntRange.closed]
  cases hlo : a.range.loOpen
  · by_cases hneg : a.range.lo < 0
    · simp [hneg]
    · simp [hneg]
      have hpos : ¬ (a.range.lo + 1 ≤ 0) := by omega
      simp [hpos]; omega
  · simp

/-- S72 `.len` Field Value-Range Extraction:
    Given optional length constraint `arrLen`, extracts the integer value interval
    for `xs.len` (bounded above by `MAX_LEN_BND`), strictly refining `[0..=MAX_LEN_BND]`
    whenever `arrLen = some lr`. -/
def evalLenFieldRange (arrLen : Option LenRange) : IntRange :=
  match arrLen with
  | none => IntRange.closed 0 MAX_LEN_BND
  | some lr =>
    let lo : Int := Int.ofNat lr.guaranteedMinLen
    let hi : Int := if lr.range.hiOpen then MAX_LEN_BND else min lr.range.hi MAX_LEN_BND
    IntRange.closed lo hi

theorem evalLenFieldRange_sound (arrLen : Option LenRange) (actualLen : Nat)
    (hmax : Int.ofNat actualLen ≤ MAX_LEN_BND)
    (hlen : match arrLen with | none => True | some lr => lr.containsNat actualLen = true) :
    (evalLenFieldRange arrLen).contains (Int.ofNat actualLen) = true := by
  cases arrLen with
  | none =>
    simp only [evalLenFieldRange, IntRange.contains_closed_iff]
    exact ⟨Int.natCast_nonneg actualLen, hmax⟩
  | some lr =>
    simp only [evalLenFieldRange, IntRange.contains_closed_iff]
    have hmin : lr.guaranteedMinLen ≤ actualLen :=
      LenRange.guaranteedMinLen_sound lr actualLen hlen
    constructor
    · exact Int.ofNat_le.mpr hmin
    · cases hhi : lr.range.hiOpen
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hlen' : lr.containsNat actualLen = true := hlen
        rw [LenRange.containsNat, IntRange.contains_iff] at hlen'
        rcases hlen' with ⟨_, hhiMem⟩
        rw [hhi] at hhiMem; simp at hhiMem
        exact Int.le_min.mpr ⟨hhiMem, hmax⟩
      · simp only [↓reduceIte]; exact hmax

/-- S72 Non-Empty Length Constraint Enables `#divByZero`-Free Division by `xs.len`:
    Whenever `lr.guaranteedMinLen ≥ 1`, `evalLenFieldRange (some lr)` excludes `0`,
    so `total div xs.len` never traps! -/
theorem evalLenFieldRange_nonempty_excludes_zero (lr : LenRange)
    (hpos : 1 ≤ lr.guaranteedMinLen) :
    (evalLenFieldRange (some lr)).excludesZero = true := by
  unfold evalLenFieldRange IntRange.excludesZero IntRange.closed
  simp
  left
  omega

theorem evalLenFieldRange_nonempty_div_safe (lr : LenRange) (total : Int) (actualLen : Nat)
    (hpos : 1 ≤ lr.guaranteedMinLen)
    (hmax : Int.ofNat actualLen ≤ MAX_LEN_BND)
    (hlen : lr.containsNat actualLen = true) :
    checkedDiv total (Int.ofNat actualLen) = .ok (total / Int.ofNat actualLen) := by
  have hmem := evalLenFieldRange_sound (some lr) actualLen hmax hlen
  have hex := evalLenFieldRange_nonempty_excludes_zero lr hpos
  have hne := IntRange.excludesZero_sound _ _ hex hmem
  exact checkedDiv_ok_of_ne_zero total (Int.ofNat actualLen) hne

/-! ## 5. Unified S70 + S71 + S72 `StaticMeta`, Non-Interference & End-to-End Composition -/

/-- Unified static metadata separating integer value ranges (`valRange`) from
    collection length ranges (`lenRange`), preventing the field-aliasing bug
    where `[len lo..hi]` overwrote `range_lo`/`range_hi`. -/
structure StaticMeta where
  valRange : Option IntRange := none
  lenRange : Option LenRange := none
  deriving DecidableEq, Repr

/-- Option-lifted `LenRange` intersection for alias composition. -/
def mergeAliasLenOpt (am tm : Option LenRange) : Except RangeError (Option LenRange) :=
  match am, tm with
  | none, none => .ok none
  | some a, none => .ok (some a)
  | none, some t => .ok (some t)
  | some a, some t =>
    match intersectLenRange a t with
    | .error e => .error e
    | .ok c => .ok (some c)

/-- Unified alias metadata merge: intersects `valRange` (S71) AND `lenRange` (S72)
    independently, failing closed with `E_INVALID_RANGE` if either intersection is empty. -/
def mergeAliasMeta (am tm : StaticMeta) : Except RangeError StaticMeta :=
  match mergeAliasRangeOpt am.valRange tm.valRange with
  | .error e => .error e
  | .ok vr =>
    match mergeAliasLenOpt am.lenRange tm.lenRange with
    | .error e => .error e
    | .ok lr => .ok { valRange := vr, lenRange := lr }

/-- Non-Interference (Value Range): adding a length refinement `tm = { lenRange := some lr }`
    preserves `am.valRange` identically. -/
theorem mergeAliasMeta_len_preserves_val (am : StaticMeta) (lr : LenRange)
    (out : StaticMeta)
    (hok : mergeAliasMeta am { valRange := none, lenRange := some lr } = .ok out) :
    out.valRange = am.valRange := by
  unfold mergeAliasMeta at hok
  have hvr : mergeAliasRangeOpt am.valRange none = .ok am.valRange := by
    cases am.valRange <;> rfl
  rw [hvr] at hok
  dsimp only at hok
  cases hlr : mergeAliasLenOpt am.lenRange (some lr) with
  | error e => rw [hlr] at hok; cases hok
  | ok res => rw [hlr] at hok; cases hok; rfl

/-- Non-Interference (Length Range): adding a value refinement `tm = { valRange := some vr }`
    preserves `am.lenRange` identically. -/
theorem mergeAliasMeta_val_preserves_len (am : StaticMeta) (vr : IntRange)
    (out : StaticMeta)
    (hok : mergeAliasMeta am { valRange := some vr, lenRange := none } = .ok out) :
    out.lenRange = am.lenRange := by
  unfold mergeAliasMeta at hok
  cases hvr : mergeAliasRangeOpt am.valRange (some vr) with
  | error e => rw [hvr] at hok; cases hok
  | ok res =>
    rw [hvr] at hok
    have hlr : mergeAliasLenOpt am.lenRange none = .ok am.lenRange := by
      cases am.lenRange <;> rfl
    rw [hlr] at hok; cases hok; rfl

/-- Unified Metadata Merge Soundness:
    Any `(val, len)` accepted by `out = mergeAliasMeta am tm` satisfies both
    `am` and `tm` in both the value and length dimensions. -/
theorem mergeAliasMeta_sound (am tm out : StaticMeta)
    (hok : mergeAliasMeta am tm = .ok out) (v : Int) (n : Nat) :
    (optContains out.valRange v = true ↔
      optContains am.valRange v = true ∧ optContains tm.valRange v = true) ∧
    ((match out.lenRange with | none => true | some lr => lr.containsNat n) = true ↔
      (match am.lenRange with | none => true | some lr => lr.containsNat n) = true ∧
      (match tm.lenRange with | none => true | some lr => lr.containsNat n) = true) := by
  unfold mergeAliasMeta at hok
  cases hvr : mergeAliasRangeOpt am.valRange tm.valRange with
  | error e => rw [hvr] at hok; cases hok
  | ok vr =>
    rw [hvr] at hok
    cases hlr : mergeAliasLenOpt am.lenRange tm.lenRange with
    | error e => rw [hlr] at hok; cases hok
    | ok lr =>
      rw [hlr] at hok; cases hok
      constructor
      · exact mergeAliasRangeOpt_contains_iff am.valRange tm.valRange vr hvr v
      · cases h1 : am.lenRange <;> cases h2 : tm.lenRange
        · simp [mergeAliasLenOpt, h1, h2] at hlr; subst hlr; simp
        · simp [mergeAliasLenOpt, h1, h2] at hlr; subst hlr; simp
        · simp [mergeAliasLenOpt, h1, h2] at hlr; subst hlr; simp
        · rename_i a b
          simp [mergeAliasLenOpt, h1, h2] at hlr
          cases hi : intersectLenRange a b with
          | error e => rw [hi] at hlr; cases hlr
          | ok c =>
            rw [hi] at hlr; cases hlr
            exact intersectLenRange_containsNat_iff a b c hi n

/-- END-TO-END S70 + S71 + S72 JOINT SAFETY THEOREM:
    Consider:
    - S71/S72 alias refinement: `type Buf = Bytes[len 2..=64]`, refined to `Buf[len 4..=16]`,
      which intersects to `[len 4..=16]` (`guaranteedMinLen = 4`).
    - S70 power index computation: `idx = b ** e` where `b ∈ [0..=0]` and `e ∈ [0..=5]`
      (so `idx ∈ [0..=1]`, accounting for `0^0 = 1`).
    Then for ANY concrete `actualLen` fitting `Buf[len 4..=16]` (`actualLen ≤ MAX_LEN_BND`),
    ANY `b ∈ [0..=0]`, ANY `e : Nat` with `↑e ∈ [0..=5]`, and ANY dividend `total : Int`:
    1. Indexing `buf[b ** e]` is provably `#outOfBounds`-free (`runtimeIndex = .ok _`), AND
    2. Dividing `total div buf.len` is provably `#divByZero`-free (`checkedDiv = .ok _`). -/
theorem end_to_end_s70_s71_s72_joint_safety
    (bufLen : LenRange) (powR : IntRange)
    (hBuf : intersectLenRange { range := IntRange.closed 2 64 }
                              { range := IntRange.closed 4 16 } = .ok bufLen)
    (hPow : evalPowRange (IntRange.closed 0 0) (IntRange.closed 0 5) = some powR)
    (actualLen : Nat) (b total : Int) (e : Nat)
    (hLenFit : bufLen.containsNat actualLen = true)
    (hLenMax : Int.ofNat actualLen ≤ MAX_LEN_BND)
    (hb : (IntRange.closed 0 0).contains b = true)
    (he : (IntRange.closed 0 5).contains (Int.ofNat e) = true) :
    runtimeIndex actualLen (zpow b e) = .ok (zpow b e).toNat ∧
    checkedDiv total (Int.ofNat actualLen) = .ok (total / Int.ofNat actualLen) := by
  have hBufEq : bufLen = { range := IntRange.closed 4 16 } := by
    have hcomp : intersectLenRange { range := IntRange.closed 2 64 }
                                   { range := IntRange.closed 4 16 } =
                 .ok { range := IntRange.closed 4 16 } := by decide
    rw [hcomp] at hBuf; cases hBuf; rfl
  have hPowEq : powR = IntRange.closed 0 1 := by
    have hcomp : evalPowRange (IntRange.closed 0 0) (IntRange.closed 0 5) =
                 some (IntRange.closed 0 1) := by decide
    rw [hcomp] at hPow; cases hPow; rfl
  have hPowMem : powR.contains (zpow b e) = true :=
    evalPowRange_sound _ _ powR b e hb he hPow
  have hIdxSafe : provenIndexInBounds powR (some bufLen) = true := by
    rw [hBufEq, hPowEq]; decide
  have hOobFree := provenIndexInBounds_no_oob_trap bufLen powR actualLen (zpow b e) hLenFit hPowMem hIdxSafe
  have hMinPos : 1 ≤ bufLen.guaranteedMinLen := by
    rw [hBufEq]; decide
  have hDivFree := evalLenFieldRange_nonempty_div_safe bufLen total actualLen hMinPos hLenMax hLenFit
  exact ⟨hOobFree.2.2, hDivFree⟩

/-! ## 6. Executable Negative Counterexample Refutation Suite (S70, S71, S72) -/

/-- Counterexample 1 (S70 — Pre-S70 `0^0 = 1` Unsound Upper Bound `lhi = 0`):
    For `l = [0..=0]` and `r = [0..=0]`, `evalPowRangeBuggy` returns `[0..=0]`
    which does NOT contain `zpow 0 0 = 1`. S70 `evalPowRange` returns `[0..=1]`
    which contains `1`. -/
theorem counterexample_s70_zero_pow_zero_buggy :
    evalPowRangeBuggy (IntRange.closed 0 0) (IntRange.closed 0 0) = some (IntRange.closed 0 0) ∧
    (IntRange.closed 0 0).contains (zpow 0 0) = false ∧
    evalPowRange (IntRange.closed 0 0) (IntRange.closed 0 0) = some (IntRange.closed 0 1) ∧
    (IntRange.closed 0 1).contains (zpow 0 0) = true := by
  decide

/-- Counterexample 2 (S70 — Pre-S70 `0^0 = 1` Causes Unchecked `#divByZero` Trap):
    Pre-S70 infers `0 ** 0 ∈ [0..=0]`, hence `(0 ** 0) - 1 ∈ [-1..=-1]` which
    falsely satisfies `excludesZero = true` and justifies unchecked
    `100 div ((0 ** 0) - 1)` — which traps at `1 - 1 = 0`!
    Under S70, `0 ** 0 ∈ [0..=1]`, so `(0 ** 0) - 1 ∈ [-1..=0]`, whose
    `excludesZero = false` (safely rejects unchecked division). -/
theorem counterexample_s70_zero_pow_zero_div_trap :
    let buggyPow := IntRange.closed 0 0
    let fixedPow := IntRange.closed 0 1
    let one := IntRange.singleton 1
    evalPowRangeBuggy (IntRange.closed 0 0) (IntRange.closed 0 0) = some buggyPow ∧
    (evalSubRangeClosed buggyPow one).excludesZero = true ∧
    checkedDiv 100 (zpow 0 0 - 1) = .divByZeroTrap ∧
    evalPowRange (IntRange.closed 0 0) (IntRange.closed 0 0) = some fixedPow ∧
    (evalSubRangeClosed fixedPow one).excludesZero = false := by
  decide

/-- Counterexample 3 (S70 — `[0..=0] ** [0..=5]` Reaches `1` at `e = 0`):
    Even when the exponent range is `[0..=5]`, `e = 0` yields `0^0 = 1`, which
    escapes the pre-S70 `[0..=0]` upper bound but is captured by S70 `[0..=1]`. -/
theorem counterexample_s70_zero_base_nonneg_exp :
    evalPowRangeBuggy (IntRange.closed 0 0) (IntRange.closed 0 5) = some (IntRange.closed 0 0) ∧
    (IntRange.closed 0 0).contains (zpow 0 0) = false ∧
    evalPowRange (IntRange.closed 0 0) (IntRange.closed 0 5) = some (IntRange.closed 0 1) ∧
    (IntRange.closed 0 1).contains (zpow 0 0) = true := by
  decide

/-- Counterexample 4 (S71 — Pre-S71 Alias Overwrite Widens `Pos` to Include `0`):
    For `type Pos = int[1..=100]` refined as `Pos[-5..=50]`, pre-S71
    `mergeAliasRangeOptBuggy` overwrites `[1..=100]` with `[-5..=50]`, admitting
    `0` (violating `Pos`'s invariant and trapping `100 div 0`).
    S71 `mergeAliasRangeOpt` intersects to `[1..=50]` (preserving `excludesZero = true`). -/
theorem counterexample_s71_alias_overwrite_widens :
    let posR := IntRange.closed 1 100
    let refR := IntRange.closed (-5) 50
    mergeAliasRangeOptBuggy (some posR) (some refR) = .ok (some refR) ∧
    refR.contains 0 = true ∧
    checkedDiv 100 0 = .divByZeroTrap ∧
    mergeAliasRangeOpt (some posR) (some refR) = .ok (some (IntRange.closed 1 50)) ∧
    (IntRange.closed 1 50).excludesZero = true := by
  decide

/-- Counterexample 5 (S71 — Pre-S71 Disjoint Alias Refinement Not Rejected):
    For `type Byte = int[0..=255]` refined as `Byte[300..=400]`, pre-S71 accepts
    `[300..=400]`, whereas S71 rejects the empty intersection with `.error .invalidRangeEmpty`
    (`E_INVALID_RANGE`). -/
theorem counterexample_s71_alias_disjoint_rejected :
    let byteR := IntRange.closed 0 255
    let disjR := IntRange.closed 300 400
    mergeAliasRangeOptBuggy (some byteR) (some disjR) = .ok (some disjR) ∧
    mergeAliasRangeOpt (some byteR) (some disjR) = .error .invalidRangeEmpty := by
  decide

/-- Counterexample 6 (S71 — Half-Open Alias Empty Intersection Rejected):
    For `type NonNeg = int[0..]` refined as `NonNeg[..=-1]`, S71 rejects with
    `.error .invalidRangeEmpty`, whereas `NonNeg[..=10]` intersects to `[0..=10]`. -/
theorem counterexample_s71_half_open_alias :
    intersectRange (IntRange.atLeast 0) (IntRange.atMost (-1)) = .error .invalidRangeEmpty ∧
    intersectRange (IntRange.atLeast 0) (IntRange.atMost 10) = .ok (IntRange.closed 0 10) := by
  decide

/-- Counterexample 7 (S71 — 3-Level Alias Chain Intersects Properly & Rejects Empty):
    `type Byte = int[0..=255]; type PosByte = Byte[1..=255];`
    - `PosByte[10..=100]` resolves to `[10..=100]`.
    - `PosByte[0..=0]` is rejected with `.error .invalidRangeEmpty`. -/
theorem counterexample_s71_3_level_alias_chain :
    let tbl : AliasTable := [
      (1, .primInt (some (IntRange.closed 0 255))),
      (2, .aliasRef 1 (some (IntRange.closed 1 255)))
    ]
    resolveAliasRange tbl (.aliasRef 2 (some (IntRange.closed 10 100))) 4 =
      .ok (some (IntRange.closed 10 100)) ∧
    resolveAliasRange tbl (.aliasRef 2 (some (IntRange.closed 0 0))) 4 =
      .error .invalidRangeEmpty := by
  decide

/-- Counterexample 8 (S72 — Using Upper Length Bound `hi` Instead of `lo` Traps):
    For `xs : [int][len 2..=10]` with concrete runtime length `2` and index `5`,
    `provenIndexInBoundsBuggyHi` falsely approves `xs[5]` (since `5 < 10`), which
    traps with `.outOfBoundsTrap` at runtime (`5 ≥ 2`).
    S72 `provenIndexInBounds` rejects it (since `5 ≮ 2`). -/
theorem counterexample_s72_index_using_hi_bound_traps :
    let lr : LenRange := { range := IntRange.closed 2 10 }
    let idxR := IntRange.singleton 5
    lr.containsNat 2 = true ∧
    provenIndexInBoundsBuggyHi idxR (some lr) = true ∧
    runtimeIndex 2 5 = .outOfBoundsTrap ∧
    provenIndexInBounds idxR (some lr) = false := by
  decide

/-- Counterexample 9 (S72 — Open Lower Bound `[len ..=10]` Traps at Index `0`):
    For `xs : [int][len ..=10]`, empty array `[]` (`len = 0`) is valid, so `xs[0]`
    traps with `.outOfBoundsTrap`. S72 computes `guaranteedMinLen = 0` and rejects `idx = 0`. -/
theorem counterexample_s72_open_lower_bound_traps :
    let lr : LenRange := { range := IntRange.atMost 10 }
    let idx0 := IntRange.singleton 0
    lr.containsNat 0 = true ∧
    lr.guaranteedMinLen = 0 ∧
    runtimeIndex 0 0 = .outOfBoundsTrap ∧
    provenIndexInBounds idx0 (some lr) = false := by
  decide

/-- Counterexample 10 (S72 — Negative Index `[-1..=1]` on `[len 5..=10]` Traps):
    Even when `guaranteedMinLen = 5`, an index in `[-1..=1]` can be `-1` and trap
    with `.outOfBoundsTrap`. S72 rejects because `idxR.lo = -1 < 0`. -/
theorem counterexample_s72_negative_index_traps :
    let lr : LenRange := { range := IntRange.closed 5 10 }
    let idxR := IntRange.closed (-1) 1
    idxR.contains (-1) = true ∧
    runtimeIndex 5 (-1) = .outOfBoundsTrap ∧
    provenIndexInBounds idxR (some lr) = false := by
  decide

/-- Counterexample 11 (S72 — Pre-S72 String-Only Length Check Misses Empty Array):
    Empty array `[]` (`len = 0`) slips past `checkLenLiteralBuggyStringOnly` for
    target `[int][len 1..=10]`, allowing `xs[0]` to trap with `.outOfBoundsTrap`.
    S72 `checkLenLiteralUniform` rejects it with `.error .lenViolation`. -/
theorem counterexample_s72_string_only_misses_array :
    let lr : LenRange := { range := IntRange.closed 1 10 }
    checkLenLiteralBuggyStringOnly .arrLit 0 (some lr) = .ok () ∧
    runtimeIndex 0 0 = .outOfBoundsTrap ∧
    checkLenLiteralUniform .arrLit 0 (some lr) = .error .lenViolation := by
  decide

/-- Counterexample 12 (S72 — Negative-Only & Disjoint Length Ranges Rejected):
    `[len -5..=-1]` and `intersectLenRange [len 1..=4] [len 5..=10]` are both
    rejected with `.error .invalidRangeEmpty` (`E_INVALID_RANGE`). -/
theorem counterexample_s72_invalid_and_disjoint_len_ranges :
    mkLenRange (-5) (-1) true false false = .error .invalidRangeEmpty ∧
    intersectLenRange { range := IntRange.closed 1 4 }
                      { range := IntRange.closed 5 10 } = .error .invalidRangeEmpty := by
  decide

end ZedVerify.Stage1S70S71S72AliasLenPowRangeSound
