/-
  Wave 62 — Stage 1 S73 Type-Carrying Range Environment Preservation Soundness
  (`verify/lean/Stage1S73TypedRangeEnvPreservationSound.lean`).

  NOTE ON SCOPE (per `CLAUDE_AUDIT L1`, `S73`, and `S68`):
  This file is a mechanized, zero-trust Lean 4.36 formal soundness model proof
  of Zed Stage 1's type-carrying range environment (`Var -> S1Type` combined
  with flow-sensitive condition narrowings) preserving bounded integer ranges
  across all compound language constructs:
    1. Interval Lattice & Checked Division (`IntRange`, `subrange`, `join`,
       `intersect`, `isEmpty`, `excludesZero`, `checkedDiv`).
    2. Recursive Range-Carrying `S1Type` & Runtime Values (`S1Val`),
       structural subtyping (`subType`), recursive semantic typing
       (`valHasType`), and range extraction (`extractIntRange`).
    3. Type-Carrying Range Environments (`TypedRangeEnv`: `Var -> S1Type` plus
       `@unreachable` dead-path flag), environment agreement (`envAgrees`),
       shadowing/binding, clearing, and sound branch-environment join.
    4. Flow-Sensitive Condition Narrowing (`narrowCond` for `bool`, `!`, `&&`,
       `||`, `<`, `<=`, `>`, `>=`, `==`, `!=` against constants and variables,
       and `x is T` type tests) with `@unreachable` refutation soundness.
    5. `if` Expression Preservation with dead-branch pruning and sound
       reachable-branch join.
    6. Array & Map Indexing (`arr[i] : T | #outOfBounds`,
       `m[k] : V | #notFound`) and `else` Atom-Stripping & Fallback Join
       preserving bounded element/value ranges.
    7. Tuple Destructuring (`(a, b) = t`), Record Field Projection (`r.f`),
       Record Destructuring (`{ f1, f2 } = r`), and Record `with` Updates
       (`r with { f = e }`) preserving untouched field ranges while clearing
       or replacing updated fields without stale-range leakage.
    8. Union Payload Extraction (`#tag(x)`), Residual Union Tag Elimination,
       and `match` Arm Narrowing (including `where` guards and irrefutable
       prior-arm negated-guard narrowing).
    9. Inductive Loop Invariant Preservation (`initial` typed vars, `while` /
       `until` condition narrowing, primed update `x' = e` verification,
       multi-step iteration soundness, and loop-record field projection).
   10. Collection `.map` Higher-Order Range Preservation (`[T].map(f : T -> U)`
       producing `[U]` under contravariant parameter check `T <: paramTy`).
   11. End-to-End Unchecked Division Safety (`#divByZero` freedom) and
       10 Executable Counterexample Refutation Theorems proving why unsound
       or pre-S73/S68 variants fail and reach `.divByZeroTrap`.

  Aligned with the real Stage 1 implementation in:
    - `zed/selfhost/stage1_driver/s1_types.zed` (`S1Type`)
    - `zed/selfhost/stage1_driver/static_facets.zed` (`StaticTypeMeta`, `meta_in_range`)
    - `zed/selfhost/stage1_driver/static_range_eval.zed`
      (`RangeCtx`, `narrow_env_for_cond`, `eval_else_base_meta`, `eval_match_meta`,
       `verify_loop_typed_var`, `bind_loop_fields`, `eval_field_expr_meta`,
       `eval_expr_iv_meta`)
    - `zed/selfhost/stage1_driver/static_range_facts.zed`
      (`narrow_match_prior_arm`, `for`/`.map` range propagation)
    - `zed/selfhost/stage1_driver/static_range_check_env.zed`
      (`bind_val_var`, `bind_val_record`, `bind_val_with`, `bind_typed_var`)
    - `zed/selfhost/stage1_driver/s5_div_check.zed` (`#divByZero` verifier)

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib imports).
  Zero trust assumptions: zero `sorry`, zero `admit`, zero `axiom`, zero
  `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`, zero
  `native_decide`, zero `Lean.ofReduceBool`. Verified under
  `lean --trust=0 -DwarningAsError=true` and `leanchecker --fresh`.
-/

namespace ZedVerify.Stage1S73TypedRangeEnvPreservationSound

/-! ## 1. Core Constants, Identifiers, and Signed Integer Interval Lattice -/

/-- Minimum signed 64-bit integer (`-2^63`), matching `static_facets.zed`. -/
def I64_MIN : Int := -9223372036854775808

/-- Maximum signed 64-bit integer (`2^63 - 1`), matching `static_facets.zed`. -/
def I64_MAX : Int := 9223372036854775807

abbrev VarId := Nat
abbrev FieldId := Nat
abbrev TagId := Nat
abbrev FnId := Nat

/-- Reserved atom tag IDs matching Zed's built-in failure/option tags. -/
def TAG_OUT_OF_BOUNDS : TagId := 1
def TAG_NOT_FOUND     : TagId := 2
def TAG_NONE          : TagId := 3
def TAG_OK            : TagId := 4
def TAG_ERR           : TagId := 5

/-- Inclusive signed integer interval with optional open lower/upper ends,
    modeling `StaticTypeMeta`'s `(range_lo, meta_hi_incl, lo_open, hi_open)`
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

/-- Exact interval inclusion `src ⊆ tgt`, mirroring `meta_in_range`. -/
def IntRange.subrange (src tgt : IntRange) : Bool :=
  (tgt.loOpen || (!src.loOpen && decide (tgt.lo ≤ src.lo))) &&
  (tgt.hiOpen || (!src.hiOpen && decide (src.hi ≤ tgt.hi)))

/-- `true` iff interval `r` provably excludes `0`. -/
def IntRange.excludesZero (r : IntRange) : Bool :=
  (!r.loOpen && decide (0 < r.lo)) || (!r.hiOpen && decide (r.hi < 0))

/-- `true` iff `r` is provably empty (both bounds closed and `hi < lo`). -/
def IntRange.isEmpty (r : IntRange) : Bool :=
  !r.loOpen && !r.hiOpen && decide (r.hi < r.lo)

/-- Sound interval join (least upper bound), mirroring `join_meta`. -/
def IntRange.join (a b : IntRange) : IntRange :=
  { lo := if a.lo ≤ b.lo then a.lo else b.lo
    hi := if a.hi ≥ b.hi then a.hi else b.hi
    loOpen := a.loOpen || b.loOpen
    hiOpen := a.hiOpen || b.hiOpen }

/-- Sound interval intersection (greatest lower bound), mirroring `isect_open`. -/
def IntRange.intersect (a b : IntRange) : IntRange :=
  let (lo', loOpen') :=
    if a.loOpen && b.loOpen then (I64_MIN, true)
    else if a.loOpen then (b.lo, false)
    else if b.loOpen then (a.lo, false)
    else (if a.lo ≥ b.lo then a.lo else b.lo, false)
  let (hi', hiOpen') :=
    if a.hiOpen && b.hiOpen then (I64_MAX, true)
    else if a.hiOpen then (b.hi, false)
    else if b.hiOpen then (a.hi, false)
    else (if a.hi ≤ b.hi then a.hi else b.hi, false)
  { lo := lo', hi := hi', loOpen := loOpen', hiOpen := hiOpen' }

/-- Unbounded open-both-sides interval (equivalent to `int`). -/
def IntRange.unbounded : IntRange :=
  { lo := I64_MIN, hi := I64_MAX, loOpen := true, hiOpen := true }

/-- Closed interval constructor `[lo..=hi]`. -/
def IntRange.closed (lo hi : Int) : IntRange :=
  { lo := lo, hi := hi, loOpen := false, hiOpen := false }

/-- Singleton closed interval `[k..=k]`. -/
def IntRange.singleton (k : Int) : IntRange :=
  IntRange.closed k k

/-- Half-open lower-bounded interval `[lo..∞)`. -/
def IntRange.atLeast (lo : Int) : IntRange :=
  { lo := lo, hi := I64_MAX, loOpen := false, hiOpen := true }

/-- Half-open upper-bounded interval `(-∞..=hi]`. -/
def IntRange.atMost (hi : Int) : IntRange :=
  { lo := I64_MIN, hi := hi, loOpen := true, hiOpen := false }

theorem IntRange.contains_iff (r : IntRange) (x : Int) :
    r.contains x = true ↔
      (r.loOpen = true ∨ r.lo ≤ x) ∧ (r.hiOpen = true ∨ x ≤ r.hi) := by
  simp [IntRange.contains, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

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
  · cases r.loOpen
    · exact Or.inr ⟨rfl, Int.le_refl r.lo⟩
    · exact Or.inl rfl
  · cases r.hiOpen
    · exact Or.inr ⟨rfl, Int.le_refl r.hi⟩
    · exact Or.inl rfl

theorem IntRange.subrange_trans (a b c : IntRange)
    (hab : a.subrange b = true) (hbc : b.subrange c = true) :
    a.subrange c = true := by
  rw [IntRange.subrange_iff] at hab hbc ⊢
  rcases hab with ⟨halo, hahi⟩
  rcases hbc with ⟨hblo, hbhi⟩
  constructor
  · rcases hblo with hcOpen | ⟨hbClosed, hcb⟩
    · exact Or.inl hcOpen
    · rcases halo with hbOpen | ⟨haClosed, hba⟩
      · rw [hbClosed] at hbOpen; cases hbOpen
      · exact Or.inr ⟨haClosed, Int.le_trans hcb hba⟩
  · rcases hbhi with hcOpen | ⟨hbClosed, hbc'⟩
    · exact Or.inl hcOpen
    · rcases hahi with hbOpen | ⟨haClosed, hab'⟩
      · rw [hbClosed] at hbOpen; cases hbOpen
      · exact Or.inr ⟨haClosed, Int.le_trans hab' hbc'⟩

theorem IntRange.subrange_unbounded (r : IntRange) :
    r.subrange IntRange.unbounded = true := by
  simp [IntRange.subrange, IntRange.unbounded]

theorem IntRange.contains_unbounded (x : Int) :
    IntRange.unbounded.contains x = true := by
  simp [IntRange.contains, IntRange.unbounded]

theorem IntRange.excludesZero_sound (r : IntRange) (x : Int)
    (hex : r.excludesZero = true) (hmem : r.contains x = true) :
    x ≠ 0 := by
  rw [IntRange.contains_iff] at hmem
  rcases hmem with ⟨hlo, hhi⟩
  simp [IntRange.excludesZero, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hex
  rcases hex with ⟨hloClosed, hpos⟩ | ⟨hhiClosed, hneg⟩
  · rcases hlo with hopen | hle
    · rw [hloClosed] at hopen; cases hopen
    · omega
  · rcases hhi with hopen | hle
    · rw [hhiClosed] at hopen; cases hopen
    · omega

theorem IntRange.excludesZero_of_subrange (src tgt : IntRange)
    (hsub : src.subrange tgt = true) (hex : tgt.excludesZero = true) :
    src.excludesZero = true := by
  rw [IntRange.subrange_iff] at hsub
  rcases hsub with ⟨hlo, hhi⟩
  simp [IntRange.excludesZero, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hex ⊢
  rcases hex with ⟨htlo, hpos⟩ | ⟨hthi, hneg⟩
  · left
    rcases hlo with hopen | ⟨hsl, hle⟩
    · rw [htlo] at hopen; cases hopen
    · exact ⟨hsl, by omega⟩
  · right
    rcases hhi with hopen | ⟨hsh, hle⟩
    · rw [hthi] at hopen; cases hopen
    · exact ⟨hsh, by omega⟩

theorem IntRange.isEmpty_unsat (r : IntRange) (hemp : r.isEmpty = true) (x : Int) :
    r.contains x = false := by
  simp [IntRange.isEmpty, Bool.and_eq_true, decide_eq_true_eq] at hemp
  rcases hemp with ⟨⟨hlo, hhi⟩, hlt⟩
  cases h : r.contains x
  · rfl
  · rw [IntRange.contains_iff] at h
    rcases h with ⟨hxlo, hxhi⟩
    rcases hxlo with ho | h1
    · rw [hlo] at ho; cases ho
    · rcases hxhi with ho | h2
      · rw [hhi] at ho; cases ho
      · omega

theorem IntRange.join_left (a b : IntRange) (x : Int)
    (ha : a.contains x = true) : (a.join b).contains x = true := by
  rw [IntRange.contains_iff] at ha ⊢
  rcases ha with ⟨hlo, hhi⟩
  simp only [IntRange.join, Bool.or_eq_true]
  constructor
  · rcases hlo with ho | hle
    · exact Or.inl (Or.inl ho)
    · right; split <;> omega
  · rcases hhi with ho | hle
    · exact Or.inl (Or.inl ho)
    · right; split <;> omega

theorem IntRange.join_right (a b : IntRange) (x : Int)
    (hb : b.contains x = true) : (a.join b).contains x = true := by
  rw [IntRange.contains_iff] at hb ⊢
  rcases hb with ⟨hlo, hhi⟩
  simp only [IntRange.join, Bool.or_eq_true]
  constructor
  · rcases hlo with ho | hle
    · exact Or.inl (Or.inr ho)
    · right; split <;> omega
  · rcases hhi with ho | hle
    · exact Or.inl (Or.inr ho)
    · right; split <;> omega

theorem IntRange.join_subrange_left (a b : IntRange) :
    a.subrange (a.join b) = true := by
  rw [IntRange.subrange_iff]
  simp only [IntRange.join, Bool.or_eq_true]
  constructor
  · cases a.loOpen
    · cases b.loOpen
      · right; refine ⟨rfl, ?_⟩; split <;> omega
      · left; exact Or.inr rfl
    · left; exact Or.inl rfl
  · cases a.hiOpen
    · cases b.hiOpen
      · right; refine ⟨rfl, ?_⟩; split <;> omega
      · left; exact Or.inr rfl
    · left; exact Or.inl rfl

theorem IntRange.join_subrange_right (a b : IntRange) :
    b.subrange (a.join b) = true := by
  rw [IntRange.subrange_iff]
  simp only [IntRange.join, Bool.or_eq_true]
  constructor
  · cases b.loOpen
    · cases a.loOpen
      · right; refine ⟨rfl, ?_⟩; split <;> omega
      · left; exact Or.inl rfl
    · left; exact Or.inr rfl
  · cases b.hiOpen
    · cases a.hiOpen
      · right; refine ⟨rfl, ?_⟩; split <;> omega
      · left; exact Or.inl rfl
    · left; exact Or.inr rfl

theorem IntRange.intersect_sound (a b : IntRange) (x : Int)
    (ha : a.contains x = true) (hb : b.contains x = true) :
    (a.intersect b).contains x = true := by
  rw [IntRange.contains_iff] at ha hb ⊢
  rcases ha with ⟨halo, hahi⟩
  rcases hb with ⟨hblo, hbhi⟩
  constructor
  · cases h1 : a.loOpen <;> cases h2 : b.loOpen
    · simp only [IntRange.intersect, h1, h2, Bool.and_false, Bool.false_eq_true, ite_false]
      right
      rcases halo with ho | ha1
      · rw [h1] at ho; cases ho
      · rcases hblo with ho | hb1
        · rw [h2] at ho; cases ho
        · split <;> omega
    · simp only [IntRange.intersect, h1, h2, Bool.and_true, Bool.false_eq_true, ite_false, ite_true]
      right
      rcases halo with ho | ha1
      · rw [h1] at ho; cases ho
      · exact ha1
    · simp only [IntRange.intersect, h1, h2, Bool.and_false, ite_true]
      right
      rcases hblo with ho | hb1
      · rw [h2] at ho; cases ho
      · exact hb1
    · simp [IntRange.intersect, h1, h2]
  · cases h1 : a.hiOpen <;> cases h2 : b.hiOpen
    · simp only [IntRange.intersect, h1, h2, Bool.and_false, Bool.false_eq_true, ite_false]
      right
      rcases hahi with ho | ha2
      · rw [h1] at ho; cases ho
      · rcases hbhi with ho | hb2
        · rw [h2] at ho; cases ho
        · split <;> omega
    · simp only [IntRange.intersect, h1, h2, Bool.and_true, Bool.false_eq_true, ite_false, ite_true]
      right
      rcases hahi with ho | ha2
      · rw [h1] at ho; cases ho
      · exact ha2
    · simp only [IntRange.intersect, h1, h2, Bool.and_false, ite_true]
      right
      rcases hbhi with ho | hb2
      · rw [h2] at ho; cases ho
      · exact hb2
    · simp [IntRange.intersect, h1, h2]

theorem IntRange.intersect_subrange_left (a b : IntRange) :
    (a.intersect b).subrange a = true := by
  rw [IntRange.subrange_iff]
  constructor
  · cases h1 : a.loOpen
    · cases h2 : b.loOpen
      · right
        simp only [IntRange.intersect, h1, h2, Bool.and_false, Bool.false_eq_true, ite_false]
        refine ⟨trivial, ?_⟩; split <;> omega
      · right
        simp only [IntRange.intersect, h1, h2, Bool.and_true, Bool.false_eq_true, ite_false, ite_true]
        exact ⟨trivial, Int.le_refl a.lo⟩
    · left; rfl
  · cases h1 : a.hiOpen
    · cases h2 : b.hiOpen
      · right
        simp only [IntRange.intersect, h1, h2, Bool.and_false, Bool.false_eq_true, ite_false]
        refine ⟨trivial, ?_⟩; split <;> omega
      · right
        simp only [IntRange.intersect, h1, h2, Bool.and_true, Bool.false_eq_true, ite_false, ite_true]
        exact ⟨trivial, Int.le_refl a.hi⟩
    · left; rfl

/-- Runtime result of integer division (`div` / `mod`), matching Zed's
    `#divByZero` failure semantics in `s5_div_check.zed`. -/
inductive DivResult where
  | ok (q : Int)
  | divByZeroTrap
  deriving DecidableEq, Repr

/-- Checked integer division: traps iff `den = 0`. -/
def checkedDiv (num den : Int) : DivResult :=
  if den = 0 then .divByZeroTrap else .ok (num / den)

theorem checkedDiv_safe_of_ne_zero (num den : Int) (hne : den ≠ 0) :
    checkedDiv num den ≠ .divByZeroTrap := by
  simp [checkedDiv, hne]

theorem checkedDiv_safe_of_range (r : IntRange) (num den : Int)
    (hex : r.excludesZero = true) (hmem : r.contains den = true) :
    checkedDiv num den ≠ .divByZeroTrap :=
  checkedDiv_safe_of_ne_zero num den (IntRange.excludesZero_sound r den hex hmem)

/-! ## 2. Range-Carrying `S1Type`, Runtime Values `S1Val`, Subtyping & Typing -/

/-- Range-carrying compile-time type (`S1Type` extended with bounded integer
    ranges per `CLAUDE_AUDIT S73` & `S68`). -/
inductive S1Type where
  | intAny
  | intRange (r : IntRange)
  | bool
  | unit
  | atom (tag : TagId)
  | atomVal (tag : TagId) (payload : S1Type)
  | array (elem : S1Type)
  | map (key : S1Type) (val : S1Type)
  | tuple (elems : List S1Type)
  | record (fields : List (FieldId × S1Type))
  | union (members : List S1Type)
  | fn (param : S1Type) (ret : S1Type)
  | void
  | any
  deriving Repr

/-- Runtime value model for Zed expressions. -/
inductive S1Val where
  | vInt (n : Int)
  | vBool (b : Bool)
  | vUnit
  | vAtom (tag : TagId)
  | vAtomVal (tag : TagId) (payload : S1Val)
  | vArray (elems : List S1Val)
  | vMap (entries : List (S1Val × S1Val))
  | vTuple (elems : List S1Val)
  | vRecord (fields : List (FieldId × S1Val))
  | vFn (paramTy : S1Type) (retTy : S1Type) (fid : FnId)
  deriving Repr

/-- Lookup a field value in a runtime record (first matching binding wins). -/
def lookupFieldVal : List (FieldId × S1Val) → FieldId → Option S1Val
  | [], _ => none
  | (f, v) :: rest, fid => if f == fid then some v else lookupFieldVal rest fid

/-- Lookup a field type in a record type (first matching field wins). -/
def lookupFieldTy : List (FieldId × S1Type) → FieldId → Option S1Type
  | [], _ => none
  | (f, t) :: rest, fid => if f == fid then some t else lookupFieldTy rest fid

/-- Remove all entries for field `fid` from a field-type list. -/
def removeFieldTy : List (FieldId × S1Type) → FieldId → List (FieldId × S1Type)
  | [], _ => []
  | (f, t) :: rest, fid =>
      if f == fid then removeFieldTy rest fid else (f, t) :: removeFieldTy rest fid

/-- Update (or insert) a field value in a runtime record. -/
def updateFieldVal (fs : List (FieldId × S1Val)) (fid : FieldId) (v : S1Val) :
    List (FieldId × S1Val) :=
  (fid, v) :: fs

/-- Soundly update (or insert) a field type in a record type, erasing any
    prior stale binding for `fid` so no stale range can survive a `with` update. -/
def updateFieldTy (fs : List (FieldId × S1Type)) (fid : FieldId) (t : S1Type) :
    List (FieldId × S1Type) :=
  (fid, t) :: removeFieldTy fs fid

theorem lookupFieldVal_update_eq (fs : List (FieldId × S1Val)) (fid : FieldId) (v : S1Val) :
    lookupFieldVal (updateFieldVal fs fid v) fid = some v := by
  simp [lookupFieldVal, updateFieldVal]

theorem lookupFieldVal_update_ne (fs : List (FieldId × S1Val)) (fid fid' : FieldId)
    (v : S1Val) (hne : fid ≠ fid') :
    lookupFieldVal (updateFieldVal fs fid v) fid' = lookupFieldVal fs fid' := by
  simp [lookupFieldVal, updateFieldVal, hne]

theorem lookupFieldTy_remove_eq (fs : List (FieldId × S1Type)) (fid : FieldId) :
    lookupFieldTy (removeFieldTy fs fid) fid = none := by
  induction fs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨f, t⟩
      simp only [removeFieldTy]
      by_cases h : (f == fid) = true
      · simp [h, ih]
      · simp [h, lookupFieldTy, ih]

theorem lookupFieldTy_remove_ne (fs : List (FieldId × S1Type)) (fid fid' : FieldId)
    (hne : fid ≠ fid') :
    lookupFieldTy (removeFieldTy fs fid) fid' = lookupFieldTy fs fid' := by
  induction fs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨f, t⟩
      simp only [removeFieldTy]
      by_cases h1 : (f == fid) = true
      · have hfeq : f = fid := by simpa using h1
        subst hfeq
        simp [lookupFieldTy, hne, ih]
      · simp [h1, lookupFieldTy, ih]

theorem lookupFieldTy_update_eq (fs : List (FieldId × S1Type)) (fid : FieldId) (t : S1Type) :
    lookupFieldTy (updateFieldTy fs fid t) fid = some t := by
  simp [lookupFieldTy, updateFieldTy]

theorem lookupFieldTy_update_ne (fs : List (FieldId × S1Type)) (fid fid' : FieldId)
    (t : S1Type) (hne : fid ≠ fid') :
    lookupFieldTy (updateFieldTy fs fid t) fid' = lookupFieldTy fs fid' := by
  simp [lookupFieldTy, updateFieldTy, hne, lookupFieldTy_remove_ne fs fid fid' hne]

/- Structural size measures on `S1Type` for clean total recursion (zero `partial`). -/
mutual
  def S1Type.size : S1Type → Nat
    | .intAny => 1
    | .intRange _ => 1
    | .bool => 1
    | .unit => 1
    | .atom _ => 1
    | .atomVal _ p => 1 + p.size
    | .array e => 1 + e.size
    | .map k v => 1 + k.size + v.size
    | .tuple ts => 1 + S1Type.listSize ts
    | .record fs => 1 + S1Type.recordSize fs
    | .union ms => 1 + S1Type.listSize ms
    | .fn p r => 1 + p.size + r.size
    | .void => 1
    | .any => 1

  def S1Type.listSize : List S1Type → Nat
    | [] => 0
    | t :: ts => 1 + t.size + S1Type.listSize ts

  def S1Type.recordSize : List (FieldId × S1Type) → Nat
    | [] => 0
    | (_, t) :: fs => 1 + t.size + S1Type.recordSize fs
end

theorem S1Type.lookupFieldTy_size {fs : List (FieldId × S1Type)} {fid : FieldId} {t : S1Type}
    (h : lookupFieldTy fs fid = some t) : t.size < S1Type.recordSize fs := by
  induction fs with
  | nil => simp [lookupFieldTy] at h
  | cons hd tl ih =>
      rcases hd with ⟨f, ft⟩
      simp only [lookupFieldTy] at h
      by_cases heq : (f == fid) = true
      · simp only [heq, ite_true, Option.some.injEq] at h
        subst h
        simp only [S1Type.recordSize]; omega
      · simp only [heq, Bool.false_eq_true, ite_false] at h
        have hlt := ih h
        simp only [S1Type.recordSize]; omega

/- Recursive structural subtyping `subType t1 t2` (`t1 <: t2`), covariant in
   containers/returns and contravariant in function parameters. -/
mutual
  def subType (t1 t2 : S1Type) : Bool :=
    match t1, t2 with
    | .void, _ => true
    | _, .any => true
    | .union ms1, t => subTypeAllLeft ms1 t
    | s, .union ms2 => subTypeAnyRight s ms2
    | .intAny, .intAny => true
    | .intRange _, .intAny => true
    | .intAny, .intRange r => r.loOpen && r.hiOpen
    | .intRange r1, .intRange r2 => r1.subrange r2
    | .bool, .bool => true
    | .unit, .unit => true
    | .atom a1, .atom a2 => a1 == a2
    | .atomVal a1 p1, .atomVal a2 p2 => (a1 == a2) && subType p1 p2
    | .array e1, .array e2 => subType e1 e2
    | .map k1 v1, .map k2 v2 => subType k1 k2 && subType v1 v2
    | .tuple ts1, .tuple ts2 => subTypeList ts1 ts2
    | .record fs1, .record fs2 => subTypeRecord fs1 fs2
    | .fn p1 r1, .fn p2 r2 => subType p2 p1 && subType r1 r2
    | _, _ => false
  termination_by t1.size + t2.size
  decreasing_by
    all_goals simp [S1Type.size]
    all_goals omega

  def subTypeList (ts1 ts2 : List S1Type) : Bool :=
    match ts1, ts2 with
    | [], [] => true
    | t1 :: r1, t2 :: r2 => subType t1 t2 && subTypeList r1 r2
    | _, _ => false
  termination_by S1Type.listSize ts1 + S1Type.listSize ts2
  decreasing_by
    all_goals simp [S1Type.listSize]
    all_goals omega

  def subTypeRecord (fs1 fs2 : List (FieldId × S1Type)) : Bool :=
    match fs2 with
    | [] => true
    | (fid, t2) :: rest =>
        match h : lookupFieldTy fs1 fid with
        | some t1 =>
            have _hlt : t1.size < S1Type.recordSize fs1 := S1Type.lookupFieldTy_size h
            subType t1 t2 && subTypeRecord fs1 rest
        | none => false
  termination_by S1Type.recordSize fs1 + S1Type.recordSize fs2
  decreasing_by
    all_goals simp [S1Type.recordSize]
    all_goals omega

  def subTypeAllLeft (ms1 : List S1Type) (t2 : S1Type) : Bool :=
    match ms1 with
    | [] => true
    | m :: ms => subType m t2 && subTypeAllLeft ms t2
  termination_by S1Type.listSize ms1 + t2.size
  decreasing_by
    all_goals simp [S1Type.listSize]
    all_goals omega

  def subTypeAnyRight (t1 : S1Type) (ms2 : List S1Type) : Bool :=
    match ms2 with
    | [] => false
    | m :: ms => subType t1 m || subTypeAnyRight t1 ms
  termination_by t1.size + S1Type.listSize ms2
  decreasing_by
    all_goals simp [S1Type.listSize]
    all_goals omega
end

/- Recursive semantic typing relation `valHasType v t` (`v : t`), matching
   S68 `value_fits_type` extended to full `S1Type`. -/
mutual
  def valHasType (v : S1Val) (t : S1Type) : Bool :=
    match t with
    | .any => true
    | .void => false
    | .union ms => valHasAnyType v ms
    | .intAny => match v with | .vInt _ => true | _ => false
    | .intRange r => match v with | .vInt n => r.contains n | _ => false
    | .bool => match v with | .vBool _ => true | _ => false
    | .unit => match v with | .vUnit => true | _ => false
    | .atom t2 => match v with | .vAtom t1 => t1 == t2 | _ => false
    | .atomVal t2 pt =>
        match v with | .vAtomVal t1 p => (t1 == t2) && valHasType p pt | _ => false
    | .array et =>
        match v with | .vArray xs => valsHaveElemType xs et | _ => false
    | .map kt vt =>
        match v with | .vMap kvs => mapHasTypes kvs kt vt | _ => false
    | .tuple ts =>
        match v with | .vTuple xs => valsHaveTupleTypes xs ts | _ => false
    | .record ft =>
        match v with | .vRecord fs => recordHasTypes fs ft | _ => false
    | .fn p2 r2 =>
        match v with | .vFn p1 r1 _ => subType p2 p1 && subType r1 r2 | _ => false
  termination_by (t.size, 0)
  decreasing_by
    all_goals simp_all [S1Type.size, Prod.lex_def]
    all_goals omega

  def valsHaveElemType (xs : List S1Val) (et : S1Type) : Bool :=
    match xs with
    | [] => true
    | x :: rest => valHasType x et && valsHaveElemType rest et
  termination_by (et.size, xs.length + 1)
  decreasing_by
    all_goals simp [Prod.lex_def]
    all_goals omega

  def mapHasTypes (kvs : List (S1Val × S1Val)) (kt vt : S1Type) : Bool :=
    match kvs with
    | [] => true
    | (k, v) :: rest => valHasType k kt && valHasType v vt && mapHasTypes rest kt vt
  termination_by (kt.size + vt.size, kvs.length + 1)
  decreasing_by
    all_goals simp [Prod.lex_def]
    all_goals (have _ := kt.size; have _ := vt.size; omega)

  def valsHaveTupleTypes (xs : List S1Val) (ts : List S1Type) : Bool :=
    match xs, ts with
    | [], [] => true
    | x :: rxs, t :: rts => valHasType x t && valsHaveTupleTypes rxs rts
    | _, _ => false
  termination_by (S1Type.listSize ts, xs.length + 1)
  decreasing_by
    all_goals simp [S1Type.listSize, Prod.lex_def]
    all_goals omega

  def recordHasTypes (fs : List (FieldId × S1Val)) (ft : List (FieldId × S1Type)) : Bool :=
    match ft with
    | [] => true
    | (fid, t) :: rest =>
        match lookupFieldVal fs fid with
        | some v => valHasType v t && recordHasTypes fs rest
        | none => false
  termination_by (S1Type.recordSize ft, 1)
  decreasing_by
    all_goals simp [S1Type.recordSize, Prod.lex_def]
    all_goals omega

  def valHasAnyType (v : S1Val) (ms : List S1Type) : Bool :=
    match ms with
    | [] => false
    | m :: rest => valHasType v m || valHasAnyType v rest
  termination_by (S1Type.listSize ms, 1)
  decreasing_by
    all_goals simp [S1Type.listSize, Prod.lex_def]
    all_goals omega
end

/-! ### Structural Lemmas for `valHasType`, `recordHasTypes`, and `subType` -/

theorem valHasType_any (v : S1Val) : valHasType v .any = true := by
  simp [valHasType]

theorem valHasType_void (v : S1Val) : valHasType v .void = false := by
  simp [valHasType]

theorem valHasType_intRange_iff (v : S1Val) (r : IntRange) :
    valHasType v (.intRange r) = true ↔ ∃ n, v = .vInt n ∧ r.contains n = true := by
  cases v <;> simp [valHasType]

theorem valHasType_union_iff (v : S1Val) (ms : List S1Type) :
    valHasType v (.union ms) = valHasAnyType v ms := by
  simp [valHasType]

theorem valHasType_union_cons (v : S1Val) (m : S1Type) (ms : List S1Type) :
    valHasType v (.union (m :: ms)) = true ↔
      valHasType v m = true ∨ valHasType v (.union ms) = true := by
  simp [valHasType, valHasAnyType, Bool.or_eq_true]

theorem valHasType_union_nil (v : S1Val) :
    valHasType v (.union []) = false := by
  simp [valHasType, valHasAnyType]

theorem valHasAnyType_append (v : S1Val) (ms1 ms2 : List S1Type) :
    valHasAnyType v (ms1 ++ ms2) = true ↔
      valHasAnyType v ms1 = true ∨ valHasAnyType v ms2 = true := by
  induction ms1 with
  | nil => simp [valHasAnyType]
  | cons m ms ih =>
      simp [valHasAnyType, Bool.or_eq_true, ih, or_assoc]

theorem valsHaveElemType_mem (xs : List S1Val) (et : S1Type)
    (h : valsHaveElemType xs et = true) :
    ∀ x, x ∈ xs → valHasType x et = true := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
      simp [valsHaveElemType, Bool.and_eq_true] at h
      intro x hx
      cases hx with
      | head => exact h.1
      | tail _ hmem => exact ih h.2 x hmem

theorem valsHaveElemType_of_forall (xs : List S1Val) (et : S1Type)
    (h : ∀ x, x ∈ xs → valHasType x et = true) :
    valsHaveElemType xs et = true := by
  induction xs with
  | nil => simp [valsHaveElemType]
  | cons y ys ih =>
      simp [valsHaveElemType, Bool.and_eq_true]
      exact ⟨h y (List.Mem.head ys), ih (fun x hx => h x (List.Mem.tail y hx))⟩

theorem valsHaveTupleTypes_length (xs : List S1Val) (ts : List S1Type)
    (h : valsHaveTupleTypes xs ts = true) :
    xs.length = ts.length := by
  induction xs generalizing ts with
  | nil =>
      cases ts with
      | nil => rfl
      | cons _ _ => simp [valsHaveTupleTypes] at h
  | cons x xs ih =>
      cases ts with
      | nil => simp [valsHaveTupleTypes] at h
      | cons t ts =>
          simp [valsHaveTupleTypes, Bool.and_eq_true] at h
          simp [ih ts h.2]

theorem recordHasTypes_lookup (fs : List (FieldId × S1Val)) (ft : List (FieldId × S1Type))
    (h : recordHasTypes fs ft = true) (fid : FieldId) (t : S1Type)
    (hlook : lookupFieldTy ft fid = some t) :
    ∃ v, lookupFieldVal fs fid = some v ∧ valHasType v t = true := by
  induction ft with
  | nil => simp [lookupFieldTy] at hlook
  | cons p rest ih =>
      rcases p with ⟨f, tf⟩
      simp only [recordHasTypes] at h
      cases hv : lookupFieldVal fs f with
      | none => simp [hv] at h
      | some v =>
          simp [hv, Bool.and_eq_true] at h
          simp only [lookupFieldTy] at hlook
          by_cases heq : (f == fid) = true
          · simp [heq] at hlook
            have hfeq : f = fid := by simpa using heq
            subst hfeq; subst hlook
            exact ⟨v, hv, h.1⟩
          · simp [heq] at hlook
            exact ih h.2 hlook

theorem recordHasTypes_remove_update (fs : List (FieldId × S1Val)) (ft : List (FieldId × S1Type))
    (h : recordHasTypes fs ft = true) (fid : FieldId) (vNew : S1Val) :
    recordHasTypes (updateFieldVal fs fid vNew) (removeFieldTy ft fid) = true := by
  induction ft with
  | nil => simp [removeFieldTy, recordHasTypes]
  | cons p rest ih =>
      rcases p with ⟨f, tf⟩
      simp only [recordHasTypes] at h
      cases hv : lookupFieldVal fs f with
      | none => simp [hv] at h
      | some v =>
          simp [hv, Bool.and_eq_true] at h
          simp only [removeFieldTy]
          by_cases heq : (f == fid) = true
          · simp [heq, ih h.2]
          · have hne : fid ≠ f := by
              intro hEq; subst hEq; simp at heq
            simp [heq, recordHasTypes, lookupFieldVal_update_ne fs fid f vNew hne, hv, h.1, ih h.2]

theorem recordHasTypes_update (fs : List (FieldId × S1Val)) (ft : List (FieldId × S1Type))
    (h : recordHasTypes fs ft = true) (fid : FieldId) (vNew : S1Val) (tNew : S1Type)
    (hvNew : valHasType vNew tNew = true) :
    recordHasTypes (updateFieldVal fs fid vNew) (updateFieldTy ft fid tNew) = true := by
  simp only [updateFieldTy, recordHasTypes, lookupFieldVal_update_eq, hvNew, Bool.true_and]
  exact recordHasTypes_remove_update fs ft h fid vNew

/- Extract a sound integer range from `S1Type` (succeeds for `intRange r` or a
   non-empty `union` where EVERY member has an integer range; fails closed with
   `none` if any member is `intAny`, `any`, or non-integer). -/
mutual
  def extractIntRange : S1Type → Option IntRange
    | .intRange r => some r
    | .union ms => extractIntRangeList ms
    | _ => none

  def extractIntRangeList : List S1Type → Option IntRange
    | [] => none
    | [m] => extractIntRange m
    | m :: m2 :: rest =>
        match extractIntRange m, extractIntRangeList (m2 :: rest) with
        | some r1, some r2 => some (r1.join r2)
        | _, _ => none
end

/- Soundness of `extractIntRange`: whenever `extractIntRange t = some r` and
   `v : t`, `v` is guaranteed to be an integer `.vInt n` with `r.contains n = true`. -/
mutual
  theorem extractIntRange_sound (t : S1Type) (v : S1Val) (r : IntRange)
      (hext : extractIntRange t = some r) (ht : valHasType v t = true) :
      ∃ n, v = .vInt n ∧ r.contains n = true := by
    cases t with
    | intRange r0 =>
        simp [extractIntRange] at hext
        subst hext
        exact (valHasType_intRange_iff v r0).mp ht
    | union ms =>
        simp [extractIntRange] at hext
        rw [valHasType_union_iff] at ht
        exact extractIntRangeList_sound ms v r hext ht
    | intAny | bool | unit | atom _ | atomVal _ _ | array _ | map _ _
    | tuple _ | record _ | fn _ _ | void | any =>
        simp [extractIntRange] at hext

  theorem extractIntRangeList_sound (ms : List S1Type) (v : S1Val) (r : IntRange)
      (hext : extractIntRangeList ms = some r) (ht : valHasAnyType v ms = true) :
      ∃ n, v = .vInt n ∧ r.contains n = true := by
    match ms with
    | [] => simp [extractIntRangeList] at hext
    | [m] =>
        simp [extractIntRangeList] at hext
        simp [valHasAnyType] at ht
        exact extractIntRange_sound m v r hext ht
    | m :: m2 :: rest =>
        simp only [extractIntRangeList] at hext
        cases h1 : extractIntRange m with
        | none => simp [h1] at hext
        | some r1 =>
            cases h2 : extractIntRangeList (m2 :: rest) with
            | none => simp [h1, h2] at hext
            | some r2 =>
                simp [h1, h2] at hext
                subst hext
                rw [valHasAnyType, Bool.or_eq_true] at ht
                rcases ht with hm | hrest
                · rcases extractIntRange_sound m v r1 h1 hm with ⟨n, hv, hmem⟩
                  exact ⟨n, hv, IntRange.join_left r1 r2 n hmem⟩
                · rcases extractIntRangeList_sound (m2 :: rest) v r2 h2 hrest with ⟨n, hv, hmem⟩
                  exact ⟨n, hv, IntRange.join_right r1 r2 n hmem⟩
end

/-- Sound type join (`t1 ⊔ t2`) used across `if`, `match`, and `else` branches.
    Preserves bounded integer ranges when both sides carry ranges, preserves
    array/map element/value types structurally, treats `.void` as bottom, and
    falls back to `.union [t1, t2]` without dropping precision. -/
def typeJoin : S1Type → S1Type → S1Type
  | .void, t2 => t2
  | t1, .void => t1
  | .any, _ => .any
  | _, .any => .any
  | .intRange r1, .intRange r2 => .intRange (r1.join r2)
  | .intAny, .intRange _ => .intAny
  | .intRange _, .intAny => .intAny
  | .intAny, .intAny => .intAny
  | .bool, .bool => .bool
  | .unit, .unit => .unit
  | .atom a1, .atom a2 => if a1 == a2 then .atom a1 else .union [.atom a1, .atom a2]
  | .atomVal a1 p1, .atomVal a2 p2 =>
      if a1 == a2 then .atomVal a1 (typeJoin p1 p2)
      else .union [.atomVal a1 p1, .atomVal a2 p2]
  | .array e1, .array e2 => .array (typeJoin e1 e2)
  | .map k1 v1, .map k2 v2 => .map (typeJoin k1 k2) (typeJoin v1 v2)
  | t1, t2 => .union [t1, t2]

mutual
  theorem typeJoin_sound_left (t1 t2 : S1Type) (v : S1Val)
      (h : valHasType v t1 = true) :
      valHasType v (typeJoin t1 t2) = true := by
    unfold typeJoin
    split
    · rw [valHasType_void] at h; cases h
    · exact h
    · exact valHasType_any v
    · exact valHasType_any v
    · next r1 r2 =>
        rcases (valHasType_intRange_iff v r1).mp h with ⟨n, rfl, hmem⟩
        simp [valHasType, IntRange.join_left r1 r2 n hmem]
    · exact h
    · next r1 =>
        rcases (valHasType_intRange_iff v r1).mp h with ⟨n, rfl, _⟩
        simp [valHasType]
    · exact h
    · exact h
    · exact h
    · split <;> simp [valHasType_union_cons, h]
    · next a1 p1 a2 p2 =>
        split
        · cases v with
          | vAtomVal tv pv =>
              simp [valHasType, Bool.and_eq_true] at h ⊢
              exact ⟨h.1, typeJoin_sound_left p1 p2 pv h.2⟩
          | _ => simp [valHasType] at h
        · simp [valHasType_union_cons, h]
    · next e1 e2 =>
        cases v with
        | vArray xs =>
            simp only [valHasType] at h ⊢
            exact valsHaveElemType_of_forall xs (typeJoin e1 e2) (fun x hx =>
              typeJoin_sound_left e1 e2 x (valsHaveElemType_mem xs e1 h x hx))
        | _ => simp [valHasType] at h
    · next k1 v1 k2 v2 =>
        cases v with
        | vMap kvs =>
            simp only [valHasType] at h ⊢
            exact mapHasTypes_join_left kvs k1 v1 k2 v2 h
        | _ => simp [valHasType] at h
    · simp [valHasType_union_cons, h]
  termination_by (t1.size + t2.size, 0)
  decreasing_by
    all_goals simp_all [S1Type.size, Prod.lex_def]
    all_goals omega

  theorem mapHasTypes_join_left (kvs : List (S1Val × S1Val)) (k1 v1 k2 v2 : S1Type)
      (h : mapHasTypes kvs k1 v1 = true) :
      mapHasTypes kvs (typeJoin k1 k2) (typeJoin v1 v2) = true := by
    match kvs with
    | [] => simp [mapHasTypes]
    | (k, v) :: rest =>
        simp [mapHasTypes, Bool.and_eq_true] at h ⊢
        exact ⟨⟨typeJoin_sound_left k1 k2 k h.1.1, typeJoin_sound_left v1 v2 v h.1.2⟩,
               mapHasTypes_join_left rest k1 v1 k2 v2 h.2⟩
  termination_by (k1.size + v1.size + k2.size + v2.size, kvs.length + 1)
  decreasing_by
    all_goals simp [Prod.lex_def]
    all_goals (have _ := k1.size; have _ := v1.size; have _ := k2.size; have _ := v2.size; omega)
end

mutual
  theorem typeJoin_sound_right (t1 t2 : S1Type) (v : S1Val)
      (h : valHasType v t2 = true) :
      valHasType v (typeJoin t1 t2) = true := by
    unfold typeJoin
    split
    · exact h
    · rw [valHasType_void] at h; cases h
    · exact valHasType_any v
    · exact valHasType_any v
    · next r1 r2 =>
        rcases (valHasType_intRange_iff v r2).mp h with ⟨n, rfl, hmem⟩
        simp [valHasType, IntRange.join_right r1 r2 n hmem]
    · next r2 =>
        rcases (valHasType_intRange_iff v r2).mp h with ⟨n, rfl, _⟩
        simp [valHasType]
    · exact h
    · exact h
    · exact h
    · exact h
    · next a1 a2 =>
        split
        · next heq =>
            have hEq : a1 = a2 := by simpa using heq
            rw [hEq]; exact h
        · simp [valHasType_union_cons, h]
    · next a1 p1 a2 p2 =>
        split
        · next heq =>
            have hEq : a1 = a2 := by simpa using heq
            cases v with
            | vAtomVal tv pv =>
                simp [valHasType, Bool.and_eq_true] at h ⊢
                exact ⟨by rw [hEq]; exact h.1, typeJoin_sound_right p1 p2 pv h.2⟩
            | _ => simp [valHasType] at h
        · simp [valHasType_union_cons, h]
    · next e1 e2 =>
        cases v with
        | vArray xs =>
            simp only [valHasType] at h ⊢
            exact valsHaveElemType_of_forall xs (typeJoin e1 e2) (fun x hx =>
              typeJoin_sound_right e1 e2 x (valsHaveElemType_mem xs e2 h x hx))
        | _ => simp [valHasType] at h
    · next k1 v1 k2 v2 =>
        cases v with
        | vMap kvs =>
            simp only [valHasType] at h ⊢
            exact mapHasTypes_join_right kvs k1 v1 k2 v2 h
        | _ => simp [valHasType] at h
    · simp [valHasType_union_cons, h]
  termination_by (t1.size + t2.size, 0)
  decreasing_by
    all_goals simp_all [S1Type.size, Prod.lex_def]
    all_goals omega

  theorem mapHasTypes_join_right (kvs : List (S1Val × S1Val)) (k1 v1 k2 v2 : S1Type)
      (h : mapHasTypes kvs k2 v2 = true) :
      mapHasTypes kvs (typeJoin k1 k2) (typeJoin v1 v2) = true := by
    match kvs with
    | [] => simp [mapHasTypes]
    | (k, v) :: rest =>
        simp [mapHasTypes, Bool.and_eq_true] at h ⊢
        exact ⟨⟨typeJoin_sound_right k1 k2 k h.1.1, typeJoin_sound_right v1 v2 v h.1.2⟩,
               mapHasTypes_join_right rest k1 v1 k2 v2 h.2⟩
  termination_by (k1.size + v1.size + k2.size + v2.size, kvs.length + 1)
  decreasing_by
    all_goals simp [Prod.lex_def]
    all_goals (have _ := k1.size; have _ := v1.size; have _ := k2.size; have _ := v2.size; omega)
end

/-! ## 3. Type-Carrying Range Environment (`TypedRangeEnv`) & Agreement -/

/-- Type-carrying range environment (`Var -> S1Type` plus `@unreachable` flag),
    upgrading `Env = Map(Utf8String, StaticTypeMeta)` per `CLAUDE_AUDIT S73`. -/
structure TypedRangeEnv where
  bindings : List (VarId × S1Type)
  unreachable : Bool := false
  deriving Repr

/-- Concrete runtime store mapping variables to runtime values. -/
abbrev RuntimeEnv := VarId → Option S1Val

/-- Update runtime store at variable `x`. -/
def updateRuntime (ρ : RuntimeEnv) (x : VarId) (v : S1Val) : RuntimeEnv :=
  fun y => if y == x then some v else ρ y

/-- Lookup a variable's type in a `TypedRangeEnv` (most recent binding wins). -/
def TypedRangeEnv.lookupList : List (VarId × S1Type) → VarId → Option S1Type
  | [], _ => none
  | (y, t) :: rest, x => if y == x then some t else TypedRangeEnv.lookupList rest x

def TypedRangeEnv.lookup (Γ : TypedRangeEnv) (x : VarId) : Option S1Type :=
  TypedRangeEnv.lookupList Γ.bindings x

/-- Remove all bindings for `x` from a binding list. -/
def TypedRangeEnv.clearList : List (VarId × S1Type) → VarId → List (VarId × S1Type)
  | [], _ => []
  | (y, t) :: rest, x =>
      if y == x then TypedRangeEnv.clearList rest x else (y, t) :: TypedRangeEnv.clearList rest x

/-- Clear variable `x` from `Γ`, matching `clear_var_env` in `static_range_eval.zed`. -/
def TypedRangeEnv.clear (Γ : TypedRangeEnv) (x : VarId) : TypedRangeEnv :=
  { Γ with bindings := TypedRangeEnv.clearList Γ.bindings x }

/-- Bind `x ↦ t` in `Γ`, erasing any stale prior binding for `x`. -/
def TypedRangeEnv.bind (Γ : TypedRangeEnv) (x : VarId) (t : S1Type) : TypedRangeEnv :=
  { Γ with bindings := (x, t) :: TypedRangeEnv.clearList Γ.bindings x }

/-- Mark `Γ` as `@unreachable` (dead control-flow path). -/
def TypedRangeEnv.markUnreachable (Γ : TypedRangeEnv) : TypedRangeEnv :=
  { Γ with unreachable := true }

/-- Empty reachable environment. -/
def TypedRangeEnv.empty : TypedRangeEnv :=
  { bindings := [], unreachable := false }

/-- Join two branch environments (`Γ1 ⊔ Γ2`):
    - If `Γ1` is unreachable, returns `Γ2`;
    - If `Γ2` is unreachable, returns `Γ1`;
    - Otherwise keeps variables present in BOTH environments with `typeJoin`. -/
def TypedRangeEnv.joinBindings (b2 : List (VarId × S1Type)) :
    List (VarId × S1Type) → List (VarId × S1Type)
  | [] => []
  | (x, t1) :: rest =>
      match TypedRangeEnv.lookupList b2 x with
      | some t2 => (x, typeJoin t1 t2) :: TypedRangeEnv.joinBindings b2 rest
      | none => TypedRangeEnv.joinBindings b2 rest

def TypedRangeEnv.join (Γ1 Γ2 : TypedRangeEnv) : TypedRangeEnv :=
  if Γ1.unreachable then Γ2
  else if Γ2.unreachable then Γ1
  else { bindings := TypedRangeEnv.joinBindings Γ2.bindings Γ1.bindings, unreachable := false }

/-- Semantic agreement between runtime store `ρ` and static `TypedRangeEnv` `Γ`:
    `Γ` must be reachable (`Γ.unreachable = false`), and every variable typed in
    `Γ` must hold a runtime value satisfying its `S1Type` (including all nested
    bounded integer ranges). -/
def envAgrees (ρ : RuntimeEnv) (Γ : TypedRangeEnv) : Prop :=
  Γ.unreachable = false ∧
  ∀ x t, Γ.lookup x = some t → ∃ v, ρ x = some v ∧ valHasType v t = true

theorem lookupList_clear_eq (bs : List (VarId × S1Type)) (x : VarId) :
    TypedRangeEnv.lookupList (TypedRangeEnv.clearList bs x) x = none := by
  induction bs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨y, t⟩
      simp only [TypedRangeEnv.clearList]
      by_cases h : (y == x) = true
      · simp [h, ih]
      · simp [h, TypedRangeEnv.lookupList, ih]

theorem lookupList_clear_ne (bs : List (VarId × S1Type)) (x z : VarId) (hne : x ≠ z) :
    TypedRangeEnv.lookupList (TypedRangeEnv.clearList bs x) z =
      TypedRangeEnv.lookupList bs z := by
  induction bs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨y, t⟩
      simp only [TypedRangeEnv.clearList]
      by_cases h1 : (y == x) = true
      · have hyx : y = x := by simpa using h1
        subst hyx
        simp [TypedRangeEnv.lookupList, hne, ih]
      · simp [h1, TypedRangeEnv.lookupList, ih]

theorem TypedRangeEnv.lookup_bind_eq (Γ : TypedRangeEnv) (x : VarId) (t : S1Type) :
    (Γ.bind x t).lookup x = some t := by
  simp [TypedRangeEnv.lookup, TypedRangeEnv.bind, TypedRangeEnv.lookupList]

theorem TypedRangeEnv.lookup_bind_ne (Γ : TypedRangeEnv) (x z : VarId) (t : S1Type)
    (hne : x ≠ z) :
    (Γ.bind x t).lookup z = Γ.lookup z := by
  simp [TypedRangeEnv.lookup, TypedRangeEnv.bind, TypedRangeEnv.lookupList,
        hne, lookupList_clear_ne Γ.bindings x z hne]

theorem TypedRangeEnv.lookup_clear_eq (Γ : TypedRangeEnv) (x : VarId) :
    (Γ.clear x).lookup x = none :=
  lookupList_clear_eq Γ.bindings x

theorem TypedRangeEnv.lookup_clear_ne (Γ : TypedRangeEnv) (x z : VarId) (hne : x ≠ z) :
    (Γ.clear x).lookup z = Γ.lookup z :=
  lookupList_clear_ne Γ.bindings x z hne

theorem envAgrees_empty (ρ : RuntimeEnv) : envAgrees ρ TypedRangeEnv.empty := by
  refine ⟨rfl, ?_⟩
  intro x t h
  simp [TypedRangeEnv.empty, TypedRangeEnv.lookup, TypedRangeEnv.lookupList] at h

theorem envAgrees_bind (ρ : RuntimeEnv) (Γ : TypedRangeEnv) (x : VarId)
    (v : S1Val) (t : S1Type)
    (hag : envAgrees ρ Γ) (hvt : valHasType v t = true) :
    envAgrees (updateRuntime ρ x v) (Γ.bind x t) := by
  rcases hag with ⟨hreach, hall⟩
  refine ⟨hreach, ?_⟩
  intro z tz hlook
  by_cases hxz : x = z
  · subst hxz
    rw [TypedRangeEnv.lookup_bind_eq] at hlook
    cases hlook
    exact ⟨v, by simp [updateRuntime], hvt⟩
  · rw [TypedRangeEnv.lookup_bind_ne Γ x z t hxz] at hlook
    rcases hall z tz hlook with ⟨vz, hρz, hvzt⟩
    have hzx : (z == x) = false := by
      cases h : (z == x)
      · rfl
      · exfalso; exact hxz (Eq.symm (by simpa using h))
    exact ⟨vz, by simp [updateRuntime, hzx, hρz], hvzt⟩

theorem envAgrees_bind_same_store (ρ : RuntimeEnv) (Γ : TypedRangeEnv) (x : VarId)
    (v : S1Val) (t : S1Type)
    (hag : envAgrees ρ Γ) (hρx : ρ x = some v) (hvt : valHasType v t = true) :
    envAgrees ρ (Γ.bind x t) := by
  rcases hag with ⟨hreach, hall⟩
  refine ⟨hreach, ?_⟩
  intro z tz hlook
  by_cases hxz : x = z
  · subst hxz
    rw [TypedRangeEnv.lookup_bind_eq] at hlook
    cases hlook
    exact ⟨v, hρx, hvt⟩
  · rw [TypedRangeEnv.lookup_bind_ne Γ x z t hxz] at hlook
    exact hall z tz hlook

theorem envAgrees_clear (ρ : RuntimeEnv) (Γ : TypedRangeEnv) (x : VarId)
    (hag : envAgrees ρ Γ) :
    envAgrees ρ (Γ.clear x) := by
  rcases hag with ⟨hreach, hall⟩
  refine ⟨hreach, ?_⟩
  intro z tz hlook
  by_cases hxz : x = z
  · subst hxz
    rw [TypedRangeEnv.lookup_clear_eq] at hlook
    cases hlook
  · rw [TypedRangeEnv.lookup_clear_ne Γ x z hxz] at hlook
    exact hall z tz hlook

theorem envAgrees_clear_updateRuntime (ρ : RuntimeEnv) (Γ : TypedRangeEnv) (x : VarId)
    (v : S1Val) (hag : envAgrees ρ Γ) :
    envAgrees (updateRuntime ρ x v) (Γ.clear x) := by
  rcases hag with ⟨hreach, hall⟩
  refine ⟨hreach, ?_⟩
  intro z tz hlook
  by_cases hxz : x = z
  · subst hxz
    rw [TypedRangeEnv.lookup_clear_eq] at hlook
    cases hlook
  · rw [TypedRangeEnv.lookup_clear_ne Γ x z hxz] at hlook
    rcases hall z tz hlook with ⟨vz, hρz, hvzt⟩
    have hzx : (z == x) = false := by
      cases h : (z == x)
      · rfl
      · exfalso; exact hxz (Eq.symm (by simpa using h))
    exact ⟨vz, by simp [updateRuntime, hzx, hρz], hvzt⟩

theorem lookup_joinBindings (b1 b2 : List (VarId × S1Type)) (x : VarId) (t : S1Type)
    (hlook : TypedRangeEnv.lookupList (TypedRangeEnv.joinBindings b2 b1) x = some t) :
    ∃ t1 t2,
      TypedRangeEnv.lookupList b1 x = some t1 ∧
      TypedRangeEnv.lookupList b2 x = some t2 ∧
      t = typeJoin t1 t2 := by
  induction b1 with
  | nil => simp [TypedRangeEnv.joinBindings, TypedRangeEnv.lookupList] at hlook
  | cons p rest ih =>
      rcases p with ⟨y, ty1⟩
      simp only [TypedRangeEnv.joinBindings] at hlook
      cases h2 : TypedRangeEnv.lookupList b2 y with
      | none =>
          simp [h2] at hlook
          rcases ih hlook with ⟨t1, t2, hr1, hr2, ht⟩
          by_cases hyx : (y == x) = true
          · have hEq : y = x := by simpa using hyx
            subst hEq
            rw [h2] at hr2; cases hr2
          · exact ⟨t1, t2, by simp [TypedRangeEnv.lookupList, hyx, hr1], hr2, ht⟩
      | some ty2 =>
          simp only [h2, TypedRangeEnv.lookupList] at hlook
          by_cases hyx : (y == x) = true
          · simp only [hyx, ite_true, Option.some.injEq] at hlook
            have hEq : y = x := by simpa using hyx
            subst hEq
            exact ⟨ty1, ty2, by simp [TypedRangeEnv.lookupList], h2, hlook.symm⟩
          · simp only [hyx, Bool.false_eq_true, ite_false] at hlook
            rcases ih hlook with ⟨t1, t2, hr1, hr2, ht⟩
            exact ⟨t1, t2, by simp [TypedRangeEnv.lookupList, hyx, hr1], hr2, ht⟩

theorem envAgrees_join_left (ρ : RuntimeEnv) (Γ1 Γ2 : TypedRangeEnv)
    (h1 : envAgrees ρ Γ1) :
    envAgrees ρ (Γ1.join Γ2) := by
  rcases h1 with ⟨hr1, hall1⟩
  unfold TypedRangeEnv.join
  cases hr2 : Γ2.unreachable
  · simp only [hr1, Bool.false_eq_true, ite_false]
    refine ⟨rfl, ?_⟩
    intro x t hlook
    rcases lookup_joinBindings Γ1.bindings Γ2.bindings x t hlook with ⟨t1, t2, hl1, _, ht⟩
    rcases hall1 x t1 hl1 with ⟨v, hρ, hv1⟩
    subst ht
    exact ⟨v, hρ, typeJoin_sound_left t1 t2 v hv1⟩
  · simp only [hr1, Bool.false_eq_true, ite_false, ite_true]
    exact ⟨hr1, hall1⟩

theorem envAgrees_join_right (ρ : RuntimeEnv) (Γ1 Γ2 : TypedRangeEnv)
    (h2 : envAgrees ρ Γ2) :
    envAgrees ρ (Γ1.join Γ2) := by
  rcases h2 with ⟨hr2, hall2⟩
  unfold TypedRangeEnv.join
  cases hr1 : Γ1.unreachable
  · rw [hr2]
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨rfl, ?_⟩
    intro x t hlook
    rcases lookup_joinBindings Γ1.bindings Γ2.bindings x t hlook with ⟨t1, t2, _, hl2, ht⟩
    rcases hall2 x t2 hl2 with ⟨v, hρ, hv2⟩
    subst ht
    exact ⟨v, hρ, typeJoin_sound_right t1 t2 v hv2⟩
  · simp only [ite_true]
    exact ⟨hr2, hall2⟩

/-! ## 4. Flow-Sensitive Condition Narrowing (`narrowCond`) -/

/-- Integer comparison operators supported by `narrow_env_for_cond` in
    `zed/selfhost/stage1_driver/static_range_eval.zed`. -/
inductive CmpOp where
  | lt
  | le
  | gt
  | ge
  | eq
  | ne
  deriving DecidableEq, Repr

/-- Negate a comparison operator when assuming a condition is `false`. -/
def CmpOp.negate : CmpOp → CmpOp
  | .lt => .ge
  | .le => .gt
  | .gt => .le
  | .ge => .lt
  | .eq => .ne
  | .ne => .eq

/-- Flip operand order (`a op b` ↔ `b (op.swap) a`). -/
def CmpOp.swap : CmpOp → CmpOp
  | .lt => .gt
  | .le => .ge
  | .gt => .lt
  | .ge => .le
  | .eq => .eq
  | .ne => .ne

/-- Exact comparison semantics on `Int`. -/
def CmpOp.eval (op : CmpOp) (a b : Int) : Bool :=
  match op with
  | .lt => decide (a < b)
  | .le => decide (a ≤ b)
  | .gt => decide (b < a)
  | .ge => decide (b ≤ a)
  | .eq => decide (a = b)
  | .ne => decide (a ≠ b)

theorem CmpOp.eval_negate (op : CmpOp) (a b : Int) :
    op.negate.eval a b = !(op.eval a b) := by
  cases op with
  | lt => simp only [CmpOp.negate, CmpOp.eval]; by_cases h : a < b <;> simp [h] <;> omega
  | le => simp only [CmpOp.negate, CmpOp.eval]; by_cases h : a ≤ b <;> simp [h] <;> omega
  | gt => simp only [CmpOp.negate, CmpOp.eval]; by_cases h : b < a <;> simp [h] <;> omega
  | ge => simp only [CmpOp.negate, CmpOp.eval]; by_cases h : b ≤ a <;> simp [h] <;> omega
  | eq => simp only [CmpOp.negate, CmpOp.eval]; by_cases h : a = b <;> simp [h]
  | ne => simp only [CmpOp.negate, CmpOp.eval]; by_cases h : a = b <;> simp [h]

theorem CmpOp.eval_swap (op : CmpOp) (a b : Int) :
    op.swap.eval b a = op.eval a b := by
  cases op <;> simp [CmpOp.swap, CmpOp.eval, eq_comm]

/-- Derive a sound range bound on `a` given `a op b` and `b ∈ rhs`. -/
def cmpUpperBound (op : CmpOp) (rhs : IntRange) : IntRange :=
  match op with
  | .lt => if rhs.hiOpen then IntRange.unbounded else IntRange.atMost (rhs.hi - 1)
  | .le => if rhs.hiOpen then IntRange.unbounded else IntRange.atMost rhs.hi
  | .gt => if rhs.loOpen then IntRange.unbounded else IntRange.atLeast (rhs.lo + 1)
  | .ge => if rhs.loOpen then IntRange.unbounded else IntRange.atLeast rhs.lo
  | .eq => rhs
  | .ne => IntRange.unbounded

theorem cmpUpperBound_sound (op : CmpOp) (rhs : IntRange) (a b : Int)
    (hcmp : op.eval a b = true) (hb : rhs.contains b = true) :
    (cmpUpperBound op rhs).contains a = true := by
  rw [IntRange.contains_iff] at hb
  rcases hb with ⟨hblo, hbhi⟩
  cases op with
  | lt =>
      simp [CmpOp.eval] at hcmp
      cases hhi : rhs.hiOpen
      · rcases hbhi with ho | hle
        · rw [hhi] at ho; cases ho
        · simp [cmpUpperBound, hhi, IntRange.atMost, IntRange.contains_iff]; omega
      · simp [cmpUpperBound, hhi, IntRange.contains_unbounded]
  | le =>
      simp [CmpOp.eval] at hcmp
      cases hhi : rhs.hiOpen
      · rcases hbhi with ho | hle
        · rw [hhi] at ho; cases ho
        · simp [cmpUpperBound, hhi, IntRange.atMost, IntRange.contains_iff]; omega
      · simp [cmpUpperBound, hhi, IntRange.contains_unbounded]
  | gt =>
      simp [CmpOp.eval] at hcmp
      cases hlo : rhs.loOpen
      · rcases hblo with ho | hle
        · rw [hlo] at ho; cases ho
        · simp [cmpUpperBound, hlo, IntRange.atLeast, IntRange.contains_iff]; omega
      · simp [cmpUpperBound, hlo, IntRange.contains_unbounded]
  | ge =>
      simp [CmpOp.eval] at hcmp
      cases hlo : rhs.loOpen
      · rcases hblo with ho | hle
        · rw [hlo] at ho; cases ho
        · simp [cmpUpperBound, hlo, IntRange.atLeast, IntRange.contains_iff]; omega
      · simp [cmpUpperBound, hlo, IntRange.contains_unbounded]
  | eq =>
      simp [CmpOp.eval] at hcmp
      subst hcmp
      rw [IntRange.contains_iff]
      exact ⟨hblo, hbhi⟩
  | ne =>
      simp [cmpUpperBound, IntRange.contains_unbounded]

/-- Narrow an existing integer range `cur` by `x op rhs` (handling `!=` at
    closed endpoints `cur.lo` or `cur.hi` as well as `isEmpty` contradiction). -/
def narrowRangeByCmp (cur : IntRange) (op : CmpOp) (rhs : IntRange) : Option IntRange :=
  let narrowed :=
    match op with
    | .ne =>
        if !rhs.loOpen && !rhs.hiOpen && rhs.lo == rhs.hi then
          let k := rhs.lo
          if !cur.loOpen && cur.lo == k then
            { cur with lo := cur.lo + 1 }
          else if !cur.hiOpen && cur.hi == k then
            { cur with hi := cur.hi - 1 }
          else cur
        else cur
    | _ => cur.intersect (cmpUpperBound op rhs)
  if narrowed.isEmpty then none else some narrowed

def narrowRangeByCmpCore (cur : IntRange) (op : CmpOp) (rhs : IntRange) : IntRange :=
  match op with
  | .ne =>
      if !rhs.loOpen && !rhs.hiOpen && rhs.lo == rhs.hi then
        let k := rhs.lo
        if !cur.loOpen && cur.lo == k then { cur with lo := cur.lo + 1 }
        else if !cur.hiOpen && cur.hi == k then { cur with hi := cur.hi - 1 }
        else cur
      else cur
  | _ => cur.intersect (cmpUpperBound op rhs)

theorem narrowRangeByCmpCore_sound (cur rhs : IntRange) (op : CmpOp) (a b : Int)
    (ha : cur.contains a = true) (hb : rhs.contains b = true) (hcmp : op.eval a b = true) :
    (narrowRangeByCmpCore cur op rhs).contains a = true := by
  cases op with
  | ne =>
      simp [CmpOp.eval] at hcmp
      unfold narrowRangeByCmpCore
      dsimp only
      split
      · next hsing =>
          simp [Bool.and_eq_true] at hsing
          rcases hsing with ⟨⟨hrlo, hrhi⟩, hreq⟩
          rw [IntRange.contains_iff] at hb
          rcases hb with ⟨hblo, hbhi⟩
          have hbeq : b = rhs.lo := by
            rcases hblo with ho | h1
            · rw [hrlo] at ho; cases ho
            · rcases hbhi with ho | h2
              · rw [hrhi] at ho; cases ho
              · omega
          split
          · next hlo =>
              simp [Bool.and_eq_true] at hlo
              rcases hlo with ⟨hclo, hcleq⟩
              rw [IntRange.contains_iff] at ha ⊢
              rcases ha with ⟨halo, hahi⟩
              constructor
              · right
                dsimp only
                rcases halo with ho | h1
                · rw [hclo] at ho; cases ho
                · omega
              · exact hahi
          · split
            · next hhi =>
                simp [Bool.and_eq_true] at hhi
                rcases hhi with ⟨hchi, hchieq⟩
                rw [IntRange.contains_iff] at ha ⊢
                rcases ha with ⟨halo, hahi⟩
                constructor
                · exact halo
                · right
                  dsimp only
                  rcases hahi with ho | h2
                  · rw [hchi] at ho; cases ho
                  · omega
            · exact ha
      · exact ha
  | lt =>
      exact IntRange.intersect_sound cur (cmpUpperBound .lt rhs) a ha
        (cmpUpperBound_sound .lt rhs a b hcmp hb)
  | le =>
      exact IntRange.intersect_sound cur (cmpUpperBound .le rhs) a ha
        (cmpUpperBound_sound .le rhs a b hcmp hb)
  | gt =>
      exact IntRange.intersect_sound cur (cmpUpperBound .gt rhs) a ha
        (cmpUpperBound_sound .gt rhs a b hcmp hb)
  | ge =>
      exact IntRange.intersect_sound cur (cmpUpperBound .ge rhs) a ha
        (cmpUpperBound_sound .ge rhs a b hcmp hb)
  | eq =>
      exact IntRange.intersect_sound cur (cmpUpperBound .eq rhs) a ha
        (cmpUpperBound_sound .eq rhs a b hcmp hb)

theorem narrowRangeByCmp_sound (cur rhs : IntRange) (op : CmpOp) (a b : Int)
    (ha : cur.contains a = true) (hb : rhs.contains b = true) (hcmp : op.eval a b = true) :
    ∃ r', narrowRangeByCmp cur op rhs = some r' ∧ r'.contains a = true := by
  have hmem := narrowRangeByCmpCore_sound cur rhs op a b ha hb hcmp
  have hdef : narrowRangeByCmp cur op rhs =
      if (narrowRangeByCmpCore cur op rhs).isEmpty then none
      else some (narrowRangeByCmpCore cur op rhs) := rfl
  rw [hdef]
  cases hemp : (narrowRangeByCmpCore cur op rhs).isEmpty
  · exact ⟨narrowRangeByCmpCore cur op rhs, rfl, hmem⟩
  · have hfalse := IntRange.isEmpty_unsat _ hemp a
    rw [hfalse] at hmem; cases hmem

/-- Narrow a variable `x` in `Γ` by comparison `x op rhs`. If `x` has an
    integer range (or `intAny`), intersect it with the derived bound; if the
    intersection is empty, mark `Γ` as `@unreachable`. -/
def narrowVarByCmp (Γ : TypedRangeEnv) (x : VarId) (op : CmpOp) (rhs : IntRange) :
    TypedRangeEnv :=
  match Γ.lookup x with
  | some (.intRange cur) =>
      match narrowRangeByCmp cur op rhs with
      | some r' => Γ.bind x (.intRange r')
      | none => Γ.markUnreachable
  | some .intAny =>
      match narrowRangeByCmp IntRange.unbounded op rhs with
      | some r' => Γ.bind x (.intRange r')
      | none => Γ.markUnreachable
  | _ => Γ

theorem narrowVarByCmp_sound (ρ : RuntimeEnv) (Γ : TypedRangeEnv)
    (x : VarId) (op : CmpOp) (rhs : IntRange) (a b : Int)
    (hag : envAgrees ρ Γ) (hρx : ρ x = some (.vInt a))
    (hb : rhs.contains b = true) (hcmp : op.eval a b = true) :
    envAgrees ρ (narrowVarByCmp Γ x op rhs) := by
  unfold narrowVarByCmp
  cases hl : Γ.lookup x with
  | none => exact hag
  | some ty =>
      cases ty with
      | intRange cur =>
          rcases hag.2 x (.intRange cur) hl with ⟨vx, hρx', hvt⟩
          rw [hρx] at hρx'; cases hρx'
          rcases (valHasType_intRange_iff (.vInt a) cur).mp hvt with ⟨a', haeq, hamem⟩
          cases haeq
          rcases narrowRangeByCmp_sound cur rhs op a b hamem hb hcmp with ⟨r', hr', hmem'⟩
          dsimp only; rw [hr']
          exact envAgrees_bind_same_store ρ Γ x (.vInt a) (.intRange r') hag hρx
            (by simp [valHasType, hmem'])
      | intAny =>
          rcases narrowRangeByCmp_sound IntRange.unbounded rhs op a b
            (IntRange.contains_unbounded a) hb hcmp with ⟨r', hr', hmem'⟩
          dsimp only; rw [hr']
          exact envAgrees_bind_same_store ρ Γ x (.vInt a) (.intRange r') hag hρx
            (by simp [valHasType, hmem'])
      | bool | unit | atom _ | atomVal _ _ | array _ | map _ _
      | tuple _ | record _ | union _ | fn _ _ | void | any =>
          exact hag

/-- Extract the integer range of variable `x` from `Γ` (returns `unbounded` for
    `intAny` and `none` for non-integers). -/
def lookupVarIntRange (Γ : TypedRangeEnv) (x : VarId) : Option IntRange :=
  match Γ.lookup x with
  | some .intAny => some IntRange.unbounded
  | some t => extractIntRange t
  | none => none

theorem lookupVarIntRange_sound (ρ : RuntimeEnv) (Γ : TypedRangeEnv) (x : VarId)
    (r : IntRange) (hag : envAgrees ρ Γ) (hl : lookupVarIntRange Γ x = some r) :
    ∃ n, ρ x = some (.vInt n) ∧ r.contains n = true := by
  unfold lookupVarIntRange at hl
  cases hlook : Γ.lookup x with
  | none => rw [hlook] at hl; cases hl
  | some ty =>
      rw [hlook] at hl
      cases ty with
      | intAny =>
          cases hl
          rcases hag.2 x .intAny hlook with ⟨v, hρ, hv⟩
          cases v with
          | vInt n => exact ⟨n, hρ, IntRange.contains_unbounded n⟩
          | _ => simp [valHasType] at hv
      | intRange _ | bool | unit | atom _ | atomVal _ _ | array _ | map _ _
      | tuple _ | record _ | union _ | fn _ _ | void | any =>
          rcases hag.2 x _ hlook with ⟨v, hρ, hv⟩
          rcases extractIntRange_sound _ v r hl hv with ⟨n, rfl, hmem⟩
          exact ⟨n, hρ, hmem⟩

/-- Boolean condition AST for flow-sensitive narrowing across `if`, `while`,
    `until`, and `match ... where` guards. -/
inductive Cond where
  | cBool (b : Bool)
  | cNot (c : Cond)
  | cAnd (c1 c2 : Cond)
  | cOr (c1 c2 : Cond)
  | cCmpConst (x : VarId) (op : CmpOp) (k : Int)
  | cCmpVar (x y : VarId) (op : CmpOp)
  | cIsType (x : VarId) (ty : S1Type)
  deriving Repr

/-- Exact runtime evaluation of `Cond` under runtime store `ρ`. -/
def evalCond (ρ : RuntimeEnv) : Cond → Option Bool
  | .cBool b => some b
  | .cNot c => (evalCond ρ c).map (!·)
  | .cAnd c1 c2 =>
      match evalCond ρ c1 with
      | some false => some false
      | some true => evalCond ρ c2
      | none => none
  | .cOr c1 c2 =>
      match evalCond ρ c1 with
      | some true => some true
      | some false => evalCond ρ c2
      | none => none
  | .cCmpConst x op k =>
      match ρ x with
      | some (.vInt a) => some (op.eval a k)
      | _ => none
  | .cCmpVar x y op =>
      match ρ x, ρ y with
      | some (.vInt a), some (.vInt b) => some (op.eval a b)
      | _, _ => none
  | .cIsType x ty =>
      match ρ x with
      | some v => some (valHasType v ty)
      | none => none

/-- Narrow `Γ` assuming condition `c` evaluates to `truth`, modeling
    `narrow_env_for_cond` in `zed/selfhost/stage1_driver/static_range_eval.zed`. -/
def narrowCond (Γ : TypedRangeEnv) (c : Cond) (truth : Bool) : TypedRangeEnv :=
  if Γ.unreachable then Γ
  else match c with
  | .cBool v => if v != truth then Γ.markUnreachable else Γ
  | .cNot inner => narrowCond Γ inner (!truth)
  | .cAnd c1 c2 =>
      if truth then narrowCond (narrowCond Γ c1 true) c2 true else Γ
  | .cOr c1 c2 =>
      if !truth then narrowCond (narrowCond Γ c1 false) c2 false else Γ
  | .cCmpConst x op k =>
      let effOp := if truth then op else op.negate
      narrowVarByCmp Γ x effOp (IntRange.singleton k)
  | .cCmpVar x y op =>
      let effOp := if truth then op else op.negate
      let Γ1 := match lookupVarIntRange Γ y with
        | some ry => narrowVarByCmp Γ x effOp ry
        | none => Γ
      match lookupVarIntRange Γ x with
      | some rx => narrowVarByCmp Γ1 y effOp.swap rx
      | none => Γ1
  | .cIsType x ty =>
      if truth then
        match Γ.lookup x, ty with
        | some (.intRange r1), .intRange r2 =>
            let r := r1.intersect r2
            if r.isEmpty then Γ.markUnreachable else Γ.bind x (.intRange r)
        | _, _ => Γ.bind x ty
      else Γ

/-- Soundness of flow-sensitive condition narrowing (`narrowCond_sound`):
    if `ρ` agrees with `Γ` and `evalCond ρ c = some truth`, then `ρ` agrees with
    `narrowCond Γ c truth` (preserving reachability AND all narrowed `S1Type`s). -/
theorem narrowCond_sound (ρ : RuntimeEnv) (Γ : TypedRangeEnv) (c : Cond) (truth : Bool)
    (hag : envAgrees ρ Γ) (heval : evalCond ρ c = some truth) :
    envAgrees ρ (narrowCond Γ c truth) := by
  induction c generalizing Γ truth with
  | cBool v =>
      simp only [evalCond, Option.some.injEq] at heval
      subst heval
      simp [narrowCond, hag.1, hag]
  | cNot inner ih =>
      simp only [evalCond, Option.map_eq_some_iff] at heval
      rcases heval with ⟨b, hb, hnot⟩
      have hb' : b = !truth := by cases b <;> cases truth <;> simp_all
      subst hb'
      simp only [narrowCond, hag.1, Bool.false_eq_true, ite_false]
      exact ih Γ (!truth) hag hb
  | cAnd c1 c2 ih1 ih2 =>
      simp only [narrowCond, hag.1, Bool.false_eq_true, ite_false]
      cases truth with
      | false => simp [hag]
      | true =>
          simp only [ite_true]
          simp only [evalCond] at heval
          cases h1 : evalCond ρ c1 with
          | none => rw [h1] at heval; cases heval
          | some b1 =>
              cases b1 with
              | false => rw [h1] at heval; cases heval
              | true =>
                  rw [h1] at heval
                  exact ih2 (narrowCond Γ c1 true) true (ih1 Γ true hag h1) heval
  | cOr c1 c2 ih1 ih2 =>
      simp only [narrowCond, hag.1, Bool.false_eq_true, ite_false]
      cases truth with
      | true => simp [hag]
      | false =>
          simp only [Bool.not_false, ite_true]
          simp only [evalCond] at heval
          cases h1 : evalCond ρ c1 with
          | none => rw [h1] at heval; cases heval
          | some b1 =>
              cases b1 with
              | true => rw [h1] at heval; cases heval
              | false =>
                  rw [h1] at heval
                  exact ih2 (narrowCond Γ c1 false) false (ih1 Γ false hag h1) heval
  | cCmpConst x op k =>
      simp only [narrowCond, hag.1, Bool.false_eq_true, ite_false]
      simp only [evalCond] at heval
      cases hρx : ρ x with
      | none => rw [hρx] at heval; cases heval
      | some vx =>
          cases vx with
          | vInt a =>
              rw [hρx] at heval
              simp only [Option.some.injEq] at heval
              have heff : (if truth then op else op.negate).eval a k = true := by
                cases truth
                · simp [CmpOp.eval_negate, heval]
                · simp [heval]
              have hsing : (IntRange.singleton k).contains k = true := by
                simp [IntRange.singleton, IntRange.closed, IntRange.contains]
              exact narrowVarByCmp_sound ρ Γ x (if truth then op else op.negate)
                (IntRange.singleton k) a k hag hρx hsing heff
          | _ => rw [hρx] at heval; cases heval
  | cCmpVar x y op =>
      simp only [narrowCond, hag.1, Bool.false_eq_true, ite_false]
      simp only [evalCond] at heval
      cases hρx : ρ x with
      | none => rw [hρx] at heval; cases heval
      | some vx =>
          cases vx with
          | vInt a =>
              cases hρy : ρ y with
              | none => rw [hρx, hρy] at heval; cases heval
              | some vy =>
                  cases vy with
                  | vInt b =>
                      rw [hρx, hρy] at heval
                      simp only [Option.some.injEq] at heval
                      have heff : (if truth then op else op.negate).eval a b = true := by
                        cases truth
                        · simp [CmpOp.eval_negate, heval]
                        · simp [heval]
                      have hΓ1 : envAgrees ρ (match lookupVarIntRange Γ y with
                          | some ry => narrowVarByCmp Γ x (if truth then op else op.negate) ry
                          | none => Γ) := by
                        cases hly : lookupVarIntRange Γ y with
                        | none => exact hag
                        | some ry =>
                            rcases lookupVarIntRange_sound ρ Γ y ry hag hly with ⟨b', hρy', hby⟩
                            rw [hρy] at hρy'; cases hρy'
                            exact narrowVarByCmp_sound ρ Γ x (if truth then op else op.negate)
                              ry a b hag hρx hby heff
                      cases hlx : lookupVarIntRange Γ x with
                      | none => exact hΓ1
                      | some rx =>
                          rcases lookupVarIntRange_sound ρ Γ x rx hag hlx with ⟨a', hρx', hax⟩
                          rw [hρx] at hρx'; cases hρx'
                          have hsw : (if truth then op else op.negate).swap.eval b a = true := by
                            rw [CmpOp.eval_swap]; exact heff
                          exact narrowVarByCmp_sound ρ _ y (if truth then op else op.negate).swap
                            rx b a hΓ1 hρy hax hsw
                  | _ => rw [hρx, hρy] at heval; cases heval
          | _ => rw [hρx] at heval; cases heval
  | cIsType x ty =>
      simp only [narrowCond, hag.1, Bool.false_eq_true, ite_false]
      cases truth with
      | false => exact hag
      | true =>
          simp only [ite_true]
          simp only [evalCond] at heval
          cases hρx : ρ x with
          | none => rw [hρx] at heval; cases heval
          | some vx =>
              rw [hρx] at heval
              simp only [Option.some.injEq] at heval
              cases hl : Γ.lookup x with
              | none => exact envAgrees_bind_same_store ρ Γ x vx ty hag hρx heval
              | some curTy =>
                  cases curTy with
                  | intRange r1 =>
                      cases ty with
                      | intRange r2 =>
                          rcases hag.2 x (.intRange r1) hl with ⟨vx', hρx', hv1⟩
                          rw [hρx] at hρx'; cases hρx'
                          rcases (valHasType_intRange_iff vx r1).mp hv1 with ⟨n, rfl, h1⟩
                          rcases (valHasType_intRange_iff (.vInt n) r2).mp heval with ⟨n', hneq, h2⟩
                          cases hneq
                          have hi := IntRange.intersect_sound r1 r2 n h1 h2
                          dsimp only
                          cases hemp : (r1.intersect r2).isEmpty
                          · simp only [Bool.false_eq_true, ite_false]
                            exact envAgrees_bind_same_store ρ Γ x (.vInt n) (.intRange (r1.intersect r2))
                              hag hρx (by simp [valHasType, hi])
                          · have hfalse := IntRange.isEmpty_unsat _ hemp n
                            rw [hfalse] at hi; cases hi
                      | _ => exact envAgrees_bind_same_store ρ Γ x vx _ hag hρx heval
                  | _ => exact envAgrees_bind_same_store ρ Γ x vx ty hag hρx heval

/-- Dead-path refutation theorem: if `narrowCond Γ c truth` marks the branch
    `@unreachable`, then NO runtime store `ρ` agreeing with `Γ` can evaluate
    `c` to `truth`. -/
theorem narrowCond_unreachable_refutes (ρ : RuntimeEnv) (Γ : TypedRangeEnv)
    (c : Cond) (truth : Bool)
    (hag : envAgrees ρ Γ)
    (hunreach : (narrowCond Γ c truth).unreachable = true) :
    evalCond ρ c ≠ some truth := by
  intro heval
  have h := (narrowCond_sound ρ Γ c truth hag heval).1
  rw [hunreach] at h
  exact Bool.false_ne_true h.symm

/-! ## 5. `if` Expression Preservation & Dead-Branch Pruning -/

/-- Type-carrying `if` rule mirroring `#if(ief)` in `static_range_eval.zed`:
    narrows `Γ` for `then` (`truth = true`) and `else` (`truth = false`),
    prunes `@unreachable` dead branches, and joins reachable branch types. -/
def typeIf (Γ : TypedRangeEnv) (c : Cond)
    (thenTy elseTy : TypedRangeEnv → S1Type) : S1Type :=
  let Γt := narrowCond Γ c true
  let Γe := narrowCond Γ c false
  if Γt.unreachable then elseTy Γe
  else if Γe.unreachable then thenTy Γt
  else typeJoin (thenTy Γt) (elseTy Γe)

/-- Preservation theorem for `if` expressions (`typeIf_sound`):
    if `thenEval` and `elseEval` preserve their typed ranges under the narrowed
    branch environments, then evaluating `if c then thenEval else elseEval`
    satisfies `typeIf Γ c thenTy elseTy`. -/
theorem typeIf_sound (ρ : RuntimeEnv) (Γ : TypedRangeEnv) (c : Cond) (b : Bool)
    (thenTy elseTy : TypedRangeEnv → S1Type)
    (vThen vElse : S1Val)
    (hag : envAgrees ρ Γ)
    (hcond : evalCond ρ c = some b)
    (hThen : envAgrees ρ (narrowCond Γ c true) → valHasType vThen (thenTy (narrowCond Γ c true)) = true)
    (hElse : envAgrees ρ (narrowCond Γ c false) → valHasType vElse (elseTy (narrowCond Γ c false)) = true) :
    valHasType (if b then vThen else vElse) (typeIf Γ c thenTy elseTy) = true := by
  unfold typeIf
  cases b with
  | true =>
      have hagt := narrowCond_sound ρ Γ c true hag hcond
      simp only [ite_true, hagt.1, Bool.false_eq_true, ite_false]
      split
      · exact hThen hagt
      · exact typeJoin_sound_left _ _ vThen (hThen hagt)
  | false =>
      have hage := narrowCond_sound ρ Γ c false hag hcond
      simp only [Bool.false_eq_true, ite_false]
      split
      · exact hElse hage
      · simp only [hage.1, Bool.false_eq_true, ite_false]
        exact typeJoin_sound_right _ _ vElse (hElse hage)

/-! ## 6. Array & Map Indexing + `else` Atom-Stripping Soundness -/

/-- Runtime semantics of array indexing `arr[idx]`: returns `xs[idx]` when in
    bounds, or `.vAtom TAG_OUT_OF_BOUNDS` otherwise. -/
def evalArrayIndex (xs : List S1Val) (idx : Int) : S1Val :=
  if h : 0 ≤ idx ∧ idx.toNat < xs.length then
    xs[idx.toNat]'(h.2)
  else
    .vAtom TAG_OUT_OF_BOUNDS

/-- Static type of array indexing `arr[idx]` under `S1Type`:
    `[T][i] : T | #outOfBounds` (fail-closed `.any` for non-arrays). -/
def typeArrayIndex : S1Type → S1Type
  | .array elemTy => .union [elemTy, .atom TAG_OUT_OF_BOUNDS]
  | _ => .any

theorem typeArrayIndex_sound (xs : List S1Val) (arrTy : S1Type) (idx : Int)
    (harr : valHasType (.vArray xs) arrTy = true) :
    valHasType (evalArrayIndex xs idx) (typeArrayIndex arrTy) = true := by
  cases arrTy with
  | array et =>
      simp only [typeArrayIndex, evalArrayIndex]
      split
      · next h =>
          simp only [valHasType] at harr
          have hmem : xs[idx.toNat]'(h.2) ∈ xs := List.getElem_mem h.2
          have hel := valsHaveElemType_mem xs et harr _ hmem
          simp [valHasType_union_cons, hel]
      · simp [valHasType, valHasAnyType]
  | any | void | intAny | intRange _ | bool | unit | atom _ | atomVal _ _
  | map _ _ | tuple _ | record _ | union _ | fn _ _ =>
      simp [typeArrayIndex, valHasType_any]

/-- Runtime semantics of map lookup `m[k]` / `m.get(k)`: returns the first
    matching value (by key equality predicate `eqKey`) or `.vAtom TAG_NOT_FOUND`. -/
def evalMapIndex (eqKey : S1Val → S1Val → Bool) :
    List (S1Val × S1Val) → S1Val → S1Val
  | [], _ => .vAtom TAG_NOT_FOUND
  | (k, v) :: rest, target =>
      if eqKey k target then v else evalMapIndex eqKey rest target

/-- Static type of map indexing `m[k]` under `S1Type`:
    `Map(K, V)[k] : V | #notFound` (fail-closed `.any` for non-maps). -/
def typeMapIndex : S1Type → S1Type
  | .map _ valTy => .union [valTy, .atom TAG_NOT_FOUND]
  | _ => .any

theorem evalMapIndex_mem_or_notFound (eqKey : S1Val → S1Val → Bool)
    (kvs : List (S1Val × S1Val)) (kt vt : S1Type) (target : S1Val)
    (hmap : mapHasTypes kvs kt vt = true) :
    valHasType (evalMapIndex eqKey kvs target) vt = true ∨
    evalMapIndex eqKey kvs target = .vAtom TAG_NOT_FOUND := by
  induction kvs with
  | nil => exact Or.inr rfl
  | cons p rest ih =>
      rcases p with ⟨k, v⟩
      simp [mapHasTypes, Bool.and_eq_true] at hmap
      simp only [evalMapIndex]
      split
      · exact Or.inl hmap.1.2
      · exact ih hmap.2

theorem typeMapIndex_sound (eqKey : S1Val → S1Val → Bool)
    (kvs : List (S1Val × S1Val)) (mapTy : S1Type) (target : S1Val)
    (hmap : valHasType (.vMap kvs) mapTy = true) :
    valHasType (evalMapIndex eqKey kvs target) (typeMapIndex mapTy) = true := by
  cases mapTy with
  | map kt vt =>
      simp only [valHasType] at hmap
      simp only [typeMapIndex]
      rcases evalMapIndex_mem_or_notFound eqKey kvs kt vt target hmap with hv | hnf
      · simp [valHasType_union_cons, hv]
      · rw [hnf]; simp [valHasType, valHasAnyType]
  | any | void | intAny | intRange _ | bool | unit | atom _ | atomVal _ _
  | array _ | tuple _ | record _ | union _ | fn _ _ =>
      simp [typeMapIndex, valHasType_any]

/-- Predicate: `true` iff `v` is a bare atom `.vAtom _`. -/
def isBareAtom : S1Val → Bool
  | .vAtom _ => true
  | _ => false

/- Strip bare `.atom` members from a union (recursively), modeling the
   non-failure payload extraction of `else` (`eval_else_base_meta`). -/
mutual
  def stripAtoms : S1Type → S1Type
    | .atom _ => .void
    | .union ms => stripAtomsList ms
    | t => t

  def stripAtomsList : List S1Type → S1Type
    | [] => .void
    | [m] => stripAtoms m
    | m :: m2 :: rest => typeJoin (stripAtoms m) (stripAtomsList (m2 :: rest))
end

mutual
  theorem stripAtoms_sound (t : S1Type) (v : S1Val)
      (ht : valHasType v t = true) (hno : isBareAtom v = false) :
      valHasType v (stripAtoms t) = true := by
    cases t with
    | atom tag =>
        cases v with
        | vAtom _ => simp [isBareAtom] at hno
        | _ => simp [valHasType] at ht
    | union ms =>
        simp only [stripAtoms]
        rw [valHasType_union_iff] at ht
        exact stripAtomsList_sound ms v ht hno
    | intAny | intRange _ | bool | unit | atomVal _ _ | array _ | map _ _
    | tuple _ | record _ | fn _ _ | void | any =>
        simpa [stripAtoms] using ht

  theorem stripAtomsList_sound (ms : List S1Type) (v : S1Val)
      (ht : valHasAnyType v ms = true) (hno : isBareAtom v = false) :
      valHasType v (stripAtomsList ms) = true := by
    match ms with
    | [] => simp [valHasAnyType] at ht
    | [m] =>
        simp [valHasAnyType] at ht
        exact stripAtoms_sound m v ht hno
    | m :: m2 :: rest =>
        rw [valHasAnyType, Bool.or_eq_true] at ht
        simp only [stripAtomsList]
        rcases ht with hm | hrest
        · exact typeJoin_sound_left _ _ v (stripAtoms_sound m v hm hno)
        · exact typeJoin_sound_right _ _ v (stripAtomsList_sound (m2 :: rest) v hrest hno)
end

/-- Static type of `base else fallback`: strips bare atoms from `baseTy` and
    joins with `fallbackTy`. -/
def typeElse (baseTy fallbackTy : S1Type) : S1Type :=
  typeJoin (stripAtoms baseTy) fallbackTy

/-- Runtime evaluation of `base else fallback`: if `baseVal` is a bare atom
    (error/sentinel), returns `fallbackVal`, else passes `baseVal` through. -/
def evalElse (baseVal fallbackVal : S1Val) : S1Val :=
  if isBareAtom baseVal then fallbackVal else baseVal

theorem typeElse_sound (baseVal fallbackVal : S1Val) (baseTy fallbackTy : S1Type)
    (hb : valHasType baseVal baseTy = true)
    (hf : valHasType fallbackVal fallbackTy = true) :
    valHasType (evalElse baseVal fallbackVal) (typeElse baseTy fallbackTy) = true := by
  unfold evalElse typeElse
  cases ha : isBareAtom baseVal
  · simp only [Bool.false_eq_true, ite_false]
    exact typeJoin_sound_left _ _ baseVal (stripAtoms_sound baseTy baseVal hb ha)
  · simp only [ite_true]
    exact typeJoin_sound_right _ _ fallbackVal hf

/-- Corollary: `arr[i] else fallback` on `[int[lo..=hi]]` with `fallback : int[lo2..=hi2]`
    preserves `.intRange (r1.join r2)`! -/
theorem arrayIndex_else_preserves_range (xs : List S1Val) (idx : Int)
    (fallbackVal : S1Val) (r1 r2 : IntRange)
    (harr : valHasType (.vArray xs) (.array (.intRange r1)) = true)
    (hfb : valHasType fallbackVal (.intRange r2) = true) :
    valHasType (evalElse (evalArrayIndex xs idx) fallbackVal)
      (.intRange (r1.join r2)) = true := by
  have h1 := typeArrayIndex_sound xs (.array (.intRange r1)) idx harr
  have h2 := typeElse_sound (evalArrayIndex xs idx) fallbackVal
    (typeArrayIndex (.array (.intRange r1))) (.intRange r2) h1 hfb
  simpa [typeArrayIndex, typeElse, stripAtoms, stripAtomsList, typeJoin] using h2

/-- Corollary: `m[k] else fallback` on `Map(K, int[lo..=hi])` with `fallback : int[lo2..=hi2]`
    preserves `.intRange (r1.join r2)`! -/
theorem mapIndex_else_preserves_range (eqKey : S1Val → S1Val → Bool)
    (kvs : List (S1Val × S1Val)) (kt : S1Type) (target fallbackVal : S1Val)
    (r1 r2 : IntRange)
    (hmap : valHasType (.vMap kvs) (.map kt (.intRange r1)) = true)
    (hfb : valHasType fallbackVal (.intRange r2) = true) :
    valHasType (evalElse (evalMapIndex eqKey kvs target) fallbackVal)
      (.intRange (r1.join r2)) = true := by
  have h1 := typeMapIndex_sound eqKey kvs (.map kt (.intRange r1)) target hmap
  have h2 := typeElse_sound (evalMapIndex eqKey kvs target) fallbackVal
    (typeMapIndex (.map kt (.intRange r1))) (.intRange r2) h1 hfb
  simpa [typeMapIndex, typeElse, stripAtoms, stripAtomsList, typeJoin] using h2

/-! ## 7. Tuple Destructuring & Record Projection / Destructuring / `with` Updates -/

/-- Bind a list of variables to `.any` (fail-closed fallback that clears any
    stale outer ranges on arity mismatch or non-tuple scrutinee). -/
def bindVarsAny : TypedRangeEnv → List VarId → TypedRangeEnv
  | Γ, [] => Γ
  | Γ, x :: xs => bindVarsAny (Γ.bind x .any) xs

/-- Bind a list of variables pointwise to a list of types. -/
def bindVarsTypes : TypedRangeEnv → List VarId → List S1Type → TypedRangeEnv
  | Γ, [], _ => Γ
  | Γ, x :: xs, t :: ts => bindVarsTypes (Γ.bind x t) xs ts
  | Γ, x :: xs, [] => bindVarsAny (Γ.bind x .any) xs

/-- Runtime update of a list of variables with corresponding values. -/
def updateRuntimeList : RuntimeEnv → List VarId → List S1Val → RuntimeEnv
  | ρ, [], _ => ρ
  | ρ, _, [] => ρ
  | ρ, x :: xs, v :: vs => updateRuntimeList (updateRuntime ρ x v) xs vs

/-- Type-carrying tuple destructuring `(x1, ..., xn) = scrut`:
    when `scrutTy = .tuple ts` with matching arity, binds each `xi ↦ ti`
    (preserving per-slot bounded integer ranges!); otherwise fails closed by
    binding every `xi ↦ .any` so no stale outer range can leak. -/
def bindTuplePat (Γ : TypedRangeEnv) (vars : List VarId) (scrutTy : S1Type) :
    TypedRangeEnv :=
  match scrutTy with
  | .tuple ts =>
      if vars.length == ts.length then bindVarsTypes Γ vars ts
      else bindVarsAny Γ vars
  | _ => bindVarsAny Γ vars

theorem envAgrees_bindVarsAny (ρ : RuntimeEnv) (Γ : TypedRangeEnv)
    (vars : List VarId) (vs : List S1Val)
    (hag : envAgrees ρ Γ) (hlen : vars.length = vs.length) :
    envAgrees (updateRuntimeList ρ vars vs) (bindVarsAny Γ vars) := by
  induction vars generalizing ρ Γ vs with
  | nil =>
      cases vs with
      | nil => exact hag
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases vs with
      | nil => simp at hlen
      | cons v vs =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          exact ih (updateRuntime ρ x v) (Γ.bind x .any) vs
            (envAgrees_bind ρ Γ x v .any hag (valHasType_any v)) hlen

theorem envAgrees_bindVarsTypes (ρ : RuntimeEnv) (Γ : TypedRangeEnv)
    (vars : List VarId) (vs : List S1Val) (ts : List S1Type)
    (hag : envAgrees ρ Γ)
    (hlen : vars.length = vs.length)
    (htup : valsHaveTupleTypes vs ts = true) :
    envAgrees (updateRuntimeList ρ vars vs) (bindVarsTypes Γ vars ts) := by
  induction vars generalizing ρ Γ vs ts with
  | nil =>
      cases vs with
      | nil => exact hag
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases vs with
      | nil => simp at hlen
      | cons v vs =>
          cases ts with
          | nil => simp [valsHaveTupleTypes] at htup
          | cons t ts =>
              simp only [List.length_cons, Nat.succ.injEq] at hlen
              simp [valsHaveTupleTypes, Bool.and_eq_true] at htup
              exact ih (updateRuntime ρ x v) (Γ.bind x t) vs ts
                (envAgrees_bind ρ Γ x v t hag htup.1) hlen htup.2

/-- Soundness of tuple destructuring (`bindTuplePat_sound`): preserves all
    per-slot bounded integer ranges when `scrutTy = .tuple ts` and fails closed
    otherwise. -/
theorem bindTuplePat_sound (ρ : RuntimeEnv) (Γ : TypedRangeEnv)
    (vars : List VarId) (vs : List S1Val) (scrutTy : S1Type)
    (hag : envAgrees ρ Γ)
    (hscrut : valHasType (.vTuple vs) scrutTy = true)
    (hlen : vars.length = vs.length) :
    envAgrees (updateRuntimeList ρ vars vs) (bindTuplePat Γ vars scrutTy) := by
  unfold bindTuplePat
  cases scrutTy with
  | tuple ts =>
      simp only [valHasType] at hscrut
      dsimp only
      split
      · exact envAgrees_bindVarsTypes ρ Γ vars vs ts hag hlen hscrut
      · exact envAgrees_bindVarsAny ρ Γ vars vs hag hlen
  | any | void | intAny | intRange _ | bool | unit | atom _ | atomVal _ _
  | array _ | map _ _ | record _ | union _ | fn _ _ =>
      exact envAgrees_bindVarsAny ρ Γ vars vs hag hlen

/-- Static type of record field projection `r.fid` (fail-closed `.any` if not
    a record or field not present). -/
def typeRecordField (recTy : S1Type) (fid : FieldId) : S1Type :=
  match recTy with
  | .record fs =>
      match lookupFieldTy fs fid with
      | some t => t
      | none => .any
  | _ => .any

theorem typeRecordField_sound (fs : List (FieldId × S1Val)) (recTy : S1Type)
    (fid : FieldId) (v : S1Val)
    (hrec : valHasType (.vRecord fs) recTy = true)
    (hlook : lookupFieldVal fs fid = some v) :
    valHasType v (typeRecordField recTy fid) = true := by
  cases recTy with
  | record ft =>
      simp only [valHasType] at hrec
      simp only [typeRecordField]
      cases hft : lookupFieldTy ft fid with
      | none => exact valHasType_any v
      | some tf =>
          rcases recordHasTypes_lookup fs ft hrec fid tf hft with ⟨v', hlook', hv'⟩
          rw [hlook] at hlook'; cases hlook'
          exact hv'
  | any | void | intAny | intRange _ | bool | unit | atom _ | atomVal _ _
  | array _ | map _ _ | tuple _ | union _ | fn _ _ =>
      simp [typeRecordField, valHasType_any]

/-- Type-carrying record destructuring `{ f1: x1, ..., fn: xn } = r`. -/
def bindRecordPat (Γ : TypedRangeEnv) (scrutTy : S1Type) :
    List (FieldId × VarId) → TypedRangeEnv
  | [] => Γ
  | (fid, x) :: rest => bindRecordPat (Γ.bind x (typeRecordField scrutTy fid)) scrutTy rest

/-- Runtime update for record destructuring when every destructured field exists. -/
def updateRuntimeRecord (ρ : RuntimeEnv) (fs : List (FieldId × S1Val)) :
    List (FieldId × VarId) → Option RuntimeEnv
  | [] => some ρ
  | (fid, x) :: rest =>
      match lookupFieldVal fs fid with
      | some v => updateRuntimeRecord (updateRuntime ρ x v) fs rest
      | none => none

theorem bindRecordPat_sound (ρ ρ' : RuntimeEnv) (Γ : TypedRangeEnv)
    (fs : List (FieldId × S1Val)) (scrutTy : S1Type)
    (pats : List (FieldId × VarId))
    (hag : envAgrees ρ Γ)
    (hrec : valHasType (.vRecord fs) scrutTy = true)
    (hupd : updateRuntimeRecord ρ fs pats = some ρ') :
    envAgrees ρ' (bindRecordPat Γ scrutTy pats) := by
  induction pats generalizing ρ Γ with
  | nil =>
      simp only [updateRuntimeRecord, Option.some.injEq] at hupd
      subst hupd
      exact hag
  | cons p rest ih =>
      rcases p with ⟨fid, x⟩
      simp only [updateRuntimeRecord] at hupd
      cases hlook : lookupFieldVal fs fid with
      | none => rw [hlook] at hupd; cases hupd
      | some v =>
          rw [hlook] at hupd
          have hvt := typeRecordField_sound fs scrutTy fid v hrec hlook
          exact ih (updateRuntime ρ x v) (Γ.bind x (typeRecordField scrutTy fid))
            (envAgrees_bind ρ Γ x v (typeRecordField scrutTy fid) hag hvt) hupd

/-- Static type of record `with` update `r with { fid = e }`:
    replaces `fid` with `newFieldTy` (erasing any stale range for `fid`) while
    preserving the exact `S1Type` (and bounded ranges!) of all untouched fields. -/
def typeRecordWith (baseTy : S1Type) (fid : FieldId) (newFieldTy : S1Type) : S1Type :=
  match baseTy with
  | .record ft => .record (updateFieldTy ft fid newFieldTy)
  | _ => .any

theorem typeRecordWith_sound (fs : List (FieldId × S1Val)) (baseTy : S1Type)
    (fid : FieldId) (vNew : S1Val) (tNew : S1Type)
    (hbase : valHasType (.vRecord fs) baseTy = true)
    (hnew : valHasType vNew tNew = true) :
    valHasType (.vRecord (updateFieldVal fs fid vNew))
      (typeRecordWith baseTy fid tNew) = true := by
  cases baseTy with
  | record ft =>
      simp only [valHasType, typeRecordWith] at hbase ⊢
      exact recordHasTypes_update fs ft hbase fid vNew tNew hnew
  | any | void | intAny | intRange _ | bool | unit | atom _ | atomVal _ _
  | array _ | map _ _ | tuple _ | union _ | fn _ _ =>
      simp [typeRecordWith, valHasType_any]

theorem typeRecordWith_preserves_other_field (ft : List (FieldId × S1Type))
    (fid fid' : FieldId) (tNew : S1Type) (hne : fid ≠ fid') :
    typeRecordField (typeRecordWith (.record ft) fid tNew) fid' =
      typeRecordField (.record ft) fid' := by
  simp [typeRecordWith, typeRecordField, lookupFieldTy_update_ne ft fid fid' tNew hne]

/-! ## 8. Union Payload Extraction, Residual Tag Removal & `match` Narrowing -/

/- Extract the joined payload type for a specific tagged variant `tag` from any
   `S1Type` (recursively flattening nested unions). Returns `.void` if `tag`
   cannot match and `.any` if any matching member is `.any`. -/
mutual
  def unionTagPayloadTy (t : S1Type) (tag : TagId) : S1Type :=
    match t with
    | .any => .any
    | .atomVal t0 p => if t0 == tag then p else .void
    | .union ms => unionTagPayloadTyList ms tag
    | _ => .void

  def unionTagPayloadTyList (ms : List S1Type) (tag : TagId) : S1Type :=
    match ms with
    | [] => .void
    | m :: rest => typeJoin (unionTagPayloadTy m tag) (unionTagPayloadTyList rest tag)
end

mutual
  theorem unionTagPayloadTy_sound (t : S1Type) (tag : TagId) (payload : S1Val)
      (ht : valHasType (.vAtomVal tag payload) t = true) :
      valHasType payload (unionTagPayloadTy t tag) = true := by
    cases t with
    | any => simp [unionTagPayloadTy, valHasType_any]
    | atomVal t0 p =>
        simp [valHasType, Bool.and_eq_true] at ht
        rcases ht with ⟨htag, hp⟩
        have heq : (t0 == tag) = true := by
          have : tag = t0 := by simpa using htag
          subst this; simp
        simp [unionTagPayloadTy, heq, hp]
    | union ms =>
        simp only [unionTagPayloadTy]
        rw [valHasType_union_iff] at ht
        exact unionTagPayloadTyList_sound ms tag payload ht
    | void | intAny | intRange _ | bool | unit | atom _ | array _
    | map _ _ | tuple _ | record _ | fn _ _ =>
        simp [valHasType] at ht

  theorem unionTagPayloadTyList_sound (ms : List S1Type) (tag : TagId) (payload : S1Val)
      (ht : valHasAnyType (.vAtomVal tag payload) ms = true) :
      valHasType payload (unionTagPayloadTyList ms tag) = true := by
    match ms with
    | [] => simp [valHasAnyType] at ht
    | m :: rest =>
        rw [valHasAnyType, Bool.or_eq_true] at ht
        simp only [unionTagPayloadTyList]
        rcases ht with hm | hrest
        · exact typeJoin_sound_left _ _ payload (unionTagPayloadTy_sound m tag payload hm)
        · exact typeJoin_sound_right _ _ payload (unionTagPayloadTyList_sound rest tag payload hrest)
end

/-- Predicate: `true` iff runtime value `v` has atom/variant tag `tag`. -/
def valHasTag (v : S1Val) (tag : TagId) : Bool :=
  match v with
  | .vAtom t => t == tag
  | .vAtomVal t _ => t == tag
  | _ => false

/- Remove handled tag `tag` (both bare `.atom tag` and payload `.atomVal tag _`)
   from a scrutinee type to compute the residual union type for subsequent
   `match` arms. -/
mutual
  def removeTagFromType (t : S1Type) (tag : TagId) : S1Type :=
    match t with
    | .atom t0 => if t0 == tag then .void else .atom t0
    | .atomVal t0 p => if t0 == tag then .void else .atomVal t0 p
    | .union ms => removeTagFromList ms tag
    | other => other

  def removeTagFromList (ms : List S1Type) (tag : TagId) : S1Type :=
    match ms with
    | [] => .void
    | m :: rest => typeJoin (removeTagFromType m tag) (removeTagFromList rest tag)
end

mutual
  theorem removeTagFromType_sound (t : S1Type) (tag : TagId) (v : S1Val)
      (ht : valHasType v t = true) (hno : valHasTag v tag = false) :
      valHasType v (removeTagFromType t tag) = true := by
    cases t with
    | atom t0 =>
        cases v with
        | vAtom tv =>
            simp only [valHasType] at ht
            simp only [valHasTag] at hno
            have htv : tv = t0 := by simpa using ht
            subst htv
            simp [removeTagFromType, hno, valHasType]
        | _ => simp [valHasType] at ht
    | atomVal t0 p =>
        cases v with
        | vAtomVal tv pv =>
            simp only [valHasType, Bool.and_eq_true] at ht
            simp only [valHasTag] at hno
            have htv : tv = t0 := by simpa using ht.1
            subst htv
            simp [removeTagFromType, hno, valHasType, ht.2]
        | _ => simp [valHasType] at ht
    | union ms =>
        simp only [removeTagFromType]
        rw [valHasType_union_iff] at ht
        exact removeTagFromList_sound ms tag v ht hno
    | any | void | intAny | intRange _ | bool | unit | array _
    | map _ _ | tuple _ | record _ | fn _ _ =>
        simpa [removeTagFromType] using ht

  theorem removeTagFromList_sound (ms : List S1Type) (tag : TagId) (v : S1Val)
      (ht : valHasAnyType v ms = true) (hno : valHasTag v tag = false) :
      valHasType v (removeTagFromList ms tag) = true := by
    match ms with
    | [] => simp [valHasAnyType] at ht
    | m :: rest =>
        rw [valHasAnyType, Bool.or_eq_true] at ht
        simp only [removeTagFromList]
        rcases ht with hm | hrest
        · exact typeJoin_sound_left _ _ v (removeTagFromType_sound m tag v hm hno)
        · exact typeJoin_sound_right _ _ v (removeTagFromList_sound rest tag v hrest hno)
end

/-- Pattern AST for `match` arms. -/
inductive MatchPat where
  | pWild
  | pVar (x : VarId)
  | pAtom (tag : TagId)
  | pAtomVal (tag : TagId) (x : VarId)
  | pTuple (xs : List VarId)
  | pIs (ty : S1Type) (x : VarId)
  deriving Repr

/-- Exact runtime pattern matching producing an updated store on match. -/
def evalMatchPat (ρ : RuntimeEnv) (v : S1Val) : MatchPat → Option RuntimeEnv
  | .pWild => some ρ
  | .pVar x => some (updateRuntime ρ x v)
  | .pAtom tag =>
      match v with
      | .vAtom tv => if tv == tag then some ρ else none
      | _ => none
  | .pAtomVal tag x =>
      match v with
      | .vAtomVal tv pv => if tv == tag then some (updateRuntime ρ x pv) else none
      | _ => none
  | .pTuple xs =>
      match v with
      | .vTuple vs => if xs.length == vs.length then some (updateRuntimeList ρ xs vs) else none
      | _ => none
  | .pIs ty x =>
      if valHasType v ty then some (updateRuntime ρ x v) else none

/-- Static `TypedRangeEnv` update for a matching `match` arm pattern. -/
def bindMatchPat (Γ : TypedRangeEnv) (scrutTy : S1Type) : MatchPat → TypedRangeEnv
  | .pWild => Γ
  | .pVar x => Γ.bind x scrutTy
  | .pAtom _ => Γ
  | .pAtomVal tag x => Γ.bind x (unionTagPayloadTy scrutTy tag)
  | .pTuple xs => bindTuplePat Γ xs scrutTy
  | .pIs ty x => Γ.bind x ty

/-- Soundness of `match` pattern binding (`bindMatchPat_sound`):
    whenever `v : scrutTy` matches `pat` yielding store `ρ'`, `ρ'` agrees with
    `bindMatchPat Γ scrutTy pat`. -/
theorem bindMatchPat_sound (ρ ρ' : RuntimeEnv) (Γ : TypedRangeEnv)
    (v : S1Val) (scrutTy : S1Type) (pat : MatchPat)
    (hag : envAgrees ρ Γ)
    (hv : valHasType v scrutTy = true)
    (hmatch : evalMatchPat ρ v pat = some ρ') :
    envAgrees ρ' (bindMatchPat Γ scrutTy pat) := by
  cases pat with
  | pWild =>
      simp only [evalMatchPat, Option.some.injEq] at hmatch
      subst hmatch; exact hag
  | pVar x =>
      simp only [evalMatchPat, Option.some.injEq] at hmatch
      subst hmatch
      exact envAgrees_bind ρ Γ x v scrutTy hag hv
  | pAtom tag =>
      cases v with
      | vAtom tv =>
          simp only [evalMatchPat] at hmatch
          split at hmatch
          · simp only [Option.some.injEq] at hmatch; subst hmatch; exact hag
          · cases hmatch
      | _ => simp [evalMatchPat] at hmatch
  | pAtomVal tag x =>
      cases v with
      | vAtomVal tv pv =>
          simp only [evalMatchPat] at hmatch
          split at hmatch
          · next heq =>
              simp only [Option.some.injEq] at hmatch
              subst hmatch
              have htv : tv = tag := by simpa using heq
              subst htv
              have hp := unionTagPayloadTy_sound scrutTy tv pv hv
              exact envAgrees_bind ρ Γ x pv (unionTagPayloadTy scrutTy tv) hag hp
          · cases hmatch
      | _ => simp [evalMatchPat] at hmatch
  | pTuple xs =>
      cases v with
      | vTuple vs =>
          simp only [evalMatchPat] at hmatch
          split at hmatch
          · next hlen =>
              simp only [Option.some.injEq] at hmatch
              subst hmatch
              have hlen' : xs.length = vs.length := by simpa using hlen
              exact bindTuplePat_sound ρ Γ xs vs scrutTy hag hv hlen'
          · cases hmatch
      | _ => simp [evalMatchPat] at hmatch
  | pIs ty x =>
      simp only [evalMatchPat] at hmatch
      split at hmatch
      · next hty =>
          simp only [Option.some.injEq] at hmatch
          subst hmatch
          exact envAgrees_bind ρ Γ x v ty hag hty
      · cases hmatch

/-- Irrefutable prior-arm negated-guard narrowing, mirroring
    `narrow_match_prior_arm` in `zed/selfhost/stage1_driver/static_range_facts.zed`:
    ONLY when a prior arm's pattern is irrefutable (`pWild` here, whose guard
    references outer variables directly) does falling through the arm imply
    `guard = false` in `Γ`! Refutable patterns (`pAtom`, `pAtomVal`, `pTuple`,
    `pIs`) MUST NOT apply the negated guard to `Γ`. -/
def narrowMatchPriorArm (Γ : TypedRangeEnv) (pat : MatchPat) (guard : Option Cond) :
    TypedRangeEnv :=
  match pat, guard with
  | .pWild, some g => narrowCond Γ g false
  | _, _ => Γ

theorem narrowMatchPriorArm_sound (ρ : RuntimeEnv) (Γ : TypedRangeEnv)
    (pat : MatchPat) (guard : Option Cond)
    (hag : envAgrees ρ Γ)
    (hfail : pat = .pWild → ∀ g, guard = some g → evalCond ρ g = some false) :
    envAgrees ρ (narrowMatchPriorArm Γ pat guard) := by
  cases pat with
  | pWild =>
      cases guard with
      | none => exact hag
      | some g =>
          exact narrowCond_sound ρ Γ g false hag (hfail rfl g rfl)
  | pVar _ | pAtom _ | pAtomVal _ _ | pTuple _ | pIs _ _ =>
      exact hag

/-- Full `match` arm body environment: binds the pattern AND narrows by the
    optional `where` guard (`truth = true`). -/
def matchArmBodyEnv (Γ : TypedRangeEnv) (scrutTy : S1Type)
    (pat : MatchPat) (guard : Option Cond) : TypedRangeEnv :=
  let Γp := bindMatchPat Γ scrutTy pat
  match guard with
  | none => Γp
  | some g => narrowCond Γp g true

theorem matchArmBodyEnv_sound (ρ ρ' : RuntimeEnv) (Γ : TypedRangeEnv)
    (v : S1Val) (scrutTy : S1Type) (pat : MatchPat) (guard : Option Cond)
    (hag : envAgrees ρ Γ)
    (hv : valHasType v scrutTy = true)
    (hmatch : evalMatchPat ρ v pat = some ρ')
    (hguard : ∀ g, guard = some g → evalCond ρ' g = some true) :
    envAgrees ρ' (matchArmBodyEnv Γ scrutTy pat guard) := by
  have hagp := bindMatchPat_sound ρ ρ' Γ v scrutTy pat hag hv hmatch
  unfold matchArmBodyEnv
  cases guard with
  | none => exact hagp
  | some g => exact narrowCond_sound ρ' (bindMatchPat Γ scrutTy pat) g true hagp (hguard g rfl)

/-! ## 9. Loops (`initial` Typed Invariants, `while`/`until` Narrowing & Primed Updates) -/

/-- Specification of a loop-carried variable `initial x : ty = initVal`. -/
structure LoopVarSpec where
  var : VarId
  field : FieldId
  ty : S1Type
  deriving Repr

/-- Bind all loop-carried variables to their declared invariant types in `Γ`. -/
def bindLoopSpecs : TypedRangeEnv → List LoopVarSpec → TypedRangeEnv
  | Γ, [] => Γ
  | Γ, s :: rest => bindLoopSpecs (Γ.bind s.var s.ty) rest

/-- Record type returned by a Zed `loop` expression (`{ f1: T1, ..., fn: Tn }`),
    modeling `bind_loop_fields` in `static_range_eval.zed`. -/
def loopResultRecordTy (specs : List LoopVarSpec) : S1Type :=
  .record (specs.map (fun s => (s.field, s.ty)))

/-- Multi-step bounded loop execution: while `whileCond` evaluates to `some true`
    (up to `fuel` iterations), applies the primed-update step function `stepFn`. -/
def runLoop (whileCond : Cond) (stepFn : RuntimeEnv → RuntimeEnv) :
    Nat → RuntimeEnv → RuntimeEnv
  | 0, ρ => ρ
  | fuel + 1, ρ =>
      match evalCond ρ whileCond with
      | some true => runLoop whileCond stepFn fuel (stepFn ρ)
      | _ => ρ

/-- Inductive Loop Invariant Preservation Theorem (`loop_invariant_preserved`):
    if `ρ0` agrees with `Γ_loop` (init check passes), and `stepFn` preserves
    `Γ_loop` whenever `ρ` satisfies the `while`-narrowed environment
    `narrowCond Γ_loop whileCond true` (primed update check passes), then after
    ANY number of iterations `fuel`, `runLoop whileCond stepFn fuel ρ0` STILL
    agrees with `Γ_loop`! -/
theorem loop_invariant_preserved (whileCond : Cond) (stepFn : RuntimeEnv → RuntimeEnv)
    (Γ_loop : TypedRangeEnv)
    (hStep : ∀ ρ, envAgrees ρ (narrowCond Γ_loop whileCond true) → envAgrees (stepFn ρ) Γ_loop) :
    ∀ fuel ρ0, envAgrees ρ0 Γ_loop → envAgrees (runLoop whileCond stepFn fuel ρ0) Γ_loop := by
  intro fuel
  induction fuel with
  | zero =>
      intro ρ0 h0; exact h0
  | succ k ih =>
      intro ρ0 h0
      simp only [runLoop]
      cases hc : evalCond ρ0 whileCond with
      | none => exact h0
      | some b =>
          cases b with
          | false => exact h0
          | true =>
              have hnarrow := narrowCond_sound ρ0 Γ_loop whileCond true h0 hc
              exact ih (stepFn ρ0) (hStep ρ0 hnarrow)

/-- Loop Exit Narrowing Theorem (`loop_exit_sound`):
    when a loop terminates because `whileCond` evaluates to `some false`, the
    final store agrees with `narrowCond Γ_loop whileCond false`. -/
theorem loop_exit_sound (whileCond : Cond) (stepFn : RuntimeEnv → RuntimeEnv)
    (Γ_loop : TypedRangeEnv) (fuel : Nat) (ρ0 : RuntimeEnv)
    (h0 : envAgrees ρ0 Γ_loop)
    (hStep : ∀ ρ, envAgrees ρ (narrowCond Γ_loop whileCond true) → envAgrees (stepFn ρ) Γ_loop)
    (hexit : evalCond (runLoop whileCond stepFn fuel ρ0) whileCond = some false) :
    envAgrees (runLoop whileCond stepFn fuel ρ0) (narrowCond Γ_loop whileCond false) := by
  have hinv := loop_invariant_preserved whileCond stepFn Γ_loop hStep fuel ρ0 h0
  exact narrowCond_sound _ Γ_loop whileCond false hinv hexit

/-- Loop Record Field Preservation Theorem:
    if a loop's store `ρ` agrees with `Γ` and `s` has `Γ.lookup s.var = some s.ty`,
    then `ρ s.var` holds a value satisfying `s.ty` (preserving bounded integer
    ranges on `lp.acc`!). -/
theorem loop_record_field_preserves_range (ρ : RuntimeEnv) (Γ : TypedRangeEnv)
    (s : LoopVarSpec)
    (hag : envAgrees ρ Γ)
    (hs : Γ.lookup s.var = some s.ty) :
    ∃ v, ρ s.var = some v ∧ valHasType v s.ty = true :=
  hag.2 s.var s.ty hs

/-! ## 10. Collection `.map` Range Preservation (`[T].map(f : T -> U) : [U]`) -/

/-- Static typing rule for collection `.map`:
    given `arr : [elemTy]` and `f : paramTy -> retTy`, checks contravariant
    element compatibility `subType elemTy paramTy = true` and yields `[retTy]`;
    fails closed to `.any` otherwise. -/
def typeArrayMap (arrTy fnTy : S1Type) : S1Type :=
  match arrTy, fnTy with
  | .array elemTy, .fn paramTy retTy =>
      if subType elemTy paramTy then .array retTy else .any
  | _, _ => .any

/-- Runtime evaluation of `arr.map(f)`. -/
def evalArrayMap (f : S1Val → S1Val) (xs : List S1Val) : List S1Val :=
  xs.map f

/-- Collection `.map` Range Preservation Theorem (`typeArrayMap_sound`):
    if `xs : [elemTy]`, `elemTy <: paramTy` (semantically witnessed by `hcompat`),
    and `f` maps every `paramTy` value to a `retTy` value, then `xs.map f`
    satisfies `typeArrayMap (.array elemTy) (.fn paramTy retTy) = .array retTy`. -/
theorem typeArrayMap_sound (xs : List S1Val) (elemTy paramTy retTy : S1Type)
    (f : S1Val → S1Val)
    (harr : valHasType (.vArray xs) (.array elemTy) = true)
    (hsub : subType elemTy paramTy = true)
    (hcompat : ∀ v, valHasType v elemTy = true → valHasType v paramTy = true)
    (hf : ∀ v, valHasType v paramTy = true → valHasType (f v) retTy = true) :
    valHasType (.vArray (evalArrayMap f xs))
      (typeArrayMap (.array elemTy) (.fn paramTy retTy)) = true := by
  simp only [typeArrayMap, hsub, ite_true, valHasType, evalArrayMap]
  simp only [valHasType] at harr
  apply valsHaveElemType_of_forall
  intro y hy
  rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
  exact hf x (hcompat x (valsHaveElemType_mem xs elemTy harr x hx))

/-- Specialized `.map` + `arr[i] else fallback` composition theorem:
    mapping `[int[rIn]]` through `f : int[rParam] -> int[rOut]` (with `rIn ⊆ rParam`)
    and then indexing with `else fallback : int[rFb]` preserves
    `int[rOut.join rFb]` end-to-end! -/
theorem arrayMap_then_index_else_sound (xs : List S1Val) (rIn rParam rOut rFb : IntRange)
    (f : S1Val → S1Val) (idx : Int) (fallbackVal : S1Val)
    (harr : valHasType (.vArray xs) (.array (.intRange rIn)) = true)
    (hsub : rIn.subrange rParam = true)
    (hf : ∀ v, valHasType v (.intRange rParam) = true → valHasType (f v) (.intRange rOut) = true)
    (hfb : valHasType fallbackVal (.intRange rFb) = true) :
    valHasType (evalElse (evalArrayIndex (evalArrayMap f xs) idx) fallbackVal)
      (.intRange (rOut.join rFb)) = true := by
  have hsubTy : subType (.intRange rIn) (.intRange rParam) = true := by
    simp [subType, hsub]
  have hcompat : ∀ v, valHasType v (.intRange rIn) = true → valHasType v (.intRange rParam) = true := by
    intro v hv
    rcases (valHasType_intRange_iff v rIn).mp hv with ⟨n, rfl, hmem⟩
    simp [valHasType, IntRange.subrange_sound rIn rParam n hsub hmem]
  have hmapped := typeArrayMap_sound xs (.intRange rIn) (.intRange rParam) (.intRange rOut)
    f harr hsubTy hcompat hf
  simp only [typeArrayMap, hsubTy, ite_true] at hmapped
  exact arrayIndex_else_preserves_range (evalArrayMap f xs) idx fallbackVal rOut rFb hmapped hfb

/-! ## 11. End-to-End `#divByZero` Safety, Positive Witnesses & 10 Counterexample Refutations -/

/-- Master End-to-End Unchecked Division Safety Theorem:
    whenever `ρ` agrees with `Γ` (`TypedRangeEnv`), variable `d` has a type `ty`
    whose `extractIntRange ty = some r` satisfies `r.excludesZero = true`,
    then `ρ d` is guaranteed to be some non-zero integer `n` and `checkedDiv num n`
    NEVER traps with `.divByZeroTrap`. -/
theorem typedRangeEnv_div_safe (ρ : RuntimeEnv) (Γ : TypedRangeEnv)
    (d : VarId) (ty : S1Type) (r : IntRange) (num : Int)
    (hag : envAgrees ρ Γ)
    (hlook : Γ.lookup d = some ty)
    (hext : extractIntRange ty = some r)
    (hex : r.excludesZero = true) :
    ∃ n, ρ d = some (.vInt n) ∧ checkedDiv num n ≠ .divByZeroTrap := by
  rcases hag.2 d ty hlook with ⟨v, hρd, hvty⟩
  rcases extractIntRange_sound ty v r hext hvty with ⟨n, rfl, hmem⟩
  exact ⟨n, hρd, checkedDiv_safe_of_range r num n hex hmem⟩

/-- Positive helper ranges & types for executable witnesses and counterexamples. -/
def posRange : IntRange := IntRange.closed 1 10
def posTy : S1Type := .intRange posRange
def nonNegRange : IntRange := IntRange.closed 0 10
def nonNegTy : S1Type := .intRange nonNegRange

/-- Positive Witness 1: `if x > 0` narrows `x : int[0..=10]` to `1..=10`
    (excluding zero) in `then`, and `0..=0` in `else`. -/
theorem witness_pos_if_narrowing :
    let Γ0 := TypedRangeEnv.empty.bind 0 nonNegTy
    let c := Cond.cCmpConst 0 .gt 0
    (narrowCond Γ0 c true).lookup 0 = some (.intRange (IntRange.closed 1 10)) ∧
    (narrowCond Γ0 c false).lookup 0 = some (.intRange (IntRange.closed 0 0)) ∧
    (IntRange.closed 1 10).excludesZero = true := by
  simp [TypedRangeEnv.empty, TypedRangeEnv.bind, TypedRangeEnv.clearList, TypedRangeEnv.lookup,
        TypedRangeEnv.lookupList, nonNegTy, nonNegRange, IntRange.closed, IntRange.singleton,
        IntRange.atLeast, IntRange.atMost, IntRange.intersect, IntRange.isEmpty, IntRange.excludesZero,
        narrowCond, narrowVarByCmp, narrowRangeByCmp, cmpUpperBound, CmpOp.negate]

/-- Positive Witness 2: `arr[i] else 1` on `[1..=10]` preserves `1..=10`
    (excluding zero), and `m[k] else 1` on `Map(int, 1..=10)` preserves `1..=10`. -/
theorem witness_pos_array_map_else :
    typeElse (typeArrayIndex (.array posTy)) posTy = posTy ∧
    typeElse (typeMapIndex (.map .intAny posTy)) posTy = posTy ∧
    posRange.excludesZero = true := by
  simp [posTy, posRange, IntRange.closed, IntRange.join, IntRange.excludesZero,
        typeElse, typeArrayIndex, typeMapIndex, stripAtoms, stripAtomsList, typeJoin]

/-- Positive Witness 3: Tuple destructuring `(a, b) = t` on `(1..=10, int)`
    preserves `a : 1..=10` and `b : int`, while record `with` preserves
    untouched field ranges. -/
theorem witness_pos_tuple_and_record_with :
    let Γt := bindTuplePat TypedRangeEnv.empty [0, 1] (.tuple [posTy, .intAny])
    let rTy := S1Type.record [(10, posTy), (11, .intAny)]
    let rTy2 := typeRecordWith rTy 11 posTy
    Γt.lookup 0 = some posTy ∧
    Γt.lookup 1 = some .intAny ∧
    typeRecordField rTy2 10 = posTy ∧
    typeRecordField rTy2 11 = posTy := by
  simp [bindTuplePat, bindVarsTypes, TypedRangeEnv.empty, TypedRangeEnv.bind,
        TypedRangeEnv.clearList, TypedRangeEnv.lookup, TypedRangeEnv.lookupList,
        typeRecordWith, typeRecordField, updateFieldTy, removeFieldTy, lookupFieldTy]

/-- Positive Witness 4: Union payload extraction `#ok(x)` on `#ok(1..=10) | #err(int)`
    recovers `1..=10`, and removing `#err` leaves `#ok(1..=10)`. -/
theorem witness_pos_union_match :
    let uTy : S1Type := .union [.atomVal TAG_OK posTy, .atomVal TAG_ERR .intAny]
    unionTagPayloadTy uTy TAG_OK = posTy ∧
    unionTagPayloadTy uTy TAG_ERR = .intAny ∧
    removeTagFromType uTy TAG_ERR = .atomVal TAG_OK posTy := by
  simp [TAG_OK, TAG_ERR, posTy, unionTagPayloadTy, unionTagPayloadTyList,
        removeTagFromType, removeTagFromList, typeJoin]

/-- Positive Witness 5: Collection `.map` preserves `[1..=10].map(f : 1..=10 -> 2..=20) : [2..=20]`. -/
theorem witness_pos_array_map :
    let outRange := IntRange.closed 2 20
    typeArrayMap (.array posTy) (.fn posTy (.intRange outRange)) =
      .array (.intRange outRange) ∧
    outRange.excludesZero = true := by
  simp [posTy, posRange, IntRange.closed, IntRange.subrange, IntRange.excludesZero,
        typeArrayMap, subType]

/-! ### 10 Concrete Counterexample Refutation Theorems (Buggy Variants Fail!) -/

/-- Buggy flat `else` unwrapper: picks the first `intRange` in a union and
    ignores unbounded `int` members. -/
def buggyElseFirstRange : List S1Type → Option IntRange
  | [] => none
  | .intRange r :: _ => some r
  | _ :: rest => buggyElseFirstRange rest

/-- Buggy tuple destructuring: fails to clear stale outer ranges on arity mismatch. -/
def buggyBindTuplePat (Γ : TypedRangeEnv) (vars : List VarId) (scrutTy : S1Type) :
    TypedRangeEnv :=
  match scrutTy with
  | .tuple ts => if vars.length == ts.length then bindVarsTypes Γ vars ts else Γ
  | _ => Γ

/-- Buggy record `with` update: retains stale old field type when new field is `intAny`. -/
def buggyTypeRecordWith (baseTy : S1Type) (fid : FieldId) (newFieldTy : S1Type) : S1Type :=
  match baseTy, newFieldTy with
  | .record ft, .intAny => .record ft
  | .record ft, t => .record (updateFieldTy ft fid t)
  | _, _ => .any

/-- Buggy union payload extraction: merges all payloads regardless of tag. -/
def buggyUnionPayloadAnyTag : List S1Type → S1Type
  | [] => .void
  | .atomVal _ p :: _ => p
  | _ :: rest => buggyUnionPayloadAnyTag rest

/-- Buggy `if` narrowing: forgets to negate condition in the `else` branch. -/
def buggyNarrowElse (Γ : TypedRangeEnv) (c : Cond) : TypedRangeEnv :=
  narrowCond Γ c true

/-- Buggy prior-arm guard narrowing: applies negated guard even for refutable `#ok(x)`. -/
def buggyNarrowMatchPriorArm (Γ : TypedRangeEnv) (_pat : MatchPat) (guard : Option Cond) :
    TypedRangeEnv :=
  match guard with
  | some g => narrowCond Γ g false
  | none => Γ

/-- Buggy `.map` typing: ignores contravariant element-to-parameter check `subType elemTy paramTy`. -/
def buggyTypeArrayMap (arrTy fnTy : S1Type) : S1Type :=
  match arrTy, fnTy with
  | .array _, .fn _ retTy => .array retTy
  | _, _ => .any

/-- Buggy map indexing: drops `#notFound` from the result type. -/
def buggyTypeMapIndex : S1Type → S1Type
  | .map _ valTy => valTy
  | _ => .any

/-- Counterexample 1 (Flat `else` Skipping Unbounded `int`):
    On `1..=10 | int | #none`, `buggyElseFirstRange` claims `1..=10` (non-zero),
    while `0` fits the union and traps on `checkedDiv 100 0`. Sound `stripAtoms`
    yields `intAny` (`extractIntRange = none`). -/
theorem counterexample_1_buggy_else_skips_unbounded_int :
    let uTy : S1Type := .union [posTy, .intAny, .atom TAG_NONE]
    buggyElseFirstRange [posTy, .intAny, .atom TAG_NONE] = some posRange ∧
    extractIntRange (stripAtoms uTy) = none ∧
    valHasType (.vInt 0) uTy = true ∧
    checkedDiv 100 0 = .divByZeroTrap := by
  simp [posTy, posRange, IntRange.closed, buggyElseFirstRange, stripAtoms, stripAtomsList,
        typeJoin, extractIntRange, valHasType, valHasAnyType, IntRange.contains, checkedDiv]

/-- Counterexample 2 (Tuple Destructuring Arity-Mismatch Stale Range Leak):
    Outer `x : 1..=10` is rebound by `(x, y) = (0, 1, 2)` (arity mismatch).
    `buggyBindTuplePat` retains stale `x : 1..=10` while `x = 0` traps;
    sound `bindTuplePat` resets `x` to `.any` (`extractIntRange = none`). -/
theorem counterexample_2_buggy_tuple_stale_range :
    let Γ0 := TypedRangeEnv.empty.bind 0 posTy
    let scrutTy : S1Type := .tuple [.intAny, .intAny, .intAny]
    (buggyBindTuplePat Γ0 [0, 1] scrutTy).lookup 0 = some posTy ∧
    (bindTuplePat Γ0 [0, 1] scrutTy).lookup 0 = some .any ∧
    checkedDiv 100 0 = .divByZeroTrap := by
  simp [TypedRangeEnv.empty, TypedRangeEnv.bind, TypedRangeEnv.clearList,
        TypedRangeEnv.lookup, TypedRangeEnv.lookupList,
        buggyBindTuplePat, bindTuplePat, bindVarsAny, checkedDiv]

/-- Counterexample 3 (Record `with` Stale Range Retention):
    Updating `r : { d: 1..=10 }` with `{ d = unknown_zero }` (`intAny`):
    `buggyTypeRecordWith` keeps stale `d : 1..=10` while runtime `r'.d = 0` traps;
    sound `typeRecordWith` updates `d` to `.intAny`. -/
theorem counterexample_3_buggy_record_with_stale_range :
    let rTy : S1Type := .record [(10, posTy)]
    typeRecordField (buggyTypeRecordWith rTy 10 .intAny) 10 = posTy ∧
    typeRecordField (typeRecordWith rTy 10 .intAny) 10 = .intAny ∧
    lookupFieldVal (updateFieldVal [(10, .vInt 5)] 10 (.vInt 0)) 10 = some (.vInt 0) ∧
    checkedDiv 100 0 = .divByZeroTrap := by
  simp [buggyTypeRecordWith, typeRecordWith, typeRecordField, updateFieldTy,
        removeFieldTy, lookupFieldTy, updateFieldVal, lookupFieldVal, checkedDiv]

/-- Counterexample 4 (Union Cross-Variant Payload Leakage):
    On `#ok(1..=10) | #err(int)`, `buggyUnionPayloadAnyTag` leaks `1..=10` into
    the `#err` arm where payload `0` traps; sound `unionTagPayloadTy` returns
    `.intAny` for `TAG_ERR`. -/
theorem counterexample_4_buggy_union_cross_variant_leak :
    let ms : List S1Type := [.atomVal TAG_OK posTy, .atomVal TAG_ERR .intAny]
    let uTy : S1Type := .union ms
    buggyUnionPayloadAnyTag ms = posTy ∧
    unionTagPayloadTy uTy TAG_ERR = .intAny ∧
    valHasType (.vAtomVal TAG_ERR (.vInt 0)) uTy = true ∧
    checkedDiv 100 0 = .divByZeroTrap := by
  simp [TAG_OK, TAG_ERR, buggyUnionPayloadAnyTag, unionTagPayloadTy, unionTagPayloadTyList,
        typeJoin, valHasType, valHasAnyType, checkedDiv]

/-- Counterexample 5 (`if` Else-Branch Missing Condition Negation):
    In `if x > 0 then ... else ...` with `x : 0..=10` and runtime `x = 0`,
    `buggyNarrowElse` narrows `x` to `1..=10` in the `else` branch even though
    `x = 0` enters `else` and traps! Sound `narrowCond Γ0 c false` yields `0..=0`. -/
theorem counterexample_5_buggy_if_else_no_negation :
    let Γ0 := TypedRangeEnv.empty.bind 0 nonNegTy
    let c := Cond.cCmpConst 0 .gt 0
    (buggyNarrowElse Γ0 c).lookup 0 = some posTy ∧
    (narrowCond Γ0 c false).lookup 0 = some (.intRange (IntRange.closed 0 0)) ∧
    posRange.contains 0 = false ∧
    checkedDiv 100 0 = .divByZeroTrap := by
  simp [posTy, posRange, nonNegTy, nonNegRange, IntRange.closed, IntRange.singleton,
        IntRange.atLeast, IntRange.atMost, IntRange.intersect, IntRange.isEmpty, IntRange.contains,
        TypedRangeEnv.empty, TypedRangeEnv.bind, TypedRangeEnv.clearList,
        TypedRangeEnv.lookup, TypedRangeEnv.lookupList,
        buggyNarrowElse, narrowCond, narrowVarByCmp, narrowRangeByCmp, cmpUpperBound,
        CmpOp.negate, checkedDiv]

/-- Counterexample 6 (Prior-Arm Negated Guard Applied to Refutable Pattern):
    Arm 1 is `#ok(_) where y == 0` (refutable!). When scrutinee is `#err(0)`
    and `y = 0`, Arm 1 fails because the pattern didn't match — NOT because
    `y != 0`! `buggyNarrowMatchPriorArm` falsely narrows `y : 0..=10` to
    `1..=10` (excluding zero) while runtime `y = 0` traps. Sound
    `narrowMatchPriorArm` leaves `y : 0..=10` untouched. -/
theorem counterexample_6_buggy_refutable_prior_arm_guard :
    let Γ0 := TypedRangeEnv.empty.bind 1 nonNegTy
    let g := Cond.cCmpConst 1 .eq 0
    (buggyNarrowMatchPriorArm Γ0 (.pAtomVal TAG_OK 0) (some g)).lookup 1 = some posTy ∧
    (narrowMatchPriorArm Γ0 (.pAtomVal TAG_OK 0) (some g)).lookup 1 = some nonNegTy ∧
    checkedDiv 100 0 = .divByZeroTrap := by
  simp [posTy, posRange, nonNegTy, nonNegRange, IntRange.closed, IntRange.singleton,
        IntRange.isEmpty, TypedRangeEnv.empty, TypedRangeEnv.bind, TypedRangeEnv.clearList,
        TypedRangeEnv.lookup, TypedRangeEnv.lookupList,
        buggyNarrowMatchPriorArm, narrowMatchPriorArm, narrowCond, narrowVarByCmp,
        narrowRangeByCmp, CmpOp.negate, checkedDiv]

/-- Counterexample 7 (Unverified Loop Primed Update Violating Initial Invariant):
    `initial x : 1..=10 = 5; while x > 0; x' = x - 5` starts in `1..=10`,
    but after 1 iteration reaches `x = 0` (outside `1..=10`) and traps!
    Demonstrates why `loop_invariant_preserved` MUST require `hStep` verification. -/
theorem counterexample_7_unverified_loop_primed_update :
    let ρ0 : RuntimeEnv := fun y => if y == 0 then some (.vInt 5) else none
    let stepBad : RuntimeEnv → RuntimeEnv := fun ρ =>
      match ρ 0 with
      | some (.vInt n) => updateRuntime ρ 0 (.vInt (n - 5))
      | _ => ρ
    let ρ1 := runLoop (Cond.cCmpConst 0 .gt 0) stepBad 1 ρ0
    posRange.contains 5 = true ∧
    ρ1 0 = some (.vInt 0) ∧
    posRange.contains 0 = false ∧
    checkedDiv 100 0 = .divByZeroTrap := by
  simp [posRange, IntRange.closed, IntRange.contains, runLoop, evalCond, CmpOp.eval,
        updateRuntime, checkedDiv]

/-- Counterexample 8 (`.map` Ignoring Contravariant Parameter Check):
    Mapping `arr = [0] : [int]` with `f : 1..=10 -> 1..=10`: `buggyTypeArrayMap`
    accepts it and claims output `[1..=10]`, passing `0` to `f` (which traps on
    its parameter); sound `typeArrayMap` rejects (`subType .intAny posTy = false`)
    and fails closed to `.any`. -/
theorem counterexample_8_buggy_array_map_no_contravariance :
    buggyTypeArrayMap (.array .intAny) (.fn posTy posTy) = .array posTy ∧
    typeArrayMap (.array .intAny) (.fn posTy posTy) = .any ∧
    subType .intAny posTy = false ∧
    checkedDiv 100 0 = .divByZeroTrap := by
  simp [posTy, posRange, IntRange.closed, buggyTypeArrayMap, typeArrayMap, subType, checkedDiv]

/-- Counterexample 9 (Map Indexing Dropping `#notFound`):
    On empty map `{} : Map(int, 1..=10)`, `evalMapIndex` returns
    `.vAtom TAG_NOT_FOUND`, which does NOT inhabit `buggyTypeMapIndex = 1..=10`,
    whereas sound `typeMapIndex` returns `1..=10 | #notFound` which inhabits it. -/
theorem counterexample_9_buggy_map_index_drops_notFound :
    let mTy : S1Type := .map .intAny posTy
    let res := evalMapIndex (fun _ _ => false) [] (.vInt 42)
    valHasType res (buggyTypeMapIndex mTy) = false ∧
    valHasType res (typeMapIndex mTy) = true := by
  simp [posTy, evalMapIndex, buggyTypeMapIndex, typeMapIndex, valHasType, valHasAnyType]

/-- Counterexample 10 (Array Indexing Dropping `#outOfBounds`):
    Indexing `[5] : [1..=10]` at out-of-bounds index `1` returns
    `.vAtom TAG_OUT_OF_BOUNDS`, which does NOT inhabit `posTy`, whereas sound
    `typeArrayIndex` returns `1..=10 | #outOfBounds` which inhabits it. -/
theorem counterexample_10_array_index_outOfBounds :
    let res := evalArrayIndex [.vInt 5] 1
    valHasType res posTy = false ∧
    valHasType res (typeArrayIndex (.array posTy)) = true := by
  simp [posTy, evalArrayIndex, typeArrayIndex, valHasType, valHasAnyType]

end ZedVerify.Stage1S73TypedRangeEnvPreservationSound
