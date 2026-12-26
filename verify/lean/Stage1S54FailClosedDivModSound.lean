/-
  Wave 62 — Stage 1 CLAUDE_AUDIT S54: Inverted Fail-Closed `div`/`mod` Static
  Divisor Verification Soundness (`verify/lean/Stage1S54FailClosedDivModSound.lean`).

  NOTE ON SCOPE (per `CLAUDE_AUDIT L1`):
  This file is a mechanized Lean 4.36 formal soundness model proof of the Zed
  Stage 1 inverted fail-closed static `#divByZero` verifier (`CLAUDE_AUDIT S54`),
  upgrading `zed/selfhost/stage1_driver/s5_div_check.zed` from its fail-open
  `uncon`-tracked fallback (`else { #ok }`) to a strict fail-closed discipline:

    An unchecked `div`/`mod`/`/` operation is accepted IF AND ONLY IF its
    divisor is statically proven non-zero (`div`, integer `/`) or strictly
    positive (`mod`) — or the operation is explicitly handled (`else #divByZero`,
    `match` covering `#divByZero`, `#divByZero`-carrying return type) or is a
    floating-point `f64` `/`.

  Formalized components and mechanized theorems:
    1. Signed integer interval lattice (`IntRange`) with open/closed bounds,
       inclusion (`subrange`), zero exclusion (`excludesZero`), strict positivity
       (`isStrictlyPos`), interval arithmetic (`add`, `sub`, `neg`), `join`,
       and `meet` narrowing — all proven sound.
    2. Exact Zed runtime semantics for Euclidean `div` (`b = 0` fails),
       strictly-positive `mod` (`b ≤ 0` fails), and `f64` `/` (never `#divByZero`),
       establishing strict separation between `b ≠ 0` and `b > 0`.
    3. Path-sensitive static context (`DivCtx`) tracking variable ranges, path
       `nonzero`/`pos` sets (variables and struct fields), `f64` variables,
       `dbzHandled` flag, and function/method return ranges, together with
       semantic satisfaction (`EnvSat`) and variable-clearing preservation.
    4. Comparison polarity flipping (`flipCmp`), operand swapping (`swapCmp`),
       `recordCmpSign`, interval narrowing (`narrowRangeCmp`), and full boolean
       guard narrowing (`narrowDivCtx`) across `!`, `&&`, `||`, and all six
       comparison operators (`==`, `!=`, `<`, `<=`, `>`, `>=`).
    5. Pattern coverage (`patsCoverDbz`) for `#wild`, `#name`, `#is(#anyAtom)`,
       `#atom(#divByZero)`, and `#or` patterns, and the exact biconditional
       characterization of `checkDivRhsFailClosed`:
         `checkDivRhsFailClosed cx op lhs rhs = .ok ↔ ...`
    6. Full fail-closed expression verifier (`checkExpr`) covering constants,
       bounded ranges, dominating `if` and early-return guards, short-circuit
       `&&`/`||`, single- and multi-target bindings with shadowing reset,
       `else` and `match` handlers, `while` loops with mutated-variable
       invalidation and guard narrowing, bounded `for lo..hi` loops, and
       `lambda` boundaries (resetting `dbzHandled := false` and clearing
       shadowed parameters while preserving non-shadowed captures).
    7. Fuel-indexed operational semantics with explicit `#divByZero` fault
       propagation and closure invocation, proving end-to-end runtime safety
       (`checkExpr_sound`, `whileLoop_sound_all_iters`, `forRange_sound_all_iters`,
       `lambda_call_sound`).
    8. Complete workspace verification (`checkWorkspace`) across ALL top-level
       declaration kinds: `#function`, `#method` (with `self` field ranges),
       and `#test` blocks — proving end-to-end safety for each.
    9. Fail-closed rejection theorems and strict dominance over the buggy
       fail-open checker (`s5_div_check.zed` line 221 `else { #ok }`).
   10. Concrete counterexample refutation theorems (CE1–CE9) proving why nine
       buggy/unsound checker variants fail and reach `#divByZero`, alongside
       a positive witness suite confirming valid idioms are accepted.

  Aligned with:
    - `zed/selfhost/stage1_driver/s5_div_check.zed`
    - `zed/selfhost/stage1_driver/static_range_eval.zed`
    - `zed/selfhost/stage1_driver/static_facets.zed`

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib imports).
  Zero trust assumptions: zero `sorry`, zero `admit`, zero `axiom`, zero
  `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`, zero
  `native_decide`, zero `Lean.ofReduceBool`. Verified under
  `lean --trust=0 -DwarningAsError=true` and `leanchecker --fresh`.
-/

namespace ZedVerify.Stage1S54FailClosedDivModSound

/-! ============================================================================
    SECTION 1: SIGNED INTEGER INTERVALS (`IntRange`), ARITHMETIC & LATTICE
    ============================================================================ -/

/-- Minimum signed 64-bit integer (`-2^63`). -/
def I64_MIN : Int := -9223372036854775808

/-- Maximum signed 64-bit integer (`2^63 - 1`). -/
def I64_MAX : Int := 9223372036854775807

/-- Integer interval with optional open lower/upper ends, modeling
    `StaticTypeMeta`'s `(range_lo, meta_hi_incl, lo_open, hi_open)` fields. -/
structure IntRange where
  lo : Int
  hi : Int
  loOpen : Bool := false
  hiOpen : Bool := false
  deriving DecidableEq, Repr

namespace IntRange

/-- Exact semantic membership of integer `x` in interval `r`. -/
def contains (r : IntRange) (x : Int) : Bool :=
  (r.loOpen || decide (r.lo ≤ x)) && (r.hiOpen || decide (x ≤ r.hi))

/-- Exact interval inclusion `src ⊆ tgt`. -/
def subrange (src tgt : IntRange) : Bool :=
  (tgt.loOpen || (!src.loOpen && decide (tgt.lo ≤ src.lo))) &&
  (tgt.hiOpen || (!src.hiOpen && decide (src.hi ≤ tgt.hi)))

/-- `true` iff interval `r` provably excludes `0` (sufficient for `div` and `/`). -/
def excludesZero (r : IntRange) : Bool :=
  (!r.loOpen && decide (0 < r.lo)) || (!r.hiOpen && decide (r.hi < 0))

/-- `true` iff interval `r` provably contains only strictly positive integers
    (`x > 0`, required for Zed's strictly-positive `mod`). -/
def isStrictlyPos (r : IntRange) : Bool :=
  !r.loOpen && decide (0 < r.lo)

/-- Singleton exact constant interval `[k..=k]`. -/
def exact (k : Int) : IntRange :=
  { lo := k, hi := k, loOpen := false, hiOpen := false }

/-- Closed bounded interval `[lo..=hi]`. -/
def closed (lo hi : Int) : IntRange :=
  { lo := lo, hi := hi, loOpen := false, hiOpen := false }

/-- Lower-bounded interval `[lo..]` (e.g., `int[1..]`). -/
def geLower (lo : Int) : IntRange :=
  { lo := lo, hi := I64_MAX, loOpen := false, hiOpen := true }

/-- Upper-bounded interval `[..=hi]` (e.g., `int[..=-1]`). -/
def leUpper (hi : Int) : IntRange :=
  { lo := I64_MIN, hi := hi, loOpen := true, hiOpen := false }

/-- Unbounded integer interval (`int`). -/
def unbounded : IntRange :=
  { lo := I64_MIN, hi := I64_MAX, loOpen := true, hiOpen := true }

/-- Extracts the singleton constant value if `r` is a closed point `[k..=k]`. -/
def singletonVal (r : IntRange) : Option Int :=
  if !r.loOpen && !r.hiOpen && decide (r.lo = r.hi) then some r.lo else none

/-- Sound interval addition. -/
def add (a b : IntRange) : IntRange :=
  { lo := a.lo + b.lo
    hi := a.hi + b.hi
    loOpen := a.loOpen || b.loOpen
    hiOpen := a.hiOpen || b.hiOpen }

/-- Sound interval subtraction. -/
def sub (a b : IntRange) : IntRange :=
  { lo := a.lo - b.hi
    hi := a.hi - b.lo
    loOpen := a.loOpen || b.hiOpen
    hiOpen := a.hiOpen || b.loOpen }

/-- Sound interval unary negation. -/
def neg (a : IntRange) : IntRange :=
  { lo := -a.hi
    hi := -a.lo
    loOpen := a.hiOpen
    hiOpen := a.loOpen }

/-- Sound interval join (least upper bound). -/
def join (a b : IntRange) : IntRange :=
  { lo := if a.lo ≤ b.lo then a.lo else b.lo
    hi := if a.hi ≥ b.hi then a.hi else b.hi
    loOpen := a.loOpen || b.loOpen
    hiOpen := a.hiOpen || b.hiOpen }

/-- Sound interval meet (greatest lower bound / branch narrowing intersection). -/
def meet (a b : IntRange) : IntRange :=
  let (lo, loOpen) :=
    match a.loOpen, b.loOpen with
    | true, true   => (if a.lo ≤ b.lo then b.lo else a.lo, true)
    | true, false  => (b.lo, false)
    | false, true  => (a.lo, false)
    | false, false => (if a.lo ≤ b.lo then b.lo else a.lo, false)
  let (hi, hiOpen) :=
    match a.hiOpen, b.hiOpen with
    | true, true   => (if a.hi ≤ b.hi then a.hi else b.hi, true)
    | true, false  => (b.hi, false)
    | false, true  => (a.hi, false)
    | false, false => (if a.hi ≤ b.hi then a.hi else b.hi, false)
  { lo := lo, hi := hi, loOpen := loOpen, hiOpen := hiOpen }

theorem contains_iff (r : IntRange) (x : Int) :
    r.contains x = true ↔
      (r.loOpen = true ∨ r.lo ≤ x) ∧ (r.hiOpen = true ∨ x ≤ r.hi) := by
  simp [contains, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

theorem subrange_iff (src tgt : IntRange) :
    src.subrange tgt = true ↔
      (tgt.loOpen = true ∨ (src.loOpen = false ∧ tgt.lo ≤ src.lo)) ∧
      (tgt.hiOpen = true ∨ (src.hiOpen = false ∧ src.hi ≤ tgt.hi)) := by
  simp [subrange, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

theorem subrange_refl (r : IntRange) : r.subrange r = true := by
  rw [subrange_iff]
  constructor
  · cases r.loOpen
    · exact Or.inr ⟨rfl, Int.le_refl r.lo⟩
    · exact Or.inl rfl
  · cases r.hiOpen
    · exact Or.inr ⟨rfl, Int.le_refl r.hi⟩
    · exact Or.inl rfl

theorem subrange_trans (a b c : IntRange)
    (hab : a.subrange b = true) (hbc : b.subrange c = true) :
    a.subrange c = true := by
  rw [subrange_iff] at hab hbc ⊢
  rcases hab with ⟨halo, hahi⟩
  rcases hbc with ⟨hblo, hbhi⟩
  constructor
  · rcases hblo with hcO | ⟨hbC, hcb⟩
    · exact Or.inl hcO
    · rcases halo with hbO | ⟨haC, hba⟩
      · rw [hbC] at hbO; cases hbO
      · exact Or.inr ⟨haC, Int.le_trans hcb hba⟩
  · rcases hbhi with hcO | ⟨hbC, hbc'⟩
    · exact Or.inl hcO
    · rcases hahi with hbO | ⟨haC, hab'⟩
      · rw [hbC] at hbO; cases hbO
      · exact Or.inr ⟨haC, Int.le_trans hab' hbc'⟩

theorem subrange_sound (src tgt : IntRange) (x : Int)
    (hsub : src.subrange tgt = true) (hmem : src.contains x = true) :
    tgt.contains x = true := by
  rw [subrange_iff] at hsub
  rw [contains_iff] at hmem ⊢
  rcases hsub with ⟨hlo, hhi⟩
  rcases hmem with ⟨hxlo, hxhi⟩
  constructor
  · rcases hlo with hO | ⟨hC, hle⟩
    · exact Or.inl hO
    · rcases hxlo with hso | hxle
      · rw [hC] at hso; cases hso
      · exact Or.inr (Int.le_trans hle hxle)
  · rcases hhi with hO | ⟨hC, hle⟩
    · exact Or.inl hO
    · rcases hxhi with hso | hxle
      · rw [hC] at hso; cases hso
      · exact Or.inr (Int.le_trans hxle hle)

theorem excludesZero_sound (r : IntRange) (x : Int)
    (hex : r.excludesZero = true) (hmem : r.contains x = true) :
    x ≠ 0 := by
  rw [contains_iff] at hmem
  rcases hmem with ⟨hlo, hhi⟩
  simp [excludesZero, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hex
  rcases hex with ⟨hloC, hpos⟩ | ⟨hhiC, hneg⟩
  · rcases hlo with hO | hle
    · rw [hloC] at hO; cases hO
    · omega
  · rcases hhi with hO | hle
    · rw [hhiC] at hO; cases hO
    · omega

theorem isStrictlyPos_sound (r : IntRange) (x : Int)
    (hpos : r.isStrictlyPos = true) (hmem : r.contains x = true) :
    0 < x := by
  rw [contains_iff] at hmem
  rcases hmem with ⟨hlo, _⟩
  simp [isStrictlyPos, Bool.and_eq_true, decide_eq_true_eq] at hpos
  rcases hpos with ⟨hloC, hlt⟩
  rcases hlo with hO | hle
  · rw [hloC] at hO; cases hO
  · omega

theorem isStrictlyPos_implies_excludesZero (r : IntRange)
    (hpos : r.isStrictlyPos = true) : r.excludesZero = true := by
  simp [isStrictlyPos, excludesZero, Bool.or_eq_true] at hpos ⊢
  exact Or.inl hpos

theorem exact_contains_iff (k x : Int) :
    (exact k).contains x = true ↔ x = k := by
  rw [contains_iff]
  simp [exact]
  omega

theorem exact_excludesZero_iff (k : Int) :
    (exact k).excludesZero = true ↔ k ≠ 0 := by
  dsimp only [exact, excludesZero]
  simp only [Bool.not_false, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem exact_isStrictlyPos_iff (k : Int) :
    (exact k).isStrictlyPos = true ↔ 0 < k := by
  simp only [exact, isStrictlyPos, Bool.not_false, Bool.true_and]
  exact decide_eq_true_iff

theorem singletonVal_sound (r : IntRange) (k x : Int)
    (hs : r.singletonVal = some k) (hmem : r.contains x = true) :
    x = k := by
  unfold singletonVal at hs
  split at hs
  · rename_i hcond
    injection hs with hk
    subst hk
    simp [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hloC, hhiC⟩, heq⟩
    rw [contains_iff] at hmem
    rcases hmem with ⟨hlo, hhi⟩
    rcases hlo with hO | hle1
    · rw [hloC] at hO; cases hO
    · rcases hhi with hO | hle2
      · rw [hhiC] at hO; cases hO
      · omega
  · cases hs

theorem geLower_contains_iff (lo x : Int) :
    (geLower lo).contains x = true ↔ lo ≤ x := by
  rw [contains_iff]
  simp [geLower]

theorem geLower_isStrictlyPos_iff (lo : Int) :
    (geLower lo).isStrictlyPos = true ↔ 0 < lo := by
  simp only [geLower, isStrictlyPos, Bool.not_false, Bool.true_and]
  exact decide_eq_true_iff

theorem leUpper_contains_iff (hi x : Int) :
    (leUpper hi).contains x = true ↔ x ≤ hi := by
  rw [contains_iff]
  simp [leUpper]

theorem leUpper_excludesZero_iff (hi : Int) :
    (leUpper hi).excludesZero = true ↔ hi < 0 := by
  simp only [leUpper, excludesZero, Bool.not_true, Bool.false_and, Bool.not_false,
             Bool.true_and, Bool.false_or]
  exact decide_eq_true_iff

theorem leUpper_not_isStrictlyPos (hi : Int) :
    (leUpper hi).isStrictlyPos = false := by
  simp [leUpper, isStrictlyPos]

theorem unbounded_contains_all (x : Int) :
    unbounded.contains x = true := by
  simp [unbounded, contains]

theorem unbounded_not_excludesZero :
    unbounded.excludesZero = false := by
  simp [unbounded, excludesZero]

theorem unbounded_not_isStrictlyPos :
    unbounded.isStrictlyPos = false := by
  simp [unbounded, isStrictlyPos]

theorem add_sound (a b : IntRange) (x y : Int)
    (hx : a.contains x = true) (hy : b.contains y = true) :
    (a.add b).contains (x + y) = true := by
  rw [contains_iff] at hx hy ⊢
  rcases hx with ⟨hxlo, hxhi⟩
  rcases hy with ⟨hylo, hyhi⟩
  simp only [add, Bool.or_eq_true]
  constructor
  · rcases hxlo with h | h
    · exact Or.inl (Or.inl h)
    · rcases hylo with h2 | h2
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Int.add_le_add h h2)
  · rcases hxhi with h | h
    · exact Or.inl (Or.inl h)
    · rcases hyhi with h2 | h2
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Int.add_le_add h h2)

theorem sub_sound (a b : IntRange) (x y : Int)
    (hx : a.contains x = true) (hy : b.contains y = true) :
    (a.sub b).contains (x - y) = true := by
  rw [contains_iff] at hx hy ⊢
  rcases hx with ⟨hxlo, hxhi⟩
  rcases hy with ⟨hylo, hyhi⟩
  simp only [sub, Bool.or_eq_true]
  constructor
  · rcases hxlo with h | h
    · exact Or.inl (Or.inl h)
    · rcases hyhi with h2 | h2
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (by omega)
  · rcases hxhi with h | h
    · exact Or.inl (Or.inl h)
    · rcases hylo with h2 | h2
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (by omega)

theorem neg_sound (a : IntRange) (x : Int)
    (hx : a.contains x = true) :
    a.neg.contains (-x) = true := by
  rw [contains_iff] at hx ⊢
  rcases hx with ⟨hxlo, hxhi⟩
  simp only [neg]
  constructor
  · rcases hxhi with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  · rcases hxlo with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)

theorem join_left (a b : IntRange) (x : Int)
    (hx : a.contains x = true) : (a.join b).contains x = true := by
  rw [contains_iff] at hx ⊢
  rcases hx with ⟨hlo, hhi⟩
  simp only [join, Bool.or_eq_true]
  constructor
  · rcases hlo with h | h
    · exact Or.inl (Or.inl h)
    · refine Or.inr ?_; split <;> omega
  · rcases hhi with h | h
    · exact Or.inl (Or.inl h)
    · refine Or.inr ?_; split <;> omega

theorem join_right (a b : IntRange) (x : Int)
    (hx : b.contains x = true) : (a.join b).contains x = true := by
  rw [contains_iff] at hx ⊢
  rcases hx with ⟨hlo, hhi⟩
  simp only [join, Bool.or_eq_true]
  constructor
  · rcases hlo with h | h
    · exact Or.inl (Or.inr h)
    · refine Or.inr ?_; split <;> omega
  · rcases hhi with h | h
    · exact Or.inl (Or.inr h)
    · refine Or.inr ?_; split <;> omega

theorem meet_sound (a b : IntRange) (x : Int)
    (ha : a.contains x = true) (hb : b.contains x = true) :
    (a.meet b).contains x = true := by
  rw [contains_iff] at ha hb ⊢
  rcases ha with ⟨halo, hahi⟩
  rcases hb with ⟨hblo, hbhi⟩
  unfold meet
  constructor
  · cases h1 : a.loOpen <;> cases h2 : b.loOpen
    · simp only [h1, h2] at halo hblo ⊢
      rcases halo with h | h1le; · cases h
      rcases hblo with h | h2le; · cases h
      refine Or.inr ?_; split <;> omega
    · simp only [h1] at halo ⊢
      rcases halo with h | h1le; · cases h
      exact Or.inr h1le
    · simp only [h2] at hblo ⊢
      rcases hblo with h | h2le; · cases h
      exact Or.inr h2le
    · exact Or.inl rfl
  · cases h1 : a.hiOpen <;> cases h2 : b.hiOpen
    · simp only [h1, h2] at hahi hbhi ⊢
      rcases hahi with h | h1le; · cases h
      rcases hbhi with h | h2le; · cases h
      refine Or.inr ?_; split <;> omega
    · simp only [h1] at hahi ⊢
      rcases hahi with h | h1le; · cases h
      exact Or.inr h1le
    · simp only [h2] at hbhi ⊢
      rcases hbhi with h | h2le; · cases h
      exact Or.inr h2le
    · exact Or.inl rfl

end IntRange

/-! ============================================================================
    SECTION 2: EXACT ZED `div` / `mod` / `/` SEMANTICS & VALUES
    ============================================================================ -/

/-- Division/modulo operators checked by Stage 1 S54. -/
inductive DivOp where
  | intDiv  -- integer `div` (fails iff divisor = 0)
  | intMod  -- integer `mod` (fails iff divisor ≤ 0)
  | ratDiv  -- `/` (f64 never fails; non-f64 fails iff divisor = 0)
  deriving DecidableEq, Repr

/-- Comparison operators used in guards and conditions. -/
inductive CmpOp where
  | eq
  | ne
  | lt
  | le
  | gt
  | ge
  deriving DecidableEq, Repr

/-- Failure atoms in Zed's union type system. -/
inductive FailAtom where
  | divByZero
  | notFound
  | outOfBounds
  deriving DecidableEq, Repr

/-- Runtime values in the Stage 1 model. -/
inductive Val where
  | vInt (z : Int)
  | vBool (b : Bool)
  | vF64 (bits : Int)
  | vUnit
  | vFail (a : FailAtom)
  deriving DecidableEq, Repr

/-- Exact Zed integer `div` semantics: returns `none` iff `b = 0`. -/
def zedDiv (a b : Int) : Option Int :=
  if b = 0 then none else some (a / b)

/-- Exact Zed integer `mod` semantics: returns `none` iff `b ≤ 0`.
    In Zed, `mod` requires a strictly positive modulus (`b > 0`). -/
def zedMod (a b : Int) : Option Int :=
  if b ≤ 0 then none else some (a % b)

/-- Exact comparison evaluation on integers. -/
def evalCmp : CmpOp → Int → Int → Bool
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)

/-- Evaluates a division/modulo operator on concrete runtime values.
    Returns `some v` on normal execution, or `none` on `#divByZero` failure. -/
def evalDivOp (op : DivOp) (lhs rhs : Val) : Option Val :=
  match op, lhs, rhs with
  | .ratDiv, .vF64 a, .vF64 b => some (.vF64 (a + b))
  | .ratDiv, .vF64 a, .vInt b => some (.vF64 (a + b))
  | .ratDiv, .vInt a, .vF64 b => some (.vF64 (a + b))
  | .ratDiv, .vF64 a, _       => some (.vF64 a)
  | .ratDiv, _, .vF64 b       => some (.vF64 b)
  | .intDiv, .vInt a, .vInt b =>
      match zedDiv a b with
      | some q => some (.vInt q)
      | none   => none
  | .ratDiv, .vInt a, .vInt b =>
      match zedDiv a b with
      | some q => some (.vInt q)
      | none   => none
  | .intMod, .vInt a, .vInt b =>
      match zedMod a b with
      | some r => some (.vInt r)
      | none   => none
  | _, _, _ => some .vUnit

theorem zedDiv_none_iff (a b : Int) : zedDiv a b = none ↔ b = 0 := by
  unfold zedDiv
  split <;> simp_all

theorem zedDiv_some_of_ne_zero (a b : Int) (hne : b ≠ 0) :
    zedDiv a b = some (a / b) := by
  unfold zedDiv
  simp [hne]

theorem zedMod_none_iff (a b : Int) : zedMod a b = none ↔ b ≤ 0 := by
  unfold zedMod
  split <;> simp_all

theorem zedMod_some_of_pos (a b : Int) (hpos : 0 < b) :
    zedMod a b = some (a % b) := by
  unfold zedMod
  have hnot : ¬(b ≤ 0) := by omega
  simp [hnot]

theorem zedMod_none_of_neg (a b : Int) (hneg : b < 0) :
    zedMod a b = none := by
  rw [zedMod_none_iff]
  omega

theorem evalDivOp_intDiv_safe (a b : Int) (hne : b ≠ 0) :
    evalDivOp .intDiv (.vInt a) (.vInt b) = some (.vInt (a / b)) := by
  simp [evalDivOp, zedDiv_some_of_ne_zero a b hne]

theorem evalDivOp_ratDiv_int_safe (a b : Int) (hne : b ≠ 0) :
    evalDivOp .ratDiv (.vInt a) (.vInt b) = some (.vInt (a / b)) := by
  simp [evalDivOp, zedDiv_some_of_ne_zero a b hne]

theorem evalDivOp_intMod_safe (a b : Int) (hpos : 0 < b) :
    evalDivOp .intMod (.vInt a) (.vInt b) = some (.vInt (a % b)) := by
  simp [evalDivOp, zedMod_some_of_pos a b hpos]

theorem evalDivOp_ratDiv_f64_lhs_safe (a : Int) (rhs : Val) :
    ∃ bits, evalDivOp .ratDiv (.vF64 a) rhs = some (.vF64 bits) := by
  cases rhs with
  | vF64 b => exact ⟨a + b, rfl⟩
  | vInt b => exact ⟨a + b, rfl⟩
  | vBool _ => exact ⟨a, rfl⟩
  | vUnit => exact ⟨a, rfl⟩
  | vFail _ => exact ⟨a, rfl⟩

theorem evalDivOp_ratDiv_f64_rhs_safe (lhs : Val) (b : Int) :
    ∃ bits, evalDivOp .ratDiv lhs (.vF64 b) = some (.vF64 bits) := by
  cases lhs with
  | vF64 a => exact ⟨a + b, rfl⟩
  | vInt a => exact ⟨a + b, rfl⟩
  | vBool _ => exact ⟨b, rfl⟩
  | vUnit => exact ⟨b, rfl⟩
  | vFail _ => exact ⟨b, rfl⟩

/-- Negative divisor strictly fails `intMod` even though it succeeds for `intDiv`. -/
theorem evalDivOp_intMod_neg_fails (a b : Int) (hneg : b < 0) :
    evalDivOp .intMod (.vInt a) (.vInt b) = none := by
  simp [evalDivOp, zedMod_none_of_neg a b hneg]

/-! ============================================================================
    SECTION 3: PATH KEYS, STATIC CONTEXT (`DivCtx`) & SEMANTIC INVARIANT
    ============================================================================ -/

abbrev VarId := Nat
abbrev FieldId := Nat
abbrev FnId := Nat
abbrev MethodId := Nat
abbrev TestId := Nat

/-- Path keys tracked in `DivCtx.nonzero` and `DivCtx.pos`, mirroring `path_key`
    in `zed/selfhost/stage1_driver/static_range_eval_ext.zed`. -/
inductive PathKey where
  | var (v : VarId)
  | field (v : VarId) (f : FieldId)
  deriving DecidableEq, Repr

/-- Root variable of a `PathKey`. -/
def PathKey.rootVar : PathKey → VarId
  | .var v => v
  | .field v _ => v

/-- Static divisor-verification context (`DivCtx`), modeling the inverted
    fail-closed counterpart of `s5_div_check.zed`. Notice that the fail-open
    `uncon` whitelist is completely absent from the fail-closed context! -/
structure DivCtx where
  ranges : VarId → Option IntRange
  fieldRanges : VarId → FieldId → Option IntRange
  nonzero : List PathKey
  pos : List PathKey
  f64Vars : List VarId
  dbzHandled : Bool
  fnRetRanges : FnId → Option IntRange
  methodRetRanges : MethodId → Option IntRange

/-- Empty base `DivCtx` with no proven facts and `dbzHandled = false`. -/
def DivCtx.empty : DivCtx :=
  { ranges := fun _ => none
    fieldRanges := fun _ _ => none
    nonzero := []
    pos := []
    f64Vars := []
    dbzHandled := false
    fnRetRanges := fun _ => none
    methodRetRanges := fun _ => none }

/-- Concrete runtime environment against which soundness is proved. -/
structure RuntimeEnv where
  vars : VarId → Val
  fields : VarId → FieldId → Val
  fnOracle : FnId → Int
  methodOracle : MethodId → Int
  arrOracle : VarId → Int → Int

/-- Evaluates a `PathKey` in a concrete runtime environment. -/
def evalPathKey (renv : RuntimeEnv) : PathKey → Val
  | .var v => renv.vars v
  | .field v f => renv.fields v f

/-- Updates variable `v` in a runtime environment to `val` (leaving all other
    variables and oracles untouched; fields of `v` may also change on rebind). -/
def RuntimeEnv.setVar (renv : RuntimeEnv) (v : VarId) (val : Val) : RuntimeEnv :=
  { renv with vars := fun u => if u = v then val else renv.vars u }

/-- Updates variable `v` AND its struct fields (used for shadowing/loop mutation). -/
def RuntimeEnv.rebindVar (renv : RuntimeEnv) (v : VarId) (val : Val)
    (newFields : FieldId → Val) : RuntimeEnv :=
  { renv with
    vars := fun u => if u = v then val else renv.vars u
    fields := fun u f => if u = v then newFields f else renv.fields u f }

/-- Semantic soundness invariant linking a concrete `RuntimeEnv` to a static `DivCtx`. -/
structure EnvSat (renv : RuntimeEnv) (cx : DivCtx) : Prop where
  ranges_ok : ∀ v r, cx.ranges v = some r →
    ∃ z, renv.vars v = .vInt z ∧ r.contains z = true
  fieldRanges_ok : ∀ v f r, cx.fieldRanges v f = some r →
    ∃ z, renv.fields v f = .vInt z ∧ r.contains z = true
  nonzero_ok : ∀ pk, pk ∈ cx.nonzero →
    ∃ z, evalPathKey renv pk = .vInt z ∧ z ≠ 0
  pos_ok : ∀ pk, pk ∈ cx.pos →
    ∃ z, evalPathKey renv pk = .vInt z ∧ 0 < z
  f64_ok : ∀ v, v ∈ cx.f64Vars →
    ∃ bits, renv.vars v = .vF64 bits
  fnRet_ok : ∀ fid r, cx.fnRetRanges fid = some r →
    r.contains (renv.fnOracle fid) = true
  methodRet_ok : ∀ mid r, cx.methodRetRanges mid = some r →
    r.contains (renv.methodOracle mid) = true

namespace DivCtx

/-- Completely resets variable `v` (and all path keys rooted at `v`) in `cx`.
    Mirrors `clear_div_var` in `s5_div_check.zed` lines 238–244. -/
def clearVar (cx : DivCtx) (v : VarId) : DivCtx :=
  { cx with
    ranges := fun u => if u = v then none else cx.ranges u
    fieldRanges := fun u f => if u = v then none else cx.fieldRanges u f
    nonzero := cx.nonzero.filter (fun pk => decide (pk.rootVar ≠ v))
    pos := cx.pos.filter (fun pk => decide (pk.rootVar ≠ v))
    f64Vars := cx.f64Vars.filter (fun u => decide (u ≠ v)) }

/-- Clears a list of variables (used for multi-target destructuring, loop-mutated
    variables, and lambda parameters). -/
def clearVars (cx : DivCtx) : List VarId → DivCtx
  | [] => cx
  | v :: vs => (cx.clearVar v).clearVars vs

/-- Sets variable `v`'s static interval to `rOpt`. -/
def setRange (cx : DivCtx) (v : VarId) (rOpt : Option IntRange) : DivCtx :=
  { cx with ranges := fun u => if u = v then rOpt else cx.ranges u }

/-- Intersects variable `v`'s existing static interval (if any) with `r`. -/
def narrowVarRange (cx : DivCtx) (v : VarId) (r : IntRange) : DivCtx :=
  let next := match cx.ranges v with
    | some old => some (old.meet r)
    | none => some r
  cx.setRange v next

/-- Inserts `pk` into `cx.nonzero`. -/
def addNonZero (cx : DivCtx) (pk : PathKey) : DivCtx :=
  { cx with nonzero := pk :: cx.nonzero }

/-- Inserts `pk` into both `cx.nonzero` and `cx.pos`. -/
def addPos (cx : DivCtx) (pk : PathKey) : DivCtx :=
  { cx with nonzero := pk :: cx.nonzero, pos := pk :: cx.pos }

/-- Marks variable `v` as `f64`. -/
def addF64 (cx : DivCtx) (v : VarId) : DivCtx :=
  { cx with f64Vars := v :: cx.f64Vars }

/-- Sets `dbzHandled` flag (used for `else` / `match` coverage). -/
def withDbzHandled (cx : DivCtx) (h : Bool) : DivCtx :=
  { cx with dbzHandled := h }

/-- Enters a lambda boundary: MUST reset `dbzHandled := false` (so an enclosing
    `else #divByZero` or outer function's `#divByZero` return type cannot falsely
    discharge `#divByZero` inside the lambda body!) and clear all shadowed
    parameters while preserving immutable non-shadowed captures. -/
def enterLambda (cx : DivCtx) (params : List VarId) : DivCtx :=
  (cx.withDbzHandled false).clearVars params

end DivCtx

theorem envSat_empty (renv : RuntimeEnv) : EnvSat renv DivCtx.empty where
  ranges_ok := by intro v r h; simp [DivCtx.empty] at h
  fieldRanges_ok := by intro v f r h; simp [DivCtx.empty] at h
  nonzero_ok := by intro pk h; simp [DivCtx.empty] at h
  pos_ok := by intro pk h; simp [DivCtx.empty] at h
  f64_ok := by intro v h; simp [DivCtx.empty] at h
  fnRet_ok := by intro fid r h; simp [DivCtx.empty] at h
  methodRet_ok := by intro mid r h; simp [DivCtx.empty] at h

theorem envSat_withDbzHandled {renv : RuntimeEnv} {cx : DivCtx}
    (hsat : EnvSat renv cx) (h : Bool) :
    EnvSat renv (cx.withDbzHandled h) where
  ranges_ok := hsat.ranges_ok
  fieldRanges_ok := hsat.fieldRanges_ok
  nonzero_ok := hsat.nonzero_ok
  pos_ok := hsat.pos_ok
  f64_ok := hsat.f64_ok
  fnRet_ok := hsat.fnRet_ok
  methodRet_ok := hsat.methodRet_ok

/-- Key preservation lemma: rebinding `v` to ANY value and ANY fields preserves
    `EnvSat` under `cx.clearVar v`. -/
theorem envSat_clearVar_rebind {renv : RuntimeEnv} {cx : DivCtx}
    (hsat : EnvSat renv cx) (v : VarId) (val : Val) (nf : FieldId → Val) :
    EnvSat (renv.rebindVar v val nf) (cx.clearVar v) where
  ranges_ok := by
    intro u r hr
    simp only [DivCtx.clearVar] at hr
    split at hr
    · cases hr
    · rename_i hne
      simp only [RuntimeEnv.rebindVar, hne, ↓reduceIte]
      exact hsat.ranges_ok u r hr
  fieldRanges_ok := by
    intro u f r hr
    simp only [DivCtx.clearVar] at hr
    split at hr
    · cases hr
    · rename_i hne
      simp only [RuntimeEnv.rebindVar, hne, ↓reduceIte]
      exact hsat.fieldRanges_ok u f r hr
  nonzero_ok := by
    intro pk hmem
    simp only [DivCtx.clearVar, List.mem_filter, decide_eq_true_eq] at hmem
    rcases hmem with ⟨hpk, hne⟩
    cases pk with
    | var u =>
        simp only [PathKey.rootVar] at hne
        simp only [evalPathKey, RuntimeEnv.rebindVar, hne, ↓reduceIte]
        exact hsat.nonzero_ok (.var u) hpk
    | field u f =>
        simp only [PathKey.rootVar] at hne
        simp only [evalPathKey, RuntimeEnv.rebindVar, hne, ↓reduceIte]
        exact hsat.nonzero_ok (.field u f) hpk
  pos_ok := by
    intro pk hmem
    simp only [DivCtx.clearVar, List.mem_filter, decide_eq_true_eq] at hmem
    rcases hmem with ⟨hpk, hne⟩
    cases pk with
    | var u =>
        simp only [PathKey.rootVar] at hne
        simp only [evalPathKey, RuntimeEnv.rebindVar, hne, ↓reduceIte]
        exact hsat.pos_ok (.var u) hpk
    | field u f =>
        simp only [PathKey.rootVar] at hne
        simp only [evalPathKey, RuntimeEnv.rebindVar, hne, ↓reduceIte]
        exact hsat.pos_ok (.field u f) hpk
  f64_ok := by
    intro u hmem
    simp only [DivCtx.clearVar, List.mem_filter, decide_eq_true_eq] at hmem
    rcases hmem with ⟨hu, hne⟩
    simp only [RuntimeEnv.rebindVar, hne, ↓reduceIte]
    exact hsat.f64_ok u hu
  fnRet_ok := hsat.fnRet_ok
  methodRet_ok := hsat.methodRet_ok

theorem envSat_clearVar_setVar {renv : RuntimeEnv} {cx : DivCtx}
    (hsat : EnvSat renv cx) (v : VarId) (val : Val) :
    EnvSat (renv.setVar v val) (cx.clearVar v) := by
  have h := envSat_clearVar_rebind hsat v val (renv.fields v)
  have heq : renv.rebindVar v val (renv.fields v) = renv.setVar v val := by
    cases renv
    simp only [RuntimeEnv.rebindVar, RuntimeEnv.setVar]
    congr 1
    funext u f
    split <;> simp_all
  rw [heq] at h
  exact h

theorem envSat_clearVar_same {renv : RuntimeEnv} {cx : DivCtx}
    (hsat : EnvSat renv cx) (v : VarId) :
    EnvSat renv (cx.clearVar v) := by
  have h := envSat_clearVar_setVar hsat v (renv.vars v)
  have heq : renv.setVar v (renv.vars v) = renv := by
    cases renv
    simp only [RuntimeEnv.setVar]
    congr 1
    funext u
    split <;> simp_all
  rw [heq] at h
  exact h

theorem envSat_clearVars_same {renv : RuntimeEnv} {cx : DivCtx}
    (hsat : EnvSat renv cx) (vs : List VarId) :
    EnvSat renv (cx.clearVars vs) := by
  induction vs generalizing cx with
  | nil => exact hsat
  | cons v vs ih => exact ih (envSat_clearVar_same hsat v)

theorem envSat_addNonZero {renv : RuntimeEnv} {cx : DivCtx}
    (hsat : EnvSat renv cx) {pk : PathKey} {z : Int}
    (heval : evalPathKey renv pk = .vInt z) (hne : z ≠ 0) :
    EnvSat renv (cx.addNonZero pk) where
  ranges_ok := hsat.ranges_ok
  fieldRanges_ok := hsat.fieldRanges_ok
  nonzero_ok := by
    intro q hq
    simp only [DivCtx.addNonZero, List.mem_cons] at hq
    rcases hq with rfl | hrest
    · exact ⟨z, heval, hne⟩
    · exact hsat.nonzero_ok q hrest
  pos_ok := hsat.pos_ok
  f64_ok := hsat.f64_ok
  fnRet_ok := hsat.fnRet_ok
  methodRet_ok := hsat.methodRet_ok

theorem envSat_addPos {renv : RuntimeEnv} {cx : DivCtx}
    (hsat : EnvSat renv cx) {pk : PathKey} {z : Int}
    (heval : evalPathKey renv pk = .vInt z) (hpos : 0 < z) :
    EnvSat renv (cx.addPos pk) where
  ranges_ok := hsat.ranges_ok
  fieldRanges_ok := hsat.fieldRanges_ok
  nonzero_ok := by
    intro q hq
    simp only [DivCtx.addPos, List.mem_cons] at hq
    rcases hq with rfl | hrest
    · exact ⟨z, heval, by omega⟩
    · exact hsat.nonzero_ok q hrest
  pos_ok := by
    intro q hq
    simp only [DivCtx.addPos, List.mem_cons] at hq
    rcases hq with rfl | hrest
    · exact ⟨z, heval, hpos⟩
    · exact hsat.pos_ok q hrest
  f64_ok := hsat.f64_ok
  fnRet_ok := hsat.fnRet_ok
  methodRet_ok := hsat.methodRet_ok

theorem envSat_narrowVarRange {renv : RuntimeEnv} {cx : DivCtx}
    (hsat : EnvSat renv cx) {v : VarId} {r : IntRange} {z : Int}
    (hv : renv.vars v = .vInt z) (hmem : r.contains z = true) :
    EnvSat renv (cx.narrowVarRange v r) where
  ranges_ok := by
    intro u ru hru
    simp only [DivCtx.narrowVarRange, DivCtx.setRange] at hru
    split at hru
    · rename_i heq
      subst heq
      cases hOld : cx.ranges u with
      | none =>
          simp only [hOld] at hru
          injection hru with hru'
          subst hru'
          exact ⟨z, hv, hmem⟩
      | some old =>
          simp only [hOld] at hru
          injection hru with hru'
          subst hru'
          rcases hsat.ranges_ok u old hOld with ⟨z', hz', hmemOld⟩
          rw [hv] at hz'
          injection hz' with hzEq
          subst hzEq
          exact ⟨z, hv, IntRange.meet_sound old r z hmemOld hmem⟩
    · exact hsat.ranges_ok u ru hru
  fieldRanges_ok := hsat.fieldRanges_ok
  nonzero_ok := hsat.nonzero_ok
  pos_ok := hsat.pos_ok
  f64_ok := hsat.f64_ok
  fnRet_ok := hsat.fnRet_ok
  methodRet_ok := hsat.methodRet_ok

theorem envSat_addF64 {renv : RuntimeEnv} {cx : DivCtx}
    (hsat : EnvSat renv cx) {v : VarId} {bits : Int}
    (hv : renv.vars v = .vF64 bits) :
    EnvSat renv (cx.addF64 v) where
  ranges_ok := hsat.ranges_ok
  fieldRanges_ok := hsat.fieldRanges_ok
  nonzero_ok := hsat.nonzero_ok
  pos_ok := hsat.pos_ok
  f64_ok := by
    intro u hu
    simp only [DivCtx.addF64, List.mem_cons] at hu
    rcases hu with rfl | hrest
    · exact ⟨bits, hv⟩
    · exact hsat.f64_ok u hrest
  fnRet_ok := hsat.fnRet_ok
  methodRet_ok := hsat.methodRet_ok

/-! ============================================================================
    SECTION 4: EXPRESSION AST, STATIC INTERVALS & `f64` PREDICATE
    ============================================================================ -/

/-- Pattern forms in `else` and `match` handlers (modeling `pats_cover_dbz`
    in `s5_div_check.zed` lines 59–78). -/
inductive FailPat where
  | wild
  | bindName (v : VarId)
  | anyAtom
  | atom (a : FailAtom)
  | orPat (p1 p2 : FailPat)
  | litOther
  deriving DecidableEq, Repr

/-- Stage 1 expression AST covering constants, bounded ranges, dominating
    guards, early returns, loops, methods, lambdas, and failure handlers. -/
inductive Expr where
  | litInt (k : Int)
  | litFloat (bits : Int)
  | litBool (b : Bool)
  | var (v : VarId)
  | field (v : VarId) (f : FieldId)
  | index (arr : VarId) (idx : Expr)
  | neg (e : Expr)
  | add (lhs rhs : Expr)
  | sub (lhs rhs : Expr)
  | not (e : Expr)
  | cmp (op : CmpOp) (lhs rhs : Expr)
  | and (lhs rhs : Expr)
  | or (lhs rhs : Expr)
  | divOp (op : DivOp) (lhs rhs : Expr)
  | callFn (fid : FnId) (arg : Expr)
  | callMethod (mid : MethodId) (recv arg : Expr)
  | ifExpr (cond th el : Expr)
  | earlyRetIf (cond : Expr) (thenReturns : Bool) (retVal cont : Expr)
  | letBind (v : VarId) (annotRange : Option IntRange) (rhs body : Expr)
  | multiBind (vs : List VarId) (rhs body : Expr)
  | elseHandle (body : Expr) (pats : List FailPat) (fallback : Expr)
  | matchExpr (scrut : Expr) (pats : List FailPat) (armBody : Expr)
  | whileLoop (mutVars : List VarId) (guard body : Expr)
  | forRange (v : VarId) (lo hi body : Expr)
  | lambda (params : List VarId) (body : Expr)
  deriving DecidableEq, Repr

/-- Extracts the `PathKey` of an expression if it is a variable or field access,
    matching `path_key` in `s5_div_check.zed`. -/
def exprPathKey : Expr → Option PathKey
  | .var v => some (.var v)
  | .field v f => some (.field v f)
  | _ => none

/-- Statically determines whether an expression evaluates to `f64` (so `/` does
    not produce `#divByZero`), matching `expr_is_f64` in `s5_div_check.zed`. -/
def exprIsF64 (cx : DivCtx) : Expr → Bool
  | .litFloat _ => true
  | .var v => cx.f64Vars.contains v
  | .neg e => exprIsF64 cx e
  | .add l r => exprIsF64 cx l || exprIsF64 cx r
  | .sub l r => exprIsF64 cx l || exprIsF64 cx r
  | .divOp .ratDiv l r => exprIsF64 cx l || exprIsF64 cx r
  | _ => false

/-- Static integer interval evaluator (`eval_expr_int_interval` in Stage 1).
    Returns `some r` only when `e` is guaranteed to evaluate to an integer in `r`.
    Returns `none` for unknown expressions (array index, unannotated calls, etc.). -/
def evalStaticInterval (cx : DivCtx) : Expr → Option IntRange
  | .litInt k => some (IntRange.exact k)
  | .var v => cx.ranges v
  | .field v f => cx.fieldRanges v f
  | .neg e => (evalStaticInterval cx e).map IntRange.neg
  | .add l r =>
      match evalStaticInterval cx l, evalStaticInterval cx r with
      | some rl, some rr => some (rl.add rr)
      | _, _ => none
  | .sub l r =>
      match evalStaticInterval cx l, evalStaticInterval cx r with
      | some rl, some rr => some (rl.sub rr)
      | _, _ => none
  | .callFn fid _ => cx.fnRetRanges fid
  | .callMethod mid _ _ => cx.methodRetRanges mid
  | _ => none

/-- Static `f64` check is monotonic in `f64Vars` and independent of `dbzHandled`. -/
theorem exprIsF64_withDbzHandled (cx : DivCtx) (h : Bool) (e : Expr) :
    exprIsF64 (cx.withDbzHandled h) e = exprIsF64 cx e := by
  induction e with
  | neg e ih => simp [exprIsF64, ih]
  | add l r ihl ihr => simp [exprIsF64, ihl, ihr]
  | sub l r ihl ihr => simp [exprIsF64, ihl, ihr]
  | divOp op l r ihl ihr =>
      cases op <;> simp [exprIsF64, ihl, ihr]
  | _ => simp [exprIsF64, DivCtx.withDbzHandled]

/-- Static interval evaluation is independent of `dbzHandled`. -/
theorem evalStaticInterval_withDbzHandled (cx : DivCtx) (h : Bool) (e : Expr) :
    evalStaticInterval (cx.withDbzHandled h) e = evalStaticInterval cx e := by
  induction e with
  | neg e ih => simp [evalStaticInterval, ih]
  | add l r ihl ihr => simp [evalStaticInterval, ihl, ihr]
  | sub l r ihl ihr => simp [evalStaticInterval, ihl, ihr]
  | _ => simp [evalStaticInterval, DivCtx.withDbzHandled]

/-! ============================================================================
    SECTION 5: COMPARISON POLARITY, SWAPPING & `narrowDivCtx` SOUNDNESS
    ============================================================================ -/

/-- Logical negation of a comparison operator (`!(a <op> b) ↔ a <flip op> b`). -/
def flipCmp : CmpOp → CmpOp
  | .eq => .ne
  | .ne => .eq
  | .lt => .ge
  | .le => .gt
  | .gt => .le
  | .ge => .lt

/-- Operand swap of a comparison operator (`a <op> b ↔ b <swap op> a`). -/
def swapCmp : CmpOp → CmpOp
  | .eq => .eq
  | .ne => .ne
  | .lt => .gt
  | .le => .ge
  | .gt => .lt
  | .ge => .le

theorem evalCmp_flip (op : CmpOp) (a b : Int) :
    evalCmp (flipCmp op) a b = !(evalCmp op a b) := by
  cases op <;> simp only [flipCmp, evalCmp]
  · by_cases h : a = b <;> simp [h]
  · by_cases h : a = b <;> simp [h]
  · by_cases h : a < b
    · have hge : ¬(a ≥ b) := by omega
      simp [h, hge]
    · have hge : a ≥ b := by omega
      simp [h, hge]
  · by_cases h : a ≤ b
    · have hgt : ¬(a > b) := by omega
      simp [h, hgt]
    · have hgt : a > b := by omega
      simp [h, hgt]
  · by_cases h : a > b
    · have hle : ¬(a ≤ b) := by omega
      simp [h, hle]
    · have hle : a ≤ b := by omega
      simp [h, hle]
  · by_cases h : a ≥ b
    · have hlt : ¬(a < b) := by omega
      simp [h, hlt]
    · have hlt : a < b := by omega
      simp [h, hlt]

theorem evalCmp_swap (op : CmpOp) (a b : Int) :
    evalCmp (swapCmp op) b a = evalCmp op a b := by
  cases op <;> simp only [swapCmp, evalCmp] <;>
    first | rfl | (by_cases h : a = b <;> simp [h, Eq.comm])

/-- Records proven `nonzero` / `pos` facts for `pk <eff> c` into `cx`,
    mirroring `record_cmp_sign` in `s5_div_check.zed` lines 135–145. -/
def recordCmpSign (cx : DivCtx) (pk : PathKey) (eff : CmpOp) (c : Int) : DivCtx :=
  let isPos :=
    (eff == .gt && decide (c ≥ 0)) ||
    (eff == .ge && decide (c ≥ 1)) ||
    (eff == .eq && decide (c > 0))
  let isNz :=
    isPos ||
    (eff == .ne && decide (c == 0)) ||
    (eff == .lt && decide (c ≤ 0)) ||
    (eff == .le && decide (c ≤ -1)) ||
    (eff == .eq && decide (c < 0))
  if isPos then cx.addPos pk
  else if isNz then cx.addNonZero pk
  else cx

/-- Narrows variable `v`'s static interval given `v <eff> c`. -/
def narrowRangeCmp (cx : DivCtx) (v : VarId) (eff : CmpOp) (c : Int) : DivCtx :=
  match eff with
  | .eq => cx.narrowVarRange v (IntRange.exact c)
  | .gt => cx.narrowVarRange v (IntRange.geLower (c + 1))
  | .ge => cx.narrowVarRange v (IntRange.geLower c)
  | .lt => cx.narrowVarRange v (IntRange.leUpper (c - 1))
  | .le => cx.narrowVarRange v (IntRange.leUpper c)
  | .ne => cx

/-- Combined sign + interval narrowing for `pk <eff> c`. -/
def recordCmpFact (cx : DivCtx) (pk : PathKey) (eff : CmpOp) (c : Int) : DivCtx :=
  let cx1 := recordCmpSign cx pk eff c
  match pk with
  | .var v => narrowRangeCmp cx1 v eff c
  | .field _ _ => cx1

/-- Path-sensitive guard narrowing assuming `cond` evaluates to `truth`,
    mirroring `narrow_div_ctx` in `s5_div_check.zed` lines 148–185. -/
def narrowDivCtx (cx : DivCtx) (cond : Expr) (truth : Bool) : DivCtx :=
  match cond with
  | .not inner => narrowDivCtx cx inner (!truth)
  | .and l r =>
      if truth then narrowDivCtx (narrowDivCtx cx l true) r true
      else cx
  | .or l r =>
      if !truth then narrowDivCtx (narrowDivCtx cx l false) r false
      else cx
  | .cmp op l r =>
      let eff := if truth then op else flipCmp op
      let sw := swapCmp eff
      let cx1 :=
        match exprPathKey l, (evalStaticInterval cx r).bind IntRange.singletonVal with
        | some pk, some c => recordCmpFact cx pk eff c
        | _, _ => cx
      match exprPathKey r, (evalStaticInterval cx l).bind IntRange.singletonVal with
      | some pk, some c => recordCmpFact cx1 pk sw c
      | _, _ => cx1
  | _ => cx

theorem recordCmpSign_sound {renv : RuntimeEnv} {cx : DivCtx}
    (hsat : EnvSat renv cx) {pk : PathKey} {eff : CmpOp} {c z : Int}
    (hpk : evalPathKey renv pk = .vInt z)
    (hcmp : evalCmp eff z c = true) :
    EnvSat renv (recordCmpSign cx pk eff c) := by
  dsimp only [recordCmpSign]
  split
  · rename_i hpos
    have hz : 0 < z := by
      cases eff <;> simp [evalCmp, decide_eq_true_eq] at hpos hcmp <;> omega
    exact envSat_addPos hsat hpk hz
  · split
    · rename_i _ hnz
      have hz : z ≠ 0 := by
        cases eff <;> simp [evalCmp, decide_eq_true_eq] at hnz hcmp <;> omega
      exact envSat_addNonZero hsat hpk hz
    · exact hsat

theorem narrowRangeCmp_sound {renv : RuntimeEnv} {cx : DivCtx}
    (hsat : EnvSat renv cx) {v : VarId} {eff : CmpOp} {c z : Int}
    (hv : renv.vars v = .vInt z)
    (hcmp : evalCmp eff z c = true) :
    EnvSat renv (narrowRangeCmp cx v eff c) := by
  cases eff with
  | eq =>
      simp only [evalCmp, decide_eq_true_eq] at hcmp
      exact envSat_narrowVarRange hsat hv (by rw [IntRange.exact_contains_iff]; exact hcmp)
  | gt =>
      simp only [evalCmp, decide_eq_true_eq] at hcmp
      exact envSat_narrowVarRange hsat hv (by rw [IntRange.geLower_contains_iff]; omega)
  | ge =>
      simp only [evalCmp, decide_eq_true_eq] at hcmp
      exact envSat_narrowVarRange hsat hv (by rw [IntRange.geLower_contains_iff]; omega)
  | lt =>
      simp only [evalCmp, decide_eq_true_eq] at hcmp
      exact envSat_narrowVarRange hsat hv (by rw [IntRange.leUpper_contains_iff]; omega)
  | le =>
      simp only [evalCmp, decide_eq_true_eq] at hcmp
      exact envSat_narrowVarRange hsat hv (by rw [IntRange.leUpper_contains_iff]; omega)
  | ne =>
      exact hsat

theorem recordCmpFact_sound {renv : RuntimeEnv} {cx : DivCtx}
    (hsat : EnvSat renv cx) {pk : PathKey} {eff : CmpOp} {c z : Int}
    (hpk : evalPathKey renv pk = .vInt z)
    (hcmp : evalCmp eff z c = true) :
    EnvSat renv (recordCmpFact cx pk eff c) := by
  unfold recordCmpFact
  have h1 := recordCmpSign_sound hsat hpk hcmp
  cases pk with
  | var v =>
      exact narrowRangeCmp_sound h1 hpk hcmp
  | field v f =>
      exact h1

/-! ============================================================================
    SECTION 6: PATTERN COVERAGE & INVERTED FAIL-CLOSED `checkDivRhsFailClosed`
    ============================================================================ -/

/-- Returns `true` iff pattern `p` unconditionally matches `#divByZero`,
    mirroring `pats_cover_dbz` in `s5_div_check.zed` lines 59–78. -/
def patCoversDbz : FailPat → Bool
  | .wild => true
  | .bindName _ => true
  | .anyAtom => true
  | .atom .divByZero => true
  | .atom _ => false
  | .orPat p1 p2 => patCoversDbz p1 || patCoversDbz p2
  | .litOther => false

/-- Returns `true` iff any pattern in `ps` unconditionally covers `#divByZero`. -/
def patsCoverDbz (ps : List FailPat) : Bool :=
  ps.any patCoversDbz

/-- Runtime pattern matching predicate against a concrete `FailAtom`. -/
def patMatchesAtom : FailPat → FailAtom → Bool
  | .wild, _ => true
  | .bindName _, _ => true
  | .anyAtom, _ => true
  | .atom a, b => decide (a = b)
  | .orPat p1 p2, b => patMatchesAtom p1 b || patMatchesAtom p2 b
  | .litOther, _ => false

theorem patCoversDbz_iff_matches (p : FailPat) :
    patCoversDbz p = true ↔ patMatchesAtom p .divByZero = true := by
  induction p with
  | wild => simp [patCoversDbz, patMatchesAtom]
  | bindName _ => simp [patCoversDbz, patMatchesAtom]
  | anyAtom => simp [patCoversDbz, patMatchesAtom]
  | atom a => cases a <;> simp [patCoversDbz, patMatchesAtom]
  | orPat p1 p2 ih1 ih2 =>
      simp [patCoversDbz, patMatchesAtom, Bool.or_eq_true, ih1, ih2]
  | litOther => simp [patCoversDbz, patMatchesAtom]

theorem patsCoverDbz_iff_exists_match (ps : List FailPat) :
    patsCoverDbz ps = true ↔ ∃ p ∈ ps, patMatchesAtom p .divByZero = true := by
  simp [patsCoverDbz, List.any_eq_true, patCoversDbz_iff_matches]

/-- Static verification error codes. -/
inductive CheckErr where
  | unhandledDivByZero
  deriving DecidableEq, Repr

/-- Static verification result (`#ok | CompileErr`). -/
inductive CheckRes where
  | ok
  | err (e : CheckErr)
  deriving DecidableEq, Repr

/-- Exact static divisor proof predicate for `op` and divisor expression `rhs`:
    - For `mod`: requires `rhs` interval strictly positive (`lo > 0`, closed) OR
      `pathKey rhs ∈ cx.pos`.
    - For `div` / integer `/`: requires `rhs` interval excludes `0` (`lo > 0` or
      `hi < 0`, closed) OR `pathKey rhs ∈ cx.nonzero` OR `pathKey rhs ∈ cx.pos`. -/
def divisorProven (cx : DivCtx) (op : DivOp) (rhs : Expr) : Bool :=
  let ivOk :=
    match evalStaticInterval cx rhs with
    | some r => if op == .intMod then r.isStrictlyPos else r.excludesZero
    | none => false
  let pkOk :=
    match exprPathKey rhs with
    | some pk =>
        if op == .intMod then cx.pos.contains pk
        else cx.nonzero.contains pk || cx.pos.contains pk
    | none => false
  ivOk || pkOk

/-- INVERTED FAIL-CLOSED `div`/`mod`/`/` check (`CLAUDE_AUDIT S54`):
    Accepts an operation IF AND ONLY IF:
      (1) `#divByZero` is already handled (`cx.dbzHandled = true`), OR
      (2) `op = .ratDiv` and either operand is statically `f64`, OR
      (3) `divisorProven cx op rhs = true`.
    Otherwise ALWAYS rejects with `.err .unhandledDivByZero` — NO fail-open
    `else { #ok }` fallback! -/
def checkDivRhsFailClosed (cx : DivCtx) (op : DivOp) (lhs rhs : Expr) : CheckRes :=
  if cx.dbzHandled || (op == .ratDiv && (exprIsF64 cx lhs || exprIsF64 cx rhs)) then
    .ok
  else if divisorProven cx op rhs then
    .ok
  else
    .err .unhandledDivByZero

/-- Exact biconditional characterization of the inverted fail-closed check. -/
theorem checkDivRhsFailClosed_ok_iff (cx : DivCtx) (op : DivOp) (lhs rhs : Expr) :
    checkDivRhsFailClosed cx op lhs rhs = .ok ↔
      cx.dbzHandled = true ∨
      (op = .ratDiv ∧ (exprIsF64 cx lhs = true ∨ exprIsF64 cx rhs = true)) ∨
      divisorProven cx op rhs = true := by
  unfold checkDivRhsFailClosed
  by_cases h1 : (cx.dbzHandled || (op == .ratDiv && (exprIsF64 cx lhs || exprIsF64 cx rhs))) = true
  · simp only [h1, ↓reduceIte, true_iff]
    simp [Bool.or_eq_true, Bool.and_eq_true] at h1
    rcases h1 with hdbz | ⟨hop, hf⟩
    · exact Or.inl hdbz
    · exact Or.inr (Or.inl ⟨hop, hf⟩)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have h1f : cx.dbzHandled = false ∧
        ¬(op = .ratDiv ∧ (exprIsF64 cx lhs = true ∨ exprIsF64 cx rhs = true)) := by
      simp [Bool.or_eq_true, Bool.and_eq_true] at h1
      rcases h1 with ⟨hdbz, hf⟩
      exact ⟨by cases h : cx.dbzHandled <;> simp_all, fun ⟨hop, hff⟩ => by
        rcases hf hop with ⟨hlf, hrf⟩
        rcases hff with hl | hr <;> simp_all⟩
    by_cases h2 : divisorProven cx op rhs = true
    · simp [h2]
    · simp [h2, h1f.1, h1f.2]

/-- Core S54 theorem for unchecked integer `div`: accepted iff statically proven non-zero. -/
theorem checkDivRhsFailClosed_unchecked_div_iff (cx : DivCtx) (lhs rhs : Expr)
    (hunhandled : cx.dbzHandled = false) :
    checkDivRhsFailClosed cx .intDiv lhs rhs = .ok ↔
      divisorProven cx .intDiv rhs = true := by
  rw [checkDivRhsFailClosed_ok_iff]
  simp [hunhandled]

/-- Core S54 theorem for unchecked integer `mod`: accepted iff statically proven positive. -/
theorem checkDivRhsFailClosed_unchecked_mod_iff (cx : DivCtx) (lhs rhs : Expr)
    (hunhandled : cx.dbzHandled = false) :
    checkDivRhsFailClosed cx .intMod lhs rhs = .ok ↔
      divisorProven cx .intMod rhs = true := by
  rw [checkDivRhsFailClosed_ok_iff]
  simp [hunhandled]

/-- Fail-closed rejection theorem: any unproven unchecked `div`/`mod` is ALWAYS rejected. -/
theorem checkDivRhsFailClosed_rejects_unproven (cx : DivCtx) (op : DivOp) (lhs rhs : Expr)
    (hunhandled : cx.dbzHandled = false)
    (hnotF64 : op ≠ .ratDiv ∨ (exprIsF64 cx lhs = false ∧ exprIsF64 cx rhs = false))
    (hunproven : divisorProven cx op rhs = false) :
    checkDivRhsFailClosed cx op lhs rhs = .err .unhandledDivByZero := by
  unfold checkDivRhsFailClosed
  have h1 : (cx.dbzHandled || (op == .ratDiv && (exprIsF64 cx lhs || exprIsF64 cx rhs))) = false := by
    rw [hunhandled]
    rcases hnotF64 with hne | ⟨hl, hr⟩
    · have hb : (op == .ratDiv) = false := by
        cases op <;> simp_all
      simp [hb]
    · simp [hl, hr]
  simp [h1, hunproven]

/-- Strict separation: `mod` provenance always implies `div` provenance, but not vice versa. -/
theorem divisorProven_mod_implies_div (cx : DivCtx) (rhs : Expr)
    (hmod : divisorProven cx .intMod rhs = true) :
    divisorProven cx .intDiv rhs = true := by
  simp only [divisorProven, Bool.or_eq_true] at hmod ⊢
  rcases hmod with hiv | hpk
  · left
    cases hr : evalStaticInterval cx rhs with
    | none => simp [hr] at hiv
    | some r =>
        simp [hr] at hiv ⊢
        exact IntRange.isStrictlyPos_implies_excludesZero r hiv
  · right
    cases hkey : exprPathKey rhs with
    | none => simp [hkey] at hpk
    | some pk =>
        simp [hkey] at hpk ⊢
        exact Or.inr hpk

/-! ============================================================================
    SECTION 7: FULL FAIL-CLOSED VERIFIER (`checkExpr`) & BINDING RULES
    ============================================================================ -/

/-- Updates `cx` after single-target binding `v (: annotRange) = rhs`, clearing
    stale facts on `v` first and propagating only newly proven facts.
    Mirrors `bind_div_ctx` in `s5_div_check.zed` lines 247–278 (without `uncon`). -/
def bindNewRange (annotRange iv : Option IntRange) : Option IntRange :=
  match annotRange, iv with
  | some ar, some ir => some (ar.meet ir)
  | some ar, none    => some ar
  | none, some ir    => some ir
  | none, none       => none

def bindVarCtx (cx : DivCtx) (v : VarId) (annotRange : Option IntRange) (rhs : Expr) : DivCtx :=
  let newRange := bindNewRange annotRange (evalStaticInterval cx rhs)
  let isF := exprIsF64 cx rhs
  let rhsNz :=
    match exprPathKey rhs with
    | some pk => cx.nonzero.contains pk
    | none => false
  let rhsPos :=
    match exprPathKey rhs with
    | some pk => cx.pos.contains pk
    | none => false
  let cx0 := cx.clearVar v
  let cx1 := cx0.setRange v newRange
  let cx2 := if isF then cx1.addF64 v else cx1
  let cx3 := if rhsPos then cx2.addPos (.var v) else if rhsNz then cx2.addNonZero (.var v) else cx2
  cx3

/-- Computes the loop induction variable's static interval for `for v in lo..hi`:
    if `lo` has closed lower bound `a` and `hi` has closed upper bound `b`,
    `v` lies in `[a..=b-1]`; if only `lo` has closed lower bound `a`, `v` lies
    in `[a..]` (`geLower a`); otherwise `v` has no proven range. -/
def forRangeVarInterval (cx : DivCtx) (lo hi : Expr) : Option IntRange :=
  match evalStaticInterval cx lo, evalStaticInterval cx hi with
  | some rlo, some rhi =>
      if !rlo.loOpen then
        if !rhi.hiOpen then some (IntRange.closed rlo.lo (rhi.hi - 1))
        else some (IntRange.geLower rlo.lo)
      else none
  | some rlo, none =>
      if !rlo.loOpen then some (IntRange.geLower rlo.lo) else none
  | _, _ => none

/-- Helper sequencing two `CheckRes` outcomes (short-circuiting on first error). -/
def CheckRes.seq (r1 r2 : CheckRes) : CheckRes :=
  match r1 with
  | .ok => r2
  | .err e => .err e

theorem CheckRes.seq_ok_iff (r1 r2 : CheckRes) :
    CheckRes.seq r1 r2 = .ok ↔ r1 = .ok ∧ r2 = .ok := by
  cases r1 <;> simp [CheckRes.seq]

/-- Full inverted fail-closed expression verifier (`checkExpr`).
    Structurally recursive on `Expr` (total, zero `partial`). -/
def checkExpr (cx : DivCtx) : Expr → CheckRes
  | .litInt _ => .ok
  | .litFloat _ => .ok
  | .litBool _ => .ok
  | .var _ => .ok
  | .field _ _ => .ok
  | .index _ idx => checkExpr cx idx
  | .neg e => checkExpr cx e
  | .add l r => (checkExpr cx l).seq (checkExpr cx r)
  | .sub l r => (checkExpr cx l).seq (checkExpr cx r)
  | .not e => checkExpr cx e
  | .cmp _ l r => (checkExpr cx l).seq (checkExpr cx r)
  | .and l r => (checkExpr cx l).seq (checkExpr (narrowDivCtx cx l true) r)
  | .or l r => (checkExpr cx l).seq (checkExpr (narrowDivCtx cx l false) r)
  | .divOp op l r =>
      (checkExpr cx l).seq ((checkExpr cx r).seq (checkDivRhsFailClosed cx op l r))
  | .callFn _ arg => checkExpr cx arg
  | .callMethod _ recv arg => (checkExpr cx recv).seq (checkExpr cx arg)
  | .ifExpr cond th el =>
      (checkExpr cx cond).seq
        ((checkExpr (narrowDivCtx cx cond true) th).seq
          (checkExpr (narrowDivCtx cx cond false) el))
  | .earlyRetIf cond thenRet retVal cont =>
      (checkExpr cx cond).seq
        ((checkExpr (narrowDivCtx cx cond thenRet) retVal).seq
          (checkExpr (narrowDivCtx cx cond (!thenRet)) cont))
  | .letBind v annotRange rhs body =>
      (checkExpr cx rhs).seq (checkExpr (bindVarCtx cx v annotRange rhs) body)
  | .multiBind vs rhs body =>
      (checkExpr cx rhs).seq (checkExpr (cx.clearVars vs) body)
  | .elseHandle body pats fallback =>
      let cov := patsCoverDbz pats
      (checkExpr (cx.withDbzHandled (cx.dbzHandled || cov)) body).seq
        (checkExpr cx fallback)
  | .matchExpr scrut pats armBody =>
      let cov := patsCoverDbz pats
      (checkExpr (cx.withDbzHandled (cx.dbzHandled || cov)) scrut).seq
        (checkExpr cx armBody)
  | .whileLoop mutVars guard body =>
      -- Soundness: invalidate all loop-mutated variables BEFORE checking guard and body,
      -- then narrow body by `guard = true`.
      let cxLoop := cx.clearVars mutVars
      (checkExpr cxLoop guard).seq (checkExpr (narrowDivCtx cxLoop guard true) body)
  | .forRange v lo hi body =>
      (checkExpr cx lo).seq
        ((checkExpr cx hi).seq
          (let cxBody := (cx.clearVar v).setRange v (forRangeVarInterval cx lo hi)
           checkExpr cxBody body))
  | .lambda params body =>
      -- Soundness: reset `dbzHandled := false` and clear shadowed params!
      checkExpr (cx.enterLambda params) body

/-- Helper: `List.contains` implies list membership for any `DecidableEq` type. -/
theorem list_contains_mem {α : Type} [DecidableEq α] {xs : List α} {x : α}
    (h : xs.contains x = true) : x ∈ xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
      unfold List.contains List.elem at h
      by_cases hxy : x = y
      · subst hxy; exact List.mem_cons_self ..
      · have hbeq : (x == y) = false := by simp [hxy]
        rw [hbeq] at h
        exact List.mem_cons_of_mem y (ih h)

/-- Helper: `narrowDivCtx` never modifies `dbzHandled`. -/
theorem narrowDivCtx_dbzHandled (cx : DivCtx) (e : Expr) (t : Bool)
    (hdbz : cx.dbzHandled = false) :
    (narrowDivCtx cx e t).dbzHandled = false := by
  induction e generalizing cx t with
  | not inner ih => exact ih cx (!t) hdbz
  | and a b iha ihb =>
      cases t
      · exact hdbz
      · exact ihb (narrowDivCtx cx a true) true (iha cx true hdbz)
  | or a b iha ihb =>
      cases t
      · exact ihb (narrowDivCtx cx a false) false (iha cx false hdbz)
      · exact hdbz
  | cmp op l r =>
      dsimp only [narrowDivCtx]
      have hrc : ∀ (c0 : DivCtx) pk eff k, c0.dbzHandled = false →
          (recordCmpFact c0 pk eff k).dbzHandled = false := by
        intro c0 pk eff k h0
        unfold recordCmpFact
        have hs : (recordCmpSign c0 pk eff k).dbzHandled = false := by
          dsimp only [recordCmpSign]
          split
          · exact h0
          · split
            · exact h0
            · exact h0
        cases pk with
        | field _ _ => exact hs
        | var _ => cases eff <;> exact hs
      let cx1 :=
        match exprPathKey l, (evalStaticInterval cx r).bind IntRange.singletonVal with
        | some pk, some k => recordCmpFact cx pk (if t then op else flipCmp op) k
        | _, _ => cx
      have h1 : cx1.dbzHandled = false := by
        dsimp only [cx1]
        split
        · exact hrc cx _ _ _ hdbz
        · exact hdbz
      show (match exprPathKey r, (evalStaticInterval cx l).bind IntRange.singletonVal with
            | some pk, some k => recordCmpFact cx1 pk (swapCmp (if t then op else flipCmp op)) k
            | _, _ => cx1).dbzHandled = false
      split
      · exact hrc cx1 _ _ _ h1
      · exact h1
  | _ => exact hdbz

/-- Helper: `clearVars` never modifies `dbzHandled`. -/
theorem clearVars_dbzHandled (cx : DivCtx) (vs : List VarId)
    (hdbz : cx.dbzHandled = false) :
    (cx.clearVars vs).dbzHandled = false := by
  induction vs generalizing cx with
  | nil => exact hdbz
  | cons _ _ ih => exact ih _ hdbz

/-! ============================================================================
    SECTION 8: OPERATIONAL SEMANTICS, CLOSURE SAFETY & END-TO-END SOUNDNESS
    ============================================================================ -/

/-- Outcome of evaluating a Stage 1 expression with explicit `#divByZero` fault tracking. -/
inductive EvalOutcome where
  | val (v : Val)
  | earlyRet (v : Val)
  | faultDivByZero
  | outOfFuel
  deriving DecidableEq, Repr

/-- Arithmetic helper on runtime values (f64-contagious for `+`/`-` matching `exprIsF64`). -/
def evalAddVal : Val → Val → Val
  | .vInt a, .vInt b => .vInt (a + b)
  | .vF64 a, .vF64 b => .vF64 (a + b)
  | .vF64 a, .vInt b => .vF64 (a + b)
  | .vInt a, .vF64 b => .vF64 (a + b)
  | .vF64 a, _       => .vF64 a
  | _, .vF64 b       => .vF64 b
  | _, _             => .vUnit

/-- Subtraction helper on runtime values (f64-contagious). -/
def evalSubVal : Val → Val → Val
  | .vInt a, .vInt b => .vInt (a - b)
  | .vF64 a, .vF64 b => .vF64 (a - b)
  | .vF64 a, .vInt b => .vF64 (a - b)
  | .vInt a, .vF64 b => .vF64 (a - b)
  | .vF64 a, _       => .vF64 a
  | _, .vF64 b       => .vF64 b
  | _, _             => .vUnit

/-- Unary negation helper on runtime values. -/
def evalNegVal : Val → Val
  | .vInt a => .vInt (-a)
  | .vF64 a => .vF64 (-a)
  | _       => .vUnit

/-- Applies a batch of arbitrary variable mutations for a list of variables `vs`. -/
def applyVarUpdates (renv : RuntimeEnv) (vals : VarId → Val)
    (flds : VarId → FieldId → Val) : List VarId → RuntimeEnv
  | [] => renv
  | v :: vs => applyVarUpdates (renv.rebindVar v (vals v) (flds v)) vals flds vs

theorem envSat_clearVars_applyUpdates {renv : RuntimeEnv} {cx : DivCtx}
    (hsat : EnvSat renv cx) (vals : VarId → Val) (flds : VarId → FieldId → Val)
    (vs : List VarId) :
    EnvSat (applyVarUpdates renv vals flds vs) (cx.clearVars vs) := by
  induction vs generalizing renv cx with
  | nil => exact hsat
  | cons v vs ih =>
      exact ih (envSat_clearVar_rebind hsat v (vals v) (flds v))

/-- Idempotence of `clearVar` for `EnvSat`: clearing `v` in an already-cleared context
    and rebinding `v` still preserves `EnvSat`. -/
theorem clearVar_idem_clearVars {cx : DivCtx} (v : VarId) :
    (cx.clearVar v).clearVar v = cx.clearVar v := by
  cases cx
  simp only [DivCtx.clearVar]
  congr 1
  · funext u; split <;> rfl
  · funext u f; split <;> rfl
  · simp [List.filter_filter]
  · simp [List.filter_filter]
  · simp [List.filter_filter]

/-- Helper: `clearVar` commutes with `clearVar`. -/
theorem clearVar_comm (c : DivCtx) (v w : VarId) :
    (c.clearVar w).clearVar v = (c.clearVar v).clearVar w := by
  cases c
  simp only [DivCtx.clearVar]
  congr 1
  · funext x; by_cases hx1 : x = v <;> by_cases hx2 : x = w <;> simp [hx1, hx2]
  · funext x f; by_cases hx1 : x = v <;> by_cases hx2 : x = w <;> simp [hx1, hx2]
  · simp [List.filter_filter, Bool.and_comm]
  · simp [List.filter_filter, Bool.and_comm]
  · simp [List.filter_filter, Bool.and_comm]

/-- Helper: `clearVar` commutes with `clearVars`. -/
theorem clearVars_clearVar_comm (c : DivCtx) (l : List VarId) (v : VarId) :
    (c.clearVars l).clearVar v = (c.clearVar v).clearVars l := by
  induction l generalizing c with
  | nil => rfl
  | cons w ws ih =>
      simp only [DivCtx.clearVars]
      rw [ih (c.clearVar w), clearVar_comm]

/-- Helper: clearing a variable already in `vs` is a no-op on `cx.clearVars vs`. -/
theorem clearVars_clearVar_mem (c : DivCtx) (vs : List VarId) (v : VarId) (hmem : v ∈ vs) :
    (c.clearVars vs).clearVar v = c.clearVars vs := by
  induction vs generalizing c with
  | nil => cases hmem
  | cons u us ih =>
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · simp only [DivCtx.clearVars]
        rw [clearVars_clearVar_comm, clearVar_idem_clearVars]
      · simp only [DivCtx.clearVars]
        exact ih (c.clearVar u) hrest

/-- Helper: `clearVars` is idempotent on any subset. -/
theorem clearVars_idem_sub (c : DivCtx) (vs l : List VarId) (hsub : ∀ u ∈ l, u ∈ vs) :
    (c.clearVars vs).clearVars l = c.clearVars vs := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
      simp only [DivCtx.clearVars]
      rw [clearVars_clearVar_mem c vs w (hsub w (List.mem_cons_self ..))]
      exact ih (fun z hz => hsub z (List.mem_cons_of_mem w hz))

/-- Rebinding any variable in `vs` preserves `EnvSat` under `cx.clearVars vs`. -/
theorem envSat_clearVars_rebind_mem {renv : RuntimeEnv} {cx : DivCtx}
    (hsat : EnvSat renv (cx.clearVars vs)) {v : VarId} (hmem : v ∈ vs)
    (val : Val) (nf : FieldId → Val) :
    EnvSat (renv.rebindVar v val nf) (cx.clearVars vs) := by
  rw [← clearVars_clearVar_mem cx vs v hmem]
  exact envSat_clearVar_rebind hsat v val nf

theorem envSat_clearVars_applyUpdates_self {renv : RuntimeEnv} {cx : DivCtx}
    (hsat : EnvSat renv (cx.clearVars vs)) (vals : VarId → Val)
    (flds : VarId → FieldId → Val) (sub : List VarId)
    (hsub : ∀ v ∈ sub, v ∈ vs) :
    EnvSat (applyVarUpdates renv vals flds sub) (cx.clearVars vs) := by
  induction sub generalizing renv with
  | nil => exact hsat
  | cons u us ih =>
      have hu : u ∈ vs := hsub u (List.mem_cons_self ..)
      have h1 := envSat_clearVars_rebind_mem hsat hu (vals u) (flds u)
      exact ih h1 (fun w hw => hsub w (List.mem_cons_of_mem u hw))

/-- Runtime loop/destruct update oracle: supplies arbitrary values & fields at step `k`. -/
structure UpdateOracle where
  valAt : Nat → VarId → Val
  fldAt : Nat → VarId → FieldId → Val

/-- Checks whether a concrete runtime value satisfies an optional type-annotated range. -/
def fitsAnnotRange (annotRange : Option IntRange) (rv : Val) : Bool :=
  match annotRange, rv with
  | some ar, .vInt z => ar.contains z
  | some _, _ => false
  | none, _ => true

/-- Fuel-indexed big-step operational semantics for `Expr`.
    `evalExpr fuel upd renv e` returns `.faultDivByZero` iff an unhandled
    division by zero or non-positive modulo occurs. -/
def evalExpr : Nat → UpdateOracle → RuntimeEnv → Expr → EvalOutcome
  | 0, _, _, _ => .outOfFuel
  | fuel + 1, upd, renv, e =>
      match e with
      | .litInt k => .val (.vInt k)
      | .litFloat bits => .val (.vF64 bits)
      | .litBool b => .val (.vBool b)
      | .var v => .val (renv.vars v)
      | .field v f => .val (renv.fields v f)
      | .index arr idx =>
          match evalExpr fuel upd renv idx with
          | .val (.vInt i) => .val (.vInt (renv.arrOracle arr i))
          | .val _ => .val .vUnit
          | other => other
      | .neg inner =>
          match evalExpr fuel upd renv inner with
          | .val v => .val (evalNegVal v)
          | other => other
      | .add l r =>
          match evalExpr fuel upd renv l with
          | .val vl =>
              match evalExpr fuel upd renv r with
              | .val vr => .val (evalAddVal vl vr)
              | other => other
          | other => other
      | .sub l r =>
          match evalExpr fuel upd renv l with
          | .val vl =>
              match evalExpr fuel upd renv r with
              | .val vr => .val (evalSubVal vl vr)
              | other => other
          | other => other
      | .not inner =>
          match evalExpr fuel upd renv inner with
          | .val (.vBool b) => .val (.vBool (!b))
          | .val _ => .val .vUnit
          | other => other
      | .cmp op l r =>
          match evalExpr fuel upd renv l with
          | .val (.vInt a) =>
              match evalExpr fuel upd renv r with
              | .val (.vInt b) => .val (.vBool (evalCmp op a b))
              | .val _ => .val .vUnit
              | other => other
          | .val _ => .val .vUnit
          | other => other
      | .and l r =>
          match evalExpr fuel upd renv l with
          | .val (.vBool false) => .val (.vBool false)
          | .val (.vBool true) =>
              match evalExpr fuel upd renv r with
              | .val (.vBool b) => .val (.vBool b)
              | .val _ => .val .vUnit
              | other => other
          | .val _ => .val .vUnit
          | other => other
      | .or l r =>
          match evalExpr fuel upd renv l with
          | .val (.vBool true) => .val (.vBool true)
          | .val (.vBool false) =>
              match evalExpr fuel upd renv r with
              | .val (.vBool b) => .val (.vBool b)
              | .val _ => .val .vUnit
              | other => other
          | .val _ => .val .vUnit
          | other => other
      | .divOp op l r =>
          match evalExpr fuel upd renv l with
          | .val vl =>
              match evalExpr fuel upd renv r with
              | .val vr =>
                  match evalDivOp op vl vr with
                  | some v => .val v
                  | none => .faultDivByZero
              | other => other
          | other => other
      | .callFn fid arg =>
          match evalExpr fuel upd renv arg with
          | .val _ => .val (.vInt (renv.fnOracle fid))
          | other => other
      | .callMethod mid recv arg =>
          match evalExpr fuel upd renv recv with
          | .val _ =>
              match evalExpr fuel upd renv arg with
              | .val _ => .val (.vInt (renv.methodOracle mid))
              | other => other
          | other => other
      | .ifExpr cond th el =>
          match evalExpr fuel upd renv cond with
          | .val (.vBool true) => evalExpr fuel upd renv th
          | .val (.vBool false) => evalExpr fuel upd renv el
          | .val _ => .val .vUnit
          | other => other
      | .earlyRetIf cond thenRet retVal cont =>
          match evalExpr fuel upd renv cond with
          | .val (.vBool b) =>
              if b == thenRet then
                match evalExpr fuel upd renv retVal with
                | .val rv => .earlyRet rv
                | other => other
              else
                evalExpr fuel upd renv cont
          | .val _ => .val .vUnit
          | other => other
      | .letBind v annotRange rhs body =>
          match evalExpr fuel upd renv rhs with
          | .val rv =>
              if fitsAnnotRange annotRange rv then
                evalExpr fuel upd (renv.rebindVar v rv (upd.fldAt fuel v)) body
              else
                .val .vUnit
          | other => other
      | .multiBind vs rhs body =>
          match evalExpr fuel upd renv rhs with
          | .val _ =>
              let renv' := applyVarUpdates renv (upd.valAt fuel) (upd.fldAt fuel) vs
              evalExpr fuel upd renv' body
          | other => other
      | .elseHandle body pats fallback =>
          match evalExpr fuel upd renv body with
          | .faultDivByZero =>
              if patsCoverDbz pats then evalExpr fuel upd renv fallback
              else .faultDivByZero
          | other => other
      | .matchExpr scrut pats armBody =>
          match evalExpr fuel upd renv scrut with
          | .faultDivByZero =>
              if patsCoverDbz pats then evalExpr fuel upd renv armBody
              else .faultDivByZero
          | .val _ => evalExpr fuel upd renv armBody
          | other => other
      | .whileLoop mutVars guard body =>
          match evalExpr fuel upd renv guard with
          | .val (.vBool false) => .val .vUnit
          | .val (.vBool true) =>
              match evalExpr fuel upd renv body with
              | .val _ =>
                  let renv' := applyVarUpdates renv (upd.valAt fuel) (upd.fldAt fuel) mutVars
                  evalExpr fuel upd renv' (.whileLoop mutVars guard body)
              | other => other
          | .val _ => .val .vUnit
          | other => other
      | .forRange v lo hi body =>
          match evalExpr fuel upd renv lo with
          | .val (.vInt a) =>
              match evalExpr fuel upd renv hi with
              | .val (.vInt b) =>
                  if a < b then
                    match evalExpr fuel upd (renv.setVar v (.vInt a)) body with
                    | .val _ =>
                        evalExpr fuel upd renv (.forRange v (.litInt (a + 1)) (.litInt b) body)
                    | other => other
                  else
                    .val .vUnit
              | .val _ => .val .vUnit
              | other => other
          | .val _ => .val .vUnit
          | other => other
      | .lambda _ _ => .val .vUnit

/-- Soundness of `evalStaticInterval`: whenever `evalStaticInterval cx e = some r`
    and `e` evaluates to `.val v` under `EnvSat renv cx`, `v` is an integer in `r`. -/
theorem evalStaticInterval_sound :
    ∀ (fuel : Nat) (upd : UpdateOracle) (renv : RuntimeEnv) (cx : DivCtx)
      (e : Expr) (r : IntRange) (v : Val),
      EnvSat renv cx →
      evalStaticInterval cx e = some r →
      evalExpr fuel upd renv e = .val v →
      ∃ z, v = .vInt z ∧ r.contains z = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro _ _ _ _ _ _ _ _ hev
      simp [evalExpr] at hev
  | succ n ih =>
      intro upd renv cx e r v hsat hiv hev
      cases e with
      | litInt k =>
          simp only [evalStaticInterval] at hiv
          injection hiv with hr; subst hr
          simp only [evalExpr] at hev
          injection hev with hv; subst hv
          exact ⟨k, rfl, (IntRange.exact_contains_iff k k).2 rfl⟩
      | var u =>
          simp only [evalStaticInterval] at hiv
          simp only [evalExpr] at hev
          injection hev with hv; subst hv
          exact hsat.ranges_ok u r hiv
      | field u f =>
          simp only [evalStaticInterval] at hiv
          simp only [evalExpr] at hev
          injection hev with hv; subst hv
          exact hsat.fieldRanges_ok u f r hiv
      | neg inner =>
          simp only [evalStaticInterval, Option.map] at hiv
          cases hi : evalStaticInterval cx inner with
          | none => simp [hi] at hiv
          | some ri =>
              simp only [hi] at hiv
              injection hiv with hr; subst hr
              simp only [evalExpr] at hev
              cases hEv : evalExpr n upd renv inner with
              | val vi =>
                  simp only [hEv] at hev
                  injection hev with hv; subst hv
                  rcases ih upd renv cx inner ri vi hsat hi hEv with ⟨z, hvi, hmem⟩
                  subst hvi
                  exact ⟨-z, rfl, IntRange.neg_sound ri z hmem⟩
              | earlyRet _ => simp [hEv] at hev
              | faultDivByZero => simp [hEv] at hev
              | outOfFuel => simp [hEv] at hev
      | add l rhs =>
          simp only [evalStaticInterval] at hiv
          cases hl : evalStaticInterval cx l with
          | none => simp [hl] at hiv
          | some rl =>
              cases hr' : evalStaticInterval cx rhs with
              | none => simp [hl, hr'] at hiv
              | some rr =>
                  simp only [hl, hr'] at hiv
                  injection hiv with hrEq; subst hrEq
                  simp only [evalExpr] at hev
                  cases hEvL : evalExpr n upd renv l with
                  | val vl =>
                      simp only [hEvL] at hev
                      cases hEvR : evalExpr n upd renv rhs with
                      | val vr =>
                          simp only [hEvR] at hev
                          injection hev with hv; subst hv
                          rcases ih upd renv cx l rl vl hsat hl hEvL with ⟨zl, hvl, hml⟩
                          rcases ih upd renv cx rhs rr vr hsat hr' hEvR with ⟨zr, hvr, hmr⟩
                          subst hvl; subst hvr
                          exact ⟨zl + zr, rfl, IntRange.add_sound rl rr zl zr hml hmr⟩
                      | earlyRet _ => simp [hEvR] at hev
                      | faultDivByZero => simp [hEvR] at hev
                      | outOfFuel => simp [hEvR] at hev
                  | earlyRet _ => simp [hEvL] at hev
                  | faultDivByZero => simp [hEvL] at hev
                  | outOfFuel => simp [hEvL] at hev
      | sub l rhs =>
          simp only [evalStaticInterval] at hiv
          cases hl : evalStaticInterval cx l with
          | none => simp [hl] at hiv
          | some rl =>
              cases hr' : evalStaticInterval cx rhs with
              | none => simp [hl, hr'] at hiv
              | some rr =>
                  simp only [hl, hr'] at hiv
                  injection hiv with hrEq; subst hrEq
                  simp only [evalExpr] at hev
                  cases hEvL : evalExpr n upd renv l with
                  | val vl =>
                      simp only [hEvL] at hev
                      cases hEvR : evalExpr n upd renv rhs with
                      | val vr =>
                          simp only [hEvR] at hev
                          injection hev with hv; subst hv
                          rcases ih upd renv cx l rl vl hsat hl hEvL with ⟨zl, hvl, hml⟩
                          rcases ih upd renv cx rhs rr vr hsat hr' hEvR with ⟨zr, hvr, hmr⟩
                          subst hvl; subst hvr
                          exact ⟨zl - zr, rfl, IntRange.sub_sound rl rr zl zr hml hmr⟩
                      | earlyRet _ => simp [hEvR] at hev
                      | faultDivByZero => simp [hEvR] at hev
                      | outOfFuel => simp [hEvR] at hev
                  | earlyRet _ => simp [hEvL] at hev
                  | faultDivByZero => simp [hEvL] at hev
                  | outOfFuel => simp [hEvL] at hev
      | callFn fid arg =>
          simp only [evalStaticInterval] at hiv
          simp only [evalExpr] at hev
          cases hEvA : evalExpr n upd renv arg with
          | val _ =>
              simp only [hEvA] at hev
              injection hev with hv; subst hv
              exact ⟨renv.fnOracle fid, rfl, hsat.fnRet_ok fid r hiv⟩
          | earlyRet _ => simp [hEvA] at hev
          | faultDivByZero => simp [hEvA] at hev
          | outOfFuel => simp [hEvA] at hev
      | callMethod mid recv arg =>
          simp only [evalStaticInterval] at hiv
          simp only [evalExpr] at hev
          cases hEvR : evalExpr n upd renv recv with
          | val _ =>
              simp only [hEvR] at hev
              cases hEvA : evalExpr n upd renv arg with
              | val _ =>
                  simp only [hEvA] at hev
                  injection hev with hv; subst hv
                  exact ⟨renv.methodOracle mid, rfl, hsat.methodRet_ok mid r hiv⟩
              | earlyRet _ => simp [hEvA] at hev
              | faultDivByZero => simp [hEvA] at hev
              | outOfFuel => simp [hEvA] at hev
          | earlyRet _ => simp [hEvR] at hev
          | faultDivByZero => simp [hEvR] at hev
          | outOfFuel => simp [hEvR] at hev
      | litFloat _ | litBool _ | index _ _ | not _ | cmp _ _ _ | and _ _ | or _ _
      | divOp _ _ _ | ifExpr _ _ _ | earlyRetIf _ _ _ _ | letBind _ _ _ _
      | multiBind _ _ _ | elseHandle _ _ _ | matchExpr _ _ _ | whileLoop _ _ _
      | forRange _ _ _ _ | lambda _ _ =>
          simp [evalStaticInterval] at hiv

/-- Soundness of `exprIsF64`: whenever `exprIsF64 cx e = true` and `e` evaluates
    to `.val v` under `EnvSat renv cx`, `v` is an `f64` value. -/
theorem exprIsF64_sound :
    ∀ (fuel : Nat) (upd : UpdateOracle) (renv : RuntimeEnv) (cx : DivCtx)
      (e : Expr) (v : Val),
      EnvSat renv cx →
      exprIsF64 cx e = true →
      evalExpr fuel upd renv e = .val v →
      ∃ bits, v = .vF64 bits := by
  intro fuel
  induction fuel with
  | zero =>
      intro _ _ _ _ _ _ _ hev
      simp [evalExpr] at hev
  | succ n ih =>
      intro upd renv cx e v hsat hf hev
      cases e with
      | litFloat b =>
          simp only [evalExpr] at hev
          injection hev with hv; subst hv
          exact ⟨b, rfl⟩
      | var u =>
          simp only [exprIsF64] at hf
          simp only [evalExpr] at hev
          injection hev with hv; subst hv
          exact hsat.f64_ok u (list_contains_mem hf)
      | neg inner =>
          simp only [exprIsF64] at hf
          simp only [evalExpr] at hev
          cases hEv : evalExpr n upd renv inner with
          | val vi =>
              simp only [hEv] at hev
              injection hev with hv; subst hv
              rcases ih upd renv cx inner vi hsat hf hEv with ⟨b, hvi⟩
              subst hvi
              exact ⟨-b, rfl⟩
          | earlyRet _ => simp [hEv] at hev
          | faultDivByZero => simp [hEv] at hev
          | outOfFuel => simp [hEv] at hev
      | add l rhs =>
          simp only [exprIsF64, Bool.or_eq_true] at hf
          simp only [evalExpr] at hev
          cases hEvL : evalExpr n upd renv l with
          | val vl =>
              simp only [hEvL] at hev
              cases hEvR : evalExpr n upd renv rhs with
              | val vr =>
                  simp only [hEvR] at hev
                  injection hev with hv; subst hv
                  rcases hf with hfl | hfr
                  · rcases ih upd renv cx l vl hsat hfl hEvL with ⟨bl, hvl⟩
                    subst hvl
                    cases vr <;> exact ⟨_, rfl⟩
                  · rcases ih upd renv cx rhs vr hsat hfr hEvR with ⟨br, hvr⟩
                    subst hvr
                    cases vl <;> exact ⟨_, rfl⟩
              | earlyRet _ => simp [hEvR] at hev
              | faultDivByZero => simp [hEvR] at hev
              | outOfFuel => simp [hEvR] at hev
          | earlyRet _ => simp [hEvL] at hev
          | faultDivByZero => simp [hEvL] at hev
          | outOfFuel => simp [hEvL] at hev
      | sub l rhs =>
          simp only [exprIsF64, Bool.or_eq_true] at hf
          simp only [evalExpr] at hev
          cases hEvL : evalExpr n upd renv l with
          | val vl =>
              simp only [hEvL] at hev
              cases hEvR : evalExpr n upd renv rhs with
              | val vr =>
                  simp only [hEvR] at hev
                  injection hev with hv; subst hv
                  rcases hf with hfl | hfr
                  · rcases ih upd renv cx l vl hsat hfl hEvL with ⟨bl, hvl⟩
                    subst hvl
                    cases vr <;> exact ⟨_, rfl⟩
                  · rcases ih upd renv cx rhs vr hsat hfr hEvR with ⟨br, hvr⟩
                    subst hvr
                    cases vl <;> exact ⟨_, rfl⟩
              | earlyRet _ => simp [hEvR] at hev
              | faultDivByZero => simp [hEvR] at hev
              | outOfFuel => simp [hEvR] at hev
          | earlyRet _ => simp [hEvL] at hev
          | faultDivByZero => simp [hEvL] at hev
          | outOfFuel => simp [hEvL] at hev
      | divOp op l rhs =>
          cases op with
          | intDiv | intMod => simp [exprIsF64] at hf
          | ratDiv =>
              simp only [exprIsF64, Bool.or_eq_true] at hf
              simp only [evalExpr] at hev
              cases hEvL : evalExpr n upd renv l with
              | val vl =>
                  simp only [hEvL] at hev
                  cases hEvR : evalExpr n upd renv rhs with
                  | val vr =>
                      simp only [hEvR] at hev
                      rcases hf with hfl | hfr
                      · rcases ih upd renv cx l vl hsat hfl hEvL with ⟨bl, hvl⟩
                        subst hvl
                        rcases evalDivOp_ratDiv_f64_lhs_safe bl vr with ⟨bits, hdiv⟩
                        rw [hdiv] at hev
                        injection hev with hv; subst hv
                        exact ⟨bits, rfl⟩
                      · rcases ih upd renv cx rhs vr hsat hfr hEvR with ⟨br, hvr⟩
                        subst hvr
                        rcases evalDivOp_ratDiv_f64_rhs_safe vl br with ⟨bits, hdiv⟩
                        rw [hdiv] at hev
                        injection hev with hv; subst hv
                        exact ⟨bits, rfl⟩
                  | earlyRet _ => simp [hEvR] at hev
                  | faultDivByZero => simp [hEvR] at hev
                  | outOfFuel => simp [hEvR] at hev
              | earlyRet _ => simp [hEvL] at hev
              | faultDivByZero => simp [hEvL] at hev
              | outOfFuel => simp [hEvL] at hev
      | litInt _ | litBool _ | field _ _ | index _ _ | not _ | cmp _ _ _ | and _ _ | or _ _
      | callFn _ _ | callMethod _ _ _ | ifExpr _ _ _ | earlyRetIf _ _ _ _
      | letBind _ _ _ _ | multiBind _ _ _ | elseHandle _ _ _ | matchExpr _ _ _
      | whileLoop _ _ _ | forRange _ _ _ _ | lambda _ _ =>
          simp [exprIsF64] at hf

/-- Evaluates `exprPathKey` soundly: if `exprPathKey e = some pk` and `e` evaluates
    to `.val v`, then `evalPathKey renv pk = v`. -/
theorem exprPathKey_eval_eq (fuel : Nat) (upd : UpdateOracle) (renv : RuntimeEnv)
    (e : Expr) (pk : PathKey) (v : Val)
    (hpk : exprPathKey e = some pk)
    (hev : evalExpr fuel upd renv e = .val v) :
    evalPathKey renv pk = v := by
  cases fuel with
  | zero => simp [evalExpr] at hev
  | succ n =>
      cases e with
      | var u =>
          simp only [exprPathKey] at hpk
          injection hpk with hpk'; subst hpk'
          simp only [evalExpr] at hev
          injection hev
      | field u f =>
          simp only [exprPathKey] at hpk
          injection hpk with hpk'; subst hpk'
          simp only [evalExpr] at hev
          injection hev
      | _ => simp [exprPathKey] at hpk

/-- Soundness of `narrowDivCtx`: if `EnvSat renv cx` and `cond` evaluates to
    `.val (.vBool truth)`, then `EnvSat renv (narrowDivCtx cx cond truth)`. -/
theorem narrowDivCtx_sound :
    ∀ (fuel : Nat) (upd : UpdateOracle) (renv : RuntimeEnv) (cx : DivCtx)
      (cond : Expr) (truth : Bool),
      EnvSat renv cx →
      evalExpr fuel upd renv cond = .val (.vBool truth) →
      EnvSat renv (narrowDivCtx cx cond truth) := by
  intro fuel
  induction fuel with
  | zero =>
      intro _ _ _ _ _ _ hev
      simp [evalExpr] at hev
  | succ n ih =>
      intro upd renv cx cond truth hsat hev
      cases cond with
      | not inner =>
          simp only [narrowDivCtx]
          simp only [evalExpr] at hev
          cases hEv : evalExpr n upd renv inner with
          | val vi =>
              cases vi with
              | vBool b =>
                  simp only [hEv] at hev
                  injection hev with hb
                  have hb' : b = !truth := by cases b <;> cases truth <;> simp_all
                  subst hb'
                  exact ih upd renv cx inner (!truth) hsat hEv
              | _ => simp [hEv] at hev
          | earlyRet _ => simp [hEv] at hev
          | faultDivByZero => simp [hEv] at hev
          | outOfFuel => simp [hEv] at hev
      | and l r =>
          simp only [narrowDivCtx]
          cases truth with
          | false => exact hsat
          | true =>
              simp only [↓reduceIte]
              simp only [evalExpr] at hev
              cases hEvL : evalExpr n upd renv l with
              | val vl =>
                  cases vl with
                  | vBool bl =>
                      cases bl with
                      | false => simp [hEvL] at hev
                      | true =>
                          simp only [hEvL] at hev
                          cases hEvR : evalExpr n upd renv r with
                          | val vr =>
                              cases vr with
                              | vBool br =>
                                  simp only [hEvR] at hev
                                  injection hev with hbr
                                  have hbr' : br = true := by cases br <;> simp_all
                                  subst hbr'
                                  have hsat1 := ih upd renv cx l true hsat hEvL
                                  exact ih upd renv (narrowDivCtx cx l true) r true hsat1 hEvR
                              | _ => simp [hEvR] at hev
                          | earlyRet _ => simp [hEvR] at hev
                          | faultDivByZero => simp [hEvR] at hev
                          | outOfFuel => simp [hEvR] at hev
                  | _ => simp [hEvL] at hev
              | earlyRet _ => simp [hEvL] at hev
              | faultDivByZero => simp [hEvL] at hev
              | outOfFuel => simp [hEvL] at hev
      | or l r =>
          simp only [narrowDivCtx]
          cases truth with
          | true => exact hsat
          | false =>
              simp only [Bool.not_false, ↓reduceIte]
              simp only [evalExpr] at hev
              cases hEvL : evalExpr n upd renv l with
              | val vl =>
                  cases vl with
                  | vBool bl =>
                      cases bl with
                      | true => simp [hEvL] at hev
                      | false =>
                          simp only [hEvL] at hev
                          cases hEvR : evalExpr n upd renv r with
                          | val vr =>
                              cases vr with
                              | vBool br =>
                                  simp only [hEvR] at hev
                                  injection hev with hbr
                                  have hbr' : br = false := by cases br <;> simp_all
                                  subst hbr'
                                  have hsat1 := ih upd renv cx l false hsat hEvL
                                  exact ih upd renv (narrowDivCtx cx l false) r false hsat1 hEvR
                              | _ => simp [hEvR] at hev
                          | earlyRet _ => simp [hEvR] at hev
                          | faultDivByZero => simp [hEvR] at hev
                          | outOfFuel => simp [hEvR] at hev
                  | _ => simp [hEvL] at hev
              | earlyRet _ => simp [hEvL] at hev
              | faultDivByZero => simp [hEvL] at hev
              | outOfFuel => simp [hEvL] at hev
      | cmp op l r =>
          dsimp only [narrowDivCtx]
          simp only [evalExpr] at hev
          cases hEvL : evalExpr n upd renv l with
          | val vl =>
              cases vl with
              | vInt zl =>
                  simp only [hEvL] at hev
                  cases hEvR : evalExpr n upd renv r with
                  | val vr =>
                      cases vr with
                      | vInt zr =>
                          simp only [hEvR] at hev
                          injection hev with hcmpVal
                          have hcmpEq : evalCmp op zl zr = truth := by
                            injection hcmpVal
                          have heff : evalCmp (if truth then op else flipCmp op) zl zr = true := by
                            cases truth
                            · simp only [Bool.false_eq_true, ↓reduceIte]
                              rw [evalCmp_flip, hcmpEq]; rfl
                            · simp only [↓reduceIte]
                              exact hcmpEq
                          have hsw : evalCmp (swapCmp (if truth then op else flipCmp op)) zr zl = true := by
                            rw [evalCmp_swap]
                            exact heff
                          let cx1 :=
                            match exprPathKey l, (evalStaticInterval cx r).bind IntRange.singletonVal with
                            | some pk, some c => recordCmpFact cx pk (if truth then op else flipCmp op) c
                            | _, _ => cx
                          have hsat1 : EnvSat renv cx1 := by
                            dsimp only [cx1]
                            cases hpkL : exprPathKey l with
                            | none => exact hsat
                            | some pk =>
                                cases hrIv : evalStaticInterval cx r with
                                | none => exact hsat
                                | some rr =>
                                    simp only [Option.bind]
                                    cases hsing : rr.singletonVal with
                                    | none => exact hsat
                                    | some c =>
                                        rcases evalStaticInterval_sound n upd renv cx r rr (.vInt zr) hsat hrIv hEvR with
                                          ⟨zr', hzrEq, hzrMem⟩
                                        injection hzrEq with hzrEq'; subst hzrEq'
                                        have hcEq : zr = c := IntRange.singletonVal_sound rr c zr hsing hzrMem
                                        subst hcEq
                                        have hpkEv := exprPathKey_eval_eq n upd renv l pk (.vInt zl) hpkL hEvL
                                        exact recordCmpFact_sound hsat hpkEv heff
                          change EnvSat renv
                            (match exprPathKey r, (evalStaticInterval cx l).bind IntRange.singletonVal with
                             | some pk, some c => recordCmpFact cx1 pk (swapCmp (if truth then op else flipCmp op)) c
                             | _, _ => cx1)
                          cases hpkR : exprPathKey r with
                          | none => exact hsat1
                          | some pk =>
                              cases hlIv : evalStaticInterval cx l with
                              | none => exact hsat1
                              | some rl =>
                                  simp only [Option.bind]
                                  cases hsing : rl.singletonVal with
                                  | none => exact hsat1
                                  | some c =>
                                      rcases evalStaticInterval_sound n upd renv cx l rl (.vInt zl) hsat hlIv hEvL with
                                        ⟨zl', hzlEq, hzlMem⟩
                                      injection hzlEq with hzlEq'; subst hzlEq'
                                      have hcEq : zl = c := IntRange.singletonVal_sound rl c zl hsing hzlMem
                                      subst hcEq
                                      have hpkEv := exprPathKey_eval_eq n upd renv r pk (.vInt zr) hpkR hEvR
                                      exact recordCmpFact_sound hsat1 hpkEv hsw
                      | _ => simp [hEvR] at hev
                  | earlyRet _ => simp [hEvR] at hev
                  | faultDivByZero => simp [hEvR] at hev
                  | outOfFuel => simp [hEvR] at hev
              | _ => simp [hEvL] at hev
          | earlyRet _ => simp [hEvL] at hev
          | faultDivByZero => simp [hEvL] at hev
          | outOfFuel => simp [hEvL] at hev
      | _ => exact hsat

/-- Soundness of `divisorProven` for `intDiv` / `ratDiv`: proven divisor is non-zero. -/
theorem divisorProven_div_sound {fuel : Nat} {upd : UpdateOracle} {renv : RuntimeEnv}
    {cx : DivCtx} {op : DivOp} {rhs : Expr} {v : Val}
    (hop : op = .intDiv ∨ op = .ratDiv)
    (hsat : EnvSat renv cx)
    (hprov : divisorProven cx op rhs = true)
    (hev : evalExpr fuel upd renv rhs = .val v) :
    ∃ z, v = .vInt z ∧ z ≠ 0 := by
  have hneMod : (op == .intMod) = false := by
    rcases hop with rfl | rfl <;> rfl
  simp only [divisorProven, hneMod, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hprov
  rcases hprov with hiv | hpk
  · cases hr : evalStaticInterval cx rhs with
    | none => simp [hr] at hiv
    | some r =>
        simp only [hr] at hiv
        rcases evalStaticInterval_sound fuel upd renv cx rhs r v hsat hr hev with ⟨z, hv, hmem⟩
        exact ⟨z, hv, IntRange.excludesZero_sound r z hiv hmem⟩
  · cases hkey : exprPathKey rhs with
    | none => simp [hkey] at hpk
    | some pk =>
        simp only [hkey, Bool.or_eq_true] at hpk
        have hpkEv := exprPathKey_eval_eq fuel upd renv rhs pk v hkey hev
        rcases hpk with hnz | hpos
        · rcases hsat.nonzero_ok pk (list_contains_mem hnz) with ⟨z, hz, hne⟩
          rw [hpkEv] at hz
          exact ⟨z, hz, hne⟩
        · rcases hsat.pos_ok pk (list_contains_mem hpos) with ⟨z, hz, hgt⟩
          rw [hpkEv] at hz
          exact ⟨z, hz, by omega⟩

/-- Soundness of `divisorProven` for `intMod`: proven divisor is strictly positive (`> 0`). -/
theorem divisorProven_mod_sound {fuel : Nat} {upd : UpdateOracle} {renv : RuntimeEnv}
    {cx : DivCtx} {rhs : Expr} {v : Val}
    (hsat : EnvSat renv cx)
    (hprov : divisorProven cx .intMod rhs = true)
    (hev : evalExpr fuel upd renv rhs = .val v) :
    ∃ z, v = .vInt z ∧ 0 < z := by
  simp only [divisorProven, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true] at hprov
  rcases hprov with hiv | hpk
  · cases hr : evalStaticInterval cx rhs with
    | none => simp [hr] at hiv
    | some r =>
        simp only [hr] at hiv
        rcases evalStaticInterval_sound fuel upd renv cx rhs r v hsat hr hev with ⟨z, hv, hmem⟩
        exact ⟨z, hv, IntRange.isStrictlyPos_sound r z hiv hmem⟩
  · cases hkey : exprPathKey rhs with
    | none => simp [hkey] at hpk
    | some pk =>
        simp only [hkey] at hpk
        have hpkEv := exprPathKey_eval_eq fuel upd renv rhs pk v hkey hev
        rcases hsat.pos_ok pk (list_contains_mem hpk) with ⟨z, hz, hgt⟩
        rw [hpkEv] at hz
        exact ⟨z, hz, hgt⟩

/-- Soundness of `checkDivRhsFailClosed`: when `dbzHandled = false` and accepted,
    `evalDivOp op vl vr` NEVER returns `none` (`#divByZero`). -/
theorem checkDivRhsFailClosed_no_fault {fuel : Nat} {upd : UpdateOracle}
    {renv : RuntimeEnv} {cx : DivCtx} {op : DivOp} {l r : Expr} {vl vr : Val}
    (hunhandled : cx.dbzHandled = false)
    (hchk : checkDivRhsFailClosed cx op l r = .ok)
    (hsat : EnvSat renv cx)
    (hevl : evalExpr fuel upd renv l = .val vl)
    (hevr : evalExpr fuel upd renv r = .val vr) :
    evalDivOp op vl vr ≠ none := by
  rw [checkDivRhsFailClosed_ok_iff] at hchk
  rcases hchk with hdbz | ⟨hop, hf⟩ | hprov
  · rw [hunhandled] at hdbz; cases hdbz
  · subst hop
    rcases hf with hfl | hfr
    · rcases exprIsF64_sound fuel upd renv cx l vl hsat hfl hevl with ⟨b, hvl⟩
      subst hvl
      rcases evalDivOp_ratDiv_f64_lhs_safe b vr with ⟨bits, hdiv⟩
      rw [hdiv]; intro h; cases h
    · rcases exprIsF64_sound fuel upd renv cx r vr hsat hfr hevr with ⟨b, hvr⟩
      subst hvr
      rcases evalDivOp_ratDiv_f64_rhs_safe vl b with ⟨bits, hdiv⟩
      rw [hdiv]; intro h; cases h
  · cases op with
    | intDiv =>
        rcases divisorProven_div_sound (Or.inl rfl) hsat hprov hevr with ⟨z, hvr, hne⟩
        subst hvr
        cases vl with
        | vInt a =>
            rw [evalDivOp_intDiv_safe a z hne]; intro h; cases h
        | _ => simp [evalDivOp]
    | ratDiv =>
        rcases divisorProven_div_sound (Or.inr rfl) hsat hprov hevr with ⟨z, hvr, hne⟩
        subst hvr
        cases vl with
        | vInt a =>
            rw [evalDivOp_ratDiv_int_safe a z hne]; intro h; cases h
        | vF64 a =>
            rcases evalDivOp_ratDiv_f64_lhs_safe a (.vInt z) with ⟨bits, hdiv⟩
            rw [hdiv]; intro h; cases h
        | _ => simp [evalDivOp]
    | intMod =>
        rcases divisorProven_mod_sound hsat hprov hevr with ⟨z, hvr, hpos⟩
        subst hvr
        cases vl with
        | vInt a =>
            rw [evalDivOp_intMod_safe a z hpos]; intro h; cases h
        | _ => simp [evalDivOp]

/-- Preservation of `EnvSat` across `bindVarCtx` when `rhs` evaluates to `rv`
    and satisfies any declared `annotRange`. -/
theorem envSat_bindVarCtx {fuel : Nat} {upd : UpdateOracle} {renv : RuntimeEnv}
    {cx : DivCtx} {v : VarId} {annotRange : Option IntRange} {rhs : Expr} {rv : Val}
    (nf : FieldId → Val)
    (hsat : EnvSat renv cx)
    (hev : evalExpr fuel upd renv rhs = .val rv)
    (hannot : fitsAnnotRange annotRange rv = true) :
    EnvSat (renv.rebindVar v rv nf) (bindVarCtx cx v annotRange rhs) := by
  have hclear : EnvSat (renv.rebindVar v rv nf) (cx.clearVar v) :=
    envSat_clearVar_rebind hsat v rv nf
  have hvEq : (renv.rebindVar v rv nf).vars v = rv := by
    simp [RuntimeEnv.rebindVar]
  dsimp only [bindVarCtx]
  let cx1 := (cx.clearVar v).setRange v (bindNewRange annotRange (evalStaticInterval cx rhs))
  have h1 : EnvSat (renv.rebindVar v rv nf) cx1 := {
    ranges_ok := by
      intro u ru hru
      dsimp only [cx1, DivCtx.setRange] at hru
      split at hru
      · rename_i heq; subst heq
        unfold bindNewRange at hru
        cases annotRange with
        | none =>
            cases hiv : evalStaticInterval cx rhs with
            | none => simp [hiv] at hru
            | some ir =>
                simp only [hiv] at hru
                injection hru with hru'; subst hru'
                rcases evalStaticInterval_sound fuel upd renv cx rhs ir rv hsat hiv hev with ⟨z, hrv, hmem⟩
                exact ⟨z, by rw [hvEq, hrv], hmem⟩
        | some ar =>
            cases rv with
            | vInt z =>
                simp only [fitsAnnotRange] at hannot
                cases hiv : evalStaticInterval cx rhs with
                | none =>
                    simp only [hiv] at hru
                    injection hru with hru'; subst hru'
                    exact ⟨z, hvEq, hannot⟩
                | some ir =>
                    simp only [hiv] at hru
                    injection hru with hru'; subst hru'
                    rcases evalStaticInterval_sound fuel upd renv cx rhs ir (.vInt z) hsat hiv hev with ⟨z', hz', hmem⟩
                    injection hz' with hzEq; subst hzEq
                    exact ⟨z, hvEq, IntRange.meet_sound ar ir z hannot hmem⟩
            | _ => simp [fitsAnnotRange] at hannot
      · exact hclear.ranges_ok u ru hru
    fieldRanges_ok := hclear.fieldRanges_ok
    nonzero_ok := hclear.nonzero_ok
    pos_ok := hclear.pos_ok
    f64_ok := hclear.f64_ok
    fnRet_ok := hclear.fnRet_ok
    methodRet_ok := hclear.methodRet_ok
  }
  let cx2 := if exprIsF64 cx rhs then cx1.addF64 v else cx1
  have h2 : EnvSat (renv.rebindVar v rv nf) cx2 := by
    dsimp only [cx2]
    split
    · rename_i hf
      rcases exprIsF64_sound fuel upd renv cx rhs rv hsat hf hev with ⟨bits, hrv⟩
      exact envSat_addF64 h1 (by rw [hvEq, hrv])
    · exact h1
  cases hkey : exprPathKey rhs with
  | none =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact h2
  | some pk =>
      have hpkEv := exprPathKey_eval_eq fuel upd renv rhs pk rv hkey hev
      dsimp only
      by_cases hpos : cx.pos.contains pk = true
      · simp only [hpos, ↓reduceIte]
        rcases hsat.pos_ok pk (list_contains_mem hpos) with ⟨z, hz, hgt⟩
        rw [hpkEv] at hz
        exact envSat_addPos h2 (by simp [evalPathKey, RuntimeEnv.rebindVar, hz]) hgt
      · simp only [hpos]
        by_cases hnz : cx.nonzero.contains pk = true
        · simp only [hnz, ↓reduceIte]
          rcases hsat.nonzero_ok pk (list_contains_mem hnz) with ⟨z, hz, hne⟩
          rw [hpkEv] at hz
          exact envSat_addNonZero h2 (by simp [evalPathKey, RuntimeEnv.rebindVar, hz]) hne
        · simp only [hnz]
          exact h2

/-- Soundness of `forRangeVarInterval`: any integer `i` with `a ≤ i < b` lies
    within `forRangeVarInterval cx lo hi` when `lo` evaluates to `a` and `hi` to `b`. -/
theorem forRangeVarInterval_sound {fuel : Nat} {upd : UpdateOracle}
    {renv : RuntimeEnv} {cx : DivCtx} {lo hi : Expr} {a b i : Int} {r : IntRange}
    (hsat : EnvSat renv cx)
    (hevl : evalExpr fuel upd renv lo = .val (.vInt a))
    (hevr : evalExpr fuel upd renv hi = .val (.vInt b))
    (hlo : a ≤ i) (hhi : i < b)
    (hiv : forRangeVarInterval cx lo hi = some r) :
    r.contains i = true := by
  unfold forRangeVarInterval at hiv
  cases h1 : evalStaticInterval cx lo with
  | none => simp [h1] at hiv
  | some rlo =>
      rcases evalStaticInterval_sound fuel upd renv cx lo rlo (.vInt a) hsat h1 hevl with ⟨a', ha', hmemLo⟩
      injection ha' with haEq; subst haEq
      rw [IntRange.contains_iff] at hmemLo
      cases h2 : evalStaticInterval cx hi with
      | none =>
          simp only [h1, h2] at hiv
          split at hiv
          · rename_i hopen
            injection hiv with hr; subst hr
            rw [IntRange.geLower_contains_iff]
            have hloC : rlo.loOpen = false := by cases h : rlo.loOpen <;> simp_all
            rcases hmemLo.1 with hO | hle
            · rw [hloC] at hO; cases hO
            · omega
          · cases hiv
      | some rhi =>
          rcases evalStaticInterval_sound fuel upd renv cx hi rhi (.vInt b) hsat h2 hevr with ⟨b', hb', hmemHi⟩
          injection hb' with hbEq; subst hbEq
          rw [IntRange.contains_iff] at hmemHi
          simp only [h1, h2] at hiv
          split at hiv
          · rename_i hloNotOpen
            have hloC : rlo.loOpen = false := by cases h : rlo.loOpen <;> simp_all
            have hleLo : rlo.lo ≤ a := by
              rcases hmemLo.1 with hO | hle
              · rw [hloC] at hO; cases hO
              · exact hle
            split at hiv
            · rename_i hhiNotOpen
              injection hiv with hr; subst hr
              have hhiC : rhi.hiOpen = false := by cases h : rhi.hiOpen <;> simp_all
              have hleHi : b ≤ rhi.hi := by
                rcases hmemHi.2 with hO | hle
                · rw [hhiC] at hO; cases hO
                · exact hle
              rw [IntRange.contains_iff]
              simp only [IntRange.closed]
              exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
            · injection hiv with hr; subst hr
              rw [IntRange.geLower_contains_iff]
              omega
          · cases hiv

/-- Sets variable `v`'s static interval for one `forRange` iteration. -/
theorem envSat_setRange_forRange {renv : RuntimeEnv} {cx : DivCtx}
    (hsat : EnvSat renv cx) (v : VarId) (a : Int) (rOpt : Option IntRange)
    (hmem : ∀ r, rOpt = some r → r.contains a = true) :
    EnvSat (renv.setVar v (.vInt a)) ((cx.clearVar v).setRange v rOpt) := by
  have hc := envSat_clearVar_setVar hsat v (.vInt a)
  exact {
    ranges_ok := by
      intro u ru hru
      simp only [DivCtx.setRange] at hru
      split at hru
      · rename_i heq; subst heq
        exact ⟨a, by simp [RuntimeEnv.setVar], hmem ru hru⟩
      · exact hc.ranges_ok u ru hru
    fieldRanges_ok := hc.fieldRanges_ok
    nonzero_ok := hc.nonzero_ok
    pos_ok := hc.pos_ok
    f64_ok := hc.f64_ok
    fnRet_ok := hc.fnRet_ok
    methodRet_ok := hc.methodRet_ok
  }

/-- Inductive loop safety for `forRange` across all remaining iterations `a..b`. -/
theorem forRange_check_sound_loop {limit : Nat}
    (ih : ∀ (fuel' : Nat) (upd : UpdateOracle) (renv : RuntimeEnv) (cx : DivCtx) (e : Expr),
            fuel' < limit →
            checkExpr cx e = .ok →
            cx.dbzHandled = false →
            EnvSat renv cx →
            evalExpr fuel' upd renv e ≠ .faultDivByZero)
    {upd : UpdateOracle} {renv : RuntimeEnv} {cx : DivCtx}
    {v : VarId} {body : Expr} {rOpt : Option IntRange}
    (hdbz : cx.dbzHandled = false)
    (hsat : EnvSat renv cx)
    (hbody : checkExpr ((cx.clearVar v).setRange v rOpt) body = .ok) :
    ∀ (k : Nat) (a b : Int),
      k < limit →
      (∀ i, a ≤ i → i < b → ∀ r, rOpt = some r → r.contains i = true) →
      evalExpr k upd renv (.forRange v (.litInt a) (.litInt b) body) ≠ .faultDivByZero := by
  intro k
  induction k with
  | zero =>
      intro a b _ _ h
      simp [evalExpr] at h
  | succ m ihm =>
      intro a b hlt hbounds
      cases m with
      | zero =>
          simp [evalExpr]
      | succ m' =>
          rw [evalExpr]
          have hloEv : evalExpr (m' + 1) upd renv (.litInt a) = .val (.vInt a) := rfl
          have hhiEv : evalExpr (m' + 1) upd renv (.litInt b) = .val (.vInt b) := rfl
          simp only [hloEv, hhiEv]
          by_cases hab : a < b
          · simp only [hab, ↓reduceIte]
            have hsatI : EnvSat (renv.setVar v (.vInt a)) ((cx.clearVar v).setRange v rOpt) :=
              envSat_setRange_forRange hsat v a rOpt (fun r hr => hbounds a (Int.le_refl a) hab r hr)
            have hdbzI : ((cx.clearVar v).setRange v rOpt).dbzHandled = false := hdbz
            have hnotFault : evalExpr (m' + 1) upd (renv.setVar v (.vInt a)) body ≠ .faultDivByZero :=
              ih (m' + 1) upd (renv.setVar v (.vInt a)) ((cx.clearVar v).setRange v rOpt) body
                (by omega) hbody hdbzI hsatI
            cases hEvB : evalExpr (m' + 1) upd (renv.setVar v (.vInt a)) body with
            | val _ =>
                exact ihm (a + 1) b (by omega)
                  (fun i hi1 hi2 r hr => hbounds i (by omega) hi2 r hr)
            | earlyRet _ => intro h; cases h
            | outOfFuel => intro h; cases h
            | faultDivByZero => exact False.elim (hnotFault hEvB)
          · simp only [hab, ↓reduceIte]
            intro h; cases h

/-- MAIN END-TO-END SOUNDNESS THEOREM (`CLAUDE_AUDIT S54`):
    If `checkExpr cx e = .ok`, `cx.dbzHandled = false`, and `EnvSat renv cx`,
    then for ALL fuel budgets `fuel` and ALL runtime mutation oracles `upd`,
    evaluating `e` NEVER triggers an unhandled `#divByZero` fault! -/
theorem checkExpr_sound_strong :
    ∀ (fuel : Nat) (upd : UpdateOracle) (renv : RuntimeEnv) (cx : DivCtx) (e : Expr),
      checkExpr cx e = .ok →
      cx.dbzHandled = false →
      EnvSat renv cx →
      evalExpr fuel upd renv e ≠ .faultDivByZero := by
  intro fuel
  -- Strong induction on `fuel`
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
      intro upd renv cx e hchk hdbz hsat
      cases fuel with
      | zero =>
          simp [evalExpr]
      | succ n =>
          cases e with
          | litInt _ | litFloat _ | litBool _ | var _ | field _ _ | lambda _ _ =>
              simp [evalExpr]
          | index arr idx =>
              simp only [checkExpr] at hchk
              simp only [evalExpr]
              have hidx := ih n (Nat.lt_succ_self n) upd renv cx idx hchk hdbz hsat
              cases hEv : evalExpr n upd renv idx with
              | val v => cases v <;> simp
              | earlyRet _ => simp
              | outOfFuel => simp
              | faultDivByZero => exact False.elim (hidx hEv)
          | neg inner =>
              simp only [checkExpr] at hchk
              simp only [evalExpr]
              have hi := ih n (Nat.lt_succ_self n) upd renv cx inner hchk hdbz hsat
              cases hEv : evalExpr n upd renv inner with
              | val _ => simp
              | earlyRet _ => simp
              | outOfFuel => simp
              | faultDivByZero => exact False.elim (hi hEv)
          | not inner =>
              simp only [checkExpr] at hchk
              simp only [evalExpr]
              have hi := ih n (Nat.lt_succ_self n) upd renv cx inner hchk hdbz hsat
              cases hEv : evalExpr n upd renv inner with
              | val v => cases v <;> simp
              | earlyRet _ => simp
              | outOfFuel => simp
              | faultDivByZero => exact False.elim (hi hEv)
          | add l r =>
              simp only [checkExpr, CheckRes.seq_ok_iff] at hchk
              rcases hchk with ⟨hl, hr⟩
              simp only [evalExpr]
              have hfl := ih n (Nat.lt_succ_self n) upd renv cx l hl hdbz hsat
              have hfr := ih n (Nat.lt_succ_self n) upd renv cx r hr hdbz hsat
              cases hEvL : evalExpr n upd renv l with
              | val _ =>
                  cases hEvR : evalExpr n upd renv r with
                  | val _ => simp
                  | earlyRet _ => simp
                  | outOfFuel => simp
                  | faultDivByZero => exact False.elim (hfr hEvR)
              | earlyRet _ => simp
              | outOfFuel => simp
              | faultDivByZero => exact False.elim (hfl hEvL)
          | sub l r =>
              simp only [checkExpr, CheckRes.seq_ok_iff] at hchk
              rcases hchk with ⟨hl, hr⟩
              simp only [evalExpr]
              have hfl := ih n (Nat.lt_succ_self n) upd renv cx l hl hdbz hsat
              have hfr := ih n (Nat.lt_succ_self n) upd renv cx r hr hdbz hsat
              cases hEvL : evalExpr n upd renv l with
              | val _ =>
                  cases hEvR : evalExpr n upd renv r with
                  | val _ => simp
                  | earlyRet _ => simp
                  | outOfFuel => simp
                  | faultDivByZero => exact False.elim (hfr hEvR)
              | earlyRet _ => simp
              | outOfFuel => simp
              | faultDivByZero => exact False.elim (hfl hEvL)
          | cmp op l r =>
              simp only [checkExpr, CheckRes.seq_ok_iff] at hchk
              rcases hchk with ⟨hl, hr⟩
              simp only [evalExpr]
              have hfl := ih n (Nat.lt_succ_self n) upd renv cx l hl hdbz hsat
              have hfr := ih n (Nat.lt_succ_self n) upd renv cx r hr hdbz hsat
              cases hEvL : evalExpr n upd renv l with
              | val vl =>
                  cases vl with
                  | vInt _ =>
                      cases hEvR : evalExpr n upd renv r with
                      | val vr => cases vr <;> simp
                      | earlyRet _ => simp
                      | outOfFuel => simp
                      | faultDivByZero => exact False.elim (hfr hEvR)
                  | _ => simp
              | earlyRet _ => simp
              | outOfFuel => simp
              | faultDivByZero => exact False.elim (hfl hEvL)
          | and l r =>
              simp only [checkExpr, CheckRes.seq_ok_iff] at hchk
              rcases hchk with ⟨hl, hr⟩
              simp only [evalExpr]
              have hfl := ih n (Nat.lt_succ_self n) upd renv cx l hl hdbz hsat
              cases hEvL : evalExpr n upd renv l with
              | val vl =>
                  cases vl with
                  | vBool bl =>
                      cases bl with
                      | false => simp
                      | true =>
                          have hsat' := narrowDivCtx_sound n upd renv cx l true hsat hEvL
                          have hdbz' : (narrowDivCtx cx l true).dbzHandled = false := narrowDivCtx_dbzHandled cx l true hdbz
                          have hfr := ih n (Nat.lt_succ_self n) upd renv (narrowDivCtx cx l true) r hr hdbz' hsat'
                          cases hEvR : evalExpr n upd renv r with
                          | val vr => cases vr <;> simp
                          | earlyRet _ => simp
                          | outOfFuel => simp
                          | faultDivByZero => exact False.elim (hfr hEvR)
                  | _ => simp
              | earlyRet _ => simp
              | outOfFuel => simp
              | faultDivByZero => exact False.elim (hfl hEvL)
          | or l r =>
              simp only [checkExpr, CheckRes.seq_ok_iff] at hchk
              rcases hchk with ⟨hl, hr⟩
              simp only [evalExpr]
              have hfl := ih n (Nat.lt_succ_self n) upd renv cx l hl hdbz hsat
              cases hEvL : evalExpr n upd renv l with
              | val vl =>
                  cases vl with
                  | vBool bl =>
                      cases bl with
                      | true => simp
                      | false =>
                          have hsat' := narrowDivCtx_sound n upd renv cx l false hsat hEvL
                          have hdbz' : (narrowDivCtx cx l false).dbzHandled = false := narrowDivCtx_dbzHandled cx l false hdbz
                          have hfr := ih n (Nat.lt_succ_self n) upd renv (narrowDivCtx cx l false) r hr hdbz' hsat'
                          cases hEvR : evalExpr n upd renv r with
                          | val vr => cases vr <;> simp
                          | earlyRet _ => simp
                          | outOfFuel => simp
                          | faultDivByZero => exact False.elim (hfr hEvR)
                  | _ => simp
              | earlyRet _ => simp
              | outOfFuel => simp
              | faultDivByZero => exact False.elim (hfl hEvL)
          | divOp op l r =>
              simp only [checkExpr, CheckRes.seq_ok_iff] at hchk
              rcases hchk with ⟨hl, hr, hdiv⟩
              simp only [evalExpr]
              have hfl := ih n (Nat.lt_succ_self n) upd renv cx l hl hdbz hsat
              have hfr := ih n (Nat.lt_succ_self n) upd renv cx r hr hdbz hsat
              cases hEvL : evalExpr n upd renv l with
              | val vl =>
                  cases hEvR : evalExpr n upd renv r with
                  | val vr =>
                      have hno := checkDivRhsFailClosed_no_fault hdbz hdiv hsat hEvL hEvR
                      cases hRes : evalDivOp op vl vr with
                      | some _ => simp [hRes]
                      | none => exact False.elim (hno hRes)
                  | earlyRet _ => simp
                  | outOfFuel => simp
                  | faultDivByZero => exact False.elim (hfr hEvR)
              | earlyRet _ => simp
              | outOfFuel => simp
              | faultDivByZero => exact False.elim (hfl hEvL)
          | callFn fid arg =>
              simp only [checkExpr] at hchk
              simp only [evalExpr]
              have ha := ih n (Nat.lt_succ_self n) upd renv cx arg hchk hdbz hsat
              cases hEv : evalExpr n upd renv arg with
              | val _ => simp
              | earlyRet _ => simp
              | outOfFuel => simp
              | faultDivByZero => exact False.elim (ha hEv)
          | callMethod mid recv arg =>
              simp only [checkExpr, CheckRes.seq_ok_iff] at hchk
              rcases hchk with ⟨hr, ha⟩
              simp only [evalExpr]
              have hfr := ih n (Nat.lt_succ_self n) upd renv cx recv hr hdbz hsat
              have hfa := ih n (Nat.lt_succ_self n) upd renv cx arg ha hdbz hsat
              cases hEvR : evalExpr n upd renv recv with
              | val _ =>
                  cases hEvA : evalExpr n upd renv arg with
                  | val _ => simp
                  | earlyRet _ => simp
                  | outOfFuel => simp
                  | faultDivByZero => exact False.elim (hfa hEvA)
              | earlyRet _ => simp
              | outOfFuel => simp
              | faultDivByZero => exact False.elim (hfr hEvR)
          | ifExpr cond th el =>
              simp only [checkExpr, CheckRes.seq_ok_iff] at hchk
              rcases hchk with ⟨hc, ht, he⟩
              simp only [evalExpr]
              have hfc := ih n (Nat.lt_succ_self n) upd renv cx cond hc hdbz hsat
              have hdbzN : ∀ t, (narrowDivCtx cx cond t).dbzHandled = false := fun t => narrowDivCtx_dbzHandled cx cond t hdbz
              cases hEvC : evalExpr n upd renv cond with
              | val vc =>
                  cases vc with
                  | vBool b =>
                      cases b with
                      | true =>
                          have hsatT := narrowDivCtx_sound n upd renv cx cond true hsat hEvC
                          exact ih n (Nat.lt_succ_self n) upd renv (narrowDivCtx cx cond true) th ht (hdbzN true) hsatT
                      | false =>
                          have hsatF := narrowDivCtx_sound n upd renv cx cond false hsat hEvC
                          exact ih n (Nat.lt_succ_self n) upd renv (narrowDivCtx cx cond false) el he (hdbzN false) hsatF
                  | _ => simp
              | earlyRet _ => simp
              | outOfFuel => simp
              | faultDivByZero => exact False.elim (hfc hEvC)
          | earlyRetIf cond thenRet retVal cont =>
              simp only [checkExpr, CheckRes.seq_ok_iff] at hchk
              rcases hchk with ⟨hc, hr, hct⟩
              simp only [evalExpr]
              have hfc := ih n (Nat.lt_succ_self n) upd renv cx cond hc hdbz hsat
              have hdbzN : ∀ t, (narrowDivCtx cx cond t).dbzHandled = false := fun t => narrowDivCtx_dbzHandled cx cond t hdbz
              cases hEvC : evalExpr n upd renv cond with
              | val vc =>
                  cases vc with
                  | vBool b =>
                      dsimp only
                      by_cases hbeq : (b == thenRet) = true
                      · simp only [hbeq, ↓reduceIte]
                        have hbEq : b = thenRet := by cases b <;> cases thenRet <;> simp_all
                        subst hbEq
                        have hsatR := narrowDivCtx_sound n upd renv cx cond b hsat hEvC
                        have hfr := ih n (Nat.lt_succ_self n) upd renv (narrowDivCtx cx cond b) retVal hr (hdbzN b) hsatR
                        cases hEvR : evalExpr n upd renv retVal with
                        | val _ => simp
                        | earlyRet _ => simp
                        | outOfFuel => simp
                        | faultDivByZero => exact False.elim (hfr hEvR)
                      · simp only [hbeq]
                        have hbEq : b = !thenRet := by cases b <;> cases thenRet <;> simp_all
                        subst hbEq
                        have hsatK := narrowDivCtx_sound n upd renv cx cond (!thenRet) hsat hEvC
                        exact ih n (Nat.lt_succ_self n) upd renv (narrowDivCtx cx cond (!thenRet)) cont hct (hdbzN (!thenRet)) hsatK
                  | _ => simp
              | earlyRet _ => simp
              | outOfFuel => simp
              | faultDivByZero => exact False.elim (hfc hEvC)
          | letBind v annotRange rhs body =>
              simp only [checkExpr, CheckRes.seq_ok_iff] at hchk
              rcases hchk with ⟨hr, hb⟩
              simp only [evalExpr]
              have hfr := ih n (Nat.lt_succ_self n) upd renv cx rhs hr hdbz hsat
              cases hEvR : evalExpr n upd renv rhs with
              | val rv =>
                  dsimp only
                  by_cases hfits : fitsAnnotRange annotRange rv = true
                  · simp only [hfits, ↓reduceIte]
                    have hsatB := envSat_bindVarCtx (v := v) (upd.fldAt n v) hsat hEvR hfits
                    have hdbzB : (bindVarCtx cx v annotRange rhs).dbzHandled = false := by
                      dsimp only [bindVarCtx]
                      have h2dbz : (if exprIsF64 cx rhs = true then
                          ((cx.clearVar v).setRange v (bindNewRange annotRange (evalStaticInterval cx rhs))).addF64 v
                        else (cx.clearVar v).setRange v (bindNewRange annotRange (evalStaticInterval cx rhs))).dbzHandled = false := by
                        split <;> exact hdbz
                      cases exprPathKey rhs with
                      | none => exact h2dbz
                      | some pk =>
                          dsimp only
                          split
                          · exact h2dbz
                          · split
                            · exact h2dbz
                            · exact h2dbz
                    exact ih n (Nat.lt_succ_self n) upd (renv.rebindVar v rv (upd.fldAt n v))
                      (bindVarCtx cx v annotRange rhs) body hb hdbzB hsatB
                  · simp only [hfits]
                    intro h; cases h
              | earlyRet _ => simp
              | outOfFuel => simp
              | faultDivByZero => exact False.elim (hfr hEvR)
          | multiBind vs rhs body =>
              simp only [checkExpr, CheckRes.seq_ok_iff] at hchk
              rcases hchk with ⟨hr, hb⟩
              simp only [evalExpr]
              have hfr := ih n (Nat.lt_succ_self n) upd renv cx rhs hr hdbz hsat
              cases hEvR : evalExpr n upd renv rhs with
              | val _ =>
                  have hsatB := envSat_clearVars_applyUpdates hsat (upd.valAt n) (upd.fldAt n) vs
                  have hdbzB : (cx.clearVars vs).dbzHandled = false := clearVars_dbzHandled cx vs hdbz
                  exact ih n (Nat.lt_succ_self n) upd
                    (applyVarUpdates renv (upd.valAt n) (upd.fldAt n) vs)
                    (cx.clearVars vs) body hb hdbzB hsatB
              | earlyRet _ => simp
              | outOfFuel => simp
              | faultDivByZero => exact False.elim (hfr hEvR)
          | elseHandle body pats fallback =>
              simp only [checkExpr, CheckRes.seq_ok_iff] at hchk
              rcases hchk with ⟨hb, hf⟩
              simp only [evalExpr]
              cases hcov : patsCoverDbz pats with
              | true =>
                  have hff := ih n (Nat.lt_succ_self n) upd renv cx fallback hf hdbz hsat
                  cases evalExpr n upd renv body with
                  | faultDivByZero =>
                      simp only [↓reduceIte]
                      exact hff
                  | val _ => simp
                  | earlyRet _ => simp
                  | outOfFuel => simp
              | false =>
                  have hdbzB : (cx.withDbzHandled (cx.dbzHandled || false)).dbzHandled = false := by
                    simp [DivCtx.withDbzHandled, hdbz]
                  rw [hcov] at hb
                  have hsatB := envSat_withDbzHandled hsat (cx.dbzHandled || false)
                  have hfb := ih n (Nat.lt_succ_self n) upd renv
                    (cx.withDbzHandled (cx.dbzHandled || false)) body hb hdbzB hsatB
                  cases hEvB : evalExpr n upd renv body with
                  | faultDivByZero => exact False.elim (hfb hEvB)
                  | val _ => simp
                  | earlyRet _ => simp
                  | outOfFuel => simp
          | matchExpr scrut pats armBody =>
              simp only [checkExpr, CheckRes.seq_ok_iff] at hchk
              rcases hchk with ⟨hs, ha⟩
              simp only [evalExpr]
              have hfa := ih n (Nat.lt_succ_self n) upd renv cx armBody ha hdbz hsat
              cases hcov : patsCoverDbz pats with
              | true =>
                  cases evalExpr n upd renv scrut with
                  | faultDivByZero =>
                      simp only [↓reduceIte]
                      exact hfa
                  | val _ => exact hfa
                  | earlyRet _ => simp
                  | outOfFuel => simp
              | false =>
                  have hdbzS : (cx.withDbzHandled (cx.dbzHandled || false)).dbzHandled = false := by
                    simp [DivCtx.withDbzHandled, hdbz]
                  rw [hcov] at hs
                  have hsatS := envSat_withDbzHandled hsat (cx.dbzHandled || false)
                  have hfs := ih n (Nat.lt_succ_self n) upd renv
                    (cx.withDbzHandled (cx.dbzHandled || false)) scrut hs hdbzS hsatS
                  cases hEvS : evalExpr n upd renv scrut with
                  | faultDivByZero => exact False.elim (hfs hEvS)
                  | val _ => exact hfa
                  | earlyRet _ => simp
                  | outOfFuel => simp
          | whileLoop mutVars guard body =>
              simp only [checkExpr, CheckRes.seq_ok_iff] at hchk
              rcases hchk with ⟨hg, hb⟩
              simp only [evalExpr]
              have hdbzL : (cx.clearVars mutVars).dbzHandled = false := clearVars_dbzHandled cx mutVars hdbz
              have hsatL : EnvSat renv (cx.clearVars mutVars) :=
                envSat_clearVars_same hsat mutVars
              have hfg := ih n (Nat.lt_succ_self n) upd renv (cx.clearVars mutVars) guard hg hdbzL hsatL
              cases hEvG : evalExpr n upd renv guard with
              | val vg =>
                  cases vg with
                  | vBool bg =>
                      cases bg with
                      | false => simp
                      | true =>
                          have hsatB := narrowDivCtx_sound n upd renv (cx.clearVars mutVars) guard true hsatL hEvG
                          have hdbzB : (narrowDivCtx (cx.clearVars mutVars) guard true).dbzHandled = false := narrowDivCtx_dbzHandled (cx.clearVars mutVars) guard true hdbzL
                          have hfb := ih n (Nat.lt_succ_self n) upd renv
                            (narrowDivCtx (cx.clearVars mutVars) guard true) body hb hdbzB hsatB
                          cases hEvB : evalExpr n upd renv body with
                          | val _ =>
                              have hsatNext : EnvSat
                                  (applyVarUpdates renv (upd.valAt n) (upd.fldAt n) mutVars)
                                  (cx.clearVars mutVars) :=
                                envSat_clearVars_applyUpdates_self hsatL (upd.valAt n) (upd.fldAt n) mutVars (fun _ hm => hm)
                              have hchkNext : checkExpr (cx.clearVars mutVars) (.whileLoop mutVars guard body) = .ok := by
                                simp only [checkExpr, CheckRes.seq_ok_iff]
                                have hidem : (cx.clearVars mutVars).clearVars mutVars = cx.clearVars mutVars := clearVars_idem_sub cx mutVars mutVars (fun _ hm => hm)
                                rw [hidem]
                                exact ⟨hg, hb⟩
                              exact ih n (Nat.lt_succ_self n) upd
                                (applyVarUpdates renv (upd.valAt n) (upd.fldAt n) mutVars)
                                (cx.clearVars mutVars) (.whileLoop mutVars guard body) hchkNext hdbzL hsatNext
                          | earlyRet _ => simp
                          | outOfFuel => simp
                          | faultDivByZero => exact False.elim (hfb hEvB)
                  | _ => simp
              | earlyRet _ => simp
              | outOfFuel => simp
              | faultDivByZero => exact False.elim (hfg hEvG)
          | forRange v lo hi body =>
              simp only [checkExpr, CheckRes.seq_ok_iff] at hchk
              rcases hchk with ⟨hlo, hhi, hbody⟩
              simp only [evalExpr]
              have hfl := ih n (Nat.lt_succ_self n) upd renv cx lo hlo hdbz hsat
              have hfh := ih n (Nat.lt_succ_self n) upd renv cx hi hhi hdbz hsat
              cases hEvL : evalExpr n upd renv lo with
              | val vl =>
                  cases vl with
                  | vInt a =>
                      cases hEvH : evalExpr n upd renv hi with
                      | val vh =>
                          cases vh with
                          | vInt b =>
                              dsimp only
                              by_cases hab : a < b
                              · simp only [hab, ↓reduceIte]
                                have hsatA : EnvSat (renv.setVar v (.vInt a))
                                    ((cx.clearVar v).setRange v (forRangeVarInterval cx lo hi)) :=
                                  envSat_setRange_forRange hsat v a (forRangeVarInterval cx lo hi)
                                    (fun r hr => forRangeVarInterval_sound hsat hEvL hEvH (Int.le_refl a) hab hr)
                                have hdbzB : ((cx.clearVar v).setRange v (forRangeVarInterval cx lo hi)).dbzHandled = false := hdbz
                                have hfb := ih n (Nat.lt_succ_self n) upd (renv.setVar v (.vInt a))
                                  ((cx.clearVar v).setRange v (forRangeVarInterval cx lo hi)) body hbody hdbzB hsatA
                                cases hEvB : evalExpr n upd (renv.setVar v (.vInt a)) body with
                                | val _ =>
                                    exact forRange_check_sound_loop
                                      (fun f' u' r' c' e' hlt hc' hd' hs' => ih f' hlt u' r' c' e' hc' hd' hs')
                                      hdbz hsat hbody n (a + 1) b (Nat.lt_succ_self n)
                                      (fun i hi1 hi2 r hr => forRangeVarInterval_sound hsat hEvL hEvH (by omega) hi2 hr)
                                | earlyRet _ => intro h; cases h
                                | outOfFuel => intro h; cases h
                                | faultDivByZero => exact False.elim (hfb hEvB)
                              · simp only [hab, ↓reduceIte]
                                intro h; cases h
                          | _ => simp
                      | earlyRet _ => simp
                      | outOfFuel => simp
                      | faultDivByZero => exact False.elim (hfh hEvH)
                  | _ => simp
              | earlyRet _ => simp
              | outOfFuel => simp
              | faultDivByZero => exact False.elim (hfl hEvL)

/-- LAMBDA CLOSURE INVOCATION SOUNDNESS (`CLAUDE_AUDIT S54`):
    Even if a lambda was defined inside an `else #divByZero` handler (`cx.dbzHandled = true`),
    because `enterLambda` resets `dbzHandled := false` and clears all shadowed `params`,
    calling the lambda LATER with ANY arguments `args` and ANY fields `flds` (even `0` or `-1`!)
    NEVER triggers an unhandled `#divByZero` fault! -/
theorem lambda_call_sound {cx : DivCtx} {params : List VarId} {body : Expr}
    (hchk : checkExpr cx (.lambda params body) = .ok)
    {renv : RuntimeEnv} (hsat : EnvSat renv cx)
    (args : VarId → Val) (flds : VarId → FieldId → Val)
    (fuel : Nat) (upd : UpdateOracle) :
    evalExpr fuel upd (applyVarUpdates renv args flds params) body ≠ .faultDivByZero := by
  simp only [checkExpr, DivCtx.enterLambda] at hchk
  have hsat0 : EnvSat renv (cx.withDbzHandled false) := envSat_withDbzHandled hsat false
  have hsatCall : EnvSat (applyVarUpdates renv args flds params)
      ((cx.withDbzHandled false).clearVars params) :=
    envSat_clearVars_applyUpdates hsat0 args flds params
  have hdbz : ((cx.withDbzHandled false).clearVars params).dbzHandled = false := clearVars_dbzHandled (cx.withDbzHandled false) params rfl
  exact checkExpr_sound_strong fuel upd (applyVarUpdates renv args flds params)
    ((cx.withDbzHandled false).clearVars params) body hchk hdbz hsatCall

/-! ============================================================================
    SECTION 9: COMPLETE WORKSPACE VERIFICATION (`#function`, `#method`, `#test`)
    ============================================================================ -/

/-- Parameter declaration specification for functions and methods. -/
structure ParamSpec where
  name : VarId
  range : Option IntRange
  isF64 : Bool := false
  deriving DecidableEq, Repr

/-- Top-level declaration kinds in a Zed workspace.
    Unlike a `#function`-only checker, S54 MUST check `#function`, `#method`,
    AND `#test` declarations fail-closed! -/
inductive Decl where
  | func (fid : FnId) (params : List ParamSpec) (retHandlesDbz : Bool) (body : Expr)
  | method (mid : MethodId) (selfVar : VarId)
      (selfFields : List (FieldId × IntRange))
      (params : List ParamSpec) (retHandlesDbz : Bool) (body : Expr)
  | testDecl (tid : TestId) (body : Expr)
  deriving DecidableEq, Repr

/-- Seeds a `DivCtx` with a list of parameter specifications. -/
def seedParams (cx : DivCtx) : List ParamSpec → DivCtx
  | [] => cx
  | p :: ps =>
      let cx1 := (cx.clearVar p.name).setRange p.name p.range
      let cx2 := if p.isF64 then cx1.addF64 p.name else cx1
      seedParams cx2 ps

/-- Seeds `self` struct field ranges into a `DivCtx` for a `#method` declaration. -/
def seedSelfFields (cx : DivCtx) (selfVar : VarId) : List (FieldId × IntRange) → DivCtx
  | [] => cx
  | (f, r) :: fs =>
      let cx1 := { cx with fieldRanges := fun u fld =>
        if u = selfVar && fld = f then some r else cx.fieldRanges u fld }
      seedSelfFields cx1 selfVar fs

/-- Checks ONE top-level declaration (`#function`, `#method`, or `#test`) fail-closed. -/
def checkDecl (baseCx : DivCtx) : Decl → CheckRes
  | .func _ params retHandlesDbz body =>
      if retHandlesDbz then .ok
      else checkExpr (seedParams (baseCx.withDbzHandled false) params) body
  | .method _ selfVar selfFields params retHandlesDbz body =>
      if retHandlesDbz then .ok
      else
        let cx0 := seedSelfFields (baseCx.withDbzHandled false) selfVar selfFields
        checkExpr (seedParams cx0 params) body
  | .testDecl _ body =>
      -- `#test` blocks NEVER carry `#divByZero` in their return type: always checked!
      checkExpr (baseCx.withDbzHandled false) body

/-- Checks EVERY declaration in a workspace fail-closed. -/
def checkWorkspace (baseCx : DivCtx) : List Decl → CheckRes
  | [] => .ok
  | d :: ds => (checkDecl baseCx d).seq (checkWorkspace baseCx ds)

theorem checkWorkspace_ok_iff (baseCx : DivCtx) (ws : List Decl) :
    checkWorkspace baseCx ws = .ok ↔ ∀ d ∈ ws, checkDecl baseCx d = .ok := by
  induction ws with
  | nil => simp [checkWorkspace]
  | cons d ds ih =>
      simp only [checkWorkspace, CheckRes.seq_ok_iff, List.mem_cons, forall_eq_or_imp, ih]

/-- Helper: `seedParams` preserves `dbzHandled = false`. -/
theorem seedParams_dbzHandled (cx : DivCtx) (ps : List ParamSpec)
    (hdbz : cx.dbzHandled = false) :
    (seedParams cx ps).dbzHandled = false := by
  induction ps generalizing cx with
  | nil => exact hdbz
  | cons p ps ih =>
      simp only [seedParams]
      apply ih
      cases p.isF64 <;> exact hdbz

/-- Helper: `seedSelfFields` preserves `dbzHandled = false`. -/
theorem seedSelfFields_dbzHandled (cx : DivCtx) (sv : VarId)
    (fs : List (FieldId × IntRange)) (hdbz : cx.dbzHandled = false) :
    (seedSelfFields cx sv fs).dbzHandled = false := by
  induction fs generalizing cx with
  | nil => exact hdbz
  | cons f fs ih =>
      simp only [seedSelfFields]
      exact ih _ hdbz

/-- Predicate: runtime environment satisfies a list of parameter specifications. -/
def ParamsSat (renv : RuntimeEnv) : List ParamSpec → Prop
  | [] => True
  | p :: ps =>
      (∀ r, p.range = some r → ∃ z, renv.vars p.name = .vInt z ∧ r.contains z = true) ∧
      (p.isF64 = true → ∃ bits, renv.vars p.name = .vF64 bits) ∧
      ParamsSat renv ps

/-- Predicate: runtime environment satisfies `self` field range specifications. -/
def SelfFieldsSat (renv : RuntimeEnv) (sv : VarId) : List (FieldId × IntRange) → Prop
  | [] => True
  | (f, r) :: fs =>
      (∃ z, renv.fields sv f = .vInt z ∧ r.contains z = true) ∧
      SelfFieldsSat renv sv fs

theorem envSat_seedParams {renv : RuntimeEnv} {cx : DivCtx} {ps : List ParamSpec}
    (hsat : EnvSat renv cx) (hps : ParamsSat renv ps) :
    EnvSat renv (seedParams cx ps) := by
  induction ps generalizing cx with
  | nil => exact hsat
  | cons p ps ih =>
      rcases hps with ⟨hrng, hf64, hrest⟩
      simp only [seedParams]
      have hc := envSat_clearVar_same hsat p.name
      have h1 : EnvSat renv ((cx.clearVar p.name).setRange p.name p.range) := {
        ranges_ok := by
          intro u ru hru
          simp only [DivCtx.setRange] at hru
          split at hru
          · rename_i heq; subst heq
            exact hrng ru hru
          · exact hc.ranges_ok u ru hru
        fieldRanges_ok := hc.fieldRanges_ok
        nonzero_ok := hc.nonzero_ok
        pos_ok := hc.pos_ok
        f64_ok := hc.f64_ok
        fnRet_ok := hc.fnRet_ok
        methodRet_ok := hc.methodRet_ok
      }
      have h2 : EnvSat renv
          (if p.isF64 = true then ((cx.clearVar p.name).setRange p.name p.range).addF64 p.name
           else (cx.clearVar p.name).setRange p.name p.range) := by
        split
        · rename_i hpf
          rcases hf64 hpf with ⟨bits, hvb⟩
          exact envSat_addF64 h1 hvb
        · exact h1
      exact ih h2 hrest

theorem envSat_seedSelfFields {renv : RuntimeEnv} {cx : DivCtx} {sv : VarId}
    {fs : List (FieldId × IntRange)}
    (hsat : EnvSat renv cx) (hfs : SelfFieldsSat renv sv fs) :
    EnvSat renv (seedSelfFields cx sv fs) := by
  induction fs generalizing cx with
  | nil => exact hsat
  | cons fr fs ih =>
      rcases fr with ⟨f, r⟩
      rcases hfs with ⟨hf, hrest⟩
      simp only [seedSelfFields]
      have h1 : EnvSat renv { cx with fieldRanges := fun u fld =>
          if u = sv && fld = f then some r else cx.fieldRanges u fld } := {
        ranges_ok := hsat.ranges_ok
        fieldRanges_ok := by
          intro u fld ru hru
          simp only at hru
          split at hru
          · rename_i hcond
            injection hru with hru'; subst hru'
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            rcases hcond with ⟨rfl, rfl⟩
            exact hf
          · exact hsat.fieldRanges_ok u fld ru hru
        nonzero_ok := hsat.nonzero_ok
        pos_ok := hsat.pos_ok
        f64_ok := hsat.f64_ok
        fnRet_ok := hsat.fnRet_ok
        methodRet_ok := hsat.methodRet_ok
      }
      exact ih h1 hrest

/-- End-to-end workspace soundness for `#function` declarations. -/
theorem checkWorkspace_func_sound {baseCx : DivCtx} {ws : List Decl}
    (hws : checkWorkspace baseCx ws = .ok)
    {fid : FnId} {params : List ParamSpec} {body : Expr}
    (hmem : Decl.func fid params false body ∈ ws)
    {renv : RuntimeEnv} (hsat : EnvSat renv baseCx) (hps : ParamsSat renv params)
    (fuel : Nat) (upd : UpdateOracle) :
    evalExpr fuel upd renv body ≠ .faultDivByZero := by
  have hd := (checkWorkspace_ok_iff baseCx ws).1 hws _ hmem
  simp only [checkDecl, Bool.false_eq_true, ↓reduceIte] at hd
  have hsat0 := envSat_seedParams (envSat_withDbzHandled hsat false) hps
  have hdbz := seedParams_dbzHandled (baseCx.withDbzHandled false) params rfl
  exact checkExpr_sound_strong fuel upd renv _ body hd hdbz hsat0

/-- End-to-end workspace soundness for `#method` declarations. -/
theorem checkWorkspace_method_sound {baseCx : DivCtx} {ws : List Decl}
    (hws : checkWorkspace baseCx ws = .ok)
    {mid : MethodId} {sv : VarId} {sfs : List (FieldId × IntRange)}
    {params : List ParamSpec} {body : Expr}
    (hmem : Decl.method mid sv sfs params false body ∈ ws)
    {renv : RuntimeEnv} (hsat : EnvSat renv baseCx)
    (hsfs : SelfFieldsSat renv sv sfs) (hps : ParamsSat renv params)
    (fuel : Nat) (upd : UpdateOracle) :
    evalExpr fuel upd renv body ≠ .faultDivByZero := by
  have hd := (checkWorkspace_ok_iff baseCx ws).1 hws _ hmem
  simp only [checkDecl, Bool.false_eq_true, ↓reduceIte] at hd
  have hsat1 := envSat_seedSelfFields (envSat_withDbzHandled hsat false) hsfs
  have hsat2 := envSat_seedParams hsat1 hps
  have hdbz1 := seedSelfFields_dbzHandled (baseCx.withDbzHandled false) sv sfs rfl
  have hdbz2 := seedParams_dbzHandled _ params hdbz1
  exact checkExpr_sound_strong fuel upd renv _ body hd hdbz2 hsat2

/-- End-to-end workspace soundness for `#test` declarations. -/
theorem checkWorkspace_test_sound {baseCx : DivCtx} {ws : List Decl}
    (hws : checkWorkspace baseCx ws = .ok)
    {tid : TestId} {body : Expr}
    (hmem : Decl.testDecl tid body ∈ ws)
    {renv : RuntimeEnv} (hsat : EnvSat renv baseCx)
    (fuel : Nat) (upd : UpdateOracle) :
    evalExpr fuel upd renv body ≠ .faultDivByZero := by
  have hd := (checkWorkspace_ok_iff baseCx ws).1 hws _ hmem
  simp only [checkDecl] at hd
  exact checkExpr_sound_strong fuel upd renv (baseCx.withDbzHandled false) body
    hd rfl (envSat_withDbzHandled hsat false)

/-! ============================================================================
    SECTION 10: FAIL-CLOSED DOMINANCE & BUGGY VARIANT MODELS
    ============================================================================ -/

/-- Returns `true` iff `e` references any variable in `uncon`, modeling
    `expr_uses_uncon` in the buggy fail-open `s5_div_check.zed` (lines 110–132). -/
def exprUsesUncon (uncon : List VarId) : Expr → Bool
  | .var v => uncon.contains v
  | .neg e => exprUsesUncon uncon e
  | .add l r => exprUsesUncon uncon l || exprUsesUncon uncon r
  | .sub l r => exprUsesUncon uncon l || exprUsesUncon uncon r
  | .ifExpr _ th el => exprUsesUncon uncon th || exprUsesUncon uncon el
  | .elseHandle body _ _ => exprUsesUncon uncon body
  | _ => false

/-- BUGGY VARIANT 1 — Fail-open checker (exact model of `s5_div_check.zed`
    lines 202–223 with `else { #ok }`). Rejects ONLY when an interval is known
    to contain a bad value OR `exprUsesUncon` is true; otherwise falls through
    to `.ok`! -/
def checkDivRhsFailOpen (cx : DivCtx) (uncon : List VarId) (op : DivOp)
    (lhs rhs : Expr) : CheckRes :=
  if cx.dbzHandled || (op == .ratDiv && (exprIsF64 cx lhs || exprIsF64 cx rhs)) then
    .ok
  else if divisorProven cx op rhs then
    .ok
  else
    let ivBad :=
      match evalStaticInterval cx rhs with
      | some r =>
          if op == .intMod then !r.isStrictlyPos else !r.excludesZero
      | none => false
    if ivBad || exprUsesUncon uncon rhs then
      .err .unhandledDivByZero
    else
      .ok  -- <--- BUG: FAIL-OPEN FALLBACK!

/-- STRICT DOMINANCE THEOREM:
    Every division accepted by `checkDivRhsFailClosed` is also accepted by
    `checkDivRhsFailOpen` (no false rejections of proven divisors), while the
    converse is FALSE (see CE1, CE2 below). -/
theorem failClosed_implies_failOpen (cx : DivCtx) (uncon : List VarId)
    (op : DivOp) (lhs rhs : Expr)
    (hfc : checkDivRhsFailClosed cx op lhs rhs = .ok) :
    checkDivRhsFailOpen cx uncon op lhs rhs = .ok := by
  unfold checkDivRhsFailClosed at hfc
  unfold checkDivRhsFailOpen
  split at hfc
  · rename_i h1; simp [h1]
  · rename_i h1
    simp only [h1]
    split at hfc
    · rename_i h2; simp [h2]
    · cases hfc

/-- BUGGY VARIANT 2 — Using `excludesZero`/`nonzero` instead of `isStrictlyPos`/`pos`
    for `mod` (conflating `div` and `mod` preconditions). -/
def checkDivRhsBuggyMod (cx : DivCtx) (op : DivOp) (lhs rhs : Expr) : CheckRes :=
  if cx.dbzHandled || (op == .ratDiv && (exprIsF64 cx lhs || exprIsF64 cx rhs)) then
    .ok
  else if divisorProven cx .intDiv rhs then  -- <--- BUG: uses `.intDiv` rule for `.intMod`!
    .ok
  else
    .err .unhandledDivByZero

/-- BUGGY VARIANT 3 — Leaky lambda `dbzHandled` (fails to reset `dbzHandled := false`
    when entering a lambda body). -/
def checkExprBuggyLambdaDbz (cx : DivCtx) : Expr → CheckRes
  | .lambda params body => checkExpr (cx.clearVars params) body  -- <--- BUG: keeps `cx.dbzHandled`!
  | .elseHandle body pats fallback =>
      let cov := patsCoverDbz pats
      (checkExprBuggyLambdaDbz (cx.withDbzHandled (cx.dbzHandled || cov)) body).seq
        (checkExprBuggyLambdaDbz cx fallback)
  | e => checkExpr cx e

/-- BUGGY VARIANT 4 — Lambda parameter shadowing fails to clear shadowed param `v`. -/
def checkExprBuggyLambdaShadow (cx : DivCtx) : Expr → CheckRes
  | .lambda _ body => checkExpr (cx.withDbzHandled false) body  -- <--- BUG: does NOT clear `params`!
  | e => checkExpr cx e

/-- BUGGY VARIANT 5 — Loop checker fails to invalidate loop-mutated variables. -/
def checkExprBuggyLoopNoClear (cx : DivCtx) : Expr → CheckRes
  | .whileLoop _ guard body =>
      -- <--- BUG: does NOT call `cx.clearVars mutVars`!
      (checkExpr cx guard).seq (checkExpr (narrowDivCtx cx guard true) body)
  | e => checkExpr cx e

/-- BUGGY VARIANT 6 — Workspace checker inspects ONLY `#function` decls,
    skipping `#method` and `#test` (matching `s5_div_check.zed` lines 488–494). -/
def checkWorkspaceFuncsOnly (baseCx : DivCtx) : List Decl → CheckRes
  | [] => .ok
  | .func fid ps rh body :: ds =>
      (checkDecl baseCx (.func fid ps rh body)).seq (checkWorkspaceFuncsOnly baseCx ds)
  | .method _ _ _ _ _ _ :: ds => checkWorkspaceFuncsOnly baseCx ds  -- <--- BUG: skipped!
  | .testDecl _ _ :: ds => checkWorkspaceFuncsOnly baseCx ds        -- <--- BUG: skipped!

/-! ============================================================================
    SECTION 11: CONCRETE COUNTEREXAMPLE REFUTATIONS (CE1–CE9) & POSITIVE SUITE
    ============================================================================ -/

/-- Default zero-returning runtime environment and update oracle for counterexamples. -/
def zeroEnv : RuntimeEnv :=
  { vars := fun _ => .vInt 0
    fields := fun _ _ => .vInt 0
    fnOracle := fun _ => 0
    methodOracle := fun _ => 0
    arrOracle := fun _ _ => 0 }

def zeroOracle : UpdateOracle :=
  { valAt := fun _ _ => .vInt 0
    fldAt := fun _ _ _ => .vInt 0 }

/-- CE1 (Fail-Open Function Call): `10 div f(1)` where `f` has no return range.
    - Buggy fail-open checker ACCEPTS it (`.ok`) because `f(1)` is not in `uncon` and has no interval.
    - Runtime evaluation TRAPS with `.faultDivByZero` when `f` returns `0`.
    - Inverted fail-closed checker REJECTS it with `.err .unhandledDivByZero`! -/
theorem ce1_failOpen_accepts_unbounded_call_and_traps :
    let e := Expr.divOp .intDiv (.litInt 10) (.callFn 0 (.litInt 1))
    checkDivRhsFailOpen DivCtx.empty [0] .intDiv (.litInt 10) (.callFn 0 (.litInt 1)) = .ok ∧
    evalExpr 5 zeroOracle zeroEnv e = .faultDivByZero ∧
    checkExpr DivCtx.empty e = .err .unhandledDivByZero := by
  decide

/-- CE2 (Fail-Open Struct Field & Array Index): `10 div s.d` and `10 div arr[0]`.
    - Buggy fail-open checker ACCEPTS both (`.ok`)!
    - Both TRAP with `.faultDivByZero` at runtime!
    - Inverted fail-closed checker REJECTS both! -/
theorem ce2_failOpen_accepts_field_and_index_and_traps :
    let eField := Expr.divOp .intDiv (.litInt 10) (.field 1 2)
    let eIdx   := Expr.divOp .intDiv (.litInt 10) (.index 1 (.litInt 0))
    checkDivRhsFailOpen DivCtx.empty [0] .intDiv (.litInt 10) (.field 1 2) = .ok ∧
    checkDivRhsFailOpen DivCtx.empty [0] .intDiv (.litInt 10) (.index 1 (.litInt 0)) = .ok ∧
    evalExpr 5 zeroOracle zeroEnv eField = .faultDivByZero ∧
    evalExpr 5 zeroOracle zeroEnv eIdx = .faultDivByZero ∧
    checkExpr DivCtx.empty eField = .err .unhandledDivByZero ∧
    checkExpr DivCtx.empty eIdx = .err .unhandledDivByZero := by
  decide

/-- CE3 (`mod` with Negative / `nonZero` Divisor): `10 mod (-2)` and `if d != 0 { 10 mod d }`.
    - Buggy `mod` checker (using `nonZero` rule) ACCEPTS `10 mod (-2)`.
    - Runtime evaluation TRAPS with `.faultDivByZero` because `-2 ≤ 0`!
    - Inverted fail-closed checker REJECTS both `10 mod (-2)` and `if d != 0 { 10 mod d }`! -/
theorem ce3_buggyMod_accepts_negative_and_traps :
    let eNeg := Expr.divOp .intMod (.litInt 10) (.litInt (-2))
    let eGuard := Expr.ifExpr (.cmp .ne (.var 0) (.litInt 0))
      (.divOp .intMod (.litInt 10) (.var 0)) (.litInt 0)
    checkDivRhsBuggyMod DivCtx.empty .intMod (.litInt 10) (.litInt (-2)) = .ok ∧
    evalExpr 5 zeroOracle zeroEnv eNeg = .faultDivByZero ∧
    checkExpr DivCtx.empty eNeg = .err .unhandledDivByZero ∧
    checkExpr DivCtx.empty eGuard = .err .unhandledDivByZero := by
  decide

/-- CE4 (Lambda `dbzHandled` Leak): `(fn(x) -> 10 div x) else #divByZero -> 0`.
    - Buggy checker that inherits `dbzHandled = true` into lambdas ACCEPTS it.
    - Invoking the returned lambda with `x = 0` TRAPS with `.faultDivByZero`!
    - Inverted fail-closed checker resets `dbzHandled := false` and REJECTS it! -/
theorem ce4_leakyLambdaDbz_accepts_and_traps :
    let lamBody := Expr.divOp .intDiv (.litInt 10) (.var 0)
    let e := Expr.elseHandle (.lambda [0] lamBody) [.atom .divByZero] (.litInt 0)
    checkExprBuggyLambdaDbz DivCtx.empty e = .ok ∧
    evalExpr 5 zeroOracle zeroEnv lamBody = .faultDivByZero ∧
    checkExpr DivCtx.empty e = .err .unhandledDivByZero := by
  decide

/-- CE5 (Lambda Parameter Shadowing): outer `d = 5` (proven `> 0`), inner `fn(d) -> 10 div d`.
    - Buggy checker that skips clearing lambda params ACCEPTS it.
    - Calling the lambda with `d = 0` TRAPS with `.faultDivByZero`!
    - Inverted fail-closed checker clears shadowed param `d` and REJECTS it! -/
theorem ce5_lambdaShadow_accepts_and_traps :
    let cxOuter := DivCtx.empty.addPos (.var 0)
    let lamBody := Expr.divOp .intDiv (.litInt 10) (.var 0)
    let e := Expr.lambda [0] lamBody
    checkExprBuggyLambdaShadow cxOuter e = .ok ∧
    evalExpr 5 zeroOracle zeroEnv lamBody = .faultDivByZero ∧
    checkExpr cxOuter e = .err .unhandledDivByZero := by
  decide

/-- CE6 (Loop-Mutated Variable Stale Fact): outer `d = 5` (proven `> 0`), loop mutates `d`
    with `while true { 10 div d }` where `d` becomes `0` on iteration 2.
    - Buggy loop checker that doesn't invalidate `mutVars = [0]` ACCEPTS it.
    - Runtime evaluation with `zeroOracle` TRAPS on iteration 2 with `.faultDivByZero`!
    - Inverted fail-closed checker invalidates `d` and REJECTS it! -/
theorem ce6_loopNoClear_accepts_and_traps :
    let cxOuter := DivCtx.empty.addPos (.var 0)
    let renvInit := zeroEnv.setVar 0 (.vInt 5)
    let e := Expr.whileLoop [0] (.litBool true) (.divOp .intDiv (.litInt 10) (.var 0))
    checkExprBuggyLoopNoClear cxOuter e = .ok ∧
    evalExpr 6 zeroOracle renvInit e = .faultDivByZero ∧
    checkExpr cxOuter e = .err .unhandledDivByZero := by
  decide

/-- CE7 (Skipped `#method` and `#test` Top-Level Decls):
    - Buggy `#function`-only workspace checker ACCEPTS a workspace with unchecked
      `10 div d` inside a `#method` or `#test`.
    - Both TRAP with `.faultDivByZero` at runtime!
    - Complete `checkWorkspace` REJECTS both! -/
theorem ce7_funcsOnly_skips_method_and_test_and_traps :
    let badBody := Expr.divOp .intDiv (.litInt 10) (.var 0)
    let wsMethod := [Decl.method 0 99 [] [{ name := 0, range := none }] false badBody]
    let wsTest   := [Decl.testDecl 0 badBody]
    checkWorkspaceFuncsOnly DivCtx.empty wsMethod = .ok ∧
    checkWorkspaceFuncsOnly DivCtx.empty wsTest = .ok ∧
    evalExpr 5 zeroOracle zeroEnv badBody = .faultDivByZero ∧
    checkWorkspace DivCtx.empty wsMethod = .err .unhandledDivByZero ∧
    checkWorkspace DivCtx.empty wsTest = .err .unhandledDivByZero := by
  decide

/-- CE8 (Unrelated `else` Handler): `(10 div d) else #notFound -> 0`.
    - `#notFound` does NOT cover `#divByZero`.
    - Runtime evaluation TRAPS with `.faultDivByZero`!
    - Inverted fail-closed checker REJECTS it! -/
theorem ce8_unrelated_else_handler_rejected_and_traps :
    let e := Expr.elseHandle (.divOp .intDiv (.litInt 10) (.var 0)) [.atom .notFound] (.litInt 0)
    patsCoverDbz [.atom .notFound] = false ∧
    evalExpr 5 zeroOracle zeroEnv e = .faultDivByZero ∧
    checkExpr DivCtx.empty e = .err .unhandledDivByZero := by
  decide

/-- CE9 (Zero-Straddling Interval & `for i in 0..10`):
    - `d : int[-5..=5]` and `for i in 0..10 { 10 div i }` both include `0`.
    - Inverted fail-closed checker REJECTS both! -/
theorem ce9_zero_straddling_and_for_from_zero_rejected :
    let cxStraddle := DivCtx.empty.setRange 0 (some (IntRange.closed (-5) 5))
    let eStraddle := Expr.divOp .intDiv (.litInt 10) (.var 0)
    let eForZero  := Expr.forRange 0 (.litInt 0) (.litInt 10) (.divOp .intDiv (.litInt 10) (.var 0))
    checkExpr cxStraddle eStraddle = .err .unhandledDivByZero ∧
    checkExpr DivCtx.empty eForZero = .err .unhandledDivByZero ∧
    evalExpr 10 zeroOracle zeroEnv eForZero = .faultDivByZero := by
  decide

/-! ### Positive Witness Suite (Valid Idioms Accepted & Proven Safe) -/

/-- PW1: Constants (`10 div 2`, `10 div (-3)`, `10 mod 5`) are accepted fail-closed. -/
theorem pw1_constants_accepted :
    checkExpr DivCtx.empty (.divOp .intDiv (.litInt 10) (.litInt 2)) = .ok ∧
    checkExpr DivCtx.empty (.divOp .intDiv (.litInt 10) (.litInt (-3))) = .ok ∧
    checkExpr DivCtx.empty (.divOp .intMod (.litInt 10) (.litInt 5)) = .ok := by
  decide

/-- PW2: Bounded ranges (`int[1..]` for `div`/`mod`, `int[..=-1]` for `div`) are accepted. -/
theorem pw2_bounded_ranges_accepted :
    let cxPos := DivCtx.empty.setRange 0 (some (IntRange.geLower 1))
    let cxNeg := DivCtx.empty.setRange 0 (some (IntRange.leUpper (-1)))
    checkExpr cxPos (.divOp .intDiv (.litInt 10) (.var 0)) = .ok ∧
    checkExpr cxPos (.divOp .intMod (.litInt 10) (.var 0)) = .ok ∧
    checkExpr cxNeg (.divOp .intDiv (.litInt 10) (.var 0)) = .ok ∧
    checkExpr cxNeg (.divOp .intMod (.litInt 10) (.var 0)) = .err .unhandledDivByZero := by
  decide

/-- PW3: Dominating guards (`if d != 0`, `if 0 < d`, early-return `if d <= 0 { return 0 }; 10 mod d`,
    and short-circuit `d != 0 && (10 div d > 0)`, `d == 0 || (10 div d > 0)`) are accepted. -/
theorem pw3_dominating_guards_accepted :
    let eIfNe := Expr.ifExpr (.cmp .ne (.var 0) (.litInt 0))
      (.divOp .intDiv (.litInt 10) (.var 0)) (.litInt 0)
    let eIfSwap := Expr.ifExpr (.cmp .lt (.litInt 0) (.var 0))
      (.divOp .intMod (.litInt 10) (.var 0)) (.litInt 0)
    let eEarlyRet := Expr.earlyRetIf (.cmp .le (.var 0) (.litInt 0)) true (.litInt 0)
      (.divOp .intMod (.litInt 10) (.var 0))
    let eAnd := Expr.and (.cmp .ne (.var 0) (.litInt 0))
      (.cmp .gt (.divOp .intDiv (.litInt 10) (.var 0)) (.litInt 0))
    let eOr := Expr.or (.cmp .eq (.var 0) (.litInt 0))
      (.cmp .gt (.divOp .intDiv (.litInt 10) (.var 0)) (.litInt 0))
    checkExpr DivCtx.empty eIfNe = .ok ∧
    checkExpr DivCtx.empty eIfSwap = .ok ∧
    checkExpr DivCtx.empty eEarlyRet = .ok ∧
    checkExpr DivCtx.empty eAnd = .ok ∧
    checkExpr DivCtx.empty eOr = .ok := by
  decide

/-- PW4: Loops (`while d > 0 { 10 mod d }` even when `d` is mutated, and
    `for i in 1..10 { 10 mod i }`) are accepted. -/
theorem pw4_loops_accepted :
    let eWhile := Expr.whileLoop [0] (.cmp .gt (.var 0) (.litInt 0))
      (.divOp .intMod (.litInt 10) (.var 0))
    let eForPos := Expr.forRange 0 (.litInt 1) (.litInt 10)
      (.divOp .intMod (.litInt 10) (.var 0))
    checkExpr DivCtx.empty eWhile = .ok ∧
    checkExpr DivCtx.empty eForPos = .ok := by
  decide

/-- PW5: Methods (with bounded `self.stride : int[1..]`), `#test` (with dominating guard),
    and lambdas capturing outer proven `d > 0` (with non-shadowing param `x`) are accepted. -/
theorem pw5_method_test_lambda_accepted :
    let mDecl := Decl.method 0 99 [(1, IntRange.geLower 1)] [] false
      (.divOp .intMod (.litInt 10) (.field 99 1))
    let tDecl := Decl.testDecl 0
      (.ifExpr (.cmp .gt (.var 0) (.litInt 0)) (.divOp .intMod (.litInt 10) (.var 0)) (.litInt 0))
    let cxCap := DivCtx.empty.addPos (.var 0)
    let eLamCap := Expr.lambda [1] (.divOp .intMod (.var 1) (.var 0))
    checkWorkspace DivCtx.empty [mDecl, tDecl] = .ok ∧
    checkExpr cxCap eLamCap = .ok := by
  decide

/-- PW6: Explicit `#divByZero` handlers (`else #divByZero`, `else _`, `match` with `#or`)
    and `f64` `/` are accepted. -/
theorem pw6_handlers_and_f64_accepted :
    let eElse := Expr.elseHandle (.divOp .intDiv (.litInt 10) (.var 0)) [.atom .divByZero] (.litInt 0)
    let eOrPat := Expr.matchExpr (.divOp .intMod (.litInt 10) (.var 0))
      [.orPat (.atom .notFound) (.atom .divByZero)] (.litInt 0)
    let eF64 := Expr.divOp .ratDiv (.litFloat 10) (.var 0)
    checkExpr DivCtx.empty eElse = .ok ∧
    checkExpr DivCtx.empty eOrPat = .ok ∧
    checkExpr DivCtx.empty eF64 = .ok := by
  decide

end ZedVerify.Stage1S54FailClosedDivModSound
