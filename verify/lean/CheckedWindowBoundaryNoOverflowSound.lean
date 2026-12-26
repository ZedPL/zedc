/-
  Zero-Trust Lean 4.36 Proof: CODEX_AUDIT T12 — Overflow-Safe Sliding-Window
  Boundary Clamping Arithmetic Soundness
  Repository: ZedPL/zedc
  Module: verify/lean/CheckedWindowBoundaryNoOverflowSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formalization with ZERO `sorry`, ZERO `axiom`, ZERO `admit`,
  ZERO `unsafe`, ZERO `implemented_by`, ZERO `partial`, and ZERO `native_decide`.

  Contents:
    Part 1 — Signed 64-Bit Range Model, Wrapping Model, Checked & Saturating Arithmetic
    Part 2 — Overflow-Safe Sliding-Window Boundary Clamping (`[0, len]`) & Exactness
    Part 3 — Multi-Step Sliding-Window Advancement, Trajectory Soundness & Master Theorem
    Part 4 — Fail-Closed Negative-Control Refutation Theorems (`¬ ...`)
    Part 5 — Executable `rfl` / `decide` Witnesses
    Part 6 — Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
-/

namespace CheckedWindowBoundaryNoOverflowSound

/-! ## Part 1: Signed 64-Bit Integer Bounds, Wrapping Model & Checked/Saturating Arithmetic -/

/-- Minimum signed 64-bit two's-complement integer (`-2^63`). -/
abbrev INT64_MIN : Int := -9223372036854775808

/-- Maximum signed 64-bit two's-complement integer (`2^63 - 1`). -/
abbrev INT64_MAX : Int := 9223372036854775807

/-- Two's-complement 64-bit modulus (`2^64`). -/
abbrev TWO64 : Int := 18446744073709551616

/-- Membership in signed 64-bit two's-complement range `[INT64_MIN, INT64_MAX]`. -/
abbrev InI64 (x : Int) : Prop := INT64_MIN ≤ x ∧ x ≤ INT64_MAX

/-- Valid non-negative signed 64-bit buffer/slice length `[0, INT64_MAX]`. -/
abbrev ValidLen (len : Int) : Prop := 0 ≤ len ∧ len ≤ INT64_MAX

/-- Two's-complement 64-bit wrapping arithmetic (models unchecked machine `i64` wrap). -/
def wrapI64 (x : Int) : Int :=
  ((x - INT64_MIN) % TWO64) + INT64_MIN

/-- Clamping any mathematical integer to signed 64-bit bounds `[INT64_MIN, INT64_MAX]`. -/
def clampI64 (x : Int) : Int :=
  if x < INT64_MIN then INT64_MIN
  else if x > INT64_MAX then INT64_MAX
  else x

/-- Clamping an integer to `[lo, hi]`. -/
def clampToRange (x lo hi : Int) : Int :=
  if x < lo then lo
  else if x > hi then hi
  else x

/-- Clamping an integer to `[0, len]`. -/
def clampToLen (x len : Int) : Int :=
  clampToRange x 0 len

/-- Overflow-safe checked signed 64-bit addition using only in-range guard comparisons. -/
def checkedAddI64 (a b : Int) : Option Int :=
  if b > 0 then
    if a > INT64_MAX - b then none else some (a + b)
  else
    if a < INT64_MIN - b then none else some (a + b)

/-- Overflow-safe checked signed 64-bit subtraction using only in-range guard comparisons. -/
def checkedSubI64 (a b : Int) : Option Int :=
  if b < 0 then
    if a > INT64_MAX + b then none else some (a - b)
  else
    if a < INT64_MIN + b then none else some (a - b)

/-- Overflow-safe saturating signed 64-bit addition built directly on `checkedAddI64`. -/
def satAddI64 (a b : Int) : Int :=
  match checkedAddI64 a b with
  | some v => v
  | none => if b > 0 then INT64_MAX else INT64_MIN

/-- Overflow-safe saturating signed 64-bit subtraction built directly on `checkedSubI64`. -/
def satSubI64 (a b : Int) : Int :=
  match checkedSubI64 a b with
  | some v => v
  | none => if b < 0 then INT64_MAX else INT64_MIN

/-- Theorem 1: Any value already in signed 64-bit range is fixed by `wrapI64`. -/
theorem wrapI64_eq_self_of_inI64 {x : Int} (hx : InI64 x) : wrapI64 x = x := by
  unfold wrapI64
  dsimp only [InI64, INT64_MIN, INT64_MAX, TWO64] at *
  have h1 : 0 ≤ x - (-9223372036854775808) := by omega
  have h2 : x - (-9223372036854775808) < 18446744073709551616 := by omega
  rw [Int.emod_eq_of_lt h1 h2]
  omega

/-- Theorem 2: `ValidLen` implies `InI64`. -/
theorem validLen_implies_inI64 {len : Int} (hlen : ValidLen len) : InI64 len := by
  dsimp only [ValidLen, InI64, INT64_MIN, INT64_MAX] at *
  omega

/-- Theorem 3: The overflow guard thresholds inside `checkedAddI64` themselves never
    overflow signed 64-bit arithmetic when `InI64 b`. -/
theorem checkedAddI64_guard_inI64 {b : Int} (hb : InI64 b) :
    (b > 0 → InI64 (INT64_MAX - b)) ∧ (b ≤ 0 → InI64 (INT64_MIN - b)) := by
  dsimp only [InI64, INT64_MIN, INT64_MAX] at *
  constructor <;> intro h <;> omega

/-- Theorem 4: Exact characterization of `checkedAddI64` returning `some v`. -/
theorem checkedAddI64_some_iff {a b v : Int} (ha : InI64 a) (hb : InI64 b) :
    checkedAddI64 a b = some v ↔ v = a + b ∧ InI64 (a + b) := by
  unfold checkedAddI64
  dsimp only [InI64, INT64_MIN, INT64_MAX] at *
  split
  · split
    · constructor
      · intro h; cases h
      · intro ⟨_, hlo, hhi⟩; omega
    · constructor
      · intro h; injection h with hv; subst hv; omega
      · intro ⟨hv, _, _⟩; subst hv; rfl
  · split
    · constructor
      · intro h; cases h
      · intro ⟨_, hlo, hhi⟩; omega
    · constructor
      · intro h; injection h with hv; subst hv; omega
      · intro ⟨hv, _, _⟩; subst hv; rfl

/-- Theorem 5: Exact characterization of `checkedAddI64` returning `none`. -/
theorem checkedAddI64_none_iff {a b : Int} (ha : InI64 a) (hb : InI64 b) :
    checkedAddI64 a b = none ↔ ¬ InI64 (a + b) := by
  unfold checkedAddI64
  dsimp only [InI64, INT64_MIN, INT64_MAX] at *
  split
  · split
    · constructor
      · intro _ h; omega
      · intro _; rfl
    · constructor
      · intro h; cases h
      · intro h; exfalso; apply h; omega
  · split
    · constructor
      · intro _ h; omega
      · intro _; rfl
    · constructor
      · intro h; cases h
      · intro h; exfalso; apply h; omega

/-- Theorem 6: Whenever `checkedAddI64 a b = some v`, `v` is in `InI64`, equals `a + b`,
    and never wraps under two's-complement 64-bit arithmetic. -/
theorem checkedAddI64_no_wrap {a b v : Int} (ha : InI64 a) (hb : InI64 b)
    (h : checkedAddI64 a b = some v) :
    InI64 v ∧ v = a + b ∧ wrapI64 v = a + b := by
  have ⟨hv, hin⟩ := (checkedAddI64_some_iff ha hb).mp h
  subst hv
  exact ⟨hin, rfl, wrapI64_eq_self_of_inI64 hin⟩

/-- Theorem 7: The overflow/underflow guard thresholds inside `checkedSubI64` never
    overflow signed 64-bit arithmetic when `InI64 b`. -/
theorem checkedSubI64_guard_inI64 {b : Int} (hb : InI64 b) :
    (b < 0 → InI64 (INT64_MAX + b)) ∧ (b ≥ 0 → InI64 (INT64_MIN + b)) := by
  dsimp only [InI64, INT64_MIN, INT64_MAX] at *
  constructor <;> intro h <;> omega

/-- Theorem 8: Exact characterization of `checkedSubI64` returning `some v`. -/
theorem checkedSubI64_some_iff {a b v : Int} (ha : InI64 a) (hb : InI64 b) :
    checkedSubI64 a b = some v ↔ v = a - b ∧ InI64 (a - b) := by
  unfold checkedSubI64
  dsimp only [InI64, INT64_MIN, INT64_MAX] at *
  split
  · split
    · constructor
      · intro h; cases h
      · intro ⟨_, hlo, hhi⟩; omega
    · constructor
      · intro h; injection h with hv; subst hv; omega
      · intro ⟨hv, _, _⟩; subst hv; rfl
  · split
    · constructor
      · intro h; cases h
      · intro ⟨_, hlo, hhi⟩; omega
    · constructor
      · intro h; injection h with hv; subst hv; omega
      · intro ⟨hv, _, _⟩; subst hv; rfl

/-- Theorem 9: `satAddI64` equals exact mathematical `clampI64 (a + b)` for all `InI64` inputs. -/
theorem satAddI64_eq_clamp {a b : Int} (ha : InI64 a) (hb : InI64 b) :
    satAddI64 a b = clampI64 (a + b) := by
  unfold satAddI64
  cases h : checkedAddI64 a b with
  | some v =>
    have ⟨hv, hin⟩ := (checkedAddI64_some_iff ha hb).mp h
    subst hv
    unfold clampI64
    dsimp only [InI64, INT64_MIN, INT64_MAX] at hin ⊢
    split
    · omega
    · split <;> omega
  | none =>
    have hnot := (checkedAddI64_none_iff ha hb).mp h
    unfold clampI64
    dsimp only [InI64, INT64_MIN, INT64_MAX] at ha hb hnot ⊢
    split
    · split
      · omega
      · split <;> omega
    · split
      · omega
      · split <;> omega

/-- Theorem 10: `satAddI64` always stays in `InI64` and never wraps under `wrapI64`. -/
theorem satAddI64_inI64_no_wrap {a b : Int} (ha : InI64 a) (hb : InI64 b) :
    InI64 (satAddI64 a b) ∧ wrapI64 (satAddI64 a b) = satAddI64 a b := by
  rw [satAddI64_eq_clamp ha hb]
  have hin : InI64 (clampI64 (a + b)) := by
    unfold clampI64
    dsimp only [InI64, INT64_MIN, INT64_MAX]
    split
    · omega
    · split <;> omega
  exact ⟨hin, wrapI64_eq_self_of_inI64 hin⟩

/-- Theorem 11: `satAddI64` is monotone in both arguments on `InI64`. -/
theorem satAddI64_mono {a₁ a₂ b₁ b₂ : Int}
    (ha₁ : InI64 a₁) (ha₂ : InI64 a₂) (hb₁ : InI64 b₁) (hb₂ : InI64 b₂)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    satAddI64 a₁ b₁ ≤ satAddI64 a₂ b₂ := by
  rw [satAddI64_eq_clamp ha₁ hb₁, satAddI64_eq_clamp ha₂ hb₂]
  unfold clampI64
  dsimp only [INT64_MIN, INT64_MAX]
  split
  · split
    · omega
    · split <;> omega
  · split
    · split
      · omega
      · split <;> omega
    · split
      · omega
      · split <;> omega

/-- Theorem 12: `satSubI64` equals exact mathematical `clampI64 (a - b)` for all `InI64` inputs. -/
theorem satSubI64_eq_clamp {a b : Int} (ha : InI64 a) (hb : InI64 b) :
    satSubI64 a b = clampI64 (a - b) := by
  unfold satSubI64
  cases h : checkedSubI64 a b with
  | some v =>
    have ⟨hv, hin⟩ := (checkedSubI64_some_iff ha hb).mp h
    subst hv
    unfold clampI64
    dsimp only [InI64, INT64_MIN, INT64_MAX] at hin ⊢
    split
    · omega
    · split <;> omega
  | none =>
    have hnot : ¬ InI64 (a - b) := by
      intro hin
      have hsome := (checkedSubI64_some_iff ha hb).mpr ⟨rfl, hin⟩
      rw [h] at hsome
      cases hsome
    unfold clampI64
    dsimp only [InI64, INT64_MIN, INT64_MAX] at ha hb hnot ⊢
    split
    · split
      · omega
      · split <;> omega
    · split
      · omega
      · split <;> omega

/-- Theorem 13: `satSubI64` always stays in `InI64` and never wraps under `wrapI64`. -/
theorem satSubI64_inI64_no_wrap {a b : Int} (ha : InI64 a) (hb : InI64 b) :
    InI64 (satSubI64 a b) ∧ wrapI64 (satSubI64 a b) = satSubI64 a b := by
  rw [satSubI64_eq_clamp ha hb]
  have hin : InI64 (clampI64 (a - b)) := by
    unfold clampI64
    dsimp only [InI64, INT64_MIN, INT64_MAX]
    split
    · omega
    · split <;> omega
  exact ⟨hin, wrapI64_eq_self_of_inI64 hin⟩

/-! ## Part 2: Overflow-Safe Sliding-Window Boundary Clamping (`[0, len]`) -/

/-- Half-open sliding-window boundary pair `[lo, hi)`. -/
structure WindowBounds where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Validity invariant for a clamped sliding window over a buffer of length `len`:
    `0 ≤ lo ≤ hi ≤ len`. -/
def WindowBounds.ValidFor (w : WindowBounds) (len : Int) : Prop :=
  0 ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ len

/-- Span (element count) of a half-open window `[lo, hi)`. -/
def WindowBounds.span (w : WindowBounds) : Int :=
  w.hi - w.lo

/-- Overflow-safe sliding-window boundary clamp (`CODEX_AUDIT` T12).
    Clamps `start` to `[0, len]`, yields empty `[lo, lo]` when `width ≤ 0`, and otherwise
    computes `hi = clampToLen (satAddI64 lo width) len` via `checkedAddI64`. -/
def checkedSlideWindow (start width len : Int) : WindowBounds :=
  let safeLen := if len < 0 then 0 else len
  let lo := clampToLen start safeLen
  if width ≤ 0 then
    { lo := lo, hi := lo }
  else
    let rawEnd := satAddI64 lo width
    let hi := clampToLen rawEnd safeLen
    { lo := lo, hi := hi }

/-- Alternative remaining-capacity sliding-window boundary clamp:
    checks `width ≥ safeLen - lo` before adding `lo + width`, avoiding overflow directly. -/
def checkedSlideWindowRem (start width len : Int) : WindowBounds :=
  let safeLen := if len < 0 then 0 else len
  let lo := clampToLen start safeLen
  if width ≤ 0 then
    { lo := lo, hi := lo }
  else if width ≥ safeLen - lo then
    { lo := lo, hi := safeLen }
  else
    { lo := lo, hi := lo + width }

/-- Overflow-safe mathematical interval intersection `[start, start + width) ∩ [0, len]`,
    preserving negative-start partial overlap without 64-bit wraparound. -/
def checkedIntersectWindow (start width len : Int) : WindowBounds :=
  let safeLen := if len < 0 then 0 else len
  let lo := clampToLen start safeLen
  if width ≤ 0 then
    { lo := lo, hi := lo }
  else
    let hi := clampToLen (satAddI64 start width) safeLen
    if hi < lo then { lo := lo, hi := lo } else { lo := lo, hi := hi }

/-- Overflow-safe centered sliding window `[center - radius, center + radius]` clamped to `[0, len]`,
    using `satSubI64` and `satAddI64`. -/
def checkedCenteredWindow (center radius len : Int) : WindowBounds :=
  let safeLen := if len < 0 then 0 else len
  if radius < 0 then
    let c := clampToLen center safeLen
    { lo := c, hi := c }
  else
    let lo := clampToLen (satSubI64 center radius) safeLen
    let hi := clampToLen (satAddI64 center radius) safeLen
    if hi < lo then { lo := lo, hi := lo } else { lo := lo, hi := hi }

/-- Theorem 14: `clampToLen x len` always lies within `[0, len]` when `0 ≤ len`. -/
theorem clampToLen_bounds (x : Int) {len : Int} (hlen : 0 ≤ len) :
    0 ≤ clampToLen x len ∧ clampToLen x len ≤ len := by
  unfold clampToLen clampToRange
  split
  · omega
  · split <;> omega

/-- Theorem 15: `clampToLen x len` is always in `InI64` and never wraps under `wrapI64`. -/
theorem clampToLen_inI64_no_wrap (x : Int) {len : Int} (hlen : ValidLen len) :
    InI64 (clampToLen x len) ∧ wrapI64 (clampToLen x len) = clampToLen x len := by
  have hb := clampToLen_bounds x hlen.1
  have hin : InI64 (clampToLen x len) := by
    dsimp only [ValidLen, InI64, INT64_MIN, INT64_MAX] at *
    omega
  exact ⟨hin, wrapI64_eq_self_of_inI64 hin⟩

/-- Theorem 16: `clampToLen` is monotone in its first argument. -/
theorem clampToLen_mono {x y len : Int} (hlen : 0 ≤ len) (hxy : x ≤ y) :
    clampToLen x len ≤ clampToLen y len := by
  unfold clampToLen clampToRange
  split
  · split
    · omega
    · split <;> omega
  · split
    · split
      · omega
      · split <;> omega
    · split
      · omega
      · split <;> omega

/-- Theorem 17: `clampToLen` is idempotent. -/
theorem clampToLen_idempotent (x : Int) {len : Int} (hlen : 0 ≤ len) :
    clampToLen (clampToLen x len) len = clampToLen x len := by
  have hb := clampToLen_bounds x hlen
  unfold clampToLen clampToRange
  split
  · split
    · omega
    · split <;> omega
  · split
    · split
      · omega
      · split <;> omega
    · omega

/-- Theorem 18: Clamping `clampI64 v` to `[0, len]` equals clamping `v` directly to `[0, len]`
    for any `ValidLen len`. This is the key bridge connecting saturating 64-bit arithmetic
    to exact unbounded mathematical clamping. -/
theorem clampToLen_clampI64_eq (v : Int) {len : Int} (hlen : ValidLen len) :
    clampToLen (clampI64 v) len = clampToLen v len := by
  unfold clampToLen clampToRange clampI64
  dsimp only [ValidLen, INT64_MIN, INT64_MAX] at *
  split
  · split
    · split
      · omega
      · omega
    · omega
  · split
    · split
      · omega
      · split
        · split
          · omega
          · split <;> omega
        · split
          · omega
          · split <;> omega
    · split
      · omega
      · split <;> omega

/-- Theorem 19 (Core T12 Containment): `checkedSlideWindow` ALWAYS produces valid bounds
    `0 ≤ lo ≤ hi ≤ len` for every signed 64-bit `start`, `width` and `ValidLen len`. -/
theorem checkedSlideWindow_valid {start width len : Int}
    (hwidth : InI64 width) (hlen : ValidLen len) :
    (checkedSlideWindow start width len).ValidFor len := by
  unfold checkedSlideWindow WindowBounds.ValidFor
  have hsafe : (if len < 0 then 0 else len) = len := by
    have := hlen.1; split <;> omega
  rw [hsafe]
  dsimp only
  have hlo := clampToLen_bounds start hlen.1
  have hlo64 : InI64 (clampToLen start len) := (clampToLen_inI64_no_wrap start hlen).1
  split
  · dsimp only
    exact ⟨hlo.1, Int.le_refl _, hlo.2⟩
  · dsimp only
    rw [satAddI64_eq_clamp hlo64 hwidth, clampToLen_clampI64_eq _ hlen]
    have hhi := clampToLen_bounds (clampToLen start len + width) hlen.1
    refine ⟨hlo.1, ?_, hhi.2⟩
    have hmono := clampToLen_mono hlen.1 (show clampToLen start len ≤ clampToLen start len + width by omega)
    rw [clampToLen_idempotent start hlen.1] at hmono
    exact hmono

/-- Theorem 20 (Core T12 Non-Wrapping): Both `lo` and `hi` returned by `checkedSlideWindow`
    stay in `InI64` and never wrap under signed 64-bit two's-complement arithmetic. -/
theorem checkedSlideWindow_inI64_no_wrap {start width len : Int}
    (hwidth : InI64 width) (hlen : ValidLen len) :
    let w := checkedSlideWindow start width len
    InI64 w.lo ∧ InI64 w.hi ∧ wrapI64 w.lo = w.lo ∧ wrapI64 w.hi = w.hi := by
  have hv := checkedSlideWindow_valid (start := start) hwidth hlen
  dsimp only [WindowBounds.ValidFor] at hv
  have hlo64 : InI64 (checkedSlideWindow start width len).lo := by
    dsimp only [ValidLen, InI64, INT64_MIN, INT64_MAX] at *; omega
  have hhi64 : InI64 (checkedSlideWindow start width len).hi := by
    dsimp only [ValidLen, InI64, INT64_MIN, INT64_MAX] at *; omega
  exact ⟨hlo64, hhi64, wrapI64_eq_self_of_inI64 hlo64, wrapI64_eq_self_of_inI64 hhi64⟩

/-- Theorem 21 (Exact Mathematical Semantics): For `0 ≤ width`, `checkedSlideWindow`
    matches exact unbounded integer arithmetic: `lo = clampToLen start len` and
    `hi = min (lo + width) len`. -/
theorem checkedSlideWindow_exact_math {start width len : Int}
    (hwidth : InI64 width) (hw0 : 0 ≤ width) (hlen : ValidLen len) :
    let w := checkedSlideWindow start width len
    w.lo = clampToLen start len ∧ w.hi = min (w.lo + width) len := by
  unfold checkedSlideWindow
  have hsafe : (if len < 0 then 0 else len) = len := by
    have := hlen.1; split <;> omega
  rw [hsafe]
  dsimp only
  have hlo := clampToLen_bounds start hlen.1
  have hlo64 : InI64 (clampToLen start len) := (clampToLen_inI64_no_wrap start hlen).1
  split
  · dsimp only
    constructor
    · rfl
    · have hwz : width = 0 := by omega
      subst hwz
      omega
  · dsimp only
    constructor
    · rfl
    · rw [satAddI64_eq_clamp hlo64 hwidth, clampToLen_clampI64_eq _ hlen]
      unfold clampToLen clampToRange
      split
      · omega
      · split <;> omega

/-- Theorem 22 (Equivalence with Remaining-Capacity Formulation):
    The saturating-addition formulation `checkedSlideWindow` and the subtraction-guard
    formulation `checkedSlideWindowRem` produce identical `WindowBounds` on all valid inputs. -/
theorem checkedSlideWindow_eq_rem {start width len : Int}
    (hwidth : InI64 width) (hlen : ValidLen len) :
    checkedSlideWindow start width len = checkedSlideWindowRem start width len := by
  unfold checkedSlideWindow checkedSlideWindowRem
  have hsafe : (if len < 0 then 0 else len) = len := by
    have := hlen.1; split <;> omega
  rw [hsafe]
  dsimp only
  have hlo := clampToLen_bounds start hlen.1
  have hlo64 : InI64 (clampToLen start len) := (clampToLen_inI64_no_wrap start hlen).1
  split
  · rfl
  · rw [satAddI64_eq_clamp hlo64 hwidth, clampToLen_clampI64_eq _ hlen]
    generalize clampToLen start len = lo at hlo ⊢
    split
    · congr 1
      unfold clampToLen clampToRange
      split
      · omega
      · split <;> omega
    · congr 1
      unfold clampToLen clampToRange
      split
      · omega
      · split <;> omega

/-- Theorem 23 (Span & Length Conservation): The window span `hi - lo` is non-negative,
    at most `len`, fits in `InI64` without wrapping, and when `0 ≤ width` is at most `width`. -/
theorem checkedSlideWindow_span_bounds {start width len : Int}
    (hwidth : InI64 width) (hlen : ValidLen len) :
    let w := checkedSlideWindow start width len
    0 ≤ w.span ∧ w.span ≤ len ∧ InI64 w.span ∧ (0 ≤ width → w.span ≤ width) := by
  have hv := checkedSlideWindow_valid (start := start) hwidth hlen
  dsimp only [WindowBounds.ValidFor, WindowBounds.span] at hv ⊢
  refine ⟨by omega, by omega, ?_, ?_⟩
  · dsimp only [ValidLen, InI64, INT64_MIN, INT64_MAX] at *; omega
  · intro hw0
    have hex := checkedSlideWindow_exact_math (start := start) hwidth hw0 hlen
    dsimp only at hex
    omega

/-- Theorem 24 (Slice Index Safety): Every index `i` inside `[w.lo, w.hi)` is strictly
    in-bounds for `[0, len)` and fits in `InI64` without wraparound. -/
theorem checkedSlideWindow_index_in_bounds {start width len i : Int}
    (hwidth : InI64 width) (hlen : ValidLen len)
    (hi_lo : (checkedSlideWindow start width len).lo ≤ i)
    (hi_hi : i < (checkedSlideWindow start width len).hi) :
    0 ≤ i ∧ i < len ∧ InI64 i ∧ wrapI64 i = i := by
  have hv := checkedSlideWindow_valid (start := start) hwidth hlen
  dsimp only [WindowBounds.ValidFor] at hv
  have hin : InI64 i := by
    dsimp only [ValidLen, InI64, INT64_MIN, INT64_MAX] at *; omega
  exact ⟨by omega, by omega, hin, wrapI64_eq_self_of_inI64 hin⟩

/-- Theorem 25 (Overflow Saturation Exactness): Whenever `lo + width > INT64_MAX`,
    `checkedSlideWindow` saturates cleanly to `hi = len` instead of wrapping negative. -/
theorem checkedSlideWindow_saturates_on_overflow {start width len : Int}
    (hwidth : InI64 width) (hw0 : 0 ≤ width) (hlen : ValidLen len)
    (hovf : clampToLen start len + width > INT64_MAX) :
    (checkedSlideWindow start width len).hi = len := by
  have hex := checkedSlideWindow_exact_math (start := start) hwidth hw0 hlen
  dsimp only [ValidLen, INT64_MAX] at hex hlen hovf ⊢
  omega

/-- Theorem 26 (Empty Window on Non-Positive Width): If `width ≤ 0`, `lo = hi` and `span = 0`. -/
theorem checkedSlideWindow_empty_of_nonpos_width (start width len : Int) (hw : width ≤ 0) :
    let w := checkedSlideWindow start width len
    w.lo = w.hi ∧ w.span = 0 := by
  unfold checkedSlideWindow WindowBounds.span
  dsimp only
  simp only [hw, ↓reduceIte]
  exact ⟨trivial, by omega⟩

/-- Theorem 27 (Zero-Length Buffer): When `len = 0`, `checkedSlideWindow` always yields `[0, 0)`. -/
theorem checkedSlideWindow_zero_len (start width : Int) (hwidth : InI64 width) :
    checkedSlideWindow start width 0 = { lo := 0, hi := 0 } := by
  have hv := checkedSlideWindow_valid (start := start) hwidth (len := 0) (by
    dsimp only [ValidLen, INT64_MAX]; omega)
  dsimp only [WindowBounds.ValidFor] at hv
  cases h : checkedSlideWindow start width 0 with
  | mk lo hi =>
    rw [h] at hv
    dsimp only at hv
    have hlo : lo = 0 := by omega
    have hhi : hi = 0 := by omega
    subst hlo; subst hhi; rfl

/-- Theorem 28 (Monotonicity in `start`): Increasing `start` monotonically shifts both
    `lo` and `hi` rightward. -/
theorem checkedSlideWindow_mono_start {s₁ s₂ width len : Int}
    (hwidth : InI64 width) (hlen : ValidLen len) (hs : s₁ ≤ s₂) :
    (checkedSlideWindow s₁ width len).lo ≤ (checkedSlideWindow s₂ width len).lo ∧
    (checkedSlideWindow s₁ width len).hi ≤ (checkedSlideWindow s₂ width len).hi := by
  have hlo : clampToLen s₁ len ≤ clampToLen s₂ len := clampToLen_mono hlen.1 hs
  by_cases hw : width ≤ 0
  · unfold checkedSlideWindow
    have hsafe : (if len < 0 then 0 else len) = len := by
      have := hlen.1; split <;> omega
    rw [hsafe]
    dsimp only
    simp only [hw, ↓reduceIte]
    exact ⟨hlo, hlo⟩
  · have hw0 : 0 ≤ width := by omega
    have hex1 := checkedSlideWindow_exact_math (start := s₁) hwidth hw0 hlen
    have hex2 := checkedSlideWindow_exact_math (start := s₂) hwidth hw0 hlen
    dsimp only at hex1 hex2
    omega

/-- Theorem 29 (Monotonicity in `width`): Increasing `width` preserves `lo` and
    monotonically expands `hi`. -/
theorem checkedSlideWindow_mono_width {start w₁ w₂ len : Int}
    (hw₁ : InI64 w₁) (hw₂ : InI64 w₂) (hlen : ValidLen len) (hw : w₁ ≤ w₂) :
    (checkedSlideWindow start w₁ len).lo = (checkedSlideWindow start w₂ len).lo ∧
    (checkedSlideWindow start w₁ len).hi ≤ (checkedSlideWindow start w₂ len).hi := by
  unfold checkedSlideWindow
  have hsafe : (if len < 0 then 0 else len) = len := by
    have := hlen.1; split <;> omega
  rw [hsafe]
  dsimp only
  have hlo := clampToLen_bounds start hlen.1
  have hlo64 : InI64 (clampToLen start len) := (clampToLen_inI64_no_wrap start hlen).1
  split
  · split
    · exact ⟨rfl, Int.le_refl _⟩
    · dsimp only
      refine ⟨rfl, ?_⟩
      rw [satAddI64_eq_clamp hlo64 hw₂, clampToLen_clampI64_eq _ hlen]
      have hmono := clampToLen_mono hlen.1 (show clampToLen start len ≤ clampToLen start len + w₂ by omega)
      rw [clampToLen_idempotent start hlen.1] at hmono
      exact hmono
  · split
    · omega
    · dsimp only
      refine ⟨rfl, ?_⟩
      apply clampToLen_mono hlen.1
      exact satAddI64_mono hlo64 hlo64 hw₁ hw₂ (Int.le_refl _) hw

/-- Theorem 30 (Intersection Window Soundness): `checkedIntersectWindow` always produces
    valid non-wrapping `[0, len]` bounds, and equals exact mathematical `[clamp(start), clamp(start+width)]`
    whenever `width ≥ 0` and `start + width ≥ 0`. -/
theorem checkedIntersectWindow_valid_and_exact {start width len : Int}
    (hstart : InI64 start) (hwidth : InI64 width) (hlen : ValidLen len) :
    let w := checkedIntersectWindow start width len
    w.ValidFor len ∧ InI64 w.lo ∧ InI64 w.hi ∧
    wrapI64 w.lo = w.lo ∧ wrapI64 w.hi = w.hi ∧
    (0 ≤ width → 0 ≤ start + width → w.hi = clampToLen (start + width) len) := by
  unfold checkedIntersectWindow
  have hsafe : (if len < 0 then 0 else len) = len := by
    have := hlen.1; split <;> omega
  rw [hsafe]
  dsimp only
  have hlo := clampToLen_bounds start hlen.1
  have hlo64 := clampToLen_inI64_no_wrap start hlen
  split
  · dsimp only [WindowBounds.ValidFor]
    refine ⟨⟨hlo.1, Int.le_refl _, hlo.2⟩, hlo64.1, hlo64.1, hlo64.2, hlo64.2, ?_⟩
    intro hw0 _
    have hwz : width = 0 := by omega
    subst hwz
    have : start + 0 = start := by omega
    rw [this]
  · rw [satAddI64_eq_clamp hstart hwidth, clampToLen_clampI64_eq _ hlen]
    have hhi := clampToLen_bounds (start + width) hlen.1
    have hhi64 := clampToLen_inI64_no_wrap (start + width) hlen
    dsimp only [WindowBounds.ValidFor]
    split
    · dsimp only
      refine ⟨⟨hlo.1, Int.le_refl _, hlo.2⟩, hlo64.1, hlo64.1, hlo64.2, hlo64.2, ?_⟩
      intro hw0 _
      exfalso
      have hmono := clampToLen_mono hlen.1 (show start ≤ start + width by omega)
      omega
    · dsimp only
      refine ⟨⟨hlo.1, by omega, hhi.2⟩, hlo64.1, hhi64.1, hlo64.2, hhi64.2, ?_⟩
      intro _ _; rfl

/-- Theorem 31 (Centered Window Soundness): `checkedCenteredWindow` always produces
    valid non-wrapping `[0, len]` bounds without signed underflow or overflow. -/
theorem checkedCenteredWindow_valid_and_inI64 {center radius len : Int}
    (_hcenter : InI64 center) (_hradius : InI64 radius) (hlen : ValidLen len) :
    let w := checkedCenteredWindow center radius len
    w.ValidFor len ∧ InI64 w.lo ∧ InI64 w.hi ∧
    wrapI64 w.lo = w.lo ∧ wrapI64 w.hi = w.hi := by
  unfold checkedCenteredWindow
  have hsafe : (if len < 0 then 0 else len) = len := by
    have := hlen.1; split <;> omega
  rw [hsafe]
  dsimp only [WindowBounds.ValidFor]
  split
  · dsimp only
    have hc := clampToLen_bounds center hlen.1
    have hc64 := clampToLen_inI64_no_wrap center hlen
    exact ⟨⟨hc.1, Int.le_refl _, hc.2⟩, hc64.1, hc64.1, hc64.2, hc64.2⟩
  · have hlo := clampToLen_bounds (satSubI64 center radius) hlen.1
    have hlo64 := clampToLen_inI64_no_wrap (satSubI64 center radius) hlen
    have hhi := clampToLen_bounds (satAddI64 center radius) hlen.1
    have hhi64 := clampToLen_inI64_no_wrap (satAddI64 center radius) hlen
    split
    · dsimp only
      exact ⟨⟨hlo.1, Int.le_refl _, hlo.2⟩, hlo64.1, hlo64.1, hlo64.2, hlo64.2⟩
    · dsimp only
      exact ⟨⟨hlo.1, by omega, hhi.2⟩, hlo64.1, hhi64.1, hlo64.2, hhi64.2⟩

/-! ## Part 3: Multi-Step Sliding-Window Advancement & End-to-End Composition -/

/-- Overflow-safe stride advancement for sliding-window iteration. -/
def stepWindowStart (start stride len : Int) : Int :=
  let safeLen := if len < 0 then 0 else len
  let lo := clampToLen start safeLen
  if stride ≤ 0 then lo else clampToLen (satAddI64 lo stride) safeLen

/-- Multi-step sliding-window trajectory at step `k`. -/
def slideWindowAtStep (start stride width len : Int) : Nat → WindowBounds
  | 0 => checkedSlideWindow start width len
  | k + 1 =>
    let prev := slideWindowAtStep start stride width len k
    let nextStart := stepWindowStart prev.lo stride len
    checkedSlideWindow nextStart width len

/-- Theorem 32: `stepWindowStart` stays within `[0, len]`, fits in `InI64`, and never wraps. -/
theorem stepWindowStart_valid_and_inI64 {start stride len : Int} (hlen : ValidLen len) :
    let nxt := stepWindowStart start stride len
    0 ≤ nxt ∧ nxt ≤ len ∧ InI64 nxt ∧ wrapI64 nxt = nxt := by
  unfold stepWindowStart
  have hsafe : (if len < 0 then 0 else len) = len := by
    have := hlen.1; split <;> omega
  rw [hsafe]
  dsimp only
  split
  · have hlo := clampToLen_bounds start hlen.1
    have hlo64 := clampToLen_inI64_no_wrap start hlen
    exact ⟨hlo.1, hlo.2, hlo64.1, hlo64.2⟩
  · have hn := clampToLen_bounds (satAddI64 (clampToLen start len) stride) hlen.1
    have hn64 := clampToLen_inI64_no_wrap (satAddI64 (clampToLen start len) stride) hlen
    exact ⟨hn.1, hn.2, hn64.1, hn64.2⟩

/-- Theorem 33 (Forward Progress): For `0 ≤ start ≤ len` and `InI64 stride`, `stepWindowStart`
    never moves backward, and makes strict progress whenever `start < len` and `0 < stride`. -/
theorem stepWindowStart_progress {start stride len : Int}
    (hstride : InI64 stride) (hlen : ValidLen len)
    (hs0 : 0 ≤ start) (hsl : start ≤ len) :
    start ≤ stepWindowStart start stride len ∧
    (start < len → 0 < stride → start < stepWindowStart start stride len) := by
  unfold stepWindowStart
  have hsafe : (if len < 0 then 0 else len) = len := by
    have := hlen.1; split <;> omega
  rw [hsafe]
  dsimp only
  have hcl : clampToLen start len = start := by
    unfold clampToLen clampToRange
    split
    · omega
    · split <;> omega
  rw [hcl]
  have hs64 : InI64 start := by
    dsimp only [ValidLen, InI64, INT64_MIN, INT64_MAX] at *; omega
  split
  · exact ⟨Int.le_refl _, fun _ hpos => by omega⟩
  · rw [satAddI64_eq_clamp hs64 hstride, clampToLen_clampI64_eq _ hlen]
    unfold clampToLen clampToRange
    constructor
    · split
      · omega
      · split <;> omega
    · intro hlt hpos
      split
      · omega
      · split <;> omega

/-- Theorem 34 (Multi-Step Trajectory Safety): At EVERY step `k : Nat`,
    `slideWindowAtStep` produces valid `[0, len]` bounds with no 64-bit wraparound. -/
theorem slideWindowAtStep_valid (start stride width len : Int)
    (hwidth : InI64 width) (hlen : ValidLen len) (k : Nat) :
    let w := slideWindowAtStep start stride width len k
    w.ValidFor len ∧ InI64 w.lo ∧ InI64 w.hi ∧
    wrapI64 w.lo = w.lo ∧ wrapI64 w.hi = w.hi := by
  cases k with
  | zero =>
    dsimp only [slideWindowAtStep]
    have hv := checkedSlideWindow_valid (start := start) hwidth hlen
    have hw := checkedSlideWindow_inI64_no_wrap (start := start) hwidth hlen
    exact ⟨hv, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩
  | succ k' =>
    dsimp only [slideWindowAtStep]
    have hv := checkedSlideWindow_valid
      (start := stepWindowStart (slideWindowAtStep start stride width len k').lo stride len)
      hwidth hlen
    have hw := checkedSlideWindow_inI64_no_wrap
      (start := stepWindowStart (slideWindowAtStep start stride width len k').lo stride len)
      hwidth hlen
    exact ⟨hv, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩

/-- Helper lemma: `checkedSlideWindow` is idempotent with respect to its own `.lo`. -/
theorem checkedSlideWindow_of_lo_eq (start width len : Int) (hlen : ValidLen len) :
    checkedSlideWindow (checkedSlideWindow start width len).lo width len =
      checkedSlideWindow start width len := by
  unfold checkedSlideWindow
  have hsafe : (if len < 0 then 0 else len) = len := by
    have := hlen.1; split <;> omega
  rw [hsafe]
  dsimp only
  split
  · dsimp only
    rw [clampToLen_idempotent start hlen.1]
  · dsimp only
    rw [clampToLen_idempotent start hlen.1]

/-- Theorem 35 (Trajectory Monotonicity): Consecutive windows in `slideWindowAtStep`
    never regress in either `lo` or `hi`. -/
theorem slideWindowAtStep_monotone (start stride width len : Int)
    (hstride : InI64 stride) (hwidth : InI64 width) (hlen : ValidLen len) (k : Nat) :
    (slideWindowAtStep start stride width len k).lo ≤
      (slideWindowAtStep start stride width len (k + 1)).lo ∧
    (slideWindowAtStep start stride width len k).hi ≤
      (slideWindowAtStep start stride width len (k + 1)).hi := by
  have hprev := (slideWindowAtStep_valid start stride width len hwidth hlen k).1
  dsimp only [WindowBounds.ValidFor] at hprev
  have hstep := (stepWindowStart_progress hstride hlen hprev.1
    (Int.le_trans hprev.2.1 hprev.2.2)).1
  have hnext := checkedSlideWindow_mono_start hwidth hlen hstep
  have hprev_eq : slideWindowAtStep start stride width len k =
      checkedSlideWindow (slideWindowAtStep start stride width len k).lo width len := by
    cases k with
    | zero =>
      dsimp only [slideWindowAtStep]
      exact (checkedSlideWindow_of_lo_eq start width len hlen).symm
    | succ k' =>
      dsimp only [slideWindowAtStep]
      exact (checkedSlideWindow_of_lo_eq _ width len hlen).symm
  have hlo_eq := congrArg WindowBounds.lo hprev_eq
  have hhi_eq := congrArg WindowBounds.hi hprev_eq
  dsimp only [slideWindowAtStep]
  constructor
  · rw [← hlo_eq] at hnext; exact hnext.1
  · rw [← hhi_eq] at hnext; exact hnext.2

/-- Theorem 36 (Master End-to-End Composition Theorem — `CODEX_AUDIT` T12):
    Unites signed 64-bit guard safety, non-wrapping checked/saturating arithmetic,
    `[0, len]` containment, exact unbounded mathematical equivalence, remaining-capacity
    equivalence, buffer index safety, and multi-step trajectory invariants. -/
theorem endToEnd_checkedWindowBoundaryNoOverflow_sound
    {start width stride len : Int}
    (_hstart : InI64 start) (hwidth : InI64 width) (hstride : InI64 stride)
    (hlen : ValidLen len) (hw0 : 0 ≤ width) :
    let w := checkedSlideWindow start width len
    -- 1. Valid `[0, len]` containment (`0 ≤ lo ≤ hi ≤ len`)
    w.ValidFor len ∧
    -- 2. Never wraps in signed 64-bit two's-complement arithmetic
    (InI64 w.lo ∧ InI64 w.hi ∧ wrapI64 w.lo = w.lo ∧ wrapI64 w.hi = w.hi) ∧
    -- 3. Exact agreement with unbounded mathematical integer arithmetic
    (w.lo = clampToLen start len ∧ w.hi = min (w.lo + width) len) ∧
    -- 4. Exact agreement with remaining-capacity subtraction-guard formulation
    w = checkedSlideWindowRem start width len ∧
    -- 5. Every index in `[w.lo, w.hi)` is strictly in `[0, len)` and `InI64`
    (∀ i : Int, w.lo ≤ i → i < w.hi → 0 ≤ i ∧ i < len ∧ InI64 i) ∧
    -- 6. Every step `k` of the sliding trajectory stays valid, non-wrapping, and monotone
    (∀ k : Nat,
      (slideWindowAtStep start stride width len k).ValidFor len ∧
      (slideWindowAtStep start stride width len k).lo ≤
        (slideWindowAtStep start stride width len (k + 1)).lo) := by
  refine ⟨checkedSlideWindow_valid hwidth hlen,
          checkedSlideWindow_inI64_no_wrap hwidth hlen,
          checkedSlideWindow_exact_math hwidth hw0 hlen,
          checkedSlideWindow_eq_rem hwidth hlen,
          ?_,
          ?_⟩
  · intro i h1 h2
    have hi := checkedSlideWindow_index_in_bounds hwidth hlen h1 h2
    exact ⟨hi.1, hi.2.1, hi.2.2.1⟩
  · intro k
    exact ⟨(slideWindowAtStep_valid start stride width len hwidth hlen k).1,
           (slideWindowAtStep_monotone start stride width len hstride hwidth hlen k).1⟩

/-! ## Part 4: Fail-Closed Negative-Control Refutation Theorems (`¬ ...`) -/

/-- Negative Control 1: Unchecked 64-bit wrapping addition `INT64_MAX + 1` wraps to
    `INT64_MIN < 0`, violating non-negativity. -/
theorem neg_wrapping_add_overflows_negative :
    ¬ (0 ≤ wrapI64 (INT64_MAX + 1)) := by
  decide

/-- Negative Control 2: A naive wrapping window `{ lo := start, hi := wrapI64 (start + width) }`
    fails `ValidFor INT64_MAX` when `start = INT64_MAX - 5` and `width = 10`, whereas
    `checkedSlideWindow` stays valid and saturates to `INT64_MAX`. -/
theorem neg_naive_wrap_window_fails_valid :
    ¬ ({ lo := INT64_MAX - 5, hi := wrapI64 ((INT64_MAX - 5) + 10) : WindowBounds }.ValidFor
        INT64_MAX) := by
  unfold WindowBounds.ValidFor
  decide

/-- Negative Control 3: Clamping AFTER 64-bit signed wrapping collapses an overflowing
    positive window end to `0` instead of saturating to `len = INT64_MAX`, silently
    dropping the entire tail of the slice. -/
theorem neg_clamp_after_wrap_collapses_to_zero :
    ¬ (clampToLen (wrapI64 ((INT64_MAX - 10) + 100)) INT64_MAX = INT64_MAX) := by
  decide

/-- Negative Control 4: A naive signed-overflow bounds check `wrapI64 (start + width) ≤ len`
    is bypassed when `start + width` wraps negative (`start = INT64_MAX - 5, width = 10, len = 100`). -/
theorem neg_wrapping_bounds_check_bypass :
    ¬ (wrapI64 ((INT64_MAX - 5) + 10) ≤ 100 → (INT64_MAX - 5) + 10 ≤ 100) := by
  decide

/-- Negative Control 5: Naive wrapping subtraction `wrapI64 (center - radius)` in a centered
    window wraps around `INT64_MIN` to a huge positive integer, breaking `lo ≤ 0`. -/
theorem neg_wrapping_sub_underflows_positive :
    ¬ (wrapI64 ((INT64_MIN + 2) - 10) ≤ 0) := by
  decide

/-- Negative Control 6: Clamping only `hi` without clamping `lo` first violates `ValidFor len`
    (`lo ≤ hi`) when `start > len`. -/
theorem neg_unclamped_lo_breaks_order :
    ¬ ({ lo := 15, hi := clampToLen (15 + 4) 10 : WindowBounds }.ValidFor 10) := by
  unfold WindowBounds.ValidFor
  decide

/-- Negative Control 7: Unchecked wrapping stride advancement `wrapI64 (start + stride)`
    wraps backward from `INT64_MAX - 1`, violating monotone forward progress `start ≤ next`. -/
theorem neg_wrapping_stride_breaks_progress :
    ¬ (INT64_MAX - 1 ≤ wrapI64 ((INT64_MAX - 1) + 8)) := by
  decide

/-! ## Part 5: Executable `rfl` / `decide` Witnesses -/

/-- Witness 1: Normal in-bounds sliding window `[10, 35)` inside `len = 100`. -/
theorem witness_normal_window :
    checkedSlideWindow 10 25 100 = { lo := 10, hi := 35 } := rfl

/-- Witness 2: Window extending past `len` clamps cleanly to `[80, 100)`. -/
theorem witness_end_clamps_to_len :
    checkedSlideWindow 80 50 100 = { lo := 80, hi := 100 } := rfl

/-- Witness 3: Overflowing `start + width > INT64_MAX` saturates cleanly to `INT64_MAX`
    without wrapping negative. -/
theorem witness_int64_max_overflow_saturates :
    checkedSlideWindow (INT64_MAX - 5) 100 INT64_MAX =
      { lo := INT64_MAX - 5, hi := INT64_MAX } := rfl

/-- Witness 4: Negative `start` clamps to `0` before adding `width`. -/
theorem witness_negative_start_clamps_zero :
    checkedSlideWindow (-42) 15 100 = { lo := 0, hi := 15 } := rfl

/-- Witness 5: Intersection window preserves partial overlap from negative `start`. -/
theorem witness_intersect_negative_start_partial :
    checkedIntersectWindow (-10) 25 100 = { lo := 0, hi := 15 } := rfl

/-- Witness 6: Zero width yields empty window `[50, 50)`. -/
theorem witness_zero_width_empty :
    checkedSlideWindow 50 0 100 = { lo := 50, hi := 50 } := rfl

/-- Witness 7: Zero-length buffer yields `[0, 0)` even with huge `start` and `width`. -/
theorem witness_zero_len_empty :
    checkedSlideWindow INT64_MAX INT64_MAX 0 = { lo := 0, hi := 0 } := rfl

/-- Witness 8: Centered window with `radius = INT64_MAX` clamps both sides cleanly to `[0, 20)`. -/
theorem witness_centered_extreme_radius :
    checkedCenteredWindow 5 INT64_MAX 20 = { lo := 0, hi := 20 } := rfl

/-- Witness 9: Multi-step trajectory near `INT64_MAX` advances and saturates cleanly at `INT64_MAX`. -/
theorem witness_multi_step_near_int64_max :
    slideWindowAtStep (INT64_MAX - 10) 8 6 INT64_MAX 2 =
      { lo := INT64_MAX, hi := INT64_MAX } := rfl

/-- Witness 10: `checkedAddI64` explicitly rejects overflow with `none` and `satAddI64` saturates. -/
theorem witness_checked_and_sat_overflow :
    checkedAddI64 INT64_MAX 1 = none ∧ satAddI64 INT64_MAX 1 = INT64_MAX := by
  decide

/-! ## Part 6: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`) -/

/-- info: 'CheckedWindowBoundaryNoOverflowSound.checkedAddI64_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkedAddI64_no_wrap

/-- info: 'CheckedWindowBoundaryNoOverflowSound.satAddI64_inI64_no_wrap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms satAddI64_inI64_no_wrap

/-- info: 'CheckedWindowBoundaryNoOverflowSound.checkedSlideWindow_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms checkedSlideWindow_valid

/-- info: 'CheckedWindowBoundaryNoOverflowSound.checkedSlideWindow_inI64_no_wrap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms checkedSlideWindow_inI64_no_wrap

/-- info: 'CheckedWindowBoundaryNoOverflowSound.checkedSlideWindow_exact_math' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms checkedSlideWindow_exact_math

/-- info: 'CheckedWindowBoundaryNoOverflowSound.checkedSlideWindow_eq_rem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms checkedSlideWindow_eq_rem

/-- info: 'CheckedWindowBoundaryNoOverflowSound.checkedIntersectWindow_valid_and_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms checkedIntersectWindow_valid_and_exact

/-- info: 'CheckedWindowBoundaryNoOverflowSound.checkedCenteredWindow_valid_and_inI64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms checkedCenteredWindow_valid_and_inI64

/-- info: 'CheckedWindowBoundaryNoOverflowSound.slideWindowAtStep_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms slideWindowAtStep_valid

/-- info: 'CheckedWindowBoundaryNoOverflowSound.endToEnd_checkedWindowBoundaryNoOverflow_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms endToEnd_checkedWindowBoundaryNoOverflow_sound

end CheckedWindowBoundaryNoOverflowSound
