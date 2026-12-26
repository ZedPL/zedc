/-
  Wave 62 — FTLC Bounded Div/Mod-to-Select Folding & `FlagFlow` Lattice
  Elimination of Redundant `g_s1_bigint_active` Checks Soundness
  (`verify/lean/FtlcBoundedDivModSelectAndFlagFlowSound.lean`).

  NOTE ON SCOPE (per `CLAUDE_AUDIT L1`):
  This file is a standalone, zero-trust Lean 4.36 formal soundness proof of two
  closely coupled Stage 1 Low-ZIR optimization passes in `zedc`:

    1. **FTLC Bounded Div/Mod-to-Select Folding**:
       For any runtime divisor `c > 0` and dividend `x` proven to satisfy
       `0 ≤ x < 2 * c`:
         - `x mod c = select(x < c, x, x - c)`
         - `x div c = select(x < c, 0, 1)`
       We prove:
         (a) Exact equivalence for both Euclidean (`Int.ediv`/`Int.emod`) and
             truncating x86-64/RISC-V `idiv` (`Int.tdiv`/`Int.tmod`) semantics,
             including a proof that both semantics coincide on `0 ≤ x, 0 < c`.
         (b) Quotient/remainder reconstruction (`q * c + r = x`), exact output
             range preservation (`0 ≤ r < c`, `0 ≤ q ≤ 1`), and absence of
             `#divByZero` traps.
         (c) Speculative `i64` subtraction safety: because branchless `select`
             (`cmovcc`/`csel`) evaluates `x - c` unconditionally before
             selecting, we prove `x - c ∈ [-c, c - 1] ⊆ [I64_MIN, I64_MAX]`
             whenever `0 ≤ x < 2 * c` and `0 < c ≤ I64_MAX`, plus overflow-free
             `2 * c` bound verification when `c ≤ I64_MAX / 2`.
         (d) Modular butterfly & NTT corollaries (`0 ≤ a, b < c` implies
             `0 ≤ a + b < 2 * c` and `0 ≤ a - b + c < 2 * c`), plus single-arm
             specializations (`0 ≤ x < c` and `c ≤ x < 2 * c`).
         (e) SSA IR block-level rewrite soundness, dominator guard narrowing
             soundness, and fail-closed rejection (`@cryptosafe`, checked
             BigInt ops, missing lower/upper/divisor proofs).

    2. **`FlagFlow` (`Top / Clear / Set / Unknown`) Lattice Elimination of
       Redundant `g_s1_bigint_active` Checks**:
       Models the runtime BigInt active reference counter `g_s1_bigint_active`
       (`Nat`, where `0` means no BigInt is currently live) and the four-point
       forward dataflow lattice `FlagFlow := Top | Clear | Set | Unknown`.
       We prove:
         (a) Complete lattice axioms (partial order, least upper bound `join`,
             greatest lower bound `meet`, `Top` identity, `Unknown` absorbing
             element, monotonicity, and finite height = 2).
         (b) Soundness of concretization `FlagFlow.models`, monotonic transfer
             functions for all IR operations (`pureScalar`, `checkedIntOp`,
             `bigintAlloc`, `bigintDrop`, `intDupGuard`, `intDropGuard`,
             `bigintFreeCall`, `opaqueCall`), and branch edge refinements
             (`refineZero` / `refineNonZero`).
         (c) Constructive Kildall fixed-point iteration (`iterateCfg`) with
             proven convergence to a post-fixpoint in `≤ 2 * numBlocks` rounds.
         (d) Multi-step CFG trace invariance: every reachable execution state
             at block `b` satisfies `(env b).models active`.
         (e) End-to-end soundness of eliminating `g_s1_bigint_active == 0`
             branches and `IR_INT_RC_GUARD` (`s1_int_dup`/`s1_int_drop`) calls
             on `Clear` paths, folding always-active branches on `Set` paths,
             and failing closed on `Unknown` paths and `@cryptosafe` functions.

    3. **Combined FTLC + `FlagFlow` Pipeline Composition** and **11 Concrete
       Counterexample Refutation Theorems** demonstrating why buggy/unsound
       variants fail (missing `< 2*c`, negative dividend, `c = 0`, `c < 0`,
       `≤` vs `<` off-by-one, `i64` wraparound in `2*c` or `x - c`, optimistic
       `Clear ⊔ Set = Clear`, `bigintDrop` staying `Set`, opaque call preserving
       `Clear`, uniterated loop backedge, and `@cryptosafe` bypass).

  Aligned with Stage 1 driver modules:
    - `zed/selfhost/stage1_driver/ir_opt_int_range_guards.zed`
    - `zed/selfhost/stage1_driver/ir_opt_bigint_elim.zed`
    - `zed/selfhost/stage1_driver/ir_opt_v11_cmov_ifconv_and_div.zed`
    - `zed/selfhost/stage1_driver/ir_opt_montgomery_ntt_sr.zed`
    - `zed/selfhost/stage1_driver/rt_shim.c` (`g_s1_bigint_active`)

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib imports).
  Zero trust assumptions: zero `sorry`, zero `admit`, zero `axiom`, zero
  `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`, zero
  `native_decide`, zero `Lean.ofReduceBool`. Verified under
  `lean --trust=0 -DwarningAsError=true` and `leanchecker --fresh`.
-/

namespace ZedVerify.FtlcBoundedDivModSelectAndFlagFlowSound

/-! ## 1. Core Constants, Signed `i64` / `safe_i62` Bounds, and `IntRange` Lattice -/

/-- Minimum signed 64-bit two's-complement integer (`-2^63`). -/
def I64_MIN : Int := -9223372036854775808

/-- Maximum signed 64-bit two's-complement integer (`2^63 - 1`). -/
def I64_MAX : Int := 9223372036854775807

/-- Maximum safe unboxed `i62` magnitude (`BI_K[#safe] = 2^62 - 1`),
    matching `ir_opt_bigint_elim_facts.zed` and `ir_opt_int_range_guards.zed`. -/
def SAFE_I62_MAX : Int := 4611686018427387903

/-- Maximum divisor `c` for which `2 * c` is guaranteed to fit in signed `i64`. -/
def HALF_I64_MAX : Int := 4611686018427387903

/-- Predicate: `x` fits in signed 64-bit two's-complement integer range. -/
def inI64 (x : Int) : Prop := I64_MIN ≤ x ∧ x ≤ I64_MAX

/-- Decidable check for signed `i64` containment. -/
def inI64Bool (x : Int) : Bool := decide (I64_MIN ≤ x) && decide (x ≤ I64_MAX)

/-- Decidable check for `in_safe_i62(lo, hi)` mirroring `ir_opt_bigint_elim_facts.zed`. -/
def inSafeI62 (lo hi : Int) : Bool :=
  decide (-SAFE_I62_MAX ≤ lo) && decide (lo ≤ hi) && decide (hi ≤ SAFE_I62_MAX)

theorem inI64Bool_iff (x : Int) : inI64Bool x = true ↔ inI64 x := by
  simp [inI64Bool, inI64, Bool.and_eq_true, decide_eq_true_eq]

theorem inSafeI62_iff (lo hi : Int) :
    inSafeI62 lo hi = true ↔ (-SAFE_I62_MAX ≤ lo ∧ lo ≤ hi ∧ hi ≤ SAFE_I62_MAX) := by
  simp [inSafeI62, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem safeI62_implies_inI64 (lo hi x : Int)
    (hsafe : inSafeI62 lo hi = true) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    inI64 x := by
  rw [inSafeI62_iff] at hsafe
  unfold inI64 I64_MIN I64_MAX
  unfold SAFE_I62_MAX at hsafe
  omega

/-- Inclusive signed integer interval with optional open endpoints, mirroring
    `FullRange` / `IntRange` in `ir_opt_int_range_guards.zed`. -/
structure IntRange where
  lo : Int
  hi : Int
  loOpen : Bool := false
  hiOpen : Bool := false
  deriving DecidableEq, Repr

/-- Exact semantic membership of integer `x` in interval `r`. -/
def IntRange.contains (r : IntRange) (x : Int) : Bool :=
  (r.loOpen || decide (r.lo ≤ x)) && (r.hiOpen || decide (x ≤ r.hi))

/-- Closed interval constructor `[lo..=hi]`. -/
def IntRange.closed (lo hi : Int) : IntRange :=
  { lo := lo, hi := hi, loOpen := false, hiOpen := false }

/-- Unbounded interval `(-∞, +∞)`. -/
def IntRange.unbounded : IntRange :=
  { lo := I64_MIN, hi := I64_MAX, loOpen := true, hiOpen := true }

/-- Exact interval inclusion `src ⊆ tgt`. -/
def IntRange.subrange (src tgt : IntRange) : Bool :=
  (tgt.loOpen || (!src.loOpen && decide (tgt.lo ≤ src.lo))) &&
  (tgt.hiOpen || (!src.hiOpen && decide (src.hi ≤ tgt.hi)))

/-- Interval join (over-approximating least upper bound). -/
def IntRange.join (a b : IntRange) : IntRange :=
  { lo := if a.lo ≤ b.lo then a.lo else b.lo
    hi := if a.hi ≥ b.hi then a.hi else b.hi
    loOpen := a.loOpen || b.loOpen
    hiOpen := a.hiOpen || b.hiOpen }

/-- Interval meet (narrowing intersection used by dominator branch guards). -/
def IntRange.meet (a b : IntRange) : IntRange :=
  { lo := if a.loOpen then b.lo else if b.loOpen then a.lo else if a.lo ≥ b.lo then a.lo else b.lo
    hi := if a.hiOpen then b.hi else if b.hiOpen then a.hi else if a.hi ≤ b.hi then a.hi else b.hi
    loOpen := a.loOpen && b.loOpen
    hiOpen := a.hiOpen && b.hiOpen }

/-- `true` iff `r` provably implies `0 ≤ x`. -/
def IntRange.isNonNeg (r : IntRange) : Bool :=
  !r.loOpen && decide (0 ≤ r.lo)

/-- `true` iff `r` provably implies `0 < x`. -/
def IntRange.isStrictlyPos (r : IntRange) : Bool :=
  !r.loOpen && decide (0 < r.lo)

/-- `true` iff `r` provably implies `x ≠ 0`. -/
def IntRange.excludesZero (r : IntRange) : Bool :=
  (!r.loOpen && decide (0 < r.lo)) || (!r.hiOpen && decide (r.hi < 0))

theorem IntRange.contains_iff (r : IntRange) (x : Int) :
    r.contains x = true ↔
      (r.loOpen = true ∨ r.lo ≤ x) ∧ (r.hiOpen = true ∨ x ≤ r.hi) := by
  simp [IntRange.contains, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

theorem IntRange.closed_contains_iff (lo hi x : Int) :
    (IntRange.closed lo hi).contains x = true ↔ lo ≤ x ∧ x ≤ hi := by
  simp [IntRange.closed, IntRange.contains_iff]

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
  · rcases hlo with hopen | ⟨hclosed, hle⟩
    · exact Or.inl hopen
    · rcases hxlo with hso | hxle
      · rw [hclosed] at hso; cases hso
      · exact Or.inr (Int.le_trans hle hxle)
  · rcases hhi with hopen | ⟨hclosed, hle⟩
    · exact Or.inl hopen
    · rcases hxhi with hso | hxle
      · rw [hclosed] at hso; cases hso
      · exact Or.inr (Int.le_trans hxle hle)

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

theorem IntRange.meet_sound (a b : IntRange) (x : Int)
    (ha : a.contains x = true) (hb : b.contains x = true) :
    (a.meet b).contains x = true := by
  rw [IntRange.contains_iff] at ha hb ⊢
  rcases ha with ⟨halo, hahi⟩
  rcases hb with ⟨hblo, hbhi⟩
  simp only [IntRange.meet, Bool.and_eq_true]
  constructor
  · cases hao : a.loOpen <;> cases hbo : b.loOpen
    · simp only [Bool.false_eq_true, ↓reduceIte, false_and, false_or]
      rw [hao] at halo; rw [hbo] at hblo
      rcases halo with h | halo'
      · cases h
      · rcases hblo with h | hblo'
        · cases h
        · split <;> omega
    · simp only [Bool.false_eq_true, ↓reduceIte, and_true, false_or]
      rw [hao] at halo
      rcases halo with h | halo'
      · cases h
      · exact halo'
    · simp only [↓reduceIte, Bool.false_eq_true, and_false, false_or]
      rw [hbo] at hblo
      rcases hblo with h | hblo'
      · cases h
      · exact hblo'
    · exact Or.inl ⟨rfl, rfl⟩
  · cases hae : a.hiOpen <;> cases hbe : b.hiOpen
    · simp only [Bool.false_eq_true, ↓reduceIte, false_and, false_or]
      rw [hae] at hahi; rw [hbe] at hbhi
      rcases hahi with h | hahi'
      · cases h
      · rcases hbhi with h | hbhi'
        · cases h
        · split <;> omega
    · simp only [Bool.false_eq_true, ↓reduceIte, and_true, false_or]
      rw [hae] at hahi
      rcases hahi with h | hahi'
      · cases h
      · exact hahi'
    · simp only [↓reduceIte, Bool.false_eq_true, and_false, false_or]
      rw [hbe] at hbhi
      rcases hbhi with h | hbhi'
      · cases h
      · exact hbhi'
    · exact Or.inl ⟨rfl, rfl⟩

theorem IntRange.isNonNeg_sound (r : IntRange) (x : Int)
    (hnn : r.isNonNeg = true) (hmem : r.contains x = true) : 0 ≤ x := by
  rw [IntRange.contains_iff] at hmem
  simp [IntRange.isNonNeg, Bool.and_eq_true, decide_eq_true_eq] at hnn
  rcases hnn with ⟨hclosed, hge⟩
  rcases hmem.1 with hopen | hle
  · rw [hclosed] at hopen; cases hopen
  · omega

theorem IntRange.isStrictlyPos_sound (r : IntRange) (x : Int)
    (hpos : r.isStrictlyPos = true) (hmem : r.contains x = true) : 0 < x := by
  rw [IntRange.contains_iff] at hmem
  simp [IntRange.isStrictlyPos, Bool.and_eq_true, decide_eq_true_eq] at hpos
  rcases hpos with ⟨hclosed, hgt⟩
  rcases hmem.1 with hopen | hle
  · rw [hclosed] at hopen; cases hopen
  · omega

theorem IntRange.excludesZero_sound (r : IntRange) (x : Int)
    (hex : r.excludesZero = true) (hmem : r.contains x = true) : x ≠ 0 := by
  rw [IntRange.contains_iff] at hmem
  simp [IntRange.excludesZero, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hex
  rcases hex with ⟨hclosed, hgt⟩ | ⟨hclosed, hlt⟩
  · rcases hmem.1 with hopen | hle
    · rw [hclosed] at hopen; cases hopen
    · omega
  · rcases hmem.2 with hopen | hle
    · rw [hclosed] at hopen; cases hopen
    · omega

/-! ## 2. Checked Division/Modulo Semantics & Equivalence of Euclidean and Truncating Div/Mod -/

/-- Runtime result of integer division or modulo, modeling Zed's `#divByZero` trap. -/
inductive DivModResult where
  | ok (v : Int)
  | divByZeroTrap
  deriving DecidableEq, Repr

/-- Checked Euclidean division. -/
def checkedEDiv (x c : Int) : DivModResult :=
  if c = 0 then .divByZeroTrap else .ok (Int.ediv x c)

/-- Checked Euclidean modulo. -/
def checkedEMod (x c : Int) : DivModResult :=
  if c = 0 then .divByZeroTrap else .ok (Int.emod x c)

/-- Checked truncating division (matching x86-64 `cqo; idiv` / RISC-V `div`). -/
def checkedTDiv (x c : Int) : DivModResult :=
  if c = 0 then .divByZeroTrap else .ok (Int.tdiv x c)

/-- Checked truncating remainder (matching x86-64 `idiv` `rdx` / RISC-V `rem`). -/
def checkedTMod (x c : Int) : DivModResult :=
  if c = 0 then .divByZeroTrap else .ok (Int.tmod x c)

/-- Fundamental coincidence theorem: for non-negative dividend `0 ≤ x` and
    strictly positive divisor `0 < c`, Euclidean `ediv`/`emod` and truncating
    `tdiv`/`tmod` agree identically. -/
theorem ediv_eq_tdiv_of_nonneg_pos (x c : Int) (hx : 0 ≤ x) (hc : 0 < c) :
    Int.ediv x c = Int.tdiv x c := by
  cases x with
  | ofNat m =>
    cases c with
    | ofNat n => rfl
    | negSucc n => omega
  | negSucc m => omega

theorem emod_eq_tmod_of_nonneg_pos (x c : Int) (hx : 0 ≤ x) (hc : 0 < c) :
    Int.emod x c = Int.tmod x c := by
  cases x with
  | ofNat m =>
    cases c with
    | ofNat n => rfl
    | negSucc n => omega
  | negSucc m => omega

theorem checkedEDiv_eq_checkedTDiv_of_nonneg_pos (x c : Int) (hx : 0 ≤ x) (hc : 0 < c) :
    checkedEDiv x c = checkedTDiv x c := by
  have hne : c ≠ 0 := by omega
  simp [checkedEDiv, checkedTDiv, hne, ediv_eq_tdiv_of_nonneg_pos x c hx hc]

theorem checkedEMod_eq_checkedTMod_of_nonneg_pos (x c : Int) (hx : 0 ≤ x) (hc : 0 < c) :
    checkedEMod x c = checkedTMod x c := by
  have hne : c ≠ 0 := by omega
  simp [checkedEMod, checkedTMod, hne, emod_eq_tmod_of_nonneg_pos x c hx hc]

/-! ## 3. FTLC Bounded Div/Mod-to-Select Folding: Core Mathematical Soundness -/

/-- Branchless integer select (`IR[#select]` / `cmovcc` / `csel`).
    Evaluates both arms and selects `tVal` if `cond = true`, else `fVal`. -/
def selectInt (cond : Bool) (tVal fVal : Int) : Int :=
  if cond then tVal else fVal

/-- FTLC folded bounded modulo: `select(x < c, x, x - c)`. -/
def foldMod (x c : Int) : Int :=
  selectInt (decide (x < c)) x (x - c)

/-- FTLC folded bounded division: `select(x < c, 0, 1)`. -/
def foldDiv (x c : Int) : Int :=
  selectInt (decide (x < c)) 0 1

/-- Core FTLC bounded modulo soundness (Euclidean):
    For any runtime `c > 0` and `0 ≤ x < 2 * c`,
    `Int.emod x c = select(x < c, x, x - c)`. -/
theorem bounded_emod_eq_select (x c : Int) (_hc : 0 < c) (hx0 : 0 ≤ x) (hx2c : x < 2 * c) :
    Int.emod x c = foldMod x c := by
  unfold foldMod selectInt
  by_cases hlt : x < c
  · simp only [hlt, decide_true, ↓reduceIte]
    exact Int.emod_eq_of_lt hx0 hlt
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hsub0 : 0 ≤ x - c := by omega
    have hsublt : x - c < c := by omega
    have h1 : ((x - c) + c).emod c = (x - c).emod c := Int.add_emod_right (x - c) c
    have h2 : (x - c) + c = x := by omega
    rw [h2] at h1
    rw [h1]
    exact Int.emod_eq_of_lt hsub0 hsublt

/-- Core FTLC bounded division soundness (Euclidean):
    For any runtime `c > 0` and `0 ≤ x < 2 * c`,
    `Int.ediv x c = select(x < c, 0, 1)`. -/
theorem bounded_ediv_eq_select (x c : Int) (hc : 0 < c) (hx0 : 0 ≤ x) (hx2c : x < 2 * c) :
    Int.ediv x c = foldDiv x c := by
  unfold foldDiv selectInt
  by_cases hlt : x < c
  · simp only [hlt, decide_true, ↓reduceIte]
    exact Int.ediv_eq_zero_of_lt hx0 hlt
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hmod : x.emod c = x - c := by
      have h := bounded_emod_eq_select x c hc hx0 hx2c
      unfold foldMod selectInt at h
      simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      exact h
    have hdm : c * x.ediv c + x.emod c = x := by rw [Int.mul_comm]; exact Int.ediv_mul_add_emod x c
    rw [hmod] at hdm
    have hmul : c * x.ediv c = c * 1 := by omega
    exact Int.eq_of_mul_eq_mul_left (by omega : c ≠ 0) hmul

/-- Core FTLC bounded modulo soundness (truncating x86-64/RISC-V `idiv`). -/
theorem bounded_tmod_eq_select (x c : Int) (hc : 0 < c) (hx0 : 0 ≤ x) (hx2c : x < 2 * c) :
    Int.tmod x c = foldMod x c := by
  rw [← emod_eq_tmod_of_nonneg_pos x c hx0 hc]
  exact bounded_emod_eq_select x c hc hx0 hx2c

/-- Core FTLC bounded division soundness (truncating x86-64/RISC-V `idiv`). -/
theorem bounded_tdiv_eq_select (x c : Int) (hc : 0 < c) (hx0 : 0 ≤ x) (hx2c : x < 2 * c) :
    Int.tdiv x c = foldDiv x c := by
  rw [← ediv_eq_tdiv_of_nonneg_pos x c hx0 hc]
  exact bounded_ediv_eq_select x c hc hx0 hx2c

/-- Checked Euclidean modulo equals `.ok (foldMod x c)` (trap-free!). -/
theorem bounded_checkedEMod_eq_ok_select (x c : Int)
    (hc : 0 < c) (hx0 : 0 ≤ x) (hx2c : x < 2 * c) :
    checkedEMod x c = .ok (foldMod x c) := by
  have hne : c ≠ 0 := by omega
  simp [checkedEMod, hne, bounded_emod_eq_select x c hc hx0 hx2c]

/-- Checked Euclidean division equals `.ok (foldDiv x c)` (trap-free!). -/
theorem bounded_checkedEDiv_eq_ok_select (x c : Int)
    (hc : 0 < c) (hx0 : 0 ≤ x) (hx2c : x < 2 * c) :
    checkedEDiv x c = .ok (foldDiv x c) := by
  have hne : c ≠ 0 := by omega
  simp [checkedEDiv, hne, bounded_ediv_eq_select x c hc hx0 hx2c]

/-- Checked truncating modulo equals `.ok (foldMod x c)` (trap-free!). -/
theorem bounded_checkedTMod_eq_ok_select (x c : Int)
    (hc : 0 < c) (hx0 : 0 ≤ x) (hx2c : x < 2 * c) :
    checkedTMod x c = .ok (foldMod x c) := by
  rw [← checkedEMod_eq_checkedTMod_of_nonneg_pos x c hx0 hc]
  exact bounded_checkedEMod_eq_ok_select x c hc hx0 hx2c

/-- Checked truncating division equals `.ok (foldDiv x c)` (trap-free!). -/
theorem bounded_checkedTDiv_eq_ok_select (x c : Int)
    (hc : 0 < c) (hx0 : 0 ≤ x) (hx2c : x < 2 * c) :
    checkedTDiv x c = .ok (foldDiv x c) := by
  rw [← checkedEDiv_eq_checkedTDiv_of_nonneg_pos x c hx0 hc]
  exact bounded_checkedEDiv_eq_ok_select x c hc hx0 hx2c

/-- Division-remainder reconstruction identity for folded select ops:
    `foldDiv x c * c + foldMod x c = x`. -/
theorem foldDiv_mul_add_foldMod (x c : Int) :
    foldDiv x c * c + foldMod x c = x := by
  unfold foldDiv foldMod selectInt
  by_cases hlt : x < c
  · simp [hlt]
  · simp [hlt]; omega

/-- Exact output range of `foldMod`: `0 ≤ foldMod x c < c`. -/
theorem foldMod_bounds (x c : Int) (_hc : 0 < c) (hx0 : 0 ≤ x) (hx2c : x < 2 * c) :
    0 ≤ foldMod x c ∧ foldMod x c < c := by
  unfold foldMod selectInt
  by_cases hlt : x < c
  · simp [hlt]; omega
  · simp [hlt]; omega

/-- Exact output range of `foldDiv`: `0 ≤ foldDiv x c ≤ 1`. -/
theorem foldDiv_bounds (x c : Int) :
    0 ≤ foldDiv x c ∧ foldDiv x c ≤ 1 := by
  unfold foldDiv selectInt
  by_cases hlt : x < c
  · simp [hlt]
  · simp [hlt]

/-- Tight specialization when `0 ≤ x < c`: `foldMod x c = x` and `foldDiv x c = 0`. -/
theorem foldMod_of_lt (x c : Int) (hlt : x < c) : foldMod x c = x := by
  unfold foldMod selectInt
  simp [hlt]

theorem foldDiv_of_lt (x c : Int) (hlt : x < c) : foldDiv x c = 0 := by
  unfold foldDiv selectInt
  simp [hlt]

/-- Tight specialization when `c ≤ x < 2 * c`: `foldMod x c = x - c` and `foldDiv x c = 1`. -/
theorem foldMod_of_ge (x c : Int) (hge : c ≤ x) : foldMod x c = x - c := by
  unfold foldMod selectInt
  have hnot : ¬ (x < c) := by omega
  simp [hnot]

theorem foldDiv_of_ge (x c : Int) (hge : c ≤ x) : foldDiv x c = 1 := by
  unfold foldDiv selectInt
  have hnot : ¬ (x < c) := by omega
  simp [hnot]

/-! ## 4. Speculative `i64` Overflow Safety & Modular Butterfly Corollaries -/

/-- Speculative subtraction safety: in branchless `select(x < c, x, x - c)`,
    hardware (`cmovcc`/`csel`) evaluates `x - c` unconditionally even when
    `x < c`. Whenever `0 ≤ x < 2 * c` and `0 < c ≤ I64_MAX`, `x - c` lies in
    `[-c, c - 1] ⊆ [I64_MIN, I64_MAX]` and NEVER overflows signed `i64`. -/
theorem speculative_sub_inI64 (x c : Int)
    (hc0 : 0 < c) (hcMax : c ≤ I64_MAX) (hx0 : 0 ≤ x) (hx2c : x < 2 * c) :
    inI64 (x - c) := by
  unfold inI64 I64_MIN I64_MAX at *
  omega

/-- Speculative subtraction stays within `safe_i62` when `0 < c ≤ SAFE_I62_MAX`. -/
theorem speculative_sub_inSafeI62 (x c : Int)
    (_hc0 : 0 < c) (hcMax : c ≤ SAFE_I62_MAX) (hx0 : 0 ≤ x) (hx2c : x < 2 * c) :
    -SAFE_I62_MAX ≤ x - c ∧ x - c ≤ SAFE_I62_MAX := by
  omega

/-- `2 * c` computation is overflow-free in signed `i64` whenever `0 < c ≤ HALF_I64_MAX`. -/
theorem two_mul_c_inI64 (c : Int) (hc0 : 0 < c) (hcHalf : c ≤ HALF_I64_MAX) :
    inI64 (2 * c) := by
  unfold inI64 I64_MIN I64_MAX HALF_I64_MAX at *
  omega

/-- Resulting `foldMod x c` fits in `i64` whenever `c ≤ I64_MAX`. -/
theorem foldMod_inI64 (x c : Int)
    (hc0 : 0 < c) (hcMax : c ≤ I64_MAX) (hx0 : 0 ≤ x) (hx2c : x < 2 * c) :
    inI64 (foldMod x c) := by
  have hb := foldMod_bounds x c hc0 hx0 hx2c
  unfold inI64 I64_MIN I64_MAX at *
  omega

/-- Resulting `foldDiv x c` always fits in `safe_i62` and `i64`. -/
theorem foldDiv_inI64 (x c : Int) : inI64 (foldDiv x c) := by
  have hb := foldDiv_bounds x c
  unfold inI64 I64_MIN I64_MAX
  omega

/-- Modular addition butterfly corollary (NTT / Montgomery / ring buffer):
    If `0 ≤ a < c` and `0 ≤ b < c`, then `0 ≤ a + b < 2 * c`, so
    `(a + b) mod c = foldMod (a + b) c` and `(a + b) div c = foldDiv (a + b) c`. -/
theorem modular_add_butterfly_mod (a b c : Int)
    (ha0 : 0 ≤ a) (hac : a < c) (hb0 : 0 ≤ b) (hbc : b < c) :
    Int.emod (a + b) c = foldMod (a + b) c := by
  have hc : 0 < c := by omega
  exact bounded_emod_eq_select (a + b) c hc (by omega) (by omega)

theorem modular_add_butterfly_div (a b c : Int)
    (ha0 : 0 ≤ a) (hac : a < c) (hb0 : 0 ≤ b) (hbc : b < c) :
    Int.ediv (a + b) c = foldDiv (a + b) c := by
  have hc : 0 < c := by omega
  exact bounded_ediv_eq_select (a + b) c hc (by omega) (by omega)

/-- Modular subtraction butterfly corollary:
    If `0 ≤ a < c` and `0 ≤ b < c`, then `0 ≤ a - b + c < 2 * c`, so
    `(a - b + c) mod c = foldMod (a - b + c) c` and equals `Int.emod (a - b) c`. -/
theorem modular_sub_butterfly_mod (a b c : Int)
    (ha0 : 0 ≤ a) (hac : a < c) (hb0 : 0 ≤ b) (hbc : b < c) :
    Int.emod (a - b) c = foldMod (a - b + c) c := by
  have hc : 0 < c := by omega
  have hmod : Int.emod (a - b) c = Int.emod (a - b + c) c := (Int.add_emod_right (a - b) c).symm
  rw [hmod]
  exact bounded_emod_eq_select (a - b + c) c hc (by omega) (by omega)

/-- Ring-buffer step corollary: if `0 ≤ idx < c` and `0 ≤ step ≤ c`,
    then `0 ≤ idx + step < 2 * c`, so `(idx + step) mod c = foldMod (idx + step) c`. -/
theorem ring_buffer_step_mod (idx step c : Int)
    (hi0 : 0 ≤ idx) (hic : idx < c) (hs0 : 0 ≤ step) (hsc : step ≤ c) :
    Int.emod (idx + step) c = foldMod (idx + step) c := by
  have hc : 0 < c := by omega
  exact bounded_emod_eq_select (idx + step) c hc (by omega) (by omega)

/-! ## 5. Dominator Branch-Guard Narrowing & Symbolic Relational Bounds (`BoundsEnv`) -/

abbrev RegId := Nat

/-- Relational bounds facts tracked by FTLC range/guard analysis alongside
    constant intervals (`IntRange`). -/
inductive RelFact where
  | nonNeg (v : RegId)
  | strictlyPos (v : RegId)
  | leMaxI64 (v : RegId)
  | ltReg (x c : RegId)          -- `x < c`
  | ltTwoMul (x c : RegId)       -- `x < 2 * c`
  deriving DecidableEq, Repr

/-- Register valuation mapping SSA register IDs to concrete mathematical integers. -/
abbrev RegEnv := RegId → Int

/-- Semantics of a single relational fact under valuation `ρ`. -/
def RelFact.holds (f : RelFact) (ρ : RegEnv) : Prop :=
  match f with
  | .nonNeg v      => 0 ≤ ρ v
  | .strictlyPos v => 0 < ρ v
  | .leMaxI64 v    => ρ v ≤ I64_MAX
  | .ltReg x c     => ρ x < ρ c
  | .ltTwoMul x c  => ρ x < 2 * ρ c

/-- Combined static bounds environment: per-register interval + list of
    proven relational facts. -/
structure BoundsEnv where
  ranges : RegId → IntRange
  rels : List RelFact

/-- Soundness predicate: concrete valuation `ρ` satisfies every interval and
    every relational fact in `benv`. -/
def BoundsEnv.models (benv : BoundsEnv) (ρ : RegEnv) : Prop :=
  (∀ r : RegId, (benv.ranges r).contains (ρ r) = true) ∧
  (∀ f : RelFact, f ∈ benv.rels → f.holds ρ)

/-- Checks whether `benv` proves `0 ≤ x` (via interval or relational fact). -/
def BoundsEnv.provesNonNeg (benv : BoundsEnv) (x : RegId) : Bool :=
  (benv.ranges x).isNonNeg || (benv.rels.contains (.nonNeg x))

/-- Checks whether `benv` proves `0 < c` (via interval or relational fact). -/
def BoundsEnv.provesPos (benv : BoundsEnv) (c : RegId) : Bool :=
  (benv.ranges c).isStrictlyPos || (benv.rels.contains (.strictlyPos c))

/-- Checks whether `benv` proves `c ≤ I64_MAX` (via interval or relational fact). -/
def BoundsEnv.provesLeI64Max (benv : BoundsEnv) (c : RegId) : Bool :=
  (!(benv.ranges c).hiOpen && decide ((benv.ranges c).hi ≤ I64_MAX)) ||
  (benv.rels.contains (.leMaxI64 c))

/-- Checks whether `benv` proves `x < 2 * c`:
    either directly via `.ltTwoMul x c`, via `.ltReg x c` (when `0 < c`), or
    via concrete intervals `x.hi < 2 * c.lo` (with closed endpoints). -/
def BoundsEnv.provesLtTwoMul (benv : BoundsEnv) (x c : RegId) : Bool :=
  benv.rels.contains (.ltTwoMul x c) ||
  (benv.rels.contains (.ltReg x c) && benv.provesPos c) ||
  (!(benv.ranges x).hiOpen && !(benv.ranges c).loOpen &&
    decide ((benv.ranges x).hi < 2 * (benv.ranges c).lo))

theorem BoundsEnv.provesNonNeg_sound (benv : BoundsEnv) (ρ : RegEnv) (x : RegId)
    (hmod : benv.models ρ) (hp : benv.provesNonNeg x = true) :
    0 ≤ ρ x := by
  simp [BoundsEnv.provesNonNeg, Bool.or_eq_true] at hp
  rcases hp with hrg | hrel
  · exact IntRange.isNonNeg_sound (benv.ranges x) (ρ x) hrg (hmod.1 x)
  · have hmem : RelFact.nonNeg x ∈ benv.rels := by
      simpa [List.elem_eq_mem] using hrel
    exact hmod.2 (.nonNeg x) hmem

theorem BoundsEnv.provesPos_sound (benv : BoundsEnv) (ρ : RegEnv) (c : RegId)
    (hmod : benv.models ρ) (hp : benv.provesPos c = true) :
    0 < ρ c := by
  simp [BoundsEnv.provesPos, Bool.or_eq_true] at hp
  rcases hp with hrg | hrel
  · exact IntRange.isStrictlyPos_sound (benv.ranges c) (ρ c) hrg (hmod.1 c)
  · have hmem : RelFact.strictlyPos c ∈ benv.rels := by
      simpa [List.elem_eq_mem] using hrel
    exact hmod.2 (.strictlyPos c) hmem

theorem BoundsEnv.provesLeI64Max_sound (benv : BoundsEnv) (ρ : RegEnv) (c : RegId)
    (hmod : benv.models ρ) (hp : benv.provesLeI64Max c = true) :
    ρ c ≤ I64_MAX := by
  simp [BoundsEnv.provesLeI64Max, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
  rcases hp with ⟨hclosed, hle⟩ | hrel
  · have hc := hmod.1 c
    rw [IntRange.contains_iff] at hc
    rcases hc.2 with hopen | hxle
    · rw [hclosed] at hopen; cases hopen
    · exact Int.le_trans hxle hle
  · have hmem : RelFact.leMaxI64 c ∈ benv.rels := by
      simpa [List.elem_eq_mem] using hrel
    exact hmod.2 (.leMaxI64 c) hmem

theorem BoundsEnv.provesLtTwoMul_sound (benv : BoundsEnv) (ρ : RegEnv) (x c : RegId)
    (hmod : benv.models ρ) (hp : benv.provesLtTwoMul x c = true) :
    ρ x < 2 * ρ c := by
  simp only [BoundsEnv.provesLtTwoMul, Bool.or_eq_true, Bool.and_eq_true] at hp
  rcases hp with (h2 | ⟨hlt, hpos⟩) | ⟨⟨hxclosed, hcclosed⟩, hdec⟩
  · have hmem : RelFact.ltTwoMul x c ∈ benv.rels := by
      simpa [List.elem_eq_mem] using h2
    exact hmod.2 (.ltTwoMul x c) hmem
  · have hmem : RelFact.ltReg x c ∈ benv.rels := by
      simpa [List.elem_eq_mem] using hlt
    have hxc : ρ x < ρ c := hmod.2 (.ltReg x c) hmem
    have hcpos : 0 < ρ c := benv.provesPos_sound ρ c hmod hpos
    omega
  · have hlt : (benv.ranges x).hi < 2 * (benv.ranges c).lo := of_decide_eq_true hdec
    have hx := hmod.1 x
    have hc := hmod.1 c
    rw [IntRange.contains_iff] at hx hc
    have hxcl : (benv.ranges x).hiOpen = false := by
      cases h : (benv.ranges x).hiOpen
      · rfl
      · simp [h] at hxclosed
    have hccl : (benv.ranges c).loOpen = false := by
      cases h : (benv.ranges c).loOpen
      · rfl
      · simp [h] at hcclosed
    rcases hx.2 with hxo | hxle
    · rw [hxcl] at hxo; cases hxo
    · rcases hc.1 with hco | hcle
      · rw [hccl] at hco; cases hco
      · omega

/-- Dominator branch-guard narrowing for `ir_opt_int_range_guards.zed`:
    models narrowing an interval `r` by a dominating signed comparison
    `v < bnd`, `v ≤ bnd`, `v > bnd`, `v ≥ bnd`, or unsigned `v <u bnd`. -/
inductive DomGuard where
  | uBelow (bnd : Int)     -- `0 ≤ v ∧ v ≤ bnd` (from `v <u bnd+1` or `v ≤u bnd`)
  | sLo (bnd : Int)        -- `bnd ≤ v`
  | sHi (bnd : Int)        -- `v ≤ bnd`
  deriving DecidableEq, Repr

/-- Semantics of a dominating guard on integer value `val`. -/
def DomGuard.holds (g : DomGuard) (val : Int) : Prop :=
  match g with
  | .uBelow bnd => 0 ≤ val ∧ val ≤ bnd
  | .sLo bnd    => bnd ≤ val
  | .sHi bnd    => val ≤ bnd

/-- Narrowing interval `r` by guard `g`, matching `query_guard` in
    `ir_opt_int_range_guards.zed`. -/
def DomGuard.narrow (g : DomGuard) (r : IntRange) : IntRange :=
  match g with
  | .uBelow bnd => r.meet (IntRange.closed 0 bnd)
  | .sLo bnd    => r.meet { lo := bnd, hi := I64_MAX, loOpen := false, hiOpen := true }
  | .sHi bnd    => r.meet { lo := I64_MIN, hi := bnd, loOpen := true, hiOpen := false }

theorem DomGuard.narrow_sound (g : DomGuard) (r : IntRange) (val : Int)
    (hr : r.contains val = true) (hg : g.holds val) :
    (g.narrow r).contains val = true := by
  cases g with
  | uBelow bnd =>
    apply IntRange.meet_sound r (IntRange.closed 0 bnd) val hr
    rw [IntRange.closed_contains_iff]
    exact hg
  | sLo bnd =>
    apply IntRange.meet_sound r { lo := bnd, hi := I64_MAX, loOpen := false, hiOpen := true } val hr
    rw [IntRange.contains_iff]
    exact ⟨Or.inr hg, Or.inl rfl⟩
  | sHi bnd =>
    apply IntRange.meet_sound r { lo := I64_MIN, hi := bnd, loOpen := true, hiOpen := false } val hr
    rw [IntRange.contains_iff]
    exact ⟨Or.inl rfl, Or.inr hg⟩

/-! ## 6. IR-Level FTLC Bounded Div/Mod-to-Select Rewrite Pass & Semantic Preservation -/

/-- SSA Low-ZIR arithmetic & control-free ops for FTLC bounded div/mod folding. -/
inductive FtlcOp where
  | constI64 (k : Int)
  | add (a b : RegId)
  | sub (a b : RegId)
  | div (a b : RegId) (checked : Bool)
  | mod (a b : RegId) (checked : Bool)
  | boundedDivSelect (x c : RegId)   -- lowered `select(x < c, 0, 1)`
  | boundedModSelect (x c : RegId)   -- lowered `select(x < c, x, x - c)`
  | selectLt (x c tVal fVal : RegId)
  deriving DecidableEq, Repr

/-- Single SSA instruction assigning `dst := op`. -/
structure FtlcInstr where
  dst : RegId
  op : FtlcOp
  deriving DecidableEq, Repr

/-- Execution outcome of an FTLC instruction or block. -/
inductive FtlcExecResult where
  | ok (ρ : RegEnv)
  | trapDivByZero
  | trapOverflow

/-- Register update `ρ[dst ↦ v]`. -/
def updateReg (ρ : RegEnv) (dst : RegId) (v : Int) : RegEnv :=
  fun r => if r = dst then v else ρ r

/-- Exact operational semantics of a single `FtlcInstr`.
    For `boundedModSelect`, we explicitly check speculative `inI64 (x - c)`
    to faithfully model hardware `cmov`/`csel` evaluating both arms. -/
def evalFtlcInstr (ρ : RegEnv) (ins : FtlcInstr) : FtlcExecResult :=
  match ins.op with
  | .constI64 k => .ok (updateReg ρ ins.dst k)
  | .add a b => .ok (updateReg ρ ins.dst (ρ a + ρ b))
  | .sub a b => .ok (updateReg ρ ins.dst (ρ a - ρ b))
  | .div a b _ =>
    if ρ b = 0 then .trapDivByZero
    else .ok (updateReg ρ ins.dst (Int.tdiv (ρ a) (ρ b)))
  | .mod a b _ =>
    if ρ b = 0 then .trapDivByZero
    else .ok (updateReg ρ ins.dst (Int.tmod (ρ a) (ρ b)))
  | .boundedDivSelect x c =>
    .ok (updateReg ρ ins.dst (foldDiv (ρ x) (ρ c)))
  | .boundedModSelect x c =>
    if inI64Bool (ρ x - ρ c) then
      .ok (updateReg ρ ins.dst (foldMod (ρ x) (ρ c)))
    else
      .trapOverflow
  | .selectLt x c tVal fVal =>
    .ok (updateReg ρ ins.dst (selectInt (decide (ρ x < ρ c)) (ρ tVal) (ρ fVal)))

/-- Operational semantics of a straight-line basic block of `FtlcInstr`s. -/
def evalFtlcBlock (ρ : RegEnv) : List FtlcInstr → FtlcExecResult
  | [] => .ok ρ
  | ins :: rest =>
    match evalFtlcInstr ρ ins with
    | .ok ρ' => evalFtlcBlock ρ' rest
    | .trapDivByZero => .trapDivByZero
    | .trapOverflow => .trapOverflow

/-- FTLC bounded div/mod-to-select eligibility gate.
    Fail-closed on:
    1. `@cryptosafe` functions (`cryptosafe = true`),
    2. Checked/BigInt-capable div/mod (`checked = true`),
    3. Missing `0 ≤ x` proof,
    4. Missing `0 < c` proof,
    5. Missing `x < 2 * c` proof,
    6. Missing `c ≤ I64_MAX` proof (for speculative `x - c` `i64` safety). -/
def canFoldBoundedDivMod (cryptosafe : Bool) (benv : BoundsEnv)
    (x c : RegId) (checked : Bool) : Bool :=
  !cryptosafe &&
  !checked &&
  benv.provesNonNeg x &&
  benv.provesPos c &&
  benv.provesLtTwoMul x c &&
  benv.provesLeI64Max c

/-- Rewrites a single instruction when the FTLC gate succeeds; leaves it
    untouched otherwise (fail-closed). -/
def rewriteFtlcInstr (cryptosafe : Bool) (benv : BoundsEnv) (ins : FtlcInstr) : FtlcInstr :=
  match ins.op with
  | .div x c checked =>
    if canFoldBoundedDivMod cryptosafe benv x c checked then
      { dst := ins.dst, op := .boundedDivSelect x c }
    else
      ins
  | .mod x c checked =>
    if canFoldBoundedDivMod cryptosafe benv x c checked then
      { dst := ins.dst, op := .boundedModSelect x c }
    else
      ins
  | _ => ins

/-- Single-instruction semantic preservation theorem for FTLC bounded div/mod folding. -/
theorem rewriteFtlcInstr_sound (cryptosafe : Bool) (benv : BoundsEnv)
    (ρ : RegEnv) (ins : FtlcInstr) (hmod : benv.models ρ) :
    evalFtlcInstr ρ (rewriteFtlcInstr cryptosafe benv ins) = evalFtlcInstr ρ ins := by
  cases ins with
  | mk dst op =>
    cases op with
    | constI64 k => rfl
    | add a b => rfl
    | sub a b => rfl
    | boundedDivSelect x c => rfl
    | boundedModSelect x c => rfl
    | selectLt x c t f => rfl
    | div x c checked =>
      simp only [rewriteFtlcInstr]
      split
      · rename_i hgate
        simp only [canFoldBoundedDivMod, Bool.and_eq_true, Bool.not_eq_true'] at hgate
        rcases hgate with ⟨⟨⟨⟨⟨_, _⟩, hnn⟩, hpos⟩, hlt2⟩, _⟩
        have hx0 : 0 ≤ ρ x := benv.provesNonNeg_sound ρ x hmod hnn
        have hc0 : 0 < ρ c := benv.provesPos_sound ρ c hmod hpos
        have hx2c : ρ x < 2 * ρ c := benv.provesLtTwoMul_sound ρ x c hmod hlt2
        have hne : ρ c ≠ 0 := by omega
        simp only [evalFtlcInstr, hne, ↓reduceIte]
        rw [bounded_tdiv_eq_select (ρ x) (ρ c) hc0 hx0 hx2c]
      · rfl
    | mod x c checked =>
      simp only [rewriteFtlcInstr]
      split
      · rename_i hgate
        simp only [canFoldBoundedDivMod, Bool.and_eq_true, Bool.not_eq_true'] at hgate
        rcases hgate with ⟨⟨⟨⟨⟨_, _⟩, hnn⟩, hpos⟩, hlt2⟩, hmax⟩
        have hx0 : 0 ≤ ρ x := benv.provesNonNeg_sound ρ x hmod hnn
        have hc0 : 0 < ρ c := benv.provesPos_sound ρ c hmod hpos
        have hx2c : ρ x < 2 * ρ c := benv.provesLtTwoMul_sound ρ x c hmod hlt2
        have hcMax : ρ c ≤ I64_MAX := benv.provesLeI64Max_sound ρ c hmod hmax
        have hne : ρ c ≠ 0 := by omega
        have hsub : inI64Bool (ρ x - ρ c) = true := by
          rw [inI64Bool_iff]
          exact speculative_sub_inI64 (ρ x) (ρ c) hc0 hcMax hx0 hx2c
        simp only [evalFtlcInstr, hne, hsub, ↓reduceIte]
        rw [bounded_tmod_eq_select (ρ x) (ρ c) hc0 hx0 hx2c]
      · rfl

/-- Fail-closed theorem 1: `@cryptosafe` functions are NEVER rewritten by FTLC. -/
theorem rewriteFtlcInstr_cryptosafe_id (benv : BoundsEnv) (ins : FtlcInstr) :
    rewriteFtlcInstr true benv ins = ins := by
  cases ins with
  | mk dst op =>
    cases op <;> simp [rewriteFtlcInstr, canFoldBoundedDivMod]

/-- Fail-closed theorem 2: checked (BigInt-capable) div/mod is NEVER folded. -/
theorem rewriteFtlcInstr_checked_div_id (cryptosafe : Bool) (benv : BoundsEnv)
    (dst x c : RegId) :
    rewriteFtlcInstr cryptosafe benv { dst := dst, op := .div x c true } =
      { dst := dst, op := .div x c true } := by
  simp [rewriteFtlcInstr, canFoldBoundedDivMod]

theorem rewriteFtlcInstr_checked_mod_id (cryptosafe : Bool) (benv : BoundsEnv)
    (dst x c : RegId) :
    rewriteFtlcInstr cryptosafe benv { dst := dst, op := .mod x c true } =
      { dst := dst, op := .mod x c true } := by
  simp [rewriteFtlcInstr, canFoldBoundedDivMod]

/-- Block-level FTLC rewrite given per-instruction sound bounds environments
    (e.g., from SSA forward range propagation). -/
def rewriteFtlcBlock (cryptosafe : Bool) : List (BoundsEnv × FtlcInstr) → List FtlcInstr
  | [] => []
  | (benv, ins) :: rest => rewriteFtlcInstr cryptosafe benv ins :: rewriteFtlcBlock cryptosafe rest

/-- Predicate: every instruction in an annotated block is evaluated in a state
    modeled by its attached `BoundsEnv`. -/
def BlockBoundsValid (ρ : RegEnv) : List (BoundsEnv × FtlcInstr) → Prop
  | [] => True
  | (benv, ins) :: rest =>
    benv.models ρ ∧
    match evalFtlcInstr ρ ins with
    | .ok ρ' => BlockBoundsValid ρ' rest
    | .trapDivByZero => True
    | .trapOverflow => True

/-- Multi-instruction block-level semantic preservation theorem for FTLC
    bounded div/mod-to-select folding. -/
theorem rewriteFtlcBlock_sound (cryptosafe : Bool) (ρ : RegEnv)
    (blk : List (BoundsEnv × FtlcInstr))
    (hvalid : BlockBoundsValid ρ blk) :
    evalFtlcBlock ρ (rewriteFtlcBlock cryptosafe blk) =
      evalFtlcBlock ρ (blk.map Prod.snd) := by
  induction blk generalizing ρ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨benv, ins⟩
    rcases hvalid with ⟨hmod, hrest⟩
    simp only [rewriteFtlcBlock, List.map_cons, evalFtlcBlock]
    rw [rewriteFtlcInstr_sound cryptosafe benv ρ ins hmod]
    cases heval : evalFtlcInstr ρ ins with
    | ok ρ' =>
      rw [heval] at hrest
      exact ih ρ' hrest
    | trapDivByZero => rfl
    | trapOverflow => rfl

/-- Fail-closed block theorem: `@cryptosafe` blocks are rewritten verbatim to
    their original instruction list. -/
theorem rewriteFtlcBlock_cryptosafe_id (blk : List (BoundsEnv × FtlcInstr)) :
    rewriteFtlcBlock true blk = blk.map Prod.snd := by
  induction blk with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨benv, ins⟩
    simp [rewriteFtlcBlock, rewriteFtlcInstr_cryptosafe_id, ih]


/-! ## 7. `FlagFlow` Four-Point Lattice (`Top / Clear / Set / Unknown`) -/

/-- Forward dataflow lattice for tracking the runtime BigInt active counter
    `g_s1_bigint_active : int64_t` (modeled as `Nat`, where `0` means no BigInt
    is currently live):
    - `top`: unreachable / unvisited control-flow path (identity of `join`).
    - `clear`: `g_s1_bigint_active == 0` on every reaching path (BigInt-free).
    - `set`: `g_s1_bigint_active > 0` on every reaching path (BigInt active).
    - `unknown`: may be either `0` or `> 0` (absorbing element of `join`). -/
inductive FlagFlow where
  | top
  | clear
  | set
  | unknown
  deriving DecidableEq, Repr

/-- Information/precision partial order on `FlagFlow`:
    `top ≤ clear ≤ unknown`, `top ≤ set ≤ unknown`, with `clear` and `set`
    incomparable. -/
def FlagFlow.le (a b : FlagFlow) : Bool :=
  match a, b with
  | .top, _         => true
  | _, .unknown     => true
  | .clear, .clear  => true
  | .set, .set      => true
  | _, _            => false

/-- Least upper bound (join) at CFG control-flow merge points. -/
def FlagFlow.join (a b : FlagFlow) : FlagFlow :=
  match a, b with
  | .top, x        => x
  | x, .top        => x
  | .clear, .clear => .clear
  | .set, .set     => .set
  | _, _           => .unknown

/-- Greatest lower bound (meet) for combining independent path facts. -/
def FlagFlow.meet (a b : FlagFlow) : FlagFlow :=
  match a, b with
  | .unknown, x    => x
  | x, .unknown    => x
  | .clear, .clear => .clear
  | .set, .set     => .set
  | _, _           => .top

/-- Lattice height (`top ↦ 0`, `clear/set ↦ 1`, `unknown ↦ 2`). -/
def FlagFlow.height (a : FlagFlow) : Nat :=
  match a with
  | .top     => 0
  | .clear   => 1
  | .set     => 1
  | .unknown => 2

theorem FlagFlow.le_refl (a : FlagFlow) : a.le a = true := by
  cases a <;> rfl

theorem FlagFlow.le_antisymm (a b : FlagFlow)
    (hab : a.le b = true) (hba : b.le a = true) : a = b := by
  cases a <;> cases b <;> simp_all [FlagFlow.le]

theorem FlagFlow.le_trans (a b c : FlagFlow)
    (hab : a.le b = true) (hbc : b.le c = true) : a.le c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [FlagFlow.le]

theorem FlagFlow.top_le (a : FlagFlow) : FlagFlow.top.le a = true := by
  cases a <;> rfl

theorem FlagFlow.le_unknown (a : FlagFlow) : a.le .unknown = true := by
  cases a <;> rfl

theorem FlagFlow.join_comm (a b : FlagFlow) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem FlagFlow.join_assoc (a b c : FlagFlow) :
    (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem FlagFlow.join_idem (a : FlagFlow) : a.join a = a := by
  cases a <;> rfl

theorem FlagFlow.join_top_left (a : FlagFlow) : FlagFlow.top.join a = a := by
  cases a <;> rfl

theorem FlagFlow.join_top_right (a : FlagFlow) : a.join .top = a := by
  cases a <;> rfl

theorem FlagFlow.join_unknown_left (a : FlagFlow) : FlagFlow.unknown.join a = .unknown := by
  cases a <;> rfl

theorem FlagFlow.join_unknown_right (a : FlagFlow) : a.join .unknown = .unknown := by
  cases a <;> rfl

theorem FlagFlow.le_join_left (a b : FlagFlow) : a.le (a.join b) = true := by
  cases a <;> cases b <;> rfl

theorem FlagFlow.le_join_right (a b : FlagFlow) : b.le (a.join b) = true := by
  cases a <;> cases b <;> rfl

theorem FlagFlow.join_le_iff (a b c : FlagFlow) :
    (a.join b).le c = true ↔ a.le c = true ∧ b.le c = true := by
  cases a <;> cases b <;> cases c <;> decide

theorem FlagFlow.join_mono (a₁ a₂ b₁ b₂ : FlagFlow)
    (ha : a₁.le a₂ = true) (hb : b₁.le b₂ = true) :
    (a₁.join b₁).le (a₂.join b₂) = true := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all [FlagFlow.le, FlagFlow.join]

theorem FlagFlow.meet_comm (a b : FlagFlow) : a.meet b = b.meet a := by
  cases a <;> cases b <;> rfl

theorem FlagFlow.meet_assoc (a b c : FlagFlow) :
    (a.meet b).meet c = a.meet (b.meet c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem FlagFlow.meet_idem (a : FlagFlow) : a.meet a = a := by
  cases a <;> rfl

theorem FlagFlow.meet_le_left (a b : FlagFlow) : (a.meet b).le a = true := by
  cases a <;> cases b <;> rfl

theorem FlagFlow.meet_le_right (a b : FlagFlow) : (a.meet b).le b = true := by
  cases a <;> cases b <;> rfl

theorem FlagFlow.le_meet_iff (a b c : FlagFlow) :
    c.le (a.meet b) = true ↔ c.le a = true ∧ c.le b = true := by
  cases a <;> cases b <;> cases c <;> decide

theorem FlagFlow.height_le_two (a : FlagFlow) : a.height ≤ 2 := by
  cases a <;> decide

theorem FlagFlow.height_mono (a b : FlagFlow) (hle : a.le b = true) :
    a.height ≤ b.height := by
  cases a <;> cases b <;> first | decide | cases hle

theorem FlagFlow.height_strict_of_lt (a b : FlagFlow)
    (hle : a.le b = true) (hne : a ≠ b) :
    a.height < b.height := by
  cases a <;> cases b <;> simp_all [FlagFlow.le, FlagFlow.height]

/-! ## 8. Runtime `g_s1_bigint_active` Concretization & Transfer Function Soundness -/

/-- Concretization of `FlagFlow` over the runtime BigInt active count
    `active : Nat` (`g_s1_bigint_active`). -/
def FlagFlow.models (f : FlagFlow) (active : Nat) : Prop :=
  match f with
  | .top     => False
  | .clear   => active = 0
  | .set     => active > 0
  | .unknown => True

theorem FlagFlow.models_mono (f₁ f₂ : FlagFlow) (active : Nat)
    (hle : f₁.le f₂ = true) (hm : f₁.models active) : f₂.models active := by
  cases f₁ <;> cases f₂ <;> first | exact hm | trivial | cases hm | cases hle

theorem FlagFlow.models_join_left (f₁ f₂ : FlagFlow) (active : Nat)
    (hm : f₁.models active) : (f₁.join f₂).models active :=
  FlagFlow.models_mono f₁ (f₁.join f₂) active (FlagFlow.le_join_left f₁ f₂) hm

theorem FlagFlow.models_join_right (f₁ f₂ : FlagFlow) (active : Nat)
    (hm : f₂.models active) : (f₁.join f₂).models active :=
  FlagFlow.models_mono f₂ (f₁.join f₂) active (FlagFlow.le_join_right f₁ f₂) hm

theorem FlagFlow.clear_implies_zero (active : Nat)
    (hm : FlagFlow.clear.models active) : active = 0 := hm

theorem FlagFlow.set_implies_pos (active : Nat)
    (hm : FlagFlow.set.models active) : active > 0 := hm

/-- Abstract IR instruction classes relevant to `g_s1_bigint_active` flow. -/
inductive FlagOp where
  | nop                  -- no-op (e.g., eliminated RC guard)
  | pureScalar           -- unchecked scalar ALU, cmp, select, folded bounded div/mod
  | checkedIntOp         -- checked arithmetic that may overflow & promote to BigInt
  | bigintAlloc          -- unconditional BigInt allocation (`g_s1_bigint_active += 1`)
  | bigintDrop           -- BigInt drop (`if active > 0 then active -= 1`)
  | intDupGuard          -- `if g_s1_bigint_active != 0 then s1_int_dup(v)`
  | intDropGuard         -- `if g_s1_bigint_active != 0 then s1_int_drop(v)`
  | bigintFreeCall       -- call to a callee proven `ws_bigint_free` (preserves `active = 0`)
  | opaqueCall           -- unknown external or non-BigInt-free call
  deriving DecidableEq, Repr

/-- Concrete runtime step relation `StepFlagOp op a a'`, capturing all possible
    runtime transitions of `g_s1_bigint_active` from `a` to `a'`. -/
def StepFlagOp (op : FlagOp) (a a' : Nat) : Prop :=
  match op with
  | .nop            => a' = a
  | .pureScalar     => a' = a
  | .checkedIntOp   => a' = a ∨ a' = a + 1
  | .bigintAlloc    => a' = a + 1
  | .bigintDrop     => a' = a - 1
  | .intDupGuard    => a' = a
  | .intDropGuard   => if a = 0 then a' = 0 else (a' = a ∨ a' = a - 1)
  | .bigintFreeCall => if a = 0 then a' = 0 else True
  | .opaqueCall     => True

/-- Abstract `FlagFlow` transfer function for a single `FlagOp`. -/
def transferFlagOp (op : FlagOp) (f : FlagFlow) : FlagFlow :=
  match f with
  | .top => .top
  | _ =>
    match op with
    | .nop            => f
    | .pureScalar     => f
    | .checkedIntOp   =>
      match f with
      | .set     => .set     -- `a > 0` stays `a > 0` or `a + 1 > 0`
      | _        => .unknown -- `0` may stay `0` or become `1`
    | .bigintAlloc    => .set
    | .bigintDrop     =>
      match f with
      | .clear   => .clear   -- `0 - 1 = 0` in `Nat` (no active BigInt to drop)
      | _        => .unknown -- `1 - 1 = 0` or `2 - 1 = 1`
    | .intDupGuard    => f   -- `dup` does not change `active = 0` vs `active > 0`
    | .intDropGuard   =>
      match f with
      | .clear   => .clear   -- guard skips `s1_int_drop` when `active == 0`
      | _        => .unknown -- may drop the last active BigInt
    | .bigintFreeCall =>
      match f with
      | .clear   => .clear   -- callee proven BigInt-free keeps `active = 0`
      | _        => .unknown
    | .opaqueCall     => .unknown

/-- Transfer function for a basic block (sequence of `FlagOp`s). -/
def transferFlagOps : List FlagOp → FlagFlow → FlagFlow
  | [], f => f
  | op :: rest, f => transferFlagOps rest (transferFlagOp op f)

/-- Edge refinement on the true branch of `if g_s1_bigint_active == 0`. -/
def refineZero (f : FlagFlow) : FlagFlow :=
  match f with
  | .top     => .top
  | .clear   => .clear
  | .set     => .top     -- dead branch!
  | .unknown => .clear

/-- Edge refinement on the false branch of `if g_s1_bigint_active == 0`
    (i.e. `g_s1_bigint_active != 0`). -/
def refineNonZero (f : FlagFlow) : FlagFlow :=
  match f with
  | .top     => .top
  | .clear   => .top     -- dead branch!
  | .set     => .set
  | .unknown => .set

/-- Monotonicity of single-op transfer function. -/
theorem transferFlagOp_mono (op : FlagOp) (f₁ f₂ : FlagFlow)
    (hle : f₁.le f₂ = true) :
    (transferFlagOp op f₁).le (transferFlagOp op f₂) = true := by
  cases op <;> cases f₁ <;> cases f₂ <;> first | rfl | cases hle

/-- Monotonicity of block transfer function. -/
theorem transferFlagOps_mono (ops : List FlagOp) (f₁ f₂ : FlagFlow)
    (hle : f₁.le f₂ = true) :
    (transferFlagOps ops f₁).le (transferFlagOps ops f₂) = true := by
  induction ops generalizing f₁ f₂ with
  | nil => exact hle
  | cons op rest ih =>
    exact ih _ _ (transferFlagOp_mono op f₁ f₂ hle)

/-- `transferFlagOp` preserves `.top` (unreachable stays unreachable). -/
theorem transferFlagOp_top (op : FlagOp) : transferFlagOp op .top = .top := by
  cases op <;> rfl

theorem transferFlagOps_top (ops : List FlagOp) : transferFlagOps ops .top = .top := by
  induction ops with
  | nil => rfl
  | cons op rest ih => simp [transferFlagOps, transferFlagOp_top, ih]

/-- Monotonicity of branch edge refinements. -/
theorem refineZero_mono (f₁ f₂ : FlagFlow) (hle : f₁.le f₂ = true) :
    (refineZero f₁).le (refineZero f₂) = true := by
  cases f₁ <;> cases f₂ <;> first | rfl | cases hle

theorem refineNonZero_mono (f₁ f₂ : FlagFlow) (hle : f₁.le f₂ = true) :
    (refineNonZero f₁).le (refineNonZero f₂) = true := by
  cases f₁ <;> cases f₂ <;> first | rfl | cases hle

/-- Local soundness of single-op transfer function against `StepFlagOp`. -/
theorem transferFlagOp_sound (op : FlagOp) (f : FlagFlow) (a a' : Nat)
    (hm : f.models a) (hstep : StepFlagOp op a a') :
    (transferFlagOp op f).models a' := by
  cases f with
  | top => cases hm
  | clear =>
    have ha : a = 0 := hm
    subst ha
    cases op with
    | nop => exact hstep
    | pureScalar => exact hstep
    | checkedIntOp => trivial
    | bigintAlloc =>
      simp only [StepFlagOp] at hstep
      simp only [transferFlagOp, FlagFlow.models]
      omega
    | bigintDrop =>
      simp only [StepFlagOp] at hstep
      simp only [transferFlagOp, FlagFlow.models]
      omega
    | intDupGuard => exact hstep
    | intDropGuard =>
      simp only [StepFlagOp, ↓reduceIte] at hstep
      exact hstep
    | bigintFreeCall =>
      simp only [StepFlagOp, ↓reduceIte] at hstep
      exact hstep
    | opaqueCall => trivial
  | set =>
    have ha : a > 0 := hm
    cases op with
    | nop =>
      simp only [StepFlagOp] at hstep
      simp only [transferFlagOp, FlagFlow.models]
      omega
    | pureScalar =>
      simp only [StepFlagOp] at hstep
      simp only [transferFlagOp, FlagFlow.models]
      omega
    | checkedIntOp =>
      simp only [StepFlagOp] at hstep
      simp only [transferFlagOp, FlagFlow.models]
      rcases hstep with h1 | h2 <;> omega
    | bigintAlloc =>
      simp only [StepFlagOp] at hstep
      simp only [transferFlagOp, FlagFlow.models]
      omega
    | bigintDrop => trivial
    | intDupGuard =>
      simp only [StepFlagOp] at hstep
      simp only [transferFlagOp, FlagFlow.models]
      omega
    | intDropGuard => trivial
    | bigintFreeCall => trivial
    | opaqueCall => trivial
  | unknown =>
    cases op with
    | bigintAlloc =>
      simp only [StepFlagOp] at hstep
      simp only [transferFlagOp, FlagFlow.models]
      omega
    | nop => trivial
    | pureScalar => trivial
    | checkedIntOp => trivial
    | bigintDrop => trivial
    | intDupGuard => trivial
    | intDropGuard => trivial
    | bigintFreeCall => trivial
    | opaqueCall => trivial

/-- Multi-op concrete execution relation for a basic block's `FlagOp` list. -/
inductive StepFlagOps : List FlagOp → Nat → Nat → Prop where
  | nil (a : Nat) : StepFlagOps [] a a
  | cons (op : FlagOp) (rest : List FlagOp) (a a₁ a₂ : Nat) :
      StepFlagOp op a a₁ → StepFlagOps rest a₁ a₂ → StepFlagOps (op :: rest) a a₂

/-- Local soundness of basic-block transfer function `transferFlagOps`. -/
theorem transferFlagOps_sound (ops : List FlagOp) (f : FlagFlow) (a a' : Nat)
    (hm : f.models a) (hsteps : StepFlagOps ops a a') :
    (transferFlagOps ops f).models a' := by
  induction hsteps generalizing f with
  | nil _ => exact hm
  | cons op rest a₀ a₁ a₂ h1 _ ih =>
    exact ih (transferFlagOp op f) (transferFlagOp_sound op f a₀ a₁ hm h1)

/-- Local soundness of true-branch refinement (`g_s1_bigint_active == 0`). -/
theorem refineZero_sound (f : FlagFlow) (a : Nat)
    (hm : f.models a) (hzero : a = 0) :
    (refineZero f).models a := by
  cases f with
  | top => cases hm
  | clear => exact hzero
  | set =>
    simp only [FlagFlow.models] at hm
    omega
  | unknown => exact hzero

/-- Local soundness of false-branch refinement (`g_s1_bigint_active != 0`). -/
theorem refineNonZero_sound (f : FlagFlow) (a : Nat)
    (hm : f.models a) (hnz : a ≠ 0) :
    (refineNonZero f).models a := by
  cases f with
  | top => cases hm
  | clear =>
    simp only [FlagFlow.models] at hm
    exact False.elim (hnz hm)
  | set => exact hm
  | unknown =>
    simp only [refineNonZero, FlagFlow.models]
    omega

/-! ## 9. CFG-Level `FlagFlow` Analysis, Post-Fixpoint Invariance & Kildall Convergence -/

abbrev BlockId := Nat

/-- CFG block terminators relevant to `FlagFlow` analysis. -/
inductive FlagTerm where
  | ret
  | jmp (target : BlockId)
  | brOpaque (tBlk fBlk : BlockId)         -- branch on arbitrary non-flag condition
  | brFlagZero (zeroBlk nzBlk : BlockId)   -- `if g_s1_bigint_active == 0 then zeroBlk else nzBlk`
  deriving DecidableEq, Repr

/-- Basic block in a `FlagFlow` CFG. -/
structure FlagBlock where
  ops : List FlagOp
  term : FlagTerm
  deriving DecidableEq, Repr

/-- Complete CFG for `FlagFlow` analysis, with `numBlocks` blocks indexed
    `0 .. numBlocks - 1`, `entry` block, `entryFlag` (`.clear` for main/internal
    entry where `g_s1_bigint_active == 0`, `.unknown` for exported library entry),
    and `@cryptosafe` flag. -/
structure FlagCfg where
  numBlocks : Nat
  entry : BlockId
  entryFlag : FlagFlow
  cryptosafe : Bool
  blocks : BlockId → FlagBlock

/-- Outgoing abstract flow contributed by block `b` (with incoming state `fIn`)
    to successor block `dst`. -/
def edgeFlow (blk : FlagBlock) (fIn : FlagFlow) (dst : BlockId) : FlagFlow :=
  let fOut := transferFlagOps blk.ops fIn
  match blk.term with
  | .ret => .top
  | .jmp t => if dst = t then fOut else .top
  | .brOpaque tb fb =>
    (if dst = tb then fOut else .top).join (if dst = fb then fOut else .top)
  | .brFlagZero zb nzb =>
    (if dst = zb then refineZero fOut else .top).join
    (if dst = nzb then refineNonZero fOut else .top)

theorem edgeFlow_mono (blk : FlagBlock) (f₁ f₂ : FlagFlow) (dst : BlockId)
    (hle : f₁.le f₂ = true) :
    (edgeFlow blk f₁ dst).le (edgeFlow blk f₂ dst) = true := by
  have hout := transferFlagOps_mono blk.ops f₁ f₂ hle
  unfold edgeFlow
  cases blk.term with
  | ret => exact FlagFlow.le_refl .top
  | jmp t =>
    by_cases h : dst = t
    · simp [h, hout]
    · simp [h, FlagFlow.le_refl]
  | brOpaque tb fb =>
    apply FlagFlow.join_mono
    · by_cases h : dst = tb
      · simp [h, hout]
      · simp [h, FlagFlow.le_refl]
    · by_cases h : dst = fb
      · simp [h, hout]
      · simp [h, FlagFlow.le_refl]
  | brFlagZero zb nzb =>
    apply FlagFlow.join_mono
    · by_cases h : dst = zb
      · simp [h, refineZero_mono _ _ hout]
      · simp [h, FlagFlow.le_refl]
    · by_cases h : dst = nzb
      · simp [h, refineNonZero_mono _ _ hout]
      · simp [h, FlagFlow.le_refl]

/-- Dataflow environment mapping each block ID to its incoming `FlagFlow`. -/
abbrev FlagEnv := BlockId → FlagFlow

/-- Post-fixpoint predicate for a `FlagFlow` solution `env` on `cfg`:
    1. Entry block subsumes `cfg.entryFlag`.
    2. For every in-bounds predecessor `src < cfg.numBlocks` and successor `dst`,
       the edge flow from `src` to `dst` is subsumed by `env dst`. -/
def IsPostFixpoint (cfg : FlagCfg) (env : FlagEnv) : Prop :=
  cfg.entryFlag.le (env cfg.entry) = true ∧
  ∀ src dst : BlockId, src < cfg.numBlocks →
    (edgeFlow (cfg.blocks src) (env src) dst).le (env dst) = true

/-- Concrete single-block CFG step `(b, a) → (b', a')`:
    executes `cfg.blocks b`'s ops (transforming `a` to `aMid`), then follows
    a valid terminator edge to `b'`. -/
inductive StepCfg (cfg : FlagCfg) : BlockId → Nat → BlockId → Nat → Prop where
  | jmp (b t : BlockId) (a a' : Nat) :
      b < cfg.numBlocks →
      (cfg.blocks b).term = .jmp t →
      StepFlagOps (cfg.blocks b).ops a a' →
      StepCfg cfg b a t a'
  | brOpaqueTrue (b tb fb : BlockId) (a a' : Nat) :
      b < cfg.numBlocks →
      (cfg.blocks b).term = .brOpaque tb fb →
      StepFlagOps (cfg.blocks b).ops a a' →
      StepCfg cfg b a tb a'
  | brOpaqueFalse (b tb fb : BlockId) (a a' : Nat) :
      b < cfg.numBlocks →
      (cfg.blocks b).term = .brOpaque tb fb →
      StepFlagOps (cfg.blocks b).ops a a' →
      StepCfg cfg b a fb a'
  | brFlagZeroTrue (b zb nzb : BlockId) (a a' : Nat) :
      b < cfg.numBlocks →
      (cfg.blocks b).term = .brFlagZero zb nzb →
      StepFlagOps (cfg.blocks b).ops a a' →
      a' = 0 →
      StepCfg cfg b a zb a'
  | brFlagZeroFalse (b zb nzb : BlockId) (a a' : Nat) :
      b < cfg.numBlocks →
      (cfg.blocks b).term = .brFlagZero zb nzb →
      StepFlagOps (cfg.blocks b).ops a a' →
      a' ≠ 0 →
      StepCfg cfg b a nzb a'

/-- Multi-step concrete CFG reachability `(b, a) →* (b', a')`. -/
inductive ReachCfg (cfg : FlagCfg) : BlockId → Nat → BlockId → Nat → Prop where
  | refl (b : BlockId) (a : Nat) : ReachCfg cfg b a b a
  | step (b₀ b₁ b₂ : BlockId) (a₀ a₁ a₂ : Nat) :
      StepCfg cfg b₀ a₀ b₁ a₁ →
      ReachCfg cfg b₁ a₁ b₂ a₂ →
      ReachCfg cfg b₀ a₀ b₂ a₂

/-- Single-step preservation: any concrete CFG step from a modeled state
    lands in a state modeled by a post-fixpoint `env`. -/
theorem stepCfg_preserves_models (cfg : FlagCfg) (env : FlagEnv)
    (hpf : IsPostFixpoint cfg env) (b b' : BlockId) (a a' : Nat)
    (hm : (env b).models a) (hstep : StepCfg cfg b a b' a') :
    (env b').models a' := by
  match hstep with
  | .jmp _ _ _ _ hb hterm hops =>
    have hout := transferFlagOps_sound (cfg.blocks b).ops (env b) a a' hm hops
    have hedge := hpf.2 b b' hb
    unfold edgeFlow at hedge
    rw [hterm] at hedge
    simp only [↓reduceIte] at hedge
    exact FlagFlow.models_mono _ _ a' hedge hout
  | .brOpaqueTrue _ _ fb _ _ hb hterm hops =>
    have hout := transferFlagOps_sound (cfg.blocks b).ops (env b) a a' hm hops
    have hedge := hpf.2 b b' hb
    unfold edgeFlow at hedge
    rw [hterm] at hedge
    simp only [↓reduceIte] at hedge
    have hjoin : ((transferFlagOps (cfg.blocks b).ops (env b)).join
        (if b' = fb then transferFlagOps (cfg.blocks b).ops (env b) else .top)).models a' :=
      FlagFlow.models_join_left _ _ a' hout
    exact FlagFlow.models_mono _ _ a' hedge hjoin
  | .brOpaqueFalse _ tb _ _ _ hb hterm hops =>
    have hout := transferFlagOps_sound (cfg.blocks b).ops (env b) a a' hm hops
    have hedge := hpf.2 b b' hb
    unfold edgeFlow at hedge
    rw [hterm] at hedge
    simp only [↓reduceIte] at hedge
    have hjoin : ((if b' = tb then transferFlagOps (cfg.blocks b).ops (env b) else .top).join
        (transferFlagOps (cfg.blocks b).ops (env b))).models a' :=
      FlagFlow.models_join_right _ _ a' hout
    exact FlagFlow.models_mono _ _ a' hedge hjoin
  | .brFlagZeroTrue _ _ nzb _ _ hb hterm hops hzero =>
    have hout := transferFlagOps_sound (cfg.blocks b).ops (env b) a a' hm hops
    have href := refineZero_sound _ a' hout hzero
    have hedge := hpf.2 b b' hb
    unfold edgeFlow at hedge
    rw [hterm] at hedge
    simp only [↓reduceIte] at hedge
    have hjoin := FlagFlow.models_join_left (refineZero (transferFlagOps (cfg.blocks b).ops (env b)))
      (if b' = nzb then refineNonZero (transferFlagOps (cfg.blocks b).ops (env b)) else .top) a' href
    exact FlagFlow.models_mono _ _ a' hedge hjoin
  | .brFlagZeroFalse _ zb _ _ _ hb hterm hops hnz =>
    have hout := transferFlagOps_sound (cfg.blocks b).ops (env b) a a' hm hops
    have href := refineNonZero_sound _ a' hout hnz
    have hedge := hpf.2 b b' hb
    unfold edgeFlow at hedge
    rw [hterm] at hedge
    simp only [↓reduceIte] at hedge
    have hjoin := FlagFlow.models_join_right
      (if b' = zb then refineZero (transferFlagOps (cfg.blocks b).ops (env b)) else .top)
      (refineNonZero (transferFlagOps (cfg.blocks b).ops (env b))) a' href
    exact FlagFlow.models_mono _ _ a' hedge hjoin

/-- Multi-step CFG soundness theorem: for ANY execution trace starting at
    `cfg.entry` with `cfg.entryFlag.models a₀`, every reachable `(b, a)`
    satisfies `(env b).models a`. -/
theorem cfg_trace_sound (cfg : FlagCfg) (env : FlagEnv)
    (hpf : IsPostFixpoint cfg env) (a₀ : Nat) (b : BlockId) (a : Nat)
    (hinit : cfg.entryFlag.models a₀)
    (hreach : ReachCfg cfg cfg.entry a₀ b a) :
    (env b).models a := by
  have hm0 : (env cfg.entry).models a₀ :=
    FlagFlow.models_mono cfg.entryFlag (env cfg.entry) a₀ hpf.1 hinit
  have hgen : ∀ b₁ a₁ b₂ a₂, ReachCfg cfg b₁ a₁ b₂ a₂ → (env b₁).models a₁ → (env b₂).models a₂ := by
    intro b₁ a₁ b₂ a₂ hr
    induction hr with
    | refl _ _ => intro hm; exact hm
    | step x y z ax ay az hs _ ih =>
      intro hm
      exact ih (stepCfg_preserves_models cfg env hpf x y ax ay hm hs)
  exact hgen cfg.entry a₀ b a hreach hm0

/-! ### Constructive Kildall Fixed-Point Computation & Convergence Proof -/

/-- Joins incoming edge flows to `dst` from all predecessors `0 .. k - 1`. -/
def joinPredecessors (cfg : FlagCfg) (env : FlagEnv) (dst : BlockId) : Nat → FlagFlow
  | 0 => .top
  | k + 1 => (joinPredecessors cfg env dst k).join (edgeFlow (cfg.blocks k) (env k) dst)

theorem le_joinPredecessors (cfg : FlagCfg) (env : FlagEnv) (dst src k : Nat)
    (hlt : src < k) :
    (edgeFlow (cfg.blocks src) (env src) dst).le (joinPredecessors cfg env dst k) = true := by
  induction k with
  | zero => omega
  | succ m ih =>
    simp only [joinPredecessors]
    by_cases heq : src = m
    · subst heq
      exact FlagFlow.le_join_right _ _
    · have hsm : src < m := by omega
      exact FlagFlow.le_trans _ _ _ (ih hsm) (FlagFlow.le_join_left _ _)

/-- Single Kildall dataflow iteration step: joins `env dst`, `entryFlag` (if
    `dst = entry`), and all predecessor edge flows `0 .. cfg.numBlocks - 1`. -/
def kildallStep (cfg : FlagCfg) (env : FlagEnv) : FlagEnv :=
  fun dst =>
    let base := (env dst).join (if dst = cfg.entry then cfg.entryFlag else .top)
    base.join (joinPredecessors cfg env dst cfg.numBlocks)

/-- `kildallStep` is inflationary (`env b ≤ kildallStep cfg env b`). -/
theorem kildallStep_inflationary (cfg : FlagCfg) (env : FlagEnv) (b : BlockId) :
    (env b).le (kildallStep cfg env b) = true := by
  unfold kildallStep
  exact FlagFlow.le_trans _ _ _ (FlagFlow.le_join_left _ _) (FlagFlow.le_join_left _ _)

/-- If `kildallStep cfg env` agrees with `env` on all blocks `0 .. numBlocks - 1`
    and `env` is `unknown` or fixed at all other blocks, wait — even better:
    if `∀ b, kildallStep cfg env b = env b`, then `env` is a post-fixpoint! -/
theorem isPostFixpoint_of_kildall_fixed (cfg : FlagCfg) (env : FlagEnv)
    (hfix : ∀ b : BlockId, kildallStep cfg env b = env b) :
    IsPostFixpoint cfg env := by
  constructor
  · have h := hfix cfg.entry
    have hle : cfg.entryFlag.le (kildallStep cfg env cfg.entry) = true := by
      unfold kildallStep
      simp only [↓reduceIte]
      exact FlagFlow.le_trans _ _ _ (FlagFlow.le_join_right _ _) (FlagFlow.le_join_left _ _)
    rw [h] at hle
    exact hle
  · intro src dst hsrc
    have h := hfix dst
    have hle : (edgeFlow (cfg.blocks src) (env src) dst).le (kildallStep cfg env dst) = true := by
      unfold kildallStep
      exact FlagFlow.le_trans _ _ _
        (le_joinPredecessors cfg env dst src cfg.numBlocks hsrc)
        (FlagFlow.le_join_right _ _)
    rw [h] at hle
    exact hle

/-- Sum of `FlagFlow.height` over blocks `0 .. n - 1`. -/
def totalHeight (env : FlagEnv) : Nat → Nat
  | 0 => 0
  | n + 1 => totalHeight env n + (env n).height

theorem totalHeight_le_two_mul (env : FlagEnv) (n : Nat) :
    totalHeight env n ≤ 2 * n := by
  induction n with
  | zero => simp [totalHeight]
  | succ m ih =>
    simp only [totalHeight]
    have hm := FlagFlow.height_le_two (env m)
    omega

theorem totalHeight_mono (e₁ e₂ : FlagEnv) (n : Nat)
    (hle : ∀ b, b < n → (e₁ b).le (e₂ b) = true) :
    totalHeight e₁ n ≤ totalHeight e₂ n := by
  induction n with
  | zero => simp [totalHeight]
  | succ m ih =>
    simp only [totalHeight]
    have hm := ih (fun b hb => hle b (by omega))
    have htop := FlagFlow.height_mono _ _ (hle m (by omega))
    omega

theorem totalHeight_strict_of_exists_lt (e₁ e₂ : FlagEnv) (n : Nat)
    (hle : ∀ b, b < n → (e₁ b).le (e₂ b) = true)
    (hex : ∃ b, b < n ∧ e₁ b ≠ e₂ b) :
    totalHeight e₁ n < totalHeight e₂ n := by
  induction n with
  | zero =>
    rcases hex with ⟨b, hb, _⟩
    omega
  | succ m ih =>
    simp only [totalHeight]
    rcases hex with ⟨b, hb, hne⟩
    by_cases hbm : b = m
    · subst hbm
      have hm := totalHeight_mono e₁ e₂ b (fun x hx => hle x (by omega))
      have hlt := FlagFlow.height_strict_of_lt _ _ (hle b (by omega)) hne
      omega
    · have hsm : b < m := by omega
      have hlt := ih (fun x hx => hle x (by omega)) ⟨b, hsm, hne⟩
      have htop := FlagFlow.height_mono _ _ (hle m (by omega))
      omega

/-- Checks if every block `< n` is already fixed under `kildallStep`. -/
def allFixed (cfg : FlagCfg) (env : FlagEnv) : Nat → Bool
  | 0 => true
  | k + 1 => allFixed cfg env k && decide (kildallStep cfg env k = env k)

theorem allFixed_iff (cfg : FlagCfg) (env : FlagEnv) (n : Nat) :
    allFixed cfg env n = true ↔ ∀ b, b < n → kildallStep cfg env b = env b := by
  induction n with
  | zero =>
    simp [allFixed]
  | succ m ih =>
    simp only [allFixed, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · intro ⟨hrest, hm⟩ b hb
      by_cases hbm : b = m
      · subst hbm; exact hm
      · exact hrest b (by omega)
    · intro hall
      exact ⟨fun b hb => hall b (by omega), hall m (by omega)⟩

/-- Helper: if `allFixed cfg env n = false`, there exists `b < n` where
    `env b ≠ kildallStep cfg env b`. -/
theorem exists_unfixed_of_allFixed_false (cfg : FlagCfg) (env : FlagEnv) (n : Nat)
    (hf : allFixed cfg env n = false) :
    ∃ b, b < n ∧ env b ≠ kildallStep cfg env b := by
  induction n with
  | zero => simp [allFixed] at hf
  | succ m ih =>
    simp only [allFixed, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hf
    rcases hf with hrest | hm
    · rcases ih hrest with ⟨b, hb, hne⟩
      exact ⟨b, by omega, hne⟩
    · exact ⟨m, by omega, fun heq => hm heq.symm⟩

/-- Closed-CFG well-formedness: entry and all branch/jump targets lie in
    `0 .. cfg.numBlocks - 1`. -/
def CfgClosed (cfg : FlagCfg) : Prop :=
  cfg.entry < cfg.numBlocks ∧
  ∀ b, b < cfg.numBlocks →
    match (cfg.blocks b).term with
    | .ret => True
    | .jmp t => t < cfg.numBlocks
    | .brOpaque tb fb => tb < cfg.numBlocks ∧ fb < cfg.numBlocks
    | .brFlagZero zb nzb => zb < cfg.numBlocks ∧ nzb < cfg.numBlocks

/-- If `cfg` is closed and `kildallStep cfg env b = env b` for all `b < cfg.numBlocks`,
    then `env` is a full post-fixpoint (for every `dst`!). -/
theorem isPostFixpoint_of_closed_fixed (cfg : FlagCfg) (env : FlagEnv)
    (hclosed : CfgClosed cfg)
    (hfix : ∀ b, b < cfg.numBlocks → kildallStep cfg env b = env b) :
    IsPostFixpoint cfg env := by
  constructor
  · have h := hfix cfg.entry hclosed.1
    have hle : cfg.entryFlag.le (kildallStep cfg env cfg.entry) = true := by
      unfold kildallStep
      simp only [↓reduceIte]
      exact FlagFlow.le_trans _ _ _ (FlagFlow.le_join_right _ _) (FlagFlow.le_join_left _ _)
    rw [h] at hle
    exact hle
  · intro src dst hsrc
    by_cases hdst : dst < cfg.numBlocks
    · have h := hfix dst hdst
      have hle : (edgeFlow (cfg.blocks src) (env src) dst).le (kildallStep cfg env dst) = true := by
        unfold kildallStep
        exact FlagFlow.le_trans _ _ _
          (le_joinPredecessors cfg env dst src cfg.numBlocks hsrc)
          (FlagFlow.le_join_right _ _)
      rw [h] at hle
      exact hle
    · -- Out-of-bounds `dst ≥ cfg.numBlocks`: `edgeFlow` is `.top` by `CfgClosed`!
      have hbt := hclosed.2 src hsrc
      unfold edgeFlow
      cases hterm : (cfg.blocks src).term with
      | ret => exact FlagFlow.top_le _
      | jmp t =>
        rw [hterm] at hbt
        dsimp only at hbt
        have hne : dst ≠ t := fun heq => hdst (heq ▸ hbt)
        simp [hne, FlagFlow.top_le]
      | brOpaque tb fb =>
        rw [hterm] at hbt
        dsimp only at hbt
        have h1 : dst ≠ tb := fun heq => hdst (heq ▸ hbt.1)
        have h2 : dst ≠ fb := fun heq => hdst (heq ▸ hbt.2)
        simp [h1, h2, FlagFlow.join_top_left, FlagFlow.top_le]
      | brFlagZero zb nzb =>
        rw [hterm] at hbt
        dsimp only at hbt
        have h1 : dst ≠ zb := fun heq => hdst (heq ▸ hbt.1)
        have h2 : dst ≠ nzb := fun heq => hdst (heq ▸ hbt.2)
        simp [h1, h2, FlagFlow.join_top_left, FlagFlow.top_le]

/-- Constructive Kildall fixed-point iteration running up to `fuel` steps. -/
def iterateKildall (cfg : FlagCfg) : Nat → FlagEnv → FlagEnv
  | 0, env => env
  | fuel + 1, env =>
    if allFixed cfg env cfg.numBlocks then env
    else iterateKildall cfg fuel (kildallStep cfg env)

/-- Initial all-`top` environment. -/
def topEnv : FlagEnv := fun _ => .top

/-- Main constructive convergence theorem: starting from any `env`, if
    `fuel ≥ 2 * cfg.numBlocks - totalHeight env cfg.numBlocks`, then
    `iterateKildall cfg fuel env` reaches a fixed point on all in-bounds blocks. -/
theorem iterateKildall_converges (cfg : FlagCfg) (fuel : Nat) (env : FlagEnv)
    (hfuel : 2 * cfg.numBlocks - totalHeight env cfg.numBlocks ≤ fuel) :
    allFixed cfg (iterateKildall cfg fuel env) cfg.numBlocks = true := by
  induction fuel generalizing env with
  | zero =>
    simp only [iterateKildall]
    cases hfx : allFixed cfg env cfg.numBlocks with
    | true => rfl
    | false =>
      have hex := exists_unfixed_of_allFixed_false cfg env cfg.numBlocks hfx
      have hstrict := totalHeight_strict_of_exists_lt env (kildallStep cfg env) cfg.numBlocks
        (fun b _ => kildallStep_inflationary cfg env b) hex
      have hbound := totalHeight_le_two_mul (kildallStep cfg env) cfg.numBlocks
      omega
  | succ k ih =>
    simp only [iterateKildall]
    cases hfx : allFixed cfg env cfg.numBlocks with
    | true =>
      simp only [↓reduceIte]
      exact hfx
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hex := exists_unfixed_of_allFixed_false cfg env cfg.numBlocks hfx
      have hstrict := totalHeight_strict_of_exists_lt env (kildallStep cfg env) cfg.numBlocks
        (fun b _ => kildallStep_inflationary cfg env b) hex
      have hbound := totalHeight_le_two_mul (kildallStep cfg env) cfg.numBlocks
      apply ih (kildallStep cfg env)
      omega

/-- End-to-end constructive Kildall analyzer: runs `2 * cfg.numBlocks` rounds
    from `topEnv` and is guaranteed to return a valid `IsPostFixpoint` for any
    closed CFG! -/
def analyzeFlagCfg (cfg : FlagCfg) : FlagEnv :=
  iterateKildall cfg (2 * cfg.numBlocks) topEnv

theorem analyzeFlagCfg_isPostFixpoint (cfg : FlagCfg) (hclosed : CfgClosed cfg) :
    IsPostFixpoint cfg (analyzeFlagCfg cfg) := by
  have hfixed : allFixed cfg (analyzeFlagCfg cfg) cfg.numBlocks = true := by
    apply iterateKildall_converges cfg (2 * cfg.numBlocks) topEnv
    omega
  rw [allFixed_iff] at hfixed
  exact isPostFixpoint_of_closed_fixed cfg (analyzeFlagCfg cfg) hclosed hfixed

/-! ## 10. Redundant `g_s1_bigint_active` Check & RC Guard Elimination Soundness -/

/-- Rewrites a single `FlagOp` given proven incoming `FlagFlow`:
    when `f = .clear` (`g_s1_bigint_active == 0`), both `intDupGuard` and
    `intDropGuard` (`IR_INT_RC_GUARD`) become `nop`!
    On `.set`, `.unknown`, or `@cryptosafe`, every op is preserved verbatim. -/
def elimFlagOp (cryptosafe : Bool) (f : FlagFlow) (op : FlagOp) : FlagOp :=
  if cryptosafe then op
  else
    match f, op with
    | .clear, .intDupGuard  => .nop
    | .clear, .intDropGuard => .nop
    | _, _ => op

/-- Rewrites a block's op list while threading `transferFlagOp` through each op. -/
def elimFlagOps (cryptosafe : Bool) : FlagFlow → List FlagOp → List FlagOp
  | _, [] => []
  | f, op :: rest =>
    elimFlagOp cryptosafe f op :: elimFlagOps cryptosafe (transferFlagOp op f) rest

/-- Rewrites a block terminator given outgoing `FlagFlow` `fOut`:
    - When `fOut = .clear`, `brFlagZero zb nzb` folds unconditionally to `jmp zb`
      (eliminating the runtime load/test/branch on `g_s1_bigint_active`).
    - When `fOut = .set`, `brFlagZero zb nzb` folds unconditionally to `jmp nzb`.
    - When `fOut = .unknown` (or `cryptosafe = true`), preserved verbatim! -/
def elimFlagTerm (cryptosafe : Bool) (fOut : FlagFlow) (term : FlagTerm) : FlagTerm :=
  if cryptosafe then term
  else
    match term, fOut with
    | .brFlagZero zb _, .clear => .jmp zb
    | .brFlagZero _ nzb, .set  => .jmp nzb
    | _, _ => term

/-- Whole-CFG `FlagFlow` elimination pass. -/
def elimFlagCfg (cfg : FlagCfg) (env : FlagEnv) : FlagCfg :=
  if cfg.cryptosafe then cfg
  else
    { cfg with
      blocks := fun b =>
        let blk := cfg.blocks b
        let fIn := env b
        let fOut := transferFlagOps blk.ops fIn
        { ops := elimFlagOps false fIn blk.ops
          term := elimFlagTerm false fOut blk.term } }

/-- Single-op equivalence: when `f.models a`, `StepFlagOp (elimFlagOp cs f op) a a'`
    is logically equivalent to `StepFlagOp op a a'`. -/
theorem elimFlagOp_step_iff (cryptosafe : Bool) (f : FlagFlow) (op : FlagOp)
    (a a' : Nat) (hm : f.models a) :
    StepFlagOp (elimFlagOp cryptosafe f op) a a' ↔ StepFlagOp op a a' := by
  by_cases hcs : cryptosafe = true
  · subst hcs; simp [elimFlagOp]
  · have hcsf : cryptosafe = false := by cases cryptosafe <;> simp_all
    subst hcsf
    cases f with
    | top => cases hm
    | clear =>
      have ha : a = 0 := hm
      subst ha
      cases op <;> simp [elimFlagOp, StepFlagOp]
    | set =>
      cases op <;> simp [elimFlagOp]
    | unknown =>
      cases op <;> simp [elimFlagOp]

/-- Block-ops forward & backward simulation under `f.models a`. -/
theorem elimFlagOps_step_iff (cryptosafe : Bool) (f : FlagFlow) (ops : List FlagOp)
    (a a' : Nat) (hm : f.models a) :
    StepFlagOps (elimFlagOps cryptosafe f ops) a a' ↔ StepFlagOps ops a a' := by
  induction ops generalizing f a with
  | nil =>
    simp only [elimFlagOps]
  | cons op rest ih =>
    simp only [elimFlagOps]
    constructor
    · intro h
      cases h with
      | cons _ _ _ a₁ _ h1 h2 =>
        have h1' : StepFlagOp op a a₁ := (elimFlagOp_step_iff cryptosafe f op a a₁ hm).mp h1
        have hm1 : (transferFlagOp op f).models a₁ := transferFlagOp_sound op f a a₁ hm h1'
        have h2' : StepFlagOps rest a₁ a' := (ih (transferFlagOp op f) a₁ hm1).mp h2
        exact StepFlagOps.cons op rest a a₁ a' h1' h2'
    · intro h
      cases h with
      | cons _ _ _ a₁ _ h1 h2 =>
        have h1' : StepFlagOp (elimFlagOp cryptosafe f op) a a₁ :=
          (elimFlagOp_step_iff cryptosafe f op a a₁ hm).mpr h1
        have hm1 : (transferFlagOp op f).models a₁ := transferFlagOp_sound op f a a₁ hm h1
        have h2' : StepFlagOps (elimFlagOps cryptosafe (transferFlagOp op f) rest) a₁ a' :=
          (ih (transferFlagOp op f) a₁ hm1).mpr h2
        exact StepFlagOps.cons _ _ a a₁ a' h1' h2'

/-- Single CFG step equivalence between `cfg` and `elimFlagCfg cfg env` whenever
    `env` models the current block state `(b, a)`. -/
theorem elimFlagCfg_step_iff (cfg : FlagCfg) (env : FlagEnv)
    (b b' : BlockId) (a a' : Nat) (hm : (env b).models a) :
    StepCfg (elimFlagCfg cfg env) b a b' a' ↔ StepCfg cfg b a b' a' := by
  by_cases hcs : cfg.cryptosafe = true
  · simp [elimFlagCfg, hcs]
  · have hcsf : cfg.cryptosafe = false := by cases h : cfg.cryptosafe <;> simp_all
    simp only [elimFlagCfg, hcsf, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hstep
      match hstep with
      | .jmp _ _ _ _ hb hterm hops =>
        have hops' : StepFlagOps (cfg.blocks b).ops a a' :=
          (elimFlagOps_step_iff false (env b) (cfg.blocks b).ops a a' hm).mp hops
        have hm' := transferFlagOps_sound (cfg.blocks b).ops (env b) a a' hm hops'
        cases horig : (cfg.blocks b).term with
        | ret =>
          simp [elimFlagTerm, horig] at hterm
        | jmp t0 =>
          simp [elimFlagTerm, horig] at hterm
          subst hterm
          exact StepCfg.jmp b t0 a a' hb horig hops'
        | brOpaque tb fb =>
          simp [elimFlagTerm, horig] at hterm
        | brFlagZero zb nzb =>
          cases hfout : transferFlagOps (cfg.blocks b).ops (env b) with
          | top => rw [hfout] at hm'; cases hm'
          | clear =>
            simp [elimFlagTerm, horig, hfout] at hterm
            subst hterm
            rw [hfout] at hm'
            exact StepCfg.brFlagZeroTrue b zb nzb a a' hb horig hops' hm'
          | set =>
            simp [elimFlagTerm, horig, hfout] at hterm
            subst hterm
            rw [hfout] at hm'
            have hnz : a' ≠ 0 := by
              simp only [FlagFlow.models] at hm'; omega
            exact StepCfg.brFlagZeroFalse b zb nzb a a' hb horig hops' hnz
          | unknown =>
            simp [elimFlagTerm, horig, hfout] at hterm
      | .brOpaqueTrue _ _ fb _ _ hb hterm hops =>
        have hops' := (elimFlagOps_step_iff false (env b) (cfg.blocks b).ops a a' hm).mp hops
        cases horig : (cfg.blocks b).term with
        | ret => simp [elimFlagTerm, horig] at hterm
        | jmp _ => simp [elimFlagTerm, horig] at hterm
        | brOpaque tb0 fb0 =>
          simp [elimFlagTerm, horig] at hterm
          rcases hterm with ⟨rfl, rfl⟩
          exact StepCfg.brOpaqueTrue b tb0 fb0 a a' hb horig hops'
        | brFlagZero zb nzb =>
          cases hfout : transferFlagOps (cfg.blocks b).ops (env b) <;>
            simp [elimFlagTerm, horig, hfout] at hterm
      | .brOpaqueFalse _ tb _ _ _ hb hterm hops =>
        have hops' := (elimFlagOps_step_iff false (env b) (cfg.blocks b).ops a a' hm).mp hops
        cases horig : (cfg.blocks b).term with
        | ret => simp [elimFlagTerm, horig] at hterm
        | jmp _ => simp [elimFlagTerm, horig] at hterm
        | brOpaque tb0 fb0 =>
          simp [elimFlagTerm, horig] at hterm
          rcases hterm with ⟨rfl, rfl⟩
          exact StepCfg.brOpaqueFalse b tb0 fb0 a a' hb horig hops'
        | brFlagZero zb nzb =>
          cases hfout : transferFlagOps (cfg.blocks b).ops (env b) <;>
            simp [elimFlagTerm, horig, hfout] at hterm
      | .brFlagZeroTrue _ _ nzb _ _ hb hterm hops hzero =>
        have hops' := (elimFlagOps_step_iff false (env b) (cfg.blocks b).ops a a' hm).mp hops
        cases horig : (cfg.blocks b).term with
        | ret => simp [elimFlagTerm, horig] at hterm
        | jmp _ => simp [elimFlagTerm, horig] at hterm
        | brOpaque _ _ => simp [elimFlagTerm, horig] at hterm
        | brFlagZero zb0 nzb0 =>
          cases hfout : transferFlagOps (cfg.blocks b).ops (env b) with
          | top =>
            simp [elimFlagTerm, horig, hfout] at hterm
            rcases hterm with ⟨rfl, rfl⟩
            exact StepCfg.brFlagZeroTrue b zb0 nzb0 a a' hb horig hops' hzero
          | clear => simp [elimFlagTerm, horig, hfout] at hterm
          | set => simp [elimFlagTerm, horig, hfout] at hterm
          | unknown =>
            simp [elimFlagTerm, horig, hfout] at hterm
            rcases hterm with ⟨rfl, rfl⟩
            exact StepCfg.brFlagZeroTrue b zb0 nzb0 a a' hb horig hops' hzero
      | .brFlagZeroFalse _ zb _ _ _ hb hterm hops hnz =>
        have hops' := (elimFlagOps_step_iff false (env b) (cfg.blocks b).ops a a' hm).mp hops
        cases horig : (cfg.blocks b).term with
        | ret => simp [elimFlagTerm, horig] at hterm
        | jmp _ => simp [elimFlagTerm, horig] at hterm
        | brOpaque _ _ => simp [elimFlagTerm, horig] at hterm
        | brFlagZero zb0 nzb0 =>
          cases hfout : transferFlagOps (cfg.blocks b).ops (env b) with
          | top =>
            simp [elimFlagTerm, horig, hfout] at hterm
            rcases hterm with ⟨rfl, rfl⟩
            exact StepCfg.brFlagZeroFalse b zb0 nzb0 a a' hb horig hops' hnz
          | clear => simp [elimFlagTerm, horig, hfout] at hterm
          | set => simp [elimFlagTerm, horig, hfout] at hterm
          | unknown =>
            simp [elimFlagTerm, horig, hfout] at hterm
            rcases hterm with ⟨rfl, rfl⟩
            exact StepCfg.brFlagZeroFalse b zb0 nzb0 a a' hb horig hops' hnz
    · intro hstep
      match hstep with
      | .jmp _ _ _ _ hb hterm hops =>
        have hops' := (elimFlagOps_step_iff false (env b) (cfg.blocks b).ops a a' hm).mpr hops
        exact StepCfg.jmp b b' a a' hb (by simp [elimFlagTerm, hterm]) hops'
      | .brOpaqueTrue _ _ fb _ _ hb hterm hops =>
        have hops' := (elimFlagOps_step_iff false (env b) (cfg.blocks b).ops a a' hm).mpr hops
        exact StepCfg.brOpaqueTrue b b' fb a a' hb (by simp [elimFlagTerm, hterm]) hops'
      | .brOpaqueFalse _ tb _ _ _ hb hterm hops =>
        have hops' := (elimFlagOps_step_iff false (env b) (cfg.blocks b).ops a a' hm).mpr hops
        exact StepCfg.brOpaqueFalse b tb b' a a' hb (by simp [elimFlagTerm, hterm]) hops'
      | .brFlagZeroTrue _ _ nzb _ _ hb hterm hops hzero =>
        have hops' := (elimFlagOps_step_iff false (env b) (cfg.blocks b).ops a a' hm).mpr hops
        have hm' := transferFlagOps_sound (cfg.blocks b).ops (env b) a a' hm hops
        cases hfout : transferFlagOps (cfg.blocks b).ops (env b) with
        | top => rw [hfout] at hm'; cases hm'
        | clear =>
          exact StepCfg.jmp b b' a a' hb (by simp [elimFlagTerm, hterm, hfout]) hops'
        | set =>
          rw [hfout] at hm'
          simp only [FlagFlow.models] at hm'
          omega
        | unknown =>
          exact StepCfg.brFlagZeroTrue b b' nzb a a' hb
            (by simp [elimFlagTerm, hterm, hfout]) hops' hzero
      | .brFlagZeroFalse _ zb _ _ _ hb hterm hops hnz =>
        have hops' := (elimFlagOps_step_iff false (env b) (cfg.blocks b).ops a a' hm).mpr hops
        have hm' := transferFlagOps_sound (cfg.blocks b).ops (env b) a a' hm hops
        cases hfout : transferFlagOps (cfg.blocks b).ops (env b) with
        | top => rw [hfout] at hm'; cases hm'
        | clear =>
          rw [hfout] at hm'
          simp only [FlagFlow.models] at hm'
          exact False.elim (hnz hm')
        | set =>
          exact StepCfg.jmp b b' a a' hb (by simp [elimFlagTerm, hterm, hfout]) hops'
        | unknown =>
          exact StepCfg.brFlagZeroFalse b zb b' a a' hb
            (by simp [elimFlagTerm, hterm, hfout]) hops' hnz

/-- End-to-end multi-step trace equivalence theorem for `FlagFlow` elimination:
    for ANY post-fixpoint `env` and any valid entry state `cfg.entryFlag.models a₀`,
    a state `(b, a)` is reachable in `elimFlagCfg cfg env` if and only if it is
    reachable in the original `cfg`! -/
theorem elimFlagCfg_reach_iff (cfg : FlagCfg) (env : FlagEnv)
    (hpf : IsPostFixpoint cfg env) (a₀ : Nat) (b : BlockId) (a : Nat)
    (hinit : cfg.entryFlag.models a₀) :
    ReachCfg (elimFlagCfg cfg env) cfg.entry a₀ b a ↔ ReachCfg cfg cfg.entry a₀ b a := by
  have hm0 : (env cfg.entry).models a₀ :=
    FlagFlow.models_mono cfg.entryFlag (env cfg.entry) a₀ hpf.1 hinit
  have hgen : ∀ b₁ a₁ b₂ a₂, (env b₁).models a₁ →
      (ReachCfg (elimFlagCfg cfg env) b₁ a₁ b₂ a₂ ↔ ReachCfg cfg b₁ a₁ b₂ a₂) := by
    intro b₁ a₁ b₂ a₂ hm₁
    constructor
    · intro hr
      induction hr with
      | refl _ _ => exact ReachCfg.refl _ _
      | step x y z ax ay az hs _ ih =>
        have hs' : StepCfg cfg x ax y ay := (elimFlagCfg_step_iff cfg env x y ax ay hm₁).mp hs
        have hmy : (env y).models ay := stepCfg_preserves_models cfg env hpf x y ax ay hm₁ hs'
        exact ReachCfg.step x y z ax ay az hs' (ih hmy)
    · intro hr
      induction hr with
      | refl _ _ => exact ReachCfg.refl _ _
      | step x y z ax ay az hs _ ih =>
        have hs' : StepCfg (elimFlagCfg cfg env) x ax y ay :=
          (elimFlagCfg_step_iff cfg env x y ax ay hm₁).mpr hs
        have hmy : (env y).models ay := stepCfg_preserves_models cfg env hpf x y ax ay hm₁ hs
        exact ReachCfg.step x y z ax ay az hs' (ih hmy)
  exact hgen cfg.entry a₀ b a hm0

/-- End-to-end theorem combining constructive `analyzeFlagCfg` and `elimFlagCfg`:
    for every closed CFG, running Kildall analysis and eliminating redundant
    `g_s1_bigint_active` checks preserves exact CFG reachability. -/
theorem analyze_and_elim_flagCfg_sound (cfg : FlagCfg) (hclosed : CfgClosed cfg)
    (a₀ : Nat) (b : BlockId) (a : Nat) (hinit : cfg.entryFlag.models a₀) :
    ReachCfg (elimFlagCfg cfg (analyzeFlagCfg cfg)) cfg.entry a₀ b a ↔
      ReachCfg cfg cfg.entry a₀ b a :=
  elimFlagCfg_reach_iff cfg (analyzeFlagCfg cfg)
    (analyzeFlagCfg_isPostFixpoint cfg hclosed) a₀ b a hinit

/-- Fail-closed theorem: `@cryptosafe` CFGs are never modified by `elimFlagCfg`. -/
theorem elimFlagCfg_cryptosafe_id (cfg : FlagCfg) (env : FlagEnv)
    (hcs : cfg.cryptosafe = true) :
    elimFlagCfg cfg env = cfg := by
  simp [elimFlagCfg, hcs]

/-- Fail-closed theorem: on `.unknown` paths, neither `intDupGuard`/`intDropGuard`
    nor `brFlagZero` is ever eliminated. -/
theorem elimFlagOp_unknown_id (cryptosafe : Bool) (op : FlagOp) :
    elimFlagOp cryptosafe .unknown op = op := by
  cases cryptosafe <;> cases op <;> rfl

theorem elimFlagTerm_unknown_id (cryptosafe : Bool) (term : FlagTerm) :
    elimFlagTerm cryptosafe .unknown term = term := by
  cases cryptosafe <;> cases term <;> rfl

/-! ## 11. Combined FTLC + `FlagFlow` Pipeline Composition Soundness -/

/-- Maps an `FtlcOp` to its `FlagOp` effect on `g_s1_bigint_active`:
    - Unchecked scalar/select ops and folded bounded div/mod are `pureScalar`.
    - Checked div/mod (`checked = true`) is `checkedIntOp`. -/
def ftlcOpToFlagOp (op : FtlcOp) : FlagOp :=
  match op with
  | .div _ _ true => .checkedIntOp
  | .mod _ _ true => .checkedIntOp
  | _             => .pureScalar

/-- FTLC bounded div/mod-to-select folding strictly preserves `FlagFlow`
    transfer semantics: folded ops only rewrite unchecked (`checked = false`)
    div/mod into `boundedDivSelect`/`boundedModSelect`, both of which are
    `pureScalar`! -/
theorem rewriteFtlcInstr_preserves_flagOp (cryptosafe : Bool) (benv : BoundsEnv)
    (ins : FtlcInstr) :
    ftlcOpToFlagOp (rewriteFtlcInstr cryptosafe benv ins).op = ftlcOpToFlagOp ins.op := by
  cases ins with
  | mk dst op =>
    cases op with
    | div x c checked =>
      cases checked with
      | true =>
        simp [rewriteFtlcInstr, canFoldBoundedDivMod, ftlcOpToFlagOp]
      | false =>
        simp only [rewriteFtlcInstr]
        split <;> rfl
    | mod x c checked =>
      cases checked with
      | true =>
        simp [rewriteFtlcInstr, canFoldBoundedDivMod, ftlcOpToFlagOp]
      | false =>
        simp only [rewriteFtlcInstr]
        split <;> rfl
    | constI64 _ => rfl
    | add _ _ => rfl
    | sub _ _ => rfl
    | boundedDivSelect _ _ => rfl
    | boundedModSelect _ _ => rfl
    | selectLt _ _ _ _ => rfl

/-- Combined pipeline theorem: if `FlagFlow` proves `.clear` (`g_s1_bigint_active = 0`)
    and `BoundsEnv` proves `0 ≤ x < 2 * c` with `0 < c ≤ I64_MAX`, then:
    1. Any checked `div`/`mod` can first have its `checked` bit stripped (since
       no BigInt operands exist when `g_s1_bigint_active = 0` and operands are
       in `i64`), and
    2. FTLC folds the stripped op into branchless `boundedDivSelect`/`boundedModSelect`
       with identical register result, zero `#divByZero` trap, zero `i64`
       speculative overflow, and `g_s1_bigint_active` preserved at `0`. -/
theorem combined_flagflow_clear_and_ftlc_fold_mod
    (benv : BoundsEnv) (ρ : RegEnv) (dst x c : RegId) (active : Nat)
    (hmod : benv.models ρ)
    (hclear : FlagFlow.clear.models active)
    (hnn : benv.provesNonNeg x = true)
    (hpos : benv.provesPos c = true)
    (hlt2 : benv.provesLtTwoMul x c = true)
    (hmax : benv.provesLeI64Max c = true) :
    active = 0 ∧
    rewriteFtlcInstr false benv { dst := dst, op := .mod x c false } =
      { dst := dst, op := .boundedModSelect x c } ∧
    evalFtlcInstr ρ { dst := dst, op := .boundedModSelect x c } =
      evalFtlcInstr ρ { dst := dst, op := .mod x c true } ∧
    transferFlagOp (ftlcOpToFlagOp (.boundedModSelect x c)) .clear = .clear := by
  have hgate : canFoldBoundedDivMod false benv x c false = true := by
    simp [canFoldBoundedDivMod, hnn, hpos, hlt2, hmax]
  have hrw : rewriteFtlcInstr false benv { dst := dst, op := .mod x c false } =
      { dst := dst, op := .boundedModSelect x c } := by
    simp [rewriteFtlcInstr, hgate]
  have heval : evalFtlcInstr ρ { dst := dst, op := .boundedModSelect x c } =
      evalFtlcInstr ρ { dst := dst, op := .mod x c false } := by
    rw [← hrw]
    exact rewriteFtlcInstr_sound false benv ρ { dst := dst, op := .mod x c false } hmod
  refine ⟨hclear, hrw, ?_, rfl⟩
  rw [heval]
  rfl

theorem combined_flagflow_clear_and_ftlc_fold_div
    (benv : BoundsEnv) (ρ : RegEnv) (dst x c : RegId) (active : Nat)
    (hmod : benv.models ρ)
    (hclear : FlagFlow.clear.models active)
    (hnn : benv.provesNonNeg x = true)
    (hpos : benv.provesPos c = true)
    (hlt2 : benv.provesLtTwoMul x c = true)
    (hmax : benv.provesLeI64Max c = true) :
    active = 0 ∧
    rewriteFtlcInstr false benv { dst := dst, op := .div x c false } =
      { dst := dst, op := .boundedDivSelect x c } ∧
    evalFtlcInstr ρ { dst := dst, op := .boundedDivSelect x c } =
      evalFtlcInstr ρ { dst := dst, op := .div x c true } ∧
    transferFlagOp (ftlcOpToFlagOp (.boundedDivSelect x c)) .clear = .clear := by
  have hgate : canFoldBoundedDivMod false benv x c false = true := by
    simp [canFoldBoundedDivMod, hnn, hpos, hlt2, hmax]
  have hrw : rewriteFtlcInstr false benv { dst := dst, op := .div x c false } =
      { dst := dst, op := .boundedDivSelect x c } := by
    simp [rewriteFtlcInstr, hgate]
  have heval : evalFtlcInstr ρ { dst := dst, op := .boundedDivSelect x c } =
      evalFtlcInstr ρ { dst := dst, op := .div x c false } := by
    rw [← hrw]
    exact rewriteFtlcInstr_sound false benv ρ { dst := dst, op := .div x c false } hmod
  refine ⟨hclear, hrw, ?_, rfl⟩
  rw [heval]
  rfl

/-! ## 12. Concrete Executable Counterexample Refutation Theorems -/

/-- Buggy FTLC fold using `x ≤ c` instead of `x < c`. -/
def buggyFoldModLe (x c : Int) : Int :=
  selectInt (decide (x ≤ c)) x (x - c)

def buggyFoldDivLe (x c : Int) : Int :=
  selectInt (decide (x ≤ c)) 0 1

/-- Buggy `FlagFlow` join that optimistically merges `clear ⊔ set = clear`. -/
def buggyFlagJoin (a b : FlagFlow) : FlagFlow :=
  match a, b with
  | .clear, .set => .clear
  | .set, .clear => .clear
  | _, _ => a.join b

/-- Buggy `FlagFlow` transfer function where `bigintDrop` keeps `.set` as `.set`
    and `opaqueCall` keeps `.clear` as `.clear`. -/
def buggyTransferFlagOp (op : FlagOp) (f : FlagFlow) : FlagFlow :=
  match f, op with
  | .set, .bigintDrop => .set
  | .clear, .opaqueCall => .clear
  | _, _ => transferFlagOp op f

/-- Counterexample 1 (Missing `x < 2 * c` Upper Bound):
    At `x = 10, c = 5` (`x = 2 * c`), `foldMod 10 5 = 5 ≠ 0 = 10 mod 5` and
    `foldDiv 10 5 = 1 ≠ 2 = 10 div 5`. -/
theorem counterexample_01_missing_upper_2c :
    foldMod 10 5 ≠ Int.emod 10 5 ∧
    foldDiv 10 5 ≠ Int.ediv 10 5 ∧
    foldMod 10 5 = 5 ∧ Int.emod 10 5 = 0 ∧
    foldDiv 10 5 = 1 ∧ Int.ediv 10 5 = 2 := by
  decide

/-- Counterexample 2 (Missing `0 ≤ x` Non-Negativity Guard):
    At `x = -1, c = 5`, `foldMod (-1) 5 = -1 ≠ 4 = Int.emod (-1) 5`;
    at `x = -6, c = 5`, `foldDiv (-6) 5 = 0 ≠ -1 = Int.tdiv (-6) 5`. -/
theorem counterexample_02_negative_dividend :
    foldMod (-1) 5 ≠ Int.emod (-1) 5 ∧
    foldDiv (-6) 5 ≠ Int.tdiv (-6) 5 ∧
    foldMod (-1) 5 = -1 ∧ Int.emod (-1) 5 = 4 ∧
    foldDiv (-6) 5 = 0 ∧ Int.tdiv (-6) 5 = -1 := by
  decide

/-- Counterexample 3 (Missing `0 < c` Guard — Zero Divisor Traps):
    At `x = 0, c = 0`, `checkedTDiv 0 0 = .divByZeroTrap` and
    `checkedTMod 0 0 = .divByZeroTrap`, whereas `foldDiv 0 0 = 1` and
    `foldMod 0 0 = 0` silently suppress the `#divByZero` trap. -/
theorem counterexample_03_zero_divisor_hides_trap :
    checkedTDiv 0 0 = .divByZeroTrap ∧
    checkedTMod 0 0 = .divByZeroTrap ∧
    foldDiv 0 0 = 1 ∧
    foldMod 0 0 = 0 := by
  decide

/-- Counterexample 4 (Missing `0 < c` Guard — Negative Divisor):
    At `x = 3, c = -5`, `foldMod 3 (-5) = 8 ≠ 3 = Int.tmod 3 (-5)` and
    `foldDiv 3 (-5) = 1 ≠ 0 = Int.tdiv 3 (-5)`. -/
theorem counterexample_04_negative_divisor :
    foldMod 3 (-5) ≠ Int.tmod 3 (-5) ∧
    foldDiv 3 (-5) ≠ Int.tdiv 3 (-5) ∧
    foldMod 3 (-5) = 8 ∧ Int.tmod 3 (-5) = 3 ∧
    foldDiv 3 (-5) = 1 ∧ Int.tdiv 3 (-5) = 0 := by
  decide

/-- Counterexample 5 (Off-by-One Strictness `x ≤ c` vs `x < c`):
    At `x = c = 5` (valid `0 ≤ x < 2 * c`), `buggyFoldModLe 5 5 = 5 ≠ 0` and
    `buggyFoldDivLe 5 5 = 0 ≠ 1`, while sound `foldMod 5 5 = 0` and `foldDiv 5 5 = 1`. -/
theorem counterexample_05_off_by_one_le_vs_lt :
    buggyFoldModLe 5 5 ≠ Int.emod 5 5 ∧
    buggyFoldDivLe 5 5 ≠ Int.ediv 5 5 ∧
    foldMod 5 5 = Int.emod 5 5 ∧
    foldDiv 5 5 = Int.ediv 5 5 := by
  decide

/-- Counterexample 6 (Speculative `i64` Overflow Without `c ≤ I64_MAX` / `2 * c` Bound):
    If `c = I64_MAX + 1` and `x = 0`, speculative `x - c = -9223372036854775808`
    still fits, but at `c = I64_MAX + 2` and `x = 0`, `x - c = I64_MIN - 1`
    overflows signed `i64` (`inI64Bool (0 - (I64_MAX + 2)) = false`)!
    Likewise `2 * I64_MAX` overflows signed `i64` (`inI64Bool (2 * I64_MAX) = false`). -/
theorem counterexample_06_speculative_i64_overflow :
    inI64Bool (0 - (I64_MAX + 2)) = false ∧
    inI64Bool (2 * I64_MAX) = false ∧
    inI64Bool (2 * HALF_I64_MAX) = true := by
  decide

/-- Counterexample 7 (Buggy Optimistic `FlagFlow` Join `clear ⊔ set = clear`):
    After an `if/else` where one arm is BigInt-free (`active = 0`) and the
    other arm allocates a BigInt (`active = 1`), `buggyFlagJoin .clear .set = .clear`
    falsely claims `active = 0`, which is refuted by `active = 1`, whereas
    sound `FlagFlow.join .clear .set = .unknown` preserves safety. -/
theorem counterexample_07_buggy_flagflow_join_clear_set :
    buggyFlagJoin .clear .set = .clear ∧
    ¬ (FlagFlow.clear.models 1) ∧
    FlagFlow.join .clear .set = .unknown ∧
    FlagFlow.unknown.models 1 := by
  refine ⟨rfl, ?_, rfl, trivial⟩
  simp [FlagFlow.models]

/-- Counterexample 8 (Buggy `bigintDrop` Keeping `.set` After Last BigInt Drop):
    When `active = 1` (modeled by `.set`), executing `bigintDrop` transitions
    `1 ↦ 0` (`StepFlagOp .bigintDrop 1 0`). `buggyTransferFlagOp .bigintDrop .set = .set`
    falsely claims `0 > 0`, whereas sound `transferFlagOp .bigintDrop .set = .unknown`. -/
theorem counterexample_08_buggy_bigint_drop_stays_set :
    StepFlagOp .bigintDrop 1 0 ∧
    buggyTransferFlagOp .bigintDrop .set = .set ∧
    ¬ (FlagFlow.set.models 0) ∧
    transferFlagOp .bigintDrop .set = .unknown ∧
    FlagFlow.unknown.models 0 := by
  refine ⟨rfl, rfl, ?_, rfl, trivial⟩
  simp [FlagFlow.models]

/-- Counterexample 9 (Buggy `opaqueCall` Preserving `.clear`):
    Starting from `active = 0` (`.clear`), an opaque call may allocate a BigInt
    (`StepFlagOp .opaqueCall 0 1`). `buggyTransferFlagOp .opaqueCall .clear = .clear`
    falsely claims `1 = 0`, whereas sound `transferFlagOp .opaqueCall .clear = .unknown`. -/
theorem counterexample_09_buggy_opaque_call_preserves_clear :
    StepFlagOp .opaqueCall 0 1 ∧
    buggyTransferFlagOp .opaqueCall .clear = .clear ∧
    ¬ (FlagFlow.clear.models 1) ∧
    transferFlagOp .opaqueCall .clear = .unknown ∧
    FlagFlow.unknown.models 1 := by
  refine ⟨trivial, rfl, ?_, rfl, trivial⟩
  simp [FlagFlow.models]

/-- Counterexample 10 (Uniterated 1-Pass Loop Analysis Misses Backedge BigInt Allocation):
    Consider a 2-block loop CFG:
    - Block 0 (entry/header): `brFlagZero 1 1` (entryFlag = `.clear`).
    - Block 1 (body): `bigintAlloc`, then `jmp 0` (backedge to header!).
    After 1 pass (`kildallStep cfg topEnv`), Block 0 has `.clear` (missing the
    backedge from Block 1!), which is NOT a post-fixpoint and is refuted on
    iteration 2 when Block 0 is reached with `active = 1`!
    Constructive `analyzeFlagCfg` converges to `.unknown` at Block 0. -/
def loopBackedgeCfg : FlagCfg :=
  { numBlocks := 2
    entry := 0
    entryFlag := .clear
    cryptosafe := false
    blocks := fun b =>
      match b with
      | 0 => { ops := [], term := .brFlagZero 1 1 }
      | _ => { ops := [.bigintAlloc], term := .jmp 0 } }

theorem counterexample_10_uniterated_loop_backedge :
    kildallStep loopBackedgeCfg topEnv 0 = .clear ∧
    ¬ IsPostFixpoint loopBackedgeCfg (kildallStep loopBackedgeCfg topEnv) ∧
    ReachCfg loopBackedgeCfg 0 0 0 1 ∧
    ¬ (FlagFlow.clear.models 1) ∧
    analyzeFlagCfg loopBackedgeCfg 0 = .unknown := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · intro hpf
    have h1 := hpf.2 0 1 (by decide)
    have h1_val : kildallStep loopBackedgeCfg topEnv 1 = .top := by decide
    have h0_val : kildallStep loopBackedgeCfg topEnv 0 = .clear := by decide
    rw [h0_val, h1_val] at h1
    cases h1
  · have hs1 : StepCfg loopBackedgeCfg 0 0 1 0 :=
      StepCfg.brFlagZeroTrue 0 1 1 0 0 (by decide) rfl (StepFlagOps.nil 0) rfl
    have hs2 : StepCfg loopBackedgeCfg 1 0 0 1 :=
      StepCfg.jmp 1 0 0 1 (by decide) rfl
        (StepFlagOps.cons .bigintAlloc [] 0 1 1 rfl (StepFlagOps.nil 1))
    exact ReachCfg.step 0 1 0 0 0 1 hs1 (ReachCfg.step 1 0 0 0 1 1 hs2 (ReachCfg.refl 0 1))
  · simp [FlagFlow.models]
  · decide

/-- Counterexample 11 (`@cryptosafe` Fail-Closed Rejection):
    Even when all mathematical preconditions for FTLC div/mod-select folding
    and `FlagFlow` check elimination hold, `@cryptosafe = true` forces both
    passes to leave the IR untouched verbatim. -/
theorem counterexample_11_cryptosafe_fail_closed :
    let benv : BoundsEnv :=
      { ranges := fun r => if r = 0 then IntRange.closed 0 9 else IntRange.closed 5 5
        rels := [] }
    canFoldBoundedDivMod false benv 0 1 false = true ∧
    canFoldBoundedDivMod true benv 0 1 false = false ∧
    rewriteFtlcInstr true benv { dst := 2, op := .mod 0 1 false } =
      { dst := 2, op := .mod 0 1 false } ∧
    elimFlagOp true .clear .intDropGuard = .intDropGuard ∧
    elimFlagTerm true .clear (.brFlagZero 1 2) = .brFlagZero 1 2 := by
  decide

end ZedVerify.FtlcBoundedDivModSelectAndFlagFlowSound
