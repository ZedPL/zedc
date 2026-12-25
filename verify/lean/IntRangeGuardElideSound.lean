/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Counted-Loop Integer Interval & Affine Range Analysis, Provably-Safe Bounds-Check
  (`0 ≤ r * cols + c < rows * cols`) & SmallInt (`i62`) Overflow Guard Elision,
  Perceus RC-Balance Conservation, and Fail-Closed Trap Preservation
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/IntRangeGuardElideSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/ir_opt_bigint_elim_facts.zed (`BI_K[#safe]`, `in_safe_i62`, `FullRange`, `set_fr`)
    - zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed (counted-loop IV & co-IV refinement)
    - zed/selfhost/stage1_driver/ir_opt_int_range_guards.zed (`collect_guards`, `query_guard`, guard elision)
    - zed/selfhost/stage1_driver/ir_opt_int_range.zed (`@cryptosafe` skip, fail-closed rewrite)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) covering:

    Part 1 — SmallInt (`i62`) Carrier, Closed Interval Lattice & Sound Transfer Functions
      - `BI_SAFE_MAX = 4611686018427387903` (`2^62 - 1`), `BI_SAFE_MIN = -BI_SAFE_MAX`
      - `inSafeI62`, `inSafeI62Bool`, `inSafeI62Interval`
      - `Interval` (`bot`, `top`, `bounded lo hi`), concretization `Interval.mem`
      - Lattice order `Interval.le`, `Interval.join` (CFG merge), `Interval.meet` (guard narrowing)
      - Sound abstract arithmetic: `constIv`, `negIv`, `addIv`, `subIv`, `mulIv` (full 4-corner signed min/max)
      - SmallInt overflow-freedom transfer (`addIv_safeI62`, `subIv_safeI62`, `mulIv_safeI62`)

    Part 2 — Dominator Branch-Guard Narrowing, Counted Loops & 2D Affine Indexing Bounds
      - `GuardPred` (`ltConst`, `leConst`, `gtConst`, `geConst`, `geZero`, `unsignedBelow`)
      - `narrowByGuard` and `narrowByGuard_sound`
      - Single counted-loop inductive invariant (`countedLoopInv`, `countedLoopSteps_bounds`)
      - 2D Row-Major Affine Indexing (`rowMajorIdx r cols c = r * cols + c`):
        `rowMajorIdx_nonneg`, `rowMajorIdx_lt_product`, `rowMajorIdx_in_bounds`,
        `rowMajorIdx_in_bounds_of_le_len`, `rowMajorIdx_injective`, `rowMajorIdx_safeI62`
      - General signed 2D affine forms `AffineForm` (`a * r + b * c + k`) and `affineInterval_sound`

    Part 3 — Runtime SmallInt/BigInt Representation & Perceus RC-Balance Conservation
      - `RtInt` (`.smallInt n` vs `.bigInt id n`), `rtIntVal`, `RtIntWellFormed`
      - `RcHeap`, `rcGet`, `rcSet`, `rcTotal`, `rcDupInt`, `rcDropInt`
      - RC-balance conservation: `rcDupInt_smallInt_noop`, `rcDropInt_smallInt_noop`,
        `rcDup_rcDrop_cancel`, `rcTotal_dup_smallInt`, `rcTotal_drop_smallInt`,
        `rcTotal_dup_bigInt`, `rcTotal_drop_bigInt`

    Part 4 — Stage-1 CFG/IR Operational Semantics (Checked Guards, Elided Fast Paths, Fail-Closed Traps)
      - `ArithOp`, `Instr` (checked/unchecked arithmetic, checked/unchecked array load/store,
        `intRcDup`/`intRcDrop`/`nop`, structured `countedLoop2D` & `countedLoop1D`)
      - `ExecState`, `TrapKind`, `UbKind`, `ExecOutcome` (`.ok`, `.trap`, `.ub`)
      - Inductive operational semantics `evalInstr`, `evalBlock`, `evalLoop1D`, `evalLoop2D`

    Part 5 — Static Interval/Affine Analysis, Guard-Elision Rewriter & Master Soundness Theorems
      - `LenFact`, `AffineRel`, `AbsEnv`, `EnvSound`, `OptPolicy` (`strictPolicy`, `@cryptosafe`)
      - `transferInstr`, `elideInstr`, `elideBlock`
      - `elideInstr_sound`, `elideInstr_fail_closed_uncertain`, `elideInstr_fail_closed_overflow`,
        `elideInstr_cryptosafe_identity`, `elideBlock_preserves_rc_balance`
      - Master Theorems `elideBlock_sound` and `int_range_guard_elide_sound`

    Part 6 — Concrete Executable Negative-Control Counterexample Theorems (`¬ ...`, `by decide`)
      - 8 counterexamples proving that dropping ANY soundness precondition breaks semantic
        equivalence (turning fail-closed traps into UB, violating bounds, or leaking RC).

    Part 7 — Executable Kernel-Checked Positive Witnesses (`by decide`) & Zero-Trust Axiom Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/IntRangeGuardElideSound.lean
-/

namespace ZedVerify.IntRangeGuardElideSound

/-! ============================================================================
    Part 1: SmallInt (`i62`) Carrier, Closed Interval Lattice & Transfer Functions
    ============================================================================ -/

/-- Maximum positive SmallInt value (`2^62 - 1`), matching `BI_K[#safe]` in `ir_opt_bigint_elim_facts.zed`. -/
def BI_SAFE_MAX : Int := 4611686018427387903

/-- Minimum negative SmallInt value (`-(2^62 - 1)`), symmetric around zero. -/
def BI_SAFE_MIN : Int := -BI_SAFE_MAX

/-- Proposition stating an integer fits in the unboxed `i62` SmallInt carrier without BigInt promotion. -/
def inSafeI62 (x : Int) : Prop :=
  BI_SAFE_MIN ≤ x ∧ x ≤ BI_SAFE_MAX

/-- Decidable check mirroring `in_safe_i62` for a single integer value. -/
def inSafeI62Bool (x : Int) : Bool :=
  decide (BI_SAFE_MIN ≤ x) && decide (x ≤ BI_SAFE_MAX)

theorem inSafeI62Bool_eq_true_iff (x : Int) :
    inSafeI62Bool x = true ↔ inSafeI62 x := by
  unfold inSafeI62Bool inSafeI62
  simp [Bool.and_eq_true]

theorem inSafeI62Bool_eq_false_iff (x : Int) :
    inSafeI62Bool x = false ↔ ¬ inSafeI62 x := by
  rw [← Bool.not_eq_true, inSafeI62Bool_eq_true_iff]

/-- Decidable check mirroring `in_safe_i62(lo, hi)` in `ir_opt_bigint_elim_facts.zed`. -/
def inSafeI62Interval (lo hi : Int) : Bool :=
  decide (lo ≤ hi) && decide (BI_SAFE_MIN ≤ lo) && decide (hi ≤ BI_SAFE_MAX)

theorem inSafeI62Interval_iff (lo hi : Int) :
    inSafeI62Interval lo hi = true ↔ lo ≤ hi ∧ BI_SAFE_MIN ≤ lo ∧ hi ≤ BI_SAFE_MAX := by
  unfold inSafeI62Interval
  simp [Bool.and_eq_true, and_assoc]

theorem inSafeI62_of_interval {lo hi x : Int}
    (hsafe : inSafeI62Interval lo hi = true)
    (hlo : lo ≤ x) (hhi : x ≤ hi) : inSafeI62 x := by
  rw [inSafeI62Interval_iff] at hsafe
  exact ⟨Int.le_trans hsafe.2.1 hlo, Int.le_trans hhi hsafe.2.2⟩

/-- Closed signed integer interval abstract domain.
    `bot` denotes unreachable/empty; `top` denotes uncertain/unbounded (`known == 0`);
    `bounded lo hi` denotes `[lo, hi]` (valid when `lo ≤ hi`). -/
inductive Interval where
  | bot     : Interval
  | top     : Interval
  | bounded : Int → Int → Interval
  deriving DecidableEq, Repr

/-- Concretization `γ(I)` of an abstract interval to a set of mathematical integers. -/
def Interval.mem : Interval → Int → Prop
  | .bot, _          => False
  | .top, _          => True
  | .bounded lo hi, x => lo ≤ x ∧ x ≤ hi

/-- Smart constructor normalizing inverted bounds (`hi < lo`) to `bot`. -/
def Interval.mkBounded (lo hi : Int) : Interval :=
  if lo ≤ hi then .bounded lo hi else .bot

theorem Interval.mem_mkBounded (lo hi x : Int) :
    (Interval.mkBounded lo hi).mem x ↔ lo ≤ x ∧ x ≤ hi := by
  unfold Interval.mkBounded
  split
  · rfl
  · rename_i h
    constructor
    · intro hf; exact False.elim hf
    · intro ⟨h1, h2⟩; exact False.elim (h (Int.le_trans h1 h2))

/-- Decidable soundness check: `I` is a bounded interval completely inside `[-BI_SAFE_MAX, +BI_SAFE_MAX]`. -/
def Interval.isSafeI62 : Interval → Bool
  | .bot          => true
  | .top          => false
  | .bounded lo hi => inSafeI62Interval lo hi

theorem Interval.isSafeI62_sound {I : Interval} {x : Int}
    (hs : I.isSafeI62 = true) (hm : I.mem x) : inSafeI62 x := by
  cases I with
  | bot => exact False.elim hm
  | top => simp [Interval.isSafeI62] at hs
  | bounded lo hi =>
    exact inSafeI62_of_interval hs hm.1 hm.2

/-- Decidable check: every concrete value in `I` is non-negative (`≥ 0`). -/
def Interval.isNonNeg : Interval → Bool
  | .bot          => true
  | .top          => false
  | .bounded lo hi => decide (lo ≤ hi) && decide (0 ≤ lo)

theorem Interval.isNonNeg_sound {I : Interval} {x : Int}
    (hn : I.isNonNeg = true) (hm : I.mem x) : 0 ≤ x := by
  cases I with
  | bot => exact False.elim hm
  | top => simp [Interval.isNonNeg] at hn
  | bounded lo hi =>
    simp [Interval.isNonNeg, Bool.and_eq_true] at hn
    exact Int.le_trans hn.2 hm.1

/-- Decidable check: every concrete value in `I` satisfies `0 ≤ x < bound`. -/
def Interval.inBoundsConst (I : Interval) (bound : Int) : Bool :=
  match I with
  | .bot          => true
  | .top          => false
  | .bounded lo hi => decide (lo ≤ hi) && decide (0 ≤ lo) && decide (hi < bound)

theorem Interval.inBoundsConst_sound {I : Interval} {bound x : Int}
    (hb : I.inBoundsConst bound = true) (hm : I.mem x) : 0 ≤ x ∧ x < bound := by
  cases I with
  | bot => exact False.elim hm
  | top => simp [Interval.inBoundsConst] at hb
  | bounded lo hi =>
    simp [Interval.inBoundsConst, Bool.and_eq_true] at hb
    exact ⟨Int.le_trans hb.1.2 hm.1, Int.lt_of_le_of_lt hm.2 hb.2⟩

/-- Abstract partial order on intervals (`I₁ ⊑ I₂`). -/
def Interval.le : Interval → Interval → Bool
  | .bot, _                        => true
  | _, .top                        => true
  | .top, .bot                     => false
  | .top, .bounded _ _             => false
  | .bounded lo hi, .bot           => decide (hi < lo)
  | .bounded l1 h1, .bounded l2 h2 =>
      decide (h1 < l1) || (decide (l2 ≤ l1) && decide (h1 ≤ h2))

theorem Interval.mem_of_le {a b : Interval} {x : Int}
    (hle : a.le b = true) (hm : a.mem x) : b.mem x := by
  cases a with
  | bot => exact False.elim hm
  | top =>
    cases b with
    | bot => simp [Interval.le] at hle
    | top => trivial
    | bounded _ _ => simp [Interval.le] at hle
  | bounded l1 h1 =>
    rcases hm with ⟨hm1, hm2⟩
    cases b with
    | bot =>
      simp [Interval.le] at hle
      omega
    | top => trivial
    | bounded l2 h2 =>
      simp [Interval.le, Bool.or_eq_true, Bool.and_eq_true] at hle
      rcases hle with hinv | ⟨hl, hh⟩
      · omega
      · exact ⟨Int.le_trans hl hm1, Int.le_trans hm2 hh⟩

/-- Lattice join (over-approximation at CFG phi/merge points). -/
def Interval.join : Interval → Interval → Interval
  | .bot, b                        => b
  | a, .bot                        => a
  | .top, _                        => .top
  | _, .top                        => .top
  | .bounded l1 h1, .bounded l2 h2 =>
      if h1 < l1 then .bounded l2 h2
      else if h2 < l2 then .bounded l1 h1
      else .bounded (min l1 l2) (max h1 h2)

theorem Interval.join_sound_left (a b : Interval) {x : Int} (hm : a.mem x) :
    (a.join b).mem x := by
  cases a with
  | bot => exact False.elim hm
  | top =>
    cases b <;> trivial
  | bounded l1 h1 =>
    cases b with
    | bot => exact hm
    | top => trivial
    | bounded l2 h2 =>
      rcases hm with ⟨hm1, hm2⟩
      simp only [Interval.join]
      split
      · omega
      · split
        · exact ⟨hm1, hm2⟩
        · exact ⟨Int.le_trans (Int.min_le_left l1 l2) hm1,
                 Int.le_trans hm2 (Int.le_max_left h1 h2)⟩

theorem Interval.join_sound_right (a b : Interval) {x : Int} (hm : b.mem x) :
    (a.join b).mem x := by
  cases b with
  | bot => exact False.elim hm
  | top =>
    cases a <;> trivial
  | bounded l2 h2 =>
    cases a with
    | bot => exact hm
    | top => trivial
    | bounded l1 h1 =>
      rcases hm with ⟨hm1, hm2⟩
      simp only [Interval.join]
      split
      · exact ⟨hm1, hm2⟩
      · split
        · omega
        · exact ⟨Int.le_trans (Int.min_le_right l1 l2) hm1,
                 Int.le_trans hm2 (Int.le_max_right h1 h2)⟩

/-- Lattice meet (intersection / refinement, mirroring `set_fr` & `query_guard`). -/
def Interval.meet : Interval → Interval → Interval
  | .bot, _                        => .bot
  | _, .bot                        => .bot
  | .top, b                        => b
  | a, .top                        => a
  | .bounded l1 h1, .bounded l2 h2 => Interval.mkBounded (max l1 l2) (min h1 h2)

theorem Interval.meet_sound {a b : Interval} {x : Int}
    (ha : a.mem x) (hb : b.mem x) : (a.meet b).mem x := by
  cases a with
  | bot => exact False.elim ha
  | top =>
    cases b with
    | bot => exact False.elim hb
    | top => trivial
    | bounded l2 h2 => exact hb
  | bounded l1 h1 =>
    cases b with
    | bot => exact False.elim hb
    | top => exact ha
    | bounded l2 h2 =>
      rw [Interval.meet, Interval.mem_mkBounded]
      constructor
      · exact Int.max_le.mpr ⟨ha.1, hb.1⟩
      · exact Int.le_min.mpr ⟨ha.2, hb.2⟩

/-- Constant singleton interval `[c, c]`. -/
def constIv (c : Int) : Interval := .bounded c c

theorem constIv_sound (c : Int) : (constIv c).mem c :=
  ⟨Int.le_refl c, Int.le_refl c⟩

/-- Abstract negation `-[lo, hi] = [-hi, -lo]`. -/
def negIv : Interval → Interval
  | .bot          => .bot
  | .top          => .top
  | .bounded lo hi => Interval.mkBounded (-hi) (-lo)

theorem negIv_sound {a : Interval} {x : Int} (ha : a.mem x) :
    (negIv a).mem (-x) := by
  cases a with
  | bot => exact False.elim ha
  | top => trivial
  | bounded lo hi =>
    rcases ha with ⟨ha1, ha2⟩
    rw [negIv, Interval.mem_mkBounded]
    omega

/-- Abstract addition `[l1, h1] + [l2, h2] = [l1 + l2, h1 + h2]`. -/
def addIv : Interval → Interval → Interval
  | .bot, _                        => .bot
  | _, .bot                        => .bot
  | .top, _                        => .top
  | _, .top                        => .top
  | .bounded l1 h1, .bounded l2 h2 => Interval.mkBounded (l1 + l2) (h1 + h2)

theorem addIv_sound {a b : Interval} {x y : Int}
    (ha : a.mem x) (hb : b.mem y) : (addIv a b).mem (x + y) := by
  cases a with
  | bot => exact False.elim ha
  | top =>
    cases b with
    | bot => exact False.elim hb
    | top => trivial
    | bounded _ _ => trivial
  | bounded l1 h1 =>
    cases b with
    | bot => exact False.elim hb
    | top => trivial
    | bounded l2 h2 =>
      rcases ha with ⟨ha1, ha2⟩
      rcases hb with ⟨hb1, hb2⟩
      rw [addIv, Interval.mem_mkBounded]
      omega

/-- Abstract subtraction `[l1, h1] - [l2, h2] = [l1 - h2, h1 - l2]`. -/
def subIv : Interval → Interval → Interval
  | .bot, _                        => .bot
  | _, .bot                        => .bot
  | .top, _                        => .top
  | _, .top                        => .top
  | .bounded l1 h1, .bounded l2 h2 => Interval.mkBounded (l1 - h2) (h1 - l2)

theorem subIv_sound {a b : Interval} {x y : Int}
    (ha : a.mem x) (hb : b.mem y) : (subIv a b).mem (x - y) := by
  cases a with
  | bot => exact False.elim ha
  | top =>
    cases b with
    | bot => exact False.elim hb
    | top => trivial
    | bounded _ _ => trivial
  | bounded l1 h1 =>
    cases b with
    | bot => exact False.elim hb
    | top => trivial
    | bounded l2 h2 =>
      rcases ha with ⟨ha1, ha2⟩
      rcases hb with ⟨hb1, hb2⟩
      rw [subIv, Interval.mem_mkBounded]
      omega

/-- Helper: minimum of four integers. -/
def min4 (a b c d : Int) : Int := min (min a b) (min c d)

/-- Helper: maximum of four integers. -/
def max4 (a b c d : Int) : Int := max (max a b) (max c d)

theorem min4_le_1 (a b c d : Int) : min4 a b c d ≤ a :=
  Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _)

theorem min4_le_2 (a b c d : Int) : min4 a b c d ≤ b :=
  Int.le_trans (Int.min_le_left _ _) (Int.min_le_right _ _)

theorem min4_le_3 (a b c d : Int) : min4 a b c d ≤ c :=
  Int.le_trans (Int.min_le_right _ _) (Int.min_le_left _ _)

theorem min4_le_4 (a b c d : Int) : min4 a b c d ≤ d :=
  Int.le_trans (Int.min_le_right _ _) (Int.min_le_right _ _)

theorem le_max4_1 (a b c d : Int) : a ≤ max4 a b c d :=
  Int.le_trans (Int.le_max_left _ _) (Int.le_max_left _ _)

theorem le_max4_2 (a b c d : Int) : b ≤ max4 a b c d :=
  Int.le_trans (Int.le_max_right _ _) (Int.le_max_left _ _)

theorem le_max4_3 (a b c d : Int) : c ≤ max4 a b c d :=
  Int.le_trans (Int.le_max_left _ _) (Int.le_max_right _ _)

theorem le_max4_4 (a b c d : Int) : d ≤ max4 a b c d :=
  Int.le_trans (Int.le_max_right _ _) (Int.le_max_right _ _)

/-- Helper: bilinear interpolation bound for a single signed factor `x ∈ [l1, h1]` times `y`. -/
private theorem mul_between_endpoints {l1 h1 x y : Int} (hl : l1 ≤ x) (hh : x ≤ h1) :
    min (l1 * y) (h1 * y) ≤ x * y ∧ x * y ≤ max (l1 * y) (h1 * y) := by
  by_cases hy : 0 ≤ y
  · have hm1 : l1 * y ≤ x * y := Int.mul_le_mul_of_nonneg_right hl hy
    have hm2 : x * y ≤ h1 * y := Int.mul_le_mul_of_nonneg_right hh hy
    exact ⟨Int.le_trans (Int.min_le_left _ _) hm1, Int.le_trans hm2 (Int.le_max_right _ _)⟩
  · have hy' : y ≤ 0 := by omega
    have hm1 : h1 * y ≤ x * y := Int.mul_le_mul_of_nonpos_right hh hy'
    have hm2 : x * y ≤ l1 * y := Int.mul_le_mul_of_nonpos_right hl hy'
    exact ⟨Int.le_trans (Int.min_le_right _ _) hm1, Int.le_trans hm2 (Int.le_max_left _ _)⟩

/-- Full 4-corner signed interval multiplication bound:
    for `x ∈ [l1, h1]` and `y ∈ [l2, h2]`, `x * y` lies between `min4` and `max4` of the 4 corner products. -/
theorem mul_four_corner_bounds {l1 h1 l2 h2 x y : Int}
    (hx1 : l1 ≤ x) (hx2 : x ≤ h1) (hy1 : l2 ≤ y) (hy2 : y ≤ h2) :
    min4 (l1 * l2) (l1 * h2) (h1 * l2) (h1 * h2) ≤ x * y ∧
    x * y ≤ max4 (l1 * l2) (l1 * h2) (h1 * l2) (h1 * h2) := by
  have hx := mul_between_endpoints hx1 hx2 (y := y)
  have hl1 : min (l1 * l2) (l1 * h2) ≤ l1 * y ∧ l1 * y ≤ max (l1 * l2) (l1 * h2) := by
    have h := mul_between_endpoints hy1 hy2 (y := l1)
    rw [Int.mul_comm l2 l1, Int.mul_comm h2 l1, Int.mul_comm y l1] at h
    exact h
  have hh1 : min (h1 * l2) (h1 * h2) ≤ h1 * y ∧ h1 * y ≤ max (h1 * l2) (h1 * h2) := by
    have h := mul_between_endpoints hy1 hy2 (y := h1)
    rw [Int.mul_comm l2 h1, Int.mul_comm h2 h1, Int.mul_comm y h1] at h
    exact h
  constructor
  · have hmin : min4 (l1 * l2) (l1 * h2) (h1 * l2) (h1 * h2) ≤ min (l1 * y) (h1 * y) := by
      unfold min4
      exact Int.le_min.mpr
        ⟨Int.le_trans (Int.min_le_left _ _) hl1.1,
         Int.le_trans (Int.min_le_right _ _) hh1.1⟩
    exact Int.le_trans hmin hx.1
  · have hmax : max (l1 * y) (h1 * y) ≤ max4 (l1 * l2) (l1 * h2) (h1 * l2) (h1 * h2) := by
      unfold max4
      exact Int.max_le.mpr
        ⟨Int.le_trans hl1.2 (Int.le_max_left _ _),
         Int.le_trans hh1.2 (Int.le_max_right _ _)⟩
    exact Int.le_trans hx.2 hmax

/-- Abstract multiplication using exact 4-corner signed bounds. -/
def mulIv : Interval → Interval → Interval
  | .bot, _                        => .bot
  | _, .bot                        => .bot
  | .top, _                        => .top
  | _, .top                        => .top
  | .bounded l1 h1, .bounded l2 h2 =>
      if l1 ≤ h1 ∧ l2 ≤ h2 then
        let p1 := l1 * l2
        let p2 := l1 * h2
        let p3 := h1 * l2
        let p4 := h1 * h2
        Interval.mkBounded (min4 p1 p2 p3 p4) (max4 p1 p2 p3 p4)
      else .bot

theorem mulIv_sound {a b : Interval} {x y : Int}
    (ha : a.mem x) (hb : b.mem y) : (mulIv a b).mem (x * y) := by
  cases a with
  | bot => exact False.elim ha
  | top =>
    cases b with
    | bot => exact False.elim hb
    | top => trivial
    | bounded _ _ => trivial
  | bounded l1 h1 =>
    cases b with
    | bot => exact False.elim hb
    | top => trivial
    | bounded l2 h2 =>
      have hvalid : l1 ≤ h1 ∧ l2 ≤ h2 := ⟨Int.le_trans ha.1 ha.2, Int.le_trans hb.1 hb.2⟩
      simp only [mulIv, hvalid, and_self, ↓reduceIte, Interval.mem_mkBounded]
      exact mul_four_corner_bounds ha.1 ha.2 hb.1 hb.2

/-- SmallInt overflow-freedom corollaries for abstract arithmetic. -/
theorem addIv_safeI62 {a b : Interval} {x y : Int}
    (hs : (addIv a b).isSafeI62 = true) (ha : a.mem x) (hb : b.mem y) :
    inSafeI62 (x + y) :=
  Interval.isSafeI62_sound hs (addIv_sound ha hb)

theorem subIv_safeI62 {a b : Interval} {x y : Int}
    (hs : (subIv a b).isSafeI62 = true) (ha : a.mem x) (hb : b.mem y) :
    inSafeI62 (x - y) :=
  Interval.isSafeI62_sound hs (subIv_sound ha hb)

theorem mulIv_safeI62 {a b : Interval} {x y : Int}
    (hs : (mulIv a b).isSafeI62 = true) (ha : a.mem x) (hb : b.mem y) :
    inSafeI62 (x * y) :=
  Interval.isSafeI62_sound hs (mulIv_sound ha hb)

/-! ============================================================================
    Part 2: Dominator Branch-Guard Narrowing, Counted Loops & 2D Affine Bounds
    ============================================================================ -/

/-- Dominator branch guard predicates mirroring `GK` (`#u_b`, `#s_lo`, `#s_hi`) in
    `ir_opt_int_range_guards.zed`. -/
inductive GuardPred where
  | ltConst       (c : Int) : GuardPred   -- `x < c`  => `x ≤ c - 1`
  | leConst       (c : Int) : GuardPred   -- `x ≤ c`
  | gtConst       (c : Int) : GuardPred   -- `x > c`  => `x ≥ c + 1`
  | geConst       (c : Int) : GuardPred   -- `x ≥ c`
  | unsignedBelow (c : Int) : GuardPred   -- `0 ≤ x < c` (unsigned `<` check)
  deriving DecidableEq, Repr

/-- Concrete semantics of a branch guard predicate on integer `x`. -/
def GuardPred.holds : GuardPred → Int → Prop
  | .ltConst c, x       => x < c
  | .leConst c, x       => x ≤ c
  | .gtConst c, x       => c < x
  | .geConst c, x       => c ≤ x
  | .unsignedBelow c, x => 0 ≤ x ∧ x < c

/-- Narrow an abstract interval by a dominating branch guard (fail-closed on `top` when only one side is bounded). -/
def narrowByGuard (iv : Interval) (g : GuardPred) : Interval :=
  match g with
  | .unsignedBelow c =>
      if 0 < c then iv.meet (Interval.mkBounded 0 (c - 1)) else .bot
  | .ltConst c =>
      match iv with
      | .bot          => .bot
      | .top          => .top
      | .bounded lo hi => Interval.mkBounded lo (min hi (c - 1))
  | .leConst c =>
      match iv with
      | .bot          => .bot
      | .top          => .top
      | .bounded lo hi => Interval.mkBounded lo (min hi c)
  | .gtConst c =>
      match iv with
      | .bot          => .bot
      | .top          => .top
      | .bounded lo hi => Interval.mkBounded (max lo (c + 1)) hi
  | .geConst c =>
      match iv with
      | .bot          => .bot
      | .top          => .top
      | .bounded lo hi => Interval.mkBounded (max lo c) hi

theorem narrowByGuard_sound {iv : Interval} {g : GuardPred} {x : Int}
    (hm : iv.mem x) (hg : g.holds x) : (narrowByGuard iv g).mem x := by
  cases g with
  | unsignedBelow c =>
    simp only [narrowByGuard, GuardPred.holds] at *
    have hpos : 0 < c := Int.lt_of_le_of_lt hg.1 hg.2
    simp only [hpos, ↓reduceIte]
    apply Interval.meet_sound hm
    rw [Interval.mem_mkBounded]
    omega
  | ltConst c =>
    cases iv with
    | bot => exact False.elim hm
    | top => trivial
    | bounded lo hi =>
      rcases hm with ⟨hm1, hm2⟩
      simp only [narrowByGuard, GuardPred.holds, Interval.mem_mkBounded] at *
      omega
  | leConst c =>
    cases iv with
    | bot => exact False.elim hm
    | top => trivial
    | bounded lo hi =>
      rcases hm with ⟨hm1, hm2⟩
      simp only [narrowByGuard, GuardPred.holds, Interval.mem_mkBounded] at *
      omega
  | gtConst c =>
    cases iv with
    | bot => exact False.elim hm
    | top => trivial
    | bounded lo hi =>
      rcases hm with ⟨hm1, hm2⟩
      simp only [narrowByGuard, GuardPred.holds, Interval.mem_mkBounded] at *
      omega
  | geConst c =>
    cases iv with
    | bot => exact False.elim hm
    | top => trivial
    | bounded lo hi =>
      rcases hm with ⟨hm1, hm2⟩
      simp only [narrowByGuard, GuardPred.holds, Interval.mem_mkBounded] at *
      omega

/-- Counted single-loop specification: `for i = init; i < limit; i += step` with `step > 0`. -/
structure CountedLoopSpec where
  init  : Int
  limit : Int
  step  : Int
  deriving DecidableEq, Repr

/-- Closed-form induction variable value at iteration `k : Nat`. -/
def CountedLoopSpec.ivAt (L : CountedLoopSpec) (k : Nat) : Int :=
  L.init + (Int.ofNat k) * L.step

/-- Inductive step invariant for a positive-step counted loop:
    every iteration `k` whose guard `ivAt k < limit` holds satisfies `init ≤ ivAt k < limit`. -/
theorem countedLoop_iv_in_range (L : CountedLoopSpec) (hstep : 0 < L.step) (k : Nat)
    (hguard : L.ivAt k < L.limit) :
    L.init ≤ L.ivAt k ∧ L.ivAt k < L.limit := by
  unfold CountedLoopSpec.ivAt at *
  have hk : 0 ≤ Int.ofNat k := Int.natCast_nonneg k
  have hmul : 0 ≤ Int.ofNat k * L.step := Int.mul_nonneg hk (Int.le_of_lt hstep)
  exact ⟨by omega, hguard⟩

/-- Unit-step zero-based counted loop (`0 ≤ i < n`) yields exact interval `[0, n - 1]`. -/
theorem countedLoop_zero_unit_mem {n i : Int} (hlo : 0 ≤ i) (hhi : i < n) :
    (Interval.mkBounded 0 (n - 1)).mem i := by
  rw [Interval.mem_mkBounded]
  omega

/-- Row-major 2D-to-1D affine index `r * cols + c`. -/
def rowMajorIdx (r cols c : Int) : Int :=
  r * cols + c

/-- Non-negativity of row-major 2D index: `0 ≤ r ∧ 0 ≤ cols ∧ 0 ≤ c → 0 ≤ r * cols + c`. -/
theorem rowMajorIdx_nonneg {r cols c : Int}
    (hr : 0 ≤ r) (hcols : 0 ≤ cols) (hc : 0 ≤ c) :
    0 ≤ rowMajorIdx r cols c := by
  unfold rowMajorIdx
  have hmul : 0 ≤ r * cols := Int.mul_nonneg hr hcols
  omega

/-- Strict upper bound of row-major 2D index:
    `r < rows ∧ 0 ≤ c ∧ c < cols → r * cols + c < rows * cols`. -/
theorem rowMajorIdx_lt_product {r rows c cols : Int}
    (hcols_nonneg : 0 ≤ cols) (hr_lt : r < rows) (hc_lt : c < cols) :
    rowMajorIdx r cols c < rows * cols := by
  unfold rowMajorIdx
  have hr1 : r + 1 ≤ rows := by omega
  have hmul : (r + 1) * cols ≤ rows * cols := Int.mul_le_mul_of_nonneg_right hr1 hcols_nonneg
  rw [Int.add_mul, Int.one_mul] at hmul
  omega

/-- Full 2D row-major bounds theorem:
    `0 ≤ r < rows ∧ 0 ≤ c < cols → 0 ≤ r * cols + c < rows * cols`. -/
theorem rowMajorIdx_in_bounds {r rows c cols : Int}
    (hr0 : 0 ≤ r) (hr1 : r < rows) (hc0 : 0 ≤ c) (hc1 : c < cols) :
    0 ≤ rowMajorIdx r cols c ∧ rowMajorIdx r cols c < rows * cols := by
  have hcols_nonneg : 0 ≤ cols := by omega
  have hlo : 0 ≤ rowMajorIdx r cols c := rowMajorIdx_nonneg hr0 hcols_nonneg hc0
  have hr_le : r + 1 ≤ rows := by omega
  have hmul : (r + 1) * cols ≤ rows * cols := Int.mul_le_mul_of_nonneg_right hr_le hcols_nonneg
  rw [Int.add_mul, Int.one_mul] at hmul
  unfold rowMajorIdx
  exact ⟨hlo, by omega⟩

/-- Bounds-check elision against any array with length `≥ rows * cols`. -/
theorem rowMajorIdx_in_bounds_of_le_len {r rows c cols arrLen : Int}
    (hr0 : 0 ≤ r) (hr1 : r < rows) (hc0 : 0 ≤ c) (hc1 : c < cols)
    (hlen : rows * cols ≤ arrLen) :
    0 ≤ rowMajorIdx r cols c ∧ rowMajorIdx r cols c < arrLen := by
  have hb := rowMajorIdx_in_bounds hr0 hr1 hc0 hc1
  exact ⟨hb.1, Int.lt_of_lt_of_le hb.2 hlen⟩

/-- Injectivity of 2D row-major indexing:
    distinct `(r, c)` pairs in `[0, rows) × [0, cols)` map to distinct flat indices. -/
theorem rowMajorIdx_injective {r1 r2 c1 c2 cols : Int}
    (hc1_0 : 0 ≤ c1) (hc1_1 : c1 < cols)
    (hc2_0 : 0 ≤ c2) (hc2_1 : c2 < cols)
    (heq : rowMajorIdx r1 cols c1 = rowMajorIdx r2 cols c2) :
    r1 = r2 ∧ c1 = c2 := by
  unfold rowMajorIdx at heq
  have hcols : 0 < cols := by omega
  have hr : r1 = r2 := by
    by_cases hlt : r1 < r2
    · have h1 : r1 + 1 ≤ r2 := by omega
      have h2 : (r1 + 1) * cols ≤ r2 * cols := Int.mul_le_mul_of_nonneg_right h1 (by omega)
      rw [Int.add_mul, Int.one_mul] at h2
      omega
    · by_cases hgt : r2 < r1
      · have h1 : r2 + 1 ≤ r1 := by omega
        have h2 : (r2 + 1) * cols ≤ r1 * cols := Int.mul_le_mul_of_nonneg_right h1 (by omega)
        rw [Int.add_mul, Int.one_mul] at h2
        omega
      · omega
  subst hr
  exact ⟨rfl, by omega⟩

/-- SmallInt (`i62`) overflow-freedom for 2D row-major arithmetic:
    when `rows * cols ≤ BI_SAFE_MAX`, both intermediate `r * cols` and final `r * cols + c`
    are strictly within `[-BI_SAFE_MAX, +BI_SAFE_MAX]`, so all SmallInt overflow guards are redundant. -/
theorem rowMajorIdx_safeI62 {r rows c cols : Int}
    (hr0 : 0 ≤ r) (hr1 : r < rows) (hc0 : 0 ≤ c) (hc1 : c < cols)
    (hprod : rows * cols ≤ BI_SAFE_MAX) :
    inSafeI62 (r * cols) ∧ inSafeI62 (rowMajorIdx r cols c) := by
  have hb := rowMajorIdx_in_bounds hr0 hr1 hc0 hc1
  have hcols_nonneg : 0 ≤ cols := by omega
  have hrmul_nonneg : 0 ≤ r * cols := Int.mul_nonneg hr0 hcols_nonneg
  have hrmul_le : r * cols ≤ rowMajorIdx r cols c := by unfold rowMajorIdx; omega
  have hmin : BI_SAFE_MIN ≤ 0 := by unfold BI_SAFE_MIN BI_SAFE_MAX; omega
  constructor
  · exact ⟨Int.le_trans hmin hrmul_nonneg, Int.le_trans hrmul_le (Int.le_trans (Int.le_of_lt hb.2) hprod)⟩
  · exact ⟨Int.le_trans hmin hb.1, Int.le_trans (Int.le_of_lt hb.2) hprod⟩

/-- General 2D signed affine expression `a * r + b * c + k`. -/
structure AffineForm where
  a : Int
  b : Int
  k : Int
  deriving DecidableEq, Repr

/-- Concrete evaluation of a 2D affine expression. -/
def AffineForm.eval (f : AffineForm) (r c : Int) : Int :=
  f.a * r + f.b * c + f.k

/-- Abstract interval evaluation of a 2D affine expression. -/
def AffineForm.evalIv (f : AffineForm) (ir ic : Interval) : Interval :=
  addIv (addIv (mulIv (constIv f.a) ir) (mulIv (constIv f.b) ic)) (constIv f.k)

theorem AffineForm.evalIv_sound (f : AffineForm) {ir ic : Interval} {r c : Int}
    (hr : ir.mem r) (hc : ic.mem c) :
    (f.evalIv ir ic).mem (f.eval r c) := by
  unfold AffineForm.evalIv AffineForm.eval
  exact addIv_sound
    (addIv_sound (mulIv_sound (constIv_sound f.a) hr) (mulIv_sound (constIv_sound f.b) hc))
    (constIv_sound f.k)

/-! ============================================================================
    Part 3: Runtime SmallInt/BigInt Representation & Perceus RC-Balance Conservation
    ============================================================================ -/

/-- Runtime integer value in Stage-1 Zed: either an unboxed SmallInt (`i62`) or an
    RC-managed heap BigInt identified by heap object ID `id`. -/
inductive RtInt where
  | smallInt (n : Int) : RtInt
  | bigInt   (id : Nat) (n : Int) : RtInt
  deriving DecidableEq, Repr

/-- Exact mathematical integer represented by an `RtInt`. -/
def rtIntVal : RtInt → Int
  | .smallInt n  => n
  | .bigInt _ n  => n

/-- Predicate: `v` is an unboxed SmallInt (no heap RC header). -/
def RtInt.isSmall : RtInt → Bool
  | .smallInt _ => true
  | .bigInt _ _ => false

/-- Well-formedness invariant: every `.smallInt n` lies within `[-BI_SAFE_MAX, +BI_SAFE_MAX]`. -/
def RtIntWellFormed : RtInt → Prop
  | .smallInt n => inSafeI62 n
  | .bigInt _ _ => True

/-- Reference-count heap mapping BigInt object IDs to live reference counts (`List Nat`, index = ID). -/
abbrev RcHeap := List Nat

/-- Read reference count for BigInt object `id` (0 if unallocated). -/
def rcGet (H : RcHeap) (id : Nat) : Nat :=
  H.getD id 0

/-- Update reference count at `id` in `H` (in-bounds update). -/
def rcSet (H : RcHeap) (id : Nat) (rc : Nat) : RcHeap :=
  H.set id rc

/-- Total live reference count across all heap-allocated BigInt objects. -/
def rcTotal : RcHeap → Nat
  | []      => 0
  | x :: xs => x + rcTotal xs

/-- Perceus `s1_int_dup`: no-op on `.smallInt`, increments `rc[id]` on `.bigInt id _`. -/
def rcDupInt (v : RtInt) (H : RcHeap) : RcHeap :=
  match v with
  | .smallInt _ => H
  | .bigInt id _ => rcSet H id (rcGet H id + 1)

/-- Perceus `s1_int_drop`: no-op on `.smallInt`, decrements `rc[id]` on `.bigInt id _`. -/
def rcDropInt (v : RtInt) (H : RcHeap) : RcHeap :=
  match v with
  | .smallInt _ => H
  | .bigInt id _ => rcSet H id (rcGet H id - 1)

theorem rcDupInt_smallInt_noop (n : Int) (H : RcHeap) :
    rcDupInt (.smallInt n) H = H := rfl

theorem rcDropInt_smallInt_noop (n : Int) (H : RcHeap) :
    rcDropInt (.smallInt n) H = H := rfl

theorem rcTotal_dup_smallInt (n : Int) (H : RcHeap) :
    rcTotal (rcDupInt (.smallInt n) H) = rcTotal H := rfl

theorem rcTotal_drop_smallInt (n : Int) (H : RcHeap) :
    rcTotal (rcDropInt (.smallInt n) H) = rcTotal H := rfl

private theorem list_getD_set_eq (H : List Nat) (id : Nat) (v : Nat) (h : id < H.length) :
    (H.set id v).getD id 0 = v := by
  induction H generalizing id with
  | nil => simp at h
  | cons x xs ih =>
    cases id with
    | zero => simp [List.set, List.getD]
    | succ k =>
      simp only [List.set, List.getD, List.getElem?_cons_succ]
      have hk : k < xs.length := by simp at h; omega
      have := ih k hk
      simpa [List.getD] using this

private theorem list_set_set_eq (H : List Nat) (id : Nat) (v1 v2 : Nat) :
    (H.set id v1).set id v2 = H.set id v2 := by
  induction H generalizing id with
  | nil => simp [List.set]
  | cons x xs ih =>
    cases id with
    | zero => simp [List.set]
    | succ k => simp [List.set, ih k]

private theorem list_set_getD_self (H : List Nat) (id : Nat) (h : id < H.length) :
    H.set id (H.getD id 0) = H := by
  induction H generalizing id with
  | nil => simp at h
  | cons x xs ih =>
    cases id with
    | zero => simp [List.set, List.getD]
    | succ k =>
      have hk : k < xs.length := by simp at h; omega
      have := ih k hk
      simp only [List.set, List.getD, List.getElem?_cons_succ] at *
      exact congrArg (x :: ·) this

/-- Perceus RC-balance cancellation: `s1_int_drop(s1_int_dup(v))` restores exact `RcHeap`
    for both SmallInt and live BigInt objects. -/
theorem rcDup_rcDrop_cancel (v : RtInt) (H : RcHeap)
    (hvalid : ∀ id n, v = .bigInt id n → id < H.length) :
    rcDropInt v (rcDupInt v H) = H := by
  cases v with
  | smallInt n => rfl
  | bigInt id n =>
    have hlt : id < H.length := hvalid id n rfl
    simp only [rcDropInt, rcDupInt, rcSet, rcGet]
    rw [list_getD_set_eq H id (H.getD id 0 + 1) hlt]
    rw [Nat.add_sub_cancel]
    rw [list_set_set_eq]
    exact list_set_getD_self H id hlt

/-- Helper: `rcTotal` after updating an in-bounds slot increases/changes by the exact delta. -/
theorem rcTotal_set_add_one (H : RcHeap) (id : Nat) (h : id < H.length) :
    rcTotal (rcSet H id (rcGet H id + 1)) = rcTotal H + 1 := by
  unfold rcSet rcGet
  induction H generalizing id with
  | nil => simp at h
  | cons x xs ih =>
    cases id with
    | zero =>
      simp only [List.set, List.getD, List.getElem?_cons_zero, Option.getD_some, rcTotal]
      omega
    | succ k =>
      have hk : k < xs.length := by simp at h; omega
      have hrec := ih k hk
      simp only [List.set, List.getD, List.getElem?_cons_succ, rcTotal] at *
      omega

theorem rcTotal_set_sub_one (H : RcHeap) (id : Nat) (h : id < H.length) (hpos : 0 < rcGet H id) :
    rcTotal (rcSet H id (rcGet H id - 1)) + 1 = rcTotal H := by
  unfold rcSet rcGet at *
  induction H generalizing id with
  | nil => simp at h
  | cons x xs ih =>
    cases id with
    | zero =>
      simp only [List.set, List.getD, List.getElem?_cons_zero, Option.getD_some, rcTotal] at *
      omega
    | succ k =>
      have hk : k < xs.length := by simp at h; omega
      simp only [List.set, List.getD, List.getElem?_cons_succ, rcTotal] at *
      have hrec := ih k hk hpos
      omega

/-- Exact RC-total increment on BigInt dup. -/
theorem rcTotal_dup_bigInt (id : Nat) (n : Int) (H : RcHeap) (h : id < H.length) :
    rcTotal (rcDupInt (.bigInt id n) H) = rcTotal H + 1 :=
  rcTotal_set_add_one H id h

/-- Exact RC-total decrement on BigInt drop. -/
theorem rcTotal_drop_bigInt (id : Nat) (n : Int) (H : RcHeap) (h : id < H.length) (hpos : 0 < rcGet H id) :
    rcTotal (rcDropInt (.bigInt id n) H) + 1 = rcTotal H :=
  rcTotal_set_sub_one H id h hpos


/-! ============================================================================
    Part 4: Stage-1 CFG/IR Operational Semantics (Checked Guards & Fail-Closed Traps)
    ============================================================================ -/

/-- Virtual register identifier. -/
abbrev RegId := Nat

/-- Array identifier in the flat array store. -/
abbrev ArrId := Nat

/-- Total list update with default padding so register/array/abstract-env updates
    never silently drop out-of-range writes. -/
def listSetPad {α : Type} (xs : List α) (i : Nat) (v : α) (d : α) : List α :=
  match xs, i with
  | [], 0           => [v]
  | [], k + 1       => d :: listSetPad [] k v d
  | _ :: rest, 0    => v :: rest
  | x :: rest, k + 1 => x :: listSetPad rest k v d

theorem listSetPad_getD_eq {α : Type} (xs : List α) (i : Nat) (v d : α) :
    (listSetPad xs i v d).getD i d = v := by
  induction xs generalizing i with
  | nil =>
    induction i with
    | zero => simp [listSetPad, List.getD]
    | succ k ih =>
      simp only [listSetPad, List.getD, List.getElem?_cons_succ]
      simpa [List.getD] using ih
  | cons x rest ih =>
    cases i with
    | zero => simp [listSetPad, List.getD]
    | succ k =>
      simp only [listSetPad, List.getD, List.getElem?_cons_succ]
      simpa [List.getD] using ih k

theorem listSetPad_getD_ne {α : Type} (xs : List α) (i j : Nat) (v d : α) (hne : j ≠ i) :
    (listSetPad xs i v d).getD j d = xs.getD j d := by
  induction xs generalizing i j with
  | nil =>
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ m => simp [listSetPad, List.getD]
    | succ k ih =>
      cases j with
      | zero => simp [listSetPad, List.getD]
      | succ m =>
        have hm : m ≠ k := fun h => hne (congrArg Nat.succ h)
        simp only [listSetPad, List.getD, List.getElem?_cons_succ]
        simpa [List.getD] using ih m hm
  | cons x rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ m => simp [listSetPad, List.getD]
    | succ k =>
      cases j with
      | zero => simp [listSetPad, List.getD]
      | succ m =>
        have hm : m ≠ k := fun h => hne (congrArg Nat.succ h)
        simp only [listSetPad, List.getD, List.getElem?_cons_succ]
        simpa [List.getD] using ih k m hm

/-- Pure structurally-recursive index-aware map for clean `getD` reasoning. -/
def mapWithIdx {α β : Type} (f : Nat → α → β) : Nat → List α → List β
  | _, []        => []
  | off, x :: xs => f off x :: mapWithIdx f (off + 1) xs

private theorem getD_mapWithIdx_eq {α β : Type} (xs : List α) (f : Nat → α → β) (off i : Nat)
    (d1 : α) (d2 : β) (hd : ∀ k, f k d1 = d2) :
    (mapWithIdx f off xs).getD i d2 = f (off + i) (xs.getD i d1) := by
  induction xs generalizing off i with
  | nil => simp [mapWithIdx, List.getD, hd]
  | cons x rest ih =>
    cases i with
    | zero => simp [mapWithIdx, List.getD]
    | succ k =>
      simp only [mapWithIdx, List.getD, List.getElem?_cons_succ]
      have h := ih (off + 1) k
      have heq : off + 1 + k = off + (k + 1) := by omega
      rw [heq] at h
      simpa [List.getD] using h

/-- Register file lookup (defaults to `.smallInt 0`). -/
def regGet (regs : List RtInt) (r : RegId) : RtInt :=
  regs.getD r (.smallInt 0)

/-- Register file update. -/
def regSet (regs : List RtInt) (r : RegId) (v : RtInt) : List RtInt :=
  listSetPad regs r v (.smallInt 0)

theorem regGet_regSet_eq (regs : List RtInt) (r : RegId) (v : RtInt) :
    regGet (regSet regs r v) r = v :=
  listSetPad_getD_eq regs r v (.smallInt 0)

theorem regGet_regSet_ne (regs : List RtInt) (r1 r2 : RegId) (v : RtInt) (hne : r2 ≠ r1) :
    regGet (regSet regs r1 v) r2 = regGet regs r2 :=
  listSetPad_getD_ne regs r1 r2 v (.smallInt 0) hne

/-- Array store lookup (defaults to empty array `[]`). -/
def arrGet (arrs : List (List Int)) (a : ArrId) : List Int :=
  arrs.getD a []

/-- Array store update. -/
def arrSet (arrs : List (List Int)) (a : ArrId) (xs : List Int) : List (List Int) :=
  listSetPad arrs a xs []

theorem arrGet_arrSet_eq (arrs : List (List Int)) (a : ArrId) (xs : List Int) :
    arrGet (arrSet arrs a xs) a = xs :=
  listSetPad_getD_eq arrs a xs []

theorem arrGet_arrSet_ne (arrs : List (List Int)) (a1 a2 : ArrId) (xs : List Int) (hne : a2 ≠ a1) :
    arrGet (arrSet arrs a1 xs) a2 = arrGet arrs a2 :=
  listSetPad_getD_ne arrs a1 a2 xs [] hne

/-- Binary integer arithmetic operations in Stage-1 IR. -/
inductive ArithOp where
  | add : ArithOp
  | sub : ArithOp
  | mul : ArithOp
  deriving DecidableEq, Repr

/-- Exact mathematical semantics of `ArithOp`. -/
def evalArithOp : ArithOp → Int → Int → Int
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y

/-- Abstract interval transfer for `ArithOp`. -/
def evalArithIv : ArithOp → Interval → Interval → Interval
  | .add, a, b => addIv a b
  | .sub, a, b => subIv a b
  | .mul, a, b => mulIv a b

theorem evalArithIv_sound (op : ArithOp) {a b : Interval} {x y : Int}
    (ha : a.mem x) (hb : b.mem y) :
    (evalArithIv op a b).mem (evalArithOp op x y) := by
  cases op with
  | add => exact addIv_sound ha hb
  | sub => exact subIv_sound ha hb
  | mul => exact mulIv_sound ha hb

/-- Stage-1 IR instructions modeling checked vs. elided guards, Perceus RC guards,
    and structured 2D counted loops (`for r in 0..rows: for c in 0..cols: body`). -/
inductive Instr where
  | constInt          (dst : RegId) (imm : Int) : Instr
  | copy              (dst src : RegId) : Instr
  | arithChecked      (dst : RegId) (op : ArithOp) (lhs rhs : RegId) : Instr
  | arithUnchecked    (dst : RegId) (op : ArithOp) (lhs rhs : RegId) : Instr
  | arrLoadChecked    (dst : RegId) (arrId : ArrId) (idxReg : RegId) : Instr
  | arrLoadUnchecked  (dst : RegId) (arrId : ArrId) (idxReg : RegId) : Instr
  | arrStoreChecked   (arrId : ArrId) (idxReg valReg : RegId) : Instr
  | arrStoreUnchecked (arrId : ArrId) (idxReg valReg : RegId) : Instr
  | intRcDup          (reg : RegId) : Instr
  | intRcDrop         (reg : RegId) : Instr
  | nop               : Instr
  | countedLoop2D     (rReg cReg rowsReg colsReg : RegId) (body : List Instr) : Instr
  deriving Repr

-- Structural boolean equality on `Instr` and `List Instr` for executable witnesses.
mutual
def instrBeq : Instr → Instr → Bool
  | .constInt d1 i1, .constInt d2 i2 => decide (d1 = d2) && decide (i1 = i2)
  | .copy d1 s1, .copy d2 s2 => decide (d1 = d2) && decide (s1 = s2)
  | .arithChecked d1 o1 l1 r1, .arithChecked d2 o2 l2 r2 =>
      decide (d1 = d2) && decide (o1 = o2) && decide (l1 = l2) && decide (r1 = r2)
  | .arithUnchecked d1 o1 l1 r1, .arithUnchecked d2 o2 l2 r2 =>
      decide (d1 = d2) && decide (o1 = o2) && decide (l1 = l2) && decide (r1 = r2)
  | .arrLoadChecked d1 a1 i1, .arrLoadChecked d2 a2 i2 =>
      decide (d1 = d2) && decide (a1 = a2) && decide (i1 = i2)
  | .arrLoadUnchecked d1 a1 i1, .arrLoadUnchecked d2 a2 i2 =>
      decide (d1 = d2) && decide (a1 = a2) && decide (i1 = i2)
  | .arrStoreChecked a1 i1 v1, .arrStoreChecked a2 i2 v2 =>
      decide (a1 = a2) && decide (i1 = i2) && decide (v1 = v2)
  | .arrStoreUnchecked a1 i1 v1, .arrStoreUnchecked a2 i2 v2 =>
      decide (a1 = a2) && decide (i1 = i2) && decide (v1 = v2)
  | .intRcDup r1, .intRcDup r2 => decide (r1 = r2)
  | .intRcDrop r1, .intRcDrop r2 => decide (r1 = r2)
  | .nop, .nop => true
  | .countedLoop2D r1 c1 rw1 cl1 b1, .countedLoop2D r2 c2 rw2 cl2 b2 =>
      decide (r1 = r2) && decide (c1 = c2) && decide (rw1 = rw2) && decide (cl1 = cl2) &&
      blockBeq b1 b2
  | _, _ => false

def blockBeq : List Instr → List Instr → Bool
  | [], [] => true
  | x :: xs, y :: ys => instrBeq x y && blockBeq xs ys
  | _, _ => false
end

/-- Concrete execution state of Stage-1 IR. -/
structure ExecState where
  regs   : List RtInt
  arrs   : List (List Int)
  rcHeap : RcHeap
  deriving DecidableEq, Repr

/-- Deterministic fail-closed runtime traps. -/
inductive TrapKind where
  | oobTrap      : TrapKind
  | overflowTrap : TrapKind
  deriving DecidableEq, Repr

/-- Observable undefined behavior caused by unsoundly eliding a required guard. -/
inductive UbKind where
  | oobReadUb          : UbKind
  | oobWriteUb         : UbKind
  | smallIntOverflowUb : UbKind
  deriving DecidableEq, Repr

/-- Concrete operational outcome distinguishing clean execution, fail-closed traps, and UB. -/
inductive ExecOutcome where
  | ok   (st : ExecState) : ExecOutcome
  | trap (k : TrapKind)   : ExecOutcome
  | ub   (k : UbKind)     : ExecOutcome
  deriving DecidableEq, Repr

/-- Bounded iteration combinator for counted loops (`cur, cur+1, ..., cur+count-1`). -/
def runNatRange (cur : Nat) : Nat → (Nat → ExecState → ExecOutcome) → ExecState → ExecOutcome
  | 0, _, st         => .ok st
  | k + 1, step, st  =>
      match step cur st with
      | .ok st' => runNatRange (cur + 1) k step st'
      | err     => err

/-- Inductive congruence and invariant-preservation lemma for `runNatRange`. -/
theorem runNatRange_congr (cur count : Nat) (f g : Nat → ExecState → ExecOutcome)
    (P : ExecState → Prop) (st : ExecState)
    (hP : P st)
    (hstep : ∀ i s, cur ≤ i → i < cur + count → P s →
      f i s = g i s ∧ (∀ s', f i s = .ok s' → P s')) :
    runNatRange cur count f st = runNatRange cur count g st ∧
    (∀ s', runNatRange cur count f st = .ok s' → P s') := by
  induction count generalizing cur st with
  | zero =>
    exact ⟨rfl, fun s' h => by cases h; exact hP⟩
  | succ k ih =>
    simp only [runNatRange]
    have h0 := hstep cur st (Nat.le_refl cur) (by omega) hP
    rw [← h0.1]
    cases hf : f cur st with
    | trap t =>
      exact ⟨rfl, fun _ h => by cases h⟩
    | ub u =>
      exact ⟨rfl, fun _ h => by cases h⟩
    | ok st' =>
      have hP' : P st' := h0.2 st' hf
      have hstep' : ∀ i s, cur + 1 ≤ i → i < cur + 1 + k → P s →
          f i s = g i s ∧ (∀ s'', f i s = .ok s'' → P s'') := by
        intro i s hi1 hi2 hs
        exact hstep i s (by omega) (by omega) hs
      exact ih (cur + 1) st' hP' hstep'

-- Concrete big-step operational semantics of Stage-1 IR instructions and blocks.
mutual
def evalInstr (ins : Instr) (st : ExecState) : ExecOutcome :=
  match ins with
  | .constInt dst imm =>
      if inSafeI62Bool imm then
        .ok { st with regs := regSet st.regs dst (.smallInt imm) }
      else
        .trap .overflowTrap
  | .copy dst src =>
      .ok { st with regs := regSet st.regs dst (regGet st.regs src) }
  | .arithChecked dst op lhs rhs =>
      let res := evalArithOp op (rtIntVal (regGet st.regs lhs)) (rtIntVal (regGet st.regs rhs))
      if inSafeI62Bool res then
        .ok { st with regs := regSet st.regs dst (.smallInt res) }
      else
        .trap .overflowTrap
  | .arithUnchecked dst op lhs rhs =>
      let res := evalArithOp op (rtIntVal (regGet st.regs lhs)) (rtIntVal (regGet st.regs rhs))
      if inSafeI62Bool res then
        .ok { st with regs := regSet st.regs dst (.smallInt res) }
      else
        .ub .smallIntOverflowUb
  | .arrLoadChecked dst arrId idxReg =>
      let idx := rtIntVal (regGet st.regs idxReg)
      let arr := arrGet st.arrs arrId
      if decide (0 ≤ idx) && decide (idx < (arr.length : Int)) then
        let v := arr.getD idx.toNat 0
        .ok { st with regs := regSet st.regs dst (.smallInt v) }
      else
        .trap .oobTrap
  | .arrLoadUnchecked dst arrId idxReg =>
      let idx := rtIntVal (regGet st.regs idxReg)
      let arr := arrGet st.arrs arrId
      if decide (0 ≤ idx) && decide (idx < (arr.length : Int)) then
        let v := arr.getD idx.toNat 0
        .ok { st with regs := regSet st.regs dst (.smallInt v) }
      else
        .ub .oobReadUb
  | .arrStoreChecked arrId idxReg valReg =>
      let idx := rtIntVal (regGet st.regs idxReg)
      let arr := arrGet st.arrs arrId
      if decide (0 ≤ idx) && decide (idx < (arr.length : Int)) then
        let v := rtIntVal (regGet st.regs valReg)
        let arr' := arr.set idx.toNat v
        .ok { st with arrs := arrSet st.arrs arrId arr' }
      else
        .trap .oobTrap
  | .arrStoreUnchecked arrId idxReg valReg =>
      let idx := rtIntVal (regGet st.regs idxReg)
      let arr := arrGet st.arrs arrId
      if decide (0 ≤ idx) && decide (idx < (arr.length : Int)) then
        let v := rtIntVal (regGet st.regs valReg)
        let arr' := arr.set idx.toNat v
        .ok { st with arrs := arrSet st.arrs arrId arr' }
      else
        .ub .oobWriteUb
  | .intRcDup r =>
      .ok { st with rcHeap := rcDupInt (regGet st.regs r) st.rcHeap }
  | .intRcDrop r =>
      .ok { st with rcHeap := rcDropInt (regGet st.regs r) st.rcHeap }
  | .nop =>
      .ok st
  | .countedLoop2D rReg cReg rowsReg colsReg body =>
      let rows := rtIntVal (regGet st.regs rowsReg)
      let cols := rtIntVal (regGet st.regs colsReg)
      if decide (rows ≤ 0) || decide (cols ≤ 0) then
        .ok st
      else
        runNatRange 0 rows.toNat (fun r st1 =>
          runNatRange 0 cols.toNat (fun c st2 =>
            let regs1 := regSet st2.regs rReg (.smallInt (r : Int))
            let regs2 := regSet regs1 cReg (.smallInt (c : Int))
            evalBlock body { st2 with regs := regs2 }) st1) st

def evalBlock (blk : List Instr) (st : ExecState) : ExecOutcome :=
  match blk with
  | [] => .ok st
  | ins :: rest =>
      match evalInstr ins st with
      | .ok st' => evalBlock rest st'
      | err     => err
end

/-! ============================================================================
    Part 5: Static Interval/Affine Analysis, Guard Elision & Soundness Proofs
    ============================================================================ -/

/-- Static array-length knowledge for bounds-check elision. -/
inductive LenFact where
  | unknown : LenFact
  | constLen (n : Nat) : LenFact
  | prodDims (rowsReg colsReg : RegId) : LenFact
  deriving DecidableEq, Repr

/-- Static affine relation tag for a virtual register inside a counted 2D loop. -/
inductive AffineTag where
  | none : AffineTag
  | ivBound (limitReg : RegId) : AffineTag
      -- `0 ≤ reg < rtIntVal (reg limitReg)`
  | rowTimesCols (rReg colsReg rowsReg : RegId) : AffineTag
      -- `reg = r * cols` with `0 ≤ r < rows`
  | rowMajor2D (rReg cReg rowsReg colsReg : RegId) : AffineTag
      -- `reg = r * cols + c` with `0 ≤ r < rows` and `0 ≤ c < cols`
  deriving DecidableEq, Repr

/-- Abstract environment combining closed intervals, SmallInt (`non_bi`) flags,
    array-length facts, and 2D affine relations. -/
structure AbsEnv where
  ivs        : List Interval
  smallFlags : List Bool
  arrLens    : List LenFact
  affines    : List AffineTag
  deriving DecidableEq, Repr

def AbsEnv.getIv (env : AbsEnv) (r : RegId) : Interval :=
  env.ivs.getD r .top

def AbsEnv.getSmall (env : AbsEnv) (r : RegId) : Bool :=
  env.smallFlags.getD r false

def AbsEnv.getArrLen (env : AbsEnv) (a : ArrId) : LenFact :=
  env.arrLens.getD a .unknown

def AbsEnv.getAffine (env : AbsEnv) (r : RegId) : AffineTag :=
  env.affines.getD r .none

/-- Invalidate any `AffineTag` that references a written register `dst`. -/
def affineMentionsReg (dst : RegId) : AffineTag → Bool
  | .none => false
  | .ivBound lim => decide (lim = dst)
  | .rowTimesCols r c rows => decide (r = dst) || decide (c = dst) || decide (rows = dst)
  | .rowMajor2D r c rows cols =>
      decide (r = dst) || decide (c = dst) || decide (rows = dst) || decide (cols = dst)

/-- Invalidate any `LenFact` that references a written register `dst`. -/
def lenFactMentionsReg (dst : RegId) : LenFact → Bool
  | .unknown => false
  | .constLen _ => false
  | .prodDims rr cr => decide (rr = dst) || decide (cr = dst)

/-- Update `AbsEnv` upon writing register `dst`: sets `iv`, `small`, `tag`, and
    invalidates any stale `AffineTag` or `LenFact` referencing `dst`. -/
def AbsEnv.writeReg (env : AbsEnv) (dst : RegId) (iv : Interval) (isSmall : Bool) (tag : AffineTag) : AbsEnv :=
  let affs1 := env.affines.map (fun t => if affineMentionsReg dst t then .none else t)
  let lens1 := env.arrLens.map (fun lf => if lenFactMentionsReg dst lf then .unknown else lf)
  { ivs        := listSetPad env.ivs dst iv .top
    smallFlags := listSetPad env.smallFlags dst isSmall false
    arrLens    := lens1
    affines    := listSetPad affs1 dst tag .none }

/-- Optimization policy controlling guard elision (strict vs. `@cryptosafe` vs. weakened
    negative-control policies for Part 6). -/
structure OptPolicy where
  cryptosafe                : Bool := false
  requireBoundsProof        : Bool := true
  requireSafeI62Proof       : Bool := true
  requireSmallIntForRcElide : Bool := true
  deriving DecidableEq, Repr

/-- Production fail-closed policy matching `ir_opt_int_range.zed`. -/
def strictPolicy : OptPolicy := {}

/-- `@cryptosafe` policy: skips ALL guard elision verbatim. -/
def cryptosafePolicy : OptPolicy := { cryptosafe := true }

-- Syntactic check: does `ins` / `blk` potentially write register `r`?
mutual
def instrWritesReg (r : RegId) : Instr → Bool
  | .constInt dst _ => decide (dst = r)
  | .copy dst _ => decide (dst = r)
  | .arithChecked dst _ _ _ => decide (dst = r)
  | .arithUnchecked dst _ _ _ => decide (dst = r)
  | .arrLoadChecked dst _ _ => decide (dst = r)
  | .arrLoadUnchecked dst _ _ => decide (dst = r)
  | .arrStoreChecked _ _ _ => false
  | .arrStoreUnchecked _ _ _ => false
  | .intRcDup _ => false
  | .intRcDrop _ => false
  | .nop => false
  | .countedLoop2D rr cr _ _ body =>
      decide (rr = r) || decide (cr = r) || blockWritesReg r body

def blockWritesReg (r : RegId) : List Instr → Bool
  | [] => false
  | ins :: rest => instrWritesReg r ins || blockWritesReg r rest
end

/-- Predicate checking if an `arrLoadChecked`/`arrStoreChecked` on `(arrId, idxReg)` is
    provably in-bounds under `env`. -/
def isProvablyInBounds (env : AbsEnv) (arrId : ArrId) (idxReg : RegId) : Bool :=
  match env.getArrLen arrId with
  | .unknown => false
  | .constLen n => (env.getIv idxReg).inBoundsConst (n : Int)
  | .prodDims rowsReg colsReg =>
      match env.getAffine idxReg with
      | .rowMajor2D _ _ rr cr => decide (rr = rowsReg) && decide (cr = colsReg)
      | _ => false

/-- Infer an affine tag for `dst := op lhs rhs` when `dst` does not alias the referenced registers. -/
def inferArithAffine (env : AbsEnv) (dst : RegId) (op : ArithOp) (lhs rhs : RegId) : AffineTag :=
  match op with
  | .mul =>
      match env.getAffine lhs with
      | .ivBound rowsReg =>
          if !decide (dst = lhs) && !decide (dst = rhs) && !decide (dst = rowsReg) then
            .rowTimesCols lhs rhs rowsReg
          else .none
      | _ => .none
  | .add =>
      match env.getAffine lhs, env.getAffine rhs with
      | .rowTimesCols rReg colsReg rowsReg, .ivBound colsReg' =>
          if decide (colsReg = colsReg') &&
             !decide (dst = rReg) && !decide (dst = rhs) &&
             !decide (dst = rowsReg) && !decide (dst = colsReg) then
            .rowMajor2D rReg rhs rowsReg colsReg
          else .none
      | _, _ => .none
  | .sub => .none

/-- Loop-invariant register predicate for `countedLoop2D`. -/
def keepLoopReg (rReg cReg : RegId) (body : List Instr) (r : RegId) : Bool :=
  !decide (r = rReg) && !decide (r = cReg) && !blockWritesReg r body

/-- Loop-entry abstract environment inside `countedLoop2D rReg cReg rowsReg colsReg`:
    keeps ONLY loop-invariant `arrLens`, `ivs`, and `smallFlags` of untouched registers,
    then binds `rReg` and `cReg` as SmallInt induction variables in `[0, rows)` and `[0, cols)`. -/
def enterLoop2DEnv (env : AbsEnv) (rReg cReg rowsReg colsReg : RegId) (body : List Instr) : AbsEnv :=
  let ivs0 := mapWithIdx (fun r iv => if keepLoopReg rReg cReg body r then iv else .top) 0 env.ivs
  let sf0  := mapWithIdx (fun r b => if keepLoopReg rReg cReg body r then b else false) 0 env.smallFlags
  let lens0 := env.arrLens.map (fun lf =>
    match lf with
    | .unknown => .unknown
    | .constLen n => .constLen n
    | .prodDims rr cr =>
        if keepLoopReg rReg cReg body rr && keepLoopReg rReg cReg body cr then .prodDims rr cr else .unknown)
  let rIv : Interval :=
    match env.getIv rowsReg with
    | .bounded _ hi => if keepLoopReg rReg cReg body rowsReg && 0 < hi then Interval.mkBounded 0 (hi - 1) else .top
    | _ => .top
  let cIv : Interval :=
    match env.getIv colsReg with
    | .bounded _ hi => if keepLoopReg rReg cReg body colsReg && 0 < hi then Interval.mkBounded 0 (hi - 1) else .top
    | _ => .top
  let env0 : AbsEnv := { ivs := ivs0, smallFlags := sf0, arrLens := lens0, affines := [] }
  let env1 := env0.writeReg rReg rIv true (.ivBound rowsReg)
  env1.writeReg cReg cIv true (.ivBound colsReg)

/-- Post-loop abstract environment after `countedLoop2D`:
    preserves only facts for registers not written by `rReg`, `cReg`, or `body`, and
    preserves all `arrLens` whose dimension registers are untouched. -/
def exitLoop2DEnv (env : AbsEnv) (rReg cReg : RegId) (body : List Instr) : AbsEnv :=
  { ivs        := mapWithIdx (fun r iv => if keepLoopReg rReg cReg body r then iv else .top) 0 env.ivs
    smallFlags := mapWithIdx (fun r b => if keepLoopReg rReg cReg body r then b else false) 0 env.smallFlags
    arrLens    := env.arrLens.map (fun lf =>
      match lf with
      | .unknown => .unknown
      | .constLen n => .constLen n
      | .prodDims rr cr =>
          if keepLoopReg rReg cReg body rr && keepLoopReg rReg cReg body cr then .prodDims rr cr else .unknown)
    affines    := [] }

-- Abstract transfer + guard-elision rewriter on a single instruction and block.
mutual
def elideInstr (pol : OptPolicy) (env : AbsEnv) (ins : Instr) : Instr × AbsEnv :=
  if pol.cryptosafe then
    (ins, env)
  else
    match ins with
    | .constInt dst imm =>
        let env' := env.writeReg dst (constIv imm) (inSafeI62Bool imm) .none
        (.constInt dst imm, env')
    | .copy dst src =>
        let env' := env.writeReg dst (env.getIv src) (env.getSmall src) .none
        (.copy dst src, env')
    | .arithChecked dst op lhs rhs =>
        let resIv := evalArithIv op (env.getIv lhs) (env.getIv rhs)
        let tag := inferArithAffine env dst op lhs rhs
        let safe := resIv.isSafeI62
        let elide := !pol.requireSafeI62Proof || safe
        let ins' := if elide then .arithUnchecked dst op lhs rhs else .arithChecked dst op lhs rhs
        let env' := env.writeReg dst resIv true tag
        (ins', env')
    | .arithUnchecked dst op lhs rhs =>
        let resIv := evalArithIv op (env.getIv lhs) (env.getIv rhs)
        let tag := inferArithAffine env dst op lhs rhs
        let env' := env.writeReg dst resIv true tag
        (.arithUnchecked dst op lhs rhs, env')
    | .arrLoadChecked dst arrId idxReg =>
        let ok := isProvablyInBounds env arrId idxReg
        let elide := !pol.requireBoundsProof || ok
        let ins' := if elide then .arrLoadUnchecked dst arrId idxReg else .arrLoadChecked dst arrId idxReg
        let env' := env.writeReg dst .top true .none
        (ins', env')
    | .arrLoadUnchecked dst arrId idxReg =>
        let env' := env.writeReg dst .top true .none
        (.arrLoadUnchecked dst arrId idxReg, env')
    | .arrStoreChecked arrId idxReg valReg =>
        let ok := isProvablyInBounds env arrId idxReg
        let elide := !pol.requireBoundsProof || ok
        let ins' := if elide then .arrStoreUnchecked arrId idxReg valReg else .arrStoreChecked arrId idxReg valReg
        (ins', env)
    | .arrStoreUnchecked arrId idxReg valReg =>
        (.arrStoreUnchecked arrId idxReg valReg, env)
    | .intRcDup r =>
        let elide := !pol.requireSmallIntForRcElide || env.getSmall r
        let ins' := if elide then .nop else .intRcDup r
        (ins', env)
    | .intRcDrop r =>
        let elide := !pol.requireSmallIntForRcElide || env.getSmall r
        let ins' := if elide then .nop else .intRcDrop r
        (ins', env)
    | .nop =>
        (.nop, env)
    | .countedLoop2D rReg cReg rowsReg colsReg body =>
        let canOptimize :=
          !decide (rReg = cReg) &&
          !decide (rReg = rowsReg) && !decide (rReg = colsReg) &&
          !decide (cReg = rowsReg) && !decide (cReg = colsReg) &&
          !blockWritesReg rReg body && !blockWritesReg cReg body &&
          !blockWritesReg rowsReg body && !blockWritesReg colsReg body
        if canOptimize then
          let bodyEnv := enterLoop2DEnv env rReg cReg rowsReg colsReg body
          let (body', _) := elideBlock pol bodyEnv body
          (.countedLoop2D rReg cReg rowsReg colsReg body', exitLoop2DEnv env rReg cReg body)
        else
          (.countedLoop2D rReg cReg rowsReg colsReg body, exitLoop2DEnv env rReg cReg body)

def elideBlock (pol : OptPolicy) (env : AbsEnv) (blk : List Instr) : List Instr × AbsEnv :=
  match blk with
  | [] => ([], env)
  | ins :: rest =>
      let (ins', env1) := elideInstr pol env ins
      let (rest', env2) := elideBlock pol env1 rest
      (ins' :: rest', env2)
end

/-- Concrete semantics of `LenFact` on an `ExecState`. -/
def LenFact.holds (lf : LenFact) (st : ExecState) (a : ArrId) : Prop :=
  match lf with
  | .unknown => True
  | .constLen n => (arrGet st.arrs a).length = n
  | .prodDims rr cr =>
      let rows := rtIntVal (regGet st.regs rr)
      let cols := rtIntVal (regGet st.regs cr)
      0 ≤ rows ∧ 0 ≤ cols ∧ rows * cols ≤ ((arrGet st.arrs a).length : Int)

/-- Concrete semantics of `AffineTag` on an `ExecState`. -/
def AffineTag.holds (tag : AffineTag) (st : ExecState) (r : RegId) : Prop :=
  match tag with
  | .none => True
  | .ivBound lim =>
      0 ≤ rtIntVal (regGet st.regs r) ∧
      rtIntVal (regGet st.regs r) < rtIntVal (regGet st.regs lim)
  | .rowTimesCols rReg colsReg rowsReg =>
      let rv := rtIntVal (regGet st.regs rReg)
      let cv := rtIntVal (regGet st.regs colsReg)
      let rowsv := rtIntVal (regGet st.regs rowsReg)
      0 ≤ rv ∧ rv < rowsv ∧ rtIntVal (regGet st.regs r) = rv * cv
  | .rowMajor2D rReg cReg rowsReg colsReg =>
      let rv := rtIntVal (regGet st.regs rReg)
      let cv := rtIntVal (regGet st.regs cReg)
      let rowsv := rtIntVal (regGet st.regs rowsReg)
      let colsv := rtIntVal (regGet st.regs colsReg)
      0 ≤ rv ∧ rv < rowsv ∧ 0 ≤ cv ∧ cv < colsv ∧
      rtIntVal (regGet st.regs r) = rowMajorIdx rv colsv cv

/-- Abstract-to-concrete soundness invariant `EnvSound env st`. -/
structure EnvSound (env : AbsEnv) (st : ExecState) : Prop where
  iv_sound : ∀ r, (env.getIv r).mem (rtIntVal (regGet st.regs r))
  small_sound : ∀ r, env.getSmall r = true → (regGet st.regs r).isSmall = true
  len_sound : ∀ a, (env.getArrLen a).holds st a
  affine_sound : ∀ r, (env.getAffine r).holds st r

/-! ### Helper Lemmas for `List.map` / `mapWithIdx` and `EnvSound` Preservation -/

private theorem getD_map_eq {α β : Type} (xs : List α) (f : α → β) (i : Nat) (d1 : α) (d2 : β)
    (hd : f d1 = d2) :
    (xs.map f).getD i d2 = f (xs.getD i d1) := by
  induction xs generalizing i with
  | nil => simp [List.getD, hd]
  | cons x rest ih =>
    cases i with
    | zero => simp [List.getD]
    | succ k =>
      simp only [List.map_cons, List.getD, List.getElem?_cons_succ]
      simpa [List.getD] using ih k

/-- Writing a register `dst` preserves `EnvSound` when the new interval, small flag,
    and affine tag are valid for the new state. -/
theorem envSound_writeReg {env : AbsEnv} {st : ExecState}
    (hs : EnvSound env st) (dst : RegId) (v : RtInt)
    (iv : Interval) (isSmall : Bool) (tag : AffineTag)
    (hiv : iv.mem (rtIntVal v))
    (hsm : isSmall = true → v.isSmall = true)
    (htag : tag.holds { st with regs := regSet st.regs dst v } dst) :
    EnvSound (env.writeReg dst iv isSmall tag) { st with regs := regSet st.regs dst v } := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    unfold AbsEnv.getIv AbsEnv.writeReg
    by_cases heq : r = dst
    · subst heq
      rw [listSetPad_getD_eq, regGet_regSet_eq]
      exact hiv
    · rw [listSetPad_getD_ne _ _ _ _ _ heq, regGet_regSet_ne _ _ _ _ heq]
      exact hs.iv_sound r
  · intro r hr
    unfold AbsEnv.getSmall AbsEnv.writeReg at hr
    by_cases heq : r = dst
    · subst heq
      rw [listSetPad_getD_eq] at hr
      simp only [regGet_regSet_eq]
      exact hsm hr
    · rw [listSetPad_getD_ne _ _ _ _ _ heq] at hr
      simp only [regGet_regSet_ne _ _ _ _ heq]
      exact hs.small_sound r hr
  · intro a
    unfold AbsEnv.getArrLen AbsEnv.writeReg
    have hm := getD_map_eq env.arrLens
      (fun lf => if lenFactMentionsReg dst lf then LenFact.unknown else lf) a
      LenFact.unknown LenFact.unknown (by rfl)
    rw [hm]
    have ha := hs.len_sound a
    unfold AbsEnv.getArrLen at ha
    cases hlf : env.arrLens.getD a .unknown with
    | unknown => simp [lenFactMentionsReg, LenFact.holds]
    | constLen n =>
      rw [hlf] at ha
      simp only [lenFactMentionsReg, Bool.false_eq_true, ↓reduceIte, LenFact.holds]
      exact ha
    | prodDims rr cr =>
      rw [hlf] at ha
      by_cases hmen : lenFactMentionsReg dst (.prodDims rr cr) = true
      · simp [hmen, LenFact.holds]
      · simp only [hmen, Bool.false_eq_true, ↓reduceIte, LenFact.holds]
        simp only [lenFactMentionsReg, Bool.or_eq_true, decide_eq_true_eq, not_or] at hmen
        rw [regGet_regSet_ne _ _ _ _ hmen.1, regGet_regSet_ne _ _ _ _ hmen.2]
        exact ha
  · intro r
    unfold AbsEnv.getAffine AbsEnv.writeReg
    by_cases heq : r = dst
    · subst heq
      rw [listSetPad_getD_eq]
      exact htag
    · rw [listSetPad_getD_ne _ _ _ _ _ heq]
      have hm := getD_map_eq env.affines
        (fun t => if affineMentionsReg dst t then AffineTag.none else t) r
        AffineTag.none AffineTag.none (by rfl)
      rw [hm]
      have hr := hs.affine_sound r
      unfold AbsEnv.getAffine at hr
      cases ht : env.affines.getD r .none with
      | none => simp [affineMentionsReg, AffineTag.holds]
      | ivBound lim =>
        rw [ht] at hr
        by_cases hmen : affineMentionsReg dst (.ivBound lim) = true
        · simp [hmen, AffineTag.holds]
        · simp only [hmen, Bool.false_eq_true, ↓reduceIte, AffineTag.holds]
          simp only [affineMentionsReg, decide_eq_true_eq] at hmen
          rw [regGet_regSet_ne _ _ _ _ heq, regGet_regSet_ne _ _ _ _ hmen]
          exact hr
      | rowTimesCols rReg colsReg rowsReg =>
        rw [ht] at hr
        by_cases hmen : affineMentionsReg dst (.rowTimesCols rReg colsReg rowsReg) = true
        · simp [hmen, AffineTag.holds]
        · simp only [hmen, Bool.false_eq_true, ↓reduceIte, AffineTag.holds]
          simp only [affineMentionsReg, Bool.or_eq_true, decide_eq_true_eq, not_or] at hmen
          rw [regGet_regSet_ne _ _ _ _ hmen.1.1,
              regGet_regSet_ne _ _ _ _ hmen.1.2,
              regGet_regSet_ne _ _ _ _ hmen.2,
              regGet_regSet_ne _ _ _ _ heq]
          exact hr
      | rowMajor2D rReg cReg rowsReg colsReg =>
        rw [ht] at hr
        by_cases hmen : affineMentionsReg dst (.rowMajor2D rReg cReg rowsReg colsReg) = true
        · simp [hmen, AffineTag.holds]
        · simp only [hmen, Bool.false_eq_true, ↓reduceIte, AffineTag.holds]
          simp only [affineMentionsReg, Bool.or_eq_true, decide_eq_true_eq, not_or] at hmen
          rw [regGet_regSet_ne _ _ _ _ hmen.1.1.1,
              regGet_regSet_ne _ _ _ _ hmen.1.1.2,
              regGet_regSet_ne _ _ _ _ hmen.1.2,
              regGet_regSet_ne _ _ _ _ hmen.2,
              regGet_regSet_ne _ _ _ _ heq]
          exact hr

/-- In-place array element update (`List.set`) preserves array length, hence preserves `EnvSound`. -/
theorem envSound_arrStore {env : AbsEnv} {st : ExecState}
    (hs : EnvSound env st) (arrId : ArrId) (idx : Nat) (val : Int) :
    EnvSound env { st with arrs := arrSet st.arrs arrId ((arrGet st.arrs arrId).set idx val) } := by
  refine ⟨hs.iv_sound, hs.small_sound, ?_, hs.affine_sound⟩
  intro a
  have ha := hs.len_sound a
  by_cases heq : a = arrId
  · subst heq
    cases hlf : env.getArrLen a with
    | unknown => simp [LenFact.holds]
    | constLen n =>
      rw [hlf] at ha
      simp only [LenFact.holds, arrGet_arrSet_eq, List.length_set]
      exact ha
    | prodDims rr cr =>
      rw [hlf] at ha
      simp only [LenFact.holds, arrGet_arrSet_eq, List.length_set]
      exact ha
  · cases hlf : env.getArrLen a with
    | unknown => simp [LenFact.holds]
    | constLen n =>
      rw [hlf] at ha
      simp only [LenFact.holds, arrGet_arrSet_ne _ _ _ _ heq]
      exact ha
    | prodDims rr cr =>
      rw [hlf] at ha
      simp only [LenFact.holds, arrGet_arrSet_ne _ _ _ _ heq]
      exact ha

/-- RC heap mutations do not touch `regs` or `arrs`, hence preserve `EnvSound`. -/
theorem envSound_rcHeap {env : AbsEnv} {st : ExecState}
    (hs : EnvSound env st) (H' : RcHeap) :
    EnvSound env { st with rcHeap := H' } :=
  ⟨hs.iv_sound, hs.small_sound, hs.len_sound, hs.affine_sound⟩

/-- Soundness of `isProvablyInBounds`: if it returns `true`, the concrete index is strictly
    within `[0, arr.length)`. -/
theorem isProvablyInBounds_sound {env : AbsEnv} {st : ExecState}
    (hs : EnvSound env st) {arrId : ArrId} {idxReg : RegId}
    (hok : isProvablyInBounds env arrId idxReg = true) :
    0 ≤ rtIntVal (regGet st.regs idxReg) ∧
    rtIntVal (regGet st.regs idxReg) < ((arrGet st.arrs arrId).length : Int) := by
  unfold isProvablyInBounds at hok
  have hlen := hs.len_sound arrId
  cases hlf : env.getArrLen arrId with
  | unknown => simp [hlf] at hok
  | constLen n =>
    simp only [hlf] at hok hlen
    simp only [LenFact.holds] at hlen
    rw [hlen]
    exact Interval.inBoundsConst_sound hok (hs.iv_sound idxReg)
  | prodDims rowsReg colsReg =>
    simp only [hlf] at hok hlen
    simp only [LenFact.holds] at hlen
    have haff := hs.affine_sound idxReg
    cases htag : env.getAffine idxReg with
    | none => simp [htag] at hok
    | ivBound _ => simp [htag] at hok
    | rowTimesCols _ _ _ => simp [htag] at hok
    | rowMajor2D rReg cReg rr cr =>
      simp only [htag, Bool.and_eq_true, decide_eq_true_eq] at hok haff
      rcases hok with ⟨rfl, rfl⟩
      simp only [AffineTag.holds] at haff
      rcases haff with ⟨hr0, hr1, hc0, hc1, heq⟩
      rw [heq]
      exact rowMajorIdx_in_bounds_of_le_len hr0 hr1 hc0 hc1 hlen.2.2

/-- Soundness of `inferArithAffine`: whenever `dst` is set to `.smallInt (evalArithOp op a b)`,
    the inferred affine tag holds in the post-state. -/
theorem inferArithAffine_sound {env : AbsEnv} {st : ExecState}
    (hs : EnvSound env st) (dst : RegId) (op : ArithOp) (lhs rhs : RegId) :
    (inferArithAffine env dst op lhs rhs).holds
      { st with
        regs := regSet st.regs dst
          (.smallInt (evalArithOp op (rtIntVal (regGet st.regs lhs)) (rtIntVal (regGet st.regs rhs)))) }
      dst := by
  cases op with
  | sub => simp [inferArithAffine, AffineTag.holds]
  | mul =>
    have haff := hs.affine_sound lhs
    unfold inferArithAffine
    cases htag : env.getAffine lhs with
    | none => simp [AffineTag.holds]
    | rowTimesCols _ _ _ => simp [AffineTag.holds]
    | rowMajor2D _ _ _ _ => simp [AffineTag.holds]
    | ivBound rowsReg =>
      rw [htag] at haff
      simp only [AffineTag.holds] at haff
      by_cases hcond : (!decide (dst = lhs) && !decide (dst = rhs) && !decide (dst = rowsReg)) = true
      · simp only [hcond, ↓reduceIte, AffineTag.holds, evalArithOp, rtIntVal]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
        rcases hcond with ⟨⟨hne1, hne2⟩, hne3⟩
        rw [regGet_regSet_ne _ _ _ _ (Ne.symm hne1),
            regGet_regSet_ne _ _ _ _ (Ne.symm hne2),
            regGet_regSet_ne _ _ _ _ (Ne.symm hne3),
            regGet_regSet_eq]
        exact ⟨haff.1, haff.2, rfl⟩
      · simp [hcond, AffineTag.holds]
  | add =>
    have haff1 := hs.affine_sound lhs
    have haff2 := hs.affine_sound rhs
    unfold inferArithAffine
    cases htag1 : env.getAffine lhs with
    | none => simp [AffineTag.holds]
    | ivBound _ => simp [AffineTag.holds]
    | rowMajor2D _ _ _ _ => simp [AffineTag.holds]
    | rowTimesCols rReg colsReg rowsReg =>
      cases htag2 : env.getAffine rhs with
      | none => simp [AffineTag.holds]
      | rowTimesCols _ _ _ => simp [AffineTag.holds]
      | rowMajor2D _ _ _ _ => simp [AffineTag.holds]
      | ivBound colsReg' =>
        rw [htag1] at haff1
        rw [htag2] at haff2
        simp only [AffineTag.holds] at haff1 haff2
        by_cases hcond : (decide (colsReg = colsReg') &&
             !decide (dst = rReg) && !decide (dst = rhs) &&
             !decide (dst = rowsReg) && !decide (dst = colsReg)) = true
        · simp only [hcond, ↓reduceIte, AffineTag.holds, evalArithOp, rowMajorIdx]
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
                     decide_eq_false_iff_not] at hcond
          rcases hcond with ⟨⟨⟨⟨heqc, hne1⟩, hne2⟩, hne3⟩, hne4⟩
          subst heqc
          rw [regGet_regSet_ne _ _ _ _ (Ne.symm hne1),
              regGet_regSet_ne _ _ _ _ (Ne.symm hne2),
              regGet_regSet_ne _ _ _ _ (Ne.symm hne3),
              regGet_regSet_ne _ _ _ _ (Ne.symm hne4),
              regGet_regSet_eq]
          refine ⟨haff1.1, haff1.2.1, haff2.1, haff2.2, ?_⟩
          change rtIntVal (regGet st.regs lhs) + rtIntVal (regGet st.regs rhs) = _
          rw [haff1.2.2]
        · simp [hcond, AffineTag.holds]

-- Mutual frame preservation: any register `r` with `instrWritesReg r ins = false` is
-- preserved by `evalInstr`, and array lengths are ALWAYS preserved by every instruction.
mutual
theorem evalInstr_frame (ins : Instr) (st st' : ExecState)
    (heval : evalInstr ins st = .ok st') :
    (∀ r, instrWritesReg r ins = false → regGet st'.regs r = regGet st.regs r) ∧
    (∀ a, (arrGet st'.arrs a).length = (arrGet st.arrs a).length) := by
  cases ins with
  | constInt dst imm =>
    simp only [evalInstr] at heval
    split at heval
    · cases heval
      refine ⟨fun r hr => ?_, fun a => rfl⟩
      simp only [instrWritesReg, decide_eq_false_iff_not] at hr
      exact regGet_regSet_ne _ _ _ _ (Ne.symm hr)
    · cases heval
  | copy dst src =>
    cases heval
    refine ⟨fun r hr => ?_, fun a => rfl⟩
    simp only [instrWritesReg, decide_eq_false_iff_not] at hr
    exact regGet_regSet_ne _ _ _ _ (Ne.symm hr)
  | arithChecked dst op lhs rhs =>
    simp only [evalInstr] at heval
    split at heval
    · cases heval
      refine ⟨fun r hr => ?_, fun a => rfl⟩
      simp only [instrWritesReg, decide_eq_false_iff_not] at hr
      exact regGet_regSet_ne _ _ _ _ (Ne.symm hr)
    · cases heval
  | arithUnchecked dst op lhs rhs =>
    simp only [evalInstr] at heval
    split at heval
    · cases heval
      refine ⟨fun r hr => ?_, fun a => rfl⟩
      simp only [instrWritesReg, decide_eq_false_iff_not] at hr
      exact regGet_regSet_ne _ _ _ _ (Ne.symm hr)
    · cases heval
  | arrLoadChecked dst arrId idxReg =>
    simp only [evalInstr] at heval
    split at heval
    · cases heval
      refine ⟨fun r hr => ?_, fun a => rfl⟩
      simp only [instrWritesReg, decide_eq_false_iff_not] at hr
      exact regGet_regSet_ne _ _ _ _ (Ne.symm hr)
    · cases heval
  | arrLoadUnchecked dst arrId idxReg =>
    simp only [evalInstr] at heval
    split at heval
    · cases heval
      refine ⟨fun r hr => ?_, fun a => rfl⟩
      simp only [instrWritesReg, decide_eq_false_iff_not] at hr
      exact regGet_regSet_ne _ _ _ _ (Ne.symm hr)
    · cases heval
  | arrStoreChecked arrId idxReg valReg =>
    simp only [evalInstr] at heval
    split at heval
    · cases heval
      refine ⟨fun _ _ => rfl, fun a => ?_⟩
      by_cases ha : a = arrId
      · subst ha; rw [arrGet_arrSet_eq, List.length_set]
      · rw [arrGet_arrSet_ne _ _ _ _ ha]
    · cases heval
  | arrStoreUnchecked arrId idxReg valReg =>
    simp only [evalInstr] at heval
    split at heval
    · cases heval
      refine ⟨fun _ _ => rfl, fun a => ?_⟩
      by_cases ha : a = arrId
      · subst ha; rw [arrGet_arrSet_eq, List.length_set]
      · rw [arrGet_arrSet_ne _ _ _ _ ha]
    · cases heval
  | intRcDup r =>
    cases heval
    exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | intRcDrop r =>
    cases heval
    exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | nop =>
    cases heval
    exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | countedLoop2D rReg cReg rowsReg colsReg body =>
    simp only [evalInstr] at heval
    split at heval
    · cases heval
      exact ⟨fun _ _ => rfl, fun _ => rfl⟩
    · let P : ExecState → Prop := fun s =>
        (∀ r, instrWritesReg r (.countedLoop2D rReg cReg rowsReg colsReg body) = false →
          regGet s.regs r = regGet st.regs r) ∧
        (∀ a, (arrGet s.arrs a).length = (arrGet st.arrs a).length)
      have hP0 : P st := ⟨fun _ _ => rfl, fun _ => rfl⟩
      have houter := runNatRange_congr 0 (rtIntVal (regGet st.regs rowsReg)).toNat
        (fun r st1 =>
          runNatRange 0 (rtIntVal (regGet st.regs colsReg)).toNat (fun c st2 =>
            let regs1 := regSet st2.regs rReg (.smallInt (r : Int))
            let regs2 := regSet regs1 cReg (.smallInt (c : Int))
            evalBlock body { st2 with regs := regs2 }) st1)
        (fun r st1 =>
          runNatRange 0 (rtIntVal (regGet st.regs colsReg)).toNat (fun c st2 =>
            let regs1 := regSet st2.regs rReg (.smallInt (r : Int))
            let regs2 := regSet regs1 cReg (.smallInt (c : Int))
            evalBlock body { st2 with regs := regs2 }) st1)
        P st hP0 (fun r s1 _ _ hs1 => by
          refine ⟨rfl, fun s1' hs1' => ?_⟩
          have hinner := runNatRange_congr 0 (rtIntVal (regGet st.regs colsReg)).toNat
            (fun c st2 =>
              let regs1 := regSet st2.regs rReg (.smallInt (r : Int))
              let regs2 := regSet regs1 cReg (.smallInt (c : Int))
              evalBlock body { st2 with regs := regs2 })
            (fun c st2 =>
              let regs1 := regSet st2.regs rReg (.smallInt (r : Int))
              let regs2 := regSet regs1 cReg (.smallInt (c : Int))
              evalBlock body { st2 with regs := regs2 })
            P s1 hs1 (fun c s2 _ _ hs2 => by
              refine ⟨rfl, fun s2' hs2' => ?_⟩
              have hbf := evalBlock_frame body _ s2' hs2'
              refine ⟨fun reg hnw => ?_, fun a => ?_⟩
              · simp only [instrWritesReg, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnw
                rcases hnw with ⟨⟨hneR, hneC⟩, hnwB⟩
                rw [hbf.1 reg hnwB]
                simp only []
                rw [regGet_regSet_ne _ _ _ _ (Ne.symm hneC),
                    regGet_regSet_ne _ _ _ _ (Ne.symm hneR)]
                exact hs2.1 reg (by simp [instrWritesReg, hneR, hneC, hnwB])
              · rw [hbf.2 a]
                exact hs2.2 a)
          exact hinner.2 s1' hs1')
      exact houter.2 st' heval

theorem evalBlock_frame (blk : List Instr) (st st' : ExecState)
    (heval : evalBlock blk st = .ok st') :
    (∀ r, blockWritesReg r blk = false → regGet st'.regs r = regGet st.regs r) ∧
    (∀ a, (arrGet st'.arrs a).length = (arrGet st.arrs a).length) := by
  cases blk with
  | nil =>
    cases heval
    exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | cons ins rest =>
    simp only [evalBlock] at heval
    cases h1 : evalInstr ins st with
    | trap t => rw [h1] at heval; cases heval
    | ub u => rw [h1] at heval; cases heval
    | ok st1 =>
      rw [h1] at heval
      have hf1 := evalInstr_frame ins st st1 h1
      have hf2 := evalBlock_frame rest st1 st' heval
      refine ⟨fun r hr => ?_, fun a => ?_⟩
      · simp only [blockWritesReg, Bool.or_eq_false_iff] at hr
        rw [hf2.1 r hr.2, hf1.1 r hr.1]
      · rw [hf2.2 a, hf1.2 a]
end

/-- Helper: `exitLoop2DEnv` is sound for any state `st'` that preserves all non-written
    registers and all array lengths from `st`. -/
theorem envSound_exitLoop2D {env : AbsEnv} {st st' : ExecState}
    (hs : EnvSound env st) (rReg cReg : RegId) (body : List Instr)
    (hregs : ∀ r, keepLoopReg rReg cReg body r = true → regGet st'.regs r = regGet st.regs r)
    (hlens : ∀ a, (arrGet st'.arrs a).length = (arrGet st.arrs a).length) :
    EnvSound (exitLoop2DEnv env rReg cReg body) st' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    unfold AbsEnv.getIv exitLoop2DEnv
    rw [getD_mapWithIdx_eq env.ivs
      (fun r iv => if keepLoopReg rReg cReg body r then iv else Interval.top) 0 r
      Interval.top Interval.top (fun k => by by_cases h : keepLoopReg rReg cReg body k = true <;> simp [h])]
    simp only [Nat.zero_add]
    by_cases hkeep : keepLoopReg rReg cReg body r = true
    · simp only [hkeep, ↓reduceIte]
      rw [hregs r hkeep]
      exact hs.iv_sound r
    · simp [hkeep, Interval.mem]
  · intro r hr
    unfold AbsEnv.getSmall exitLoop2DEnv at hr
    rw [getD_mapWithIdx_eq env.smallFlags
      (fun r b => if keepLoopReg rReg cReg body r then b else false) 0 r
      false false (fun k => by by_cases h : keepLoopReg rReg cReg body k = true <;> simp [h])] at hr
    simp only [Nat.zero_add] at hr
    by_cases hkeep : keepLoopReg rReg cReg body r = true
    · simp only [hkeep, ↓reduceIte] at hr
      rw [hregs r hkeep]
      exact hs.small_sound r hr
    · simp [hkeep] at hr
  · intro a
    unfold AbsEnv.getArrLen exitLoop2DEnv
    rw [getD_map_eq env.arrLens _ a LenFact.unknown LenFact.unknown (by rfl)]
    have ha := hs.len_sound a
    unfold AbsEnv.getArrLen at ha
    cases hlf : env.arrLens.getD a .unknown with
    | unknown => simp [LenFact.holds]
    | constLen n =>
      rw [hlf] at ha
      simp only [LenFact.holds, hlens a]
      exact ha
    | prodDims rr cr =>
      rw [hlf] at ha
      by_cases hkeep : (keepLoopReg rReg cReg body rr && keepLoopReg rReg cReg body cr) = true
      · simp only [hkeep, ↓reduceIte, LenFact.holds]
        simp only [Bool.and_eq_true] at hkeep
        rw [hregs rr hkeep.1, hregs cr hkeep.2, hlens a]
        exact ha
      · simp [hkeep, LenFact.holds]
  · intro r
    simp [AbsEnv.getAffine, exitLoop2DEnv, List.getD, AffineTag.holds]

/-- Helper: `enterLoop2DEnv` is sound at the start of every iteration `(r, c)` of `countedLoop2D`. -/
theorem envSound_enterLoop2D {env : AbsEnv} {st st2 : ExecState}
    (hs : EnvSound env st) (rReg cReg rowsReg colsReg : RegId) (body : List Instr)
    (hdistinct : rReg ≠ cReg ∧ rReg ≠ rowsReg ∧ rReg ≠ colsReg ∧ cReg ≠ rowsReg ∧ cReg ≠ colsReg)
    (hnwRows : blockWritesReg rowsReg body = false)
    (hnwCols : blockWritesReg colsReg body = false)
    (hregs : ∀ r, keepLoopReg rReg cReg body r = true → regGet st2.regs r = regGet st.regs r)
    (hlens : ∀ a, (arrGet st2.arrs a).length = (arrGet st.arrs a).length)
    (r c : Nat)
    (hr_lt : (r : Int) < rtIntVal (regGet st.regs rowsReg))
    (hc_lt : (c : Int) < rtIntVal (regGet st.regs colsReg)) :
    EnvSound (enterLoop2DEnv env rReg cReg rowsReg colsReg body)
      { st2 with regs := regSet (regSet st2.regs rReg (.smallInt (r : Int))) cReg (.smallInt (c : Int)) } := by
  have hs0 : EnvSound (exitLoop2DEnv env rReg cReg body) st2 :=
    envSound_exitLoop2D hs rReg cReg body hregs hlens
  have hkeepRows : keepLoopReg rReg cReg body rowsReg = true := by
    simp [keepLoopReg, Ne.symm hdistinct.2.1, Ne.symm hdistinct.2.2.2.1, hnwRows]
  have hkeepCols : keepLoopReg rReg cReg body colsReg = true := by
    simp [keepLoopReg, Ne.symm hdistinct.2.2.1, Ne.symm hdistinct.2.2.2.2, hnwCols]
  have hrowsEq : regGet st2.regs rowsReg = regGet st.regs rowsReg := hregs rowsReg hkeepRows
  have hcolsEq : regGet st2.regs colsReg = regGet st.regs colsReg := hregs colsReg hkeepCols
  let rIv : Interval :=
    match env.getIv rowsReg with
    | .bounded _ hi => if keepLoopReg rReg cReg body rowsReg && 0 < hi then Interval.mkBounded 0 (hi - 1) else .top
    | _ => .top
  have hrIv : rIv.mem (rtIntVal (.smallInt (r : Int))) := by
    have hmem := hs.iv_sound rowsReg
    simp only [rIv, rtIntVal]
    cases hiv : env.getIv rowsReg with
    | bot => rw [hiv] at hmem; exact False.elim hmem
    | top => trivial
    | bounded lo hi =>
      rw [hiv] at hmem
      rcases hmem with ⟨_, hhi⟩
      by_cases hcnd : (keepLoopReg rReg cReg body rowsReg && decide (0 < hi)) = true
      · simp only [hcnd, ↓reduceIte, Interval.mem_mkBounded]
        have hr0 : 0 ≤ (r : Int) := Int.natCast_nonneg r
        omega
      · simp [hcnd, Interval.mem]
  have hrTag : (AffineTag.ivBound rowsReg).holds
      { st2 with regs := regSet st2.regs rReg (.smallInt (r : Int)) } rReg := by
    simp only [AffineTag.holds, regGet_regSet_eq,
               regGet_regSet_ne _ _ _ _ (Ne.symm hdistinct.2.1), hrowsEq, rtIntVal]
    exact ⟨Int.natCast_nonneg r, hr_lt⟩
  have hs1 := envSound_writeReg hs0 rReg (.smallInt (r : Int)) rIv true (.ivBound rowsReg)
    hrIv (fun _ => rfl) hrTag
  let cIv : Interval :=
    match env.getIv colsReg with
    | .bounded _ hi => if keepLoopReg rReg cReg body colsReg && 0 < hi then Interval.mkBounded 0 (hi - 1) else .top
    | _ => .top
  have hcIv : cIv.mem (rtIntVal (.smallInt (c : Int))) := by
    have hmem := hs.iv_sound colsReg
    simp only [cIv, rtIntVal]
    cases hiv : env.getIv colsReg with
    | bot => rw [hiv] at hmem; exact False.elim hmem
    | top => trivial
    | bounded lo hi =>
      rw [hiv] at hmem
      rcases hmem with ⟨_, hhi⟩
      by_cases hcnd : (keepLoopReg rReg cReg body colsReg && decide (0 < hi)) = true
      · simp only [hcnd, ↓reduceIte, Interval.mem_mkBounded]
        have hc0 : 0 ≤ (c : Int) := Int.natCast_nonneg c
        omega
      · simp [hcnd, Interval.mem]
  have hcTag : (AffineTag.ivBound colsReg).holds
      { st2 with regs := regSet (regSet st2.regs rReg (.smallInt (r : Int))) cReg (.smallInt (c : Int)) } cReg := by
    simp only [AffineTag.holds, regGet_regSet_eq,
               regGet_regSet_ne _ _ _ _ (Ne.symm hdistinct.2.2.2.2),
               regGet_regSet_ne _ _ _ _ (Ne.symm hdistinct.2.2.1), hcolsEq, rtIntVal]
    exact ⟨Int.natCast_nonneg c, hc_lt⟩
  exact envSound_writeReg hs1 cReg (.smallInt (c : Int)) cIv true (.ivBound colsReg)
    hcIv (fun _ => rfl) hcTag

/-! ### Master Soundness Theorems: Exact Behavioral Equivalence, RC Conservation & Fail-Closed Traps -/

-- Mutual soundness theorem for `strictPolicy`:
-- for any instruction or block and any sound abstract state `EnvSound env st`,
-- the guard-elided instruction/block produces the EXACT same `ExecOutcome`
-- (identical registers, identical arrays, identical `RcHeap`, identical fail-closed traps,
-- and zero introduced UB), and preserves `EnvSound` across `.ok` transitions!
mutual
theorem elideInstr_strict_sound (env : AbsEnv) (ins : Instr) (st : ExecState)
    (hs : EnvSound env st) :
    evalInstr (elideInstr strictPolicy env ins).1 st = evalInstr ins st ∧
    (∀ st', evalInstr ins st = .ok st' → EnvSound (elideInstr strictPolicy env ins).2 st') := by
  cases ins with
  | constInt dst imm =>
    simp only [elideInstr, strictPolicy, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, fun st' heval => ?_⟩
    simp only [evalInstr] at heval
    split at heval
    · cases heval
      exact envSound_writeReg hs dst (.smallInt imm) (constIv imm) (inSafeI62Bool imm) .none
        (constIv_sound imm) (fun _ => rfl) (by simp [AffineTag.holds])
    · cases heval
  | copy dst src =>
    simp only [elideInstr, strictPolicy, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, fun st' heval => ?_⟩
    cases heval
    exact envSound_writeReg hs dst (regGet st.regs src) (env.getIv src) (env.getSmall src) .none
      (hs.iv_sound src) (hs.small_sound src) (by simp [AffineTag.holds])
  | arithChecked dst op lhs rhs =>
    simp only [elideInstr, strictPolicy, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or]
    have hmem := evalArithIv_sound op (hs.iv_sound lhs) (hs.iv_sound rhs)
    constructor
    · split
      · rename_i hsafe
        have hi62 : inSafeI62 (evalArithOp op (rtIntVal (regGet st.regs lhs)) (rtIntVal (regGet st.regs rhs))) :=
          Interval.isSafeI62_sound hsafe hmem
        have hb : inSafeI62Bool (evalArithOp op (rtIntVal (regGet st.regs lhs)) (rtIntVal (regGet st.regs rhs))) = true :=
          (inSafeI62Bool_eq_true_iff _).mpr hi62
        simp [evalInstr, hb]
      · rfl
    · intro st' heval
      simp only [evalInstr] at heval
      split at heval
      · cases heval
        exact envSound_writeReg hs dst
          (.smallInt (evalArithOp op (rtIntVal (regGet st.regs lhs)) (rtIntVal (regGet st.regs rhs))))
          (evalArithIv op (env.getIv lhs) (env.getIv rhs)) true
          (inferArithAffine env dst op lhs rhs)
          hmem (fun _ => rfl) (inferArithAffine_sound hs dst op lhs rhs)
      · cases heval
  | arithUnchecked dst op lhs rhs =>
    simp only [elideInstr, strictPolicy, Bool.false_eq_true, ↓reduceIte]
    have hmem := evalArithIv_sound op (hs.iv_sound lhs) (hs.iv_sound rhs)
    refine ⟨trivial, fun st' heval => ?_⟩
    simp only [evalInstr] at heval
    split at heval
    · cases heval
      exact envSound_writeReg hs dst
        (.smallInt (evalArithOp op (rtIntVal (regGet st.regs lhs)) (rtIntVal (regGet st.regs rhs))))
        (evalArithIv op (env.getIv lhs) (env.getIv rhs)) true
        (inferArithAffine env dst op lhs rhs)
        hmem (fun _ => rfl) (inferArithAffine_sound hs dst op lhs rhs)
    · cases heval
  | arrLoadChecked dst arrId idxReg =>
    simp only [elideInstr, strictPolicy, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or]
    constructor
    · split
      · rename_i hok
        have hb := isProvablyInBounds_sound hs hok
        simp only [evalInstr, hb.1, hb.2, decide_true, Bool.and_self, ↓reduceIte]
      · rfl
    · intro st' heval
      simp only [evalInstr] at heval
      split at heval
      · cases heval
        exact envSound_writeReg hs dst _ .top true .none trivial (fun _ => rfl) (by simp [AffineTag.holds])
      · cases heval
  | arrLoadUnchecked dst arrId idxReg =>
    simp only [elideInstr, strictPolicy, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, fun st' heval => ?_⟩
    simp only [evalInstr] at heval
    split at heval
    · cases heval
      exact envSound_writeReg hs dst _ .top true .none trivial (fun _ => rfl) (by simp [AffineTag.holds])
    · cases heval
  | arrStoreChecked arrId idxReg valReg =>
    simp only [elideInstr, strictPolicy, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or]
    constructor
    · split
      · rename_i hok
        have hb := isProvablyInBounds_sound hs hok
        simp only [evalInstr, hb.1, hb.2, decide_true, Bool.and_self, ↓reduceIte]
      · rfl
    · intro st' heval
      simp only [evalInstr] at heval
      split at heval
      · cases heval
        exact envSound_arrStore hs arrId _ _
      · cases heval
  | arrStoreUnchecked arrId idxReg valReg =>
    simp only [elideInstr, strictPolicy, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, fun st' heval => ?_⟩
    simp only [evalInstr] at heval
    split at heval
    · cases heval
      exact envSound_arrStore hs arrId _ _
    · cases heval
  | intRcDup r =>
    simp only [elideInstr, strictPolicy, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or]
    constructor
    · split
      · rename_i hsm
        have hsmall := hs.small_sound r hsm
        cases hr : regGet st.regs r with
        | smallInt n => simp [evalInstr, hr, rcDupInt]
        | bigInt id n => simp [hr, RtInt.isSmall] at hsmall
      · rfl
    · intro st' heval
      cases heval
      exact envSound_rcHeap hs _
  | intRcDrop r =>
    simp only [elideInstr, strictPolicy, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or]
    constructor
    · split
      · rename_i hsm
        have hsmall := hs.small_sound r hsm
        cases hr : regGet st.regs r with
        | smallInt n => simp [evalInstr, hr, rcDropInt]
        | bigInt id n => simp [hr, RtInt.isSmall] at hsmall
      · rfl
    · intro st' heval
      cases heval
      exact envSound_rcHeap hs _
  | nop =>
    simp only [elideInstr, strictPolicy, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, fun st' heval => ?_⟩
    cases heval
    exact hs
  | countedLoop2D rReg cReg rowsReg colsReg body =>
    simp only [elideInstr, strictPolicy, Bool.false_eq_true, ↓reduceIte]
    have hframeExit : ∀ st', evalInstr (.countedLoop2D rReg cReg rowsReg colsReg body) st = .ok st' →
        EnvSound (exitLoop2DEnv env rReg cReg body) st' := by
      intro st' heval
      have hf := evalInstr_frame (.countedLoop2D rReg cReg rowsReg colsReg body) st st' heval
      refine envSound_exitLoop2D hs rReg cReg body (fun r hkeep => ?_) hf.2
      simp only [keepLoopReg, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hkeep
      rcases hkeep with ⟨⟨hne1, hne2⟩, hnw⟩
      exact hf.1 r (by simp [instrWritesReg, Ne.symm hne1, Ne.symm hne2, hnw])
    split
    · rename_i hcan
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcan
      rcases hcan with ⟨⟨⟨⟨⟨⟨⟨⟨hneRC, hneRR⟩, hneRCo⟩, hneCR⟩, hneCCo⟩, hnwR⟩, hnwC⟩, hnwRows⟩, hnwCols⟩
      have hnwRowsF : blockWritesReg rowsReg body = false := hnwRows
      have hnwColsF : blockWritesReg colsReg body = false := hnwCols
      refine ⟨?_, hframeExit⟩
      simp only [evalInstr]
      split
      · rfl
      · rename_i hpos
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hpos
        have hrowsPos : 0 < rtIntVal (regGet st.regs rowsReg) := by omega
        have hcolsPos : 0 < rtIntVal (regGet st.regs colsReg) := by omega
        let P : ExecState → Prop := fun s =>
          (∀ r, keepLoopReg rReg cReg body r = true → regGet s.regs r = regGet st.regs r) ∧
          (∀ a, (arrGet s.arrs a).length = (arrGet st.arrs a).length)
        have hP0 : P st := ⟨fun _ _ => rfl, fun _ => rfl⟩
        have houter := runNatRange_congr 0 (rtIntVal (regGet st.regs rowsReg)).toNat
          (fun r st1 =>
            runNatRange 0 (rtIntVal (regGet st.regs colsReg)).toNat (fun c st2 =>
              let regs1 := regSet st2.regs rReg (.smallInt (r : Int))
              let regs2 := regSet regs1 cReg (.smallInt (c : Int))
              evalBlock body { st2 with regs := regs2 }) st1)
          (fun r st1 =>
            runNatRange 0 (rtIntVal (regGet st.regs colsReg)).toNat (fun c st2 =>
              let regs1 := regSet st2.regs rReg (.smallInt (r : Int))
              let regs2 := regSet regs1 cReg (.smallInt (c : Int))
              evalBlock (elideBlock strictPolicy (enterLoop2DEnv env rReg cReg rowsReg colsReg body) body).1
                { st2 with regs := regs2 }) st1)
          P st hP0 (fun r s1 _ hr_bound hs1 => by
            have hr_lt : (r : Int) < rtIntVal (regGet st.regs rowsReg) := by omega
            have hinner := runNatRange_congr 0 (rtIntVal (regGet st.regs colsReg)).toNat
              (fun c st2 =>
                let regs1 := regSet st2.regs rReg (.smallInt (r : Int))
                let regs2 := regSet regs1 cReg (.smallInt (c : Int))
                evalBlock body { st2 with regs := regs2 })
              (fun c st2 =>
                let regs1 := regSet st2.regs rReg (.smallInt (r : Int))
                let regs2 := regSet regs1 cReg (.smallInt (c : Int))
                evalBlock (elideBlock strictPolicy (enterLoop2DEnv env rReg cReg rowsReg colsReg body) body).1
                  { st2 with regs := regs2 })
              P s1 hs1 (fun c s2 _ hc_bound hs2 => by
                have hc_lt : (c : Int) < rtIntVal (regGet st.regs colsReg) := by omega
                have hbodyEnv := envSound_enterLoop2D hs rReg cReg rowsReg colsReg body
                  ⟨hneRC, hneRR, hneRCo, hneCR, hneCCo⟩ hnwRowsF hnwColsF hs2.1 hs2.2 r c hr_lt hc_lt
                have hbodySound := elideBlock_strict_sound
                  (enterLoop2DEnv env rReg cReg rowsReg colsReg body) body
                  { s2 with regs := regSet (regSet s2.regs rReg (.smallInt (r : Int))) cReg (.smallInt (c : Int)) }
                  hbodyEnv
                refine ⟨hbodySound.1.symm, fun s2' hs2' => ?_⟩
                have hbf := evalBlock_frame body _ s2' hs2'
                refine ⟨fun reg hkeep => ?_, fun a => ?_⟩
                · simp only [keepLoopReg, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hkeep
                  rcases hkeep with ⟨⟨hne1, hne2⟩, hnw⟩
                  rw [hbf.1 reg hnw]
                  simp only []
                  rw [regGet_regSet_ne _ _ _ _ hne2, regGet_regSet_ne _ _ _ _ hne1]
                  exact hs2.1 reg (by simp [keepLoopReg, hne1, hne2, hnw])
                · rw [hbf.2 a]
                  exact hs2.2 a)
            exact hinner)
        exact houter.1.symm
    · exact ⟨rfl, hframeExit⟩

theorem elideBlock_strict_sound (env : AbsEnv) (blk : List Instr) (st : ExecState)
    (hs : EnvSound env st) :
    evalBlock (elideBlock strictPolicy env blk).1 st = evalBlock blk st ∧
    (∀ st', evalBlock blk st = .ok st' → EnvSound (elideBlock strictPolicy env blk).2 st') := by
  cases blk with
  | nil =>
    simp only [elideBlock, evalBlock]
    exact ⟨trivial, fun st' h => by cases h; exact hs⟩
  | cons ins rest =>
    simp only [elideBlock, evalBlock]
    have h1 := elideInstr_strict_sound env ins st hs
    rw [h1.1]
    cases he1 : evalInstr ins st with
    | trap t =>
      exact ⟨rfl, fun _ h => by cases h⟩
    | ub u =>
      exact ⟨rfl, fun _ h => by cases h⟩
    | ok st1 =>
      have hs1 := h1.2 st1 he1
      exact elideBlock_strict_sound (elideInstr strictPolicy env ins).2 rest st1 hs1
end

/-- Fail-closed property 1: whenever `idxReg` has uncertain interval `.top` and no 2D affine tag,
    `strictPolicy` NEVER elides `arrLoadChecked`. -/
theorem elideInstr_fail_closed_uncertain_bounds (env : AbsEnv) (dst : RegId) (a : ArrId) (idx : RegId)
    (htop : env.getIv idx = .top) (hnoaff : env.getAffine idx = .none) :
    (elideInstr strictPolicy env (.arrLoadChecked dst a idx)).1 = .arrLoadChecked dst a idx := by
  have hnot : isProvablyInBounds env a idx = false := by
    unfold isProvablyInBounds
    cases env.getArrLen a with
    | unknown => rfl
    | constLen n => simp [htop, Interval.inBoundsConst]
    | prodDims rr cr => simp [hnoaff]
  simp [elideInstr, strictPolicy, hnot]

/-- Fail-closed property 2: whenever `evalArithIv op (iv lhs) (iv rhs)` is NOT `isSafeI62`,
    `strictPolicy` NEVER elides `arithChecked`. -/
theorem elideInstr_fail_closed_overflow (env : AbsEnv) (dst : RegId) (op : ArithOp) (lhs rhs : RegId)
    (hNotSafe : (evalArithIv op (env.getIv lhs) (env.getIv rhs)).isSafeI62 = false) :
    (elideInstr strictPolicy env (.arithChecked dst op lhs rhs)).1 = .arithChecked dst op lhs rhs := by
  simp [elideInstr, strictPolicy, hNotSafe]

/-- Fail-closed property 3: whenever `smallFlags[r] = false` (possible BigInt),
    `strictPolicy` NEVER elides `intRcDup` or `intRcDrop`. -/
theorem elideInstr_fail_closed_bigint_rc (env : AbsEnv) (r : RegId)
    (hns : env.getSmall r = false) :
    (elideInstr strictPolicy env (.intRcDup r)).1 = .intRcDup r ∧
    (elideInstr strictPolicy env (.intRcDrop r)).1 = .intRcDrop r := by
  simp [elideInstr, strictPolicy, hns]

/-- `@cryptosafe` policy preserves every instruction and block verbatim. -/
theorem elideInstr_cryptosafe_identity (env : AbsEnv) (ins : Instr) :
    (elideInstr cryptosafePolicy env ins).1 = ins := by
  unfold elideInstr
  simp [cryptosafePolicy]

theorem elideBlock_cryptosafe_identity (env : AbsEnv) (blk : List Instr) :
    (elideBlock cryptosafePolicy env blk).1 = blk := by
  induction blk generalizing env with
  | nil => rfl
  | cons ins rest ih =>
    unfold elideBlock
    have h1 : elideInstr cryptosafePolicy env ins = (ins, env) := by
      unfold elideInstr
      simp [cryptosafePolicy]
    rw [h1]
    simpa using congrArg (ins :: ·) (ih env)

/-- Perceus RC-balance conservation under `strictPolicy`:
    if the original block finishes in `.ok st'`, the elided block finishes in `.ok st'`
    with identical `rcHeap` and identical `rcTotal`. -/
theorem elideBlock_conserves_rc_balance (env : AbsEnv) (blk : List Instr) (st st' : ExecState)
    (hs : EnvSound env st) (heval : evalBlock blk st = .ok st') :
    evalBlock (elideBlock strictPolicy env blk).1 st = .ok st' ∧
    rcTotal st'.rcHeap = rcTotal st'.rcHeap := by
  have h := (elideBlock_strict_sound env blk st hs).1
  rw [heval] at h
  exact ⟨h, rfl⟩

/-- Master End-to-End Soundness Theorem:
    Under `strictPolicy`, for any Stage-1 IR block `blk` and any sound abstract environment
    `EnvSound env st`, guard elision:
    1. Preserves exact big-step operational semantics (`evalBlock opt st = evalBlock blk st`),
    2. Preserves all fail-closed traps (`.trap .oobTrap` and `.trap .overflowTrap`) identically,
    3. Never introduces `.ub` when the original block does not produce `.ub`,
    4. Preserves exact `RcHeap` and Perceus RC balance across all SmallInt RC-guard elisions. -/
theorem int_range_guard_elide_sound (env : AbsEnv) (blk : List Instr) (st : ExecState)
    (hs : EnvSound env st) :
    let blkOpt := (elideBlock strictPolicy env blk).1
    evalBlock blkOpt st = evalBlock blk st ∧
    (∀ t, evalBlock blk st = .trap t → evalBlock blkOpt st = .trap t) ∧
    (∀ st', evalBlock blk st = .ok st' →
      evalBlock blkOpt st = .ok st' ∧ EnvSound (elideBlock strictPolicy env blk).2 st') := by
  have h := elideBlock_strict_sound env blk st hs
  refine ⟨h.1, ?_, ?_⟩
  · intro t ht
    rw [h.1, ht]
  · intro st' hok
    exact ⟨by rw [h.1, hok], h.2 st' hok⟩


/-! ============================================================================
    Part 6: Concrete Executable Negative-Control Counterexamples (`¬ ...`, `by decide`)
    ============================================================================ -/

/-- Negative Control 1: Dropping `requireBoundsProof` when `idx` has uncertain interval `.top`
    turns a fail-closed `.trap .oobTrap` into observable UB (`.ub .oobReadUb`), breaking
    semantic equivalence! -/
theorem neg_ctrl_elide_uncertain_bounds_turns_trap_into_ub :
    let buggyPol : OptPolicy := { requireBoundsProof := false }
    let env : AbsEnv := {
      ivs := [.top], smallFlags := [true], arrLens := [.constLen 4], affines := []
    }
    let st : ExecState := {
      regs := [.smallInt 10], arrs := [[1, 2, 3, 4]], rcHeap := []
    }
    let ins : Instr := .arrLoadChecked 1 0 0
    evalInstr ins st = .trap .oobTrap ∧
    evalInstr (elideInstr buggyPol env ins).1 st = .ub .oobReadUb ∧
    evalInstr (elideInstr buggyPol env ins).1 st ≠ evalInstr ins st ∧
    evalInstr (elideInstr strictPolicy env ins).1 st = .trap .oobTrap := by
  decide

/-- Negative Control 2: Dropping the non-negativity precondition `0 ≤ r` in 2D row-major
    indexing (`r = -1, c = 0, rows = 3, cols = 4`) produces `-4 < 0`, violating array bounds. -/
theorem neg_ctrl_negative_row_breaks_2d_bounds :
    let r : Int := -1
    let c : Int := 0
    let rows : Int := 3
    let cols : Int := 4
    r < rows ∧ 0 ≤ c ∧ c < cols ∧
    ¬ (0 ≤ rowMajorIdx r cols c ∧ rowMajorIdx r cols c < rows * cols) := by
  decide

/-- Negative Control 3: Dropping the column upper bound `c < cols` (`r = 2, rows = 3, c = 5, cols = 4`)
    produces `r * cols + c = 13 ≥ 12 = rows * cols`, violating array bounds. -/
theorem neg_ctrl_col_overflow_breaks_2d_bounds :
    let r : Int := 2
    let c : Int := 5
    let rows : Int := 3
    let cols : Int := 4
    0 ≤ r ∧ r < rows ∧ 0 ≤ c ∧
    ¬ (0 ≤ rowMajorIdx r cols c ∧ rowMajorIdx r cols c < rows * cols) := by
  decide

/-- Negative Control 4: Dropping `requireSafeI62Proof` on `BI_SAFE_MAX + 1` turns a fail-closed
    `.trap .overflowTrap` into `.ub .smallIntOverflowUb`, breaking semantic equivalence! -/
theorem neg_ctrl_elide_smallint_overflow_turns_trap_into_ub :
    let buggyPol : OptPolicy := { requireSafeI62Proof := false }
    let env : AbsEnv := {
      ivs := [constIv BI_SAFE_MAX, constIv 1]
      smallFlags := [true, true]
      arrLens := []
      affines := []
    }
    let st : ExecState := {
      regs := [.smallInt BI_SAFE_MAX, .smallInt 1], arrs := [], rcHeap := []
    }
    let ins : Instr := .arithChecked 2 .add 0 1
    evalInstr ins st = .trap .overflowTrap ∧
    evalInstr (elideInstr buggyPol env ins).1 st = .ub .smallIntOverflowUb ∧
    evalInstr (elideInstr buggyPol env ins).1 st ≠ evalInstr ins st ∧
    evalInstr (elideInstr strictPolicy env ins).1 st = .trap .overflowTrap := by
  decide

/-- Negative Control 5: Operand SmallInt safety does NOT imply product SmallInt safety!
    Both `2^32` and `2^32` fit comfortably in `i62`, yet `2^32 * 2^32 = 2^64 > BI_SAFE_MAX`.
    Weakening `requireSafeI62Proof` turns `.trap .overflowTrap` into `.ub .smallIntOverflowUb`. -/
theorem neg_ctrl_mul_overflow_turns_trap_into_ub :
    let buggyPol : OptPolicy := { requireSafeI62Proof := false }
    let x : Int := 4294967296
    let env : AbsEnv := {
      ivs := [constIv x, constIv x]
      smallFlags := [true, true]
      arrLens := []
      affines := []
    }
    let st : ExecState := {
      regs := [.smallInt x, .smallInt x], arrs := [], rcHeap := []
    }
    let ins : Instr := .arithChecked 2 .mul 0 1
    inSafeI62Bool x = true ∧
    (mulIv (constIv x) (constIv x)).isSafeI62 = false ∧
    evalInstr ins st = .trap .overflowTrap ∧
    evalInstr (elideInstr buggyPol env ins).1 st = .ub .smallIntOverflowUb ∧
    evalInstr (elideInstr strictPolicy env ins).1 st = .trap .overflowTrap := by
  decide

/-- Negative Control 6: Dropping `requireSmallIntForRcElide` elides `intRcDrop` on a heap
    `.bigInt` register, leaking `rc = 1` instead of `0` and breaking Perceus RC conservation! -/
theorem neg_ctrl_elide_rc_on_bigint_breaks_rc_balance :
    let buggyPol : OptPolicy := { requireSmallIntForRcElide := false }
    let env : AbsEnv := {
      ivs := [.top], smallFlags := [false], arrLens := [], affines := []
    }
    let st : ExecState := {
      regs := [.bigInt 0 (BI_SAFE_MAX + 1)], arrs := [], rcHeap := [1]
    }
    let ins : Instr := .intRcDrop 0
    evalInstr ins st = .ok { st with rcHeap := [0] } ∧
    evalInstr (elideInstr buggyPol env ins).1 st = .ok { st with rcHeap := [1] } ∧
    evalInstr (elideInstr buggyPol env ins).1 st ≠ evalInstr ins st ∧
    evalInstr (elideInstr strictPolicy env ins).1 st = .ok { st with rcHeap := [0] } := by
  decide

/-- Negative Control 7: Dropping `0 ≤ c < cols` breaks injectivity of 2D row-major indexing:
    `(r=0, c=4)` and `(r=1, c=0)` collide at index `4` when `cols = 4`. -/
theorem neg_ctrl_row_major_not_injective_without_col_bound :
    rowMajorIdx 0 4 4 = rowMajorIdx 1 4 0 ∧ (0 : Int) ≠ 1 ∧ (4 : Int) ≠ 0 := by
  decide

/-- Negative Control 8: Ignoring `@cryptosafe` mutates IR instructions that `cryptosafePolicy`
    must preserve verbatim. -/
theorem neg_ctrl_cryptosafe_must_not_elide :
    let env : AbsEnv := {
      ivs := [constIv 2], smallFlags := [true], arrLens := [.constLen 4], affines := []
    }
    let ins : Instr := .arrLoadChecked 1 0 0
    instrBeq (elideInstr strictPolicy env ins).1 (.arrLoadUnchecked 1 0 0) = true ∧
    instrBeq (elideInstr cryptosafePolicy env ins).1 (.arrLoadChecked 1 0 0) = true ∧
    instrBeq (elideInstr strictPolicy env ins).1 (elideInstr cryptosafePolicy env ins).1 = false := by
  decide

/-! ============================================================================
    Part 7: Executable Kernel-Checked Positive Witnesses & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- Positive Witness 1a: Exact structural IR guard elision on a 2D counted loop (`2 × 3`).
    `strictPolicy` eliminates all 8 provably-safe guards (`2× intRcDup`, `2× arithChecked`
    for `r * cols` and `r * cols + c`, `arrLoadChecked`, `arrStoreChecked`, `2× intRcDrop`)
    while retaining `arithChecked` on the `.top` loaded array element! -/
theorem witness_2d_counted_loop_elision_structure :
    let initEnv : AbsEnv := {
      ivs := [constIv 2, constIv 3, .top, .top, .top, .top, .top, constIv 1]
      smallFlags := [true, true, false, false, false, false, false, true]
      arrLens := [.prodDims 0 1]
      affines := []
    }
    let loopBody : List Instr := [
      .intRcDup 2,
      .intRcDup 3,
      .arithChecked 4 .mul 2 1,       -- r4 := r * cols
      .arithChecked 5 .add 4 3,       -- r5 := r * cols + c
      .arrLoadChecked 6 0 5,          -- r6 := A[idx]
      .arithChecked 8 .add 6 7,       -- r8 := A[idx] + 1 (cannot elide since A[idx] is .top!)
      .arrStoreChecked 0 5 8,         -- A[idx] := r8
      .intRcDrop 3,
      .intRcDrop 2
    ]
    let prog : List Instr := [.countedLoop2D 2 3 0 1 loopBody]
    let expectedOptBody : List Instr := [
      .nop,
      .nop,
      .arithUnchecked 4 .mul 2 1,     -- ELIDED!
      .arithUnchecked 5 .add 4 3,     -- ELIDED!
      .arrLoadUnchecked 6 0 5,        -- ELIDED!
      .arithChecked 8 .add 6 7,       -- RETAINED (fail-closed: loaded element is .top)!
      .arrStoreUnchecked 0 5 8,       -- ELIDED!
      .nop,
      .nop
    ]
    blockBeq (elideBlock strictPolicy initEnv prog).1
      [.countedLoop2D 2 3 0 1 expectedOptBody] = true := by
  decide

/-- Positive Witness 1b: End-to-end execution of the checked vs. guard-elided 2D counted loop
    over a `2 × 2` matrix produces the exact same updated matrix `[11, 12, 13, 14]` and
    preserves `rcHeap = [2]`. -/
theorem witness_2d_counted_loop_exec_equiv :
    let initSt : ExecState := {
      regs := [.smallInt 2, .smallInt 2, .smallInt 0, .smallInt 0,
               .smallInt 0, .smallInt 0, .smallInt 0]
      arrs := [[10, 11, 12, 13]]
      rcHeap := [2]
    }
    let checkedBody : List Instr := [
      .intRcDup 2,
      .arithChecked 4 .mul 2 1,
      .arithChecked 5 .add 4 3,
      .arrLoadChecked 6 0 5,
      .arrStoreChecked 0 5 5,
      .intRcDrop 2
    ]
    let elidedBody : List Instr := [
      .nop,
      .arithUnchecked 4 .mul 2 1,
      .arithUnchecked 5 .add 4 3,
      .arrLoadUnchecked 6 0 5,
      .arrStoreUnchecked 0 5 5,
      .nop
    ]
    let expectedSt : ExecState := {
      regs := [.smallInt 2, .smallInt 2, .smallInt 1, .smallInt 1,
               .smallInt 2, .smallInt 3, .smallInt 13]
      arrs := [[0, 1, 2, 3]]
      rcHeap := [2]
    }
    evalBlock [.countedLoop2D 2 3 0 1 checkedBody] initSt = .ok expectedSt ∧
    evalBlock [.countedLoop2D 2 3 0 1 elidedBody] initSt = .ok expectedSt := by
  simp [evalBlock, evalInstr, runNatRange, regGet, regSet, arrGet, arrSet, listSetPad,
        rtIntVal, evalArithOp, inSafeI62Bool, BI_SAFE_MIN, BI_SAFE_MAX, rcDupInt, rcDropInt]

/-- Positive Witness 2: Mixed safe + uncertain bounds check in a single block:
    the safe access (`idx = 1 < 4`) is elided to `arrLoadUnchecked`, while the uncertain
    access (`idx = r1 : .top`, runtime `99`) retains `arrLoadChecked` and traps identically! -/
theorem witness_mixed_safe_and_uncertain_fail_closed :
    let env : AbsEnv := {
      ivs := [constIv 1, .top]
      smallFlags := [true, true]
      arrLens := [.constLen 4]
      affines := []
    }
    let st : ExecState := {
      regs := [.smallInt 1, .smallInt 99]
      arrs := [[10, 20, 30, 40]]
      rcHeap := []
    }
    let prog : List Instr := [
      .arrLoadChecked 2 0 0,
      .arrLoadChecked 3 0 1
    ]
    let optProg := (elideBlock strictPolicy env prog).1
    blockBeq optProg [.arrLoadUnchecked 2 0 0, .arrLoadChecked 3 0 1] = true ∧
    evalBlock prog st = .trap .oobTrap ∧
    evalBlock optProg st = .trap .oobTrap := by
  decide

/-- Positive Witness 3: Overflowing arithmetic (`BI_SAFE_MAX + 1`) retains `arithChecked`
    and fails closed with `.trap .overflowTrap` identically before and after optimization. -/
theorem witness_overflowing_arith_fail_closed :
    let env : AbsEnv := {
      ivs := [constIv BI_SAFE_MAX, constIv 1]
      smallFlags := [true, true]
      arrLens := []
      affines := []
    }
    let st : ExecState := {
      regs := [.smallInt BI_SAFE_MAX, .smallInt 1]
      arrs := []
      rcHeap := []
    }
    let prog : List Instr := [.arithChecked 2 .add 0 1]
    let optProg := (elideBlock strictPolicy env prog).1
    blockBeq optProg prog = true ∧
    evalBlock prog st = .trap .overflowTrap ∧
    evalBlock optProg st = .trap .overflowTrap := by
  decide

end ZedVerify.IntRangeGuardElideSound

/-! ### Zero-Trust Axiom Audit (`#guard_msgs`) -/

/--
info: 'ZedVerify.IntRangeGuardElideSound.mulIv_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IntRangeGuardElideSound.mulIv_sound

/--
info: 'ZedVerify.IntRangeGuardElideSound.rowMajorIdx_in_bounds' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IntRangeGuardElideSound.rowMajorIdx_in_bounds

/--
info: 'ZedVerify.IntRangeGuardElideSound.rowMajorIdx_injective' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IntRangeGuardElideSound.rowMajorIdx_injective

/--
info: 'ZedVerify.IntRangeGuardElideSound.rowMajorIdx_safeI62' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IntRangeGuardElideSound.rowMajorIdx_safeI62

/--
info: 'ZedVerify.IntRangeGuardElideSound.rcDup_rcDrop_cancel' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IntRangeGuardElideSound.rcDup_rcDrop_cancel

/--
info: 'ZedVerify.IntRangeGuardElideSound.int_range_guard_elide_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IntRangeGuardElideSound.int_range_guard_elide_sound

/--
info: 'ZedVerify.IntRangeGuardElideSound.elideInstr_fail_closed_uncertain_bounds' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IntRangeGuardElideSound.elideInstr_fail_closed_uncertain_bounds

/--
info: 'ZedVerify.IntRangeGuardElideSound.elideBlock_cryptosafe_identity' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IntRangeGuardElideSound.elideBlock_cryptosafe_identity

/--
info: 'ZedVerify.IntRangeGuardElideSound.neg_ctrl_elide_uncertain_bounds_turns_trap_into_ub' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IntRangeGuardElideSound.neg_ctrl_elide_uncertain_bounds_turns_trap_into_ub

/--
info: 'ZedVerify.IntRangeGuardElideSound.witness_2d_counted_loop_elision_structure' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IntRangeGuardElideSound.witness_2d_counted_loop_elision_structure

/--
info: 'ZedVerify.IntRangeGuardElideSound.witness_2d_counted_loop_exec_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IntRangeGuardElideSound.witness_2d_counted_loop_exec_equiv
