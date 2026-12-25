/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Multi-Arm Guarded-PHI Inductive Range Refinement (`refine_guarded_phi`),
  Global Cross-Arm Non-Negativity (`used_nn`) & Upper-Bound (`used_hi`) Closure,
  Nested Select/Inner-PHI Backedge Flattening, and Guard-Elided Execution Soundness

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/GuardedPhiMultiArmInductSound.lean
  Mirrors:
    - `zed/selfhost/stage1_driver/ir_opt_arr_licm_ext.zed` (`refine_guarded_phi`,
      per-arm `used_nn` / `used_hi` provenance flags, global cross-arm closure check)
    - `zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed` (`refine_iv_up`,
      `refine_iv_down`, `guard_dominates_blk`, `match_step`)
    - `zed/selfhost/stage1_driver/ir_opt_int_range_guards.zed` (`collect_guards`,
      `query_guard`, `phi_is_nonneg_acc`, `nonneg_upd_ok`)
    - `zed/selfhost/stage1_driver/ir_opt_bigint_elim_facts.zed` (`BI_K[#safe]`,
      `BI_K[#len]`, `BI_K[#sc]`, `in_safe_i62`, `FullRange`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — SmallInt (`i62`) Carrier, Closed Interval Lattice & Branch-Guard Algebra
      - `BI_SAFE_MAX = 4611686018427387903` (`2^62 - 1`), `BI_SAFE_MIN`, `BI_LEN_MAX`,
        `BI_SC_MAX`, `WORD64_MOD = 2^64`
      - `inSafeI62`, `inSafeI62Bool`, `Interval` (`bot`, `top`, `bounded lo hi`)
      - Lattice order, join, meet, concretization `Interval.mem`, and algebraic laws
      - `ArmGuard` (`none`, `sLo`, `sHi`, `uBelow`, `band`), exact evaluation `holds` /
        `holdsBool`, and sound guard narrowing `narrowByArmGuard`

    Part 2 — Multi-Arm Backedge Update IR, Relational Semantics & Nested Arm Flattening
      - `BackedgeExpr` (`id`, `constIv`, `addRange`, `subRange`, `scaleAdd`, `divPos`,
        `shrLogical`, `subFromConst`, `clampLo`, `clampHi`)
      - Exact relational step semantics `BackedgeExpr.Step` and deterministic witness
        evaluator `BackedgeExpr.evalDet`
      - `BackedgeArm`, `EntryEdge`, `GuardedPhiLoop`
      - Nested `select` / inner-PHI `BackedgeTree` and `flattenBackedgeTree` with
        exact reachability equivalence (`flattenBackedgeTree_step_iff`)

    Part 3 — Multi-Arm Loop Execution Traces, Checked vs. Elided Semantics,
             Preservation & Progress
      - `EntryStep`, `BackedgeStep`, inductive `LoopTrace`
      - `LoopSafeI62`, `TrapKind`, `UbKind`, `ExecOutcome`
      - `evalCheckedAccess` vs. `evalElidedAccess` and step-by-step preservation/progress

    Part 4 — Per-Arm Abstract Analysis (`analyzeArm`), `used_nn` / `used_hi` Provenance,
             Global Closure Checkers & `refineGuardedPhi`
      - `ArmAnalysis` carrying `usedNn`, `usedHi`, `needsHiForNn`, `hiCapForNn`, and
        concrete bounds
      - `armPreservesLo`, `armPreservesHi`, `armPreservesBounds`
      - Global cross-arm closure verifier `checkGlobalClosure` and top-level
        `refineGuardedPhi`

    Part 5 — Per-Arm Soundness, Global Closure Theorems & Master Inductive Soundness
      - `armPreservesLo_sound`, `armPreservesHi_sound`, `armPreservesBounds_sound`
      - `analyzeArm_usedNn_forces_nonneg`, `analyzeArm_usedHi_forces_upper_closure`
      - Base case `refineGuardedPhi_entry_sound`, inductive step `refineGuardedPhi_step_preserves`
      - Master Theorem `refineGuardedPhi_sound : refineGuardedPhi L = some (lo, hi) → LoopSafeI62 L lo hi`
      - Global `used_nn` closure theorem, global `used_hi` closure theorem, `@cryptosafe`
        fail-closed theorem, and end-to-end guard-elision equivalence `elidedAccess_eq_checkedAccess`

    Part 6 — Buggy Unclosed Analyzers & 10 Constructive Negative-Control Counterexamples
      - Models of unclosed per-arm analyzers omitting global `used_nn`, global `used_hi`,
        all-entry checks, `inSafeI62` overflow checks, unguarded increment rejection,
        `shrLogical` non-negativity, and cross-coupled `subFromConst` upper-bound caps
      - 10 constructive counterexample theorems proving strict necessity of every guard
        and global side-condition, paired with sound `refineGuardedPhi` rejection

    Part 7 — Kernel-Checked Executable Positive Witnesses (`rfl` / `decide`) &
             Zero-Trust Axiom Audits (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/GuardedPhiMultiArmInductSound.lean
-/

namespace ZedVerify.GuardedPhiMultiArmInductSound

/-! ============================================================================
    Part 1: SmallInt (`i62`) Carrier, Closed Interval Lattice & Branch-Guard Algebra
    ============================================================================ -/

/-- Maximum positive SmallInt (`i62`) value: `2^62 - 1` (`BI_K[#safe]`). -/
def BI_SAFE_MAX : Int := 4611686018427387903

/-- Minimum negative SmallInt (`i62`) value: `-(2^62 - 1)`. -/
def BI_SAFE_MIN : Int := -BI_SAFE_MAX

/-- Maximum array/string length bound (`BI_K[#len] = 2^40`). -/
def BI_LEN_MAX : Int := 1099511627776

/-- Maximum trip/step constant cap (`BI_K[#sc] = 2^20`). -/
def BI_SC_MAX : Int := 1048576

/-- 64-bit unsigned modulus `2^64` for logical right-shift modeling on negative ints. -/
def WORD64_MOD : Int := 18446744073709551616

/-- Maximum shift amount for 64-bit integer shifts (`0 ≤ s ≤ 62`). -/
def MAX_SHIFT : Nat := 62

/-- Propositional SmallInt (`i62`) safety predicate mirroring `in_safe_i62(lo, hi)`. -/
def inSafeI62 (lo hi : Int) : Prop :=
  lo ≤ hi ∧ BI_SAFE_MIN ≤ lo ∧ hi ≤ BI_SAFE_MAX

/-- Executable Boolean SmallInt (`i62`) safety check mirroring `in_safe_i62(lo, hi)`. -/
def inSafeI62Bool (lo hi : Int) : Bool :=
  decide (lo ≤ hi) && decide (BI_SAFE_MIN ≤ lo) && decide (hi ≤ BI_SAFE_MAX)

theorem inSafeI62Bool_eq_true_iff (lo hi : Int) :
    inSafeI62Bool lo hi = true ↔ inSafeI62 lo hi := by
  unfold inSafeI62Bool inSafeI62
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem inSafeI62_of_subinterval {lo1 hi1 lo2 hi2 : Int}
    (hsafe : inSafeI62 lo2 hi2) (hle : lo1 ≤ hi1) (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) :
    inSafeI62 lo1 hi1 := by
  rcases hsafe with ⟨_, hmin, hmax⟩
  exact ⟨hle, Int.le_trans hmin hlo, Int.le_trans hhi hmax⟩

theorem inSafeI62_point {x lo hi : Int} (hsafe : inSafeI62 lo hi) (hxlo : lo ≤ x) (hxhi : x ≤ hi) :
    BI_SAFE_MIN ≤ x ∧ x ≤ BI_SAFE_MAX := by
  rcases hsafe with ⟨_, hmin, hmax⟩
  exact ⟨Int.le_trans hmin hxlo, Int.le_trans hxhi hmax⟩

theorem inSafeI62_nonneg_of_hi {hi : Int} (h0 : 0 ≤ hi) (hmax : hi ≤ BI_SAFE_MAX) :
    inSafeI62 0 hi := by
  refine ⟨h0, ?_, hmax⟩
  decide

/-- Closed signed integer interval domain for abstract interpretation. -/
inductive Interval where
  | bot : Interval
  | bounded (lo hi : Int) : Interval
  | top : Interval
  deriving DecidableEq, Repr

/-- Concretization of an `Interval` as a predicate on `Int`. -/
def Interval.mem : Interval → Int → Prop
  | .bot, _ => False
  | .bounded lo hi, x => lo ≤ x ∧ x ≤ hi
  | .top, _ => True

/-- Partial order on `Interval`. -/
def Interval.le : Interval → Interval → Prop
  | .bot, _ => True
  | _, .top => True
  | .bounded l1 h1, .bounded l2 h2 => (h1 < l1) ∨ (l2 ≤ l1 ∧ h1 ≤ h2)
  | .top, .bot => False
  | .top, .bounded _ _ => False
  | .bounded l1 h1, .bot => h1 < l1

/-- Lattice join (over-approximating CFG merge). -/
def Interval.join : Interval → Interval → Interval
  | .bot, b => b
  | a, .bot => a
  | .top, _ => .top
  | _, .top => .top
  | .bounded l1 h1, .bounded l2 h2 => .bounded (min l1 l2) (max h1 h2)

/-- Lattice meet (guard narrowing / intersection). -/
def Interval.meet : Interval → Interval → Interval
  | .bot, _ => .bot
  | _, .bot => .bot
  | .top, b => b
  | a, .top => a
  | .bounded l1 h1, .bounded l2 h2 =>
      let lo := max l1 l2
      let hi := min h1 h2
      if lo ≤ hi then .bounded lo hi else .bot

/-- Non-negativity predicate on an abstract interval. -/
def Interval.isNonneg : Interval → Bool
  | .bot => true
  | .bounded lo _ => decide (0 ≤ lo)
  | .top => false

theorem Interval.le_refl (a : Interval) : a.le a := by
  cases a with
  | bot => trivial
  | top => trivial
  | bounded lo hi => exact Or.inr ⟨Int.le_refl lo, Int.le_refl hi⟩

theorem Interval.le_sound {a b : Interval} {x : Int} (hle : a.le b) (hmem : a.mem x) :
    b.mem x := by
  cases a with
  | bot => exact False.elim hmem
  | top =>
    cases b with
    | top => trivial
    | bot => exact False.elim hle
    | bounded _ _ => exact False.elim hle
  | bounded l1 h1 =>
    cases b with
    | top => trivial
    | bot =>
      rcases hmem with ⟨hl, hh⟩
      simp only [Interval.le] at hle
      omega
    | bounded l2 h2 =>
      rcases hmem with ⟨hl, hh⟩
      rcases hle with hemp | ⟨hlo, hhi⟩
      · omega
      · exact ⟨Int.le_trans hlo hl, Int.le_trans hh hhi⟩

theorem Interval.mem_join_left {a b : Interval} {x : Int} (h : a.mem x) :
    (a.join b).mem x := by
  cases a with
  | bot => exact False.elim h
  | top =>
    cases b <;> trivial
  | bounded l1 h1 =>
    cases b with
    | bot => exact h
    | top => simp [Interval.join, Interval.mem]
    | bounded l2 h2 =>
      rcases h with ⟨hl, hh⟩
      exact ⟨Int.le_trans (Int.min_le_left l1 l2) hl, Int.le_trans hh (Int.le_max_left h1 h2)⟩

theorem Interval.mem_join_right {a b : Interval} {x : Int} (h : b.mem x) :
    (a.join b).mem x := by
  cases a with
  | bot => exact h
  | top =>
    cases b <;> simp [Interval.join, Interval.mem]
  | bounded l1 h1 =>
    cases b with
    | bot => exact False.elim h
    | top => trivial
    | bounded l2 h2 =>
      rcases h with ⟨hl, hh⟩
      exact ⟨Int.le_trans (Int.min_le_right l1 l2) hl, Int.le_trans hh (Int.le_max_right h1 h2)⟩

theorem Interval.mem_meet_iff (a b : Interval) (x : Int) :
    (a.meet b).mem x ↔ a.mem x ∧ b.mem x := by
  cases a with
  | bot => simp [Interval.meet, Interval.mem]
  | top =>
    cases b <;> simp [Interval.meet, Interval.mem]
  | bounded l1 h1 =>
    cases b with
    | bot => simp [Interval.meet, Interval.mem]
    | top => simp [Interval.meet, Interval.mem]
    | bounded l2 h2 =>
      simp only [Interval.meet]
      split
      · next hle =>
        simp only [Interval.mem]
        omega
      · next hgt =>
        simp only [Interval.mem, false_iff]
        rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩
        omega

theorem Interval.join_safeI62 {l1 h1 l2 h2 : Int}
    (hs1 : inSafeI62 l1 h1) (hs2 : inSafeI62 l2 h2) :
    inSafeI62 (min l1 l2) (max h1 h2) := by
  rcases hs1 with ⟨hle1, hmin1, hmax1⟩
  rcases hs2 with ⟨hle2, hmin2, hmax2⟩
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Branch guard dominating a backedge arm, mirroring `GK` (`#u_b`, `#s_lo`, `#s_hi`)
    and `&&`-chain domination (`guard_dominates_blk`). -/
inductive ArmGuard where
  | none : ArmGuard
  | sLo (bnd : Int) : ArmGuard
  | sHi (bnd : Int) : ArmGuard
  | uBelow (bnd : Int) : ArmGuard
  | band (lo hi : Int) : ArmGuard
  deriving DecidableEq, Repr

/-- Exact semantic predicate of an `ArmGuard` on the current phi value `x`. -/
def ArmGuard.holds : ArmGuard → Int → Prop
  | .none, _ => True
  | .sLo bnd, x => bnd ≤ x
  | .sHi bnd, x => x ≤ bnd
  | .uBelow bnd, x => 0 ≤ x ∧ x ≤ bnd
  | .band lo hi, x => lo ≤ x ∧ x ≤ hi

/-- Executable Boolean evaluator for `ArmGuard`. -/
def ArmGuard.holdsBool : ArmGuard → Int → Bool
  | .none, _ => true
  | .sLo bnd, x => decide (bnd ≤ x)
  | .sHi bnd, x => decide (x ≤ bnd)
  | .uBelow bnd, x => decide (0 ≤ x) && decide (x ≤ bnd)
  | .band lo hi, x => decide (lo ≤ x) && decide (x ≤ hi)

theorem ArmGuard.holdsBool_eq_true_iff (g : ArmGuard) (x : Int) :
    g.holdsBool x = true ↔ g.holds x := by
  cases g <;> simp [ArmGuard.holdsBool, ArmGuard.holds]

/-- Lower bound implied by `g`, if any. -/
def ArmGuard.impliedLo : ArmGuard → Option Int
  | .none => Option.none
  | .sLo bnd => some bnd
  | .sHi _ => Option.none
  | .uBelow _ => some 0
  | .band lo _ => some lo

/-- Upper bound implied by `g`, if any. -/
def ArmGuard.impliedHi : ArmGuard → Option Int
  | .none => Option.none
  | .sLo _ => Option.none
  | .sHi bnd => some bnd
  | .uBelow bnd => some bnd
  | .band _ hi => some hi

theorem ArmGuard.impliedLo_sound {g : ArmGuard} {b x : Int}
    (hlo : g.impliedLo = some b) (hhold : g.holds x) : b ≤ x := by
  cases g with
  | none => cases hlo
  | sLo bnd =>
    cases hlo
    exact hhold
  | sHi _ => cases hlo
  | uBelow _ =>
    cases hlo
    exact hhold.1
  | band lo _ =>
    cases hlo
    exact hhold.1

theorem ArmGuard.impliedHi_sound {g : ArmGuard} {b x : Int}
    (hhi : g.impliedHi = some b) (hhold : g.holds x) : x ≤ b := by
  cases g with
  | none => cases hhi
  | sLo _ => cases hhi
  | sHi bnd =>
    cases hhi
    exact hhold
  | uBelow bnd =>
    cases hhi
    exact hhold.2
  | band _ hi =>
    cases hhi
    exact hhold.2

/-- Narrows an abstract `Interval` by a dominating `ArmGuard`. -/
def narrowByArmGuard (iv : Interval) (g : ArmGuard) : Interval :=
  match iv, g with
  | .bot, _ => .bot
  | iv, .none => iv
  | .top, .uBelow bnd => if 0 ≤ bnd then .bounded 0 bnd else .bot
  | .top, .band lo hi => if lo ≤ hi then .bounded lo hi else .bot
  | .top, .sLo _ => .top
  | .top, .sHi _ => .top
  | .bounded lo hi, .sLo bnd =>
      let nlo := max lo bnd
      if nlo ≤ hi then .bounded nlo hi else .bot
  | .bounded lo hi, .sHi bnd =>
      let nhi := min hi bnd
      if lo ≤ nhi then .bounded lo nhi else .bot
  | .bounded lo hi, .uBelow bnd =>
      let nlo := max lo 0
      let nhi := min hi bnd
      if nlo ≤ nhi then .bounded nlo nhi else .bot
  | .bounded lo hi, .band glo ghi =>
      let nlo := max lo glo
      let nhi := min hi ghi
      if nlo ≤ nhi then .bounded nlo nhi else .bot

theorem narrowByArmGuard_sound {iv : Interval} {g : ArmGuard} {x : Int}
    (hmem : iv.mem x) (hhold : g.holds x) :
    (narrowByArmGuard iv g).mem x := by
  cases iv with
  | bot => exact False.elim hmem
  | top =>
    cases g with
    | none => trivial
    | sLo _ => trivial
    | sHi _ => trivial
    | uBelow bnd =>
      simp only [narrowByArmGuard]
      rcases hhold with ⟨h0, hb⟩
      have h0b : 0 ≤ bnd := Int.le_trans h0 hb
      simp only [h0b, ↓reduceIte]
      exact ⟨h0, hb⟩
    | band lo hi =>
      simp only [narrowByArmGuard]
      rcases hhold with ⟨hl, hh⟩
      have hlh : lo ≤ hi := Int.le_trans hl hh
      simp only [hlh, ↓reduceIte]
      exact ⟨hl, hh⟩
  | bounded lo hi =>
    rcases hmem with ⟨hxlo, hxhi⟩
    cases g with
    | none => exact ⟨hxlo, hxhi⟩
    | sLo bnd =>
      simp only [narrowByArmGuard]
      have hcond : max lo bnd ≤ hi := by simp [ArmGuard.holds] at hhold; omega
      simp only [hcond, ↓reduceIte]
      simp only [Interval.mem]
      simp [ArmGuard.holds] at hhold
      omega
    | sHi bnd =>
      simp only [narrowByArmGuard]
      have hcond : lo ≤ min hi bnd := by simp [ArmGuard.holds] at hhold; omega
      simp only [hcond, ↓reduceIte]
      simp only [Interval.mem]
      simp [ArmGuard.holds] at hhold
      omega
    | uBelow bnd =>
      simp only [narrowByArmGuard]
      rcases hhold with ⟨h0, hb⟩
      have hcond : max lo 0 ≤ min hi bnd := by omega
      simp only [hcond, ↓reduceIte]
      simp only [Interval.mem]
      omega
    | band glo ghi =>
      simp only [narrowByArmGuard]
      rcases hhold with ⟨hl, hh⟩
      have hcond : max lo glo ≤ min hi ghi := by omega
      simp only [hcond, ↓reduceIte]
      simp only [Interval.mem]
      omega

/-! ============================================================================
    Part 2: Multi-Arm Backedge Update IR, Relational Semantics & Nested Flattening
    ============================================================================ -/

/-- Power of two as a positive `Int` (`2^s`). -/
def pow2Int (s : Nat) : Int := Int.ofNat (2 ^ s)

theorem pow2Int_pos (s : Nat) : 1 ≤ pow2Int s := by
  unfold pow2Int
  have h : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
  exact Int.ofNat_le.mpr h

theorem pow2Int_zero : pow2Int 0 = 1 := rfl

/-- Logical 64-bit right shift semantics on signed integers:
    - For `0 ≤ x`, returns `x / 2^s` (non-negative and `≤ x`).
    - For `x < 0` and `s > 0`, models two's-complement unsigned reinterpretation
      `(x + 2^64) / 2^s` (or `x` when `s = 0`), capturing why `shr` on a negative
      integer produces a huge positive value exceeding `BI_SAFE_MAX`! -/
def logicalShr64 (x : Int) (s : Nat) : Int :=
  if s = 0 then x
  else if 0 ≤ x then x / pow2Int s
  else (x + WORD64_MOD) / pow2Int s

theorem ediv_nonneg_bounds {x d : Int} (hx : 0 ≤ x) (hd : 1 ≤ d) :
    0 ≤ x / d ∧ x / d ≤ x := by
  have hq0 : 0 ≤ x / d := Int.ediv_nonneg hx (by omega)
  have hrem : 0 ≤ x % d := Int.emod_nonneg x (by omega)
  have hdiv : d * (x / d) + x % d = x := Int.mul_ediv_add_emod x d
  have hmul : (x / d) * 1 ≤ (x / d) * d := Int.mul_le_mul_of_nonneg_left hd hq0
  rw [Int.mul_one, Int.mul_comm] at hmul
  exact ⟨hq0, by omega⟩

theorem logicalShr64_nonneg {x : Int} {s : Nat} (hx : 0 ≤ x) :
    0 ≤ logicalShr64 x s := by
  unfold logicalShr64
  by_cases hs : s = 0
  · simp [hs, hx]
  · simp only [hs, ↓reduceIte, hx]
    exact (ediv_nonneg_bounds hx (pow2Int_pos s)).1

theorem logicalShr64_le_self {x : Int} {s : Nat} (hx : 0 ≤ x) :
    logicalShr64 x s ≤ x := by
  unfold logicalShr64
  by_cases hs : s = 0
  · simp [hs]
  · simp only [hs, ↓reduceIte, hx]
    exact (ediv_nonneg_bounds hx (pow2Int_pos s)).2

/-- Backedge update expression shapes recognized by `refine_guarded_phi`.
    Operands with known static ranges are represented by their closed interval `[lo, hi]`,
    allowing exact relational modeling of all runtime operand values in that range. -/
inductive BackedgeExpr where
  /-- Pass-through: `φ' = φ`. -/
  | id : BackedgeExpr
  /-- Reset to a known-range operand: `φ' ∈ [lo, hi]`. -/
  | constIv (lo hi : Int) : BackedgeExpr
  /-- Additive step: `φ' = φ + d` with `d ∈ [dLo, dHi]`. -/
  | addRange (dLo dHi : Int) : BackedgeExpr
  /-- Subtractive step: `φ' = φ - d` with `d ∈ [dLo, dHi]`. -/
  | subRange (dLo dHi : Int) : BackedgeExpr
  /-- Affine update: `φ' = k * φ + b` with `k ∈ [kLo, kHi]`, `b ∈ [bLo, bHi]`. -/
  | scaleAdd (kLo kHi bLo bHi : Int) : BackedgeExpr
  /-- Division by positive divisor: `φ' = φ / d` with `d ∈ [dLo, dHi]`, `dLo ≥ 1`. -/
  | divPos (dLo dHi : Int) : BackedgeExpr
  /-- Logical right shift: `φ' = logicalShr64 φ s` with `s ∈ [sLo, sHi]`. -/
  | shrLogical (sLo sHi : Nat) : BackedgeExpr
  /-- Reflection / subtraction from bounded constant: `φ' = c - φ` with `c ∈ [cLo, cHi]`. -/
  | subFromConst (cLo cHi : Int) : BackedgeExpr
  /-- Lower clamp: `φ' = max φ c`. -/
  | clampLo (c : Int) : BackedgeExpr
  /-- Upper clamp: `φ' = min φ c`. -/
  | clampHi (c : Int) : BackedgeExpr
  deriving DecidableEq, Repr

/-- Exact relational operational semantics `BackedgeExpr.Step e x x'`:
    `x'` is a valid runtime next-iteration value produced by `e` from current phi value `x`. -/
inductive BackedgeExpr.Step : BackedgeExpr → Int → Int → Prop where
  | id (x : Int) :
      BackedgeExpr.Step .id x x
  | constIv {lo hi c : Int} (x : Int) (hlo : lo ≤ c) (hhi : c ≤ hi) :
      BackedgeExpr.Step (.constIv lo hi) x c
  | addRange {dLo dHi d : Int} (x : Int) (hlo : dLo ≤ d) (hhi : d ≤ dHi) :
      BackedgeExpr.Step (.addRange dLo dHi) x (x + d)
  | subRange {dLo dHi d : Int} (x : Int) (hlo : dLo ≤ d) (hhi : d ≤ dHi) :
      BackedgeExpr.Step (.subRange dLo dHi) x (x - d)
  | scaleAdd {kLo kHi bLo bHi k b : Int} (x : Int)
      (hklo : kLo ≤ k) (hkhi : k ≤ kHi) (hblo : bLo ≤ b) (hbhi : b ≤ bHi) :
      BackedgeExpr.Step (.scaleAdd kLo kHi bLo bHi) x (k * x + b)
  | divPos {dLo dHi d : Int} (x : Int) (hpos : 1 ≤ d) (hlo : dLo ≤ d) (hhi : d ≤ dHi) :
      BackedgeExpr.Step (.divPos dLo dHi) x (x / d)
  | shrLogical {sLo sHi s : Nat} (x : Int) (hlo : sLo ≤ s) (hhi : s ≤ sHi) :
      BackedgeExpr.Step (.shrLogical sLo sHi) x (logicalShr64 x s)
  | subFromConst {cLo cHi c : Int} (x : Int) (hlo : cLo ≤ c) (hhi : c ≤ cHi) :
      BackedgeExpr.Step (.subFromConst cLo cHi) x (c - x)
  | clampLo (c x : Int) :
      BackedgeExpr.Step (.clampLo c) x (max x c)
  | clampHi (c x : Int) :
      BackedgeExpr.Step (.clampHi c) x (min x c)

/-- Deterministic witness evaluator picking the lower-endpoint operand (for executable tests). -/
def BackedgeExpr.evalDet : BackedgeExpr → Int → Int
  | .id, x => x
  | .constIv lo _, _ => lo
  | .addRange dLo _, x => x + dLo
  | .subRange dLo _, x => x - dLo
  | .scaleAdd kLo _ bLo _, x => kLo * x + bLo
  | .divPos dLo _, x => x / dLo
  | .shrLogical sLo _, x => logicalShr64 x sLo
  | .subFromConst cLo _, x => cLo - x
  | .clampLo c, x => max x c
  | .clampHi c, x => min x c

/-- Well-formedness of operand intervals inside a `BackedgeExpr`. -/
def BackedgeExpr.wf : BackedgeExpr → Bool
  | .id => true
  | .constIv lo hi => decide (lo ≤ hi)
  | .addRange dLo dHi => decide (dLo ≤ dHi)
  | .subRange dLo dHi => decide (dLo ≤ dHi)
  | .scaleAdd kLo kHi bLo bHi => decide (kLo ≤ kHi) && decide (bLo ≤ bHi)
  | .divPos dLo dHi => decide (1 ≤ dLo) && decide (dLo ≤ dHi)
  | .shrLogical sLo sHi => decide (sLo ≤ sHi) && decide (sHi ≤ MAX_SHIFT)
  | .subFromConst cLo cHi => decide (cLo ≤ cHi)
  | .clampLo _ => true
  | .clampHi _ => true

theorem BackedgeExpr.evalDet_step {e : BackedgeExpr} (hwf : e.wf = true) (x : Int) :
    e.Step x (e.evalDet x) := by
  cases e with
  | id => exact Step.id x
  | constIv lo hi =>
    simp only [wf, decide_eq_true_eq] at hwf
    exact Step.constIv x (Int.le_refl lo) hwf
  | addRange dLo dHi =>
    simp only [wf, decide_eq_true_eq] at hwf
    exact Step.addRange x (Int.le_refl dLo) hwf
  | subRange dLo dHi =>
    simp only [wf, decide_eq_true_eq] at hwf
    exact Step.subRange x (Int.le_refl dLo) hwf
  | scaleAdd kLo kHi bLo bHi =>
    simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact Step.scaleAdd x (Int.le_refl kLo) hwf.1 (Int.le_refl bLo) hwf.2
  | divPos dLo dHi =>
    simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact Step.divPos x hwf.1 (Int.le_refl dLo) hwf.2
  | shrLogical sLo sHi =>
    simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact Step.shrLogical x (Nat.le_refl sLo) hwf.1
  | subFromConst cLo cHi =>
    simp only [wf, decide_eq_true_eq] at hwf
    exact Step.subFromConst x (Int.le_refl cLo) hwf
  | clampLo c => exact Step.clampLo c x
  | clampHi c => exact Step.clampHi c x

/-- A single loop backedge arm carrying its dominating path guard and update expression. -/
structure BackedgeArm where
  armId : Nat
  guard : ArmGuard
  expr  : BackedgeExpr
  deriving DecidableEq, Repr

/-- An incoming loop-entry edge from outside the loop into header `hb`. -/
structure EntryEdge where
  entryId : Nat
  known   : Bool
  lo      : Int
  hi      : Int
  deriving DecidableEq, Repr

/-- Complete multi-arm guarded-PHI loop descriptor for `refine_guarded_phi`. -/
structure GuardedPhiLoop where
  headerId   : Nat
  entries    : List EntryEdge
  arms       : List BackedgeArm
  cryptosafe : Bool
  deriving DecidableEq, Repr

/-- Nested backedge value tree modeling `IR[#select]` and inner `IR[#block_param]`
    merges feeding a loop header backedge (as in `phi_is_nonneg_acc` and `refine_guarded_phi`). -/
inductive BackedgeTree where
  | leaf (arm : BackedgeArm) : BackedgeTree
  | selectNode (thenBranch elseBranch : BackedgeTree) : BackedgeTree
  | innerPhi (branches : List BackedgeTree) : BackedgeTree
  deriving Repr

/-- Flattens a nested `BackedgeTree` into a flat list of `BackedgeArm`s. -/
def flattenBackedgeTree : BackedgeTree → List BackedgeArm
  | .leaf a => [a]
  | .selectNode t e => flattenBackedgeTree t ++ flattenBackedgeTree e
  | .innerPhi bs => flattenBackedgeTreeList bs
where
  flattenBackedgeTreeList : List BackedgeTree → List BackedgeArm
    | [] => []
    | b :: bs => flattenBackedgeTree b ++ flattenBackedgeTreeList bs

/-- Exact operational step semantics on a nested `BackedgeTree`. -/
inductive BackedgeTree.Step : BackedgeTree → Int → Int → Prop where
  | leaf {a : BackedgeArm} {x x' : Int}
      (hg : a.guard.holds x) (hs : a.expr.Step x x') :
      BackedgeTree.Step (.leaf a) x x'
  | selectThen {t e : BackedgeTree} {x x' : Int}
      (hs : BackedgeTree.Step t x x') :
      BackedgeTree.Step (.selectNode t e) x x'
  | selectElse {t e : BackedgeTree} {x x' : Int}
      (hs : BackedgeTree.Step e x x') :
      BackedgeTree.Step (.selectNode t e) x x'
  | innerPhi {bs : List BackedgeTree} {b : BackedgeTree} {x x' : Int}
      (hmem : b ∈ bs) (hs : BackedgeTree.Step b x x') :
      BackedgeTree.Step (.innerPhi bs) x x'

private theorem mem_flattenBackedgeTreeList_iff (bs : List BackedgeTree) (a : BackedgeArm) :
    a ∈ flattenBackedgeTree.flattenBackedgeTreeList bs ↔
      ∃ b ∈ bs, a ∈ flattenBackedgeTree b := by
  induction bs with
  | nil => simp [flattenBackedgeTree.flattenBackedgeTreeList]
  | cons b bs ih =>
    simp only [flattenBackedgeTree.flattenBackedgeTreeList, List.mem_append, List.mem_cons]
    constructor
    · intro h
      rcases h with hb | hbs
      · exact ⟨b, Or.inl rfl, hb⟩
      · rcases ih.mp hbs with ⟨b', hb', ha⟩
        exact ⟨b', Or.inr hb', ha⟩
    · intro ⟨b', hb', ha⟩
      rcases hb' with rfl | hbs
      · exact Or.inl ha
      · exact Or.inr (ih.mpr ⟨b', hbs, ha⟩)

/-- Flattening a nested `select` / inner-PHI backedge tree preserves exact reachability. -/
theorem flattenBackedgeTree_step_iff (t : BackedgeTree) (x x' : Int) :
    BackedgeTree.Step t x x' ↔
      ∃ a ∈ flattenBackedgeTree t, a.guard.holds x ∧ a.expr.Step x x' := by
  constructor
  · intro hstep
    induction hstep with
    | leaf hg hs =>
      exact ⟨_, List.mem_singleton_self _, hg, hs⟩
    | selectThen _ ih =>
      rcases ih with ⟨a, ha, hg, hs⟩
      exact ⟨a, List.mem_append_left _ ha, hg, hs⟩
    | selectElse _ ih =>
      rcases ih with ⟨a, ha, hg, hs⟩
      exact ⟨a, List.mem_append_right _ ha, hg, hs⟩
    | innerPhi hmem _ ih =>
      rcases ih with ⟨a, ha, hg, hs⟩
      refine ⟨a, ?_, hg, hs⟩
      rw [flattenBackedgeTree, mem_flattenBackedgeTreeList_iff]
      exact ⟨_, hmem, ha⟩
  · intro ⟨a, ha, hg, hs⟩
    exact of_mem t a ha hg hs
where
  of_mem : ∀ (t : BackedgeTree) (a : BackedgeArm),
      a ∈ flattenBackedgeTree t → a.guard.holds x → a.expr.Step x x' →
      BackedgeTree.Step t x x'
    | .leaf a0, a, ha, hg, hs => by
        simp only [flattenBackedgeTree, List.mem_singleton] at ha
        subst ha
        exact BackedgeTree.Step.leaf hg hs
    | .selectNode t1 t2, a, ha, hg, hs => by
        simp only [flattenBackedgeTree, List.mem_append] at ha
        rcases ha with h1 | h2
        · exact BackedgeTree.Step.selectThen (of_mem t1 a h1 hg hs)
        · exact BackedgeTree.Step.selectElse (of_mem t2 a h2 hg hs)
    | .innerPhi bs, a, ha, hg, hs => by
        simp only [flattenBackedgeTree] at ha
        exact of_list bs a ha hg hs
  of_list : ∀ (bs : List BackedgeTree) (a : BackedgeArm),
      a ∈ flattenBackedgeTree.flattenBackedgeTreeList bs → a.guard.holds x → a.expr.Step x x' →
      BackedgeTree.Step (.innerPhi bs) x x'
    | [], _, ha, _, _ => by simp [flattenBackedgeTree.flattenBackedgeTreeList] at ha
    | b :: bs, a, ha, hg, hs => by
        simp only [flattenBackedgeTree.flattenBackedgeTreeList, List.mem_append] at ha
        rcases ha with hb | hbs
        · exact BackedgeTree.Step.innerPhi (List.mem_cons_self) (of_mem b a hb hg hs)
        · have hsub := of_list bs a hbs hg hs
          cases hsub with
          | innerPhi hmem hstep =>
            exact BackedgeTree.Step.innerPhi (List.mem_cons_of_mem b hmem) hstep

/-! ============================================================================
    Part 3: Multi-Arm Loop Execution Traces, Checked vs. Elided Semantics,
            Preservation & Progress
    ============================================================================ -/

/-- Entry-edge operational semantics: if an entry edge is statically known (`e.known = true`),
    its runtime value `v0` lies in `[e.lo, e.hi]`; if unknown (`e.known = false`), any `v0 : Int`
    may enter the loop header. -/
def EntryStep (L : GuardedPhiLoop) (v0 : Int) : Prop :=
  ∃ e ∈ L.entries, e.known = true → e.lo ≤ v0 ∧ v0 ≤ e.hi

/-- Single backedge transition from current header value `x` to next header value `x'`. -/
def BackedgeStep (L : GuardedPhiLoop) (x x' : Int) : Prop :=
  ∃ a ∈ L.arms, a.guard.holds x ∧ a.expr.Step x x'

/-- Inductive multi-step loop execution trace: `LoopTrace L n x` holds iff the loop header
    PHI `φ` can take value `x` at iteration `n`. -/
inductive LoopTrace (L : GuardedPhiLoop) : Nat → Int → Prop where
  | init {v0 : Int} (he : EntryStep L v0) :
      LoopTrace L 0 v0
  | step {n : Nat} {x x' : Int}
      (ht : LoopTrace L n x) (hb : BackedgeStep L x x') :
      LoopTrace L (n + 1) x'

/-- Global inductive SmallInt (`i62`) range soundness invariant for a multi-arm loop. -/
def LoopSafeI62 (L : GuardedPhiLoop) (lo hi : Int) : Prop :=
  inSafeI62 lo hi ∧ ∀ (n : Nat) (x : Int), LoopTrace L n x → lo ≤ x ∧ x ≤ hi

/-- Runtime trap categories for fail-closed checked execution. -/
inductive TrapKind where
  | outOfBounds : TrapKind
  | intOverflow : TrapKind
  deriving DecidableEq, Repr

/-- Undefined behavior categories if an unsound elision removes a necessary guard. -/
inductive UbKind where
  | oobMemoryRead : UbKind
  | smallIntCorrupt : UbKind
  deriving DecidableEq, Repr

/-- Runtime execution outcome for a checked or guard-elided operation. -/
inductive ExecOutcome (α : Type) where
  | ok (val : α) : ExecOutcome α
  | trap (k : TrapKind) : ExecOutcome α
  | ub (k : UbKind) : ExecOutcome α
  deriving DecidableEq, Repr

/-- Checked array read at index `idx` on an array `arr` of length `arr.length`,
    verifying both SmallInt (`i62`) safety and `0 ≤ idx < arr.length`. -/
def evalCheckedAccess (arr : List Int) (idx : Int) : ExecOutcome Int :=
  if BI_SAFE_MIN ≤ idx ∧ idx ≤ BI_SAFE_MAX then
    if 0 ≤ idx ∧ idx < Int.ofNat arr.length then
      match arr[idx.toNat]? with
      | some v => .ok v
      | none => .trap .outOfBounds
    else
      .trap .outOfBounds
  else
    .trap .intOverflow

/-- Guard-elided array read: omits runtime overflow and bounds checks, returning `.ub`
    if the runtime index violates SmallInt or array-length invariants. -/
def evalElidedAccess (arr : List Int) (idx : Int) : ExecOutcome Int :=
  if BI_SAFE_MIN ≤ idx ∧ idx ≤ BI_SAFE_MAX then
    if 0 ≤ idx ∧ idx < Int.ofNat arr.length then
      match arr[idx.toNat]? with
      | some v => .ok v
      | none => .ub .oobMemoryRead
    else
      .ub .oobMemoryRead
  else
    .ub .smallIntCorrupt

/-- Progress & semantic equivalence for a single array access when `idx` is certified
    within `[lo, hi]` with `inSafeI62 lo hi`, `0 ≤ lo`, and `hi < arr.length`. -/
theorem evalElidedAccess_eq_checked_and_progress
    (arr : List Int) {lo hi idx : Int}
    (hsafe : inSafeI62 lo hi)
    (h0 : 0 ≤ lo) (hlen : hi < Int.ofNat arr.length)
    (hlo : lo ≤ idx) (hhi : idx ≤ hi) :
    evalElidedAccess arr idx = evalCheckedAccess arr idx ∧
      ∃ v, evalElidedAccess arr idx = .ok v := by
  have hpt : BI_SAFE_MIN ≤ idx ∧ idx ≤ BI_SAFE_MAX := inSafeI62_point hsafe hlo hhi
  have hidx0 : 0 ≤ idx := Int.le_trans h0 hlo
  have hidxlt : idx < Int.ofNat arr.length := Int.lt_of_le_of_lt hhi hlen
  have hnat : idx.toNat < arr.length := by
    have h1 : Int.ofNat idx.toNat = idx := Int.toNat_of_nonneg hidx0
    have h2 : Int.ofNat idx.toNat < Int.ofNat arr.length := by rw [h1]; exact hidxlt
    exact Int.ofNat_lt.mp h2
  have hlt : idx < (arr.length : Int) := hidxlt
  unfold evalElidedAccess evalCheckedAccess
  simp [hpt, hidx0, hlt, hnat]

/-- Preservation theorem: any invariant `P : Int → Prop` that holds on all entries and is
    preserved by all backedge arms holds on every reachable `LoopTrace L n x`. -/
theorem loopTrace_induction (L : GuardedPhiLoop) (P : Int → Prop)
    (hinit : ∀ v0, EntryStep L v0 → P v0)
    (hstep : ∀ x x', P x → BackedgeStep L x x' → P x') :
    ∀ n x, LoopTrace L n x → P x := by
  intro n x ht
  induction ht with
  | init he => exact hinit _ he
  | step _ hb ih => exact hstep _ _ ih hb

/-! ============================================================================
    Part 4: Per-Arm Abstract Analysis (`analyzeArm`), `used_nn` / `used_hi`
            Provenance Flags, Global Closure Checkers & `refineGuardedPhi`
    ============================================================================ -/

/-- Per-arm analysis summary mirroring `refine_guarded_phi` in `ir_opt_arr_licm_ext.zed`.
    Records whether the arm succeeded, whether it assumed `φ ≥ 0` (`usedNn`) or
    `φ ≤ H` (`usedHi`), any concrete lower/upper bounds it contributes to the global
    candidate interval, and any upper-bound cap required to keep the arm non-negative. -/
structure ArmAnalysis where
  ok            : Bool
  usedNn        : Bool
  usedHi        : Bool
  hasConcreteLo : Bool
  concreteLo    : Int
  hasConcreteHi : Bool
  concreteHi    : Int
  needsHiForNn  : Bool
  hiCapForNn    : Int
  deriving DecidableEq, Repr

/-- Fail-closed rejected `ArmAnalysis`. -/
def ArmAnalysis.fail : ArmAnalysis :=
  { ok := false
    usedNn := false
    usedHi := false
    hasConcreteLo := false
    concreteLo := 0
    hasConcreteHi := false
    concreteHi := 0
    needsHiForNn := false
    hiCapForNn := 0 }

/-- Per-arm static analysis of a single loop backedge arm `a`.
    Computes local concrete bounds and records `usedNn` / `usedHi` inductive provenance
    flags that MUST later be closed globally across ALL entries and backedge arms. -/
def analyzeArm (a : BackedgeArm) : ArmAnalysis :=
  if !a.expr.wf then
    ArmAnalysis.fail
  else
    let glo := a.guard.impliedLo
    let ghi := a.guard.impliedHi
    match a.expr with
    | .id =>
      { ok := true
        usedNn := false
        usedHi := ghi.isNone
        hasConcreteLo := glo.isSome
        concreteLo := glo.getD 0
        hasConcreteHi := ghi.isSome
        concreteHi := ghi.getD 0
        needsHiForNn := false
        hiCapForNn := 0 }
    | .constIv lo hi =>
      { ok := true
        usedNn := false
        usedHi := false
        hasConcreteLo := true
        concreteLo := lo
        hasConcreteHi := true
        concreteHi := hi
        needsHiForNn := false
        hiCapForNn := 0 }
    | .addRange dLo dHi =>
      let loOk := decide (0 ≤ dLo) || glo.isSome
      let hiOk := decide (dHi ≤ 0) || ghi.isSome
      if !loOk || !hiOk then
        ArmAnalysis.fail
      else
        let (hasLo, cLo) :=
          if 0 ≤ dLo then (false, 0)
          else (true, glo.getD 0 + dLo)
        let (hasHi, cHi, uHi) :=
          if dHi ≤ 0 then (false, 0, true)
          else (true, ghi.getD 0 + dHi, false)
        { ok := true
          usedNn := false
          usedHi := uHi
          hasConcreteLo := hasLo
          concreteLo := cLo
          hasConcreteHi := hasHi
          concreteHi := cHi
          needsHiForNn := false
          hiCapForNn := 0 }
    | .subRange dLo dHi =>
      let loOk := decide (dHi ≤ 0) || glo.isSome
      let hiOk := decide (0 ≤ dLo) || ghi.isSome
      if !loOk || !hiOk then
        ArmAnalysis.fail
      else
        let (hasLo, cLo) :=
          if dHi ≤ 0 then (false, 0)
          else (true, glo.getD 0 - dHi)
        let (hasHi, cHi, uHi) :=
          if 0 ≤ dLo then (false, 0, true)
          else (true, ghi.getD 0 - dLo, false)
        { ok := true
          usedNn := false
          usedHi := uHi
          hasConcreteLo := hasLo
          concreteLo := cLo
          hasConcreteHi := hasHi
          concreteHi := cHi
          needsHiForNn := false
          hiCapForNn := 0 }
    | .scaleAdd kLo kHi bLo bHi =>
      if !(decide (0 ≤ kLo) && decide (0 ≤ bLo)) then
        ArmAnalysis.fail
      else if kHi == 0 then
        { ok := true
          usedNn := true
          usedHi := false
          hasConcreteLo := true
          concreteLo := bLo
          hasConcreteHi := true
          concreteHi := bHi
          needsHiForNn := false
          hiCapForNn := 0 }
      else if kHi == 1 && bHi ≤ 0 then
        { ok := true
          usedNn := true
          usedHi := true
          hasConcreteLo := true
          concreteLo := 0
          hasConcreteHi := false
          concreteHi := 0
          needsHiForNn := false
          hiCapForNn := 0 }
      else
        match ghi with
        | some bnd =>
          if 0 ≤ bnd then
            { ok := true
              usedNn := true
              usedHi := false
              hasConcreteLo := true
              concreteLo := bLo
              hasConcreteHi := true
              concreteHi := kHi * bnd + bHi
              needsHiForNn := false
              hiCapForNn := 0 }
          else
            ArmAnalysis.fail
        | none => ArmAnalysis.fail
    | .divPos _ _ =>
      match ghi with
      | some bnd =>
        if 0 ≤ bnd then
          { ok := true
            usedNn := true
            usedHi := false
            hasConcreteLo := true
            concreteLo := 0
            hasConcreteHi := true
            concreteHi := bnd
            needsHiForNn := false
            hiCapForNn := 0 }
        else
          ArmAnalysis.fail
      | none =>
        { ok := true
          usedNn := true
          usedHi := true
          hasConcreteLo := true
          concreteLo := 0
          hasConcreteHi := false
          concreteHi := 0
          needsHiForNn := false
          hiCapForNn := 0 }
    | .shrLogical _ _ =>
      match ghi with
      | some bnd =>
        if 0 ≤ bnd then
          { ok := true
            usedNn := true
            usedHi := false
            hasConcreteLo := true
            concreteLo := 0
            hasConcreteHi := true
            concreteHi := bnd
            needsHiForNn := false
            hiCapForNn := 0 }
        else
          ArmAnalysis.fail
      | none =>
        { ok := true
          usedNn := true
          usedHi := true
          hasConcreteLo := true
          concreteLo := 0
          hasConcreteHi := false
          concreteHi := 0
          needsHiForNn := false
          hiCapForNn := 0 }
    | .subFromConst cLo cHi =>
      { ok := true
        usedNn := true
        usedHi := true
        hasConcreteLo := true
        concreteLo := 0
        hasConcreteHi := true
        concreteHi := cHi
        needsHiForNn := true
        hiCapForNn := cLo }
    | .clampLo c =>
      { ok := true
        usedNn := false
        usedHi := ghi.isNone
        hasConcreteLo := false
        concreteLo := c
        hasConcreteHi := true
        concreteHi := match ghi with | some bnd => max bnd c | none => c
        needsHiForNn := false
        hiCapForNn := 0 }
    | .clampHi c =>
      { ok := true
        usedNn := false
        usedHi := false
        hasConcreteLo := true
        concreteLo := c
        hasConcreteHi := true
        concreteHi := c
        needsHiForNn := false
        hiCapForNn := 0 }

/-- Effective lower bound of `x` on backedge arm `a` given global inductive invariant `[L, H]`. -/
def armEffLo (a : BackedgeArm) (L : Int) : Int :=
  match a.guard.impliedLo with
  | some g => max L g
  | none => L

/-- Effective upper bound of `x` on backedge arm `a` given global inductive invariant `[L, H]`. -/
def armEffHi (a : BackedgeArm) (H : Int) : Int :=
  match a.guard.impliedHi with
  | some g => min H g
  | none => H

theorem armEffLo_le_x {a : BackedgeArm} {L x : Int} (hLx : L ≤ x) (hg : a.guard.holds x) :
    armEffLo a L ≤ x := by
  unfold armEffLo
  cases h : a.guard.impliedLo with
  | none => exact hLx
  | some g =>
    have hgx : g ≤ x := ArmGuard.impliedLo_sound h hg
    exact Int.max_le.mpr ⟨hLx, hgx⟩

theorem x_le_armEffHi {a : BackedgeArm} {H x : Int} (hxH : x ≤ H) (hg : a.guard.holds x) :
    x ≤ armEffHi a H := by
  unfold armEffHi
  cases h : a.guard.impliedHi with
  | none => exact hxH
  | some g =>
    have hxg : x ≤ g := ArmGuard.impliedHi_sound h hg
    exact Int.le_min.mpr ⟨hxH, hxg⟩

theorem L_le_armEffLo (a : BackedgeArm) (L : Int) : L ≤ armEffLo a L := by
  unfold armEffLo
  cases a.guard.impliedLo with
  | none => exact Int.le_refl L
  | some g => exact Int.le_max_left L g

theorem armEffHi_le_H (a : BackedgeArm) (H : Int) : armEffHi a H ≤ H := by
  unfold armEffHi
  cases a.guard.impliedHi with
  | none => exact Int.le_refl H
  | some g => exact Int.min_le_left H g

/-- Executable checker verifying that backedge arm `a` preserves global lower bound `L`
    under inductive hypothesis `L ≤ x ≤ H` and dominating guard `a.guard.holds x`. -/
def armPreservesLo (a : BackedgeArm) (L H : Int) : Bool :=
  let eLo := armEffLo a L
  let eHi := armEffHi a H
  if eHi < eLo then
    true
  else
    match a.expr with
    | .id => decide (L ≤ eLo)
    | .constIv lo hi => decide (lo ≤ hi) && decide (L ≤ lo)
    | .addRange dLo dHi => decide (dLo ≤ dHi) && decide (L ≤ eLo + dLo)
    | .subRange dLo dHi => decide (dLo ≤ dHi) && decide (L ≤ eLo - dHi)
    | .scaleAdd kLo kHi bLo bHi =>
        decide (kLo ≤ kHi) && decide (bLo ≤ bHi) &&
        decide (0 ≤ kLo) && decide (0 ≤ eLo) && decide (L ≤ kLo * eLo + bLo)
    | .divPos dLo dHi =>
        decide (1 ≤ dLo) && decide (dLo ≤ dHi) && decide (0 ≤ eLo) && decide (L ≤ 0)
    | .shrLogical sLo sHi =>
        decide (sLo ≤ sHi) && decide (sHi ≤ MAX_SHIFT) && decide (0 ≤ eLo) && decide (L ≤ 0)
    | .subFromConst cLo cHi =>
        decide (cLo ≤ cHi) && decide (L ≤ cLo - eHi)
    | .clampLo c => decide (L ≤ max eLo c)
    | .clampHi c => decide (L ≤ min eLo c)

/-- Executable checker verifying that backedge arm `a` preserves global upper bound `H`
    under inductive hypothesis `L ≤ x ≤ H` and dominating guard `a.guard.holds x`. -/
def armPreservesHi (a : BackedgeArm) (L H : Int) : Bool :=
  let eLo := armEffLo a L
  let eHi := armEffHi a H
  if eHi < eLo then
    true
  else
    match a.expr with
    | .id => decide (eHi ≤ H)
    | .constIv lo hi => decide (lo ≤ hi) && decide (hi ≤ H)
    | .addRange dLo dHi => decide (dLo ≤ dHi) && decide (eHi + dHi ≤ H)
    | .subRange dLo dHi => decide (dLo ≤ dHi) && decide (eHi - dLo ≤ H)
    | .scaleAdd kLo kHi bLo bHi =>
        decide (kLo ≤ kHi) && decide (bLo ≤ bHi) &&
        decide (0 ≤ kLo) && decide (0 ≤ eLo) && decide (kHi * eHi + bHi ≤ H)
    | .divPos dLo dHi =>
        decide (1 ≤ dLo) && decide (dLo ≤ dHi) && decide (0 ≤ eLo) && decide (eHi ≤ H)
    | .shrLogical sLo sHi =>
        decide (sLo ≤ sHi) && decide (sHi ≤ MAX_SHIFT) && decide (0 ≤ eLo) && decide (eHi ≤ H)
    | .subFromConst cLo cHi =>
        decide (cLo ≤ cHi) && decide (cHi - eLo ≤ H)
    | .clampLo c => decide (max eHi c ≤ H)
    | .clampHi c => decide (min eHi c ≤ H)

/-- Combined executable preservation checker for both global bounds `[L, H]` on arm `a`. -/
def armPreservesBounds (a : BackedgeArm) (L H : Int) : Bool :=
  armPreservesLo a L H && armPreservesHi a L H

/-- Aggregates entry edges into `(allOk, minLo, maxHi)`. -/
def summarizeEntries : List EntryEdge → Bool × Int × Int
  | [] => (false, 0, 0)
  | e :: rest =>
    if !e.known || !(decide (e.lo ≤ e.hi)) then
      (false, 0, 0)
    else
      rest.foldl
        (fun acc cur =>
          if !acc.1 || !cur.known || !(decide (cur.lo ≤ cur.hi)) then
            (false, 0, 0)
          else
            (true, min acc.2.1 cur.lo, max acc.2.2 cur.hi))
        (true, e.lo, e.hi)

/-- Global closure summary folded across all backedge arms in pass 1. -/
structure GlobalArmSummary where
  ok        : Bool
  candLo    : Int
  candHi    : Int
  anyUsedNn : Bool
  anyUsedHi : Bool
  deriving DecidableEq, Repr

/-- Folds per-arm `analyzeArm` results over all backedge arms, starting from entry bounds
    `(entryLo, entryHi)`, computing candidate global bounds `(candLo, candHi)` and tracking
    whether ANY arm set `usedNn` or `usedHi`. -/
def summarizeArms (arms : List BackedgeArm) (entryLo entryHi : Int) : GlobalArmSummary :=
  arms.foldl
    (fun acc a =>
      if !acc.ok then acc
      else
        let r := analyzeArm a
        if !r.ok then
          { acc with ok := false }
        else
          let nLo := if r.hasConcreteLo then min acc.candLo r.concreteLo else acc.candLo
          let nHi := if r.hasConcreteHi then max acc.candHi r.concreteHi else acc.candHi
          { ok := true
            candLo := nLo
            candHi := nHi
            anyUsedNn := acc.anyUsedNn || r.usedNn
            anyUsedHi := acc.anyUsedHi || r.usedHi })
    { ok := !arms.isEmpty
      candLo := entryLo
      candHi := entryHi
      anyUsedNn := false
      anyUsedHi := false }

/-- Global cross-arm closure verifier: enforces that
    1. `[candLo, candHi]` is a valid SmallInt (`i62`) interval (`inSafeI62Bool`),
    2. ALL entry edges satisfy `e.known ∧ e.lo ≤ e.hi ∧ candLo ≤ e.lo ∧ e.hi ≤ candHi`,
    3. If ANY arm sets `usedNn = true`, then `0 ≤ candLo` globally (every entry has `0 ≤ e.lo`
       and every backedge arm preserves `x' ≥ 0`),
    4. If ANY arm sets `usedHi = true`, then every entry has `e.hi ≤ candHi` and every
       backedge arm globally preserves `x' ≤ candHi`,
    5. Every backedge arm in `L.arms` satisfies `armPreservesBounds a candLo candHi`. -/
def checkGlobalClosure (L : GuardedPhiLoop) (candLo candHi : Int)
    (anyUsedNn anyUsedHi : Bool) : Bool :=
  let entriesOk :=
    !L.entries.isEmpty &&
    L.entries.all (fun e =>
      e.known && decide (e.lo ≤ e.hi) && decide (candLo ≤ e.lo) && decide (e.hi ≤ candHi))
  let nnClosureOk :=
    if anyUsedNn then
      decide (0 ≤ candLo) &&
      L.entries.all (fun e => decide (0 ≤ e.lo)) &&
      L.arms.all (fun a => armPreservesLo a 0 candHi)
    else true
  let hiClosureOk :=
    if anyUsedHi then
      L.entries.all (fun e => decide (e.hi ≤ candHi)) &&
      L.arms.all (fun a => armPreservesHi a candLo candHi)
    else true
  let armsOk :=
    !L.arms.isEmpty &&
    L.arms.all (fun a => armPreservesBounds a candLo candHi)
  inSafeI62Bool candLo candHi && entriesOk && nnClosureOk && hiClosureOk && armsOk

/-- Top-level multi-arm guarded-PHI inductive range refinement pass
    mirroring `refine_guarded_phi` in `ir_opt_arr_licm_ext.zed`.
    Fail-closed on `@cryptosafe`, empty entries/arms, any rejected arm, or any failed
    global `used_nn` / `used_hi` / `inSafeI62` closure check. -/
def refineGuardedPhi (L : GuardedPhiLoop) : Option (Int × Int) :=
  if L.cryptosafe then
    none
  else
    let (eOk, eLo, eHi) := summarizeEntries L.entries
    if !eOk then
      none
    else
      let gs := summarizeArms L.arms eLo eHi
      if !gs.ok then
        none
      else if checkGlobalClosure L gs.candLo gs.candHi gs.anyUsedNn gs.anyUsedHi then
        some (gs.candLo, gs.candHi)
      else
        none

/-! ============================================================================
    Part 5: Per-Arm Soundness, Global Closure Theorems & Master Inductive Soundness
    ============================================================================ -/

/-- Helper: product monotonicity on non-negative integers. -/
private theorem mul_nonneg_bounds {kLo k kHi xLo x xHi : Int}
    (hk0 : 0 ≤ kLo) (hklo : kLo ≤ k) (hkhi : k ≤ kHi)
    (hx0 : 0 ≤ xLo) (hxlo : xLo ≤ x) (hxhi : x ≤ xHi) :
    kLo * xLo ≤ k * x ∧ k * x ≤ kHi * xHi := by
  have hk_nn : 0 ≤ k := Int.le_trans hk0 hklo
  have hx_nn : 0 ≤ x := Int.le_trans hx0 hxlo
  have h1 : kLo * xLo ≤ kLo * x := Int.mul_le_mul_of_nonneg_left hxlo hk0
  have h2 : kLo * x ≤ k * x := Int.mul_le_mul_of_nonneg_right hklo hx_nn
  have h3 : k * x ≤ k * xHi := Int.mul_le_mul_of_nonneg_left hxhi hk_nn
  have h4 : k * xHi ≤ kHi * xHi :=
    Int.mul_le_mul_of_nonneg_right hkhi (Int.le_trans hx_nn hxhi)
  exact ⟨Int.le_trans h1 h2, Int.le_trans h3 h4⟩

/-- Soundness of `armPreservesLo`: whenever `armPreservesLo a L H = true`, any step
    from `x ∈ [L, H]` satisfying `a.guard.holds x` produces `x' ≥ L`. -/
theorem armPreservesLo_sound {a : BackedgeArm} {L H x x' : Int}
    (hchk : armPreservesLo a L H = true)
    (hLx : L ≤ x) (hxH : x ≤ H)
    (hg : a.guard.holds x) (hstep : a.expr.Step x x') :
    L ≤ x' := by
  have heLo : armEffLo a L ≤ x := armEffLo_le_x hLx hg
  have heHi : x ≤ armEffHi a H := x_le_armEffHi hxH hg
  have hnonempty : ¬ (armEffHi a H < armEffLo a L) := by omega
  rcases a with ⟨aid, ag, ae⟩
  unfold armPreservesLo at hchk
  simp only [hnonempty, ↓reduceIte] at hchk
  cases hstep with
  | id =>
    simp only [decide_eq_true_eq] at hchk
    omega
  | constIv _ hlo _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    omega
  | addRange _ hlo _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    omega
  | subRange _ _ hhi =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    omega
  | scaleAdd _ hklo hkhi hblo _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨_, _⟩, hk0⟩, he0⟩, hL⟩
    have hmul := (mul_nonneg_bounds hk0 hklo hkhi he0 heLo heHi).1
    omega
  | divPos _ hpos _ _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨_, _⟩, he0⟩, hL0⟩
    have hx0 : 0 ≤ x := Int.le_trans he0 heLo
    have hd0 : 0 ≤ x / _ := (ediv_nonneg_bounds hx0 hpos).1
    omega
  | @shrLogical _ _ s _ _ _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨_, _⟩, he0⟩, hL0⟩
    have hx0 : 0 ≤ x := Int.le_trans he0 heLo
    have hs0 : 0 ≤ logicalShr64 x s := logicalShr64_nonneg hx0
    omega
  | subFromConst _ hlo _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    omega
  | clampLo c =>
    simp only [decide_eq_true_eq] at hchk
    omega
  | clampHi c =>
    simp only [decide_eq_true_eq] at hchk
    omega

/-- Soundness of `armPreservesHi`: whenever `armPreservesHi a L H = true`, any step
    from `x ∈ [L, H]` satisfying `a.guard.holds x` produces `x' ≤ H`. -/
theorem armPreservesHi_sound {a : BackedgeArm} {L H x x' : Int}
    (hchk : armPreservesHi a L H = true)
    (hLx : L ≤ x) (hxH : x ≤ H)
    (hg : a.guard.holds x) (hstep : a.expr.Step x x') :
    x' ≤ H := by
  have heLo : armEffLo a L ≤ x := armEffLo_le_x hLx hg
  have heHi : x ≤ armEffHi a H := x_le_armEffHi hxH hg
  have hnonempty : ¬ (armEffHi a H < armEffLo a L) := by omega
  rcases a with ⟨aid, ag, ae⟩
  unfold armPreservesHi at hchk
  simp only [hnonempty, ↓reduceIte] at hchk
  cases hstep with
  | id =>
    simp only [decide_eq_true_eq] at hchk
    omega
  | constIv _ _ hhi =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    omega
  | addRange _ _ hhi =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    omega
  | subRange _ hlo _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    omega
  | scaleAdd _ hklo hkhi _ hbhi =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨_, _⟩, hk0⟩, he0⟩, hH⟩
    have hmul := (mul_nonneg_bounds hk0 hklo hkhi he0 heLo heHi).2
    omega
  | divPos _ hpos _ _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨_, _⟩, he0⟩, hH⟩
    have hx0 : 0 ≤ x := Int.le_trans he0 heLo
    have hdle : x / _ ≤ x := (ediv_nonneg_bounds hx0 hpos).2
    omega
  | @shrLogical _ _ s _ _ _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨_, _⟩, he0⟩, hH⟩
    have hx0 : 0 ≤ x := Int.le_trans he0 heLo
    have hsle : logicalShr64 x s ≤ x := logicalShr64_le_self hx0
    omega
  | subFromConst _ _ hhi =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    omega
  | clampLo c =>
    simp only [decide_eq_true_eq] at hchk
    omega
  | clampHi c =>
    simp only [decide_eq_true_eq] at hchk
    omega

/-- Combined soundness of `armPreservesBounds`. -/
theorem armPreservesBounds_sound {a : BackedgeArm} {L H x x' : Int}
    (hchk : armPreservesBounds a L H = true)
    (hLx : L ≤ x) (hxH : x ≤ H)
    (hg : a.guard.holds x) (hstep : a.expr.Step x x') :
    L ≤ x' ∧ x' ≤ H := by
  unfold armPreservesBounds at hchk
  simp only [Bool.and_eq_true] at hchk
  exact ⟨armPreservesLo_sound hchk.1 hLx hxH hg hstep,
         armPreservesHi_sound hchk.2 hLx hxH hg hstep⟩

/-- Helper lemma: `summarizeArms` preserves `anyUsedNn = true` if any arm has `usedNn = true`. -/
private theorem summarizeArms_fold_usedNn (arms : List BackedgeArm) (init : GlobalArmSummary)
    (hres : (arms.foldl (fun acc a =>
      if !acc.ok then acc
      else
        let r := analyzeArm a
        if !r.ok then { acc with ok := false }
        else
          let nLo := if r.hasConcreteLo then min acc.candLo r.concreteLo else acc.candLo
          let nHi := if r.hasConcreteHi then max acc.candHi r.concreteHi else acc.candHi
          { ok := true
            candLo := nLo
            candHi := nHi
            anyUsedNn := acc.anyUsedNn || r.usedNn
            anyUsedHi := acc.anyUsedHi || r.usedHi }) init).ok = true) :
    (init.anyUsedNn = true →
      (arms.foldl (fun acc a =>
        if !acc.ok then acc
        else
          let r := analyzeArm a
          if !r.ok then { acc with ok := false }
          else
            let nLo := if r.hasConcreteLo then min acc.candLo r.concreteLo else acc.candLo
            let nHi := if r.hasConcreteHi then max acc.candHi r.concreteHi else acc.candHi
            { ok := true
              candLo := nLo
              candHi := nHi
              anyUsedNn := acc.anyUsedNn || r.usedNn
              anyUsedHi := acc.anyUsedHi || r.usedHi }) init).anyUsedNn = true) ∧
    (∀ a ∈ arms, (analyzeArm a).usedNn = true →
      (arms.foldl (fun acc a =>
        if !acc.ok then acc
        else
          let r := analyzeArm a
          if !r.ok then { acc with ok := false }
          else
            let nLo := if r.hasConcreteLo then min acc.candLo r.concreteLo else acc.candLo
            let nHi := if r.hasConcreteHi then max acc.candHi r.concreteHi else acc.candHi
            { ok := true
              candLo := nLo
              candHi := nHi
              anyUsedNn := acc.anyUsedNn || r.usedNn
              anyUsedHi := acc.anyUsedHi || r.usedHi }) init).anyUsedNn = true) := by
  induction arms generalizing init with
  | nil =>
    constructor
    · intro h; exact h
    · intro _ hm; cases hm
  | cons a rest ih =>
    simp only [List.foldl_cons] at hres ⊢
    by_cases hok : init.ok = true
    · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres ⊢
      by_cases hrok : (analyzeArm a).ok = true
      · simp only [hrok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres ⊢
        have ⟨ih1, ih2⟩ := ih _ hres
        constructor
        · intro hinit
          exact ih1 (by simp [hinit])
        · intro a' hm hunn
          rcases List.mem_cons.mp hm with rfl | hrest
          · exact ih1 (by simp [hunn])
          · exact ih2 a' hrest hunn
      · simp only [Bool.eq_false_iff.mpr hrok, Bool.not_false, ↓reduceIte] at hres
        have hfalse : ∀ (l : List BackedgeArm) (s : GlobalArmSummary), s.ok = false →
            (l.foldl (fun acc a =>
              if !acc.ok then acc
              else
                let r := analyzeArm a
                if !r.ok then { acc with ok := false }
                else
                  let nLo := if r.hasConcreteLo then min acc.candLo r.concreteLo else acc.candLo
                  let nHi := if r.hasConcreteHi then max acc.candHi r.concreteHi else acc.candHi
                  { ok := true
                    candLo := nLo
                    candHi := nHi
                    anyUsedNn := acc.anyUsedNn || r.usedNn
                    anyUsedHi := acc.anyUsedHi || r.usedHi }) s).ok = false := by
          intro l
          induction l with
          | nil => intro s hs; exact hs
          | cons b bs ihb =>
            intro s hs
            simp only [List.foldl_cons, hs, Bool.not_false, ↓reduceIte]
            exact ihb s hs
        have := hfalse rest { init with ok := false } rfl
        rw [this] at hres
        cases hres
    · simp only [Bool.eq_false_iff.mpr hok, Bool.not_false, ↓reduceIte] at hres
      have hfalse : ∀ (l : List BackedgeArm) (s : GlobalArmSummary), s.ok = false →
          (l.foldl (fun acc a =>
            if !acc.ok then acc
            else
              let r := analyzeArm a
              if !r.ok then { acc with ok := false }
              else
                let nLo := if r.hasConcreteLo then min acc.candLo r.concreteLo else acc.candLo
                let nHi := if r.hasConcreteHi then max acc.candHi r.concreteHi else acc.candHi
                { ok := true
                  candLo := nLo
                  candHi := nHi
                  anyUsedNn := acc.anyUsedNn || r.usedNn
                  anyUsedHi := acc.anyUsedHi || r.usedHi }) s).ok = false := by
        intro l
        induction l with
        | nil => intro s hs; exact hs
        | cons b bs ihb =>
          intro s hs
          simp only [List.foldl_cons, hs, Bool.not_false, ↓reduceIte]
          exact ihb s hs
      have := hfalse rest init (Bool.eq_false_iff.mpr hok)
      rw [this] at hres
      cases hres

/-- Helper lemma: `summarizeArms` preserves `anyUsedHi = true` if any arm has `usedHi = true`. -/
private theorem summarizeArms_fold_usedHi (arms : List BackedgeArm) (init : GlobalArmSummary)
    (hres : (arms.foldl (fun acc a =>
      if !acc.ok then acc
      else
        let r := analyzeArm a
        if !r.ok then { acc with ok := false }
        else
          let nLo := if r.hasConcreteLo then min acc.candLo r.concreteLo else acc.candLo
          let nHi := if r.hasConcreteHi then max acc.candHi r.concreteHi else acc.candHi
          { ok := true
            candLo := nLo
            candHi := nHi
            anyUsedNn := acc.anyUsedNn || r.usedNn
            anyUsedHi := acc.anyUsedHi || r.usedHi }) init).ok = true) :
    (init.anyUsedHi = true →
      (arms.foldl (fun acc a =>
        if !acc.ok then acc
        else
          let r := analyzeArm a
          if !r.ok then { acc with ok := false }
          else
            let nLo := if r.hasConcreteLo then min acc.candLo r.concreteLo else acc.candLo
            let nHi := if r.hasConcreteHi then max acc.candHi r.concreteHi else acc.candHi
            { ok := true
              candLo := nLo
              candHi := nHi
              anyUsedNn := acc.anyUsedNn || r.usedNn
              anyUsedHi := acc.anyUsedHi || r.usedHi }) init).anyUsedHi = true) ∧
    (∀ a ∈ arms, (analyzeArm a).usedHi = true →
      (arms.foldl (fun acc a =>
        if !acc.ok then acc
        else
          let r := analyzeArm a
          if !r.ok then { acc with ok := false }
          else
            let nLo := if r.hasConcreteLo then min acc.candLo r.concreteLo else acc.candLo
            let nHi := if r.hasConcreteHi then max acc.candHi r.concreteHi else acc.candHi
            { ok := true
              candLo := nLo
              candHi := nHi
              anyUsedNn := acc.anyUsedNn || r.usedNn
              anyUsedHi := acc.anyUsedHi || r.usedHi }) init).anyUsedHi = true) := by
  induction arms generalizing init with
  | nil =>
    constructor
    · intro h; exact h
    · intro _ hm; cases hm
  | cons a rest ih =>
    simp only [List.foldl_cons] at hres ⊢
    by_cases hok : init.ok = true
    · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres ⊢
      by_cases hrok : (analyzeArm a).ok = true
      · simp only [hrok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres ⊢
        have ⟨ih1, ih2⟩ := ih _ hres
        constructor
        · intro hinit
          exact ih1 (by simp [hinit])
        · intro a' hm huhi
          rcases List.mem_cons.mp hm with rfl | hrest
          · exact ih1 (by simp [huhi])
          · exact ih2 a' hrest huhi
      · simp only [Bool.eq_false_iff.mpr hrok, Bool.not_false, ↓reduceIte] at hres
        have hfalse : ∀ (l : List BackedgeArm) (s : GlobalArmSummary), s.ok = false →
            (l.foldl (fun acc a =>
              if !acc.ok then acc
              else
                let r := analyzeArm a
                if !r.ok then { acc with ok := false }
                else
                  let nLo := if r.hasConcreteLo then min acc.candLo r.concreteLo else acc.candLo
                  let nHi := if r.hasConcreteHi then max acc.candHi r.concreteHi else acc.candHi
                  { ok := true
                    candLo := nLo
                    candHi := nHi
                    anyUsedNn := acc.anyUsedNn || r.usedNn
                    anyUsedHi := acc.anyUsedHi || r.usedHi }) s).ok = false := by
          intro l
          induction l with
          | nil => intro s hs; exact hs
          | cons b bs ihb =>
            intro s hs
            simp only [List.foldl_cons, hs, Bool.not_false, ↓reduceIte]
            exact ihb s hs
        have := hfalse rest { init with ok := false } rfl
        rw [this] at hres
        cases hres
    · simp only [Bool.eq_false_iff.mpr hok, Bool.not_false, ↓reduceIte] at hres
      have hfalse : ∀ (l : List BackedgeArm) (s : GlobalArmSummary), s.ok = false →
          (l.foldl (fun acc a =>
            if !acc.ok then acc
            else
              let r := analyzeArm a
              if !r.ok then { acc with ok := false }
              else
                let nLo := if r.hasConcreteLo then min acc.candLo r.concreteLo else acc.candLo
                let nHi := if r.hasConcreteHi then max acc.candHi r.concreteHi else acc.candHi
                { ok := true
                  candLo := nLo
                  candHi := nHi
                  anyUsedNn := acc.anyUsedNn || r.usedNn
                  anyUsedHi := acc.anyUsedHi || r.usedHi }) s).ok = false := by
        intro l
        induction l with
        | nil => intro s hs; exact hs
        | cons b bs ihb =>
          intro s hs
          simp only [List.foldl_cons, hs, Bool.not_false, ↓reduceIte]
          exact ihb s hs
      have := hfalse rest init (Bool.eq_false_iff.mpr hok)
      rw [this] at hres
      cases hres

/-- Extracts the verified `checkGlobalClosure` witness from a successful `refineGuardedPhi`. -/
theorem refineGuardedPhi_implies_closure {L : GuardedPhiLoop} {lo hi : Int}
    (href : refineGuardedPhi L = some (lo, hi)) :
    L.cryptosafe = false ∧
    ∃ (eLo eHi : Int),
      summarizeEntries L.entries = (true, eLo, eHi) ∧
      let gs := summarizeArms L.arms eLo eHi
      gs.ok = true ∧ gs.candLo = lo ∧ gs.candHi = hi ∧
      checkGlobalClosure L lo hi gs.anyUsedNn gs.anyUsedHi = true := by
  unfold refineGuardedPhi at href
  by_cases hc : L.cryptosafe = true
  · simp [hc] at href
  · have hcf : L.cryptosafe = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte] at href
    cases hsum : summarizeEntries L.entries with
    | mk eOk rest =>
      cases rest with
      | mk eLo eHi =>
        rw [hsum] at href
        by_cases he : eOk = true
        · subst he
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at href
          by_cases hgs : (summarizeArms L.arms eLo eHi).ok = true
          · simp only [hgs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at href
            by_cases hcl :
                checkGlobalClosure L (summarizeArms L.arms eLo eHi).candLo
                  (summarizeArms L.arms eLo eHi).candHi
                  (summarizeArms L.arms eLo eHi).anyUsedNn
                  (summarizeArms L.arms eLo eHi).anyUsedHi = true
            · simp only [hcl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at href
              rcases href with ⟨hlo, hhi⟩
              refine ⟨hcf, eLo, eHi, rfl, hgs, hlo, hhi, ?_⟩
              rw [← hlo, ← hhi]
              exact hcl
            · simp [hcl] at href
          · simp [Bool.eq_false_iff.mpr hgs] at href
        · simp [Bool.eq_false_iff.mpr he] at href

/-- Base-case soundness: if `refineGuardedPhi L = some (lo, hi)`, every entry step
    delivers an initial value `v0 ∈ [lo, hi]`. -/
theorem refineGuardedPhi_entry_sound {L : GuardedPhiLoop} {lo hi v0 : Int}
    (href : refineGuardedPhi L = some (lo, hi)) (he : EntryStep L v0) :
    lo ≤ v0 ∧ v0 ≤ hi := by
  rcases refineGuardedPhi_implies_closure href with ⟨_, eLo, eHi, _, _, _, _, hcl⟩
  unfold checkGlobalClosure at hcl
  simp only [Bool.and_eq_true, List.all_eq_true] at hcl
  rcases hcl with ⟨⟨⟨⟨_, ⟨_, hentries⟩⟩, _⟩, _⟩, _⟩
  rcases he with ⟨e, hmem, hknown⟩
  have he_ok := hentries e hmem
  simp only [decide_eq_true_eq] at he_ok
  rcases he_ok with ⟨⟨⟨hek, _⟩, hlo⟩, hhi⟩
  have ⟨hvlo, hvhi⟩ := hknown hek
  exact ⟨Int.le_trans hlo hvlo, Int.le_trans hvhi hhi⟩

/-- Inductive-step preservation: if `refineGuardedPhi L = some (lo, hi)`, `lo ≤ x ≤ hi`,
    and ANY backedge arm `a ∈ L.arms` fires producing `x'`, then `lo ≤ x' ≤ hi`. -/
theorem refineGuardedPhi_step_preserves {L : GuardedPhiLoop} {lo hi x x' : Int}
    (href : refineGuardedPhi L = some (lo, hi))
    (hLx : lo ≤ x) (hxH : x ≤ hi) (hb : BackedgeStep L x x') :
    lo ≤ x' ∧ x' ≤ hi := by
  rcases refineGuardedPhi_implies_closure href with ⟨_, eLo, eHi, _, _, _, _, hcl⟩
  unfold checkGlobalClosure at hcl
  simp only [Bool.and_eq_true, List.all_eq_true] at hcl
  rcases hcl with ⟨_, ⟨_, harms⟩⟩
  rcases hb with ⟨a, hmem, hg, hstep⟩
  exact armPreservesBounds_sound (harms a hmem) hLx hxH hg hstep

/-- Master Multi-Arm Inductive Soundness Theorem:
    Whenever `refineGuardedPhi L = some (lo, hi)`, `[lo, hi]` is a valid SmallInt (`i62`)
    interval AND holds inductively across ALL iterations `n : Nat` and ALL interleaved
    sequences of backedge arms! -/
theorem refineGuardedPhi_sound {L : GuardedPhiLoop} {lo hi : Int}
    (href : refineGuardedPhi L = some (lo, hi)) :
    LoopSafeI62 L lo hi := by
  rcases refineGuardedPhi_implies_closure href with ⟨_, eLo, eHi, _, _, _, _, hcl⟩
  unfold checkGlobalClosure at hcl
  simp only [Bool.and_eq_true] at hcl
  have hsafe : inSafeI62 lo hi := (inSafeI62Bool_eq_true_iff lo hi).mp hcl.1.1.1.1
  refine ⟨hsafe, ?_⟩
  exact loopTrace_induction L (fun x => lo ≤ x ∧ x ≤ hi)
    (fun v0 he => refineGuardedPhi_entry_sound href he)
    (fun x x' ⟨hLx, hxH⟩ hb => refineGuardedPhi_step_preserves href hLx hxH hb)

/-- Global `used_nn` Closure Theorem:
    If `refineGuardedPhi L = some (lo, hi)` and ANY backedge arm `a ∈ L.arms` relied on
    non-negativity (`(analyzeArm a).usedNn = true`), then:
    (1) `0 ≤ lo` globally,
    (2) every entry edge has `0 ≤ e.lo`,
    (3) every reachable trace value `x` at every iteration `n` satisfies `0 ≤ x`. -/
theorem refineGuardedPhi_usedNn_global_closure {L : GuardedPhiLoop} {lo hi : Int}
    (href : refineGuardedPhi L = some (lo, hi))
    {a : BackedgeArm} (ha : a ∈ L.arms) (hnn : (analyzeArm a).usedNn = true) :
    0 ≤ lo ∧ (∀ e ∈ L.entries, 0 ≤ e.lo) ∧ ∀ n x, LoopTrace L n x → 0 ≤ x := by
  rcases refineGuardedPhi_implies_closure href with ⟨_, eLo, eHi, _, hgsok, hlo, hhi, hcl⟩
  have hany : (summarizeArms L.arms eLo eHi).anyUsedNn = true := by
    unfold summarizeArms at hgsok ⊢
    exact (summarizeArms_fold_usedNn L.arms _ hgsok).2 a ha hnn
  unfold checkGlobalClosure at hcl
  simp only [hany, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcl
  rcases hcl with ⟨⟨⟨_, ⟨⟨h0lo, hentry0⟩, _⟩⟩, _⟩, _⟩
  have hsafe := refineGuardedPhi_sound href
  refine ⟨h0lo, hentry0, ?_⟩
  intro n x ht
  have ⟨hlx, _⟩ := hsafe.2 n x ht
  exact Int.le_trans h0lo hlx

/-- Global `used_hi` Closure Theorem:
    If `refineGuardedPhi L = some (lo, hi)` and ANY backedge arm `a ∈ L.arms` relied on
    the inductive upper bound (`(analyzeArm a).usedHi = true`), then:
    (1) every entry edge satisfies `e.hi ≤ hi`,
    (2) every backedge arm `b ∈ L.arms` globally preserves `x' ≤ hi`,
    (3) every reachable trace value `x` at every iteration `n` satisfies `x ≤ hi`. -/
theorem refineGuardedPhi_usedHi_global_closure {L : GuardedPhiLoop} {lo hi : Int}
    (href : refineGuardedPhi L = some (lo, hi))
    {a : BackedgeArm} (ha : a ∈ L.arms) (hhi_used : (analyzeArm a).usedHi = true) :
    (∀ e ∈ L.entries, e.hi ≤ hi) ∧
    (∀ b ∈ L.arms, ∀ x x', lo ≤ x → x ≤ hi → b.guard.holds x → b.expr.Step x x' → x' ≤ hi) ∧
    (∀ n x, LoopTrace L n x → x ≤ hi) := by
  rcases refineGuardedPhi_implies_closure href with ⟨_, eLo, eHi, _, hgsok, hlo, hhi, hcl⟩
  have hany : (summarizeArms L.arms eLo eHi).anyUsedHi = true := by
    unfold summarizeArms at hgsok ⊢
    exact (summarizeArms_fold_usedHi L.arms _ hgsok).2 a ha hhi_used
  unfold checkGlobalClosure at hcl
  simp only [hany, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcl
  rcases hcl with ⟨⟨_, ⟨hentryHi, harmsHi⟩⟩, _⟩
  have hsafe := refineGuardedPhi_sound href
  refine ⟨hentryHi, ?_, ?_⟩
  · intro b hb x x' hLx hxH hg hstep
    exact armPreservesHi_sound (harmsHi b hb) hLx hxH hg hstep
  · intro n x ht
    exact (hsafe.2 n x ht).2

/-- Fail-closed `@cryptosafe` policy theorem: `refineGuardedPhi` never refines a
    cryptosafe function. -/
theorem refineGuardedPhi_cryptosafe_fail_closed (L : GuardedPhiLoop)
    (hc : L.cryptosafe = true) :
    refineGuardedPhi L = none := by
  unfold refineGuardedPhi
  simp [hc]

/-- Fail-closed empty entries or empty backedge arms theorem. -/
theorem refineGuardedPhi_empty_entries_none (L : GuardedPhiLoop) (he : L.entries = []) :
    refineGuardedPhi L = none := by
  unfold refineGuardedPhi
  rw [he]
  cases L.cryptosafe <;> simp [summarizeEntries]

theorem refineGuardedPhi_empty_arms_none (L : GuardedPhiLoop) (ha : L.arms = []) :
    refineGuardedPhi L = none := by
  unfold refineGuardedPhi
  rw [ha]
  cases L.cryptosafe
  · cases h : summarizeEntries L.entries with
    | mk ok rest =>
      cases ok <;> simp [summarizeArms]
  · simp

/-- End-to-End Guard-Elided Array Access Soundness over Multi-Arm Loop Traces:
    If `refineGuardedPhi L = some (lo, hi)` with `0 ≤ lo` and `hi < arr.length`, then at
    EVERY iteration `n` and EVERY reachable phi value `x`, the guard-elided array access
    is observationally identical to the checked array access and makes guaranteed progress
    (`.ok v`), with ZERO runtime traps and ZERO undefined behavior. -/
theorem elidedAccess_eq_checkedAccess_on_trace
    (L : GuardedPhiLoop) (arr : List Int) {lo hi : Int}
    (href : refineGuardedPhi L = some (lo, hi))
    (h0 : 0 ≤ lo) (hlen : hi < Int.ofNat arr.length)
    {n : Nat} {x : Int} (ht : LoopTrace L n x) :
    evalElidedAccess arr x = evalCheckedAccess arr x ∧
      ∃ v, evalElidedAccess arr x = .ok v := by
  have hsafe := refineGuardedPhi_sound href
  have ⟨hlo, hhi⟩ := hsafe.2 n x ht
  exact evalElidedAccess_eq_checked_and_progress arr hsafe.1 h0 hlen hlo hhi

/-- Nested `select` / inner-PHI flattened loop soundness: if `refineGuardedPhi` succeeds
    on the flattened arm list of a `BackedgeTree`, then every step of the original nested
    `BackedgeTree` preserves `[lo, hi]`. -/
theorem refineGuardedPhi_tree_sound (headerId : Nat) (entries : List EntryEdge)
    (tree : BackedgeTree) {lo hi : Int}
    (href : refineGuardedPhi
      { headerId := headerId, entries := entries,
        arms := flattenBackedgeTree tree, cryptosafe := false } = some (lo, hi))
    {x x' : Int} (hLx : lo ≤ x) (hxH : x ≤ hi) (htree : BackedgeTree.Step tree x x') :
    lo ≤ x' ∧ x' ≤ hi := by
  have ⟨a, ha, hg, hs⟩ := (flattenBackedgeTree_step_iff tree x x').mp htree
  exact refineGuardedPhi_step_preserves href hLx hxH ⟨a, ha, hg, hs⟩

/-! ============================================================================
    Part 6: Buggy Unclosed Analyzers & 10 Constructive Negative-Control
            Counterexample Theorems (Strict Necessity of Global Closure)
    ============================================================================ -/

/-- Buggy Analyzer 1: omits global `used_nn` closure across sibling arms.
    Accepts a candidate `[0, hi]` whenever the entry is non-negative and at least one
    arm passes locally, failing to verify that ALL sibling backedge arms preserve `φ ≥ 0`. -/
def refineGuardedPhiBuggyNoGlobalNn (L : GuardedPhiLoop) : Option (Int × Int) :=
  let (eOk, eLo, eHi) := summarizeEntries L.entries
  if !eOk || !(decide (0 ≤ eLo)) then none
  else
    let gs := summarizeArms L.arms eLo eHi
    if inSafeI62Bool 0 gs.candHi then some (0, gs.candHi) else none

/-- Buggy Analyzer 2: omits global `used_hi` closure across sibling arms.
    Computes `hi` solely from the first arm + entry, ignoring upper-bound escapes on
    later arms even when another arm relied on `used_hi`. -/
def refineGuardedPhiBuggyNoGlobalHi (L : GuardedPhiLoop) : Option (Int × Int) :=
  let (eOk, eLo, eHi) := summarizeEntries L.entries
  if !eOk then none
  else
    match L.arms with
    | [] => none
    | a0 :: _ =>
      let r0 := analyzeArm a0
      if !r0.ok then none
      else
        let hi := if r0.hasConcreteHi then max eHi r0.concreteHi else eHi
        if inSafeI62Bool eLo hi then some (eLo, hi) else none

/-- Buggy Analyzer 3: inspects only the first entry edge (`entries[0]`), ignoring
    additional entry edges that may introduce negative or out-of-range values. -/
def refineGuardedPhiBuggyFirstEntryOnly (L : GuardedPhiLoop) : Option (Int × Int) :=
  match L.entries with
  | [] => none
  | e0 :: _ =>
    if !e0.known || !(decide (e0.lo ≤ e0.hi)) then none
    else
      let gs := summarizeArms L.arms e0.lo e0.hi
      if gs.ok && inSafeI62Bool gs.candLo gs.candHi then some (gs.candLo, gs.candHi) else none

/-- Buggy Analyzer 4: omits the `inSafeI62` SmallInt (`i62`) overflow check on the
    synthesized candidate interval `[candLo, candHi]`. -/
def refineGuardedPhiBuggyNoSafeI62 (L : GuardedPhiLoop) : Option (Int × Int) :=
  let (eOk, eLo, eHi) := summarizeEntries L.entries
  if !eOk then none
  else
    let gs := summarizeArms L.arms eLo eHi
    if gs.ok && decide (gs.candLo ≤ gs.candHi) then some (gs.candLo, gs.candHi) else none

/-- Buggy Analyzer 5: treats an unguarded increment `φ' = φ + d` (`d > 0`) as if it
    preserved `used_hi` (`x + d ≤ H`). -/
def refineGuardedPhiBuggyUnguardedInc (L : GuardedPhiLoop) : Option (Int × Int) :=
  let (eOk, eLo, eHi) := summarizeEntries L.entries
  if !eOk then none
  else
    match L.arms with
    | a0 :: _ =>
      let r0 := analyzeArm a0
      let hi := if r0.hasConcreteHi then max eHi r0.concreteHi else eHi
      if inSafeI62Bool eLo hi then some (eLo, hi) else none
    | [] => none

/-- Buggy Analyzer 6: ignores cross-arm `used_nn` + `used_hi` coupling on `subFromConst`
    (`c - φ`), forgetting to verify `candHi ≤ cLo` globally. -/
def refineGuardedPhiBuggyNoCrossCoupling (L : GuardedPhiLoop) : Option (Int × Int) :=
  let (eOk, eLo, eHi) := summarizeEntries L.entries
  if !eOk then none
  else
    let gs := summarizeArms L.arms eLo eHi
    if gs.ok && decide (0 ≤ eLo) && inSafeI62Bool 0 gs.candHi then
      some (0, gs.candHi)
    else none

/-! #### Negative Control 1: `used_nn` violated by sibling negative reset arm -/

/-- Loop where Arm 0 uses `used_nn` (`shrLogical 1 1`) and Arm 1 resets to `-1`. -/
def loopNegCtrl1 : GuardedPhiLoop :=
  { headerId := 1
    entries := [{ entryId := 0, known := true, lo := 0, hi := 10 }]
    arms :=
      [ { armId := 0, guard := .none, expr := .shrLogical 1 1 }
      , { armId := 1, guard := .none, expr := .constIv (-1) (-1) } ]
    cryptosafe := false }

theorem neg_ctrl_used_nn_violated_by_sibling_reset_arm :
    refineGuardedPhiBuggyNoGlobalNn loopNegCtrl1 = some (0, 10) ∧
    ¬ LoopSafeI62 loopNegCtrl1 0 10 ∧
    refineGuardedPhi loopNegCtrl1 = none := by
  refine ⟨by decide, ?_, by decide⟩
  intro hsafe
  -- Iteration 0: enter at 5
  have ht0 : LoopTrace loopNegCtrl1 0 5 :=
    LoopTrace.init ⟨{ entryId := 0, known := true, lo := 0, hi := 10 },
      List.mem_cons_self, fun _ => by decide⟩
  -- Iteration 1: take Arm 1 (reset to -1)
  have ht1 : LoopTrace loopNegCtrl1 1 (-1) :=
    LoopTrace.step ht0 ⟨{ armId := 1, guard := .none, expr := .constIv (-1) (-1) },
      List.mem_cons_of_mem _ List.mem_cons_self, trivial,
      BackedgeExpr.Step.constIv 5 (Int.le_refl _) (Int.le_refl _)⟩
  -- Iteration 2: take Arm 0 (shrLogical (-1) 1 = 9223372036854775807 > 10!)
  have ht2 : LoopTrace loopNegCtrl1 2 (logicalShr64 (-1) 1) :=
    LoopTrace.step ht1 ⟨{ armId := 0, guard := .none, expr := .shrLogical 1 1 },
      List.mem_cons_self, trivial,
      BackedgeExpr.Step.shrLogical (-1) (Nat.le_refl 1) (Nat.le_refl 1)⟩
  have h2 := hsafe.2 2 (logicalShr64 (-1) 1) ht2
  have hval : logicalShr64 (-1) 1 = 9223372036854775807 := by decide
  rw [hval] at h2
  omega

/-! #### Negative Control 2: `used_nn` violated by sibling unguarded subtraction arm -/

/-- Loop where Arm 0 uses `used_nn` (`divPos 2 2`) and Arm 1 does unguarded `x - 5`. -/
def loopNegCtrl2 : GuardedPhiLoop :=
  { headerId := 2
    entries := [{ entryId := 0, known := true, lo := 0, hi := 10 }]
    arms :=
      [ { armId := 0, guard := .none, expr := .divPos 2 2 }
      , { armId := 1, guard := .none, expr := .subRange 5 5 } ]
    cryptosafe := false }

theorem neg_ctrl_used_nn_violated_by_sibling_sub_arm :
    refineGuardedPhiBuggyNoGlobalNn loopNegCtrl2 = some (0, 10) ∧
    ¬ LoopSafeI62 loopNegCtrl2 0 10 ∧
    refineGuardedPhi loopNegCtrl2 = none := by
  refine ⟨by decide, ?_, by decide⟩
  intro hsafe
  have ht0 : LoopTrace loopNegCtrl2 0 0 :=
    LoopTrace.init ⟨{ entryId := 0, known := true, lo := 0, hi := 10 },
      List.mem_cons_self, fun _ => by decide⟩
  have ht1 : LoopTrace loopNegCtrl2 1 (0 - 5) :=
    LoopTrace.step ht0 ⟨{ armId := 1, guard := .none, expr := .subRange 5 5 },
      List.mem_cons_of_mem _ List.mem_cons_self, trivial,
      BackedgeExpr.Step.subRange 0 (Int.le_refl 5) (Int.le_refl 5)⟩
  have h1 := hsafe.2 1 (0 - 5) ht1
  omega

/-! #### Negative Control 3: `used_nn` violated by second negative entry edge -/

/-- Loop with two entry edges: Entry 0 is `[0, 10]`, Entry 1 is `[-3, -1]`. -/
def loopNegCtrl3 : GuardedPhiLoop :=
  { headerId := 3
    entries :=
      [ { entryId := 0, known := true, lo := 0, hi := 10 }
      , { entryId := 1, known := true, lo := -3, hi := -1 } ]
    arms :=
      [ { armId := 0, guard := .sHi 10, expr := .scaleAdd 2 2 1 1 } ]
    cryptosafe := false }

theorem neg_ctrl_used_nn_violated_by_negative_entry :
    refineGuardedPhiBuggyFirstEntryOnly loopNegCtrl3 = some (0, 21) ∧
    ¬ LoopSafeI62 loopNegCtrl3 0 21 ∧
    refineGuardedPhi loopNegCtrl3 = none := by
  refine ⟨by decide, ?_, by decide⟩
  intro hsafe
  have ht0 : LoopTrace loopNegCtrl3 0 (-3) :=
    LoopTrace.init ⟨{ entryId := 1, known := true, lo := -3, hi := -1 },
      List.mem_cons_of_mem _ List.mem_cons_self, fun _ => by decide⟩
  have h0 := hsafe.2 0 (-3) ht0
  omega

/-! #### Negative Control 4: `used_hi` violated by sibling large reset arm -/

/-- Arm 0 guarded `x ≤ 9` does `x + 1` (`armHi = 10`), Arm 1 uses `used_hi` (`id`),
    Arm 2 resets to `100` (escaping `H = 10`!). -/
def loopNegCtrl4 : GuardedPhiLoop :=
  { headerId := 4
    entries := [{ entryId := 0, known := true, lo := 0, hi := 5 }]
    arms :=
      [ { armId := 0, guard := .sHi 9, expr := .addRange 1 1 }
      , { armId := 1, guard := .none, expr := .id }
      , { armId := 2, guard := .none, expr := .constIv 100 100 } ]
    cryptosafe := false }

theorem neg_ctrl_used_hi_violated_by_sibling_reset_arm :
    refineGuardedPhiBuggyNoGlobalHi loopNegCtrl4 = some (0, 10) ∧
    ¬ LoopSafeI62 loopNegCtrl4 0 10 ∧
    refineGuardedPhi loopNegCtrl4 = some (0, 100) := by
  refine ⟨by decide, ?_, by decide⟩
  intro hsafe
  have ht0 : LoopTrace loopNegCtrl4 0 0 :=
    LoopTrace.init ⟨{ entryId := 0, known := true, lo := 0, hi := 5 },
      List.mem_cons_self, fun _ => by decide⟩
  have ht1 : LoopTrace loopNegCtrl4 1 100 :=
    LoopTrace.step ht0 ⟨{ armId := 2, guard := .none, expr := .constIv 100 100 },
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), trivial,
      BackedgeExpr.Step.constIv 0 (Int.le_refl 100) (Int.le_refl 100)⟩
  have ht2 : LoopTrace loopNegCtrl4 2 100 :=
    LoopTrace.step ht1 ⟨{ armId := 1, guard := .none, expr := .id },
      List.mem_cons_of_mem _ List.mem_cons_self, trivial,
      BackedgeExpr.Step.id 100⟩
  have h2 := hsafe.2 2 100 ht2
  omega

/-! #### Negative Control 5: `used_hi` violated by unguarded incrementing arm -/

/-- Arm 0 guarded `x ≤ 9` does `x + 1`, Arm 1 is UNGUARDED `x + 1` (unbounded growth!). -/
def loopNegCtrl5 : GuardedPhiLoop :=
  { headerId := 5
    entries := [{ entryId := 0, known := true, lo := 0, hi := 10 }]
    arms :=
      [ { armId := 0, guard := .sHi 9, expr := .addRange 1 1 }
      , { armId := 1, guard := .none, expr := .addRange 1 1 } ]
    cryptosafe := false }

theorem neg_ctrl_used_hi_violated_by_unguarded_inc_arm :
    refineGuardedPhiBuggyUnguardedInc loopNegCtrl5 = some (0, 10) ∧
    ¬ LoopSafeI62 loopNegCtrl5 0 10 ∧
    refineGuardedPhi loopNegCtrl5 = none := by
  refine ⟨by decide, ?_, by decide⟩
  intro hsafe
  have ht0 : LoopTrace loopNegCtrl5 0 10 :=
    LoopTrace.init ⟨{ entryId := 0, known := true, lo := 0, hi := 10 },
      List.mem_cons_self, fun _ => by decide⟩
  have ht1 : LoopTrace loopNegCtrl5 1 (10 + 1) :=
    LoopTrace.step ht0 ⟨{ armId := 1, guard := .none, expr := .addRange 1 1 },
      List.mem_cons_of_mem _ List.mem_cons_self, trivial,
      BackedgeExpr.Step.addRange 10 (Int.le_refl 1) (Int.le_refl 1)⟩
  have h1 := hsafe.2 1 (10 + 1) ht1
  omega

/-! #### Negative Control 6: `used_hi` violated by second large entry edge -/

/-- Entry 0 is `[0, 5]`, Entry 1 is `[50, 50]`, Arm 0 is `id` (`used_hi = true`). -/
def loopNegCtrl6 : GuardedPhiLoop :=
  { headerId := 6
    entries :=
      [ { entryId := 0, known := true, lo := 0, hi := 5 }
      , { entryId := 1, known := true, lo := 50, hi := 50 } ]
    arms :=
      [ { armId := 0, guard := .none, expr := .id } ]
    cryptosafe := false }

theorem neg_ctrl_used_hi_violated_by_large_entry :
    refineGuardedPhiBuggyFirstEntryOnly loopNegCtrl6 = some (0, 5) ∧
    ¬ LoopSafeI62 loopNegCtrl6 0 5 ∧
    refineGuardedPhi loopNegCtrl6 = some (0, 50) := by
  refine ⟨by decide, ?_, by decide⟩
  intro hsafe
  have ht0 : LoopTrace loopNegCtrl6 0 50 :=
    LoopTrace.init ⟨{ entryId := 1, known := true, lo := 50, hi := 50 },
      List.mem_cons_of_mem _ List.mem_cons_self, fun _ => by decide⟩
  have h0 := hsafe.2 0 50 ht0
  omega

/-! #### Negative Control 7: Mutual cross-arm coupling (`used_hi` violation breaks `used_nn`!) -/

/-- Arm 0 is reflection `10 - φ` (needs `φ ≤ 10` to stay `≥ 0`),
    Arm 1 resets to `15` (violating `φ ≤ 10`),
    Arm 2 is `shrLogical 1 1` (needs `φ ≥ 0` to stay in SmallInt!).
    Execution trace: `0 → 15 → (10 - 15 = -5) → logicalShr64 (-5) 1 = 9223372036854775805`,
    simultaneously breaking BOTH `L = 0` AND `H = 15` AND `BI_SAFE_MAX`! -/
def loopNegCtrl7 : GuardedPhiLoop :=
  { headerId := 7
    entries := [{ entryId := 0, known := true, lo := 0, hi := 10 }]
    arms :=
      [ { armId := 0, guard := .none, expr := .subFromConst 10 10 }
      , { armId := 1, guard := .none, expr := .constIv 15 15 }
      , { armId := 2, guard := .none, expr := .shrLogical 1 1 } ]
    cryptosafe := false }

theorem neg_ctrl_cross_arm_nn_hi_coupling_reflection :
    refineGuardedPhiBuggyNoCrossCoupling loopNegCtrl7 = some (0, 15) ∧
    ¬ LoopSafeI62 loopNegCtrl7 0 15 ∧
    refineGuardedPhi loopNegCtrl7 = none := by
  refine ⟨by decide, ?_, by decide⟩
  intro hsafe
  have ht0 : LoopTrace loopNegCtrl7 0 0 :=
    LoopTrace.init ⟨{ entryId := 0, known := true, lo := 0, hi := 10 },
      List.mem_cons_self, fun _ => by decide⟩
  have ht1 : LoopTrace loopNegCtrl7 1 15 :=
    LoopTrace.step ht0 ⟨{ armId := 1, guard := .none, expr := .constIv 15 15 },
      List.mem_cons_of_mem _ List.mem_cons_self, trivial,
      BackedgeExpr.Step.constIv 0 (Int.le_refl 15) (Int.le_refl 15)⟩
  have ht2 : LoopTrace loopNegCtrl7 2 (10 - 15) :=
    LoopTrace.step ht1 ⟨{ armId := 0, guard := .none, expr := .subFromConst 10 10 },
      List.mem_cons_self, trivial,
      BackedgeExpr.Step.subFromConst 15 (Int.le_refl 10) (Int.le_refl 10)⟩
  have ht3 : LoopTrace loopNegCtrl7 3 (logicalShr64 (10 - 15) 1) :=
    LoopTrace.step ht2 ⟨{ armId := 2, guard := .none, expr := .shrLogical 1 1 },
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), trivial,
      BackedgeExpr.Step.shrLogical (10 - 15) (Nat.le_refl 1) (Nat.le_refl 1)⟩
  have h3 := hsafe.2 3 (logicalShr64 (10 - 15) 1) ht3
  have hval : logicalShr64 (10 - 15) 1 = 9223372036854775805 := by decide
  rw [hval] at h3
  omega

/-! #### Negative Control 8: SmallInt (`i62`) overflow when `inSafeI62` is omitted -/

/-- Guarded increment `x ≤ BI_SAFE_MAX → x + 1` overflows `BI_SAFE_MAX`! -/
def loopNegCtrl8 : GuardedPhiLoop :=
  { headerId := 8
    entries := [{ entryId := 0, known := true, lo := 0, hi := BI_SAFE_MAX }]
    arms :=
      [ { armId := 0, guard := .sHi BI_SAFE_MAX, expr := .addRange 1 1 } ]
    cryptosafe := false }

theorem neg_ctrl_overflow_i62_unguarded_step :
    refineGuardedPhiBuggyNoSafeI62 loopNegCtrl8 = some (0, BI_SAFE_MAX + 1) ∧
    ¬ LoopSafeI62 loopNegCtrl8 0 (BI_SAFE_MAX + 1) ∧
    refineGuardedPhi loopNegCtrl8 = none := by
  refine ⟨by decide, ?_, by decide⟩
  intro hsafe
  have hmax := hsafe.1.2.2
  omega

/-! #### Negative Control 9: `@cryptosafe` functions MUST be rejected fail-closed -/

/-- Valid 2-arm loop with `cryptosafe = true`. -/
def loopNegCtrl9 : GuardedPhiLoop :=
  { headerId := 9
    entries := [{ entryId := 0, known := true, lo := 0, hi := 10 }]
    arms :=
      [ { armId := 0, guard := .sHi 9, expr := .addRange 1 1 }
      , { armId := 1, guard := .none, expr := .shrLogical 1 1 } ]
    cryptosafe := true }

theorem neg_ctrl_cryptosafe_bypass_rejected :
    refineGuardedPhi loopNegCtrl9 = none ∧
    refineGuardedPhi { loopNegCtrl9 with cryptosafe := false } = some (0, 10) := by
  exact ⟨by decide, by decide⟩

/-! #### Negative Control 10: Guard-elided access turns runtime trap into UB on unclosed loop -/

/-- Demonstrates that using the buggy unclosed `[0, 10]` bound from `loopNegCtrl1` to elide
    array bounds checks on a length-11 array converts a clean `.trap .intOverflow` into
    `.ub .smallIntCorrupt` at iteration 2! -/
theorem neg_ctrl_unclosed_elision_causes_ub :
    let arr : List Int := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
    let x2 : Int := logicalShr64 (-1) 1
    evalCheckedAccess arr x2 = .trap .intOverflow ∧
    evalElidedAccess arr x2 = .ub .smallIntCorrupt ∧
    evalElidedAccess arr x2 ≠ evalCheckedAccess arr x2 := by
  decide

/-! ============================================================================
    Part 7: Kernel-Checked Executable Positive Witnesses (`rfl` / `decide`) &
            Zero-Trust Axiom Audits (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- Witness 1: 2-arm halving + guarded increment loop (`used_nn = true`, `used_hi = true`). -/
def witnessLoopHalveInc : GuardedPhiLoop :=
  { headerId := 100
    entries := [{ entryId := 0, known := true, lo := 0, hi := 100 }]
    arms :=
      [ { armId := 0, guard := .sHi 99, expr := .addRange 1 1 }
      , { armId := 1, guard := .none, expr := .shrLogical 1 1 } ]
    cryptosafe := false }

theorem witness_halve_inc_certified :
    refineGuardedPhi witnessLoopHalveInc = some (0, 100) := by decide

theorem witness_halve_inc_safe :
    LoopSafeI62 witnessLoopHalveInc 0 100 :=
  refineGuardedPhi_sound witness_halve_inc_certified

/-- Witness 2: 3-arm mixed increment, guarded decrement, and pass-through (`used_hi = true`). -/
def witnessLoopThreeArm : GuardedPhiLoop :=
  { headerId := 101
    entries := [{ entryId := 0, known := true, lo := 0, hi := 50 }]
    arms :=
      [ { armId := 0, guard := .sHi 99, expr := .addRange 1 2 }
      , { armId := 1, guard := .sLo 1, expr := .subRange 1 1 }
      , { armId := 2, guard := .none, expr := .id } ]
    cryptosafe := false }

theorem witness_three_arm_certified :
    refineGuardedPhi witnessLoopThreeArm = some (0, 101) := by decide

theorem witness_three_arm_safe :
    LoopSafeI62 witnessLoopThreeArm 0 101 :=
  refineGuardedPhi_sound witness_three_arm_certified

/-- Witness 3: 2-arm guarded affine (`2 * φ + 1`, `used_nn = true`) + non-negative reset. -/
def witnessLoopAffineReset : GuardedPhiLoop :=
  { headerId := 102
    entries :=
      [ { entryId := 0, known := true, lo := 0, hi := 10 }
      , { entryId := 1, known := true, lo := 5, hi := 20 } ]
    arms :=
      [ { armId := 0, guard := .uBelow 49, expr := .scaleAdd 2 2 1 1 }
      , { armId := 1, guard := .none, expr := .constIv 0 10 } ]
    cryptosafe := false }

theorem witness_affine_reset_certified :
    refineGuardedPhi witnessLoopAffineReset = some (0, 99) := by decide

theorem witness_affine_reset_safe :
    LoopSafeI62 witnessLoopAffineReset 0 99 :=
  refineGuardedPhi_sound witness_affine_reset_certified

/-- Witness 4: Cross-coupled reflection (`10 - φ`) + halving (`φ / 2`) with valid cap `H = 10`. -/
def witnessLoopReflectHalve : GuardedPhiLoop :=
  { headerId := 103
    entries := [{ entryId := 0, known := true, lo := 0, hi := 10 }]
    arms :=
      [ { armId := 0, guard := .none, expr := .subFromConst 10 10 }
      , { armId := 1, guard := .none, expr := .divPos 2 2 } ]
    cryptosafe := false }

theorem witness_reflect_halve_certified :
    refineGuardedPhi witnessLoopReflectHalve = some (0, 10) := by decide

theorem witness_reflect_halve_safe :
    LoopSafeI62 witnessLoopReflectHalve 0 10 :=
  refineGuardedPhi_sound witness_reflect_halve_certified

/-- Witness 5: Nested `select` + inner-PHI `BackedgeTree` flattened and certified. -/
def witnessBackedgeTree : BackedgeTree :=
  .selectNode
    (.leaf { armId := 0, guard := .sHi 15, expr := .addRange 1 1 })
    (.innerPhi
      [ .leaf { armId := 1, guard := .none, expr := .shrLogical 1 2 }
      , .leaf { armId := 2, guard := .none, expr := .clampHi 16 } ])

def witnessLoopFromTree : GuardedPhiLoop :=
  { headerId := 104
    entries := [{ entryId := 0, known := true, lo := 0, hi := 8 }]
    arms := flattenBackedgeTree witnessBackedgeTree
    cryptosafe := false }

theorem witness_nested_tree_certified :
    refineGuardedPhi witnessLoopFromTree = some (0, 16) := by decide

theorem witness_nested_tree_safe :
    LoopSafeI62 witnessLoopFromTree 0 16 :=
  refineGuardedPhi_sound witness_nested_tree_certified

end ZedVerify.GuardedPhiMultiArmInductSound

/-! ============================================================================
    Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.GuardedPhiMultiArmInductSound.flattenBackedgeTree_step_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GuardedPhiMultiArmInductSound.flattenBackedgeTree_step_iff

/-- info: 'ZedVerify.GuardedPhiMultiArmInductSound.armPreservesBounds_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GuardedPhiMultiArmInductSound.armPreservesBounds_sound

/-- info: 'ZedVerify.GuardedPhiMultiArmInductSound.refineGuardedPhi_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GuardedPhiMultiArmInductSound.refineGuardedPhi_sound

/-- info: 'ZedVerify.GuardedPhiMultiArmInductSound.refineGuardedPhi_usedNn_global_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GuardedPhiMultiArmInductSound.refineGuardedPhi_usedNn_global_closure

/-- info: 'ZedVerify.GuardedPhiMultiArmInductSound.refineGuardedPhi_usedHi_global_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GuardedPhiMultiArmInductSound.refineGuardedPhi_usedHi_global_closure

/-- info: 'ZedVerify.GuardedPhiMultiArmInductSound.elidedAccess_eq_checkedAccess_on_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GuardedPhiMultiArmInductSound.elidedAccess_eq_checkedAccess_on_trace

/-- info: 'ZedVerify.GuardedPhiMultiArmInductSound.neg_ctrl_used_nn_violated_by_sibling_reset_arm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GuardedPhiMultiArmInductSound.neg_ctrl_used_nn_violated_by_sibling_reset_arm

/-- info: 'ZedVerify.GuardedPhiMultiArmInductSound.neg_ctrl_cross_arm_nn_hi_coupling_reflection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GuardedPhiMultiArmInductSound.neg_ctrl_cross_arm_nn_hi_coupling_reflection

/-- info: 'ZedVerify.GuardedPhiMultiArmInductSound.neg_ctrl_unclosed_elision_causes_ub' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.GuardedPhiMultiArmInductSound.neg_ctrl_unclosed_elision_causes_ub

/-- info: 'ZedVerify.GuardedPhiMultiArmInductSound.witness_halve_inc_certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GuardedPhiMultiArmInductSound.witness_halve_inc_certified
