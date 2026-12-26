/-
  Wave 60 — Stage 1 S61 Cross-Module Imported Function Return Range & Constant
  Value Propagation Soundness (Zero `is_imp_opaque` Bypass)
  (`verify/lean/Stage1S61ImportedRangeSound.lean`).

  IMPORTANT SCOPE STATEMENT:
  This file is a formal soundness proof about a self-contained Lean 4 model of
  the Zed compiler Stage 1 static range-checking pass (`CLAUDE_AUDIT S61`).

  Formalizes `CLAUDE_AUDIT S61` CRITICAL across
  `zed/selfhost/stage1_driver/static_range_check.zed`,
  `zed/selfhost/stage1_driver/static_range_check_env.zed`,
  `zed/selfhost/stage1_driver/static_range_check_stmt.zed`,
  `zed/selfhost/stage1_driver/static_range_eval.zed`, and
  `zed/selfhost/stage1_driver/static_range_eval_ext.zed`:
  1. Extended integer interval domain `RangeMeta` (`⊥`, closed `[lo..=hi]`,
     half-open `[lo..+∞)` / `(-∞..=hi]`, and unbounded `⊤`), matching Zed's
     `StaticTypeMeta` (`has_range`, `lo_open`, `hi_open`, `range_lo`, `range_hi`)
     plus `@unreachable`, with decidable subtyping, lattice `join`/`meet`, and
     sound interval arithmetic (`add`, `sub`, `neg`, `min`, `max`, `abs`, `clamp`).
  2. Multi-module import signature tables (`ImportSig`), concrete cross-module
     runtime semantics (`ConcreteWorld`), module linking, overloaded return-range
     joining, and cycle-safe fuel-bounded transitive re-export resolution that
     fails closed to `⊤` on missing symbols or import cycles.
  3. Flow-sensitive local range environments (`LocalEnv`), guard comparison
     narrowing (`<`, `<=`, `>`, `>=`, `==`, `!=`, `&&`, `||`, `!`) including
     comparisons against imported constants and imported function calls, and
     contradiction detection (`@unreachable`).
  4. Structurally recursive fail-closed abstract evaluator (`evalRangeS61`) and
     strict range checker (`checkRangeS61`) covering literals, locals, imported
     constants, imported function calls, imported struct fields, arithmetic,
     range-preserving builtins, `if`/`else`, `let` bindings, `else` failure
     fallbacks, and `match` expressions — with ZERO `is_imp_opaque`,
     `is_imp_leaf`, `@imp:`, `@imp_lo:`, or `@imp_hi:` bypasses.
  5. End-to-end soundness theorems (`evalRangeS61_sound`, `checkRangeS61_sound`,
     `checkArrIndexS61_safe`), fail-closed rejection theorems for unannotated
     imported functions/constants and open bounds, plus formal unsoundness
     counterexamples for the pre-S61 bypass model and positive executable
     cross-module witnesses.

  Zero-trust verification: pure Lean 4 `Init` only (0 external imports), zero
  `Classical.choice`, zero `sorryAx`, verified with
  `lean --trust=0 -DwarningAsError=true` and `leanchecker --fresh`.
-/

namespace ZedVerify.Stage1S61ImportedRangeSound

/-! ## 1. Extended Integer Interval Domain (`RangeMeta`) and Subtyping -/

/-- Extended integer interval metadata faithfully modeling Zed's `StaticTypeMeta`:
    - `bot`: unreachable / empty set of integers (`@unreachable` or contradictory guard).
    - `bounded lo hi`: `{ x : Int | (∀ a, lo = some a → a ≤ x) ∧ (∀ b, hi = some b → x ≤ b) }`.
      `lo = none` models `lo_open = true` (`-∞`); `hi = none` models `hi_open = true` (`+∞`). -/
inductive RangeMeta where
  | bot
  | bounded (lo hi : Option Int)
  deriving DecidableEq, Repr

namespace RangeMeta

/-- Unbounded integer metadata (`⊤`): no proven lower or upper bound. -/
def top : RangeMeta := .bounded none none

/-- Closed integer interval `[lo..=hi]`. -/
def closed (lo hi : Int) : RangeMeta := .bounded (some lo) (some hi)

/-- Exact singleton constant `[k..=k]`. -/
def singleton (k : Int) : RangeMeta := .bounded (some k) (some k)

/-- Lower-bounded half-open interval `[lo..+∞)`. -/
def atLeast (lo : Int) : RangeMeta := .bounded (some lo) none

/-- Upper-bounded half-open interval `(-∞..=hi]`. -/
def atMost (hi : Int) : RangeMeta := .bounded none (some hi)

/-- Canonical normalization: collapses inverted closed bounds `lo > hi` to `bot`. -/
def normalize : RangeMeta → RangeMeta
  | .bot => .bot
  | .bounded (some a) (some b) => if a ≤ b then .bounded (some a) (some b) else .bot
  | .bounded lo hi => .bounded lo hi

/-- Lower-bound satisfaction predicate: `none` imposes no lower bound. -/
def loSat : Option Int → Int → Prop
  | none, _ => True
  | some a, x => a ≤ x

/-- Upper-bound satisfaction predicate: `none` imposes no upper bound. -/
def hiSat : Option Int → Int → Prop
  | none, _ => True
  | some b, x => x ≤ b

/-- Concrete membership semantics `x ∈ m`. -/
def mem : RangeMeta → Int → Prop
  | .bot, _ => False
  | .bounded lo hi, x => loSat lo x ∧ hiSat hi x

/-- Lower-bound entailment: `lo1` is at least as tight as `lo2`. -/
def loSub : Option Int → Option Int → Prop
  | _, none => True
  | none, some _ => False
  | some a1, some a2 => a2 ≤ a1

/-- Upper-bound entailment: `hi1` is at least as tight as `hi2`. -/
def hiSub : Option Int → Option Int → Prop
  | _, none => True
  | none, some _ => False
  | some b1, some b2 => b1 ≤ b2

/-- Decidable lower-bound entailment. -/
def loSubBool : Option Int → Option Int → Bool
  | _, none => true
  | none, some _ => false
  | some a1, some a2 => decide (a2 ≤ a1)

/-- Decidable upper-bound entailment. -/
def hiSubBool : Option Int → Option Int → Bool
  | _, none => true
  | none, some _ => false
  | some b1, some b2 => decide (b1 ≤ b2)

/-- Strict range subtyping `m1 ⊑ m2` (models `meta_in_range` without `@imp_lo`/`@imp_hi`). -/
def SubRange : RangeMeta → RangeMeta → Prop
  | .bot, _ => True
  | .bounded _ _, .bot => False
  | .bounded lo1 hi1, .bounded lo2 hi2 => loSub lo1 lo2 ∧ hiSub hi1 hi2

/-- Decidable strict range subtyping check. -/
def subRangeBool : RangeMeta → RangeMeta → Bool
  | .bot, _ => true
  | .bounded _ _, .bot => false
  | .bounded lo1 hi1, .bounded lo2 hi2 => loSubBool lo1 lo2 && hiSubBool hi1 hi2

theorem loSubBool_iff (lo1 lo2 : Option Int) :
    loSubBool lo1 lo2 = true ↔ loSub lo1 lo2 := by
  cases lo1 <;> cases lo2 <;> simp [loSubBool, loSub]

theorem hiSubBool_iff (hi1 hi2 : Option Int) :
    hiSubBool hi1 hi2 = true ↔ hiSub hi1 hi2 := by
  cases hi1 <;> cases hi2 <;> simp [hiSubBool, hiSub]

/-- Theorem 1: Decidable `subRangeBool` reflects propositional `SubRange`. -/
theorem subRangeBool_iff (m1 m2 : RangeMeta) :
    subRangeBool m1 m2 = true ↔ SubRange m1 m2 := by
  cases m1 with
  | bot => simp [subRangeBool, SubRange]
  | bounded lo1 hi1 =>
    cases m2 with
    | bot => simp [subRangeBool, SubRange]
    | bounded lo2 hi2 =>
      simp [subRangeBool, SubRange, Bool.and_eq_true, loSubBool_iff, hiSubBool_iff]

theorem loSub_refl (lo : Option Int) : loSub lo lo := by
  cases lo with
  | none => trivial
  | some a => exact Int.le_refl a

theorem hiSub_refl (hi : Option Int) : hiSub hi hi := by
  cases hi with
  | none => trivial
  | some b => exact Int.le_refl b

/-- Theorem 2: `SubRange` is reflexive. -/
theorem subRange_refl (m : RangeMeta) : SubRange m m := by
  cases m with
  | bot => trivial
  | bounded lo hi => exact ⟨loSub_refl lo, hiSub_refl hi⟩

theorem loSub_trans {lo1 lo2 lo3 : Option Int}
    (h12 : loSub lo1 lo2) (h23 : loSub lo2 lo3) : loSub lo1 lo3 := by
  cases lo1 <;> cases lo2 <;> cases lo3 <;> simp [loSub] at h12 h23 ⊢
  exact Int.le_trans h23 h12

theorem hiSub_trans {hi1 hi2 hi3 : Option Int}
    (h12 : hiSub hi1 hi2) (h23 : hiSub hi2 hi3) : hiSub hi1 hi3 := by
  cases hi1 <;> cases hi2 <;> cases hi3 <;> simp [hiSub] at h12 h23 ⊢
  exact Int.le_trans h12 h23

/-- Theorem 3: `SubRange` is transitive. -/
theorem subRange_trans {m1 m2 m3 : RangeMeta}
    (h12 : SubRange m1 m2) (h23 : SubRange m2 m3) : SubRange m1 m3 := by
  cases m1 with
  | bot => trivial
  | bounded lo1 hi1 =>
    cases m2 with
    | bot => cases h12
    | bounded lo2 hi2 =>
      cases m3 with
      | bot => cases h23
      | bounded lo3 hi3 =>
        exact ⟨loSub_trans h12.1 h23.1, hiSub_trans h12.2 h23.2⟩

theorem loSub_sound {lo1 lo2 : Option Int} {x : Int}
    (hsub : loSub lo1 lo2) (hx : loSat lo1 x) : loSat lo2 x := by
  cases lo1 <;> cases lo2 <;> simp [loSub, loSat] at hsub hx ⊢
  exact Int.le_trans hsub hx

theorem hiSub_sound {hi1 hi2 : Option Int} {x : Int}
    (hsub : hiSub hi1 hi2) (hx : hiSat hi1 x) : hiSat hi2 x := by
  cases hi1 <;> cases hi2 <;> simp [hiSub, hiSat] at hsub hx ⊢
  exact Int.le_trans hx hsub

/-- Theorem 4: Semantic subsumption soundness for `SubRange`. -/
theorem subRange_sound {m1 m2 : RangeMeta} {x : Int}
    (hsub : SubRange m1 m2) (hx : m1.mem x) : m2.mem x := by
  cases m1 with
  | bot => cases hx
  | bounded lo1 hi1 =>
    cases m2 with
    | bot => cases hsub
    | bounded lo2 hi2 =>
      exact ⟨loSub_sound hsub.1 hx.1, hiSub_sound hsub.2 hx.2⟩

/-- Theorem 5: `top` contains every integer. -/
theorem mem_top (x : Int) : top.mem x := ⟨trivial, trivial⟩

/-- Theorem 6: `singleton k` contains `x` iff `x = k`. -/
theorem mem_singleton_iff (k x : Int) : (singleton k).mem x ↔ x = k := by
  simp only [singleton, mem, loSat, hiSat]
  constructor
  · intro ⟨h1, h2⟩; exact Int.le_antisymm h2 h1
  · intro h; subst h; exact ⟨Int.le_refl _, Int.le_refl _⟩

/-- Theorem 7: `normalize` preserves exact integer membership. -/
theorem mem_normalize_iff (m : RangeMeta) (x : Int) :
    m.normalize.mem x ↔ m.mem x := by
  cases m with
  | bot => simp [normalize, mem]
  | bounded lo hi =>
    cases lo with
    | none => simp [normalize, mem]
    | some a =>
      cases hi with
      | none => simp [normalize, mem]
      | some b =>
        simp only [normalize]
        split
        · rfl
        · rename_i hnot
          simp only [mem, loSat, hiSat]
          constructor
          · intro hf; cases hf
          · intro ⟨hax, hxb⟩; exact hnot (Int.le_trans hax hxb)

/-- Theorem 8: `top` never subtypes any closed finite target `[lo..=hi]`. -/
theorem top_not_sub_closed (lo hi : Int) :
    subRangeBool top (closed lo hi) = false := by
  simp [top, closed, subRangeBool, loSubBool]

/-- Theorem 9: Half-open lower-only `[lo..+∞)` never subtypes a closed target `[tlo..=thi]`. -/
theorem atLeast_not_sub_closed (lo tlo thi : Int) :
    subRangeBool (atLeast lo) (closed tlo thi) = false := by
  simp [atLeast, closed, subRangeBool, hiSubBool]

/-- Theorem 10: Half-open upper-only `(-∞..=hi]` never subtypes a closed target `[tlo..=thi]`. -/
theorem atMost_not_sub_closed (hi tlo thi : Int) :
    subRangeBool (atMost hi) (closed tlo thi) = false := by
  simp [atMost, closed, subRangeBool, loSubBool]

/-! ## 2. Lattice Operations (`join`, `meet`) and Interval Arithmetic -/

/-- Option lower-bound join (`min`, with `none` = `-∞` absorbing). -/
def loJoin : Option Int → Option Int → Option Int
  | some a, some b => some (min a b)
  | _, _ => none

/-- Option upper-bound join (`max`, with `none` = `+∞` absorbing). -/
def hiJoin : Option Int → Option Int → Option Int
  | some a, some b => some (max a b)
  | _, _ => none

/-- Option lower-bound meet (`max`, tightening lower bound). -/
def loMeet : Option Int → Option Int → Option Int
  | none, b => b
  | a, none => a
  | some a, some b => some (max a b)

/-- Option upper-bound meet (`min`, tightening upper bound). -/
def hiMeet : Option Int → Option Int → Option Int
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

/-- Lattice join (over-approximating union of two intervals). -/
def join : RangeMeta → RangeMeta → RangeMeta
  | .bot, m => m
  | m, .bot => m
  | .bounded lo1 hi1, .bounded lo2 hi2 => .bounded (loJoin lo1 lo2) (hiJoin hi1 hi2)

/-- Lattice meet (exact intersection of two intervals, normalized to `bot` if empty). -/
def meet : RangeMeta → RangeMeta → RangeMeta
  | .bot, _ => .bot
  | _, .bot => .bot
  | .bounded lo1 hi1, .bounded lo2 hi2 =>
    normalize (.bounded (loMeet lo1 lo2) (hiMeet hi1 hi2))

theorem loJoin_sound_left (lo1 lo2 : Option Int) {x : Int} (hx : loSat lo1 x) :
    loSat (loJoin lo1 lo2) x := by
  cases lo1 <;> cases lo2 <;> simp [loJoin, loSat] at hx ⊢
  exact Int.le_trans (Int.min_le_left _ _) hx

theorem loJoin_sound_right (lo1 lo2 : Option Int) {x : Int} (hx : loSat lo2 x) :
    loSat (loJoin lo1 lo2) x := by
  cases lo1 <;> cases lo2 <;> simp [loJoin, loSat] at hx ⊢
  exact Int.le_trans (Int.min_le_right _ _) hx

theorem hiJoin_sound_left (hi1 hi2 : Option Int) {x : Int} (hx : hiSat hi1 x) :
    hiSat (hiJoin hi1 hi2) x := by
  cases hi1 <;> cases hi2 <;> simp [hiJoin, hiSat] at hx ⊢
  exact Int.le_trans hx (Int.le_max_left _ _)

theorem hiJoin_sound_right (hi1 hi2 : Option Int) {x : Int} (hx : hiSat hi2 x) :
    hiSat (hiJoin hi1 hi2) x := by
  cases hi1 <;> cases hi2 <;> simp [hiJoin, hiSat] at hx ⊢
  exact Int.le_trans hx (Int.le_max_right _ _)

/-- Theorem 11: Left soundness of `join`. -/
theorem join_sound_left (m1 m2 : RangeMeta) {x : Int} (hx : m1.mem x) :
    (m1.join m2).mem x := by
  cases m1 with
  | bot => cases hx
  | bounded lo1 hi1 =>
    cases m2 with
    | bot => exact hx
    | bounded lo2 hi2 =>
      exact ⟨loJoin_sound_left lo1 lo2 hx.1, hiJoin_sound_left hi1 hi2 hx.2⟩

/-- Theorem 12: Right soundness of `join`. -/
theorem join_sound_right (m1 m2 : RangeMeta) {x : Int} (hx : m2.mem x) :
    (m1.join m2).mem x := by
  cases m1 with
  | bot => exact hx
  | bounded lo1 hi1 =>
    cases m2 with
    | bot => cases hx
    | bounded lo2 hi2 =>
      exact ⟨loJoin_sound_right lo1 lo2 hx.1, hiJoin_sound_right hi1 hi2 hx.2⟩

/-- Theorem 13: Joining with `top` absorbs to `top` (fail-closed over-approximation). -/
theorem join_top_left (m : RangeMeta) (x : Int) :
    (top.join m).mem x := by
  cases m with
  | bot => exact mem_top x
  | bounded lo hi => simp [top, join, loJoin, hiJoin, mem, loSat, hiSat]

theorem loMeet_sound (lo1 lo2 : Option Int) {x : Int}
    (h1 : loSat lo1 x) (h2 : loSat lo2 x) : loSat (loMeet lo1 lo2) x := by
  cases lo1 <;> cases lo2 <;> simp [loMeet, loSat] at h1 h2 ⊢ <;> omega

theorem hiMeet_sound (hi1 hi2 : Option Int) {x : Int}
    (h1 : hiSat hi1 x) (h2 : hiSat hi2 x) : hiSat (hiMeet hi1 hi2) x := by
  cases hi1 <;> cases hi2 <;> simp [hiMeet, hiSat] at h1 h2 ⊢ <;> omega

/-- Theorem 14: Soundness of `meet` (preserves every integer in both operands). -/
theorem meet_sound (m1 m2 : RangeMeta) {x : Int}
    (h1 : m1.mem x) (h2 : m2.mem x) : (m1.meet m2).mem x := by
  cases m1 with
  | bot => cases h1
  | bounded lo1 hi1 =>
    cases m2 with
    | bot => cases h2
    | bounded lo2 hi2 =>
      rw [meet, mem_normalize_iff]
      exact ⟨loMeet_sound lo1 lo2 h1.1 h2.1, hiMeet_sound hi1 hi2 h1.2 h2.2⟩

/-- Option addition: `some a + some b = some (a + b)`, otherwise `none`. -/
def optAdd : Option Int → Option Int → Option Int
  | some a, some b => some (a + b)
  | _, _ => none

/-- Option subtraction: `some a - some b = some (a - b)`, otherwise `none`. -/
def optSub : Option Int → Option Int → Option Int
  | some a, some b => some (a - b)
  | _, _ => none

/-- Option negation: `-(some a) = some (-a)`, `-none = none`. -/
def optNeg : Option Int → Option Int
  | some a => some (-a)
  | none => none

/-- Abstract negation on `RangeMeta`. -/
def neg : RangeMeta → RangeMeta
  | .bot => .bot
  | .bounded lo hi => .bounded (optNeg hi) (optNeg lo)

/-- Abstract addition on `RangeMeta`. -/
def add : RangeMeta → RangeMeta → RangeMeta
  | .bot, _ => .bot
  | _, .bot => .bot
  | .bounded lo1 hi1, .bounded lo2 hi2 => .bounded (optAdd lo1 lo2) (optAdd hi1 hi2)

/-- Abstract subtraction on `RangeMeta`. -/
def sub : RangeMeta → RangeMeta → RangeMeta
  | .bot, _ => .bot
  | _, .bot => .bot
  | .bounded lo1 hi1, .bounded lo2 hi2 => .bounded (optSub lo1 hi2) (optSub hi1 lo2)

/-- Abstract `min(a, b)` on `RangeMeta`. -/
def minRange : RangeMeta → RangeMeta → RangeMeta
  | .bot, _ => .bot
  | _, .bot => .bot
  | .bounded lo1 hi1, .bounded lo2 hi2 => .bounded (loJoin lo1 lo2) (hiMeet hi1 hi2)

/-- Abstract `max(a, b)` on `RangeMeta`. -/
def maxRange : RangeMeta → RangeMeta → RangeMeta
  | .bot, _ => .bot
  | _, .bot => .bot
  | .bounded lo1 hi1, .bounded lo2 hi2 => .bounded (loMeet lo1 lo2) (hiJoin hi1 hi2)

/-- Concrete integer absolute value returning `Int`. -/
def intAbs (x : Int) : Int := if x < 0 then -x else x

/-- Abstract `abs(x)` on `RangeMeta`. Always yields lower bound `≥ 0`. -/
def absRange : RangeMeta → RangeMeta
  | .bot => .bot
  | .bounded (some a) (some b) =>
    let hi := max (intAbs a) (intAbs b)
    let lo := if a ≥ 0 then a else if b ≤ 0 then -b else 0
    .bounded (some lo) (some hi)
  | .bounded (some a) none =>
    if a ≥ 0 then .bounded (some a) none else .bounded (some 0) none
  | .bounded none (some b) =>
    if b ≤ 0 then .bounded (some (-b)) none else .bounded (some 0) none
  | .bounded none none => .bounded (some 0) none

/-- Concrete `clamp(x, lo, hi) = max(lo, min(x, hi))`. -/
def intClamp (x lo hi : Int) : Int := max lo (min x hi)

/-- Abstract `clamp(x, lo, hi)` on `RangeMeta`: equals `maxRange lo (minRange x hi)`. -/
def clampRange (mx mlo mhi : RangeMeta) : RangeMeta :=
  maxRange mlo (minRange mx mhi)

/-- Theorem 15: Soundness of abstract negation. -/
theorem neg_sound {m : RangeMeta} {x : Int} (hx : m.mem x) : m.neg.mem (-x) := by
  cases m with
  | bot => cases hx
  | bounded lo hi =>
    obtain ⟨hlo, hhi⟩ := hx
    constructor
    · cases hi <;> simp [optNeg, loSat, hiSat] at hhi ⊢; omega
    · cases lo <;> simp [optNeg, loSat, hiSat] at hlo ⊢; omega

/-- Theorem 16: Soundness of abstract addition. -/
theorem add_sound {m1 m2 : RangeMeta} {x y : Int}
    (hx : m1.mem x) (hy : m2.mem y) : (m1.add m2).mem (x + y) := by
  cases m1 with
  | bot => cases hx
  | bounded lo1 hi1 =>
    cases m2 with
    | bot => cases hy
    | bounded lo2 hi2 =>
      obtain ⟨hlo1, hhi1⟩ := hx
      obtain ⟨hlo2, hhi2⟩ := hy
      constructor
      · cases lo1 <;> cases lo2 <;> simp [optAdd, loSat] at hlo1 hlo2 ⊢; omega
      · cases hi1 <;> cases hi2 <;> simp [optAdd, hiSat] at hhi1 hhi2 ⊢; omega

/-- Theorem 17: Soundness of abstract subtraction. -/
theorem sub_sound {m1 m2 : RangeMeta} {x y : Int}
    (hx : m1.mem x) (hy : m2.mem y) : (m1.sub m2).mem (x - y) := by
  cases m1 with
  | bot => cases hx
  | bounded lo1 hi1 =>
    cases m2 with
    | bot => cases hy
    | bounded lo2 hi2 =>
      obtain ⟨hlo1, hhi1⟩ := hx
      obtain ⟨hlo2, hhi2⟩ := hy
      constructor
      · cases lo1 <;> cases hi2 <;> simp [optSub, loSat, hiSat] at hlo1 hhi2 ⊢; omega
      · cases hi1 <;> cases lo2 <;> simp [optSub, loSat, hiSat] at hhi1 hlo2 ⊢; omega

/-- Theorem 18: Soundness of abstract `min`. -/
theorem minRange_sound {m1 m2 : RangeMeta} {x y : Int}
    (hx : m1.mem x) (hy : m2.mem y) : (m1.minRange m2).mem (min x y) := by
  cases m1 with
  | bot => cases hx
  | bounded lo1 hi1 =>
    cases m2 with
    | bot => cases hy
    | bounded lo2 hi2 =>
      obtain ⟨hlo1, hhi1⟩ := hx
      obtain ⟨hlo2, hhi2⟩ := hy
      constructor
      · cases lo1 <;> cases lo2 <;> simp [loJoin, loSat] at hlo1 hlo2 ⊢; omega
      · cases hi1 <;> cases hi2 <;> simp [hiMeet, hiSat] at hhi1 hhi2 ⊢ <;> omega

/-- Theorem 19: Soundness of abstract `max`. -/
theorem maxRange_sound {m1 m2 : RangeMeta} {x y : Int}
    (hx : m1.mem x) (hy : m2.mem y) : (m1.maxRange m2).mem (max x y) := by
  cases m1 with
  | bot => cases hx
  | bounded lo1 hi1 =>
    cases m2 with
    | bot => cases hy
    | bounded lo2 hi2 =>
      obtain ⟨hlo1, hhi1⟩ := hx
      obtain ⟨hlo2, hhi2⟩ := hy
      constructor
      · cases lo1 <;> cases lo2 <;> simp [loMeet, loSat] at hlo1 hlo2 ⊢ <;> omega
      · cases hi1 <;> cases hi2 <;> simp [hiJoin, hiSat] at hhi1 hhi2 ⊢; omega

/-- Theorem 20: Soundness of abstract `abs` (fully constructive, zero `Classical.choice`). -/
theorem absRange_sound {m : RangeMeta} {x : Int} (hx : m.mem x) :
    m.absRange.mem (intAbs x) := by
  cases m with
  | bot => cases hx
  | bounded lo hi =>
    obtain ⟨hlo, hhi⟩ := hx
    cases lo with
    | none =>
      cases hi with
      | none =>
        refine ⟨?_, trivial⟩
        simp only [loSat, intAbs]
        split <;> omega
      | some b =>
        simp only [absRange]
        split
        · refine ⟨?_, trivial⟩
          simp only [loSat, hiSat, intAbs] at hhi ⊢
          split <;> omega
        · refine ⟨?_, trivial⟩
          simp only [loSat, hiSat, intAbs] at hhi ⊢
          split <;> omega
    | some a =>
      cases hi with
      | none =>
        simp only [absRange]
        split
        · refine ⟨?_, trivial⟩
          simp only [loSat, intAbs] at hlo ⊢
          split <;> omega
        · refine ⟨?_, trivial⟩
          simp only [loSat, intAbs] at hlo ⊢
          split <;> omega
      | some b =>
        simp only [absRange, mem, loSat, hiSat, intAbs] at hlo hhi ⊢
        constructor
        · split
          · split <;> omega
          · split
            · split <;> omega
            · split <;> omega
        · split <;> split <;> split <;> omega

/-- Theorem 21: Soundness of abstract `clamp`. -/
theorem clampRange_sound {mx mlo mhi : RangeMeta} {x lo hi : Int}
    (hx : mx.mem x) (hlo : mlo.mem lo) (hhi : mhi.mem hi) :
    (clampRange mx mlo mhi).mem (intClamp x lo hi) :=
  maxRange_sound hlo (minRange_sound hx hhi)

end RangeMeta

/-! ## 3. Cross-Module Import Signatures, Linking, Overloads & Re-Exports -/

abbrev ModId := Nat
abbrev SymId := Nat
abbrev VarId := Nat

/-- Cross-module static range signature propagated into a caller's `RangeCtx`.
    Missing or unannotated imported symbols MUST map to `RangeMeta.top` (fail-closed). -/
structure ImportSig where
  constMeta : ModId → SymId → RangeMeta
  fnRetMeta : ModId → SymId → RangeMeta
  fieldMeta : ModId → SymId → RangeMeta

/-- Concrete cross-module runtime world providing actual constant values,
    function behaviors, and struct field accessors. -/
structure ConcreteWorld where
  constVal : ModId → SymId → Int
  fnEval   : ModId → SymId → List Int → Int
  fieldVal : ModId → SymId → Int → Int

/-- Soundness invariant relating an `ImportSig` to a `ConcreteWorld`:
    every imported constant, function return, and struct field respects its
    propagated `RangeMeta`. -/
def WorldSound (sig : ImportSig) (w : ConcreteWorld) : Prop :=
  (∀ m c, (sig.constMeta m c).mem (w.constVal m c)) ∧
  (∀ m f args, (sig.fnRetMeta m f).mem (w.fnEval m f args)) ∧
  (∀ m fld recv, (sig.fieldMeta m fld).mem (w.fieldVal m fld recv))

/-- Empty (fail-closed) import signature where every cross-module symbol is `top`. -/
def ImportSig.empty : ImportSig :=
  { constMeta := fun _ _ => .top
    fnRetMeta := fun _ _ => .top
    fieldMeta := fun _ _ => .top }

/-- Theorem 22: The empty fail-closed signature is sound for every concrete world. -/
theorem empty_worldSound (w : ConcreteWorld) : WorldSound ImportSig.empty w :=
  ⟨fun _ _ => RangeMeta.mem_top _,
   fun _ _ _ => RangeMeta.mem_top _,
   fun _ _ _ => RangeMeta.mem_top _⟩

/-- Export declaration kinds in a compiled module interface. -/
inductive ExportEntry where
  | constExact (k : Int)
  | constBounded (r : RangeMeta)
  | fnReturn (r : RangeMeta)
  | fnOverloads (rs : List RangeMeta)
  | fieldRange (r : RangeMeta)
  | reexportConst (targetMod : ModId) (targetSym : SymId)
  | reexportFn (targetMod : ModId) (targetSym : SymId)
  deriving DecidableEq, Repr

/-- Overloaded function return-range join: empty overload list fails closed to `top`. -/
def joinOverloadRanges : List RangeMeta → RangeMeta
  | [] => .top
  | [r] => r
  | r :: rs => r.join (joinOverloadRanges rs)

/-- Theorem 23: If any overload's return range contains `v`, `joinOverloadRanges` contains `v`. -/
theorem joinOverloadRanges_sound {rs : List RangeMeta} {r : RangeMeta} {v : Int}
    (hmem : r ∈ rs) (hv : r.mem v) : (joinOverloadRanges rs).mem v := by
  induction rs with
  | nil => cases hmem
  | cons hd tl ih =>
    cases tl with
    | nil =>
      simp only [List.mem_singleton] at hmem
      subst hmem
      exact hv
    | cons hd2 tl2 =>
      simp only [joinOverloadRanges]
      cases hmem with
      | head => exact RangeMeta.join_sound_left r _ hv
      | tail _ htail => exact RangeMeta.join_sound_right hd _ (ih htail)

/-- Look up an exported entry in a module table. -/
def lookupExport (tbl : List (ModId × SymId × ExportEntry)) (m : ModId) (s : SymId) :
    Option ExportEntry :=
  match tbl with
  | [] => none
  | (m', s', e) :: rest =>
    if m' == m && s' == s then some e else lookupExport rest m s

/-- Fuel-bounded transitive constant re-export resolution.
    Cycles or missing symbols exhaust fuel or hit `none` and fail closed to `RangeMeta.top`. -/
def resolveConstMeta (tbl : List (ModId × SymId × ExportEntry)) :
    Nat → ModId → SymId → RangeMeta
  | 0, _, _ => .top
  | fuel + 1, m, s =>
    match lookupExport tbl m s with
    | some (.constExact k) => .singleton k
    | some (.constBounded r) => r
    | some (.reexportConst tm ts) => resolveConstMeta tbl fuel tm ts
    | _ => .top

/-- Fuel-bounded transitive function return-range re-export resolution.
    Cycles or missing symbols fail closed to `RangeMeta.top`. -/
def resolveFnRetMeta (tbl : List (ModId × SymId × ExportEntry)) :
    Nat → ModId → SymId → RangeMeta
  | 0, _, _ => .top
  | fuel + 1, m, s =>
    match lookupExport tbl m s with
    | some (.fnReturn r) => r
    | some (.fnOverloads rs) => joinOverloadRanges rs
    | some (.reexportFn tm ts) => resolveFnRetMeta tbl fuel tm ts
    | _ => .top

/-- Direct struct field range lookup; missing entries fail closed to `RangeMeta.top`. -/
def resolveFieldMeta (tbl : List (ModId × SymId × ExportEntry)) (m : ModId) (s : SymId) :
    RangeMeta :=
  match lookupExport tbl m s with
  | some (.fieldRange r) => r
  | _ => .top

/-- Build a complete `ImportSig` from a linked module export table with fuel `fuel`. -/
def buildImportSig (tbl : List (ModId × SymId × ExportEntry)) (fuel : Nat) : ImportSig :=
  { constMeta := resolveConstMeta tbl fuel
    fnRetMeta := resolveFnRetMeta tbl fuel
    fieldMeta := resolveFieldMeta tbl }

/-- Module-table soundness contract: every exported entry in `tbl` is honored by `w`. -/
def ExportTableSound (tbl : List (ModId × SymId × ExportEntry)) (w : ConcreteWorld) : Prop :=
  ∀ m s e, lookupExport tbl m s = some e →
    match e with
    | .constExact k => w.constVal m s = k
    | .constBounded r => r.mem (w.constVal m s)
    | .fnReturn r => ∀ args, r.mem (w.fnEval m s args)
    | .fnOverloads rs => ∀ args, ∃ r ∈ rs, r.mem (w.fnEval m s args)
    | .fieldRange r => ∀ recv, r.mem (w.fieldVal m s recv)
    | .reexportConst tm ts => w.constVal m s = w.constVal tm ts
    | .reexportFn tm ts => ∀ args, w.fnEval m s args = w.fnEval tm ts args

/-- Theorem 24: Fuel-bounded transitive constant resolution is sound for any fuel. -/
theorem resolveConstMeta_sound {tbl : List (ModId × SymId × ExportEntry)} {w : ConcreteWorld}
    (htbl : ExportTableSound tbl w) (fuel : Nat) (m : ModId) (s : SymId) :
    (resolveConstMeta tbl fuel m s).mem (w.constVal m s) := by
  induction fuel generalizing m s with
  | zero => exact RangeMeta.mem_top _
  | succ n ih =>
    simp only [resolveConstMeta]
    cases h : lookupExport tbl m s with
    | none => exact RangeMeta.mem_top _
    | some e =>
      have he := htbl m s e h
      cases e with
      | constExact k =>
        rw [RangeMeta.mem_singleton_iff]
        exact he
      | constBounded r => exact he
      | fnReturn _ => exact RangeMeta.mem_top _
      | fnOverloads _ => exact RangeMeta.mem_top _
      | fieldRange _ => exact RangeMeta.mem_top _
      | reexportConst tm ts =>
        rw [he]
        exact ih tm ts
      | reexportFn _ _ => exact RangeMeta.mem_top _

/-- Theorem 25: Fuel-bounded transitive function return-range resolution is sound. -/
theorem resolveFnRetMeta_sound {tbl : List (ModId × SymId × ExportEntry)} {w : ConcreteWorld}
    (htbl : ExportTableSound tbl w) (fuel : Nat) (m : ModId) (s : SymId) (args : List Int) :
    (resolveFnRetMeta tbl fuel m s).mem (w.fnEval m s args) := by
  induction fuel generalizing m s with
  | zero => exact RangeMeta.mem_top _
  | succ n ih =>
    simp only [resolveFnRetMeta]
    cases h : lookupExport tbl m s with
    | none => exact RangeMeta.mem_top _
    | some e =>
      have he := htbl m s e h
      cases e with
      | constExact _ => exact RangeMeta.mem_top _
      | constBounded _ => exact RangeMeta.mem_top _
      | fnReturn r => exact he args
      | fnOverloads rs =>
        obtain ⟨r, hmem, hval⟩ := he args
        exact joinOverloadRanges_sound hmem hval
      | fieldRange _ => exact RangeMeta.mem_top _
      | reexportConst _ _ => exact RangeMeta.mem_top _
      | reexportFn tm ts =>
        rw [he args]
        exact ih tm ts

/-- Theorem 26: Field range resolution is sound. -/
theorem resolveFieldMeta_sound {tbl : List (ModId × SymId × ExportEntry)} {w : ConcreteWorld}
    (htbl : ExportTableSound tbl w) (m : ModId) (s : SymId) (recv : Int) :
    (resolveFieldMeta tbl m s).mem (w.fieldVal m s recv) := by
  simp only [resolveFieldMeta]
  cases h : lookupExport tbl m s with
  | none => exact RangeMeta.mem_top _
  | some e =>
    have he := htbl m s e h
    cases e with
    | fieldRange r => exact he recv
    | _ => exact RangeMeta.mem_top _

/-- Theorem 27: `buildImportSig` produces a sound `ImportSig` from any sound export table. -/
theorem buildImportSig_sound {tbl : List (ModId × SymId × ExportEntry)} {w : ConcreteWorld}
    (htbl : ExportTableSound tbl w) (fuel : Nat) :
    WorldSound (buildImportSig tbl fuel) w :=
  ⟨resolveConstMeta_sound htbl fuel,
   resolveFnRetMeta_sound htbl fuel,
   resolveFieldMeta_sound htbl⟩

/-- Linking two verified `ImportSig`s by overriding module `m0` with `sigMod`. -/
def linkModuleSig (base sigMod : ImportSig) (m0 : ModId) : ImportSig :=
  { constMeta := fun m s => if m == m0 then sigMod.constMeta m s else base.constMeta m s
    fnRetMeta := fun m s => if m == m0 then sigMod.fnRetMeta m s else base.fnRetMeta m s
    fieldMeta := fun m s => if m == m0 then sigMod.fieldMeta m s else base.fieldMeta m s }

/-- Theorem 28: Module linking preserves `WorldSound`. -/
theorem linkModuleSig_sound {base sigMod : ImportSig} {w : ConcreteWorld} {m0 : ModId}
    (hb : WorldSound base w) (hm : WorldSound sigMod w) :
    WorldSound (linkModuleSig base sigMod m0) w := by
  refine ⟨?_, ?_, ?_⟩
  · intro m c; simp only [linkModuleSig]; split; exact hm.1 m c; exact hb.1 m c
  · intro m f args; simp only [linkModuleSig]; split; exact hm.2.1 m f args; exact hb.2.1 m f args
  · intro m fld recv; simp only [linkModuleSig]; split; exact hm.2.2 m fld recv; exact hb.2.2 m fld recv

/-! ## 4. Local Environment, Comparison Guard Narrowing, and `@unreachable` -/

/-- Local flow-sensitive range environment.
    Notice: ZERO `@imp:`, `@imp_lo:`, `@imp_hi:`, or `@imp_ty:` escape flags! -/
structure LocalEnv where
  unreachable : Bool
  vars : List (VarId × RangeMeta)
  deriving DecidableEq, Repr

namespace LocalEnv

def empty : LocalEnv := { unreachable := false, vars := [] }

def mkUnreachable (env : LocalEnv) : LocalEnv := { env with unreachable := true }

def lookupList (v : VarId) : List (VarId × RangeMeta) → RangeMeta
  | [] => .top
  | (x, m) :: rest => if x == v then m else lookupList v rest

def lookup (env : LocalEnv) (v : VarId) : RangeMeta :=
  if env.unreachable then .bot else lookupList v env.vars

/-- Bind variable `v` to `m`; if `m` normalizes to `bot`, marks the environment unreachable. -/
def bind (env : LocalEnv) (v : VarId) (m : RangeMeta) : LocalEnv :=
  match m.normalize with
  | .bot => { env with unreachable := true }
  | mn => { env with vars := (v, mn) :: env.vars }

/-- Clear variable `v` to `top` (unbounded), e.g., when a binding has unknown RHS. -/
def clear (env : LocalEnv) (v : VarId) : LocalEnv :=
  { env with vars := (v, .top) :: env.vars }

/-- Concrete valuation satisfaction: `env` is reachable and every variable satisfies its `RangeMeta`. -/
def sat (env : LocalEnv) (σ : VarId → Int) : Prop :=
  env.unreachable = false ∧ ∀ v, (lookupList v env.vars).mem (σ v)

/-- Theorem 29: Empty environment is satisfied by every valuation. -/
theorem empty_sat (σ : VarId → Int) : LocalEnv.empty.sat σ :=
  ⟨rfl, fun _ => RangeMeta.mem_top _⟩

/-- Theorem 30: If `env.sat σ`, then `(env.lookup v).mem (σ v)`. -/
theorem lookup_sound {env : LocalEnv} {σ : VarId → Int} (hsat : env.sat σ) (v : VarId) :
    (env.lookup v).mem (σ v) := by
  simp only [lookup, hsat.1]
  exact hsat.2 v

/-- Theorem 31: Updating `v` with a sound `RangeMeta` preserves `LocalEnv.sat` (constructive). -/
theorem bind_sound {env : LocalEnv} {σ : VarId → Int} {v : VarId} {m : RangeMeta} {val : Int}
    (hsat : env.sat σ) (hval : m.mem val) :
    (env.bind v m).sat (fun x => if x == v then val else σ x) := by
  have hnorm : m.normalize.mem val := (RangeMeta.mem_normalize_iff m val).mpr hval
  unfold bind
  cases hn : m.normalize with
  | bot =>
    rw [hn] at hnorm
    cases hnorm
  | bounded lo hi =>
    rw [hn] at hnorm
    refine ⟨hsat.1, ?_⟩
    intro u
    unfold lookupList
    cases huv : (v == u) with
    | true =>
      have hveq : v = u := Nat.eq_of_beq_eq_true huv
      subst hveq
      simp only [huv, ↓reduceIte]
      exact hnorm
    | false =>
      have hne : (u == v) = false := by
        cases h : (u == v) with
        | false => rfl
        | true =>
          have hueq : u = v := Nat.eq_of_beq_eq_true h
          subst hueq
          rw [h] at huv
          cases huv
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact hsat.2 u

/-- Theorem 32: Refining an existing variable `v` in-place preserves `LocalEnv.sat` for the same `σ`. -/
theorem refine_sound {env : LocalEnv} {σ : VarId → Int} {v : VarId} {m : RangeMeta}
    (hsat : env.sat σ) (hval : m.mem (σ v)) :
    (env.bind v m).sat σ := by
  have h := bind_sound (v := v) (val := σ v) hsat hval
  have hfn : (fun x => if x == v then σ v else σ x) = σ := by
    funext x
    cases hxv : (x == v) with
    | true =>
      have heq : x = v := Nat.eq_of_beq_eq_true hxv
      subst heq
      rfl
    | false => rfl
  rw [hfn] at h
  exact h

end LocalEnv

/-- Comparison operators for branch/guard narrowing. -/
inductive CmpOp where
  | lt | le | gt | ge | eq | ne
  deriving DecidableEq, Repr

namespace CmpOp

def negate : CmpOp → CmpOp
  | .lt => .ge
  | .le => .gt
  | .gt => .le
  | .ge => .lt
  | .eq => .ne
  | .ne => .eq

def swap : CmpOp → CmpOp
  | .lt => .gt
  | .le => .ge
  | .gt => .lt
  | .ge => .le
  | .eq => .eq
  | .ne => .ne

/-- Fully constructive boolean comparison on `Int` using primitive `Int` predicates. -/
def eval : CmpOp → Int → Int → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (b < a)
  | .ge, a, b => decide (b ≤ a)
  | .eq, a, b => decide (a = b)
  | .ne, a, b => !(decide (a = b))

/-- Theorem 33: `CmpOp.negate` reflects boolean negation (constructive). -/
theorem eval_negate (op : CmpOp) (a b : Int) :
    op.negate.eval a b = !(op.eval a b) := by
  cases op with
  | lt =>
    simp only [negate, eval]
    cases h1 : decide (a < b) <;> cases h2 : decide (b ≤ a) <;> simp_all <;> omega
  | le =>
    simp only [negate, eval]
    cases h1 : decide (a ≤ b) <;> cases h2 : decide (b < a) <;> simp_all <;> omega
  | gt =>
    simp only [negate, eval]
    cases h1 : decide (b < a) <;> cases h2 : decide (a ≤ b) <;> simp_all <;> omega
  | ge =>
    simp only [negate, eval]
    cases h1 : decide (b ≤ a) <;> cases h2 : decide (a < b) <;> simp_all <;> omega
  | eq =>
    simp only [negate, eval]
  | ne =>
    simp only [negate, eval, Bool.not_not]

/-- Theorem 34: `CmpOp.swap` flips operand order (constructive). -/
theorem eval_swap (op : CmpOp) (a b : Int) :
    op.swap.eval b a = op.eval a b := by
  cases op with
  | lt => rfl
  | le => rfl
  | gt => rfl
  | ge => rfl
  | eq =>
    simp only [swap, eval]
    cases h : decide (b = a) with
    | true =>
      have heq : b = a := of_decide_eq_true h
      subst heq; simp
    | false =>
      cases h2 : decide (a = b) with
      | false => rfl
      | true =>
        have heq : a = b := of_decide_eq_true h2
        subst heq; simp at h
  | ne =>
    simp only [swap, eval]
    cases h : decide (b = a) with
    | true =>
      have heq : b = a := of_decide_eq_true h
      subst heq; simp
    | false =>
      cases h2 : decide (a = b) with
      | false => rfl
      | true =>
        have heq : a = b := of_decide_eq_true h2
        subst heq; simp at h

end CmpOp

/-- Compute the range constraint implied on `x` by `x <op> y` when `y ∈ rhs`. -/
def guardBoundForOp (op : CmpOp) (rhs : RangeMeta) : RangeMeta :=
  match rhs with
  | .bot => .bot
  | .bounded rlo rhi =>
    match op with
    | .lt => match rhi with | some b => .atMost (b - 1) | none => .top
    | .le => match rhi with | some b => .atMost b       | none => .top
    | .gt => match rlo with | some a => .atLeast (a + 1) | none => .top
    | .ge => match rlo with | some a => .atLeast a       | none => .top
    | .eq => .bounded rlo rhi
    | .ne => .top

/-- Narrow `cur` using `x <op> y` where `y ∈ rhs`.
    Also handles `x != k` when `cur` is `[k..=k]` (yielding `bot`),
    or when `k` equals a closed endpoint (tightening by 1). -/
def narrowMetaByCmp (cur : RangeMeta) (op : CmpOp) (rhs : RangeMeta) : RangeMeta :=
  match op, cur, rhs with
  | .ne, .bounded (some a) (some b), .bounded (some k) (some k') =>
    if decide (k = k') then
      if decide (a = k) && decide (b = k) then .bot
      else if decide (a = k) then RangeMeta.normalize (.bounded (some (a + 1)) (some b))
      else if decide (b = k) then RangeMeta.normalize (.bounded (some a) (some (b - 1)))
      else RangeMeta.normalize (.bounded (some a) (some b))
    else cur.meet (guardBoundForOp op rhs)
  | _, _, _ => cur.meet (guardBoundForOp op rhs)

/-- Theorem 35: `guardBoundForOp` is sound for all comparison operators and open/closed bounds. -/
theorem guardBoundForOp_sound {op : CmpOp} {rhs : RangeMeta} {x y : Int}
    (hy : rhs.mem y) (hcmp : op.eval x y = true) :
    (guardBoundForOp op rhs).mem x := by
  cases rhs with
  | bot => cases hy
  | bounded rlo rhi =>
    obtain ⟨hlo, hhi⟩ := hy
    cases op with
    | lt =>
      have hlt : x < y := of_decide_eq_true hcmp
      cases rhi with
      | none => exact RangeMeta.mem_top x
      | some b =>
        simp only [guardBoundForOp, RangeMeta.atMost, RangeMeta.mem, RangeMeta.loSat, RangeMeta.hiSat] at hhi ⊢
        exact ⟨trivial, by omega⟩
    | le =>
      have hle : x ≤ y := of_decide_eq_true hcmp
      cases rhi with
      | none => exact RangeMeta.mem_top x
      | some b =>
        simp only [guardBoundForOp, RangeMeta.atMost, RangeMeta.mem, RangeMeta.loSat, RangeMeta.hiSat] at hhi ⊢
        exact ⟨trivial, by omega⟩
    | gt =>
      have hgt : y < x := of_decide_eq_true hcmp
      cases rlo with
      | none => exact RangeMeta.mem_top x
      | some a =>
        simp only [guardBoundForOp, RangeMeta.atLeast, RangeMeta.mem, RangeMeta.loSat, RangeMeta.hiSat] at hlo ⊢
        exact ⟨by omega, trivial⟩
    | ge =>
      have hge : y ≤ x := of_decide_eq_true hcmp
      cases rlo with
      | none => exact RangeMeta.mem_top x
      | some a =>
        simp only [guardBoundForOp, RangeMeta.atLeast, RangeMeta.mem, RangeMeta.loSat, RangeMeta.hiSat] at hlo ⊢
        exact ⟨by omega, trivial⟩
    | eq =>
      have heq : x = y := of_decide_eq_true hcmp
      subst heq
      exact ⟨hlo, hhi⟩
    | ne => exact RangeMeta.mem_top x

/-- Theorem 36: `narrowMetaByCmp` is sound (fully constructive). -/
theorem narrowMetaByCmp_sound {cur rhs : RangeMeta} {op : CmpOp} {x y : Int}
    (hx : cur.mem x) (hy : rhs.mem y) (hcmp : op.eval x y = true) :
    (narrowMetaByCmp cur op rhs).mem x := by
  cases op with
  | ne =>
    cases cur with
    | bot => cases hx
    | bounded clo chi =>
      cases clo with
      | none => exact RangeMeta.meet_sound _ _ hx (guardBoundForOp_sound hy hcmp)
      | some a =>
        cases chi with
        | none => exact RangeMeta.meet_sound _ _ hx (guardBoundForOp_sound hy hcmp)
        | some b =>
          cases rhs with
          | bot => cases hy
          | bounded rlo rhi =>
            cases rlo with
            | none => exact RangeMeta.meet_sound _ _ hx (guardBoundForOp_sound hy hcmp)
            | some k =>
              cases rhi with
              | none => exact RangeMeta.meet_sound _ _ hx (guardBoundForOp_sound hy hcmp)
              | some k' =>
                simp only [narrowMetaByCmp]
                cases hkk : decide (k = k') with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact RangeMeta.meet_sound _ _ hx (guardBoundForOp_sound hy hcmp)
                | true =>
                  simp only [↓reduceIte]
                  have hkeq : k = k' := of_decide_eq_true hkk
                  subst hkeq
                  have hyk : y = k := Int.le_antisymm hy.2 hy.1
                  have hxne : x ≠ k := by
                    intro hxk
                    subst hxk
                    subst hyk
                    simp [CmpOp.eval] at hcmp
                  obtain ⟨hax, hxb⟩ := hx
                  cases hak : decide (a = k) with
                  | true =>
                    have haeq : a = k := of_decide_eq_true hak
                    cases hbk : decide (b = k) with
                    | true =>
                      have hbeq : b = k := of_decide_eq_true hbk
                      subst haeq; subst hbeq
                      exact absurd (Int.le_antisymm hxb hax) hxne
                    | false =>
                      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                      rw [RangeMeta.mem_normalize_iff]
                      have hlt : a < x := by
                        cases hltb : decide (a < x) with
                        | true => exact of_decide_eq_true hltb
                        | false =>
                          have hxa : x ≤ a := Int.not_lt.mp (of_decide_eq_false hltb)
                          exact absurd (haeq ▸ Int.le_antisymm hxa hax) hxne
                      exact ⟨Int.add_one_le_iff.mpr hlt, hxb⟩
                  | false =>
                    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                    cases hbk : decide (b = k) with
                    | true =>
                      have hbeq : b = k := of_decide_eq_true hbk
                      simp only [↓reduceIte]
                      rw [RangeMeta.mem_normalize_iff]
                      have hlt : x < b := by
                        cases hltb : decide (x < b) with
                        | true => exact of_decide_eq_true hltb
                        | false =>
                          have hbx : b ≤ x := Int.not_lt.mp (of_decide_eq_false hltb)
                          exact absurd (hbeq ▸ Int.le_antisymm hxb hbx) hxne
                      exact ⟨hax, Int.le_sub_one_iff.mpr hlt⟩
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [RangeMeta.mem_normalize_iff]
                      exact ⟨hax, hxb⟩
  | lt => exact RangeMeta.meet_sound _ _ hx (guardBoundForOp_sound hy hcmp)
  | le => exact RangeMeta.meet_sound _ _ hx (guardBoundForOp_sound hy hcmp)
  | gt => exact RangeMeta.meet_sound _ _ hx (guardBoundForOp_sound hy hcmp)
  | ge => exact RangeMeta.meet_sound _ _ hx (guardBoundForOp_sound hy hcmp)
  | eq => exact RangeMeta.meet_sound _ _ hx (guardBoundForOp_sound hy hcmp)

/-! ## 5. Structurally Recursive Expression & Condition AST, Concrete Semantics, and Evaluator -/

mutual
/-- Boolean guard conditions supporting comparisons against arbitrary expressions
    (including imported constants and imported function calls), negation, `&&`, and `||`. -/
inductive Cond where
  | boolLit (b : Bool)
  | cmp (op : CmpOp) (lhs rhs : Expr)
  | not (c : Cond)
  | and (c1 c2 : Cond)
  | or (c1 c2 : Cond)
  deriving Repr

/-- Stage 1 integer expression AST covering local variables, cross-module imported
    constants, imported function calls, imported struct fields, arithmetic,
    range-preserving builtins, control flow (`if`/`else`, `let`, `else` fallback, `match`). -/
inductive Expr where
  | intLit (k : Int)
  | var (v : VarId)
  | impConst (m : ModId) (c : SymId)
  | impCall (m : ModId) (f : SymId) (args : ExprList)
  | impField (m : ModId) (fld : SymId) (recv : Expr)
  | neg (e : Expr)
  | add (e1 e2 : Expr)
  | sub (e1 e2 : Expr)
  | builtinMin (e1 e2 : Expr)
  | builtinMax (e1 e2 : Expr)
  | builtinAbs (e : Expr)
  | builtinClamp (e lo hi : Expr)
  | ite (c : Cond) (t f : Expr)
  | letBind (v : VarId) (rhs body : Expr)
  | elseFallback (primary fallback : Expr)
  | matchInt (scrut : Expr) (arms : MatchArms) (defaultArm : Expr)
  deriving Repr

/-- Mutual inductive argument list for structural recursion (zero `WellFounded.fix`). -/
inductive ExprList where
  | nil
  | cons (head : Expr) (tail : ExprList)
  deriving Repr

/-- Mutual inductive `match` arm list for structural recursion (zero `WellFounded.fix`). -/
inductive MatchArms where
  | nil
  | cons (pat : Int) (body : Expr) (rest : MatchArms)
  deriving Repr
end

/-- Failure-choice oracle for `elseFallback`: `true` takes `primary`, `false` takes `fallback`. -/
abbrev FallbackChoice := Bool

mutual
/-- Concrete big-step evaluation of a boolean condition (structurally recursive). -/
def evalCond (w : ConcreteWorld) (σ : VarId → Int) (fb : FallbackChoice) : Cond → Bool
  | .boolLit b => b
  | .cmp op lhs rhs => op.eval (evalExpr w σ fb lhs) (evalExpr w σ fb rhs)
  | .not inner => !(evalCond w σ fb inner)
  | .and c1 c2 => evalCond w σ fb c1 && evalCond w σ fb c2
  | .or c1 c2 => evalCond w σ fb c1 || evalCond w σ fb c2

/-- Concrete big-step evaluation of an expression (structurally recursive). -/
def evalExpr (w : ConcreteWorld) (σ : VarId → Int) (fb : FallbackChoice) : Expr → Int
  | .intLit k => k
  | .var v => σ v
  | .impConst m c => w.constVal m c
  | .impCall m f args => w.fnEval m f (evalExprList w σ fb args)
  | .impField m fld recv => w.fieldVal m fld (evalExpr w σ fb recv)
  | .neg e1 => -(evalExpr w σ fb e1)
  | .add e1 e2 => evalExpr w σ fb e1 + evalExpr w σ fb e2
  | .sub e1 e2 => evalExpr w σ fb e1 - evalExpr w σ fb e2
  | .builtinMin e1 e2 => min (evalExpr w σ fb e1) (evalExpr w σ fb e2)
  | .builtinMax e1 e2 => max (evalExpr w σ fb e1) (evalExpr w σ fb e2)
  | .builtinAbs e1 => RangeMeta.intAbs (evalExpr w σ fb e1)
  | .builtinClamp e1 lo hi =>
    RangeMeta.intClamp (evalExpr w σ fb e1) (evalExpr w σ fb lo) (evalExpr w σ fb hi)
  | .ite c t f =>
    if evalCond w σ fb c then evalExpr w σ fb t else evalExpr w σ fb f
  | .letBind v rhs body =>
    let rv := evalExpr w σ fb rhs
    evalExpr w (fun x => if x == v then rv else σ x) fb body
  | .elseFallback primary fallback =>
    if fb then evalExpr w σ fb primary else evalExpr w σ fb fallback
  | .matchInt scrut arms defaultArm =>
    match evalMatchArms w σ fb (evalExpr w σ fb scrut) arms with
    | some v => v
    | none => evalExpr w σ fb defaultArm

/-- Concrete evaluation of argument lists (structurally recursive). -/
def evalExprList (w : ConcreteWorld) (σ : VarId → Int) (fb : FallbackChoice) :
    ExprList → List Int
  | .nil => []
  | .cons e rest => evalExpr w σ fb e :: evalExprList w σ fb rest

/-- Concrete evaluation of integer `match` arms: returns `some v` if an arm matched,
    or `none` to fall through to `defaultArm` (structurally recursive). -/
def evalMatchArms (w : ConcreteWorld) (σ : VarId → Int) (fb : FallbackChoice)
    (sv : Int) : MatchArms → Option Int
  | .nil => none
  | .cons pat body rest =>
    if decide (sv = pat) then some (evalExpr w σ fb body) else evalMatchArms w σ fb sv rest
end

mutual
/-- Narrow `LocalEnv` assuming condition `c` evaluates to `truth` (structurally recursive).
    Uses `evalRangeS61` so comparisons against imported constants (e.g., `i < lib.BUF_LEN`)
    and annotated imported function calls propagate exact bounds soundly! -/
def narrowEnvS61 (sig : ImportSig) (env : LocalEnv) : Cond → Bool → LocalEnv
  | .boolLit b, truth =>
    if env.unreachable then env else if b != truth then env.mkUnreachable else env
  | .not inner, truth =>
    if env.unreachable then env else narrowEnvS61 sig env inner (!truth)
  | .and c1 c2, truth =>
    if env.unreachable then env
    else if truth then
      let env1 := narrowEnvS61 sig env c1 true
      narrowEnvS61 sig env1 c2 true
    else env
  | .or c1 c2, truth =>
    if env.unreachable then env
    else if !truth then
      let env1 := narrowEnvS61 sig env c1 false
      narrowEnvS61 sig env1 c2 false
    else env
  | .cmp op lhs rhs, truth =>
    if env.unreachable then env
    else
      let effOp := if truth then op else op.negate
      let rMeta := evalRangeS61 sig env rhs
      let lMeta := evalRangeS61 sig env lhs
      let env1 := match lhs with
        | .var v => env.bind v (narrowMetaByCmp (env.lookup v) effOp rMeta)
        | _ => env
      match rhs with
      | .var v => env1.bind v (narrowMetaByCmp (env1.lookup v) effOp.swap lMeta)
      | _ => env1

/-- S61 Fail-Closed Abstract Range Evaluator (100% structurally recursive, zero `Classical.choice`).
    Propagates exact cross-module ranges from `sig.constMeta`, `sig.fnRetMeta`, and
    `sig.fieldMeta`. Unannotated or missing imported symbols evaluate to `RangeMeta.top`
    with ZERO bypass flags. -/
def evalRangeS61 (sig : ImportSig) (env : LocalEnv) : Expr → RangeMeta
  | .intLit k => if env.unreachable then .bot else .singleton k
  | .var v => if env.unreachable then .bot else env.lookup v
  | .impConst m c => if env.unreachable then .bot else sig.constMeta m c
  | .impCall m f _ => if env.unreachable then .bot else sig.fnRetMeta m f
  | .impField m fld _ => if env.unreachable then .bot else sig.fieldMeta m fld
  | .neg e1 => if env.unreachable then .bot else (evalRangeS61 sig env e1).neg
  | .add e1 e2 =>
    if env.unreachable then .bot else (evalRangeS61 sig env e1).add (evalRangeS61 sig env e2)
  | .sub e1 e2 =>
    if env.unreachable then .bot else (evalRangeS61 sig env e1).sub (evalRangeS61 sig env e2)
  | .builtinMin e1 e2 =>
    if env.unreachable then .bot else (evalRangeS61 sig env e1).minRange (evalRangeS61 sig env e2)
  | .builtinMax e1 e2 =>
    if env.unreachable then .bot else (evalRangeS61 sig env e1).maxRange (evalRangeS61 sig env e2)
  | .builtinAbs e1 =>
    if env.unreachable then .bot else (evalRangeS61 sig env e1).absRange
  | .builtinClamp e1 lo hi =>
    if env.unreachable then .bot
    else RangeMeta.clampRange
      (evalRangeS61 sig env e1)
      (evalRangeS61 sig env lo)
      (evalRangeS61 sig env hi)
  | .ite c t f =>
    if env.unreachable then .bot
    else
      let rt := evalRangeS61 sig (narrowEnvS61 sig env c true) t
      let rf := evalRangeS61 sig (narrowEnvS61 sig env c false) f
      rt.join rf
  | .letBind v rhs body =>
    if env.unreachable then .bot
    else
      let rm := evalRangeS61 sig env rhs
      evalRangeS61 sig (env.bind v rm) body
  | .elseFallback primary fallback =>
    if env.unreachable then .bot
    else (evalRangeS61 sig env primary).join (evalRangeS61 sig env fallback)
  | .matchInt scrut arms defaultArm =>
    if env.unreachable then .bot
    else
      let (rArms, envRem) := evalMatchRangeS61 sig env scrut arms
      rArms.join (evalRangeS61 sig envRem defaultArm)

/-- Abstract range evaluation across `match` arms, returning `(joinedArmsRange, residualEnv)`
    where `residualEnv` narrows out all unmatched arm patterns when `scrut` is a local var. -/
def evalMatchRangeS61 (sig : ImportSig) (env : LocalEnv) (scrut : Expr) :
    MatchArms → RangeMeta × LocalEnv
  | .nil => (.bot, env)
  | .cons pat body rest =>
    let envArm := match scrut with
      | .var v => env.bind v (narrowMetaByCmp (env.lookup v) .eq (.singleton pat))
      | _ => env
    let envNext := match scrut with
      | .var v => env.bind v (narrowMetaByCmp (env.lookup v) .ne (.singleton pat))
      | _ => env
    let rArm := evalRangeS61 sig envArm body
    let (rRest, envRem) := evalMatchRangeS61 sig envNext scrut rest
    (rArm.join rRest, envRem)
end

/-- Theorem 37 (Mutual Soundness of `narrowEnvS61`, `evalRangeS61`, and `evalMatchRangeS61`):
    Under a sound cross-module `ImportSig` and a satisfied `LocalEnv`, guard narrowing
    preserves environment satisfaction and abstract range evaluation soundly
    over-approximates concrete execution (100% constructive, zero `Classical.choice`). -/
theorem evalRangeS61_mutual_sound {sig : ImportSig} {w : ConcreteWorld}
    (hw : WorldSound sig w) (fb : FallbackChoice) :
    (∀ (c : Cond) (env : LocalEnv) (σ : VarId → Int) (truth : Bool),
      env.sat σ → evalCond w σ fb c = truth → (narrowEnvS61 sig env c truth).sat σ) ∧
    (∀ (e : Expr) (env : LocalEnv) (σ : VarId → Int),
      env.sat σ → (evalRangeS61 sig env e).mem (evalExpr w σ fb e)) ∧
    (∀ (arms : MatchArms) (scrut : Expr) (env : LocalEnv) (σ : VarId → Int),
      env.sat σ →
      match evalMatchArms w σ fb (evalExpr w σ fb scrut) arms with
      | some v => (evalMatchRangeS61 sig env scrut arms).1.mem v
      | none => (evalMatchRangeS61 sig env scrut arms).2.sat σ) := by
  have aux : ∀ (n : Nat),
      (∀ (c : Cond) (env : LocalEnv) (σ : VarId → Int) (truth : Bool),
        sizeOf c ≤ n → env.sat σ → evalCond w σ fb c = truth →
        (narrowEnvS61 sig env c truth).sat σ) ∧
      (∀ (e : Expr) (env : LocalEnv) (σ : VarId → Int),
        sizeOf e ≤ n → env.sat σ → (evalRangeS61 sig env e).mem (evalExpr w σ fb e)) ∧
      (∀ (arms : MatchArms) (scrut : Expr) (env : LocalEnv) (σ : VarId → Int),
        sizeOf arms ≤ n → env.sat σ →
        match evalMatchArms w σ fb (evalExpr w σ fb scrut) arms with
        | some v => (evalMatchRangeS61 sig env scrut arms).1.mem v
        | none => (evalMatchRangeS61 sig env scrut arms).2.sat σ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro c _ _ _ hle; cases c <;> simp at hle
      · intro e _ _ hle; cases e <;> simp at hle
      · intro arms _ _ _ hle; cases arms <;> simp at hle
    | succ k ih =>
      obtain ⟨ihCond, ihEval, ihMatch⟩ := ih
      have hEval : ∀ (e : Expr) (env : LocalEnv) (σ : VarId → Int),
          sizeOf e ≤ k + 1 → env.sat σ →
          (evalRangeS61 sig env e).mem (evalExpr w σ fb e) := by
        intro e env σ hle hsat
        cases e with
        | intLit val =>
          simp only [evalRangeS61, evalExpr, hsat.1, Bool.false_eq_true, ↓reduceIte,
            RangeMeta.mem_singleton_iff]
        | var v =>
          simp only [evalRangeS61, evalExpr, hsat.1, Bool.false_eq_true, ↓reduceIte]
          exact LocalEnv.lookup_sound hsat v
        | impConst m c =>
          simp only [evalRangeS61, evalExpr, hsat.1, Bool.false_eq_true, ↓reduceIte]
          exact hw.1 m c
        | impCall m f args =>
          simp only [evalRangeS61, evalExpr, hsat.1, Bool.false_eq_true, ↓reduceIte]
          exact hw.2.1 m f _
        | impField m fld recv =>
          simp only [evalRangeS61, evalExpr, hsat.1, Bool.false_eq_true, ↓reduceIte]
          exact hw.2.2 m fld _
        | neg e1 =>
          simp only [evalRangeS61, evalExpr, hsat.1, Bool.false_eq_true, ↓reduceIte]
          exact RangeMeta.neg_sound (ihEval e1 env σ (by simp at hle; omega) hsat)
        | add e1 e2 =>
          simp only [evalRangeS61, evalExpr, hsat.1, Bool.false_eq_true, ↓reduceIte]
          exact RangeMeta.add_sound
            (ihEval e1 env σ (by simp at hle; omega) hsat)
            (ihEval e2 env σ (by simp at hle; omega) hsat)
        | sub e1 e2 =>
          simp only [evalRangeS61, evalExpr, hsat.1, Bool.false_eq_true, ↓reduceIte]
          exact RangeMeta.sub_sound
            (ihEval e1 env σ (by simp at hle; omega) hsat)
            (ihEval e2 env σ (by simp at hle; omega) hsat)
        | builtinMin e1 e2 =>
          simp only [evalRangeS61, evalExpr, hsat.1, Bool.false_eq_true, ↓reduceIte]
          exact RangeMeta.minRange_sound
            (ihEval e1 env σ (by simp at hle; omega) hsat)
            (ihEval e2 env σ (by simp at hle; omega) hsat)
        | builtinMax e1 e2 =>
          simp only [evalRangeS61, evalExpr, hsat.1, Bool.false_eq_true, ↓reduceIte]
          exact RangeMeta.maxRange_sound
            (ihEval e1 env σ (by simp at hle; omega) hsat)
            (ihEval e2 env σ (by simp at hle; omega) hsat)
        | builtinAbs e1 =>
          simp only [evalRangeS61, evalExpr, hsat.1, Bool.false_eq_true, ↓reduceIte]
          exact RangeMeta.absRange_sound (ihEval e1 env σ (by simp at hle; omega) hsat)
        | builtinClamp e1 lo hi =>
          simp only [evalRangeS61, evalExpr, hsat.1, Bool.false_eq_true, ↓reduceIte]
          exact RangeMeta.clampRange_sound
            (ihEval e1 env σ (by simp at hle; omega) hsat)
            (ihEval lo env σ (by simp at hle; omega) hsat)
            (ihEval hi env σ (by simp at hle; omega) hsat)
        | ite c t f =>
          simp only [evalRangeS61, evalExpr, hsat.1, Bool.false_eq_true, ↓reduceIte]
          cases hc : evalCond w σ fb c with
          | true =>
            have hsatT := ihCond c env σ true (by simp at hle; omega) hsat hc
            have ht := ihEval t (narrowEnvS61 sig env c true) σ (by simp at hle; omega) hsatT
            exact RangeMeta.join_sound_left _ _ ht
          | false =>
            have hsatF := ihCond c env σ false (by simp at hle; omega) hsat hc
            have hf := ihEval f (narrowEnvS61 sig env c false) σ (by simp at hle; omega) hsatF
            exact RangeMeta.join_sound_right _ _ hf
        | letBind v rhs body =>
          simp only [evalRangeS61, evalExpr, hsat.1, Bool.false_eq_true, ↓reduceIte]
          have hrhs := ihEval rhs env σ (by simp at hle; omega) hsat
          have hsat' := LocalEnv.bind_sound (v := v) hsat hrhs
          exact ihEval body (env.bind v (evalRangeS61 sig env rhs)) _ (by simp at hle; omega) hsat'
        | elseFallback p flb =>
          simp only [evalRangeS61, evalExpr, hsat.1, Bool.false_eq_true, ↓reduceIte]
          cases fb with
          | true =>
            exact RangeMeta.join_sound_left _ _ (ihEval p env σ (by simp at hle; omega) hsat)
          | false =>
            exact RangeMeta.join_sound_right _ _ (ihEval flb env σ (by simp at hle; omega) hsat)
        | matchInt scrut arms defaultArm =>
          simp only [evalRangeS61, evalExpr, hsat.1, Bool.false_eq_true, ↓reduceIte]
          have hm := ihMatch arms scrut env σ (by simp at hle; omega) hsat
          cases hma : evalMatchArms w σ fb (evalExpr w σ fb scrut) arms with
          | some v =>
            rw [hma] at hm
            exact RangeMeta.join_sound_left _ _ hm
          | none =>
            rw [hma] at hm
            exact RangeMeta.join_sound_right _ _ (ihEval defaultArm _ σ (by simp at hle; omega) hm)
      have hCond : ∀ (c : Cond) (env : LocalEnv) (σ : VarId → Int) (truth : Bool),
          sizeOf c ≤ k + 1 → env.sat σ → evalCond w σ fb c = truth →
          (narrowEnvS61 sig env c truth).sat σ := by
        intro c env σ truth hle hsat hc
        cases c with
        | boolLit b =>
          simp only [evalCond] at hc
          subst hc
          simp only [narrowEnvS61, hsat.1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact hsat
        | not inner =>
          simp only [evalCond] at hc
          simp only [narrowEnvS61, hsat.1, Bool.false_eq_true, ↓reduceIte]
          have hinner : evalCond w σ fb inner = !truth := by
            cases truth <;> cases h : evalCond w σ fb inner <;> simp [h] at hc ⊢
          exact ihCond inner env σ (!truth) (by simp at hle; omega) hsat hinner
        | and c1 c2 =>
          simp only [narrowEnvS61, hsat.1, Bool.false_eq_true, ↓reduceIte]
          cases truth with
          | false => exact hsat
          | true =>
            simp only [evalCond, Bool.and_eq_true] at hc
            have hsat1 := ihCond c1 env σ true (by simp at hle; omega) hsat hc.1
            exact ihCond c2 _ σ true (by simp at hle; omega) hsat1 hc.2
        | or c1 c2 =>
          simp only [narrowEnvS61, hsat.1, Bool.false_eq_true, ↓reduceIte]
          cases truth with
          | true => exact hsat
          | false =>
            simp only [evalCond, Bool.or_eq_false_iff] at hc
            have hsat1 := ihCond c1 env σ false (by simp at hle; omega) hsat hc.1
            exact ihCond c2 _ σ false (by simp at hle; omega) hsat1 hc.2
        | cmp op lhs rhs =>
          simp only [narrowEnvS61, hsat.1, Bool.false_eq_true, ↓reduceIte]
          simp only [evalCond] at hc
          have heff : (if truth then op else op.negate).eval
              (evalExpr w σ fb lhs) (evalExpr w σ fb rhs) = true := by
            cases truth with
            | true => exact hc
            | false => simp [CmpOp.eval_negate, hc]
          have hrMeta := ihEval rhs env σ (by simp at hle; omega) hsat
          have hlMeta := ihEval lhs env σ (by simp at hle; omega) hsat
          have hsat1 : (match lhs with
              | .var v => env.bind v (narrowMetaByCmp (env.lookup v) (if truth then op else op.negate) (evalRangeS61 sig env rhs))
              | _ => env).sat σ := by
            cases lhs with
            | var v =>
              simp only [evalExpr] at heff
              exact LocalEnv.refine_sound hsat
                (narrowMetaByCmp_sound (LocalEnv.lookup_sound hsat v) hrMeta heff)
            | _ => exact hsat
          cases rhs with
          | var v =>
            simp only [evalExpr] at heff
            have hswap : (if truth then op else op.negate).swap.eval (σ v) (evalExpr w σ fb lhs) = true := by
              rw [CmpOp.eval_swap]; exact heff
            exact LocalEnv.refine_sound hsat1
              (narrowMetaByCmp_sound (LocalEnv.lookup_sound hsat1 v) hlMeta hswap)
          | _ => exact hsat1
      have hMatch : ∀ (arms : MatchArms) (scrut : Expr) (env : LocalEnv) (σ : VarId → Int),
          sizeOf arms ≤ k + 1 → env.sat σ →
          match evalMatchArms w σ fb (evalExpr w σ fb scrut) arms with
          | some v => (evalMatchRangeS61 sig env scrut arms).1.mem v
          | none => (evalMatchRangeS61 sig env scrut arms).2.sat σ := by
        intro arms scrut env σ hle hsat
        cases arms with
        | nil =>
          simp only [evalMatchArms, evalMatchRangeS61]
          exact hsat
        | cons pat body rest =>
          simp only [evalMatchArms, evalMatchRangeS61]
          cases hpat : decide (evalExpr w σ fb scrut = pat) with
          | true =>
            simp only [↓reduceIte]
            have hsatArm : (match scrut with
                | .var v => env.bind v (narrowMetaByCmp (env.lookup v) .eq (.singleton pat))
                | _ => env).sat σ := by
              cases scrut with
              | var v =>
                simp only [evalExpr] at hpat
                exact LocalEnv.refine_sound hsat
                  (narrowMetaByCmp_sound (LocalEnv.lookup_sound hsat v)
                    ((RangeMeta.mem_singleton_iff pat pat).mpr rfl) hpat)
              | _ => exact hsat
            have hbody := ihEval body _ σ (by simp at hle; omega) hsatArm
            exact RangeMeta.join_sound_left _ _ hbody
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hsatNext : (match scrut with
                | .var v => env.bind v (narrowMetaByCmp (env.lookup v) .ne (.singleton pat))
                | _ => env).sat σ := by
              cases scrut with
              | var v =>
                simp only [evalExpr] at hpat
                have hcmp : CmpOp.ne.eval (σ v) pat = true := by
                  show (!decide (σ v = pat)) = true; rw [decide_eq_false (of_decide_eq_false hpat)]; rfl
                exact LocalEnv.refine_sound hsat
                  (narrowMetaByCmp_sound (LocalEnv.lookup_sound hsat v)
                    ((RangeMeta.mem_singleton_iff pat pat).mpr rfl) hcmp)
              | _ => exact hsat
            have hrest := ihMatch rest scrut _ σ (by simp at hle; omega) hsatNext
            cases hmr : evalMatchArms w σ fb (evalExpr w σ fb scrut) rest with
            | some v =>
              rw [hmr] at hrest
              exact RangeMeta.join_sound_right _ _ hrest
            | none =>
              rw [hmr] at hrest
              exact hrest
      exact ⟨hCond, hEval, hMatch⟩
  exact ⟨
    fun c env σ t hs hc => (aux (sizeOf c)).1 c env σ t (Nat.le_refl _) hs hc,
    fun e env σ hs => (aux (sizeOf e)).2.1 e env σ (Nat.le_refl _) hs,
    fun arms s env σ hs => (aux (sizeOf arms)).2.2 arms s env σ (Nat.le_refl _) hs
  ⟩

/-- Theorem 38: Direct corollary — `evalRangeS61` is sound. -/
theorem evalRangeS61_sound {sig : ImportSig} {w : ConcreteWorld} {env : LocalEnv}
    {σ : VarId → Int} {fb : FallbackChoice} {e : Expr}
    (hw : WorldSound sig w) (hsat : env.sat σ) :
    (evalRangeS61 sig env e).mem (evalExpr w σ fb e) :=
  (evalRangeS61_mutual_sound hw fb).2.1 e env σ hsat

/-- Theorem 39: Direct corollary — `narrowEnvS61` is sound. -/
theorem narrowEnvS61_sound {sig : ImportSig} {w : ConcreteWorld} {env : LocalEnv}
    {σ : VarId → Int} {fb : FallbackChoice} {c : Cond} {truth : Bool}
    (hw : WorldSound sig w) (hsat : env.sat σ) (hc : evalCond w σ fb c = truth) :
    (narrowEnvS61 sig env c truth).sat σ :=
  (evalRangeS61_mutual_sound hw fb).1 c env σ truth hsat hc

/-! ## 6. Structurally Recursive Strict Range Checker (`checkRangeS61`) & Array-Bounds Safety -/

mutual
/-- S61 Strict Fail-Closed Range Checker (100% structurally recursive, models
    `check_range_node` in `static_range_check.zed` after removing `is_imp_opaque`
    and `@imp_lo`/`@imp_hi`).
    Accepts `e` against `target` ONLY when:
    1. `env.unreachable` holds (dead branch), OR
    2. `evalRangeS61 sig env e ⊑ target` via strict `subRangeBool`, OR
    3. Every reachable branch of `ite`, `letBind`, `elseFallback`, or `matchInt`
       passes `checkRangeS61`.
    All other expressions with unverified ranges FAIL CLOSED (`false`). -/
def checkRangeS61 (sig : ImportSig) (env : LocalEnv) (e : Expr) (target : RangeMeta) : Bool :=
  if env.unreachable then true
  else if (evalRangeS61 sig env e).subRangeBool target then true
  else
    match e with
    | .ite c t f =>
      checkRangeS61 sig (narrowEnvS61 sig env c true) t target &&
      checkRangeS61 sig (narrowEnvS61 sig env c false) f target
    | .letBind v rhs body =>
      checkRangeS61 sig (env.bind v (evalRangeS61 sig env rhs)) body target
    | .elseFallback primary fallback =>
      checkRangeS61 sig env primary target &&
      checkRangeS61 sig env fallback target
    | .matchInt scrut arms defaultArm =>
      let (armsOk, envRem) := checkMatchArmsS61 sig env scrut arms target
      armsOk && checkRangeS61 sig envRem defaultArm target
    | _ => false

/-- Strict fail-closed range checking across every arm of a `match` expression,
    returning `(allArmsOk, residualEnv)`. -/
def checkMatchArmsS61 (sig : ImportSig) (env : LocalEnv) (scrut : Expr) :
    MatchArms → RangeMeta → Bool × LocalEnv
  | .nil, _ => (true, env)
  | .cons pat body rest, target =>
    let envArm := match scrut with
      | .var v => env.bind v (narrowMetaByCmp (env.lookup v) .eq (.singleton pat))
      | _ => env
    let envNext := match scrut with
      | .var v => env.bind v (narrowMetaByCmp (env.lookup v) .ne (.singleton pat))
      | _ => env
    let okArm := checkRangeS61 sig envArm body target
    let (okRest, envRem) := checkMatchArmsS61 sig envNext scrut rest target
    (okArm && okRest, envRem)
end

/-- Theorem 40 (Main S61 Range-Checking Soundness Theorem):
    Every expression accepted by `checkRangeS61` evaluates concretely inside `target`
    for every sound cross-module world, satisfied local environment, and failure choice. -/
theorem checkRangeS61_sound {sig : ImportSig} {w : ConcreteWorld}
    (hw : WorldSound sig w) (fb : FallbackChoice) :
    (∀ (e : Expr) (env : LocalEnv) (σ : VarId → Int) (target : RangeMeta),
      env.sat σ → checkRangeS61 sig env e target = true →
      target.mem (evalExpr w σ fb e)) ∧
    (∀ (arms : MatchArms) (scrut : Expr) (env : LocalEnv) (σ : VarId → Int) (target : RangeMeta),
      env.sat σ → (checkMatchArmsS61 sig env scrut arms target).1 = true →
      match evalMatchArms w σ fb (evalExpr w σ fb scrut) arms with
      | some v => target.mem v
      | none => (checkMatchArmsS61 sig env scrut arms target).2.sat σ) := by
  have aux : ∀ (n : Nat),
      (∀ (e : Expr) (env : LocalEnv) (σ : VarId → Int) (target : RangeMeta),
        sizeOf e ≤ n → env.sat σ → checkRangeS61 sig env e target = true →
        target.mem (evalExpr w σ fb e)) ∧
      (∀ (arms : MatchArms) (scrut : Expr) (env : LocalEnv) (σ : VarId → Int) (target : RangeMeta),
        sizeOf arms ≤ n → env.sat σ → (checkMatchArmsS61 sig env scrut arms target).1 = true →
        match evalMatchArms w σ fb (evalExpr w σ fb scrut) arms with
        | some v => target.mem v
        | none => (checkMatchArmsS61 sig env scrut arms target).2.sat σ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro e _ _ _ hle; cases e <;> simp at hle
      · intro arms _ _ _ _ hle; cases arms <;> simp at hle
    | succ k ih =>
      obtain ⟨ihChk, ihMatchChk⟩ := ih
      have hChk : ∀ (e : Expr) (env : LocalEnv) (σ : VarId → Int) (target : RangeMeta),
          sizeOf e ≤ k + 1 → env.sat σ → checkRangeS61 sig env e target = true →
          target.mem (evalExpr w σ fb e) := by
        intro e env σ target hle hsat hchk
        unfold checkRangeS61 at hchk
        simp only [hsat.1, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hsub : (evalRangeS61 sig env e).subRangeBool target with
        | true =>
          have hsubProp := (RangeMeta.subRangeBool_iff _ _).mp hsub
          exact RangeMeta.subRange_sound hsubProp (evalRangeS61_sound hw hsat)
        | false =>
          simp only [hsub, Bool.false_eq_true, ↓reduceIte] at hchk
          cases e with
          | ite c t f =>
            simp only [Bool.and_eq_true] at hchk
            simp only [evalExpr]
            cases hc : evalCond w σ fb c with
            | true =>
              have hsatT := narrowEnvS61_sound hw hsat hc
              exact ihChk t _ σ target (by simp at hle; omega) hsatT hchk.1
            | false =>
              have hsatF := narrowEnvS61_sound hw hsat hc
              exact ihChk f _ σ target (by simp at hle; omega) hsatF hchk.2
          | letBind v rhs body =>
            simp only [evalExpr]
            have hrhs := evalRangeS61_sound (fb := fb) (e := rhs) hw hsat
            have hsat' := LocalEnv.bind_sound (v := v) hsat hrhs
            exact ihChk body _ _ target (by simp at hle; omega) hsat' hchk
          | elseFallback primary fallback =>
            simp only [Bool.and_eq_true] at hchk
            simp only [evalExpr]
            cases fb with
            | true => exact ihChk primary env σ target (by simp at hle; omega) hsat hchk.1
            | false => exact ihChk fallback env σ target (by simp at hle; omega) hsat hchk.2
          | matchInt scrut arms defaultArm =>
            simp only [Bool.and_eq_true] at hchk
            simp only [evalExpr]
            have hm := ihMatchChk arms scrut env σ target (by simp at hle; omega) hsat hchk.1
            cases hma : evalMatchArms w σ fb (evalExpr w σ fb scrut) arms with
            | some v =>
              rw [hma] at hm
              exact hm
            | none =>
              rw [hma] at hm
              exact ihChk defaultArm _ σ target (by simp at hle; omega) hm hchk.2
          | intLit _ => cases hchk
          | var _ => cases hchk
          | impConst _ _ => cases hchk
          | impCall _ _ _ => cases hchk
          | impField _ _ _ => cases hchk
          | neg _ => cases hchk
          | add _ _ => cases hchk
          | sub _ _ => cases hchk
          | builtinMin _ _ => cases hchk
          | builtinMax _ _ => cases hchk
          | builtinAbs _ => cases hchk
          | builtinClamp _ _ _ => cases hchk
      have hMatchChk : ∀ (arms : MatchArms) (scrut : Expr) (env : LocalEnv) (σ : VarId → Int) (target : RangeMeta),
          sizeOf arms ≤ k + 1 → env.sat σ → (checkMatchArmsS61 sig env scrut arms target).1 = true →
          match evalMatchArms w σ fb (evalExpr w σ fb scrut) arms with
          | some v => target.mem v
          | none => (checkMatchArmsS61 sig env scrut arms target).2.sat σ := by
        intro arms scrut env σ target hle hsat hchk
        cases arms with
        | nil =>
          simp only [evalMatchArms, checkMatchArmsS61]
          exact hsat
        | cons pat body rest =>
          simp only [checkMatchArmsS61, Bool.and_eq_true] at hchk ⊢
          simp only [evalMatchArms]
          cases hpat : decide (evalExpr w σ fb scrut = pat) with
          | true =>
            simp only [↓reduceIte]
            have hsatArm : (match scrut with
                | .var v => env.bind v (narrowMetaByCmp (env.lookup v) .eq (.singleton pat))
                | _ => env).sat σ := by
              cases scrut with
              | var v =>
                simp only [evalExpr] at hpat
                exact LocalEnv.refine_sound hsat
                  (narrowMetaByCmp_sound (LocalEnv.lookup_sound hsat v)
                    ((RangeMeta.mem_singleton_iff pat pat).mpr rfl) hpat)
              | _ => exact hsat
            exact ihChk body _ σ target (by simp at hle; omega) hsatArm hchk.1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hsatNext : (match scrut with
                | .var v => env.bind v (narrowMetaByCmp (env.lookup v) .ne (.singleton pat))
                | _ => env).sat σ := by
              cases scrut with
              | var v =>
                simp only [evalExpr] at hpat
                have hcmp : CmpOp.ne.eval (σ v) pat = true := by show (!decide (σ v = pat)) = true; rw [decide_eq_false (of_decide_eq_false hpat)]; rfl
                exact LocalEnv.refine_sound hsat
                  (narrowMetaByCmp_sound (LocalEnv.lookup_sound hsat v)
                    ((RangeMeta.mem_singleton_iff pat pat).mpr rfl) hcmp)
              | _ => exact hsat
            exact ihMatchChk rest scrut _ σ target (by simp at hle; omega) hsatNext hchk.2
      exact ⟨hChk, hMatchChk⟩
  exact ⟨
    fun e env σ target hs hc => (aux (sizeOf e)).1 e env σ target (Nat.le_refl _) hs hc,
    fun arms s env σ target hs hc => (aux (sizeOf arms)).2 arms s env σ target (Nat.le_refl _) hs hc
  ⟩

/-- Strict array-index range checker for a fixed-length array of length `len`. -/
def checkArrIndexS61 (sig : ImportSig) (env : LocalEnv) (idx : Expr) (len : Int) : Bool :=
  decide (0 < len) && checkRangeS61 sig env idx (RangeMeta.closed 0 (len - 1))

/-- Theorem 41 (Array-Bounds Safety Corollary):
    Any array index accepted by `checkArrIndexS61` is guaranteed to satisfy `0 ≤ idx < len`
    at runtime across all cross-module worlds and fallback outcomes. -/
theorem checkArrIndexS61_safe {sig : ImportSig} {w : ConcreteWorld} {env : LocalEnv}
    {σ : VarId → Int} {fb : FallbackChoice} {idx : Expr} {len : Int}
    (hw : WorldSound sig w) (hsat : env.sat σ)
    (hchk : checkArrIndexS61 sig env idx len = true) :
    0 ≤ evalExpr w σ fb idx ∧ evalExpr w σ fb idx < len := by
  simp only [checkArrIndexS61, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hmem := (checkRangeS61_sound hw fb).1 idx env σ (RangeMeta.closed 0 (len - 1)) hsat hchk.2
  simp only [RangeMeta.closed, RangeMeta.mem, RangeMeta.loSat, RangeMeta.hiSat] at hmem
  exact ⟨hmem.1, Int.le_sub_one_iff.mp hmem.2⟩

/-! ## 7. Fail-Closed Rejection Theorems for Unannotated Imports & Open Bounds -/

/-- Theorem 42: An unannotated imported function call (`fnRetMeta m f = top`) is
    ALWAYS rejected by `checkRangeS61` against any finite closed target `[lo..=hi]`. -/
theorem unannotated_impCall_rejected (sig : ImportSig) (env : LocalEnv)
    (m : ModId) (f : SymId) (args : ExprList) (lo hi : Int)
    (hreach : env.unreachable = false)
    (htop : sig.fnRetMeta m f = .top) :
    checkRangeS61 sig env (.impCall m f args) (RangeMeta.closed lo hi) = false := by
  simp only [checkRangeS61, evalRangeS61, hreach, Bool.false_eq_true, ↓reduceIte,
    htop, RangeMeta.top_not_sub_closed]

/-- Theorem 43: An unannotated imported constant (`constMeta m c = top`) is
    ALWAYS rejected by `checkRangeS61` against any finite closed target `[lo..=hi]`. -/
theorem unannotated_impConst_rejected (sig : ImportSig) (env : LocalEnv)
    (m : ModId) (c : SymId) (lo hi : Int)
    (hreach : env.unreachable = false)
    (htop : sig.constMeta m c = .top) :
    checkRangeS61 sig env (.impConst m c) (RangeMeta.closed lo hi) = false := by
  simp only [checkRangeS61, evalRangeS61, hreach, Bool.false_eq_true, ↓reduceIte,
    htop, RangeMeta.top_not_sub_closed]

/-- Theorem 44: An unannotated imported struct field (`fieldMeta m fld = top`) is
    ALWAYS rejected by `checkRangeS61` against any finite closed target `[lo..=hi]`. -/
theorem unannotated_impField_rejected (sig : ImportSig) (env : LocalEnv)
    (m : ModId) (fld : SymId) (recv : Expr) (lo hi : Int)
    (hreach : env.unreachable = false)
    (htop : sig.fieldMeta m fld = .top) :
    checkRangeS61 sig env (.impField m fld recv) (RangeMeta.closed lo hi) = false := by
  simp only [checkRangeS61, evalRangeS61, hreach, Bool.false_eq_true, ↓reduceIte,
    htop, RangeMeta.top_not_sub_closed]

/-- Theorem 45: A half-open imported function `[a..+∞)` (open `hi`) is ALWAYS
    rejected for a closed target `[lo..=hi]` (eliminating the legacy `@imp_hi` bypass). -/
theorem halfOpen_impCall_rejected (sig : ImportSig) (env : LocalEnv)
    (m : ModId) (f : SymId) (args : ExprList) (a lo hi : Int)
    (hreach : env.unreachable = false)
    (hsemi : sig.fnRetMeta m f = RangeMeta.atLeast a) :
    checkRangeS61 sig env (.impCall m f args) (RangeMeta.closed lo hi) = false := by
  simp only [checkRangeS61, evalRangeS61, hreach, Bool.false_eq_true, ↓reduceIte,
    hsemi, RangeMeta.atLeast_not_sub_closed]

/-- Theorem 46: Arithmetic on an unannotated imported constant (`impConst + k`)
    still evaluates to `top` and fails closed. -/
theorem add_unannotated_impConst_rejected (sig : ImportSig) (env : LocalEnv)
    (m : ModId) (c : SymId) (k lo hi : Int)
    (hreach : env.unreachable = false)
    (htop : sig.constMeta m c = .top) :
    checkRangeS61 sig env (.add (.impConst m c) (.intLit k)) (RangeMeta.closed lo hi) = false := by
  simp only [checkRangeS61, evalRangeS61, hreach, Bool.false_eq_true, ↓reduceIte, htop,
    RangeMeta.top, RangeMeta.singleton, RangeMeta.add, RangeMeta.optAdd,
    RangeMeta.closed, RangeMeta.subRangeBool, RangeMeta.loSubBool, Bool.false_and]

/-- Theorem 47: `elseFallback` with an unannotated imported primary ALWAYS fails closed,
    even when the fallback literal `lo` is in range! -/
theorem elseFallback_unannotated_primary_rejected (sig : ImportSig) (env : LocalEnv)
    (m : ModId) (f : SymId) (args : ExprList) (lo hi : Int)
    (hreach : env.unreachable = false)
    (htop : sig.fnRetMeta m f = .top) :
    checkRangeS61 sig env
      (.elseFallback (.impCall m f args) (.intLit lo)) (RangeMeta.closed lo hi) = false := by
  simp only [checkRangeS61, evalRangeS61, hreach, Bool.false_eq_true, ↓reduceIte, htop,
    RangeMeta.top, RangeMeta.singleton, RangeMeta.join, RangeMeta.loJoin, RangeMeta.hiJoin,
    RangeMeta.closed, RangeMeta.subRangeBool, RangeMeta.loSubBool, Bool.false_and]

/-! ## 8. Pre-S61 Buggy Bypass Model & Formal Unsoundness Counterexamples -/

/-- Models the legacy pre-S61 `is_imp_opaque` / `is_imp_leaf` predicate from
    `static_range_check_env.zed` and `static_range_eval_ext.zed`, which treated any
    imported constant, imported function call, or imported field (and arithmetic/
    control-flow expressions built from them) as exempt from range checking. -/
def isImpBypassBuggy : Expr → Bool
  | .impConst _ _ => true
  | .impCall _ _ _ => true
  | .impField _ _ _ => true
  | .neg e => isImpBypassBuggy e
  | .add e1 e2 => isImpBypassBuggy e1 || isImpBypassBuggy e2
  | .sub e1 e2 => isImpBypassBuggy e1 || isImpBypassBuggy e2
  | .elseFallback primary _ => isImpBypassBuggy primary
  | _ => false

/-- Models the legacy pre-S61 `meta_ok_target` with `@imp_hi` bypass:
    if `vm` has an open upper bound (`hi = none`) and `isImpBypassBuggy e` holds,
    the buggy checker skips the upper-bound check! -/
def metaOkBuggy (e : Expr) (vm target : RangeMeta) : Bool :=
  if vm.subRangeBool target then true
  else
    match vm, target with
    | .bounded (some vlo) none, .bounded (some tlo) (some _) =>
      decide (tlo ≤ vlo) && isImpBypassBuggy e
    | _, _ => false

/-- Models the legacy pre-S61 `check_range_node` from `static_range_check.zed`:
    falls through to `isImpBypassBuggy e` whenever `evalRangeS61` cannot prove `target`. -/
def checkRangeBuggy (sig : ImportSig) (env : LocalEnv) (e : Expr) (target : RangeMeta) : Bool :=
  if env.unreachable then true
  else if metaOkBuggy e (evalRangeS61 sig env e) target then true
  else
    match e with
    | .elseFallback primary fallback =>
      (metaOkBuggy primary (evalRangeS61 sig env primary) target || isImpBypassBuggy primary) &&
      checkRangeBuggy sig env fallback target
    | _ => isImpBypassBuggy e

/-- Concrete adversarial world where unannotated imported symbols return out-of-bounds values:
    - Module 1, fn 0 (`unbounded_idx`): returns `999`
    - Module 1, const 0 (`BIG_CONST`): equals `5000`
    - Module 1, fn 1 (`maybe_neg`): returns `-42`
    - Module 1, fn 2 (`nonneg_only`): declared `[0..+∞)`, returns `100`
    - Module 2, fn 10 (`clamp_byte`): declared `[0..=255]`, returns `42`
    - Module 2, const 0 (`BUF_LEN`): declared exact `64`, equals `64`
    - Module 3, const 0 (`REEXPORT_LEN`): re-exports Module 2 const 0, equals `64` -/
def auditWorldUnified : ConcreteWorld :=
  { constVal := fun m c =>
      if m == 1 && c == 0 then 5000
      else if m == 2 && c == 0 then 64
      else if m == 3 && c == 0 then 64
      else 0
    fnEval := fun m f _ =>
      if m == 1 && f == 0 then 999
      else if m == 1 && f == 1 then -42
      else if m == 1 && f == 2 then 100
      else if m == 2 && f == 10 then 42
      else 0
    fieldVal := fun _ _ _ => 777 }

/-- Unified cross-module export table for `auditWorldUnified`:
    - Module 1 symbols 0, 1 are unannotated (missing from table → fail closed to `top`).
    - Module 1 fn 2 is half-open `[0..+∞)`.
    - Module 2 fn 10 is `[0..=255]`; Module 2 const 0 is exact `64`.
    - Module 3 const 0 re-exports Module 2 const 0.
    - Module 4 const 0 and Module 4 const 1 form a cyclic re-export (must fail closed to `top`). -/
def auditUnifiedTable : List (ModId × SymId × ExportEntry) :=
  [ (1, 2, .fnReturn (RangeMeta.atLeast 0))
  , (2, 10, .fnReturn (RangeMeta.closed 0 255))
  , (2, 0, .constExact 64)
  , (3, 0, .reexportConst 2 0)
  , (4, 0, .reexportConst 4 1)
  , (4, 1, .reexportConst 4 0) ]

def auditSig : ImportSig := buildImportSig auditUnifiedTable 8

/-- Theorem 48: `auditUnifiedTable` is sound for `auditWorldUnified` (zero `Classical.choice`). -/
theorem auditUnifiedTable_sound : ExportTableSound auditUnifiedTable auditWorldUnified := by
  intro m s e hlook
  simp only [auditUnifiedTable, lookupExport] at hlook
  cases h1 : (1 == m && 2 == s) with
  | true =>
    simp only [h1, ↓reduceIte, Option.some.injEq] at hlook; subst hlook
    have ⟨h1a, h1b⟩ := Bool.and_eq_true_iff.mp h1; have h1a' := Nat.eq_of_beq_eq_true h1a; have h1b' := Nat.eq_of_beq_eq_true h1b; subst h1a'; subst h1b'
    intro _; exact ⟨by change (0 : Int) ≤ 100; decide, trivial⟩
  | false =>
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hlook
    cases h2 : (2 == m && 10 == s) with
    | true =>
      simp only [h2, ↓reduceIte, Option.some.injEq] at hlook; subst hlook
      have ⟨h2a, h2b⟩ := Bool.and_eq_true_iff.mp h2; have h2a' := Nat.eq_of_beq_eq_true h2a; have h2b' := Nat.eq_of_beq_eq_true h2b; subst h2a'; subst h2b'
      intro _; exact ⟨by change (0 : Int) ≤ 42; decide, by change (42 : Int) ≤ 255; decide⟩
    | false =>
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at hlook
      cases h3 : (2 == m && 0 == s) with
      | true =>
        simp only [h3, ↓reduceIte, Option.some.injEq] at hlook; subst hlook
        have ⟨h3a, h3b⟩ := Bool.and_eq_true_iff.mp h3; have h3a' := Nat.eq_of_beq_eq_true h3a; have h3b' := Nat.eq_of_beq_eq_true h3b; subst h3a'; subst h3b'; rfl
      | false =>
        simp only [h3, Bool.false_eq_true, ↓reduceIte] at hlook
        cases h4 : (3 == m && 0 == s) with
        | true =>
          simp only [h4, ↓reduceIte, Option.some.injEq] at hlook; subst hlook
          have ⟨h4a, h4b⟩ := Bool.and_eq_true_iff.mp h4; have h4a' := Nat.eq_of_beq_eq_true h4a; have h4b' := Nat.eq_of_beq_eq_true h4b; subst h4a'; subst h4b'; rfl
        | false =>
          simp only [h4, Bool.false_eq_true, ↓reduceIte] at hlook
          cases h5 : (4 == m && 0 == s) with
          | true =>
            simp only [h5, ↓reduceIte, Option.some.injEq] at hlook; subst hlook
            have ⟨h5a, h5b⟩ := Bool.and_eq_true_iff.mp h5; have h5a' := Nat.eq_of_beq_eq_true h5a; have h5b' := Nat.eq_of_beq_eq_true h5b; subst h5a'; subst h5b'; rfl
          | false =>
            simp only [h5, Bool.false_eq_true, ↓reduceIte] at hlook
            cases h6 : (4 == m && 1 == s) with
            | true =>
              simp only [h6, ↓reduceIte, Option.some.injEq] at hlook; subst hlook
              have ⟨h6a, h6b⟩ := Bool.and_eq_true_iff.mp h6; have h6a' := Nat.eq_of_beq_eq_true h6a; have h6b' := Nat.eq_of_beq_eq_true h6b; subst h6a'; subst h6b'; rfl
            | false =>
              simp only [h6, Bool.false_eq_true, ↓reduceIte] at hlook
              cases hlook

/-- Theorem 49: `auditSig` satisfies `WorldSound` for `auditWorldUnified`. -/
theorem auditSig_sound : WorldSound auditSig auditWorldUnified :=
  buildImportSig_sound auditUnifiedTable_sound 8

/-- Theorem 50 (Counterexample 1 — Unannotated Imported Function Bypass):
    Pre-S61 `checkRangeBuggy` accepts `mod1.unbounded_idx()` for `int[0..=10]` even though
    it returns `999` (out-of-bounds!), whereas `checkRangeS61` rejects it fail-closed. -/
theorem cex_unannotated_fn_bypass :
    let e := Expr.impCall 1 0 .nil
    let t := RangeMeta.closed 0 10
    checkRangeBuggy auditSig LocalEnv.empty e t = true ∧
    checkRangeS61 auditSig LocalEnv.empty e t = false ∧
    ¬ t.mem (evalExpr auditWorldUnified (fun _ => 0) true e) :=
  ⟨by decide, by decide, fun ⟨_, h⟩ => absurd h (by change ¬((999 : Int) ≤ 10); decide)⟩

/-- Theorem 51 (Counterexample 2 — Unannotated Imported Constant Arithmetic Bypass):
    Pre-S61 `checkRangeBuggy` accepts `mod1.BIG_CONST + 1` for `int[0..=15]` even though
    it evaluates to `5001` (OOB!), whereas `checkRangeS61` rejects it fail-closed. -/
theorem cex_unannotated_const_add_bypass :
    let e := Expr.add (.impConst 1 0) (.intLit 1)
    let t := RangeMeta.closed 0 15
    checkRangeBuggy auditSig LocalEnv.empty e t = true ∧
    checkRangeS61 auditSig LocalEnv.empty e t = false ∧
    ¬ t.mem (evalExpr auditWorldUnified (fun _ => 0) true e) :=
  ⟨by decide, by decide, fun ⟨_, h⟩ => absurd h (by change ¬((5001 : Int) ≤ 15); decide)⟩

/-- Theorem 52 (Counterexample 3 — `else` Fallback Unannotated Primary Bypass):
    Pre-S61 `checkRangeBuggy` accepts `mod1.maybe_neg() else 0` for `int[0..=10]` even though
    the primary branch returns `-42` (OOB!), whereas `checkRangeS61` rejects it fail-closed. -/
theorem cex_else_fallback_bypass :
    let e := Expr.elseFallback (.impCall 1 1 .nil) (.intLit 0)
    let t := RangeMeta.closed 0 10
    checkRangeBuggy auditSig LocalEnv.empty e t = true ∧
    checkRangeS61 auditSig LocalEnv.empty e t = false ∧
    ¬ t.mem (evalExpr auditWorldUnified (fun _ => 0) true e) :=
  ⟨by decide, by decide, fun ⟨h, _⟩ => absurd h (by change ¬((0 : Int) ≤ -42); decide)⟩

/-- Theorem 53 (Counterexample 4 — Half-Open `@imp_hi` Bypass):
    Pre-S61 `checkRangeBuggy` accepts `mod1.nonneg_only()` (`[0..+∞)`) for `int[0..=7]` even
    though it returns `100` (OOB!), whereas `checkRangeS61` rejects it fail-closed. -/
theorem cex_half_open_imp_hi_bypass :
    let e := Expr.impCall 1 2 .nil
    let t := RangeMeta.closed 0 7
    checkRangeBuggy auditSig LocalEnv.empty e t = true ∧
    checkRangeS61 auditSig LocalEnv.empty e t = false ∧
    ¬ t.mem (evalExpr auditWorldUnified (fun _ => 0) true e) :=
  ⟨by decide, by decide, fun ⟨_, h⟩ => absurd h (by change ¬((100 : Int) ≤ 7); decide)⟩

/-- Theorem 54 (Counterexample 5 — Cyclic Re-Export Fails Closed):
    Cyclic re-export `mod4.c0 -> mod4.c1 -> mod4.c0` resolves to `top` and is rejected
    by `checkRangeS61` for `int[0..=63]`. -/
theorem cex_cyclic_reexport_fails_closed :
    auditSig.constMeta 4 0 = RangeMeta.top ∧
    checkRangeS61 auditSig LocalEnv.empty (.impConst 4 0) (RangeMeta.closed 0 63) = false :=
  ⟨by decide, by decide⟩

/-! ## 9. Positive Verified Cross-Module Witnesses -/

/-- Theorem 55 (Positive Witness 1 — Annotated Imported Function Return Range):
    `mod2.clamp_byte()` with propagated return range `[0..=255]` is accepted for
    `int[0..=1024]` and proven in-bounds. -/
theorem witness_annotated_impCall_ok :
    let e := Expr.impCall 2 10 .nil
    let t := RangeMeta.closed 0 1024
    checkRangeS61 auditSig LocalEnv.empty e t = true ∧
    t.mem (evalExpr auditWorldUnified (fun _ => 0) true e) := by
  have hchk : checkRangeS61 auditSig LocalEnv.empty (.impCall 2 10 .nil) (RangeMeta.closed 0 1024) = true := by
    decide
  refine ⟨hchk, ?_⟩
  exact (checkRangeS61_sound auditSig_sound true).1 _ _ _ _ (LocalEnv.empty_sat _) hchk

/-- Theorem 56 (Positive Witness 2 — Guarded Access Using Propagated Imported Constant):
    `if 0 <= x && x < mod2.BUF_LEN then x else 0` (where `mod2.BUF_LEN = 64`) is accepted
    by `checkArrIndexS61` for array length `64`, and guaranteed `0 ≤ val < 64` for EVERY
    input `x : Int`. -/
theorem witness_impConst_guard_arr_safe (x : Int) :
    let e := Expr.ite
      (.and (.cmp .le (.intLit 0) (.var 0)) (.cmp .lt (.var 0) (.impConst 2 0)))
      (.var 0)
      (.intLit 0)
    checkArrIndexS61 auditSig LocalEnv.empty e 64 = true ∧
    (0 ≤ evalExpr auditWorldUnified (fun _ => x) true e ∧
     evalExpr auditWorldUnified (fun _ => x) true e < 64) := by
  have hchk : checkArrIndexS61 auditSig LocalEnv.empty
      (.ite (.and (.cmp .le (.intLit 0) (.var 0)) (.cmp .lt (.var 0) (.impConst 2 0)))
        (.var 0) (.intLit 0)) 64 = true := by
    decide
  refine ⟨hchk, ?_⟩
  exact checkArrIndexS61_safe auditSig_sound (LocalEnv.empty_sat _) hchk

/-- Theorem 57 (Positive Witness 3 — Transitive Re-Export Constant Propagation):
    `mod3.REEXPORT_LEN` (re-exporting `mod2.BUF_LEN = 64`) resolves to exact `[64..=64]`,
    allowing `mod3.REEXPORT_LEN - 1` to pass `checkArrIndexS61` for length `64`. -/
theorem witness_reexport_const_arr_safe :
    let e := Expr.sub (.impConst 3 0) (.intLit 1)
    auditSig.constMeta 3 0 = RangeMeta.singleton 64 ∧
    checkArrIndexS61 auditSig LocalEnv.empty e 64 = true ∧
    (0 ≤ evalExpr auditWorldUnified (fun _ => 0) true e ∧
     evalExpr auditWorldUnified (fun _ => 0) true e < 64) := by
  have hchk : checkArrIndexS61 auditSig LocalEnv.empty (.sub (.impConst 3 0) (.intLit 1)) 64 = true := by
    decide
  refine ⟨by decide, hchk, ?_⟩
  exact checkArrIndexS61_safe auditSig_sound (LocalEnv.empty_sat _) hchk

/-- Theorem 58 (Positive Witness 4 — Guarding an Unannotated Imported Call with `let` + `if`):
    Even when `mod1.unbounded_idx()` is unannotated (`top`), binding it to `x` and guarding
    `if 0 <= x && x < 16 then x else 0` passes `checkArrIndexS61` for length `16` and
    guarantees `0 ≤ val < 16`. -/
theorem witness_guarded_unannotated_impCall_safe :
    let e := Expr.letBind 0 (.impCall 1 0 .nil)
      (.ite (.and (.cmp .ge (.var 0) (.intLit 0)) (.cmp .lt (.var 0) (.intLit 16)))
        (.var 0)
        (.intLit 0))
    checkArrIndexS61 auditSig LocalEnv.empty e 16 = true ∧
    (0 ≤ evalExpr auditWorldUnified (fun _ => 0) true e ∧
     evalExpr auditWorldUnified (fun _ => 0) true e < 16) := by
  have hchk : checkArrIndexS61 auditSig LocalEnv.empty
      (.letBind 0 (.impCall 1 0 .nil)
        (.ite (.and (.cmp .ge (.var 0) (.intLit 0)) (.cmp .lt (.var 0) (.intLit 16)))
          (.var 0) (.intLit 0))) 16 = true := by
    decide
  refine ⟨hchk, ?_⟩
  exact checkArrIndexS61_safe auditSig_sound (LocalEnv.empty_sat _) hchk

/-- Theorem 59 (Positive Witness 5 — Clamping an Unannotated Imported Call):
    `clamp(mod1.unbounded_idx(), 0, 15)` passes `checkArrIndexS61` for length `16`
    and guarantees `0 ≤ val < 16` without any bypass. -/
theorem witness_clamped_unannotated_impCall_safe :
    let e := Expr.builtinClamp (.impCall 1 0 .nil) (.intLit 0) (.intLit 15)
    checkArrIndexS61 auditSig LocalEnv.empty e 16 = true ∧
    (0 ≤ evalExpr auditWorldUnified (fun _ => 0) true e ∧
     evalExpr auditWorldUnified (fun _ => 0) true e < 16) := by
  have hchk : checkArrIndexS61 auditSig LocalEnv.empty
      (.builtinClamp (.impCall 1 0 .nil) (.intLit 0) (.intLit 15)) 16 = true := by
    decide
  refine ⟨hchk, ?_⟩
  exact checkArrIndexS61_safe auditSig_sound (LocalEnv.empty_sat _) hchk

end ZedVerify.Stage1S61ImportedRangeSound
