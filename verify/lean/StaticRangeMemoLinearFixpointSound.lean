/-
  Wave 86 (w86_lean_07_static_range_memo) — S77 Static Range Widening Memoization:
  Memoized Static Range Widening over Nested Loops Guaranteeing Polynomial Time
  and Sound Interval Bounds.

  Standalone zero-trust Lean 4.36 formalization (pure `Init`, zero Mathlib,
  zero `sorry`, zero `axiom`, zero `admit`, zero `unsafe`, zero `implemented_by`).

  Models:
    1. Extended integer interval lattice (`Bound`, `Interval`) with `bot`/`top`,
       exact join, Cousot–Cousot interval widening, and strict finite widening rank.
    2. Fixed-width abstract environments (`AbsEnv`) with linear-rank widening
       (`envWidenRank ≤ 5 * V`) guaranteeing post-fixpoint convergence in `≤ 5 * V` steps.
    3. Concrete nested-loop IR (`Expr`, `Stmt`) with big-step operational semantics
       (`ExecStmt`, `ExecLoop`) and sound monotonic abstract expression transfer.
    4. Monotonic subsumption-keyed memoized widening analyzer (`analyzeStmt`, `analyzeMemo`)
       that caches `(wIn, wOut)` per unique loop node ID (`UniqueLoopIds`) and widens
       on cache misses.
    5. Master soundness theorem (`analyzeMemo_sound`), amortized potential-function
       polynomial step-count bound (`analyzeMemo_poly_bound`:
       `steps ≤ s.size + (5 * V + 1)^2 * s.numLoops * (1 + s.size)`),
       exponential `≥ 2^d` lower bound for unmemoized nested-loop analysis, and
       5 concrete negative-control refutation theorems.
-/

namespace ZedVerify.StaticRangeMemoLinearFixpointSound

/-! ## 1. Extended Integer Bounds and Interval Lattice -/

/-- Extended integers `ℤ ∪ {-∞, +∞}` for interval endpoints. -/
inductive Bound where
  | negInf
  | fin (z : Int)
  | posInf
  deriving DecidableEq, Repr

/-- Decidable total order on extended integers. -/
def Bound.ble : Bound → Bound → Bool
  | .negInf, _ => true
  | _, .posInf => true
  | .fin a, .fin b => decide (a ≤ b)
  | .posInf, .negInf => false
  | .posInf, .fin _ => false
  | .fin _, .negInf => false

/-- Propositional order on extended integers. -/
def Bound.le (a b : Bound) : Prop := a.ble b = true

theorem Bound.le_refl (a : Bound) : Bound.le a a := by
  cases a <;> simp [Bound.le, Bound.ble]

theorem Bound.le_trans {a b c : Bound} (h1 : Bound.le a b) (h2 : Bound.le b c) :
    Bound.le a c := by
  cases a <;> cases b <;> cases c <;>
    simp [Bound.le, Bound.ble] at h1 h2 ⊢
  omega

theorem Bound.le_antisymm {a b : Bound} (h1 : Bound.le a b) (h2 : Bound.le b a) :
    a = b := by
  cases a <;> cases b <;> simp [Bound.le, Bound.ble] at h1 h2 ⊢
  omega

theorem Bound.negInf_le (a : Bound) : Bound.le .negInf a := by
  cases a <;> simp [Bound.le, Bound.ble]

theorem Bound.le_posInf (a : Bound) : Bound.le a .posInf := by
  cases a <;> simp [Bound.le, Bound.ble]

theorem Bound.le_total (a b : Bound) : Bound.le a b ∨ Bound.le b a := by
  cases a <;> cases b <;> simp [Bound.le, Bound.ble]
  omega

/-- Minimum of two extended integers. -/
def Bound.min (a b : Bound) : Bound :=
  if a.ble b then a else b

/-- Maximum of two extended integers. -/
def Bound.max (a b : Bound) : Bound :=
  if a.ble b then b else a

theorem Bound.min_le_left (a b : Bound) : Bound.le (Bound.min a b) a := by
  unfold Bound.min
  cases h : a.ble b
  · have htot := Bound.le_total a b
    rcases htot with h1 | h2
    · simp [Bound.le] at h1; rw [h1] at h; cases h
    · simpa using h2
  · simpa using Bound.le_refl a

theorem Bound.min_le_right (a b : Bound) : Bound.le (Bound.min a b) b := by
  unfold Bound.min
  cases h : a.ble b
  · simpa using Bound.le_refl b
  · simpa [Bound.le] using h

theorem Bound.le_min {c a b : Bound} (h1 : Bound.le c a) (h2 : Bound.le c b) :
    Bound.le c (Bound.min a b) := by
  unfold Bound.min
  cases h : a.ble b <;> simp [h1, h2]

theorem Bound.le_max_left (a b : Bound) : Bound.le a (Bound.max a b) := by
  unfold Bound.max
  cases h : a.ble b
  · simpa using Bound.le_refl a
  · simpa [Bound.le] using h

theorem Bound.le_max_right (a b : Bound) : Bound.le b (Bound.max a b) := by
  unfold Bound.max
  cases h : a.ble b
  · have htot := Bound.le_total a b
    rcases htot with h1 | h2
    · simp [Bound.le] at h1; rw [h1] at h; cases h
    · simpa using h2
  · simpa using Bound.le_refl b

theorem Bound.max_le {a b c : Bound} (h1 : Bound.le a c) (h2 : Bound.le b c) :
    Bound.le (Bound.max a b) c := by
  unfold Bound.max
  cases h : a.ble b <;> simp [h1, h2]

/-- Lower-bound addition (`-∞` absorbs all; `+∞` absorbs finite/`+∞`). -/
def Bound.addLo : Bound → Bound → Bound
  | .negInf, _ => .negInf
  | _, .negInf => .negInf
  | .posInf, _ => .posInf
  | _, .posInf => .posInf
  | .fin a, .fin b => .fin (a + b)

/-- Upper-bound addition (`+∞` absorbs all; `-∞` absorbs finite/`-∞`). -/
def Bound.addHi : Bound → Bound → Bound
  | .posInf, _ => .posInf
  | _, .posInf => .posInf
  | .negInf, _ => .negInf
  | _, .negInf => .negInf
  | .fin a, .fin b => .fin (a + b)

/-- Negation of an extended integer bound. -/
def Bound.neg : Bound → Bound
  | .negInf => .posInf
  | .fin z => .fin (-z)
  | .posInf => .negInf

theorem Bound.addLo_sound {l1 l2 : Bound} {z1 z2 : Int}
    (h1 : Bound.le l1 (.fin z1)) (h2 : Bound.le l2 (.fin z2)) :
    Bound.le (Bound.addLo l1 l2) (.fin (z1 + z2)) := by
  cases l1 <;> cases l2 <;> simp [Bound.addLo, Bound.le, Bound.ble] at h1 h2 ⊢
  omega

theorem Bound.addHi_sound {h1 h2 : Bound} {z1 z2 : Int}
    (hb1 : Bound.le (.fin z1) h1) (hb2 : Bound.le (.fin z2) h2) :
    Bound.le (.fin (z1 + z2)) (Bound.addHi h1 h2) := by
  cases h1 <;> cases h2 <;> simp [Bound.addHi, Bound.le, Bound.ble] at hb1 hb2 ⊢
  omega

theorem Bound.addLo_mono {l1 l2 l1' l2' : Bound}
    (h1 : Bound.le l1' l1) (h2 : Bound.le l2' l2) :
    Bound.le (Bound.addLo l1' l2') (Bound.addLo l1 l2) := by
  cases l1 <;> cases l2 <;> cases l1' <;> cases l2' <;>
    simp [Bound.addLo, Bound.le, Bound.ble] at h1 h2 ⊢
  omega

theorem Bound.addHi_mono {h1 h2 h1' h2' : Bound}
    (hb1 : Bound.le h1 h1') (hb2 : Bound.le h2 h2') :
    Bound.le (Bound.addHi h1 h2) (Bound.addHi h1' h2') := by
  cases h1 <;> cases h2 <;> cases h1' <;> cases h2' <;>
    simp [Bound.addHi, Bound.le, Bound.ble] at hb1 hb2 ⊢
  omega

theorem Bound.neg_le_neg {a b : Bound} (h : Bound.le a b) :
    Bound.le (Bound.neg b) (Bound.neg a) := by
  cases a <;> cases b <;> simp [Bound.neg, Bound.le, Bound.ble] at h ⊢
  omega

/-- Abstract integer interval with bottom (`bot`) and possibly unbounded endpoints. -/
inductive Interval where
  | bot
  | iv (lo hi : Bound)
  deriving DecidableEq, Repr

/-- Top interval `[-∞, +∞]`. -/
def Interval.top : Interval := .iv .negInf .posInf

/-- Singleton constant interval `[n, n]`. -/
def Interval.const (n : Int) : Interval := .iv (.fin n) (.fin n)

/-- Concrete integer membership in an interval. -/
def Interval.mem (z : Int) : Interval → Prop
  | .bot => False
  | .iv lo hi => Bound.le lo (.fin z) ∧ Bound.le (.fin z) hi

/-- Decidable interval inclusion check `a ⊑ b`. -/
def Interval.ble : Interval → Interval → Bool
  | .bot, _ => true
  | .iv _ _, .bot => false
  | .iv l1 h1, .iv l2 h2 => l2.ble l1 && h1.ble h2

/-- Propositional interval inclusion `a ⊑ b`. -/
def Interval.le (a b : Interval) : Prop := a.ble b = true

theorem Interval.le_refl (a : Interval) : Interval.le a a := by
  cases a with
  | bot => rfl
  | iv lo hi =>
    simp [Interval.le, Interval.ble]
    exact ⟨Bound.le_refl lo, Bound.le_refl hi⟩

theorem Interval.le_trans {a b c : Interval} (h1 : Interval.le a b) (h2 : Interval.le b c) :
    Interval.le a c := by
  cases a <;> cases b <;> cases c <;> simp [Interval.le, Interval.ble] at h1 h2 ⊢
  exact ⟨Bound.le_trans h2.1 h1.1, Bound.le_trans h1.2 h2.2⟩

theorem Interval.bot_le (a : Interval) : Interval.le .bot a := rfl

theorem Interval.le_top (a : Interval) : Interval.le a .top := by
  cases a with
  | bot => rfl
  | iv lo hi =>
    simp [Interval.le, Interval.ble, Interval.top]
    exact ⟨Bound.negInf_le lo, Bound.le_posInf hi⟩

theorem Interval.le_sound {a b : Interval} {z : Int}
    (hle : Interval.le a b) (hm : a.mem z) : b.mem z := by
  cases a <;> cases b <;> simp [Interval.le, Interval.ble, Interval.mem] at hle hm ⊢
  exact ⟨Bound.le_trans hle.1 hm.1, Bound.le_trans hm.2 hle.2⟩

theorem Interval.mem_top (z : Int) : Interval.top.mem z := by
  simp [Interval.top, Interval.mem, Bound.le, Bound.ble]

theorem Interval.mem_const (n : Int) : (Interval.const n).mem n := by
  simp [Interval.const, Interval.mem, Bound.le, Bound.ble]

/-- Exact interval join `a ⊔ b`. -/
def Interval.join : Interval → Interval → Interval
  | .bot, b => b
  | a, .bot => a
  | .iv l1 h1, .iv l2 h2 => .iv (Bound.min l1 l2) (Bound.max h1 h2)

theorem Interval.le_join_left (a b : Interval) : Interval.le a (Interval.join a b) := by
  cases a <;> cases b
  · rfl
  · rfl
  · exact Interval.le_refl _
  · simp [Interval.join, Interval.le, Interval.ble]
    exact ⟨Bound.min_le_left _ _, Bound.le_max_left _ _⟩

theorem Interval.le_join_right (a b : Interval) : Interval.le b (Interval.join a b) := by
  cases a <;> cases b
  · rfl
  · exact Interval.le_refl _
  · rfl
  · simp [Interval.join, Interval.le, Interval.ble]
    exact ⟨Bound.min_le_right _ _, Bound.le_max_right _ _⟩

theorem Interval.join_least {a b c : Interval}
    (ha : Interval.le a c) (hb : Interval.le b c) : Interval.le (Interval.join a b) c := by
  cases a with
  | bot => simpa [Interval.join] using hb
  | iv l1 h1 =>
    cases b with
    | bot => simpa [Interval.join] using ha
    | iv l2 h2 =>
      cases c with
      | bot => simp [Interval.le, Interval.ble] at ha
      | iv lc hc =>
        simp only [Interval.join, Interval.le, Interval.ble, Bool.and_eq_true] at ha hb ⊢
        exact ⟨Bound.le_min ha.1 hb.1, Bound.max_le ha.2 hb.2⟩

/-- Interval addition. -/
def Interval.add : Interval → Interval → Interval
  | .bot, _ => .bot
  | _, .bot => .bot
  | .iv l1 h1, .iv l2 h2 => .iv (Bound.addLo l1 l2) (Bound.addHi h1 h2)

/-- Interval subtraction `a - b = a + (-b)`. -/
def Interval.sub : Interval → Interval → Interval
  | .bot, _ => .bot
  | _, .bot => .bot
  | .iv l1 h1, .iv l2 h2 => .iv (Bound.addLo l1 (Bound.neg h2)) (Bound.addHi h1 (Bound.neg l2))

theorem Interval.add_sound {a b : Interval} {z1 z2 : Int}
    (h1 : a.mem z1) (h2 : b.mem z2) : (Interval.add a b).mem (z1 + z2) := by
  cases a <;> cases b <;> simp [Interval.add, Interval.mem] at h1 h2 ⊢
  exact ⟨Bound.addLo_sound h1.1 h2.1, Bound.addHi_sound h1.2 h2.2⟩

theorem Interval.sub_sound {a b : Interval} {z1 z2 : Int}
    (h1 : a.mem z1) (h2 : b.mem z2) : (Interval.sub a b).mem (z1 - z2) := by
  cases a <;> cases b <;> simp [Interval.sub, Interval.mem] at h1 h2 ⊢
  have hnegLo : Bound.le (Bound.neg _) (.fin (-z2)) := Bound.neg_le_neg h2.2
  have hnegHi : Bound.le (.fin (-z2)) (Bound.neg _) := Bound.neg_le_neg h2.1
  have hadd1 := Bound.addLo_sound h1.1 hnegLo
  have hadd2 := Bound.addHi_sound h1.2 hnegHi
  have hEq : z1 + -z2 = z1 - z2 := by omega
  rw [hEq] at hadd1 hadd2
  exact ⟨hadd1, hadd2⟩

theorem Interval.add_mono {a a' b b' : Interval}
    (ha : Interval.le a a') (hb : Interval.le b b') :
    Interval.le (Interval.add a b) (Interval.add a' b') := by
  cases a <;> cases a' <;> cases b <;> cases b' <;>
    simp [Interval.add, Interval.le, Interval.ble] at ha hb ⊢
  exact ⟨Bound.addLo_mono ha.1 hb.1, Bound.addHi_mono ha.2 hb.2⟩

theorem Interval.sub_mono {a a' b b' : Interval}
    (ha : Interval.le a a') (hb : Interval.le b b') :
    Interval.le (Interval.sub a b) (Interval.sub a' b') := by
  cases a <;> cases a' <;> cases b <;> cases b' <;>
    simp [Interval.sub, Interval.le, Interval.ble] at ha hb ⊢
  exact ⟨Bound.addLo_mono ha.1 (Bound.neg_le_neg hb.2),
         Bound.addHi_mono ha.2 (Bound.neg_le_neg hb.1)⟩

/-! ## 2. Cousot–Cousot Interval Widening & Finite Rank Descent -/

/-- Cousot–Cousot interval widening `prev ∇ next`.
    If the lower bound decreases, jumps to `-∞`; if the upper bound increases, jumps to `+∞`. -/
def Interval.widen : Interval → Interval → Interval
  | .bot, next => next
  | prev, .bot => prev
  | .iv l1 h1, .iv l2 h2 =>
      .iv (if l1.ble l2 then l1 else .negInf)
          (if h2.ble h1 then h1 else .posInf)

theorem Interval.le_widen_left (prev next : Interval) :
    Interval.le prev (Interval.widen prev next) := by
  cases prev with
  | bot => rfl
  | iv l1 h1 =>
    cases next with
    | bot => exact Interval.le_refl _
    | iv l2 h2 =>
      simp only [Interval.widen, Interval.le, Interval.ble, Bool.and_eq_true]
      constructor
      · cases h : l1.ble l2
        · exact Bound.negInf_le l1
        · exact Bound.le_refl l1
      · cases h : h2.ble h1
        · exact Bound.le_posInf h1
        · exact Bound.le_refl h1

theorem Interval.le_widen_right (prev next : Interval) :
    Interval.le next (Interval.widen prev next) := by
  cases prev with
  | bot => exact Interval.le_refl _
  | iv l1 h1 =>
    cases next with
    | bot => rfl
    | iv l2 h2 =>
      simp only [Interval.widen, Interval.le, Interval.ble, Bool.and_eq_true]
      constructor
      · cases h : l1.ble l2
        · exact Bound.negInf_le l2
        · exact h
      · cases h : h2.ble h1
        · exact Bound.le_posInf h2
        · exact h

theorem Interval.join_le_widen (prev next : Interval) :
    Interval.le (Interval.join prev next) (Interval.widen prev next) :=
  Interval.join_least (Interval.le_widen_left prev next) (Interval.le_widen_right prev next)

/-- Widening rank for a lower bound (`-∞` is already minimal at rank `0`). -/
def Bound.loRank : Bound → Nat
  | .negInf => 0
  | .fin _ => 1
  | .posInf => 2

/-- Widening rank for an upper bound (`+∞` is already maximal at rank `0`). -/
def Bound.hiRank : Bound → Nat
  | .posInf => 0
  | .fin _ => 1
  | .negInf => 2

/-- Finite widening rank of an interval (bounded by `5`).
    Every strict widening step strictly decreases `widenRank`. -/
def Interval.widenRank : Interval → Nat
  | .bot => 5
  | .iv lo hi => lo.loRank + hi.hiRank

theorem Interval.widenRank_le_five (a : Interval) : a.widenRank ≤ 5 := by
  cases a with
  | bot => simp [Interval.widenRank]
  | iv lo hi =>
    cases lo <;> cases hi <;> simp [Interval.widenRank, Bound.loRank, Bound.hiRank]

theorem Interval.widenRank_le (prev next : Interval) :
    (Interval.widen prev next).widenRank ≤ prev.widenRank := by
  cases prev with
  | bot => exact Interval.widenRank_le_five next
  | iv l1 h1 =>
    cases next with
    | bot => exact Nat.le_refl _
    | iv l2 h2 =>
      simp only [Interval.widen, Interval.widenRank]
      have hL : (if l1.ble l2 then l1 else Bound.negInf).loRank ≤ l1.loRank := by
        cases l1.ble l2 <;> simp [Bound.loRank]
      have hH : (if h2.ble h1 then h1 else Bound.posInf).hiRank ≤ h1.hiRank := by
        cases h2.ble h1 <;> simp [Bound.hiRank]
      omega

/-- **Strict Widening Rank Descent**: if `next` is not already subsumed by `prev`
    (`¬ Interval.le next prev`), then `widen prev next` has strictly smaller `widenRank`. -/
theorem Interval.widenRank_lt_of_not_le {prev next : Interval}
    (hnot : ¬ Interval.le next prev) :
    (Interval.widen prev next).widenRank < prev.widenRank := by
  cases prev with
  | bot =>
    cases next with
    | bot => exact absurd rfl hnot
    | iv l2 h2 =>
      cases l2 <;> cases h2 <;> simp [Interval.widen, Interval.widenRank, Bound.loRank, Bound.hiRank]
  | iv l1 h1 =>
    cases next with
    | bot => exact absurd rfl hnot
    | iv l2 h2 =>
      simp only [Interval.le, Interval.ble, Bool.and_eq_true, not_and] at hnot
      simp only [Interval.widen, Interval.widenRank]
      by_cases hl : l1.ble l2 = true
      · have hh : h2.ble h1 = false := by
          cases hc : h2.ble h1
          · rfl
          · exact absurd hc (hnot hl)
        simp only [hl, hh, ↓reduceIte, Bool.false_eq_true]
        have hhiPos : 0 < h1.hiRank := by
          cases h1 with
          | posInf =>
            have : h2.ble .posInf = true := Bound.le_posInf h2
            rw [this] at hh; cases hh
          | fin _ => simp [Bound.hiRank]
          | negInf => simp [Bound.hiRank]
        have hZero : Bound.posInf.hiRank = 0 := rfl
        rw [hZero]
        omega
      · have hlF : l1.ble l2 = false := by
          cases hc : l1.ble l2
          · rfl
          · exact absurd hc hl
        simp only [hlF, Bool.false_eq_true, ↓reduceIte]
        have hloPos : 0 < l1.loRank := by
          cases l1 with
          | negInf =>
            have : Bound.negInf.ble l2 = true := Bound.negInf_le l2
            rw [this] at hlF; cases hlF
          | fin _ => simp [Bound.loRank]
          | posInf => simp [Bound.loRank]
        have hH : (if h2.ble h1 then h1 else Bound.posInf).hiRank ≤ h1.hiRank := by
          cases h2.ble h1 <;> simp [Bound.hiRank]
        have hZero : Bound.negInf.loRank = 0 := rfl
        rw [hZero]
        omega

/-- If `next ⊑ prev`, widening is a no-op (`widen prev next = prev`). -/
theorem Interval.widen_eq_of_le {prev next : Interval} (hle : Interval.le next prev) :
    Interval.widen prev next = prev := by
  cases prev with
  | bot =>
    cases next with
    | bot => rfl
    | iv _ _ => simp [Interval.le, Interval.ble] at hle
  | iv l1 h1 =>
    cases next with
    | bot => rfl
    | iv l2 h2 =>
      simp only [Interval.le, Interval.ble, Bool.and_eq_true] at hle
      simp [Interval.widen, hle.1, hle.2]

/-! ## 3. Fixed-Width Abstract Environments and Linear Widening Rank -/

/-- Abstract environment as a list of intervals indexed by variable ID `0 .. V-1`. -/
abbrev AbsEnv := List Interval

/-- Concrete store mapping variable IDs to integers. -/
abbrev Store := Nat → Int

/-- Concrete store update. -/
def updStore (σ : Store) (x : Nat) (v : Int) : Store :=
  fun y => if y == x then v else σ y

/-- Lookup variable `x` in `e` (out-of-bounds defaults to `Interval.top`). -/
def envGet (e : AbsEnv) (x : Nat) : Interval :=
  e.getD x .top

/-- Update variable `x` in `e` (preserves `e.length`). -/
def envSet (e : AbsEnv) (x : Nat) (iv : Interval) : AbsEnv :=
  e.set x iv

theorem envSet_length (e : AbsEnv) (x : Nat) (iv : Interval) :
    (envSet e x iv).length = e.length :=
  List.length_set

/-- Concrete store `σ` satisfies abstract environment `e`. -/
def envHolds (e : AbsEnv) (σ : Store) : Prop :=
  ∀ x : Nat, (envGet e x).mem (σ x)

/-- Decidable pointwise inclusion `e1 ⊑ e2`. -/
def envBle : AbsEnv → AbsEnv → Bool
  | [], [] => true
  | a :: as, b :: bs => a.ble b && envBle as bs
  | _, _ => false

/-- Propositional pointwise inclusion `e1 ⊑ e2`. -/
def envLe (e1 e2 : AbsEnv) : Prop := envBle e1 e2 = true

/-- Pointwise join of two abstract environments. -/
def envJoin (e1 e2 : AbsEnv) : AbsEnv :=
  List.zipWith Interval.join e1 e2

/-- Pointwise widening of two abstract environments. -/
def envWiden (e1 e2 : AbsEnv) : AbsEnv :=
  List.zipWith Interval.widen e1 e2

/-- Total widening rank of an abstract environment (sum of per-variable ranks, `≤ 5 * e.length`). -/
def envWidenRank : AbsEnv → Nat
  | [] => 0
  | a :: as => a.widenRank + envWidenRank as

theorem envWidenRank_le_five_mul (e : AbsEnv) : envWidenRank e ≤ 5 * e.length := by
  induction e with
  | nil => simp [envWidenRank]
  | cons a as ih =>
    simp only [envWidenRank, List.length_cons]
    have ha := Interval.widenRank_le_five a
    omega

theorem envLe_length {e1 e2 : AbsEnv} (h : envLe e1 e2) : e1.length = e2.length := by
  induction e1 generalizing e2 with
  | nil =>
    cases e2 with
    | nil => rfl
    | cons _ _ => simp [envLe, envBle] at h
  | cons a as ih =>
    cases e2 with
    | nil => simp [envLe, envBle] at h
    | cons b bs =>
      simp only [envLe, envBle, Bool.and_eq_true] at h
      simp [ih h.2]

theorem envLe_refl (e : AbsEnv) : envLe e e := by
  induction e with
  | nil => rfl
  | cons a as ih =>
    simp only [envLe, envBle, Bool.and_eq_true]
    exact ⟨Interval.le_refl a, ih⟩

theorem envLe_trans {e1 e2 e3 : AbsEnv} (h1 : envLe e1 e2) (h2 : envLe e2 e3) :
    envLe e1 e3 := by
  induction e1 generalizing e2 e3 with
  | nil =>
    cases e2 <;> cases e3 <;> simp [envLe, envBle] at h1 h2 ⊢
  | cons a as ih =>
    cases e2 with
    | nil => simp [envLe, envBle] at h1
    | cons b bs =>
      cases e3 with
      | nil => simp [envLe, envBle] at h2
      | cons c cs =>
        simp only [envLe, envBle, Bool.and_eq_true] at h1 h2 ⊢
        exact ⟨Interval.le_trans h1.1 h2.1, ih h1.2 h2.2⟩

theorem envGet_le_of_envLe {e1 e2 : AbsEnv} (h : envLe e1 e2) (x : Nat) :
    Interval.le (envGet e1 x) (envGet e2 x) := by
  induction e1 generalizing e2 x with
  | nil =>
    cases e2 with
    | nil => exact Interval.le_refl _
    | cons _ _ => simp [envLe, envBle] at h
  | cons a as ih =>
    cases e2 with
    | nil => simp [envLe, envBle] at h
    | cons b bs =>
      simp only [envLe, envBle, Bool.and_eq_true] at h
      cases x with
      | zero => exact h.1
      | succ k => simpa [envGet] using ih h.2 k

theorem envHolds_mono {e1 e2 : AbsEnv} {σ : Store}
    (hle : envLe e1 e2) (hh : envHolds e1 σ) : envHolds e2 σ := by
  intro x
  exact Interval.le_sound (envGet_le_of_envLe hle x) (hh x)

theorem envGet_set_eq (e : AbsEnv) (x : Nat) (iv : Interval) (hx : x < e.length) :
    envGet (envSet e x iv) x = iv := by
  induction e generalizing x with
  | nil => simp at hx
  | cons a as ih =>
    cases x with
    | zero => simp [envGet, envSet]
    | succ k =>
      simp only [List.length_cons] at hx
      simpa [envGet, envSet] using ih k (by omega)

theorem envGet_set_ge (e : AbsEnv) (x : Nat) (iv : Interval) (hx : e.length ≤ x) :
    envGet (envSet e x iv) x = .top := by
  induction e generalizing x with
  | nil => simp [envGet, envSet]
  | cons a as ih =>
    cases x with
    | zero => simp at hx
    | succ k =>
      simp only [List.length_cons] at hx
      simpa [envGet, envSet] using ih k (by omega)

theorem envGet_set_ne (e : AbsEnv) (x y : Nat) (iv : Interval) (hne : y ≠ x) :
    envGet (envSet e x iv) y = envGet e y := by
  induction e generalizing x y with
  | nil => simp [envGet, envSet]
  | cons a as ih =>
    cases x with
    | zero =>
      cases y with
      | zero => exact absurd rfl hne
      | succ k => simp [envGet, envSet]
    | succ kx =>
      cases y with
      | zero => simp [envGet, envSet]
      | succ ky =>
        simpa [envGet, envSet] using ih kx ky (by omega)

theorem envHolds_set {e : AbsEnv} {σ : Store} (x : Nat) {iv : Interval} {v : Int}
    (hh : envHolds e σ) (hv : iv.mem v) :
    envHolds (envSet e x iv) (updStore σ x v) := by
  intro y
  by_cases hyx : y = x
  · subst hyx
    simp only [updStore, beq_self_eq_true, ↓reduceIte]
    by_cases hlt : y < e.length
    · rw [envGet_set_eq e y iv hlt]; exact hv
    · rw [envGet_set_ge e y iv (by omega)]; exact Interval.mem_top v
  · rw [envGet_set_ne e x y iv hyx]
    have hbeq : (y == x) = false := beq_false_of_ne hyx
    simp only [updStore, hbeq, Bool.false_eq_true, ↓reduceIte]
    exact hh y

theorem envJoin_length {e1 e2 : AbsEnv} (hlen : e1.length = e2.length) :
    (envJoin e1 e2).length = e1.length := by
  simp [envJoin, hlen]

theorem envWiden_length {e1 e2 : AbsEnv} (hlen : e1.length = e2.length) :
    (envWiden e1 e2).length = e1.length := by
  simp [envWiden, hlen]

theorem envLe_join_left {e1 e2 : AbsEnv} (hlen : e1.length = e2.length) :
    envLe e1 (envJoin e1 e2) := by
  induction e1 generalizing e2 with
  | nil => cases e2 <;> simp [envLe, envBle, envJoin] at hlen ⊢
  | cons a as ih =>
    cases e2 with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [envJoin, List.zipWith_cons_cons, envLe, envBle, Bool.and_eq_true]
      exact ⟨Interval.le_join_left a b, ih hlen⟩

theorem envLe_join_right {e1 e2 : AbsEnv} (hlen : e1.length = e2.length) :
    envLe e2 (envJoin e1 e2) := by
  induction e1 generalizing e2 with
  | nil => cases e2 <;> simp [envLe, envBle, envJoin] at hlen ⊢
  | cons a as ih =>
    cases e2 with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [envJoin, List.zipWith_cons_cons, envLe, envBle, Bool.and_eq_true]
      exact ⟨Interval.le_join_right a b, ih hlen⟩

theorem envLe_widen_left {e1 e2 : AbsEnv} (hlen : e1.length = e2.length) :
    envLe e1 (envWiden e1 e2) := by
  induction e1 generalizing e2 with
  | nil => cases e2 <;> simp [envLe, envBle, envWiden] at hlen ⊢
  | cons a as ih =>
    cases e2 with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [envWiden, List.zipWith_cons_cons, envLe, envBle, Bool.and_eq_true]
      exact ⟨Interval.le_widen_left a b, ih hlen⟩

theorem envLe_widen_right {e1 e2 : AbsEnv} (hlen : e1.length = e2.length) :
    envLe e2 (envWiden e1 e2) := by
  induction e1 generalizing e2 with
  | nil => cases e2 <;> simp [envLe, envBle, envWiden] at hlen ⊢
  | cons a as ih =>
    cases e2 with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [envWiden, List.zipWith_cons_cons, envLe, envBle, Bool.and_eq_true]
      exact ⟨Interval.le_widen_right a b, ih hlen⟩

theorem envWidenRank_le {e1 e2 : AbsEnv} (hlen : e1.length = e2.length) :
    envWidenRank (envWiden e1 e2) ≤ envWidenRank e1 := by
  induction e1 generalizing e2 with
  | nil => cases e2 <;> simp [envWiden, envWidenRank] at hlen ⊢
  | cons a as ih =>
    cases e2 with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hStep : envWiden (a :: as) (b :: bs) = Interval.widen a b :: envWiden as bs := rfl
      rw [hStep]
      simp only [envWidenRank]
      have h1 := Interval.widenRank_le a b
      have h2 := ih hlen
      omega

/-- **Environment Strict Widening Rank Descent**:
    whenever `e2` is not subsumed by `e1` (`¬ envLe e2 e1`), widening strictly
    decreases the environment rank `envWidenRank`. -/
theorem envWidenRank_lt_of_not_le {e1 e2 : AbsEnv}
    (hlen : e1.length = e2.length) (hnot : ¬ envLe e2 e1) :
    envWidenRank (envWiden e1 e2) < envWidenRank e1 := by
  induction e1 generalizing e2 with
  | nil =>
    cases e2 with
    | nil => exact absurd rfl hnot
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases e2 with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [envLe, envBle, Bool.and_eq_true, not_and] at hnot
      have hStep : envWiden (a :: as) (b :: bs) = Interval.widen a b :: envWiden as bs := rfl
      rw [hStep]
      simp only [envWidenRank]
      by_cases hab : Interval.le b a
      · have hrest : ¬ envLe bs as := hnot hab
        have h1 := Interval.widenRank_le a b
        have h2 := ih hlen hrest
        omega
      · have h1 := Interval.widenRank_lt_of_not_le hab
        have h2 := envWidenRank_le hlen
        omega

/-! ## 4. Expressions, Nested-Loop IR, and Concrete Big-Step Semantics -/

/-- Pure arithmetic / clamped range expression inside loop bodies. -/
inductive Expr where
  | lit (n : Int)
  | var (x : Nat)
  | add (a b : Expr)
  | sub (a b : Expr)
  | clamp (e : Expr) (lo hi : Int)
  deriving DecidableEq, Repr

/-- Concrete expression evaluation. -/
def evalExpr (σ : Store) : Expr → Int
  | .lit n => n
  | .var x => σ x
  | .add a b => evalExpr σ a + evalExpr σ b
  | .sub a b => evalExpr σ a - evalExpr σ b
  | .clamp e lo hi =>
      let v := evalExpr σ e
      if v < lo then lo else if hi < v then hi else v

/-- Abstract interval transfer for expressions (fail-closed to `top` on inverted clamp). -/
def absEval (e : AbsEnv) : Expr → Interval
  | .lit n => Interval.const n
  | .var x => envGet e x
  | .add a b => Interval.add (absEval e a) (absEval e b)
  | .sub a b => Interval.sub (absEval e a) (absEval e b)
  | .clamp _ lo hi => if decide (lo ≤ hi) then .iv (.fin lo) (.fin hi) else .top

theorem absEval_sound {e : AbsEnv} {σ : Store} (hh : envHolds e σ) (expr : Expr) :
    (absEval e expr).mem (evalExpr σ expr) := by
  induction expr with
  | lit n => exact Interval.mem_const n
  | var x => exact hh x
  | add a b iha ihb => exact Interval.add_sound iha ihb
  | sub a b iha ihb => exact Interval.sub_sound iha ihb
  | clamp inner lo hi _ =>
    simp only [absEval, evalExpr]
    by_cases hle : lo ≤ hi
    · simp only [decide_eq_true hle, ↓reduceIte, Interval.mem, Bound.le, Bound.ble,
        decide_eq_true_eq]
      split <;> (try split) <;> omega
    · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
      exact Interval.mem_top _

theorem absEval_mono {e1 e2 : AbsEnv} (hle : envLe e1 e2) (expr : Expr) :
    Interval.le (absEval e1 expr) (absEval e2 expr) := by
  induction expr with
  | lit _ => exact Interval.le_refl _
  | var x => exact envGet_le_of_envLe hle x
  | add _ _ iha ihb => exact Interval.add_mono iha ihb
  | sub _ _ iha ihb => exact Interval.sub_mono iha ihb
  | clamp _ lo hi _ =>
    simp only [absEval]
    exact Interval.le_refl _

/-- Nested-loop statement IR with explicit node IDs (`nid`). -/
inductive Stmt where
  | assign (nid : Nat) (x : Nat) (rhs : Expr)
  | seq (nid : Nat) (s1 s2 : Stmt)
  | branch (nid : Nat) (s1 s2 : Stmt)
  | loop (nid : Nat) (varId : Nat) (initExpr : Expr) (body : Stmt)
  deriving DecidableEq, Repr

/-- AST node count. -/
def Stmt.size : Stmt → Nat
  | .assign _ _ _ => 1
  | .seq _ s1 s2 => 1 + s1.size + s2.size
  | .branch _ s1 s2 => 1 + s1.size + s2.size
  | .loop _ _ _ b => 1 + b.size

/-- Count of loop nodes in a statement. -/
def Stmt.numLoops : Stmt → Nat
  | .assign _ _ _ => 0
  | .seq _ s1 s2 => s1.numLoops + s2.numLoops
  | .branch _ s1 s2 => s1.numLoops + s2.numLoops
  | .loop _ _ _ b => 1 + b.numLoops

/-- List of all loop node IDs appearing in a statement. -/
def Stmt.loopIds : Stmt → List Nat
  | .assign _ _ _ => []
  | .seq _ s1 s2 => s1.loopIds ++ s2.loopIds
  | .branch _ s1 s2 => s1.loopIds ++ s2.loopIds
  | .loop nid _ _ b => nid :: b.loopIds

theorem Stmt.numLoops_le_size (s : Stmt) : s.numLoops ≤ s.size := by
  induction s <;> simp [Stmt.numLoops, Stmt.size] <;> omega

/-- Uniqueness invariant on loop node IDs (required for sound loop-keyed memoization). -/
inductive UniqueLoopIds : Stmt → Prop where
  | assign (nid x : Nat) (rhs : Expr) : UniqueLoopIds (.assign nid x rhs)
  | seq (nid : Nat) (s1 s2 : Stmt) :
      UniqueLoopIds s1 → UniqueLoopIds s2 →
      (∀ k, k ∈ s1.loopIds → k ∉ s2.loopIds) →
      UniqueLoopIds (.seq nid s1 s2)
  | branch (nid : Nat) (s1 s2 : Stmt) :
      UniqueLoopIds s1 → UniqueLoopIds s2 →
      (∀ k, k ∈ s1.loopIds → k ∉ s2.loopIds) →
      UniqueLoopIds (.branch nid s1 s2)
  | loop (nid varId : Nat) (initExpr : Expr) (body : Stmt) :
      UniqueLoopIds body → nid ∉ body.loopIds →
      UniqueLoopIds (.loop nid varId initExpr body)

/- Concrete big-step semantics for nested-loop statements and finite loop iteration. -/
mutual
  /-- Big-step execution relation `ExecStmt s σ σ'`. -/
  inductive ExecStmt : Stmt → Store → Store → Prop where
    | assign (nid x : Nat) (rhs : Expr) (σ : Store) :
        ExecStmt (.assign nid x rhs) σ (updStore σ x (evalExpr σ rhs))
    | seq (nid : Nat) (s1 s2 : Stmt) (σ σ1 σ2 : Store) :
        ExecStmt s1 σ σ1 → ExecStmt s2 σ1 σ2 → ExecStmt (.seq nid s1 s2) σ σ2
    | branchL (nid : Nat) (s1 s2 : Stmt) (σ σ' : Store) :
        ExecStmt s1 σ σ' → ExecStmt (.branch nid s1 s2) σ σ'
    | branchR (nid : Nat) (s1 s2 : Stmt) (σ σ' : Store) :
        ExecStmt s2 σ σ' → ExecStmt (.branch nid s1 s2) σ σ'
    | loop (nid x : Nat) (initExpr : Expr) (body : Stmt) (σ σ' : Store) :
        ExecLoop body (updStore σ x (evalExpr σ initExpr)) σ' →
        ExecStmt (.loop nid x initExpr body) σ σ'

  /-- Reflexive-transitive finite loop body execution `ExecLoop body σ σ'`. -/
  inductive ExecLoop : Stmt → Store → Store → Prop where
    | zero (body : Stmt) (σ : Store) : ExecLoop body σ σ
    | step (body : Stmt) (σ σ1 σ2 : Store) :
        ExecStmt body σ σ1 → ExecLoop body σ1 σ2 → ExecLoop body σ σ2
end

/-- Structural loop-invariant preservation lemma over `ExecLoop`. -/
theorem ExecLoop_preserve {body : Stmt} {P : Store → Prop}
    (hStep : ∀ σ σ', P σ → ExecStmt body σ σ' → P σ') :
    ∀ {σ σ'}, P σ → ExecLoop body σ σ' → P σ'
  | _, _, hP, .zero _ _ => hP
  | _, _, hP, .step _ _ _ _ hSt hRest =>
      ExecLoop_preserve hStep (hStep _ _ hP hSt) hRest

/-! ## 5. Subsumption-Keyed Memo Table & Potential Function -/

/-- Memo table mapping loop node IDs to their cached `(widenedIn, widenedOut)` summaries. -/
abbrev Memo := List (Nat × (AbsEnv × AbsEnv))

/-- Lookup the latest cached summary for loop node `nid`. -/
def memoGet : Memo → Nat → Option (AbsEnv × AbsEnv)
  | [], _ => none
  | (k, v) :: rest, nid => if k == nid then some v else memoGet rest nid

/-- Insert or shadow a cached summary for loop node `nid`. -/
def memoSet (m : Memo) (nid : Nat) (entry : AbsEnv × AbsEnv) : Memo :=
  (nid, entry) :: m

theorem memoGet_set_eq (m : Memo) (nid : Nat) (entry : AbsEnv × AbsEnv) :
    memoGet (memoSet m nid entry) nid = some entry := by
  simp [memoGet, memoSet]

theorem memoGet_set_ne (m : Memo) (nid k : Nat) (entry : AbsEnv × AbsEnv) (hne : nid ≠ k) :
    memoGet (memoSet m nid entry) k = memoGet m k := by
  have hbeq : (nid == k) = false := beq_false_of_ne hne
  simp [memoGet, memoSet, hbeq]

/-- Width well-formedness: every cached environment has length `V`. -/
def MemoWF (V : Nat) (m : Memo) : Prop :=
  ∀ nid cIn cOut, memoGet m nid = some (cIn, cOut) → cIn.length = V ∧ cOut.length = V

theorem MemoWF_nil (V : Nat) : MemoWF V [] := by
  intro _ _ _ h; simp [memoGet] at h

theorem MemoWF_set {V : Nat} {m : Memo} {nid : Nat} {cIn cOut : AbsEnv}
    (hwf : MemoWF V m) (hIn : cIn.length = V) (hOut : cOut.length = V) :
    MemoWF V (memoSet m nid (cIn, cOut)) := by
  intro k a b hget
  by_cases hEq : nid = k
  · subst hEq
    rw [memoGet_set_eq] at hget
    cases hget
    exact ⟨hIn, hOut⟩
  · rw [memoGet_set_ne m nid k _ hEq] at hget
    exact hwf k a b hget

/-- Per-loop potential: unvisited loops have potential `5 * V + 1`; visited loops have
    potential `envWidenRank cIn ≤ 5 * V`. Every cache miss strictly drops this potential. -/
def loopPot (m : Memo) (V : Nat) (nid : Nat) : Nat :=
  match memoGet m nid with
  | none => 5 * V + 1
  | some (cIn, _) => envWidenRank cIn

/-- Total memo potential of a statement `s` under memo table `m`. -/
def stmtPot (m : Memo) (V : Nat) : Stmt → Nat
  | .assign _ _ _ => 0
  | .seq _ s1 s2 => stmtPot m V s1 + stmtPot m V s2
  | .branch _ s1 s2 => stmtPot m V s1 + stmtPot m V s2
  | .loop nid _ _ b => loopPot m V nid + stmtPot m V b

theorem stmtPot_nil (V : Nat) (s : Stmt) :
    stmtPot [] V s = s.numLoops * (5 * V + 1) := by
  induction s with
  | assign _ _ _ => simp [stmtPot, Stmt.numLoops]
  | seq _ s1 s2 ih1 ih2 =>
    simp only [stmtPot, Stmt.numLoops, ih1, ih2]
    exact (Nat.add_mul s1.numLoops s2.numLoops (5 * V + 1)).symm
  | branch _ s1 s2 ih1 ih2 =>
    simp only [stmtPot, Stmt.numLoops, ih1, ih2]
    exact (Nat.add_mul s1.numLoops s2.numLoops (5 * V + 1)).symm
  | loop nid _ _ b ih =>
    simp only [stmtPot, Stmt.numLoops, loopPot, memoGet, ih]
    rw [Nat.add_mul, Nat.one_mul]

theorem stmtPot_eq_of_agree {m1 m2 : Memo} {V : Nat} {s : Stmt}
    (hagree : ∀ k, k ∈ s.loopIds → memoGet m1 k = memoGet m2 k) :
    stmtPot m1 V s = stmtPot m2 V s := by
  induction s with
  | assign _ _ _ => rfl
  | seq _ s1 s2 ih1 ih2 =>
    simp only [stmtPot]
    have h1 := ih1 (fun k hk => hagree k (List.mem_append_left _ hk))
    have h2 := ih2 (fun k hk => hagree k (List.mem_append_right _ hk))
    omega
  | branch _ s1 s2 ih1 ih2 =>
    simp only [stmtPot]
    have h1 := ih1 (fun k hk => hagree k (List.mem_append_left _ hk))
    have h2 := ih2 (fun k hk => hagree k (List.mem_append_right _ hk))
    omega
  | loop nid _ _ b ih =>
    simp only [stmtPot, loopPot]
    have hnid := hagree nid (by simp [Stmt.loopIds])
    have hb := ih (fun k hk => hagree k (List.mem_cons_of_mem _ hk))
    rw [hnid, hb]

/-- Predicate that a statement `sub` is a sub-statement (specifically a loop) of `root`. -/
def IsLoopSubstmt (nid x : Nat) (initExpr : Expr) (body : Stmt) : Stmt → Prop
  | .assign _ _ _ => False
  | .seq _ s1 s2 => IsLoopSubstmt nid x initExpr body s1 ∨ IsLoopSubstmt nid x initExpr body s2
  | .branch _ s1 s2 => IsLoopSubstmt nid x initExpr body s1 ∨ IsLoopSubstmt nid x initExpr body s2
  | .loop nid' x' init' b' =>
      (nid = nid' ∧ x = x' ∧ initExpr = init' ∧ body = b') ∨
      IsLoopSubstmt nid x initExpr body b'

theorem IsLoopSubstmt_mem_loopIds {nid x : Nat} {initExpr : Expr} {body s : Stmt}
    (h : IsLoopSubstmt nid x initExpr body s) : nid ∈ s.loopIds := by
  induction s with
  | assign _ _ _ => exact False.elim h
  | seq _ s1 s2 ih1 ih2 =>
    rcases h with h1 | h2
    · exact List.mem_append_left _ (ih1 h1)
    · exact List.mem_append_right _ (ih2 h2)
  | branch _ s1 s2 ih1 ih2 =>
    rcases h with h1 | h2
    · exact List.mem_append_left _ (ih1 h1)
    · exact List.mem_append_right _ (ih2 h2)
  | loop nid' _ _ b' ih =>
    rcases h with ⟨rfl, _, _, _⟩ | hb
    · simp [Stmt.loopIds]
    · exact List.mem_cons_of_mem _ (ih hb)

/-- Semantic soundness invariant for a memo table `m` relative to `s`:
    every cached loop summary `(cIn, cOut)` for a loop inside `s` over-approximates
    all concrete executions of that loop starting from stores satisfying `cIn`. -/
def MemoSound (s : Stmt) (m : Memo) : Prop :=
  ∀ nid x initExpr body cIn cOut,
    IsLoopSubstmt nid x initExpr body s →
    memoGet m nid = some (cIn, cOut) →
    ∀ σ σ', envHolds cIn σ → ExecStmt (.loop nid x initExpr body) σ σ' → envHolds cOut σ'

theorem MemoSound_nil (s : Stmt) : MemoSound s [] := by
  intro _ _ _ _ _ _ _ hget; simp [memoGet] at hget

theorem MemoSound_seq_left {nid : Nat} {s1 s2 : Stmt} {m : Memo}
    (h : MemoSound (.seq nid s1 s2) m) : MemoSound s1 m := by
  intro ln x ie b cIn cOut hsub hget
  exact h ln x ie b cIn cOut (Or.inl hsub) hget

theorem MemoSound_seq_right {nid : Nat} {s1 s2 : Stmt} {m : Memo}
    (h : MemoSound (.seq nid s1 s2) m) : MemoSound s2 m := by
  intro ln x ie b cIn cOut hsub hget
  exact h ln x ie b cIn cOut (Or.inr hsub) hget

theorem MemoSound_branch_left {nid : Nat} {s1 s2 : Stmt} {m : Memo}
    (h : MemoSound (.branch nid s1 s2) m) : MemoSound s1 m := by
  intro ln x ie b cIn cOut hsub hget
  exact h ln x ie b cIn cOut (Or.inl hsub) hget

theorem MemoSound_branch_right {nid : Nat} {s1 s2 : Stmt} {m : Memo}
    (h : MemoSound (.branch nid s1 s2) m) : MemoSound s2 m := by
  intro ln x ie b cIn cOut hsub hget
  exact h ln x ie b cIn cOut (Or.inr hsub) hget

theorem MemoSound_loop_body {nid x : Nat} {ie : Expr} {b : Stmt} {m : Memo}
    (h : MemoSound (.loop nid x ie b) m) : MemoSound b m := by
  intro ln lx lie lb cIn cOut hsub hget
  exact h ln lx lie lb cIn cOut (Or.inr hsub) hget

theorem MemoSound_of_agree {s : Stmt} {m1 m2 : Memo}
    (hs : MemoSound s m1)
    (hagree : ∀ k, k ∈ s.loopIds → memoGet m2 k = memoGet m1 k) :
    MemoSound s m2 := by
  intro ln x ie b cIn cOut hsub hget
  have hmem := IsLoopSubstmt_mem_loopIds hsub
  rw [hagree ln hmem] at hget
  exact hs ln x ie b cIn cOut hsub hget

/-! ## 6. Memoized Static Range Widening Fixpoint Analyzer (S77) -/

/-- Bounded-fuel widening fixpoint loop over a loop body analyzer `stepBody`.
    Because `envWidenRank hCur ≤ 5 * V`, `fuel = 5 * V + 1` is mathematically guaranteed
    to reach a post-fixpoint (`envLe hNext hCur`) before fuel is exhausted. -/
def fixpointWiden
    (stepBody : AbsEnv → Memo → AbsEnv × Memo × Nat)
    : Nat → AbsEnv → Memo → AbsEnv × Memo × Nat
  | 0, hCur, m => (hCur, m, 0)
  | fuel + 1, hCur, m =>
      let (hNext, m1, cBody) := stepBody hCur m
      if envBle hNext hCur then
        (hCur, m1, cBody + 1)
      else
        let hW := envWiden hCur hNext
        let (hFix, m2, cRest) := fixpointWiden stepBody fuel hW m1
        (hFix, m2, cBody + 1 + cRest)

/-- Structural memoized static range widening analyzer with exact work step counter.
    `V` is the fixed environment width (`e.length = V`). -/
def analyzeStmt (V : Nat) : Stmt → AbsEnv → Memo → AbsEnv × Memo × Nat
  | .assign _ x rhs, e, m =>
      (envSet e x (absEval e rhs), m, 1)
  | .seq _ s1 s2, e, m =>
      let (e1, m1, c1) := analyzeStmt V s1 e m
      let (e2, m2, c2) := analyzeStmt V s2 e1 m1
      (e2, m2, 1 + c1 + c2)
  | .branch _ s1 s2, e, m =>
      let (e1, m1, c1) := analyzeStmt V s1 e m
      let (e2, m2, c2) := analyzeStmt V s2 e m1
      (envJoin e1 e2, m2, 1 + c1 + c2)
  | .loop nid x initExpr body, e, m =>
      match memoGet m nid with
      | some (cIn, cOut) =>
          if envBle e cIn then
            -- Monotonic subsumption cache hit: O(1) step, zero body re-traversal!
            (cOut, m, 1)
          else
            -- Cache miss: widen entry environment, run bounded widening fixpoint, cache summary.
            let wIn := envWiden cIn e
            let h0 := envSet wIn x (absEval wIn initExpr)
            let (hFix, mFix, cFix) := fixpointWiden (analyzeStmt V body) (5 * V + 1) h0 m
            let mFinal := memoSet mFix nid (wIn, hFix)
            (hFix, mFinal, 1 + cFix)
      | none =>
          -- First visit to loop `nid`: run bounded widening fixpoint and cache summary.
          let h0 := envSet e x (absEval e initExpr)
          let (hFix, mFix, cFix) := fixpointWiden (analyzeStmt V body) (5 * V + 1) h0 m
          let mFinal := memoSet mFix nid (e, hFix)
          (hFix, mFinal, 1 + cFix)

/-- Top-level entry point for S77 memoized static range widening analysis. -/
def analyzeMemo (s : Stmt) (e0 : AbsEnv) : AbsEnv × Memo × Nat :=
  analyzeStmt e0.length s e0 []

/-! ## 7. Complexity Coefficients `A(s)` and `B(s)` for Amortized Potential Proof -/

/-- Base step budget `A(s)` for a single cache-hit / non-loop traversal of `s`.
    Notice `A(loop ...) = 1` — loops never multiply `A(body)`! -/
def baseSteps : Stmt → Nat
  | .assign _ _ _ => 1
  | .seq _ s1 s2 => 1 + baseSteps s1 + baseSteps s2
  | .branch _ s1 s2 => 1 + baseSteps s1 + baseSteps s2
  | .loop _ _ _ _ => 1

/-- Amortized per-potential-drop step multiplier `B(s)` for width `V`. -/
def slopeSteps (V : Nat) : Stmt → Nat
  | .assign _ _ _ => 0
  | .seq _ s1 s2 => Nat.max (slopeSteps V s1) (slopeSteps V s2)
  | .branch _ s1 s2 => Nat.max (slopeSteps V s1) (slopeSteps V s2)
  | .loop _ _ _ b => Nat.max ((5 * V + 1) * (1 + baseSteps b)) (slopeSteps V b)

theorem baseSteps_le_size (s : Stmt) : baseSteps s ≤ s.size := by
  induction s <;> simp [baseSteps, Stmt.size] <;> omega

theorem slopeSteps_le_poly (V : Nat) (s : Stmt) :
    slopeSteps V s ≤ (5 * V + 1) * (1 + s.size) := by
  induction s with
  | assign _ _ _ => simp [slopeSteps]
  | seq _ s1 s2 ih1 ih2 =>
    simp only [slopeSteps, Stmt.size]
    have h1 : (5 * V + 1) * (1 + s1.size) ≤ (5 * V + 1) * (1 + (1 + s1.size + s2.size)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (5 * V + 1) * (1 + s2.size) ≤ (5 * V + 1) * (1 + (1 + s1.size + s2.size)) :=
      Nat.mul_le_mul_left _ (by omega)
    exact Nat.max_le.2 ⟨Nat.le_trans ih1 h1, Nat.le_trans ih2 h2⟩
  | branch _ s1 s2 ih1 ih2 =>
    simp only [slopeSteps, Stmt.size]
    have h1 : (5 * V + 1) * (1 + s1.size) ≤ (5 * V + 1) * (1 + (1 + s1.size + s2.size)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (5 * V + 1) * (1 + s2.size) ≤ (5 * V + 1) * (1 + (1 + s1.size + s2.size)) :=
      Nat.mul_le_mul_left _ (by omega)
    exact Nat.max_le.2 ⟨Nat.le_trans ih1 h1, Nat.le_trans ih2 h2⟩
  | loop _ _ _ b ih =>
    simp only [slopeSteps, Stmt.size]
    have hb := baseSteps_le_size b
    have h1 : (5 * V + 1) * (1 + baseSteps b) ≤ (5 * V + 1) * (1 + (1 + b.size)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (5 * V + 1) * (1 + b.size) ≤ (5 * V + 1) * (1 + (1 + b.size)) :=
      Nat.mul_le_mul_left _ (by omega)
    exact Nat.max_le.2 ⟨h1, Nat.le_trans ih h2⟩

/-! ## 8. Widening Fixpoint Correctness, Termination, and Step Bound -/

/-- Combined invariant proved for `fixpointWiden` when `fuel > envWidenRank hCur`:
    1. Length & `MemoWF` preserved,
    2. `MemoSound` preserved,
    3. `hCur ⊑ hFix` (inflationary),
    4. `hFix` is a sound inductive invariant of `ExecLoop body`,
    5. Memo only mutates keys in `body.loopIds`,
    6. Potential `stmtPot` is non-increasing and steps obey the amortized potential bound. -/
theorem fixpointWiden_spec
    (V : Nat) (body : Stmt)
    (hBodySpec : ∀ (e : AbsEnv) (m : Memo),
      e.length = V → MemoWF V m → MemoSound body m →
      let res := analyzeStmt V body e m
      res.1.length = V ∧
      MemoWF V res.2.1 ∧
      MemoSound body res.2.1 ∧
      (∀ σ σ', envHolds e σ → ExecStmt body σ σ' → envHolds res.1 σ') ∧
      (∀ k, k ∉ body.loopIds → memoGet res.2.1 k = memoGet m k) ∧
      stmtPot res.2.1 V body ≤ stmtPot m V body ∧
      res.2.2 ≤ baseSteps body + slopeSteps V body * (stmtPot m V body - stmtPot res.2.1 V body)) :
    ∀ (fuel : Nat) (hCur : AbsEnv) (m : Memo),
      hCur.length = V →
      envWidenRank hCur < fuel →
      MemoWF V m →
      MemoSound body m →
      let res := fixpointWiden (analyzeStmt V body) fuel hCur m
      res.1.length = V ∧
      MemoWF V res.2.1 ∧
      MemoSound body res.2.1 ∧
      envLe hCur res.1 ∧
      (∀ σ σ', envHolds res.1 σ → ExecLoop body σ σ' → envHolds res.1 σ') ∧
      (∀ k, k ∉ body.loopIds → memoGet res.2.1 k = memoGet m k) ∧
      stmtPot res.2.1 V body ≤ stmtPot m V body ∧
      res.2.2 ≤ fuel * (1 + baseSteps body) +
                slopeSteps V body * (stmtPot m V body - stmtPot res.2.1 V body) := by
  intro fuel
  induction fuel with
  | zero =>
    intro hCur _ _ hlt _ _
    omega
  | succ f ih =>
    intro hCur m hLen hlt hWF hSound
    dsimp only [fixpointWiden]
    have hB := hBodySpec hCur m hLen hWF hSound
    rcases hBeq : analyzeStmt V body hCur m with ⟨hNext, m1, cBody⟩
    rw [hBeq] at hB; dsimp only at hB
    rcases hB with ⟨hBlen, hBwf, hBsound, hBexec, hBframe, hBpot, hBsteps⟩
    by_cases hFix : envBle hNext hCur = true
    · -- Post-fixpoint reached: `hNext ⊑ hCur`!
      simp only [hFix, ↓reduceIte]
      refine ⟨hLen, hBwf, hBsound, envLe_refl hCur, ?_, hBframe, hBpot, ?_⟩
      · intro σ σ' hHold hLoop
        exact ExecLoop_preserve (fun σ0 σ1 h0 hSt => envHolds_mono hFix (hBexec σ0 σ1 h0 hSt))
          hHold hLoop
      · have hmul : 1 * (1 + baseSteps body) ≤ (f + 1) * (1 + baseSteps body) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
    · -- Not yet a fixpoint: widen `hCur` with `hNext`, strictly decreasing `envWidenRank`!
      have hFixF : envBle hNext hCur = false := by
        cases hc : envBle hNext hCur
        · rfl
        · exact absurd hc hFix
      simp only [hFixF, Bool.false_eq_true, ↓reduceIte]
      have hEqLen : hCur.length = hNext.length := by omega
      have hWlen : (envWiden hCur hNext).length = V := by
        rw [envWiden_length hEqLen, hLen]
      have hRankLt : envWidenRank (envWiden hCur hNext) < envWidenRank hCur :=
        envWidenRank_lt_of_not_le hEqLen hFix
      have hWlt : envWidenRank (envWiden hCur hNext) < f := by omega
      have hRec := ih (envWiden hCur hNext) m1 hWlen hWlt hBwf hBsound
      rcases hReq : fixpointWiden (analyzeStmt V body) f (envWiden hCur hNext) m1 with
        ⟨hFix, m2, cRest⟩
      rw [hReq] at hRec; dsimp only at hRec
      rcases hRec with ⟨hRlen, hRwf, hRsound, hRle, hRloop, hRframe, hRpot, hRsteps⟩
      refine ⟨hRlen, hRwf, hRsound, ?_, hRloop, ?_, ?_, ?_⟩
      · exact envLe_trans (envLe_widen_left hEqLen) hRle
      · intro k hk
        rw [hRframe k hk, hBframe k hk]
      · exact Nat.le_trans hRpot hBpot
      · have hTele :
            (stmtPot m V body - stmtPot m1 V body) +
            (stmtPot m1 V body - stmtPot m2 V body) =
            stmtPot m V body - stmtPot m2 V body := by omega
        have hDist :
            slopeSteps V body * (stmtPot m V body - stmtPot m1 V body) +
            slopeSteps V body * (stmtPot m1 V body - stmtPot m2 V body) =
            slopeSteps V body * (stmtPot m V body - stmtPot m2 V body) := by
          rw [← Nat.mul_add, hTele]
        have hFuelEq : (f + 1) * (1 + baseSteps body) =
            (1 + baseSteps body) + f * (1 + baseSteps body) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        dsimp only
        omega

/-! ## 9. Main Structural Soundness & Amortized Polynomial-Step Theorem -/

/-- **Master Structural Specification of `analyzeStmt`**:
    For every statement `s` with unique loop IDs (`UniqueLoopIds s`), width `V`,
    well-formed input environment `e`, and sound well-formed memo `m`:
    1. Output environment has width `V`,
    2. Output memo is well-formed and semantically sound for `s`,
    3. Output environment soundly over-approximates every concrete `ExecStmt s σ σ'`,
    4. Frame property: memo entries outside `s.loopIds` are untouched,
    5. Potential `stmtPot` is non-increasing,
    6. Exact step count obeys `steps ≤ baseSteps s + slopeSteps V s * (stmtPot m V s - stmtPot m' V s)`. -/
theorem analyzeStmt_spec (V : Nat) (s : Stmt) (hU : UniqueLoopIds s) :
    ∀ (e : AbsEnv) (m : Memo),
      e.length = V →
      MemoWF V m →
      MemoSound s m →
      let res := analyzeStmt V s e m
      res.1.length = V ∧
      MemoWF V res.2.1 ∧
      MemoSound s res.2.1 ∧
      (∀ σ σ', envHolds e σ → ExecStmt s σ σ' → envHolds res.1 σ') ∧
      (∀ k, k ∉ s.loopIds → memoGet res.2.1 k = memoGet m k) ∧
      stmtPot res.2.1 V s ≤ stmtPot m V s ∧
      res.2.2 ≤ baseSteps s + slopeSteps V s * (stmtPot m V s - stmtPot res.2.1 V s) := by
  induction hU with
  | assign nid x rhs =>
    intro e m hLen hWF hSound
    dsimp only [analyzeStmt]
    refine ⟨by rw [envSet_length, hLen], hWF, hSound, ?_, ?_, Nat.le_refl _, ?_⟩
    · intro σ σ' hHold hExec
      cases hExec
      exact envHolds_set x hHold (absEval_sound hHold rhs)
    · intro _ _; rfl
    · simp [baseSteps, slopeSteps]
  | seq nid s1 s2 hU1 hU2 hDisj ih1 ih2 =>
    intro e m hLen hWF hSound
    dsimp only [analyzeStmt]
    have h1 := ih1 e m hLen hWF (MemoSound_seq_left hSound)
    rcases h1eq : analyzeStmt V s1 e m with ⟨e1, m1, c1⟩
    rw [h1eq] at h1; dsimp only at h1
    rcases h1 with ⟨h1len, h1wf, h1sound, h1exec, h1frame, h1pot, h1steps⟩
    have hSound2_m1 : MemoSound s2 m1 := by
      refine MemoSound_of_agree (MemoSound_seq_right hSound) ?_
      intro k hk2
      exact h1frame k (fun hmem => hDisj k hmem hk2)
    have h2 := ih2 e1 m1 h1len h1wf hSound2_m1
    rcases h2eq : analyzeStmt V s2 e1 m1 with ⟨e2, m2, c2⟩
    rw [h2eq] at h2; dsimp only at h2
    rcases h2 with ⟨h2len, h2wf, h2sound, h2exec, h2frame, h2pot, h2steps⟩
    have hPot1_m2 : stmtPot m2 V s1 = stmtPot m1 V s1 := by
      apply stmtPot_eq_of_agree
      intro k hk1
      exact h2frame k (hDisj k hk1)
    have hPot2_m1 : stmtPot m1 V s2 = stmtPot m V s2 := by
      apply stmtPot_eq_of_agree
      intro k hk2
      exact h1frame k (fun hk1 => hDisj k hk1 hk2)
    refine ⟨h2len, h2wf, ?_, ?_, ?_, ?_, ?_⟩
    · intro ln lx lie lb cIn cOut hsub hget
      rcases hsub with hsub1 | hsub2
      · have hk1 := IsLoopSubstmt_mem_loopIds hsub1
        rw [h2frame ln (hDisj ln hk1)] at hget
        exact h1sound ln lx lie lb cIn cOut hsub1 hget
      · exact h2sound ln lx lie lb cIn cOut hsub2 hget
    · intro σ σ' hHold hExec
      cases hExec with
      | seq _ _ _ _ σ1 _ hE1 hE2 =>
        exact h2exec σ1 σ' (h1exec σ σ1 hHold hE1) hE2
    · intro k hk
      simp only [Stmt.loopIds, List.mem_append, not_or] at hk
      rw [h2frame k hk.2, h1frame k hk.1]
    · simp only [stmtPot]
      omega
    · simp only [baseSteps, slopeSteps, stmtPot]
      have hM1 : slopeSteps V s1 * (stmtPot m V s1 - stmtPot m1 V s1) ≤
          Nat.max (slopeSteps V s1) (slopeSteps V s2) * (stmtPot m V s1 - stmtPot m1 V s1) :=
        Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
      have hM2 : slopeSteps V s2 * (stmtPot m1 V s2 - stmtPot m2 V s2) ≤
          Nat.max (slopeSteps V s1) (slopeSteps V s2) * (stmtPot m1 V s2 - stmtPot m2 V s2) :=
        Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
      have hDelta :
          (stmtPot m V s1 - stmtPot m1 V s1) + (stmtPot m1 V s2 - stmtPot m2 V s2) =
          (stmtPot m V s1 + stmtPot m V s2) - (stmtPot m2 V s1 + stmtPot m2 V s2) := by
        omega
      have hSum :
          Nat.max (slopeSteps V s1) (slopeSteps V s2) * (stmtPot m V s1 - stmtPot m1 V s1) +
          Nat.max (slopeSteps V s1) (slopeSteps V s2) * (stmtPot m1 V s2 - stmtPot m2 V s2) =
          Nat.max (slopeSteps V s1) (slopeSteps V s2) *
            ((stmtPot m V s1 + stmtPot m V s2) - (stmtPot m2 V s1 + stmtPot m2 V s2)) := by
        rw [← Nat.mul_add, hDelta]
      omega
  | branch nid s1 s2 hU1 hU2 hDisj ih1 ih2 =>
    intro e m hLen hWF hSound
    dsimp only [analyzeStmt]
    have h1 := ih1 e m hLen hWF (MemoSound_branch_left hSound)
    rcases h1eq : analyzeStmt V s1 e m with ⟨e1, m1, c1⟩
    rw [h1eq] at h1; dsimp only at h1
    rcases h1 with ⟨h1len, h1wf, h1sound, h1exec, h1frame, h1pot, h1steps⟩
    have hSound2_m1 : MemoSound s2 m1 := by
      refine MemoSound_of_agree (MemoSound_branch_right hSound) ?_
      intro k hk2
      exact h1frame k (fun hk1 => hDisj k hk1 hk2)
    have h2 := ih2 e m1 hLen h1wf hSound2_m1
    rcases h2eq : analyzeStmt V s2 e m1 with ⟨e2, m2, c2⟩
    rw [h2eq] at h2; dsimp only at h2
    rcases h2 with ⟨h2len, h2wf, h2sound, h2exec, h2frame, h2pot, h2steps⟩
    have hPot1_m2 : stmtPot m2 V s1 = stmtPot m1 V s1 := by
      apply stmtPot_eq_of_agree
      intro k hk1
      exact h2frame k (hDisj k hk1)
    have hPot2_m1 : stmtPot m1 V s2 = stmtPot m V s2 := by
      apply stmtPot_eq_of_agree
      intro k hk2
      exact h1frame k (fun hk1 => hDisj k hk1 hk2)
    have hEqLen : e1.length = e2.length := by omega
    refine ⟨by rw [envJoin_length hEqLen, h1len], h2wf, ?_, ?_, ?_, ?_, ?_⟩
    · intro ln lx lie lb cIn cOut hsub hget
      rcases hsub with hsub1 | hsub2
      · have hk1 := IsLoopSubstmt_mem_loopIds hsub1
        rw [h2frame ln (hDisj ln hk1)] at hget
        exact h1sound ln lx lie lb cIn cOut hsub1 hget
      · exact h2sound ln lx lie lb cIn cOut hsub2 hget
    · intro σ σ' hHold hExec
      cases hExec with
      | branchL _ _ _ _ _ hE1 =>
        exact envHolds_mono (envLe_join_left hEqLen) (h1exec σ σ' hHold hE1)
      | branchR _ _ _ _ _ hE2 =>
        exact envHolds_mono (envLe_join_right hEqLen) (h2exec σ σ' hHold hE2)
    · intro k hk
      simp only [Stmt.loopIds, List.mem_append, not_or] at hk
      rw [h2frame k hk.2, h1frame k hk.1]
    · simp only [stmtPot]
      omega
    · simp only [baseSteps, slopeSteps, stmtPot]
      have hM1 : slopeSteps V s1 * (stmtPot m V s1 - stmtPot m1 V s1) ≤
          Nat.max (slopeSteps V s1) (slopeSteps V s2) * (stmtPot m V s1 - stmtPot m1 V s1) :=
        Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
      have hM2 : slopeSteps V s2 * (stmtPot m1 V s2 - stmtPot m2 V s2) ≤
          Nat.max (slopeSteps V s1) (slopeSteps V s2) * (stmtPot m1 V s2 - stmtPot m2 V s2) :=
        Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
      have hDelta :
          (stmtPot m V s1 - stmtPot m1 V s1) + (stmtPot m1 V s2 - stmtPot m2 V s2) =
          (stmtPot m V s1 + stmtPot m V s2) - (stmtPot m2 V s1 + stmtPot m2 V s2) := by
        omega
      have hSum :
          Nat.max (slopeSteps V s1) (slopeSteps V s2) * (stmtPot m V s1 - stmtPot m1 V s1) +
          Nat.max (slopeSteps V s1) (slopeSteps V s2) * (stmtPot m1 V s2 - stmtPot m2 V s2) =
          Nat.max (slopeSteps V s1) (slopeSteps V s2) *
            ((stmtPot m V s1 + stmtPot m V s2) - (stmtPot m2 V s1 + stmtPot m2 V s2)) := by
        rw [← Nat.mul_add, hDelta]
      omega
  | loop nid x initExpr body hUb hNotIn ihb =>
    intro e m hLen hWF hSound
    dsimp only [analyzeStmt]
    cases hGet : memoGet m nid with
    | none =>
      -- First visit to loop `nid`: run bounded widening fixpoint and cache `(e, hFix)`.
      have h0Len : (envSet e x (absEval e initExpr)).length = V := by
        rw [envSet_length, hLen]
      have h0Rank : envWidenRank (envSet e x (absEval e initExpr)) < 5 * V + 1 := by
        have hr := envWidenRank_le_five_mul (envSet e x (absEval e initExpr))
        rw [h0Len] at hr
        omega
      have hFix := fixpointWiden_spec V body ihb (5 * V + 1)
        (envSet e x (absEval e initExpr)) m h0Len h0Rank hWF (MemoSound_loop_body hSound)
      rcases hFeq : fixpointWiden (analyzeStmt V body) (5 * V + 1)
        (envSet e x (absEval e initExpr)) m with ⟨hFixEnv, mFix, cFix⟩
      rw [hFeq] at hFix; dsimp only at hFix
      rcases hFix with ⟨hFlen, hFwf, hFsound, hFle, hFloop, hFframe, hFpot, hFsteps⟩
      have hLoopExec : ∀ σ σ', envHolds e σ → ExecStmt (.loop nid x initExpr body) σ σ' →
          envHolds hFixEnv σ' := by
        intro σ σ' hHold hExec
        cases hExec with
        | loop _ _ _ _ _ _ hEL =>
          have hInit : envHolds (envSet e x (absEval e initExpr))
              (updStore σ x (evalExpr σ initExpr)) :=
            envHolds_set x hHold (absEval_sound hHold initExpr)
          exact hFloop _ σ' (envHolds_mono hFle hInit) hEL
      have hPotBodyFinal : stmtPot (memoSet mFix nid (e, hFixEnv)) V body = stmtPot mFix V body := by
        apply stmtPot_eq_of_agree
        intro k hk
        have hne : nid ≠ k := fun hEq => hNotIn (hEq ▸ hk)
        exact memoGet_set_ne mFix nid k _ hne
      have hLoopPotOld : loopPot m V nid = 5 * V + 1 := by
        simp [loopPot, hGet]
      have hLoopPotNew : loopPot (memoSet mFix nid (e, hFixEnv)) V nid = envWidenRank e := by
        simp [loopPot, memoGet_set_eq]
      have hLoopPotDrop : loopPot (memoSet mFix nid (e, hFixEnv)) V nid < loopPot m V nid := by
        rw [hLoopPotOld, hLoopPotNew]
        have hr := envWidenRank_le_five_mul e
        rw [hLen] at hr
        omega
      refine ⟨hFlen, MemoWF_set hFwf hLen hFlen, ?_, hLoopExec, ?_, ?_, ?_⟩
      · intro ln lx lie lb cIn cOut hsub hget'
        rcases hsub with ⟨rfl, rfl, rfl, rfl⟩ | hsubB
        · simp only [memoGet_set_eq, Option.some.injEq, Prod.mk.injEq] at hget'
          rcases hget' with ⟨rfl, rfl⟩
          exact hLoopExec
        · have hkB := IsLoopSubstmt_mem_loopIds hsubB
          have hne : nid ≠ ln := fun hEq => hNotIn (hEq ▸ hkB)
          rw [memoGet_set_ne mFix nid ln _ hne] at hget'
          exact hFsound ln lx lie lb cIn cOut hsubB hget'
      · intro k hk
        simp only [Stmt.loopIds, List.mem_cons, not_or] at hk
        have hne : nid ≠ k := fun hEq => hk.1 hEq.symm
        rw [memoGet_set_ne mFix nid k _ hne, hFframe k hk.2]
      · simp only [stmtPot]
        omega
      · simp only [baseSteps, slopeSteps, stmtPot]
        have hS1 : (5 * V + 1) * (1 + baseSteps body) ≤
            Nat.max ((5 * V + 1) * (1 + baseSteps body)) (slopeSteps V body) *
              (loopPot m V nid - loopPot (memoSet mFix nid (e, hFixEnv)) V nid) := by
          have hge1 : 1 ≤ loopPot m V nid - loopPot (memoSet mFix nid (e, hFixEnv)) V nid := by omega
          have h1 : (5 * V + 1) * (1 + baseSteps body) ≤
              Nat.max ((5 * V + 1) * (1 + baseSteps body)) (slopeSteps V body) :=
            Nat.le_max_left _ _
          have h2 := Nat.mul_le_mul_left
            (Nat.max ((5 * V + 1) * (1 + baseSteps body)) (slopeSteps V body)) hge1
          omega
        have hS2 : slopeSteps V body * (stmtPot m V body - stmtPot mFix V body) ≤
            Nat.max ((5 * V + 1) * (1 + baseSteps body)) (slopeSteps V body) *
              (stmtPot m V body - stmtPot (memoSet mFix nid (e, hFixEnv)) V body) := by
          rw [hPotBodyFinal]
          exact Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
        have hDelta :
            (loopPot m V nid - loopPot (memoSet mFix nid (e, hFixEnv)) V nid) +
            (stmtPot m V body - stmtPot (memoSet mFix nid (e, hFixEnv)) V body) =
            (loopPot m V nid + stmtPot m V body) -
            (loopPot (memoSet mFix nid (e, hFixEnv)) V nid +
             stmtPot (memoSet mFix nid (e, hFixEnv)) V body) := by
          omega
        have hSum :
            Nat.max ((5 * V + 1) * (1 + baseSteps body)) (slopeSteps V body) *
              (loopPot m V nid - loopPot (memoSet mFix nid (e, hFixEnv)) V nid) +
            Nat.max ((5 * V + 1) * (1 + baseSteps body)) (slopeSteps V body) *
              (stmtPot m V body - stmtPot (memoSet mFix nid (e, hFixEnv)) V body) =
            Nat.max ((5 * V + 1) * (1 + baseSteps body)) (slopeSteps V body) *
              ((loopPot m V nid + stmtPot m V body) -
               (loopPot (memoSet mFix nid (e, hFixEnv)) V nid +
                stmtPot (memoSet mFix nid (e, hFixEnv)) V body)) := by
          rw [← Nat.mul_add, hDelta]
        omega
    | some entry =>
      rcases entry with ⟨cIn, cOut⟩
      have ⟨hCinLen, hCoutLen⟩ := hWF nid cIn cOut hGet
      by_cases hHit : envBle e cIn = true
      · -- Subsumption cache hit: O(1) step, sound by `MemoSound` + `envHolds_mono`!
        simp only [hHit, ↓reduceIte]
        refine ⟨hCoutLen, hWF, hSound, ?_, ?_, Nat.le_refl _, ?_⟩
        · intro σ σ' hHold hExec
          have hHoldCin : envHolds cIn σ := envHolds_mono hHit hHold
          exact hSound nid x initExpr body cIn cOut (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hGet σ σ' hHoldCin hExec
        · intro _ _; trivial
        · simp [baseSteps]
      · -- Cache miss: widen `cIn` with `e`, strictly dropping `loopPot m V nid`!
        have hHitF : envBle e cIn = false := by
          cases hc : envBle e cIn
          · rfl
          · exact absurd hc hHit
        simp only [hHitF, Bool.false_eq_true, ↓reduceIte]
        have hEqLen : cIn.length = e.length := by omega
        have hWinLen : (envWiden cIn e).length = V := by
          rw [envWiden_length hEqLen, hCinLen]
        have h0Len : (envSet (envWiden cIn e) x (absEval (envWiden cIn e) initExpr)).length = V := by
          rw [envSet_length, hWinLen]
        have h0Rank :
            envWidenRank (envSet (envWiden cIn e) x (absEval (envWiden cIn e) initExpr)) <
            5 * V + 1 := by
          have hr := envWidenRank_le_five_mul
            (envSet (envWiden cIn e) x (absEval (envWiden cIn e) initExpr))
          rw [h0Len] at hr
          omega
        have hFix := fixpointWiden_spec V body ihb (5 * V + 1)
          (envSet (envWiden cIn e) x (absEval (envWiden cIn e) initExpr))
          m h0Len h0Rank hWF (MemoSound_loop_body hSound)
        rcases hFeq : fixpointWiden (analyzeStmt V body) (5 * V + 1)
          (envSet (envWiden cIn e) x (absEval (envWiden cIn e) initExpr)) m with
          ⟨hFixEnv, mFix, cFix⟩
        rw [hFeq] at hFix; dsimp only at hFix
        rcases hFix with ⟨hFlen, hFwf, hFsound, hFle, hFloop, hFframe, hFpot, hFsteps⟩
        have hLoopExecW : ∀ σ σ', envHolds (envWiden cIn e) σ →
            ExecStmt (.loop nid x initExpr body) σ σ' → envHolds hFixEnv σ' := by
          intro σ σ' hHold hExec
          cases hExec with
          | loop _ _ _ _ _ _ hEL =>
            have hInit : envHolds (envSet (envWiden cIn e) x (absEval (envWiden cIn e) initExpr))
                (updStore σ x (evalExpr σ initExpr)) :=
              envHolds_set x hHold (absEval_sound hHold initExpr)
            exact hFloop _ σ' (envHolds_mono hFle hInit) hEL
        have hLoopExecE : ∀ σ σ', envHolds e σ → ExecStmt (.loop nid x initExpr body) σ σ' →
            envHolds hFixEnv σ' := by
          intro σ σ' hHold hExec
          exact hLoopExecW σ σ' (envHolds_mono (envLe_widen_right hEqLen) hHold) hExec
        have hPotBodyFinal :
            stmtPot (memoSet mFix nid (envWiden cIn e, hFixEnv)) V body = stmtPot mFix V body := by
          apply stmtPot_eq_of_agree
          intro k hk
          have hne : nid ≠ k := fun hEq => hNotIn (hEq ▸ hk)
          exact memoGet_set_ne mFix nid k _ hne
        have hLoopPotOld : loopPot m V nid = envWidenRank cIn := by
          simp [loopPot, hGet]
        have hLoopPotNew :
            loopPot (memoSet mFix nid (envWiden cIn e, hFixEnv)) V nid =
            envWidenRank (envWiden cIn e) := by
          simp [loopPot, memoGet_set_eq]
        have hLoopPotDrop :
            loopPot (memoSet mFix nid (envWiden cIn e, hFixEnv)) V nid < loopPot m V nid := by
          rw [hLoopPotOld, hLoopPotNew]
          exact envWidenRank_lt_of_not_le hEqLen hHit
        refine ⟨hFlen, MemoWF_set hFwf hWinLen hFlen, ?_, hLoopExecE, ?_, ?_, ?_⟩
        · intro ln lx lie lb cIn' cOut' hsub hget'
          rcases hsub with ⟨rfl, rfl, rfl, rfl⟩ | hsubB
          · simp only [memoGet_set_eq, Option.some.injEq, Prod.mk.injEq] at hget'
            rcases hget' with ⟨rfl, rfl⟩
            exact hLoopExecW
          · have hkB := IsLoopSubstmt_mem_loopIds hsubB
            have hne : nid ≠ ln := fun hEq => hNotIn (hEq ▸ hkB)
            rw [memoGet_set_ne mFix nid ln _ hne] at hget'
            exact hFsound ln lx lie lb cIn' cOut' hsubB hget'
        · intro k hk
          simp only [Stmt.loopIds, List.mem_cons, not_or] at hk
          have hne : nid ≠ k := fun hEq => hk.1 hEq.symm
          rw [memoGet_set_ne mFix nid k _ hne, hFframe k hk.2]
        · simp only [stmtPot]
          omega
        · simp only [baseSteps, slopeSteps, stmtPot]
          have hS1 : (5 * V + 1) * (1 + baseSteps body) ≤
              Nat.max ((5 * V + 1) * (1 + baseSteps body)) (slopeSteps V body) *
                (loopPot m V nid - loopPot (memoSet mFix nid (envWiden cIn e, hFixEnv)) V nid) := by
            have hge1 : 1 ≤ loopPot m V nid -
                loopPot (memoSet mFix nid (envWiden cIn e, hFixEnv)) V nid := by omega
            have h1 : (5 * V + 1) * (1 + baseSteps body) ≤
                Nat.max ((5 * V + 1) * (1 + baseSteps body)) (slopeSteps V body) :=
              Nat.le_max_left _ _
            have h2 := Nat.mul_le_mul_left
              (Nat.max ((5 * V + 1) * (1 + baseSteps body)) (slopeSteps V body)) hge1
            omega
          have hS2 : slopeSteps V body * (stmtPot m V body - stmtPot mFix V body) ≤
              Nat.max ((5 * V + 1) * (1 + baseSteps body)) (slopeSteps V body) *
                (stmtPot m V body -
                 stmtPot (memoSet mFix nid (envWiden cIn e, hFixEnv)) V body) := by
            rw [hPotBodyFinal]
            exact Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
          have hDelta :
              (loopPot m V nid - loopPot (memoSet mFix nid (envWiden cIn e, hFixEnv)) V nid) +
              (stmtPot m V body - stmtPot (memoSet mFix nid (envWiden cIn e, hFixEnv)) V body) =
              (loopPot m V nid + stmtPot m V body) -
              (loopPot (memoSet mFix nid (envWiden cIn e, hFixEnv)) V nid +
               stmtPot (memoSet mFix nid (envWiden cIn e, hFixEnv)) V body) := by
            omega
          have hSum :
              Nat.max ((5 * V + 1) * (1 + baseSteps body)) (slopeSteps V body) *
                (loopPot m V nid - loopPot (memoSet mFix nid (envWiden cIn e, hFixEnv)) V nid) +
              Nat.max ((5 * V + 1) * (1 + baseSteps body)) (slopeSteps V body) *
                (stmtPot m V body - stmtPot (memoSet mFix nid (envWiden cIn e, hFixEnv)) V body) =
              Nat.max ((5 * V + 1) * (1 + baseSteps body)) (slopeSteps V body) *
                ((loopPot m V nid + stmtPot m V body) -
                 (loopPot (memoSet mFix nid (envWiden cIn e, hFixEnv)) V nid +
                  stmtPot (memoSet mFix nid (envWiden cIn e, hFixEnv)) V body)) := by
            rw [← Nat.mul_add, hDelta]
          omega

/-! ## 10. Top-Level Soundness & Polynomial-Time Theorems -/

/-- **Top-Level Interval Soundness**: for any nested-loop statement `s` with unique loop IDs
    and any initial environment `e0`, the memoized widening analyzer produces sound interval
    bounds over every concrete execution `ExecStmt s σ σ'`. -/
theorem analyzeMemo_sound {s : Stmt} (hU : UniqueLoopIds s) (e0 : AbsEnv)
    {σ σ' : Store} (hHold : envHolds e0 σ) (hExec : ExecStmt s σ σ') :
    envHolds (analyzeMemo s e0).1 σ' := by
  have hSpec := analyzeStmt_spec e0.length s hU e0 [] rfl (MemoWF_nil _) (MemoSound_nil _)
  exact hSpec.2.2.2.1 σ σ' hHold hExec

/-- **Top-Level Polynomial-Time Upper Bound (S77)**:
    For any nested-loop statement `s` of arbitrary nesting depth `d`, the memoized widening
    analyzer terminates in at most
    `s.size + (5 * e0.length + 1)^2 * s.numLoops * (1 + s.size)` steps —
    strictly polynomial in `(s.size, s.numLoops, V)` and completely eliminating exponential
    `2^d` nested-loop blowup! -/
theorem analyzeMemo_poly_bound {s : Stmt} (hU : UniqueLoopIds s) (e0 : AbsEnv) :
    (analyzeMemo s e0).2.2 ≤
      s.size + (5 * e0.length + 1) * (5 * e0.length + 1) * s.numLoops * (1 + s.size) := by
  have hSpec := analyzeStmt_spec e0.length s hU e0 [] rfl (MemoWF_nil _) (MemoSound_nil _)
  have hSteps := hSpec.2.2.2.2.2.2
  have hBase := baseSteps_le_size s
  have hSlope := slopeSteps_le_poly e0.length s
  have hPotNil := stmtPot_nil e0.length s
  have hDiffLe : stmtPot [] e0.length s - stmtPot (analyzeMemo s e0).2.1 e0.length s ≤
      s.numLoops * (5 * e0.length + 1) := by
    rw [hPotNil]; exact Nat.sub_le _ _
  have hProd : slopeSteps e0.length s *
      (stmtPot [] e0.length s - stmtPot (analyzeMemo s e0).2.1 e0.length s) ≤
      ((5 * e0.length + 1) * (1 + s.size)) * (s.numLoops * (5 * e0.length + 1)) :=
    Nat.mul_le_mul hSlope hDiffLe
  have hRearrange :
      ((5 * e0.length + 1) * (1 + s.size)) * (s.numLoops * (5 * e0.length + 1)) =
      (5 * e0.length + 1) * (5 * e0.length + 1) * s.numLoops * (1 + s.size) := by
    calc ((5 * e0.length + 1) * (1 + s.size)) * (s.numLoops * (5 * e0.length + 1))
      _ = (5 * e0.length + 1) * ((1 + s.size) * (s.numLoops * (5 * e0.length + 1))) :=
            Nat.mul_assoc _ _ _
      _ = (5 * e0.length + 1) * ((s.numLoops * (5 * e0.length + 1)) * (1 + s.size)) := by
            rw [Nat.mul_comm (1 + s.size) _]
      _ = (5 * e0.length + 1) * (((5 * e0.length + 1) * s.numLoops) * (1 + s.size)) := by
            rw [Nat.mul_comm s.numLoops (5 * e0.length + 1)]
      _ = ((5 * e0.length + 1) * ((5 * e0.length + 1) * s.numLoops)) * (1 + s.size) :=
            (Nat.mul_assoc _ _ _).symm
      _ = (5 * e0.length + 1) * (5 * e0.length + 1) * s.numLoops * (1 + s.size) := by
            rw [← Nat.mul_assoc]
  calc (analyzeMemo s e0).2.2
    _ ≤ baseSteps s + slopeSteps e0.length s *
          (stmtPot [] e0.length s - stmtPot (analyzeMemo s e0).2.1 e0.length s) := hSteps
    _ ≤ s.size + ((5 * e0.length + 1) * (1 + s.size)) * (s.numLoops * (5 * e0.length + 1)) :=
          Nat.add_le_add hBase hProd
    _ = s.size + (5 * e0.length + 1) * (5 * e0.length + 1) * s.numLoops * (1 + s.size) := by
          rw [hRearrange]

/-! ## 11. Unmemoized Exponential Blowup Model (Separation Benchmark) -/

/-- Minimal step-cost model of naive unmemoized nested-loop fixpoint iteration where
    each loop re-runs its body at least twice (init pass + verification pass). -/
def unmemoizedMinSteps : Stmt → Nat
  | .assign _ _ _ => 1
  | .seq _ s1 s2 => 1 + unmemoizedMinSteps s1 + unmemoizedMinSteps s2
  | .branch _ s1 s2 => 1 + unmemoizedMinSteps s1 + unmemoizedMinSteps s2
  | .loop _ _ _ b => 1 + 2 * unmemoizedMinSteps b

/-- Canonical `d`-deep nested incrementing loop chain (`loop 0 { loop 1 { ... x := x + 1 } }`). -/
def nestedChain : Nat → Stmt
  | 0 => .assign 0 0 (.add (.var 0) (.lit 1))
  | d + 1 => .loop (d + 1) 0 (.lit 0) (nestedChain d)

theorem nestedChain_size (d : Nat) : (nestedChain d).size = d + 1 := by
  induction d with
  | zero => rfl
  | succ k ih => simp [nestedChain, Stmt.size, ih]; omega

theorem nestedChain_numLoops (d : Nat) : (nestedChain d).numLoops = d := by
  induction d with
  | zero => rfl
  | succ k ih => simp [nestedChain, Stmt.numLoops, ih]; omega

theorem nestedChain_loopIds_lt (d : Nat) :
    ∀ k, k ∈ (nestedChain d).loopIds → k ≤ d := by
  induction d with
  | zero => intro k hk; simp [nestedChain, Stmt.loopIds] at hk
  | succ m ih =>
    intro k hk
    simp only [nestedChain, Stmt.loopIds, List.mem_cons] at hk
    rcases hk with rfl | hrest
    · omega
    · have := ih k hrest; omega

theorem nestedChain_uniqueLoopIds (d : Nat) : UniqueLoopIds (nestedChain d) := by
  induction d with
  | zero => exact .assign 0 0 _
  | succ m ih =>
    apply UniqueLoopIds.loop _ _ _ _ ih
    intro hmem
    have hle := nestedChain_loopIds_lt m (m + 1) hmem
    omega

/-- **Exponential Lower Bound for Unmemoized Nested-Loop Analysis**:
    Even with just 2 iterations per loop, unmemoized analysis of a `d`-deep nested loop
    takes at least `2^d` steps. -/
theorem unmemoizedMinSteps_nestedChain_ge_pow2 (d : Nat) :
    2 ^ d ≤ unmemoizedMinSteps (nestedChain d) := by
  induction d with
  | zero => simp [nestedChain, unmemoizedMinSteps]
  | succ k ih =>
    simp only [nestedChain, unmemoizedMinSteps, Nat.pow_succ]
    omega

/-! ## 12. Concrete Negative-Control Counterexample & Refutation Theorems -/

/-- Simple incrementing loop `loop 1 (x := 0) { x := x + 1 }`. -/
def incLoopStmt : Stmt :=
  .loop 1 0 (.lit 0) (.assign 0 0 (.add (.var 0) (.lit 1)))

/-- **Negative Control 1 (Unsound 1-Iteration Truncated Analysis)**:
    Stopping after 1 body pass without widening produces `[0, 1]` for `incLoopStmt`,
    which fails to contain the concrete 2-iteration execution value `x = 2`.
    By contrast, `analyzeMemo` produces `[0, +∞]` which soundly contains `2`. -/
theorem neg_ctrl_1_truncated_one_iter_unsound :
    let σ0 : Store := fun _ => 0
    let σ2 : Store := updStore (updStore (updStore σ0 0 0) 0 1) 0 2
    let truncatedIv : Interval := .iv (.fin 0) (.fin 1)
    ExecStmt incLoopStmt σ0 σ2 ∧
    ¬ truncatedIv.mem (σ2 0) ∧
    (envGet (analyzeMemo incLoopStmt [.iv (.fin 0) (.fin 0)]).1 0).mem (σ2 0) := by
  refine ⟨?_, ?_, ?_⟩
  · apply ExecStmt.loop
    apply ExecLoop.step _ _ (updStore (updStore (fun _ => 0) 0 0) 0 1)
    · exact ExecStmt.assign 0 0 (.add (.var 0) (.lit 1)) (updStore (fun _ => 0) 0 0)
    · apply ExecLoop.step _ _ (updStore (updStore (updStore (fun _ => 0) 0 0) 0 1) 0 2)
      · exact ExecStmt.assign 0 0 (.add (.var 0) (.lit 1)) _
      · exact ExecLoop.zero _ _
  · simp [Interval.mem, Bound.le, Bound.ble, updStore]
  · have hU : UniqueLoopIds incLoopStmt :=
      UniqueLoopIds.loop 1 0 (.lit 0) (.assign 0 0 _) (.assign 0 0 _) (by simp [Stmt.loopIds])
    have hHold : envHolds [.iv (.fin 0) (.fin 0)] (fun _ => 0) := by
      intro x
      cases x with
      | zero => simp [envGet, Interval.mem, Bound.le, Bound.ble]
      | succ _ => exact Interval.mem_top _
    have hExec : ExecStmt incLoopStmt (fun _ => 0)
        (updStore (updStore (updStore (fun _ => 0) 0 0) 0 1) 0 2) := by
      apply ExecStmt.loop
      apply ExecLoop.step _ _ (updStore (updStore (fun _ => 0) 0 0) 0 1)
      · exact ExecStmt.assign 0 0 (.add (.var 0) (.lit 1)) (updStore (fun _ => 0) 0 0)
      · apply ExecLoop.step _ _ (updStore (updStore (updStore (fun _ => 0) 0 0) 0 1) 0 2)
        · exact ExecStmt.assign 0 0 (.add (.var 0) (.lit 1)) _
        · exact ExecLoop.zero _ _
    exact analyzeMemo_sound hU [.iv (.fin 0) (.fin 0)] hHold hExec 0

/-- **Negative Control 2 (Unsound Stale Memo Hit Without Subsumption Guard)**:
    Reusing a cached loop summary `(cIn = [0, 5], cOut = [0, 5])` when the incoming
    environment is wider (`e = [0, 10]`) violates `envLe e cIn` and is unsound on
    concrete input `x = 10` (0-iteration exit yields `10 ∉ [0, 5]`). -/
theorem neg_ctrl_2_stale_memo_hit_without_subsumption_unsound :
    let cIn : AbsEnv := [.iv (.fin 0) (.fin 5)]
    let cOut : AbsEnv := [.iv (.fin 0) (.fin 5)]
    let eWide : AbsEnv := [.iv (.fin 0) (.fin 10)]
    let σ : Store := fun _ => 10
    ¬ envLe eWide cIn ∧ envHolds eWide σ ∧ ¬ envHolds cOut σ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [envLe, envBle, Interval.ble, Bound.ble]
  · intro x
    cases x with
    | zero => simp [envGet, Interval.mem, Bound.le, Bound.ble]
    | succ _ => exact Interval.mem_top _
  · intro h
    have h0 := h 0
    simp [envGet, Interval.mem, Bound.le, Bound.ble] at h0

/-- Iterated plain join (without widening) on `x' = x + 1` starting from `[0, 0]`. -/
def plainJoinIter : Nat → Interval
  | 0 => .iv (.fin 0) (.fin 0)
  | k + 1 =>
      let prev := plainJoinIter k
      Interval.join prev (Interval.add prev (.const 1))

theorem plainJoinIter_eq (k : Nat) : plainJoinIter k = .iv (.fin 0) (.fin (k : Int)) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [plainJoinIter, ih, Interval.add, Interval.const, Interval.join,
      Bound.addLo, Bound.addHi, Bound.min, Bound.max, Bound.ble]
    have h0 : (0 : Int) ≤ 0 + 1 := by omega
    have h1 : (m : Int) ≤ (m : Int) + 1 := by omega
    simp only [decide_eq_true h0, decide_eq_true h1, ↓reduceIte]
    congr 1

/-- **Negative Control 3 (Non-Stabilizing Plain Join vs. 2-Step Widening Convergence)**:
    Without widening, plain interval join `plainJoinIter k` NEVER reaches a fixpoint at
    any finite iteration `k` (`plainJoinIter k ≠ plainJoinIter (k + 1)`), whereas
    Cousot–Cousot widening stabilizes in 2 steps (`[0, 0] ∇ [1, 1] = [0, +∞]`). -/
theorem neg_ctrl_3_plain_join_diverges_vs_widen_converges :
    (∀ k : Nat, plainJoinIter k ≠ plainJoinIter (k + 1)) ∧
    (let w1 := Interval.widen (.iv (.fin 0) (.fin 0)) (.iv (.fin 1) (.fin 1))
     let w2 := Interval.widen w1 (Interval.add w1 (.const 1))
     w1 = .iv (.fin 0) .posInf ∧ w2 = w1) := by
  constructor
  · intro k hEq
    rw [plainJoinIter_eq k, plainJoinIter_eq (k + 1)] at hEq
    injection hEq with _ hHi
    injection hHi with hInt
    omega
  · decide

/-- **Negative Control 4 (Concrete Exponential vs. Polynomial Separation at Depth 10)**:
    At nesting depth `d = 10`, unmemoized nested-loop analysis requires `≥ 1024` steps
    (`2^10 = 1024`), whereas for depth `d = 10` with `V = 1`, `analyzeMemo` on
    `nestedChain 10` executes far fewer steps than `2^10` (and satisfies the polynomial
    bound `11 + 36 * 10 * 12 = 4331`, with actual step count strictly `< 256`!). -/
theorem neg_ctrl_4_exponential_vs_polynomial_depth10 :
    1024 ≤ unmemoizedMinSteps (nestedChain 10) ∧
    (analyzeMemo (nestedChain 10) [.iv (.fin 0) (.fin 0)]).2.2 < 256 := by
  constructor
  · exact unmemoizedMinSteps_nestedChain_ge_pow2 10
  · decide

/-- **Negative Control 5 (Inverted Clamp Bounds Fail-Closed to `top`)**:
    An inverted interval `[10, 5]` has ZERO concrete integer members, so emitting it for
    a reachable `clamp` expression would be unsound. `absEval` fails closed to `top`. -/
theorem neg_ctrl_5_inverted_clamp_fails_closed :
    (∀ z : Int, ¬ (Interval.iv (.fin 10) (.fin 5)).mem z) ∧
    absEval [] (.clamp (.lit 7) 10 5) = Interval.top := by
  constructor
  · intro z ⟨h1, h2⟩
    simp [Bound.le, Bound.ble] at h1 h2
    omega
  · decide

/-! ## 13. Master Soundness & Polynomial Complexity Theorem -/

/-- **MASTER THEOREM (`static_range_memo_linear_fixpoint_master_sound`)**:
    Unifies:
    1. Cousot–Cousot interval widening upper-bound soundness & strict finite rank descent,
    2. Top-level concrete execution soundness of S77 memoized static range widening,
    3. Polynomial step-count upper bound `s.size + (5*V+1)^2 * s.numLoops * (1 + s.size)`
       independent of loop nesting depth,
    4. Exponential `≥ 2^d` lower bound for unmemoized nested-loop analysis, and
    5. All 5 negative-control refutation theorems. -/
theorem static_range_memo_linear_fixpoint_master_sound :
    (∀ prev next : Interval,
        Interval.le prev (Interval.widen prev next) ∧
        Interval.le next (Interval.widen prev next)) ∧
    (∀ (e1 e2 : AbsEnv), e1.length = e2.length → ¬ envLe e2 e1 →
        envWidenRank (envWiden e1 e2) < envWidenRank e1) ∧
    (∀ (s : Stmt) (_ : UniqueLoopIds s) (e0 : AbsEnv) (σ σ' : Store),
        envHolds e0 σ → ExecStmt s σ σ' → envHolds (analyzeMemo s e0).1 σ') ∧
    (∀ (s : Stmt) (_ : UniqueLoopIds s) (e0 : AbsEnv),
        (analyzeMemo s e0).2.2 ≤
          s.size + (5 * e0.length + 1) * (5 * e0.length + 1) * s.numLoops * (1 + s.size)) ∧
    (∀ d : Nat, 2 ^ d ≤ unmemoizedMinSteps (nestedChain d)) ∧
    ((∃ σ0 σ2, ExecStmt incLoopStmt σ0 σ2 ∧
        ¬ (Interval.iv (.fin 0) (.fin 1)).mem (σ2 0) ∧
        (envGet (analyzeMemo incLoopStmt [.iv (.fin 0) (.fin 0)]).1 0).mem (σ2 0)) ∧
     (¬ envLe [.iv (.fin 0) (.fin 10)] [.iv (.fin 0) (.fin 5)] ∧
      envHolds [.iv (.fin 0) (.fin 10)] (fun _ => 10) ∧
      ¬ envHolds [.iv (.fin 0) (.fin 5)] (fun _ => 10)) ∧
     (∀ k : Nat, plainJoinIter k ≠ plainJoinIter (k + 1)) ∧
     (1024 ≤ unmemoizedMinSteps (nestedChain 10) ∧
      (analyzeMemo (nestedChain 10) [.iv (.fin 0) (.fin 0)]).2.2 < 256) ∧
     ((∀ z : Int, ¬ (Interval.iv (.fin 10) (.fin 5)).mem z) ∧
      absEval [] (.clamp (.lit 7) 10 5) = Interval.top)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro prev next
    exact ⟨Interval.le_widen_left prev next, Interval.le_widen_right prev next⟩
  · intro e1 e2 hlen hnot
    exact envWidenRank_lt_of_not_le hlen hnot
  · intro s hU e0 σ σ' hHold hExec
    exact analyzeMemo_sound hU e0 hHold hExec
  · intro s hU e0
    exact analyzeMemo_poly_bound hU e0
  · exact unmemoizedMinSteps_nestedChain_ge_pow2
  · refine ⟨⟨fun _ => 0, updStore (updStore (updStore (fun _ => 0) 0 0) 0 1) 0 2,
              neg_ctrl_1_truncated_one_iter_unsound⟩,
            neg_ctrl_2_stale_memo_hit_without_subsumption_unsound,
            neg_ctrl_3_plain_join_diverges_vs_widen_converges.1,
            neg_ctrl_4_exponential_vs_polynomial_depth10,
            neg_ctrl_5_inverted_clamp_fails_closed⟩

end ZedVerify.StaticRangeMemoLinearFixpointSound

#print axioms ZedVerify.StaticRangeMemoLinearFixpointSound.static_range_memo_linear_fixpoint_master_sound
