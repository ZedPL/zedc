/-
  Wave 72 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/ClaudeS81S82NestedRangeUnitConvSound.lean

  Unified `CLAUDE_AUDIT S81/S82` Formalization:
  Nested Range-Loop Accumulator Preservation & Physical Unit Conversion Composition Laws:

    1. Exact positive-denominator rational arithmetic (`RatQ`) with equivalence
       (`RatQ.equiv`), algebraic laws, decidable comparisons (`ltBool`, `leBool`,
       `eqBool`), and strict order/equality invariance under positive-scale affine
       transformations (`a * x + b` with `a > 0`).
    2. SI physical dimension exponent algebra (`Dim`), affine and multiplicative
       physical units (`AffineUnit`), explicit affine conversion maps (`AffineMap`),
       SI base-unit projection (`toBase` / `fromBase`), and `.to(u)` conversion:
         - Round-trip invertibility (`fromBase_toBase`, `toBase_fromBase`, `convert_roundtrip`)
         - SI base quantity conservation (`convert_preserves_base`)
         - Chained `.to(u1).to(u2)` collapse (`convert_compose`)
         - Full associativity of affine and multiplicative conversion composition
           (`affineMap_comp_assoc`, `convMap_comp_assoc`, `convert_chain_assoc`)
         - Multiplicative closure (`convMap_multiplicative_closed`)
         - Dimensional consistency and conversion invariance of comparisons
           (`checkedCompare_dim_consistent`, `checkedCompare_same_unit_eq_raw`,
            `checkedCompare_conv_invariant`, `checkedCompare_eq_convert_lhs`,
            `checkedCompare_eq_convert_rhs`)
    3. Unit-tagged interval ranges (`QtyRange`) and arbitrary-depth nested range types
       (`NestedTy`: `qty`, `arr`, `pair`, `nestArr`) with structural subtyping, hull
       join, and monotone recursive `.to(u)` range transport (`QtyRange.convertTo_sound`,
       `QtyRange.convertTo_compose`, `valInTy_convertTo`).
    4. Nested range-loop accumulator operational semantics (`LoopExpr`, `evalLoopExpr`)
       and fail-closed static checker (`checkLoopExpr`) supporting arbitrary-depth
       nested accumulators (`nestedAccum`), `.push`, `++`, `.where` range filtering,
       and `.to(u)` unit conversions, with master soundness theorems
       (`accumLoop_preserves_invariant`, `checkLoopExpr_sound`,
        `nested_accum_conv_chain_sound`).
    5. Concrete SI/temperature units (`m`, `km`, `cm`, `mm`, `s`, `min`, `hr`,
       `K`, `°C`, `°F`), positive witnesses (`pw1`–`pw3`), and 6 negative-control
       counterexample theorems (`nc1`–`nc6`) proving that dimensional, affine-offset,
       range-bound, unit-tag, and positive-scale safety guards cannot be weakened.
    6. Zero-trust kernel axiom audit via `#guard_msgs in #print axioms`.

  Zero external dependencies (pure Lean 4 `Init` only).
  Zero trust assumptions: zero `sorry`, `axiom`, `admit`, `native_decide`, `unsafe`,
  `implemented_by`, `partial`.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/ClaudeS81S82NestedRangeUnitConvSound.lean
-/

namespace ZedVerify.ClaudeS81S82NestedRangeUnitConvSound

/-! ## Section 1: Exact Positive-Denominator Rational Arithmetic (`RatQ`) -/

/-- Exact rational number `num / den` with strictly positive denominator `den > 0`. -/
structure RatQ where
  num     : Int
  den     : Nat
  den_pos : 0 < den
  deriving Repr

instance : DecidableEq RatQ := fun a b =>
  if h1 : a.num = b.num then
    if h2 : a.den = b.den then
      isTrue (by cases a; cases b; simp only at h1 h2; subst h1; subst h2; rfl)
    else
      isFalse (by intro h; cases h; exact h2 rfl)
  else
    isFalse (by intro h; cases h; exact h1 rfl)

namespace RatQ

/-- Mathematical equality on exact rationals (`a.num * b.den = b.num * a.den`). -/
def equiv (a b : RatQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

instance (a b : RatQ) : Decidable (equiv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

theorem equiv_refl (a : RatQ) : equiv a a := rfl

theorem equiv_symm {a b : RatQ} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : RatQ} (hab : equiv a b) (hbc : equiv b c) : equiv a c := by
  unfold equiv at *
  have hb : (b.den : Int) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr b.den_pos)
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb h1

def ofInt (n : Int) : RatQ := ⟨n, 1, Nat.zero_lt_one⟩
def zero : RatQ := ofInt 0
def one : RatQ := ofInt 1

def ofFrac (n : Int) (d : Nat) (hd : 0 < d) : RatQ := ⟨n, d, hd⟩

def add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : RatQ) : RatQ :=
  ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Exact reciprocal of a strictly positive rational (`num > 0`). -/
def invPos (n d : Nat) (hn : 0 < n) : RatQ :=
  ⟨(d : Int), n, hn⟩

def ltBool (a b : RatQ) : Bool :=
  decide (a.num * (b.den : Int) < b.num * (a.den : Int))

def leBool (a b : RatQ) : Bool :=
  decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

def eqBool (a b : RatQ) : Bool :=
  decide (a.num * (b.den : Int) = b.num * (a.den : Int))

def minQ (a b : RatQ) : RatQ :=
  if leBool a b then a else b

def maxQ (a b : RatQ) : RatQ :=
  if leBool a b then b else a

theorem eqBool_true_iff (a b : RatQ) : eqBool a b = true ↔ equiv a b := by
  simp [eqBool, equiv]

theorem leBool_true_iff (a b : RatQ) :
    leBool a b = true ↔ a.num * (b.den : Int) ≤ b.num * (a.den : Int) := by
  simp [leBool]

theorem ltBool_true_iff (a b : RatQ) :
    ltBool a b = true ↔ a.num * (b.den : Int) < b.num * (a.den : Int) := by
  simp [ltBool]

theorem leBool_refl (a : RatQ) : leBool a a = true := by
  simp [leBool]

theorem leBool_trans {a b c : RatQ}
    (hab : leBool a b = true) (hbc : leBool b c = true) : leBool a c = true := by
  rw [leBool_true_iff] at hab hbc ⊢
  have ha : (0 : Int) < (a.den : Int) := Int.natCast_pos.mpr a.den_pos
  have hb : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr b.den_pos
  have hc : (0 : Int) < (c.den : Int) := Int.natCast_pos.mpr c.den_pos
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt ha)
  have h1' : a.num * (c.den : Int) * (b.den : Int) ≤ b.num * (c.den : Int) * (a.den : Int) := by
    have hl : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
    have hr : b.num * (c.den : Int) * (a.den : Int) = b.num * (a.den : Int) * (c.den : Int) := by ac_rfl
    rw [hl, hr]; exact h1
  have h3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have hr : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by ac_rfl
    rw [hr]; exact Int.le_trans h1' h2
  exact Int.le_of_mul_le_mul_right h3 hb

theorem minQ_le_left (a b : RatQ) : leBool (minQ a b) a = true := by
  unfold minQ
  split
  · exact leBool_refl a
  · rename_i h
    simp only [leBool, decide_eq_true_eq] at h ⊢
    omega

theorem minQ_le_right (a b : RatQ) : leBool (minQ a b) b = true := by
  unfold minQ
  split
  · rename_i h; exact h
  · exact leBool_refl b

theorem left_le_maxQ (a b : RatQ) : leBool a (maxQ a b) = true := by
  unfold maxQ
  split
  · rename_i h; exact h
  · exact leBool_refl a

theorem right_le_maxQ (a b : RatQ) : leBool b (maxQ a b) = true := by
  unfold maxQ
  split
  · exact leBool_refl b
  · rename_i h
    simp only [leBool, decide_eq_true_eq] at h ⊢
    omega

theorem add_equiv_compat {a1 a2 b1 b2 : RatQ}
    (ha : equiv a1 a2) (hb : equiv b1 b2) : equiv (add a1 b1) (add a2 b2) := by
  unfold equiv add at *
  simp only [Int.natCast_mul]
  calc (a1.num * (b1.den : Int) + b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
      = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int))
        + (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl
    _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int))
        + (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
          rw [ha, hb]
    _ = (a2.num * (b2.den : Int) + b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl

theorem sub_equiv_compat {a1 a2 b1 b2 : RatQ}
    (ha : equiv a1 a2) (hb : equiv b1 b2) : equiv (sub a1 b1) (sub a2 b2) := by
  unfold equiv sub at *
  simp only [Int.natCast_mul]
  calc (a1.num * (b1.den : Int) - b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
      = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int))
        - (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
          rw [Int.sub_mul]; congr 1 <;> ac_rfl
    _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int))
        - (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
          rw [ha, hb]
    _ = (a2.num * (b2.den : Int) - b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
          rw [Int.sub_mul]; congr 1 <;> ac_rfl

theorem mul_equiv_compat {a1 a2 b1 b2 : RatQ}
    (ha : equiv a1 a2) (hb : equiv b1 b2) : equiv (mul a1 b1) (mul a2 b2) := by
  unfold equiv mul at *
  simp only [Int.natCast_mul]
  calc a1.num * b1.num * ((a2.den : Int) * (b2.den : Int))
      = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by ac_rfl
    _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
    _ = a2.num * b2.num * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl

theorem mul_assoc_equiv (a b c : RatQ) : equiv (mul (mul a b) c) (mul a (mul b c)) := by
  unfold equiv mul
  simp only [Int.natCast_mul]
  ac_rfl

theorem mul_one_equiv (a : RatQ) : equiv (mul a one) a := by
  unfold equiv mul one ofInt
  simp

theorem one_mul_equiv (a : RatQ) : equiv (mul one a) a := by
  unfold equiv mul one ofInt
  simp

theorem add_zero_equiv (a : RatQ) : equiv (add a zero) a := by
  unfold equiv add zero ofInt
  simp

theorem add_assoc_equiv (a b c : RatQ) : equiv (add (add a b) c) (add a (add b c)) := by
  unfold equiv add
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
      a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
    ac_rfl
  have h2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
      b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
    ac_rfl
  have h3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
      c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
    ac_rfl
  rw [h1, h2, h3, Int.add_assoc]

theorem left_distrib_equiv (a b c : RatQ) :
    equiv (mul a (add b c)) (add (mul a b) (mul a c)) := by
  unfold equiv mul add
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  congr 1 <;> ac_rfl

theorem add_sub_cancel_equiv (a b : RatQ) : equiv (sub (add a b) b) a := by
  unfold equiv sub add
  simp only [Int.natCast_mul, Int.sub_mul, Int.add_mul]
  have hcancel : b.num * (a.den : Int) * (b.den : Int) * (a.den : Int) -
      b.num * ((a.den : Int) * (b.den : Int)) * (a.den : Int) = 0 := by
    have heq : b.num * (a.den : Int) * (b.den : Int) * (a.den : Int) =
        b.num * ((a.den : Int) * (b.den : Int)) * (a.den : Int) := by ac_rfl
    rw [heq, Int.sub_self]
  have hmain : a.num * (b.den : Int) * (b.den : Int) * (a.den : Int) =
      a.num * ((a.den : Int) * (b.den : Int) * (b.den : Int)) := by ac_rfl
  omega

theorem sub_add_cancel_equiv (a b : RatQ) : equiv (add (sub a b) b) a := by
  unfold equiv sub add
  simp only [Int.natCast_mul, Int.sub_mul, Int.add_mul]
  have heq : b.num * (a.den : Int) * (b.den : Int) * (a.den : Int) =
      b.num * ((a.den : Int) * (b.den : Int)) * (a.den : Int) := by ac_rfl
  have hmain : a.num * (b.den : Int) * (b.den : Int) * (a.den : Int) =
      a.num * ((a.den : Int) * (b.den : Int) * (b.den : Int)) := by ac_rfl
  omega

theorem mul_invPos_cancel_equiv (n d : Nat) (hn : 0 < n) (hd : 0 < d) :
    equiv (mul ⟨(n : Int), d, hd⟩ (invPos n d hn)) one := by
  unfold equiv mul invPos one ofInt
  simp only [Int.natCast_mul]
  ac_rfl

theorem invPos_mul_cancel_equiv (n d : Nat) (hn : 0 < n) (hd : 0 < d) :
    equiv (mul (invPos n d hn) ⟨(n : Int), d, hd⟩) one := by
  unfold equiv mul invPos one ofInt
  simp only [Int.natCast_mul]
  ac_rfl

theorem ltBool_equiv_compat {a1 a2 b1 b2 : RatQ}
    (ha : equiv a1 a2) (hb : equiv b1 b2) : ltBool a1 b1 = ltBool a2 b2 := by
  unfold ltBool equiv at *
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have ha1 : (0 : Int) < (a1.den : Int) := Int.natCast_pos.mpr a1.den_pos
  have ha2 : (0 : Int) < (a2.den : Int) := Int.natCast_pos.mpr a2.den_pos
  have hb1 : (0 : Int) < (b1.den : Int) := Int.natCast_pos.mpr b1.den_pos
  have hb2 : (0 : Int) < (b2.den : Int) := Int.natCast_pos.mpr b2.den_pos
  have hpos1 : (0 : Int) < (a2.den : Int) * (b2.den : Int) := Int.mul_pos ha2 hb2
  have hpos2 : (0 : Int) < (a1.den : Int) * (b1.den : Int) := Int.mul_pos ha1 hb1
  constructor
  · intro hlt
    have h1 := Int.mul_lt_mul_of_pos_right hlt hpos1
    have hL : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
        a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
      calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
          = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
        _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
        _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
    have hR : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
        b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
      calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
          = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
        _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
        _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
    rw [hL, hR] at h1
    exact Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt hpos2)
  · intro hlt
    have h1 := Int.mul_lt_mul_of_pos_right hlt hpos2
    have hL : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
        a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) := by
      calc a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int))
          = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
        _ = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [← ha]
        _ = a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) := by ac_rfl
    have hR : b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
        b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) := by
      calc b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int))
          = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
        _ = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [← hb]
        _ = b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) := by ac_rfl
    rw [hL, hR] at h1
    exact Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt hpos1)

theorem leBool_equiv_compat {a1 a2 b1 b2 : RatQ}
    (ha : equiv a1 a2) (hb : equiv b1 b2) : leBool a1 b1 = leBool a2 b2 := by
  unfold leBool equiv at *
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have ha1 : (0 : Int) < (a1.den : Int) := Int.natCast_pos.mpr a1.den_pos
  have ha2 : (0 : Int) < (a2.den : Int) := Int.natCast_pos.mpr a2.den_pos
  have hb1 : (0 : Int) < (b1.den : Int) := Int.natCast_pos.mpr b1.den_pos
  have hb2 : (0 : Int) < (b2.den : Int) := Int.natCast_pos.mpr b2.den_pos
  have hpos1 : (0 : Int) < (a2.den : Int) * (b2.den : Int) := Int.mul_pos ha2 hb2
  have hpos2 : (0 : Int) < (a1.den : Int) * (b1.den : Int) := Int.mul_pos ha1 hb1
  constructor
  · intro hle
    have h1 := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hpos1)
    have hL : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
        a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
      calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
          = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
        _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
        _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
    have hR : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
        b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
      calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
          = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
        _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
        _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
    rw [hL, hR] at h1
    exact Int.le_of_mul_le_mul_right h1 hpos2
  · intro hle
    have h1 := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hpos2)
    have hL : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
        a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) := by
      calc a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int))
          = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
        _ = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [← ha]
        _ = a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) := by ac_rfl
    have hR : b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
        b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) := by
      calc b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int))
          = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
        _ = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [← hb]
        _ = b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) := by ac_rfl
    rw [hL, hR] at h1
    exact Int.le_of_mul_le_mul_right h1 hpos1

theorem eqBool_equiv_compat {a1 a2 b1 b2 : RatQ}
    (ha : equiv a1 a2) (hb : equiv b1 b2) : eqBool a1 b1 = eqBool a2 b2 := by
  apply Bool.eq_iff_iff.mpr
  rw [eqBool_true_iff, eqBool_true_iff]
  exact ⟨fun h => equiv_trans (equiv_symm ha) (equiv_trans h hb),
         fun h => equiv_trans ha (equiv_trans h (equiv_symm hb))⟩

/-- Strict order `<` is invariant under strictly positive scaling `s * x` (`s > 0`). -/
theorem ltBool_mul_pos_invariant (s x y : RatQ) (hs : 0 < s.num) :
    ltBool (mul s x) (mul s y) = ltBool x y := by
  unfold ltBool mul
  have hk : (0 : Int) < s.num * (s.den : Int) :=
    Int.mul_pos hs (Int.natCast_pos.mpr s.den_pos)
  have hL : s.num * x.num * ((s.den * y.den : Nat) : Int) =
      (x.num * (y.den : Int)) * (s.num * (s.den : Int)) := by
    rw [Int.natCast_mul]; ac_rfl
  have hR : s.num * y.num * ((s.den * x.den : Nat) : Int) =
      (y.num * (x.den : Int)) * (s.num * (s.den : Int)) := by
    rw [Int.natCast_mul]; ac_rfl
  rw [hL, hR]
  exact Bool.eq_iff_iff.mpr (by simp [Int.mul_lt_mul_right hk])

/-- Non-strict order `≤` is invariant under strictly positive scaling `s * x` (`s > 0`). -/
theorem leBool_mul_pos_invariant (s x y : RatQ) (hs : 0 < s.num) :
    leBool (mul s x) (mul s y) = leBool x y := by
  unfold leBool mul
  have hk : (0 : Int) < s.num * (s.den : Int) :=
    Int.mul_pos hs (Int.natCast_pos.mpr s.den_pos)
  have hL : s.num * x.num * ((s.den * y.den : Nat) : Int) =
      (x.num * (y.den : Int)) * (s.num * (s.den : Int)) := by
    rw [Int.natCast_mul]; ac_rfl
  have hR : s.num * y.num * ((s.den * x.den : Nat) : Int) =
      (y.num * (x.den : Int)) * (s.num * (s.den : Int)) := by
    rw [Int.natCast_mul]; ac_rfl
  rw [hL, hR]
  exact Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq]
    exact ⟨fun h => Int.le_of_mul_le_mul_right h hk,
           fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hk)⟩)

/-- Equality `=` is invariant under strictly positive scaling `s * x` (`s > 0`). -/
theorem eqBool_mul_pos_invariant (s x y : RatQ) (hs : 0 < s.num) :
    eqBool (mul s x) (mul s y) = eqBool x y := by
  unfold eqBool mul
  have hk : s.num * (s.den : Int) ≠ 0 :=
    Int.ne_of_gt (Int.mul_pos hs (Int.natCast_pos.mpr s.den_pos))
  have hL : s.num * x.num * ((s.den * y.den : Nat) : Int) =
      (x.num * (y.den : Int)) * (s.num * (s.den : Int)) := by
    rw [Int.natCast_mul]; ac_rfl
  have hR : s.num * y.num * ((s.den * x.den : Nat) : Int) =
      (y.num * (x.den : Int)) * (s.num * (s.den : Int)) := by
    rw [Int.natCast_mul]; ac_rfl
  rw [hL, hR]
  exact Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq]
    exact ⟨Int.eq_of_mul_eq_mul_right hk, fun h => by rw [h]⟩)

/-- Strict order `<` is invariant under arbitrary translation `x + b`. -/
theorem ltBool_add_right_invariant (x y b : RatQ) :
    ltBool (add x b) (add y b) = ltBool x y := by
  unfold ltBool add
  have hb : (0 : Int) < (b.den : Int) * (b.den : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr b.den_pos) (Int.natCast_pos.mpr b.den_pos)
  simp only [Int.natCast_mul, Int.add_mul]
  have hL : x.num * (b.den : Int) * ((y.den : Int) * (b.den : Int)) =
      (x.num * (y.den : Int)) * ((b.den : Int) * (b.den : Int)) := by ac_rfl
  have hR : y.num * (b.den : Int) * ((x.den : Int) * (b.den : Int)) =
      (y.num * (x.den : Int)) * ((b.den : Int) * (b.den : Int)) := by ac_rfl
  have hB : b.num * (x.den : Int) * ((y.den : Int) * (b.den : Int)) =
      b.num * (y.den : Int) * ((x.den : Int) * (b.den : Int)) := by ac_rfl
  rw [hL, hR, hB]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have h' : x.num * (y.den : Int) * ((b.den : Int) * (b.den : Int)) <
        y.num * (x.den : Int) * ((b.den : Int) * (b.den : Int)) := by omega
    exact Int.lt_of_mul_lt_mul_right h' (Int.le_of_lt hb)
  · intro h
    have h' := Int.mul_lt_mul_of_pos_right h hb
    omega

/-- Non-strict order `≤` is invariant under arbitrary translation `x + b`. -/
theorem leBool_add_right_invariant (x y b : RatQ) :
    leBool (add x b) (add y b) = leBool x y := by
  unfold leBool add
  have hb : (0 : Int) < (b.den : Int) * (b.den : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr b.den_pos) (Int.natCast_pos.mpr b.den_pos)
  simp only [Int.natCast_mul, Int.add_mul]
  have hL : x.num * (b.den : Int) * ((y.den : Int) * (b.den : Int)) =
      (x.num * (y.den : Int)) * ((b.den : Int) * (b.den : Int)) := by ac_rfl
  have hR : y.num * (b.den : Int) * ((x.den : Int) * (b.den : Int)) =
      (y.num * (x.den : Int)) * ((b.den : Int) * (b.den : Int)) := by ac_rfl
  have hB : b.num * (x.den : Int) * ((y.den : Int) * (b.den : Int)) =
      b.num * (y.den : Int) * ((x.den : Int) * (b.den : Int)) := by ac_rfl
  rw [hL, hR, hB]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have h' : x.num * (y.den : Int) * ((b.den : Int) * (b.den : Int)) ≤
        y.num * (x.den : Int) * ((b.den : Int) * (b.den : Int)) := by omega
    exact Int.le_of_mul_le_mul_right h' hb
  · intro h
    have h' := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hb)
    omega

/-- Equality `=` is invariant under arbitrary translation `x + b`. -/
theorem eqBool_add_right_invariant (x y b : RatQ) :
    eqBool (add x b) (add y b) = eqBool x y := by
  unfold eqBool add
  have hb : (b.den : Int) * (b.den : Int) ≠ 0 :=
    Int.ne_of_gt (Int.mul_pos (Int.natCast_pos.mpr b.den_pos) (Int.natCast_pos.mpr b.den_pos))
  simp only [Int.natCast_mul, Int.add_mul]
  have hL : x.num * (b.den : Int) * ((y.den : Int) * (b.den : Int)) =
      (x.num * (y.den : Int)) * ((b.den : Int) * (b.den : Int)) := by ac_rfl
  have hR : y.num * (b.den : Int) * ((x.den : Int) * (b.den : Int)) =
      (y.num * (x.den : Int)) * ((b.den : Int) * (b.den : Int)) := by ac_rfl
  have hB : b.num * (x.den : Int) * ((y.den : Int) * (b.den : Int)) =
      b.num * (y.den : Int) * ((x.den : Int) * (b.den : Int)) := by ac_rfl
  rw [hL, hR, hB]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have h' : x.num * (y.den : Int) * ((b.den : Int) * (b.den : Int)) =
        y.num * (x.den : Int) * ((b.den : Int) * (b.den : Int)) := by omega
    exact Int.eq_of_mul_eq_mul_right hb h'
  · intro h
    rw [h]

end RatQ

/-! ## Section 2: SI Dimensions, Affine/Multiplicative Units & Conversion Composition Laws (S82) -/

/-- Exact SI dimension exponent vector (length, mass, time, temperature). -/
structure Dim where
  len  : Int := 0
  mass : Int := 0
  time : Int := 0
  temp : Int := 0
  deriving DecidableEq, Repr

namespace Dim
def one    : Dim := {}
def length : Dim := { len := 1 }
def massD  : Dim := { mass := 1 }
def timeD  : Dim := { time := 1 }
def tempD  : Dim := { temp := 1 }
def speed  : Dim := { len := 1, time := -1 }
end Dim

/-- An affine physical unit whose SI base-unit value is
    `toBase(x) = (scaleNum / scaleDen) * x + (offsetNum / offsetDen)`
    with strictly positive scale (`scaleNum > 0`, `scaleDen > 0`).
    Purely multiplicative units have `offsetNum = 0`. -/
structure AffineUnit where
  name         : String
  dim          : Dim
  scaleNum     : Nat
  scaleDen     : Nat
  scaleNum_pos : 0 < scaleNum
  scaleDen_pos : 0 < scaleDen
  offsetNum    : Int
  offsetDen    : Nat
  offsetDen_pos : 0 < offsetDen
  deriving Repr

instance : DecidableEq AffineUnit := fun a b =>
  if h1 : a.name = b.name then
    if h2 : a.dim = b.dim then
      if h3 : a.scaleNum = b.scaleNum then
        if h4 : a.scaleDen = b.scaleDen then
          if h5 : a.offsetNum = b.offsetNum then
            if h6 : a.offsetDen = b.offsetDen then
              isTrue (by
                cases a; cases b
                simp only at h1 h2 h3 h4 h5 h6
                subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; rfl)
            else isFalse (by intro h; cases h; exact h6 rfl)
          else isFalse (by intro h; cases h; exact h5 rfl)
        else isFalse (by intro h; cases h; exact h4 rfl)
      else isFalse (by intro h; cases h; exact h3 rfl)
    else isFalse (by intro h; cases h; exact h2 rfl)
  else isFalse (by intro h; cases h; exact h1 rfl)

namespace AffineUnit

def isMultiplicative (u : AffineUnit) : Bool := u.offsetNum == 0

def scaleQ (u : AffineUnit) : RatQ :=
  ⟨(u.scaleNum : Int), u.scaleDen, u.scaleDen_pos⟩

def invScaleQ (u : AffineUnit) : RatQ :=
  RatQ.invPos u.scaleNum u.scaleDen u.scaleNum_pos

def offsetQ (u : AffineUnit) : RatQ :=
  ⟨u.offsetNum, u.offsetDen, u.offsetDen_pos⟩

theorem scaleQ_num_pos (u : AffineUnit) : 0 < u.scaleQ.num :=
  Int.natCast_pos.mpr u.scaleNum_pos

theorem invScaleQ_num_pos (u : AffineUnit) : 0 < u.invScaleQ.num :=
  Int.natCast_pos.mpr u.scaleDen_pos

/-- Project a value in unit `u` to its SI base-unit value: `scale * x + offset`. -/
def toBase (u : AffineUnit) (x : RatQ) : RatQ :=
  RatQ.add (RatQ.mul u.scaleQ x) u.offsetQ

/-- Project an SI base-unit value `b` back into unit `u`: `(b - offset) * (1 / scale)`. -/
def fromBase (u : AffineUnit) (b : RatQ) : RatQ :=
  RatQ.mul u.invScaleQ (RatQ.sub b u.offsetQ)

theorem toBase_equiv_compat (u : AffineUnit) {x y : RatQ} (h : RatQ.equiv x y) :
    RatQ.equiv (u.toBase x) (u.toBase y) :=
  RatQ.add_equiv_compat (RatQ.mul_equiv_compat (RatQ.equiv_refl _) h) (RatQ.equiv_refl _)

theorem fromBase_equiv_compat (u : AffineUnit) {x y : RatQ} (h : RatQ.equiv x y) :
    RatQ.equiv (u.fromBase x) (u.fromBase y) :=
  RatQ.mul_equiv_compat (RatQ.equiv_refl _) (RatQ.sub_equiv_compat h (RatQ.equiv_refl _))

/-- Exact round-trip law: `fromBase u (toBase u x) ≡ x`. -/
theorem fromBase_toBase (u : AffineUnit) (x : RatQ) :
    RatQ.equiv (u.fromBase (u.toBase x)) x := by
  unfold fromBase toBase
  have h1 : RatQ.equiv (RatQ.sub (RatQ.add (RatQ.mul u.scaleQ x) u.offsetQ) u.offsetQ)
      (RatQ.mul u.scaleQ x) :=
    RatQ.add_sub_cancel_equiv (RatQ.mul u.scaleQ x) u.offsetQ
  have h2 : RatQ.equiv (RatQ.mul u.invScaleQ
      (RatQ.sub (RatQ.add (RatQ.mul u.scaleQ x) u.offsetQ) u.offsetQ))
      (RatQ.mul u.invScaleQ (RatQ.mul u.scaleQ x)) :=
    RatQ.mul_equiv_compat (RatQ.equiv_refl _) h1
  have h3 : RatQ.equiv (RatQ.mul u.invScaleQ (RatQ.mul u.scaleQ x))
      (RatQ.mul (RatQ.mul u.invScaleQ u.scaleQ) x) :=
    RatQ.equiv_symm (RatQ.mul_assoc_equiv u.invScaleQ u.scaleQ x)
  have h4 : RatQ.equiv (RatQ.mul u.invScaleQ u.scaleQ) RatQ.one :=
    RatQ.invPos_mul_cancel_equiv u.scaleNum u.scaleDen u.scaleNum_pos u.scaleDen_pos
  have h5 : RatQ.equiv (RatQ.mul (RatQ.mul u.invScaleQ u.scaleQ) x) (RatQ.mul RatQ.one x) :=
    RatQ.mul_equiv_compat h4 (RatQ.equiv_refl _)
  have h6 : RatQ.equiv (RatQ.mul RatQ.one x) x := RatQ.one_mul_equiv x
  exact RatQ.equiv_trans h2 (RatQ.equiv_trans h3 (RatQ.equiv_trans h5 h6))

/-- Exact inverse round-trip law: `toBase u (fromBase u b) ≡ b`. -/
theorem toBase_fromBase (u : AffineUnit) (b : RatQ) :
    RatQ.equiv (u.toBase (u.fromBase b)) b := by
  unfold toBase fromBase
  have h1 : RatQ.equiv (RatQ.mul u.scaleQ (RatQ.mul u.invScaleQ (RatQ.sub b u.offsetQ)))
      (RatQ.mul (RatQ.mul u.scaleQ u.invScaleQ) (RatQ.sub b u.offsetQ)) :=
    RatQ.equiv_symm (RatQ.mul_assoc_equiv u.scaleQ u.invScaleQ (RatQ.sub b u.offsetQ))
  have h2 : RatQ.equiv (RatQ.mul u.scaleQ u.invScaleQ) RatQ.one :=
    RatQ.mul_invPos_cancel_equiv u.scaleNum u.scaleDen u.scaleNum_pos u.scaleDen_pos
  have h3 : RatQ.equiv (RatQ.mul (RatQ.mul u.scaleQ u.invScaleQ) (RatQ.sub b u.offsetQ))
      (RatQ.mul RatQ.one (RatQ.sub b u.offsetQ)) :=
    RatQ.mul_equiv_compat h2 (RatQ.equiv_refl _)
  have h4 : RatQ.equiv (RatQ.mul RatQ.one (RatQ.sub b u.offsetQ)) (RatQ.sub b u.offsetQ) :=
    RatQ.one_mul_equiv _
  have h5 : RatQ.equiv (RatQ.mul u.scaleQ (RatQ.mul u.invScaleQ (RatQ.sub b u.offsetQ)))
      (RatQ.sub b u.offsetQ) :=
    RatQ.equiv_trans h1 (RatQ.equiv_trans h3 h4)
  have h6 : RatQ.equiv (RatQ.add (RatQ.mul u.scaleQ (RatQ.mul u.invScaleQ (RatQ.sub b u.offsetQ))) u.offsetQ)
      (RatQ.add (RatQ.sub b u.offsetQ) u.offsetQ) :=
    RatQ.add_equiv_compat h5 (RatQ.equiv_refl _)
  exact RatQ.equiv_trans h6 (RatQ.sub_add_cancel_equiv b u.offsetQ)

end AffineUnit

/-- Fail-closed unit conversion `.to(u2)` from unit `u1` to unit `u2`.
    Returns `none` whenever `u1.dim ≠ u2.dim`. -/
def convert (u1 u2 : AffineUnit) (x : RatQ) : Option RatQ :=
  if u1.dim == u2.dim then some (u2.fromBase (u1.toBase x)) else none

/-- Reflexivity of `.to(u)`: converting a value to its own unit preserves its value. -/
theorem convert_refl (u : AffineUnit) (x : RatQ) :
    ∃ y, convert u u x = some y ∧ RatQ.equiv y x := by
  refine ⟨u.fromBase (u.toBase x), by simp [convert], u.fromBase_toBase x⟩

/-- SI base-quantity conservation: `.to(u2)` preserves the exact physical SI base value. -/
theorem convert_preserves_base {u1 u2 : AffineUnit} {x y : RatQ}
    (h : convert u1 u2 x = some y) :
    u1.dim = u2.dim ∧ RatQ.equiv (u2.toBase y) (u1.toBase x) := by
  unfold convert at h
  split at h
  · rename_i hdim
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨eq_of_beq hdim, u2.toBase_fromBase (u1.toBase x)⟩
  · cases h

/-- Exact round-trip invertibility: `(x.to(u2)).to(u1) ≡ x` whenever `u1.dim = u2.dim`. -/
theorem convert_roundtrip {u1 u2 : AffineUnit} (hdim : u1.dim = u2.dim) (x : RatQ) :
    ∃ y z, convert u1 u2 x = some y ∧ convert u2 u1 y = some z ∧ RatQ.equiv z x := by
  refine ⟨u2.fromBase (u1.toBase x), u1.fromBase (u2.toBase (u2.fromBase (u1.toBase x))),
    by simp [convert, hdim], by simp [convert, hdim], ?_⟩
  have hbase : RatQ.equiv (u2.toBase (u2.fromBase (u1.toBase x))) (u1.toBase x) :=
    u2.toBase_fromBase (u1.toBase x)
  exact RatQ.equiv_trans (u1.fromBase_equiv_compat hbase) (u1.fromBase_toBase x)

/-- Chained `.to(u2).to(u3)` composition collapse law:
    converting `u1 → u2 → u3` produces the exact same rational value as `u1 → u3`. -/
theorem convert_compose {u1 u2 u3 : AffineUnit}
    (h12 : u1.dim = u2.dim) (h23 : u2.dim = u3.dim) (x : RatQ) :
    ∃ y z w,
      convert u1 u2 x = some y ∧
      convert u2 u3 y = some z ∧
      convert u1 u3 x = some w ∧
      RatQ.equiv z w := by
  have h13 : u1.dim = u3.dim := h12.trans h23
  refine ⟨u2.fromBase (u1.toBase x),
          u3.fromBase (u2.toBase (u2.fromBase (u1.toBase x))),
          u3.fromBase (u1.toBase x),
          by simp [convert, h12],
          by simp [convert, h23],
          by simp [convert, h13], ?_⟩
  exact u3.fromBase_equiv_compat (u2.toBase_fromBase (u1.toBase x))

/-- Explicit positive-scale affine map `x ↦ a * x + b` (`a.num > 0`) representing
    unit conversion morphisms in the affine conversion monoid. -/
structure AffineMap where
  a     : RatQ
  b     : RatQ
  a_pos : 0 < a.num
  deriving Repr

namespace AffineMap

def id : AffineMap := ⟨RatQ.one, RatQ.zero, by decide⟩

def apply (m : AffineMap) (x : RatQ) : RatQ :=
  RatQ.add (RatQ.mul m.a x) m.b

/-- Composition `(g ∘ f)(x) = g.a * (f.a * x + f.b) + g.b = (g.a * f.a) * x + (g.a * f.b + g.b)`. -/
def comp (g f : AffineMap) : AffineMap :=
  ⟨RatQ.mul g.a f.a,
   RatQ.add (RatQ.mul g.a f.b) g.b,
   Int.mul_pos g.a_pos f.a_pos⟩

def isMultiplicative (m : AffineMap) : Bool := m.b.num == 0

theorem apply_id (x : RatQ) : RatQ.equiv (id.apply x) x := by
  unfold id apply
  exact RatQ.equiv_trans
    (RatQ.add_zero_equiv (RatQ.mul RatQ.one x))
    (RatQ.one_mul_equiv x)

theorem apply_comp (g f : AffineMap) (x : RatQ) :
    RatQ.equiv ((comp g f).apply x) (g.apply (f.apply x)) := by
  unfold comp apply
  have h1 : RatQ.equiv (RatQ.mul g.a (RatQ.add (RatQ.mul f.a x) f.b))
      (RatQ.add (RatQ.mul g.a (RatQ.mul f.a x)) (RatQ.mul g.a f.b)) :=
    RatQ.left_distrib_equiv g.a (RatQ.mul f.a x) f.b
  have h2 : RatQ.equiv (RatQ.mul (RatQ.mul g.a f.a) x) (RatQ.mul g.a (RatQ.mul f.a x)) :=
    RatQ.mul_assoc_equiv g.a f.a x
  have h3 : RatQ.equiv (RatQ.add (RatQ.mul (RatQ.mul g.a f.a) x) (RatQ.mul g.a f.b))
      (RatQ.add (RatQ.mul g.a (RatQ.mul f.a x)) (RatQ.mul g.a f.b)) :=
    RatQ.add_equiv_compat h2 (RatQ.equiv_refl _)
  have h4 : RatQ.equiv (RatQ.add (RatQ.mul (RatQ.mul g.a f.a) x) (RatQ.add (RatQ.mul g.a f.b) g.b))
      (RatQ.add (RatQ.add (RatQ.mul (RatQ.mul g.a f.a) x) (RatQ.mul g.a f.b)) g.b) :=
    RatQ.equiv_symm (RatQ.add_assoc_equiv _ _ _)
  have h5 : RatQ.equiv (RatQ.add (RatQ.add (RatQ.mul (RatQ.mul g.a f.a) x) (RatQ.mul g.a f.b)) g.b)
      (RatQ.add (RatQ.mul g.a (RatQ.add (RatQ.mul f.a x) f.b)) g.b) :=
    RatQ.add_equiv_compat (RatQ.equiv_trans h3 (RatQ.equiv_symm h1)) (RatQ.equiv_refl _)
  exact RatQ.equiv_trans h4 h5

/-- Associativity of affine unit-conversion composition:
    `((h ∘ g) ∘ f)(x) ≡ (h ∘ (g ∘ f))(x)` for all `x : RatQ`. -/
theorem comp_assoc_apply (h g f : AffineMap) (x : RatQ) :
    RatQ.equiv ((comp (comp h g) f).apply x) ((comp h (comp g f)).apply x) := by
  have hl : RatQ.equiv ((comp (comp h g) f).apply x) (h.apply (g.apply (f.apply x))) :=
    RatQ.equiv_trans (apply_comp (comp h g) f x) (apply_comp h g (f.apply x))
  have hr1 : RatQ.equiv ((comp h (comp g f)).apply x) (h.apply ((comp g f).apply x)) :=
    apply_comp h (comp g f) x
  have hr2 : RatQ.equiv (h.apply ((comp g f).apply x)) (h.apply (g.apply (f.apply x))) := by
    unfold apply
    exact RatQ.add_equiv_compat
      (RatQ.mul_equiv_compat (RatQ.equiv_refl _) (apply_comp g f x))
      (RatQ.equiv_refl _)
  exact RatQ.equiv_trans hl (RatQ.equiv_symm (RatQ.equiv_trans hr1 hr2))

/-- Multiplicative closure: composing two purely multiplicative maps (`b = 0`)
    yields a purely multiplicative map (`b = 0`). -/
theorem comp_multiplicative_closed {g f : AffineMap}
    (hg : g.isMultiplicative = true) (hf : f.isMultiplicative = true) :
    (comp g f).isMultiplicative = true := by
  unfold isMultiplicative comp RatQ.add RatQ.mul at *
  simp only [beq_iff_eq] at hg hf ⊢
  rw [hg, hf]
  simp

/-- Strict order `<` is preserved by every positive-scale `AffineMap`. -/
theorem ltBool_invariant (m : AffineMap) (x y : RatQ) :
    RatQ.ltBool (m.apply x) (m.apply y) = RatQ.ltBool x y := by
  unfold apply
  rw [RatQ.ltBool_add_right_invariant, RatQ.ltBool_mul_pos_invariant m.a x y m.a_pos]

/-- Non-strict order `≤` is preserved by every positive-scale `AffineMap`. -/
theorem leBool_invariant (m : AffineMap) (x y : RatQ) :
    RatQ.leBool (m.apply x) (m.apply y) = RatQ.leBool x y := by
  unfold apply
  rw [RatQ.leBool_add_right_invariant, RatQ.leBool_mul_pos_invariant m.a x y m.a_pos]

/-- Equality `=` is preserved by every positive-scale `AffineMap`. -/
theorem eqBool_invariant (m : AffineMap) (x y : RatQ) :
    RatQ.eqBool (m.apply x) (m.apply y) = RatQ.eqBool x y := by
  unfold apply
  rw [RatQ.eqBool_add_right_invariant, RatQ.eqBool_mul_pos_invariant m.a x y m.a_pos]

end AffineMap

/-- Explicit `AffineMap` realizing the conversion from unit `u1` to unit `u2`:
    `x ↦ (u1.scale / u2.scale) * x + (u1.offset - u2.offset) / u2.scale`. -/
def convMap (u1 u2 : AffineUnit) : AffineMap :=
  ⟨RatQ.mul u2.invScaleQ u1.scaleQ,
   RatQ.mul u2.invScaleQ (RatQ.sub u1.offsetQ u2.offsetQ),
   Int.mul_pos u2.invScaleQ_num_pos u1.scaleQ_num_pos⟩

/-- `convMap u1 u2` is mathematically equivalent to `u2.fromBase (u1.toBase x)`. -/
theorem convMap_apply_equiv_fromBase_toBase (u1 u2 : AffineUnit) (x : RatQ) :
    RatQ.equiv ((convMap u1 u2).apply x) (u2.fromBase (u1.toBase x)) := by
  unfold convMap AffineMap.apply AffineUnit.fromBase AffineUnit.toBase
  have hL : RatQ.equiv
      (RatQ.add (RatQ.mul (RatQ.mul u2.invScaleQ u1.scaleQ) x)
        (RatQ.mul u2.invScaleQ (RatQ.sub u1.offsetQ u2.offsetQ)))
      (RatQ.add (RatQ.mul u2.invScaleQ (RatQ.mul u1.scaleQ x))
        (RatQ.mul u2.invScaleQ (RatQ.sub u1.offsetQ u2.offsetQ))) :=
    RatQ.add_equiv_compat (RatQ.mul_assoc_equiv _ _ _) (RatQ.equiv_refl _)
  have hD : RatQ.equiv
      (RatQ.mul u2.invScaleQ (RatQ.add (RatQ.mul u1.scaleQ x) (RatQ.sub u1.offsetQ u2.offsetQ)))
      (RatQ.add (RatQ.mul u2.invScaleQ (RatQ.mul u1.scaleQ x))
        (RatQ.mul u2.invScaleQ (RatQ.sub u1.offsetQ u2.offsetQ))) :=
    RatQ.left_distrib_equiv _ _ _
  have hSub : RatQ.equiv
      (RatQ.add (RatQ.mul u1.scaleQ x) (RatQ.sub u1.offsetQ u2.offsetQ))
      (RatQ.sub (RatQ.add (RatQ.mul u1.scaleQ x) u1.offsetQ) u2.offsetQ) := by
    unfold RatQ.equiv RatQ.add RatQ.sub
    simp only [Int.natCast_mul, Int.add_mul, Int.sub_mul]
    have h1 : (RatQ.mul u1.scaleQ x).num * ((u1.offsetQ.den : Int) * (u2.offsetQ.den : Int)) *
        ((RatQ.mul u1.scaleQ x).den * (u1.offsetQ.den : Int) * (u2.offsetQ.den : Int)) =
        (RatQ.mul u1.scaleQ x).num * (u1.offsetQ.den : Int) * (u2.offsetQ.den : Int) *
        ((RatQ.mul u1.scaleQ x).den * ((u1.offsetQ.den : Int) * (u2.offsetQ.den : Int))) := by ac_rfl
    have h2 : u1.offsetQ.num * (u2.offsetQ.den : Int) * ((RatQ.mul u1.scaleQ x).den : Int) *
        ((RatQ.mul u1.scaleQ x).den * (u1.offsetQ.den : Int) * (u2.offsetQ.den : Int)) =
        u1.offsetQ.num * ((RatQ.mul u1.scaleQ x).den : Int) * (u2.offsetQ.den : Int) *
        ((RatQ.mul u1.scaleQ x).den * ((u1.offsetQ.den : Int) * (u2.offsetQ.den : Int))) := by ac_rfl
    have h3 : u2.offsetQ.num * (u1.offsetQ.den : Int) * ((RatQ.mul u1.scaleQ x).den : Int) *
        ((RatQ.mul u1.scaleQ x).den * (u1.offsetQ.den : Int) * (u2.offsetQ.den : Int)) =
        u2.offsetQ.num * ((RatQ.mul u1.scaleQ x).den * (u1.offsetQ.den : Int)) *
        ((RatQ.mul u1.scaleQ x).den * ((u1.offsetQ.den : Int) * (u2.offsetQ.den : Int))) := by ac_rfl
    omega
  exact RatQ.equiv_trans hL (RatQ.equiv_trans (RatQ.equiv_symm hD)
    (RatQ.mul_equiv_compat (RatQ.equiv_refl _) hSub))

/-- 3-step chained unit conversion associativity:
    `((u1→u2) ∘ (u2→u3)) ∘ (u3→u4)` and `(u1→u2) ∘ ((u2→u3) ∘ (u3→u4))`
    both evaluate identically to the direct conversion `u1 → u4`. -/
theorem convMap_chain_assoc (u1 u2 u3 u4 : AffineUnit) (x : RatQ) :
    RatQ.equiv
      ((AffineMap.comp (AffineMap.comp (convMap u3 u4) (convMap u2 u3)) (convMap u1 u2)).apply x)
      ((AffineMap.comp (convMap u3 u4) (AffineMap.comp (convMap u2 u3) (convMap u1 u2))).apply x) :=
  AffineMap.comp_assoc_apply (convMap u3 u4) (convMap u2 u3) (convMap u1 u2) x

/-- Multiplicative unit conversions stay purely multiplicative (`offset = 0`). -/
theorem convMap_multiplicative_closed {u1 u2 : AffineUnit}
    (h1 : u1.isMultiplicative = true) (h2 : u2.isMultiplicative = true) :
    (convMap u1 u2).isMultiplicative = true := by
  unfold AffineUnit.isMultiplicative at h1 h2
  unfold AffineMap.isMultiplicative convMap AffineUnit.offsetQ RatQ.mul RatQ.sub
  simp only [beq_iff_eq] at h1 h2 ⊢
  rw [h1, h2]
  simp

/-! ### Dimensional Consistency of Physical Unit Comparisons -/

inductive CmpOp where
  | lt
  | le
  | eq
  deriving DecidableEq, Repr

def evalCmp (op : CmpOp) (a b : RatQ) : Bool :=
  match op with
  | .lt => RatQ.ltBool a b
  | .le => RatQ.leBool a b
  | .eq => RatQ.eqBool a b

theorem evalCmp_equiv_compat (op : CmpOp) {a1 a2 b1 b2 : RatQ}
    (ha : RatQ.equiv a1 a2) (hb : RatQ.equiv b1 b2) :
    evalCmp op a1 b1 = evalCmp op a2 b2 := by
  cases op with
  | lt => exact RatQ.ltBool_equiv_compat ha hb
  | le => exact RatQ.leBool_equiv_compat ha hb
  | eq => exact RatQ.eqBool_equiv_compat ha hb

theorem evalCmp_toBase_invariant (op : CmpOp) (u : AffineUnit) (x y : RatQ) :
    evalCmp op (u.toBase x) (u.toBase y) = evalCmp op x y := by
  unfold AffineUnit.toBase
  cases op with
  | lt =>
      simp only [evalCmp]
      rw [RatQ.ltBool_add_right_invariant, RatQ.ltBool_mul_pos_invariant u.scaleQ x y u.scaleQ_num_pos]
  | le =>
      simp only [evalCmp]
      rw [RatQ.leBool_add_right_invariant, RatQ.leBool_mul_pos_invariant u.scaleQ x y u.scaleQ_num_pos]
  | eq =>
      simp only [evalCmp]
      rw [RatQ.eqBool_add_right_invariant, RatQ.eqBool_mul_pos_invariant u.scaleQ x y u.scaleQ_num_pos]

/-- Fail-closed dimension-consistent physical comparison.
    Returns `none` whenever `u1.dim ≠ u2.dim`; otherwise compares in SI base units. -/
def checkedCompare (op : CmpOp) (u1 : AffineUnit) (x : RatQ)
    (u2 : AffineUnit) (y : RatQ) : Option Bool :=
  if u1.dim == u2.dim then some (evalCmp op (u1.toBase x) (u2.toBase y)) else none

/-- Dimensional consistency: any successful comparison witnesses `u1.dim = u2.dim`. -/
theorem checkedCompare_dim_consistent {op : CmpOp} {u1 u2 : AffineUnit} {x y : RatQ} {b : Bool}
    (h : checkedCompare op u1 x u2 y = some b) : u1.dim = u2.dim := by
  unfold checkedCompare at h
  split at h
  · rename_i hdim; exact eq_of_beq hdim
  · cases h

/-- Same-unit comparison reduces exactly to raw numeric comparison. -/
theorem checkedCompare_same_unit_eq_raw (op : CmpOp) (u : AffineUnit) (x y : RatQ) :
    checkedCompare op u x u y = some (evalCmp op x y) := by
  simp [checkedCompare, evalCmp_toBase_invariant]

/-- Unit-conversion invariance of comparisons: converting either or both operands
    to any dimension-compatible unit leaves `checkedCompare` strictly unchanged. -/
theorem checkedCompare_conv_invariant (op : CmpOp)
    {u1 u1' u2 u2' : AffineUnit} {x x' y y' : RatQ}
    (hx : convert u1 u1' x = some x') (hy : convert u2 u2' y = some y') :
    checkedCompare op u1' x' u2' y' = checkedCompare op u1 x u2 y := by
  have ⟨hd1, hbx⟩ := convert_preserves_base hx
  have ⟨hd2, hby⟩ := convert_preserves_base hy
  unfold checkedCompare
  rw [← hd1, ← hd2]
  split
  · exact congrArg some (evalCmp_equiv_compat op hbx hby)
  · rfl

/-- Converting the LHS to the RHS's unit and comparing raw values matches `checkedCompare`. -/
theorem checkedCompare_eq_convert_lhs (op : CmpOp)
    {u1 u2 : AffineUnit} {x x' y : RatQ}
    (hx : convert u1 u2 x = some x') :
    checkedCompare op u1 x u2 y = some (evalCmp op x' y) := by
  have ⟨hd, hbx⟩ := convert_preserves_base hx
  unfold checkedCompare
  simp only [hd, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
  rw [← evalCmp_toBase_invariant op u2 x' y]
  exact evalCmp_equiv_compat op (RatQ.equiv_symm hbx) (RatQ.equiv_refl _)

/-- Converting the RHS to the LHS's unit and comparing raw values matches `checkedCompare`. -/
theorem checkedCompare_eq_convert_rhs (op : CmpOp)
    {u1 u2 : AffineUnit} {x y y' : RatQ}
    (hy : convert u2 u1 y = some y') :
    checkedCompare op u1 x u2 y = some (evalCmp op x y') := by
  have ⟨hd, hby⟩ := convert_preserves_base hy
  unfold checkedCompare
  simp only [hd, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
  rw [← evalCmp_toBase_invariant op u1 x y']
  exact evalCmp_equiv_compat op (RatQ.equiv_refl _) (RatQ.equiv_symm hby)

/-! ## Section 3: Unit-Tagged Ranges & Arbitrary-Depth Nested Range Types (S81 + S82) -/

/-- A closed rational interval `[lo, hi]` tagged with its physical unit `unit`. -/
structure QtyRange where
  lo   : RatQ
  hi   : RatQ
  unit : AffineUnit
  deriving DecidableEq, Repr

namespace QtyRange

def valid (r : QtyRange) : Bool := RatQ.leBool r.lo r.hi

def contains (r : QtyRange) (v : RatQ) : Bool :=
  RatQ.leBool r.lo v && RatQ.leBool v r.hi

def subset (a b : QtyRange) : Bool :=
  (a.unit == b.unit) && RatQ.leBool b.lo a.lo && RatQ.leBool a.hi b.hi

def join (a b : QtyRange) : Option QtyRange :=
  if a.unit == b.unit then
    some ⟨RatQ.minQ a.lo b.lo, RatQ.maxQ a.hi b.hi, a.unit⟩
  else
    none

/-- Transport a `QtyRange` across a dimension-compatible unit conversion `.to(u2)`. -/
def convertTo (r : QtyRange) (u2 : AffineUnit) : Option QtyRange :=
  if r.unit.dim == u2.dim then
    some ⟨u2.fromBase (r.unit.toBase r.lo), u2.fromBase (r.unit.toBase r.hi), u2⟩
  else
    none

theorem subset_sound {a b : QtyRange} {v : RatQ}
    (hsub : a.subset b = true) (hmem : a.contains v = true) :
    a.unit = b.unit ∧ b.contains v = true := by
  unfold subset contains at *
  simp only [Bool.and_eq_true, beq_iff_eq] at hsub hmem ⊢
  exact ⟨hsub.1.1, RatQ.leBool_trans hsub.1.2 hmem.1, RatQ.leBool_trans hmem.2 hsub.2⟩

theorem join_sound {a b j : QtyRange} (hj : a.join b = some j) :
    j.unit = a.unit ∧ j.unit = b.unit ∧
    (∀ v, a.contains v = true → j.contains v = true) ∧
    (∀ v, b.contains v = true → j.contains v = true) := by
  unfold join at hj
  split at hj
  · rename_i hu
    simp only [Option.some.injEq] at hj
    subst hj
    have hueq : a.unit = b.unit := eq_of_beq hu
    refine ⟨rfl, hueq, ?_, ?_⟩
    · intro v hv
      unfold contains at hv ⊢
      simp only [Bool.and_eq_true] at hv ⊢
      exact ⟨RatQ.leBool_trans (RatQ.minQ_le_left a.lo b.lo) hv.1,
             RatQ.leBool_trans hv.2 (RatQ.left_le_maxQ a.hi b.hi)⟩
    · intro v hv
      unfold contains at hv ⊢
      simp only [Bool.and_eq_true] at hv ⊢
      exact ⟨RatQ.leBool_trans (RatQ.minQ_le_right a.lo b.lo) hv.1,
             RatQ.leBool_trans hv.2 (RatQ.right_le_maxQ a.hi b.hi)⟩
  · cases hj

/-- Monotonicity of unit conversion on interval bounds:
    if `v ∈ r` and `r.convertTo u2 = some r'` and `convert r.unit u2 v = some v'`,
    then `v' ∈ r'`. -/
theorem convertTo_sound {r r' : QtyRange} {u2 : AffineUnit} {v v' : RatQ}
    (hmem : r.contains v = true)
    (hcr : r.convertTo u2 = some r')
    (hcv : convert r.unit u2 v = some v') :
    r'.contains v' = true := by
  unfold convertTo at hcr
  unfold convert at hcv
  split at hcr
  · rename_i hdim
    simp only [hdim, ↓reduceIte, Option.some.injEq] at hcr hcv
    subst hcr; subst hcv
    unfold contains at hmem ⊢
    simp only [Bool.and_eq_true] at hmem ⊢
    have hlo : RatQ.leBool (u2.fromBase (r.unit.toBase r.lo)) (u2.fromBase (r.unit.toBase v)) =
        RatQ.leBool r.lo v := by
      have h1 := evalCmp_toBase_invariant .le u2
        (u2.fromBase (r.unit.toBase r.lo)) (u2.fromBase (r.unit.toBase v))
      have h2 := evalCmp_equiv_compat .le
        (u2.toBase_fromBase (r.unit.toBase r.lo)) (u2.toBase_fromBase (r.unit.toBase v))
      have h3 := evalCmp_toBase_invariant .le r.unit r.lo v
      simpa [evalCmp] using (h1.symm.trans (h2.trans h3))
    have hhi : RatQ.leBool (u2.fromBase (r.unit.toBase v)) (u2.fromBase (r.unit.toBase r.hi)) =
        RatQ.leBool v r.hi := by
      have h1 := evalCmp_toBase_invariant .le u2
        (u2.fromBase (r.unit.toBase v)) (u2.fromBase (r.unit.toBase r.hi))
      have h2 := evalCmp_equiv_compat .le
        (u2.toBase_fromBase (r.unit.toBase v)) (u2.toBase_fromBase (r.unit.toBase r.hi))
      have h3 := evalCmp_toBase_invariant .le r.unit v r.hi
      simpa [evalCmp] using (h1.symm.trans (h2.trans h3))
    exact ⟨by rw [hlo]; exact hmem.1, by rw [hhi]; exact hmem.2⟩
  · cases hcr

/-- Chained range conversion law: `(r.convertTo u2).convertTo u3` has endpoints
    equivalent to `r.convertTo u3`. -/
theorem convertTo_compose {r r2 r3 rdirect : QtyRange} {u2 u3 : AffineUnit}
    (h12 : r.convertTo u2 = some r2)
    (h23 : r2.convertTo u3 = some r3)
    (h13 : r.convertTo u3 = some rdirect) :
    r3.unit = rdirect.unit ∧
    RatQ.equiv r3.lo rdirect.lo ∧
    RatQ.equiv r3.hi rdirect.hi := by
  unfold convertTo at h12 h23 h13
  split at h12
  · simp only [Option.some.injEq] at h12
    subst h12
    split at h23
    · simp only [Option.some.injEq] at h23
      subst h23
      split at h13
      · simp only [Option.some.injEq] at h13
        subst h13
        exact ⟨rfl,
          u3.fromBase_equiv_compat (u2.toBase_fromBase (r.unit.toBase r.lo)),
          u3.fromBase_equiv_compat (u2.toBase_fromBase (r.unit.toBase r.hi))⟩
      · cases h13
    · cases h23
  · cases h12

end QtyRange

/-- Arbitrary-depth nested range types with unit-tagged leaves (`qty`, `arr`, `pair`). -/
inductive NestedTy where
  | qty  (r : QtyRange)
  | arr  (elem : NestedTy)
  | pair (fst snd : NestedTy)
  deriving DecidableEq, Repr

namespace NestedTy

def valid : NestedTy → Bool
  | .qty r     => r.valid
  | .arr t     => t.valid
  | .pair a b  => a.valid && b.valid

def sub : NestedTy → NestedTy → Bool
  | .qty a, .qty b           => a.subset b
  | .arr a, .arr b           => a.sub b
  | .pair a1 a2, .pair b1 b2 => a1.sub b1 && a2.sub b2
  | _, _                     => false

def join : NestedTy → NestedTy → Option NestedTy
  | .qty a, .qty b           => (a.join b).map .qty
  | .arr a, .arr b           => (a.join b).map .arr
  | .pair a1 a2, .pair b1 b2 =>
      match a1.join b1, a2.join b2 with
      | some j1, some j2 => some (.pair j1 j2)
      | _, _             => none
  | _, _                     => none

/-- Recursively transport a nested type across a unit conversion `.to(u2)`. -/
def convertTo : NestedTy → AffineUnit → Option NestedTy
  | .qty r, u2     => (r.convertTo u2).map .qty
  | .arr t, u2     => (t.convertTo u2).map .arr
  | .pair a b, u2  =>
      match a.convertTo u2, b.convertTo u2 with
      | some a', some b' => some (.pair a' b')
      | _, _             => none

def nestArr : Nat → NestedTy → NestedTy
  | 0, t     => t
  | d + 1, t => .arr (nestArr d t)

end NestedTy

/-- Runtime values for unit-tagged nested collections. -/
inductive NVal where
  | qty  (v : RatQ) (u : AffineUnit)
  | arr  (xs : List NVal)
  | pair (a b : NVal)
  deriving Repr

/-- Semantic typing relation `ValInTy t v`: every leaf quantity carries the exact
    expected unit and lies within the declared closed interval `[lo, hi]`. -/
def ValInTy : NestedTy → NVal → Prop
  | .qty r, .qty v u        => u = r.unit ∧ r.contains v = true
  | .arr t, .arr xs         => ∀ x, x ∈ xs → ValInTy t x
  | .pair t1 t2, .pair a b  => ValInTy t1 a ∧ ValInTy t2 b
  | _, _                    => False

/-- Recursively apply `.to(u2)` to a runtime `NVal`. -/
def convertNVal : NVal → AffineUnit → Option NVal
  | .qty v u, u2   => (convert u u2 v).map (fun v' => .qty v' u2)
  | .arr xs, u2    => (xs.mapM (fun x => convertNVal x u2)).map .arr
  | .pair a b, u2  =>
      match convertNVal a u2, convertNVal b u2 with
      | some a', some b' => some (.pair a' b')
      | _, _             => none

theorem valInTy_sub {t1 t2 : NestedTy} {v : NVal}
    (hsub : t1.sub t2 = true) (hv : ValInTy t1 v) : ValInTy t2 v := by
  induction t1 generalizing t2 v with
  | qty r1 =>
      cases t2 with
      | qty r2 =>
          cases v with
          | qty n u =>
              have ⟨hu, hmem⟩ := hv
              have ⟨hunit, hmem2⟩ := QtyRange.subset_sound hsub hmem
              exact ⟨hu.trans hunit, hmem2⟩
          | _ => exact False.elim hv
      | _ => simp [NestedTy.sub] at hsub
  | arr e1 ihe =>
      cases t2 with
      | arr e2 =>
          cases v with
          | arr xs => exact fun x hx => ihe hsub (hv x hx)
          | _ => exact False.elim hv
      | _ => simp [NestedTy.sub] at hsub
  | pair a1 b1 iha ihb =>
      cases t2 with
      | pair a2 b2 =>
          simp only [NestedTy.sub, Bool.and_eq_true] at hsub
          cases v with
          | pair va vb => exact ⟨iha hsub.1 hv.1, ihb hsub.2 hv.2⟩
          | _ => exact False.elim hv
      | _ => simp [NestedTy.sub] at hsub

theorem valInTy_join_both {t1 t2 tj : NestedTy} (hj : t1.join t2 = some tj) :
    (∀ v, ValInTy t1 v → ValInTy tj v) ∧ (∀ v, ValInTy t2 v → ValInTy tj v) := by
  induction t1 generalizing t2 tj with
  | qty r1 =>
      cases t2 with
      | qty r2 =>
          simp only [NestedTy.join, Option.map_eq_some_iff] at hj
          obtain ⟨rj, hrj, rfl⟩ := hj
          have ⟨hu1, hu2, hm1, hm2⟩ := QtyRange.join_sound hrj
          constructor
          · intro v hv
            cases v with
            | qty n u => exact ⟨hv.1.trans hu1.symm, hm1 n hv.2⟩
            | _ => exact False.elim hv
          · intro v hv
            cases v with
            | qty n u => exact ⟨hv.1.trans hu2.symm, hm2 n hv.2⟩
            | _ => exact False.elim hv
      | _ => simp [NestedTy.join] at hj
  | arr e1 ihe =>
      cases t2 with
      | arr e2 =>
          simp only [NestedTy.join, Option.map_eq_some_iff] at hj
          obtain ⟨ej, hej, rfl⟩ := hj
          have ⟨hL, hR⟩ := ihe hej
          constructor
          · intro v hv
            cases v with
            | arr xs => exact fun x hx => hL x (hv x hx)
            | _ => exact False.elim hv
          · intro v hv
            cases v with
            | arr xs => exact fun x hx => hR x (hv x hx)
            | _ => exact False.elim hv
      | _ => simp [NestedTy.join] at hj
  | pair a1 b1 iha ihb =>
      cases t2 with
      | pair a2 b2 =>
          simp only [NestedTy.join] at hj
          cases hja : a1.join a2 with
          | none => simp [hja] at hj
          | some ja =>
              cases hjb : b1.join b2 with
              | none => simp [hja, hjb] at hj
              | some jb =>
                  simp only [hja, hjb, Option.some.injEq] at hj
                  subst hj
                  have ⟨haL, haR⟩ := iha hja
                  have ⟨hbL, hbR⟩ := ihb hjb
                  constructor
                  · intro v hv
                    cases v with
                    | pair va vb => exact ⟨haL va hv.1, hbL vb hv.2⟩
                    | _ => exact False.elim hv
                  · intro v hv
                    cases v with
                    | pair va vb => exact ⟨haR va hv.1, hbR vb hv.2⟩
                    | _ => exact False.elim hv
      | _ => simp [NestedTy.join] at hj

private theorem list_mapM_some_forall {α β : Type} (f : α → Option β) (P : α → Prop) (Q : β → Prop)
    (hstep : ∀ x, P x → ∃ y, f x = some y ∧ Q y) :
    ∀ xs : List α, (∀ x, x ∈ xs → P x) → ∃ ys, xs.mapM f = some ys ∧ ∀ y, y ∈ ys → Q y := by
  intro xs hxs
  induction xs with
  | nil =>
      refine ⟨[], rfl, fun _ h => by cases h⟩
  | cons a rest ih =>
      have ha : P a := hxs a (List.Mem.head rest)
      have hrest : ∀ x, x ∈ rest → P x := fun x hx => hxs x (List.Mem.tail a hx)
      obtain ⟨y, hy, hQy⟩ := hstep a ha
      obtain ⟨ys, hys, hQys⟩ := ih hrest
      refine ⟨y :: ys, ?_, ?_⟩
      · simp [List.mapM_cons, hy, hys]
      · intro z hz
        cases hz with
        | head => exact hQy
        | tail _ hmem => exact hQys z hmem

/-- Recursive unit-conversion soundness across arbitrary-depth nested values:
    if `t.convertTo u2 = some t'` and `ValInTy t v`, then `convertNVal v u2` succeeds
    and yields `v'` satisfying `ValInTy t' v'`. -/
theorem valInTy_convertTo {t t' : NestedTy} {u2 : AffineUnit} {v : NVal}
    (hc : t.convertTo u2 = some t') (hv : ValInTy t v) :
    ∃ v', convertNVal v u2 = some v' ∧ ValInTy t' v' := by
  induction t generalizing t' v with
  | qty r =>
      simp only [NestedTy.convertTo, Option.map_eq_some_iff] at hc
      obtain ⟨r', hr', rfl⟩ := hc
      cases v with
      | qty n u =>
          obtain ⟨rfl, hmem⟩ := hv
          have hdim : (r.unit.dim == u2.dim) = true := by
            unfold QtyRange.convertTo at hr'
            split at hr'
            · assumption
            · cases hr'
          have hunit : u2 = r'.unit := by
            unfold QtyRange.convertTo at hr'
            simp only [hdim, ↓reduceIte, Option.some.injEq] at hr'
            subst hr'; rfl
          have hcv : convert r.unit u2 n = some (u2.fromBase (r.unit.toBase n)) := by
            simp [convert, hdim]
          refine ⟨.qty (u2.fromBase (r.unit.toBase n)) u2, ?_, hunit,
            QtyRange.convertTo_sound hmem hr' hcv⟩
          simp [convertNVal, hcv]
      | _ => exact False.elim hv
  | arr e ihe =>
      simp only [NestedTy.convertTo, Option.map_eq_some_iff] at hc
      obtain ⟨e', he', rfl⟩ := hc
      cases v with
      | arr xs =>
          have hstep : ∀ x, ValInTy e x → ∃ y, convertNVal x u2 = some y ∧ ValInTy e' y :=
            fun x hx => ihe he' hx
          obtain ⟨ys, hys, hQys⟩ := list_mapM_some_forall (fun x => convertNVal x u2)
            (ValInTy e) (ValInTy e') hstep xs hv
          refine ⟨.arr ys, ?_, hQys⟩
          simp [convertNVal, hys]
      | _ => exact False.elim hv
  | pair a b iha ihb =>
      simp only [NestedTy.convertTo] at hc
      cases ha : a.convertTo u2 with
      | none => simp [ha] at hc
      | some a' =>
          cases hb : b.convertTo u2 with
          | none => simp [ha, hb] at hc
          | some b' =>
              simp only [ha, hb, Option.some.injEq] at hc
              subst hc
              cases v with
              | pair va vb =>
                  obtain ⟨va', hva', hta'⟩ := iha ha hv.1
                  obtain ⟨vb', hvb', htb'⟩ := ihb hb hv.2
                  refine ⟨.pair va' vb', ?_, hta', htb'⟩
                  simp [convertNVal, hva', hvb']
              | _ => exact False.elim hv

/-! ## Section 4: Nested Range-Loop Accumulator Semantics & Static Preservation Checker -/

/-- Run an accumulator loop `n` times:
    `acc_0 = init`, `acc_{k+1} = acc_k ++ [step k]`. -/
def runAccumLoop (n : Nat) (init : List NVal) (step : Nat → Option NVal) : Option (List NVal) :=
  match n with
  | 0 => some init
  | k + 1 =>
      match runAccumLoop k init step, step k with
      | some acc, some elem => some (acc ++ [elem])
      | _, _                => none

/-- Core S81 accumulator loop invariant theorem:
    if `init` has all elements in `elemTy`, and every iteration `i < n` produces an element
    in `elemTy`, then `runAccumLoop n init step` succeeds with all elements in `elemTy`
    and exact length `init.length + n`. -/
theorem accumLoop_preserves_invariant (elemTy : NestedTy) (n : Nat)
    (init : List NVal) (step : Nat → Option NVal)
    (hinit : ∀ x, x ∈ init → ValInTy elemTy x)
    (hstep : ∀ i, i < n → ∃ v, step i = some v ∧ ValInTy elemTy v) :
    ∃ finalAcc,
      runAccumLoop n init step = some finalAcc ∧
      ValInTy (.arr elemTy) (.arr finalAcc) ∧
      finalAcc.length = init.length + n := by
  induction n with
  | zero =>
      exact ⟨init, rfl, hinit, by omega⟩
  | succ k ih =>
      have hstep_k : ∀ i, i < k → ∃ v, step i = some v ∧ ValInTy elemTy v :=
        fun i hi => hstep i (Nat.lt_succ_of_lt hi)
      obtain ⟨acc, hacc, haccTy, hlen⟩ := ih hstep_k
      obtain ⟨elem, helem, helemTy⟩ := hstep k (Nat.lt_succ_self k)
      refine ⟨acc ++ [elem], ?_, ?_, ?_⟩
      · simp [runAccumLoop, hacc, helem]
      · intro x hx
        rw [List.mem_append] at hx
        cases hx with
        | inl hmem => exact haccTy x hmem
        | inr hmem =>
            simp only [List.mem_singleton] at hmem
            subst hmem
            exact helemTy
      · simp [List.length_append, hlen]; omega

/-- Executable AST for S81/S82 nested range-loop accumulators and unit-converted pipelines. -/
inductive LoopExpr where
  | litQty      (v : RatQ) (u : AffineUnit)
  | emptyArr    (elemTy : NestedTy)
  | var         (idx : Nat)
  | mkPair      (a b : LoopExpr)
  | push        (arrElem : LoopExpr) (elem : LoopExpr)
  | concat      (a b : LoopExpr)
  | convUnit    (e : LoopExpr) (targetUnit : AffineUnit)
  | filterQty   (e : LoopExpr) (predRange : QtyRange)
  | nestedAccum (iters : Nat) (elemTy : NestedTy) (body : LoopExpr)
  deriving Repr

/-- Big-step operational evaluator for `LoopExpr`.
    In `nestedAccum iters elemTy body`, the loop index `i ∈ [0, iters)` is bound at
    de Bruijn index 0 as a dimensionless quantity `QtyRange [0, iters-1]` (in `idxUnit`). -/
def idxUnit : AffineUnit :=
  ⟨"idx", Dim.one, 1, 1, Nat.zero_lt_one, Nat.zero_lt_one, 0, 1, Nat.zero_lt_one⟩

def filterNValList (xs : List NVal) (predRange : QtyRange) : Option (List NVal) :=
  match xs with
  | [] => some []
  | (.qty v u) :: rest =>
      if u == predRange.unit then
        (filterNValList rest predRange).map (fun ys =>
          if predRange.contains v then (.qty v u) :: ys else ys)
      else none
  | _ :: _ => none

def evalLoopExpr (env : List NVal) : LoopExpr → Option NVal
  | .litQty v u => some (.qty v u)
  | .emptyArr _ => some (.arr [])
  | .var idx    => env[idx]?
  | .mkPair a b =>
      match evalLoopExpr env a, evalLoopExpr env b with
      | some va, some vb => some (.pair va vb)
      | _, _             => none
  | .push arrE elemE =>
      match evalLoopExpr env arrE, evalLoopExpr env elemE with
      | some (.arr xs), some v => some (.arr (xs ++ [v]))
      | _, _                   => none
  | .concat a b =>
      match evalLoopExpr env a, evalLoopExpr env b with
      | some (.arr xs), some (.arr ys) => some (.arr (xs ++ ys))
      | _, _                           => none
  | .convUnit e targetUnit =>
      match evalLoopExpr env e with
      | some v => convertNVal v targetUnit
      | none   => none
  | .filterQty e predRange =>
      match evalLoopExpr env e with
      | some (.arr xs) => (filterNValList xs predRange).map .arr
      | _              => none
  | .nestedAccum iters _ body =>
      (runAccumLoop iters [] (fun i =>
        evalLoopExpr (.qty (RatQ.ofInt (i : Int)) idxUnit :: env) body)).map .arr

/-- Fail-closed static type checker for `LoopExpr` enforcing:
    - valid declared ranges
    - exact element-type subtyping on `.push` and `nestedAccum`
    - hull join on `++` (same unit required)
    - dimensional compatibility on `.to(targetUnit)`
    - exact unit match on `.where` range filtering -/
def checkLoopExpr (env : List NestedTy) : LoopExpr → Option NestedTy
  | .litQty v u => some (.qty ⟨v, v, u⟩)
  | .emptyArr elemTy =>
      if elemTy.valid then some (.arr elemTy) else none
  | .var idx => env[idx]?
  | .mkPair a b =>
      match checkLoopExpr env a, checkLoopExpr env b with
      | some ta, some tb => some (.pair ta tb)
      | _, _             => none
  | .push arrE elemE =>
      match checkLoopExpr env arrE, checkLoopExpr env elemE with
      | some (.arr tElem), some tVal =>
          if tVal.sub tElem then some (.arr tElem) else none
      | _, _ => none
  | .concat a b =>
      match checkLoopExpr env a, checkLoopExpr env b with
      | some (.arr t1), some (.arr t2) => (t1.join t2).map .arr
      | _, _                           => none
  | .convUnit e targetUnit =>
      match checkLoopExpr env e with
      | some t => t.convertTo targetUnit
      | none   => none
  | .filterQty e predRange =>
      match checkLoopExpr env e with
      | some (.arr (.qty r)) =>
          if predRange.valid && (r.unit == predRange.unit) then
            some (.arr (.qty predRange))
          else none
      | _ => none
  | .nestedAccum iters elemTy body =>
      if !elemTy.valid then none
      else
        let idxHi : Int := if iters = 0 then 0 else (iters - 1 : Nat)
        let idxTy : NestedTy := .qty ⟨RatQ.ofInt 0, RatQ.ofInt idxHi, idxUnit⟩
        match checkLoopExpr (idxTy :: env) body with
        | some tBody =>
            if tBody.sub elemTy then some (.arr elemTy) else none
        | none => none

/-- Environment well-typedness: `envT` and `envV` have identical length and pointwise `ValInTy`. -/
def EnvWellTyped (envT : List NestedTy) (envV : List NVal) : Prop :=
  envT.length = envV.length ∧
  ∀ (idx : Nat) t, envT[idx]? = some t → ∃ v, envV[idx]? = some v ∧ ValInTy t v

theorem envWellTyped_cons {envT : List NestedTy} {envV : List NVal} {t : NestedTy} {v : NVal}
    (henv : EnvWellTyped envT envV) (hv : ValInTy t v) :
    EnvWellTyped (t :: envT) (v :: envV) := by
  refine ⟨by simp [henv.1], ?_⟩
  intro idx t' hget
  cases idx with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      exact ⟨v, rfl, hv⟩
  | succ k =>
      simp only [List.getElem?_cons_succ] at hget ⊢
      exact henv.2 k t' hget

private theorem filterNValList_sound {r predRange : QtyRange}
    (hu : r.unit = predRange.unit) :
    ∀ xs : List NVal, (∀ x, x ∈ xs → ValInTy (.qty r) x) →
      ∃ ys, filterNValList xs predRange = some ys ∧ ∀ y, y ∈ ys → ValInTy (.qty predRange) y := by
  intro xs hxs
  induction xs with
  | nil => exact ⟨[], rfl, fun _ h => by cases h⟩
  | cons a rest ih =>
      have ha := hxs a (List.Mem.head rest)
      have hrest : ∀ x, x ∈ rest → ValInTy (.qty r) x := fun x hx => hxs x (List.Mem.tail a hx)
      cases a with
      | qty v u =>
          obtain ⟨rfl, _⟩ := ha
          obtain ⟨ys, hys, hQys⟩ := ih hrest
          have hbeq : (r.unit == predRange.unit) = true := beq_iff_eq.mpr hu
          by_cases hcond : predRange.contains v = true
          · refine ⟨(.qty v r.unit) :: ys, ?_, ?_⟩
            · simp [filterNValList, hbeq, hys, hcond]
            · intro y hy
              cases hy with
              | head => exact ⟨hu, hcond⟩
              | tail _ hm => exact hQys y hm
          · refine ⟨ys, ?_, hQys⟩
            simp [filterNValList, hbeq, hys, hcond]
      | _ => exact False.elim ha

/-- Master S81/S82 soundness theorem:
    if `checkLoopExpr envT e = some t` under a well-typed environment, then `evalLoopExpr envV e`
    terminates with `some v` satisfying `ValInTy t v` (preserving nested range invariants and
    physical unit consistency to arbitrary nesting depth). -/
theorem checkLoopExpr_sound :
    ∀ (e : LoopExpr) (envT : List NestedTy) (envV : List NVal) (t : NestedTy),
      EnvWellTyped envT envV →
      checkLoopExpr envT e = some t →
      ∃ v, evalLoopExpr envV e = some v ∧ ValInTy t v := by
  intro e
  induction e with
  | litQty v u =>
      intro envT envV t _ hchk
      simp only [checkLoopExpr, Option.some.injEq] at hchk
      subst hchk
      refine ⟨.qty v u, rfl, rfl, ?_⟩
      simp [QtyRange.contains, RatQ.leBool_refl]
  | emptyArr elemTy =>
      intro envT envV t _ hchk
      simp only [checkLoopExpr] at hchk
      split at hchk
      · simp only [Option.some.injEq] at hchk
        subst hchk
        exact ⟨.arr [], rfl, fun _ h => by cases h⟩
      · cases hchk
  | var idx =>
      intro envT envV t henv hchk
      simp only [checkLoopExpr] at hchk
      exact henv.2 idx t hchk
  | mkPair a b iha ihb =>
      intro envT envV t henv hchk
      simp only [checkLoopExpr] at hchk
      cases ha : checkLoopExpr envT a with
      | none => simp [ha] at hchk
      | some ta =>
          cases hb : checkLoopExpr envT b with
          | none => simp [ha, hb] at hchk
          | some tb =>
              simp only [ha, hb, Option.some.injEq] at hchk
              subst hchk
              obtain ⟨va, hva, hta⟩ := iha envT envV ta henv ha
              obtain ⟨vb, hvb, htb⟩ := ihb envT envV tb henv hb
              exact ⟨.pair va vb, by simp [evalLoopExpr, hva, hvb], hta, htb⟩
  | push arrE elemE ihArr ihElem =>
      intro envT envV t henv hchk
      simp only [checkLoopExpr] at hchk
      cases ha : checkLoopExpr envT arrE with
      | none => simp [ha] at hchk
      | some ta =>
          cases ta with
          | arr tElem =>
              cases he : checkLoopExpr envT elemE with
              | none => simp [ha, he] at hchk
              | some tVal =>
                  simp only [ha, he] at hchk
                  split at hchk
                  · rename_i hsub
                    simp only [Option.some.injEq] at hchk
                    subst hchk
                    obtain ⟨va, hva, hta⟩ := ihArr envT envV (.arr tElem) henv ha
                    obtain ⟨ve, hve, hte⟩ := ihElem envT envV tVal henv he
                    cases va with
                    | arr xs =>
                        refine ⟨.arr (xs ++ [ve]), by simp [evalLoopExpr, hva, hve], ?_⟩
                        intro x hx
                        rw [List.mem_append] at hx
                        cases hx with
                        | inl hm => exact hta x hm
                        | inr hm =>
                            simp only [List.mem_singleton] at hm
                            subst hm
                            exact valInTy_sub hsub hte
                    | _ => exact False.elim hta
                  · cases hchk
          | _ => simp [ha] at hchk
  | concat a b iha ihb =>
      intro envT envV t henv hchk
      simp only [checkLoopExpr] at hchk
      cases ha : checkLoopExpr envT a with
      | none => simp [ha] at hchk
      | some ta =>
          cases ta with
          | arr t1 =>
              cases hb : checkLoopExpr envT b with
              | none => simp [ha, hb] at hchk
              | some tb =>
                  cases tb with
                  | arr t2 =>
                      simp only [ha, hb, Option.map_eq_some_iff] at hchk
                      obtain ⟨tj, htj, rfl⟩ := hchk
                      obtain ⟨va, hva, hta⟩ := iha envT envV (.arr t1) henv ha
                      obtain ⟨vb, hvb, htb⟩ := ihb envT envV (.arr t2) henv hb
                      have ⟨hL, hR⟩ := valInTy_join_both htj
                      cases va with
                      | arr xs =>
                          cases vb with
                          | arr ys =>
                              refine ⟨.arr (xs ++ ys), by simp [evalLoopExpr, hva, hvb], ?_⟩
                              intro x hx
                              rw [List.mem_append] at hx
                              cases hx with
                              | inl hm => exact hL x (hta x hm)
                              | inr hm => exact hR x (htb x hm)
                          | _ => exact False.elim htb
                      | _ => exact False.elim hta
                  | _ => simp [ha, hb] at hchk
          | _ => simp [ha] at hchk
  | convUnit e targetUnit ihe =>
      intro envT envV t henv hchk
      simp only [checkLoopExpr] at hchk
      cases he : checkLoopExpr envT e with
      | none => simp [he] at hchk
      | some te =>
          simp only [he] at hchk
          obtain ⟨ve, hve, hte⟩ := ihe envT envV te henv he
          obtain ⟨v', hv', ht'⟩ := valInTy_convertTo hchk hte
          exact ⟨v', by simp [evalLoopExpr, hve, hv'], ht'⟩
  | filterQty e predRange ihe =>
      intro envT envV t henv hchk
      simp only [checkLoopExpr] at hchk
      cases he : checkLoopExpr envT e with
      | none => simp [he] at hchk
      | some te =>
          cases te with
          | arr tElem =>
              cases tElem with
              | qty r =>
                  simp only [he] at hchk
                  split at hchk
                  · rename_i hcond
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                    simp only [Option.some.injEq] at hchk
                    subst hchk
                    obtain ⟨ve, hve, hte⟩ := ihe envT envV (.arr (.qty r)) henv he
                    cases ve with
                    | arr xs =>
                        obtain ⟨ys, hys, hQys⟩ := filterNValList_sound hcond.2 xs hte
                        exact ⟨.arr ys, by simp [evalLoopExpr, hve, hys], hQys⟩
                    | _ => exact False.elim hte
                  · cases hchk
              | _ => simp [he] at hchk
          | _ => simp [he] at hchk
  | nestedAccum iters elemTy body ihBody =>
      intro envT envV t henv hchk
      simp only [checkLoopExpr] at hchk
      split at hchk
      · cases hchk
      · let idxHi : Int := if iters = 0 then 0 else (iters - 1 : Nat)
        let idxTy : NestedTy := .qty ⟨RatQ.ofInt 0, RatQ.ofInt idxHi, idxUnit⟩
        cases hbody : checkLoopExpr (idxTy :: envT) body with
        | none =>
            change (match checkLoopExpr (idxTy :: envT) body with
              | some tBody => if tBody.sub elemTy then some (.arr elemTy) else none
              | none => none) = some t at hchk
            rw [hbody] at hchk
            cases hchk
        | some tBody =>
            change (match checkLoopExpr (idxTy :: envT) body with
              | some tBody => if tBody.sub elemTy then some (.arr elemTy) else none
              | none => none) = some t at hchk
            rw [hbody] at hchk
            dsimp only at hchk
            split at hchk
            · rename_i hsub
              simp only [Option.some.injEq] at hchk
              subst hchk
              have hstep : ∀ i, i < iters →
                  ∃ v, evalLoopExpr (.qty (RatQ.ofInt (i : Int)) idxUnit :: envV) body = some v ∧
                       ValInTy elemTy v := by
                intro i hi
                have hidxVal : ValInTy idxTy (.qty (RatQ.ofInt (i : Int)) idxUnit) := by
                  refine ⟨rfl, ?_⟩
                  have hne : iters ≠ 0 := by omega
                  simp only [idxHi, hne, ↓reduceIte, QtyRange.contains, RatQ.leBool,
                    RatQ.ofInt, Bool.and_eq_true, decide_eq_true_eq, Int.natCast_one, Int.mul_one]
                  omega
                have henv' := envWellTyped_cons henv hidxVal
                obtain ⟨v, hv, htv⟩ := ihBody (idxTy :: envT)
                  (.qty (RatQ.ofInt (i : Int)) idxUnit :: envV) tBody henv' hbody
                exact ⟨v, hv, valInTy_sub hsub htv⟩
              obtain ⟨finalAcc, hloop, hfinalTy, _⟩ :=
                accumLoop_preserves_invariant elemTy iters []
                  (fun i => evalLoopExpr (.qty (RatQ.ofInt (i : Int)) idxUnit :: envV) body)
                  (fun _ h => by cases h) hstep
              exact ⟨.arr finalAcc, by simp [evalLoopExpr, hloop], hfinalTy⟩
            · cases hchk

/-- Corollary: a chained `.to(u2).to(u3)` conversion applied to a well-typed nested
    range-loop accumulator preserves arbitrary-depth `ValInTy` and yields range bounds
    mathematically equivalent to the direct `.to(u3)` conversion. -/
theorem nested_accum_conv_chain_sound
    {envT : List NestedTy} {envV : List NVal} {e : LoopExpr}
    {r r2 r3 rdirect : QtyRange} {u2 u3 : AffineUnit}
    (henv : EnvWellTyped envT envV)
    (he : checkLoopExpr envT e = some (.arr (.arr (.qty r))))
    (h12 : r.convertTo u2 = some r2)
    (h23 : r2.convertTo u3 = some r3)
    (h13 : r.convertTo u3 = some rdirect) :
    (∃ v, evalLoopExpr envV (.convUnit (.convUnit e u2) u3) = some v ∧
          ValInTy (.arr (.arr (.qty r3))) v) ∧
    r3.unit = rdirect.unit ∧
    RatQ.equiv r3.lo rdirect.lo ∧
    RatQ.equiv r3.hi rdirect.hi := by
  have hchk2 : checkLoopExpr envT (.convUnit (.convUnit e u2) u3) =
      some (.arr (.arr (.qty r3))) := by
    simp [checkLoopExpr, he, NestedTy.convertTo, h12, h23]
  have ⟨v, hv, htv⟩ := checkLoopExpr_sound (.convUnit (.convUnit e u2) u3) envT envV
    (.arr (.arr (.qty r3))) henv hchk2
  have ⟨hu, hlo, hhi⟩ := QtyRange.convertTo_compose h12 h23 h13
  exact ⟨⟨v, hv, htv⟩, hu, hlo, hhi⟩

/-! ## Section 5: Concrete Physical Units, Positive Witnesses & Negative Controls -/

def unitM : AffineUnit :=
  ⟨"m", Dim.length, 1, 1, Nat.zero_lt_one, Nat.zero_lt_one, 0, 1, Nat.zero_lt_one⟩

def unitKm : AffineUnit :=
  ⟨"km", Dim.length, 1000, 1, by decide, Nat.zero_lt_one, 0, 1, Nat.zero_lt_one⟩

def unitCm : AffineUnit :=
  ⟨"cm", Dim.length, 1, 100, Nat.zero_lt_one, by decide, 0, 1, Nat.zero_lt_one⟩

def unitSec : AffineUnit :=
  ⟨"s", Dim.timeD, 1, 1, Nat.zero_lt_one, Nat.zero_lt_one, 0, 1, Nat.zero_lt_one⟩

def unitK : AffineUnit :=
  ⟨"K", Dim.tempD, 1, 1, Nat.zero_lt_one, Nat.zero_lt_one, 0, 1, Nat.zero_lt_one⟩

/-- Celsius: `K = 1 * °C + 27315/100`. -/
def unitC : AffineUnit :=
  ⟨"°C", Dim.tempD, 1, 1, Nat.zero_lt_one, Nat.zero_lt_one, 27315, 100, by decide⟩

/-- Fahrenheit: `K = (5/9) * °F + 45967/180`. -/
def unitF : AffineUnit :=
  ⟨"°F", Dim.tempD, 5, 9, by decide, by decide, 45967, 180, by decide⟩

/-- Positive Witness 1: `100 °C → °F` is exact `212 °F`, and `100 °C → °F → K`
    equals `100 °C → K` (`373.15 K`). -/
theorem pw1_celsius_fahrenheit_kelvin_chain :
    ∃ fVal kViaF kDirect,
      convert unitC unitF (RatQ.ofInt 100) = some fVal ∧
      RatQ.equiv fVal (RatQ.ofInt 212) ∧
      convert unitF unitK fVal = some kViaF ∧
      convert unitC unitK (RatQ.ofInt 100) = some kDirect ∧
      RatQ.equiv kViaF kDirect ∧
      RatQ.equiv kDirect (RatQ.ofFrac 37315 100 (by decide)) := by
  refine ⟨unitF.fromBase (unitC.toBase (RatQ.ofInt 100)),
          unitK.fromBase (unitF.toBase (unitF.fromBase (unitC.toBase (RatQ.ofInt 100)))),
          unitK.fromBase (unitC.toBase (RatQ.ofInt 100)),
          rfl, by decide, rfl, rfl, by decide, by decide⟩

/-- Positive Witness 2: `1.5 km == 1500 m` under dimension-consistent comparison,
    and `0 °C == 32 °F` under affine temperature comparison. -/
theorem pw2_dimensional_comparisons_pass :
    checkedCompare .eq unitKm (RatQ.ofFrac 3 2 (by decide)) unitM (RatQ.ofInt 1500) = some true ∧
    checkedCompare .eq unitC (RatQ.ofInt 0) unitF (RatQ.ofInt 32) = some true ∧
    checkedCompare .lt unitC (RatQ.ofInt 0) unitF (RatQ.ofInt 212) = some true := by
  decide

/-- Positive Witness 3: End-to-end 2D nested range-loop accumulator producing temperature
    rows `[0 °C, 100 °C]`, converted via `.to(unitF).to(unitK)`, passes `checkLoopExpr`
    and evaluates cleanly with preserved nested bounds `[273.15 K, 373.15 K]`. -/
def pw3RowRangeC : QtyRange := ⟨RatQ.ofInt 0, RatQ.ofInt 100, unitC⟩
def pw3InnerLoop : LoopExpr :=
  .nestedAccum 2 (.qty pw3RowRangeC) (.litQty (RatQ.ofInt 100) unitC)
def pw3OuterLoop : LoopExpr :=
  .nestedAccum 2 (.arr (.qty pw3RowRangeC)) pw3InnerLoop
def pw3Pipeline : LoopExpr :=
  .convUnit (.convUnit pw3OuterLoop unitF) unitK

theorem pw3_nested_2d_temp_accum_conv :
    ∃ rF rK v,
      pw3RowRangeC.convertTo unitF = some rF ∧
      rF.convertTo unitK = some rK ∧
      checkLoopExpr [] pw3Pipeline = some (.arr (.arr (.qty rK))) ∧
      evalLoopExpr [] pw3Pipeline = some v ∧
      ValInTy (.arr (.arr (.qty rK))) v := by
  have hrF : pw3RowRangeC.convertTo unitF =
      some ⟨unitF.fromBase (unitC.toBase (RatQ.ofInt 0)),
            unitF.fromBase (unitC.toBase (RatQ.ofInt 100)), unitF⟩ := rfl
  have hrK : (⟨unitF.fromBase (unitC.toBase (RatQ.ofInt 0)),
               unitF.fromBase (unitC.toBase (RatQ.ofInt 100)), unitF⟩ : QtyRange).convertTo unitK =
      some ⟨unitK.fromBase (unitF.toBase (unitF.fromBase (unitC.toBase (RatQ.ofInt 0)))),
            unitK.fromBase (unitF.toBase (unitF.fromBase (unitC.toBase (RatQ.ofInt 100)))),
            unitK⟩ := rfl
  have hchk : checkLoopExpr [] pw3Pipeline =
      some (.arr (.arr (.qty
        ⟨unitK.fromBase (unitF.toBase (unitF.fromBase (unitC.toBase (RatQ.ofInt 0)))),
         unitK.fromBase (unitF.toBase (unitF.fromBase (unitC.toBase (RatQ.ofInt 100)))),
         unitK⟩))) := by
    decide
  have henv : EnvWellTyped [] [] := ⟨rfl, fun _ _ h => by cases h⟩
  obtain ⟨v, hv, htv⟩ := checkLoopExpr_sound pw3Pipeline [] [] _ henv hchk
  exact ⟨_, _, v, hrF, hrK, hchk, hv, htv⟩

/-! ### Negative-Control Counterexample Theorems (NC1–NC6) -/

/-- NC1: Cross-dimension comparison (`5 m == 5 s`) MUST be rejected (`none`).
    Weakening the dimensional guard to raw numeric comparison would spuriously return `true`. -/
theorem nc1_cross_dimension_comparison_rejected :
    checkedCompare .eq unitM (RatQ.ofInt 5) unitSec (RatQ.ofInt 5) = none ∧
    evalCmp .eq (RatQ.ofInt 5) (RatQ.ofInt 5) = true := by
  decide

/-- NC2: Cross-dimension unit conversion (`10 m → °C`) MUST be rejected (`none`). -/
theorem nc2_cross_dimension_conversion_rejected :
    convert unitM unitC (RatQ.ofInt 10) = none := by
  decide

/-- NC3: Dropping the affine offset when converting Celsius to Fahrenheit produces the
    wrong temperature (`180 °F ≠ 212 °F` for `100 °C`), proving affine offset tracking
    cannot be weakened to pure multiplicative scaling. -/
theorem nc3_affine_offset_cannot_be_dropped :
    let naiveScaleOnly := RatQ.mul (RatQ.mul unitF.invScaleQ unitC.scaleQ) (RatQ.ofInt 100)
    ¬ RatQ.equiv naiveScaleOnly (RatQ.ofInt 212) := by
  decide

/-- NC4: A nested range-loop accumulator attempting to push an out-of-range value
    (`150 m` into `[0..100] m`) MUST be rejected by `checkLoopExpr`, and the pushed
    element violates `ValInTy`. -/
theorem nc4_nested_accum_out_of_range_push_rejected :
    let r : QtyRange := ⟨RatQ.ofInt 0, RatQ.ofInt 100, unitM⟩
    let badLoop : LoopExpr := .nestedAccum 2 (.qty r) (.litQty (RatQ.ofInt 150) unitM)
    checkLoopExpr [] badLoop = none ∧
    ¬ ValInTy (.qty r) (.qty (RatQ.ofInt 150) unitM) := by
  constructor
  · decide
  · intro h
    have hfalse : (⟨RatQ.ofInt 0, RatQ.ofInt 100, unitM⟩ : QtyRange).contains (RatQ.ofInt 150) = false := by
      decide
    dsimp only [ValInTy] at h
    rw [hfalse] at h
    exact Bool.false_ne_true h.2

/-- NC5: A nested range-loop accumulator declared in meters (`[0..100] m`) attempting to
    push a value in kilometers (`1 km`) without `.to(unitM)` MUST be rejected by
    `checkLoopExpr`, even though `1 ∈ [0, 100]` numerically! -/
theorem nc5_nested_accum_unit_mismatch_push_rejected :
    let rM : QtyRange := ⟨RatQ.ofInt 0, RatQ.ofInt 100, unitM⟩
    let badLoop : LoopExpr := .nestedAccum 2 (.qty rM) (.litQty (RatQ.ofInt 1) unitKm)
    checkLoopExpr [] badLoop = none ∧
    rM.contains (RatQ.ofInt 1) = true ∧
    ¬ ValInTy (.qty rM) (.qty (RatQ.ofInt 1) unitKm) := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have hne : unitKm ≠ unitM := by decide
  exact hne h.1

/-- NC6: Weakening the positive-scale guard (`scaleNum > 0`) to allow a negative scale
    factor (`-1`) breaks comparison monotonicity (`0 < 1` reverses to `0 > -1`), proving
    `scaleNum > 0` is strictly necessary for comparison invariance and interval transport. -/
theorem nc6_negative_scale_breaks_order_monotonicity :
    let negOne := RatQ.ofInt (-1)
    RatQ.ltBool (RatQ.ofInt 0) (RatQ.ofInt 1) = true ∧
    RatQ.ltBool (RatQ.mul negOne (RatQ.ofInt 0)) (RatQ.mul negOne (RatQ.ofInt 1)) = false := by
  decide

end ZedVerify.ClaudeS81S82NestedRangeUnitConvSound

/-! ## Section 6: Zero-Trust Kernel Axiom Audit -/

/-- info: 'ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.convert_compose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.convert_compose

/-- info: 'ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.convMap_chain_assoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.convMap_chain_assoc

/-- info: 'ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.convMap_multiplicative_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.convMap_multiplicative_closed

/-- info: 'ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.checkedCompare_conv_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.checkedCompare_conv_invariant

/-- info: 'ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.checkedCompare_eq_convert_lhs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.checkedCompare_eq_convert_lhs

/-- info: 'ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.QtyRange.convertTo_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.QtyRange.convertTo_sound

/-- info: 'ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.accumLoop_preserves_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.accumLoop_preserves_invariant

/-- info: 'ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.checkLoopExpr_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.checkLoopExpr_sound

/-- info: 'ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.nested_accum_conv_chain_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.nested_accum_conv_chain_sound

/-- info: 'ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.nc1_cross_dimension_comparison_rejected' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.nc1_cross_dimension_comparison_rejected

/-- info: 'ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.nc4_nested_accum_out_of_range_push_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.nc4_nested_accum_out_of_range_push_rejected

/-- info: 'ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.nc5_nested_accum_unit_mismatch_push_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.nc5_nested_accum_unit_mismatch_push_rejected

/-- info: 'ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.nc6_negative_scale_breaks_order_monotonicity' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81S82NestedRangeUnitConvSound.nc6_negative_scale_breaks_order_monotonicity
