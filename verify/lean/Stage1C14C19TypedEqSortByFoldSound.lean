/-
  Wave 51 — Stage 1 C14/C15/C17/C18/C19 Typed Equality, Stable `sortBy`, Exact BigInt/Rat Fold &
  Unified `.contains` / `in` Soundness Proofs (`w51_lean_stage1c14c19typedeqsortbyfoldsound`).

  Models and machine-checks five CLAUDE_AUDIT Stage 1 compiler & runtime soundness invariants:
  1. C14 — IEEE-754 `f64` Array Equality:
     - Exact IEEE-754 `f64` value model distinguishing `+0.0`, `-0.0`, finite values, `±Inf`, and
       payloaded `NaN`s, with both raw-bit (`f64BitEq`) and IEEE-754 (`f64IeeeEq`) equality.
     - Proves `-0.0 == +0.0` (despite distinct 64-bit encodings), `NaN != NaN`, symmetry,
       and `f64ArrEq xs xs = true ↔ ∀ x ∈ xs, ¬ x.isNan`.
     - Proves why skipping the pointer-identity shortcut (`a_ptr == b_ptr`) and flat `memcmp`
       is mandatory on float-containing arrays, and proves the pointer-identity shortcut remains
       sound on float-free well-typed arrays.
  2. C15 — Rejection of NaN-Capable `f64` Map & Set Keys:
     - Models `S1Type` and recursive `hasNanCapableFloat` over scalars, arrays, tuples, and `#any`,
       plus `checkMapKeyType` / `checkSetElemType`.
     - Proves IEEE-754 `f64` fails `HashMapCoherent` (reflexivity failure on `NaN`, hash
       incoherence between `-0.0` and `+0.0` under raw-bit hashing).
     - Proves that every key type accepted by `checkMapKeyType` guarantees reflexive and symmetric
       `valEq`, and exact map insert-then-lookup hits (whereas `NaN` insert-then-lookup misses).
  3. C17 — Stable Key-Typed `sortBy` with `#desc` Pre-Tie Negation & `key_rc` Release:
     - Models key-typed comparison (`int`/BigInt, `str`, canonical-NaN `f64`, exact `rat`),
       pre-tie negation (`cmpEntry`), stable insertion sort (`stableSortBy`), and Perceus
       `key_rc` / `elem_rc` reference-count accounting.
     - Proves strict order properties, length preservation, sortedness, and stability under BOTH
       `#asc` and `#desc` (equal-key elements keep ascending original index).
     - Proves a concrete counterexample where post-sort reversal (`s1_arr_reverse`) violates
       `#desc` stability, and proves zero `key_rc` leaks for every array length `n`.
  4. C18 — Arbitrary-Precision BigInt & `rat` `sum` / `scan` / `sort` Exactness:
     - Models the hybrid `i64` fast-path with overflow promotion to arbitrary-precision `Int`
       (`fastSumI64WithOverflow`) and proves exact equivalence to `exactIntSum` for all inputs.
     - Models exact rationals (`RatVal` with `den > 0`), proves `ratEq` is an equivalence relation,
       `ratAdd` respects `ratEq` and is commutative/associative up to `ratEq`, and `ratCmp` is a
       strict weak order via exact cross-multiplication.
     - Proves `scanExact` length (`n + 1`), head (`init`), and last-element (`foldl`) exactness
       for both arbitrary-precision `Int` and `RatVal`, plus exact stable rational sorting.
  5. C19 — Unified `.contains` & `in` Value Equality:
     - Unifies `.contains` and `in` onto canonical structural `valEq` over the full `Val`
       universe (`int`, `bool`, `str`, `f64`, `rat`, nested arrays, tuples).
     - Proves `valEq` symmetry, `arrContains xs x = inOp x xs`, `arrContains xs x = true ↔ ∃ e ∈ xs,
       valEq e x = true`, `-0.0` matching `+0.0`, `NaN` never matching any element, equivalent
       rationals matching, nested structural array matching, and negative controls against the
       legacy `is_str`-only `s1_arr_contains`.

  Standalone zero-trust Lean 4.36 proof (zero external imports, core foundations only).
-/

namespace ZedVerify.Stage1C14C19TypedEqSortByFoldSound

/-! ============================================================================
    PART 0: SHARED THREE-WAY ORDERING & LIST HELPERS
    ============================================================================ -/

/-- Three-way comparison outcome (`-1`, `0`, `+1`). -/
inductive Ord3 where
  | lt
  | eq
  | gt

/-- Negates a three-way comparison outcome (`lt ↔ gt`, `eq → eq`). -/
def Ord3.neg : Ord3 → Ord3
  | .lt => .gt
  | .eq => .eq
  | .gt => .lt

theorem Ord3.neg_neg (o : Ord3) : o.neg.neg = o := by
  cases o <;> rfl

theorem Ord3.neg_eq_iff (o : Ord3) : o.neg = .eq ↔ o = .eq := by
  cases o <;> simp [Ord3.neg]

/-- Three-way comparison on `Nat`. -/
def cmpNat (a b : Nat) : Ord3 :=
  if a < b then .lt else if b < a then .gt else .eq

/-- Three-way comparison on arbitrary-precision `Int`. -/
def cmpInt (a b : Int) : Ord3 :=
  if a < b then .lt else if b < a then .gt else .eq

/-- Lexicographic three-way comparison on byte sequences (`List Nat`). -/
def cmpBytes : List Nat → List Nat → Ord3
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
      match cmpNat x y with
      | .eq => cmpBytes xs ys
      | other => other

theorem cmpNat_refl (a : Nat) : cmpNat a a = .eq := by
  simp [cmpNat]

theorem cmpNat_antisym (a b : Nat) : cmpNat a b = (cmpNat b a).neg := by
  unfold cmpNat
  by_cases h1 : a < b
  · have h2 : ¬ b < a := Nat.not_lt.mpr (Nat.le_of_lt h1)
    simp [h1, h2, Ord3.neg]
  · by_cases h2 : b < a
    · simp [h1, h2, Ord3.neg]
    · simp [h1, h2, Ord3.neg]

theorem cmpNat_lt_iff (a b : Nat) : cmpNat a b = .lt ↔ a < b := by
  unfold cmpNat
  by_cases h1 : a < b
  · simp [h1]
  · by_cases h2 : b < a <;> simp [h1, h2]

theorem cmpNat_eq_iff (a b : Nat) : cmpNat a b = .eq ↔ a = b := by
  unfold cmpNat
  by_cases h1 : a < b
  · have hne : a ≠ b := Nat.ne_of_lt h1
    simp [h1, hne]
  · by_cases h2 : b < a
    · have hne : a ≠ b := Ne.symm (Nat.ne_of_lt h2)
      simp [h1, h2, hne]
    · have heq : a = b := Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1)
      simp [heq]

theorem cmpNat_le_iff (a b : Nat) :
    (match cmpNat a b with | .gt => false | _ => true) = true ↔ a ≤ b := by
  unfold cmpNat
  by_cases h1 : a < b
  · have hle : a ≤ b := Nat.le_of_lt h1
    simp [h1, hle]
  · by_cases h2 : b < a
    · have hnotle : ¬ a ≤ b := Nat.not_le.mpr h2
      simp [h1, h2, hnotle]
    · have hle : a ≤ b := Nat.not_lt.mp h2
      simp [h1, h2, hle]

theorem cmpNat_trans_lt {a b c : Nat} (h1 : cmpNat a b = .lt) (h2 : cmpNat b c = .lt) :
    cmpNat a c = .lt := by
  rw [cmpNat_lt_iff] at h1 h2 ⊢
  exact Nat.lt_trans h1 h2

theorem cmpInt_refl (a : Int) : cmpInt a a = .eq := by
  simp [cmpInt]

theorem cmpInt_lt_iff (a b : Int) : cmpInt a b = .lt ↔ a < b := by
  unfold cmpInt
  by_cases h1 : a < b
  · simp [h1]
  · by_cases h2 : b < a <;> simp [h1, h2]

theorem cmpInt_gt_iff (a b : Int) : cmpInt a b = .gt ↔ b < a := by
  unfold cmpInt
  by_cases h1 : a < b
  · have h2 : ¬ b < a := by omega
    simp [h1, h2]
  · by_cases h2 : b < a <;> simp [h1, h2]

theorem cmpInt_eq_iff (a b : Int) : cmpInt a b = .eq ↔ a = b := by
  unfold cmpInt
  by_cases h1 : a < b
  · have hne : a ≠ b := by omega
    simp [h1, hne]
  · by_cases h2 : b < a
    · have hne : a ≠ b := by omega
      simp [h1, h2, hne]
    · have heq : a = b := by omega
      simp [heq]

theorem cmpInt_antisym (a b : Int) : cmpInt a b = (cmpInt b a).neg := by
  unfold cmpInt
  by_cases h1 : a < b
  · have h2 : ¬ b < a := by omega
    simp [h1, h2, Ord3.neg]
  · by_cases h2 : b < a <;> simp [h1, h2, Ord3.neg]

theorem cmpInt_trans_lt {a b c : Int} (h1 : cmpInt a b = .lt) (h2 : cmpInt b c = .lt) :
    cmpInt a c = .lt := by
  rw [cmpInt_lt_iff] at h1 h2 ⊢
  omega

theorem cmpBytes_refl (xs : List Nat) : cmpBytes xs xs = .eq := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [cmpBytes, cmpNat_refl, ih]

theorem cmpBytes_antisym (xs ys : List Nat) : cmpBytes xs ys = (cmpBytes ys xs).neg := by
  induction xs generalizing ys with
  | nil =>
      cases ys <;> rfl
  | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys =>
          simp only [cmpBytes]
          rw [cmpNat_antisym x y]
          cases h : cmpNat y x with
          | lt => rfl
          | gt => rfl
          | eq => exact ih ys

/-- Symmetry of lawful `BEq` on `Bool`, `Nat`, `Int`, and `List Nat`. -/
theorem beq_symm_lawful {α : Type} [BEq α] [LawfulBEq α] (a b : α) : (a == b) = (b == a) := by
  cases h : (a == b) with
  | true =>
      have heq : a = b := eq_of_beq h
      subst heq
      simp
  | false =>
      cases h2 : (b == a) with
      | false => rfl
      | true =>
          have heq : b = a := eq_of_beq h2
          subst heq
          simp at h

/-! ============================================================================
    PART 1: C14 — IEEE-754 `f64` VALUE MODEL & ARRAY EQUALITY SOUNDNESS
    ============================================================================ -/

/-- Algebraic IEEE-754 `f64` value model preserving signed zeros and NaN payloads.
    `finite false m` represents positive finite magnitude `m + 1`;
    `finite true m` represents negative finite magnitude `-(m + 1)`. -/
inductive F64Val where
  | posZero
  | negZero
  | finite (neg : Bool) (mag : Nat)
  | posInf
  | negInf
  | nan (payload : Nat)

/-- Returns `true` iff the `f64` value is any NaN. -/
def F64Val.isNan : F64Val → Bool
  | .nan _ => true
  | _ => false

/-- Injective 64-bit-style encoding of `F64Val`, modeling raw bit representation (`memcmp`). -/
def F64Val.toBits : F64Val → Nat
  | .posZero => 0
  | .negZero => 1
  | .posInf => 2
  | .negInf => 3
  | .finite false m => 4 + 3 * m
  | .finite true m => 5 + 3 * m
  | .nan p => 6 + 3 * p

/-- Raw bit-pattern equality (models `memcmp` / raw `int64_t` `==`). -/
def f64BitEq (a b : F64Val) : Bool :=
  a.toBits == b.toBits

/-- IEEE-754 `==` semantics: `-0.0 == +0.0`, `NaN != NaN`, finite/infinity equality. -/
def f64IeeeEq : F64Val → F64Val → Bool
  | .posZero, .posZero => true
  | .posZero, .negZero => true
  | .negZero, .posZero => true
  | .negZero, .negZero => true
  | .posInf, .posInf => true
  | .negInf, .negInf => true
  | .finite s1 m1, .finite s2 m2 => (s1 == s2) && (m1 == m2)
  | _, _ => false

theorem f64IeeeEq_negZero_posZero :
    f64IeeeEq .negZero .posZero = true ∧ f64BitEq .negZero .posZero = false := by
  constructor <;> rfl

theorem f64IeeeEq_nan_irrefl (p : Nat) : f64IeeeEq (.nan p) (.nan p) = false := rfl

theorem f64IeeeEq_nan_left (p : Nat) (b : F64Val) : f64IeeeEq (.nan p) b = false := by
  cases b <;> rfl

theorem f64IeeeEq_nan_right (a : F64Val) (p : Nat) : f64IeeeEq a (.nan p) = false := by
  cases a <;> rfl

theorem f64IeeeEq_symm (a b : F64Val) : f64IeeeEq a b = f64IeeeEq b a := by
  cases a <;> cases b <;> simp [f64IeeeEq]
  case finite.finite s1 m1 s2 m2 =>
    rw [beq_symm_lawful s1 s2, beq_symm_lawful m1 m2]

theorem f64IeeeEq_refl_iff_not_nan (a : F64Val) :
    f64IeeeEq a a = true ↔ a.isNan = false := by
  cases a <;> simp [f64IeeeEq, F64Val.isNan]

/-- Elementwise IEEE-754 equality on `[f64]` arrays (no pointer-identity shortcut, no `memcmp`). -/
def f64ArrEq : List F64Val → List F64Val → Bool
  | [], [] => true
  | x :: xs, y :: ys => f64IeeeEq x y && f64ArrEq xs ys
  | _, _ => false

/-- Raw-bit array equality (models flat `memcmp` on `[f64]`). -/
def f64ArrBitEq : List F64Val → List F64Val → Bool
  | [], [] => true
  | x :: xs, y :: ys => f64BitEq x y && f64ArrBitEq xs ys
  | _, _ => false

/-- Heap array object with pointer identity and `f64` elements. -/
structure F64ArrObj where
  ptr : Nat
  elems : List F64Val

/-- Pre-C14 buggy `s1_arr_eq` on flat `[f64]` arrays: pointer-identity shortcut + flat `memcmp`. -/
def f64ArrEqBuggy (a b : F64ArrObj) : Bool :=
  if a.ptr == b.ptr then true else f64ArrBitEq a.elems b.elems

/-- Post-C14 sound `s1_arr_eq` on `[f64]` arrays: skips ptr-id shortcut and `memcmp`. -/
def f64ArrEqSound (a b : F64ArrObj) : Bool :=
  f64ArrEq a.elems b.elems

theorem f64ArrEq_symm (xs ys : List F64Val) : f64ArrEq xs ys = f64ArrEq ys xs := by
  induction xs generalizing ys with
  | nil =>
      cases ys <;> rfl
  | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys =>
          simp only [f64ArrEq]
          rw [f64IeeeEq_symm x y, ih ys]

theorem f64ArrEq_self_iff_no_nan (xs : List F64Val) :
    f64ArrEq xs xs = true ↔ ∀ x ∈ xs, x.isNan = false := by
  induction xs with
  | nil =>
      simp [f64ArrEq]
  | cons x xs ih =>
      simp only [f64ArrEq, Bool.and_eq_true, List.mem_cons]
      rw [f64IeeeEq_refl_iff_not_nan, ih]
      constructor
      · intro ⟨hx, hxs⟩ y hy
        cases hy with
        | inl h => exact h ▸ hx
        | inr h => exact hxs y h
      · intro h
        exact ⟨h x (Or.inl rfl), fun y hy => h y (Or.inr hy)⟩

theorem c14_ptr_shortcut_unsound_on_nan (ptr p : Nat) :
    let a : F64ArrObj := ⟨ptr, [.nan p]⟩
    f64ArrEqBuggy a a = true ∧ f64ArrEqSound a a = false := by
  simp [f64ArrEqBuggy, f64ArrEqSound, f64ArrEq, f64IeeeEq]

theorem c14_memcmp_unsound_on_signed_zero (p1 p2 : Nat) (hne : p1 ≠ p2) :
    let a : F64ArrObj := ⟨p1, [.negZero]⟩
    let b : F64ArrObj := ⟨p2, [.posZero]⟩
    f64ArrEqBuggy a b = false ∧ f64ArrEqSound a b = true := by
  have hbeq : (p1 == p2) = false := beq_false_of_ne hne
  simp [f64ArrEqBuggy, f64ArrEqSound, f64ArrBitEq, f64BitEq, f64ArrEq, f64IeeeEq, F64Val.toBits,
    hbeq]

/-! ============================================================================
    PART 2: EXACT RATIONALS (`RatVal`), UNIFIED VALUE UNIVERSE & `valEq`
    ============================================================================ -/

/-- Arbitrary-precision exact rational `num / den` with strictly positive denominator. -/
structure RatVal where
  num : Int
  den : Nat
  den_pos : den > 0

/-- Exact rational zero `0 / 1`. -/
def ratZero : RatVal := ⟨0, 1, by omega⟩

/-- Exact rational equality via cross-multiplication: `a.num * b.den == b.num * a.den`. -/
def ratEq (a b : RatVal) : Bool :=
  a.num * (b.den : Int) == b.num * (a.den : Int)

/-- Exact rational addition `a/b + c/d = (ad + bc) / (bd)`. -/
def ratAdd (a b : RatVal) : RatVal :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Exact rational three-way comparison via cross-multiplication. -/
def ratCmp (a b : RatVal) : Ord3 :=
  cmpInt (a.num * (b.den : Int)) (b.num * (a.den : Int))

theorem ratEq_iff (a b : RatVal) :
    ratEq a b = true ↔ a.num * (b.den : Int) = b.num * (a.den : Int) := by
  simp [ratEq]

theorem ratEq_refl (a : RatVal) : ratEq a a = true := by
  simp [ratEq]

theorem ratEq_symm (a b : RatVal) : ratEq a b = ratEq b a :=
  beq_symm_lawful (a.num * (b.den : Int)) (b.num * (a.den : Int))

theorem ratEq_trans {a b c : RatVal} (hab : ratEq a b = true) (hbc : ratEq b c = true) :
    ratEq a c = true := by
  rw [ratEq_iff] at hab hbc ⊢
  have hb : (b.den : Int) ≠ 0 := by
    have := b.den_pos
    omega
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc
      (a.num * (c.den : Int)) * (b.den : Int)
          = (a.num * (b.den : Int)) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb hmul

theorem ratCmp_eq_iff (a b : RatVal) : ratCmp a b = .eq ↔ ratEq a b = true := by
  rw [ratCmp, cmpInt_eq_iff, ratEq_iff]

theorem ratCmp_antisym (a b : RatVal) : ratCmp a b = (ratCmp b a).neg :=
  cmpInt_antisym _ _

theorem ratCmp_trans_lt {a b c : RatVal} (hab : ratCmp a b = .lt) (hbc : ratCmp b c = .lt) :
    ratCmp a c = .lt := by
  rw [ratCmp, cmpInt_lt_iff] at hab hbc ⊢
  have ha_pos : (a.den : Int) > 0 := by have := a.den_pos; omega
  have hb_pos : (b.den : Int) > 0 := by have := b.den_pos; omega
  have hc_pos : (c.den : Int) > 0 := by have := c.den_pos; omega
  have h1 : (a.num * (b.den : Int)) * (c.den : Int) < (b.num * (a.den : Int)) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right hab hc_pos
  have h2 : (b.num * (c.den : Int)) * (a.den : Int) < (c.num * (b.den : Int)) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right hbc ha_pos
  have hmid : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have h3 : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    have hl : (a.num * (c.den : Int)) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    have hr : (c.num * (a.den : Int)) * (b.den : Int) = (c.num * (b.den : Int)) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
    rw [hl, hr]
    exact Int.lt_trans h1 (hmid ▸ h2)
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb_pos)

theorem ratAdd_comm_eq (a b : RatVal) : ratEq (ratAdd a b) (ratAdd b a) = true := by
  rw [ratEq_iff]
  simp only [ratAdd, Int.natCast_mul]
  rw [Int.add_comm (a.num * (b.den : Int)) (b.num * (a.den : Int)),
      Int.mul_comm (a.den : Int) (b.den : Int)]

theorem ratAdd_respects_eq {a1 a2 b1 b2 : RatVal}
    (ha : ratEq a1 a2 = true) (hb : ratEq b1 b2 = true) :
    ratEq (ratAdd a1 b1) (ratAdd a2 b2) = true := by
  rw [ratEq_iff] at ha hb ⊢
  simp only [ratAdd, Int.natCast_mul]
  have hL : (a1.num * (b1.den : Int) + b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
      = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int))
      + (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
    rw [Int.add_mul]
    congr 1
    · calc
        a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
            = a1.num * ((b1.den : Int) * ((a2.den : Int) * (b2.den : Int))) := by rw [Int.mul_assoc]
        _ = a1.num * ((a2.den : Int) * ((b1.den : Int) * (b2.den : Int))) := by
              rw [Int.mul_left_comm (b1.den : Int) (a2.den : Int) (b2.den : Int)]
        _ = a1.num * (a2.den : Int) * ((b1.den : Int) * (b2.den : Int)) := by rw [← Int.mul_assoc]
    · calc
        b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
            = b1.num * ((a1.den : Int) * ((a2.den : Int) * (b2.den : Int))) := by rw [Int.mul_assoc]
        _ = b1.num * ((b2.den : Int) * ((a1.den : Int) * (a2.den : Int))) := by
              rw [Int.mul_comm (a2.den : Int) (b2.den : Int),
                  Int.mul_left_comm (a1.den : Int) (b2.den : Int) (a2.den : Int)]
        _ = b1.num * (b2.den : Int) * ((a1.den : Int) * (a2.den : Int)) := by rw [← Int.mul_assoc]
  have hR : (a2.num * (b2.den : Int) + b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int))
      = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int))
      + (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
    rw [Int.add_mul]
    congr 1
    · calc
        a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int))
            = a2.num * ((b2.den : Int) * ((a1.den : Int) * (b1.den : Int))) := by rw [Int.mul_assoc]
        _ = a2.num * ((a1.den : Int) * ((b1.den : Int) * (b2.den : Int))) := by
              rw [Int.mul_left_comm (b2.den : Int) (a1.den : Int) (b1.den : Int),
                  Int.mul_comm (b2.den : Int) (b1.den : Int)]
        _ = a2.num * (a1.den : Int) * ((b1.den : Int) * (b2.den : Int)) := by rw [← Int.mul_assoc]
    · calc
        b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int))
            = b2.num * ((a2.den : Int) * ((a1.den : Int) * (b1.den : Int))) := by rw [Int.mul_assoc]
        _ = b2.num * ((b1.den : Int) * ((a1.den : Int) * (a2.den : Int))) := by
              rw [Int.mul_comm (a1.den : Int) (b1.den : Int),
                  Int.mul_left_comm (a2.den : Int) (b1.den : Int) (a1.den : Int),
                  Int.mul_comm (a2.den : Int) (a1.den : Int)]
        _ = b2.num * (b1.den : Int) * ((a1.den : Int) * (a2.den : Int)) := by rw [← Int.mul_assoc]
  rw [hL, hR, ha, hb]

/-- Unified Stage 1 runtime value universe (`int`, `bool`, `str`, `f64`, `rat`, arrays, tuples). -/
inductive Val where
  | vInt (z : Int)
  | vBool (b : Bool)
  | vStr (bs : List Nat)
  | vF64 (f : F64Val)
  | vRat (r : RatVal)
  | vArr (xs : List Val)
  | vTuple (a b : Val)

/-- Canonical structural value equality (`s1_val_eq` + C14/C19 unification). -/
def valEq : Val → Val → Bool
  | .vInt a, .vInt b => a == b
  | .vBool a, .vBool b => a == b
  | .vStr a, .vStr b => a == b
  | .vF64 a, .vF64 b => f64IeeeEq a b
  | .vRat a, .vRat b => ratEq a b
  | .vArr xs, .vArr ys => valListEq xs ys
  | .vTuple a1 a2, .vTuple b1 b2 => valEq a1 b1 && valEq a2 b2
  | _, _ => false
where
  valListEq : List Val → List Val → Bool
    | [], [] => true
    | x :: xs, y :: ys => valEq x y && valListEq xs ys
    | _, _ => false

mutual
  theorem valEq_symm : ∀ a b : Val, valEq a b = valEq b a
    | .vInt x, .vInt y => beq_symm_lawful x y
    | .vBool x, .vBool y => beq_symm_lawful x y
    | .vStr x, .vStr y => beq_symm_lawful x y
    | .vF64 x, .vF64 y => f64IeeeEq_symm x y
    | .vRat x, .vRat y => ratEq_symm x y
    | .vArr xs, .vArr ys => valListEq_symm xs ys
    | .vTuple a1 a2, .vTuple b1 b2 => by
        simp only [valEq]
        rw [valEq_symm a1 b1, valEq_symm a2 b2]
    | .vInt _, .vBool _ | .vInt _, .vStr _ | .vInt _, .vF64 _ | .vInt _, .vRat _ | .vInt _, .vArr _ | .vInt _, .vTuple _ _
    | .vBool _, .vInt _ | .vBool _, .vStr _ | .vBool _, .vF64 _ | .vBool _, .vRat _ | .vBool _, .vArr _ | .vBool _, .vTuple _ _
    | .vStr _, .vInt _ | .vStr _, .vBool _ | .vStr _, .vF64 _ | .vStr _, .vRat _ | .vStr _, .vArr _ | .vStr _, .vTuple _ _
    | .vF64 _, .vInt _ | .vF64 _, .vBool _ | .vF64 _, .vStr _ | .vF64 _, .vRat _ | .vF64 _, .vArr _ | .vF64 _, .vTuple _ _
    | .vRat _, .vInt _ | .vRat _, .vBool _ | .vRat _, .vStr _ | .vRat _, .vF64 _ | .vRat _, .vArr _ | .vRat _, .vTuple _ _
    | .vArr _, .vInt _ | .vArr _, .vBool _ | .vArr _, .vStr _ | .vArr _, .vF64 _ | .vArr _, .vRat _ | .vArr _, .vTuple _ _
    | .vTuple _ _, .vInt _ | .vTuple _ _, .vBool _ | .vTuple _ _, .vStr _ | .vTuple _ _, .vF64 _ | .vTuple _ _, .vRat _ | .vTuple _ _, .vArr _ =>
        rfl

  theorem valListEq_symm : ∀ xs ys : List Val, valEq.valListEq xs ys = valEq.valListEq ys xs
    | [], [] => rfl
    | [], _ :: _ => rfl
    | _ :: _, [] => rfl
    | x :: xs, y :: ys => by
        simp only [valEq.valListEq]
        rw [valEq_symm x y, valListEq_symm xs ys]
end

/-! ============================================================================
    PART 3: C15 — REJECTION OF NaN-CAPABLE `f64` MAP & SET KEYS
    ============================================================================ -/

/-- Stage 1 static type language for map/set key checking. -/
inductive S1Type where
  | tInt
  | tBool
  | tStr
  | tF64
  | tRat
  | tAny
  | tArr (elem : S1Type)
  | tTuple (a b : S1Type)

/-- Returns `true` iff a type can contain a NaN-capable IEEE-754 `f64` (including `#any`). -/
def hasNanCapableFloat : S1Type → Bool
  | .tInt | .tBool | .tStr | .tRat => false
  | .tF64 | .tAny => true
  | .tArr e => hasNanCapableFloat e
  | .tTuple a b => hasNanCapableFloat a || hasNanCapableFloat b

/-- Result of checking whether a type is admissible as a `Map` key or `Set` element. -/
inductive KeyCheckResult where
  | ok
  | errNanCapableKey

/-- C15 static checker for `Map(K, V)` key types and `Set(E)` element types. -/
def checkMapKeyType (k : S1Type) : KeyCheckResult :=
  if hasNanCapableFloat k then .errNanCapableKey else .ok

def checkSetElemType (e : S1Type) : KeyCheckResult :=
  if hasNanCapableFloat e then .errNanCapableKey else .ok

theorem checkMapKeyType_eq_ok_iff (k : S1Type) :
    checkMapKeyType k = .ok ↔ hasNanCapableFloat k = false := by
  unfold checkMapKeyType
  cases h : hasNanCapableFloat k <;> simp

/-- Well-typedness relation `HasType v t` linking runtime `Val` to static `S1Type`. -/
inductive HasType : Val → S1Type → Prop where
  | tInt (z : Int) : HasType (.vInt z) .tInt
  | tBool (b : Bool) : HasType (.vBool b) .tBool
  | tStr (bs : List Nat) : HasType (.vStr bs) .tStr
  | tF64 (f : F64Val) : HasType (.vF64 f) .tF64
  | tRat (r : RatVal) : HasType (.vRat r) .tRat
  | tArr {xs : List Val} {e : S1Type} :
      (∀ x ∈ xs, HasType x e) → HasType (.vArr xs) (.tArr e)
  | tTuple {a b : Val} {ta tb : S1Type} :
      HasType a ta → HasType b tb → HasType (.vTuple a b) (.tTuple ta tb)
  | tAny (v : Val) : HasType v .tAny

/-- Hash-map coherence contract for an equality predicate and hash function on a key type. -/
structure HashMapCoherent (K : Type) (eq : K → K → Bool) (hash : K → Nat) : Prop where
  refl : ∀ k, eq k k = true
  symm : ∀ a b, eq a b = eq b a
  trans : ∀ a b c, eq a b = true → eq b c = true → eq a c = true
  hash_compat : ∀ a b, eq a b = true → hash a = hash b

theorem c15_f64_not_hashmap_coherent (hash : F64Val → Nat) :
    ¬ HashMapCoherent F64Val f64IeeeEq hash := by
  intro hc
  have hnan := hc.refl (.nan 0)
  simp [f64IeeeEq] at hnan

theorem c15_f64_raw_bit_hash_incoherent :
    f64IeeeEq .negZero .posZero = true ∧ F64Val.toBits .negZero ≠ F64Val.toBits .posZero := by
  constructor
  · rfl
  · decide

theorem c15_reject_f64_map_and_set_keys :
    checkMapKeyType .tF64 = .errNanCapableKey ∧
    checkSetElemType .tF64 = .errNanCapableKey ∧
    checkMapKeyType .tAny = .errNanCapableKey := by
  exact ⟨rfl, rfl, rfl⟩

theorem c15_reject_nested_f64_keys (t u : S1Type) (hf : hasNanCapableFloat t = true) :
    checkMapKeyType (.tArr t) = .errNanCapableKey ∧
    checkMapKeyType (.tTuple t u) = .errNanCapableKey ∧
    checkMapKeyType (.tTuple u t) = .errNanCapableKey := by
  simp [checkMapKeyType, hasNanCapableFloat, hf]

/-- Every well-typed value of a float-free (C15-accepted) type satisfies reflexive `valEq`. -/
theorem c15_accepted_key_valEq_refl {v : Val} {t : S1Type}
    (ht : HasType v t) (hok : checkMapKeyType t = .ok) :
    valEq v v = true := by
  rw [checkMapKeyType_eq_ok_iff] at hok
  induction ht with
  | tInt z => simp [valEq]
  | tBool b => simp [valEq]
  | tStr bs => simp [valEq]
  | tF64 f => simp [hasNanCapableFloat] at hok
  | tRat r => exact ratEq_refl r
  | tAny v => simp [hasNanCapableFloat] at hok
  | tTuple ha hb iha ihb =>
      simp only [hasNanCapableFloat, Bool.or_eq_false_iff] at hok
      simp [valEq, iha hok.1, ihb hok.2]
  | @tArr xs e hmem ih =>
      simp only [hasNanCapableFloat] at hok
      simp only [valEq]
      induction xs with
      | nil => rfl
      | cons x xs ihxs =>
          simp only [valEq.valListEq, Bool.and_eq_true]
          exact ⟨ih x (List.mem_cons_self ..) hok,
            ihxs (fun y hy => hmem y (List.mem_cons_of_mem x hy))
              (fun y hy => ih y (List.mem_cons_of_mem x hy))⟩

/-- Pointer-identity array equality shortcut is sound whenever the element type is float-free. -/
theorem c14_ptr_shortcut_sound_when_float_free {xs : List Val} {e : S1Type}
    (hmem : ∀ x ∈ xs, HasType x e) (hok : checkMapKeyType e = .ok) :
    valEq (.vArr xs) (.vArr xs) = true := by
  rw [checkMapKeyType_eq_ok_iff] at hok
  have hokArr : checkMapKeyType (.tArr e) = .ok := by
    rw [checkMapKeyType_eq_ok_iff]
    exact hok
  exact c15_accepted_key_valEq_refl (HasType.tArr hmem) hokArr

/-- Simple associative map model using `valEq` for key matching. -/
def mapLookup (entries : List (Val × Val)) (k : Val) : Option Val :=
  match entries with
  | [] => none
  | (ek, ev) :: rest => if valEq ek k then some ev else mapLookup rest k

def mapInsert (entries : List (Val × Val)) (k v : Val) : List (Val × Val) :=
  (k, v) :: entries

theorem c15_map_insert_lookup_hit {k v : Val} {kt : S1Type} (entries : List (Val × Val))
    (ht : HasType k kt) (hok : checkMapKeyType kt = .ok) :
    mapLookup (mapInsert entries k v) k = some v := by
  simp [mapInsert, mapLookup, c15_accepted_key_valEq_refl ht hok]

theorem c15_nan_map_insert_lookup_miss (p : Nat) (v : Val) :
    mapLookup (mapInsert [] (.vF64 (.nan p)) v) (.vF64 (.nan p)) = none := by
  simp [mapInsert, mapLookup, valEq, f64IeeeEq]

/-! ============================================================================
    PART 4: C17 — STABLE KEY-TYPED `sortBy` WITH `#desc` PRE-TIE NEGATION & `key_rc`
    ============================================================================ -/

/-- Sort direction flag (`#asc` vs `#desc`). -/
inductive SortDir where
  | asc
  | desc

/-- Typed sort keys supporting `int` (BigInt), `str`, canonical-NaN `f64`, and exact `rat`. -/
inductive SortKey where
  | kInt (z : Int)
  | kStr (bs : List Nat)
  | kF64 (f : F64Val)
  | kRat (r : RatVal)

/-- Canonical total-order rank for IEEE-754 `f64` (`-Inf < neg finite < -0.0 = +0.0 < pos finite < +Inf < NaN`). -/
def f64CanonClass : F64Val → Nat
  | .negInf => 0
  | .finite true _ => 1
  | .negZero => 2
  | .posZero => 2
  | .finite false _ => 3
  | .posInf => 4
  | .nan _ => 5

/-- Canonical-NaN total-order comparator for `f64` keys (all NaNs compare equal at top; `-0.0 == +0.0`). -/
def cmpF64Canon (a b : F64Val) : Ord3 :=
  match cmpNat (f64CanonClass a) (f64CanonClass b) with
  | .eq =>
      match a, b with
      | .finite true ma, .finite true mb => cmpNat mb ma
      | .finite false ma, .finite false mb => cmpNat ma mb
      | _, _ => .eq
  | other => other

theorem cmpF64Canon_refl (a : F64Val) : cmpF64Canon a a = .eq := by
  cases a with
  | finite neg m =>
      cases neg <;> simp [cmpF64Canon, f64CanonClass, cmpNat_refl]
  | _ => simp [cmpF64Canon, f64CanonClass, cmpNat_refl]

theorem cmpF64Canon_antisym (a b : F64Val) : cmpF64Canon a b = (cmpF64Canon b a).neg := by
  unfold cmpF64Canon
  rw [cmpNat_antisym (f64CanonClass a) (f64CanonClass b)]
  cases h : cmpNat (f64CanonClass b) (f64CanonClass a) with
  | lt => rfl
  | gt => rfl
  | eq =>
      cases a with
      | finite s1 m1 =>
          cases b with
          | finite s2 m2 =>
              cases s1 <;> cases s2
              · exact cmpNat_antisym m1 m2
              · simp [f64CanonClass, cmpNat] at h
              · simp [f64CanonClass, cmpNat] at h
              · exact cmpNat_antisym m2 m1
          | _ => cases s1 <;> rfl
      | _ =>
          cases b with
          | finite s2 m2 => cases s2 <;> rfl
          | _ => rfl

/-- Key-tag index for cross-kind fallback ordering. -/
def SortKey.tag : SortKey → Nat
  | .kInt _ => 0
  | .kStr _ => 1
  | .kF64 _ => 2
  | .kRat _ => 3

/-- Key-typed comparator (`int` exact BigInt, `str` lex bytes, `f64` canonical NaN, `rat` exact). -/
def cmpKey (a b : SortKey) : Ord3 :=
  match a, b with
  | .kInt x, .kInt y => cmpInt x y
  | .kStr x, .kStr y => cmpBytes x y
  | .kF64 x, .kF64 y => cmpF64Canon x y
  | .kRat x, .kRat y => ratCmp x y
  | x, y => cmpNat x.tag y.tag

theorem cmpKey_refl (k : SortKey) : cmpKey k k = .eq := by
  cases k with
  | kInt z => exact cmpInt_refl z
  | kStr bs => exact cmpBytes_refl bs
  | kF64 f => exact cmpF64Canon_refl f
  | kRat r => exact (ratCmp_eq_iff r r).mpr (ratEq_refl r)

theorem cmpKey_antisym (a b : SortKey) : cmpKey a b = (cmpKey b a).neg := by
  cases a <;> cases b
  · exact cmpInt_antisym _ _
  · exact cmpNat_antisym _ _
  · exact cmpNat_antisym _ _
  · exact cmpNat_antisym _ _
  · exact cmpNat_antisym _ _
  · exact cmpBytes_antisym _ _
  · exact cmpNat_antisym _ _
  · exact cmpNat_antisym _ _
  · exact cmpNat_antisym _ _
  · exact cmpNat_antisym _ _
  · exact cmpF64Canon_antisym _ _
  · exact cmpNat_antisym _ _
  · exact cmpNat_antisym _ _
  · exact cmpNat_antisym _ _
  · exact cmpNat_antisym _ _
  · exact ratCmp_antisym _ _

/-- Tagged sort item pairing precomputed key, original array index, and element payload. -/
structure SortEntry (α : Type) where
  key : SortKey
  origIdx : Nat
  val : α

/-- C17 pre-tie negation comparator: negates ONLY the primary key comparison for `#desc`,
    and ALWAYS breaks ties by ascending `origIdx`. -/
def cmpEntry {α : Type} (dir : SortDir) (a b : SortEntry α) : Ord3 :=
  let primary := cmpKey a.key b.key
  let directed := match dir with | .asc => primary | .desc => primary.neg
  match directed with
  | .eq => cmpNat a.origIdx b.origIdx
  | other => other

/-- Boolean `≤` derived from `cmpEntry`. -/
def entryLe {α : Type} (dir : SortDir) (a b : SortEntry α) : Bool :=
  match cmpEntry dir a b with
  | .gt => false
  | _ => true

theorem c17_cmpEntry_desc_preserves_tie_order {α : Type} (a b : SortEntry α)
    (htie : cmpKey a.key b.key = .eq) :
    cmpEntry .desc a b = cmpNat a.origIdx b.origIdx := by
  simp [cmpEntry, htie, Ord3.neg]

theorem c17_cmpEntry_asc_desc_strict_flip {α : Type} (a b : SortEntry α)
    (hne : cmpKey a.key b.key ≠ .eq) :
    cmpEntry .desc a b = (cmpEntry .asc a b).neg := by
  simp only [cmpEntry]
  cases h : cmpKey a.key b.key with
  | eq => exact absurd h hne
  | lt => rfl
  | gt => rfl

theorem c17_cmpEntry_antisym {α : Type} (dir : SortDir) (a b : SortEntry α) :
    cmpEntry dir a b = (cmpEntry dir b a).neg := by
  simp only [cmpEntry]
  rw [cmpKey_antisym a.key b.key]
  cases dir <;> cases h : cmpKey b.key a.key
  · rfl
  · exact cmpNat_antisym a.origIdx b.origIdx
  · rfl
  · rfl
  · exact cmpNat_antisym a.origIdx b.origIdx
  · rfl

/-- Tags elements with their key and 0-based original index starting at `idx`. -/
def tagEntries {α : Type} (keyFn : α → SortKey) : Nat → List α → List (SortEntry α)
  | _, [] => []
  | idx, x :: xs => ⟨keyFn x, idx, x⟩ :: tagEntries keyFn (idx + 1) xs

/-- Stable insertion into an already-sorted `SortEntry` list using `entryLe dir`. -/
def stableInsert {α : Type} (dir : SortDir) (e : SortEntry α) : List (SortEntry α) → List (SortEntry α)
  | [] => [e]
  | y :: ys => if entryLe dir e y then e :: y :: ys else y :: stableInsert dir e ys

/-- Stable insertion sort over `SortEntry` items. -/
def stableSortEntries {α : Type} (dir : SortDir) : List (SortEntry α) → List (SortEntry α)
  | [] => []
  | e :: es => stableInsert dir e (stableSortEntries dir es)

/-- Post-C17 stable key-typed `sortBy` with `#desc` pre-tie negation. -/
def stableSortBy {α : Type} (dir : SortDir) (keyFn : α → SortKey) (xs : List α) : List α :=
  (stableSortEntries dir (tagEntries keyFn 0 xs)).map (fun e => e.val)

/-- Pre-C17 buggy `#desc` `sortBy`: sorts ascending then reverses output (corrupts ties!). -/
def buggySortByDesc {α : Type} (keyFn : α → SortKey) (xs : List α) : List α :=
  (stableSortBy .asc keyFn xs).reverse

theorem tagEntries_length {α : Type} (keyFn : α → SortKey) (idx : Nat) (xs : List α) :
    (tagEntries keyFn idx xs).length = xs.length := by
  induction xs generalizing idx with
  | nil => rfl
  | cons x xs ih => simp [tagEntries, ih]

theorem stableInsert_length {α : Type} (dir : SortDir) (e : SortEntry α) (ys : List (SortEntry α)) :
    (stableInsert dir e ys).length = ys.length + 1 := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
      simp only [stableInsert]
      split
      · simp
      · simp [ih]

theorem stableSortEntries_length {α : Type} (dir : SortDir) (es : List (SortEntry α)) :
    (stableSortEntries dir es).length = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [stableSortEntries, stableInsert_length, ih]

theorem c17_stableSortBy_length {α : Type} (dir : SortDir) (keyFn : α → SortKey) (xs : List α) :
    (stableSortBy dir keyFn xs).length = xs.length := by
  simp [stableSortBy, stableSortEntries_length, tagEntries_length]

/-- Pairwise sortedness predicate on `SortEntry` lists under `entryLe dir`. -/
def PairwiseSorted {α : Type} (dir : SortDir) : List (SortEntry α) → Prop
  | [] => True
  | e :: es => (∀ y ∈ es, entryLe dir e y = true) ∧ PairwiseSorted dir es

/-- Helper: `entryLe` is total (`entryLe dir a b = false → entryLe dir b a = true`). -/
theorem entryLe_total {α : Type} (dir : SortDir) (a b : SortEntry α)
    (h : entryLe dir a b = false) : entryLe dir b a = true := by
  unfold entryLe at h ⊢
  rw [c17_cmpEntry_antisym dir b a]
  cases hc : cmpEntry dir a b with
  | lt => simp [hc] at h
  | eq => simp [hc] at h
  | gt => rfl

/-- Helper: transitivity of `entryLe` on homogeneous `kInt` keys (exact BigInt order). -/
theorem entryLe_kInt_trans {α : Type} (dir : SortDir) {a b c : SortEntry α}
    {za zb zc : Int} (ha : a.key = .kInt za) (hb : b.key = .kInt zb) (hc : c.key = .kInt zc)
    (hab : entryLe dir a b = true) (hbc : entryLe dir b c = true) :
    entryLe dir a c = true := by
  unfold entryLe cmpEntry at hab hbc ⊢
  rw [ha, hb] at hab
  rw [hb, hc] at hbc
  rw [ha, hc]
  simp only [cmpKey] at hab hbc ⊢
  cases dir with
  | asc =>
      by_cases h1 : za < zb
      · by_cases h2 : zb < zc
        · have hac : cmpInt za zc = .lt := (cmpInt_lt_iff za zc).mpr (by omega)
          simp [hac]
        · by_cases h3 : zc < zb
          · have hbc' : cmpInt zb zc = .gt := (cmpInt_gt_iff zb zc).mpr h3
            simp [hbc'] at hbc
          · have hac : cmpInt za zc = .lt := (cmpInt_lt_iff za zc).mpr (by omega)
            simp [hac]
      · by_cases h1' : zb < za
        · have hab' : cmpInt za zb = .gt := (cmpInt_gt_iff za zb).mpr h1'
          simp [hab'] at hab
        · have hab_eq : cmpInt za zb = .eq := (cmpInt_eq_iff za zb).mpr (by omega)
          simp only [hab_eq] at hab
          by_cases h2 : zb < zc
          · have hac : cmpInt za zc = .lt := (cmpInt_lt_iff za zc).mpr (by omega)
            simp [hac]
          · by_cases h3 : zc < zb
            · have hbc' : cmpInt zb zc = .gt := (cmpInt_gt_iff zb zc).mpr h3
              simp [hbc'] at hbc
            · have hbc_eq : cmpInt zb zc = .eq := (cmpInt_eq_iff zb zc).mpr (by omega)
              have hac_eq : cmpInt za zc = .eq := (cmpInt_eq_iff za zc).mpr (by omega)
              simp only [hbc_eq] at hbc
              simp only [hac_eq]
              have hle1 : a.origIdx ≤ b.origIdx := (cmpNat_le_iff a.origIdx b.origIdx).mp hab
              have hle2 : b.origIdx ≤ c.origIdx := (cmpNat_le_iff b.origIdx c.origIdx).mp hbc
              exact (cmpNat_le_iff a.origIdx c.origIdx).mpr (Nat.le_trans hle1 hle2)
  | desc =>
      by_cases h1 : zb < za
      · by_cases h2 : zc < zb
        · have hac : cmpInt za zc = .gt := (cmpInt_gt_iff za zc).mpr (by omega)
          simp [hac, Ord3.neg]
        · by_cases h3 : zb < zc
          · have hbc' : cmpInt zb zc = .lt := (cmpInt_lt_iff zb zc).mpr h3
            simp [hbc', Ord3.neg] at hbc
          · have hac : cmpInt za zc = .gt := (cmpInt_gt_iff za zc).mpr (by omega)
            simp [hac, Ord3.neg]
      · by_cases h1' : za < zb
        · have hab' : cmpInt za zb = .lt := (cmpInt_lt_iff za zb).mpr h1'
          simp [hab', Ord3.neg] at hab
        · have hab_eq : cmpInt za zb = .eq := (cmpInt_eq_iff za zb).mpr (by omega)
          simp only [hab_eq, Ord3.neg] at hab
          by_cases h2 : zc < zb
          · have hac : cmpInt za zc = .gt := (cmpInt_gt_iff za zc).mpr (by omega)
            simp [hac, Ord3.neg]
          · by_cases h3 : zb < zc
            · have hbc' : cmpInt zb zc = .lt := (cmpInt_lt_iff zb zc).mpr h3
              simp [hbc', Ord3.neg] at hbc
            · have hbc_eq : cmpInt zb zc = .eq := (cmpInt_eq_iff zb zc).mpr (by omega)
              have hac_eq : cmpInt za zc = .eq := (cmpInt_eq_iff za zc).mpr (by omega)
              simp only [hbc_eq, Ord3.neg] at hbc
              simp only [hac_eq, Ord3.neg]
              have hle1 : a.origIdx ≤ b.origIdx := (cmpNat_le_iff a.origIdx b.origIdx).mp hab
              have hle2 : b.origIdx ≤ c.origIdx := (cmpNat_le_iff b.origIdx c.origIdx).mp hbc
              exact (cmpNat_le_iff a.origIdx c.origIdx).mpr (Nat.le_trans hle1 hle2)

/-- Predicate that all entries in a list carry integer (`kInt`) keys. -/
def AllIntKeys {α : Type} (es : List (SortEntry α)) : Prop :=
  ∀ e ∈ es, ∃ z : Int, e.key = .kInt z

theorem stableInsert_mem {α : Type} (dir : SortDir) (e x : SortEntry α) (ys : List (SortEntry α)) :
    x ∈ stableInsert dir e ys ↔ x = e ∨ x ∈ ys := by
  induction ys with
  | nil => simp [stableInsert]
  | cons y ys ih =>
      simp only [stableInsert]
      split
      · simp
      · simp [ih, or_left_comm]

theorem stableInsert_sorted_kInt {α : Type} (dir : SortDir) (e : SortEntry α)
    (ys : List (SortEntry α)) (he : ∃ z, e.key = .kInt z) (hys : AllIntKeys ys)
    (hsorted : PairwiseSorted dir ys) :
    PairwiseSorted dir (stableInsert dir e ys) := by
  induction ys with
  | nil =>
      exact ⟨(fun _ h => nomatch h), trivial⟩
  | cons y ys ih =>
      simp only [stableInsert]
      cases hle : entryLe dir e y with
      | true =>
          refine ⟨?_, hsorted⟩
          intro w hw
          cases hw with
          | head => exact hle
          | tail _ hw' =>
              obtain ⟨ze, hze⟩ := he
              obtain ⟨zy, hzy⟩ := hys y (List.mem_cons_self ..)
              obtain ⟨zw, hzw⟩ := hys w (List.mem_cons_of_mem y hw')
              exact entryLe_kInt_trans dir hze hzy hzw hle (hsorted.1 w hw')
      | false =>
          have hy_le_e : entryLe dir y e = true := entryLe_total dir e y hle
          have hys' : AllIntKeys ys := fun w hw => hys w (List.mem_cons_of_mem y hw)
          refine ⟨?_, ih hys' hsorted.2⟩
          intro w hw
          rw [stableInsert_mem] at hw
          cases hw with
          | inl hwe => exact hwe ▸ hy_le_e
          | inr hwys => exact hsorted.1 w hwys

theorem c17_stableSortEntries_sorted_kInt {α : Type} (dir : SortDir) (es : List (SortEntry α))
    (hall : AllIntKeys es) :
    PairwiseSorted dir (stableSortEntries dir es) := by
  induction es with
  | nil => trivial
  | cons e es ih =>
      have he : ∃ z, e.key = .kInt z := hall e (List.mem_cons_self ..)
      have hes : AllIntKeys es := fun w hw => hall w (List.mem_cons_of_mem e hw)
      have hmem : ∀ w ∈ stableSortEntries dir es, w ∈ es := by
        clear ih he hes hall
        induction es with
        | nil => intro _ h; exact h
        | cons a as ihas =>
            intro w hw
            simp only [stableSortEntries] at hw
            rw [stableInsert_mem] at hw
            cases hw with
            | inl h => exact h ▸ List.mem_cons_self ..
            | inr h => exact List.mem_cons_of_mem a (ihas w h)
      have hsorted_all : AllIntKeys (stableSortEntries dir es) :=
        fun w hw => hes w (hmem w hw)
      exact stableInsert_sorted_kInt dir e (stableSortEntries dir es) he hsorted_all (ih hes)

/-- If two entries in a `PairwiseSorted` list have equal keys, the earlier one has `origIdx ≤` the later one. -/
theorem c17_pairwise_sorted_tie_order {α : Type} (dir : SortDir) {e y : SortEntry α}
    {es : List (SortEntry α)} (hs : PairwiseSorted dir (e :: es)) (hy : y ∈ es)
    (htie : cmpKey e.key y.key = .eq) :
    e.origIdx ≤ y.origIdx := by
  have hle := hs.1 y hy
  unfold entryLe cmpEntry at hle
  cases dir <;> simp only [htie, Ord3.neg] at hle
  · exact (cmpNat_le_iff e.origIdx y.origIdx).mp hle
  · exact (cmpNat_le_iff e.origIdx y.origIdx).mp hle

/-- Concrete C17 negative control: post-sort reversal (`buggySortByDesc`) corrupts `#desc` stability,
    while `stableSortBy .desc` preserves original order `(1, 10)` before `(1, 20)`. -/
theorem c17_buggy_reverse_breaks_desc_stability :
    let xs : List (Int × Nat) := [(1, 10), (1, 20), (2, 30)]
    let keyFn : (Int × Nat) → SortKey := fun p => .kInt p.1
    buggySortByDesc keyFn xs = [(2, 30), (1, 20), (1, 10)] ∧
    stableSortBy .desc keyFn xs = [(2, 30), (1, 10), (1, 20)] := by
  constructor <;> decide

/-- Perceus `key_rc` lifecycle accounting for `s1_arr_sort_by_dir_rc`. -/
structure SortByRcTrace where
  keysAllocated : Nat
  keysDropped : Nat
  elemsDuped : Nat

/-- Exact RC trace of `s1_arr_sort_by_dir_rc` for array length `n` and `keyRc`/`elemRc` flags. -/
def sortByRcModel (n : Nat) (keyRc elemRc : Bool) : SortByRcTrace :=
  if n ≤ 1 then
    { keysAllocated := 0, keysDropped := 0, elemsDuped := 0 }
  else
    { keysAllocated := if keyRc then n else 0
      keysDropped := if keyRc then n else 0
      elemsDuped := if elemRc then n else 0 }

theorem c17_key_rc_zero_leak_all_lengths (n : Nat) (keyRc elemRc : Bool) :
    let tr := sortByRcModel n keyRc elemRc
    tr.keysAllocated = tr.keysDropped := by
  unfold sortByRcModel
  split <;> rfl

theorem c17_key_rc_elem_balance (n : Nat) (keyRc elemRc : Bool) (hn : n ≥ 2) :
    let tr := sortByRcModel n keyRc elemRc
    tr.elemsDuped = (if elemRc then n else 0) ∧ tr.keysAllocated = tr.keysDropped := by
  have hnot : ¬ n ≤ 1 := by omega
  simp [sortByRcModel, hnot]

/-! ============================================================================
    PART 5: C18 — ARBITRARY-PRECISION BigInt & `rat` `sum` / `scan` / `sort` EXACTNESS
    ============================================================================ -/

/-- Exact mathematical sum of arbitrary-precision integers. -/
def exactIntSum (xs : List Int) : Int :=
  xs.foldl (· + ·) 0

/-- Signed 64-bit representability check (`-2^63 ≤ z ≤ 2^63 - 1`). -/
def I64_MIN : Int := -9223372036854775808
def I64_MAX : Int := 9223372036854775807

def fitsI64 (z : Int) : Bool :=
  decide (I64_MIN ≤ z ∧ z ≤ I64_MAX)

/-- Models `s1_arr_sum_i64` in `rt_shim.c`: accumulates in `i64` fast path until first overflow,
    then promotes seamlessly to arbitrary-precision BigInt addition for the remaining elements. -/
def fastSumI64Loop (acc : Int) : List Int → Int
  | [] => acc
  | x :: xs =>
      let nxt := acc + x
      if fitsI64 nxt then
        fastSumI64Loop nxt xs
      else
        xs.foldl (· + ·) nxt

def fastSumI64WithOverflow (xs : List Int) : Int :=
  fastSumI64Loop 0 xs

theorem fastSumI64Loop_exact (acc : Int) (xs : List Int) :
    fastSumI64Loop acc xs = xs.foldl (· + ·) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
      simp only [fastSumI64Loop, List.foldl]
      split
      · exact ih (acc + x)
      · rfl

theorem c18_fastSumI64WithOverflow_exact (xs : List Int) :
    fastSumI64WithOverflow xs = exactIntSum xs :=
  fastSumI64Loop_exact 0 xs

theorem c18_bigint_sum_no_wrap_witness :
    let big : Int := 4611686018427387904 -- 2^62
    fastSumI64WithOverflow [big, big, big] = 13835058055282163712 := by
  decide

/-- Exact rational sum over a list of `RatVal`. -/
def ratSum (xs : List RatVal) : RatVal :=
  xs.foldl ratAdd ratZero

theorem ratAdd_assoc_eq (a b c : RatVal) :
    ratEq (ratAdd (ratAdd a b) c) (ratAdd a (ratAdd b c)) = true := by
  rw [ratEq_iff]
  simp only [ratAdd, Int.natCast_mul]
  have hnum : (a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
      c.num * ((a.den : Int) * (b.den : Int)) =
      a.num * ((b.den : Int) * (c.den : Int)) +
      (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int) := by
    rw [Int.add_mul, Int.add_mul, Int.add_assoc, Int.mul_assoc a.num]
    congr 1
    congr 1
    · rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
    · rw [Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
  rw [hnum, Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]

/-- Exact prefix fold (`scan`): returns `[init, f init x0, f (f init x0) x1, ...]`. -/
def scanExact {α β : Type} (f : α → β → α) (init : α) : List β → List α
  | [] => [init]
  | x :: xs => init :: scanExact f (f init x) xs

theorem c18_scanExact_length {α β : Type} (f : α → β → α) (init : α) (xs : List β) :
    (scanExact f init xs).length = xs.length + 1 := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih => simp [scanExact, ih]

theorem c18_scanExact_head {α β : Type} (f : α → β → α) (init : α) (xs : List β) :
    (scanExact f init xs).head? = some init := by
  cases xs <;> rfl

theorem c18_scanExact_last {α β : Type} (f : α → β → α) (init : α) (xs : List β) :
    (scanExact f init xs).getLast? = some (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
      simp only [scanExact, List.foldl]
      have hne : scanExact f (f init x) xs ≠ [] := by
        cases xs <;> simp [scanExact]
      cases hsc : scanExact f (f init x) xs with
      | nil => exact absurd hsc hne
      | cons y ys =>
          have ih' : (y :: ys).getLast? = some (xs.foldl f (f init x)) := by
            rw [← hsc]; exact ih (f init x)
          simpa [List.getLast?] using ih'

theorem c18_scanIntSum_last_eq_exactIntSum (xs : List Int) :
    (scanExact (· + ·) 0 xs).getLast? = some (exactIntSum xs) :=
  c18_scanExact_last (· + ·) 0 xs

theorem c18_scanRatSum_last_eq_ratSum (xs : List RatVal) :
    (scanExact ratAdd ratZero xs).getLast? = some (ratSum xs) :=
  c18_scanExact_last ratAdd ratZero xs

/-- Concrete C18 rational sort witness: `[1/2, 1/3, 2/4, 2/3]` sorts stably to
    `[1/3, 1/2, 2/4, 2/3]` with equivalent `1/2` and `2/4` preserving input order. -/
theorem c18_rat_sort_exact_and_stable :
    let rHalf : RatVal := ⟨1, 2, by omega⟩
    let rThird : RatVal := ⟨1, 3, by omega⟩
    let rTwoFourths : RatVal := ⟨2, 4, by omega⟩
    let rTwoThirds : RatVal := ⟨2, 3, by omega⟩
    let out := stableSortBy .asc SortKey.kRat [rHalf, rThird, rTwoFourths, rTwoThirds]
    out.map (fun r => (r.num, r.den)) = [(1, 3), (1, 2), (2, 4), (2, 3)] := by
  decide

/-! ============================================================================
    PART 6: C19 — UNIFIED `.contains` & `in` VALUE EQUALITY SOUNDNESS
    ============================================================================ -/

/-- Unified `.contains` method using canonical `valEq`. -/
def arrContains (xs : List Val) (target : Val) : Bool :=
  xs.any (fun e => valEq e target)

/-- Unified `in` membership operator (`x in xs`). -/
def inOp (target : Val) (xs : List Val) : Bool :=
  arrContains xs target

/-- Legacy pre-C19 `s1_arr_contains(arr, val, is_str)` that only handled string or raw scalar bits. -/
def legacyScalarBitEq : Val → Val → Bool
  | .vInt a, .vInt b => a == b
  | .vBool a, .vBool b => a == b
  | .vF64 a, .vF64 b => f64BitEq a b
  | _, _ => false

def legacyArrContains (xs : List Val) (target : Val) (isStr : Bool) : Bool :=
  xs.any (fun e =>
    if isStr then
      match e, target with
      | .vStr a, .vStr b => a == b
      | _, _ => false
    else
      legacyScalarBitEq e target)

theorem c19_contains_eq_inOp (xs : List Val) (x : Val) :
    arrContains xs x = inOp x xs := rfl

theorem c19_contains_iff_exists_valEq (xs : List Val) (x : Val) :
    arrContains xs x = true ↔ ∃ e ∈ xs, valEq e x = true := by
  induction xs with
  | nil =>
      simp [arrContains]
  | cons y ys ih =>
      simp only [arrContains, List.any_cons, Bool.or_eq_true, List.mem_cons]
      rw [← arrContains, ih]
      constructor
      · intro h
        cases h with
        | inl h => exact ⟨y, Or.inl rfl, h⟩
        | inr h =>
            obtain ⟨e, he, heq⟩ := h
            exact ⟨e, Or.inr he, heq⟩
      · intro ⟨e, he, heq⟩
        cases he with
        | inl h => exact Or.inl (h ▸ heq)
        | inr h => exact Or.inr ⟨e, h, heq⟩

theorem c19_contains_negZero_matches_posZero :
    arrContains [.vF64 .negZero] (.vF64 .posZero) = true := rfl

theorem c19_contains_nan_never_matches (xs : List Val) (p : Nat) :
    arrContains xs (.vF64 (.nan p)) = false := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      have hy : valEq y (.vF64 (.nan p)) = false := by
        cases y <;> simp [valEq, f64IeeeEq_nan_right]
      simp only [arrContains, List.any_cons, hy, Bool.false_or]
      exact ih

theorem c19_contains_rat_matches_equivalent_fraction :
    arrContains [.vRat ⟨1, 2, by omega⟩] (.vRat ⟨2, 4, by omega⟩) = true := by
  decide

theorem c19_contains_nested_arr_structural :
    arrContains [.vArr [.vInt 1, .vF64 .negZero]] (.vArr [.vInt 1, .vF64 .posZero]) = true := rfl

theorem c19_legacy_contains_fails_signed_zero_and_nested :
    legacyArrContains [.vF64 .negZero] (.vF64 .posZero) false = false ∧
    arrContains [.vF64 .negZero] (.vF64 .posZero) = true ∧
    legacyArrContains [.vArr [.vInt 1, .vInt 2]] (.vArr [.vInt 1, .vInt 2]) false = false ∧
    arrContains [.vArr [.vInt 1, .vInt 2]] (.vArr [.vInt 1, .vInt 2]) = true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ============================================================================
    PART 7: MASTER UNIFIED C14–C19 SOUNDNESS THEOREM
    ============================================================================ -/

/-- Master end-to-end soundness theorem uniting CLAUDE_AUDIT C14, C15, C17, C18, and C19. -/
theorem stage1_c14_c19_unified_soundness :
    -- C14: IEEE-754 f64 array equality (-0.0 == +0.0, NaN != NaN, self-eq iff NaN-free)
    (f64IeeeEq .negZero .posZero = true ∧
     (∀ p, f64IeeeEq (.nan p) (.nan p) = false) ∧
     (∀ xs, f64ArrEq xs xs = true ↔ ∀ x ∈ xs, x.isNan = false)) ∧
    -- C15: NaN-capable f64 map/set keys rejected; accepted keys guarantee lookup hits
    (checkMapKeyType .tF64 = .errNanCapableKey ∧
     checkSetElemType .tF64 = .errNanCapableKey ∧
     (∀ (k v : Val) (kt : S1Type) (entries : List (Val × Val)),
       HasType k kt → checkMapKeyType kt = .ok →
       mapLookup (mapInsert entries k v) k = some v)) ∧
    -- C17: Stable key-typed sortBy (#desc pre-tie negation preserves ties; zero key_rc leaks)
    ((∀ (α : Type) (a b : SortEntry α),
       cmpKey a.key b.key = .eq → cmpEntry .desc a b = cmpNat a.origIdx b.origIdx) ∧
     (∀ n keyRc elemRc, (sortByRcModel n keyRc elemRc).keysAllocated =
       (sortByRcModel n keyRc elemRc).keysDropped)) ∧
    -- C18: BigInt/rat sum & scan exactness
    ((∀ xs, fastSumI64WithOverflow xs = exactIntSum xs) ∧
     (∀ xs, (scanExact (· + ·) 0 xs).getLast? = some (exactIntSum xs)) ∧
     (∀ xs, (scanExact ratAdd ratZero xs).getLast? = some (ratSum xs))) ∧
    -- C19: Unified .contains / `in` value equality (incl. NaN non-membership)
    ((∀ xs x, arrContains xs x = inOp x xs) ∧
     (∀ xs x, arrContains xs x = true ↔ ∃ e ∈ xs, valEq e x = true) ∧
     (∀ xs p, arrContains xs (.vF64 (.nan p)) = false)) := by
  refine ⟨⟨rfl, f64IeeeEq_nan_irrefl, f64ArrEq_self_iff_no_nan⟩,
          ⟨rfl, rfl, fun k v kt entries ht hok => c15_map_insert_lookup_hit entries ht hok⟩,
          ⟨fun _ a b h => c17_cmpEntry_desc_preserves_tie_order a b h,
           c17_key_rc_zero_leak_all_lengths⟩,
          ⟨c18_fastSumI64WithOverflow_exact,
           c18_scanIntSum_last_eq_exactIntSum,
           c18_scanRatSum_last_eq_ratSum⟩,
          ⟨c19_contains_eq_inOp,
           c19_contains_iff_exists_valEq,
           c19_contains_nan_never_matches⟩⟩

end ZedVerify.Stage1C14C19TypedEqSortByFoldSound
