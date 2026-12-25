/-!
  Zed Stage 1 Formal Verification — Wave 43
  S9 & S32 Static Range Narrowing Across Loop `initial` Fields, Struct Field Ranges,
  Conditional Guards, and Pure Inline Bitwise/Shift Intervals
  (`verify/lean/Stage1S9StaticRangeLoopNarrowSound.lean`)

  Grounded in:
  - `zed/selfhost/stage1_driver/static_range_eval.zed`
  - `zed/selfhost/stage1_driver/static_range_eval_ext.zed`
  - `zed/selfhost/stage1_driver/static_range_check_env.zed`
  - `zed/selfhost/stage1_driver/static_range_check_stmt.zed`
  - `zed/selfhost/stage1_driver/static_range_check.zed`
  - `zed/selfhost/stage1_driver/static_crypto_iv.zed`

  Zero-trust standalone Lean 4.36.0 proof:
  - Zero external imports (pure Lean 4 core / `Init` only).
  - Covers positive soundness and preservation theorems across:
    1. Signed 64-bit closed interval lattice (`join`, `isect`, target range checks).
    2. Pure inline 64-bit two's-complement bitwise and shift interval transfer functions
       (`bitNot`, `bitAnd`, `bitOr`, `bitXor`, `shr`, `shl`).
    3. Flow-sensitive conditional guard narrowing (`<`, `<=`, `>`, `>=`, `==`, `!=`,
       `!`, `&&`, `||`, `is int[lo..=hi]`, bidirectional LHS/RHS narrowing, singleton
       endpoint trimming).
    4. Strict S9 range checking (`checkRangeNode`).
    5. Struct field range validation (`checkStructCtor`) and dotted-path propagation
       (`bindStructFields`) with sibling-field isolation.
    6. Loop `initial` field inductive range preservation (`typed` fields), loop-exit
       field lookup, tail prime-stripping, and S32 untyped `initial` widening to top.
    7. Constructive negative-control counterexample theorems demonstrating concrete
       unsoundness when each guard or widening rule is omitted.
-/

namespace ZedVerify.Stage1S9StaticRangeLoopNarrowSound

/-! ============================================================================
    PART 1: SIGNED 64-BIT DOMAIN, CLOSED INTERVAL LATTICE & TARGET RANGES
    ============================================================================ -/

/-- Minimum signed 64-bit integer (`-2^63`). -/
def I64_MIN : Int := -9223372036854775808

/-- Maximum signed 64-bit integer (`2^63 - 1`). -/
def I64_MAX : Int := 9223372036854775807

/-- Half of `I64_MAX` (`2^62 - 1`), used as overflow-safe addition/bit-ub threshold. -/
def HALF_I64_MAX : Int := 4611686018427387903

/-- Safe multiplication bound (`floor(sqrt(I64_MAX))`). -/
def MUL_SAFE_LIM : Int := 3037000499

/-- Maximum bounded loop step / container length constant (`2^40`). -/
def MAX_STEP : Int := 1099511627776

/-- Proposition: integer `v` fits in inline signed 64-bit `i64`. -/
abbrev fitsI64 (v : Int) : Prop :=
  I64_MIN ≤ v ∧ v ≤ I64_MAX

/-- Closed integer interval abstract domain with top element `unk`. -/
inductive Iv where
  | unk : Iv
  | bnd (lo hi : Int) : Iv
  deriving DecidableEq, Repr

/-- Concretization of an abstract interval `iv`. -/
def Iv.contains (iv : Iv) (v : Int) : Prop :=
  match iv with
  | .unk => True
  | .bnd lo hi => lo ≤ v ∧ v ≤ hi

/-- Well-formedness: bounded intervals are non-empty and within `[I64_MIN, I64_MAX]`. -/
def Iv.wf (iv : Iv) : Prop :=
  match iv with
  | .unk => True
  | .bnd lo hi => I64_MIN ≤ lo ∧ lo ≤ hi ∧ hi ≤ I64_MAX

/-- Sound hull (lattice join), mirroring `join_iv` in `static_range_eval_ext.zed`. -/
def Iv.join (a b : Iv) : Iv :=
  match a, b with
  | .bnd l1 h1, .bnd l2 h2 => .bnd (min l1 l2) (max h1 h2)
  | _, _ => .unk

/-- Non-empty interval intersection, mirroring `isect_m` in `static_range_eval_ext.zed`. -/
def Iv.isect (c : Iv) (lo hi : Int) : Iv :=
  let clo := match c with | .bnd l _ => l | .unk => I64_MIN
  let chi := match c with | .bnd _ h => h | .unk => I64_MAX
  let nlo := max clo lo
  let nhi := min chi hi
  if nlo ≤ nhi then .bnd nlo nhi else c

/-- Target range constraint (inclusive `..=` or exclusive `..<`). -/
structure RangeTarget where
  hasRange : Bool
  lo : Int
  hi : Int
  incl : Bool
  deriving DecidableEq, Repr

/-- Effective inclusive upper bound (`meta_hi_incl` in `static_facets.zed`). -/
def RangeTarget.hiIncl (t : RangeTarget) : Int :=
  if t.incl then t.hi
  else if t.hi > I64_MIN then t.hi - 1 else I64_MIN

/-- Concrete satisfaction of a target range constraint. -/
def RangeTarget.sat (t : RangeTarget) (v : Int) : Prop :=
  t.hasRange = false ∨ (t.lo ≤ v ∧ v ≤ t.hiIncl)

/-- Well-formedness of a `RangeTarget`: if `hasRange`, bounds are valid `i64` intervals. -/
def RangeTarget.wf (t : RangeTarget) : Prop :=
  t.hasRange = true → I64_MIN ≤ t.lo ∧ t.lo ≤ t.hiIncl ∧ t.hiIncl ≤ I64_MAX

/-- Decidable check that abstract interval `iv` satisfies `t` (`interval_in_range`). -/
def Iv.inRange (iv : Iv) (t : RangeTarget) : Bool :=
  if !t.hasRange then true
  else match iv with
    | .unk => false
    | .bnd lo hi => decide (lo ≥ t.lo ∧ hi ≤ t.hiIncl)

/-- Convert a `RangeTarget` to its abstract interval. -/
def RangeTarget.toIv (t : RangeTarget) : Iv :=
  if t.hasRange then .bnd t.lo t.hiIncl else .unk

/-- Theorem 1: Lattice join is sound on the left operand. -/
theorem iv_join_sound_left (a b : Iv) (v : Int) (h : a.contains v) :
    (a.join b).contains v := by
  cases a with
  | unk => simp [Iv.join, Iv.contains]
  | bnd l1 h1 =>
    cases b with
    | unk => simp [Iv.join, Iv.contains]
    | bnd l2 h2 =>
      simp only [Iv.join, Iv.contains] at h ⊢
      omega

/-- Theorem 2: Lattice join is sound on the right operand. -/
theorem iv_join_sound_right (a b : Iv) (v : Int) (h : b.contains v) :
    (a.join b).contains v := by
  cases a with
  | unk => simp [Iv.join, Iv.contains]
  | bnd l1 h1 =>
    cases b with
    | unk => simp [Iv.join, Iv.contains]
    | bnd l2 h2 =>
      simp only [Iv.join, Iv.contains] at h ⊢
      omega

/-- Theorem 3: Lattice join is commutative, associative, and idempotent. -/
theorem iv_join_semilattice :
    (∀ a b : Iv, a.join b = b.join a) ∧
    (∀ a b c : Iv, (a.join b).join c = a.join (b.join c)) ∧
    (∀ a : Iv, a.join a = a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    cases a <;> cases b <;> simp [Iv.join, Int.min_comm, Int.max_comm]
  · intro a b c
    cases a <;> cases b <;> cases c <;> simp [Iv.join, Int.min_assoc, Int.max_assoc]
  · intro a
    cases a <;> simp [Iv.join]

/-- Theorem 4: Intersection `Iv.isect` preserves membership for every `fitsI64` value
    satisfying both `c` and `[lo..=hi]`. -/
theorem iv_isect_sound (c : Iv) (lo hi v : Int)
    (hfit : fitsI64 v) (hc : c.contains v) (hlo : lo ≤ v) (hhi : v ≤ hi) :
    (c.isect lo hi).contains v := by
  cases c with
  | unk =>
    simp only [Iv.isect, fitsI64] at hfit ⊢
    have hle : max I64_MIN lo ≤ min I64_MAX hi := by omega
    simp only [hle, ↓reduceIte, Iv.contains]
    omega
  | bnd l h =>
    simp only [Iv.isect, Iv.contains] at hc ⊢
    have hle : max l lo ≤ min h hi := by omega
    simp only [hle, ↓reduceIte]
    omega

/-- Theorem 5: `Iv.isect` preserves interval well-formedness for any `lo`, `hi`. -/
theorem iv_isect_preserves_wf (c : Iv) (lo hi : Int) (hwf : c.wf) :
    (c.isect lo hi).wf := by
  cases c with
  | unk =>
    simp only [Iv.isect]
    split
    · next hle =>
      simp only [Iv.wf]
      omega
    · simp [Iv.wf]
  | bnd l h =>
    simp only [Iv.isect]
    simp only [Iv.wf] at hwf
    split
    · next hle =>
      simp only [Iv.wf]
      omega
    · simp only [Iv.wf]
      exact hwf

/-- Theorem 6: `Iv.inRange` soundness — passing the range check implies concrete satisfaction. -/
theorem iv_inRange_sound (iv : Iv) (t : RangeTarget) (v : Int)
    (hok : iv.inRange t = true) (hv : iv.contains v) :
    t.sat v := by
  unfold Iv.inRange at hok
  cases hhr : t.hasRange with
  | false => exact Or.inl hhr
  | true =>
    simp only [hhr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    cases iv with
    | unk => simp at hok
    | bnd lo hi =>
      simp only [decide_eq_true_eq] at hok
      simp only [Iv.contains] at hv
      exact Or.inr ⟨by omega, by omega⟩

/-! ============================================================================
    PART 2: PURE INLINE 64-BIT BITWISE & SHIFT SEMANTICS AND INTERVAL SOUNDNESS
    ============================================================================ -/

/-- Convert a mathematical integer to its 64-bit two's-complement bitvector. -/
def i64OfInt (x : Int) : BitVec 64 := BitVec.ofInt 64 x

/-- Exact 64-bit two's-complement bitwise NOT. -/
def i64BitNot (x : Int) : Int := (~~~(i64OfInt x)).toInt

/-- Exact 64-bit two's-complement bitwise AND. -/
def i64BitAnd (x y : Int) : Int := (i64OfInt x &&& i64OfInt y).toInt

/-- Exact 64-bit two's-complement bitwise OR. -/
def i64BitOr (x y : Int) : Int := (i64OfInt x ||| i64OfInt y).toInt

/-- Exact 64-bit two's-complement bitwise XOR. -/
def i64BitXor (x y : Int) : Int := (i64OfInt x ^^^ i64OfInt y).toInt

/-- Exact 64-bit arithmetic right shift (`sshiftRight`). -/
def i64Shr (x : Int) (s : Nat) : Int := ((i64OfInt x).sshiftRight s).toInt

/-- Exact 64-bit left shift (`<<<`). -/
def i64Shl (x : Int) (s : Nat) : Int := ((i64OfInt x) <<< s).toInt

/-- Every `BitVec 64` signed value fits in `[I64_MIN, I64_MAX]`. -/
theorem bv64_toInt_fitsI64 (b : BitVec 64) : fitsI64 b.toInt := by
  have hlo := BitVec.le_toInt b
  have hhi := BitVec.toInt_lt (x := b)
  simp only [fitsI64, I64_MIN, I64_MAX]
  omega

/-- Theorem 7: Round-trip identity `(i64OfInt x).toInt = x` for every `fitsI64 x`. -/
theorem i64OfInt_toInt_eq (x : Int) (hx : fitsI64 x) : (i64OfInt x).toInt = x := by
  unfold i64OfInt
  rw [BitVec.toInt_ofInt]
  simp only [fitsI64, I64_MIN, I64_MAX] at hx
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- When `0 ≤ x ≤ I64_MAX`, `(i64OfInt x).toNat = x.toNat`. -/
theorem i64OfInt_toNat_nonneg (x : Int) (hlo : 0 ≤ x) (hhi : x ≤ I64_MAX) :
    (i64OfInt x).toNat = x.toNat := by
  have hfit : fitsI64 x := ⟨by simp only [I64_MIN]; omega, hhi⟩
  have htoInt := i64OfInt_toInt_eq x hfit
  rw [BitVec.toInt_eq_toNat_cond] at htoInt
  have hlt := (i64OfInt x).isLt
  simp only [I64_MAX] at hhi
  split at htoInt <;> omega

/-- When `b : BitVec 64` has `b.toNat < 2^63`, `b.toInt = b.toNat`. -/
theorem bv64_toInt_of_toNat_lt (b : BitVec 64) (h : b.toNat < 2 ^ 63) :
    b.toInt = (b.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hcond : 2 * b.toNat < 2 ^ 64 := by omega
  simp only [hcond, ↓reduceIte]

/-- Helper: adding a multiple of `2^64` does not change `Int.bmod (2^64)`. -/
theorem bmod_add_mul_pow64 (a k : Int) :
    (a + k * ((2 ^ 64 : Nat) : Int)).bmod (2 ^ 64) = a.bmod (2 ^ 64) := by
  unfold Int.bmod
  rw [Int.add_mul_emod_self_right]

/-- Theorem 8: Exact 64-bit two's-complement bitwise NOT identity `i64BitNot x = -1 - x`. -/
theorem i64BitNot_eq (x : Int) (hx : fitsI64 x) : i64BitNot x = -1 - x := by
  unfold i64BitNot
  rw [BitVec.toInt_not]
  have htoInt := i64OfInt_toInt_eq x hx
  rw [BitVec.toInt_eq_toNat_cond] at htoInt
  simp only [fitsI64, I64_MIN, I64_MAX] at hx
  have hgoal : (-1 - x).bmod (2 ^ 64) = -1 - x :=
    Int.bmod_eq_of_le (by omega) (by omega)
  split at htoInt
  · have hrew : (2 ^ 64 : Int) - 1 - ((i64OfInt x).toNat : Int) =
        (-1 - x) + 1 * ((2 ^ 64 : Nat) : Int) := by omega
    rw [hrew, bmod_add_mul_pow64, hgoal]
  · have hrew : (2 ^ 64 : Int) - 1 - ((i64OfInt x).toNat : Int) = -1 - x := by omega
    rw [hrew, hgoal]

/-- Pure inline `bitNot` interval transfer function (`eval_bit_iv` line 279). -/
def evalBitNotIv (l : Iv) : Iv :=
  match l with
  | .unk => .unk
  | .bnd lo hi => .bnd (-1 - hi) (-1 - lo)

/-- Theorem 9: `evalBitNotIv` is sound for every signed 64-bit integer. -/
theorem evalBitNotIv_sound (l : Iv) (x : Int) (hx : fitsI64 x) (hl : l.contains x) :
    (evalBitNotIv l).contains (i64BitNot x) := by
  cases l with
  | unk => simp [evalBitNotIv, Iv.contains]
  | bnd lo hi =>
    simp only [evalBitNotIv, Iv.contains] at hl ⊢
    rw [i64BitNot_eq x hx]
    omega

/-- Pure inline `bitAnd` interval transfer function (`eval_call_iv_vals` lines 309-311). -/
def evalBitAndIv (l r : Iv) : Iv :=
  match l, r with
  | .bnd llo lhi, .bnd rlo rhi =>
    if llo ≥ 0 ∧ rlo ≥ 0 then .bnd 0 (min lhi rhi)
    else if llo ≥ 0 then .bnd 0 lhi
    else if rlo ≥ 0 then .bnd 0 rhi
    else .bnd I64_MIN I64_MAX
  | .bnd llo lhi, .unk =>
    if llo ≥ 0 then .bnd 0 lhi else .unk
  | .unk, .bnd rlo rhi =>
    if rlo ≥ 0 then .bnd 0 rhi else .unk
  | .unk, .unk => .unk

/-- Key 64-bit two's-complement lemma: if `0 ≤ x ≤ I64_MAX`, then `0 ≤ i64BitAnd x y ≤ x`
    for ANY `y` (even negative or unbounded `y`). -/
theorem i64BitAnd_nonneg_left (x y : Int) (hx0 : 0 ≤ x) (hxMax : x ≤ I64_MAX) :
    0 ≤ i64BitAnd x y ∧ i64BitAnd x y ≤ x := by
  unfold i64BitAnd
  have hle : (i64OfInt x &&& i64OfInt y).toNat ≤ (i64OfInt x).toNat := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_left
  have hxn : (i64OfInt x).toNat = x.toNat := i64OfInt_toNat_nonneg x hx0 hxMax
  have hlt : (i64OfInt x &&& i64OfInt y).toNat < 2 ^ 63 := by
    simp only [I64_MAX] at hxMax
    omega
  rw [bv64_toInt_of_toNat_lt _ hlt]
  omega

/-- Symmetric lemma for non-negative right operand `y`. -/
theorem i64BitAnd_nonneg_right (x y : Int) (hy0 : 0 ≤ y) (hyMax : y ≤ I64_MAX) :
    0 ≤ i64BitAnd x y ∧ i64BitAnd x y ≤ y := by
  unfold i64BitAnd
  have hle : (i64OfInt x &&& i64OfInt y).toNat ≤ (i64OfInt y).toNat := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  have hyn : (i64OfInt y).toNat = y.toNat := i64OfInt_toNat_nonneg y hy0 hyMax
  have hlt : (i64OfInt x &&& i64OfInt y).toNat < 2 ^ 63 := by
    simp only [I64_MAX] at hyMax
    omega
  rw [bv64_toInt_of_toNat_lt _ hlt]
  omega

/-- Theorem 10: `evalBitAndIv` is sound across all branches (both non-neg, single non-neg
    with unknown/negative partner, and signed fallback). -/
theorem evalBitAndIv_sound (l r : Iv) (x y : Int)
    (hx : fitsI64 x) (hy : fitsI64 y) (hl : l.contains x) (hr : r.contains y) :
    (evalBitAndIv l r).contains (i64BitAnd x y) := by
  cases l with
  | unk =>
    cases r with
    | unk => simp [evalBitAndIv, Iv.contains]
    | bnd rlo rhi =>
      simp only [evalBitAndIv]
      split
      · next hr0 =>
        simp only [Iv.contains] at hr ⊢
        have ⟨h0, hle⟩ := i64BitAnd_nonneg_right x y (by omega) hy.2
        omega
      · simp [Iv.contains]
  | bnd llo lhi =>
    cases r with
    | unk =>
      simp only [evalBitAndIv]
      split
      · next hl0 =>
        simp only [Iv.contains] at hl ⊢
        have ⟨h0, hle⟩ := i64BitAnd_nonneg_left x y (by omega) hx.2
        omega
      · simp [Iv.contains]
    | bnd rlo rhi =>
      simp only [evalBitAndIv]
      simp only [Iv.contains] at hl hr
      split
      · next hboth =>
        have ⟨h0, hlx⟩ := i64BitAnd_nonneg_left x y (by omega) hx.2
        have ⟨_, hry⟩ := i64BitAnd_nonneg_right x y (by omega) hy.2
        simp only [Iv.contains]
        omega
      · split
        · next hl0 =>
          have ⟨h0, hlx⟩ := i64BitAnd_nonneg_left x y (by omega) hx.2
          simp only [Iv.contains]
          omega
        · split
          · next hr0 =>
            have ⟨h0, hry⟩ := i64BitAnd_nonneg_right x y (by omega) hy.2
            simp only [Iv.contains]
            omega
          · simp only [Iv.contains]
            exact bv64_toInt_fitsI64 (i64OfInt x &&& i64OfInt y)

/-- Helper loop mirroring `bit_ub_iv` in `static_range_eval_ext.zed`:
    computes the smallest `2^k - 1 ≥ x` clamped at `I64_MAX = 2^63 - 1`. -/
def bitUbAux (fuel : Nat) (x m : Int) : Int :=
  match fuel with
  | 0 => m
  | fuel' + 1 =>
    if m < x ∧ m < I64_MAX then
      let m' := if m ≥ HALF_I64_MAX then I64_MAX else m * 2 + 1
      bitUbAux fuel' x m'
    else m

/-- Upper power-of-two-minus-one mask bound (`bit_ub_iv`). -/
def bitUb (x : Int) : Int := bitUbAux 64 x 0

/-- Inductive invariant of `bitUbAux`: starting from `m = 2^k - 1` with `k + fuel ≥ 63`,
    the result is `2^j - 1` for some `j ≤ 63` satisfying `x ≤ 2^j - 1 ≤ I64_MAX`. -/
theorem bitUbAux_spec (fuel k : Nat) (x : Int)
    (hx0 : 0 ≤ x) (hxMax : x ≤ I64_MAX)
    (hk : k ≤ 63) (hfuel : 63 ≤ k + fuel) :
    ∃ j : Nat, j ≤ 63 ∧
      bitUbAux fuel x (((2 ^ k : Nat) : Int) - 1) = (((2 ^ j : Nat) : Int) - 1) ∧
      x ≤ (((2 ^ j : Nat) : Int) - 1) := by
  induction fuel generalizing k with
  | zero =>
    have hk63 : k = 63 := by omega
    subst hk63
    refine ⟨63, Nat.le_refl 63, rfl, ?_⟩
    simp only [I64_MAX] at hxMax
    omega
  | succ fuel' ih =>
    unfold bitUbAux
    split
    · next hcond =>
      have hklt : k < 63 := by
        cases Nat.eq_or_lt_of_le hk with
        | inl heq =>
          subst heq
          simp only [I64_MAX] at hcond
          omega
        | inr hlt => exact hlt
      have hstep :
          (if (((2 ^ k : Nat) : Int) - 1) ≥ HALF_I64_MAX then I64_MAX
           else (((2 ^ k : Nat) : Int) - 1) * 2 + 1) =
          (((2 ^ (k + 1) : Nat) : Int) - 1) := by
        rw [Nat.pow_succ]
        split
        · next hhalf =>
          have hk62 : k = 62 := by
            cases Nat.eq_or_lt_of_le (by omega : k ≤ 62) with
            | inl heq => exact heq
            | inr hlt =>
              have hpow : 2 ^ k ≤ 2 ^ 61 := Nat.pow_le_pow_right (by omega) (by omega)
              simp only [HALF_I64_MAX] at hhalf
              omega
          subst hk62
          simp [I64_MAX]
        · omega
      dsimp only
      rw [hstep]
      exact ih (k + 1) (by omega) (by omega)
    · next hnot =>
      refine ⟨k, hk, rfl, ?_⟩
      simp only [I64_MAX] at hxMax hnot
      have hpow : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) hk
      omega

/-- Theorem 11: `bitUb x` produces `2^j - 1` (`j ≤ 63`) upper-bounding `x` within `I64_MAX`. -/
theorem bitUb_pow2_sub_one (x : Int) (hx0 : 0 ≤ x) (hxMax : x ≤ I64_MAX) :
    ∃ j : Nat, j ≤ 63 ∧
      bitUb x = (((2 ^ j : Nat) : Int) - 1) ∧
      x ≤ bitUb x ∧ bitUb x ≤ I64_MAX := by
  have ⟨j, hj, heq, hle⟩ := bitUbAux_spec 64 0 x hx0 hxMax (by omega) (by omega)
  have hbub : bitUb x = (((2 ^ j : Nat) : Int) - 1) := by simpa [bitUb] using heq
  have hpow : 2 ^ j ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) hj
  refine ⟨j, hj, hbub, ?_, ?_⟩
  · rw [hbub]; exact hle
  · rw [hbub]; simp only [I64_MAX]; omega

/-- Pure inline `bitOr` interval transfer function (`eval_bit_iv` line 281). -/
def evalBitOrIv (l r : Iv) : Iv :=
  match l, r with
  | .bnd llo lhi, .bnd rlo rhi =>
    if llo ≥ 0 ∧ rlo ≥ 0 then .bnd 0 (bitUb (max lhi rhi))
    else .bnd I64_MIN I64_MAX
  | _, _ => .unk

/-- Pure inline `bitXor` interval transfer function (`eval_bit_iv` line 281). -/
def evalBitXorIv (l r : Iv) : Iv :=
  match l, r with
  | .bnd llo lhi, .bnd rlo rhi =>
    if llo ≥ 0 ∧ rlo ≥ 0 then .bnd 0 (bitUb (max lhi rhi))
    else .bnd I64_MIN I64_MAX
  | _, _ => .unk

/-- Theorem 12: `evalBitOrIv` is sound for all signed 64-bit operands. -/
theorem evalBitOrIv_sound (l r : Iv) (x y : Int)
    (hx : fitsI64 x) (hy : fitsI64 y)
    (hlwf : l.wf) (hrwf : r.wf)
    (hl : l.contains x) (hr : r.contains y) :
    (evalBitOrIv l r).contains (i64BitOr x y) := by
  cases l with
  | unk => simp [evalBitOrIv, Iv.contains]
  | bnd llo lhi =>
    cases r with
    | unk => simp [evalBitOrIv, Iv.contains]
    | bnd rlo rhi =>
      simp only [evalBitOrIv]
      simp only [Iv.contains] at hl hr
      simp only [Iv.wf] at hlwf hrwf
      split
      · next hnn =>
        have hm0 : 0 ≤ max lhi rhi := by omega
        have hmMax : max lhi rhi ≤ I64_MAX := by omega
        obtain ⟨j, hj, hbub, hle, _⟩ := bitUb_pow2_sub_one (max lhi rhi) hm0 hmMax
        have hxn : (i64OfInt x).toNat = x.toNat := i64OfInt_toNat_nonneg x (by omega) hx.2
        have hyn : (i64OfInt y).toNat = y.toNat := i64OfInt_toNat_nonneg y (by omega) hy.2
        have hxlt : (i64OfInt x).toNat < 2 ^ j := by omega
        have hylt : (i64OfInt y).toNat < 2 ^ j := by omega
        have horlt : (i64OfInt x ||| i64OfInt y).toNat < 2 ^ j := by
          rw [BitVec.toNat_or]
          exact Nat.or_lt_two_pow hxlt hylt
        have hpow : 2 ^ j ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) hj
        have hor63 : (i64OfInt x ||| i64OfInt y).toNat < 2 ^ 63 := by omega
        simp only [Iv.contains, i64BitOr]
        rw [bv64_toInt_of_toNat_lt _ hor63, hbub]
        omega
      · simp only [Iv.contains]
        exact bv64_toInt_fitsI64 (i64OfInt x ||| i64OfInt y)

/-- Theorem 13: `evalBitXorIv` is sound for all signed 64-bit operands. -/
theorem evalBitXorIv_sound (l r : Iv) (x y : Int)
    (hx : fitsI64 x) (hy : fitsI64 y)
    (hlwf : l.wf) (hrwf : r.wf)
    (hl : l.contains x) (hr : r.contains y) :
    (evalBitXorIv l r).contains (i64BitXor x y) := by
  cases l with
  | unk => simp [evalBitXorIv, Iv.contains]
  | bnd llo lhi =>
    cases r with
    | unk => simp [evalBitXorIv, Iv.contains]
    | bnd rlo rhi =>
      simp only [evalBitXorIv]
      simp only [Iv.contains] at hl hr
      simp only [Iv.wf] at hlwf hrwf
      split
      · next hnn =>
        have hm0 : 0 ≤ max lhi rhi := by omega
        have hmMax : max lhi rhi ≤ I64_MAX := by omega
        obtain ⟨j, hj, hbub, hle, _⟩ := bitUb_pow2_sub_one (max lhi rhi) hm0 hmMax
        have hxn : (i64OfInt x).toNat = x.toNat := i64OfInt_toNat_nonneg x (by omega) hx.2
        have hyn : (i64OfInt y).toNat = y.toNat := i64OfInt_toNat_nonneg y (by omega) hy.2
        have hxlt : (i64OfInt x).toNat < 2 ^ j := by omega
        have hylt : (i64OfInt y).toNat < 2 ^ j := by omega
        have hxorlt : (i64OfInt x ^^^ i64OfInt y).toNat < 2 ^ j := by
          rw [BitVec.toNat_xor]
          exact Nat.xor_lt_two_pow hxlt hylt
        have hpow : 2 ^ j ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) hj
        have hxor63 : (i64OfInt x ^^^ i64OfInt y).toNat < 2 ^ 63 := by omega
        simp only [Iv.contains, i64BitXor]
        rw [bv64_toInt_of_toNat_lt _ hxor63, hbub]
        omega
      · simp only [Iv.contains]
        exact bv64_toInt_fitsI64 (i64OfInt x ^^^ i64OfInt y)

/-- Pure inline `shr` interval transfer function (`eval_bit_iv` lines 282-286). -/
def evalShrIv (l r : Iv) : Iv :=
  match l, r with
  | .bnd llo lhi, .bnd rlo rhi =>
    if rlo < 0 ∨ rhi > 63 then .unk
    else
      let loS := if llo ≥ 0 then rhi.toNat else rlo.toNat
      let hiS := if lhi ≥ 0 then rlo.toNat else rhi.toNat
      .bnd (i64Shr llo loS) (i64Shr lhi hiS)
  | _, _ => .unk

/-- Arithmetic right shift equals floor division by `2^s` for `fitsI64 x`. -/
theorem i64Shr_eq_ediv (x : Int) (hx : fitsI64 x) (s : Nat) :
    i64Shr x s = x / ((2 ^ s : Nat) : Int) := by
  unfold i64Shr
  rw [BitVec.toInt_sshiftRight, i64OfInt_toInt_eq x hx, Int.shiftRight_eq_div_pow]

/-- Positive `2^s` as an `Int`. -/
theorem two_pow_int_pos (s : Nat) : (0 : Int) < ((2 ^ s : Nat) : Int) :=
  Int.ofNat_lt.mpr (Nat.two_pow_pos s)

/-- Monotonicity of `ediv` by `2^s` in shift count for non-negative `x`. -/
theorem ediv_pow2_antitone_nonneg (x : Int) (hx : 0 ≤ x) {s1 s2 : Nat} (hs : s1 ≤ s2) :
    x / ((2 ^ s2 : Nat) : Int) ≤ x / ((2 ^ s1 : Nat) : Int) := by
  have hp1 := two_pow_int_pos s1
  have hp2 := two_pow_int_pos s2
  have hpow : ((2 ^ s1 : Nat) : Int) ≤ ((2 ^ s2 : Nat) : Int) :=
    Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) hs)
  have hmul : (x / ((2 ^ s2 : Nat) : Int)) * ((2 ^ s1 : Nat) : Int) ≤ x := by
    have hq0 : 0 ≤ x / ((2 ^ s2 : Nat) : Int) := Int.ediv_nonneg hx (by omega)
    have h1 := Int.mul_le_mul_of_nonneg_left hpow hq0
    have h2 : (x / ((2 ^ s2 : Nat) : Int)) * ((2 ^ s2 : Nat) : Int) ≤ x := by
      have hmod : 0 ≤ x % ((2 ^ s2 : Nat) : Int) := Int.emod_nonneg x (by omega)
      have hdiv := Int.ediv_mul_add_emod x ((2 ^ s2 : Nat) : Int)
      omega
    exact Int.le_trans h1 h2
  exact (Int.le_ediv_iff_mul_le hp1).mpr hmul

/-- Monotonicity of `ediv` by `2^s` in shift count for negative `x`. -/
theorem ediv_pow2_monotone_neg (x : Int) (hx : x < 0) {s1 s2 : Nat} (hs : s1 ≤ s2) :
    x / ((2 ^ s1 : Nat) : Int) ≤ x / ((2 ^ s2 : Nat) : Int) := by
  have hp1 := two_pow_int_pos s1
  have hp2 := two_pow_int_pos s2
  have hpow : ((2 ^ s1 : Nat) : Int) ≤ ((2 ^ s2 : Nat) : Int) :=
    Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) hs)
  have hq1_le0 : x / ((2 ^ s1 : Nat) : Int) ≤ 0 := by
    have h1 : x ≤ 0 := by omega
    have h2 := Int.ediv_le_ediv hp1 h1
    simpa using h2
  have hmul : (x / ((2 ^ s1 : Nat) : Int)) * ((2 ^ s2 : Nat) : Int) ≤ x := by
    have h1 := Int.mul_le_mul_of_nonpos_left hq1_le0 hpow
    have h2 : (x / ((2 ^ s1 : Nat) : Int)) * ((2 ^ s1 : Nat) : Int) ≤ x := by
      have hmod : 0 ≤ x % ((2 ^ s1 : Nat) : Int) := Int.emod_nonneg x (by omega)
      have hdiv := Int.ediv_mul_add_emod x ((2 ^ s1 : Nat) : Int)
      omega
    exact Int.le_trans h1 h2
  exact (Int.le_ediv_iff_mul_le hp2).mpr hmul

/-- Theorem 14: `evalShrIv` is sound for ALL signed 64-bit operands and shift counts `0 ≤ s ≤ 63`. -/
theorem evalShrIv_sound (l r : Iv) (x s : Int)
    (hx : fitsI64 x) (hlwf : l.wf) (hl : l.contains x) (hr : r.contains s) :
    (evalShrIv l r).contains (i64Shr x s.toNat) := by
  cases l with
  | unk => simp [evalShrIv, Iv.contains]
  | bnd llo lhi =>
    cases r with
    | unk => simp [evalShrIv, Iv.contains]
    | bnd rlo rhi =>
      simp only [evalShrIv]
      simp only [Iv.contains] at hl hr
      simp only [Iv.wf] at hlwf
      split
      · simp [Iv.contains]
      · next hok =>
        have hs_lo : rlo.toNat ≤ s.toNat := by omega
        have hs_hi : s.toNat ≤ rhi.toNat := by omega
        have hlloFit : fitsI64 llo := ⟨hlwf.1, by omega⟩
        have hlhiFit : fitsI64 lhi := ⟨by omega, hlwf.2.2⟩
        simp only [Iv.contains]
        rw [i64Shr_eq_ediv x hx, i64Shr_eq_ediv llo hlloFit, i64Shr_eq_ediv lhi hlhiFit]
        have hps := two_pow_int_pos s.toNat
        constructor
        · have hmonoX := Int.ediv_le_ediv hps hl.1
          split
          · next hnn => exact Int.le_trans (ediv_pow2_antitone_nonneg llo hnn hs_hi) hmonoX
          · next hneg => exact Int.le_trans (ediv_pow2_monotone_neg llo (by omega) hs_lo) hmonoX
        · have hmonoX := Int.ediv_le_ediv hps hl.2
          split
          · next hnn => exact Int.le_trans hmonoX (ediv_pow2_antitone_nonneg lhi hnn hs_lo)
          · next hneg => exact Int.le_trans hmonoX (ediv_pow2_monotone_neg lhi (by omega) hs_hi)

/-- Pure inline `shl` interval transfer function (`eval_bit_iv` lines 287-294). -/
def evalShlIv (l r : Iv) : Iv :=
  match l, r with
  | .bnd llo lhi, .bnd rlo rhi =>
    if rlo < 0 ∨ rhi > 62 then .unk
    else if rhi == 0 then .bnd llo lhi
    else
      let lim := i64Shr I64_MAX rhi.toNat
      if llo ≥ 0 - lim ∧ lhi ≤ lim then
        let loS := if llo ≥ 0 then rlo.toNat else rhi.toNat
        let hiS := if lhi ≥ 0 then rhi.toNat else rlo.toNat
        .bnd (i64Shl llo loS) (i64Shl lhi hiS)
      else .unk
  | _, _ => .unk

/-- Key overflow-freedom lemma for 64-bit `shl`: when `|x| ≤ I64_MAX / 2^s`,
    `i64Shl x s = x * 2^s` with zero 64-bit two's-complement wraparound. -/
theorem i64Shl_eq_mul_pow2 (x : Int) (s : Nat)
    (hlo : -(I64_MAX / ((2 ^ s : Nat) : Int)) ≤ x)
    (hhi : x ≤ I64_MAX / ((2 ^ s : Nat) : Int)) :
    i64Shl x s = x * ((2 ^ s : Nat) : Int) := by
  have hp := two_pow_int_pos s
  have hmaxPos : (0 : Int) ≤ I64_MAX := by simp [I64_MAX]
  have hlim_mul : (I64_MAX / ((2 ^ s : Nat) : Int)) * ((2 ^ s : Nat) : Int) ≤ I64_MAX := by
    have hmod := Int.emod_nonneg I64_MAX (by omega : ((2 ^ s : Nat) : Int) ≠ 0)
    have hdiv := Int.ediv_mul_add_emod I64_MAX ((2 ^ s : Nat) : Int)
    omega
  have hprod_hi : x * ((2 ^ s : Nat) : Int) ≤ I64_MAX :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hhi (by omega)) hlim_mul
  have hprod_lo : -I64_MAX ≤ x * ((2 ^ s : Nat) : Int) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hlo (by omega : (0 : Int) ≤ ((2 ^ s : Nat) : Int))
    rw [Int.neg_mul] at h1
    omega
  have hfit_x : fitsI64 x := by
    have hlim_le : I64_MAX / ((2 ^ s : Nat) : Int) ≤ I64_MAX :=
      Int.ediv_le_self ((2 ^ s : Nat) : Int) hmaxPos
    have hmin_le : I64_MIN ≤ -I64_MAX := by decide
    exact ⟨by omega, by omega⟩
  have hfit_prod : fitsI64 (x * ((2 ^ s : Nat) : Int)) := by
    simp only [fitsI64, I64_MIN, I64_MAX] at hprod_lo hprod_hi ⊢
    omega
  unfold i64Shl
  rw [BitVec.toInt_shiftLeft, Nat.shiftLeft_eq]
  have htoInt := i64OfInt_toInt_eq x hfit_x
  rw [BitVec.toInt_eq_toNat_cond] at htoInt
  have hcong : (((i64OfInt x).toNat * 2 ^ s : Nat) : Int).bmod (2 ^ 64) =
      (x * ((2 ^ s : Nat) : Int)).bmod (2 ^ 64) := by
    split at htoInt
    · have hcast : (((i64OfInt x).toNat * 2 ^ s : Nat) : Int) = x * ((2 ^ s : Nat) : Int) := by
        rw [Int.natCast_mul, htoInt]
      rw [hcast]
    · have hnat : ((i64OfInt x).toNat : Int) = x + ((2 ^ 64 : Nat) : Int) := by omega
      have hcast : (((i64OfInt x).toNat * 2 ^ s : Nat) : Int) =
          x * ((2 ^ s : Nat) : Int) + ((2 ^ s : Nat) : Int) * ((2 ^ 64 : Nat) : Int) := by
        rw [Int.natCast_mul, hnat, Int.add_mul, Int.mul_comm ((2 ^ 64 : Nat) : Int)]
      rw [hcast, bmod_add_mul_pow64]
  rw [hcong]
  have hround := i64OfInt_toInt_eq (x * ((2 ^ s : Nat) : Int)) hfit_prod
  unfold i64OfInt at hround
  rw [BitVec.toInt_ofInt] at hround
  exact hround

/-- Shifting by 0 is always the identity on `fitsI64 x` (including `I64_MIN`). -/
theorem i64Shl_zero (x : Int) (hx : fitsI64 x) : i64Shl x 0 = x := by
  unfold i64Shl
  simp only [BitVec.shiftLeft_zero]
  exact i64OfInt_toInt_eq x hx

/-- Theorem 15: `evalShlIv` is sound for ALL signed 64-bit operands under the
    `lim = shr I64_MAX rhi` overflow guard — proving zero 64-bit wraparound. -/
theorem evalShlIv_sound (l r : Iv) (x s : Int)
    (hlwf : l.wf) (hl : l.contains x) (hr : r.contains s) :
    (evalShlIv l r).contains (i64Shl x s.toNat) := by
  cases l with
  | unk => simp [evalShlIv, Iv.contains]
  | bnd llo lhi =>
    cases r with
    | unk => simp [evalShlIv, Iv.contains]
    | bnd rlo rhi =>
      simp only [evalShlIv]
      simp only [Iv.contains] at hl hr
      simp only [Iv.wf] at hlwf
      split
      · simp [Iv.contains]
      · next hok =>
        split
        · next hrhi0 =>
          have hs0 : s.toNat = 0 := by
            have : rhi = 0 := by simpa using hrhi0
            omega
          rw [hs0, i64Shl_zero x ⟨by omega, by omega⟩]
          exact hl
        · next hrhiNe =>
          split
          · next hlim =>
            have hmaxFit : fitsI64 I64_MAX := by simp [fitsI64, I64_MIN, I64_MAX]
            have hlimEq : i64Shr I64_MAX rhi.toNat = I64_MAX / ((2 ^ rhi.toNat : Nat) : Int) :=
              i64Shr_eq_ediv I64_MAX hmaxFit rhi.toNat
            rw [hlimEq] at hlim
            have hs_lo : rlo.toNat ≤ s.toNat := by omega
            have hs_hi : s.toNat ≤ rhi.toNat := by omega
            have hanti : ∀ t : Nat, t ≤ rhi.toNat →
                I64_MAX / ((2 ^ rhi.toNat : Nat) : Int) ≤ I64_MAX / ((2 ^ t : Nat) : Int) :=
              fun t ht => ediv_pow2_antitone_nonneg I64_MAX (by simp [I64_MAX]) ht
            have hx_lim_s := hanti s.toNat hs_hi
            have hx_eq : i64Shl x s.toNat = x * ((2 ^ s.toNat : Nat) : Int) :=
              i64Shl_eq_mul_pow2 x s.toNat (by omega) (by omega)
            have hpow_lo : ((2 ^ rlo.toNat : Nat) : Int) ≤ ((2 ^ s.toNat : Nat) : Int) :=
              Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) hs_lo)
            have hpow_hi : ((2 ^ s.toNat : Nat) : Int) ≤ ((2 ^ rhi.toNat : Nat) : Int) :=
              Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) hs_hi)
            have hps_pos : (0 : Int) ≤ ((2 ^ s.toNat : Nat) : Int) :=
              Int.le_of_lt (two_pow_int_pos s.toNat)
            simp only [Iv.contains]
            rw [hx_eq]
            constructor
            · split
              · next hllo0 =>
                have hrlo_lim := hanti rlo.toNat (by omega)
                rw [i64Shl_eq_mul_pow2 llo rlo.toNat (by omega) (by omega)]
                exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hpow_lo hllo0)
                  (Int.mul_le_mul_of_nonneg_right hl.1 hps_pos)
              · next hlloNeg =>
                rw [i64Shl_eq_mul_pow2 llo rhi.toNat (by omega) (by omega)]
                exact Int.le_trans (Int.mul_le_mul_of_nonpos_left (by omega : llo ≤ 0) hpow_hi)
                  (Int.mul_le_mul_of_nonneg_right hl.1 hps_pos)
            · split
              · next hlhi0 =>
                rw [i64Shl_eq_mul_pow2 lhi rhi.toNat (by omega) (by omega)]
                exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hl.2 hps_pos)
                  (Int.mul_le_mul_of_nonneg_left hpow_hi hlhi0)
              · next hlhiNeg =>
                have hrlo_lim := hanti rlo.toNat (by omega)
                rw [i64Shl_eq_mul_pow2 lhi rlo.toNat (by omega) (by omega)]
                exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hl.2 hps_pos)
                  (Int.mul_le_mul_of_nonpos_left (by omega : lhi ≤ 0) hpow_lo)
          · simp [Iv.contains]

/-! ============================================================================
    PART 3: EXPRESSIONS, CONDITIONAL GUARDS & FLOW-SENSITIVE NARROWING
    ============================================================================ -/

/-- Dotted path key (`x` or `s.f`) identifying a scalar variable or struct/loop field. -/
abbrev PathKey := String

/-- Build dotted field path `varName.fieldName`. -/
def fieldPath (varName fieldName : String) : PathKey :=
  varName ++ "." ++ fieldName

/-- Concrete runtime store mapping path keys to signed 64-bit integers. -/
abbrev CEnv := PathKey → Option Int

/-- Abstract interval environment mapping path keys to closed intervals. -/
abbrev AEnv := PathKey → Iv

/-- Update a concrete store at key `k`. -/
def CEnv.set (σ : CEnv) (k : PathKey) (v : Int) : CEnv :=
  fun k' => if k' == k then some v else σ k'

/-- Update an abstract environment at key `k`. -/
def AEnv.set (Γ : AEnv) (k : PathKey) (iv : Iv) : AEnv :=
  fun k' => if k' == k then iv else Γ k'

/-- Concrete store `σ` soundly satisfies abstract interval environment `Γ`. -/
def EnvSat (σ : CEnv) (Γ : AEnv) : Prop :=
  ∀ k v, σ k = some v → fitsI64 v ∧ (Γ k).contains v

/-- Well-formedness of an abstract interval environment. -/
def AEnvWf (Γ : AEnv) : Prop :=
  ∀ k, (Γ k).wf

/-- Comparison operators for conditional guard narrowing. -/
inductive CmpOp where
  | lt | le | gt | ge | eq | ne
  deriving DecidableEq, Repr

/-- De Morgan negation of a comparison operator (`truth = false`). -/
def CmpOp.neg : CmpOp → CmpOp
  | .lt => .ge
  | .le => .gt
  | .gt => .le
  | .ge => .lt
  | .eq => .ne
  | .ne => .eq

/-- Operand swap of a comparison operator (for narrowing RHS against LHS). -/
def CmpOp.swap : CmpOp → CmpOp
  | .lt => .gt
  | .le => .ge
  | .gt => .lt
  | .ge => .le
  | .eq => .eq
  | .ne => .ne

/-- Concrete evaluation of a comparison operator. -/
def CmpOp.eval (op : CmpOp) (x y : Int) : Bool :=
  match op with
  | .lt => decide (x < y)
  | .le => decide (x ≤ y)
  | .gt => decide (x > y)
  | .ge => decide (x ≥ y)
  | .eq => decide (x = y)
  | .ne => decide (x ≠ y)

theorem CmpOp.eval_neg (op : CmpOp) (x y : Int) :
    op.neg.eval x y = !(op.eval x y) := by
  cases op <;> simp only [CmpOp.neg, CmpOp.eval] <;>
    (apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; try omega)

theorem CmpOp.eval_swap (op : CmpOp) (x y : Int) :
    op.swap.eval y x = op.eval x y := by
  cases op <;> simp only [CmpOp.swap, CmpOp.eval] <;>
    (apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega)

/-- Pure scalar binary operators (arithmetic + bitwise/shift + min/max). -/
inductive ScalarBinOp where
  | add | sub | mul
  | bitAnd | bitOr | bitXor | shr | shl
  | minOp | maxOp
  deriving DecidableEq, Repr

/-- Pure scalar unary operators. -/
inductive ScalarUnOp where
  | neg | bitNot | absOp
  deriving DecidableEq, Repr

mutual
  /-- Expressions in the Stage 1 S9 static range-narrowing core calculus. -/
  inductive Expr where
    | lit (n : Int) : Expr
    | path (k : PathKey) : Expr
    | un (op : ScalarUnOp) (e : Expr) : Expr
    | bin (op : ScalarBinOp) (l r : Expr) : Expr
    | clamp (x lo hi : Expr) : Expr
    | ite (c : Cond) (t e : Expr) : Expr
    deriving DecidableEq

  /-- Boolean guard conditions for flow-sensitive narrowing (`narrow_env_for_cond`). -/
  inductive Cond where
    | cmp (op : CmpOp) (lhs rhs : Expr) : Cond
    | isRange (k : PathKey) (lo hi : Int) (negated : Bool) : Cond
    | not (c : Cond) : Cond
    | and (c1 c2 : Cond) : Cond
    | or (c1 c2 : Cond) : Cond
    deriving DecidableEq
end

/-- Extract path key of an expression if it is a direct variable or dotted field path. -/
def exprPathKey : Expr → Option PathKey
  | .path k => some k
  | _ => none

/-- Narrow a single path key `k` in `Γ` by `k op iv`, mirroring `narrow_one`
    in `static_range_eval_ext.zed` (lines 192-211), including exact `!=` endpoint trimming. -/
def narrowOne (Γ : AEnv) (k : PathKey) (op : CmpOp) (iv : Iv) : AEnv :=
  match iv with
  | .unk => Γ
  | .bnd lo hi =>
    let cur := Γ k
    let nm := match op with
      | .lt => if hi > I64_MIN then cur.isect I64_MIN (hi - 1) else cur
      | .le => cur.isect I64_MIN hi
      | .gt => if lo < I64_MAX then cur.isect (lo + 1) I64_MAX else cur
      | .ge => cur.isect lo I64_MAX
      | .eq => cur.isect lo hi
      | .ne =>
        match cur with
        | .bnd clo chi =>
          if lo == hi && clo == lo && lo < I64_MAX then cur.isect (lo + 1) chi
          else if lo == hi && chi == hi && hi > I64_MIN then cur.isect clo (hi - 1)
          else cur
        | .unk => cur
    Γ.set k nm

/-- Theorem 16: `narrowOne` is sound whenever `σ k = some x`, `iv.contains y`, and `op.eval x y = true`. -/
theorem narrowOne_sound (σ : CEnv) (Γ : AEnv) (k : PathKey) (op : CmpOp) (iv : Iv)
    (x y : Int) (hsat : EnvSat σ Γ) (hk : σ k = some x)
    (hy : iv.contains y) (hcmp : op.eval x y = true) :
    EnvSat σ (narrowOne Γ k op iv) := by
  intro k' v hv
  have ⟨hfitv, hcurv⟩ := hsat k' v hv
  cases iv with
  | unk => exact ⟨hfitv, hcurv⟩
  | bnd lo hi =>
    simp only [narrowOne, AEnv.set]
    by_cases heq : (k' == k) = true
    · simp only [heq, ↓reduceIte]
      have hkEq : k' = k := by simpa using heq
      subst hkEq
      have hvx : v = x := by rw [hk] at hv; exact Option.some.inj hv.symm
      subst hvx
      simp only [Iv.contains] at hy
      refine ⟨hfitv, ?_⟩
      cases op with
      | lt =>
        simp only [CmpOp.eval, decide_eq_true_eq] at hcmp
        dsimp only
        split
        · exact iv_isect_sound (Γ k') I64_MIN (hi - 1) v hfitv hcurv hfitv.1 (by omega)
        · exact hcurv
      | le =>
        simp only [CmpOp.eval, decide_eq_true_eq] at hcmp
        exact iv_isect_sound (Γ k') I64_MIN hi v hfitv hcurv hfitv.1 (by omega)
      | gt =>
        simp only [CmpOp.eval, decide_eq_true_eq] at hcmp
        dsimp only
        split
        · exact iv_isect_sound (Γ k') (lo + 1) I64_MAX v hfitv hcurv (by omega) hfitv.2
        · exact hcurv
      | ge =>
        simp only [CmpOp.eval, decide_eq_true_eq] at hcmp
        exact iv_isect_sound (Γ k') lo I64_MAX v hfitv hcurv (by omega) hfitv.2
      | eq =>
        simp only [CmpOp.eval, decide_eq_true_eq] at hcmp
        exact iv_isect_sound (Γ k') lo hi v hfitv hcurv (by omega) (by omega)
      | ne =>
        simp only [CmpOp.eval, decide_eq_true_eq] at hcmp
        dsimp only
        cases hgk : Γ k' with
        | unk =>
          rw [hgk] at hcurv
          exact hcurv
        | bnd clo chi =>
          rw [hgk] at hcurv
          simp only [Iv.contains] at hcurv
          dsimp only
          split
          · next hc1 =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc1
            exact iv_isect_sound (.bnd clo chi) (lo + 1) chi v hfitv hcurv (by omega) hcurv.2
          · split
            · next hc2 =>
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc2
              exact iv_isect_sound (.bnd clo chi) clo (hi - 1) v hfitv hcurv hcurv.1 (by omega)
            · exact hcurv
    · simp only [heq]
      exact ⟨hfitv, hcurv⟩

/-- Theorem 17: Narrowing key `k1` leaves every distinct key `k2 ≠ k1` untouched
    (sibling-field isolation). -/
theorem narrowOne_other_key_unchanged (Γ : AEnv) (k1 k2 : PathKey)
    (op : CmpOp) (iv : Iv) (hne : k2 ≠ k1) :
    (narrowOne Γ k1 op iv) k2 = Γ k2 := by
  cases iv with
  | unk => rfl
  | bnd lo hi =>
    simp only [narrowOne, AEnv.set, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]

/-- Overflow-safe unary interval transfer (`eval_expr_int_interval` & `eval_call_iv_vals`). -/
def evalUnIv (op : ScalarUnOp) (l : Iv) : Iv :=
  match op with
  | .neg =>
    match l with
    | .bnd lo hi => if lo == I64_MIN then .unk else .bnd (0 - hi) (0 - lo)
    | .unk => .unk
  | .bitNot => evalBitNotIv l
  | .absOp =>
    match l with
    | .bnd lo hi =>
      if lo > I64_MIN then
        let alo := if lo ≥ 0 then lo else if hi ≤ 0 then 0 - hi else 0
        let ahi := max (if lo < 0 then 0 - lo else lo) (if hi < 0 then 0 - hi else hi)
        .bnd alo ahi
      else .bnd 0 I64_MAX
    | .unk => .bnd 0 I64_MAX

/-- Overflow-safe binary interval transfer (`eval_bin_iv` & `eval_call_iv_vals`). -/
def evalBinIv (op : ScalarBinOp) (l r : Iv) : Iv :=
  match op with
  | .add =>
    match l, r with
    | .bnd llo lhi, .bnd rlo rhi =>
      if llo ≥ -HALF_I64_MAX ∧ lhi ≤ HALF_I64_MAX ∧ rlo ≥ -HALF_I64_MAX ∧ rhi ≤ HALF_I64_MAX then
        .bnd (llo + rlo) (lhi + rhi)
      else .unk
    | _, _ => .unk
  | .sub =>
    match l, r with
    | .bnd llo lhi, .bnd rlo rhi =>
      if llo ≥ -HALF_I64_MAX ∧ lhi ≤ HALF_I64_MAX ∧ rlo ≥ -HALF_I64_MAX ∧ rhi ≤ HALF_I64_MAX then
        .bnd (llo - rhi) (lhi - rlo)
      else .unk
    | _, _ => .unk
  | .mul =>
    match l, r with
    | .bnd llo lhi, .bnd rlo rhi =>
      if llo ≥ -MUL_SAFE_LIM ∧ lhi ≤ MUL_SAFE_LIM ∧ rlo ≥ -MUL_SAFE_LIM ∧ rhi ≤ MUL_SAFE_LIM then
        let p1 := llo * rlo
        let p2 := llo * rhi
        let p3 := lhi * rlo
        let p4 := lhi * rhi
        .bnd (min (min p1 p2) (min p3 p4)) (max (max p1 p2) (max p3 p4))
      else .unk
    | _, _ => .unk
  | .bitAnd => evalBitAndIv l r
  | .bitOr => evalBitOrIv l r
  | .bitXor => evalBitXorIv l r
  | .shr => evalShrIv l r
  | .shl => evalShlIv l r
  | .minOp =>
    match l, r with
    | .bnd llo lhi, .bnd rlo rhi => .bnd (min llo rlo) (min lhi rhi)
    | .bnd _ lhi, .unk => .bnd I64_MIN lhi
    | .unk, .bnd _ rhi => .bnd I64_MIN rhi
    | .unk, .unk => .unk
  | .maxOp =>
    match l, r with
    | .bnd llo lhi, .bnd rlo rhi => .bnd (max llo rlo) (max lhi rhi)
    | .bnd llo _, .unk => .bnd llo I64_MAX
    | .unk, .bnd rlo _ => .bnd rlo I64_MAX
    | .unk, .unk => .unk

/-- Concrete unary evaluation (returns `none` on signed 64-bit overflow like `-I64_MIN`). -/
def evalUnConcrete (op : ScalarUnOp) (x : Int) : Option Int :=
  match op with
  | .neg => if x == I64_MIN then none else some (0 - x)
  | .bitNot => some (i64BitNot x)
  | .absOp => if x == I64_MIN then none else some (if x < 0 then 0 - x else x)

/-- Concrete binary evaluation (returns `none` on signed 64-bit arithmetic overflow or OOB shift). -/
def evalBinConcrete (op : ScalarBinOp) (x y : Int) : Option Int :=
  match op with
  | .add => let r := x + y; if decide (fitsI64 r) then some r else none
  | .sub => let r := x - y; if decide (fitsI64 r) then some r else none
  | .mul => let r := x * y; if decide (fitsI64 r) then some r else none
  | .bitAnd => some (i64BitAnd x y)
  | .bitOr => some (i64BitOr x y)
  | .bitXor => some (i64BitXor x y)
  | .shr => if 0 ≤ y ∧ y ≤ 63 then some (i64Shr x y.toNat) else none
  | .shl => if 0 ≤ y ∧ y ≤ 63 then some (i64Shl x y.toNat) else none
  | .minOp => some (min x y)
  | .maxOp => some (max x y)

/-- Concrete clamp evaluation (`lo ≤ hi` required). -/
def evalClampConcrete (x lo hi : Int) : Option Int :=
  if lo ≤ hi then some (min (max x lo) hi) else none

/-- Abstract clamp interval transfer (`eval_call_iv_vals` line 328). -/
def evalClampIv (r h : Iv) : Iv :=
  match r, h with
  | .bnd rlo rhi, .bnd hlo hhi =>
    if rhi ≤ hlo then .bnd rlo hhi else .unk
  | _, _ => .unk

mutual
  /-- Concrete big-step expression evaluator (yields `some v` with `fitsI64 v`). -/
  def evalExpr (σ : CEnv) : Expr → Option Int
    | .lit n => if decide (fitsI64 n) then some n else none
    | .path k => σ k
    | .un op e =>
      match evalExpr σ e with
      | none => none
      | some v => evalUnConcrete op v
    | .bin op l r =>
      match evalExpr σ l, evalExpr σ r with
      | some vl, some vr => evalBinConcrete op vl vr
      | _, _ => none
    | .clamp x lo hi =>
      match evalExpr σ x, evalExpr σ lo, evalExpr σ hi with
      | some vx, some vlo, some vhi => evalClampConcrete vx vlo vhi
      | _, _, _ => none
    | .ite c t e =>
      match evalCond σ c with
      | some true => evalExpr σ t
      | some false => evalExpr σ e
      | none => none

  /-- Concrete big-step boolean condition evaluator. -/
  def evalCond (σ : CEnv) : Cond → Option Bool
    | .cmp op lhs rhs =>
      match evalExpr σ lhs, evalExpr σ rhs with
      | some vl, some vr => some (op.eval vl vr)
      | _, _ => none
    | .isRange k lo hi negated =>
      match σ k with
      | some v =>
        let inR := decide (lo ≤ v ∧ v ≤ hi)
        some (if negated then !inR else inR)
      | none => none
    | .not c =>
      match evalCond σ c with
      | some b => some (!b)
      | none => none
    | .and c1 c2 =>
      match evalCond σ c1, evalCond σ c2 with
      | some b1, some b2 => some (b1 && b2)
      | _, _ => none
    | .or c1 c2 =>
      match evalCond σ c1, evalCond σ c2 with
      | some b1, some b2 => some (b1 || b2)
      | _, _ => none
end

mutual
  /-- Abstract expression interval evaluator (`eval_expr_int_interval` in `static_range_eval.zed`). -/
  def evalExprIv (Γ : AEnv) : Expr → Iv
    | .lit n => if decide (fitsI64 n) then .bnd n n else .unk
    | .path k => Γ k
    | .un op e => evalUnIv op (evalExprIv Γ e)
    | .bin op l r => evalBinIv op (evalExprIv Γ l) (evalExprIv Γ r)
    | .clamp _ lo hi => evalClampIv (evalExprIv Γ lo) (evalExprIv Γ hi)
    | .ite c t e =>
      let ivT := evalExprIv (narrowCond Γ c true) t
      let ivE := evalExprIv (narrowCond Γ c false) e
      ivT.join ivE

  /-- Flow-sensitive condition narrowing (`narrow_env_for_cond` in `static_range_eval.zed`). -/
  def narrowCond (Γ : AEnv) (c : Cond) (truth : Bool) : AEnv :=
    match c with
    | .not inner => narrowCond Γ inner (!truth)
    | .and c1 c2 =>
      if truth then narrowCond (narrowCond Γ c1 true) c2 true else Γ
    | .or c1 c2 =>
      if !truth then narrowCond (narrowCond Γ c1 false) c2 false else Γ
    | .cmp op lhs rhs =>
      let cc := if truth then op else op.neg
      let sw := cc.swap
      let ivR := evalExprIv Γ rhs
      let ivL := evalExprIv Γ lhs
      let Γ1 := match exprPathKey lhs with
        | some k => narrowOne Γ k cc ivR
        | none => Γ
      match exprPathKey rhs with
      | some k => narrowOne Γ1 k sw ivL
      | none => Γ1
    | .isRange k lo hi negated =>
      if truth == !negated then
        Γ.set k ((Γ k).isect lo hi)
      else Γ
end

/-- Helper: product of two integers bounded in `[-MUL_SAFE_LIM, MUL_SAFE_LIM]` fits in `i64`. -/
theorem mul_safe_lim_fitsI64 (a b : Int)
    (ha : -MUL_SAFE_LIM ≤ a ∧ a ≤ MUL_SAFE_LIM)
    (hb : -MUL_SAFE_LIM ≤ b ∧ b ≤ MUL_SAFE_LIM) :
    fitsI64 (a * b) := by
  have hsq : MUL_SAFE_LIM * MUL_SAFE_LIM ≤ I64_MAX := by decide
  have hneg : I64_MIN ≤ -(MUL_SAFE_LIM * MUL_SAFE_LIM) := by decide
  have hab : -(MUL_SAFE_LIM * MUL_SAFE_LIM) ≤ a * b ∧ a * b ≤ MUL_SAFE_LIM * MUL_SAFE_LIM := by
    by_cases ha0 : 0 ≤ a
    · have h1 := Int.mul_le_mul_of_nonneg_left hb.1 ha0
      have h2 := Int.mul_le_mul_of_nonneg_left hb.2 ha0
      have h3 := Int.mul_le_mul_of_nonneg_right ha.2 (by decide : (0 : Int) ≤ MUL_SAFE_LIM)
      have h4 := Int.mul_le_mul_of_nonpos_right ha.2 (by decide : -MUL_SAFE_LIM ≤ 0)
      rw [Int.mul_neg] at h4
      exact ⟨Int.le_trans h4 h1, Int.le_trans h2 h3⟩
    · have haLe : a ≤ 0 := by omega
      have h1 := Int.mul_le_mul_of_nonpos_left haLe hb.2
      have h2 := Int.mul_le_mul_of_nonpos_left haLe hb.1
      have h3 := Int.mul_le_mul_of_nonneg_right ha.1 (by decide : (0 : Int) ≤ MUL_SAFE_LIM)
      have h4 := Int.mul_le_mul_of_nonpos_right ha.1 (by decide : -MUL_SAFE_LIM ≤ 0)
      rw [Int.neg_mul] at h3
      rw [Int.neg_mul_neg] at h4
      exact ⟨Int.le_trans h3 h1, Int.le_trans h2 h4⟩
  exact ⟨Int.le_trans hneg hab.1, Int.le_trans hab.2 hsq⟩

/-- Soundness of `evalUnIv` and preservation of `fitsI64`. -/
theorem evalUnIv_sound (op : ScalarUnOp) (l : Iv) (x r : Int)
    (hx : fitsI64 x) (hl : l.contains x) (heval : evalUnConcrete op x = some r) :
    fitsI64 r ∧ (evalUnIv op l).contains r := by
  cases op with
  | neg =>
    simp only [evalUnConcrete] at heval
    split at heval
    · cases heval
    · next hne =>
      have hr : r = 0 - x := (Option.some.inj heval).symm
      subst hr
      have hne' : x ≠ I64_MIN := by simpa using hne
      have hfitr : fitsI64 (0 - x) := by
        simp only [fitsI64, I64_MIN, I64_MAX] at hx hne' ⊢
        omega
      refine ⟨hfitr, ?_⟩
      cases l with
      | unk => simp [evalUnIv, Iv.contains]
      | bnd lo hi =>
        simp only [evalUnIv]
        split
        · simp [Iv.contains]
        · simp only [Iv.contains] at hl ⊢
          omega
  | bitNot =>
    simp only [evalUnConcrete] at heval
    have hr : r = i64BitNot x := (Option.some.inj heval).symm
    subst hr
    exact ⟨bv64_toInt_fitsI64 _, evalBitNotIv_sound l x hx hl⟩
  | absOp =>
    simp only [evalUnConcrete] at heval
    split at heval
    · cases heval
    · next hne =>
      have hr : r = (if x < 0 then 0 - x else x) := (Option.some.inj heval).symm
      subst hr
      have hne' : x ≠ I64_MIN := by simpa using hne
      have hfitr : fitsI64 (if x < 0 then 0 - x else x) := by
        simp only [fitsI64, I64_MIN, I64_MAX] at hx hne' ⊢
        split <;> omega
      refine ⟨hfitr, ?_⟩
      cases l with
      | unk =>
        simp only [evalUnIv, Iv.contains]
        simp only [fitsI64, I64_MIN, I64_MAX] at hx hne' ⊢
        split <;> omega
      | bnd lo hi =>
        simp only [evalUnIv]
        simp only [Iv.contains] at hl
        split
        · simp only [Iv.contains]
          split <;> split <;> try split <;> omega
        · simp only [Iv.contains]
          simp only [fitsI64, I64_MIN, I64_MAX] at hx hne' ⊢
          split <;> omega

/-- Soundness of `evalBinIv` and preservation of `fitsI64`. -/
theorem evalBinIv_sound (op : ScalarBinOp) (l r : Iv) (x y res : Int)
    (hx : fitsI64 x) (hy : fitsI64 y)
    (hlwf : l.wf) (hrwf : r.wf)
    (hl : l.contains x) (hr : r.contains y)
    (heval : evalBinConcrete op x y = some res) :
    fitsI64 res ∧ (evalBinIv op l r).contains res := by
  cases op with
  | add =>
    simp only [evalBinConcrete] at heval
    split at heval
    · next hfit =>
      have hres : res = x + y := (Option.some.inj heval).symm
      subst hres
      refine ⟨of_decide_eq_true hfit, ?_⟩
      cases l with
      | unk => simp [evalBinIv, Iv.contains]
      | bnd llo lhi =>
        cases r with
        | unk => simp [evalBinIv, Iv.contains]
        | bnd rlo rhi =>
          simp only [evalBinIv]
          split
          · simp only [Iv.contains] at hl hr ⊢; omega
          · simp [Iv.contains]
    · cases heval
  | sub =>
    simp only [evalBinConcrete] at heval
    split at heval
    · next hfit =>
      have hres : res = x - y := (Option.some.inj heval).symm
      subst hres
      refine ⟨of_decide_eq_true hfit, ?_⟩
      cases l with
      | unk => simp [evalBinIv, Iv.contains]
      | bnd llo lhi =>
        cases r with
        | unk => simp [evalBinIv, Iv.contains]
        | bnd rlo rhi =>
          simp only [evalBinIv]
          split
          · simp only [Iv.contains] at hl hr ⊢; omega
          · simp [Iv.contains]
    · cases heval
  | mul =>
    simp only [evalBinConcrete] at heval
    split at heval
    · next hfit =>
      have hres : res = x * y := (Option.some.inj heval).symm
      subst hres
      refine ⟨of_decide_eq_true hfit, ?_⟩
      cases l with
      | unk => simp [evalBinIv, Iv.contains]
      | bnd llo lhi =>
        cases r with
        | unk => simp [evalBinIv, Iv.contains]
        | bnd rlo rhi =>
          simp only [evalBinIv]
          split
          · simp only [Iv.contains] at hl hr ⊢
            have h1 : min (min (llo * rlo) (llo * rhi)) (min (lhi * rlo) (lhi * rhi)) ≤ x * y := by
              by_cases hx0 : 0 ≤ x
              · have hxy := Int.mul_le_mul_of_nonneg_left hr.1 hx0
                by_cases hrlo0 : 0 ≤ rlo
                · have hlr := Int.mul_le_mul_of_nonneg_right hl.1 hrlo0; omega
                · have hlr := Int.mul_le_mul_of_nonpos_right hl.2 (by omega : rlo ≤ 0); omega
              · have hxy := Int.mul_le_mul_of_nonpos_left (by omega : x ≤ 0) hr.2
                by_cases hrhi0 : 0 ≤ rhi
                · have hlr := Int.mul_le_mul_of_nonneg_right hl.1 hrhi0; omega
                · have hlr := Int.mul_le_mul_of_nonpos_right hl.2 (by omega : rhi ≤ 0); omega
            have h2 : x * y ≤ max (max (llo * rlo) (llo * rhi)) (max (lhi * rlo) (lhi * rhi)) := by
              by_cases hx0 : 0 ≤ x
              · have hxy := Int.mul_le_mul_of_nonneg_left hr.2 hx0
                by_cases hrhi0 : 0 ≤ rhi
                · have hlr := Int.mul_le_mul_of_nonneg_right hl.2 hrhi0; omega
                · have hlr := Int.mul_le_mul_of_nonpos_right hl.1 (by omega : rhi ≤ 0); omega
              · have hxy := Int.mul_le_mul_of_nonpos_left (by omega : x ≤ 0) hr.1
                by_cases hrlo0 : 0 ≤ rlo
                · have hlr := Int.mul_le_mul_of_nonneg_right hl.2 hrlo0; omega
                · have hlr := Int.mul_le_mul_of_nonpos_right hl.1 (by omega : rlo ≤ 0); omega
            exact ⟨h1, h2⟩
          · simp [Iv.contains]
    · cases heval
  | bitAnd =>
    simp only [evalBinConcrete] at heval
    have hres : res = i64BitAnd x y := (Option.some.inj heval).symm
    subst hres
    exact ⟨bv64_toInt_fitsI64 _, evalBitAndIv_sound l r x y hx hy hl hr⟩
  | bitOr =>
    simp only [evalBinConcrete] at heval
    have hres : res = i64BitOr x y := (Option.some.inj heval).symm
    subst hres
    exact ⟨bv64_toInt_fitsI64 _, evalBitOrIv_sound l r x y hx hy hlwf hrwf hl hr⟩
  | bitXor =>
    simp only [evalBinConcrete] at heval
    have hres : res = i64BitXor x y := (Option.some.inj heval).symm
    subst hres
    exact ⟨bv64_toInt_fitsI64 _, evalBitXorIv_sound l r x y hx hy hlwf hrwf hl hr⟩
  | shr =>
    simp only [evalBinConcrete] at heval
    split at heval
    · have hres : res = i64Shr x y.toNat := (Option.some.inj heval).symm
      subst hres
      exact ⟨bv64_toInt_fitsI64 _, evalShrIv_sound l r x y hx hlwf hl hr⟩
    · cases heval
  | shl =>
    simp only [evalBinConcrete] at heval
    split at heval
    · have hres : res = i64Shl x y.toNat := (Option.some.inj heval).symm
      subst hres
      exact ⟨bv64_toInt_fitsI64 _, evalShlIv_sound l r x y hlwf hl hr⟩
    · cases heval
  | minOp =>
    simp only [evalBinConcrete] at heval
    have hres : res = min x y := (Option.some.inj heval).symm
    subst hres
    have hfitr : fitsI64 (min x y) := by simp only [fitsI64] at hx hy ⊢; omega
    refine ⟨hfitr, ?_⟩
    cases l with
    | unk =>
      cases r with
      | unk => simp [evalBinIv, Iv.contains]
      | bnd rlo rhi => simp only [evalBinIv, Iv.contains] at hr hfitr ⊢; omega
    | bnd llo lhi =>
      cases r with
      | unk => simp only [evalBinIv, Iv.contains] at hl hfitr ⊢; omega
      | bnd rlo rhi => simp only [evalBinIv, Iv.contains] at hl hr ⊢; omega
  | maxOp =>
    simp only [evalBinConcrete] at heval
    have hres : res = max x y := (Option.some.inj heval).symm
    subst hres
    have hfitr : fitsI64 (max x y) := by simp only [fitsI64] at hx hy ⊢; omega
    refine ⟨hfitr, ?_⟩
    cases l with
    | unk =>
      cases r with
      | unk => simp [evalBinIv, Iv.contains]
      | bnd rlo rhi => simp only [evalBinIv, Iv.contains] at hr hfitr ⊢; omega
    | bnd llo lhi =>
      cases r with
      | unk => simp only [evalBinIv, Iv.contains] at hl hfitr ⊢; omega
      | bnd rlo rhi => simp only [evalBinIv, Iv.contains] at hl hr ⊢; omega

/-- Well-formedness preservation for `evalUnIv`. -/
theorem evalUnIv_wf (op : ScalarUnOp) (l : Iv) (hl : l.wf) : (evalUnIv op l).wf := by
  cases op with
  | neg =>
    cases l with
    | unk => simp [evalUnIv, Iv.wf]
    | bnd lo hi =>
      simp only [evalUnIv]
      simp only [Iv.wf] at hl
      split
      · simp [Iv.wf]
      · next hne =>
        have hne' : lo ≠ I64_MIN := by simpa using hne
        simp only [Iv.wf, I64_MIN, I64_MAX] at hl hne' ⊢
        omega
  | bitNot =>
    cases l with
    | unk => simp [evalUnIv, evalBitNotIv, Iv.wf]
    | bnd lo hi =>
      simp only [evalUnIv, evalBitNotIv, Iv.wf, I64_MIN, I64_MAX] at hl ⊢
      omega
  | absOp =>
    cases l with
    | unk => simp [evalUnIv, Iv.wf, I64_MIN, I64_MAX]
    | bnd lo hi =>
      simp only [evalUnIv]
      simp only [Iv.wf] at hl
      split
      · next hgt =>
        simp only [Iv.wf, I64_MIN, I64_MAX] at hl hgt ⊢
        split <;> try split <;> omega
      · simp [Iv.wf, I64_MIN, I64_MAX]

/-- Well-formedness preservation for `evalBinIv`. -/
theorem evalBinIv_wf (op : ScalarBinOp) (l r : Iv) (hl : l.wf) (hr : r.wf) :
    (evalBinIv op l r).wf := by
  cases op with
  | add =>
    cases l with
    | unk => simp [evalBinIv, Iv.wf]
    | bnd llo lhi =>
      cases r with
      | unk => simp [evalBinIv, Iv.wf]
      | bnd rlo rhi =>
        simp only [evalBinIv]
        simp only [Iv.wf] at hl hr
        split
        · next hlim => simp only [Iv.wf, I64_MIN, I64_MAX, HALF_I64_MAX] at hl hr hlim ⊢; omega
        · simp [Iv.wf]
  | sub =>
    cases l with
    | unk => simp [evalBinIv, Iv.wf]
    | bnd llo lhi =>
      cases r with
      | unk => simp [evalBinIv, Iv.wf]
      | bnd rlo rhi =>
        simp only [evalBinIv]
        simp only [Iv.wf] at hl hr
        split
        · next hlim => simp only [Iv.wf, I64_MIN, I64_MAX, HALF_I64_MAX] at hl hr hlim ⊢; omega
        · simp [Iv.wf]
  | mul =>
    cases l with
    | unk => simp [evalBinIv, Iv.wf]
    | bnd llo lhi =>
      cases r with
      | unk => simp [evalBinIv, Iv.wf]
      | bnd rlo rhi =>
        simp only [evalBinIv]
        simp only [Iv.wf] at hl hr
        split
        · next hlim =>
          have h1 := mul_safe_lim_fitsI64 llo rlo ⟨hlim.1, by omega⟩ ⟨hlim.2.2.1, by omega⟩
          have h2 := mul_safe_lim_fitsI64 llo rhi ⟨hlim.1, by omega⟩ ⟨by omega, hlim.2.2.2⟩
          have h3 := mul_safe_lim_fitsI64 lhi rlo ⟨by omega, hlim.2.1⟩ ⟨hlim.2.2.1, by omega⟩
          have h4 := mul_safe_lim_fitsI64 lhi rhi ⟨by omega, hlim.2.1⟩ ⟨by omega, hlim.2.2.2⟩
          simp only [Iv.wf]
          omega
        · simp [Iv.wf]
  | bitAnd =>
    cases l with
    | unk =>
      cases r with
      | unk => simp [evalBinIv, evalBitAndIv, Iv.wf]
      | bnd rlo rhi =>
        simp only [evalBinIv, evalBitAndIv]
        simp only [Iv.wf] at hr
        split
        · simp only [Iv.wf, I64_MIN, I64_MAX] at hr ⊢; omega
        · simp [Iv.wf]
    | bnd llo lhi =>
      cases r with
      | unk =>
        simp only [evalBinIv, evalBitAndIv]
        simp only [Iv.wf] at hl
        split
        · simp only [Iv.wf, I64_MIN, I64_MAX] at hl ⊢; omega
        · simp [Iv.wf]
      | bnd rlo rhi =>
        simp only [evalBinIv, evalBitAndIv]
        simp only [Iv.wf] at hl hr
        split
        · simp only [Iv.wf, I64_MIN, I64_MAX] at hl hr ⊢; omega
        · split
          · simp only [Iv.wf, I64_MIN, I64_MAX] at hl ⊢; omega
          · split
            · simp only [Iv.wf, I64_MIN, I64_MAX] at hr ⊢; omega
            · simp [Iv.wf, I64_MIN, I64_MAX]
  | bitOr =>
    cases l with
    | unk => simp [evalBinIv, evalBitOrIv, Iv.wf]
    | bnd llo lhi =>
      cases r with
      | unk => simp [evalBinIv, evalBitOrIv, Iv.wf]
      | bnd rlo rhi =>
        simp only [evalBinIv, evalBitOrIv]
        simp only [Iv.wf] at hl hr
        split
        · next hnn =>
          obtain ⟨_, _, _, hle, hmax⟩ := bitUb_pow2_sub_one (max lhi rhi) (by omega) (by omega)
          simp only [Iv.wf, I64_MIN]
          omega
        · simp [Iv.wf, I64_MIN, I64_MAX]
  | bitXor =>
    cases l with
    | unk => simp [evalBinIv, evalBitXorIv, Iv.wf]
    | bnd llo lhi =>
      cases r with
      | unk => simp [evalBinIv, evalBitXorIv, Iv.wf]
      | bnd rlo rhi =>
        simp only [evalBinIv, evalBitXorIv]
        simp only [Iv.wf] at hl hr
        split
        · next hnn =>
          obtain ⟨_, _, _, hle, hmax⟩ := bitUb_pow2_sub_one (max lhi rhi) (by omega) (by omega)
          simp only [Iv.wf, I64_MIN]
          omega
        · simp [Iv.wf, I64_MIN, I64_MAX]
  | shr =>
    cases l with
    | unk => simp [evalBinIv, evalShrIv, Iv.wf]
    | bnd llo lhi =>
      cases r with
      | unk => simp [evalBinIv, evalShrIv, Iv.wf]
      | bnd rlo rhi =>
        simp only [evalBinIv, evalShrIv]
        simp only [Iv.wf] at hl hr
        split
        · simp [Iv.wf]
        · next hok =>
          have hloF := bv64_toInt_fitsI64 ((i64OfInt llo).sshiftRight (if llo ≥ 0 then rhi.toNat else rlo.toNat))
          have hhiF := bv64_toInt_fitsI64 ((i64OfInt lhi).sshiftRight (if lhi ≥ 0 then rlo.toNat else rhi.toNat))
          have hmid := evalShrIv_sound (.bnd llo lhi) (.bnd rlo rhi) llo rlo
            ⟨hl.1, by omega⟩ hl ⟨Int.le_refl llo, hl.2.1⟩ ⟨Int.le_refl rlo, hr.2.1⟩
          simp only [evalShrIv, hok, ↓reduceIte, Iv.contains] at hmid
          simp only [Iv.wf, i64Shr] at hloF hhiF hmid ⊢
          exact ⟨hloF.1, Int.le_trans hmid.1 hmid.2, hhiF.2⟩
  | shl =>
    cases l with
    | unk => simp [evalBinIv, evalShlIv, Iv.wf]
    | bnd llo lhi =>
      cases r with
      | unk => simp [evalBinIv, evalShlIv, Iv.wf]
      | bnd rlo rhi =>
        simp only [evalBinIv, evalShlIv]
        simp only [Iv.wf] at hl hr
        split
        · simp [Iv.wf]
        · next hok =>
          split
          · simp only [Iv.wf]; exact hl
          · next hne =>
            split
            · next hlim =>
              have hloF := bv64_toInt_fitsI64 ((i64OfInt llo) <<< (if llo ≥ 0 then rlo.toNat else rhi.toNat))
              have hhiF := bv64_toInt_fitsI64 ((i64OfInt lhi) <<< (if lhi ≥ 0 then rhi.toNat else rlo.toNat))
              have hmid := evalShlIv_sound (.bnd llo lhi) (.bnd rlo rhi) llo rlo
                hl ⟨Int.le_refl llo, hl.2.1⟩ ⟨Int.le_refl rlo, hr.2.1⟩
              simp only [evalShlIv, hok, hne, hlim, ↓reduceIte, Iv.contains] at hmid
              simp only [Iv.wf, i64Shl] at hloF hhiF hmid ⊢
              exact ⟨hloF.1, Int.le_trans hmid.1 hmid.2, hhiF.2⟩
            · simp [Iv.wf]
  | minOp =>
    cases l with
    | unk =>
      cases r with
      | unk => simp [evalBinIv, Iv.wf]
      | bnd rlo rhi => simp only [evalBinIv, Iv.wf] at hr ⊢; omega
    | bnd llo lhi =>
      cases r with
      | unk => simp only [evalBinIv, Iv.wf] at hl ⊢; omega
      | bnd rlo rhi => simp only [evalBinIv, Iv.wf] at hl hr ⊢; omega
  | maxOp =>
    cases l with
    | unk =>
      cases r with
      | unk => simp [evalBinIv, Iv.wf]
      | bnd rlo rhi => simp only [evalBinIv, Iv.wf] at hr ⊢; omega
    | bnd llo lhi =>
      cases r with
      | unk => simp only [evalBinIv, Iv.wf] at hl ⊢; omega
      | bnd rlo rhi => simp only [evalBinIv, Iv.wf] at hl hr ⊢; omega

/-- Well-formedness preservation for `narrowOne`. -/
theorem narrowOne_wf (Γ : AEnv) (k : PathKey) (op : CmpOp) (iv : Iv) (hwf : AEnvWf Γ) :
    AEnvWf (narrowOne Γ k op iv) := by
  intro k'
  cases iv with
  | unk => exact hwf k'
  | bnd lo hi =>
    simp only [narrowOne, AEnv.set]
    by_cases heq : (k' == k) = true
    · simp only [heq, ↓reduceIte]
      have hcur := hwf k
      cases op with
      | lt => dsimp only; split; exact iv_isect_preserves_wf _ _ _ hcur; exact hcur
      | le => exact iv_isect_preserves_wf _ _ _ hcur
      | gt => dsimp only; split; exact iv_isect_preserves_wf _ _ _ hcur; exact hcur
      | ge => exact iv_isect_preserves_wf _ _ _ hcur
      | eq => exact iv_isect_preserves_wf _ _ _ hcur
      | ne =>
        dsimp only
        cases hgk : Γ k with
        | unk => exact trivial
        | bnd clo chi =>
          rw [hgk] at hcur
          dsimp only
          split
          · exact iv_isect_preserves_wf _ _ _ hcur
          · split
            · exact iv_isect_preserves_wf _ _ _ hcur
            · exact hcur
    · simp only [heq]
      exact hwf k'

/-! Theorem 18: Mutual well-formedness preservation for `evalExprIv` and `narrowCond`. -/
mutual
  theorem evalExprIv_wf (Γ : AEnv) (hwf : AEnvWf Γ) :
      ∀ (e : Expr), (evalExprIv Γ e).wf
    | .lit n => by
      simp only [evalExprIv]
      split
      · next h =>
        have hf := of_decide_eq_true h
        simp only [Iv.wf, fitsI64] at hf ⊢
        omega
      · simp [Iv.wf]
    | .path k => hwf k
    | .un op e => evalUnIv_wf op (evalExprIv Γ e) (evalExprIv_wf Γ hwf e)
    | .bin op l r => evalBinIv_wf op (evalExprIv Γ l) (evalExprIv Γ r)
        (evalExprIv_wf Γ hwf l) (evalExprIv_wf Γ hwf r)
    | .clamp _ lo hi => by
      have hlo := evalExprIv_wf Γ hwf lo
      have hhi := evalExprIv_wf Γ hwf hi
      simp only [evalExprIv]
      cases h1 : evalExprIv Γ lo with
      | unk => simp [evalClampIv, Iv.wf]
      | bnd rlo rhi =>
        cases h2 : evalExprIv Γ hi with
        | unk => simp [evalClampIv, Iv.wf]
        | bnd hlo' hhi' =>
          rw [h1] at hlo; rw [h2] at hhi
          simp only [evalClampIv]
          simp only [Iv.wf] at hlo hhi
          split
          · simp only [Iv.wf]; omega
          · simp [Iv.wf]
    | .ite c t e => by
      have hT := evalExprIv_wf (narrowCond Γ c true) (narrowCond_wf Γ hwf c true) t
      have hE := evalExprIv_wf (narrowCond Γ c false) (narrowCond_wf Γ hwf c false) e
      simp only [evalExprIv]
      cases h1 : evalExprIv (narrowCond Γ c true) t with
      | unk => simp [Iv.join, Iv.wf]
      | bnd l1 h1' =>
        cases h2 : evalExprIv (narrowCond Γ c false) e with
        | unk => simp [Iv.join, Iv.wf]
        | bnd l2 h2' =>
          rw [h1] at hT; rw [h2] at hE
          simp only [Iv.join, Iv.wf] at hT hE ⊢
          omega

  theorem narrowCond_wf (Γ : AEnv) (hwf : AEnvWf Γ) :
      ∀ (c : Cond) (truth : Bool), AEnvWf (narrowCond Γ c truth)
    | .not inner, truth => narrowCond_wf Γ hwf inner (!truth)
    | .and c1 c2, truth => by
      simp only [narrowCond]
      split
      · exact narrowCond_wf (narrowCond Γ c1 true) (narrowCond_wf Γ hwf c1 true) c2 true
      · exact hwf
    | .or c1 c2, truth => by
      simp only [narrowCond]
      split
      · exact narrowCond_wf (narrowCond Γ c1 false) (narrowCond_wf Γ hwf c1 false) c2 false
      · exact hwf
    | .cmp op lhs rhs, truth => by
      simp only [narrowCond]
      have hwf1 : AEnvWf (match exprPathKey lhs with
          | some k => narrowOne Γ k (if truth then op else op.neg) (evalExprIv Γ rhs)
          | none => Γ) := by
        cases exprPathKey lhs with
        | none => exact hwf
        | some k => exact narrowOne_wf Γ k _ _ hwf
      cases exprPathKey rhs with
      | none => exact hwf1
      | some k => exact narrowOne_wf _ k _ _ hwf1
    | .isRange k lo hi negated, truth => by
      simp only [narrowCond]
      split
      · intro k'
        simp only [AEnv.set]
        by_cases heq : (k' == k) = true
        · simp only [heq, ↓reduceIte]
          exact iv_isect_preserves_wf (Γ k) lo hi (hwf k)
        · simp only [heq]
          exact hwf k'
      · exact hwf
end

/-! Theorems 19 & 20 (Mutual Master Soundness):
    - `evalExprIv_sound`: Every expression's abstract interval soundly contains its concrete
      value (and `fitsI64 v`).
    - `narrowCond_sound`: Narrowing `Γ` by condition `c = truth` preserves `EnvSat σ`. -/
mutual
  theorem evalExprIv_sound (σ : CEnv) (Γ : AEnv)
      (hwf : AEnvWf Γ) (hsat : EnvSat σ Γ) :
      ∀ (e : Expr) (v : Int), evalExpr σ e = some v →
        fitsI64 v ∧ (evalExprIv Γ e).contains v
    | .lit n, v, hev => by
      simp only [evalExpr] at hev
      split at hev
      · next hfit =>
        have hv : v = n := (Option.some.inj hev).symm
        subst hv
        simp only [evalExprIv, hfit, ↓reduceIte, Iv.contains]
        exact ⟨of_decide_eq_true hfit, Int.le_refl v, Int.le_refl v⟩
      · cases hev
    | .path k, v, hev => hsat k v hev
    | .un op e, v, hev => by
      simp only [evalExpr] at hev
      cases h1 : evalExpr σ e with
      | none => rw [h1] at hev; cases hev
      | some x =>
        rw [h1] at hev
        have ⟨hfx, hcx⟩ := evalExprIv_sound σ Γ hwf hsat e x h1
        exact evalUnIv_sound op (evalExprIv Γ e) x v hfx hcx hev
    | .bin op l r, v, hev => by
      simp only [evalExpr] at hev
      cases h1 : evalExpr σ l with
      | none => rw [h1] at hev; cases hev
      | some x =>
        cases h2 : evalExpr σ r with
        | none => rw [h1, h2] at hev; cases hev
        | some y =>
          rw [h1, h2] at hev
          have ⟨hfx, hcx⟩ := evalExprIv_sound σ Γ hwf hsat l x h1
          have ⟨hfy, hcy⟩ := evalExprIv_sound σ Γ hwf hsat r y h2
          exact evalBinIv_sound op (evalExprIv Γ l) (evalExprIv Γ r) x y v hfx hfy
            (evalExprIv_wf Γ hwf l) (evalExprIv_wf Γ hwf r) hcx hcy hev
    | .clamp x lo hi, v, hev => by
      simp only [evalExpr] at hev
      cases hx : evalExpr σ x with
      | none => rw [hx] at hev; cases hev
      | some vx =>
        cases hlo : evalExpr σ lo with
        | none => rw [hx, hlo] at hev; cases hev
        | some vlo =>
          cases hhi : evalExpr σ hi with
          | none => rw [hx, hlo, hhi] at hev; cases hev
          | some vhi =>
            rw [hx, hlo, hhi] at hev
            simp only [evalClampConcrete] at hev
            split at hev
            · next hle =>
              have hv : v = min (max vx vlo) vhi := (Option.some.inj hev).symm
              subst hv
              have ⟨hfx, _⟩ := evalExprIv_sound σ Γ hwf hsat x vx hx
              have ⟨hflo, hclo⟩ := evalExprIv_sound σ Γ hwf hsat lo vlo hlo
              have ⟨hfhi, hchi⟩ := evalExprIv_sound σ Γ hwf hsat hi vhi hhi
              have hfitv : fitsI64 (min (max vx vlo) vhi) := by
                simp only [fitsI64] at hfx hflo hfhi ⊢; omega
              refine ⟨hfitv, ?_⟩
              simp only [evalExprIv]
              cases h1 : evalExprIv Γ lo with
              | unk => simp [evalClampIv, Iv.contains]
              | bnd rlo rhi =>
                cases h2 : evalExprIv Γ hi with
                | unk => simp [evalClampIv, Iv.contains]
                | bnd hlo' hhi' =>
                  rw [h1] at hclo; rw [h2] at hchi
                  simp only [evalClampIv]
                  simp only [Iv.contains] at hclo hchi
                  split
                  · simp only [Iv.contains]; omega
                  · simp [Iv.contains]
            · cases hev
    | .ite c t e, v, hev => by
      simp only [evalExpr] at hev
      cases hc : evalCond σ c with
      | none => rw [hc] at hev; cases hev
      | some b =>
        rw [hc] at hev
        cases b with
        | true =>
          have hsatT := narrowCond_sound σ Γ hwf hsat c true hc
          have hwfT := narrowCond_wf Γ hwf c true
          have ⟨hfit, hct⟩ := evalExprIv_sound σ (narrowCond Γ c true) hwfT hsatT t v hev
          exact ⟨hfit, iv_join_sound_left _ _ v hct⟩
        | false =>
          have hsatE := narrowCond_sound σ Γ hwf hsat c false hc
          have hwfE := narrowCond_wf Γ hwf c false
          have ⟨hfit, hce⟩ := evalExprIv_sound σ (narrowCond Γ c false) hwfE hsatE e v hev
          exact ⟨hfit, iv_join_sound_right _ _ v hce⟩

  theorem narrowCond_sound (σ : CEnv) (Γ : AEnv)
      (hwf : AEnvWf Γ) (hsat : EnvSat σ Γ) :
      ∀ (c : Cond) (truth : Bool), evalCond σ c = some truth →
        EnvSat σ (narrowCond Γ c truth)
    | .not inner, truth, hc => by
      simp only [evalCond] at hc
      cases h1 : evalCond σ inner with
      | none => simp only [h1] at hc; cases hc
      | some b =>
        simp only [h1] at hc
        have hb : (!b) = truth := Option.some.inj hc
        have hb' : (!truth) = b := by cases b <;> cases truth <;> simp_all
        simp only [narrowCond]
        rw [hb']
        exact narrowCond_sound σ Γ hwf hsat inner b h1
    | .and c1 c2, truth, hc => by
      simp only [evalCond] at hc
      cases h1 : evalCond σ c1 with
      | none => rw [h1] at hc; cases hc
      | some b1 =>
        cases h2 : evalCond σ c2 with
        | none => rw [h1, h2] at hc; cases hc
        | some b2 =>
          rw [h1, h2] at hc
          cases truth with
          | false => exact hsat
          | true =>
            have hboth : (b1 && b2) = true := Option.some.inj hc
            simp only [Bool.and_eq_true] at hboth
            have hsat1 := narrowCond_sound σ Γ hwf hsat c1 true (by rw [hboth.1] at h1; exact h1)
            have hwf1 := narrowCond_wf Γ hwf c1 true
            exact narrowCond_sound σ (narrowCond Γ c1 true) hwf1 hsat1 c2 true
              (by rw [hboth.2] at h2; exact h2)
    | .or c1 c2, truth, hc => by
      simp only [evalCond] at hc
      cases h1 : evalCond σ c1 with
      | none => rw [h1] at hc; cases hc
      | some b1 =>
        cases h2 : evalCond σ c2 with
        | none => rw [h1, h2] at hc; cases hc
        | some b2 =>
          rw [h1, h2] at hc
          cases truth with
          | true => exact hsat
          | false =>
            have hboth : (b1 || b2) = false := Option.some.inj hc
            simp only [Bool.or_eq_false_iff] at hboth
            have hsat1 := narrowCond_sound σ Γ hwf hsat c1 false (by rw [hboth.1] at h1; exact h1)
            have hwf1 := narrowCond_wf Γ hwf c1 false
            exact narrowCond_sound σ (narrowCond Γ c1 false) hwf1 hsat1 c2 false
              (by rw [hboth.2] at h2; exact h2)
    | .cmp op lhs rhs, truth, hc => by
      simp only [evalCond] at hc
      cases hl : evalExpr σ lhs with
      | none => rw [hl] at hc; cases hc
      | some vl =>
        cases hr : evalExpr σ rhs with
        | none => rw [hl, hr] at hc; cases hc
        | some vr =>
          rw [hl, hr] at hc
          have hev : op.eval vl vr = truth := Option.some.inj hc
          have ⟨_, hcl⟩ := evalExprIv_sound σ Γ hwf hsat lhs vl hl
          have ⟨_, hcr⟩ := evalExprIv_sound σ Γ hwf hsat rhs vr hr
          have hcc : (if truth then op else op.neg).eval vl vr = true := by
            cases truth with
            | true => simpa using hev
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, CmpOp.eval_neg]
              rw [hev]; rfl
          have hsw : (if truth then op else op.neg).swap.eval vr vl = true := by
            rw [CmpOp.eval_swap]; exact hcc
          simp only [narrowCond]
          have hsat1 : EnvSat σ (match exprPathKey lhs with
              | some k => narrowOne Γ k (if truth then op else op.neg) (evalExprIv Γ rhs)
              | none => Γ) := by
            cases lhs with
            | path k =>
              simp only [exprPathKey]
              exact narrowOne_sound σ Γ k _ _ vl vr hsat hl hcr hcc
            | _ => exact hsat
          cases rhs with
          | path kr =>
            simp only [exprPathKey]
            exact narrowOne_sound σ _ kr _ _ vr vl hsat1 hr hcl hsw
          | _ => exact hsat1
    | .isRange k lo hi negated, truth, hc => by
      simp only [evalCond] at hc
      cases hk : σ k with
      | none => rw [hk] at hc; cases hc
      | some v =>
        rw [hk] at hc
        simp only [narrowCond]
        split
        · next htr =>
          have hin : lo ≤ v ∧ v ≤ hi := by
            have h1 := Option.some.inj hc
            cases negated <;> cases truth <;> simp_all
          intro k' v' hv'
          have ⟨hfit', hcur'⟩ := hsat k' v' hv'
          simp only [AEnv.set]
          by_cases heq : (k' == k) = true
          · simp only [heq, ↓reduceIte]
            have hkEq : k' = k := by simpa using heq
            subst hkEq
            have hvv : v' = v := by rw [hk] at hv'; exact Option.some.inj hv'.symm
            subst hvv
            exact ⟨hfit', iv_isect_sound (Γ k') lo hi v' hfit' hcur' hin.1 hin.2⟩
          · simp only [heq]
            exact ⟨hfit', hcur'⟩
        · exact hsat
end

/-! ============================================================================
    PART 4: STRICT S9 RANGE-CHECKER SOUNDNESS (`checkRangeNode`)
    ============================================================================ -/

/-- Recursive strict S9 range checker mirroring `check_range_node` in `static_range_check.zed`. -/
def checkRangeNode (Γ : AEnv) (e : Expr) (t : RangeTarget) (strict : Bool) : Bool :=
  let iv := evalExprIv Γ e
  if iv.inRange t then true
  else match e with
    | .ite c th el =>
      checkRangeNode (narrowCond Γ c true) th t strict &&
      checkRangeNode (narrowCond Γ c false) el t strict
    | _ =>
      match iv with
      | .unk => !strict
      | .bnd _ _ => false

/-- Theorem 21: Strict `checkRangeNode` soundness — passing with `strict = true` guarantees
    that the concrete runtime result satisfies `t.sat v`. -/
theorem checkRangeNode_strict_sound (σ : CEnv) (Γ : AEnv) (e : Expr) (t : RangeTarget) (v : Int)
    (hwf : AEnvWf Γ) (hsat : EnvSat σ Γ)
    (hchk : checkRangeNode Γ e t true = true)
    (hev : evalExpr σ e = some v) :
    t.sat v := by
  cases e with
  | ite c th el =>
    simp only [checkRangeNode] at hchk
    split at hchk
    · next hin =>
      have ⟨_, hcv⟩ := evalExprIv_sound σ Γ hwf hsat (.ite c th el) v hev
      exact iv_inRange_sound _ t v hin hcv
    · simp only [Bool.and_eq_true] at hchk
      simp only [evalExpr] at hev
      cases hc : evalCond σ c with
      | none => simp only [hc] at hev; cases hev
      | some b =>
        simp only [hc] at hev
        cases b with
        | true =>
          exact checkRangeNode_strict_sound σ (narrowCond Γ c true) th t v
            (narrowCond_wf Γ hwf c true) (narrowCond_sound σ Γ hwf hsat c true hc) hchk.1 hev
        | false =>
          exact checkRangeNode_strict_sound σ (narrowCond Γ c false) el t v
            (narrowCond_wf Γ hwf c false) (narrowCond_sound σ Γ hwf hsat c false hc) hchk.2 hev
  | lit n =>
    simp only [checkRangeNode] at hchk
    split at hchk
    · next hin =>
      have ⟨_, hcv⟩ := evalExprIv_sound σ Γ hwf hsat (.lit n) v hev
      exact iv_inRange_sound _ t v hin hcv
    · cases h : evalExprIv Γ (.lit n) <;> simp [h] at hchk
  | path k =>
    simp only [checkRangeNode] at hchk
    split at hchk
    · next hin =>
      have ⟨_, hcv⟩ := evalExprIv_sound σ Γ hwf hsat (.path k) v hev
      exact iv_inRange_sound _ t v hin hcv
    · cases h : evalExprIv Γ (.path k) <;> simp [h] at hchk
  | un op e1 =>
    simp only [checkRangeNode] at hchk
    split at hchk
    · next hin =>
      have ⟨_, hcv⟩ := evalExprIv_sound σ Γ hwf hsat (.un op e1) v hev
      exact iv_inRange_sound _ t v hin hcv
    · cases h : evalExprIv Γ (.un op e1) <;> simp [h] at hchk
  | bin op l r =>
    simp only [checkRangeNode] at hchk
    split at hchk
    · next hin =>
      have ⟨_, hcv⟩ := evalExprIv_sound σ Γ hwf hsat (.bin op l r) v hev
      exact iv_inRange_sound _ t v hin hcv
    · cases h : evalExprIv Γ (.bin op l r) <;> simp [h] at hchk
  | clamp x lo hi =>
    simp only [checkRangeNode] at hchk
    split at hchk
    · next hin =>
      have ⟨_, hcv⟩ := evalExprIv_sound σ Γ hwf hsat (.clamp x lo hi) v hev
      exact iv_inRange_sound _ t v hin hcv
    · cases h : evalExprIv Γ (.clamp x lo hi) <;> simp [h] at hchk

/-! ============================================================================
    PART 5: STRUCT FIELD RANGES & CONSTRUCTOR VALIDATION
    ============================================================================ -/

/-- A declared struct field with an optional integer range refinement. -/
structure StructFieldDecl where
  name : String
  target : RangeTarget
  deriving DecidableEq, Repr

/-- Populate declared struct field intervals onto `varName.<field>` in `Γ`
    (ranged fields get `[lo..=hiIncl]`, unranged fields reset to `.unk`),
    mirroring `bind_struct_fields` in `static_range_check_env.zed` (lines 212-235). -/
def bindStructFields (Γ : AEnv) (varName : String) : List StructFieldDecl → AEnv
  | [] => Γ
  | f :: rest =>
    bindStructFields (Γ.set (fieldPath varName f.name) f.target.toIv) varName rest

/-- Lookup a field argument expression by field name. -/
def lookupFieldArg (fname : String) : List (String × Expr) → Option Expr
  | [] => none
  | (k, e) :: rest => if k == fname then some e else lookupFieldArg fname rest

/-- Strict struct constructor field-range validator (`check_struct_ctor_ranges_env`). -/
def checkStructCtor (Γ : AEnv) (fields : List StructFieldDecl)
    (args : List (String × Expr)) : Bool :=
  match fields with
  | [] => true
  | f :: rest =>
    let okField := match lookupFieldArg f.name args with
      | none => !f.target.hasRange
      | some e => if f.target.hasRange then checkRangeNode Γ e f.target true else true
    okField && checkStructCtor Γ rest args

/-- Concrete struct constructor execution: evaluates every field argument in the caller's
    store `σ0` and writes `varName.<field>` into `σAcc`. -/
def execStructCtorFrom (σ0 σAcc : CEnv) (varName : String)
    (fields : List StructFieldDecl) (args : List (String × Expr)) : Option CEnv :=
  match fields with
  | [] => some σAcc
  | f :: rest =>
    match lookupFieldArg f.name args with
    | none => execStructCtorFrom σ0 σAcc varName rest args
    | some e =>
      match evalExpr σ0 e with
      | none => none
      | some v =>
        execStructCtorFrom σ0 (σAcc.set (fieldPath varName f.name) v) varName rest args

/-- Single-field `EnvSat` step when writing a validated struct field. -/
theorem envSat_set_target (σ : CEnv) (Γ : AEnv) (k : PathKey) (t : RangeTarget) (v : Int)
    (hsat : EnvSat σ Γ) (hfit : fitsI64 v) (hvsat : t.sat v) :
    EnvSat (σ.set k v) (Γ.set k t.toIv) := by
  intro k' w hw
  simp only [CEnv.set] at hw
  by_cases heq : (k' == k) = true
  · simp only [heq, ↓reduceIte] at hw
    have hvw : w = v := (Option.some.inj hw).symm
    subst hvw
    simp only [AEnv.set, heq, ↓reduceIte]
    refine ⟨hfit, ?_⟩
    cases hhr : t.hasRange with
    | false => simp [RangeTarget.toIv, hhr, Iv.contains]
    | true =>
      simp only [RangeTarget.toIv, hhr, ↓reduceIte, Iv.contains]
      rcases hvsat with hf | hb
      · rw [hhr] at hf; cases hf
      · exact hb
  · simp only [heq] at hw
    simp only [AEnv.set, heq]
    exact hsat k' w hw

/-- Theorem 22: `bindStructFields` preserves `AEnvWf` when all field targets are well-formed. -/
theorem bindStructFields_wf (Γ : AEnv) (varName : String) (fields : List StructFieldDecl)
    (hwf : AEnvWf Γ) (htwf : ∀ f ∈ fields, f.target.wf) :
    AEnvWf (bindStructFields Γ varName fields) := by
  induction fields generalizing Γ with
  | nil => exact hwf
  | cons f rest ih =>
    simp only [bindStructFields]
    apply ih
    · intro k
      simp only [AEnv.set]
      split
      · cases hhr : f.target.hasRange with
        | false => simp [RangeTarget.toIv, hhr, Iv.wf]
        | true =>
          have hf := htwf f (List.mem_cons_self ..) hhr
          simp only [RangeTarget.toIv, hhr, ↓reduceIte, Iv.wf]
          exact hf
      · exact hwf k
    · intro g hg
      exact htwf g (List.mem_cons_of_mem _ hg)

/-- Helper: `execStructCtorFrom` preserves `EnvSat` against `bindStructFields` whenever
    `checkStructCtor` succeeds in the caller's environment `(σ0, Γ0)`. -/
theorem execStructCtorFrom_sound (σ0 σAcc σOut : CEnv) (Γ0 ΓAcc : AEnv)
    (varName : String) (fields : List StructFieldDecl) (args : List (String × Expr))
    (hwf0 : AEnvWf Γ0) (hsat0 : EnvSat σ0 Γ0) (hsatAcc : EnvSat σAcc ΓAcc)
    (hchk : checkStructCtor Γ0 fields args = true)
    (hexec : execStructCtorFrom σ0 σAcc varName fields args = some σOut) :
    EnvSat σOut (bindStructFields ΓAcc varName fields) := by
  induction fields generalizing σAcc ΓAcc with
  | nil =>
    simp only [execStructCtorFrom] at hexec
    have h := Option.some.inj hexec
    rw [← h]
    exact hsatAcc
  | cons f rest ih =>
    simp only [checkStructCtor, Bool.and_eq_true] at hchk
    simp only [execStructCtorFrom] at hexec
    simp only [bindStructFields]
    cases hlu : lookupFieldArg f.name args with
    | none =>
      rw [hlu] at hchk hexec
      have hnoRange : f.target.hasRange = false := by
        cases hhr : f.target.hasRange <;> simp [hhr] at hchk <;> rfl
      have hsatStep : EnvSat σAcc (ΓAcc.set (fieldPath varName f.name) f.target.toIv) := by
        intro k w hw
        have ⟨hf, hc⟩ := hsatAcc k w hw
        refine ⟨hf, ?_⟩
        simp only [AEnv.set]
        split
        · simp [RangeTarget.toIv, hnoRange, Iv.contains]
        · exact hc
      exact ih σAcc _ hsatStep hchk.2 hexec
    | some e =>
      simp only [hlu] at hchk hexec
      cases hev : evalExpr σ0 e with
      | none => simp only [hev] at hexec; cases hexec
      | some v =>
        simp only [hev] at hexec
        have ⟨hfitv, _⟩ := evalExprIv_sound σ0 Γ0 hwf0 hsat0 e v hev
        have hvsat : f.target.sat v := by
          cases hhr : f.target.hasRange with
          | false => exact Or.inl hhr
          | true =>
            simp only [hhr, ↓reduceIte] at hchk
            exact checkRangeNode_strict_sound σ0 Γ0 e f.target v hwf0 hsat0 hchk.1 hev
        have hsatStep := envSat_set_target σAcc ΓAcc (fieldPath varName f.name) f.target v
          hsatAcc hfitv hvsat
        exact ih _ _ hsatStep hchk.2 hexec

/-- Theorem 23 (Struct Constructor Soundness): If `checkStructCtor Γ fields args = true`
    and `EnvSat σ Γ`, then constructing `varName` yields a concrete store satisfying
    `bindStructFields Γ varName fields` for every declared field range. -/
theorem structCtor_checked_sound (σ σOut : CEnv) (Γ : AEnv)
    (varName : String) (fields : List StructFieldDecl) (args : List (String × Expr))
    (hwf : AEnvWf Γ) (hsat : EnvSat σ Γ)
    (hchk : checkStructCtor Γ fields args = true)
    (hexec : execStructCtorFrom σ σ varName fields args = some σOut) :
    EnvSat σOut (bindStructFields Γ varName fields) :=
  execStructCtorFrom_sound σ σ σOut Γ Γ varName fields args hwf hsat hsat hchk hexec

/-- Theorem 24 (Struct Field Guard Isolation): Narrowing `s.f1 op iv` refines `s.f1`
    while leaving sibling field `s.f2` (`f2 ≠ f1`) at its exact declared struct range. -/
theorem structField_guard_isolates_siblings (Γ : AEnv) (varName f1 f2 : String)
    (op : CmpOp) (iv : Iv) (hne : f2 ≠ f1) :
    (narrowOne Γ (fieldPath varName f1) op iv) (fieldPath varName f2) =
      Γ (fieldPath varName f2) := by
  apply narrowOne_other_key_unchanged
  intro heq
  apply hne
  have h1 : (varName ++ ".").toList ++ f2.toList = (varName ++ ".").toList ++ f1.toList := by
    simpa [fieldPath, String.toList_append] using congrArg String.toList heq
  have h2 := List.append_cancel_left h1
  exact String.ext_iff.mpr h2

/-- Theorem 25 (Reading Struct Field After Guard Narrowing): Accessing `s.f` after
    `checkStructCtor` and a guard `c = truth` returns a sound interval containing `σ'(s.f)`. -/
theorem structField_read_after_guard_sound (σ σOut : CEnv) (Γ : AEnv)
    (varName fname : String) (fields : List StructFieldDecl) (args : List (String × Expr))
    (c : Cond) (truth : Bool) (v : Int)
    (hwf : AEnvWf Γ) (htwf : ∀ f ∈ fields, f.target.wf) (hsat : EnvSat σ Γ)
    (hchk : checkStructCtor Γ fields args = true)
    (hexec : execStructCtorFrom σ σ varName fields args = some σOut)
    (hcond : evalCond σOut c = some truth)
    (hread : σOut (fieldPath varName fname) = some v) :
    fitsI64 v ∧
      (evalExprIv (narrowCond (bindStructFields Γ varName fields) c truth)
        (.path (fieldPath varName fname))).contains v := by
  have hwfB := bindStructFields_wf Γ varName fields hwf htwf
  have hsatB := structCtor_checked_sound σ σOut Γ varName fields args hwf hsat hchk hexec
  have hsatN := narrowCond_sound σOut (bindStructFields Γ varName fields) hwfB hsatB c truth hcond
  exact hsatN (fieldPath varName fname) v hread

/-! ============================================================================
    PART 6: LOOP `initial` FIELDS, BODY GUARDS, S32 WIDENING & LOOP-EXIT BOUNDS
    ============================================================================ -/

/-- A loop `initial` field declaration: either explicitly typed with a range refinement,
    or untyped (which S32 widens to `.unk` across loop iterations). -/
inductive LoopInitField where
  | typed (name : String) (target : RangeTarget) (initExpr : Expr) (stepExpr : Expr) : LoopInitField
  | untyped (name : String) (initExpr : Expr) (stepExpr : Expr) : LoopInitField
  deriving DecidableEq

/-- A loop specification with optional step counter `0..=MAX_STEP`, `initial` fields,
    `while`/`until` guard condition, and optional tail variable (`f` or `f'`). -/
structure LoopSpec where
  stepVar : Option String
  fields : List LoopInitField
  guard : Cond
  isUntil : Bool
  tailVar : Option String
  deriving DecidableEq

/-- Strip trailing prime `'` (`eval_loop_iv` lines 221-224 in `static_range_eval.zed`). -/
def stripPrime (s : String) : String :=
  if s.endsWith "'" then String.ofList s.toList.dropLast else s

/-- Bind loop `initial` fields into `Γ` under `prefixStr` (`bind_loop_fields_raw` +
    `eval_block_env` `#initial` in `static_range_eval.zed`):
    - Typed fields bind `prefixStr ++ name` to `target.toIv`.
    - Untyped fields widen to `.unk` (S32: never pinned to `initExpr`). -/
def bindLoopFields (Γ : AEnv) (prefixStr : String) : List LoopInitField → AEnv
  | [] => Γ
  | .typed nm tgt _ _ :: rest =>
    bindLoopFields (Γ.set (prefixStr ++ nm) tgt.toIv) prefixStr rest
  | .untyped nm _ _ :: rest =>
    bindLoopFields (Γ.set (prefixStr ++ nm) .unk) prefixStr rest

/-- Direct lookup of the last bound interval for `k` in a list of loop `initial` fields. -/
def lookupLoopField (prefixStr : String) (k : PathKey) : List LoopInitField → Option Iv
  | [] => none
  | .typed nm tgt _ _ :: rest =>
    match lookupLoopField prefixStr k rest with
    | some iv => some iv
    | none => if k == prefixStr ++ nm then some tgt.toIv else none
  | .untyped nm _ _ :: rest =>
    match lookupLoopField prefixStr k rest with
    | some iv => some iv
    | none => if k == prefixStr ++ nm then some .unk else none

/-- Exact point-wise characterization of `bindLoopFields`. -/
theorem bindLoopFields_apply (Γ : AEnv) (p : String) (fs : List LoopInitField) (k : PathKey) :
    bindLoopFields Γ p fs k = (lookupLoopField p k fs).getD (Γ k) := by
  induction fs generalizing Γ with
  | nil => rfl
  | cons f rest ih =>
    cases f with
    | typed nm tgt _ _ =>
      simp only [bindLoopFields, lookupLoopField]
      rw [ih]
      cases h : lookupLoopField p k rest with
      | some iv => rfl
      | none =>
        simp only [Option.getD, AEnv.set]
        split <;> rfl
    | untyped nm _ _ =>
      simp only [bindLoopFields, lookupLoopField]
      rw [ih]
      cases h : lookupLoopField p k rest with
      | some iv => rfl
      | none =>
        simp only [Option.getD, AEnv.set]
        split <;> rfl

/-- Idempotence of `bindLoopFields`: re-binding the same loop fields is a no-op. -/
theorem bindLoopFields_idem (Γ : AEnv) (p : String) (fs : List LoopInitField) :
    bindLoopFields (bindLoopFields Γ p fs) p fs = bindLoopFields Γ p fs := by
  funext k
  simp only [bindLoopFields_apply]
  cases lookupLoopField p k fs <;> rfl

/-- Bind the loop's optional step counter `0..=MAX_STEP` (`walk_ctrl_step` `#loop`). -/
def bindLoopStepVar (Γ : AEnv) (stepVar : Option String) : AEnv :=
  match stepVar with
  | none => Γ
  | some sv => Γ.set sv (.bnd 0 MAX_STEP)

/-- Abstract environment inside the loop body after `initial` declarations and `while`/`until` guard. -/
def loopBodyEnv (Γ : AEnv) (lp : LoopSpec) : AEnv :=
  let Γ0 := bindLoopStepVar (bindLoopFields Γ "" lp.fields) lp.stepVar
  narrowCond Γ0 lp.guard (!lp.isUntil)

/-- Check that every typed `initial` field's initializer satisfies its declared range under `Γ`. -/
def checkLoopInits (Γ : AEnv) : List LoopInitField → Bool
  | [] => true
  | .typed _ tgt initE _ :: rest =>
    (if tgt.hasRange then checkRangeNode Γ initE tgt true else true) && checkLoopInits Γ rest
  | .untyped _ _ _ :: rest => checkLoopInits Γ rest

/-- Check that every typed `initial` field's step update preserves its declared range under `ΓBody`. -/
def checkLoopSteps (ΓBody : AEnv) : List LoopInitField → Bool
  | [] => true
  | .typed _ tgt _ stepE :: rest =>
    (if tgt.hasRange then checkRangeNode ΓBody stepE tgt true else true) && checkLoopSteps ΓBody rest
  | .untyped _ _ _ :: rest => checkLoopSteps ΓBody rest

/-- Full inductive check for a loop's `initial` fields. -/
def checkLoopInductive (Γ : AEnv) (lp : LoopSpec) : Bool :=
  checkLoopInits Γ lp.fields && checkLoopSteps (loopBodyEnv Γ lp) lp.fields

/-- Concrete evaluation of loop `initial` bindings from pre-loop store `σ0`. -/
def execLoopInitsFrom (σ0 σAcc : CEnv) : List LoopInitField → Option CEnv
  | [] => some σAcc
  | .typed nm _ initE _ :: rest =>
    match evalExpr σ0 initE with
    | none => none
    | some v => execLoopInitsFrom σ0 (σAcc.set nm v) rest
  | .untyped nm initE _ :: rest =>
    match evalExpr σ0 initE with
    | none => none
    | some v => execLoopInitsFrom σ0 (σAcc.set nm v) rest

/-- Concrete evaluation of one loop iteration's field updates from current-iteration store `σCur`. -/
def execLoopStepsFrom (σCur σAcc : CEnv) : List LoopInitField → Option CEnv
  | [] => some σAcc
  | .typed nm _ _ stepE :: rest =>
    match evalExpr σCur stepE with
    | none => none
    | some v => execLoopStepsFrom σCur (σAcc.set nm v) rest
  | .untyped nm _ stepE :: rest =>
    match evalExpr σCur stepE with
    | none => none
    | some v => execLoopStepsFrom σCur (σAcc.set nm v) rest

/-- Concrete update of the loop's optional step counter to iteration index `k`. -/
def setLoopStepVar (σ : CEnv) (stepVar : Option String) (k : Nat) : CEnv :=
  match stepVar with
  | none => σ
  | some sv => σ.set sv (k : Int)

/-- Multi-step concrete loop execution: runs up to `n` iterations starting from `σInit`
    while `k ≤ MAX_STEP` and the loop guard evaluates to `!lp.isUntil`. -/
def execLoopN (n : Nat) (σCur : CEnv) (lp : LoopSpec) (k : Nat := 0) : Option CEnv :=
  match n with
  | 0 => some σCur
  | n' + 1 =>
    if (k : Int) > MAX_STEP then none
    else
      let σStep := setLoopStepVar σCur lp.stepVar k
      match evalCond σStep lp.guard with
      | some b =>
        if b == !lp.isUntil then
          match execLoopStepsFrom σStep σCur lp.fields with
          | none => none
          | some σNext => execLoopN n' σNext lp (k + 1)
        else some σCur
      | none => none

/-- Well-formedness of all typed targets in a loop's `initial` fields. -/
def loopFieldsWf : List LoopInitField → Prop
  | [] => True
  | .typed _ tgt _ _ :: rest => tgt.wf ∧ loopFieldsWf rest
  | .untyped _ _ _ :: rest => loopFieldsWf rest

/-- `bindLoopFields` preserves `AEnvWf`. -/
theorem bindLoopFields_wf (Γ : AEnv) (prefixStr : String) (fields : List LoopInitField)
    (hwf : AEnvWf Γ) (hfwf : loopFieldsWf fields) :
    AEnvWf (bindLoopFields Γ prefixStr fields) := by
  induction fields generalizing Γ with
  | nil => exact hwf
  | cons f rest ih =>
    cases f with
    | typed nm tgt initE stepE =>
      simp only [bindLoopFields]
      apply ih
      · intro k
        simp only [AEnv.set]
        split
        · cases hhr : tgt.hasRange with
          | false => simp [RangeTarget.toIv, hhr, Iv.wf]
          | true =>
            simp only [RangeTarget.toIv, hhr, ↓reduceIte, Iv.wf]
            exact hfwf.1 hhr
        · exact hwf k
      · exact hfwf.2
    | untyped nm initE stepE =>
      simp only [bindLoopFields]
      apply ih
      · intro k
        simp only [AEnv.set]
        split
        · simp [Iv.wf]
        · exact hwf k
      · exact hfwf

/-- `bindLoopStepVar` preserves `AEnvWf`. -/
theorem bindLoopStepVar_wf (Γ : AEnv) (stepVar : Option String) (hwf : AEnvWf Γ) :
    AEnvWf (bindLoopStepVar Γ stepVar) := by
  cases stepVar with
  | none => exact hwf
  | some sv =>
    intro k
    simp only [bindLoopStepVar, AEnv.set]
    split
    · simp [Iv.wf, I64_MIN, I64_MAX, MAX_STEP]
    · exact hwf k

/-- Base case: `execLoopInitsFrom` establishes `EnvSat` against `bindLoopFields Γ "" fields`. -/
theorem execLoopInitsFrom_sound (σ0 σAcc σOut : CEnv) (Γ0 ΓAcc : AEnv)
    (fields : List LoopInitField)
    (hwf0 : AEnvWf Γ0) (hsat0 : EnvSat σ0 Γ0) (hsatAcc : EnvSat σAcc ΓAcc)
    (hchk : checkLoopInits Γ0 fields = true)
    (hexec : execLoopInitsFrom σ0 σAcc fields = some σOut) :
    EnvSat σOut (bindLoopFields ΓAcc "" fields) := by
  induction fields generalizing σAcc ΓAcc with
  | nil =>
    simp only [execLoopInitsFrom] at hexec
    have h := Option.some.inj hexec
    rw [← h]
    exact hsatAcc
  | cons f rest ih =>
    cases f with
    | typed nm tgt initE stepE =>
      simp only [checkLoopInits, Bool.and_eq_true] at hchk
      simp only [execLoopInitsFrom] at hexec
      simp only [bindLoopFields, String.empty_append]
      cases hev : evalExpr σ0 initE with
      | none => rw [hev] at hexec; cases hexec
      | some v =>
        rw [hev] at hexec
        have ⟨hfitv, _⟩ := evalExprIv_sound σ0 Γ0 hwf0 hsat0 initE v hev
        have hvsat : tgt.sat v := by
          cases hhr : tgt.hasRange with
          | false => exact Or.inl hhr
          | true =>
            simp only [hhr, ↓reduceIte] at hchk
            exact checkRangeNode_strict_sound σ0 Γ0 initE tgt v hwf0 hsat0 hchk.1 hev
        exact ih _ _ (envSat_set_target σAcc ΓAcc nm tgt v hsatAcc hfitv hvsat) hchk.2 hexec
    | untyped nm initE stepE =>
      simp only [checkLoopInits] at hchk
      simp only [execLoopInitsFrom] at hexec
      simp only [bindLoopFields, String.empty_append]
      cases hev : evalExpr σ0 initE with
      | none => rw [hev] at hexec; cases hexec
      | some v =>
        rw [hev] at hexec
        have ⟨hfitv, _⟩ := evalExprIv_sound σ0 Γ0 hwf0 hsat0 initE v hev
        have hsatStep : EnvSat (σAcc.set nm v) (ΓAcc.set nm .unk) := by
          intro k w hw
          simp only [CEnv.set] at hw
          by_cases heq : (k == nm) = true
          · simp only [heq, ↓reduceIte] at hw
            have hvw : w = v := (Option.some.inj hw).symm
            subst hvw
            simp only [AEnv.set, heq, ↓reduceIte, Iv.contains]
            exact ⟨hfitv, trivial⟩
          · simp only [heq] at hw
            simp only [AEnv.set, heq]
            exact hsatAcc k w hw
        exact ih _ _ hsatStep hchk hexec

/-- Inductive step helper: one loop iteration preserves `EnvSat` against `bindLoopFields`. -/
theorem execLoopStepsFrom_sound (σStep σAcc σOut : CEnv) (ΓBody ΓAcc : AEnv)
    (fields : List LoopInitField)
    (hwfBody : AEnvWf ΓBody) (hsatStep : EnvSat σStep ΓBody) (hsatAcc : EnvSat σAcc ΓAcc)
    (hchk : checkLoopSteps ΓBody fields = true)
    (hexec : execLoopStepsFrom σStep σAcc fields = some σOut) :
    EnvSat σOut (bindLoopFields ΓAcc "" fields) := by
  induction fields generalizing σAcc ΓAcc with
  | nil =>
    simp only [execLoopStepsFrom] at hexec
    have h := Option.some.inj hexec
    rw [← h]
    exact hsatAcc
  | cons f rest ih =>
    cases f with
    | typed nm tgt initE stepE =>
      simp only [checkLoopSteps, Bool.and_eq_true] at hchk
      simp only [execLoopStepsFrom] at hexec
      simp only [bindLoopFields, String.empty_append]
      cases hev : evalExpr σStep stepE with
      | none => rw [hev] at hexec; cases hexec
      | some v =>
        rw [hev] at hexec
        have ⟨hfitv, _⟩ := evalExprIv_sound σStep ΓBody hwfBody hsatStep stepE v hev
        have hvsat : tgt.sat v := by
          cases hhr : tgt.hasRange with
          | false => exact Or.inl hhr
          | true =>
            simp only [hhr, ↓reduceIte] at hchk
            exact checkRangeNode_strict_sound σStep ΓBody stepE tgt v hwfBody hsatStep hchk.1 hev
        exact ih _ _ (envSat_set_target σAcc ΓAcc nm tgt v hsatAcc hfitv hvsat) hchk.2 hexec
    | untyped nm initE stepE =>
      simp only [checkLoopSteps] at hchk
      simp only [execLoopStepsFrom] at hexec
      simp only [bindLoopFields, String.empty_append]
      cases hev : evalExpr σStep stepE with
      | none => rw [hev] at hexec; cases hexec
      | some v =>
        rw [hev] at hexec
        have ⟨hfitv, _⟩ := evalExprIv_sound σStep ΓBody hwfBody hsatStep stepE v hev
        have hsatStep' : EnvSat (σAcc.set nm v) (ΓAcc.set nm .unk) := by
          intro k w hw
          simp only [CEnv.set] at hw
          by_cases heq : (k == nm) = true
          · simp only [heq, ↓reduceIte] at hw
            have hvw : w = v := (Option.some.inj hw).symm
            subst hvw
            simp only [AEnv.set, heq, ↓reduceIte, Iv.contains]
            exact ⟨hfitv, trivial⟩
          · simp only [heq] at hw
            simp only [AEnv.set, heq]
            exact hsatAcc k w hw
        exact ih _ _ hsatStep' hchk hexec

/-- Setting the loop step counter `k ≤ MAX_STEP` satisfies `bindLoopStepVar`. -/
theorem setLoopStepVar_sound (σ : CEnv) (Γ : AEnv) (stepVar : Option String) (k : Nat)
    (hsat : EnvSat σ Γ) (hk : (k : Int) ≤ MAX_STEP) :
    EnvSat (setLoopStepVar σ stepVar k) (bindLoopStepVar Γ stepVar) := by
  cases stepVar with
  | none => exact hsat
  | some sv =>
    intro key w hw
    simp only [setLoopStepVar, CEnv.set] at hw
    by_cases heq : (key == sv) = true
    · simp only [heq, ↓reduceIte] at hw
      have hwk : w = (k : Int) := (Option.some.inj hw).symm
      subst hwk
      simp only [bindLoopStepVar, AEnv.set, heq, ↓reduceIte, Iv.contains, fitsI64,
        I64_MIN, I64_MAX, MAX_STEP] at hk ⊢
      omega
    · simp only [heq] at hw
      simp only [bindLoopStepVar, AEnv.set, heq]
      exact hsat key w hw

/-- Theorem 26 (Inductive Loop Preservation Across `n` Iterations):
    If `checkLoopInductive Γ lp = true` and `σCur` satisfies `bindLoopFields Γ "" lp.fields`,
    then after ANY `n` iterations (`execLoopN n σCur lp k = some σOut`), the resulting store
    `σOut` STILL satisfies `bindLoopFields Γ "" lp.fields`. -/
theorem loop_invariant_preserved_iter (n : Nat) (σCur σOut : CEnv) (Γ : AEnv)
    (lp : LoopSpec) (k : Nat)
    (hwf : AEnvWf Γ) (hfwf : loopFieldsWf lp.fields)
    (hsteps : checkLoopSteps (loopBodyEnv Γ lp) lp.fields = true)
    (hsatCur : EnvSat σCur (bindLoopFields Γ "" lp.fields))
    (hexec : execLoopN n σCur lp k = some σOut) :
    EnvSat σOut (bindLoopFields Γ "" lp.fields) := by
  induction n generalizing σCur k with
  | zero =>
    simp only [execLoopN] at hexec
    have h := Option.some.inj hexec
    rw [← h]
    exact hsatCur
  | succ n' ih =>
    simp only [execLoopN] at hexec
    split at hexec
    · cases hexec
    · next hkle =>
      have hkLeMax : (k : Int) ≤ MAX_STEP := by omega
      cases hcond : evalCond (setLoopStepVar σCur lp.stepVar k) lp.guard with
      | none => simp only [hcond] at hexec; cases hexec
      | some b =>
        simp only [hcond] at hexec
        split at hexec
        · next htrue =>
          have hbEq : b = !lp.isUntil := by simpa using htrue
          rw [hbEq] at hcond
          cases hstep : execLoopStepsFrom (setLoopStepVar σCur lp.stepVar k) σCur lp.fields with
          | none => simp only [hstep] at hexec; cases hexec
          | some σNext =>
            simp only [hstep] at hexec
            have hwfLoop := bindLoopFields_wf Γ "" lp.fields hwf hfwf
            have hwfStep := bindLoopStepVar_wf (bindLoopFields Γ "" lp.fields) lp.stepVar hwfLoop
            have hsatStep0 := setLoopStepVar_sound σCur (bindLoopFields Γ "" lp.fields)
              lp.stepVar k hsatCur hkLeMax
            have hsatBody : EnvSat (setLoopStepVar σCur lp.stepVar k) (loopBodyEnv Γ lp) :=
              narrowCond_sound _ _ hwfStep hsatStep0 lp.guard (!lp.isUntil) hcond
            have hwfBody : AEnvWf (loopBodyEnv Γ lp) :=
              narrowCond_wf _ hwfStep lp.guard (!lp.isUntil)
            have hsatNext0 := execLoopStepsFrom_sound
              (setLoopStepVar σCur lp.stepVar k) σCur σNext
              (loopBodyEnv Γ lp) (bindLoopFields Γ "" lp.fields) lp.fields
              hwfBody hsatBody hsatCur hsteps hstep
            rw [bindLoopFields_idem] at hsatNext0
            exact ih σNext (k + 1) hsatNext0 hexec
        · have h := Option.some.inj hexec
          rw [← h]
          exact hsatCur

/-- Theorem 27 (Full Loop-Exit Field Range Soundness):
    If `checkLoopInductive Γ lp = true` and `EnvSat σ0 Γ`, then initializing the loop
    and executing ANY number of iterations `n` produces a final store `σOut` where every
    typed `initial` field `f` satisfies its declared range `[lo..=hiIncl]` (mirroring
    `eval_field_or_idx_iv` on `#loop(lp).f` and `bind_loop_fields` copying to `nm.f`). -/
theorem loop_exit_field_range_sound (n : Nat) (σ0 σInit σOut : CEnv) (Γ : AEnv) (lp : LoopSpec)
    (hwf : AEnvWf Γ) (hfwf : loopFieldsWf lp.fields) (hsat0 : EnvSat σ0 Γ)
    (hchk : checkLoopInductive Γ lp = true)
    (hinit : execLoopInitsFrom σ0 σ0 lp.fields = some σInit)
    (hrun : execLoopN n σInit lp 0 = some σOut) :
    EnvSat σOut (bindLoopFields Γ "" lp.fields) := by
  simp only [checkLoopInductive, Bool.and_eq_true] at hchk
  have hsatInit := execLoopInitsFrom_sound σ0 σ0 σInit Γ Γ lp.fields hwf hsat0 hsat0 hchk.1 hinit
  exact loop_invariant_preserved_iter n σInit σOut Γ lp 0 hwf hfwf hchk.2 hsatInit hrun

/-- Abstract interval of a loop's tail variable `f` or `f'` (`eval_loop_iv` lines 218-229). -/
def evalLoopTailIv (Γ : AEnv) (lp : LoopSpec) : Iv :=
  match lp.tailVar with
  | none => .unk
  | some tv => (bindLoopFields Γ "" lp.fields) (stripPrime tv)

/-- Theorem 28 (Loop Tail Prime-Stripping Soundness):
    Reading the loop's tail value (whether named `f` or primed `f'`) yields a value
    soundly contained in `evalLoopTailIv Γ lp`. -/
theorem loop_tail_stripPrime_sound (n : Nat) (σ0 σInit σOut : CEnv) (Γ : AEnv) (lp : LoopSpec)
    (tv : String) (v : Int)
    (hwf : AEnvWf Γ) (hfwf : loopFieldsWf lp.fields) (hsat0 : EnvSat σ0 Γ)
    (hchk : checkLoopInductive Γ lp = true)
    (htail : lp.tailVar = some tv)
    (hinit : execLoopInitsFrom σ0 σ0 lp.fields = some σInit)
    (hrun : execLoopN n σInit lp 0 = some σOut)
    (hval : σOut (stripPrime tv) = some v) :
    fitsI64 v ∧ (evalLoopTailIv Γ lp).contains v := by
  have hsatOut := loop_exit_field_range_sound n σ0 σInit σOut Γ lp hwf hfwf hsat0 hchk hinit hrun
  simp only [evalLoopTailIv, htail]
  exact hsatOut (stripPrime tv) v hval

/-- Theorem 29 (S32 Untyped `initial` Widening):
    Any untyped `initial .u = initE` field (not shadowed by a later field of the same name)
    is ALWAYS widened to `.unk` in `bindLoopFields`, never pinned to `initE`'s interval. -/
theorem loop_untyped_s32_widens_to_unk (Γ : AEnv) (p nm : String) (initE stepE : Expr)
    (rest : List LoopInitField)
    (hnoShadow : lookupLoopField p (p ++ nm) rest = none) :
    bindLoopFields Γ p (.untyped nm initE stepE :: rest) (p ++ nm) = .unk := by
  simp only [bindLoopFields_apply, lookupLoopField, hnoShadow, beq_self_eq_true, ↓reduceIte,
    Option.getD]

/-- Theorem 30 (Loop `until` Guard Negation Soundness):
    For an `until c` loop (`isUntil = true`), `loopBodyEnv` narrows the body by `c = false`
    (the exact continuation condition of `until`), preserving `EnvSat`. -/
theorem loop_until_guard_narrows_false (σ : CEnv) (Γ : AEnv) (lp : LoopSpec)
    (hwf : AEnvWf Γ) (hfwf : loopFieldsWf lp.fields)
    (huntil : lp.isUntil = true)
    (hsat : EnvSat σ (bindLoopStepVar (bindLoopFields Γ "" lp.fields) lp.stepVar))
    (hc : evalCond σ lp.guard = some false) :
    EnvSat σ (loopBodyEnv Γ lp) := by
  have hwf0 := bindLoopStepVar_wf (bindLoopFields Γ "" lp.fields) lp.stepVar
    (bindLoopFields_wf Γ "" lp.fields hwf hfwf)
  simp only [loopBodyEnv, huntil, Bool.not_true]
  exact narrowCond_sound σ _ hwf0 hsat lp.guard false hc

/-! ============================================================================
    PART 7: CONSTRUCTIVE NEGATIVE-CONTROL COUNTEREXAMPLE THEOREMS
    ============================================================================ -/

/-- Helper empty environments for constructive counterexamples. -/
def emptyAEnv : AEnv := fun _ => .unk
def emptyCEnv : CEnv := fun _ => none

/-- Negative Control 1 (Theorem 31 — S32 Unsound Init-Pinning):
    If an untyped `initial .x = 0` loop field were pinned to its initializer interval `[0, 0]`
    instead of widened to `.unk`, then after 1 iteration of `x' = x + 1` we reach `x = 1`,
    which violates `[0, 0]`, whereas `bindLoopFields` widens `x` to `.unk` (sound). -/
theorem neg_s32_untyped_loop_init_pinning_unsound :
    let initIv := evalExprIv emptyAEnv (.lit 0)
    let lp : LoopSpec := {
      stepVar := none
      fields := [.untyped "x" (.lit 0) (.bin .add (.path "x") (.lit 1))]
      guard := .cmp .lt (.path "x") (.lit 5)
      isUntil := false
      tailVar := some "x"
    }
    let σInit := emptyCEnv.set "x" 0
    (initIv = .bnd 0 0) ∧
    (bindLoopFields emptyAEnv "" lp.fields "x" = .unk) ∧
    (∃ σ1, execLoopN 1 σInit lp 0 = some σ1 ∧ σ1 "x" = some 1 ∧ ¬ initIv.contains 1) := by
  refine ⟨by decide, by decide, (emptyCEnv.set "x" 0).set "x" 1, rfl, by decide, ?_⟩
  simp [evalExprIv, fitsI64, I64_MIN, I64_MAX, Iv.contains]

/-- Negative Control 2 (Theorem 32 — Omitting Inductive Step Check on Typed Loop Field):
    For `initial .x : int[0..=10] = 0` with `while x < 20` and `x' = x + 1`, the initializer
    passes (`0 ∈ [0, 10]`), but `checkLoopInductive` REJECTS the loop (`false`) because
    `x' = x + 1` can reach `11 ∉ [0, 10]`. Executing 11 iterations concretely reaches `x = 11`. -/
theorem neg_typed_loop_missing_step_check_unsound :
    let tgt : RangeTarget := { hasRange := true, lo := 0, hi := 10, incl := true }
    let lp : LoopSpec := {
      stepVar := none
      fields := [.typed "x" tgt (.lit 0) (.bin .add (.path "x") (.lit 1))]
      guard := .cmp .lt (.path "x") (.lit 20)
      isUntil := false
      tailVar := some "x"
    }
    (checkLoopInits emptyAEnv lp.fields = true) ∧
    (checkLoopInductive emptyAEnv lp = false) ∧
    (∀ σOut, execLoopN 11 (emptyCEnv.set "x" 0) lp 0 = some σOut →
      σOut "x" = some 11 ∧ ¬ tgt.sat 11) := by
  refine ⟨by decide, by decide, ?_⟩
  intro σOut hrun
  have h11 : (execLoopN 11 (emptyCEnv.set "x" 0)
      { stepVar := none
        fields := [.typed "x" { hasRange := true, lo := 0, hi := 10, incl := true }
          (.lit 0) (.bin .add (.path "x") (.lit 1))]
        guard := .cmp .lt (.path "x") (.lit 20)
        isUntil := false
        tailVar := some "x" } 0).bind (fun s => s "x") = some 11 := by
    decide
  rw [hrun] at h11
  simp only [Option.bind] at h11
  exact ⟨h11, by simp [RangeTarget.sat, RangeTarget.hiIncl]⟩

/-- Negative Control 3 (Theorem 33 — Unchecked `shl` Wraps Negative in 64-bit Two's Complement):
    Shifting `x = 1` left by `s = 63` wraps to `I64_MIN = -9223372036854775808 < 0` in 64-bit
    two's complement, violating any non-negative interval `[0, I64_MAX]`. Guarded `evalShlIv`
    returns `.unk` for `s = 63` (and also for `x = 2^60, s = 4` where `x > lim = I64_MAX >>> 4`). -/
theorem neg_shl_missing_overflow_guard_wraps_negative :
    i64Shl 1 63 = I64_MIN ∧
    i64Shl 1 63 < 0 ∧
    evalShlIv (.bnd 1 1) (.bnd 63 63) = .unk ∧
    evalShlIv (.bnd 1152921504606846976 1152921504606846976) (.bnd 4 4) = .unk ∧
    i64Shl 1152921504606846976 4 = 0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Negative Control 4 (Theorem 34 — `bitOr` / `bitXor` on Negative Operands Escapes `bitUb`):
    For `x = -1 ∈ [-1, 0]` and `y = 0 ∈ [0, 0]`, `i64BitOr (-1) 0 = -1` and `i64BitXor (-1) 0 = -1`,
    both outside `[0, bitUb 0] = [0, 0]`. Guarded `evalBitOrIv` and `evalBitXorIv` fall back to
    `[I64_MIN, I64_MAX]`. -/
theorem neg_bitOr_bitXor_negative_escapes_bitUb :
    i64BitOr (-1) 0 = -1 ∧
    i64BitXor (-1) 0 = -1 ∧
    ¬ (Iv.bnd 0 (bitUb 0)).contains (i64BitOr (-1) 0) ∧
    ¬ (Iv.bnd 0 (bitUb 0)).contains (i64BitXor (-1) 0) ∧
    evalBitOrIv (.bnd (-1) 0) (.bnd 0 0) = .bnd I64_MIN I64_MAX ∧
    evalBitXorIv (.bnd (-1) 0) (.bnd 0 0) = .bnd I64_MIN I64_MAX := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide⟩
  · simp [Iv.contains, bitUb, bitUbAux, i64BitOr, i64OfInt]
  · simp [Iv.contains, bitUb, bitUbAux, i64BitXor, i64OfInt]

/-- Negative Control 5 (Theorem 35 — `bitAnd` With Negative RHS Cannot Use `min lhi rhi`):
    For `x = 5 ∈ [0, 5]` and `y = -1 ∈ [-1, -1]`, `i64BitAnd 5 (-1) = 5`, which exceeds
    `min 5 (-1) = -1`. Guarded `evalBitAndIv` returns `[0, 5]` (not `[0, -1]`). -/
theorem neg_bitAnd_negative_rhs_min_unsound :
    i64BitAnd 5 (-1) = 5 ∧
    ¬ (Iv.bnd 0 (min 5 (-1))).contains (i64BitAnd 5 (-1)) ∧
    evalBitAndIv (.bnd 0 5) (.bnd (-1) (-1)) = .bnd 0 5 := by
  refine ⟨by decide, ?_, by decide⟩
  simp [Iv.contains, i64BitAnd, i64OfInt]
  decide

/-- Negative Control 6 (Theorem 36 — `shr` Wrong Shift Selection on Negative Operand):
    For `x = -8 ∈ [-8, -1]` and `s = 1 ∈ [1, 2]`, `i64Shr (-8) 1 = -4`. Using the non-negative
    rule `i64Shr (-8) 2 = -2` as lower bound would give `-4 < -2` (unsound!).
    Guarded `evalShrIv` selects `loS = rlo = 1` and `hiS = rhi = 2`, producing `[-4, -1]`. -/
theorem neg_shr_wrong_shift_order_on_negative_unsound :
    i64Shr (-8) 1 = -4 ∧
    i64Shr (-8) 2 = -2 ∧
    ¬ (Iv.bnd (i64Shr (-8) 2) (i64Shr (-1) 1)).contains (i64Shr (-8) 1) ∧
    evalShrIv (.bnd (-8) (-1)) (.bnd 1 2) = .bnd (-4) (-1) := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  simp [Iv.contains, i64Shr, i64OfInt]

/-- Negative Control 7 (Theorem 37 — Negated Conjunction `!(c1 && c2)` Cannot Narrow Both):
    At `(x = 5, y = 20)`, `x < 10 && y < 10` evaluates to `false`, yet `x = 5 < 10`!
    Unsoundly narrowing both `x ≥ 10` and `y ≥ 10` on the `else` branch violates `EnvSat`,
    whereas `narrowCond Γ (.and c1 c2) false` safely returns `Γ`. -/
theorem neg_cond_and_false_cannot_narrow_both :
    let σ : CEnv := (emptyCEnv.set "x" 5).set "y" 20
    let c : Cond := .and (.cmp .lt (.path "x") (.lit 10)) (.cmp .lt (.path "y") (.lit 10))
    let buggyElseΓ := narrowOne (narrowOne emptyAEnv "x" .ge (.bnd 10 10)) "y" .ge (.bnd 10 10)
    evalCond σ c = some false ∧
    narrowCond emptyAEnv c false "x" = .unk ∧
    ¬ EnvSat σ buggyElseΓ := by
  refine ⟨by decide, by decide, ?_⟩
  intro hsat
  have ⟨_, hcx⟩ := hsat "x" 5 (by decide)
  have hbx : narrowOne (narrowOne emptyAEnv "x" .ge (.bnd 10 10)) "y" .ge (.bnd 10 10) "x" =
      .bnd 10 I64_MAX := by decide
  rw [hbx] at hcx
  simp only [Iv.contains] at hcx
  omega

/-- Negative Control 8 (Theorem 38 — Unchecked Struct Constructor Violates Field Range):
    Constructing `S(x := 200)` for `x : int[0..=100]` is rejected by `checkStructCtor`
    (`false`), and skipping that check violates `EnvSat` against `bindStructFields`. -/
theorem neg_struct_ctor_unchecked_field_violates_bound :
    let fields : List StructFieldDecl :=
      [{ name := "x", target := { hasRange := true, lo := 0, hi := 100, incl := true } }]
    let args : List (String × Expr) := [("x", .lit 200)]
    checkStructCtor emptyAEnv fields args = false ∧
    (∃ σOut, execStructCtorFrom emptyCEnv emptyCEnv "s" fields args = some σOut ∧
      ¬ EnvSat σOut (bindStructFields emptyAEnv "s" fields)) := by
  refine ⟨by decide, emptyCEnv.set "s.x" 200, ?_, ?_⟩
  · simp [execStructCtorFrom, lookupFieldArg, evalExpr, fitsI64, I64_MIN, I64_MAX, fieldPath]
  · intro hsat
    have ⟨_, hcx⟩ := hsat "s.x" 200 (by decide)
    have hbx : bindStructFields emptyAEnv "s"
        [{ name := "x", target := { hasRange := true, lo := 0, hi := 100, incl := true } }] "s.x" =
        .bnd 0 100 := by decide
    rw [hbx] at hcx
    simp only [Iv.contains] at hcx
    omega

/-- Negative Control 9 (Theorem 39 — Non-Strict `checkRangeNode` Accepts Unknown Out-of-Range):
    With `strict = false`, `checkRangeNode` accepts `.unk` variable `x` against `int[0..=10]`
    even when `σ("x") = some 999` violates `0 ≤ 999 ≤ 10`, whereas `strict = true` rejects it. -/
theorem neg_nonstrict_unknown_accepts_oob :
    let tgt : RangeTarget := { hasRange := true, lo := 0, hi := 10, incl := true }
    let σ : CEnv := emptyCEnv.set "x" 999
    checkRangeNode emptyAEnv (.path "x") tgt false = true ∧
    checkRangeNode emptyAEnv (.path "x") tgt true = false ∧
    evalExpr σ (.path "x") = some 999 ∧
    ¬ tgt.sat 999 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp [RangeTarget.sat, RangeTarget.hiIncl]

/-! ============================================================================
    PART 8: ZERO-TRUST STANDARD KERNEL CHECKS (`#print axioms`)
    ============================================================================ -/

#print axioms iv_join_sound_left
#print axioms iv_join_sound_right
#print axioms iv_join_semilattice
#print axioms iv_isect_sound
#print axioms iv_isect_preserves_wf
#print axioms iv_inRange_sound
#print axioms i64OfInt_toInt_eq
#print axioms i64BitNot_eq
#print axioms evalBitNotIv_sound
#print axioms evalBitAndIv_sound
#print axioms bitUb_pow2_sub_one
#print axioms evalBitOrIv_sound
#print axioms evalBitXorIv_sound
#print axioms evalShrIv_sound
#print axioms evalShlIv_sound
#print axioms narrowOne_sound
#print axioms narrowOne_other_key_unchanged
#print axioms evalExprIv_wf
#print axioms narrowCond_wf
#print axioms evalExprIv_sound
#print axioms narrowCond_sound
#print axioms checkRangeNode_strict_sound
#print axioms bindStructFields_wf
#print axioms structCtor_checked_sound
#print axioms structField_guard_isolates_siblings
#print axioms structField_read_after_guard_sound
#print axioms loop_invariant_preserved_iter
#print axioms loop_exit_field_range_sound
#print axioms loop_tail_stripPrime_sound
#print axioms loop_untyped_s32_widens_to_unk
#print axioms loop_until_guard_narrows_false
#print axioms neg_s32_untyped_loop_init_pinning_unsound
#print axioms neg_typed_loop_missing_step_check_unsound
#print axioms neg_shl_missing_overflow_guard_wraps_negative
#print axioms neg_bitOr_bitXor_negative_escapes_bitUb
#print axioms neg_bitAnd_negative_rhs_min_unsound
#print axioms neg_shr_wrong_shift_order_on_negative_unsound
#print axioms neg_cond_and_false_cannot_narrow_both
#print axioms neg_struct_ctor_unchecked_field_violates_bound
#print axioms neg_nonstrict_unknown_accepts_oob

end ZedVerify.Stage1S9StaticRangeLoopNarrowSound
