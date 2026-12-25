/-
  Wave 40 — Stage 1 C34 Open-vs-Closed BigInt Range Matching Soundness Proofs
  (`w40_lean_stage1c34flaggedrangematchsound`).

  Mirrors:
    - `zed/selfhost/stage1_driver/rt_shim.c`:
      `S1_RANGE_OPEN_LO` (`1LL`), `S1_RANGE_OPEN_HI` (`2LL`),
      `S1_RANGE_TBL_FLAGGED` (`1ULL << 62`),
      `s1_bi_fits_i64`, `s1_int_in_ranges_flagged_impl`,
      `s1_int_in_ranges_flagged`, `s1_int_in_ranges`.
    - `zed/selfhost/stage1_driver/lower_is_ranges.zed`:
      `I64_MAX`, `I64_MIN`, `extract_int_range_union`, `pack_int_range_table`.
    - `zed/selfhost/stage1_driver/tests/audit_rt_shim_part2_c21_c23_c24_c34_c38_c39_c44_rtg_tests.zed`:
      `C34ClosedHi`, `C34ClosedLo`, and open-vs-closed BigInt boundary tests.

  Scope:
    1. Exact 64-bit signed integer boundary arithmetic (`INT64_MIN = -2^63`,
       `INT64_MAX = 2^63 - 1`, `TWO_POW_63 = 2^63`) and base-`2^32` little-endian
       normalized `S1BigInt` semantics with `s1_bi_fits_i64` soundness and exact
       out-of-`i64`-range sign characterization.
    2. Representation-independent runtime values (`RtVal`: unboxed `i64` vs.
       heap-allocated `S1BigInt`), proving identical range-match semantics whether
       an in-range integer is unboxed or boxed.
    3. Mathematical interval and interval-union specification (`LoBound`, `HiBound`,
       `MathRange`, `MathRangeUnion`), AST range-kind lowering (`#upto`, `#below`,
       open endpoints), and exact 3-word flagged `.rodata` encoding with 64-bit
       bit-vector flag extraction (`S1_RANGE_OPEN_LO`, `S1_RANGE_OPEN_HI`,
       `S1_RANGE_TBL_FLAGGED = 1 << 62`).
    4. Executable reference evaluators matching `s1_int_in_ranges_flagged_impl`,
       `s1_int_in_ranges_flagged`, and `s1_int_in_ranges` (both flagged and legacy
       closed-only dispatch).
    5. Universal soundness, algebraic preservation (union append, permutation,
       adjacent-range coalescing, AST lowering), and headline C34 theorems proving
       every normalized BigInt `>= 2^63` NEVER matches closed `0..=INT64_MAX` and
       ALWAYS matches open `0..`, and every normalized BigInt `< INT64_MIN` NEVER
       matches closed `INT64_MIN..=0` and ALWAYS matches open `..=0`.
    6. Concrete positive boundary theorems and 8 adversarial negative-control
       theorems (including an information-theoretic impossibility proof that no
       2-word unflagged `(lo, hi)` table can distinguish `0..=INT64_MAX` from `0..`).

  Standalone zero-trust Lean 4.36 proof (zero external imports; checked with
  `lean --trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.Stage1C34FlaggedRangeMatchSound

/-! ============================================================================
    PART 1: 64-BIT SIGNED BOUNDS (`INT64_MIN`, `INT64_MAX`) & `S1BigInt`
    ============================================================================ -/

/-- Exact base `2^32` for 32-bit unsigned BigInt limbs in `rt_shim.c`. -/
def LIMB_BASE : Nat := 4294967296

/-- Exact `2^63` (`INT64_MAX + 1`). -/
def TWO_POW_63_NAT : Nat := 9223372036854775808

/-- Exact `2^63 - 1` (`INT64_MAX` as `Nat`). -/
def INT64_MAX_NAT : Nat := 9223372036854775807

/-- Exact `INT64_MAX = 2^63 - 1`. -/
def INT64_MAX : Int := 9223372036854775807

/-- Exact `INT64_MIN = -2^63`. -/
def INT64_MIN : Int := -9223372036854775808

/-- Exact `2^63` as `Int`. -/
def TWO_POW_63 : Int := 9223372036854775808

/-- Exact `2^62` (`S1_RANGE_TBL_FLAGGED` numeric value). -/
def TWO_POW_62_NAT : Nat := 4611686018427387904

theorem limb_base_eq : LIMB_BASE = 2 ^ 32 := by decide
theorem two_pow_63_nat_eq : TWO_POW_63_NAT = 2 ^ 63 := by decide
theorem int64_max_nat_eq : INT64_MAX_NAT = 2 ^ 63 - 1 := by decide
theorem int64_max_eq : INT64_MAX = (2 ^ 63 : Int) - 1 := by decide
theorem int64_min_eq : INT64_MIN = -(2 ^ 63 : Int) := by decide
theorem two_pow_63_eq : TWO_POW_63 = (2 ^ 63 : Int) := by decide
theorem int64_max_add_one : INT64_MAX + 1 = TWO_POW_63 := by decide
theorem int64_min_lt_zero : INT64_MIN < 0 := by decide
theorem zero_lt_int64_max : (0 : Int) < INT64_MAX := by decide
theorem int64_min_lt_max : INT64_MIN < INT64_MAX := by decide
theorem two_pow_62_nat_eq : TWO_POW_62_NAT = 2 ^ 62 := by decide

/-- Proposition asserting that mathematical integer `z` fits in signed 64-bit two's complement. -/
def FitsI64 (z : Int) : Prop :=
  INT64_MIN ≤ z ∧ z ≤ INT64_MAX

/-- Executable decidable check for `FitsI64`. -/
def fitsI64 (z : Int) : Bool :=
  decide (INT64_MIN ≤ z ∧ z ≤ INT64_MAX)

theorem fitsI64_iff (z : Int) : fitsI64 z = true ↔ FitsI64 z := by
  simp [fitsI64, FitsI64]

theorem fitsI64_false_iff (z : Int) : fitsI64 z = false ↔ ¬ FitsI64 z := by
  simp [fitsI64, FitsI64]

theorem fitsI64_zero : FitsI64 0 := by
  unfold FitsI64 INT64_MIN INT64_MAX; omega

theorem fitsI64_int64_min : FitsI64 INT64_MIN := by
  unfold FitsI64 INT64_MIN INT64_MAX; omega

theorem fitsI64_int64_max : FitsI64 INT64_MAX := by
  unfold FitsI64 INT64_MIN INT64_MAX; omega

theorem not_fitsI64_iff_out_of_bounds (z : Int) :
    ¬ FitsI64 z ↔ z < INT64_MIN ∨ z > INT64_MAX := by
  unfold FitsI64 INT64_MIN INT64_MAX; omega

theorem ge_two_pow_63_iff_gt_int64_max (z : Int) :
    z ≥ TWO_POW_63 ↔ z > INT64_MAX := by
  unfold TWO_POW_63 INT64_MAX; omega

theorem lt_int64_min_not_fitsI64 {z : Int} (h : z < INT64_MIN) : ¬ FitsI64 z := by
  unfold FitsI64; omega

theorem gt_int64_max_not_fitsI64 {z : Int} (h : z > INT64_MAX) : ¬ FitsI64 z := by
  unfold FitsI64; omega

/-- Little-endian base-`2^32` magnitude evaluation of a `uint32_t` limb list. -/
def limbsVal : List Nat → Nat
  | []      => 0
  | l :: ls => l + LIMB_BASE * limbsVal ls

/-- Every limb in `ls` fits in `uint32_t` (`< 2^32`). -/
def LimbsInRange : List Nat → Prop
  | []      => True
  | l :: ls => l < LIMB_BASE ∧ LimbsInRange ls

/-- Top (most significant) limb is strictly positive whenever the limb list is non-empty. -/
def TopLimbPos : List Nat → Prop
  | []      => True
  | [l]     => 0 < l
  | _ :: ls => TopLimbPos ls

theorem limbsVal_pos_of_nonempty : ∀ (ls : List Nat), ls ≠ [] → TopLimbPos ls → 0 < limbsVal ls
  | [], hne, _ => absurd rfl hne
  | [l], _, hpos => by
      simp [limbsVal, TopLimbPos] at hpos ⊢
      omega
  | l :: l2 :: rest, _, hpos => by
      have hsub : 0 < limbsVal (l2 :: rest) :=
        limbsVal_pos_of_nonempty (l2 :: rest) (by simp) hpos
      change 0 < l + LIMB_BASE * limbsVal (l2 :: rest)
      unfold LIMB_BASE
      omega

theorem limbsVal_ge_two_pow_64_of_len_ge_3 :
    ∀ (ls : List Nat), ls.length ≥ 3 → TopLimbPos ls →
      limbsVal ls ≥ LIMB_BASE * LIMB_BASE
  | l0 :: l1 :: l2 :: rest, _, hpos => by
      have hsub : 0 < limbsVal (l2 :: rest) :=
        limbsVal_pos_of_nonempty (l2 :: rest) (by simp) hpos
      change l0 + LIMB_BASE * (l1 + LIMB_BASE * limbsVal (l2 :: rest)) ≥ LIMB_BASE * LIMB_BASE
      have h1 : LIMB_BASE * limbsVal (l2 :: rest) ≥ LIMB_BASE := by
        calc LIMB_BASE * limbsVal (l2 :: rest)
            ≥ LIMB_BASE * 1 := Nat.mul_le_mul_left LIMB_BASE hsub
          _ = LIMB_BASE := Nat.mul_one LIMB_BASE
      have h2 : l1 + LIMB_BASE * limbsVal (l2 :: rest) ≥ LIMB_BASE := by omega
      have h3 : LIMB_BASE * (l1 + LIMB_BASE * limbsVal (l2 :: rest)) ≥ LIMB_BASE * LIMB_BASE :=
        Nat.mul_le_mul_left LIMB_BASE h2
      omega

theorem limb_base_sq_gt_two_pow_63 : LIMB_BASE * LIMB_BASE > TWO_POW_63_NAT := by
  decide

/-- Model of heap-allocated `S1BigInt` from `zed/selfhost/stage1_driver/rt_shim.c`.
    `sign ∈ {-1, 0, 1}`; `limbs` is little-endian base `2^32`. -/
structure S1BigInt where
  sign  : Int
  limbs : List Nat
  deriving DecidableEq, Repr

/-- Canonical normalization invariant for `S1BigInt`:
    - Every limb is `< 2^32`.
    - If `limbs = []` then `sign = 0`.
    - If `limbs ≠ []` then `sign = 1 ∨ sign = -1` and the most-significant limb is `> 0`. -/
def S1BigInt.Normalized (bi : S1BigInt) : Prop :=
  LimbsInRange bi.limbs ∧
  TopLimbPos bi.limbs ∧
  (bi.limbs = [] → bi.sign = 0) ∧
  (bi.limbs ≠ [] → bi.sign = 1 ∨ bi.sign = -1)

/-- Mathematical integer value denoted by an `S1BigInt`. -/
def S1BigInt.toInt (bi : S1BigInt) : Int :=
  if bi.sign < 0 then
    -((limbsVal bi.limbs : Nat) : Int)
  else if bi.sign > 0 then
    ((limbsVal bi.limbs : Nat) : Int)
  else
    0

/-- Exact executable model of `s1_bi_fits_i64` from `rt_shim.c` lines 8115–8122:
    - `len == 0` -> `some 0`
    - `len > 2` -> `none`
    - `mag = limbs[0] | (len == 2 ? limbs[1] << 32 : 0)`
    - `sign > 0 && mag <= INT64_MAX` -> `some (mag : Int)`
    - `sign < 0 && mag <= INT64_MAX + 1` -> `some (-(mag : Int))`
    - otherwise -> `none`. -/
def s1BiFitsI64 (bi : S1BigInt) : Option Int :=
  match bi.limbs with
  | [] => some 0
  | [l0] =>
      if bi.sign > 0 && l0 ≤ INT64_MAX_NAT then
        some (l0 : Int)
      else if bi.sign < 0 && l0 ≤ TWO_POW_63_NAT then
        some (-(l0 : Int))
      else
        none
  | [l0, l1] =>
      let mag := l0 + LIMB_BASE * l1
      if bi.sign > 0 && mag ≤ INT64_MAX_NAT then
        some (mag : Int)
      else if bi.sign < 0 && mag ≤ TWO_POW_63_NAT then
        some (-(mag : Int))
      else
        none
  | _ :: _ :: _ :: _ => none

private theorem fitsI64_pos_mag (mag : Nat) (iv : Int) :
    (if (1 : Int) > 0 && mag ≤ INT64_MAX_NAT then some (mag : Int)
     else if (1 : Int) < 0 && mag ≤ TWO_POW_63_NAT then some (-(mag : Int))
     else none) = some iv ↔ (mag : Int) = iv ∧ FitsI64 (mag : Int) := by
  unfold FitsI64 INT64_MIN INT64_MAX INT64_MAX_NAT
  by_cases hle : mag ≤ 9223372036854775807
  · have hsome : (if decide ((1 : Int) > 0) && decide (mag ≤ 9223372036854775807) then some (mag : Int)
      else if decide ((1 : Int) < 0) && decide (mag ≤ TWO_POW_63_NAT) then some (-(mag : Int))
      else none) = some (mag : Int) := by simp [hle]
    rw [hsome, Option.some.injEq]
    exact ⟨fun h => ⟨h, by omega⟩, fun ⟨h, _⟩ => h⟩
  · have hnone : (if decide ((1 : Int) > 0) && decide (mag ≤ 9223372036854775807) then some (mag : Int)
      else if decide ((1 : Int) < 0) && decide (mag ≤ TWO_POW_63_NAT) then some (-(mag : Int))
      else none) = none := by simp [hle]
    rw [hnone]
    simp only [reduceCtorEq, false_iff]
    omega

private theorem fitsI64_neg_mag (mag : Nat) (iv : Int) :
    (if (-1 : Int) > 0 && mag ≤ INT64_MAX_NAT then some (mag : Int)
     else if (-1 : Int) < 0 && mag ≤ TWO_POW_63_NAT then some (-(mag : Int))
     else none) = some iv ↔ -(mag : Int) = iv ∧ FitsI64 (-(mag : Int)) := by
  unfold FitsI64 INT64_MIN INT64_MAX TWO_POW_63_NAT
  by_cases hle : mag ≤ 9223372036854775808
  · have hsome : (if decide ((-1 : Int) > 0) && decide (mag ≤ INT64_MAX_NAT) then some (mag : Int)
      else if decide ((-1 : Int) < 0) && decide (mag ≤ 9223372036854775808) then some (-(mag : Int))
      else none) = some (-(mag : Int)) := by simp [hle]
    rw [hsome, Option.some.injEq]
    constructor
    · intro h; exact ⟨h, by omega⟩
    · intro ⟨h, _⟩; exact h
  · have hnone : (if decide ((-1 : Int) > 0) && decide (mag ≤ INT64_MAX_NAT) then some (mag : Int)
      else if decide ((-1 : Int) < 0) && decide (mag ≤ 9223372036854775808) then some (-(mag : Int))
      else none) = none := by simp [hle]
    rw [hnone]
    simp only [reduceCtorEq, false_iff]
    omega

theorem s1BiFitsI64_some_iff (bi : S1BigInt) (hnorm : bi.Normalized) (iv : Int) :
    s1BiFitsI64 bi = some iv ↔ bi.toInt = iv ∧ FitsI64 bi.toInt := by
  rcases hnorm with ⟨_, htop, hzero, hnz⟩
  cases hls : bi.limbs with
  | nil =>
      have hs : bi.sign = 0 := hzero hls
      simp only [s1BiFitsI64, hls, S1BigInt.toInt, hs, limbsVal, Option.some.injEq]
      change (0 : Int) = iv ↔ (0 : Int) = iv ∧ FitsI64 0
      exact ⟨fun h => ⟨h, fitsI64_zero⟩, fun ⟨h, _⟩ => h⟩
  | cons l0 rest =>
      cases rest with
      | nil =>
          have hs : bi.sign = 1 ∨ bi.sign = -1 := hnz (by simp [hls])
          have hval : limbsVal [l0] = l0 := by simp [limbsVal]
          rcases hs with hs1 | hsm1
          · have hto : bi.toInt = (l0 : Int) := by simp [S1BigInt.toInt, hs1, hls, hval]
            rw [hto]; simp only [s1BiFitsI64, hls, hs1]; exact fitsI64_pos_mag l0 iv
          · have hto : bi.toInt = -(l0 : Int) := by simp [S1BigInt.toInt, hsm1, hls, hval]
            rw [hto]; simp only [s1BiFitsI64, hls, hsm1]; exact fitsI64_neg_mag l0 iv
      | cons l1 rest2 =>
          cases rest2 with
          | nil =>
              have hs : bi.sign = 1 ∨ bi.sign = -1 := hnz (by simp [hls])
              have hval : limbsVal [l0, l1] = l0 + LIMB_BASE * l1 := by simp [limbsVal]
              rcases hs with hs1 | hsm1
              · have hto : bi.toInt = ((l0 + LIMB_BASE * l1 : Nat) : Int) := by
                  simp [S1BigInt.toInt, hs1, hls, hval]
                rw [hto]; simp only [s1BiFitsI64, hls, hs1]
                exact fitsI64_pos_mag (l0 + LIMB_BASE * l1) iv
              · have hto : bi.toInt = -((l0 + LIMB_BASE * l1 : Nat) : Int) := by
                  simp [S1BigInt.toInt, hsm1, hls, hval]
                rw [hto]; simp only [s1BiFitsI64, hls, hsm1]
                exact fitsI64_neg_mag (l0 + LIMB_BASE * l1) iv
          | cons l2 rest3 =>
              have hlen3 : (l0 :: l1 :: l2 :: rest3).length ≥ 3 := by simp
              have htop' : TopLimbPos (l0 :: l1 :: l2 :: rest3) := hls ▸ htop
              have hmag : limbsVal (l0 :: l1 :: l2 :: rest3) ≥ LIMB_BASE * LIMB_BASE :=
                limbsVal_ge_two_pow_64_of_len_ge_3 _ hlen3 htop'
              have hgt63 : limbsVal (l0 :: l1 :: l2 :: rest3) > TWO_POW_63_NAT := by
                have hsq := limb_base_sq_gt_two_pow_63; omega
              have hs : bi.sign = 1 ∨ bi.sign = -1 := hnz (by simp [hls])
              simp only [s1BiFitsI64, hls, reduceCtorEq, false_iff]
              intro ⟨_, hfits⟩
              unfold FitsI64 INT64_MIN INT64_MAX at hfits
              unfold TWO_POW_63_NAT at hgt63
              rcases hs with hs1 | hsm1
              · have hto : bi.toInt = ((limbsVal (l0 :: l1 :: l2 :: rest3) : Nat) : Int) := by
                  simp [S1BigInt.toInt, hs1, hls]
                rw [hto] at hfits; omega
              · have hto : bi.toInt = -((limbsVal (l0 :: l1 :: l2 :: rest3) : Nat) : Int) := by
                  simp [S1BigInt.toInt, hsm1, hls]
                rw [hto] at hfits; omega

theorem s1BiFitsI64_none_iff (bi : S1BigInt) (hnorm : bi.Normalized) :
    s1BiFitsI64 bi = none ↔ ¬ FitsI64 bi.toInt := by
  cases h : s1BiFitsI64 bi with
  | none =>
      simp only [true_iff]
      intro hfits
      have hsome := (s1BiFitsI64_some_iff bi hnorm bi.toInt).2 ⟨rfl, hfits⟩
      rw [h] at hsome
      cases hsome
  | some iv =>
      simp only [reduceCtorEq, false_iff]
      intro hnot
      exact hnot ((s1BiFitsI64_some_iff bi hnorm iv).1 h).2

/-- Exact sign-vs-bound correspondence for out-of-`i64` normalized `S1BigInt`s:
    `bi.sign < 0` iff `bi.toInt < INT64_MIN`. -/
theorem s1BiFitsI64_none_neg_iff (bi : S1BigInt) (hnorm : bi.Normalized)
    (hnone : s1BiFitsI64 bi = none) :
    bi.sign < 0 ↔ bi.toInt < INT64_MIN := by
  have hnotfits : ¬ FitsI64 bi.toInt := (s1BiFitsI64_none_iff bi hnorm).1 hnone
  have hout : bi.toInt < INT64_MIN ∨ bi.toInt > INT64_MAX :=
    (not_fitsI64_iff_out_of_bounds bi.toInt).1 hnotfits
  rcases hnorm with ⟨_, _, _, hnz⟩
  cases hls : bi.limbs with
  | nil =>
      simp only [s1BiFitsI64, hls] at hnone
      cases hnone
  | cons _ _ =>
      have hs : bi.sign = 1 ∨ bi.sign = -1 := hnz (by simp [hls])
      rcases hs with hs1 | hsm1
      · have hto : bi.toInt = ((limbsVal bi.limbs : Nat) : Int) := by
          simp [S1BigInt.toInt, hs1]
        rw [hto] at hout ⊢
        rw [hs1]
        unfold INT64_MIN at hout ⊢
        unfold INT64_MAX at hout
        omega
      · have hto : bi.toInt = -((limbsVal bi.limbs : Nat) : Int) := by
          simp [S1BigInt.toInt, hsm1]
        rw [hto] at hout ⊢
        rw [hsm1]
        unfold INT64_MIN at hout ⊢
        unfold INT64_MAX at hout
        omega

/-- Exact sign-vs-bound correspondence for out-of-`i64` normalized `S1BigInt`s:
    `¬ (bi.sign < 0)` iff `bi.toInt > INT64_MAX` (equivalently `bi.toInt ≥ 2^63`). -/
theorem s1BiFitsI64_none_pos_iff (bi : S1BigInt) (hnorm : bi.Normalized)
    (hnone : s1BiFitsI64 bi = none) :
    ¬ (bi.sign < 0) ↔ bi.toInt > INT64_MAX := by
  have hnotfits : ¬ FitsI64 bi.toInt := (s1BiFitsI64_none_iff bi hnorm).1 hnone
  have hout : bi.toInt < INT64_MIN ∨ bi.toInt > INT64_MAX :=
    (not_fitsI64_iff_out_of_bounds bi.toInt).1 hnotfits
  have hneg := s1BiFitsI64_none_neg_iff bi hnorm hnone
  unfold INT64_MIN at hout hneg
  unfold INT64_MAX at hout ⊢
  omega

/-- Construct a `S1BigInt` from a sign (`-1`, `0`, `1`) and little-endian base-`2^32` limbs. -/
def mkBigInt (sign : Int) (limbs : List Nat) : S1BigInt :=
  { sign := sign, limbs := limbs }

/-! ============================================================================
    PART 2: RUNTIME TAGGED VALUES (`RtVal`: UNBOXED `i64` vs. BOXED `S1BigInt`)
    ============================================================================ -/

/-- Runtime representation of an integer value passed as `int64_t v` to
    `s1_int_in_ranges_flagged` / `s1_int_in_ranges`:
    - `unboxed iv`: raw signed 64-bit integer (`!s1_is_bi(v)`).
    - `boxed bi`: heap-allocated `S1BigInt` handle (`s1_is_bi(v)` and `s1_bi_lookup(v) = bi`),
      which may hold either an out-of-`i64` BigInt or an in-range integer. -/
inductive RtVal where
  | unboxed (iv : Int)
  | boxed   (bi : S1BigInt)
  deriving DecidableEq, Repr

/-- Well-formedness of a runtime integer value. -/
def RtVal.WF : RtVal → Prop
  | .unboxed iv => FitsI64 iv
  | .boxed bi   => bi.Normalized

/-- Mathematical integer denoted by a runtime value. -/
def RtVal.toInt : RtVal → Int
  | .unboxed iv => iv
  | .boxed bi   => bi.toInt

theorem RtVal.wf_unboxed {iv : Int} (h : FitsI64 iv) : (RtVal.unboxed iv).WF := h

theorem RtVal.wf_boxed {bi : S1BigInt} (h : bi.Normalized) : (RtVal.boxed bi).WF := h

/-! ============================================================================
    PART 3: MATHEMATICAL RANGE SPECIFICATION & AST LOWERING
    ============================================================================ -/

/-- Lower endpoint of a mathematical integer interval. -/
inductive LoBound where
  | openLo
  | closedLo (v : Int)
  deriving DecidableEq, Repr

/-- Upper endpoint of a mathematical integer interval. -/
inductive HiBound where
  | openHi
  | closedHi (v : Int)
  deriving DecidableEq, Repr

/-- Mathematical integer interval `[lo, hi]` with optional open endpoints (`-∞` / `+∞`). -/
structure MathRange where
  lo : LoBound
  hi : HiBound
  deriving DecidableEq, Repr

/-- A union of mathematical integer intervals. -/
abbrev MathRangeUnion := List MathRange

/-- Executable lower-bound satisfaction check. -/
def LoBound.satisfies (b : LoBound) (z : Int) : Bool :=
  match b with
  | .openLo     => true
  | .closedLo v => decide (v ≤ z)

/-- Executable upper-bound satisfaction check. -/
def HiBound.satisfies (b : HiBound) (z : Int) : Bool :=
  match b with
  | .openHi     => true
  | .closedHi v => decide (z ≤ v)

/-- Executable mathematical membership in a single interval. -/
def MathRange.mem (r : MathRange) (z : Int) : Bool :=
  r.lo.satisfies z && r.hi.satisfies z

/-- Executable mathematical membership in a union of intervals. -/
def MathRangeUnion.mem (rs : MathRangeUnion) (z : Int) : Bool :=
  rs.any (fun r => r.mem z)

/-- Well-formedness of a `MathRange`: every finite endpoint fits in signed 64-bit `i64`. -/
def LoBound.WF : LoBound → Prop
  | .openLo     => True
  | .closedLo v => FitsI64 v

def HiBound.WF : HiBound → Prop
  | .openHi     => True
  | .closedHi v => FitsI64 v

def MathRange.WF (r : MathRange) : Prop :=
  r.lo.WF ∧ r.hi.WF

def MathRangeUnion.WF (rs : MathRangeUnion) : Prop :=
  ∀ r ∈ rs, r.WF

/-- Predicate asserting that every range in `rs` has both finite lower and finite upper bounds. -/
def MathRange.IsClosed (r : MathRange) : Prop :=
  (∃ lo, r.lo = .closedLo lo) ∧ (∃ hi, r.hi = .closedHi hi)

def MathRangeUnion.AllClosed (rs : MathRangeUnion) : Prop :=
  ∀ r ∈ rs, r.IsClosed

/-- Canonical C34 intervals referenced throughout the specification and tests. -/
def rangeClosedZeroToMax : MathRange :=
  { lo := .closedLo 0, hi := .closedHi INT64_MAX }

def rangeOpenZeroUp : MathRange :=
  { lo := .closedLo 0, hi := .openHi }

def rangeClosedMinToZero : MathRange :=
  { lo := .closedLo INT64_MIN, hi := .closedHi 0 }

def rangeOpenDownToZero : MathRange :=
  { lo := .openLo, hi := .closedHi 0 }

def rangeFullOpen : MathRange :=
  { lo := .openLo, hi := .openHi }

theorem rangeClosedZeroToMax_wf : rangeClosedZeroToMax.WF :=
  ⟨fitsI64_zero, fitsI64_int64_max⟩

theorem rangeOpenZeroUp_wf : rangeOpenZeroUp.WF :=
  ⟨fitsI64_zero, trivial⟩

theorem rangeClosedMinToZero_wf : rangeClosedMinToZero.WF :=
  ⟨fitsI64_int64_min, fitsI64_zero⟩

theorem rangeOpenDownToZero_wf : rangeOpenDownToZero.WF :=
  ⟨trivial, fitsI64_zero⟩

theorem rangeFullOpen_wf : rangeFullOpen.WF :=
  ⟨trivial, trivial⟩

/-- Key mathematical lemma: for any `z > INT64_MAX` and any `i64`-bounded `LoBound`,
    `lo.satisfies z` is ALWAYS `true`, and `hi.satisfies z` is `true` iff `hi = .openHi`. -/
theorem mathRange_mem_of_gt_int64_max (r : MathRange) (hwf : r.WF) {z : Int}
    (hgt : z > INT64_MAX) :
    r.mem z = (r.hi == .openHi) := by
  rcases hwf with ⟨hlo, hhi⟩
  cases hlo_eq : r.lo with
  | openLo =>
      cases hhi_eq : r.hi with
      | openHi => simp [MathRange.mem, LoBound.satisfies, HiBound.satisfies, hlo_eq, hhi_eq]
      | closedHi hv =>
          simp only [HiBound.WF, hhi_eq, FitsI64] at hhi
          have hnotle : ¬ (z ≤ hv) := by omega
          simp [MathRange.mem, LoBound.satisfies, HiBound.satisfies, hlo_eq, hhi_eq, hnotle]
  | closedLo lv =>
      simp only [LoBound.WF, hlo_eq, FitsI64] at hlo
      have hle : lv ≤ z := by omega
      cases hhi_eq : r.hi with
      | openHi =>
          simp [MathRange.mem, LoBound.satisfies, HiBound.satisfies, hlo_eq, hhi_eq, hle]
      | closedHi hv =>
          simp only [HiBound.WF, hhi_eq, FitsI64] at hhi
          have hnotle : ¬ (z ≤ hv) := by omega
          simp [MathRange.mem, LoBound.satisfies, HiBound.satisfies, hlo_eq, hhi_eq, hle, hnotle]

/-- Key mathematical lemma: for any `z < INT64_MIN` and any `i64`-bounded `HiBound`,
    `hi.satisfies z` is ALWAYS `true`, and `lo.satisfies z` is `true` iff `lo = .openLo`. -/
theorem mathRange_mem_of_lt_int64_min (r : MathRange) (hwf : r.WF) {z : Int}
    (hlt : z < INT64_MIN) :
    r.mem z = (r.lo == .openLo) := by
  rcases hwf with ⟨hlo, hhi⟩
  cases hhi_eq : r.hi with
  | openHi =>
      cases hlo_eq : r.lo with
      | openLo => simp [MathRange.mem, LoBound.satisfies, HiBound.satisfies, hlo_eq, hhi_eq]
      | closedLo lv =>
          simp only [LoBound.WF, hlo_eq, FitsI64] at hlo
          have hnotle : ¬ (lv ≤ z) := by omega
          simp [MathRange.mem, LoBound.satisfies, HiBound.satisfies, hlo_eq, hhi_eq, hnotle]
  | closedHi hv =>
      simp only [HiBound.WF, hhi_eq, FitsI64] at hhi
      have hle : z ≤ hv := by omega
      cases hlo_eq : r.lo with
      | openLo =>
          simp [MathRange.mem, LoBound.satisfies, HiBound.satisfies, hlo_eq, hhi_eq, hle]
      | closedLo lv =>
          simp only [LoBound.WF, hlo_eq, FitsI64] at hlo
          have hnotle : ¬ (lv ≤ z) := by omega
          simp [MathRange.mem, LoBound.satisfies, HiBound.satisfies, hlo_eq, hhi_eq, hle, hnotle]

/-- Zed AST range kind (`#upto` for inclusive `..=`, `#below` for exclusive `..<`). -/
inductive AstRangeKind where
  | upto
  | below
  deriving DecidableEq, Repr

/-- Zed AST integer range specification (`int[lo..=hi]`, `int[lo..<hi]`, `int[lo..]`, `int[..=hi]`, `int[..]`). -/
structure AstIntRange where
  low  : Option Int
  high : Option Int
  kind : AstRangeKind
  deriving DecidableEq, Repr

/-- Mathematical membership directly on `AstIntRange` (before lowering `#below` to `hi - 1`). -/
def AstIntRange.mem (ar : AstIntRange) (z : Int) : Bool :=
  let loOk := match ar.low with
    | none    => true
    | some lv => decide (lv ≤ z)
  let hiOk := match ar.high with
    | none    => true
    | some hv =>
        match ar.kind with
        | .upto  => decide (z ≤ hv)
        | .below => decide (z < hv)
  loOk && hiOk

/-- Lowers a Zed `AstIntRange` to a `MathRange` (matching `lower_is_ranges.zed` `#below -> hv - 1`,
    while preserving explicit `openLo` / `openHi` instead of collapsing them to `I64_MIN`/`I64_MAX`). -/
def lowerAstRange (ar : AstIntRange) : MathRange :=
  { lo := match ar.low with
      | none    => .openLo
      | some lv => .closedLo lv
    hi := match ar.high with
      | none    => .openHi
      | some hv =>
          match ar.kind with
          | .upto  => .closedHi hv
          | .below => .closedHi (hv - 1) }

theorem lowerAstRange_mem (ar : AstIntRange) (z : Int) :
    (lowerAstRange ar).mem z = ar.mem z := by
  unfold lowerAstRange MathRange.mem AstIntRange.mem
  cases ar.low with
  | none =>
      cases ar.high with
      | none => simp [LoBound.satisfies, HiBound.satisfies]
      | some hv =>
          cases ar.kind with
          | upto  => simp [LoBound.satisfies, HiBound.satisfies]
          | below =>
              simp only [LoBound.satisfies, HiBound.satisfies, Bool.true_and]
              by_cases h : z < hv
              · have h' : z ≤ hv - 1 := by omega
                simp [h, h']
              · have h' : ¬ (z ≤ hv - 1) := by omega
                simp [h, h']
  | some lv =>
      cases ar.high with
      | none => simp [LoBound.satisfies, HiBound.satisfies]
      | some hv =>
          cases ar.kind with
          | upto  => simp [LoBound.satisfies, HiBound.satisfies]
          | below =>
              simp only [LoBound.satisfies, HiBound.satisfies]
              by_cases h : z < hv
              · have h' : z ≤ hv - 1 := by omega
                simp [h, h']
              · have h' : ¬ (z ≤ hv - 1) := by omega
                simp [h, h']

/-! ============================================================================
    PART 4: FLAGGED `.rodata` TABLE BIT-LEVEL ENCODING (`rt_shim.c`)
    ============================================================================ -/

/-- Exact 64-bit flag constants from `zed/selfhost/stage1_driver/rt_shim.c` lines 14781–14783. -/
def S1_RANGE_OPEN_LO : BitVec 64 := 1#64
def S1_RANGE_OPEN_HI : BitVec 64 := 2#64
def S1_RANGE_TBL_FLAGGED : BitVec 64 := 1#64 <<< 62

theorem s1_range_open_lo_val : S1_RANGE_OPEN_LO.toNat = 1 := by decide
theorem s1_range_open_hi_val : S1_RANGE_OPEN_HI.toNat = 2 := by decide
theorem s1_range_tbl_flagged_val : S1_RANGE_TBL_FLAGGED.toNat = TWO_POW_62_NAT := by decide

theorem s1_range_flags_disjoint : (S1_RANGE_OPEN_LO &&& S1_RANGE_OPEN_HI) = 0#64 := by decide

/-- Flag test helpers matching `(fl & S1_RANGE_OPEN_LO) != 0` and `(fl & S1_RANGE_OPEN_HI) != 0`. -/
def hasOpenLo (fl : BitVec 64) : Bool :=
  (fl &&& S1_RANGE_OPEN_LO) != 0#64

def hasOpenHi (fl : BitVec 64) : Bool :=
  (fl &&& S1_RANGE_OPEN_HI) != 0#64

/-- Encodes `(openLo, openHi)` booleans into the 64-bit `fl` word. -/
def encodeFlags (openLo openHi : Bool) : BitVec 64 :=
  (if openLo then S1_RANGE_OPEN_LO else 0#64) |||
  (if openHi then S1_RANGE_OPEN_HI else 0#64)

theorem hasOpenLo_encodeFlags (openLo openHi : Bool) :
    hasOpenLo (encodeFlags openLo openHi) = openLo := by
  cases openLo <;> cases openHi <;> decide

theorem hasOpenHi_encodeFlags (openLo openHi : Bool) :
    hasOpenHi (encodeFlags openLo openHi) = openHi := by
  cases openLo <;> cases openHi <;> decide

/-- A single 3-word entry `(lo, hi, flags)` in a flagged `.rodata` range table. -/
structure FlaggedEntry where
  lo    : Int
  hi    : Int
  flags : BitVec 64
  deriving DecidableEq, Repr

/-- Encodes a `MathRange` into a 3-word `FlaggedEntry`.
    Open endpoints store `INT64_MIN`/`INT64_MAX` in the bound slot AND set the explicit
    `S1_RANGE_OPEN_LO` / `S1_RANGE_OPEN_HI` bit in `flags`. -/
def encodeRange (r : MathRange) : FlaggedEntry :=
  { lo    := match r.lo with
      | .openLo     => INT64_MIN
      | .closedLo v => v
    hi    := match r.hi with
      | .openHi     => INT64_MAX
      | .closedHi v => v
    flags := encodeFlags (r.lo == .openLo) (r.hi == .openHi) }

/-- Decodes a 3-word `FlaggedEntry` back to its `MathRange`. -/
def decodeEntry (e : FlaggedEntry) : MathRange :=
  { lo := if hasOpenLo e.flags then .openLo else .closedLo e.lo
    hi := if hasOpenHi e.flags then .openHi else .closedHi e.hi }

theorem hasOpenLo_encodeRange (r : MathRange) :
    hasOpenLo (encodeRange r).flags = (r.lo == .openLo) := by
  simp [encodeRange, hasOpenLo_encodeFlags]

theorem hasOpenHi_encodeRange (r : MathRange) :
    hasOpenHi (encodeRange r).flags = (r.hi == .openHi) := by
  simp [encodeRange, hasOpenHi_encodeFlags]

theorem decodeEntry_encodeRange (r : MathRange) :
    decodeEntry (encodeRange r) = r := by
  rcases r with ⟨lo, hi⟩
  cases lo <;> cases hi <;> simp [decodeEntry, encodeRange, hasOpenLo_encodeFlags, hasOpenHi_encodeFlags]

/-- Legacy 2-word entry `(lo, hi)` in an unflagged `.rodata` range table. -/
structure LegacyEntry where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Packs a `MathRange` into a legacy 2-word `(lo, hi)` entry (as in `lower_is_ranges.zed`). -/
def encodeRangeLegacy (r : MathRange) : LegacyEntry :=
  { lo := match r.lo with
      | .openLo     => INT64_MIN
      | .closedLo v => v
    hi := match r.hi with
      | .openHi     => INT64_MAX
      | .closedHi v => v }

/-- Header word encoding for flagged tables: `hdr = (uint64_t)n | S1_RANGE_TBL_FLAGGED`. -/
def encodeFlaggedHeader (n : Nat) : BitVec 64 :=
  BitVec.ofNat 64 n ||| S1_RANGE_TBL_FLAGGED

/-- Checks whether a table header has bit 62 (`S1_RANGE_TBL_FLAGGED`) set. -/
def headerIsFlagged (hdr : BitVec 64) : Bool :=
  (hdr &&& S1_RANGE_TBL_FLAGGED) != 0#64

/-- Extracts the entry count `n = (int64_t)(hdr & ~S1_RANGE_TBL_FLAGGED)`. -/
def headerCount (hdr : BitVec 64) : Nat :=
  (hdr &&& ~~~S1_RANGE_TBL_FLAGGED).toNat

/-- Elementary bit-test lemma: if `n < 2^k` and `k ≤ i`, then bit `i` of `n` is `false`. -/
theorem nat_testBit_of_lt_pow (n k i : Nat) (h : n < 2 ^ k) (hki : k ≤ i) :
    n.testBit i = false := by
  have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hki
  have hlt : n < 2 ^ i := Nat.lt_of_lt_of_le h hpow
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  rfl

/-- Elementary bit-test lemma: bit `m` of `1` is `false` for all `m ≠ 0`. -/
theorem nat_testBit_one_ne_zero (m : Nat) (hm : m ≠ 0) :
    Nat.testBit 1 m = false := by
  have hlt : 1 < 2 ^ m := by
    cases m with
    | zero => exact absurd rfl hm
    | succ k =>
        have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        rw [Nat.pow_succ]
        omega
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  rfl

/-- Exact bit-level characterization of `S1_RANGE_TBL_FLAGGED = 1#64 <<< 62`:
    its `i`-th bit (for `i < 64`) is `true` iff `i = 62`. -/
theorem s1_range_tbl_flagged_getLsbD (i : Nat) (hi : i < 64) :
    S1_RANGE_TBL_FLAGGED.getLsbD i = decide (i = 62) := by
  unfold S1_RANGE_TBL_FLAGGED
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases h62 : i = 62
  · subst h62; decide
  · by_cases hlt : i < 62
    · simp [hlt, h62]
    · have hne : i - 62 ≠ 0 := by omega
      have hsublt : i - 62 < 64 := by omega
      simp only [hlt, decide_false, Bool.not_false, Bool.true_and, h62]
      rw [BitVec.getLsbD_ofNat]
      simp [hsublt, nat_testBit_one_ne_zero (i - 62) hne]

/-- Exact bit-level characterization of `n + 2^62` when `n < 2^62`. -/
theorem nat_testBit_add_pow62 (n i : Nat) (hn : n < 2 ^ 62) :
    (n + 2 ^ 62).testBit i = (n.testBit i || decide (i = 62)) := by
  by_cases hi : i < 62
  · have hneq : i ≠ 62 := by omega
    simp only [hneq, decide_false, Bool.or_false]
    have hpow_pos : 0 < 2 ^ i := Nat.pow_pos (by decide)
    have hsplit : 2 ^ 62 = 2 ^ (62 - i) * 2 ^ i := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (n + 2 ^ 62) / 2 ^ i = n / 2 ^ i + 2 ^ (62 - i) := by
      rw [hsplit, Nat.add_mul_div_right _ _ hpow_pos]
    have heven : 2 ^ (62 - i) % 2 = 0 := by
      have hsub : 62 - i = (61 - i) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      omega
    have hmod : (n / 2 ^ i + 2 ^ (62 - i)) % 2 = (n / 2 ^ i) % 2 := by omega
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.and_comm 1, Nat.and_one_is_mod, hmod]
  · by_cases heq : i = 62
    · subst heq
      have htb : n.testBit 62 = false := nat_testBit_of_lt_pow n 62 62 hn (Nat.le_refl 62)
      simp only [htb, decide_true, Bool.false_or]
      have hpow_pos : 0 < 2 ^ 62 := Nat.pow_pos (by decide)
      have hdiv : (n + 2 ^ 62) / 2 ^ 62 = 1 := by
        rw [Nat.add_div_right _ hpow_pos, Nat.div_eq_of_lt hn]
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    · have hgt : 63 ≤ i := by omega
      have hneq : i ≠ 62 := heq
      have hlt63 : n + 2 ^ 62 < 2 ^ 63 := by
        have h2 : 2 ^ 63 = 2 ^ 62 + 2 ^ 62 := by decide
        omega
      have htb1 : (n + 2 ^ 62).testBit i = false :=
        nat_testBit_of_lt_pow (n + 2 ^ 62) 63 i hlt63 hgt
      have htb2 : n.testBit i = false := nat_testBit_of_lt_pow n 62 i hn (by omega)
      simp [htb1, htb2, hneq]

/-- Bit-62 tagging invariant: for every `n`, `encodeFlaggedHeader n` has bit 62 set. -/
theorem headerIsFlagged_encodeFlaggedHeader (n : Nat) :
    headerIsFlagged (encodeFlaggedHeader n) = true := by
  unfold headerIsFlagged encodeFlaggedHeader S1_RANGE_TBL_FLAGGED
  simp only [bne_iff_ne, ne_eq]
  intro h
  have hbit := congrArg (fun bv => bv.getLsbD 62) h
  simp at hbit

/-- Bit-62 unmasking invariant: for every `n < 2^62`, `headerCount (encodeFlaggedHeader n) = n`. -/
theorem headerCount_encodeFlaggedHeader (n : Nat) (hn : n < TWO_POW_62_NAT) :
    headerCount (encodeFlaggedHeader n) = n := by
  unfold headerCount encodeFlaggedHeader
  have hlt62 : n < 2 ^ 62 := by unfold TWO_POW_62_NAT at hn; exact hn
  have hlt64 : n < 2 ^ 64 := by omega
  have hEq : ((BitVec.ofNat 64 n ||| S1_RANGE_TBL_FLAGGED) &&& ~~~S1_RANGE_TBL_FLAGGED) =
      BitVec.ofNat 64 n := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
      BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
      s1_range_tbl_flagged_getLsbD i hi]
    by_cases h62 : i = 62
    · subst h62
      have htb : n.testBit 62 = false := nat_testBit_of_lt_pow n 62 62 hlt62 (Nat.le_refl 62)
      simp [htb]
    · simp [h62]
  rw [hEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]

/-- Exact numeric equivalence: for `n < 2^62`, `encodeFlaggedHeader n = BitVec.ofNat 64 (n + 2^62)`. -/
theorem encodeFlaggedHeader_eq_ofNat_add (n : Nat) (hn : n < TWO_POW_62_NAT) :
    encodeFlaggedHeader n = BitVec.ofNat 64 (n + 2 ^ 62) := by
  have hlt62 : n < 2 ^ 62 := by unfold TWO_POW_62_NAT at hn; exact hn
  unfold encodeFlaggedHeader
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    s1_range_tbl_flagged_getLsbD i hi, nat_testBit_add_pow62 n i hlt62]

/-- Signed positivity of flagged header: for every `n < 2^62`, `encodeFlaggedHeader n` has
    sign bit 63 equal to `0` and bit 62 equal to `1`, so `(int64_t)hdr > 0` ALWAYS holds
    (so `if (t[0] <= 0) return 0;` in `rt_shim.c` never rejects a flagged table). -/
theorem encodeFlaggedHeader_signed_pos (n : Nat) (hn : n < TWO_POW_62_NAT) :
    (encodeFlaggedHeader n).toInt > 0 := by
  have hlt62 : n < 2 ^ 62 := by unfold TWO_POW_62_NAT at hn; exact hn
  have hlt63 : n + 2 ^ 62 < 2 ^ 63 := by
    have h2 : 2 ^ 63 = 2 ^ 62 + 2 ^ 62 := by decide
    rw [h2]; exact Nat.add_lt_add_right hlt62 (2 ^ 62)
  have hlt64 : n + 2 ^ 62 < 2 ^ 64 := Nat.lt_trans hlt63 (by decide)
  have h2mul : 2 * (n + 2 ^ 62) < 2 ^ 64 := by
    have h2 : 2 ^ 64 = 2 * 2 ^ 63 := by decide
    rw [h2]; exact Nat.mul_lt_mul_of_pos_left hlt63 (by decide)
  have hpos : 0 < n + 2 ^ 62 := Nat.lt_of_lt_of_le (by decide : 0 < 2 ^ 62) (Nat.le_add_left _ _)
  rw [encodeFlaggedHeader_eq_ofNat_add n hn, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt64]
  simp only [h2mul, ↓reduceIte]
  exact Int.natCast_pos.2 hpos

/-- Legacy header has bit 62 clear whenever `n < 2^62`. -/
theorem legacyHeader_not_flagged (n : Nat) (hn : n < TWO_POW_62_NAT) :
    headerIsFlagged (BitVec.ofNat 64 n) = false := by
  have hlt62 : n < 2 ^ 62 := by unfold TWO_POW_62_NAT at hn; exact hn
  unfold headerIsFlagged
  simp only [bne_eq_false_iff_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat,
    hi, decide_true, Bool.true_and, s1_range_tbl_flagged_getLsbD i hi]
  by_cases h62 : i = 62
  · subst h62
    have htb : n.testBit 62 = false := nat_testBit_of_lt_pow n 62 62 hlt62 (Nat.le_refl 62)
    simp [htb]
  · simp [h62]

/-- Packed flagged `.rodata` table: header word `t[0]` + 3-word entries `t[1..]`. -/
structure FlaggedTable where
  hdr     : BitVec 64
  entries : List FlaggedEntry
  deriving DecidableEq, Repr

/-- Packed legacy `.rodata` table: header word `t[0]` + 2-word entries `t[1..]`. -/
structure LegacyTable where
  hdr     : BitVec 64
  entries : List LegacyEntry
  deriving DecidableEq, Repr

/-- Unified `.rodata` table passed by pointer to `s1_int_in_ranges`. -/
inductive RangeTable where
  | flagged (tbl : FlaggedTable)
  | legacy  (tbl : LegacyTable)
  deriving DecidableEq, Repr

/-- Packs a `MathRangeUnion` into a flagged `.rodata` table with bit-62 header tag. -/
def packFlaggedTable (rs : MathRangeUnion) : FlaggedTable :=
  { hdr     := encodeFlaggedHeader rs.length
    entries := rs.map encodeRange }

/-- Packs a `MathRangeUnion` into a legacy 2-word `.rodata` table (no flag bits). -/
def packLegacyTable (rs : MathRangeUnion) : LegacyTable :=
  { hdr     := BitVec.ofNat 64 rs.length
    entries := rs.map encodeRangeLegacy }

/-! ============================================================================
    PART 5: EXECUTABLE REFERENCE EVALUATORS (EXACT `rt_shim.c` MODELS)
    ============================================================================ -/

/-- Single-entry in-`i64`-range check used by both the unboxed path and the
    `s1_bi_fits_i64` path of `s1_int_in_ranges_flagged_impl`. -/
def flaggedEntryMatchesI64 (iv : Int) (e : FlaggedEntry) : Bool :=
  let loOk := hasOpenLo e.flags || decide (iv ≥ e.lo)
  let hiOk := hasOpenHi e.flags || decide (iv ≤ e.hi)
  loOk && hiOk

/-- Single-entry out-of-`i64`-range BigInt check used by `s1_int_in_ranges_flagged_impl`:
    - `neg = (bi.sign < 0)` -> matches iff `(fl & S1_RANGE_OPEN_LO) != 0`
    - `!neg`                -> matches iff `(fl & S1_RANGE_OPEN_HI) != 0`. -/
def flaggedEntryMatchesOverflowBigInt (neg : Bool) (e : FlaggedEntry) : Bool :=
  (neg && hasOpenLo e.flags) || (!neg && hasOpenHi e.flags)

/-- Exact executable model of `s1_int_in_ranges_flagged_impl(v, entries, n)`
    (`rt_shim.c` lines 14785–14814). -/
def s1IntInRangesFlaggedImpl (v : RtVal) (entries : List FlaggedEntry) : Bool :=
  if entries.isEmpty then
    false
  else
    match v with
    | .boxed bi =>
        match s1BiFitsI64 bi with
        | some iv => entries.any (flaggedEntryMatchesI64 iv)
        | none =>
            let neg := decide (bi.sign < 0)
            entries.any (flaggedEntryMatchesOverflowBigInt neg)
    | .unboxed iv =>
        entries.any (flaggedEntryMatchesI64 iv)

/-- Exact executable model of `s1_int_in_ranges_flagged(v, tbl_ptr)`
    (`rt_shim.c` lines 14816–14822), including null-pointer check (`none`),
    `t[0] <= 0` guard, and bit-62 unmasking. -/
def s1IntInRangesFlagged (v : RtVal) (tbl : Option FlaggedTable) : Bool :=
  match tbl with
  | none => false
  | some t =>
      if t.hdr.toInt ≤ 0 then
        false
      else
        let n := headerCount t.hdr
        s1IntInRangesFlaggedImpl v (t.entries.take n)

/-- Legacy 2-word entry check (C34-fixed: out-of-`i64` BigInts always return `false`). -/
def legacyEntryMatchesI64 (iv : Int) (e : LegacyEntry) : Bool :=
  decide (iv ≥ e.lo) && decide (iv ≤ e.hi)

def s1IntInRangesLegacyImpl (v : RtVal) (entries : List LegacyEntry) : Bool :=
  match v with
  | .boxed bi =>
      match s1BiFitsI64 bi with
      | some iv => entries.any (legacyEntryMatchesI64 iv)
      | none    => false
  | .unboxed iv =>
      entries.any (legacyEntryMatchesI64 iv)

/-- Exact executable model of `s1_int_in_ranges(v, tbl_ptr)`
    (`rt_shim.c` lines 14824–14848), dispatching on bit 62 (`S1_RANGE_TBL_FLAGGED`). -/
def s1IntInRangesDispatch (v : RtVal) (tbl : Option RangeTable) : Bool :=
  match tbl with
  | none => false
  | some (.flagged t) =>
      if t.hdr.toInt ≤ 0 then
        false
      else if headerIsFlagged t.hdr then
        let n := headerCount t.hdr
        s1IntInRangesFlaggedImpl v (t.entries.take n)
      else
        false
  | some (.legacy t) =>
      if t.hdr.toInt ≤ 0 then
        false
      else if headerIsFlagged t.hdr then
        false
      else
        let n := t.hdr.toNat
        s1IntInRangesLegacyImpl v (t.entries.take n)

/-! ============================================================================
    PART 6: CORE SOUNDNESS, PRESERVATION & HEADLINE C34 THEOREMS
    ============================================================================ -/

/-- Exact single-entry equivalence on any integer `iv`: `flaggedEntryMatchesI64 iv (encodeRange r)`
    is identically `r.mem iv`. -/
theorem flaggedEntryMatchesI64_encodeRange (iv : Int) (r : MathRange) :
    flaggedEntryMatchesI64 iv (encodeRange r) = r.mem iv := by
  unfold flaggedEntryMatchesI64 MathRange.mem
  rw [hasOpenLo_encodeRange, hasOpenHi_encodeRange]
  rcases r with ⟨lo, hi⟩
  cases lo with
  | openLo =>
      cases hi with
      | openHi => simp [encodeRange, LoBound.satisfies, HiBound.satisfies]
      | closedHi hv => simp [encodeRange, LoBound.satisfies, HiBound.satisfies]
  | closedLo lv =>
      cases hi with
      | openHi => simp [encodeRange, LoBound.satisfies, HiBound.satisfies]
      | closedHi hv =>
          have hlo : (LoBound.closedLo lv == LoBound.openLo) = false := rfl
          have hhi : (HiBound.closedHi hv == HiBound.openHi) = false := rfl
          simp [encodeRange, LoBound.satisfies, HiBound.satisfies, hlo, hhi]

/-- Exact single-entry equivalence for positive-overflow BigInts (`z > INT64_MAX`). -/
theorem flaggedEntryMatchesOverflow_pos (r : MathRange) (hwf : r.WF) {z : Int}
    (hgt : z > INT64_MAX) :
    flaggedEntryMatchesOverflowBigInt false (encodeRange r) = r.mem z := by
  unfold flaggedEntryMatchesOverflowBigInt
  rw [hasOpenHi_encodeRange]
  simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or]
  exact (mathRange_mem_of_gt_int64_max r hwf hgt).symm

/-- Exact single-entry equivalence for negative-overflow BigInts (`z < INT64_MIN`). -/
theorem flaggedEntryMatchesOverflow_neg (r : MathRange) (hwf : r.WF) {z : Int}
    (hlt : z < INT64_MIN) :
    flaggedEntryMatchesOverflowBigInt true (encodeRange r) = r.mem z := by
  unfold flaggedEntryMatchesOverflowBigInt
  rw [hasOpenLo_encodeRange]
  simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
  exact (mathRange_mem_of_lt_int64_min r hwf hlt).symm

/-- Helper: `List.any` over `rs.map f` equals `List.any` over `rs` when `g (f r) = h r`
    for every `r ∈ rs`. -/
theorem list_any_map_eq_of_mem {α β : Type} (rs : List α) (f : α → β)
    (g : β → Bool) (h : α → Bool) (heq : ∀ r ∈ rs, g (f r) = h r) :
    (rs.map f).any g = rs.any h := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
      simp only [List.map_cons, List.any_cons]
      have hhead : g (f r) = h r := heq r (List.Mem.head rest)
      have htail : (rest.map f).any g = rest.any h :=
        ih (fun x hx => heq x (List.Mem.tail r hx))
      rw [hhead, htail]

/-- **Main Core Soundness Theorem (`s1IntInRangesFlaggedImpl_sound`)**:
    For EVERY well-formed runtime value `v` (whether unboxed `i64` or heap-allocated `S1BigInt`
    of arbitrary precision) and EVERY well-formed `MathRangeUnion` `rs`,
    `s1IntInRangesFlaggedImpl v (rs.map encodeRange) = rs.mem v.toInt`. -/
theorem s1IntInRangesFlaggedImpl_sound (v : RtVal) (hv : v.WF)
    (rs : MathRangeUnion) (hrs : MathRangeUnion.WF rs) :
    s1IntInRangesFlaggedImpl v (rs.map encodeRange) = MathRangeUnion.mem rs v.toInt := by
  cases rs with
  | nil =>
      simp [s1IntInRangesFlaggedImpl, MathRangeUnion.mem]
  | cons r0 rest =>
      simp only [s1IntInRangesFlaggedImpl, List.map_cons, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte]
      cases v with
      | unboxed iv =>
          simp only [RtVal.toInt, MathRangeUnion.mem]
          exact list_any_map_eq_of_mem (r0 :: rest) encodeRange
            (flaggedEntryMatchesI64 iv) (fun r => r.mem iv)
            (fun r _ => flaggedEntryMatchesI64_encodeRange iv r)
      | boxed bi =>
          simp only [RtVal.WF] at hv
          simp only [RtVal.toInt, MathRangeUnion.mem]
          cases hfit : s1BiFitsI64 bi with
          | some iv =>
              have heqInt : bi.toInt = iv := ((s1BiFitsI64_some_iff bi hv iv).1 hfit).1
              rw [heqInt]
              exact list_any_map_eq_of_mem (r0 :: rest) encodeRange
                (flaggedEntryMatchesI64 iv) (fun r => r.mem iv)
                (fun r _ => flaggedEntryMatchesI64_encodeRange iv r)
          | none =>
              by_cases hneg : bi.sign < 0
              · have hlt : bi.toInt < INT64_MIN :=
                  (s1BiFitsI64_none_neg_iff bi hv hfit).1 hneg
                simp only [hneg, decide_true]
                exact list_any_map_eq_of_mem (r0 :: rest) encodeRange
                  (flaggedEntryMatchesOverflowBigInt true) (fun r => r.mem bi.toInt)
                  (fun r hr => flaggedEntryMatchesOverflow_neg r (hrs r hr) hlt)
              · have hgt : bi.toInt > INT64_MAX :=
                  (s1BiFitsI64_none_pos_iff bi hv hfit).1 hneg
                simp only [hneg, decide_false]
                exact list_any_map_eq_of_mem (r0 :: rest) encodeRange
                  (flaggedEntryMatchesOverflowBigInt false) (fun r => r.mem bi.toInt)
                  (fun r hr => flaggedEntryMatchesOverflow_pos r (hrs r hr) hgt)

/-- **Full Entry-Point Soundness (`s1IntInRangesFlagged_sound`)**:
    Includes null check, signed header check (`t[0] <= 0`), bit-62 unmasking, and
    `s1IntInRangesFlaggedImpl` dispatch. -/
theorem s1IntInRangesFlagged_sound (v : RtVal) (hv : v.WF)
    (rs : MathRangeUnion) (hrs : MathRangeUnion.WF rs) (hlen : rs.length < TWO_POW_62_NAT) :
    s1IntInRangesFlagged v (some (packFlaggedTable rs)) = MathRangeUnion.mem rs v.toInt := by
  unfold s1IntInRangesFlagged packFlaggedTable
  have hpos : (encodeFlaggedHeader rs.length).toInt > 0 :=
    encodeFlaggedHeader_signed_pos rs.length hlen
  have hnotle : ¬ ((encodeFlaggedHeader rs.length).toInt ≤ 0) := by omega
  simp only [hnotle, ↓reduceIte]
  rw [headerCount_encodeFlaggedHeader rs.length hlen]
  have htake : (rs.map encodeRange).take rs.length = rs.map encodeRange := by
    rw [List.take_of_length_le]
    simp
  rw [htake]
  exact s1IntInRangesFlaggedImpl_sound v hv rs hrs

/-- **Unified `s1_int_in_ranges` Dispatch Soundness (Flagged Table)**:
    `s1_int_in_ranges` inspects bit 62 (`S1_RANGE_TBL_FLAGGED`) and dispatches to
    `s1_int_in_ranges_flagged_impl` with exact mathematical semantics. -/
theorem s1IntInRangesDispatch_flagged_sound (v : RtVal) (hv : v.WF)
    (rs : MathRangeUnion) (hrs : MathRangeUnion.WF rs) (hlen : rs.length < TWO_POW_62_NAT) :
    s1IntInRangesDispatch v (some (.flagged (packFlaggedTable rs))) = MathRangeUnion.mem rs v.toInt := by
  unfold s1IntInRangesDispatch packFlaggedTable
  have hpos : (encodeFlaggedHeader rs.length).toInt > 0 :=
    encodeFlaggedHeader_signed_pos rs.length hlen
  have hnotle : ¬ ((encodeFlaggedHeader rs.length).toInt ≤ 0) := by omega
  simp only [hnotle, ↓reduceIte, headerIsFlagged_encodeFlaggedHeader]
  rw [headerCount_encodeFlaggedHeader rs.length hlen]
  have htake : (rs.map encodeRange).take rs.length = rs.map encodeRange := by
    rw [List.take_of_length_le]
    simp
  rw [htake]
  exact s1IntInRangesFlaggedImpl_sound v hv rs hrs

/-- Helper: legacy 2-word entry matches closed `MathRange` on any `iv`. -/
theorem legacyEntryMatchesI64_closed (iv : Int) (r : MathRange) (hcl : r.IsClosed) :
    legacyEntryMatchesI64 iv (encodeRangeLegacy r) = r.mem iv := by
  rcases hcl with ⟨⟨lo, hlo⟩, ⟨hi, hhi⟩⟩
  simp [legacyEntryMatchesI64, encodeRangeLegacy, MathRange.mem,
    LoBound.satisfies, HiBound.satisfies, hlo, hhi]

/-- Closed-only `MathRangeUnion` rejects every out-of-`i64` integer. -/
theorem mathRangeUnion_allClosed_false_of_not_fitsI64 (rs : MathRangeUnion)
    (hrs : MathRangeUnion.WF rs) (hcl : MathRangeUnion.AllClosed rs) {z : Int}
    (hnot : ¬ FitsI64 z) :
    MathRangeUnion.mem rs z = false := by
  unfold MathRangeUnion.mem
  induction rs with
  | nil => rfl
  | cons r rest ih =>
      simp only [List.any_cons, Bool.or_eq_false_iff]
      constructor
      · have hrwf := hrs r (List.Mem.head rest)
        have hrcl := hcl r (List.Mem.head rest)
        rcases hrcl with ⟨⟨lo, hlo⟩, ⟨hi, hhi⟩⟩
        have hout := (not_fitsI64_iff_out_of_bounds z).1 hnot
        rcases hout with hlt | hgt
        · rw [mathRange_mem_of_lt_int64_min r hrwf hlt, hlo]; rfl
        · rw [mathRange_mem_of_gt_int64_max r hrwf hgt, hhi]; rfl
      · exact ih (fun x hx => hrs x (List.Mem.tail r hx))
          (fun x hx => hcl x (List.Mem.tail r hx))

/-- **Unified `s1_int_in_ranges` Dispatch Soundness (Legacy Closed-Only Table)**:
    For closed-only range unions (`MathRangeUnion.AllClosed rs`), the legacy 2-word table
    is also exact under the C34 fix (which rejects all out-of-`i64` BigInts). -/
theorem s1IntInRangesDispatch_legacy_closed_sound (v : RtVal) (hv : v.WF)
    (rs : MathRangeUnion) (hrs : MathRangeUnion.WF rs) (hcl : MathRangeUnion.AllClosed rs)
    (hlen : rs.length < TWO_POW_62_NAT) :
    s1IntInRangesDispatch v (some (.legacy (packLegacyTable rs))) = MathRangeUnion.mem rs v.toInt := by
  cases rs with
  | nil =>
      simp [s1IntInRangesDispatch, packLegacyTable, MathRangeUnion.mem]
  | cons r0 rest =>
      unfold s1IntInRangesDispatch packLegacyTable
      have hlen_pos : 0 < (r0 :: rest).length := by simp
      have hlt62 : (r0 :: rest).length < 2 ^ 62 := by unfold TWO_POW_62_NAT at hlen; exact hlen
      have hlt64 : (r0 :: rest).length < 2 ^ 64 := by omega
      have htoNat : (BitVec.ofNat 64 (r0 :: rest).length).toNat = (r0 :: rest).length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
      have htoInt_pos : (BitVec.ofNat 64 (r0 :: rest).length).toInt > 0 := by
        rw [BitVec.toInt_eq_toNat_cond, htoNat]
        have h2mul : 2 * (r0 :: rest).length < 2 ^ 64 := by omega
        simp only [h2mul, ↓reduceIte]
        omega
      have hnotle : ¬ ((BitVec.ofNat 64 (r0 :: rest).length).toInt ≤ 0) := by omega
      simp only [hnotle, ↓reduceIte, legacyHeader_not_flagged (r0 :: rest).length hlen,
        Bool.false_eq_true, htoNat]
      have htake : ((r0 :: rest).map encodeRangeLegacy).take (r0 :: rest).length =
          (r0 :: rest).map encodeRangeLegacy := by
        rw [List.take_of_length_le]; simp
      rw [htake]
      cases v with
      | unboxed iv =>
          simp only [s1IntInRangesLegacyImpl, RtVal.toInt, MathRangeUnion.mem]
          exact list_any_map_eq_of_mem (r0 :: rest) encodeRangeLegacy
            (legacyEntryMatchesI64 iv) (fun r => r.mem iv)
            (fun r hr => legacyEntryMatchesI64_closed iv r (hcl r hr))
      | boxed bi =>
          simp only [RtVal.WF] at hv
          simp only [s1IntInRangesLegacyImpl, RtVal.toInt]
          cases hfit : s1BiFitsI64 bi with
          | some iv =>
              have heqInt : bi.toInt = iv := ((s1BiFitsI64_some_iff bi hv iv).1 hfit).1
              rw [heqInt]
              exact list_any_map_eq_of_mem (r0 :: rest) encodeRangeLegacy
                (legacyEntryMatchesI64 iv) (fun r => r.mem iv)
                (fun r hr => legacyEntryMatchesI64_closed iv r (hcl r hr))
          | none =>
              have hnot : ¬ FitsI64 bi.toInt := (s1BiFitsI64_none_iff bi hv).1 hfit
              exact (mathRangeUnion_allClosed_false_of_not_fitsI64 (r0 :: rest) hrs hcl hnot).symm

/-! ============================================================================
    PART 7: HEADLINE C34 THEOREMS & ALGEBRAIC PRESERVATION PROPERTIES
    ============================================================================ -/

/-- **Headline C34 Theorem 1 (`bigint_ge_2pow63_never_matches_closed_zero_to_i64max`)**:
    EVERY normalized `S1BigInt` with mathematical value `>= 2^63` NEVER matches
    closed `0..=INT64_MAX` under `s1_int_in_ranges_flagged`. -/
theorem bigint_ge_2pow63_never_matches_closed_zero_to_i64max
    (bi : S1BigInt) (hnorm : bi.Normalized) (hge : bi.toInt ≥ TWO_POW_63) :
    s1IntInRangesFlagged (.boxed bi) (some (packFlaggedTable [rangeClosedZeroToMax])) = false := by
  have hrs : MathRangeUnion.WF [rangeClosedZeroToMax] := by
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact rangeClosedZeroToMax_wf
  have hlen : ([rangeClosedZeroToMax] : MathRangeUnion).length < TWO_POW_62_NAT := by decide
  rw [s1IntInRangesFlagged_sound (.boxed bi) hnorm [rangeClosedZeroToMax] hrs hlen]
  simp only [MathRangeUnion.mem, List.any_cons, List.any_nil, Bool.or_false, RtVal.toInt]
  have hgt : bi.toInt > INT64_MAX := (ge_two_pow_63_iff_gt_int64_max bi.toInt).1 hge
  rw [mathRange_mem_of_gt_int64_max rangeClosedZeroToMax rangeClosedZeroToMax_wf hgt]
  rfl

/-- **Headline C34 Theorem 2 (`bigint_ge_2pow63_always_matches_open_zero_up`)**:
    EVERY normalized `S1BigInt` with mathematical value `>= 2^63` ALWAYS matches
    open `0..` under `s1_int_in_ranges_flagged`. -/
theorem bigint_ge_2pow63_always_matches_open_zero_up
    (bi : S1BigInt) (hnorm : bi.Normalized) (hge : bi.toInt ≥ TWO_POW_63) :
    s1IntInRangesFlagged (.boxed bi) (some (packFlaggedTable [rangeOpenZeroUp])) = true := by
  have hrs : MathRangeUnion.WF [rangeOpenZeroUp] := by
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact rangeOpenZeroUp_wf
  have hlen : ([rangeOpenZeroUp] : MathRangeUnion).length < TWO_POW_62_NAT := by decide
  rw [s1IntInRangesFlagged_sound (.boxed bi) hnorm [rangeOpenZeroUp] hrs hlen]
  simp only [MathRangeUnion.mem, List.any_cons, List.any_nil, Bool.or_false, RtVal.toInt]
  have hgt : bi.toInt > INT64_MAX := (ge_two_pow_63_iff_gt_int64_max bi.toInt).1 hge
  rw [mathRange_mem_of_gt_int64_max rangeOpenZeroUp rangeOpenZeroUp_wf hgt]
  rfl

/-- **Headline C34 Theorem 3 (`bigint_lt_i64min_never_matches_closed_i64min_to_zero`)**:
    EVERY normalized `S1BigInt` with mathematical value `< INT64_MIN` NEVER matches
    closed `INT64_MIN..=0` under `s1_int_in_ranges_flagged`. -/
theorem bigint_lt_i64min_never_matches_closed_i64min_to_zero
    (bi : S1BigInt) (hnorm : bi.Normalized) (hlt : bi.toInt < INT64_MIN) :
    s1IntInRangesFlagged (.boxed bi) (some (packFlaggedTable [rangeClosedMinToZero])) = false := by
  have hrs : MathRangeUnion.WF [rangeClosedMinToZero] := by
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact rangeClosedMinToZero_wf
  have hlen : ([rangeClosedMinToZero] : MathRangeUnion).length < TWO_POW_62_NAT := by decide
  rw [s1IntInRangesFlagged_sound (.boxed bi) hnorm [rangeClosedMinToZero] hrs hlen]
  simp only [MathRangeUnion.mem, List.any_cons, List.any_nil, Bool.or_false, RtVal.toInt]
  rw [mathRange_mem_of_lt_int64_min rangeClosedMinToZero rangeClosedMinToZero_wf hlt]
  rfl

/-- **Headline C34 Theorem 4 (`bigint_lt_i64min_always_matches_open_down_to_zero`)**:
    EVERY normalized `S1BigInt` with mathematical value `< INT64_MIN` ALWAYS matches
    open `..=0` under `s1_int_in_ranges_flagged`. -/
theorem bigint_lt_i64min_always_matches_open_down_to_zero
    (bi : S1BigInt) (hnorm : bi.Normalized) (hlt : bi.toInt < INT64_MIN) :
    s1IntInRangesFlagged (.boxed bi) (some (packFlaggedTable [rangeOpenDownToZero])) = true := by
  have hrs : MathRangeUnion.WF [rangeOpenDownToZero] := by
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact rangeOpenDownToZero_wf
  have hlen : ([rangeOpenDownToZero] : MathRangeUnion).length < TWO_POW_62_NAT := by decide
  rw [s1IntInRangesFlagged_sound (.boxed bi) hnorm [rangeOpenDownToZero] hrs hlen]
  simp only [MathRangeUnion.mem, List.any_cons, List.any_nil, Bool.or_false, RtVal.toInt]
  rw [mathRange_mem_of_lt_int64_min rangeOpenDownToZero rangeOpenDownToZero_wf hlt]
  rfl

/-- **Headline C34 Theorem 5 (`any_wf_val_matches_full_open`)**:
    EVERY well-formed runtime value (unboxed `i64` or arbitrary `S1BigInt`) ALWAYS matches
    full open `..`. -/
theorem any_wf_val_matches_full_open (v : RtVal) (hv : v.WF) :
    s1IntInRangesFlagged v (some (packFlaggedTable [rangeFullOpen])) = true := by
  have hrs : MathRangeUnion.WF [rangeFullOpen] := by
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact rangeFullOpen_wf
  have hlen : ([rangeFullOpen] : MathRangeUnion).length < TWO_POW_62_NAT := by decide
  rw [s1IntInRangesFlagged_sound v hv [rangeFullOpen] hrs hlen]
  simp [MathRangeUnion.mem, MathRange.mem, rangeFullOpen, LoBound.satisfies, HiBound.satisfies]

/-- **Headline C34 Theorem 6 (`out_of_i64_never_matches_all_closed_flagged`)**:
    EVERY out-of-`i64` well-formed runtime value NEVER matches any closed-only flagged union. -/
theorem out_of_i64_never_matches_all_closed_flagged (v : RtVal) (hv : v.WF)
    (hnot : ¬ FitsI64 v.toInt) (rs : MathRangeUnion)
    (hrs : MathRangeUnion.WF rs) (hcl : MathRangeUnion.AllClosed rs)
    (hlen : rs.length < TWO_POW_62_NAT) :
    s1IntInRangesFlagged v (some (packFlaggedTable rs)) = false := by
  rw [s1IntInRangesFlagged_sound v hv rs hrs hlen]
  exact mathRangeUnion_allClosed_false_of_not_fitsI64 rs hrs hcl hnot

/-- **Representation Independence (`repr_independence_flagged`)**:
    Whether an integer `z` is represented as unboxed `i64` or boxed `S1BigInt` (e.g.,
    an un-narrowed BigInt holding `0`, `INT64_MAX`, or `INT64_MIN`), `s1IntInRangesFlagged`
    returns the exact same boolean result. -/
theorem repr_independence_flagged (v1 v2 : RtVal) (hv1 : v1.WF) (hv2 : v2.WF)
    (heq : v1.toInt = v2.toInt) (rs : MathRangeUnion) (hrs : MathRangeUnion.WF rs)
    (hlen : rs.length < TWO_POW_62_NAT) :
    s1IntInRangesFlagged v1 (some (packFlaggedTable rs)) =
    s1IntInRangesFlagged v2 (some (packFlaggedTable rs)) := by
  rw [s1IntInRangesFlagged_sound v1 hv1 rs hrs hlen,
      s1IntInRangesFlagged_sound v2 hv2 rs hrs hlen, heq]

/-- **Union Composition Preservation (`flagged_union_append_preserves_or`)**:
    Matching against `rs1 ++ rs2` is exact boolean disjunction of matching `rs1` and `rs2`. -/
theorem flagged_union_append_preserves_or (v : RtVal) (hv : v.WF)
    (rs1 rs2 : MathRangeUnion) (hrs1 : MathRangeUnion.WF rs1) (hrs2 : MathRangeUnion.WF rs2) :
    s1IntInRangesFlaggedImpl v ((rs1 ++ rs2).map encodeRange) =
    (s1IntInRangesFlaggedImpl v (rs1.map encodeRange) ||
     s1IntInRangesFlaggedImpl v (rs2.map encodeRange)) := by
  have hrs12 : MathRangeUnion.WF (rs1 ++ rs2) := by
    intro r hr
    rcases List.mem_append.1 hr with h1 | h2
    · exact hrs1 r h1
    · exact hrs2 r h2
  rw [s1IntInRangesFlaggedImpl_sound v hv (rs1 ++ rs2) hrs12,
      s1IntInRangesFlaggedImpl_sound v hv rs1 hrs1,
      s1IntInRangesFlaggedImpl_sound v hv rs2 hrs2]
  simp [MathRangeUnion.mem, List.any_append]

/-- **Order / Permutation Invariance (`flagged_union_equiv_set`)**:
    Any two well-formed range unions containing the same set of intervals produce
    identical results under `s1IntInRangesFlaggedImpl`. -/
theorem flagged_union_equiv_set (v : RtVal) (hv : v.WF)
    (rs1 rs2 : MathRangeUnion) (hrs1 : MathRangeUnion.WF rs1) (hrs2 : MathRangeUnion.WF rs2)
    (hequiv : ∀ r, r ∈ rs1 ↔ r ∈ rs2) :
    s1IntInRangesFlaggedImpl v (rs1.map encodeRange) =
    s1IntInRangesFlaggedImpl v (rs2.map encodeRange) := by
  rw [s1IntInRangesFlaggedImpl_sound v hv rs1 hrs1,
      s1IntInRangesFlaggedImpl_sound v hv rs2 hrs2]
  unfold MathRangeUnion.mem
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨r, hr, hmem⟩
    exact ⟨r, (hequiv r).1 hr, hmem⟩
  · rintro ⟨r, hr, hmem⟩
    exact ⟨r, (hequiv r).2 hr, hmem⟩

/-- **Adjacent Closed-Range Coalescing Soundness (`coalesce_adjacent_closed_sound`)**:
    If `a ≤ b`, `c ≤ d`, `c ≤ b + 1`, and `a ≤ d + 1` (overlapping or adjacent closed
    intervals), merging `[a..=b, c..=d]` into `[min a c ..= max b d]` preserves exact
    `s1IntInRangesFlaggedImpl` behavior across all unboxed `i64` and arbitrary `S1BigInt` values. -/
theorem coalesce_adjacent_closed_sound (v : RtVal) (hv : v.WF)
    (a b c d : Int)
    (ha : FitsI64 a) (hb : FitsI64 b) (hc : FitsI64 c) (hd : FitsI64 d)
    (hcb : c ≤ b + 1) (had : a ≤ d + 1) :
    let r1 : MathRange := { lo := .closedLo a, hi := .closedHi b }
    let r2 : MathRange := { lo := .closedLo c, hi := .closedHi d }
    let rm : MathRange := { lo := .closedLo (min a c), hi := .closedHi (max b d) }
    s1IntInRangesFlaggedImpl v ([r1, r2].map encodeRange) =
    s1IntInRangesFlaggedImpl v ([rm].map encodeRange) := by
  intro r1 r2 rm
  have hrs12 : MathRangeUnion.WF [r1, r2] := by
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨ha, hb⟩
    · exact ⟨hc, hd⟩
  have hmin : FitsI64 (min a c) := by
    unfold FitsI64 at ha hc ⊢; omega
  have hmax : FitsI64 (max b d) := by
    unfold FitsI64 at hb hd ⊢; omega
  have hrsm : MathRangeUnion.WF [rm] := by
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨hmin, hmax⟩
  rw [s1IntInRangesFlaggedImpl_sound v hv [r1, r2] hrs12,
      s1IntInRangesFlaggedImpl_sound v hv [rm] hrsm]
  simp only [MathRangeUnion.mem, List.any_cons, List.any_nil, Bool.or_false,
    MathRange.mem, r1, r2, rm, LoBound.satisfies, HiBound.satisfies]
  apply Bool.eq_iff_iff.2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- **End-to-End AST Range Lowering + Flagged Runtime Soundness (`ast_ranges_lower_flagged_sound`)**:
    Lowering a list of Zed `AstIntRange`s (with `#upto`, `#below`, and open endpoints)
    to a flagged `.rodata` table and evaluating `s1IntInRangesFlagged` matches the exact
    surface AST semantics for every well-formed runtime integer `v`. -/
theorem ast_ranges_lower_flagged_sound (v : RtVal) (hv : v.WF)
    (ars : List AstIntRange)
    (hwf : MathRangeUnion.WF (ars.map lowerAstRange))
    (hlen : ars.length < TWO_POW_62_NAT) :
    s1IntInRangesFlagged v (some (packFlaggedTable (ars.map lowerAstRange))) =
    ars.any (fun ar => ar.mem v.toInt) := by
  have hlen' : (ars.map lowerAstRange).length < TWO_POW_62_NAT := by
    simpa using hlen
  rw [s1IntInRangesFlagged_sound v hv (ars.map lowerAstRange) hwf hlen']
  unfold MathRangeUnion.mem
  exact list_any_map_eq_of_mem ars lowerAstRange (fun r => r.mem v.toInt)
    (fun ar => ar.mem v.toInt) (fun ar _ => lowerAstRange_mem ar v.toInt)

/-! ============================================================================
    PART 8: CONCRETE BIG-INTEGER WITNESSES & POSITIVE BOUNDARY THEOREMS
    ============================================================================ -/

/-- Canonical `S1BigInt` for `0`. -/
def biZero : S1BigInt := mkBigInt 0 []

/-- Canonical `S1BigInt` for `INT64_MAX = 2^63 - 1 = 0x7FFF_FFFF_FFFF_FFFF`. -/
def biInt64Max : S1BigInt := mkBigInt 1 [4294967295, 2147483647]

/-- Canonical `S1BigInt` for `INT64_MIN = -2^63 = -0x8000_0000_0000_0000`. -/
def biInt64Min : S1BigInt := mkBigInt (-1) [0, 2147483648]

/-- Canonical `S1BigInt` for `2^63 = 0x8000_0000_0000_0000` (first positive BigInt above `INT64_MAX`). -/
def biTwoPow63 : S1BigInt := mkBigInt 1 [0, 2147483648]

/-- Canonical `S1BigInt` for `2^64` (3 limbs: `[0, 0, 1]`). -/
def biTwoPow64 : S1BigInt := mkBigInt 1 [0, 0, 1]

/-- Canonical `S1BigInt` for `2^96 + 7` (4 limbs: `[7, 0, 0, 1]`). -/
def biTwoPow96Plus7 : S1BigInt := mkBigInt 1 [7, 0, 0, 1]

/-- Canonical `S1BigInt` for `-2^63 - 1 = -0x8000_0000_0000_0001` (first negative BigInt below `INT64_MIN`). -/
def biNegBelowMin : S1BigInt := mkBigInt (-1) [1, 2147483648]

/-- Canonical `S1BigInt` for `-2^64` (3 limbs: `[0, 0, 1]`, sign `-1`). -/
def biNegTwoPow64 : S1BigInt := mkBigInt (-1) [0, 0, 1]

theorem biZero_norm : biZero.Normalized := by
  simp [S1BigInt.Normalized, biZero, mkBigInt, LimbsInRange, TopLimbPos]

theorem biInt64Max_norm : biInt64Max.Normalized := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [biInt64Max, mkBigInt, LimbsInRange, TopLimbPos, LIMB_BASE]

theorem biInt64Min_norm : biInt64Min.Normalized := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [biInt64Min, mkBigInt, LimbsInRange, TopLimbPos, LIMB_BASE]

theorem biTwoPow63_norm : biTwoPow63.Normalized := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [biTwoPow63, mkBigInt, LimbsInRange, TopLimbPos, LIMB_BASE]

theorem biTwoPow64_norm : biTwoPow64.Normalized := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [biTwoPow64, mkBigInt, LimbsInRange, TopLimbPos, LIMB_BASE]

theorem biTwoPow96Plus7_norm : biTwoPow96Plus7.Normalized := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [biTwoPow96Plus7, mkBigInt, LimbsInRange, TopLimbPos, LIMB_BASE]

theorem biNegBelowMin_norm : biNegBelowMin.Normalized := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [biNegBelowMin, mkBigInt, LimbsInRange, TopLimbPos, LIMB_BASE]

theorem biNegTwoPow64_norm : biNegTwoPow64.Normalized := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [biNegTwoPow64, mkBigInt, LimbsInRange, TopLimbPos, LIMB_BASE]

theorem bi_witness_values :
    biZero.toInt = 0 ∧
    biInt64Max.toInt = INT64_MAX ∧
    biInt64Min.toInt = INT64_MIN ∧
    biTwoPow63.toInt = TWO_POW_63 ∧
    biNegBelowMin.toInt = INT64_MIN - 1 ∧
    s1BiFitsI64 biInt64Max = some INT64_MAX ∧
    s1BiFitsI64 biInt64Min = some INT64_MIN ∧
    s1BiFitsI64 biTwoPow63 = none ∧
    s1BiFitsI64 biNegBelowMin = none := by
  decide

/-- **Positive Control 1 (`pos_c34_closed_hi_boundaries`)**:
    Closed `0..=INT64_MAX` (`C34ClosedHi`) accepts `0` and `INT64_MAX`, and rejects
    `-1`, `2^63`, `2^64`, and `2^96 + 7`. -/
theorem pos_c34_closed_hi_boundaries :
    let tbl := some (packFlaggedTable [rangeClosedZeroToMax])
    s1IntInRangesFlagged (.unboxed 0) tbl = true ∧
    s1IntInRangesFlagged (.unboxed INT64_MAX) tbl = true ∧
    s1IntInRangesFlagged (.boxed biInt64Max) tbl = true ∧
    s1IntInRangesFlagged (.unboxed (-1)) tbl = false ∧
    s1IntInRangesFlagged (.boxed biTwoPow63) tbl = false ∧
    s1IntInRangesFlagged (.boxed biTwoPow64) tbl = false ∧
    s1IntInRangesFlagged (.boxed biTwoPow96Plus7) tbl = false := by
  decide

/-- **Positive Control 2 (`pos_c34_open_hi_boundaries`)**:
    Open `0..` accepts `0`, `INT64_MAX`, `2^63`, `2^64`, and `2^96 + 7`, and rejects
    `-1`, `INT64_MIN`, `-2^63 - 1`, and `-2^64`. -/
theorem pos_c34_open_hi_boundaries :
    let tbl := some (packFlaggedTable [rangeOpenZeroUp])
    s1IntInRangesFlagged (.unboxed 0) tbl = true ∧
    s1IntInRangesFlagged (.unboxed INT64_MAX) tbl = true ∧
    s1IntInRangesFlagged (.boxed biTwoPow63) tbl = true ∧
    s1IntInRangesFlagged (.boxed biTwoPow64) tbl = true ∧
    s1IntInRangesFlagged (.boxed biTwoPow96Plus7) tbl = true ∧
    s1IntInRangesFlagged (.unboxed (-1)) tbl = false ∧
    s1IntInRangesFlagged (.unboxed INT64_MIN) tbl = false ∧
    s1IntInRangesFlagged (.boxed biNegBelowMin) tbl = false ∧
    s1IntInRangesFlagged (.boxed biNegTwoPow64) tbl = false := by
  decide

/-- **Positive Control 3 (`pos_c34_closed_lo_boundaries`)**:
    Closed `INT64_MIN..=0` (`C34ClosedLo`) accepts `INT64_MIN` and `0`, and rejects
    `1`, `-2^63 - 1`, `-2^64`, and `2^63`. -/
theorem pos_c34_closed_lo_boundaries :
    let tbl := some (packFlaggedTable [rangeClosedMinToZero])
    s1IntInRangesFlagged (.unboxed INT64_MIN) tbl = true ∧
    s1IntInRangesFlagged (.boxed biInt64Min) tbl = true ∧
    s1IntInRangesFlagged (.unboxed 0) tbl = true ∧
    s1IntInRangesFlagged (.unboxed 1) tbl = false ∧
    s1IntInRangesFlagged (.boxed biNegBelowMin) tbl = false ∧
    s1IntInRangesFlagged (.boxed biNegTwoPow64) tbl = false ∧
    s1IntInRangesFlagged (.boxed biTwoPow63) tbl = false := by
  decide

/-- **Positive Control 4 (`pos_c34_open_lo_boundaries`)**:
    Open `..=0` accepts `0`, `INT64_MIN`, `-2^63 - 1`, and `-2^64`, and rejects
    `1`, `INT64_MAX`, `2^63`, and `2^64`. -/
theorem pos_c34_open_lo_boundaries :
    let tbl := some (packFlaggedTable [rangeOpenDownToZero])
    s1IntInRangesFlagged (.unboxed 0) tbl = true ∧
    s1IntInRangesFlagged (.unboxed INT64_MIN) tbl = true ∧
    s1IntInRangesFlagged (.boxed biNegBelowMin) tbl = true ∧
    s1IntInRangesFlagged (.boxed biNegTwoPow64) tbl = true ∧
    s1IntInRangesFlagged (.unboxed 1) tbl = false ∧
    s1IntInRangesFlagged (.unboxed INT64_MAX) tbl = false ∧
    s1IntInRangesFlagged (.boxed biTwoPow63) tbl = false ∧
    s1IntInRangesFlagged (.boxed biTwoPow64) tbl = false := by
  decide

/-- **Positive Control 5 (`pos_c34_mixed_union_open_closed`)**:
    Mixed union `[..=-100, 0..=10, 1000..]` handles arbitrary negative BigInts,
    interior gaps, closed middle ranges, and arbitrary positive BigInts simultaneously. -/
theorem pos_c34_mixed_union_open_closed :
    let rs : MathRangeUnion :=
      [ { lo := .openLo, hi := .closedHi (-100) }
      , { lo := .closedLo 0, hi := .closedHi 10 }
      , { lo := .closedLo 1000, hi := .openHi } ]
    let tbl := some (.flagged (packFlaggedTable rs))
    s1IntInRangesDispatch (.boxed biNegTwoPow64) tbl = true ∧
    s1IntInRangesDispatch (.boxed biNegBelowMin) tbl = true ∧
    s1IntInRangesDispatch (.unboxed (-100)) tbl = true ∧
    s1IntInRangesDispatch (.unboxed (-99)) tbl = false ∧
    s1IntInRangesDispatch (.unboxed 0) tbl = true ∧
    s1IntInRangesDispatch (.unboxed 10) tbl = true ∧
    s1IntInRangesDispatch (.unboxed 11) tbl = false ∧
    s1IntInRangesDispatch (.unboxed 999) tbl = false ∧
    s1IntInRangesDispatch (.unboxed 1000) tbl = true ∧
    s1IntInRangesDispatch (.boxed biTwoPow63) tbl = true ∧
    s1IntInRangesDispatch (.boxed biTwoPow96Plus7) tbl = true := by
  decide

/-- **Positive Control 6 (`pos_c34_boxed_vs_unboxed_equivalence`)**:
    Boxed `S1BigInt` values that fit in `i64` (`0`, `INT64_MAX`, `INT64_MIN`) evaluate
    identically to their unboxed `i64` counterparts on closed and open tables. -/
theorem pos_c34_boxed_vs_unboxed_equivalence :
    let tblClosedHi := some (packFlaggedTable [rangeClosedZeroToMax])
    let tblClosedLo := some (packFlaggedTable [rangeClosedMinToZero])
    s1IntInRangesFlagged (.boxed biZero) tblClosedHi =
      s1IntInRangesFlagged (.unboxed 0) tblClosedHi ∧
    s1IntInRangesFlagged (.boxed biInt64Max) tblClosedHi =
      s1IntInRangesFlagged (.unboxed INT64_MAX) tblClosedHi ∧
    s1IntInRangesFlagged (.boxed biInt64Min) tblClosedLo =
      s1IntInRangesFlagged (.unboxed INT64_MIN) tblClosedLo := by
  decide

/-- **Positive Control 7 (`pos_c34_ast_below_and_open_dispatch`)**:
    AST range `[0..<10, 100..]` lowers `#below` to `0..=9` and open upper bound to `100..`,
    rejecting `10` and `99` while accepting `9`, `100`, and `2^63`. -/
theorem pos_c34_ast_below_and_open_dispatch :
    let ars : List AstIntRange :=
      [ { low := some 0, high := some 10, kind := .below }
      , { low := some 100, high := none, kind := .upto } ]
    let tbl := some (packFlaggedTable (ars.map lowerAstRange))
    s1IntInRangesFlagged (.unboxed 9) tbl = true ∧
    s1IntInRangesFlagged (.unboxed 10) tbl = false ∧
    s1IntInRangesFlagged (.unboxed 99) tbl = false ∧
    s1IntInRangesFlagged (.unboxed 100) tbl = true ∧
    s1IntInRangesFlagged (.boxed biTwoPow63) tbl = true := by
  decide

/-! ============================================================================
    PART 9: ADVERSARIAL NEGATIVE-CONTROL THEOREMS (PRE-C34 BUGS & IMPOSSIBILITY)
    ============================================================================ -/

/-- Pre-C34 Buggy Model A (`buggySentinelInRanges`):
    Infers open-lo from `lo == INT64_MIN` and open-hi from `hi == INT64_MAX` on a 2-word
    unflagged table. This conflates closed `0..=INT64_MAX` with open `0..`! -/
def buggySentinelInRanges (v : RtVal) (entries : List LegacyEntry) : Bool :=
  match v with
  | .boxed bi =>
      match s1BiFitsI64 bi with
      | some iv => entries.any (legacyEntryMatchesI64 iv)
      | none =>
          let neg := decide (bi.sign < 0)
          entries.any (fun e =>
            (neg && decide (e.lo = INT64_MIN)) || (!neg && decide (e.hi = INT64_MAX)))
  | .unboxed iv =>
      entries.any (legacyEntryMatchesI64 iv)

/-- Buggy Flag-Swap Model (`buggySwappedFlagsImpl`):
    Checks `S1_RANGE_OPEN_HI` on negative overflow and `S1_RANGE_OPEN_LO` on positive overflow. -/
def buggySwappedFlagsImpl (v : RtVal) (entries : List FlaggedEntry) : Bool :=
  if entries.isEmpty then false
  else
    match v with
    | .boxed bi =>
        match s1BiFitsI64 bi with
        | some iv => entries.any (flaggedEntryMatchesI64 iv)
        | none =>
            let neg := decide (bi.sign < 0)
            entries.any (fun e =>
              (neg && hasOpenHi e.flags) || (!neg && hasOpenLo e.flags))
    | .unboxed iv => entries.any (flaggedEntryMatchesI64 iv)

/-- **Negative Control 1 (`neg_c34_sentinel_inference_false_positive_hi`)**:
    Pre-C34 sentinel inference FALSELY accepts `2^63` in closed `0..=INT64_MAX`, whereas
    `s1IntInRangesFlagged` accurately returns `false`. -/
theorem neg_c34_sentinel_inference_false_positive_hi :
    buggySentinelInRanges (.boxed biTwoPow63) [encodeRangeLegacy rangeClosedZeroToMax] = true ∧
    rangeClosedZeroToMax.mem biTwoPow63.toInt = false ∧
    s1IntInRangesFlagged (.boxed biTwoPow63) (some (packFlaggedTable [rangeClosedZeroToMax])) = false := by
  decide

/-- **Negative Control 2 (`neg_c34_sentinel_inference_false_positive_lo`)**:
    Pre-C34 sentinel inference FALSELY accepts `-2^63 - 1` in closed `INT64_MIN..=0`, whereas
    `s1IntInRangesFlagged` accurately returns `false`. -/
theorem neg_c34_sentinel_inference_false_positive_lo :
    buggySentinelInRanges (.boxed biNegBelowMin) [encodeRangeLegacy rangeClosedMinToZero] = true ∧
    rangeClosedMinToZero.mem biNegBelowMin.toInt = false ∧
    s1IntInRangesFlagged (.boxed biNegBelowMin) (some (packFlaggedTable [rangeClosedMinToZero])) = false := by
  decide

/-- **Negative Control 3 (`neg_c34_unflagged_reject_false_negative_hi`)**:
    Unflagged legacy reject-all-BigInt table FALSELY rejects `2^63` for open `0..`, whereas
    `s1IntInRangesFlagged` accurately returns `true`. -/
theorem neg_c34_unflagged_reject_false_negative_hi :
    s1IntInRangesLegacyImpl (.boxed biTwoPow63) [encodeRangeLegacy rangeOpenZeroUp] = false ∧
    rangeOpenZeroUp.mem biTwoPow63.toInt = true ∧
    s1IntInRangesFlagged (.boxed biTwoPow63) (some (packFlaggedTable [rangeOpenZeroUp])) = true := by
  decide

/-- **Negative Control 4 (`neg_c34_unflagged_reject_false_negative_lo`)**:
    Unflagged legacy reject-all-BigInt table FALSELY rejects `-2^63 - 1` for open `..=0`,
    whereas `s1IntInRangesFlagged` accurately returns `true`. -/
theorem neg_c34_unflagged_reject_false_negative_lo :
    s1IntInRangesLegacyImpl (.boxed biNegBelowMin) [encodeRangeLegacy rangeOpenDownToZero] = false ∧
    rangeOpenDownToZero.mem biNegBelowMin.toInt = true ∧
    s1IntInRangesFlagged (.boxed biNegBelowMin) (some (packFlaggedTable [rangeOpenDownToZero])) = true := by
  decide

/-- **Negative Control 5 (`neg_c34_unflagged_two_word_impossibility`)**:
    Information-theoretic impossibility theorem: NO evaluator `eval : RtVal → List LegacyEntry → Bool`
    that receives only the 2-word legacy encoding (`encodeRangeLegacy`) can be simultaneously
    sound for both closed `0..=INT64_MAX` and open `0..`!
    Proof: `encodeRangeLegacy rangeClosedZeroToMax = encodeRangeLegacy rangeOpenZeroUp = { lo := 0, hi := INT64_MAX }`,
    yet at `biTwoPow63` the mathematical answers are `false` and `true` respectively. -/
theorem neg_c34_unflagged_two_word_impossibility :
    ¬ ∃ (eval : RtVal → List LegacyEntry → Bool),
        (∀ v : RtVal, v.WF →
          eval v [encodeRangeLegacy rangeClosedZeroToMax] = rangeClosedZeroToMax.mem v.toInt) ∧
        (∀ v : RtVal, v.WF →
          eval v [encodeRangeLegacy rangeOpenZeroUp] = rangeOpenZeroUp.mem v.toInt) := by
  rintro ⟨eval, hclosed, hopen⟩
  have hsame : encodeRangeLegacy rangeClosedZeroToMax = encodeRangeLegacy rangeOpenZeroUp := rfl
  have h1 := hclosed (.boxed biTwoPow63) biTwoPow63_norm
  have h2 := hopen (.boxed biTwoPow63) biTwoPow63_norm
  simp only [RtVal.toInt] at h1 h2
  rw [hsame] at h1
  have hm1 : rangeClosedZeroToMax.mem biTwoPow63.toInt = false := by decide
  have hm2 : rangeOpenZeroUp.mem biTwoPow63.toInt = true := by decide
  rw [h1] at h2
  rw [hm1, hm2] at h2
  cases h2

/-- **Negative Control 6 (`neg_c34_swapped_flags_fails`)**:
    Swapping `S1_RANGE_OPEN_LO` and `S1_RANGE_OPEN_HI` on the overflow branch causes `2^63`
    to fail open `0..` and `-2^63 - 1` to falsely match open `0..`. -/
theorem neg_c34_swapped_flags_fails :
    buggySwappedFlagsImpl (.boxed biTwoPow63) [encodeRange rangeOpenZeroUp] = false ∧
    buggySwappedFlagsImpl (.boxed biNegBelowMin) [encodeRange rangeOpenZeroUp] = true ∧
    s1IntInRangesFlaggedImpl (.boxed biTwoPow63) [encodeRange rangeOpenZeroUp] = true ∧
    s1IntInRangesFlaggedImpl (.boxed biNegBelowMin) [encodeRange rangeOpenZeroUp] = false := by
  decide

/-- **Negative Control 7 (`neg_c34_null_empty_negative_hdr_reject`)**:
    Null table pointer (`none`), empty flagged table (`n = 0`), and negative signed header
    word (`t[0] = -1`) reject every value (including `0` and `2^63`). -/
theorem neg_c34_null_empty_negative_hdr_reject :
    let emptyTbl := some (packFlaggedTable [])
    let negHdrTbl : Option FlaggedTable :=
      some { hdr := BitVec.ofInt 64 (-1), entries := [encodeRange rangeFullOpen] }
    s1IntInRangesFlagged (.unboxed 0) none = false ∧
    s1IntInRangesFlagged (.boxed biTwoPow63) none = false ∧
    s1IntInRangesFlagged (.unboxed 0) emptyTbl = false ∧
    s1IntInRangesFlagged (.boxed biTwoPow63) emptyTbl = false ∧
    s1IntInRangesFlagged (.unboxed 0) negHdrTbl = false ∧
    s1IntInRangesFlagged (.boxed biTwoPow63) negHdrTbl = false := by
  decide

/-- **Negative Control 8 (`neg_c34_non_i64_endpoint_breaks_overflow_fastpath`)**:
    Demonstrates why `MathRange.WF` (`FitsI64` on finite endpoints) is essential:
    for the non-`i64` open interval `[2^64 ..]` (whose finite lower bound `2^64` does NOT fit
    in `i64`), `2^63` is mathematically OUTSIDE `[2^64 ..]`, yet the overflow fast-path
    (`!neg && openHi`) returns `true`. -/
theorem neg_c34_non_i64_endpoint_breaks_overflow_fastpath :
    let badRange : MathRange := { lo := .closedLo (biTwoPow64.toInt), hi := .openHi }
    ¬ badRange.WF ∧
    badRange.mem biTwoPow63.toInt = false ∧
    s1IntInRangesFlaggedImpl (.boxed biTwoPow63) [encodeRange badRange] = true := by
  refine ⟨?_, by decide, by decide⟩
  intro ⟨hlo, _⟩
  have hle : biTwoPow64.toInt ≤ INT64_MAX := hlo.2
  have hgt : biTwoPow64.toInt > INT64_MAX := by decide
  omega

/-! ============================================================================
    PART 10: MASTER C34 SOUNDNESS THEOREM
    ============================================================================ -/

/-- **Master C34 Flagged Range Matching Soundness Theorem (`master_c34_flagged_range_match_soundness`)**:
    Unifies all core C34 formal guarantees into a single zero-trust statement:
    1. `s1BiFitsI64` is exact for all normalized `S1BigInt`s.
    2. `encodeRange` / `decodeEntry` round-trip losslessly.
    3. `s1IntInRangesFlagged` and `s1IntInRangesDispatch` (flagged) match mathematical
       `MathRangeUnion.mem` for every well-formed `RtVal` and `MathRangeUnion` (`len < 2^62`).
    4. Every normalized `S1BigInt` `>= 2^63` NEVER matches closed `0..=INT64_MAX` and
       ALWAYS matches open `0..`.
    5. Every normalized `S1BigInt` `< INT64_MIN` NEVER matches closed `INT64_MIN..=0` and
       ALWAYS matches open `..=0`.
    6. Representation independence between unboxed `i64` and boxed `S1BigInt`.
    7. Impossibility of any 2-word unflagged evaluator distinguishing `0..=INT64_MAX` from `0..`. -/
theorem master_c34_flagged_range_match_soundness :
    (∀ (bi : S1BigInt), bi.Normalized → ∀ iv,
      s1BiFitsI64 bi = some iv ↔ bi.toInt = iv ∧ FitsI64 bi.toInt) ∧
    (∀ (r : MathRange), decodeEntry (encodeRange r) = r) ∧
    (∀ (v : RtVal), v.WF → ∀ (rs : MathRangeUnion), MathRangeUnion.WF rs → rs.length < TWO_POW_62_NAT →
      s1IntInRangesFlagged v (some (packFlaggedTable rs)) = MathRangeUnion.mem rs v.toInt ∧
      s1IntInRangesDispatch v (some (.flagged (packFlaggedTable rs))) = MathRangeUnion.mem rs v.toInt) ∧
    (∀ (bi : S1BigInt), bi.Normalized → bi.toInt ≥ TWO_POW_63 →
      s1IntInRangesFlagged (.boxed bi) (some (packFlaggedTable [rangeClosedZeroToMax])) = false ∧
      s1IntInRangesFlagged (.boxed bi) (some (packFlaggedTable [rangeOpenZeroUp])) = true) ∧
    (∀ (bi : S1BigInt), bi.Normalized → bi.toInt < INT64_MIN →
      s1IntInRangesFlagged (.boxed bi) (some (packFlaggedTable [rangeClosedMinToZero])) = false ∧
      s1IntInRangesFlagged (.boxed bi) (some (packFlaggedTable [rangeOpenDownToZero])) = true) ∧
    (∀ (v1 v2 : RtVal), v1.WF → v2.WF → v1.toInt = v2.toInt →
      ∀ (rs : MathRangeUnion), MathRangeUnion.WF rs → rs.length < TWO_POW_62_NAT →
      s1IntInRangesFlagged v1 (some (packFlaggedTable rs)) =
      s1IntInRangesFlagged v2 (some (packFlaggedTable rs))) ∧
    (¬ ∃ (eval : RtVal → List LegacyEntry → Bool),
        (∀ v : RtVal, v.WF →
          eval v [encodeRangeLegacy rangeClosedZeroToMax] = rangeClosedZeroToMax.mem v.toInt) ∧
        (∀ v : RtVal, v.WF →
          eval v [encodeRangeLegacy rangeOpenZeroUp] = rangeOpenZeroUp.mem v.toInt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro bi hnorm iv
    exact s1BiFitsI64_some_iff bi hnorm iv
  · intro r
    exact decodeEntry_encodeRange r
  · intro v hv rs hrs hlen
    exact ⟨s1IntInRangesFlagged_sound v hv rs hrs hlen,
           s1IntInRangesDispatch_flagged_sound v hv rs hrs hlen⟩
  · intro bi hnorm hge
    exact ⟨bigint_ge_2pow63_never_matches_closed_zero_to_i64max bi hnorm hge,
           bigint_ge_2pow63_always_matches_open_zero_up bi hnorm hge⟩
  · intro bi hnorm hlt
    exact ⟨bigint_lt_i64min_never_matches_closed_i64min_to_zero bi hnorm hlt,
           bigint_lt_i64min_always_matches_open_down_to_zero bi hnorm hlt⟩
  · intro v1 v2 hv1 hv2 heq rs hrs hlen
    exact repr_independence_flagged v1 v2 hv1 hv2 heq rs hrs hlen
  · exact neg_c34_unflagged_two_word_impossibility

/-! ============================================================================
    FOUNDATION VERIFICATION ON ALL MASTER & CONTROL THEOREMS
    ============================================================================ -/

#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.s1BiFitsI64_some_iff
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.s1BiFitsI64_none_iff
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.s1BiFitsI64_none_neg_iff
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.s1BiFitsI64_none_pos_iff
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.decodeEntry_encodeRange
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.headerIsFlagged_encodeFlaggedHeader
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.headerCount_encodeFlaggedHeader
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.encodeFlaggedHeader_signed_pos
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.s1IntInRangesFlaggedImpl_sound
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.s1IntInRangesFlagged_sound
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.s1IntInRangesDispatch_flagged_sound
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.s1IntInRangesDispatch_legacy_closed_sound
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.bigint_ge_2pow63_never_matches_closed_zero_to_i64max
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.bigint_ge_2pow63_always_matches_open_zero_up
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.bigint_lt_i64min_never_matches_closed_i64min_to_zero
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.bigint_lt_i64min_always_matches_open_down_to_zero
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.any_wf_val_matches_full_open
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.out_of_i64_never_matches_all_closed_flagged
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.repr_independence_flagged
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.flagged_union_append_preserves_or
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.flagged_union_equiv_set
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.coalesce_adjacent_closed_sound
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.ast_ranges_lower_flagged_sound
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.pos_c34_closed_hi_boundaries
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.pos_c34_open_hi_boundaries
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.pos_c34_closed_lo_boundaries
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.pos_c34_open_lo_boundaries
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.pos_c34_mixed_union_open_closed
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.pos_c34_boxed_vs_unboxed_equivalence
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.pos_c34_ast_below_and_open_dispatch
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.neg_c34_sentinel_inference_false_positive_hi
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.neg_c34_sentinel_inference_false_positive_lo
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.neg_c34_unflagged_reject_false_negative_hi
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.neg_c34_unflagged_reject_false_negative_lo
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.neg_c34_unflagged_two_word_impossibility
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.neg_c34_swapped_flags_fails
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.neg_c34_null_empty_negative_hdr_reject
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.neg_c34_non_i64_endpoint_breaks_overflow_fastpath
#print axioms ZedVerify.Stage1C34FlaggedRangeMatchSound.master_c34_flagged_range_match_soundness

end ZedVerify.Stage1C34FlaggedRangeMatchSound
