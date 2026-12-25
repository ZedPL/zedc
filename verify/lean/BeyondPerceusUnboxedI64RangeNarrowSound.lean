/-
  Beyond-Perceus Unboxed i64 Static Interval Narrowing — Formal Zero-Trust Lean 4.36 Soundness Proofs
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BeyondPerceusUnboxedI64RangeNarrowSound.lean

  Standalone, zero-external-import formalization of static integer interval narrowing
  (`[lo..=hi]` within signed 64-bit bounds without overflow):
  proving that arithmetic operations (`add`, `sub`, `mul`, `neg`) and comparisons over
  statically proven 64-bit intervals produce bit-identical `BitVec 64` results with raw
  machine instructions, with zero `s1_int_*_slow` BigInt checks/calls and zero BigInt
  reference-count dups or drops (`s1_int_dup` / `s1_int_drop`).

  Verify standalone with:
    lean --trust=0 -DwarningAsError=true verify/lean/BeyondPerceusUnboxedI64RangeNarrowSound.lean
-/

namespace ZedVerify.BeyondPerceusUnboxedI64RangeNarrowSound

/-! ============================================================================
    Section 1: Signed 64-Bit Machine Word (`BitVec 64`) & Two's-Complement Exactness
    ============================================================================ -/

/-- Raw 64-bit two's-complement machine register word. -/
abbrev Word64 := BitVec 64

/-- Signed 64-bit minimum: `-2^63`. -/
def I64_MIN : Int := -9223372036854775808

/-- Signed 64-bit maximum: `2^63 - 1`. -/
def I64_MAX : Int := 9223372036854775807

/-- Signed 64-bit representability predicate (`-2^63 ≤ x ≤ 2^63 - 1`). -/
def inI64 (x : Int) : Prop :=
  I64_MIN ≤ x ∧ x ≤ I64_MAX

/-- Decidable Boolean check for signed 64-bit representability. -/
def inI64b (x : Int) : Bool :=
  decide (I64_MIN ≤ x) && decide (x ≤ I64_MAX)

/-- Encode a mathematical integer as a 64-bit two's-complement machine word. -/
def ofInt64 (x : Int) : Word64 :=
  BitVec.ofInt 64 x

/-- Decode a 64-bit two's-complement machine word as a signed mathematical integer. -/
def toInt64 (w : Word64) : Int :=
  w.toInt

/-- Theorem 1: `inI64b` accurately reflects `inI64`. -/
theorem inI64b_iff (x : Int) : inI64b x = true ↔ inI64 x := by
  simp [inI64b, inI64]

private theorem bmod_2p64_eq_self (x : Int) (hx : inI64 x) :
    x.bmod (2 ^ 64) = x := by
  unfold inI64 I64_MIN I64_MAX at hx
  change x.bmod 18446744073709551616 = x
  unfold Int.bmod
  dsimp only
  omega

/-- Theorem 2: Exact roundtrip `toInt64 (ofInt64 x) = x` for every signed 64-bit integer. -/
theorem toInt64_ofInt64 (x : Int) (hx : inI64 x) :
    toInt64 (ofInt64 x) = x := by
  unfold toInt64 ofInt64
  rw [BitVec.toInt_ofInt]
  exact bmod_2p64_eq_self x hx

/-- Theorem 3: Every `Word64` decodes into `[I64_MIN..=I64_MAX]`. -/
theorem toInt64_inI64 (w : Word64) : inI64 (toInt64 w) := by
  unfold inI64 toInt64 I64_MIN I64_MAX
  have h1 : -(2 ^ (64 - 1) : Int) ≤ w.toInt := BitVec.le_toInt w
  have h2 : w.toInt < (2 ^ (64 - 1) : Int) := BitVec.toInt_lt
  omega

/-- Theorem 4: Decoding then re-encoding any `Word64` is the exact identity. -/
theorem ofInt64_toInt64 (w : Word64) : ofInt64 (toInt64 w) = w := by
  apply BitVec.eq_of_toInt_eq
  exact toInt64_ofInt64 (toInt64 w) (toInt64_inI64 w)

/-- Theorem 5: `ofInt64` is injective on the signed 64-bit domain. -/
theorem ofInt64_inj {x y : Int} (hx : inI64 x) (hy : inI64 y)
    (h : ofInt64 x = ofInt64 y) : x = y := by
  have h1 := congrArg toInt64 h
  rw [toInt64_ofInt64 x hx, toInt64_ofInt64 y hy] at h1
  exact h1

/-- Theorem 6: Raw machine 64-bit addition is bit-identical to mathematical addition when no overflow occurs. -/
theorem bitvec_add_exact {x y : Int} (_hx : inI64 x) (_hy : inI64 y) (hxy : inI64 (x + y)) :
    ofInt64 x + ofInt64 y = ofInt64 (x + y) ∧
    toInt64 (ofInt64 x + ofInt64 y) = x + y := by
  have hbit : ofInt64 x + ofInt64 y = ofInt64 (x + y) := by
    unfold ofInt64
    exact (BitVec.ofInt_add x y).symm
  refine ⟨hbit, ?_⟩
  rw [hbit]
  exact toInt64_ofInt64 (x + y) hxy

/-- Theorem 7: Raw machine 64-bit subtraction is bit-identical to mathematical subtraction when no overflow occurs. -/
theorem bitvec_sub_exact {x y : Int} (hx : inI64 x) (hy : inI64 y) (hxy : inI64 (x - y)) :
    ofInt64 x - ofInt64 y = ofInt64 (x - y) ∧
    toInt64 (ofInt64 x - ofInt64 y) = x - y := by
  have hbit : ofInt64 x - ofInt64 y = ofInt64 (x - y) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sub]
    have hx' : (ofInt64 x).toInt = x := toInt64_ofInt64 x hx
    have hy' : (ofInt64 y).toInt = y := toInt64_ofInt64 y hy
    rw [hx', hy', bmod_2p64_eq_self (x - y) hxy]
    exact (toInt64_ofInt64 (x - y) hxy).symm
  refine ⟨hbit, ?_⟩
  rw [hbit]
  exact toInt64_ofInt64 (x - y) hxy

/-- Theorem 8: Raw machine 64-bit multiplication is bit-identical to mathematical multiplication when no overflow occurs. -/
theorem bitvec_mul_exact {x y : Int} (_hx : inI64 x) (_hy : inI64 y) (hxy : inI64 (x * y)) :
    ofInt64 x * ofInt64 y = ofInt64 (x * y) ∧
    toInt64 (ofInt64 x * ofInt64 y) = x * y := by
  have hbit : ofInt64 x * ofInt64 y = ofInt64 (x * y) := by
    unfold ofInt64
    exact (BitVec.ofInt_mul x y).symm
  refine ⟨hbit, ?_⟩
  rw [hbit]
  exact toInt64_ofInt64 (x * y) hxy

/-- Theorem 9: Raw machine 64-bit negation is bit-identical to mathematical negation when no overflow occurs. -/
theorem bitvec_neg_exact {x : Int} (_hx : inI64 x) (hnx : inI64 (-x)) :
    -ofInt64 x = ofInt64 (-x) ∧
    toInt64 (-ofInt64 x) = -x := by
  have hbit : -ofInt64 x = ofInt64 (-x) := by
    unfold ofInt64
    exact (BitVec.ofInt_neg (w := 64) (n := x)).symm
  refine ⟨hbit, ?_⟩
  rw [hbit]
  exact toInt64_ofInt64 (-x) hnx

/-- Theorem 10: Raw machine signed comparisons (`slt`, `sle`, `==`) match mathematical integer comparisons on `inI64`. -/
theorem bitvec_cmp_exact {x y : Int} (hx : inI64 x) (hy : inI64 y) :
    (ofInt64 x).slt (ofInt64 y) = decide (x < y) ∧
    (ofInt64 x).sle (ofInt64 y) = decide (x ≤ y) ∧
    (ofInt64 x == ofInt64 y) = decide (x = y) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.slt_eq_decide]
    change decide (toInt64 (ofInt64 x) < toInt64 (ofInt64 y)) = decide (x < y)
    rw [toInt64_ofInt64 x hx, toInt64_ofInt64 y hy]
  · rw [BitVec.sle_eq_decide]
    change decide (toInt64 (ofInt64 x) ≤ toInt64 (ofInt64 y)) = decide (x ≤ y)
    rw [toInt64_ofInt64 x hx, toInt64_ofInt64 y hy]
  · cases h : (ofInt64 x == ofInt64 y)
    · simp only [beq_eq_false_iff_ne] at h
      have hne : x ≠ y := by
        intro heq; subst heq; exact h rfl
      simp [hne]
    · simp only [beq_iff_eq] at h
      have heq : x = y := ofInt64_inj hx hy h
      simp [heq]

/-! ============================================================================
    Section 2: Static Signed 64-Bit Interval Lattice & Transfer Functions
    ============================================================================ -/

/-- Closed integer interval `[lo..=hi]`. -/
structure Interval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- An interval is valid iff it is non-empty and contained within `[I64_MIN..=I64_MAX]`. -/
def Interval.Valid (iv : Interval) : Prop :=
  I64_MIN ≤ iv.lo ∧ iv.lo ≤ iv.hi ∧ iv.hi ≤ I64_MAX

/-- Concretization: mathematical integer `x` lies in `[iv.lo..=iv.hi]`. -/
def Interval.mem (x : Int) (iv : Interval) : Prop :=
  iv.lo ≤ x ∧ x ≤ iv.hi

/-- Smart constructor enforcing non-emptiness and signed 64-bit bounds. -/
def mkInterval? (lo hi : Int) : Option Interval :=
  if decide (I64_MIN ≤ lo) && decide (lo ≤ hi) && decide (hi ≤ I64_MAX) then
    some ⟨lo, hi⟩
  else
    none

/-- Full signed 64-bit interval `[I64_MIN..=I64_MAX]`. -/
def Interval.top : Interval := ⟨I64_MIN, I64_MAX⟩

/-- Singleton interval constructor for a constant `n`, returning `none` if `n` overflows `i64`. -/
def Interval.const? (n : Int) : Option Interval :=
  mkInterval? n n

/-- Least upper bound (join) of two intervals. -/
def Interval.join (a b : Interval) : Interval :=
  ⟨min a.lo b.lo, max a.hi b.hi⟩

/-- Greatest lower bound (meet) of two intervals, returning `none` if disjoint. -/
def Interval.meet? (a b : Interval) : Option Interval :=
  mkInterval? (max a.lo b.lo) (min a.hi b.hi)

/-- Minimum of four integers. -/
def min4 (a b c d : Int) : Int :=
  min (min a b) (min c d)

/-- Maximum of four integers. -/
def max4 (a b c d : Int) : Int :=
  max (max a b) (max c d)

/-- Overflow-checked interval addition transfer function. -/
def ivAdd (a b : Interval) : Option Interval :=
  mkInterval? (a.lo + b.lo) (a.hi + b.hi)

/-- Overflow-checked interval subtraction transfer function. -/
def ivSub (a b : Interval) : Option Interval :=
  mkInterval? (a.lo - b.hi) (a.hi - b.lo)

/-- Overflow-checked interval multiplication transfer function using exact 4-corner extrema. -/
def ivMul (a b : Interval) : Option Interval :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  mkInterval? (min4 p1 p2 p3 p4) (max4 p1 p2 p3 p4)

/-- Overflow-checked interval negation transfer function. -/
def ivNeg (a : Interval) : Option Interval :=
  mkInterval? (-a.hi) (-a.lo)

/-- Theorem 11: `mkInterval?` returns only valid signed 64-bit intervals. -/
theorem mkInterval?_valid {lo hi : Int} {iv : Interval}
    (h : mkInterval? lo hi = some iv) :
    iv = ⟨lo, hi⟩ ∧ iv.Valid := by
  unfold mkInterval? at h
  split at h
  · rename_i hcond
    injection h with heq
    subst heq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact ⟨rfl, hcond.1.1, hcond.1.2, hcond.2⟩
  · cases h

/-- Theorem 12: Every integer in a valid `Interval` is representable in signed 64-bit (`inI64`). -/
theorem Interval.mem_inI64 {iv : Interval} {x : Int}
    (hv : iv.Valid) (hm : iv.mem x) : inI64 x := by
  unfold Interval.Valid at hv
  unfold Interval.mem at hm
  unfold inI64
  omega

/-- Theorem 13: Interval join preserves validity and soundly over-approximates both operands. -/
theorem Interval.join_sound {a b : Interval}
    (ha : a.Valid) (hb : b.Valid) :
    (a.join b).Valid ∧
    (∀ x, a.mem x → (a.join b).mem x) ∧
    (∀ x, b.mem x → (a.join b).mem x) := by
  unfold Interval.Valid Interval.join Interval.mem at *
  dsimp only at *
  refine ⟨by omega, fun x hx => by omega, fun x hx => by omega⟩

/-- Theorem 14: Interval meet preserves validity and contains every integer in both operands. -/
theorem Interval.meet?_sound {a b c : Interval}
    (h : a.meet? b = some c) :
    c.Valid ∧ (∀ x, a.mem x → b.mem x → c.mem x) := by
  obtain ⟨rfl, hv⟩ := mkInterval?_valid h
  refine ⟨hv, ?_⟩
  intro x hax hbx
  unfold Interval.mem at *
  dsimp only
  omega

/-- Theorem 15: Soundness and bit-identity of interval addition (`ivAdd`). -/
theorem ivAdd_sound {a b c : Interval} {x y : Int}
    (ha : a.Valid) (hb : b.Valid)
    (hadd : ivAdd a b = some c)
    (hx : a.mem x) (hy : b.mem y) :
    c.Valid ∧ c.mem (x + y) ∧ inI64 (x + y) ∧
    ofInt64 x + ofInt64 y = ofInt64 (x + y) := by
  obtain ⟨rfl, hc⟩ := mkInterval?_valid hadd
  have hmem : (⟨a.lo + b.lo, a.hi + b.hi⟩ : Interval).mem (x + y) := by
    unfold Interval.mem at *
    dsimp only
    omega
  have hinX : inI64 x := Interval.mem_inI64 ha hx
  have hinY : inI64 y := Interval.mem_inI64 hb hy
  have hinXY : inI64 (x + y) := Interval.mem_inI64 hc hmem
  exact ⟨hc, hmem, hinXY, (bitvec_add_exact hinX hinY hinXY).1⟩

/-- Theorem 16: Soundness and bit-identity of interval subtraction (`ivSub`). -/
theorem ivSub_sound {a b c : Interval} {x y : Int}
    (ha : a.Valid) (hb : b.Valid)
    (hsub : ivSub a b = some c)
    (hx : a.mem x) (hy : b.mem y) :
    c.Valid ∧ c.mem (x - y) ∧ inI64 (x - y) ∧
    ofInt64 x - ofInt64 y = ofInt64 (x - y) := by
  obtain ⟨rfl, hc⟩ := mkInterval?_valid hsub
  have hmem : (⟨a.lo - b.hi, a.hi - b.lo⟩ : Interval).mem (x - y) := by
    unfold Interval.mem at *
    dsimp only
    omega
  have hinX : inI64 x := Interval.mem_inI64 ha hx
  have hinY : inI64 y := Interval.mem_inI64 hb hy
  have hinXY : inI64 (x - y) := Interval.mem_inI64 hc hmem
  exact ⟨hc, hmem, hinXY, (bitvec_sub_exact hinX hinY hinXY).1⟩

private theorem mul_le_mul_of_nonneg_left {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by
  have h1 : 0 ≤ c * (b - a) := Int.mul_nonneg hc (by omega)
  have h2 : c * (b - a) = c * b - c * a := Int.mul_sub c b a
  omega

private theorem mul_le_mul_of_nonpos_left {a b c : Int} (h : a ≤ b) (hc : c ≤ 0) :
    c * b ≤ c * a := by
  have h1 : 0 ≤ (-c) * (b - a) := Int.mul_nonneg (by omega) (by omega)
  have h2 : (-c) * (b - a) = c * a - c * b := by
    rw [Int.mul_sub, Int.neg_mul, Int.neg_mul]
    omega
  omega

private theorem mul_le_mul_of_nonneg_right {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  rw [Int.mul_comm a c, Int.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

private theorem mul_le_mul_of_nonpos_right {a b c : Int} (h : a ≤ b) (hc : c ≤ 0) :
    b * c ≤ a * c := by
  rw [Int.mul_comm b c, Int.mul_comm a c]
  exact mul_le_mul_of_nonpos_left h hc

private theorem mul_bounds_4corners {l1 h1 l2 h2 x y : Int}
    (hx1 : l1 ≤ x) (hx2 : x ≤ h1) (hy1 : l2 ≤ y) (hy2 : y ≤ h2) :
    min4 (l1 * l2) (l1 * h2) (h1 * l2) (h1 * h2) ≤ x * y ∧
    x * y ≤ max4 (l1 * l2) (l1 * h2) (h1 * l2) (h1 * h2) := by
  have hstep1 : min (x * l2) (x * h2) ≤ x * y ∧ x * y ≤ max (x * l2) (x * h2) := by
    by_cases hx0 : 0 ≤ x
    · have a := mul_le_mul_of_nonneg_left hy1 hx0
      have b := mul_le_mul_of_nonneg_left hy2 hx0
      omega
    · have hxneg : x ≤ 0 := by omega
      have a := mul_le_mul_of_nonpos_left hy1 hxneg
      have b := mul_le_mul_of_nonpos_left hy2 hxneg
      omega
  have hstep2_l2 : min (l1 * l2) (h1 * l2) ≤ x * l2 ∧ x * l2 ≤ max (l1 * l2) (h1 * l2) := by
    by_cases hl2 : 0 ≤ l2
    · have a := mul_le_mul_of_nonneg_right hx1 hl2
      have b := mul_le_mul_of_nonneg_right hx2 hl2
      omega
    · have hl2n : l2 ≤ 0 := by omega
      have a := mul_le_mul_of_nonpos_right hx1 hl2n
      have b := mul_le_mul_of_nonpos_right hx2 hl2n
      omega
  have hstep2_h2 : min (l1 * h2) (h1 * h2) ≤ x * h2 ∧ x * h2 ≤ max (l1 * h2) (h1 * h2) := by
    by_cases hh2 : 0 ≤ h2
    · have a := mul_le_mul_of_nonneg_right hx1 hh2
      have b := mul_le_mul_of_nonneg_right hx2 hh2
      omega
    · have hh2n : h2 ≤ 0 := by omega
      have a := mul_le_mul_of_nonpos_right hx1 hh2n
      have b := mul_le_mul_of_nonpos_right hx2 hh2n
      omega
  unfold min4 max4
  omega

/-- Theorem 17: Soundness and bit-identity of interval multiplication (`ivMul`) over all sign combinations. -/
theorem ivMul_sound {a b c : Interval} {x y : Int}
    (ha : a.Valid) (hb : b.Valid)
    (hmul : ivMul a b = some c)
    (hx : a.mem x) (hy : b.mem y) :
    c.Valid ∧ c.mem (x * y) ∧ inI64 (x * y) ∧
    ofInt64 x * ofInt64 y = ofInt64 (x * y) := by
  unfold ivMul at hmul
  obtain ⟨rfl, hc⟩ := mkInterval?_valid hmul
  have hmem : (⟨min4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi),
                max4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi)⟩ : Interval).mem (x * y) :=
    mul_bounds_4corners hx.1 hx.2 hy.1 hy.2
  have hinX : inI64 x := Interval.mem_inI64 ha hx
  have hinY : inI64 y := Interval.mem_inI64 hb hy
  have hinXY : inI64 (x * y) := Interval.mem_inI64 hc hmem
  exact ⟨hc, hmem, hinXY, (bitvec_mul_exact hinX hinY hinXY).1⟩

/-- Theorem 18: Soundness and bit-identity of interval negation (`ivNeg`). -/
theorem ivNeg_sound {a c : Interval} {x : Int}
    (ha : a.Valid)
    (hneg : ivNeg a = some c)
    (hx : a.mem x) :
    c.Valid ∧ c.mem (-x) ∧ inI64 (-x) ∧
    -ofInt64 x = ofInt64 (-x) := by
  obtain ⟨rfl, hc⟩ := mkInterval?_valid hneg
  have hmem : (⟨-a.hi, -a.lo⟩ : Interval).mem (-x) := by
    unfold Interval.mem at *
    dsimp only
    omega
  have hinX : inI64 x := Interval.mem_inI64 ha hx
  have hinNX : inI64 (-x) := Interval.mem_inI64 hc hmem
  exact ⟨hc, hmem, hinNX, (bitvec_neg_exact hinX hinNX).1⟩

/-! ============================================================================
    Section 3: Control-Flow Branch Guard & Loop Induction-Variable Narrowing
    ============================================================================ -/

/-- Comparison operators supported in branch narrowing guards. -/
inductive CmpOp where
  | lt
  | le
  | gt
  | ge
  | eq
  deriving DecidableEq, Repr

/-- Mathematical evaluation of a comparison against a constant `k`. -/
def evalCmpInt (op : CmpOp) (x k : Int) : Bool :=
  match op with
  | .lt => decide (x < k)
  | .le => decide (x ≤ k)
  | .gt => decide (x > k)
  | .ge => decide (x ≥ k)
  | .eq => decide (x = k)

/-- Raw machine 64-bit evaluation of a comparison against a constant `Word64`. -/
def evalCmpWord (op : CmpOp) (w wk : Word64) : Bool :=
  match op with
  | .lt => w.slt wk
  | .le => w.sle wk
  | .gt => wk.slt w
  | .ge => wk.sle w
  | .eq => w == wk

/-- Narrow an interval under the assumption `x < k`. -/
def narrowLt (iv : Interval) (k : Int) : Option Interval :=
  mkInterval? iv.lo (min iv.hi (k - 1))

/-- Narrow an interval under the assumption `x ≤ k`. -/
def narrowLe (iv : Interval) (k : Int) : Option Interval :=
  mkInterval? iv.lo (min iv.hi k)

/-- Narrow an interval under the assumption `x > k`. -/
def narrowGt (iv : Interval) (k : Int) : Option Interval :=
  mkInterval? (max iv.lo (k + 1)) iv.hi

/-- Narrow an interval under the assumption `x ≥ k`. -/
def narrowGe (iv : Interval) (k : Int) : Option Interval :=
  mkInterval? (max iv.lo k) iv.hi

/-- Narrow an interval under the assumption `x = k`. -/
def narrowEq (iv : Interval) (k : Int) : Option Interval :=
  if decide (iv.lo ≤ k) && decide (k ≤ iv.hi) then mkInterval? k k else none

/-- Narrow an interval for the `then` branch of `x op k`. -/
def narrowCmpTrue (iv : Interval) (op : CmpOp) (k : Int) : Option Interval :=
  match op with
  | .lt => narrowLt iv k
  | .le => narrowLe iv k
  | .gt => narrowGt iv k
  | .ge => narrowGe iv k
  | .eq => narrowEq iv k

/-- Narrow an interval for the `else` branch of `x op k`. -/
def narrowCmpFalse (iv : Interval) (op : CmpOp) (k : Int) : Option Interval :=
  match op with
  | .lt => narrowGe iv k
  | .le => narrowGt iv k
  | .gt => narrowLe iv k
  | .ge => narrowLt iv k
  | .eq => some iv

/-- Theorem 19: Raw machine signed comparison `evalCmpWord` is bit-identical to `evalCmpInt` on `inI64`. -/
theorem evalCmpWord_exact (op : CmpOp) {x k : Int} (hx : inI64 x) (hk : inI64 k) :
    evalCmpWord op (ofInt64 x) (ofInt64 k) = evalCmpInt op x k := by
  have h1 := bitvec_cmp_exact hx hk
  have h2 := bitvec_cmp_exact hk hx
  cases op with
  | lt => exact h1.1
  | le => exact h1.2.1
  | gt => exact h2.1
  | ge => exact h2.2.1
  | eq => exact h1.2.2

private theorem narrowCmpTrue_valid {iv iv' : Interval} {op : CmpOp} {k : Int}
    (hn : narrowCmpTrue iv op k = some iv') : iv'.Valid := by
  cases op with
  | lt => exact (mkInterval?_valid hn).2
  | le => exact (mkInterval?_valid hn).2
  | gt => exact (mkInterval?_valid hn).2
  | ge => exact (mkInterval?_valid hn).2
  | eq =>
    dsimp only [narrowCmpTrue, narrowEq] at hn
    split at hn
    · exact (mkInterval?_valid hn).2
    · cases hn

private theorem narrowCmpFalse_valid {iv iv' : Interval} {op : CmpOp} {k : Int}
    (hv : iv.Valid) (hn : narrowCmpFalse iv op k = some iv') : iv'.Valid := by
  cases op with
  | lt => exact (mkInterval?_valid hn).2
  | le => exact (mkInterval?_valid hn).2
  | gt => exact (mkInterval?_valid hn).2
  | ge => exact (mkInterval?_valid hn).2
  | eq =>
    dsimp only [narrowCmpFalse] at hn
    injection hn with heq
    subst heq
    exact hv

/-- Theorem 20: Branch narrowing for the `then` branch (`evalCmpInt op x k = true`) is valid and sound. -/
theorem narrowCmpTrue_sound {iv iv' : Interval} {op : CmpOp} {x k : Int}
    (_hv : iv.Valid) (hmem : iv.mem x)
    (hcmp : evalCmpInt op x k = true)
    (hn : narrowCmpTrue iv op k = some iv') :
    iv'.Valid ∧ iv'.mem x := by
  cases op with
  | lt =>
    dsimp only [narrowCmpTrue, narrowLt] at hn
    obtain ⟨rfl, hv'⟩ := mkInterval?_valid hn
    dsimp only [evalCmpInt] at hcmp
    simp only [decide_eq_true_eq] at hcmp
    unfold Interval.mem at *
    dsimp only
    exact ⟨hv', hmem.1, by omega⟩
  | le =>
    dsimp only [narrowCmpTrue, narrowLe] at hn
    obtain ⟨rfl, hv'⟩ := mkInterval?_valid hn
    dsimp only [evalCmpInt] at hcmp
    simp only [decide_eq_true_eq] at hcmp
    unfold Interval.mem at *
    dsimp only
    exact ⟨hv', hmem.1, by omega⟩
  | gt =>
    dsimp only [narrowCmpTrue, narrowGt] at hn
    obtain ⟨rfl, hv'⟩ := mkInterval?_valid hn
    dsimp only [evalCmpInt] at hcmp
    simp only [decide_eq_true_eq] at hcmp
    unfold Interval.mem at *
    dsimp only
    exact ⟨hv', by omega, hmem.2⟩
  | ge =>
    dsimp only [narrowCmpTrue, narrowGe] at hn
    obtain ⟨rfl, hv'⟩ := mkInterval?_valid hn
    dsimp only [evalCmpInt] at hcmp
    simp only [decide_eq_true_eq] at hcmp
    unfold Interval.mem at *
    dsimp only
    exact ⟨hv', by omega, hmem.2⟩
  | eq =>
    dsimp only [narrowCmpTrue, narrowEq] at hn
    split at hn
    · obtain ⟨rfl, hv'⟩ := mkInterval?_valid hn
      dsimp only [evalCmpInt] at hcmp
      simp only [decide_eq_true_eq] at hcmp
      unfold Interval.mem
      dsimp only
      exact ⟨hv', by omega, by omega⟩
    · cases hn

/-- Theorem 21: Branch narrowing for the `else` branch (`evalCmpInt op x k = false`) is valid and sound. -/
theorem narrowCmpFalse_sound {iv iv' : Interval} {op : CmpOp} {x k : Int}
    (hv : iv.Valid) (hmem : iv.mem x)
    (hcmp : evalCmpInt op x k = false)
    (hn : narrowCmpFalse iv op k = some iv') :
    iv'.Valid ∧ iv'.mem x := by
  cases op with
  | lt =>
    dsimp only [narrowCmpFalse, narrowGe] at hn
    obtain ⟨rfl, hv'⟩ := mkInterval?_valid hn
    dsimp only [evalCmpInt] at hcmp
    simp only [decide_eq_false_iff_not] at hcmp
    unfold Interval.mem at *
    dsimp only
    exact ⟨hv', by omega, hmem.2⟩
  | le =>
    dsimp only [narrowCmpFalse, narrowGt] at hn
    obtain ⟨rfl, hv'⟩ := mkInterval?_valid hn
    dsimp only [evalCmpInt] at hcmp
    simp only [decide_eq_false_iff_not] at hcmp
    unfold Interval.mem at *
    dsimp only
    exact ⟨hv', by omega, hmem.2⟩
  | gt =>
    dsimp only [narrowCmpFalse, narrowLe] at hn
    obtain ⟨rfl, hv'⟩ := mkInterval?_valid hn
    dsimp only [evalCmpInt] at hcmp
    simp only [decide_eq_false_iff_not] at hcmp
    unfold Interval.mem at *
    dsimp only
    exact ⟨hv', hmem.1, by omega⟩
  | ge =>
    dsimp only [narrowCmpFalse, narrowLt] at hn
    obtain ⟨rfl, hv'⟩ := mkInterval?_valid hn
    dsimp only [evalCmpInt] at hcmp
    simp only [decide_eq_false_iff_not] at hcmp
    unfold Interval.mem at *
    dsimp only
    exact ⟨hv', hmem.1, by omega⟩
  | eq =>
    dsimp only [narrowCmpFalse] at hn
    injection hn with heq
    subst heq
    exact ⟨hv, hmem⟩

private theorem mkInterval?_eq_none_elim {lo hi : Int}
    (h : mkInterval? lo hi = none)
    (h1 : I64_MIN ≤ lo) (h2 : lo ≤ hi) (h3 : hi ≤ I64_MAX) : False := by
  unfold mkInterval? at h
  have hc : (decide (I64_MIN ≤ lo) && decide (lo ≤ hi) && decide (hi ≤ I64_MAX)) = true := by
    simp [h1, h2, h3]
  rw [hc] at h
  cases h

/-- Theorem 22: When `narrowCmpTrue` returns `none` on a valid interval, the `then` branch is unreachable (dead). -/
theorem narrowCmpTrue_none_unreachable {iv : Interval} {op : CmpOp} {x k : Int}
    (hv : iv.Valid) (hmem : iv.mem x)
    (hcmp : evalCmpInt op x k = true)
    (hn : narrowCmpTrue iv op k = none) : False := by
  unfold Interval.Valid at hv
  unfold Interval.mem at hmem
  cases op with
  | lt =>
    dsimp only [narrowCmpTrue, narrowLt] at hn
    dsimp only [evalCmpInt] at hcmp
    simp only [decide_eq_true_eq] at hcmp
    exact mkInterval?_eq_none_elim hn hv.1 (by omega) (by omega)
  | le =>
    dsimp only [narrowCmpTrue, narrowLe] at hn
    dsimp only [evalCmpInt] at hcmp
    simp only [decide_eq_true_eq] at hcmp
    exact mkInterval?_eq_none_elim hn hv.1 (by omega) (by omega)
  | gt =>
    dsimp only [narrowCmpTrue, narrowGt] at hn
    dsimp only [evalCmpInt] at hcmp
    simp only [decide_eq_true_eq] at hcmp
    exact mkInterval?_eq_none_elim hn (by omega) (by omega) hv.2.2
  | ge =>
    dsimp only [narrowCmpTrue, narrowGe] at hn
    dsimp only [evalCmpInt] at hcmp
    simp only [decide_eq_true_eq] at hcmp
    exact mkInterval?_eq_none_elim hn (by omega) (by omega) hv.2.2
  | eq =>
    dsimp only [narrowCmpTrue, narrowEq] at hn
    dsimp only [evalCmpInt] at hcmp
    simp only [decide_eq_true_eq] at hcmp
    have hcond : (decide (iv.lo ≤ k) && decide (k ≤ iv.hi)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    rw [hcond] at hn
    simp only [↓reduceIte] at hn
    exact mkInterval?_eq_none_elim hn (by omega) (by omega) (by omega)

/-- Theorem 23: When `narrowCmpFalse` returns `none` on a valid interval, the `else` branch is unreachable (dead). -/
theorem narrowCmpFalse_none_unreachable {iv : Interval} {op : CmpOp} {x k : Int}
    (hv : iv.Valid) (hmem : iv.mem x)
    (hcmp : evalCmpInt op x k = false)
    (hn : narrowCmpFalse iv op k = none) : False := by
  unfold Interval.Valid at hv
  unfold Interval.mem at hmem
  cases op with
  | lt =>
    dsimp only [narrowCmpFalse, narrowGe] at hn
    dsimp only [evalCmpInt] at hcmp
    simp only [decide_eq_false_iff_not] at hcmp
    exact mkInterval?_eq_none_elim hn (by omega) (by omega) hv.2.2
  | le =>
    dsimp only [narrowCmpFalse, narrowGt] at hn
    dsimp only [evalCmpInt] at hcmp
    simp only [decide_eq_false_iff_not] at hcmp
    exact mkInterval?_eq_none_elim hn (by omega) (by omega) hv.2.2
  | gt =>
    dsimp only [narrowCmpFalse, narrowLe] at hn
    dsimp only [evalCmpInt] at hcmp
    simp only [decide_eq_false_iff_not] at hcmp
    exact mkInterval?_eq_none_elim hn hv.1 (by omega) (by omega)
  | ge =>
    dsimp only [narrowCmpFalse, narrowLt] at hn
    dsimp only [evalCmpInt] at hcmp
    simp only [decide_eq_false_iff_not] at hcmp
    exact mkInterval?_eq_none_elim hn hv.1 (by omega) (by omega)
  | eq =>
    dsimp only [narrowCmpFalse] at hn
    cases hn

/-- Theorem 24 (Loop Induction-Variable Narrowing):
    For any bounded loop `for i in [lo..hi)` where `[lo..=hi-1]` is a valid `i64` interval
    and `k < hi - lo` is within `i64`, every step `k` has induction variable `lo + k` strictly
    inside `[lo..=hi-1]` and representable in `Word64` without overflow. -/
theorem forRange_indvar_narrow_sound {lo hi : Int} {iv : Interval}
    (hmk : mkInterval? lo (hi - 1) = some iv)
    (k : Nat) (hk : (k : Int) < hi - lo) (hkI64 : inI64 (k : Int)) :
    iv.Valid ∧ iv.mem (lo + (k : Int)) ∧ inI64 (lo + (k : Int)) ∧
    ofInt64 lo + ofInt64 (k : Int) = ofInt64 (lo + (k : Int)) := by
  obtain ⟨rfl, hv⟩ := mkInterval?_valid hmk
  have hmem : (⟨lo, hi - 1⟩ : Interval).mem (lo + (k : Int)) := by
    unfold Interval.mem
    dsimp only
    omega
  have hinLo : inI64 lo := Interval.mem_inI64 hv ⟨by dsimp only; omega, hv.2.1⟩
  have hinRes : inI64 (lo + (k : Int)) := Interval.mem_inI64 hv hmem
  exact ⟨hv, hmem, hinRes, (bitvec_add_exact hinLo hkI64 hinRes).1⟩

/-! ============================================================================
    Section 4: Abstract Syntax, Dual Operational Semantics & Static Verifier
    ============================================================================ -/

abbrev Var := Nat
abbrev Addr := Nat

inductive UnOp where
  | neg
  deriving DecidableEq, Repr

inductive BinOp where
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

inductive Expr where
  | lit (n : Int)
  | var (v : Var)
  | unop (op : UnOp) (e : Expr)
  | binop (op : BinOp) (e1 e2 : Expr)
  deriving DecidableEq, Repr

structure Cond where
  v  : Var
  op : CmpOp
  k  : Int
  deriving DecidableEq, Repr

inductive Stmt where
  | skip
  | assign (v : Var) (e : Expr)
  | seq (s1 s2 : Stmt)
  | ite (c : Cond) (t f : Stmt)
  | forRange (iv : Var) (lo hi : Int) (body : Stmt)
  | drop (v : Var)
  | emit (e : Expr)
  deriving DecidableEq, Repr

/-! ### Association List Helpers -/

def alistGet {α : Type} (l : List (Var × α)) (v : Var) : Option α :=
  match l with
  | [] => none
  | (k, val) :: rest => if k == v then some val else alistGet rest v

def alistSet {α : Type} (l : List (Var × α)) (v : Var) (val : α) : List (Var × α) :=
  (v, val) :: l.filter (fun p => p.1 != v)

def alistDel {α : Type} (l : List (Var × α)) (v : Var) : List (Var × α) :=
  l.filter (fun p => p.1 != v)

theorem alistGet_set_eq {α : Type} (l : List (Var × α)) (v : Var) (val : α) :
    alistGet (alistSet l v val) v = some val := by
  simp [alistSet, alistGet]

theorem alistGet_filter_ne {α : Type} (l : List (Var × α)) (v u : Var) (hne : u ≠ v) :
    alistGet (l.filter (fun p => p.1 != v)) u = alistGet l u := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, a⟩
    by_cases hkv : k = v
    · subst hkv
      simp only [List.filter, bne_self_eq_false, alistGet]
      have hku : (k == u) = false := by
        simp [beq_eq_false_iff_ne, Ne.symm hne]
      rw [hku]
      exact ih
    · have hkvb : (k != v) = true := by simp [bne_iff_ne, hkv]
      simp only [List.filter, hkvb, alistGet]
      by_cases hku : k = u
      · subst hku; simp
      · have hkub : (k == u) = false := by simp [beq_eq_false_iff_ne, hku]
        rw [hkub]
        exact ih

theorem alistGet_set_ne {α : Type} (l : List (Var × α)) (v u : Var) (val : α) (hne : u ≠ v) :
    alistGet (alistSet l v val) u = alistGet l u := by
  have hvu : (v == u) = false := by simp [beq_eq_false_iff_ne, Ne.symm hne]
  simp only [alistSet, alistGet, hvu, Bool.false_eq_true, ↓reduceIte]
  exact alistGet_filter_ne l v u hne

theorem alistGet_del_eq {α : Type} (l : List (Var × α)) (v : Var) :
    alistGet (alistDel l v) v = none := by
  unfold alistDel
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, a⟩
    by_cases hkv : k = v
    · subst hkv
      simp [List.filter, ih]
    · have hkvb : (k != v) = true := by simp [bne_iff_ne, hkv]
      have hkvf : (k == v) = false := by simp [beq_eq_false_iff_ne, hkv]
      simp [List.filter, hkvb, alistGet, hkvf, ih]

theorem alistGet_del_ne {α : Type} (l : List (Var × α)) (v u : Var) (hne : u ≠ v) :
    alistGet (alistDel l v) u = alistGet l u :=
  alistGet_filter_ne l v u hne

/-! ### Reference BigInt + Perceus RC Operational Semantics -/

/-- Heap-allocated arbitrary-precision BigInt cell with Perceus reference count. -/
structure BigCell where
  val : Int
  rc  : Nat
  deriving DecidableEq, Repr

/-- Explicit ghost-state heap slot distinguishing unallocated, live, and freed BigInt cells. -/
inductive BigSlot where
  | unalloc
  | alive (c : BigCell)
  | freed
  deriving DecidableEq, Repr

/-- Monotonic BigInt heap. -/
structure BigHeap where
  slots     : Addr → BigSlot
  nextAddr  : Addr
  liveCount : Nat

def emptyBigHeap : BigHeap :=
  { slots := fun _ => .unalloc, nextAddr := 0, liveCount := 0 }

def slotUpdate (f : Addr → BigSlot) (a : Addr) (s : BigSlot) : Addr → BigSlot :=
  fun x => if x == a then s else f x

/-- Tagged runtime integer value in the reference BigInt+Perceus semantics. -/
inductive RefVal where
  | small (w : Word64)
  | big (addr : Addr)
  deriving DecidableEq, Repr

/-- Reference runtime state tracking BigInt heap, `s1_int_*_slow` checks/calls, and RC operations. -/
structure RefState where
  env        : List (Var × RefVal)
  heap       : BigHeap
  trace      : List Int
  slowChecks : Nat
  slowCalls  : Nat
  rcDups     : Nat
  rcDrops    : Nat
  heapAllocs : Nat

def initRefState : RefState :=
  { env := [], heap := emptyBigHeap, trace := [],
    slowChecks := 0, slowCalls := 0, rcDups := 0, rcDrops := 0, heapAllocs := 0 }

/-- Exact arbitrary-precision mathematical integer denotation of a `RefVal`. -/
def refValToInt (h : BigHeap) (rv : RefVal) : Option Int :=
  match rv with
  | .small w => some (toInt64 w)
  | .big a =>
    match h.slots a with
    | .alive c => some c.val
    | _ => none

/-- Allocate a fresh BigInt heap cell (`s1_int_*_slow` promotion path). -/
def allocBig (st : RefState) (x : Int) : RefVal × RefState :=
  let a := st.heap.nextAddr
  let h' : BigHeap :=
    { slots := slotUpdate st.heap.slots a (.alive ⟨x, 1⟩)
      nextAddr := a + 1
      liveCount := st.heap.liveCount + 1 }
  (.big a,
   { st with
     heap := h'
     slowCalls := st.slowCalls + 1
     heapAllocs := st.heapAllocs + 1 })

/-- Box an integer into `.small` if it fits in `i64`, otherwise promote via `s1_int_*_slow`. -/
def boxIntRef (st : RefState) (x : Int) : RefVal × RefState :=
  let st1 := { st with slowChecks := st.slowChecks + 1 }
  if inI64b x then
    (.small (ofInt64 x), st1)
  else
    allocBig st1 x

/-- Reference `s1_int_drop`: decrements BigInt RC and frees at `rc = 1`; no-op on `.small`. -/
def dropRefVal (st : RefState) (rv : RefVal) : Option RefState :=
  match rv with
  | .small _ => some st
  | .big a =>
    match st.heap.slots a with
    | .alive c =>
      if c.rc ≤ 1 then
        let h' : BigHeap :=
          { slots := slotUpdate st.heap.slots a .freed
            nextAddr := st.heap.nextAddr
            liveCount := st.heap.liveCount - 1 }
        some { st with heap := h', rcDrops := st.rcDrops + 1 }
      else
        let h' : BigHeap :=
          { slots := slotUpdate st.heap.slots a (.alive ⟨c.val, c.rc - 1⟩)
            nextAddr := st.heap.nextAddr
            liveCount := st.heap.liveCount }
        some { st with heap := h', rcDrops := st.rcDrops + 1 }
    | _ => none

/-- Reference `s1_int_dup`: increments BigInt RC on `.big`; no-op on `.small`. -/
def dupRefVal (st : RefState) (rv : RefVal) : Option RefState :=
  match rv with
  | .small _ => some st
  | .big a =>
    match st.heap.slots a with
    | .alive c =>
      let h' : BigHeap :=
        { slots := slotUpdate st.heap.slots a (.alive ⟨c.val, c.rc + 1⟩)
          nextAddr := st.heap.nextAddr
          liveCount := st.heap.liveCount }
      some { st with heap := h', rcDups := st.rcDups + 1 }
    | _ => none

def evalUnOpInt (op : UnOp) (x : Int) : Int :=
  match op with
  | .neg => -x

def evalBinOpInt (op : BinOp) (x y : Int) : Int :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y

/-- Reference BigInt + Perceus expression evaluator. -/
def evalExprRef (st : RefState) : Expr → Option (RefVal × RefState)
  | .lit n => some (boxIntRef st n)
  | .var v =>
    match alistGet st.env v with
    | some rv =>
      match dupRefVal st rv with
      | some st' => some (rv, st')
      | none => none
    | none => none
  | .unop op e =>
    match evalExprRef st e with
    | none => none
    | some (rv, st1) =>
      match refValToInt st1.heap rv with
      | none => none
      | some x =>
        match dropRefVal st1 rv with
        | none => none
        | some st2 => some (boxIntRef st2 (evalUnOpInt op x))
  | .binop op e1 e2 =>
    match evalExprRef st e1 with
    | none => none
    | some (rv1, st1) =>
      match evalExprRef st1 e2 with
      | none => none
      | some (rv2, st2) =>
        match refValToInt st2.heap rv1, refValToInt st2.heap rv2 with
        | some x, some y =>
          match dropRefVal st2 rv1 with
          | none => none
          | some st3 =>
            match dropRefVal st3 rv2 with
            | none => none
            | some st4 => some (boxIntRef st4 (evalBinOpInt op x y))
        | _, _ => none

/-- Reference branch condition evaluator. -/
def evalCondRef (st : RefState) (c : Cond) : Option Bool :=
  match alistGet st.env c.v with
  | some rv =>
    match refValToInt st.heap rv with
    | some x => some (evalCmpInt c.op x c.k)
    | none => none
  | none => none

/-- Bounded loop runner for reference semantics. -/
def evalForRef (evalBody : RefState → Option RefState) (iv : Var)
    (cur : Int) : Nat → RefState → Option RefState
  | 0, st => some st
  | n + 1, st =>
    let (rvCur, st1) := boxIntRef st cur
    let st2 := { st1 with env := alistSet st1.env iv rvCur }
    match evalBody st2 with
    | none => none
    | some st3 =>
      let st4 := { st3 with env := alistDel st3.env iv }
      evalForRef evalBody iv (cur + 1) n st4

/-- Reference BigInt + Perceus statement evaluator. -/
def evalStmtRef (st : RefState) : Stmt → Option RefState
  | .skip => some st
  | .assign v e =>
    match evalExprRef st e with
    | none => none
    | some (rv, st1) =>
      let st2 :=
        match alistGet st1.env v with
        | some oldRv => dropRefVal st1 oldRv
        | none => some st1
      match st2 with
      | none => none
      | some st3 => some { st3 with env := alistSet st3.env v rv }
  | .seq s1 s2 =>
    match evalStmtRef st s1 with
    | none => none
    | some st1 => evalStmtRef st1 s2
  | .ite c t f =>
    match evalCondRef st c with
    | none => none
    | some b => if b then evalStmtRef st t else evalStmtRef st f
  | .forRange iv lo hi body =>
    if lo < hi then
      evalForRef (fun s => evalStmtRef s body) iv lo (hi - lo).toNat st
    else
      some st
  | .drop v =>
    match alistGet st.env v with
    | some rv =>
      match dropRefVal st rv with
      | none => none
      | some st1 => some { st1 with env := alistDel st1.env v }
    | none => some st
  | .emit e =>
    match evalExprRef st e with
    | none => none
    | some (rv, st1) =>
      match refValToInt st1.heap rv with
      | none => none
      | some x =>
        match dropRefVal st1 rv with
        | none => none
        | some st2 => some { st2 with trace := st2.trace ++ [x] }

/-! ### Unboxed Narrowed Raw-Machine Operational Semantics -/

/-- Unboxed lowered machine state: raw `Word64` registers, zero BigInt heap, zero slow checks/calls/drops. -/
structure FastState where
  env        : List (Var × Word64)
  trace      : List Word64
  slowChecks : Nat
  slowCalls  : Nat
  rcDups     : Nat
  rcDrops    : Nat
  heapAllocs : Nat
  deriving DecidableEq, Repr

def initFastState : FastState :=
  { env := [], trace := [], slowChecks := 0, slowCalls := 0,
    rcDups := 0, rcDrops := 0, heapAllocs := 0 }

def evalUnOpWord (op : UnOp) (w : Word64) : Word64 :=
  match op with
  | .neg => -w

def evalBinOpWord (op : BinOp) (w1 w2 : Word64) : Word64 :=
  match op with
  | .add => w1 + w2
  | .sub => w1 - w2
  | .mul => w1 * w2

/-- Raw unboxed `Word64` expression evaluator (zero BigInt checks, zero RC ops). -/
def evalExprFast (env : List (Var × Word64)) : Expr → Option Word64
  | .lit n => some (ofInt64 n)
  | .var v => alistGet env v
  | .unop op e =>
    match evalExprFast env e with
    | some w => some (evalUnOpWord op w)
    | none => none
  | .binop op e1 e2 =>
    match evalExprFast env e1, evalExprFast env e2 with
    | some w1, some w2 => some (evalBinOpWord op w1 w2)
    | _, _ => none

/-- Raw unboxed `Word64` branch condition evaluator. -/
def evalCondFast (env : List (Var × Word64)) (c : Cond) : Option Bool :=
  match alistGet env c.v with
  | some w => some (evalCmpWord c.op w (ofInt64 c.k))
  | none => none

/-- Bounded loop runner for raw unboxed `Word64` semantics. -/
def evalForFast (evalBody : FastState → Option FastState) (iv : Var)
    (cur : Word64) : Nat → FastState → Option FastState
  | 0, st => some st
  | n + 1, st =>
    let st1 := { st with env := alistSet st.env iv cur }
    match evalBody st1 with
    | none => none
    | some st2 =>
      let st3 := { st2 with env := alistDel st2.env iv }
      evalForFast evalBody iv (cur + ofInt64 1) n st3

/-- Raw unboxed `Word64` statement evaluator: pure machine ops, zero `s1_int_*_slow`, zero `s1_int_drop`. -/
def evalStmtFast (st : FastState) : Stmt → Option FastState
  | .skip => some st
  | .assign v e =>
    match evalExprFast st.env e with
    | some w => some { st with env := alistSet st.env v w }
    | none => none
  | .seq s1 s2 =>
    match evalStmtFast st s1 with
    | some st1 => evalStmtFast st1 s2
    | none => none
  | .ite c t f =>
    match evalCondFast st.env c with
    | some b => if b then evalStmtFast st t else evalStmtFast st f
    | none => none
  | .forRange iv lo hi body =>
    if lo < hi then
      evalForFast (fun s => evalStmtFast s body) iv (ofInt64 lo) (hi - lo).toNat st
    else
      some st
  | .drop v =>
    some { st with env := alistDel st.env v }
  | .emit e =>
    match evalExprFast st.env e with
    | some w => some { st with trace := st.trace ++ [w] }
    | none => none

/-! ### Static Interval-Narrowing Verifier -/

abbrev StaticEnv := List (Var × Interval)

/-- All intervals recorded in a static environment are valid signed 64-bit intervals. -/
def EnvValid (γ : StaticEnv) : Prop :=
  ∀ v iv, alistGet γ v = some iv → iv.Valid

/-- Interval inclusion (sub-interval) check. -/
def Interval.subsumes (outer inner : Interval) : Bool :=
  decide (outer.lo ≤ inner.lo) && decide (inner.hi ≤ outer.hi)

/-- Pointwise join of two static environments (retaining variables present in both). -/
def joinEnv (γ1 γ2 : StaticEnv) : StaticEnv :=
  γ1.filterMap (fun (v, iv1) =>
    match alistGet γ2 v with
    | some iv2 => some (v, iv1.join iv2)
    | none => none)

/-- Check that every binding in `γ_inv` is preserved (within its interval) by `γ_post`. -/
def envSubsumed (γ_inv γ_post : StaticEnv) : Bool :=
  γ_inv.all (fun (v, iv_inv) =>
    match alistGet γ_post v with
    | some iv_post => iv_inv.subsumes iv_post
    | none => false)

/-- Static interval abstract evaluator for expressions. -/
def checkExpr (γ : StaticEnv) : Expr → Option Interval
  | .lit n => Interval.const? n
  | .var v => alistGet γ v
  | .unop .neg e =>
    match checkExpr γ e with
    | some iv => ivNeg iv
    | none => none
  | .binop op e1 e2 =>
    match checkExpr γ e1, checkExpr γ e2 with
    | some iv1, some iv2 =>
      match op with
      | .add => ivAdd iv1 iv2
      | .sub => ivSub iv1 iv2
      | .mul => ivMul iv1 iv2
    | _, _ => none

/-- Static interval-narrowing verifier for statements. -/
def checkStmt (γ : StaticEnv) : Stmt → Option StaticEnv
  | .skip => some γ
  | .assign v e =>
    match checkExpr γ e with
    | some iv => some (alistSet γ v iv)
    | none => none
  | .seq s1 s2 =>
    match checkStmt γ s1 with
    | some γ1 => checkStmt γ1 s2
    | none => none
  | .ite c t f =>
    if !inI64b c.k then none
    else
      match alistGet γ c.v with
      | none => none
      | some iv =>
        match narrowCmpTrue iv c.op c.k, narrowCmpFalse iv c.op c.k with
        | some ivT, some ivF =>
          match checkStmt (alistSet γ c.v ivT) t, checkStmt (alistSet γ c.v ivF) f with
          | some γT, some γF => some (joinEnv γT γF)
          | _, _ => none
        | some ivT, none =>
          checkStmt (alistSet γ c.v ivT) t
        | none, some ivF =>
          checkStmt (alistSet γ c.v ivF) f
        | none, none => none
  | .forRange iv lo hi body =>
    if lo < hi then
      match mkInterval? lo (hi - 1) with
      | none => none
      | some ivRange =>
        if !inI64b hi then none
        else
          let γBase := alistDel γ iv
          match checkStmt (alistSet γBase iv ivRange) body with
          | none => none
          | some γBody =>
            let γPost := alistDel γBody iv
            if envSubsumed γBase γPost then some γBase else none
    else
      some γ
  | .drop v =>
    some (alistDel γ v)
  | .emit e =>
    match checkExpr γ e with
    | some _ => some γ
    | none => none

/-! ============================================================================
    Section 5: Simulation Invariant, Bit-Identity & Zero-Slowpath / Zero-Drop Proofs
    ============================================================================ -/

/-- Exact register/environment simulation relation:
    every variable statically tracked by `γ` holds an unboxed `.small w` in the reference
    runtime and the bit-identical `w : Word64` in the fast machine, with `toInt64 w ∈ iv`. -/
def EnvRel (γ : StaticEnv) (rEnv : List (Var × RefVal)) (fEnv : List (Var × Word64)) : Prop :=
  ∀ v iv, alistGet γ v = some iv →
    ∃ w : Word64,
      alistGet rEnv v = some (.small w) ∧
      alistGet fEnv v = some w ∧
      iv.mem (toInt64 w)

/-- Every variable currently bound in the reference environment is unboxed `.small`. -/
def AllSmall (rEnv : List (Var × RefVal)) : Prop :=
  ∀ v rv, alistGet rEnv v = some rv → ∃ w, rv = .small w

/-- Full dual-machine simulation invariant. -/
structure StateRel (γ : StaticEnv) (rS : RefState) (fS : FastState) : Prop where
  envValid     : EnvValid γ
  envRel       : EnvRel γ rS.env fS.env
  allSmall     : AllSmall rS.env
  refNoHeap    : rS.heap.liveCount = 0
  refNoSlow    : rS.slowCalls = 0
  refNoAlloc   : rS.heapAllocs = 0
  refNoDup     : rS.rcDups = 0
  refNoDrop    : rS.rcDrops = 0
  fastNoCheck  : fS.slowChecks = 0
  fastNoSlow   : fS.slowCalls = 0
  fastNoDup    : fS.rcDups = 0
  fastNoDrop   : fS.rcDrops = 0
  fastNoAlloc  : fS.heapAllocs = 0
  traceBitId   : fS.trace = rS.trace.map ofInt64
  traceInI64   : ∀ x ∈ rS.trace, inI64 x

/-- Theorem 25: `EnvValid` is preserved by `alistSet` and `alistDel`. -/
theorem envValid_set {γ : StaticEnv} {v : Var} {iv : Interval}
    (hγ : EnvValid γ) (hiv : iv.Valid) :
    EnvValid (alistSet γ v iv) := by
  intro u iu hu
  by_cases huv : u = v
  · subst huv
    rw [alistGet_set_eq] at hu
    injection hu with heq
    subst heq
    exact hiv
  · rw [alistGet_set_ne γ v u iv huv] at hu
    exact hγ u iu hu

theorem envValid_del {γ : StaticEnv} {v : Var} (hγ : EnvValid γ) :
    EnvValid (alistDel γ v) := by
  intro u iu hu
  by_cases huv : u = v
  · subst huv
    rw [alistGet_del_eq] at hu
    cases hu
  · rw [alistGet_del_ne γ v u huv] at hu
    exact hγ u iu hu

private theorem alistGet_joinEnv_some {γ1 γ2 : StaticEnv} {v : Var} {iv : Interval}
    (h : alistGet (joinEnv γ1 γ2) v = some iv) :
    ∃ iv1 iv2, alistGet γ1 v = some iv1 ∧ alistGet γ2 v = some iv2 ∧ iv = iv1.join iv2 := by
  unfold joinEnv at h
  induction γ1 with
  | nil => simp [List.filterMap, alistGet] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, iv1⟩
    simp only [List.filterMap] at h
    cases h2 : alistGet γ2 k with
    | none =>
      rw [h2] at h
      simp only at h
      obtain ⟨a, b, ha, hb, heq⟩ := ih h
      by_cases hkv : k = v
      · subst hkv
        rw [h2] at hb
        cases hb
      · refine ⟨a, b, ?_, hb, heq⟩
        simp [alistGet, beq_eq_false_iff_ne.mpr hkv, ha]
    | some iv2 =>
      rw [h2] at h
      simp only [alistGet] at h
      by_cases hkv : k = v
      · subst hkv
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        exact ⟨iv1, iv2, by simp [alistGet], h2, h.symm⟩
      · have hkvf : (k == v) = false := beq_eq_false_iff_ne.mpr hkv
        rw [hkvf] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨a, b, ha, hb, heq⟩ := ih h
        exact ⟨a, b, by simp [alistGet, hkvf, ha], hb, heq⟩

/-- Theorem 26: `joinEnv` preserves `EnvValid` and soundly subsumes both branch environments. -/
theorem joinEnv_valid_and_rel {γ1 γ2 : StaticEnv}
    (h1 : EnvValid γ1) (h2 : EnvValid γ2) :
    EnvValid (joinEnv γ1 γ2) ∧
    (∀ rEnv fEnv, EnvRel γ1 rEnv fEnv → EnvRel (joinEnv γ1 γ2) rEnv fEnv) ∧
    (∀ rEnv fEnv, EnvRel γ2 rEnv fEnv → EnvRel (joinEnv γ1 γ2) rEnv fEnv) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v iv hv
    obtain ⟨iv1, iv2, hg1, hg2, rfl⟩ := alistGet_joinEnv_some hv
    exact (Interval.join_sound (h1 v iv1 hg1) (h2 v iv2 hg2)).1
  · intro rEnv fEnv hrel v iv hv
    obtain ⟨iv1, iv2, hg1, hg2, rfl⟩ := alistGet_joinEnv_some hv
    obtain ⟨w, hr, hf, hm⟩ := hrel v iv1 hg1
    exact ⟨w, hr, hf, (Interval.join_sound (h1 v iv1 hg1) (h2 v iv2 hg2)).2.1 _ hm⟩
  · intro rEnv fEnv hrel v iv hv
    obtain ⟨iv1, iv2, hg1, hg2, rfl⟩ := alistGet_joinEnv_some hv
    obtain ⟨w, hr, hf, hm⟩ := hrel v iv2 hg2
    exact ⟨w, hr, hf, (Interval.join_sound (h1 v iv1 hg1) (h2 v iv2 hg2)).2.2 _ hm⟩

private theorem alistGet_mem {α : Type} {l : List (Var × α)} {v : Var} {val : α}
    (h : alistGet l v = some val) : (v, val) ∈ l := by
  induction l with
  | nil => simp [alistGet] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, a⟩
    simp only [alistGet] at h
    by_cases hkv : k = v
    · subst hkv
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact List.Mem.head _
    · have hkvf : (k == v) = false := beq_eq_false_iff_ne.mpr hkv
      rw [hkvf] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact List.Mem.tail _ (ih h)

private theorem envSubsumed_rel {γ_inv γ_post : StaticEnv}
    (hsub : envSubsumed γ_inv γ_post = true)
    {rEnv : List (Var × RefVal)} {fEnv : List (Var × Word64)}
    (hrel : EnvRel γ_post rEnv fEnv) :
    EnvRel γ_inv rEnv fEnv := by
  intro v iv hv
  have hmem : (v, iv) ∈ γ_inv := alistGet_mem hv
  unfold envSubsumed at hsub
  rw [List.all_eq_true] at hsub
  have hall := hsub (v, iv) hmem
  dsimp only at hall
  cases hp : alistGet γ_post v with
  | none =>
    rw [hp] at hall
    simp at hall
  | some ivp =>
    rw [hp] at hall
    unfold Interval.subsumes at hall
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
    obtain ⟨w, hr, hf, hmw⟩ := hrel v ivp hp
    refine ⟨w, hr, hf, ?_⟩
    unfold Interval.mem at *
    omega

/-- Theorem 27: `checkExpr` produces only valid signed 64-bit intervals. -/
theorem checkExpr_valid {γ : StaticEnv} {e : Expr} {iv : Interval}
    (hγ : EnvValid γ) (hc : checkExpr γ e = some iv) :
    iv.Valid := by
  induction e generalizing iv with
  | lit n =>
    unfold checkExpr Interval.const? at hc
    exact (mkInterval?_valid hc).2
  | var v =>
    unfold checkExpr at hc
    exact hγ v iv hc
  | unop op e _ =>
    cases op
    unfold checkExpr at hc
    cases h1 : checkExpr γ e with
    | none => rw [h1] at hc; cases hc
    | some iv1 =>
      rw [h1] at hc
      exact (mkInterval?_valid hc).2
  | binop op e1 e2 _ _ =>
    unfold checkExpr at hc
    cases h1 : checkExpr γ e1 with
    | none => rw [h1] at hc; cases hc
    | some iv1 =>
      cases h2 : checkExpr γ e2 with
      | none => rw [h1, h2] at hc; cases hc
      | some iv2 =>
        rw [h1, h2] at hc
        cases op with
        | add => exact (mkInterval?_valid hc).2
        | sub => exact (mkInterval?_valid hc).2
        | mul => unfold ivMul at hc; exact (mkInterval?_valid hc).2

/-- Theorem 28: `checkStmt` preserves `EnvValid`. -/
theorem checkStmt_valid {s : Stmt} :
    ∀ {γ γ' : StaticEnv}, EnvValid γ → checkStmt γ s = some γ' → EnvValid γ' := by
  induction s with
  | skip =>
    intro γ γ' hγ hc
    unfold checkStmt at hc; injection hc with heq; subst heq; exact hγ
  | assign v e =>
    intro γ γ' hγ hc
    unfold checkStmt at hc
    cases he : checkExpr γ e with
    | none => rw [he] at hc; cases hc
    | some iv =>
      rw [he] at hc; injection hc with heq; subst heq
      exact envValid_set hγ (checkExpr_valid hγ he)
  | seq s1 s2 ih1 ih2 =>
    intro γ γ' hγ hc
    unfold checkStmt at hc
    cases h1 : checkStmt γ s1 with
    | none => rw [h1] at hc; cases hc
    | some γ1 => rw [h1] at hc; exact ih2 (ih1 hγ h1) hc
  | ite c t f ihT ihF =>
    intro γ γ' hγ hc
    unfold checkStmt at hc
    split at hc
    · cases hc
    · cases hgv : alistGet γ c.v with
      | none => rw [hgv] at hc; cases hc
      | some iv =>
        rw [hgv] at hc
        dsimp only at hc
        have hivV : iv.Valid := hγ c.v iv hgv
        cases hNT : narrowCmpTrue iv c.op c.k with
        | some ivT =>
          cases hNF : narrowCmpFalse iv c.op c.k with
          | some ivF =>
            rw [hNT, hNF] at hc
            dsimp only at hc
            cases hct : checkStmt (alistSet γ c.v ivT) t with
            | none => rw [hct] at hc; cases hc
            | some γT =>
              cases hcf : checkStmt (alistSet γ c.v ivF) f with
              | none => rw [hct, hcf] at hc; cases hc
              | some γF =>
                rw [hct, hcf] at hc
                injection hc with heq; subst heq
                have hγTV := ihT (envValid_set hγ (narrowCmpTrue_valid hNT)) hct
                have hγFV := ihF (envValid_set hγ (narrowCmpFalse_valid hivV hNF)) hcf
                exact (joinEnv_valid_and_rel hγTV hγFV).1
          | none =>
            rw [hNT, hNF] at hc
            dsimp only at hc
            exact ihT (envValid_set hγ (narrowCmpTrue_valid hNT)) hc
        | none =>
          cases hNF : narrowCmpFalse iv c.op c.k with
          | some ivF =>
            rw [hNT, hNF] at hc
            dsimp only at hc
            exact ihF (envValid_set hγ (narrowCmpFalse_valid hivV hNF)) hc
          | none =>
            rw [hNT, hNF] at hc; cases hc
  | forRange iv lo hi body _ =>
    intro γ γ' hγ hc
    unfold checkStmt at hc
    split at hc
    · cases hmk : mkInterval? lo (hi - 1) with
      | none => rw [hmk] at hc; cases hc
      | some ivRange =>
        rw [hmk] at hc
        dsimp only at hc
        split at hc
        · cases hc
        · cases hcb : checkStmt (alistSet (alistDel γ iv) iv ivRange) body with
          | none => rw [hcb] at hc; cases hc
          | some γBody =>
            rw [hcb] at hc
            dsimp only at hc
            split at hc
            · injection hc with heq; subst heq; exact envValid_del hγ
            · cases hc
    · injection hc with heq; subst heq; exact hγ
  | drop v =>
    intro γ γ' hγ hc
    unfold checkStmt at hc; injection hc with heq; subst heq; exact envValid_del hγ
  | emit e =>
    intro γ γ' hγ hc
    unfold checkStmt at hc
    cases he : checkExpr γ e with
    | none => rw [he] at hc; cases hc
    | some _ => rw [he] at hc; injection hc with heq; subst heq; exact hγ

/-- Theorem 29 (Expression Bit-Identity & Zero-Slowpath Soundness):
    For any expression `e` verified by `checkExpr γ e = some iv` under `EnvRel`,
    evaluating `e` in the reference BigInt+Perceus runtime and in the raw unboxed `Word64`
    machine yields the EXACT same `Word64` bits (`w = ofInt64 v`), with `iv.mem v`,
    zero BigInt heap allocations, zero `s1_int_*_slow` calls, and zero RC dups/drops. -/
theorem checkExpr_sound_bit_identical {γ : StaticEnv} {e : Expr} {iv : Interval}
    {rS : RefState} {fEnv : List (Var × Word64)}
    (hγ : EnvValid γ) (hrel : EnvRel γ rS.env fEnv)
    (hc : checkExpr γ e = some iv) :
    ∃ (v : Int) (w : Word64) (rS' : RefState),
      evalExprRef rS e = some (.small w, rS') ∧
      evalExprFast fEnv e = some w ∧
      iv.mem v ∧
      w = ofInt64 v ∧
      toInt64 w = v ∧
      rS'.env = rS.env ∧
      rS'.heap = rS.heap ∧
      rS'.trace = rS.trace ∧
      rS'.slowCalls = rS.slowCalls ∧
      rS'.rcDups = rS.rcDups ∧
      rS'.rcDrops = rS.rcDrops ∧
      rS'.heapAllocs = rS.heapAllocs := by
  induction e generalizing iv rS with
  | lit n =>
    unfold checkExpr Interval.const? at hc
    obtain ⟨rfl, hv⟩ := mkInterval?_valid hc
    have hin : inI64 n := Interval.mem_inI64 hv ⟨Int.le_refl n, Int.le_refl n⟩
    have hinb : inI64b n = true := (inI64b_iff n).mpr hin
    refine ⟨n, ofInt64 n, { rS with slowChecks := rS.slowChecks + 1 }, ?_, ?_, ?_, rfl,
      toInt64_ofInt64 n hin, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp [evalExprRef, boxIntRef, hinb]
    · simp [evalExprFast]
    · exact ⟨Int.le_refl n, Int.le_refl n⟩
  | var v =>
    unfold checkExpr at hc
    obtain ⟨w, hr, hf, hm⟩ := hrel v iv hc
    refine ⟨toInt64 w, w, rS, ?_, ?_, hm, (ofInt64_toInt64 w).symm, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp [evalExprRef, hr, dupRefVal]
    · simp [evalExprFast, hf]
  | unop op e ih =>
    cases op
    unfold checkExpr at hc
    cases h1 : checkExpr γ e with
    | none => rw [h1] at hc; cases hc
    | some iv1 =>
      rw [h1] at hc
      have hiv1 : iv1.Valid := checkExpr_valid hγ h1
      obtain ⟨v1, w1, rS1, heR1, heF1, hm1, hw1, hto1, henv1, hheap1, htr1, hsc1, hdup1, hdrop1, halloc1⟩ :=
        ih hrel h1
      obtain ⟨_, hmRes, hinRes, hbit⟩ := ivNeg_sound hiv1 hc hm1
      have hinb : inI64b (-v1) = true := (inI64b_iff (-v1)).mpr hinRes
      refine ⟨-v1, -w1, { rS1 with slowChecks := rS1.slowChecks + 1 }, ?_, ?_, hmRes, ?_, ?_,
        henv1, hheap1, htr1, hsc1, hdup1, hdrop1, halloc1⟩
      · simp only [evalExprRef, heR1, refValToInt, hto1, dropRefVal, evalUnOpInt, boxIntRef, hinb, ↓reduceIte]
        rw [hw1, hbit]
      · simp [evalExprFast, heF1, evalUnOpWord]
      · rw [hw1, hbit]
      · rw [hw1, hbit, toInt64_ofInt64 (-v1) hinRes]
  | binop op e1 e2 ih1 ih2 =>
    unfold checkExpr at hc
    cases h1 : checkExpr γ e1 with
    | none => rw [h1] at hc; cases hc
    | some iv1 =>
      cases h2 : checkExpr γ e2 with
      | none => rw [h1, h2] at hc; cases hc
      | some iv2 =>
        rw [h1, h2] at hc
        have hiv1 : iv1.Valid := checkExpr_valid hγ h1
        have hiv2 : iv2.Valid := checkExpr_valid hγ h2
        obtain ⟨v1, w1, rS1, heR1, heF1, hm1, hw1, hto1, henv1, hheap1, htr1, hsc1, hdup1, hdrop1, halloc1⟩ :=
          ih1 hrel h1
        have hrel1 : EnvRel γ rS1.env fEnv := by rw [henv1]; exact hrel
        obtain ⟨v2, w2, rS2, heR2, heF2, hm2, hw2, hto2, henv2, hheap2, htr2, hsc2, hdup2, hdrop2, halloc2⟩ :=
          ih2 hrel1 h2
        cases op with
        | add =>
          obtain ⟨_, hmRes, hinRes, hbit⟩ := ivAdd_sound hiv1 hiv2 hc hm1 hm2
          have hinb : inI64b (v1 + v2) = true := (inI64b_iff (v1 + v2)).mpr hinRes
          refine ⟨v1 + v2, w1 + w2, { rS2 with slowChecks := rS2.slowChecks + 1 }, ?_, ?_, hmRes,
            ?_, ?_, by rw [henv2, henv1], by rw [hheap2, hheap1], by rw [htr2, htr1],
            by rw [hsc2, hsc1], by rw [hdup2, hdup1], by rw [hdrop2, hdrop1], by rw [halloc2, halloc1]⟩
          · simp only [evalExprRef, heR1, heR2, refValToInt, hto1, hto2, dropRefVal,
                       evalBinOpInt, boxIntRef, hinb, ↓reduceIte]
            rw [hw1, hw2, hbit]
          · simp [evalExprFast, heF1, heF2, evalBinOpWord]
          · rw [hw1, hw2, hbit]
          · rw [hw1, hw2, hbit, toInt64_ofInt64 (v1 + v2) hinRes]
        | sub =>
          obtain ⟨_, hmRes, hinRes, hbit⟩ := ivSub_sound hiv1 hiv2 hc hm1 hm2
          have hinb : inI64b (v1 - v2) = true := (inI64b_iff (v1 - v2)).mpr hinRes
          refine ⟨v1 - v2, w1 - w2, { rS2 with slowChecks := rS2.slowChecks + 1 }, ?_, ?_, hmRes,
            ?_, ?_, by rw [henv2, henv1], by rw [hheap2, hheap1], by rw [htr2, htr1],
            by rw [hsc2, hsc1], by rw [hdup2, hdup1], by rw [hdrop2, hdrop1], by rw [halloc2, halloc1]⟩
          · simp only [evalExprRef, heR1, heR2, refValToInt, hto1, hto2, dropRefVal,
                       evalBinOpInt, boxIntRef, hinb, ↓reduceIte]
            rw [hw1, hw2, hbit]
          · simp [evalExprFast, heF1, heF2, evalBinOpWord]
          · rw [hw1, hw2, hbit]
          · rw [hw1, hw2, hbit, toInt64_ofInt64 (v1 - v2) hinRes]
        | mul =>
          obtain ⟨_, hmRes, hinRes, hbit⟩ := ivMul_sound hiv1 hiv2 hc hm1 hm2
          have hinb : inI64b (v1 * v2) = true := (inI64b_iff (v1 * v2)).mpr hinRes
          refine ⟨v1 * v2, w1 * w2, { rS2 with slowChecks := rS2.slowChecks + 1 }, ?_, ?_, hmRes,
            ?_, ?_, by rw [henv2, henv1], by rw [hheap2, hheap1], by rw [htr2, htr1],
            by rw [hsc2, hsc1], by rw [hdup2, hdup1], by rw [hdrop2, hdrop1], by rw [halloc2, halloc1]⟩
          · simp only [evalExprRef, heR1, heR2, refValToInt, hto1, hto2, dropRefVal,
                       evalBinOpInt, boxIntRef, hinb, ↓reduceIte]
            rw [hw1, hw2, hbit]
          · simp [evalExprFast, heF1, heF2, evalBinOpWord]
          · rw [hw1, hw2, hbit]
          · rw [hw1, hw2, hbit, toInt64_ofInt64 (v1 * v2) hinRes]

private theorem envRel_set {γ : StaticEnv} {rEnv : List (Var × RefVal)} {fEnv : List (Var × Word64)}
    {v : Var} {iv : Interval} {w : Word64}
    (hrel : EnvRel γ rEnv fEnv) (hm : iv.mem (toInt64 w)) :
    EnvRel (alistSet γ v iv) (alistSet rEnv v (.small w)) (alistSet fEnv v w) := by
  intro u iu hu
  by_cases huv : u = v
  · subst huv
    rw [alistGet_set_eq] at hu
    injection hu with heq
    subst heq
    exact ⟨w, alistGet_set_eq rEnv u (.small w), alistGet_set_eq fEnv u w, hm⟩
  · rw [alistGet_set_ne γ v u iv huv] at hu
    obtain ⟨wu, hr, hf, hmu⟩ := hrel u iu hu
    exact ⟨wu, by rw [alistGet_set_ne rEnv v u (.small w) huv]; exact hr,
               by rw [alistGet_set_ne fEnv v u w huv]; exact hf, hmu⟩

private theorem envRel_del {γ : StaticEnv} {rEnv : List (Var × RefVal)} {fEnv : List (Var × Word64)}
    {v : Var} (hrel : EnvRel γ rEnv fEnv) :
    EnvRel (alistDel γ v) (alistDel rEnv v) (alistDel fEnv v) := by
  intro u iu hu
  by_cases huv : u = v
  · subst huv
    rw [alistGet_del_eq] at hu
    cases hu
  · rw [alistGet_del_ne γ v u huv] at hu
    obtain ⟨wu, hr, hf, hmu⟩ := hrel u iu hu
    exact ⟨wu, by rw [alistGet_del_ne rEnv v u huv]; exact hr,
               by rw [alistGet_del_ne fEnv v u huv]; exact hf, hmu⟩

private theorem envRel_narrow {γ : StaticEnv} {rEnv : List (Var × RefVal)} {fEnv : List (Var × Word64)}
    {v : Var} {iv' : Interval} {w : Word64}
    (hrel : EnvRel γ rEnv fEnv)
    (hr : alistGet rEnv v = some (.small w))
    (hf : alistGet fEnv v = some w)
    (hm : iv'.mem (toInt64 w)) :
    EnvRel (alistSet γ v iv') rEnv fEnv := by
  intro u iu hu
  by_cases huv : u = v
  · subst huv
    rw [alistGet_set_eq] at hu
    injection hu with heq
    subst heq
    exact ⟨w, hr, hf, hm⟩
  · rw [alistGet_set_ne γ v u iv' huv] at hu
    exact hrel u iu hu

private theorem allSmall_set {rEnv : List (Var × RefVal)} {v : Var} {w : Word64}
    (h : AllSmall rEnv) : AllSmall (alistSet rEnv v (.small w)) := by
  intro u ru hu
  by_cases huv : u = v
  · subst huv
    rw [alistGet_set_eq] at hu
    injection hu with heq
    exact ⟨w, heq.symm⟩
  · rw [alistGet_set_ne rEnv v u (.small w) huv] at hu
    exact h u ru hu

private theorem allSmall_del {rEnv : List (Var × RefVal)} {v : Var}
    (h : AllSmall rEnv) : AllSmall (alistDel rEnv v) := by
  intro u ru hu
  by_cases huv : u = v
  · subst huv
    rw [alistGet_del_eq] at hu
    cases hu
  · rw [alistGet_del_ne rEnv v u huv] at hu
    exact h u ru hu

private theorem evalFor_simulation
    {γBase : StaticEnv} {iv : Var} {ivRange : Interval} {body : Stmt}
    (hBaseValid : EnvValid γBase)
    (hivRangeValid : ivRange.Valid)
    (hBodyStep : ∀ rS fS, StateRel (alistSet γBase iv ivRange) rS fS →
      ∃ rS' fS', evalStmtRef rS body = some rS' ∧ evalStmtFast fS body = some fS' ∧
        StateRel γBase { rS' with env := alistDel rS'.env iv }
                       { fS' with env := alistDel fS'.env iv }) :
    ∀ (n : Nat) (cur : Int) (rS : RefState) (fS : FastState),
      StateRel γBase rS fS →
      (∀ k : Nat, k < n → ivRange.mem (cur + (k : Int))) →
      inI64 cur →
      (n > 0 → inI64 (cur + (n : Int))) →
      ∃ rS' fS',
        evalForRef (fun s => evalStmtRef s body) iv cur n rS = some rS' ∧
        evalForFast (fun s => evalStmtFast s body) iv (ofInt64 cur) n fS = some fS' ∧
        StateRel γBase rS' fS' := by
  intro n
  induction n with
  | zero =>
    intro cur rS fS hrel _ _ _
    exact ⟨rS, fS, rfl, rfl, hrel⟩
  | succ m ih =>
    intro cur rS fS hrel hbound hcurI64 hEndI64
    have hcurMem : ivRange.mem cur := by
      have h0 := hbound 0 (Nat.zero_lt_succ m)
      simpa using h0
    have hcurB : inI64b cur = true := (inI64b_iff cur).mpr hcurI64
    have hcur1I64 : inI64 (cur + 1) := by
      have hend := hEndI64 (Nat.zero_lt_succ m)
      unfold inI64 I64_MIN I64_MAX at *
      omega
    have hstepBit : ofInt64 cur + ofInt64 1 = ofInt64 (cur + 1) :=
      (bitvec_add_exact hcurI64 (by unfold inI64 I64_MIN I64_MAX; omega) hcur1I64).1
    let rS1 : RefState := { rS with slowChecks := rS.slowChecks + 1 }
    let rS2 : RefState := { rS1 with env := alistSet rS1.env iv (.small (ofInt64 cur)) }
    let fS1 : FastState := { fS with env := alistSet fS.env iv (ofInt64 cur) }
    have hRelBody : StateRel (alistSet γBase iv ivRange) rS2 fS1 :=
      { envValid := envValid_set hBaseValid hivRangeValid
        envRel := envRel_set hrel.envRel (by rw [toInt64_ofInt64 cur hcurI64]; exact hcurMem)
        allSmall := allSmall_set hrel.allSmall
        refNoHeap := hrel.refNoHeap
        refNoSlow := hrel.refNoSlow
        refNoAlloc := hrel.refNoAlloc
        refNoDup := hrel.refNoDup
        refNoDrop := hrel.refNoDrop
        fastNoCheck := hrel.fastNoCheck
        fastNoSlow := hrel.fastNoSlow
        fastNoDup := hrel.fastNoDup
        fastNoDrop := hrel.fastNoDrop
        fastNoAlloc := hrel.fastNoAlloc
        traceBitId := hrel.traceBitId
        traceInI64 := hrel.traceInI64 }
    obtain ⟨rS3, fS2, hbr, hbf, hRelAfter⟩ := hBodyStep rS2 fS1 hRelBody
    have hboundNext : ∀ k : Nat, k < m → ivRange.mem ((cur + 1) + (k : Int)) := by
      intro k hk
      have hk' := hbound (k + 1) (Nat.succ_lt_succ hk)
      have heq : (cur + 1) + (k : Int) = cur + ((k + 1 : Nat) : Int) := by omega
      rw [heq]
      exact hk'
    have hEndNext : m > 0 → inI64 ((cur + 1) + (m : Int)) := by
      intro _
      have hend := hEndI64 (Nat.zero_lt_succ m)
      have heq : (cur + 1) + (m : Int) = cur + ((m + 1 : Nat) : Int) := by omega
      rw [heq]
      exact hend
    obtain ⟨rS4, fS4, hrRest, hfRest, hRelFinal⟩ :=
      ih (cur + 1) { rS3 with env := alistDel rS3.env iv } { fS2 with env := alistDel fS2.env iv }
        hRelAfter hboundNext hcur1I64 hEndNext
    refine ⟨rS4, fS4, ?_, ?_, hRelFinal⟩
    · simp only [evalForRef, boxIntRef, hcurB, ↓reduceIte]
      change (match evalStmtRef rS2 body with
              | none => none
              | some st3 => evalForRef (fun s => evalStmtRef s body) iv (cur + 1) m
                              { st3 with env := alistDel st3.env iv }) = some rS4
      rw [hbr]
      exact hrRest
    · simp only [evalForFast]
      change (match evalStmtFast fS1 body with
              | none => none
              | some st2 => evalForFast (fun s => evalStmtFast s body) iv (ofInt64 cur + ofInt64 1) m
                              { st2 with env := alistDel st2.env iv }) = some fS4
      rw [hbf, hstepBit]
      exact hfRest

/-- Theorem 30 (Main Statement Simulation, Preservation & Zero-Slowpath / Zero-Drop Soundness):
    If `checkStmt γ s = some γ'` and `(rS, fS)` satisfy `StateRel γ rS fS`, then both the
    reference BigInt+Perceus runtime and the raw unboxed `Word64` machine terminate in states
    `(rS', fS')` satisfying `StateRel γ' rS' fS'`. -/
theorem checkStmt_sound_simulation {s : Stmt} :
    ∀ {γ γ' : StaticEnv} {rS : RefState} {fS : FastState},
      StateRel γ rS fS →
      checkStmt γ s = some γ' →
      ∃ rS' fS',
        evalStmtRef rS s = some rS' ∧
        evalStmtFast fS s = some fS' ∧
        StateRel γ' rS' fS' := by
  induction s with
  | skip =>
    intro γ γ' rS fS hrel hc
    unfold checkStmt at hc
    injection hc with heq
    subst heq
    exact ⟨rS, fS, rfl, rfl, hrel⟩
  | assign v e =>
    intro γ γ' rS fS hrel hc
    unfold checkStmt at hc
    cases he : checkExpr γ e with
    | none => rw [he] at hc; cases hc
    | some iv =>
      rw [he] at hc
      injection hc with hγ'
      subst hγ'
      have hiv : iv.Valid := checkExpr_valid hrel.envValid he
      obtain ⟨val, w, rS1, heR, heF, hm, _hw, hto, henv1, hheap1, htr1, hsc1, hdup1, hdrop1, halloc1⟩ :=
        checkExpr_sound_bit_identical hrel.envValid hrel.envRel he
      have hdropOld : (match alistGet rS1.env v with
                       | some oldRv => dropRefVal rS1 oldRv
                       | none => some rS1) = some rS1 := by
        cases hold : alistGet rS1.env v with
        | none => rfl
        | some oldRv =>
          rw [henv1] at hold
          obtain ⟨wo, rfl⟩ := hrel.allSmall v oldRv hold
          rfl
      refine ⟨{ rS1 with env := alistSet rS1.env v (.small w) },
              { fS with env := alistSet fS.env v w }, ?_, ?_, ?_⟩
      · simp [evalStmtRef, heR, hdropOld]
      · simp [evalStmtFast, heF]
      · exact
          { envValid := envValid_set hrel.envValid hiv
            envRel := by
              rw [henv1]
              exact envRel_set hrel.envRel (by rw [hto]; exact hm)
            allSmall := by
              rw [henv1]
              exact allSmall_set hrel.allSmall
            refNoHeap := by rw [hheap1]; exact hrel.refNoHeap
            refNoSlow := by rw [hsc1]; exact hrel.refNoSlow
            refNoAlloc := by rw [halloc1]; exact hrel.refNoAlloc
            refNoDup := by rw [hdup1]; exact hrel.refNoDup
            refNoDrop := by rw [hdrop1]; exact hrel.refNoDrop
            fastNoCheck := hrel.fastNoCheck
            fastNoSlow := hrel.fastNoSlow
            fastNoDup := hrel.fastNoDup
            fastNoDrop := hrel.fastNoDrop
            fastNoAlloc := hrel.fastNoAlloc
            traceBitId := by rw [htr1]; exact hrel.traceBitId
            traceInI64 := by rw [htr1]; exact hrel.traceInI64 }
  | seq s1 s2 ih1 ih2 =>
    intro γ γ' rS fS hrel hc
    unfold checkStmt at hc
    cases h1 : checkStmt γ s1 with
    | none => rw [h1] at hc; cases hc
    | some γ1 =>
      rw [h1] at hc
      obtain ⟨rS1, fS1, hr1, hf1, hrel1⟩ := ih1 hrel h1
      obtain ⟨rS2, fS2, hr2, hf2, hrel2⟩ := ih2 hrel1 hc
      exact ⟨rS2, fS2, by simp [evalStmtRef, hr1, hr2], by simp [evalStmtFast, hf1, hf2], hrel2⟩
  | ite c t f ihT ihF =>
    intro γ γ' rS fS hrel hc
    unfold checkStmt at hc
    cases hk : inI64b c.k with
    | false =>
      rw [hk] at hc
      simp at hc
    | true =>
      rw [hk] at hc
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
      have hkI64 : inI64 c.k := (inI64b_iff c.k).mp hk
      cases hgv : alistGet γ c.v with
      | none => rw [hgv] at hc; cases hc
      | some iv =>
        rw [hgv] at hc
        dsimp only at hc
        have hivValid : iv.Valid := hrel.envValid c.v iv hgv
        obtain ⟨w, hrv, hfv, hmw⟩ := hrel.envRel c.v iv hgv
        have hwI64 : inI64 (toInt64 w) := toInt64_inI64 w
        have hcondEq : evalCmpWord c.op w (ofInt64 c.k) = evalCmpInt c.op (toInt64 w) c.k := by
          have := evalCmpWord_exact c.op hwI64 hkI64
          rw [ofInt64_toInt64 w] at this
          exact this
        have hcondR : evalCondRef rS c = some (evalCmpInt c.op (toInt64 w) c.k) := by
          simp [evalCondRef, hrv, refValToInt]
        have hcondF : evalCondFast fS.env c = some (evalCmpInt c.op (toInt64 w) c.k) := by
          simp [evalCondFast, hfv, hcondEq]
        cases hNT : narrowCmpTrue iv c.op c.k with
        | some ivT =>
          cases hNF : narrowCmpFalse iv c.op c.k with
          | some ivF =>
            rw [hNT, hNF] at hc
            dsimp only at hc
            cases hct : checkStmt (alistSet γ c.v ivT) t with
            | none => rw [hct] at hc; cases hc
            | some γT =>
              cases hcf : checkStmt (alistSet γ c.v ivF) f with
              | none => rw [hct, hcf] at hc; cases hc
              | some γF =>
                rw [hct, hcf] at hc
                injection hc with hγ'
                subst hγ'
                have hγTV : EnvValid γT := checkStmt_valid (envValid_set hrel.envValid (narrowCmpTrue_valid hNT)) hct
                have hγFV : EnvValid γF := checkStmt_valid (envValid_set hrel.envValid (narrowCmpFalse_valid hivValid hNF)) hcf
                obtain ⟨hJoinV, hJoinL, hJoinR⟩ := joinEnv_valid_and_rel hγTV hγFV
                cases hcmp : evalCmpInt c.op (toInt64 w) c.k with
                | true =>
                  obtain ⟨hivTValid, hmwT⟩ := narrowCmpTrue_sound hivValid hmw hcmp hNT
                  have hrelT : StateRel (alistSet γ c.v ivT) rS fS :=
                    { hrel with
                      envValid := envValid_set hrel.envValid hivTValid
                      envRel := envRel_narrow hrel.envRel hrv hfv hmwT }
                  obtain ⟨rS', fS', hr', hf', hrel'⟩ := ihT hrelT hct
                  refine ⟨rS', fS', by simp [evalStmtRef, hcondR, hcmp, hr'],
                                    by simp [evalStmtFast, hcondF, hcmp, hf'], ?_⟩
                  exact { hrel' with envValid := hJoinV, envRel := hJoinL _ _ hrel'.envRel }
                | false =>
                  obtain ⟨hivFValid, hmwF⟩ := narrowCmpFalse_sound hivValid hmw hcmp hNF
                  have hrelF : StateRel (alistSet γ c.v ivF) rS fS :=
                    { hrel with
                      envValid := envValid_set hrel.envValid hivFValid
                      envRel := envRel_narrow hrel.envRel hrv hfv hmwF }
                  obtain ⟨rS', fS', hr', hf', hrel'⟩ := ihF hrelF hcf
                  refine ⟨rS', fS', by simp [evalStmtRef, hcondR, hcmp, hr'],
                                    by simp [evalStmtFast, hcondF, hcmp, hf'], ?_⟩
                  exact { hrel' with envValid := hJoinV, envRel := hJoinR _ _ hrel'.envRel }
          | none =>
            rw [hNT, hNF] at hc
            dsimp only at hc
            cases hcmp : evalCmpInt c.op (toInt64 w) c.k with
            | true =>
              obtain ⟨hivTValid, hmwT⟩ := narrowCmpTrue_sound hivValid hmw hcmp hNT
              have hrelT : StateRel (alistSet γ c.v ivT) rS fS :=
                { hrel with
                  envValid := envValid_set hrel.envValid hivTValid
                  envRel := envRel_narrow hrel.envRel hrv hfv hmwT }
              obtain ⟨rS', fS', hr', hf', hrel'⟩ := ihT hrelT hc
              exact ⟨rS', fS', by simp [evalStmtRef, hcondR, hcmp, hr'],
                               by simp [evalStmtFast, hcondF, hcmp, hf'], hrel'⟩
            | false =>
              exact False.elim (narrowCmpFalse_none_unreachable hivValid hmw hcmp hNF)
        | none =>
          cases hNF : narrowCmpFalse iv c.op c.k with
          | some ivF =>
            rw [hNT, hNF] at hc
            dsimp only at hc
            cases hcmp : evalCmpInt c.op (toInt64 w) c.k with
            | true =>
              exact False.elim (narrowCmpTrue_none_unreachable hivValid hmw hcmp hNT)
            | false =>
              obtain ⟨hivFValid, hmwF⟩ := narrowCmpFalse_sound hivValid hmw hcmp hNF
              have hrelF : StateRel (alistSet γ c.v ivF) rS fS :=
                { hrel with
                  envValid := envValid_set hrel.envValid hivFValid
                  envRel := envRel_narrow hrel.envRel hrv hfv hmwF }
              obtain ⟨rS', fS', hr', hf', hrel'⟩ := ihF hrelF hc
              exact ⟨rS', fS', by simp [evalStmtRef, hcondR, hcmp, hr'],
                               by simp [evalStmtFast, hcondF, hcmp, hf'], hrel'⟩
          | none =>
            rw [hNT, hNF] at hc; cases hc
  | forRange iv lo hi body ih =>
    intro γ γ' rS fS hrel hc
    unfold checkStmt at hc
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte] at hc
      cases hmk : mkInterval? lo (hi - 1) with
      | none => rw [hmk] at hc; cases hc
      | some ivRange =>
        rw [hmk] at hc
        dsimp only at hc
        cases hhiB : inI64b hi with
        | false => rw [hhiB] at hc; simp at hc
        | true =>
          rw [hhiB] at hc
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
          have hhiI64 : inI64 hi := (inI64b_iff hi).mp hhiB
          obtain ⟨rfl, hivRangeValid⟩ := mkInterval?_valid hmk
          cases hcb : checkStmt (alistSet (alistDel γ iv) iv ⟨lo, hi - 1⟩) body with
          | none => rw [hcb] at hc; cases hc
          | some γBody =>
            rw [hcb] at hc
            dsimp only at hc
            cases hsub : envSubsumed (alistDel γ iv) (alistDel γBody iv) with
            | false => rw [hsub] at hc; simp at hc
            | true =>
              rw [hsub] at hc
              simp only [↓reduceIte, Option.some.injEq] at hc
              subst hc
              have hBaseValid : EnvValid (alistDel γ iv) := envValid_del hrel.envValid
              have hBaseRel : StateRel (alistDel γ iv) rS fS :=
                { hrel with
                  envValid := hBaseValid
                  envRel := fun u iu hu => by
                    by_cases huv : u = iv
                    · subst huv; rw [alistGet_del_eq] at hu; cases hu
                    · rw [alistGet_del_ne γ iv u huv] at hu
                      exact hrel.envRel u iu hu }
              have hBodyStep : ∀ rSb fSb, StateRel (alistSet (alistDel γ iv) iv ⟨lo, hi - 1⟩) rSb fSb →
                  ∃ rS' fS', evalStmtRef rSb body = some rS' ∧ evalStmtFast fSb body = some fS' ∧
                    StateRel (alistDel γ iv) { rS' with env := alistDel rS'.env iv }
                                             { fS' with env := alistDel fS'.env iv } := by
                intro rSb fSb hRelB
                obtain ⟨rS', fS', hr', hf', hRel'⟩ := ih hRelB hcb
                refine ⟨rS', fS', hr', hf', ?_⟩
                exact
                  { hRel' with
                    envValid := hBaseValid
                    envRel := envSubsumed_rel hsub (envRel_del hRel'.envRel)
                    allSmall := allSmall_del hRel'.allSmall }
              have hbound : ∀ k : Nat, k < (hi - lo).toNat →
                  (⟨lo, hi - 1⟩ : Interval).mem (lo + (k : Int)) := by
                intro k hk
                unfold Interval.mem
                dsimp only
                omega
              have hloI64 : inI64 lo := Interval.mem_inI64 hivRangeValid ⟨Int.le_refl lo, hivRangeValid.2.1⟩
              have hEndI64 : (hi - lo).toNat > 0 → inI64 (lo + ((hi - lo).toNat : Int)) := by
                intro _
                have heq : lo + ((hi - lo).toNat : Int) = hi := by omega
                rw [heq]
                exact hhiI64
              obtain ⟨rS', fS', hrF, hfF, hRelF⟩ :=
                evalFor_simulation hBaseValid hivRangeValid hBodyStep
                  (hi - lo).toNat lo rS fS hBaseRel hbound hloI64 hEndI64
              exact ⟨rS', fS', by simp [evalStmtRef, hlt, hrF],
                               by simp [evalStmtFast, hlt, hfF], hRelF⟩
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hc
      subst hc
      exact ⟨rS, fS, by simp [evalStmtRef, hlt], by simp [evalStmtFast, hlt], hrel⟩
  | drop v =>
    intro γ γ' rS fS hrel hc
    unfold checkStmt at hc
    injection hc with hγ'
    subst hγ'
    cases hgv : alistGet rS.env v with
    | none =>
      refine ⟨rS, { fS with env := alistDel fS.env v }, ?_, ?_, ?_⟩
      · simp [evalStmtRef, hgv]
      · simp [evalStmtFast]
      · exact
          { hrel with
            envValid := envValid_del hrel.envValid
            envRel := fun u iu hu => by
              by_cases huv : u = v
              · subst huv; rw [alistGet_del_eq] at hu; cases hu
              · rw [alistGet_del_ne γ v u huv] at hu
                obtain ⟨wu, hr, hf, hm⟩ := hrel.envRel u iu hu
                exact ⟨wu, hr, by rw [alistGet_del_ne fS.env v u huv]; exact hf, hm⟩ }
    | some rv =>
      obtain ⟨w, rfl⟩ := hrel.allSmall v rv hgv
      refine ⟨{ rS with env := alistDel rS.env v },
              { fS with env := alistDel fS.env v }, ?_, ?_, ?_⟩
      · simp [evalStmtRef, hgv, dropRefVal]
      · simp [evalStmtFast]
      · exact
          { hrel with
            envValid := envValid_del hrel.envValid
            envRel := envRel_del hrel.envRel
            allSmall := allSmall_del hrel.allSmall }
  | emit e =>
    intro γ γ' rS fS hrel hc
    unfold checkStmt at hc
    cases he : checkExpr γ e with
    | none => rw [he] at hc; cases hc
    | some iv =>
      rw [he] at hc
      injection hc with hγ'
      subst hγ'
      have hiv : iv.Valid := checkExpr_valid hrel.envValid he
      obtain ⟨val, w, rS1, heR, heF, hm, hw, hto, henv1, hheap1, htr1, hsc1, hdup1, hdrop1, halloc1⟩ :=
        checkExpr_sound_bit_identical hrel.envValid hrel.envRel he
      have hinVal : inI64 val := Interval.mem_inI64 hiv hm
      refine ⟨{ rS1 with trace := rS1.trace ++ [val] },
              { fS with trace := fS.trace ++ [w] }, ?_, ?_, ?_⟩
      · simp [evalStmtRef, heR, refValToInt, hto, dropRefVal]
      · simp [evalStmtFast, heF]
      · exact
          { envValid := hrel.envValid
            envRel := by rw [henv1]; exact hrel.envRel
            allSmall := by rw [henv1]; exact hrel.allSmall
            refNoHeap := by rw [hheap1]; exact hrel.refNoHeap
            refNoSlow := by rw [hsc1]; exact hrel.refNoSlow
            refNoAlloc := by rw [halloc1]; exact hrel.refNoAlloc
            refNoDup := by rw [hdup1]; exact hrel.refNoDup
            refNoDrop := by rw [hdrop1]; exact hrel.refNoDrop
            fastNoCheck := hrel.fastNoCheck
            fastNoSlow := hrel.fastNoSlow
            fastNoDup := hrel.fastNoDup
            fastNoDrop := hrel.fastNoDrop
            fastNoAlloc := hrel.fastNoAlloc
            traceBitId := by
              rw [htr1, List.map_append, hrel.traceBitId, hw]
              rfl
            traceInI64 := by
              intro x hx
              rw [htr1, List.mem_append] at hx
              cases hx with
              | inl h => exact hrel.traceInI64 x h
              | inr h =>
                simp only [List.mem_singleton] at h
                subst h
                exact hinVal }

/-- Initial states satisfy `StateRel [] initRefState initFastState`. -/
theorem init_stateRel : StateRel [] initRefState initFastState :=
  { envValid := fun _ _ h => by simp [alistGet] at h
    envRel := fun _ _ h => by simp [alistGet] at h
    allSmall := fun _ _ h => by simp [initRefState, alistGet] at h
    refNoHeap := rfl
    refNoSlow := rfl
    refNoAlloc := rfl
    refNoDup := rfl
    refNoDrop := rfl
    fastNoCheck := rfl
    fastNoSlow := rfl
    fastNoDup := rfl
    fastNoDrop := rfl
    fastNoAlloc := rfl
    traceBitId := rfl
    traceInI64 := fun _ h => by simp [initRefState] at h }

/-- Theorem 31 (End-to-End Observable Bit-Identity & Zero-Slowpath / Zero-Drop Guarantee):
    Any program `prog` passing `checkStmt [] prog = some γ'` executes to completion on both
    the reference BigInt+Perceus machine and the raw unboxed `Word64` machine with:
    1. Exact bit-identical observable output traces (`fS'.trace = rS'.trace.map ofInt64`
       and `fS'.trace.map toInt64 = rS'.trace`),
    2. ZERO `s1_int_*_slow` checks or calls on the fast path (`fS'.slowChecks = 0 ∧ fS'.slowCalls = 0`),
    3. ZERO `s1_int_dup` / `s1_int_drop` RC ops (`fS'.rcDups = 0 ∧ fS'.rcDrops = 0`), and
    4. ZERO BigInt heap allocations (`rS'.heap.liveCount = 0 ∧ rS'.heapAllocs = 0 ∧ fS'.heapAllocs = 0`). -/
theorem end_to_end_bit_identical_zero_slow_zero_drop {prog : Stmt} {γ' : StaticEnv}
    (hc : checkStmt [] prog = some γ') :
    ∃ rS' fS',
      evalStmtRef initRefState prog = some rS' ∧
      evalStmtFast initFastState prog = some fS' ∧
      fS'.trace = rS'.trace.map ofInt64 ∧
      fS'.trace.map toInt64 = rS'.trace ∧
      fS'.slowChecks = 0 ∧
      fS'.slowCalls = 0 ∧
      fS'.rcDups = 0 ∧
      fS'.rcDrops = 0 ∧
      fS'.heapAllocs = 0 ∧
      rS'.slowCalls = 0 ∧
      rS'.heap.liveCount = 0 ∧
      rS'.rcDrops = 0 := by
  obtain ⟨rS', fS', hr, hf, hrel⟩ := checkStmt_sound_simulation init_stateRel hc
  have hmapBack : fS'.trace.map toInt64 = rS'.trace := by
    rw [hrel.traceBitId, List.map_map]
    have hcomp : ∀ l : List Int, (∀ x ∈ l, inI64 x) → l.map (toInt64 ∘ ofInt64) = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.map, Function.comp_apply]
        rw [toInt64_ofInt64 a (hl a (List.Mem.head _))]
        rw [ih (fun x hx => hl x (List.Mem.tail _ hx))]
    exact hcomp rS'.trace hrel.traceInI64
  exact ⟨rS', fS', hr, hf, hrel.traceBitId, hmapBack,
    hrel.fastNoCheck, hrel.fastNoSlow, hrel.fastNoDup, hrel.fastNoDrop, hrel.fastNoAlloc,
    hrel.refNoSlow, hrel.refNoHeap, hrel.refNoDrop⟩

/-- Theorem 32 (Drop Elision Soundness for Narrowed i64 Variables):
    Dropping any variable proven in `γ` never touches the BigInt heap or increments `rcDrops`. -/
theorem elide_drop_sound_for_narrowed {γ : StaticEnv} {rS : RefState} {fS : FastState}
    {v : Var} (hrel : StateRel γ rS fS) :
    ∃ rS', evalStmtRef rS (.drop v) = some rS' ∧
      rS'.heap = rS.heap ∧ rS'.rcDrops = rS.rcDrops := by
  cases hgv : alistGet rS.env v with
  | none =>
    exact ⟨rS, by simp [evalStmtRef, hgv], rfl, rfl⟩
  | some rv =>
    obtain ⟨w, rfl⟩ := hrel.allSmall v rv hgv
    exact ⟨{ rS with env := alistDel rS.env v },
           by simp [evalStmtRef, hgv, dropRefVal], rfl, rfl⟩

/-! ============================================================================
    Section 6: Negative-Control Counterexample & Impossibility Theorems (`¬ ...`)
    ============================================================================ -/

/-- Theorem 33 (Negative Control — `I64_MAX + 1` Overflows & Wraps):
    `I64_MAX + 1` is NOT in `i64`; raw 64-bit machine addition silently wraps to `I64_MIN`
    (`≠ I64_MAX + 1`), and `ivAdd` strictly rejects it (`= none`). -/
theorem neg_i64_max_add_one_overflows :
    ¬ inI64 (I64_MAX + 1) ∧
    ofInt64 I64_MAX + ofInt64 1 = ofInt64 I64_MIN ∧
    toInt64 (ofInt64 I64_MAX + ofInt64 1) ≠ I64_MAX + 1 ∧
    ivAdd ⟨I64_MAX, I64_MAX⟩ ⟨1, 1⟩ = none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold inI64 I64_MAX; omega
  · decide
  · decide
  · decide

/-- Theorem 34 (Negative Control — `I64_MIN - 1` Underflows & Wraps):
    `I64_MIN - 1` is NOT in `i64`; raw 64-bit machine subtraction wraps to `I64_MAX`,
    and `ivSub` strictly rejects it (`= none`). -/
theorem neg_i64_min_sub_one_overflows :
    ¬ inI64 (I64_MIN - 1) ∧
    ofInt64 I64_MIN - ofInt64 1 = ofInt64 I64_MAX ∧
    toInt64 (ofInt64 I64_MIN - ofInt64 1) ≠ I64_MIN - 1 ∧
    ivSub ⟨I64_MIN, I64_MIN⟩ ⟨1, 1⟩ = none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold inI64 I64_MIN; omega
  · decide
  · decide
  · decide

/-- Theorem 35 (Negative Control — `-I64_MIN` Overflows Two's-Complement):
    `-I64_MIN` is NOT in `i64`; raw 64-bit machine negation returns `I64_MIN` itself,
    and `ivNeg` strictly rejects it (`= none`). -/
theorem neg_i64_min_neg_overflows :
    ¬ inI64 (-I64_MIN) ∧
    -ofInt64 I64_MIN = ofInt64 I64_MIN ∧
    toInt64 (-ofInt64 I64_MIN) ≠ -I64_MIN ∧
    ivNeg ⟨I64_MIN, I64_MIN⟩ = none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold inI64 I64_MIN I64_MAX; omega
  · decide
  · decide
  · decide

/-- Theorem 36 (Negative Control — `2^32 * 2^32` Multiplication Overflows to 0):
    `2^32 * 2^32 = 2^64` is NOT in `i64`; raw machine 64-bit multiplication wraps to `0`,
    and `ivMul` strictly rejects `[0..=2^32] * [0..=2^32]`. -/
theorem neg_mul_2p32_overflows :
    ¬ inI64 (4294967296 * 4294967296) ∧
    toInt64 (ofInt64 4294967296 * ofInt64 4294967296) = 0 ∧
    toInt64 (ofInt64 4294967296 * ofInt64 4294967296) ≠ 4294967296 * 4294967296 ∧
    ivMul ⟨0, 4294967296⟩ ⟨0, 4294967296⟩ = none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold inI64 I64_MAX; omega
  · decide
  · decide
  · decide

/-- Theorem 37 (Negative Control — Unchecked Overflow Rejected vs. Branch-Narrowed Accepted):
    Without a narrowing guard, `x := x + 1` on `x ∈ [0..=I64_MAX]` is rejected (`= none`),
    whereas inside `if x < I64_MAX then x := x + 1 else skip` it is accepted and proven safe! -/
theorem neg_unchecked_add_rejected_vs_narrowed_accepted :
    checkStmt [(0, ⟨0, I64_MAX⟩)] (.assign 0 (.binop .add (.var 0) (.lit 1))) = none ∧
    (checkStmt [(0, ⟨0, I64_MAX⟩)]
      (.ite ⟨0, .lt, I64_MAX⟩ (.assign 0 (.binop .add (.var 0) (.lit 1))) .skip)).isSome = true := by
  constructor <;> decide

/-- Theorem 38 (Negative Control — Eliding `s1_int_drop` Without i64 Narrowing Leaks BigInt Heap):
    When `I64_MAX + 1` overflows into a heap-allocated `.big` cell via `s1_int_add_slow`,
    the reference runtime incurs `slowCalls = 1`, `heapAllocs = 1`, `liveCount = 1 ≠ 0`;
    omitting `s1_int_drop` leaves the heap cell leaked (`liveCount = 1`), whereas executing
    `drop` frees it (`liveCount = 0`, `rcDrops = 1`). Thus drop elision strictly requires
    the static `i64` interval proof! -/
theorem neg_bigint_drop_elision_leaks_heap :
    ∃ rS_leak rS_freed,
      evalStmtRef initRefState (.assign 0 (.binop .add (.lit I64_MAX) (.lit 1))) = some rS_leak ∧
      rS_leak.slowCalls = 1 ∧
      rS_leak.heapAllocs = 1 ∧
      rS_leak.heap.liveCount = 1 ∧
      rS_leak.heap.liveCount ≠ 0 ∧
      evalStmtRef rS_leak (.drop 0) = some rS_freed ∧
      rS_freed.heap.liveCount = 0 ∧
      rS_freed.rcDrops = 1 := by
  refine ⟨_, _, rfl, rfl, rfl, rfl, by decide, rfl, rfl, rfl⟩

/-! ============================================================================
    Section 7: Concrete End-to-End Verified Program Witness & Audit
    ============================================================================ -/

/-- Concrete multi-feature program exercising:
    1. Constant initialization (`x := 420`),
    2. Branch-guard narrowing (`if x < 500 then x := (x + 80) * 2 - 10 else x := -x`),
    3. Bounded loop induction-variable narrowing (`for i in 0..5: emit (x + i * 3)`),
    4. Explicit `drop` of narrowed variables (elided with zero heap/RC cost). -/
def verifiedNarrowedProgram : Stmt :=
  .seq (.assign 0 (.lit 420))
  (.seq (.ite ⟨0, .lt, 500⟩
          (.assign 0 (.binop .sub (.binop .mul (.binop .add (.var 0) (.lit 80)) (.lit 2)) (.lit 10)))
          (.assign 0 (.unop .neg (.var 0))))
  (.seq (.forRange 1 0 5
          (.emit (.binop .add (.var 0) (.binop .mul (.var 1) (.lit 3)))))
        (.drop 0)))

/-- Theorem 39 (End-to-End Verified Program Witness):
    `verifiedNarrowedProgram` passes static interval narrowing (`checkStmt []`),
    so by `end_to_end_bit_identical_zero_slow_zero_drop` it executes bit-identically
    to the exact BigInt trace `[990, 993, 996, 999, 1002]` with `slowChecks = 0`,
    `slowCalls = 0`, `rcDups = 0`, `rcDrops = 0`, `heapAllocs = 0`. -/
theorem verified_narrowed_program_end_to_end :
    (checkStmt [] verifiedNarrowedProgram).isSome = true ∧
    ∃ rS' fS',
      evalStmtRef initRefState verifiedNarrowedProgram = some rS' ∧
      evalStmtFast initFastState verifiedNarrowedProgram = some fS' ∧
      rS'.trace = [990, 993, 996, 999, 1002] ∧
      fS'.trace = [990, 993, 996, 999, 1002].map ofInt64 ∧
      fS'.slowChecks = 0 ∧
      fS'.slowCalls = 0 ∧
      fS'.rcDups = 0 ∧
      fS'.rcDrops = 0 ∧
      fS'.heapAllocs = 0 ∧
      rS'.heap.liveCount = 0 := by
  constructor
  · decide
  · refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms toInt64_ofInt64
#print axioms bitvec_add_exact
#print axioms bitvec_sub_exact
#print axioms bitvec_mul_exact
#print axioms bitvec_neg_exact
#print axioms bitvec_cmp_exact
#print axioms ivAdd_sound
#print axioms ivSub_sound
#print axioms ivMul_sound
#print axioms ivNeg_sound
#print axioms narrowCmpTrue_sound
#print axioms narrowCmpFalse_sound
#print axioms forRange_indvar_narrow_sound
#print axioms checkExpr_sound_bit_identical
#print axioms checkStmt_sound_simulation
#print axioms end_to_end_bit_identical_zero_slow_zero_drop
#print axioms elide_drop_sound_for_narrowed
#print axioms neg_i64_max_add_one_overflows
#print axioms neg_i64_min_sub_one_overflows
#print axioms neg_i64_min_neg_overflows
#print axioms neg_mul_2p32_overflows
#print axioms neg_unchecked_add_rejected_vs_narrowed_accepted
#print axioms neg_bigint_drop_elision_leaks_heap
#print axioms verified_narrowed_program_end_to_end

end ZedVerify.BeyondPerceusUnboxedI64RangeNarrowSound
