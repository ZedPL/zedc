/-
  Wave 88 — Wasm32 Checked 64-Bit Integer Overflow, BigInt Promotion,
  IEEE-754 NaN / -0.0 Equality, and Bump/Freelist RC Safety Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Audit Target: CLAUDE_AUDIT C61
  Module: verify/lean/Wasm32CheckedIntOverflowSound.lean

  Standalone zero-trust Lean 4.36 formalization (Init/core only, no Mathlib)
  proving end-to-end soundness of Zed's Wasm32 runtime remediation for C61:

    1. Signed 64-Bit Integer (`i64`) Domain & Wrapping Semantics:
       Formalizes `I64_MIN = -2^63`, `I64_MAX = 2^63 - 1`, `I64_MOD = 2^64`,
       and `wrapI64` (two's-complement modulo-`2^64` reduction), proving range
       closure, identity inside `[I64_MIN, I64_MAX]`, and strict divergence
       outside `[I64_MIN, I64_MAX]`.
    2. Checked `i64` Overflow Detection & BigInt Promotion:
       Proves that overflow guards (`addOverflowsI64`, `subOverflowsI64`,
       `mulOverflowsI64`, `negOverflowsI64`, `divSOverflowsI64`) trigger
       exact `ZedInt.big` promotion before any `2^64` wrap-around occurs,
       while in-range operations stay unboxed in `ZedInt.i64`.
    3. Exact Arbitrary-Precision Factorial (`fact(25)`):
       Proves `∀ n, (factZed n).toInt = (mathFact n : Int)`, that `fact(20)`
       remains unboxed `i64`, `fact(21)` triggers BigInt promotion, and
       `fact(25) = 15511210043330985984000000` is exact, whereas unguarded
       wrapping `factWrapI64` silently wraps modulo `2^64`.
    4. IEEE-754 `f64` NaN and `-0.0` Equality Soundness:
       Proves `ieeeEq` and deep array equality `arrEqF64` satisfy NaN
       irreflexivity (`NaN ≠ NaN` for all quiet/signaling payloads), signed
       zero equivalence (`+0.0 == -0.0`), and symmetry, refuting raw-bit
       `i64.eq` reinterpretation.
    5. Wasm32 Linear-Memory Bump + Freelist RC Safety:
       Proves `HeapWF` (bounds, monotonic non-overlapping block placement,
       exact live/freelist RC partition, freelist uniqueness) is preserved
       by `rcInc`, `rcDrop`, and `allocBlock`, guaranteeing zero live-object
       aliasing, double-free rejection, and bounded `bumpPtr` under reuse.
    6. Fail-Closed Negative-Control Refutations & Executable Witnesses:
       Includes 10 concrete negative-control refutation theorems (`¬ ...`)
       — including 6 proving silent `2^64` wrap-around without overflow
       guards — and 8 executable `rfl`/`decide` witnesses.

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Wasm32CheckedIntOverflowSound.lean
-/

namespace ZedVerify.Wasm32CheckedIntOverflowSound

/-! ## Section 1: Signed 64-Bit Integer (`i64`) Domain & Wrapping Arithmetic -/

def I64_MOD : Int := 18446744073709551616
def I64_HALF : Int := 9223372036854775808
def I64_MIN : Int := -9223372036854775808
def I64_MAX : Int := 9223372036854775807

def inI64Range (x : Int) : Prop :=
  I64_MIN ≤ x ∧ x ≤ I64_MAX

instance (x : Int) : Decidable (inI64Range x) :=
  inferInstanceAs (Decidable (I64_MIN ≤ x ∧ x ≤ I64_MAX))

def inI64RangeBool (x : Int) : Bool :=
  decide (inI64Range x)

/-- Two's-complement modulo-`2^64` wrapping reduction into `[I64_MIN, I64_MAX]`. -/
def wrapI64 (x : Int) : Int :=
  ((x + I64_HALF) % I64_MOD) - I64_HALF

/-- Unguarded Wasm32 `i64.add` (wrapping modulo `2^64`). -/
def i64AddWrap (a b : Int) : Int := wrapI64 (a + b)

/-- Unguarded Wasm32 `i64.sub` (wrapping modulo `2^64`). -/
def i64SubWrap (a b : Int) : Int := wrapI64 (a - b)

/-- Unguarded Wasm32 `i64.mul` (wrapping modulo `2^64`). -/
def i64MulWrap (a b : Int) : Int := wrapI64 (a * b)

/-- Unguarded Wasm32 `i64` negation (`0 - a` wrapping modulo `2^64`). -/
def i64NegWrap (a : Int) : Int := wrapI64 (-a)

/-- Unguarded Wasm32 `i64.div_s` modeling silent wrap on `I64_MIN / -1`. -/
def i64DivSWrap (a b : Int) : Int :=
  if b == 0 then 0 else wrapI64 (Int.tdiv a b)

theorem inI64RangeBool_eq_true_iff (x : Int) :
    inI64RangeBool x = true ↔ inI64Range x := by
  simp [inI64RangeBool]

theorem inI64RangeBool_eq_false_iff (x : Int) :
    inI64RangeBool x = false ↔ ¬ inI64Range x := by
  simp [inI64RangeBool]

theorem wrapI64_in_range (x : Int) : inI64Range (wrapI64 x) := by
  unfold inI64Range wrapI64 I64_MIN I64_MAX I64_HALF I64_MOD
  have hpos : (0 : Int) < 18446744073709551616 := by decide
  have hge : 0 ≤ (x + 9223372036854775808) % 18446744073709551616 :=
    Int.emod_nonneg _ (Int.ne_of_gt hpos)
  have hlt : (x + 9223372036854775808) % 18446744073709551616 < 18446744073709551616 :=
    Int.emod_lt_of_pos _ hpos
  omega

theorem wrapI64_eq_self_of_in_range (x : Int) (hx : inI64Range x) :
    wrapI64 x = x := by
  unfold inI64Range at hx
  unfold wrapI64 I64_HALF I64_MOD
  unfold I64_MIN I64_MAX at hx
  have hlo : 0 ≤ x + 9223372036854775808 := by omega
  have hhi : x + 9223372036854775808 < 18446744073709551616 := by omega
  have hmod : (x + 9223372036854775808) % 18446744073709551616 = x + 9223372036854775808 :=
    Int.emod_eq_of_lt hlo hhi
  omega

theorem wrapI64_ne_self_of_not_in_range (x : Int) (hx : ¬ inI64Range x) :
    wrapI64 x ≠ x := by
  intro heq
  apply hx
  rw [← heq]
  exact wrapI64_in_range x

theorem wrapI64_eq_self_iff (x : Int) :
    wrapI64 x = x ↔ inI64Range x := by
  constructor
  · intro heq
    rw [← heq]
    exact wrapI64_in_range x
  · exact wrapI64_eq_self_of_in_range x

theorem wrapI64_idempotent (x : Int) :
    wrapI64 (wrapI64 x) = wrapI64 x :=
  wrapI64_eq_self_of_in_range (wrapI64 x) (wrapI64_in_range x)

/-! ## Section 2: Checked `i64` Overflow Detection & BigInt Promotion (C61) -/

def addOverflowsI64 (a b : Int) : Bool := !inI64RangeBool (a + b)
def subOverflowsI64 (a b : Int) : Bool := !inI64RangeBool (a - b)
def mulOverflowsI64 (a b : Int) : Bool := !inI64RangeBool (a * b)
def negOverflowsI64 (a : Int) : Bool := !inI64RangeBool (-a)
def divSOverflowsI64 (a b : Int) : Bool := (a == I64_MIN) && (b == -1)

theorem addOverflowsI64_iff (a b : Int) :
    addOverflowsI64 a b = true ↔ ¬ inI64Range (a + b) := by
  simp [addOverflowsI64, inI64RangeBool]

theorem subOverflowsI64_iff (a b : Int) :
    subOverflowsI64 a b = true ↔ ¬ inI64Range (a - b) := by
  simp [subOverflowsI64, inI64RangeBool]

theorem mulOverflowsI64_iff (a b : Int) :
    mulOverflowsI64 a b = true ↔ ¬ inI64Range (a * b) := by
  simp [mulOverflowsI64, inI64RangeBool]

theorem negOverflowsI64_iff_min (a : Int) (ha : inI64Range a) :
    negOverflowsI64 a = true ↔ a = I64_MIN := by
  have h1 : negOverflowsI64 a = true ↔ ¬ inI64Range (-a) := by
    simp [negOverflowsI64, inI64RangeBool]
  rw [h1]
  unfold inI64Range I64_MIN I64_MAX at *
  omega

theorem addOverflowsI64_iff_wrap_differs (a b : Int) :
    addOverflowsI64 a b = true ↔ i64AddWrap a b ≠ a + b := by
  rw [addOverflowsI64_iff, i64AddWrap, ne_eq, wrapI64_eq_self_iff]

theorem subOverflowsI64_iff_wrap_differs (a b : Int) :
    subOverflowsI64 a b = true ↔ i64SubWrap a b ≠ a - b := by
  rw [subOverflowsI64_iff, i64SubWrap, ne_eq, wrapI64_eq_self_iff]

theorem mulOverflowsI64_iff_wrap_differs (a b : Int) :
    mulOverflowsI64 a b = true ↔ i64MulWrap a b ≠ a * b := by
  rw [mulOverflowsI64_iff, i64MulWrap, ne_eq, wrapI64_eq_self_iff]

/--
  Zed runtime integer value: unboxed signed 64-bit integer when within
  `[I64_MIN, I64_MAX]`, or heap-allocated arbitrary-precision `BigInt`
  promoted on overflow.
-/
inductive ZedInt where
  | i64 (val : Int) (h : inI64Range val)
  | big (val : Int)

def ZedInt.toInt : ZedInt → Int
  | .i64 v _ => v
  | .big v => v

def ZedInt.isBig : ZedInt → Bool
  | .i64 _ _ => false
  | .big _ => true

def ZedInt.ofInt (x : Int) : ZedInt :=
  if h : inI64Range x then .i64 x h else .big x

def checkedAdd (a b : ZedInt) : ZedInt :=
  ZedInt.ofInt (a.toInt + b.toInt)

def checkedSub (a b : ZedInt) : ZedInt :=
  ZedInt.ofInt (a.toInt - b.toInt)

def checkedMul (a b : ZedInt) : ZedInt :=
  ZedInt.ofInt (a.toInt * b.toInt)

def checkedNeg (a : ZedInt) : ZedInt :=
  ZedInt.ofInt (-a.toInt)

def checkedDivS (a b : ZedInt) : Option ZedInt :=
  if b.toInt = 0 then none else some (ZedInt.ofInt (Int.tdiv a.toInt b.toInt))

theorem ofInt_toInt (x : Int) : (ZedInt.ofInt x).toInt = x := by
  unfold ZedInt.ofInt
  split <;> rfl

theorem ofInt_isBig_iff (x : Int) :
    (ZedInt.ofInt x).isBig = true ↔ ¬ inI64Range x := by
  unfold ZedInt.ofInt
  split
  · next h => simp [ZedInt.isBig, h]
  · next h => simp [ZedInt.isBig, h]

theorem ofInt_isI64_iff (x : Int) :
    (ZedInt.ofInt x).isBig = false ↔ inI64Range x := by
  unfold ZedInt.ofInt
  split
  · next h => simp [ZedInt.isBig, h]
  · next h => simp [ZedInt.isBig, h]

theorem checkedAdd_exact (a b : ZedInt) :
    (checkedAdd a b).toInt = a.toInt + b.toInt :=
  ofInt_toInt (a.toInt + b.toInt)

theorem checkedSub_exact (a b : ZedInt) :
    (checkedSub a b).toInt = a.toInt - b.toInt :=
  ofInt_toInt (a.toInt - b.toInt)

theorem checkedMul_exact (a b : ZedInt) :
    (checkedMul a b).toInt = a.toInt * b.toInt :=
  ofInt_toInt (a.toInt * b.toInt)

theorem checkedNeg_exact (a : ZedInt) :
    (checkedNeg a).toInt = -a.toInt :=
  ofInt_toInt (-a.toInt)

theorem checkedDivS_none_iff_zero (a b : ZedInt) :
    checkedDivS a b = none ↔ b.toInt = 0 := by
  unfold checkedDivS
  split <;> simp_all

theorem checkedDivS_exact (a b : ZedInt) (hb : b.toInt ≠ 0) :
    ∃ r : ZedInt, checkedDivS a b = some r ∧ r.toInt = Int.tdiv a.toInt b.toInt := by
  refine ⟨ZedInt.ofInt (Int.tdiv a.toInt b.toInt), ?_, ofInt_toInt _⟩
  unfold checkedDivS
  simp [hb]

/-- Overflow detection triggers BigInt promotion before `2^64` wrap-around on addition. -/
theorem checkedAdd_promotes_before_wrap (a b : ZedInt)
    (hov : addOverflowsI64 a.toInt b.toInt = true) :
    (checkedAdd a b).isBig = true ∧
    (checkedAdd a b).toInt = a.toInt + b.toInt ∧
    (checkedAdd a b).toInt ≠ i64AddWrap a.toInt b.toInt := by
  have hnot : ¬ inI64Range (a.toInt + b.toInt) := (addOverflowsI64_iff _ _).mp hov
  refine ⟨(ofInt_isBig_iff _).mpr hnot, checkedAdd_exact a b, ?_⟩
  rw [checkedAdd_exact]
  exact Ne.symm (wrapI64_ne_self_of_not_in_range _ hnot)

/-- Overflow detection triggers BigInt promotion before `2^64` wrap-around on multiplication. -/
theorem checkedMul_promotes_before_wrap (a b : ZedInt)
    (hov : mulOverflowsI64 a.toInt b.toInt = true) :
    (checkedMul a b).isBig = true ∧
    (checkedMul a b).toInt = a.toInt * b.toInt ∧
    (checkedMul a b).toInt ≠ i64MulWrap a.toInt b.toInt := by
  have hnot : ¬ inI64Range (a.toInt * b.toInt) := (mulOverflowsI64_iff _ _).mp hov
  refine ⟨(ofInt_isBig_iff _).mpr hnot, checkedMul_exact a b, ?_⟩
  rw [checkedMul_exact]
  exact Ne.symm (wrapI64_ne_self_of_not_in_range _ hnot)

/-- `I64_MIN / -1` promotes to BigInt `+2^63` instead of trapping or wrapping to `I64_MIN`. -/
theorem checkedDivS_min_neg_one_promotes :
    ∃ r : ZedInt,
      checkedDivS (ZedInt.ofInt I64_MIN) (ZedInt.ofInt (-1)) = some r ∧
      r.isBig = true ∧
      r.toInt = I64_HALF := by
  refine ⟨ZedInt.ofInt I64_HALF, ?_, ?_, ofInt_toInt I64_HALF⟩
  · unfold checkedDivS
    have h1 : (ZedInt.ofInt (-1)).toInt = -1 := ofInt_toInt (-1)
    have h2 : (ZedInt.ofInt I64_MIN).toInt = I64_MIN := ofInt_toInt I64_MIN
    rw [h1, h2]
    have hne : (-1 : Int) ≠ 0 := by decide
    simp only [hne, ↓reduceIte]
    have hdiv : Int.tdiv I64_MIN (-1) = I64_HALF := by decide
    rw [hdiv]
  · rw [ofInt_isBig_iff]
    unfold inI64Range I64_HALF I64_MIN I64_MAX
    omega

/-- In-range checked operations stay unboxed `i64` (zero heap allocation fast path). -/
theorem checkedMul_unboxed_fastpath (a b : ZedInt)
    (hin : inI64Range (a.toInt * b.toInt)) :
    (checkedMul a b).isBig = false ∧
    (checkedMul a b).toInt = i64MulWrap a.toInt b.toInt := by
  refine ⟨(ofInt_isI64_iff _).mpr hin, ?_⟩
  rw [checkedMul_exact, i64MulWrap, wrapI64_eq_self_of_in_range _ hin]

/-! ## Section 3: Exact `fact(25)` & Checked vs Wrapping Factorial Soundness -/

def mathFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * mathFact n

def factZed : Nat → ZedInt
  | 0 => ZedInt.ofInt 1
  | n + 1 => checkedMul (ZedInt.ofInt (n + 1 : Int)) (factZed n)

def factWrapI64 : Nat → Int
  | 0 => 1
  | n + 1 => i64MulWrap (n + 1 : Int) (factWrapI64 n)

theorem factZed_exact : ∀ n : Nat, (factZed n).toInt = (mathFact n : Int)
  | 0 => by
      simp [factZed, mathFact, ofInt_toInt]
  | n + 1 => by
      simp only [factZed, mathFact, checkedMul_exact, ofInt_toInt]
      rw [factZed_exact n, Int.natCast_mul, Int.natCast_add]
      rfl

theorem factZed_isBig_iff (n : Nat) :
    (factZed n).isBig = true ↔ ¬ inI64Range (mathFact n : Int) := by
  cases n with
  | zero =>
      simp only [factZed, mathFact, ofInt_isBig_iff]
      rfl
  | succ k =>
      simp only [factZed, checkedMul, ofInt_isBig_iff, ofInt_toInt]
      rw [factZed_exact k]
      have hmul : ((k : Int) + 1) * (mathFact k : Int) = (mathFact (k + 1) : Int) := by
        simp [mathFact, Int.natCast_mul, Int.natCast_add]
      rw [hmul]

theorem factWrapI64_in_range : ∀ n : Nat, inI64Range (factWrapI64 n)
  | 0 => by
      unfold factWrapI64 inI64Range I64_MIN I64_MAX
      omega
  | n + 1 => wrapI64_in_range _

theorem fact20_stays_unboxed_i64 :
    (factZed 20).isBig = false ∧ (factZed 20).toInt = 2432902008176640000 := by
  have hm : mathFact 20 = 2432902008176640000 := rfl
  constructor
  · cases hb : (factZed 20).isBig
    · rfl
    · have hnot := (factZed_isBig_iff 20).mp hb
      rw [hm] at hnot
      exfalso
      apply hnot
      unfold inI64Range I64_MIN I64_MAX
      omega
  · rw [factZed_exact, hm]; rfl

theorem fact21_triggers_bigint_promotion :
    (factZed 21).isBig = true ∧ (factZed 21).toInt = 51090942171709440000 := by
  have hm : mathFact 21 = 51090942171709440000 := rfl
  constructor
  · rw [factZed_isBig_iff, hm]
    unfold inI64Range I64_MIN I64_MAX
    omega
  · rw [factZed_exact, hm]; rfl

theorem fact25_exact_bigint :
    (factZed 25).isBig = true ∧ (factZed 25).toInt = 15511210043330985984000000 := by
  have hm : mathFact 25 = 15511210043330985984000000 := rfl
  constructor
  · rw [factZed_isBig_iff, hm]
    unfold inI64Range I64_MIN I64_MAX
    omega
  · rw [factZed_exact, hm]; rfl

/-! ## Section 4: IEEE-754 `f64` NaN and `-0.0` Equality Soundness (C61) -/

/--
  Structured IEEE-754 binary64 bit representation (`sign`, 11-bit `exp`,
  52-bit `frac`) for zero-trust verification of `f64.eq` vs raw `i64.eq`.
-/
structure F64Bits where
  sign : Bool
  exp  : Nat
  frac : Nat
deriving DecidableEq, Repr

def F64Bits.posZero : F64Bits := ⟨false, 0, 0⟩
def F64Bits.negZero : F64Bits := ⟨true, 0, 0⟩
def F64Bits.qNaN : F64Bits := ⟨false, 2047, 2251799813685248⟩
def F64Bits.sNaN : F64Bits := ⟨false, 2047, 1⟩
def F64Bits.posInf : F64Bits := ⟨false, 2047, 0⟩
def F64Bits.negInf : F64Bits := ⟨true, 2047, 0⟩
def F64Bits.one : F64Bits := ⟨false, 1023, 0⟩

def F64Bits.isNaN (x : F64Bits) : Bool :=
  x.exp == 2047 && x.frac != 0

def F64Bits.isZero (x : F64Bits) : Bool :=
  x.exp == 0 && x.frac == 0

/-- Spec-compliant IEEE-754 `f64.eq` semantics (used by C61 `s1_arr_eq_f64`). -/
def F64Bits.ieeeEq (x y : F64Bits) : Bool :=
  if x.isNaN || y.isNaN then false
  else if x.isZero && y.isZero then true
  else x == y

/-- Buggy raw-bit `i64.eq` reinterpretation on `f64` words (pre-C61 bug). -/
def F64Bits.rawBitEq (x y : F64Bits) : Bool :=
  x == y

def arrEqF64 : List F64Bits → List F64Bits → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.ieeeEq y && arrEqF64 xs ys
  | _, _ => false

def arrEqRawBits : List F64Bits → List F64Bits → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.rawBitEq y && arrEqRawBits xs ys
  | _, _ => false

theorem ieeeEq_nan_left (x y : F64Bits) (hx : x.isNaN = true) :
    x.ieeeEq y = false := by
  simp [F64Bits.ieeeEq, hx]

theorem ieeeEq_nan_right (x y : F64Bits) (hy : y.isNaN = true) :
    x.ieeeEq y = false := by
  simp [F64Bits.ieeeEq, hy]

theorem ieeeEq_nan_irrefl (x : F64Bits) (hx : x.isNaN = true) :
    x.ieeeEq x = false :=
  ieeeEq_nan_left x x hx

theorem ieeeEq_posZero_negZero :
    F64Bits.posZero.ieeeEq F64Bits.negZero = true := by
  rfl

theorem ieeeEq_negZero_posZero :
    F64Bits.negZero.ieeeEq F64Bits.posZero = true := by
  rfl

theorem ieeeEq_symm (x y : F64Bits) : x.ieeeEq y = y.ieeeEq x := by
  unfold F64Bits.ieeeEq
  cases hx : x.isNaN <;> cases hy : y.isNaN <;> simp
  cases hzx : x.isZero <;> cases hzy : y.isZero <;> simp
  all_goals
    by_cases h : x = y
    · subst h; rfl
    · have hne : y ≠ x := fun hyx => h hyx.symm
      simp [BEq.beq, h, hne]

theorem ieeeEq_refl_non_nan (x : F64Bits) (hx : x.isNaN = false) :
    x.ieeeEq x = true := by
  unfold F64Bits.ieeeEq
  simp [hx]

theorem arrEqF64_symm : ∀ xs ys : List F64Bits, arrEqF64 xs ys = arrEqF64 ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
      simp only [arrEqF64, ieeeEq_symm x y, arrEqF64_symm xs ys]

theorem arrEqF64_signed_zero_equiv :
    arrEqF64 [F64Bits.posZero, F64Bits.one] [F64Bits.negZero, F64Bits.one] = true := by
  rfl

theorem arrEqF64_nan_irrefl :
    arrEqF64 [F64Bits.one, F64Bits.qNaN] [F64Bits.one, F64Bits.qNaN] = false := by
  rfl

/-! ## Section 5: Wasm32 Linear-Memory Bump + Freelist RC Safety Soundness (C61) -/

structure Block where
  addr       : Nat
  size       : Nat
  rc         : Nat
  inFreelist : Bool
deriving DecidableEq, Repr

structure Heap where
  bumpPtr  : Nat
  memLimit : Nat
  blocks   : List Block
  freelist : List Nat
deriving DecidableEq, Repr

/-- Pop the first freelist slot whose block has exact matching `size`. -/
def popMatching (blocks : List Block) (sz : Nat) : List Nat → Option (Nat × List Nat)
  | [] => none
  | idx :: rest =>
      match blocks[idx]? with
      | some b =>
          if b.size == sz then some (idx, rest)
          else
            match popMatching blocks sz rest with
            | some (found, rest') => some (found, idx :: rest')
            | none => none
      | none => none

/-- Empty Wasm32 linear-memory heap starting at `base` with upper bound `limit`. -/
def Heap.empty (base limit : Nat) : Heap :=
  { bumpPtr := base, memLimit := limit, blocks := [], freelist := [] }

/-- Guarded Perceus RC increment on a live block (`rc > 0`). -/
def rcInc (h : Heap) (idx : Nat) : Option Heap :=
  match h.blocks[idx]? with
  | some b =>
      if b.rc > 0 then
        some { h with blocks := h.blocks.set idx { b with rc := b.rc + 1 } }
      else
        none
  | none => none

/-- Guarded Perceus RC drop on a live block; reclaims to freelist when `rc` reaches `0`. -/
def rcDrop (h : Heap) (idx : Nat) : Option Heap :=
  match h.blocks[idx]? with
  | some b =>
      if b.rc == 0 then
        none
      else if b.rc == 1 then
        some {
          h with
          blocks := h.blocks.set idx { b with rc := 0, inFreelist := true }
          freelist := idx :: h.freelist
        }
      else
        some {
          h with
          blocks := h.blocks.set idx { b with rc := b.rc - 1 }
        }
  | none => none

/--
  Guarded Wasm32 allocator: reuses a matching freelist block in O(1) without
  advancing `bumpPtr`, or falls back to bounds-checked bump allocation.
-/
def allocBlock (h : Heap) (sz : Nat) : Option (Nat × Heap) :=
  if sz == 0 then
    none
  else
    match popMatching h.blocks sz h.freelist with
    | some (idx, rest) =>
        match h.blocks[idx]? with
        | some b =>
            some (idx, {
              h with
              blocks := h.blocks.set idx { b with rc := 1, inFreelist := false }
              freelist := rest
            })
        | none => none
    | none =>
        if h.bumpPtr + sz ≤ h.memLimit then
          let idx := h.blocks.length
          let blk : Block := { addr := h.bumpPtr, size := sz, rc := 1, inFreelist := false }
          some (idx, {
            h with
            bumpPtr := h.bumpPtr + sz
            blocks := h.blocks ++ [blk]
          })
        else
          none

/-- Structural well-formedness invariant for the Wasm32 bump/freelist RC heap. -/
structure HeapWF (h : Heap) : Prop where
  bumpLeLimit : h.bumpPtr ≤ h.memLimit
  blocksInBounds : ∀ (i : Nat) (b : Block),
    h.blocks[i]? = some b → b.size > 0 ∧ b.addr + b.size ≤ h.bumpPtr
  blocksDisjoint : ∀ (i j : Nat) (bi bj : Block), i < j →
    h.blocks[i]? = some bi → h.blocks[j]? = some bj → bi.addr + bi.size ≤ bj.addr
  rcPartition : ∀ (i : Nat) (b : Block),
    h.blocks[i]? = some b → (b.rc = 0 ↔ b.inFreelist = true)
  freelistValid : ∀ (i : Nat), i ∈ h.freelist →
    ∃ (b : Block), h.blocks[i]? = some b ∧ b.rc = 0 ∧ b.inFreelist = true
  freelistNodup : h.freelist.Nodup
  freeInFreelist : ∀ (i : Nat) (b : Block),
    h.blocks[i]? = some b → b.inFreelist = true → i ∈ h.freelist

private theorem getElem?_set_eq {α : Type} (xs : List α) (i : Nat) (v : α)
    (hi : i < xs.length) : (xs.set i v)[i]? = some v := by
  simp [hi]

private theorem getElem?_set_ne {α : Type} (xs : List α) (i j : Nat) (v : α)
    (hne : j ≠ i) : (xs.set i v)[j]? = xs[j]? := by
  rw [List.getElem?_set_ne hne.symm]

private theorem popMatching_spec (blocks : List Block) (sz : Nat) :
    ∀ fl idx rest,
      fl.Nodup →
      popMatching blocks sz fl = some (idx, rest) →
      idx ∈ fl ∧
      rest.Nodup ∧
      idx ∉ rest ∧
      (∀ k, k ∈ rest → k ∈ fl ∧ k ≠ idx) ∧
      (∀ k, k ∈ fl → k ≠ idx → k ∈ rest) ∧
      (∃ b, blocks[idx]? = some b ∧ b.size = sz) := by
  intro fl
  induction fl with
  | nil =>
      intro idx rest _ hpop
      simp [popMatching] at hpop
  | cons hd tl ih =>
      intro idx rest hnodup hpop
      have ⟨hnotmem, hnodup_tl⟩ := List.nodup_cons.mp hnodup
      simp only [popMatching] at hpop
      cases hget : blocks[hd]? with
      | none =>
          rw [hget] at hpop
          simp at hpop
      | some b =>
          rw [hget] at hpop
          by_cases hsz : b.size == sz
          · simp only [hsz, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpop
            obtain ⟨rfl, rfl⟩ := hpop
            refine ⟨List.mem_cons_self, hnodup_tl, hnotmem, ?_, ?_, ⟨b, hget, beq_iff_eq.mp hsz⟩⟩
            · intro k hk
              refine ⟨List.mem_cons_of_mem _ hk, ?_⟩
              intro heq
              subst heq
              exact hnotmem hk
            · intro k hk hne
              rcases List.mem_cons.mp hk with rfl | hktl
              · exact absurd rfl hne
              · exact hktl
          · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hpop
            cases hrec : popMatching blocks sz tl with
            | none =>
                rw [hrec] at hpop
                simp at hpop
            | some pair =>
                rw [hrec] at hpop
                simp only [Option.some.injEq, Prod.mk.injEq] at hpop
                obtain ⟨rfl, rfl⟩ := hpop
                have ⟨hidx_tl, hrest_nd, hidx_not_rest, hrest_sub, htl_sub, hb⟩ :=
                  ih pair.1 pair.2 hnodup_tl hrec
                have hhd_ne_idx : hd ≠ pair.1 := by
                  intro heq
                  subst heq
                  exact hnotmem hidx_tl
                have hhd_not_rest : hd ∉ pair.2 := fun h => hnotmem (hrest_sub hd h).1
                refine ⟨List.mem_cons_of_mem _ hidx_tl,
                        List.nodup_cons.mpr ⟨hhd_not_rest, hrest_nd⟩,
                        ?_, ?_, ?_, hb⟩
                · intro hmem
                  rcases List.mem_cons.mp hmem with heq | hmem'
                  · exact hhd_ne_idx heq.symm
                  · exact hidx_not_rest hmem'
                · intro k hk
                  rcases List.mem_cons.mp hk with rfl | hk'
                  · exact ⟨List.mem_cons_self, hhd_ne_idx⟩
                  · exact ⟨List.mem_cons_of_mem _ (hrest_sub k hk').1, (hrest_sub k hk').2⟩
                · intro k hk hne
                  rcases List.mem_cons.mp hk with rfl | hktl
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (htl_sub k hktl hne)

theorem empty_heap_wf (base limit : Nat) (hbl : base ≤ limit) :
    HeapWF (Heap.empty base limit) := by
  refine ⟨hbl, ?_, ?_, ?_, ?_, List.nodup_nil, ?_⟩
  · intro i b h; simp [Heap.empty] at h
  · intro i j bi bj _ h; simp [Heap.empty] at h
  · intro i b h; simp [Heap.empty] at h
  · intro i h; simp [Heap.empty] at h
  · intro i b h; simp [Heap.empty] at h

/-- Any two distinct live blocks occupy strictly non-overlapping linear memory. -/
theorem wellFormed_live_blocks_disjoint (h : Heap) (hwf : HeapWF h)
    (i j : Nat) (bi bj : Block)
    (hne : i ≠ j)
    (hi : h.blocks[i]? = some bi)
    (hj : h.blocks[j]? = some bj) :
    bi.addr + bi.size ≤ bj.addr ∨ bj.addr + bj.size ≤ bi.addr := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl (hwf.blocksDisjoint i j bi bj hlt hi hj)
  · exact Or.inr (hwf.blocksDisjoint j i bj bi hgt hj hi)

/-- A live block (`rc > 0`) is never present in the freelist. -/
theorem wellFormed_live_not_in_freelist (h : Heap) (hwf : HeapWF h)
    (i : Nat) (b : Block) (hi : h.blocks[i]? = some b) (hrc : b.rc > 0) :
    i ∉ h.freelist := by
  intro hmem
  have ⟨b', hi', hrc0, _⟩ := hwf.freelistValid i hmem
  rw [hi] at hi'
  cases hi'
  omega

theorem rcInc_preserves_wf (h h' : Heap) (idx : Nat)
    (hwf : HeapWF h) (hstep : rcInc h idx = some h') :
    HeapWF h' := by
  unfold rcInc at hstep
  cases hget : h.blocks[idx]? with
  | none => rw [hget] at hstep; simp at hstep
  | some b =>
      rw [hget] at hstep
      by_cases hrc : b.rc > 0
      · simp only [hrc, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        have hlt : idx < h.blocks.length := (List.getElem?_eq_some_iff.mp hget).1
        have hbfree : b.inFreelist = false := by
          cases hf : b.inFreelist
          · rfl
          · have h0 := (hwf.rcPartition idx b hget).mpr hf
            omega
        refine ⟨hwf.bumpLeLimit, ?_, ?_, ?_, ?_, hwf.freelistNodup, ?_⟩
        · intro i bi hi
          by_cases heq : i = idx
          · subst i
            rw [getElem?_set_eq _ _ _ hlt] at hi
            cases hi
            exact hwf.blocksInBounds idx b hget
          · rw [getElem?_set_ne _ _ _ _ heq] at hi
            exact hwf.blocksInBounds i bi hi
        · intro i j bi bj hij hi hj
          have hi' : ∃ bi0, h.blocks[i]? = some bi0 ∧ bi0.addr = bi.addr ∧ bi0.size = bi.size := by
            by_cases heq : i = idx
            · subst i; rw [getElem?_set_eq _ _ _ hlt] at hi; cases hi; exact ⟨b, hget, rfl, rfl⟩
            · rw [getElem?_set_ne _ _ _ _ heq] at hi; exact ⟨bi, hi, rfl, rfl⟩
          have hj' : ∃ bj0, h.blocks[j]? = some bj0 ∧ bj0.addr = bj.addr ∧ bj0.size = bj.size := by
            by_cases heq : j = idx
            · subst j; rw [getElem?_set_eq _ _ _ hlt] at hj; cases hj; exact ⟨b, hget, rfl, rfl⟩
            · rw [getElem?_set_ne _ _ _ _ heq] at hj; exact ⟨bj, hj, rfl, rfl⟩
          obtain ⟨bi0, hgi0, ha0, hs0⟩ := hi'
          obtain ⟨bj0, hgj0, ha1, _⟩ := hj'
          have hd := hwf.blocksDisjoint i j bi0 bj0 hij hgi0 hgj0
          omega
        · intro i bi hi
          by_cases heq : i = idx
          · subst i
            rw [getElem?_set_eq _ _ _ hlt] at hi
            cases hi
            simp [hbfree]
          · rw [getElem?_set_ne _ _ _ _ heq] at hi
            exact hwf.rcPartition i bi hi
        · intro i hmem
          have hne : i ≠ idx := by
            intro heq; subst i
            exact wellFormed_live_not_in_freelist h hwf idx b hget hrc hmem
          obtain ⟨bi, hgi, h0, hf⟩ := hwf.freelistValid i hmem
          refine ⟨bi, ?_, h0, hf⟩
          rw [getElem?_set_ne _ _ _ _ hne]
          exact hgi
        · intro i bi hi hf
          by_cases heq : i = idx
          · subst i
            rw [getElem?_set_eq _ _ _ hlt] at hi
            cases hi
            simp [hbfree] at hf
          · rw [getElem?_set_ne _ _ _ _ heq] at hi
            exact hwf.freeInFreelist i bi hi hf
      · simp only [hrc, ↓reduceIte] at hstep
        cases hstep

theorem rcDrop_preserves_wf (h h' : Heap) (idx : Nat)
    (hwf : HeapWF h) (hstep : rcDrop h idx = some h') :
    HeapWF h' := by
  unfold rcDrop at hstep
  cases hget : h.blocks[idx]? with
  | none => rw [hget] at hstep; simp at hstep
  | some b =>
      rw [hget] at hstep
      by_cases hrc0 : b.rc == 0
      · simp only [hrc0, ↓reduceIte] at hstep
        cases hstep
      · have hrc_pos : b.rc > 0 := by
          have hne : b.rc ≠ 0 := fun h0 => hrc0 (beq_iff_eq.mpr h0)
          omega
        have hlt : idx < h.blocks.length := (List.getElem?_eq_some_iff.mp hget).1
        have hnot_in_fl : idx ∉ h.freelist :=
          wellFormed_live_not_in_freelist h hwf idx b hget hrc_pos
        have hbfree : b.inFreelist = false := by
          cases hf : b.inFreelist
          · rfl
          · have h0 := (hwf.rcPartition idx b hget).mpr hf
            omega
        by_cases hrc1 : b.rc == 1
        · simp only [hrc0, Bool.false_eq_true, ↓reduceIte, hrc1, Option.some.injEq] at hstep
          subst hstep
          refine ⟨hwf.bumpLeLimit, ?_, ?_, ?_, ?_, List.nodup_cons.mpr ⟨hnot_in_fl, hwf.freelistNodup⟩, ?_⟩
          · intro i bi hi
            by_cases heq : i = idx
            · subst i; rw [getElem?_set_eq _ _ _ hlt] at hi; cases hi
              exact hwf.blocksInBounds idx b hget
            · rw [getElem?_set_ne _ _ _ _ heq] at hi
              exact hwf.blocksInBounds i bi hi
          · intro i j bi bj hij hi hj
            have hi' : ∃ bi0, h.blocks[i]? = some bi0 ∧ bi0.addr = bi.addr ∧ bi0.size = bi.size := by
              by_cases heq : i = idx
              · subst i; rw [getElem?_set_eq _ _ _ hlt] at hi; cases hi; exact ⟨b, hget, rfl, rfl⟩
              · rw [getElem?_set_ne _ _ _ _ heq] at hi; exact ⟨bi, hi, rfl, rfl⟩
            have hj' : ∃ bj0, h.blocks[j]? = some bj0 ∧ bj0.addr = bj.addr ∧ bj0.size = bj.size := by
              by_cases heq : j = idx
              · subst j; rw [getElem?_set_eq _ _ _ hlt] at hj; cases hj; exact ⟨b, hget, rfl, rfl⟩
              · rw [getElem?_set_ne _ _ _ _ heq] at hj; exact ⟨bj, hj, rfl, rfl⟩
            obtain ⟨bi0, hgi0, ha0, hs0⟩ := hi'
            obtain ⟨bj0, hgj0, ha1, _⟩ := hj'
            have hd := hwf.blocksDisjoint i j bi0 bj0 hij hgi0 hgj0
            omega
          · intro i bi hi
            by_cases heq : i = idx
            · subst i; rw [getElem?_set_eq _ _ _ hlt] at hi; cases hi; simp
            · rw [getElem?_set_ne _ _ _ _ heq] at hi; exact hwf.rcPartition i bi hi
          · intro i hmem
            rcases List.mem_cons.mp hmem with rfl | hmem_tl
            · exact ⟨{ b with rc := 0, inFreelist := true }, getElem?_set_eq _ _ _ hlt, rfl, rfl⟩
            · have hne : i ≠ idx := fun heq => hnot_in_fl (heq ▸ hmem_tl)
              obtain ⟨bi, hgi, h0, hf⟩ := hwf.freelistValid i hmem_tl
              exact ⟨bi, by rw [getElem?_set_ne _ _ _ _ hne]; exact hgi, h0, hf⟩
          · intro i bi hi hf
            by_cases heq : i = idx
            · subst i; exact List.mem_cons_self
            · rw [getElem?_set_ne _ _ _ _ heq] at hi
              exact List.mem_cons_of_mem _ (hwf.freeInFreelist i bi hi hf)
        · simp only [hrc0, Bool.false_eq_true, ↓reduceIte, hrc1, Option.some.injEq] at hstep
          subst hstep
          have hrc_gt1 : b.rc - 1 ≠ 0 := by
            have hne1 : b.rc ≠ 1 := fun h1 => hrc1 (beq_iff_eq.mpr h1)
            omega
          refine ⟨hwf.bumpLeLimit, ?_, ?_, ?_, ?_, hwf.freelistNodup, ?_⟩
          · intro i bi hi
            by_cases heq : i = idx
            · subst i; rw [getElem?_set_eq _ _ _ hlt] at hi; cases hi
              exact hwf.blocksInBounds idx b hget
            · rw [getElem?_set_ne _ _ _ _ heq] at hi
              exact hwf.blocksInBounds i bi hi
          · intro i j bi bj hij hi hj
            have hi' : ∃ bi0, h.blocks[i]? = some bi0 ∧ bi0.addr = bi.addr ∧ bi0.size = bi.size := by
              by_cases heq : i = idx
              · subst i; rw [getElem?_set_eq _ _ _ hlt] at hi; cases hi; exact ⟨b, hget, rfl, rfl⟩
              · rw [getElem?_set_ne _ _ _ _ heq] at hi; exact ⟨bi, hi, rfl, rfl⟩
            have hj' : ∃ bj0, h.blocks[j]? = some bj0 ∧ bj0.addr = bj.addr ∧ bj0.size = bj.size := by
              by_cases heq : j = idx
              · subst j; rw [getElem?_set_eq _ _ _ hlt] at hj; cases hj; exact ⟨b, hget, rfl, rfl⟩
              · rw [getElem?_set_ne _ _ _ _ heq] at hj; exact ⟨bj, hj, rfl, rfl⟩
            obtain ⟨bi0, hgi0, ha0, hs0⟩ := hi'
            obtain ⟨bj0, hgj0, ha1, _⟩ := hj'
            have hd := hwf.blocksDisjoint i j bi0 bj0 hij hgi0 hgj0
            omega
          · intro i bi hi
            by_cases heq : i = idx
            · subst i; rw [getElem?_set_eq _ _ _ hlt] at hi; cases hi
              simp [hrc_gt1, hbfree]
            · rw [getElem?_set_ne _ _ _ _ heq] at hi; exact hwf.rcPartition i bi hi
          · intro i hmem
            have hne : i ≠ idx := fun heq => hnot_in_fl (heq ▸ hmem)
            obtain ⟨bi, hgi, h0, hf⟩ := hwf.freelistValid i hmem
            exact ⟨bi, by rw [getElem?_set_ne _ _ _ _ hne]; exact hgi, h0, hf⟩
          · intro i bi hi hf
            by_cases heq : i = idx
            · subst i; rw [getElem?_set_eq _ _ _ hlt] at hi; cases hi
              simp [hbfree] at hf
            · rw [getElem?_set_ne _ _ _ _ heq] at hi
              exact hwf.freeInFreelist i bi hi hf

/-- Dropping a freed block (`rc = 0`) is rejected by `rcDrop`, blocking double-free. -/
theorem rcDrop_blocks_double_free (h : Heap) (idx : Nat) (b : Block)
    (hget : h.blocks[idx]? = some b) (hrc0 : b.rc = 0) :
    rcDrop h idx = none := by
  simp [rcDrop, hget, hrc0]

theorem allocBlock_preserves_wf (h h' : Heap) (sz idx : Nat)
    (hwf : HeapWF h) (hstep : allocBlock h sz = some (idx, h')) :
    HeapWF h' ∧ ∃ b, h'.blocks[idx]? = some b ∧ b.rc = 1 ∧ b.size = sz := by
  unfold allocBlock at hstep
  by_cases hsz0 : sz == 0
  · simp only [hsz0, ↓reduceIte] at hstep; cases hstep
  · have hsz_pos : sz > 0 := by
      have hne : sz ≠ 0 := fun h0 => hsz0 (beq_iff_eq.mpr h0)
      omega
    simp only [hsz0, Bool.false_eq_true, ↓reduceIte] at hstep
    cases hpop : popMatching h.blocks sz h.freelist with
    | some pair =>
        have ⟨_, hrest_nd, _, hrest_sub, hfl_sub, ⟨b, hget, hbsz⟩⟩ :=
          popMatching_spec h.blocks sz h.freelist pair.1 pair.2 hwf.freelistNodup hpop
        simp only [hpop, hget, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        have hlt : pair.1 < h.blocks.length := (List.getElem?_eq_some_iff.mp hget).1
        refine ⟨⟨hwf.bumpLeLimit, ?_, ?_, ?_, ?_, hrest_nd, ?_⟩,
                ⟨{ b with rc := 1, inFreelist := false }, getElem?_set_eq _ _ _ hlt, rfl, hbsz⟩⟩
        · intro i bi hi
          by_cases heq : i = pair.1
          · subst heq; rw [getElem?_set_eq _ _ _ hlt] at hi; cases hi
            exact hwf.blocksInBounds pair.1 b hget
          · rw [getElem?_set_ne _ _ _ _ heq] at hi
            exact hwf.blocksInBounds i bi hi
        · intro i j bi bj hij hi hj
          have hi' : ∃ bi0, h.blocks[i]? = some bi0 ∧ bi0.addr = bi.addr ∧ bi0.size = bi.size := by
            by_cases heq : i = pair.1
            · subst heq; rw [getElem?_set_eq _ _ _ hlt] at hi; cases hi; exact ⟨b, hget, rfl, rfl⟩
            · rw [getElem?_set_ne _ _ _ _ heq] at hi; exact ⟨bi, hi, rfl, rfl⟩
          have hj' : ∃ bj0, h.blocks[j]? = some bj0 ∧ bj0.addr = bj.addr ∧ bj0.size = bj.size := by
            by_cases heq : j = pair.1
            · subst heq; rw [getElem?_set_eq _ _ _ hlt] at hj; cases hj; exact ⟨b, hget, rfl, rfl⟩
            · rw [getElem?_set_ne _ _ _ _ heq] at hj; exact ⟨bj, hj, rfl, rfl⟩
          obtain ⟨bi0, hgi0, ha0, hs0⟩ := hi'
          obtain ⟨bj0, hgj0, ha1, _⟩ := hj'
          have hd := hwf.blocksDisjoint i j bi0 bj0 hij hgi0 hgj0
          omega
        · intro i bi hi
          by_cases heq : i = pair.1
          · subst heq; rw [getElem?_set_eq _ _ _ hlt] at hi; cases hi; simp
          · rw [getElem?_set_ne _ _ _ _ heq] at hi; exact hwf.rcPartition i bi hi
        · intro i hmem
          have ⟨hmem_fl, hne⟩ := hrest_sub i hmem
          obtain ⟨bi, hgi, h0, hf⟩ := hwf.freelistValid i hmem_fl
          exact ⟨bi, by rw [getElem?_set_ne _ _ _ _ hne]; exact hgi, h0, hf⟩
        · intro i bi hi hf
          by_cases heq : i = pair.1
          · subst heq; rw [getElem?_set_eq _ _ _ hlt] at hi; cases hi; simp at hf
          · rw [getElem?_set_ne _ _ _ _ heq] at hi
            exact hfl_sub i (hwf.freeInFreelist i bi hi hf) heq
    | none =>
        rw [hpop] at hstep
        by_cases hfit : h.bumpPtr + sz ≤ h.memLimit
        · simp only [hfit, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, rfl⟩ := hstep
          let blk : Block := { addr := h.bumpPtr, size := sz, rc := 1, inFreelist := false }
          have hget_new : (h.blocks ++ [blk])[h.blocks.length]? = some blk := by
            simp
          refine ⟨⟨hfit, ?_, ?_, ?_, ?_, hwf.freelistNodup, ?_⟩, ⟨blk, hget_new, rfl, rfl⟩⟩
          · intro i bi hi
            by_cases hlt : i < h.blocks.length
            · rw [List.getElem?_append_left hlt] at hi
              have ⟨hs, hb⟩ := hwf.blocksInBounds i bi hi
              dsimp only
              omega
            · have hi' : i = h.blocks.length := by
                have hlen := (List.getElem?_eq_some_iff.mp hi).1
                simp at hlen
                omega
              subst hi'
              rw [hget_new] at hi
              cases hi
              exact ⟨hsz_pos, Nat.le_refl _⟩
          · intro i j bi bj hij hi hj
            by_cases hjlt : j < h.blocks.length
            · have hilt : i < h.blocks.length := Nat.lt_trans hij hjlt
              rw [List.getElem?_append_left hilt] at hi
              rw [List.getElem?_append_left hjlt] at hj
              exact hwf.blocksDisjoint i j bi bj hij hi hj
            · have hj' : j = h.blocks.length := by
                have hlen := (List.getElem?_eq_some_iff.mp hj).1
                simp at hlen
                omega
              subst hj'
              have hilt : i < h.blocks.length := hij
              rw [List.getElem?_append_left hilt] at hi
              rw [hget_new] at hj
              cases hj
              exact (hwf.blocksInBounds i bi hi).2
          · intro i bi hi
            by_cases hlt : i < h.blocks.length
            · rw [List.getElem?_append_left hlt] at hi
              exact hwf.rcPartition i bi hi
            · have hi' : i = h.blocks.length := by
                have hlen := (List.getElem?_eq_some_iff.mp hi).1
                simp at hlen
                omega
              subst hi'
              rw [hget_new] at hi
              cases hi
              simp [blk]
          · intro i hmem
            obtain ⟨bi, hgi, h0, hf⟩ := hwf.freelistValid i hmem
            have hilt : i < h.blocks.length := (List.getElem?_eq_some_iff.mp hgi).1
            exact ⟨bi, by rw [List.getElem?_append_left hilt]; exact hgi, h0, hf⟩
          · intro i bi hi hf
            by_cases hlt : i < h.blocks.length
            · rw [List.getElem?_append_left hlt] at hi
              exact hwf.freeInFreelist i bi hi hf
            · have hi' : i = h.blocks.length := by
                have hlen := (List.getElem?_eq_some_iff.mp hi).1
                simp at hlen
                omega
              subst hi'
              rw [hget_new] at hi
              cases hi
              simp [blk] at hf
        · simp only [hfit, ↓reduceIte] at hstep
          cases hstep

/-- Repeated alloc-then-drop cycles reuse slot 0 with zero `bumpPtr` growth. -/
def allocDropCycles (n sz : Nat) (h : Heap) : Option Heap :=
  match n with
  | 0 => some h
  | k + 1 =>
      match allocBlock h sz with
      | some (idx, h1) =>
          match rcDrop h1 idx with
          | some h2 => allocDropCycles k sz h2
          | none => none
      | none => none

/-- Buggy bump-only allocator (never reclaims to freelist). -/
def bumpOnlyAlloc (h : Heap) (sz : Nat) : Option (Nat × Heap) :=
  if sz == 0 then none
  else if h.bumpPtr + sz ≤ h.memLimit then
    some (h.blocks.length, {
      h with
      bumpPtr := h.bumpPtr + sz
      blocks := h.blocks ++ [{ addr := h.bumpPtr, size := sz, rc := 1, inFreelist := false }]
    })
  else none

def bumpOnlyCycles (n sz : Nat) (h : Heap) : Option Heap :=
  match n with
  | 0 => some h
  | k + 1 =>
      match bumpOnlyAlloc h sz with
      | some (_, h1) => bumpOnlyCycles k sz h1
      | none => none

/-- Buggy unguarded drop that pushes onto freelist even when `rc = 0` (double-free). -/
def buggyUnguardedDrop (h : Heap) (idx : Nat) : Heap :=
  match h.blocks[idx]? with
  | some b =>
      { h with
        blocks := h.blocks.set idx { b with rc := 0, inFreelist := true }
        freelist := idx :: h.freelist }
  | none => h

/-- Executable check: returns `true` iff two allocations after unguarded double-free are distinct. -/
def doubleFreeDistinctCheck : Bool :=
  match allocBlock (Heap.empty 0 64) 16 with
  | some (idx0, h1) =>
      let h2 := buggyUnguardedDrop (buggyUnguardedDrop h1 idx0) idx0
      match allocBlock h2 16 with
      | some (a1, h3) =>
          match allocBlock h3 16 with
          | some (a2, _) => a1 != a2
          | none => false
      | none => false
  | none => false

/-- Executable check: returns `true` iff 10 alloc/drop cycles keep `bumpPtr = 16` and `freelist = [0]`. -/
def freelist10CyclesBoundedCheck : Bool :=
  match allocDropCycles 10 16 (Heap.empty 0 32) with
  | some h => h.bumpPtr == 16 && h.freelist == [0]
  | none => false

/-! ## Section 6: Negative-Control Refutations (`¬ ...`) & Executable Witnesses -/

/-- Negative control 1: unguarded `i64.add` silently wraps `I64_MAX + 1` to `I64_MIN`. -/
theorem neg_i64_add_wraps_silently :
    ¬ (i64AddWrap I64_MAX 1 = I64_MAX + 1) := by
  decide

/-- Negative control 2: unguarded `i64.sub` silently wraps `I64_MIN - 1` to `I64_MAX`. -/
theorem neg_i64_sub_wraps_silently :
    ¬ (i64SubWrap I64_MIN 1 = I64_MIN - 1) := by
  decide

/-- Negative control 3: unguarded `i64.mul` silently wraps `2^32 * 2^32` to `0`. -/
theorem neg_i64_mul_wraps_silently :
    ¬ (i64MulWrap 4294967296 4294967296 = (4294967296 : Int) * 4294967296) := by
  decide

/-- Negative control 4: unguarded `i64` negation silently wraps `-I64_MIN` back to `I64_MIN`. -/
theorem neg_i64_neg_min_wraps_silently :
    ¬ (i64NegWrap I64_MIN = -I64_MIN) := by
  decide

/-- Negative control 5: unguarded `factWrapI64 21` silently wraps modulo `2^64`. -/
theorem neg_i64_fact21_wraps_silently :
    ¬ (factWrapI64 21 = (mathFact 21 : Int)) := by
  intro heq
  have hr := factWrapI64_in_range 21
  rw [heq] at hr
  have hm : mathFact 21 = 51090942171709440000 := rfl
  rw [hm] at hr
  unfold inI64Range I64_MIN I64_MAX at hr
  omega

/-- Negative control 6: unguarded `factWrapI64 25` silently wraps modulo `2^64`. -/
theorem neg_i64_fact25_wraps_silently :
    ¬ (factWrapI64 25 = (mathFact 25 : Int)) := by
  intro heq
  have hr := factWrapI64_in_range 25
  rw [heq] at hr
  have hm : mathFact 25 = 15511210043330985984000000 := rfl
  rw [hm] at hr
  unfold inI64Range I64_MIN I64_MAX at hr
  omega

/-- Negative control 7: raw `i64.eq` on `f64` bits falsely claims `qNaN == qNaN`. -/
theorem neg_raw_bit_eq_nan_violates_ieee :
    ¬ (F64Bits.qNaN.rawBitEq F64Bits.qNaN = F64Bits.qNaN.ieeeEq F64Bits.qNaN) := by
  decide

/-- Negative control 8: raw `i64.eq` on `f64` bits falsely separates `+0.0` and `-0.0`. -/
theorem neg_raw_bit_eq_signed_zero_violates_ieee :
    ¬ (F64Bits.posZero.rawBitEq F64Bits.negZero = F64Bits.posZero.ieeeEq F64Bits.negZero) := by
  decide

/--
  Negative control 9: unguarded double-free corrupts the freelist so two
  consecutive allocations return the exact same live slot index (aliasing).
-/
theorem neg_unguarded_double_free_aliases :
    ¬ (doubleFreeDistinctCheck = true) := by
  decide

/--
  Negative control 10: bump-only allocation without freelist reclamation
  exhausts a 32-byte linear-memory heap on the 3rd 16-byte cycle, whereas
  freelist reuse succeeds across 10 cycles in the same 32-byte heap.
-/
theorem neg_bump_only_exhausts_memory :
    ¬ (bumpOnlyCycles 3 16 (Heap.empty 0 32)).isSome := by
  decide

/-! ### Executable `rfl` / `decide` Witnesses -/

theorem witness_mathFact20_exact :
    mathFact 20 = 2432902008176640000 := rfl

theorem witness_mathFact21_exact :
    mathFact 21 = 51090942171709440000 := rfl

theorem witness_mathFact25_exact :
    mathFact 25 = 15511210043330985984000000 := rfl

theorem witness_i64_max_add_wraps_to_min :
    i64AddWrap I64_MAX 1 = I64_MIN := rfl

theorem witness_checked_add_max_promotes :
    (checkedAdd (ZedInt.ofInt I64_MAX) (ZedInt.ofInt 1)).isBig = true ∧
    (checkedAdd (ZedInt.ofInt I64_MAX) (ZedInt.ofInt 1)).toInt = 9223372036854775808 := by
  decide

theorem witness_ieee_nan_and_signed_zero :
    F64Bits.qNaN.ieeeEq F64Bits.qNaN = false ∧
    F64Bits.sNaN.ieeeEq F64Bits.sNaN = false ∧
    F64Bits.posZero.ieeeEq F64Bits.negZero = true := by
  decide

theorem witness_arrEqF64_vs_rawBitEq :
    arrEqF64 [F64Bits.posZero] [F64Bits.negZero] = true ∧
    arrEqRawBits [F64Bits.posZero] [F64Bits.negZero] = false := by
  decide

theorem witness_freelist_10_cycles_bounded_bump :
    freelist10CyclesBoundedCheck = true := rfl

end ZedVerify.Wasm32CheckedIntOverflowSound
