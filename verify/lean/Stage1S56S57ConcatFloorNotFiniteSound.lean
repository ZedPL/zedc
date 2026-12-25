/-
  Stage1S56S57ConcatFloorNotFiniteSound.lean — Zero-trust Lean 4.36.0 soundness proof
  for S56 Typed Concatenation Safety & S57 Non-Finite Float Floor/Ceil/Round/Trunc Soundness.

  Models and proves:
  1. S56 Typed Concatenation (`++`):
     - Stage-1 type universe (`S1Type`), static typing rule `typecheckConcat` restricted
       exclusively to `[T] ++ [T]` and `Utf8String ++ Utf8String`, biconditional
       characterization, static rejection of `Set ++ Set`, `Map ++ Map`, mismatched arrays,
       cross-concatenation, and scalars.
     - Runtime value model (`S1Val`), well-typedness (`ValHasType`), dynamic concatenation
       (`evalConcat`), type preservation (zero runtime type confusion), length additivity,
       monoid laws, and a negative control showing an unsound legacy rule admitting
       `Set ++ Set` or `Map ++ Map` causes runtime type confusion.
  2. S57 Non-Finite Float `floor` / `ceil` / `round` / `trunc` Soundness:
     - IEEE-754 binary64 bit-level representation (`F64Bits`), classification (`F64Class`),
       exact dyadic rational representation (`Dyadic` = `mant / 2^shift`), and bit-to-value
       decoding (`bitsToF64Val`) preserving classification.
     - Total `floor`/`ceil`/`round`/`trunc : f64 -> int | #notFinite` operations with exact
       mathematical specifications on finite inputs, universal `#notFinite` guarantees on
       `+Inf`/`-Inf`/`NaN`, ordering invariants (`floor <= trunc <= ceil`,
       `floor <= round <= ceil`), negation symmetries, integer fixed-point & idempotence
       laws, monotonicity, and a negative control refuting total `f64 -> int` sentinel lowering.
  3. Unified Stage-1 Expression Language (`S1Expr`) combining S56 and S57:
     - End-to-end static typechecker, operational semantics, and Progress & Preservation.

  Standalone zero-trust Lean 4.36.0 proof (Core Init only, zero imports).
-/

namespace ZedVerify.Stage1S56S57ConcatFloorNotFiniteSound

/-! === PART 1: STAGE-1 TYPE SYSTEM & S56 TYPED CONCATENATION (`++`) === -/

/-- Stage-1 static types including scalars, strings, arrays, sets, maps, and `int | #notFinite`. -/
inductive S1Type where
  | tInt            : S1Type
  | tF64            : S1Type
  | tBool           : S1Type
  | tUtf8String     : S1Type
  | tArray          : S1Type → S1Type
  | tSet            : S1Type → S1Type
  | tMap            : S1Type → S1Type → S1Type
  | tIntOrNotFinite : S1Type
  deriving DecidableEq, Repr

/-- S56 static typing rule for `++`: permits ONLY `[T] ++ [T]` and `Utf8String ++ Utf8String`. -/
def typecheckConcat (lhs rhs : S1Type) : Option S1Type :=
  match lhs, rhs with
  | .tArray t1, .tArray t2 => if t1 = t2 then some (.tArray t1) else none
  | .tUtf8String, .tUtf8String => some .tUtf8String
  | _, _ => none

/-- Theorem 1: Exact biconditional characterization of S56 `++` typing. -/
theorem typecheckConcat_iff (lhs rhs res : S1Type) :
    typecheckConcat lhs rhs = some res ↔
      (∃ t, lhs = .tArray t ∧ rhs = .tArray t ∧ res = .tArray t) ∨
      (lhs = .tUtf8String ∧ rhs = .tUtf8String ∧ res = .tUtf8String) := by
  constructor
  · intro h
    cases lhs <;> cases rhs <;> simp [typecheckConcat] at h
    · exact Or.inr ⟨rfl, rfl, h.symm⟩
    · rename_i t1 t2
      rcases h with ⟨heq, hres⟩; subst heq
      exact Or.inl ⟨t1, rfl, rfl, hres.symm⟩
  · intro h
    rcases h with ⟨t, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [typecheckConcat]

/-- Theorem 2: `Set ++ Set` is statically rejected for every element type. -/
theorem typecheckConcat_rejects_set (t1 t2 : S1Type) :
    typecheckConcat (.tSet t1) (.tSet t2) = none := rfl

/-- Theorem 3: `Map ++ Map` is statically rejected for every key/value type pair. -/
theorem typecheckConcat_rejects_map (k1 v1 k2 v2 : S1Type) :
    typecheckConcat (.tMap k1 v1) (.tMap k2 v2) = none := rfl

/-- Theorem 4: Any `Set` on either side of `++` is statically rejected. -/
theorem typecheckConcat_rejects_any_set (t other : S1Type) :
    typecheckConcat (.tSet t) other = none ∧ typecheckConcat other (.tSet t) = none :=
  ⟨rfl, by cases other <;> rfl⟩

/-- Theorem 5: Any `Map` on either side of `++` is statically rejected. -/
theorem typecheckConcat_rejects_any_map (k v other : S1Type) :
    typecheckConcat (.tMap k v) other = none ∧ typecheckConcat other (.tMap k v) = none :=
  ⟨rfl, by cases other <;> rfl⟩

/-- Theorem 6: Mismatched array element types `[T1] ++ [T2]` (`T1 ≠ T2`) are rejected. -/
theorem typecheckConcat_rejects_array_mismatch (t1 t2 : S1Type) (hne : t1 ≠ t2) :
    typecheckConcat (.tArray t1) (.tArray t2) = none := by
  simp [typecheckConcat, hne]

/-- Theorem 7: Cross-concatenation between `[T]` and `Utf8String` is statically rejected. -/
theorem typecheckConcat_rejects_array_string_mix (t : S1Type) :
    typecheckConcat (.tArray t) .tUtf8String = none ∧
    typecheckConcat .tUtf8String (.tArray t) = none := ⟨rfl, rfl⟩

/-- Theorem 8: Scalar and union types (`int`, `f64`, `bool`, `int | #notFinite`) are rejected. -/
theorem typecheckConcat_rejects_scalars (other : S1Type) :
    typecheckConcat .tInt other = none ∧
    typecheckConcat .tF64 other = none ∧
    typecheckConcat .tBool other = none ∧
    typecheckConcat .tIntOrNotFinite other = none := ⟨rfl, rfl, rfl, rfl⟩

/-! === PART 2: S57 IEEE-754 `f64` MODEL, CLASSIFICATION & EXACT DYADIC ARITHMETIC === -/

/-- IEEE-754 binary64 classification categories. -/
inductive F64Class where
  | finite : F64Class
  | posInf : F64Class
  | negInf : F64Class
  | nan    : F64Class
  deriving DecidableEq, Repr

/-- Exact dyadic rational `mant / 2^shift` (`den = 2^shift > 0`). -/
structure Dyadic where
  mant  : Int
  shift : Nat
  deriving DecidableEq, Repr

/-- Positive integer denominator `2^shift` of a `Dyadic`. -/
def Dyadic.den (d : Dyadic) : Int := ((2 ^ d.shift : Nat) : Int)

/-- Theorem 9: Every dyadic denominator is strictly positive (`2^shift > 0`). -/
theorem Dyadic.den_pos (d : Dyadic) : 0 < d.den := by
  unfold Dyadic.den
  have h : 0 < 2 ^ d.shift := Nat.pow_pos (by decide : 0 < 2)
  omega

/-- Exact negation of a dyadic rational. -/
def Dyadic.neg (d : Dyadic) : Dyadic := { mant := -d.mant, shift := d.shift }

/-- Lift an exact integer `k` into a `Dyadic` (`k / 2^0`). -/
def Dyadic.ofInt (k : Int) : Dyadic := { mant := k, shift := 0 }

/-- Exact ordering `d1 <= d2` on dyadic rationals via cross-multiplication. -/
def Dyadic.le (d1 d2 : Dyadic) : Prop := d1.mant * d2.den ≤ d2.mant * d1.den

/-- IEEE-754 binary64 value: either an exact finite dyadic, `+Inf`, `-Inf`, or `NaN`. -/
inductive F64Val where
  | finite : Dyadic → F64Val
  | posInf : F64Val
  | negInf : F64Val
  | nan    : F64Val
  deriving DecidableEq, Repr

/-- Classification of an `F64Val`. -/
def f64Class : F64Val → F64Class
  | .finite _ => .finite
  | .posInf   => .posInf
  | .negInf   => .negInf
  | .nan      => .nan

/-- Bit-level IEEE-754 binary64 fields (`sign : 1 bit`, `exp : 11 bits`, `frac : 52 bits`). -/
structure F64Bits where
  sign : Bool
  exp  : Nat
  frac : Nat
  deriving DecidableEq, Repr

/-- IEEE-754 binary64 bit-level classification (`exp = 2047` is Inf/NaN). -/
def classifyBits (b : F64Bits) : F64Class :=
  if b.exp = 2047 then
    if b.frac = 0 then (if b.sign then .negInf else .posInf) else .nan
  else .finite

/-- Exact bit-to-value decoding for IEEE-754 binary64. -/
def bitsToF64Val (b : F64Bits) : F64Val :=
  if b.exp = 2047 then
    if b.frac = 0 then (if b.sign then .negInf else .posInf) else .nan
  else if b.exp = 0 then
    .finite { mant := if b.sign then -(b.frac : Int) else (b.frac : Int), shift := 1074 }
  else
    let sig : Int := ((2 ^ 52 + b.frac : Nat) : Int)
    let m : Int := if b.sign then -sig else sig
    if 1075 ≤ b.exp then
      .finite { mant := m * ((2 ^ (b.exp - 1075) : Nat) : Int), shift := 0 }
    else
      .finite { mant := m, shift := 1075 - b.exp }

/-- Theorem 10: Bit-level classification commutes exactly with `bitsToF64Val`. -/
theorem f64Class_bitsToF64Val (b : F64Bits) :
    f64Class (bitsToF64Val b) = classifyBits b := by
  unfold bitsToF64Val classifyBits
  by_cases h2047 : b.exp = 2047
  · simp only [h2047, ↓reduceIte]
    by_cases hfrac : b.frac = 0
    · simp only [hfrac, ↓reduceIte]; cases b.sign <;> rfl
    · simp only [hfrac, ↓reduceIte]; rfl
  · simp only [h2047, ↓reduceIte]
    by_cases h0 : b.exp = 0
    · simp only [h0, ↓reduceIte]; rfl
    · simp only [h0, ↓reduceIte]
      by_cases h1075 : 1075 ≤ b.exp <;> simp [h1075, f64Class]

/-! === PART 3: S57 EXACT ROUNDING OPERATIONS (`floor`, `ceil`, `round`, `trunc`) === -/

/-- Return union `int | #notFinite` for S57 float-to-int rounding operations. -/
inductive IntOrNotFinite where
  | ok        : Int → IntOrNotFinite
  | notFinite : IntOrNotFinite
  deriving DecidableEq, Repr

/-- The four S57 float-to-integer rounding operations. -/
inductive RoundOp where
  | floor : RoundOp
  | ceil  : RoundOp
  | round : RoundOp
  | trunc : RoundOp
  deriving DecidableEq, Repr

/-- Exact mathematical floor on a dyadic rational: `⌊m / D⌋ = fdiv m D`. -/
def floorDyadic (d : Dyadic) : Int := Int.fdiv d.mant d.den

/-- Exact mathematical ceiling on a dyadic rational: `⌈m / D⌉ = -⌊(-m) / D⌋`. -/
def ceilDyadic (d : Dyadic) : Int := -Int.fdiv (-d.mant) d.den

/-- Exact mathematical truncation toward zero. -/
def truncDyadic (d : Dyadic) : Int :=
  if 0 ≤ d.mant then floorDyadic d else ceilDyadic d

/-- Exact round-to-nearest with ties away from zero (matching IEEE-754 / C99 `round`). -/
def roundDyadic (d : Dyadic) : Int :=
  if 0 ≤ d.mant then Int.fdiv (2 * d.mant + d.den) (2 * d.den)
  else -Int.fdiv (2 * (-d.mant) + d.den) (2 * d.den)

/-- Dispatch a `RoundOp` on a finite `Dyadic`. -/
def applyRoundOp (op : RoundOp) (d : Dyadic) : Int :=
  match op with
  | .floor => floorDyadic d
  | .ceil  => ceilDyadic d
  | .round => roundDyadic d
  | .trunc => truncDyadic d

/-- S57 total evaluation of `floor`/`ceil`/`round`/`trunc : f64 -> int | #notFinite`. -/
def evalRoundOp (op : RoundOp) (v : F64Val) : IntOrNotFinite :=
  match v with
  | .finite d => .ok (applyRoundOp op d)
  | .posInf   => .notFinite
  | .negInf   => .notFinite
  | .nan      => .notFinite

/-! ### Core Integer Ordering & Floor-Division Helpers -/

private theorem int_lt_of_mul_lt_mul_right {a b c : Int} (hc : 0 < c) (h : a * c < b * c) :
    a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have hge : b ≤ a := by omega
    have hmul : b * c ≤ a * c := Int.mul_le_mul_of_nonneg_right hge (by omega)
    omega

private theorem int_le_of_mul_le_mul_right {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) :
    a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hgt : b < a := by omega
    have hmul : b * c < a * c := Int.mul_lt_mul_of_pos_right hgt hc
    omega

private theorem fdiv_bounds (a b : Int) (hb : 0 < b) :
    Int.fdiv a b * b ≤ a ∧ a < (Int.fdiv a b + 1) * b := by
  have hmod_nonneg : 0 ≤ Int.fmod a b := Int.fmod_nonneg_of_pos a hb
  have hmod_lt : Int.fmod a b < b := Int.fmod_lt_of_pos a hb
  have hdecomp : b * Int.fdiv a b + Int.fmod a b = a := Int.mul_fdiv_add_fmod a b
  have hcomm : Int.fdiv a b * b = b * Int.fdiv a b := Int.mul_comm _ _
  have hadd : (Int.fdiv a b + 1) * b = b * Int.fdiv a b + b := by
    rw [Int.add_mul, Int.one_mul, hcomm]
  omega

private theorem fdiv_eq_iff (a b q : Int) (hb : 0 < b) :
    Int.fdiv a b = q ↔ q * b ≤ a ∧ a < (q + 1) * b := by
  constructor
  · intro h; subst h; exact fdiv_bounds a b hb
  · rintro ⟨hlo, hhi⟩
    have ⟨hlo', hhi'⟩ := fdiv_bounds a b hb
    have hlt1 : Int.fdiv a b < q + 1 :=
      int_lt_of_mul_lt_mul_right hb (Int.lt_of_le_of_lt hlo' hhi)
    have hlt2 : q < Int.fdiv a b + 1 :=
      int_lt_of_mul_lt_mul_right hb (Int.lt_of_le_of_lt hlo hhi')
    omega

private theorem two_mul_q_mul_d (q d : Int) : 2 * q * d = q * (2 * d) := by
  rw [Int.mul_comm 2 q, Int.mul_assoc]

/-! ### S57 Soundness Theorems for Non-Finite & Finite Inputs -/

/-- Theorem 11: Non-finite `f64` inputs ALWAYS return `#notFinite` for all four ops. -/
theorem evalRoundOp_nonFinite_eq_notFinite (op : RoundOp) (v : F64Val)
    (hnf : f64Class v ≠ .finite) : evalRoundOp op v = .notFinite := by
  cases v with
  | finite _ => exact absurd rfl hnf
  | posInf => rfl
  | negInf => rfl
  | nan => rfl

/-- Theorem 12: Explicit `#notFinite` guarantees for `+Inf`, `-Inf`, and `NaN`. -/
theorem evalRoundOp_specials (op : RoundOp) :
    evalRoundOp op .posInf = .notFinite ∧
    evalRoundOp op .negInf = .notFinite ∧
    evalRoundOp op .nan = .notFinite := ⟨rfl, rfl, rfl⟩

/-- Theorem 13: Exact biconditional: `evalRoundOp` returns `#notFinite` iff input is non-finite. -/
theorem evalRoundOp_eq_notFinite_iff (op : RoundOp) (v : F64Val) :
    evalRoundOp op v = .notFinite ↔ f64Class v ≠ .finite := by
  cases v <;> simp [evalRoundOp, f64Class]

/-- Theorem 14: Every finite `f64` input produces an exact `.ok n` integer (never `#notFinite`). -/
theorem evalRoundOp_finite_is_ok (op : RoundOp) (d : Dyadic) :
    evalRoundOp op (.finite d) = .ok (applyRoundOp op d) ∧
    evalRoundOp op (.finite d) ≠ .notFinite := ⟨rfl, by simp [evalRoundOp]⟩

/-- Theorem 15: Bit-level non-finite IEEE-754 inputs (`exp = 2047`) ALWAYS return `#notFinite`. -/
theorem evalRoundOp_bits_exp2047_notFinite (op : RoundOp) (b : F64Bits) (h : b.exp = 2047) :
    evalRoundOp op (bitsToF64Val b) = .notFinite := by
  apply evalRoundOp_nonFinite_eq_notFinite
  rw [f64Class_bitsToF64Val]; unfold classifyBits; simp only [h, ↓reduceIte]
  by_cases hfrac : b.frac = 0
  · simp only [hfrac, ↓reduceIte]; cases b.sign <;> decide
  · simp only [hfrac, ↓reduceIte]; decide

/-- Theorem 16: Bit-level finite IEEE-754 inputs (`exp < 2047`) ALWAYS return `.ok n`. -/
theorem evalRoundOp_bits_finite_ok (op : RoundOp) (b : F64Bits) (h : b.exp < 2047) :
    ∃ n, evalRoundOp op (bitsToF64Val b) = .ok n := by
  have hne : b.exp ≠ 2047 := Nat.ne_of_lt h
  have hcls : f64Class (bitsToF64Val b) = .finite := by
    rw [f64Class_bitsToF64Val]; simp [classifyBits, hne]
  cases hv : bitsToF64Val b with
  | finite d => exact ⟨applyRoundOp op d, rfl⟩
  | posInf => simp [hv, f64Class] at hcls
  | negInf => simp [hv, f64Class] at hcls
  | nan => simp [hv, f64Class] at hcls

/-- Theorem 17: Exact spec of `floor`: `floor(d) * D <= m < (floor(d) + 1) * D`. -/
theorem floorDyadic_spec (d : Dyadic) :
    floorDyadic d * d.den ≤ d.mant ∧ d.mant < (floorDyadic d + 1) * d.den :=
  fdiv_bounds d.mant d.den d.den_pos

/-- Theorem 18: Exact spec of `ceil`: `(ceil(d) - 1) * D < m <= ceil(d) * D`. -/
theorem ceilDyadic_spec (d : Dyadic) :
    (ceilDyadic d - 1) * d.den < d.mant ∧ d.mant ≤ ceilDyadic d * d.den := by
  unfold ceilDyadic
  have ⟨hlo, hhi⟩ := fdiv_bounds (-d.mant) d.den d.den_pos
  have h1 : (-Int.fdiv (-d.mant) d.den - 1) * d.den = -((Int.fdiv (-d.mant) d.den + 1) * d.den) := by
    have : (-Int.fdiv (-d.mant) d.den - 1) = -(Int.fdiv (-d.mant) d.den + 1) := by omega
    rw [this, Int.neg_mul]
  have h2 : (-Int.fdiv (-d.mant) d.den) * d.den = -(Int.fdiv (-d.mant) d.den * d.den) := by
    rw [Int.neg_mul]
  omega

/-- Theorem 19: Exact mathematical specification of `trunc` (toward zero). -/
theorem truncDyadic_spec (d : Dyadic) :
    (0 ≤ d.mant → 0 ≤ truncDyadic d * d.den ∧ truncDyadic d * d.den ≤ d.mant ∧
      d.mant < (truncDyadic d + 1) * d.den) ∧
    (d.mant ≤ 0 → (truncDyadic d - 1) * d.den < d.mant ∧
      d.mant ≤ truncDyadic d * d.den ∧ truncDyadic d * d.den ≤ 0) := by
  have hd := d.den_pos
  constructor
  · intro hge; unfold truncDyadic; split
    · have ⟨hlo, hhi⟩ := floorDyadic_spec d
      have hgt : 0 < floorDyadic d + 1 :=
        int_lt_of_mul_lt_mul_right hd (by have : 0 * d.den = 0 := Int.zero_mul _; omega)
      have hmul0 : 0 ≤ floorDyadic d * d.den := by
        have := Int.mul_le_mul_of_nonneg_right (by omega : 0 ≤ floorDyadic d) (by omega : 0 ≤ d.den)
        rw [Int.zero_mul] at this; exact this
      exact ⟨hmul0, hlo, hhi⟩
    · omega
  · intro hle
    by_cases h0 : d.mant = 0
    · unfold truncDyadic; split
      · simp only [floorDyadic, h0]
        have hf0 : Int.fdiv 0 d.den = 0 := (fdiv_eq_iff 0 d.den 0 hd).2 (by omega)
        rw [hf0]
        have hm1 : (0 - 1 : Int) * d.den = -d.den := by omega
        have hm0 : (0 : Int) * d.den = 0 := Int.zero_mul _
        omega
      · omega
    · unfold truncDyadic; split
      · omega
      · have ⟨hlo, hhi⟩ := ceilDyadic_spec d
        have hlt : ceilDyadic d - 1 < 0 :=
          int_lt_of_mul_lt_mul_right hd (by have : 0 * d.den = 0 := Int.zero_mul _; omega)
        have hmul0 : ceilDyadic d * d.den ≤ 0 := by
          have := Int.mul_le_mul_of_nonneg_right (by omega : ceilDyadic d ≤ 0) (by omega : 0 ≤ d.den)
          rw [Int.zero_mul] at this; exact this
        exact ⟨hlo, hhi, hmul0⟩

/-- Theorem 20: Exact mathematical specification of `round` (nearest integer, ties away from zero). -/
theorem roundDyadic_spec (d : Dyadic) :
    (0 ≤ d.mant →
      (2 * roundDyadic d - 1) * d.den ≤ 2 * d.mant ∧
      2 * d.mant < (2 * roundDyadic d + 1) * d.den) ∧
    (d.mant < 0 →
      (2 * roundDyadic d - 1) * d.den < 2 * d.mant ∧
      2 * d.mant ≤ (2 * roundDyadic d + 1) * d.den) := by
  have hd := d.den_pos
  have h2d : 0 < 2 * d.den := by omega
  constructor
  · intro hge; unfold roundDyadic; split
    · have ⟨hlo, hhi⟩ := fdiv_bounds (2 * d.mant + d.den) (2 * d.den) h2d
      generalize hq : Int.fdiv (2 * d.mant + d.den) (2 * d.den) = q at hlo hhi ⊢
      have hmul1 : (2 * q - 1) * d.den = q * (2 * d.den) - d.den := by
        rw [Int.sub_mul, Int.one_mul, two_mul_q_mul_d]
      have hmul2 : (2 * q + 1) * d.den = (q + 1) * (2 * d.den) - d.den := by
        rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul, two_mul_q_mul_d]; omega
      omega
    · omega
  · intro hlt; unfold roundDyadic; split
    · omega
    · have ⟨hlo, hhi⟩ := fdiv_bounds (2 * (-d.mant) + d.den) (2 * d.den) h2d
      generalize hq : Int.fdiv (2 * (-d.mant) + d.den) (2 * d.den) = q at hlo hhi ⊢
      have hmul1 : (2 * (-q) - 1) * d.den = -((q + 1) * (2 * d.den) - d.den) := by
        have : 2 * (-q) - 1 = -(2 * q + 1) := by omega
        rw [this, Int.neg_mul, Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul, two_mul_q_mul_d]
        omega
      have hmul2 : (2 * (-q) + 1) * d.den = -(q * (2 * d.den) - d.den) := by
        have : 2 * (-q) + 1 = -(2 * q - 1) := by omega
        rw [this, Int.neg_mul, Int.sub_mul, Int.one_mul, two_mul_q_mul_d]
      omega

/-- Theorem 21: Fundamental ordering `floor(d) <= ceil(d)` for every finite dyadic. -/
theorem floor_le_ceil (d : Dyadic) : floorDyadic d ≤ ceilDyadic d := by
  have ⟨hfl, _⟩ := floorDyadic_spec d
  have ⟨_, hce⟩ := ceilDyadic_spec d
  exact int_le_of_mul_le_mul_right d.den_pos (Int.le_trans hfl hce)

/-- Theorem 22: `trunc(d)` is always bracketed by `floor(d) <= trunc(d) <= ceil(d)`. -/
theorem floor_le_trunc_le_ceil (d : Dyadic) :
    floorDyadic d ≤ truncDyadic d ∧ truncDyadic d ≤ ceilDyadic d := by
  unfold truncDyadic; split
  · exact ⟨Int.le_refl _, floor_le_ceil d⟩
  · exact ⟨floor_le_ceil d, Int.le_refl _⟩

/-- Theorem 23: `round(d)` is always bracketed by `floor(d) <= round(d) <= ceil(d)`. -/
theorem floor_le_round_le_ceil (d : Dyadic) :
    floorDyadic d ≤ roundDyadic d ∧ roundDyadic d ≤ ceilDyadic d := by
  have hd := d.den_pos
  have ⟨hfl_lo, _⟩ := floorDyadic_spec d
  have ⟨_, hce_hi⟩ := ceilDyadic_spec d
  have ⟨hr_pos, hr_neg⟩ := roundDyadic_spec d
  by_cases h : 0 ≤ d.mant
  · have ⟨hr_lo, hr_hi⟩ := hr_pos h
    have h1 : 2 * floorDyadic d < 2 * roundDyadic d + 1 :=
      int_lt_of_mul_lt_mul_right hd (by rw [Int.mul_assoc]; omega)
    have h2 : 2 * roundDyadic d - 1 ≤ 2 * ceilDyadic d :=
      int_le_of_mul_le_mul_right hd (by rw [Int.mul_assoc]; omega)
    omega
  · have ⟨hr_lo, hr_hi⟩ := hr_neg (by omega)
    have h1 : 2 * floorDyadic d ≤ 2 * roundDyadic d + 1 :=
      int_le_of_mul_le_mul_right hd (by rw [Int.mul_assoc]; omega)
    have h2 : 2 * roundDyadic d - 1 < 2 * ceilDyadic d :=
      int_lt_of_mul_lt_mul_right hd (by rw [Int.mul_assoc]; omega)
    omega

/-- Theorem 24: Floor/ceil negation duality: `ceil(-d) = -floor(d)` and `floor(-d) = -ceil(d)`. -/
theorem ceil_floor_neg_duality (d : Dyadic) :
    ceilDyadic d.neg = -floorDyadic d ∧ floorDyadic d.neg = -ceilDyadic d :=
  ⟨by simp [ceilDyadic, floorDyadic, Dyadic.neg, Dyadic.den],
   by simp [ceilDyadic, floorDyadic, Dyadic.neg, Dyadic.den]⟩

/-- Theorem 25: Odd symmetry: `trunc(-d) = -trunc(d)` and `round(-d) = -round(d)`. -/
theorem trunc_round_odd_symmetry (d : Dyadic) :
    truncDyadic d.neg = -truncDyadic d ∧ roundDyadic d.neg = -roundDyadic d := by
  have hd := d.den_pos
  constructor
  · unfold truncDyadic; simp only [Dyadic.neg]
    by_cases h1 : 0 ≤ -d.mant <;> by_cases h2 : 0 ≤ d.mant <;> simp only [h1, h2, ↓reduceIte]
    · have h0 : d.mant = 0 := by omega
      simp only [floorDyadic, Dyadic.den, h0, Int.neg_zero]
      have hf0 : Int.fdiv 0 d.den = 0 := (fdiv_eq_iff 0 d.den 0 hd).2 (by omega)
      unfold Dyadic.den at hf0; rw [hf0]; rfl
    · simp [ceilDyadic, floorDyadic, Dyadic.den]
    · simp [ceilDyadic, floorDyadic, Dyadic.den]
    · omega
  · unfold roundDyadic; simp only [Dyadic.neg]
    by_cases h1 : 0 ≤ -d.mant <;> by_cases h2 : 0 ≤ d.mant <;> simp only [h1, h2, ↓reduceIte]
    · have h0 : d.mant = 0 := by omega
      simp only [Dyadic.den, h0, Int.neg_zero]
      have hf0 : Int.fdiv (2 * 0 + d.den) (2 * d.den) = 0 :=
        (fdiv_eq_iff (2 * 0 + d.den) (2 * d.den) 0 (by omega)).2 (by omega)
      unfold Dyadic.den at hf0; rw [hf0]; rfl
    · simp [Dyadic.den]
    · simp [Dyadic.den]
    · omega

/-- Theorem 26: All four S57 operations fix every exact integer `k`. -/
theorem evalRoundOp_exact_int (op : RoundOp) (k : Int) :
    evalRoundOp op (.finite (Dyadic.ofInt k)) = .ok k := by
  have hd1 : (Dyadic.ofInt k).den = 1 := rfl
  have hm : (Dyadic.ofInt k).mant = k := rfl
  cases op
  · simp only [evalRoundOp, applyRoundOp, floorDyadic, hd1, hm]
    congr 1; exact (fdiv_eq_iff k 1 k (by decide)).2 (by omega)
  · simp only [evalRoundOp, applyRoundOp, ceilDyadic, hd1, hm]
    congr 1
    have h : Int.fdiv (-k) 1 = -k := (fdiv_eq_iff (-k) 1 (-k) (by decide)).2 (by omega)
    omega
  · simp only [evalRoundOp, applyRoundOp, roundDyadic, hd1, hm]
    congr 1; split
    · exact (fdiv_eq_iff (2 * k + 1) (2 * 1) k (by decide)).2 (by omega)
    · have h : Int.fdiv (2 * (-k) + 1) (2 * 1) = -k :=
        (fdiv_eq_iff (2 * (-k) + 1) (2 * 1) (-k) (by decide)).2 (by omega)
      omega
  · simp only [evalRoundOp, applyRoundOp, truncDyadic, floorDyadic, ceilDyadic, hd1, hm]
    congr 1; split
    · exact (fdiv_eq_iff k 1 k (by decide)).2 (by omega)
    · have h : Int.fdiv (-k) 1 = -k := (fdiv_eq_iff (-k) 1 (-k) (by decide)).2 (by omega)
      omega

/-- Theorem 27: Idempotence of all four S57 operations on finite inputs. -/
theorem evalRoundOp_idempotent (op : RoundOp) (d : Dyadic) :
    evalRoundOp op (.finite (Dyadic.ofInt (applyRoundOp op d))) = .ok (applyRoundOp op d) :=
  evalRoundOp_exact_int op (applyRoundOp op d)

/-- Theorem 28: Monotonicity of `floor` and `ceil` with respect to exact dyadic order. -/
theorem floor_ceil_monotone (d1 d2 : Dyadic) (hle : Dyadic.le d1 d2) :
    floorDyadic d1 ≤ floorDyadic d2 ∧ ceilDyadic d1 ≤ ceilDyadic d2 := by
  have hd1 := d1.den_pos; have hd2 := d2.den_pos
  have hprod : 0 < d1.den * d2.den := Int.mul_pos hd1 hd2
  have ⟨hf1_lo, _⟩ := floorDyadic_spec d1; have ⟨_, hf2_hi⟩ := floorDyadic_spec d2
  have ⟨hc1_lo, _⟩ := ceilDyadic_spec d1; have ⟨_, hc2_hi⟩ := ceilDyadic_spec d2
  unfold Dyadic.le at hle
  constructor
  · have h1 := Int.mul_le_mul_of_nonneg_right hf1_lo (by omega : 0 ≤ d2.den)
    have h2 := Int.mul_lt_mul_of_pos_right hf2_hi hd1
    have hlt : floorDyadic d1 * (d1.den * d2.den) < (floorDyadic d2 + 1) * (d1.den * d2.den) := by
      rw [← Int.mul_assoc, Int.mul_comm d1.den d2.den, ← Int.mul_assoc]; omega
    have := int_lt_of_mul_lt_mul_right hprod hlt; omega
  · have h1 := Int.mul_lt_mul_of_pos_right hc1_lo hd2
    have h2 := Int.mul_le_mul_of_nonneg_right hc2_hi (by omega : 0 ≤ d1.den)
    have hlt : (ceilDyadic d1 - 1) * (d1.den * d2.den) < ceilDyadic d2 * (d1.den * d2.den) := by
      rw [← Int.mul_assoc, Int.mul_comm d1.den d2.den, ← Int.mul_assoc]; omega
    have := int_lt_of_mul_lt_mul_right hprod hlt; omega

/-- Theorem 29 (Negative Control): Any total `f64 -> int` lowering conflates non-finite values with ints. -/
theorem sentinel_lowering_conflates_nonFinite
    (f : F64Val → Int) (hfin : ∀ k : Int, f (.finite (Dyadic.ofInt k)) = k)
    (v : F64Val) (hnf : f64Class v ≠ .finite) :
    ∃ k : Int, f v = f (.finite (Dyadic.ofInt k)) ∧ v ≠ .finite (Dyadic.ofInt k) := by
  refine ⟨f v, (hfin (f v)).symm, ?_⟩
  intro heq; rw [heq] at hnf; exact hnf rfl

/-! === PART 4: RUNTIME VALUES, S56 DYNAMIC CONCATENATION & NEGATIVE CONTROL === -/

/-- Stage-1 runtime values with distinct runtime tags for arrays, sets, maps, and strings. -/
inductive S1Val where
  | vInt            : Int → S1Val
  | vF64            : F64Val → S1Val
  | vBool           : Bool → S1Val
  | vUtf8String     : List Nat → S1Val
  | vArray          : List S1Val → S1Val
  | vSet            : List S1Val → S1Val
  | vMap            : List (S1Val × S1Val) → S1Val
  | vIntOrNotFinite : IntOrNotFinite → S1Val

/-- Runtime concatenation result: either a valid `S1Val` or a runtime type-confusion fault. -/
inductive ConcatResult where
  | ok            : S1Val → ConcatResult
  | typeConfusion : ConcatResult

/-- Dynamic semantics of `++`: only accepts `vArray ++ vArray` and `vUtf8String ++ vUtf8String`. -/
def evalConcat (lhs rhs : S1Val) : ConcatResult :=
  match lhs, rhs with
  | .vArray xs, .vArray ys => .ok (.vArray (xs ++ ys))
  | .vUtf8String bs1, .vUtf8String bs2 => .ok (.vUtf8String (bs1 ++ bs2))
  | _, _ => .typeConfusion

/-- Value-to-type typing judgment for `S1Val`. -/
inductive ValHasType : S1Val → S1Type → Prop where
  | tInt (n : Int) : ValHasType (.vInt n) .tInt
  | tF64 (x : F64Val) : ValHasType (.vF64 x) .tF64
  | tBool (b : Bool) : ValHasType (.vBool b) .tBool
  | tUtf8String (bs : List Nat) : ValHasType (.vUtf8String bs) .tUtf8String
  | tArray {t : S1Type} {xs : List S1Val} :
      (∀ x ∈ xs, ValHasType x t) → ValHasType (.vArray xs) (.tArray t)
  | tSet {t : S1Type} {xs : List S1Val} :
      (∀ x ∈ xs, ValHasType x t) → ValHasType (.vSet xs) (.tSet t)
  | tMap {k v : S1Type} {ps : List (S1Val × S1Val)} :
      (∀ p ∈ ps, ValHasType p.1 k) → (∀ p ∈ ps, ValHasType p.2 v) →
      ValHasType (.vMap ps) (.tMap k v)
  | tIntOrNotFinite (r : IntOrNotFinite) :
      ValHasType (.vIntOrNotFinite r) .tIntOrNotFinite

/-- Theorem 30 (S56 Progress & Preservation): Well-typed `++` never triggers `typeConfusion`. -/
theorem evalConcat_type_safe {v1 v2 : S1Val} {t1 t2 tres : S1Type}
    (hv1 : ValHasType v1 t1) (hv2 : ValHasType v2 t2)
    (htc : typecheckConcat t1 t2 = some tres) :
    ∃ vres, evalConcat v1 v2 = .ok vres ∧ ValHasType vres tres := by
  have hcls := (typecheckConcat_iff t1 t2 tres).1 htc
  rcases hcls with ⟨t, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · cases hv1 with
    | tArray hxs =>
      cases hv2 with
      | tArray hys =>
        refine ⟨.vArray _, rfl, ValHasType.tArray ?_⟩
        intro x hx; rcases List.mem_append.1 hx with hx1 | hx2
        · exact hxs x hx1
        · exact hys x hx2
  · cases hv1 with
    | tUtf8String bs1 =>
      cases hv2 with
      | tUtf8String bs2 => exact ⟨.vUtf8String (bs1 ++ bs2), rfl, ValHasType.tUtf8String _⟩

/-- Theorem 31: Length additivity for typed `++` on both arrays and UTF-8 strings. -/
theorem evalConcat_length_additive :
    (∀ xs ys : List S1Val,
      ∃ zs, evalConcat (.vArray xs) (.vArray ys) = .ok (.vArray zs) ∧
        zs.length = xs.length + ys.length) ∧
    (∀ b1 b2 : List Nat,
      ∃ b3, evalConcat (.vUtf8String b1) (.vUtf8String b2) = .ok (.vUtf8String b3) ∧
        b3.length = b1.length + b2.length) :=
  ⟨fun xs ys => ⟨xs ++ ys, rfl, List.length_append⟩,
   fun b1 b2 => ⟨b1 ++ b2, rfl, List.length_append⟩⟩

/-- Theorem 32: Associativity and empty-element identity laws for typed `++`. -/
theorem evalConcat_monoid_laws :
    (∀ xs ys zs : List S1Val,
      (xs ++ ys) ++ zs = xs ++ (ys ++ zs) ∧ [] ++ xs = xs ∧ xs ++ [] = xs) ∧
    (∀ a b c : List Nat,
      (a ++ b) ++ c = a ++ (b ++ c) ∧ [] ++ a = a ∧ a ++ [] = a) :=
  ⟨fun xs ys zs => ⟨List.append_assoc xs ys zs, List.nil_append xs, List.append_nil xs⟩,
   fun a b c => ⟨List.append_assoc a b c, List.nil_append a, List.append_nil a⟩⟩

/-- Unsound legacy typing rule (negative control) permitting `Set ++ Set` and `Map ++ Map`. -/
def legacyUnsoundTypecheckConcat (lhs rhs : S1Type) : Option S1Type :=
  match lhs, rhs with
  | .tArray t1, .tArray t2 => if t1 = t2 then some (.tArray t1) else none
  | .tUtf8String, .tUtf8String => some .tUtf8String
  | .tSet t1, .tSet t2 => if t1 = t2 then some (.tSet t1) else none
  | .tMap k1 v1, .tMap k2 v2 => if k1 = k2 ∧ v1 = v2 then some (.tMap k1 v1) else none
  | _, _ => none

/-- Theorem 33 (S56 Negative Control): Legacy `Set ++ Set` / `Map ++ Map` triggers `typeConfusion`. -/
theorem legacy_concat_causes_type_confusion (t k v : S1Type) :
    (legacyUnsoundTypecheckConcat (.tSet t) (.tSet t) = some (.tSet t) ∧
      evalConcat (.vSet []) (.vSet []) = .typeConfusion) ∧
    (legacyUnsoundTypecheckConcat (.tMap k v) (.tMap k v) = some (.tMap k v) ∧
      evalConcat (.vMap []) (.vMap []) = .typeConfusion) :=
  ⟨⟨by simp [legacyUnsoundTypecheckConcat], rfl⟩,
   ⟨by simp [legacyUnsoundTypecheckConcat], rfl⟩⟩

/-! === PART 5: UNIFIED STAGE-1 EXPRESSION LANGUAGE (S56 + S57 END-TO-END SOUNDNESS) === -/

/-- Unified Stage-1 expression core combining literals, collections, S56 `++`, and S57 rounding. -/
inductive S1Expr where
  | litInt       : Int → S1Expr
  | litF64       : F64Val → S1Expr
  | litBool      : Bool → S1Expr
  | litStr       : List Nat → S1Expr
  | emptyArr     : S1Type → S1Expr
  | singletonArr : S1Expr → S1Expr
  | emptySet     : S1Type → S1Expr
  | singletonSet : S1Expr → S1Expr
  | emptyMap     : S1Type → S1Type → S1Expr
  | singletonMap : S1Expr → S1Expr → S1Expr
  | concat       : S1Expr → S1Expr → S1Expr
  | roundOp      : RoundOp → S1Expr → S1Expr

/-- Static typechecker for the unified S56 + S57 expression language. -/
def typecheckExpr : S1Expr → Option S1Type
  | .litInt _ => some .tInt
  | .litF64 _ => some .tF64
  | .litBool _ => some .tBool
  | .litStr _ => some .tUtf8String
  | .emptyArr t => some (.tArray t)
  | .singletonArr e => match typecheckExpr e with | some t => some (.tArray t) | none => none
  | .emptySet t => some (.tSet t)
  | .singletonSet e => match typecheckExpr e with | some t => some (.tSet t) | none => none
  | .emptyMap tk tv => some (.tMap tk tv)
  | .singletonMap ek ev =>
    match typecheckExpr ek, typecheckExpr ev with
    | some tk, some tv => some (.tMap tk tv)
    | _, _ => none
  | .concat e1 e2 =>
    match typecheckExpr e1, typecheckExpr e2 with
    | some t1, some t2 => typecheckConcat t1 t2
    | _, _ => none
  | .roundOp _ e =>
    match typecheckExpr e with | some .tF64 => some .tIntOrNotFinite | _ => none

/-- Dynamic evaluation result for `S1Expr`. -/
inductive EvalResult where
  | ok    : S1Val → EvalResult
  | fault : EvalResult

/-- Big-step operational semantics for the unified S56 + S57 expression language. -/
def evalExpr : S1Expr → EvalResult
  | .litInt n => .ok (.vInt n)
  | .litF64 x => .ok (.vF64 x)
  | .litBool b => .ok (.vBool b)
  | .litStr bs => .ok (.vUtf8String bs)
  | .emptyArr _ => .ok (.vArray [])
  | .singletonArr e => match evalExpr e with | .ok v => .ok (.vArray [v]) | .fault => .fault
  | .emptySet _ => .ok (.vSet [])
  | .singletonSet e => match evalExpr e with | .ok v => .ok (.vSet [v]) | .fault => .fault
  | .emptyMap _ _ => .ok (.vMap [])
  | .singletonMap ek ev =>
    match evalExpr ek, evalExpr ev with | .ok vk, .ok vv => .ok (.vMap [(vk, vv)]) | _, _ => .fault
  | .concat e1 e2 =>
    match evalExpr e1, evalExpr e2 with
    | .ok v1, .ok v2 => match evalConcat v1 v2 with | .ok v => .ok v | .typeConfusion => .fault
    | _, _ => .fault
  | .roundOp op e =>
    match evalExpr e with | .ok (.vF64 x) => .ok (.vIntOrNotFinite (evalRoundOp op x)) | _ => .fault

/-- Theorem 34 (Master S56 + S57 Progress & Preservation): Well-typed `S1Expr` evaluates without fault. -/
theorem stage1_s56_s57_soundness :
    ∀ (e : S1Expr) (t : S1Type),
      typecheckExpr e = some t →
      ∃ v, evalExpr e = .ok v ∧ ValHasType v t := by
  intro e
  induction e with
  | litInt n =>
    intro t htc; simp only [typecheckExpr, Option.some.injEq] at htc; subst htc
    exact ⟨.vInt n, rfl, ValHasType.tInt n⟩
  | litF64 x =>
    intro t htc; simp only [typecheckExpr, Option.some.injEq] at htc; subst htc
    exact ⟨.vF64 x, rfl, ValHasType.tF64 x⟩
  | litBool b =>
    intro t htc; simp only [typecheckExpr, Option.some.injEq] at htc; subst htc
    exact ⟨.vBool b, rfl, ValHasType.tBool b⟩
  | litStr bs =>
    intro t htc; simp only [typecheckExpr, Option.some.injEq] at htc; subst htc
    exact ⟨.vUtf8String bs, rfl, ValHasType.tUtf8String bs⟩
  | emptyArr ty =>
    intro t htc; simp only [typecheckExpr, Option.some.injEq] at htc; subst htc
    exact ⟨.vArray [], rfl, ValHasType.tArray (fun _ h => nomatch h)⟩
  | singletonArr e1 ih1 =>
    intro t htc; simp only [typecheckExpr] at htc
    cases ht1 : typecheckExpr e1 with
    | none => simp [ht1] at htc
    | some t1 =>
      simp only [ht1, Option.some.injEq] at htc; subst htc
      rcases ih1 t1 ht1 with ⟨v1, hev1, hty1⟩
      refine ⟨.vArray [v1], by simp [evalExpr, hev1], ValHasType.tArray ?_⟩
      intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hty1
  | emptySet ty =>
    intro t htc; simp only [typecheckExpr, Option.some.injEq] at htc; subst htc
    exact ⟨.vSet [], rfl, ValHasType.tSet (fun _ h => nomatch h)⟩
  | singletonSet e1 ih1 =>
    intro t htc; simp only [typecheckExpr] at htc
    cases ht1 : typecheckExpr e1 with
    | none => simp [ht1] at htc
    | some t1 =>
      simp only [ht1, Option.some.injEq] at htc; subst htc
      rcases ih1 t1 ht1 with ⟨v1, hev1, hty1⟩
      refine ⟨.vSet [v1], by simp [evalExpr, hev1], ValHasType.tSet ?_⟩
      intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hty1
  | emptyMap tk tv =>
    intro t htc; simp only [typecheckExpr, Option.some.injEq] at htc; subst htc
    exact ⟨.vMap [], rfl, ValHasType.tMap (fun _ h => nomatch h) (fun _ h => nomatch h)⟩
  | singletonMap ek ev ihk ihv =>
    intro t htc; simp only [typecheckExpr] at htc
    cases htk : typecheckExpr ek with
    | none => simp [htk] at htc
    | some tk =>
      cases htv : typecheckExpr ev with
      | none => simp [htk, htv] at htc
      | some tv =>
        simp only [htk, htv, Option.some.injEq] at htc; subst htc
        rcases ihk tk htk with ⟨vk, hevk, htyk⟩
        rcases ihv tv htv with ⟨vv, hevv, htyv⟩
        refine ⟨.vMap [(vk, vv)], by simp [evalExpr, hevk, hevv], ValHasType.tMap ?_ ?_⟩
        · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact htyk
        · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact htyv
  | concat e1 e2 ih1 ih2 =>
    intro t htc; simp only [typecheckExpr] at htc
    cases ht1 : typecheckExpr e1 with
    | none => simp [ht1] at htc
    | some t1 =>
      cases ht2 : typecheckExpr e2 with
      | none => simp [ht1, ht2] at htc
      | some t2 =>
        simp only [ht1, ht2] at htc
        rcases ih1 t1 ht1 with ⟨v1, hev1, hty1⟩
        rcases ih2 t2 ht2 with ⟨v2, hev2, hty2⟩
        rcases evalConcat_type_safe hty1 hty2 htc with ⟨vres, hcat, htyres⟩
        exact ⟨vres, by simp [evalExpr, hev1, hev2, hcat], htyres⟩
  | roundOp op e1 ih1 =>
    intro t htc; simp only [typecheckExpr] at htc
    cases ht1 : typecheckExpr e1 with
    | none => simp [ht1] at htc
    | some t1 =>
      cases t1 with
      | tF64 =>
        simp only [ht1, Option.some.injEq] at htc; subst htc
        rcases ih1 .tF64 ht1 with ⟨v1, hev1, hty1⟩
        cases hty1 with
        | tF64 x =>
          exact ⟨.vIntOrNotFinite (evalRoundOp op x),
                 by simp [evalExpr, hev1], ValHasType.tIntOrNotFinite _⟩
      | _ => simp [ht1] at htc

/-- Theorem 35 (End-to-End S57 Guarantee): Non-finite `roundOp` ALWAYS yields `#notFinite`. -/
theorem evalExpr_roundOp_nonFinite (op : RoundOp) (x : F64Val) (hnf : f64Class x ≠ .finite) :
    evalExpr (.roundOp op (.litF64 x)) = .ok (.vIntOrNotFinite .notFinite) := by
  simp [evalExpr, evalRoundOp_nonFinite_eq_notFinite op x hnf]

end ZedVerify.Stage1S56S57ConcatFloorNotFiniteSound
