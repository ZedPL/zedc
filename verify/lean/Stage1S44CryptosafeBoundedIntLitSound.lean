/-
  Stage1S44CryptosafeBoundedIntLitSound.lean — Zero-trust Lean 4.36.0 soundness proof (#442)
  for CLAUDE_AUDIT S44: `@cryptosafe` Bounded Integer Literals, BigInt Handle Isolation,
  Exact 64-Bit ALU/Bitwise/Compare Equivalence, and `csprng_le64 -> (hi, lo)` Uniformity.

  Models and proves:
  1. Signed 64-bit bounds `[-2^63, 2^63 - 1]` and tagged BigInt handles
     `(0x5A45444249 << 24) | slot` (`rt_shim.c`), proving `0xFFFF_FFFF_FFFF_FFFF` (`2^64 - 1`)
     exceeds `I64_MAX` and lowers to a tagged BigInt handle, while all 32-bit halves fit strictly
     within signed 64-bit bounds and are disjoint from BigInt handles.
  2. Unchecked 64-bit ALU (`add`, `sub`, `bitAnd`, `bitOr`, `bitXor`, `shl`, `shr`) and
     signed 64-bit comparison (`lt`, `le`, `eq`, `ne`, `gt`, `ge`) semantics versus exact
     arbitrary-precision mathematical `Int` semantics, plus a concrete counterexample showing
     how a BigInt handle for `0xFFFF_FFFF_FFFF_FFFF` corrupts unchecked 64-bit `bitAnd`.
  3. Static `@cryptosafe` literal/constant bound gate + `ir_validate` operand check:
     proves that for every `@cryptosafe` function accepted by the static bound gate and
     `ir_validate`, NO BigInt handle can reach an unchecked 64-bit operation, and every
     bitmask/shift/add/sub/cmp agrees EXACTLY with mathematical `Int` on signed 64-bit inputs.
  4. Two-32-bit-halves `csprng_le64 -> (hi, lo)` decoding (`le32` shift/or equivalence) and
     reconstruction `hi * 2^32 + lo`: proves it is a bijection onto `[0, 2^64 - 1]` with both
     halves strictly inside signed 64-bit bounds, and proves rejection-sampled reduction
     preserves exact uniform distribution over `[0, span - 1]` for every `0 < span <= 2^64`.

  Standalone zero-trust Lean 4.36.0 proof (zero imports, zero sorry/admit/axiom/unsafe/
  opaque/partial/noncomputable/native_decide/implemented_by/extern/run_elab/run_meta/elab/
  initialize/#eval).
-/

namespace ZedVerify.Stage1S44CryptosafeBoundedIntLitSound

/-! ============================================================================
    PART 1: SIGNED 64-BIT BOUNDS AND TAGGED BIGINT HANDLES
    ============================================================================ -/

/-- Minimum signed 64-bit integer: `-2^63 = -9223372036854775808`. -/
def I64_MIN : Int := -(2 ^ 63)

/-- Maximum signed 64-bit integer: `2^63 - 1 = 9223372036854775807`. -/
def I64_MAX : Int := 2 ^ 63 - 1

/-- Unsigned 32-bit modulus: `2^32 = 4294967296`. -/
def U32_LIMIT : Nat := 2 ^ 32

/-- Maximum unsigned 32-bit integer: `2^32 - 1 = 0xFFFF_FFFF`. -/
def U32_MAX : Nat := 2 ^ 32 - 1

/-- Unsigned 64-bit modulus: `2^64 = 18446744073709551616`. -/
def U64_LIMIT : Nat := 2 ^ 64

/-- Maximum unsigned 64-bit integer: `2^64 - 1 = 0xFFFF_FFFF_FFFF_FFFF`. -/
def U64_MAX : Nat := 2 ^ 64 - 1

/-- 40-bit BigInt handle tag prefix (`0x5A45444249`, ASCII `"ZEDBI"`). -/
def BI_TAG_PREFIX : Nat := 0x5A45444249

/-- 24-bit BigInt slot space (`2^24 = 16777216`). -/
def BI_SLOT_LIMIT : Nat := 2 ^ 24

/-- Lower bound of tagged BigInt handle words (`0x5A45444249000000`). -/
def BI_TAG_BASE : Nat := BI_TAG_PREFIX * BI_SLOT_LIMIT

/-- Upper bound of tagged BigInt handle words (`0x5A45444249FFFFFF`). -/
def BI_TAG_MAX : Nat := BI_TAG_BASE + (BI_SLOT_LIMIT - 1)

/-- Signed 64-bit range predicate: `x ∈ [-2^63, 2^63 - 1]`. -/
def inSigned64 (x : Int) : Prop :=
  I64_MIN ≤ x ∧ x ≤ I64_MAX

/-- Decidable Boolean check for signed 64-bit range membership. -/
def inSigned64b (x : Int) : Bool :=
  decide (I64_MIN ≤ x) && decide (x ≤ I64_MAX)

/-- Constructs the 64-bit tagged BigInt handle `(0x5A45444249 << 24) | (slot & 0xFFFFFF)`. -/
def mkBigIntHandle (slot : Nat) : Nat :=
  BI_TAG_BASE + (slot % BI_SLOT_LIMIT)

/-- Predicate identifying a 64-bit word carrying the `"ZEDBI"` BigInt tag prefix. -/
def isBigIntHandleWord (w : Nat) : Prop :=
  BI_TAG_BASE ≤ w ∧ w ≤ BI_TAG_MAX

/-- Runtime 64-bit value representation in Stage-1 / `rt_shim.c`:
    either an unboxed signed 64-bit integer or a tagged BigInt heap handle. -/
inductive RtVal where
  | raw64 (v : Int)
  | bigInt (slot : Nat) (mathVal : Int)
  deriving DecidableEq

/-- Extracts the exact mathematical integer denoted by a runtime value. -/
def RtVal.mathVal : RtVal → Int
  | .raw64 v => v
  | .bigInt _ z => z

/-- Predicate asserting a runtime value is an unboxed raw 64-bit integer. -/
def RtVal.isRaw64 : RtVal → Prop
  | .raw64 _ => True
  | .bigInt _ _ => False

/-- Predicate asserting a runtime value is a tagged BigInt handle. -/
def RtVal.isBigInt : RtVal → Prop
  | .raw64 _ => False
  | .bigInt _ _ => True

/-- Two's-complement 64-bit machine bit-pattern of an integer (`x mod 2^64`). -/
def toWord64 (x : Int) : Nat :=
  (x % (U64_LIMIT : Int)).toNat

/-- Raw 64-bit machine word stored in a CPU register for a runtime value. -/
def RtVal.word64 : RtVal → Nat
  | .raw64 v => toWord64 v
  | .bigInt slot _ => mkBigIntHandle slot

/-- Well-formedness invariant on runtime values. -/
def RtVal.wellFormed : RtVal → Prop
  | .raw64 v => inSigned64 v
  | .bigInt slot _ => slot < BI_SLOT_LIMIT

/-- Compiler literal lowering: fits in signed 64-bit -> unboxed `raw64`,
    otherwise boxed into a tagged BigInt handle at `slot`. -/
def lowerIntLit (z : Int) (slot : Nat) : RtVal :=
  if inSigned64b z then .raw64 z else .bigInt slot z

/-- Theorem 1: `inSigned64b` reflects `inSigned64` exactly. -/
theorem inSigned64b_iff (x : Int) : inSigned64b x = true ↔ inSigned64 x := by
  unfold inSigned64b inSigned64
  simp [Bool.and_eq_true]

/-- Theorem 2: `0xFFFF_FFFF_FFFF_FFFF` (`U64_MAX`) exceeds `I64_MAX` and is NOT a signed 64-bit integer. -/
theorem u64_max_exceeds_i64_max : ¬ inSigned64 (U64_MAX : Int) := by
  simp only [inSigned64, I64_MIN, I64_MAX, U64_MAX]
  omega

/-- Theorem 3: Every unsigned 32-bit half `[0, 2^32 - 1]` fits strictly in signed 64-bit bounds. -/
theorem u32_in_signed64 (n : Nat) (h : n < U32_LIMIT) : inSigned64 (n : Int) := by
  simp only [inSigned64, I64_MIN, I64_MAX, U32_LIMIT] at *
  omega

/-- Theorem 4: Every constructed BigInt handle lies in `[0x5A45444249000000, 0x5A45444249FFFFFF]`. -/
theorem mkBigIntHandle_in_tag_range (slot : Nat) :
    isBigIntHandleWord (mkBigIntHandle slot) := by
  simp only [isBigIntHandleWord, mkBigIntHandle, BI_TAG_MAX, BI_TAG_BASE, BI_TAG_PREFIX, BI_SLOT_LIMIT]
  have hmod : slot % (2 ^ 24) < 2 ^ 24 := Nat.mod_lt slot (by decide)
  omega

/-- Theorem 5: `mkBigIntHandle` is injective on valid 24-bit slots. -/
theorem mkBigIntHandle_injective (s1 s2 : Nat)
    (h1 : s1 < BI_SLOT_LIMIT) (h2 : s2 < BI_SLOT_LIMIT)
    (heq : mkBigIntHandle s1 = mkBigIntHandle s2) : s1 = s2 := by
  unfold mkBigIntHandle at heq
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq
  omega

/-- Theorem 6: No unsigned 32-bit value can collide with any tagged BigInt handle word. -/
theorem mkBigIntHandle_disjoint_from_u32 (n slot : Nat) (hn : n < U32_LIMIT) :
    n ≠ mkBigIntHandle slot := by
  have htag := mkBigIntHandle_in_tag_range slot
  simp only [isBigIntHandleWord, BI_TAG_BASE, BI_TAG_PREFIX, BI_SLOT_LIMIT, U32_LIMIT] at *
  omega

/-- Helper: negative integer `v ∈ [-2^63, -1]` satisfies `v % 2^64 = v + 2^64`. -/
theorem neg_i64_emod_u64 (v : Int) (hlo : I64_MIN ≤ v) (hneg : v < 0) :
    v % (U64_LIMIT : Int) = v + (U64_LIMIT : Int) := by
  simp only [I64_MIN, U64_LIMIT] at *
  omega

/-- Theorem 7: Negative signed 64-bit two's-complement words have bit 63 set (`>= 2^63`)
    and are strictly above `BI_TAG_MAX`, so they never collide with BigInt handles. -/
theorem mkBigIntHandle_disjoint_from_neg_i64 (v : Int) (slot : Nat)
    (hlo : I64_MIN ≤ v) (hneg : v < 0) :
    toWord64 v ≠ mkBigIntHandle slot := by
  have htag := mkBigIntHandle_in_tag_range slot
  have hmod := neg_i64_emod_u64 v hlo hneg
  simp only [toWord64, hmod, isBigIntHandleWord, BI_TAG_MAX, BI_TAG_BASE, BI_TAG_PREFIX,
    BI_SLOT_LIMIT, I64_MIN, U64_LIMIT] at *
  omega

/-- Theorem 8: `lowerIntLit` produces `.raw64 z` if and only if `inSigned64 z`. -/
theorem lowerIntLit_raw64_iff (z : Int) (slot : Nat) :
    lowerIntLit z slot = .raw64 z ↔ inSigned64 z := by
  unfold lowerIntLit
  cases h : inSigned64b z with
  | true =>
    have hs : inSigned64 z := (inSigned64b_iff z).mp h
    simp [hs]
  | false =>
    have hns : ¬ inSigned64 z := by
      intro hs
      have ht := (inSigned64b_iff z).mpr hs
      rw [h] at ht
      cases ht
    simp [hns]

/-- Theorem 9: Out-of-range integer literals always lower to tagged BigInt handles. -/
theorem lowerIntLit_bigInt_of_oob (z : Int) (slot : Nat) (hoob : ¬ inSigned64 z) :
    lowerIntLit z slot = .bigInt slot z := by
  unfold lowerIntLit
  have hf : inSigned64b z = false := by
    cases h : inSigned64b z with
    | false => rfl
    | true => exact False.elim (hoob ((inSigned64b_iff z).mp h))
  simp [hf]

/-- Theorem 10: Concrete `S44` witness — `0xFFFF_FFFF_FFFF_FFFF` lowers to a tagged BigInt handle. -/
theorem lowerIntLit_u64_max_is_bigInt (slot : Nat) :
    lowerIntLit (U64_MAX : Int) slot = .bigInt slot (U64_MAX : Int) :=
  lowerIntLit_bigInt_of_oob (U64_MAX : Int) slot u64_max_exceeds_i64_max

/-- Theorem 11: `lowerIntLit` always preserves the mathematical value `z`. -/
theorem lowerIntLit_preserves_mathVal (z : Int) (slot : Nat) :
    (lowerIntLit z slot).mathVal = z := by
  unfold lowerIntLit
  cases inSigned64b z <;> rfl

/-! ============================================================================
    PART 2: UNCHECKED 64-BIT ALU / BITWISE / COMPARE VS MATHEMATICAL INT
    ============================================================================ -/

/-- Unchecked 64-bit ALU and bitwise opcodes lowered in `@cryptosafe`. -/
inductive AluOp where
  | add
  | sub
  | bitAnd
  | bitOr
  | bitXor
  | shl
  | shr
  deriving DecidableEq

/-- Signed 64-bit comparison opcodes lowered in `@cryptosafe`. -/
inductive CmpOp where
  | lt
  | le
  | eq
  | ne
  | gt
  | ge
  deriving DecidableEq

/-- Signed 64-bit two's-complement wraparound: maps any `Int` into `[-2^63, 2^63 - 1]`. -/
def wrapSigned64 (x : Int) : Int :=
  let m := x % (U64_LIMIT : Int)
  if m < (2 ^ 63 : Int) then m else m - (U64_LIMIT : Int)

/-- Decodes a 64-bit machine word `w < 2^64` as a signed 64-bit integer. -/
def wordToSigned64 (w : Nat) : Int :=
  wrapSigned64 (w : Int)

/-- Unchecked 64-bit machine ALU execution directly on 64-bit machine words. -/
def execAluWord64 (op : AluOp) (w1 w2 : Nat) : RtVal :=
  match op with
  | .add => .raw64 (wrapSigned64 (wordToSigned64 w1 + wordToSigned64 w2))
  | .sub => .raw64 (wrapSigned64 (wordToSigned64 w1 - wordToSigned64 w2))
  | .bitAnd => .raw64 (wordToSigned64 ((w1 &&& w2) % U64_LIMIT))
  | .bitOr => .raw64 (wordToSigned64 ((w1 ||| w2) % U64_LIMIT))
  | .bitXor => .raw64 (wordToSigned64 ((w1 ^^^ w2) % U64_LIMIT))
  | .shl => .raw64 (wordToSigned64 ((w1 <<< (w2 % 64)) % U64_LIMIT))
  | .shr => .raw64 (wordToSigned64 ((w1 >>> (w2 % 64)) % U64_LIMIT))

/-- Unchecked 64-bit machine ALU execution on runtime values (reads raw `word64` bits). -/
def execAluMachine (op : AluOp) (v1 v2 : RtVal) : RtVal :=
  execAluWord64 op v1.word64 v2.word64

/-- Exact arbitrary-precision mathematical `Int` ALU semantics. -/
def execAluMath (op : AluOp) (a b : Int) : Int :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .bitAnd => ((a.toNat &&& b.toNat) : Int)
  | .bitOr => ((a.toNat ||| b.toNat) : Int)
  | .bitXor => ((a.toNat ^^^ b.toNat) : Int)
  | .shl => ((a.toNat * (2 ^ b.toNat) : Nat) : Int)
  | .shr => ((a.toNat / (2 ^ b.toNat) : Nat) : Int)

/-- Signed comparison on two mathematical integers (returns `1` for true, `0` for false). -/
def execCmpMath (op : CmpOp) (a b : Int) : Int :=
  let bres : Bool :=
    match op with
    | .lt => decide (a < b)
    | .le => decide (a ≤ b)
    | .eq => decide (a = b)
    | .ne => decide (a ≠ b)
    | .gt => decide (a > b)
    | .ge => decide (a ≥ b)
  if bres then 1 else 0

/-- Unchecked 64-bit machine comparison directly on signed 64-bit decoded words. -/
def execCmpMachine (op : CmpOp) (v1 v2 : RtVal) : RtVal :=
  .raw64 (execCmpMath op (wordToSigned64 v1.word64) (wordToSigned64 v2.word64))

/-- Theorem 12: `wrapSigned64` is the identity on every integer in `[-2^63, 2^63 - 1]`. -/
theorem wrapSigned64_id_of_inSigned64 (x : Int) (hx : inSigned64 x) :
    wrapSigned64 x = x := by
  unfold wrapSigned64
  dsimp only
  split
  · simp only [inSigned64, I64_MIN, I64_MAX, U64_LIMIT] at *; omega
  · simp only [inSigned64, I64_MIN, I64_MAX, U64_LIMIT] at *; omega

/-- Theorem 13: Round-trip `wordToSigned64 (toWord64 x) = x` for all `x ∈ [-2^63, 2^63 - 1]`. -/
theorem wordToSigned64_toWord64 (x : Int) (hx : inSigned64 x) :
    wordToSigned64 (toWord64 x) = x := by
  unfold wordToSigned64 toWord64 wrapSigned64
  dsimp only
  split
  · simp only [inSigned64, I64_MIN, I64_MAX, U64_LIMIT] at *; omega
  · simp only [inSigned64, I64_MIN, I64_MAX, U64_LIMIT] at *; omega

/-- Theorem 14: Unchecked 64-bit `add` agrees exactly with mathematical `Int` addition
    whenever both operands and their sum lie in `[-2^63, 2^63 - 1]`. -/
theorem unchecked_add_exact (a b : Int)
    (ha : inSigned64 a) (hb : inSigned64 b) (hsum : inSigned64 (a + b)) :
    execAluMachine .add (.raw64 a) (.raw64 b) = .raw64 (execAluMath .add a b) := by
  simp only [execAluMachine, execAluWord64, execAluMath, RtVal.word64]
  rw [wordToSigned64_toWord64 a ha, wordToSigned64_toWord64 b hb,
      wrapSigned64_id_of_inSigned64 (a + b) hsum]

/-- Theorem 15: Unchecked 64-bit `sub` agrees exactly with mathematical `Int` subtraction
    whenever both operands and their difference lie in `[-2^63, 2^63 - 1]`. -/
theorem unchecked_sub_exact (a b : Int)
    (ha : inSigned64 a) (hb : inSigned64 b) (hdiff : inSigned64 (a - b)) :
    execAluMachine .sub (.raw64 a) (.raw64 b) = .raw64 (execAluMath .sub a b) := by
  simp only [execAluMachine, execAluWord64, execAluMath, RtVal.word64]
  rw [wordToSigned64_toWord64 a ha, wordToSigned64_toWord64 b hb,
      wrapSigned64_id_of_inSigned64 (a - b) hdiff]

/-- Theorem 16: Every unchecked 64-bit comparison agrees exactly with mathematical `Int`
    comparison on all signed 64-bit inputs. -/
theorem unchecked_cmp_exact (op : CmpOp) (a b : Int)
    (ha : inSigned64 a) (hb : inSigned64 b) :
    execCmpMachine op (.raw64 a) (.raw64 b) = .raw64 (execCmpMath op a b) := by
  simp only [execCmpMachine, RtVal.word64]
  rw [wordToSigned64_toWord64 a ha, wordToSigned64_toWord64 b hb]

/-- Helper: `toWord64` of a non-negative integer `≤ I64_MAX` is simply `a.toNat`. -/
theorem toWord64_of_nonneg (a : Int) (hlo : 0 ≤ a) (hhi : a ≤ I64_MAX) :
    toWord64 a = a.toNat := by
  simp only [toWord64, I64_MAX, U64_LIMIT] at *
  omega

/-- Helper: bitwise AND of two naturals `< 2^k` stays `< 2^k`. -/
theorem nat_and_lt_pow2 (a b k : Nat) (ha : a < 2 ^ k) : (a &&& b) < 2 ^ k := by
  have hle : (a &&& b) ≤ a := Nat.and_le_left
  omega

/-- Helper: bitwise OR of two naturals `< 2^k` stays `< 2^k`. -/
theorem nat_or_lt_pow2 (a b k : Nat) (ha : a < 2 ^ k) (hb : b < 2 ^ k) : (a ||| b) < 2 ^ k :=
  Nat.or_lt_two_pow ha hb

/-- Helper: bitwise XOR of two naturals `< 2^k` stays `< 2^k`. -/
theorem nat_xor_lt_pow2 (a b k : Nat) (ha : a < 2 ^ k) (hb : b < 2 ^ k) : (a ^^^ b) < 2 ^ k :=
  Nat.xor_lt_two_pow ha hb

/-- Helper: `wordToSigned64 (n % U64_LIMIT) = (n : Int)` for `n < 2^63`. -/
theorem wordToSigned64_mod_of_lt_i64 (n : Nat) (hn : n < 2 ^ 63) :
    wordToSigned64 (n % U64_LIMIT) = (n : Int) := by
  have hmod : n % U64_LIMIT = n := by
    unfold U64_LIMIT; exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  unfold wordToSigned64
  have hin : inSigned64 (n : Int) := by
    simp only [inSigned64, I64_MIN, I64_MAX]; omega
  exact wrapSigned64_id_of_inSigned64 (n : Int) hin

/-- Theorem 17: Unchecked 64-bit `bitAnd` agrees exactly with mathematical `Int` bitmasking
    on all non-negative signed 64-bit inputs. -/
theorem unchecked_bitAnd_exact (a b : Int)
    (ha0 : 0 ≤ a) (ha1 : a ≤ I64_MAX) (hb0 : 0 ≤ b) (hb1 : b ≤ I64_MAX) :
    execAluMachine .bitAnd (.raw64 a) (.raw64 b) = .raw64 (execAluMath .bitAnd a b) := by
  simp only [execAluMachine, execAluWord64, execAluMath, RtVal.word64]
  rw [toWord64_of_nonneg a ha0 ha1, toWord64_of_nonneg b hb0 hb1]
  have haNat : a.toNat < 2 ^ 63 := by simp only [I64_MAX] at ha1; omega
  have handLt : (a.toNat &&& b.toNat) < 2 ^ 63 := nat_and_lt_pow2 a.toNat b.toNat 63 haNat
  rw [wordToSigned64_mod_of_lt_i64 _ handLt]

/-- Theorem 18: Unchecked 64-bit `bitOr` agrees exactly with mathematical `Int` bitwise OR
    on all non-negative signed 64-bit inputs. -/
theorem unchecked_bitOr_exact (a b : Int)
    (ha0 : 0 ≤ a) (ha1 : a ≤ I64_MAX) (hb0 : 0 ≤ b) (hb1 : b ≤ I64_MAX) :
    execAluMachine .bitOr (.raw64 a) (.raw64 b) = .raw64 (execAluMath .bitOr a b) := by
  simp only [execAluMachine, execAluWord64, execAluMath, RtVal.word64]
  rw [toWord64_of_nonneg a ha0 ha1, toWord64_of_nonneg b hb0 hb1]
  have haNat : a.toNat < 2 ^ 63 := by simp only [I64_MAX] at ha1; omega
  have hbNat : b.toNat < 2 ^ 63 := by simp only [I64_MAX] at hb1; omega
  have horLt : (a.toNat ||| b.toNat) < 2 ^ 63 := nat_or_lt_pow2 a.toNat b.toNat 63 haNat hbNat
  rw [wordToSigned64_mod_of_lt_i64 _ horLt]

/-- Theorem 19: Unchecked 64-bit `bitXor` agrees exactly with mathematical `Int` bitwise XOR
    on all non-negative signed 64-bit inputs. -/
theorem unchecked_bitXor_exact (a b : Int)
    (ha0 : 0 ≤ a) (ha1 : a ≤ I64_MAX) (hb0 : 0 ≤ b) (hb1 : b ≤ I64_MAX) :
    execAluMachine .bitXor (.raw64 a) (.raw64 b) = .raw64 (execAluMath .bitXor a b) := by
  simp only [execAluMachine, execAluWord64, execAluMath, RtVal.word64]
  rw [toWord64_of_nonneg a ha0 ha1, toWord64_of_nonneg b hb0 hb1]
  have haNat : a.toNat < 2 ^ 63 := by simp only [I64_MAX] at ha1; omega
  have hbNat : b.toNat < 2 ^ 63 := by simp only [I64_MAX] at hb1; omega
  have hxorLt : (a.toNat ^^^ b.toNat) < 2 ^ 63 := nat_xor_lt_pow2 a.toNat b.toNat 63 haNat hbNat
  rw [wordToSigned64_mod_of_lt_i64 _ hxorLt]

/-- Theorem 20: Unchecked 64-bit `shl` agrees exactly with mathematical `a * 2^s`
    whenever `0 ≤ a`, `0 ≤ s < 63`, and `a * 2^s < 2^63`. -/
theorem unchecked_shl_exact (a s : Int)
    (ha0 : 0 ≤ a) (ha1 : a ≤ I64_MAX)
    (hs0 : 0 ≤ s) (hs1 : s < 63)
    (hres : a.toNat * (2 ^ s.toNat) < 2 ^ 63) :
    execAluMachine .shl (.raw64 a) (.raw64 s) = .raw64 (execAluMath .shl a s) := by
  simp only [execAluMachine, execAluWord64, execAluMath, RtVal.word64]
  have hsmax : s ≤ I64_MAX := by simp only [I64_MAX]; omega
  rw [toWord64_of_nonneg a ha0 ha1, toWord64_of_nonneg s hs0 hsmax]
  have hsMod : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt (by omega)
  rw [hsMod, Nat.shiftLeft_eq]
  rw [wordToSigned64_mod_of_lt_i64 _ hres]

/-- Theorem 21: Unchecked 64-bit `shr` agrees exactly with mathematical `a / 2^s`
    for all non-negative signed 64-bit `a` and shift amount `0 ≤ s < 64`. -/
theorem unchecked_shr_exact (a s : Int)
    (ha0 : 0 ≤ a) (ha1 : a ≤ I64_MAX)
    (hs0 : 0 ≤ s) (hs1 : s < 64) :
    execAluMachine .shr (.raw64 a) (.raw64 s) = .raw64 (execAluMath .shr a s) := by
  simp only [execAluMachine, execAluWord64, execAluMath, RtVal.word64]
  have hsmax : s ≤ I64_MAX := by simp only [I64_MAX]; omega
  rw [toWord64_of_nonneg a ha0 ha1, toWord64_of_nonneg s hs0 hsmax]
  have hsMod : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt (by omega)
  rw [hsMod, Nat.shiftRight_eq_div_pow]
  have haNat : a.toNat < 2 ^ 63 := by simp only [I64_MAX] at ha1; omega
  have hdivLt : a.toNat / 2 ^ s.toNat < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) haNat
  rw [wordToSigned64_mod_of_lt_i64 _ hdivLt]

/-- Theorem 22 (S44 Negative Control): Feeding the lowered BigInt handle for
    `0xFFFF_FFFF_FFFF_FFFF` (at `slot = 1`, word `0x5A45444249000001`) into unchecked
    64-bit `bitAnd` with `0xFFFF_FFFF` corrupts the result (`0x49000001 ≠ 0xFFFFFFFF`). -/
theorem bigint_handle_corrupts_unchecked_bitAnd :
    let vMask := lowerIntLit (U64_MAX : Int) 1
    let vLow32 := lowerIntLit (U32_MAX : Int) 0
    execAluMachine .bitAnd vLow32 vMask = .raw64 (0x49000001 : Int) ∧
    (execAluMachine .bitAnd vLow32 vMask).mathVal ≠ (U32_MAX : Int) := by
  decide

/-! ============================================================================
    PART 3: @cryptosafe STATIC BOUND GATE + ir_validate OPERAND CHECK
    ============================================================================ -/

/-- SSA register identifier. -/
abbrev Reg := Nat

/-- Proven closed integer interval `[lo, hi]`. -/
structure Interval where
  lo : Int
  hi : Int
  deriving DecidableEq

/-- An interval is valid signed 64-bit iff `I64_MIN ≤ lo ≤ hi ≤ I64_MAX`. -/
def Interval.valid64 (iv : Interval) : Prop :=
  I64_MIN ≤ iv.lo ∧ iv.lo ≤ iv.hi ∧ iv.hi ≤ I64_MAX

/-- Boolean check for `Interval.valid64`. -/
def Interval.valid64b (iv : Interval) : Bool :=
  decide (I64_MIN ≤ iv.lo) && decide (iv.lo ≤ iv.hi) && decide (iv.hi ≤ I64_MAX)

/-- Value `x` lies within interval `iv`. -/
def Interval.contains (iv : Interval) (x : Int) : Prop :=
  iv.lo ≤ x ∧ x ≤ iv.hi

/-- Compact `@cryptosafe` IR instruction. -/
inductive CsInstr where
  | loadConst (dst : Reg) (z : Int) (slot : Nat)
  | alu (dst : Reg) (op : AluOp) (lhs rhs : Reg)
  | cmp (dst : Reg) (op : CmpOp) (lhs rhs : Reg)
  deriving DecidableEq

/-- Static interval transfer function for `@cryptosafe` ALU/bitwise ops.
    Mirrors `static_crypto_iv.zed`: fails closed (`none`) unless both operands
    and the resulting interval are provably within signed 64-bit bounds. -/
def evalAluIv (op : AluOp) (l r : Interval) : Option Interval :=
  if !l.valid64b || !r.valid64b then
    none
  else
    match op with
    | .add =>
      let iv : Interval := { lo := l.lo + r.lo, hi := l.hi + r.hi }
      if iv.valid64b then some iv else none
    | .sub =>
      let iv : Interval := { lo := l.lo - r.hi, hi := l.hi - r.lo }
      if iv.valid64b then some iv else none
    | .bitAnd =>
      if decide (0 ≤ l.lo) && decide (0 ≤ r.lo) then
        some { lo := 0, hi := min l.hi r.hi }
      else
        none
    | .bitOr =>
      if decide (0 ≤ l.lo) && decide (0 ≤ r.lo) then
        some { lo := 0, hi := I64_MAX }
      else
        none
    | .bitXor =>
      if decide (0 ≤ l.lo) && decide (0 ≤ r.lo) then
        some { lo := 0, hi := I64_MAX }
      else
        none
    | .shl =>
      if decide (0 ≤ l.lo) && decide (0 ≤ r.lo) && decide (r.hi < 63) then
        let maxOut := l.hi.toNat * (2 ^ r.hi.toNat)
        if decide (maxOut < 2 ^ 63) then
          some { lo := 0, hi := ((maxOut : Nat) : Int) }
        else
          none
      else
        none
    | .shr =>
      if decide (0 ≤ l.lo) && decide (0 ≤ r.lo) && decide (r.hi < 64) then
        some { lo := 0, hi := l.hi }
      else
        none

/-- Static interval environment mapping SSA registers to proven signed 64-bit intervals. -/
abbrev IvEnv := Reg → Option Interval

/-- Functional update on `IvEnv`. -/
def IvEnv.set (env : IvEnv) (r : Reg) (iv : Interval) : IvEnv :=
  fun x => if x = r then some iv else env x

/-- `@cryptosafe` static literal/constant & operand bound gate on a single instruction. -/
def staticCheckInstr (env : IvEnv) (ins : CsInstr) : Option IvEnv :=
  match ins with
  | .loadConst dst z _ =>
    if inSigned64b z then
      some (env.set dst { lo := z, hi := z })
    else
      none
  | .alu dst op lhs rhs =>
    match env lhs, env rhs with
    | some l, some r =>
      match evalAluIv op l r with
      | some outIv => some (env.set dst outIv)
      | none => none
    | _, _ => none
  | .cmp dst _ lhs rhs =>
    match env lhs, env rhs with
    | some l, some r =>
      if l.valid64b && r.valid64b then
        some (env.set dst { lo := 0, hi := 1 })
      else
        none
    | _, _ => none

/-- `@cryptosafe` static bound gate across an entire instruction sequence. -/
def staticCheckFunc : IvEnv → List CsInstr → Option IvEnv
  | env, [] => some env
  | env, ins :: rest =>
    match staticCheckInstr env ins with
    | some env' => staticCheckFunc env' rest
    | none => none

/-- `ir_validate` raw-64 operand tracker: maps each register to `true` iff proven non-BigInt raw64. -/
abbrev Raw64Env := Reg → Bool

/-- Functional update on `Raw64Env`. -/
def Raw64Env.set (env : Raw64Env) (r : Reg) (v : Bool) : Raw64Env :=
  fun x => if x = r then v else env x

/-- `ir_validate` operand check on a single instruction:
    rejects any out-of-range integer constant or any ALU/CMP operand not proven raw64. -/
def irValidateInstr (renv : Raw64Env) (ins : CsInstr) : Option Raw64Env :=
  match ins with
  | .loadConst dst z _ =>
    if inSigned64b z then some (renv.set dst true) else none
  | .alu dst _ lhs rhs =>
    if renv lhs && renv rhs then some (renv.set dst true) else none
  | .cmp dst _ lhs rhs =>
    if renv lhs && renv rhs then some (renv.set dst true) else none

/-- `ir_validate` across an entire instruction sequence. -/
def irValidateFunc : Raw64Env → List CsInstr → Option Raw64Env
  | renv, [] => some renv
  | renv, ins :: rest =>
    match irValidateInstr renv ins with
    | some renv' => irValidateFunc renv' rest
    | none => none

/-- Machine register file holding runtime values (`RtVal`). -/
abbrev RegState := Reg → RtVal

/-- Mathematical register file holding arbitrary-precision `Int`. -/
abbrev MathState := Reg → Int

/-- Functional update on `RegState`. -/
def RegState.set (st : RegState) (r : Reg) (v : RtVal) : RegState :=
  fun x => if x = r then v else st x

/-- Functional update on `MathState`. -/
def MathState.set (st : MathState) (r : Reg) (z : Int) : MathState :=
  fun x => if x = r then z else st x

/-- Unchecked 64-bit machine execution of a single instruction. -/
def execInstrMachine (st : RegState) (ins : CsInstr) : RegState :=
  match ins with
  | .loadConst dst z slot => st.set dst (lowerIntLit z slot)
  | .alu dst op lhs rhs => st.set dst (execAluMachine op (st lhs) (st rhs))
  | .cmp dst op lhs rhs => st.set dst (execCmpMachine op (st lhs) (st rhs))

/-- Exact arbitrary-precision mathematical execution of a single instruction. -/
def execInstrMath (st : MathState) (ins : CsInstr) : MathState :=
  match ins with
  | .loadConst dst z _ => st.set dst z
  | .alu dst op lhs rhs => st.set dst (execAluMath op (st lhs) (st rhs))
  | .cmp dst op lhs rhs => st.set dst (execCmpMath op (st lhs) (st rhs))

/-- Machine execution of a full instruction sequence. -/
def execFuncMachine : RegState → List CsInstr → RegState
  | st, [] => st
  | st, ins :: rest => execFuncMachine (execInstrMachine st ins) rest

/-- Mathematical execution of a full instruction sequence. -/
def execFuncMath : MathState → List CsInstr → MathState
  | st, [] => st
  | st, ins :: rest => execFuncMath (execInstrMath st ins) rest

/-- Predicate: an instruction reads NO BigInt handle from `st`. -/
def noBigIntRead (st : RegState) (ins : CsInstr) : Prop :=
  match ins with
  | .loadConst _ _ _ => True
  | .alu _ _ lhs rhs => (st lhs).isRaw64 ∧ (st rhs).isRaw64
  | .cmp _ _ lhs rhs => (st lhs).isRaw64 ∧ (st rhs).isRaw64

/-- Predicate: NO BigInt handle is read at any step of executing `prog` from `st`. -/
def noBigIntReadTrace : RegState → List CsInstr → Prop
  | _, [] => True
  | st, ins :: rest => noBigIntRead st ins ∧ noBigIntReadTrace (execInstrMachine st ins) rest

/-- Consistency invariant linking `IvEnv`, `RegState`, and `MathState`:
    every register in `env` has a valid signed 64-bit interval, holds `.raw64 (mst r)`,
    and `mst r` lies inside its proven interval. -/
def stateConsistent (env : IvEnv) (st : RegState) (mst : MathState) : Prop :=
  ∀ r iv, env r = some iv → iv.valid64 ∧ st r = .raw64 (mst r) ∧ iv.contains (mst r)

/-- Theorem 23: `Interval.valid64b` reflects `Interval.valid64`. -/
theorem valid64b_iff (iv : Interval) : iv.valid64b = true ↔ iv.valid64 := by
  unfold Interval.valid64b Interval.valid64
  simp [Bool.and_eq_true, and_assoc]

/-- Theorem 24: Any value contained in a valid 64-bit interval satisfies `inSigned64`. -/
theorem valid64_contains_inSigned64 (iv : Interval) (x : Int)
    (hv : iv.valid64) (hc : iv.contains x) : inSigned64 x := by
  unfold Interval.valid64 Interval.contains inSigned64 at *
  omega

/-- Theorem 25: `staticCheckInstr` rejects every out-of-range integer literal (`¬ inSigned64 z`). -/
theorem static_gate_rejects_oob_const (env : IvEnv) (dst : Reg) (z : Int) (slot : Nat)
    (hoob : ¬ inSigned64 z) :
    staticCheckInstr env (.loadConst dst z slot) = none := by
  unfold staticCheckInstr
  have hf : inSigned64b z = false := by
    cases h : inSigned64b z with
    | false => rfl
    | true => exact False.elim (hoob ((inSigned64b_iff z).mp h))
  simp [hf]

/-- Theorem 26: `irValidateInstr` rejects every out-of-range integer literal (`¬ inSigned64 z`). -/
theorem ir_validate_rejects_oob_const (renv : Raw64Env) (dst : Reg) (z : Int) (slot : Nat)
    (hoob : ¬ inSigned64 z) :
    irValidateInstr renv (.loadConst dst z slot) = none := by
  unfold irValidateInstr
  have hf : inSigned64b z = false := by
    cases h : inSigned64b z with
    | false => rfl
    | true => exact False.elim (hoob ((inSigned64b_iff z).mp h))
  simp [hf]

/-- Helper: `IvEnv` agreement with `Raw64Env`. -/
def ivRefinesRaw64 (env : IvEnv) (renv : Raw64Env) : Prop :=
  ∀ r iv, env r = some iv → renv r = true

/-- Theorem 27: Every instruction accepted by `staticCheckInstr` is also accepted by
    `irValidateInstr`, preserving `ivRefinesRaw64`. -/
theorem static_gate_implies_ir_validate_step (env env' : IvEnv) (renv : Raw64Env) (ins : CsInstr)
    (href : ivRefinesRaw64 env renv)
    (hchk : staticCheckInstr env ins = some env') :
    ∃ renv', irValidateInstr renv ins = some renv' ∧ ivRefinesRaw64 env' renv' := by
  cases ins with
  | loadConst dst z slot =>
    unfold staticCheckInstr at hchk
    cases hb : inSigned64b z with
    | false => simp [hb] at hchk
    | true =>
      simp [hb] at hchk
      subst hchk
      refine ⟨renv.set dst true, ?_, ?_⟩
      · simp [irValidateInstr, hb]
      · intro r iv hr
        unfold IvEnv.set at hr
        unfold Raw64Env.set
        by_cases hEq : r = dst
        · simp [hEq]
        · simp [hEq] at hr ⊢
          exact href r iv hr
  | alu dst op lhs rhs =>
    unfold staticCheckInstr at hchk
    cases hl : env lhs with
    | none => simp [hl] at hchk
    | some liv =>
      cases hr : env rhs with
      | none => simp [hl, hr] at hchk
      | some riv =>
        simp [hl, hr] at hchk
        cases hev : evalAluIv op liv riv with
        | none => simp [hev] at hchk
        | some outIv =>
          simp [hev] at hchk
          subst hchk
          have hrl : renv lhs = true := href lhs liv hl
          have hrr : renv rhs = true := href rhs riv hr
          refine ⟨renv.set dst true, ?_, ?_⟩
          · simp [irValidateInstr, hrl, hrr]
          · intro r iv hget
            unfold IvEnv.set at hget
            unfold Raw64Env.set
            by_cases hEq : r = dst
            · simp [hEq]
            · simp [hEq] at hget ⊢
              exact href r iv hget
  | cmp dst op lhs rhs =>
    unfold staticCheckInstr at hchk
    cases hl : env lhs with
    | none => simp [hl] at hchk
    | some liv =>
      cases hr : env rhs with
      | none => simp [hl, hr] at hchk
      | some riv =>
        simp [hl, hr] at hchk
        cases hvl : liv.valid64b with
        | false => simp [hvl] at hchk
        | true =>
          cases hvr : riv.valid64b with
          | false => simp [hvl, hvr] at hchk
          | true =>
            simp [hvl, hvr] at hchk
            subst hchk
            have hrl : renv lhs = true := href lhs liv hl
            have hrr : renv rhs = true := href rhs riv hr
            refine ⟨renv.set dst true, ?_, ?_⟩
            · simp [irValidateInstr, hrl, hrr]
            · intro r iv hget
              unfold IvEnv.set at hget
              unfold Raw64Env.set
              by_cases hEq : r = dst
              · simp [hEq]
              · simp [hEq] at hget ⊢
                exact href r iv hget

/-- Theorem 28: Soundness of `evalAluIv` — if `evalAluIv op l r = some outIv` and `a ∈ l`, `b ∈ r`,
    then `outIv.valid64`, `execAluMath op a b ∈ outIv`, and unchecked 64-bit machine execution
    equals exact mathematical execution `.raw64 (execAluMath op a b)`. -/
theorem evalAluIv_sound (op : AluOp) (l r outIv : Interval) (a b : Int)
    (hev : evalAluIv op l r = some outIv)
    (ha : l.contains a) (hb : r.contains b) :
    outIv.valid64 ∧
    outIv.contains (execAluMath op a b) ∧
    execAluMachine op (.raw64 a) (.raw64 b) = .raw64 (execAluMath op a b) := by
  unfold evalAluIv at hev
  cases hvl : l.valid64b with
  | false => simp [hvl] at hev
  | true =>
    cases hvr : r.valid64b with
    | false => simp [hvl, hvr] at hev
    | true =>
      have hlv : l.valid64 := (valid64b_iff l).mp hvl
      have hrv : r.valid64 := (valid64b_iff r).mp hvr
      have ha64 : inSigned64 a := valid64_contains_inSigned64 l a hlv ha
      have hb64 : inSigned64 b := valid64_contains_inSigned64 r b hrv hb
      simp only [hvl, hvr, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hev
      cases op with
      | add =>
        dsimp only at hev
        split at hev
        · rename_i hvo
          injection hev with hEq
          subst hEq
          have hvo' : Interval.valid64 { lo := l.lo + r.lo, hi := l.hi + r.hi } :=
            (valid64b_iff _).mp hvo
          have hcont : Interval.contains { lo := l.lo + r.lo, hi := l.hi + r.hi } (a + b) := by
            simp only [Interval.contains] at *; omega
          have hsum64 : inSigned64 (a + b) := valid64_contains_inSigned64 _ _ hvo' hcont
          exact ⟨hvo', hcont, unchecked_add_exact a b ha64 hb64 hsum64⟩
        · cases hev
      | sub =>
        dsimp only at hev
        split at hev
        · rename_i hvo
          injection hev with hEq
          subst hEq
          have hvo' : Interval.valid64 { lo := l.lo - r.hi, hi := l.hi - r.lo } :=
            (valid64b_iff _).mp hvo
          have hcont : Interval.contains { lo := l.lo - r.hi, hi := l.hi - r.lo } (a - b) := by
            simp only [Interval.contains] at *; omega
          have hdiff64 : inSigned64 (a - b) := valid64_contains_inSigned64 _ _ hvo' hcont
          exact ⟨hvo', hcont, unchecked_sub_exact a b ha64 hb64 hdiff64⟩
        · cases hev
      | bitAnd =>
        dsimp only at hev
        split at hev
        · rename_i hpos
          injection hev with hEq
          subst hEq
          have hl0 : 0 ≤ l.lo := of_decide_eq_true ((Bool.and_eq_true _ _).mp hpos).1
          have hr0 : 0 ≤ r.lo := of_decide_eq_true ((Bool.and_eq_true _ _).mp hpos).2
          have ha0 : 0 ≤ a := by simp only [Interval.contains] at ha; omega
          have hb0 : 0 ≤ b := by simp only [Interval.contains] at hb; omega
          have ha1 : a ≤ I64_MAX := ha64.2
          have hb1 : b ≤ I64_MAX := hb64.2
          have hvo' : Interval.valid64 { lo := 0, hi := min l.hi r.hi } := by
            simp only [Interval.valid64, I64_MIN, I64_MAX] at *; omega
          have hle1 : (a.toNat &&& b.toNat) ≤ a.toNat := Nat.and_le_left
          have hle2 : (a.toNat &&& b.toNat) ≤ b.toNat := Nat.and_le_right
          have hcont : Interval.contains { lo := 0, hi := min l.hi r.hi } (execAluMath .bitAnd a b) := by
            simp only [Interval.contains, execAluMath] at *; omega
          exact ⟨hvo', hcont, unchecked_bitAnd_exact a b ha0 ha1 hb0 hb1⟩
        · cases hev
      | bitOr =>
        dsimp only at hev
        split at hev
        · rename_i hpos
          injection hev with hEq
          subst hEq
          have hl0 : 0 ≤ l.lo := of_decide_eq_true ((Bool.and_eq_true _ _).mp hpos).1
          have hr0 : 0 ≤ r.lo := of_decide_eq_true ((Bool.and_eq_true _ _).mp hpos).2
          have ha0 : 0 ≤ a := by simp only [Interval.contains] at ha; omega
          have hb0 : 0 ≤ b := by simp only [Interval.contains] at hb; omega
          have ha1 : a ≤ I64_MAX := ha64.2
          have hb1 : b ≤ I64_MAX := hb64.2
          have hvo' : Interval.valid64 { lo := 0, hi := I64_MAX } := by
            simp only [Interval.valid64, I64_MIN, I64_MAX]; omega
          have haNat : a.toNat < 2 ^ 63 := by simp only [I64_MAX] at ha1; omega
          have hbNat : b.toNat < 2 ^ 63 := by simp only [I64_MAX] at hb1; omega
          have horLt : (a.toNat ||| b.toNat) < 2 ^ 63 := nat_or_lt_pow2 a.toNat b.toNat 63 haNat hbNat
          have hcont : Interval.contains { lo := 0, hi := I64_MAX } (execAluMath .bitOr a b) := by
            simp only [Interval.contains, execAluMath, I64_MAX]; omega
          exact ⟨hvo', hcont, unchecked_bitOr_exact a b ha0 ha1 hb0 hb1⟩
        · cases hev
      | bitXor =>
        dsimp only at hev
        split at hev
        · rename_i hpos
          injection hev with hEq
          subst hEq
          have hl0 : 0 ≤ l.lo := of_decide_eq_true ((Bool.and_eq_true _ _).mp hpos).1
          have hr0 : 0 ≤ r.lo := of_decide_eq_true ((Bool.and_eq_true _ _).mp hpos).2
          have ha0 : 0 ≤ a := by simp only [Interval.contains] at ha; omega
          have hb0 : 0 ≤ b := by simp only [Interval.contains] at hb; omega
          have ha1 : a ≤ I64_MAX := ha64.2
          have hb1 : b ≤ I64_MAX := hb64.2
          have hvo' : Interval.valid64 { lo := 0, hi := I64_MAX } := by
            simp only [Interval.valid64, I64_MIN, I64_MAX]; omega
          have haNat : a.toNat < 2 ^ 63 := by simp only [I64_MAX] at ha1; omega
          have hbNat : b.toNat < 2 ^ 63 := by simp only [I64_MAX] at hb1; omega
          have hxorLt : (a.toNat ^^^ b.toNat) < 2 ^ 63 := nat_xor_lt_pow2 a.toNat b.toNat 63 haNat hbNat
          have hcont : Interval.contains { lo := 0, hi := I64_MAX } (execAluMath .bitXor a b) := by
            simp only [Interval.contains, execAluMath, I64_MAX]; omega
          exact ⟨hvo', hcont, unchecked_bitXor_exact a b ha0 ha1 hb0 hb1⟩
        · cases hev
      | shl =>
        dsimp only at hev
        split at hev
        · rename_i hcond
          split at hev
          · rename_i hbound
            injection hev with hEq
            subst hEq
            have hc1 := (Bool.and_eq_true _ _).mp hcond
            have hc2 := (Bool.and_eq_true _ _).mp hc1.1
            have hl0 : 0 ≤ l.lo := of_decide_eq_true hc2.1
            have hr0 : 0 ≤ r.lo := of_decide_eq_true hc2.2
            have hrhi : r.hi < 63 := of_decide_eq_true hc1.2
            have hmaxLt : l.hi.toNat * 2 ^ r.hi.toNat < 2 ^ 63 := of_decide_eq_true hbound
            have ha0 : 0 ≤ a := by simp only [Interval.contains] at ha; omega
            have hb0 : 0 ≤ b := by simp only [Interval.contains] at hb; omega
            have hb1 : b < 63 := by simp only [Interval.contains] at hb; omega
            have haLe : a.toNat ≤ l.hi.toNat := by simp only [Interval.contains] at ha; omega
            have hbLe : b.toNat ≤ r.hi.toNat := by simp only [Interval.contains] at hb; omega
            have hpowLe : 2 ^ b.toNat ≤ 2 ^ r.hi.toNat := Nat.pow_le_pow_right (by omega) hbLe
            have hprodLe : a.toNat * 2 ^ b.toNat ≤ l.hi.toNat * 2 ^ r.hi.toNat :=
              Nat.mul_le_mul haLe hpowLe
            have hresLt : a.toNat * 2 ^ b.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt hprodLe hmaxLt
            have hvo' : Interval.valid64 { lo := 0, hi := ((l.hi.toNat * 2 ^ r.hi.toNat : Nat) : Int) } := by
              simp only [Interval.valid64, I64_MIN, I64_MAX]; omega
            have hcont : Interval.contains { lo := 0, hi := ((l.hi.toNat * 2 ^ r.hi.toNat : Nat) : Int) }
                (execAluMath .shl a b) := by
              simp only [Interval.contains, execAluMath]; omega
            exact ⟨hvo', hcont, unchecked_shl_exact a b ha0 ha64.2 hb0 hb1 hresLt⟩
          · cases hev
        · cases hev
      | shr =>
        dsimp only at hev
        split at hev
        · rename_i hcond
          injection hev with hEq
          subst hEq
          have hc1 := (Bool.and_eq_true _ _).mp hcond
          have hc2 := (Bool.and_eq_true _ _).mp hc1.1
          have hl0 : 0 ≤ l.lo := of_decide_eq_true hc2.1
          have hr0 : 0 ≤ r.lo := of_decide_eq_true hc2.2
          have hrhi : r.hi < 64 := of_decide_eq_true hc1.2
          have ha0 : 0 ≤ a := by simp only [Interval.contains] at ha; omega
          have hb0 : 0 ≤ b := by simp only [Interval.contains] at hb; omega
          have hb1 : b < 64 := by simp only [Interval.contains] at hb; omega
          have hvo' : Interval.valid64 { lo := 0, hi := l.hi } := by
            simp only [Interval.valid64, I64_MIN, I64_MAX] at *; omega
          have hdivLe : a.toNat / 2 ^ b.toNat ≤ a.toNat := Nat.div_le_self _ _
          have haLeHi : a.toNat ≤ l.hi.toNat := by simp only [Interval.contains] at ha; omega
          have hcont : Interval.contains { lo := 0, hi := l.hi } (execAluMath .shr a b) := by
            simp only [Interval.contains, execAluMath]
            constructor
            · exact Int.natCast_nonneg _
            · have h1 : a.toNat / 2 ^ b.toNat ≤ l.hi.toNat := Nat.le_trans hdivLe haLeHi
              have h2 : ((a.toNat / 2 ^ b.toNat : Nat) : Int) ≤ (l.hi.toNat : Int) := Int.ofNat_le.mpr h1
              have h3 : (l.hi.toNat : Int) = l.hi := Int.toNat_of_nonneg (by simp only [Interval.valid64] at hlv; omega)
              omega
          exact ⟨hvo', hcont, unchecked_shr_exact a b ha0 ha64.2 hb0 hb1⟩
        · cases hev

/-- Theorem 29 (Single-Step Soundness & BigInt Isolation):
    For every instruction accepted by `staticCheckInstr`, NO BigInt handle is read by
    any unchecked 64-bit operation, and the post-state remains consistent with exact
    mathematical `Int` execution. -/
theorem cryptosafe_step_sound (env env' : IvEnv) (st : RegState) (mst : MathState) (ins : CsInstr)
    (hcons : stateConsistent env st mst)
    (hchk : staticCheckInstr env ins = some env') :
    noBigIntRead st ins ∧
    stateConsistent env' (execInstrMachine st ins) (execInstrMath mst ins) := by
  cases ins with
  | loadConst dst z slot =>
    unfold staticCheckInstr at hchk
    cases hb : inSigned64b z with
    | false => simp [hb] at hchk
    | true =>
      simp [hb] at hchk
      subst hchk
      have hz64 : inSigned64 z := (inSigned64b_iff z).mp hb
      have hlit : lowerIntLit z slot = .raw64 z := (lowerIntLit_raw64_iff z slot).mpr hz64
      refine ⟨trivial, ?_⟩
      intro r iv hget
      simp only [IvEnv.set] at hget
      simp only [execInstrMachine, execInstrMath, RegState.set, MathState.set]
      by_cases hEq : r = dst
      · subst hEq
        simp only [↓reduceIte, Option.some.injEq] at hget
        subst hget
        simp only [↓reduceIte, hlit]
        refine ⟨?_, trivial, ?_⟩
        · simp only [Interval.valid64, inSigned64] at *; omega
        · simp only [Interval.contains]; omega
      · simp only [hEq, ↓reduceIte] at hget ⊢
        exact hcons r iv hget
  | alu dst op lhs rhs =>
    unfold staticCheckInstr at hchk
    cases hl : env lhs with
    | none => simp [hl] at hchk
    | some liv =>
      cases hr : env rhs with
      | none => simp [hl, hr] at hchk
      | some riv =>
        simp [hl, hr] at hchk
        cases hev : evalAluIv op liv riv with
        | none => simp [hev] at hchk
        | some outIv =>
          simp [hev] at hchk
          subst hchk
          have ⟨_, hstl, hcl⟩ := hcons lhs liv hl
          have ⟨_, hstr, hcr⟩ := hcons rhs riv hr
          have ⟨hvo, hco, hexec⟩ := evalAluIv_sound op liv riv outIv (mst lhs) (mst rhs) hev hcl hcr
          refine ⟨?_, ?_⟩
          · simp only [noBigIntRead, hstl, hstr, RtVal.isRaw64, and_self]
          · intro r iv hget
            simp only [IvEnv.set] at hget
            simp only [execInstrMachine, execInstrMath, RegState.set, MathState.set]
            by_cases hEq : r = dst
            · subst hEq
              simp only [↓reduceIte, Option.some.injEq] at hget
              subst hget
              simp only [↓reduceIte, hstl, hstr, hexec]
              exact ⟨hvo, trivial, hco⟩
            · simp only [hEq, ↓reduceIte] at hget ⊢
              exact hcons r iv hget
  | cmp dst op lhs rhs =>
    unfold staticCheckInstr at hchk
    cases hl : env lhs with
    | none => simp [hl] at hchk
    | some liv =>
      cases hr : env rhs with
      | none => simp [hl, hr] at hchk
      | some riv =>
        simp [hl, hr] at hchk
        cases hvl : liv.valid64b with
        | false => simp [hvl] at hchk
        | true =>
          cases hvr : riv.valid64b with
          | false => simp [hvl, hvr] at hchk
          | true =>
            simp [hvl, hvr] at hchk
            subst hchk
            have ⟨hlv, hstl, hcl⟩ := hcons lhs liv hl
            have ⟨hrv, hstr, hcr⟩ := hcons rhs riv hr
            have ha64 : inSigned64 (mst lhs) := valid64_contains_inSigned64 liv _ hlv hcl
            have hb64 : inSigned64 (mst rhs) := valid64_contains_inSigned64 riv _ hrv hcr
            have hcmp := unchecked_cmp_exact op (mst lhs) (mst rhs) ha64 hb64
            refine ⟨?_, ?_⟩
            · simp only [noBigIntRead, hstl, hstr, RtVal.isRaw64, and_self]
            · intro r iv hget
              simp only [IvEnv.set] at hget
              simp only [execInstrMachine, execInstrMath, RegState.set, MathState.set]
              by_cases hEq : r = dst
              · subst hEq
                simp only [↓reduceIte, Option.some.injEq] at hget
                subst hget
                simp only [↓reduceIte, hstl, hstr, hcmp]
                refine ⟨?_, trivial, ?_⟩
                · simp only [Interval.valid64, I64_MIN, I64_MAX]; omega
                · simp only [Interval.contains, execCmpMath]
                  split <;> omega
              · simp only [hEq, ↓reduceIte] at hget ⊢
                exact hcons r iv hget

/-- Theorem 30 (Multi-Step Function Soundness & BigInt Isolation):
    For every `@cryptosafe` function accepted by `staticCheckFunc`,
    (a) `irValidateFunc` accepts it,
    (b) NO BigInt handle can reach any unchecked 64-bit op at any step, and
    (c) every live register at exit holds `.raw64 (execFuncMath mst prog r)`,
        agreeing EXACTLY with arbitrary-precision mathematical `Int`. -/
theorem cryptosafe_func_sound (prog : List CsInstr)
    (env env' : IvEnv) (renv : Raw64Env) (st : RegState) (mst : MathState)
    (href : ivRefinesRaw64 env renv)
    (hcons : stateConsistent env st mst)
    (hchk : staticCheckFunc env prog = some env') :
    (∃ renv', irValidateFunc renv prog = some renv') ∧
    noBigIntReadTrace st prog ∧
    stateConsistent env' (execFuncMachine st prog) (execFuncMath mst prog) := by
  induction prog generalizing env renv st mst with
  | nil =>
    simp [staticCheckFunc] at hchk
    subst hchk
    exact ⟨⟨renv, rfl⟩, trivial, hcons⟩
  | cons ins rest ih =>
    unfold staticCheckFunc at hchk
    cases hstep : staticCheckInstr env ins with
    | none => simp [hstep] at hchk
    | some env1 =>
      simp [hstep] at hchk
      have ⟨renv1, hir1, href1⟩ := static_gate_implies_ir_validate_step env env1 renv ins href hstep
      have ⟨hnobi1, hcons1⟩ := cryptosafe_step_sound env env1 st mst ins hcons hstep
      have ⟨⟨renv', hirRest⟩, hnobiRest, hconsRest⟩ :=
        ih env1 renv1 (execInstrMachine st ins) (execInstrMath mst ins) href1 hcons1 hchk
      refine ⟨⟨renv', ?_⟩, ⟨hnobi1, hnobiRest⟩, hconsRest⟩
      simp [irValidateFunc, hir1, hirRest]

/-! ============================================================================
    PART 4: csprng_le64 -> (hi, lo) BIJECTION AND UNIFORMITY OVER [0, span - 1]
    ============================================================================ -/

/-- Arithmetic little-endian 32-bit unsigned word from 4 bytes. -/
def le32 (b0 b1 b2 b3 : Nat) : Nat :=
  b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24

/-- Bitwise shift-and-OR little-endian 32-bit decoder mirroring `@cryptosafe` loop body. -/
def le32Bitwise (b0 b1 b2 b3 : Nat) : Nat :=
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

/-- Two-32-bit-halves `csprng_le64 -> (hi, lo)` decoder from 8 bytes. -/
def csprngLe64Halves (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Nat × Nat :=
  (le32 b4 b5 b6 b7, le32 b0 b1 b2 b3)

/-- 64-bit reconstruction from two 32-bit halves `(hi, lo)`: `hi * 2^32 + lo`. -/
def reconstruct64 (hi lo : Nat) : Nat :=
  hi * U32_LIMIT + lo

/-- Inverse split of a 64-bit unsigned integer into `(hi, lo)`. -/
def split64 (x : Nat) : Nat × Nat :=
  (x / U32_LIMIT, x % U32_LIMIT)

/-- Theorem 31: `le32` of four bytes `< 256` is strictly less than `2^32`. -/
theorem le32_lt_u32_limit (b0 b1 b2 b3 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    le32 b0 b1 b2 b3 < U32_LIMIT := by
  unfold le32 U32_LIMIT
  omega

/-- Theorem 32: Both halves `(hi, lo)` produced by `csprngLe64Halves` lie strictly inside
    signed 64-bit bounds `[-2^63, 2^63 - 1]` and can never collide with any BigInt handle. -/
theorem csprng_halves_in_signed64 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) (slot : Nat) :
    let (hi, lo) := csprngLe64Halves b0 b1 b2 b3 b4 b5 b6 b7
    inSigned64 (hi : Int) ∧ inSigned64 (lo : Int) ∧
    hi ≠ mkBigIntHandle slot ∧ lo ≠ mkBigIntHandle slot := by
  dsimp only [csprngLe64Halves]
  have hhi : le32 b4 b5 b6 b7 < U32_LIMIT := le32_lt_u32_limit b4 b5 b6 b7 h4 h5 h6 h7
  have hlo : le32 b0 b1 b2 b3 < U32_LIMIT := le32_lt_u32_limit b0 b1 b2 b3 h0 h1 h2 h3
  exact ⟨u32_in_signed64 _ hhi, u32_in_signed64 _ hlo,
         mkBigIntHandle_disjoint_from_u32 _ slot hhi,
         mkBigIntHandle_disjoint_from_u32 _ slot hlo⟩

/-- Helper: if `x < 2^k`, then `x ||| (y <<< k) = x + y * 2^k`. -/
theorem nat_or_shiftLeft_eq_add (x y k : Nat) (hx : x < 2 ^ k) :
    (x ||| (y <<< k)) = x + y * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  rw [Nat.add_comm x (y * 2 ^ k), Nat.mul_comm y (2 ^ k)]
  rw [Nat.testBit_two_pow_mul_add _ hx]
  by_cases hi : k ≤ i
  · have hx0 : x.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hi))
    have hlt : ¬ (i < k) := by omega
    simp [hx0, hi, hlt]
  · have hlt : i < k := by omega
    simp [hi, hlt]

/-- Theorem 33: Bitwise `le32Bitwise` equals arithmetic `le32` on all valid bytes `< 256`. -/
theorem le32Bitwise_eq_le32 (b0 b1 b2 b3 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) :
    le32Bitwise b0 b1 b2 b3 = le32 b0 b1 b2 b3 := by
  unfold le32Bitwise le32
  have s1 : (b0 ||| (b1 <<< 8)) = b0 + b1 * 2 ^ 8 :=
    nat_or_shiftLeft_eq_add b0 b1 8 h0
  rw [s1]
  have h01 : b0 + b1 * 2 ^ 8 < 2 ^ 16 := by omega
  have s2 : ((b0 + b1 * 2 ^ 8) ||| (b2 <<< 16)) = (b0 + b1 * 2 ^ 8) + b2 * 2 ^ 16 :=
    nat_or_shiftLeft_eq_add (b0 + b1 * 2 ^ 8) b2 16 h01
  rw [s2]
  have h012 : (b0 + b1 * 2 ^ 8) + b2 * 2 ^ 16 < 2 ^ 24 := by omega
  have s3 : (((b0 + b1 * 2 ^ 8) + b2 * 2 ^ 16) ||| (b3 <<< 24)) =
      ((b0 + b1 * 2 ^ 8) + b2 * 2 ^ 16) + b3 * 2 ^ 24 :=
    nat_or_shiftLeft_eq_add ((b0 + b1 * 2 ^ 8) + b2 * 2 ^ 16) b3 24 h012
  exact s3

/-- Theorem 34: `reconstruct64 hi lo` maps `[0, 2^32 - 1]^2` into `[0, 2^64 - 1]`. -/
theorem reconstruct64_lt_u64_limit (hi lo : Nat)
    (hhi : hi < U32_LIMIT) (hlo : lo < U32_LIMIT) :
    reconstruct64 hi lo < U64_LIMIT := by
  unfold reconstruct64 U32_LIMIT U64_LIMIT at *
  omega

/-- Theorem 35: `split64 x` maps `[0, 2^64 - 1]` into `[0, 2^32 - 1]^2`. -/
theorem split64_in_bounds (x : Nat) (hx : x < U64_LIMIT) :
    (split64 x).1 < U32_LIMIT ∧ (split64 x).2 < U32_LIMIT := by
  unfold split64 U32_LIMIT U64_LIMIT at *
  constructor
  · exact Nat.div_lt_of_lt_mul (by omega)
  · exact Nat.mod_lt x (by decide)

/-- Theorem 36: Right inverse — `reconstruct64 (split64 x).1 (split64 x).2 = x` for all `x`. -/
theorem reconstruct64_split64 (x : Nat) :
    reconstruct64 (split64 x).1 (split64 x).2 = x := by
  unfold reconstruct64 split64
  rw [Nat.mul_comm]
  exact Nat.div_add_mod x U32_LIMIT

/-- Theorem 37: Left inverse — `split64 (reconstruct64 hi lo) = (hi, lo)` whenever `lo < 2^32`. -/
theorem split64_reconstruct64 (hi lo : Nat) (hlo : lo < U32_LIMIT) :
    split64 (reconstruct64 hi lo) = (hi, lo) := by
  unfold split64 reconstruct64
  have hpos : 0 < U32_LIMIT := by unfold U32_LIMIT; decide
  have hdiv : (hi * U32_LIMIT + lo) / U32_LIMIT = hi := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlo, Nat.add_zero]
  have hmod : (hi * U32_LIMIT + lo) % U32_LIMIT = lo := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlo]
  exact Prod.ext hdiv hmod

/-- Theorem 38: `reconstruct64` is injective on `[0, 2^32 - 1]^2`. -/
theorem reconstruct64_injective (hi1 lo1 hi2 lo2 : Nat)
    (hlo1 : lo1 < U32_LIMIT) (hlo2 : lo2 < U32_LIMIT)
    (heq : reconstruct64 hi1 lo1 = reconstruct64 hi2 lo2) :
    hi1 = hi2 ∧ lo1 = lo2 := by
  have h1 := split64_reconstruct64 hi1 lo1 hlo1
  have h2 := split64_reconstruct64 hi2 lo2 hlo2
  rw [heq] at h1
  rw [h1] at h2
  exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩

/-- Theorem 39: Complete bijection of `reconstruct64` between `[0, 2^32 - 1]^2` and `[0, 2^64 - 1]`. -/
theorem reconstruct64_bijective_u64 :
    (∀ hi lo, hi < U32_LIMIT → lo < U32_LIMIT → reconstruct64 hi lo < U64_LIMIT) ∧
    (∀ hi1 lo1 hi2 lo2, lo1 < U32_LIMIT → lo2 < U32_LIMIT →
      reconstruct64 hi1 lo1 = reconstruct64 hi2 lo2 → hi1 = hi2 ∧ lo1 = lo2) ∧
    (∀ x, x < U64_LIMIT → ∃ hi lo, hi < U32_LIMIT ∧ lo < U32_LIMIT ∧ reconstruct64 hi lo = x) := by
  refine ⟨reconstruct64_lt_u64_limit, reconstruct64_injective, ?_⟩
  intro x hx
  have ⟨hhi, hlo⟩ := split64_in_bounds x hx
  exact ⟨(split64 x).1, (split64 x).2, hhi, hlo, reconstruct64_split64 x⟩

/-- Rejection-sampling upper bound: largest multiple of `span` not exceeding `2^64`. -/
def rejectionLimit (span : Nat) : Nat :=
  (U64_LIMIT / span) * span

/-- Exact count of values `x ∈ [0, n - 1]` with `x % span = r`. -/
def countModUpTo : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, span, r => countModUpTo n span r + if n % span = r then 1 else 0

/-- Helper: within a single full block `[k * span, k * span + m)` for `m ≤ span`,
    if `r < m` then `r` is hit exactly once; if `m ≤ r < span` then `r` is hit zero times. -/
theorem countModUpTo_block (k span r m : Nat) (_hspan : 0 < span) (hr : r < span) (hm : m ≤ span) :
    countModUpTo (k * span + m) span r =
      countModUpTo (k * span) span r + if r < m then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m' ih =>
    have hm' : m' ≤ span := by omega
    have hih := ih hm'
    rw [Nat.add_succ]
    simp only [countModUpTo]
    rw [hih]
    have hmod : (k * span + m') % span = m' := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    by_cases hlt : r < m'
    · have hne : m' ≠ r := by omega
      have hlt2 : r < m' + 1 := by omega
      simp [hlt, hne, hlt2]
    · by_cases heq : m' = r
      · subst heq
        simp
      · have hnotlt2 : ¬ (r < m' + 1) := by omega
        simp [hlt, heq, hnotlt2]

/-- Theorem 40: Exact uniformity counting lemma — for every `0 < span`, `r < span`, and `k`,
    there are EXACTLY `k` values `x ∈ [0, k * span - 1]` with `x % span = r`. -/
theorem countModUpTo_mul_span (k span r : Nat) (hspan : 0 < span) (hr : r < span) :
    countModUpTo (k * span) span r = k := by
  induction k with
  | zero => simp [countModUpTo]
  | succ k' ih =>
    have hmul : (k' + 1) * span = k' * span + span := by rw [Nat.succ_mul]
    rw [hmul, countModUpTo_block k' span r span hspan hr (Nat.le_refl span), ih]
    simp [hr]

/-- Theorem 41 (Uniformity Preservation Over `[0, span - 1]`):
    Under rejection sampling with `limit = (2^64 / span) * span`, every target residue
    `r ∈ [0, span - 1]` has the exact same preimage count `U64_LIMIT / span`, so any two
    residues `r1, r2 < span` are equiprobable (zero modulo bias). -/
theorem uniform_distribution_preserved (span r1 r2 : Nat)
    (hspan : 0 < span) (hr1 : r1 < span) (hr2 : r2 < span) :
    countModUpTo (rejectionLimit span) span r1 = U64_LIMIT / span ∧
    countModUpTo (rejectionLimit span) span r1 = countModUpTo (rejectionLimit span) span r2 := by
  unfold rejectionLimit
  have h1 := countModUpTo_mul_span (U64_LIMIT / span) span r1 hspan hr1
  have h2 := countModUpTo_mul_span (U64_LIMIT / span) span r2 hspan hr2
  exact ⟨h1, by rw [h1, h2]⟩

/-- Theorem 42 (Exact Two-32-Bit-Halves Fiber Bijection):
    For any `0 < span ≤ 2^64` and any `r < span`, the map `k ↦ split64 (k * span + r)`
    is a bijection from `{ k | k < U64_LIMIT / span }` onto the exact set of 32-bit pairs
    `(hi, lo) ∈ [0, 2^32 - 1]^2` whose reconstruction `hi * 2^32 + lo` is accepted
    (`< rejectionLimit span`) and reduces to `r` modulo `span`. -/
theorem uniform_halves_fiber_bijection (span r : Nat)
    (hspan : 0 < span) (hr : r < span) :
    let q := U64_LIMIT / span
    let lim := rejectionLimit span
    -- (1) Forward map lands inside the accepted `(hi, lo)` fiber for residue `r`
    (∀ k, k < q →
      let p := split64 (k * span + r)
      p.1 < U32_LIMIT ∧ p.2 < U32_LIMIT ∧
      reconstruct64 p.1 p.2 < lim ∧
      reconstruct64 p.1 p.2 % span = r) ∧
    -- (2) Forward map is injective on `[0, q - 1]`
    (∀ k1 k2, split64 (k1 * span + r) = split64 (k2 * span + r) → k1 = k2) ∧
    -- (3) Forward map is surjective onto the accepted `(hi, lo)` fiber for residue `r`
    (∀ hi lo, hi < U32_LIMIT → lo < U32_LIMIT →
      reconstruct64 hi lo < lim → reconstruct64 hi lo % span = r →
      ∃ k, k < q ∧ split64 (k * span + r) = (hi, lo)) := by
  dsimp only
  have hlimLe : rejectionLimit span ≤ U64_LIMIT := by
    unfold rejectionLimit
    rw [Nat.mul_comm]
    exact Nat.mul_div_le U64_LIMIT span
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hltLim : k * span + r < rejectionLimit span := by
      unfold rejectionLimit
      have h1 : k + 1 ≤ U64_LIMIT / span := hk
      have h2 : (k + 1) * span ≤ (U64_LIMIT / span) * span := Nat.mul_le_mul_right span h1
      rw [Nat.succ_mul] at h2
      omega
    have hltU64 : k * span + r < U64_LIMIT := Nat.lt_of_lt_of_le hltLim hlimLe
    have ⟨hhi, hlo⟩ := split64_in_bounds (k * span + r) hltU64
    have hrec : reconstruct64 (split64 (k * span + r)).1 (split64 (k * span + r)).2 = k * span + r :=
      reconstruct64_split64 (k * span + r)
    have hmod : (k * span + r) % span = r := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    exact ⟨hhi, hlo, by rw [hrec]; exact hltLim, by rw [hrec]; exact hmod⟩
  · intro k1 k2 heq
    have h1 := reconstruct64_split64 (k1 * span + r)
    have h2 := reconstruct64_split64 (k2 * span + r)
    rw [heq] at h1
    have hsum : k1 * span + r = k2 * span + r := h1.symm.trans h2
    have hmul : k1 * span = k2 * span := Nat.add_right_cancel hsum
    exact Nat.eq_of_mul_eq_mul_right hspan hmul
  · intro hi lo _ hlo hltLim hmod
    let x := reconstruct64 hi lo
    refine ⟨x / span, ?_, ?_⟩
    · unfold rejectionLimit at hltLim
      rw [Nat.mul_comm] at hltLim
      exact Nat.div_lt_of_lt_mul hltLim
    · have hxEq : (x / span) * span + r = x := by
        rw [Nat.mul_comm, ← hmod]
        exact Nat.div_add_mod x span
      rw [hxEq]
      exact split64_reconstruct64 hi lo hlo

end ZedVerify.Stage1S44CryptosafeBoundedIntLitSound
