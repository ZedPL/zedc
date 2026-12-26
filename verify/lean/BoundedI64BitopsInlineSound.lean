/-
  Wave w88 — Autonomous Zero-Trust Lean 4.36 Formal Soundness Proof (`w88_lean_13_bounded_bitops_x64`)
  Repository: ZedPL/zedc
  Module: verify/lean/BoundedI64BitopsInlineSound.lean

  Formal soundness theorem suite for bounded-i64 bitwise and shift inline lowering on x86-64
  (`bitAnd`, `bitOr`, `bitXor`, `shl`, `shr` without BigInt boxing):
  Proves that when operands are statically proved within signed 63-bit / safe-i62 bounds and
  shift counts satisfy the non-negative shift guards (`0 ≤ s ≤ 61` with bounded result for `shl`,
  `0 ≤ s ≤ 63` for `shr`), native 64-bit x86-64 machine instructions (`AND`, `OR`, `XOR`, `SHL`,
  `SAR`, and `SHR` for non-negative dividends) agree bit-for-bit and value-for-value with
  arbitrary-precision two's-complement integer (`Int` / `S1BigInt`) semantics, and preserve the
  unboxed signed-63 tag-disjointness invariant (`w[63] = w[62]`).

  Zero external dependencies (pure Lean 4.36 `Init` only; zero `sorry`, `admit`, `axiom`,
  `unsafe`, `implemented_by`, `partial`, or `native_decide`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/BoundedI64BitopsInlineSound.lean
-/

namespace ZedVerify.BoundedI64BitopsInlineSound

/-! ## Section 1: Signed 64-bit, Signed 63-bit, Safe-i62 Bounds, and Unboxed Tag Invariant -/

/-- Minimum signed 64-bit two's-complement integer (`-2^63`). -/
def i64Min : Int := -(2 ^ 63)

/-- Maximum signed 64-bit two's-complement integer (`2^63 - 1`). -/
def i64Max : Int := 2 ^ 63 - 1

/-- Minimum signed 63-bit two's-complement integer (`-2^62`). -/
def i63Min : Int := -(2 ^ 62)

/-- Maximum signed 63-bit two's-complement integer (`2^62 - 1`), matching Zed `BI_K[#safe]`. -/
def i63Max : Int := 2 ^ 62 - 1

/-- Zed's symmetric safe-i62 bound `BI_K[#safe] = 4611686018427387903 = 2^62 - 1`. -/
def biSafeMax : Int := 4611686018427387903

/-- Signed 64-bit representability predicate `[-2^63, 2^63 - 1]`. -/
def inSigned64 (x : Int) : Prop := i64Min ≤ x ∧ x ≤ i64Max

/-- Signed 63-bit representability predicate `[-2^62, 2^62 - 1]`. -/
def inSigned63 (x : Int) : Prop := i63Min ≤ x ∧ x ≤ i63Max

/-- Zed's symmetric safe-i62 predicate `[-BI_K[#safe], +BI_K[#safe]]`. -/
def inSafeI62 (x : Int) : Prop := -biSafeMax ≤ x ∧ x ≤ biSafeMax

/--
  Unboxed plain-i64 tag-disjointness predicate on a 64-bit machine word:
  a signed 63-bit integer sign-extended into 64 bits always has bit 63 equal to bit 62,
  keeping it strictly disjoint from boxed BigInt handle bit patterns whose high tag bits differ.
-/
def isPlainUnboxed (w : BitVec 64) : Bool := w[63] == w[62]

theorem biSafeMax_eq_i63Max : biSafeMax = i63Max := by decide

theorem inSafeI62_implies_inSigned63 {x : Int} (h : inSafeI62 x) : inSigned63 x := by
  unfold inSafeI62 biSafeMax at h
  unfold inSigned63 i63Min i63Max
  omega

theorem inSigned63_implies_inSigned64 {x : Int} (h : inSigned63 x) : inSigned64 x := by
  unfold inSigned63 i63Min i63Max at h
  unfold inSigned64 i64Min i64Max
  omega

theorem toInt_ofInt64_eq {x : Int} (h : inSigned64 x) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le
  · unfold inSigned64 i64Min at h; omega
  · unfold inSigned64 i64Max at h; omega

theorem ofInt64_toNat_nonneg {x : Int} (h0 : 0 ≤ x) (h1 : x ≤ i64Max) :
    (BitVec.ofInt 64 x).toNat = x.toNat := by
  have htoInt : (BitVec.ofInt 64 x).toInt = x := toInt_ofInt64_eq ⟨by unfold i64Min; omega, h1⟩
  rw [BitVec.toInt_eq_toNat_cond] at htoInt
  have hlt : (BitVec.ofInt 64 x).toNat < 2 ^ 64 := (BitVec.ofInt 64 x).isLt
  split at htoInt <;> omega

theorem ofInt64_toNat_neg {x : Int} (h0 : i64Min ≤ x) (h1 : x < 0) :
    (BitVec.ofInt 64 x).toNat = 2 ^ 64 - (-x).toNat := by
  have htoInt : (BitVec.ofInt 64 x).toInt = x := toInt_ofInt64_eq ⟨h0, by unfold i64Max; omega⟩
  rw [BitVec.toInt_eq_toNat_cond] at htoInt
  have hlt : (BitVec.ofInt 64 x).toNat < 2 ^ 64 := (BitVec.ofInt 64 x).isLt
  split at htoInt <;> omega

/-! ## Section 2: Infinite Two's-Complement Arbitrary-Precision Integer Semantics -/

/--
  Infinite two's-complement bit `i` of an arbitrary-precision signed integer `x : Int`.
  For `x ≥ 0` (`ofNat n`), bit `i` is `n.testBit i`.
  For `x < 0` (`negSucc n = -(n + 1)`), bit `i` is `!(n.testBit i)`.
-/
def intTestBit : Int → Nat → Bool
  | Int.ofNat n, i   => n.testBit i
  | Int.negSucc n, i => !(n.testBit i)

/-- Kernel-reducible bitwise difference `a &&& (~b)` on `Nat`, implemented as `(a ||| b) ^^^ b`. -/
def natBitDiff (a b : Nat) : Nat := (a ||| b) ^^^ b

theorem natBitDiff_testBit (a b i : Nat) :
    (natBitDiff a b).testBit i = (a.testBit i && !(b.testBit i)) := by
  unfold natBitDiff
  rw [Nat.testBit_xor, Nat.testBit_or]
  cases a.testBit i <;> cases b.testBit i <;> rfl

/-- Arbitrary-precision two's-complement bitwise AND on `Int`. -/
def intBitAnd : Int → Int → Int
  | Int.ofNat a,   Int.ofNat b   => Int.ofNat (a &&& b)
  | Int.ofNat a,   Int.negSucc b => Int.ofNat (natBitDiff a b)
  | Int.negSucc a, Int.ofNat b   => Int.ofNat (natBitDiff b a)
  | Int.negSucc a, Int.negSucc b => Int.negSucc (a ||| b)

/-- Arbitrary-precision two's-complement bitwise OR on `Int`. -/
def intBitOr : Int → Int → Int
  | Int.ofNat a,   Int.ofNat b   => Int.ofNat (a ||| b)
  | Int.ofNat a,   Int.negSucc b => Int.negSucc (natBitDiff b a)
  | Int.negSucc a, Int.ofNat b   => Int.negSucc (natBitDiff a b)
  | Int.negSucc a, Int.negSucc b => Int.negSucc (a &&& b)

/-- Arbitrary-precision two's-complement bitwise XOR on `Int`. -/
def intBitXor : Int → Int → Int
  | Int.ofNat a,   Int.ofNat b   => Int.ofNat (a ^^^ b)
  | Int.ofNat a,   Int.negSucc b => Int.negSucc (a ^^^ b)
  | Int.negSucc a, Int.ofNat b   => Int.negSucc (a ^^^ b)
  | Int.negSucc a, Int.negSucc b => Int.ofNat (a ^^^ b)

/--
  Arbitrary-precision signed left shift on `Int`, matching Zed `s1_int_shl`:
  non-negative `s` shifts left (`a * 2^s`), negative `s` shifts right (`a / 2^(-s)` floor).
-/
def intShl (a s : Int) : Int :=
  if 0 ≤ s then a <<< s.toNat else a >>> (-s).toNat

/--
  Arbitrary-precision signed arithmetic right shift on `Int`, matching Zed `s1_int_shr`:
  non-negative `s` shifts right (`a / 2^s` floor), negative `s` shifts left (`a * 2^(-s)`).
-/
def intShr (a s : Int) : Int :=
  if 0 ≤ s then a >>> s.toNat else a <<< (-s).toNat

theorem intTestBit_bitAnd (a b : Int) (i : Nat) :
    intTestBit (intBitAnd a b) i = (intTestBit a i && intTestBit b i) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      simp [intBitAnd, intTestBit, Nat.testBit_and]
    | negSucc n =>
      simp [intBitAnd, intTestBit, natBitDiff_testBit]
  | negSucc m =>
    cases b with
    | ofNat n =>
      simp [intBitAnd, intTestBit, natBitDiff_testBit, Bool.and_comm]
    | negSucc n =>
      simp [intBitAnd, intTestBit, Nat.testBit_or, Bool.not_or]

theorem intTestBit_bitOr (a b : Int) (i : Nat) :
    intTestBit (intBitOr a b) i = (intTestBit a i || intTestBit b i) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      simp [intBitOr, intTestBit, Nat.testBit_or]
    | negSucc n =>
      simp only [intBitOr, intTestBit, natBitDiff_testBit]
      cases m.testBit i <;> cases n.testBit i <;> rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      simp only [intBitOr, intTestBit, natBitDiff_testBit]
      cases m.testBit i <;> cases n.testBit i <;> rfl
    | negSucc n =>
      simp [intBitOr, intTestBit, Nat.testBit_and, Bool.not_and]

theorem intTestBit_bitXor (a b : Int) (i : Nat) :
    intTestBit (intBitXor a b) i = (intTestBit a i ^^ intTestBit b i) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      simp [intBitXor, intTestBit, Nat.testBit_xor]
    | negSucc n =>
      simp only [intBitXor, intTestBit, Nat.testBit_xor]
      cases m.testBit i <;> cases n.testBit i <;> rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      simp only [intBitXor, intTestBit, Nat.testBit_xor]
      cases m.testBit i <;> cases n.testBit i <;> rfl
    | negSucc n =>
      simp only [intBitXor, intTestBit, Nat.testBit_xor]
      cases m.testBit i <;> cases n.testBit i <;> rfl

/-- Helper: every `Nat` strictly below `2^k` has bit `i = false` for all `i ≥ k`. -/
theorem nat_testBit_eq_false_of_lt_pow {n k i : Nat} (hn : n < 2 ^ k) (hi : k ≤ i) :
    n.testBit i = false := by
  have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
  have hlt : n < 2 ^ i := Nat.lt_of_lt_of_le hn hpow
  exact Nat.testBit_lt_two_pow hlt

/-- Helper: if `n.testBit i = false` for all `i ≥ k`, then `n < 2^k`. -/
theorem nat_lt_pow_of_testBit_false {n k : Nat} (h : ∀ i, k ≤ i → n.testBit i = false) :
    n < 2 ^ k := by
  have hzero : n / 2 ^ k = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_div_two_pow, Nat.zero_testBit, Nat.add_comm]
    exact h (k + j) (Nat.le_add_right k j)
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos k)).mp hzero

/-- Infinite sign-extension property: for `x ∈ [-2^62, 2^62 - 1]`, all bits `i ≥ 62` equal `x < 0`. -/
theorem intTestBit_eq_sign_of_inSigned63 {x : Int} (hx : inSigned63 x) {i : Nat} (hi : 62 ≤ i) :
    intTestBit x i = decide (x < 0) := by
  cases x with
  | ofNat n =>
    have hn : n < 2 ^ 62 := by
      have h2 := hx.2
      simp only [Int.ofNat_eq_natCast, i63Max] at h2
      omega
    simp [intTestBit, nat_testBit_eq_false_of_lt_pow hn hi]
  | negSucc n =>
    have hn : n < 2 ^ 62 := by
      have h1 := hx.1
      unfold i63Min at h1
      omega
    simp [intTestBit, nat_testBit_eq_false_of_lt_pow hn hi]

/-- Infinite sign-extension property: for `x ∈ [-2^63, 2^63 - 1]`, all bits `i ≥ 63` equal `x < 0`. -/
theorem intTestBit_eq_sign_of_inSigned64 {x : Int} (hx : inSigned64 x) {i : Nat} (hi : 63 ≤ i) :
    intTestBit x i = decide (x < 0) := by
  cases x with
  | ofNat n =>
    have hn : n < 2 ^ 63 := by
      have h2 := hx.2
      simp only [Int.ofNat_eq_natCast, i64Max] at h2
      omega
    simp [intTestBit, nat_testBit_eq_false_of_lt_pow hn hi]
  | negSucc n =>
    have hn : n < 2 ^ 63 := by
      have h1 := hx.1
      unfold i64Min at h1
      omega
    simp [intTestBit, nat_testBit_eq_false_of_lt_pow hn hi]

/-- Converse: if all bits `i ≥ 62` of `x : Int` equal a constant sign bit `s`, then `inSigned63 x`. -/
theorem inSigned63_of_testBit_const {x : Int} {s : Bool} (h : ∀ i, 62 ≤ i → intTestBit x i = s) :
    inSigned63 x := by
  cases x with
  | ofNat n =>
    have hs : s = false := by
      have hbig := h (max 62 n) (Nat.le_max_left 62 n)
      have hlt : n < 2 ^ (max 62 n) :=
        Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 62 n))
      rw [intTestBit, Nat.testBit_lt_two_pow hlt] at hbig
      exact hbig.symm
    subst hs
    have hn : n < 2 ^ 62 := nat_lt_pow_of_testBit_false (fun i hi => h i hi)
    unfold inSigned63 i63Min i63Max
    simp only [Int.ofNat_eq_natCast]
    omega
  | negSucc n =>
    have hs : s = true := by
      have hbig := h (max 62 n) (Nat.le_max_left 62 n)
      have hlt : n < 2 ^ (max 62 n) :=
        Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 62 n))
      rw [intTestBit, Nat.testBit_lt_two_pow hlt] at hbig
      exact hbig.symm
    subst hs
    have hn : n < 2 ^ 62 := nat_lt_pow_of_testBit_false fun i hi => by
      have hi' := h i hi
      simp [intTestBit] at hi'
      exact hi'
    unfold inSigned63 i63Min i63Max
    omega

/-- Bit-extensionality of arbitrary-precision `Int` under `intTestBit`. -/
theorem int_ext_testBit {a b : Int} (h : ∀ i, intTestBit a i = intTestBit b i) : a = b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      congr 1
      exact Nat.eq_of_testBit_eq fun i => h i
    | negSucc n =>
      have hk := h (max m n)
      have hm : m < 2 ^ (max m n) :=
        Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (Nat.le_max_left m n))
      have hn : n < 2 ^ (max m n) :=
        Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (Nat.le_max_right m n))
      simp [intTestBit, Nat.testBit_lt_two_pow hm, Nat.testBit_lt_two_pow hn] at hk
  | negSucc m =>
    cases b with
    | ofNat n =>
      have hk := h (max m n)
      have hm : m < 2 ^ (max m n) :=
        Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (Nat.le_max_left m n))
      have hn : n < 2 ^ (max m n) :=
        Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (Nat.le_max_right m n))
      simp [intTestBit, Nat.testBit_lt_two_pow hm, Nat.testBit_lt_two_pow hn] at hk
    | negSucc n =>
      congr 1
      apply Nat.eq_of_testBit_eq
      intro i
      have hi := h i
      simp [intTestBit] at hi
      exact hi

/-- Helper: one's-complement bit of `2^w - 1 - n` for `n < 2^w` and `i < w` is `!(n.testBit i)`. -/
theorem nat_testBit_two_pow_sub_one_sub {w n i : Nat} (hn : n < 2 ^ w) (hi : i < w) :
    (2 ^ w - 1 - n).testBit i = !(n.testBit i) := by
  have hbv_not : (~~~(BitVec.ofNat w n)).toNat = 2 ^ w - 1 - n := by
    rw [BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have hbit : (~~~(BitVec.ofNat w n))[i] = !((BitVec.ofNat w n)[i]) := BitVec.getElem_not hi
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat] at hbit
  rw [hbv_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at hbit
  exact hbit

/--
  Bridge theorem: for any signed 64-bit integer `x`, every bit `i < 64` of `BitVec.ofInt 64 x`
  agrees with `intTestBit x i`.
-/
theorem ofInt64_getElem_eq_intTestBit {x : Int} (hx : inSigned64 x) {i : Nat} (hi : i < 64) :
    (BitVec.ofInt 64 x)[i] = intTestBit x i := by
  rw [BitVec.getElem_eq_testBit_toNat]
  cases x with
  | ofNat n =>
    have h0 : 0 ≤ Int.ofNat n := Int.natCast_nonneg n
    have h1 : Int.ofNat n ≤ i64Max := hx.2
    rw [ofInt64_toNat_nonneg h0 h1]
    simp [intTestBit]
  | negSucc n =>
    have h0 : i64Min ≤ Int.negSucc n := hx.1
    have hneg : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    rw [ofInt64_toNat_neg h0 hneg]
    have hto : (-Int.negSucc n).toNat = n + 1 := by omega
    rw [hto]
    have hn : n < 2 ^ 64 := by unfold i64Min at h0; omega
    have heq : 2 ^ 64 - (n + 1) = 2 ^ 64 - 1 - n := by omega
    rw [heq, nat_testBit_two_pow_sub_one_sub hn hi]
    rfl

/-- Every signed 63-bit integer encoded in 64 bits satisfies the unboxed tag-disjointness invariant. -/
theorem ofInt64_isPlainUnboxed_of_inSigned63 {x : Int} (hx : inSigned63 x) :
    isPlainUnboxed (BitVec.ofInt 64 x) = true := by
  have hx64 : inSigned64 x := inSigned63_implies_inSigned64 hx
  unfold isPlainUnboxed
  rw [ofInt64_getElem_eq_intTestBit hx64 (by omega : 63 < 64)]
  rw [ofInt64_getElem_eq_intTestBit hx64 (by omega : 62 < 64)]
  rw [intTestBit_eq_sign_of_inSigned63 hx (by omega : 62 ≤ 63)]
  rw [intTestBit_eq_sign_of_inSigned63 hx (by omega : 62 ≤ 62)]
  simp

/-! ## Section 3: Native x86-64 Machine Instruction Semantics (`BitVec 64`) -/

/-- Native x86-64 `AND r64, r64`. -/
def x64And (a b : BitVec 64) : BitVec 64 := a &&& b

/-- Native x86-64 `OR r64, r64`. -/
def x64Or (a b : BitVec 64) : BitVec 64 := a ||| b

/-- Native x86-64 `XOR r64, r64`. -/
def x64Xor (a b : BitVec 64) : BitVec 64 := a ^^^ b

/--
  Native x86-64 `SHL r64, cl`: hardware masks the shift count to the low 6 bits (`count & 63`).
-/
def x64Shl (a s : BitVec 64) : BitVec 64 := a <<< (s.toNat % 64)

/--
  Native x86-64 `SAR r64, cl` (arithmetic right shift): hardware masks count to `count & 63`.
-/
def x64Sar (a s : BitVec 64) : BitVec 64 := a.sshiftRight (s.toNat % 64)

/--
  Native x86-64 `SHR r64, cl` (logical right shift): hardware masks count to `count & 63`.
-/
def x64ShrLogical (a s : BitVec 64) : BitVec 64 := a >>> (s.toNat % 64)

/-- The five Zed bounded-i64 bitwise/shift operations eligible for inline lowering. -/
inductive BitOp where
  | bitAnd
  | bitOr
  | bitXor
  | shl
  | shr
  deriving DecidableEq, Repr

/-- Arbitrary-precision integer specification (`S1BigInt` / `Int` semantics). -/
def evalSpec : BitOp → Int → Int → Int
  | .bitAnd, a, b => intBitAnd a b
  | .bitOr,  a, b => intBitOr a b
  | .bitXor, a, b => intBitXor a b
  | .shl,    a, b => intShl a b
  | .shr,    a, b => intShr a b

/-- Native x86-64 inline lowering without BigInt boxing or runtime slow-path dispatch. -/
def evalX64Inline : BitOp → BitVec 64 → BitVec 64 → BitVec 64
  | .bitAnd, a, b => x64And a b
  | .bitOr,  a, b => x64Or a b
  | .bitXor, a, b => x64Xor a b
  | .shl,    a, b => x64Shl a b
  | .shr,    a, b => x64Sar a b

/--
  Static inline-lowering guard verified by Zed's bounded range analysis (`ir_opt_bigint_elim`):
  - `bitAnd` / `bitOr` / `bitXor`: both operands in signed 63-bit range `[-2^62, 2^62 - 1]`.
  - `shl`: `a` in signed 63-bit range, `0 ≤ s ≤ 61`, and shifted result fits in signed 63-bit range.
  - `shr`: `a` in signed 63-bit range and `0 ≤ s ≤ 63`.
-/
def canInlineLower : BitOp → Int → Int → Prop
  | .bitAnd, a, b => inSigned63 a ∧ inSigned63 b
  | .bitOr,  a, b => inSigned63 a ∧ inSigned63 b
  | .bitXor, a, b => inSigned63 a ∧ inSigned63 b
  | .shl,    a, s => inSigned63 a ∧ 0 ≤ s ∧ s ≤ 61 ∧ inSigned63 (intShl a s)
  | .shr,    a, s => inSigned63 a ∧ 0 ≤ s ∧ s ≤ 63

/-! ## Section 4: Closure, Bit-for-Bit Agreement, and Value-Exact Soundness Theorems -/

theorem intBitAnd_inSigned63 {a b : Int} (ha : inSigned63 a) (hb : inSigned63 b) :
    inSigned63 (intBitAnd a b) := by
  apply inSigned63_of_testBit_const (s := decide (a < 0) && decide (b < 0))
  intro i hi
  rw [intTestBit_bitAnd, intTestBit_eq_sign_of_inSigned63 ha hi, intTestBit_eq_sign_of_inSigned63 hb hi]

theorem intBitOr_inSigned63 {a b : Int} (ha : inSigned63 a) (hb : inSigned63 b) :
    inSigned63 (intBitOr a b) := by
  apply inSigned63_of_testBit_const (s := decide (a < 0) || decide (b < 0))
  intro i hi
  rw [intTestBit_bitOr, intTestBit_eq_sign_of_inSigned63 ha hi, intTestBit_eq_sign_of_inSigned63 hb hi]

theorem intBitXor_inSigned63 {a b : Int} (ha : inSigned63 a) (hb : inSigned63 b) :
    inSigned63 (intBitXor a b) := by
  apply inSigned63_of_testBit_const (s := decide (a < 0) ^^ decide (b < 0))
  intro i hi
  rw [intTestBit_bitXor, intTestBit_eq_sign_of_inSigned63 ha hi, intTestBit_eq_sign_of_inSigned63 hb hi]

theorem intShl_eq_mul_pow {a s : Int} (hs : 0 ≤ s) :
    intShl a s = a * (2 ^ s.toNat : Nat) := by
  unfold intShl
  simp only [hs, ↓reduceIte]
  cases a with
  | ofNat n =>
    change Int.ofNat (n <<< s.toNat) = Int.ofNat n * Int.ofNat (2 ^ s.toNat)
    rw [Nat.shiftLeft_eq]
    rfl
  | negSucc n =>
    change Int.negSucc ((n + 1) <<< s.toNat - 1) = Int.negSucc n * (2 ^ s.toNat : Nat)
    rw [Nat.shiftLeft_eq]
    have hpos : 0 < (n + 1) * 2 ^ s.toNat := Nat.mul_pos (Nat.succ_pos n) (Nat.two_pow_pos s.toNat)
    have hsub : ((n + 1) * 2 ^ s.toNat - 1) + 1 = (n + 1) * 2 ^ s.toNat := Nat.sub_add_cancel hpos
    rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul]
    have hcast : ((((n + 1) * 2 ^ s.toNat - 1 : Nat) : Int) + 1) = ((n : Int) + 1) * ((2 ^ s.toNat : Nat) : Int) := by
      have h0 : ((((n + 1) * 2 ^ s.toNat - 1 + 1 : Nat) : Int)) = ((n : Int) + 1) * ((2 ^ s.toNat : Nat) : Int) := by
        rw [hsub, Int.natCast_mul, Int.natCast_add]
        rfl
      rw [Int.natCast_add] at h0
      exact h0
    rw [hcast]

theorem intShr_eq_ediv_pow {a s : Int} (hs : 0 ≤ s) :
    intShr a s = a / (2 ^ s.toNat : Nat) := by
  unfold intShr
  simp only [hs, ↓reduceIte]
  exact Int.shiftRight_eq_div_pow a s.toNat

theorem intShr_inSigned63 {a s : Int} (ha : inSigned63 a) (hs : 0 ≤ s) :
    inSigned63 (intShr a s) := by
  rw [intShr_eq_ediv_pow hs]
  have hp : (1 : Int) ≤ (2 ^ s.toNat : Nat) := by
    have := Nat.two_pow_pos s.toNat
    omega
  unfold inSigned63 i63Min i63Max at ha ⊢
  constructor
  · have hmul : (-(2 ^ 62) : Int) * (2 ^ s.toNat : Nat) ≤ a := by
      have hle : (-(2 ^ 62) : Int) * (2 ^ s.toNat : Nat) ≤ (-(2 ^ 62) : Int) * 1 :=
        Int.mul_le_mul_of_nonpos_left (by omega) hp
      omega
    exact (Int.le_ediv_iff_mul_le (by omega)).mpr hmul
  · have hlt : a < (2 ^ 62 : Int) * (2 ^ s.toNat : Nat) := by
      have hle : (2 ^ 62 : Int) * 1 ≤ (2 ^ 62 : Int) * (2 ^ s.toNat : Nat) :=
        Int.mul_le_mul_of_nonneg_left hp (by omega)
      omega
    have hdiv_lt : a / (2 ^ s.toNat : Nat) < (2 ^ 62 : Int) :=
      (Int.ediv_lt_iff_lt_mul (by omega)).mpr hlt
    omega

/-- Helper: two `BitVec 64` values with identical bits are equal, yielding `toInt` equality. -/
theorem bv64_eq_ofInt_of_bits {w : BitVec 64} {r : Int} (hr : inSigned64 r)
    (hbits : ∀ i (hi : i < 64), w[i] = intTestBit r i) :
    w = BitVec.ofInt 64 r := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [hbits i hi, ← ofInt64_getElem_eq_intTestBit hr hi]

/-- Helper: if `w` agrees bit-for-bit with `r ∈ inSigned64`, then `w.toInt = r`. -/
theorem bv64_toInt_eq_of_bits {w : BitVec 64} {r : Int} (hr : inSigned64 r)
    (hbits : ∀ i (hi : i < 64), w[i] = intTestBit r i) :
    w.toInt = r := by
  rw [bv64_eq_ofInt_of_bits hr hbits, toInt_ofInt64_eq hr]

/-- Bit-for-bit soundness of inline x86-64 `AND` vs arbitrary-precision `intBitAnd`. -/
theorem x64And_sound_bit {a b : Int} (ha : inSigned63 a) (hb : inSigned63 b) :
    ∀ i (hi : i < 64),
      (x64And (BitVec.ofInt 64 a) (BitVec.ofInt 64 b))[i] = intTestBit (intBitAnd a b) i := by
  intro i hi
  unfold x64And
  rw [BitVec.getElem_and hi, intTestBit_bitAnd]
  rw [ofInt64_getElem_eq_intTestBit (inSigned63_implies_inSigned64 ha) hi]
  rw [ofInt64_getElem_eq_intTestBit (inSigned63_implies_inSigned64 hb) hi]

/-- Value-exact soundness of inline x86-64 `AND` vs arbitrary-precision `intBitAnd`. -/
theorem x64And_sound_val {a b : Int} (ha : inSigned63 a) (hb : inSigned63 b) :
    (x64And (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)).toInt = intBitAnd a b :=
  bv64_toInt_eq_of_bits (inSigned63_implies_inSigned64 (intBitAnd_inSigned63 ha hb))
    (x64And_sound_bit ha hb)

/-- Bit-for-bit soundness of inline x86-64 `OR` vs arbitrary-precision `intBitOr`. -/
theorem x64Or_sound_bit {a b : Int} (ha : inSigned63 a) (hb : inSigned63 b) :
    ∀ i (hi : i < 64),
      (x64Or (BitVec.ofInt 64 a) (BitVec.ofInt 64 b))[i] = intTestBit (intBitOr a b) i := by
  intro i hi
  unfold x64Or
  rw [BitVec.getElem_or hi, intTestBit_bitOr]
  rw [ofInt64_getElem_eq_intTestBit (inSigned63_implies_inSigned64 ha) hi]
  rw [ofInt64_getElem_eq_intTestBit (inSigned63_implies_inSigned64 hb) hi]

/-- Value-exact soundness of inline x86-64 `OR` vs arbitrary-precision `intBitOr`. -/
theorem x64Or_sound_val {a b : Int} (ha : inSigned63 a) (hb : inSigned63 b) :
    (x64Or (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)).toInt = intBitOr a b :=
  bv64_toInt_eq_of_bits (inSigned63_implies_inSigned64 (intBitOr_inSigned63 ha hb))
    (x64Or_sound_bit ha hb)

/-- Bit-for-bit soundness of inline x86-64 `XOR` vs arbitrary-precision `intBitXor`. -/
theorem x64Xor_sound_bit {a b : Int} (ha : inSigned63 a) (hb : inSigned63 b) :
    ∀ i (hi : i < 64),
      (x64Xor (BitVec.ofInt 64 a) (BitVec.ofInt 64 b))[i] = intTestBit (intBitXor a b) i := by
  intro i hi
  unfold x64Xor
  rw [BitVec.getElem_xor hi, intTestBit_bitXor]
  rw [ofInt64_getElem_eq_intTestBit (inSigned63_implies_inSigned64 ha) hi]
  rw [ofInt64_getElem_eq_intTestBit (inSigned63_implies_inSigned64 hb) hi]

/-- Value-exact soundness of inline x86-64 `XOR` vs arbitrary-precision `intBitXor`. -/
theorem x64Xor_sound_val {a b : Int} (ha : inSigned63 a) (hb : inSigned63 b) :
    (x64Xor (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)).toInt = intBitXor a b :=
  bv64_toInt_eq_of_bits (inSigned63_implies_inSigned64 (intBitXor_inSigned63 ha hb))
    (x64Xor_sound_bit ha hb)

/-- Helper: for `0 ≤ s ≤ 63`, `(BitVec.ofInt 64 s).toNat % 64 = s.toNat`. -/
theorem shift_count_mod64_eq {s : Int} (hs0 : 0 ≤ s) (hs1 : s ≤ 63) :
    (BitVec.ofInt 64 s).toNat % 64 = s.toNat := by
  rw [ofInt64_toNat_nonneg hs0 (by unfold i64Max; omega)]
  exact Nat.mod_eq_of_lt (by omega)

/-- Value-exact soundness of inline x86-64 `SHL` vs arbitrary-precision `intShl`. -/
theorem x64Shl_sound_val {a s : Int} (ha : inSigned63 a) (hs0 : 0 ≤ s) (hs1 : s ≤ 61)
    (hres : inSigned63 (intShl a s)) :
    (x64Shl (BitVec.ofInt 64 a) (BitVec.ofInt 64 s)).toInt = intShl a s := by
  unfold x64Shl
  rw [shift_count_mod64_eq hs0 (by omega)]
  rw [BitVec.toInt_shiftLeft, intShl_eq_mul_pow hs0]
  rw [Nat.shiftLeft_eq]
  have ha64 : inSigned64 a := inSigned63_implies_inSigned64 ha
  have hres64 : inSigned64 (a * (2 ^ s.toNat : Nat)) := by
    rw [← intShl_eq_mul_pow hs0]
    exact inSigned63_implies_inSigned64 hres
  have hmod_a : ((BitVec.ofInt 64 a).toNat : Int) % (2 ^ 64 : Nat) = a % (2 ^ 64 : Nat) := by
    have hto : (BitVec.ofInt 64 a).toInt = a := toInt_ofInt64_eq ha64
    rw [BitVec.toInt_eq_toNat_cond] at hto
    generalize (BitVec.ofInt 64 a).toNat = k at hto ⊢
    split at hto
    · rw [hto]
    · rw [← hto]
      omega
  have hcong : (((BitVec.ofInt 64 a).toNat * 2 ^ s.toNat : Nat) : Int) % (2 ^ 64 : Nat) =
               (a * (2 ^ s.toNat : Nat)) % (2 ^ 64 : Nat) := by
    rw [Int.natCast_mul, Int.mul_emod, hmod_a, ← Int.mul_emod]
  have hbmod_eq :
      (((BitVec.ofInt 64 a).toNat * 2 ^ s.toNat : Nat) : Int).bmod (2 ^ 64) =
      (a * (2 ^ s.toNat : Nat)).bmod (2 ^ 64) := by
    simp only [Int.bmod]
    rw [hcong]
  rw [hbmod_eq]
  apply Int.bmod_eq_of_le
  · unfold inSigned64 i64Min at hres64; omega
  · unfold inSigned64 i64Max at hres64; omega

/-- Bit-for-bit soundness of inline x86-64 `SHL` vs arbitrary-precision `intShl`. -/
theorem x64Shl_sound_bit {a s : Int} (ha : inSigned63 a) (hs0 : 0 ≤ s) (hs1 : s ≤ 61)
    (hres : inSigned63 (intShl a s)) :
    ∀ i (hi : i < 64),
      (x64Shl (BitVec.ofInt 64 a) (BitVec.ofInt 64 s))[i] = intTestBit (intShl a s) i := by
  have hval := x64Shl_sound_val ha hs0 hs1 hres
  have hbv : x64Shl (BitVec.ofInt 64 a) (BitVec.ofInt 64 s) = BitVec.ofInt 64 (intShl a s) := by
    rw [← hval, BitVec.ofInt_toInt]
  intro i hi
  rw [hbv, ofInt64_getElem_eq_intTestBit (inSigned63_implies_inSigned64 hres) hi]

/-- Value-exact soundness of inline x86-64 `SAR` vs arbitrary-precision `intShr`. -/
theorem x64Sar_sound_val {a s : Int} (ha : inSigned63 a) (hs0 : 0 ≤ s) (hs1 : s ≤ 63) :
    (x64Sar (BitVec.ofInt 64 a) (BitVec.ofInt 64 s)).toInt = intShr a s := by
  unfold x64Sar intShr
  rw [shift_count_mod64_eq hs0 hs1]
  simp only [hs0, ↓reduceIte]
  rw [BitVec.toInt_sshiftRight, toInt_ofInt64_eq (inSigned63_implies_inSigned64 ha)]

/-- Bit-for-bit soundness of inline x86-64 `SAR` vs arbitrary-precision `intShr`. -/
theorem x64Sar_sound_bit {a s : Int} (ha : inSigned63 a) (hs0 : 0 ≤ s) (hs1 : s ≤ 63) :
    ∀ i (hi : i < 64),
      (x64Sar (BitVec.ofInt 64 a) (BitVec.ofInt 64 s))[i] = intTestBit (intShr a s) i := by
  have hval := x64Sar_sound_val ha hs0 hs1
  have hbv : x64Sar (BitVec.ofInt 64 a) (BitVec.ofInt 64 s) = BitVec.ofInt 64 (intShr a s) := by
    rw [← hval, BitVec.ofInt_toInt]
  intro i hi
  rw [hbv, ofInt64_getElem_eq_intTestBit (inSigned63_implies_inSigned64 (intShr_inSigned63 ha hs0)) hi]

/--
  Bonus soundness theorem: when `a` is statically known non-negative (`0 ≤ a ≤ 2^62 - 1`),
  x86-64 logical `SHR` agrees identically with arithmetic `SAR` and arbitrary-precision `intShr`.
-/
theorem x64ShrLogical_sound_nonneg {a s : Int} (ha0 : 0 ≤ a) (ha1 : a ≤ i63Max)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 63) :
    (x64ShrLogical (BitVec.ofInt 64 a) (BitVec.ofInt 64 s)).toInt = intShr a s := by
  have hsar_eq : x64ShrLogical (BitVec.ofInt 64 a) (BitVec.ofInt 64 s) =
                 x64Sar (BitVec.ofInt 64 a) (BitVec.ofInt 64 s) := by
    unfold x64ShrLogical x64Sar
    apply BitVec.eq_of_getElem_eq
    intro i hi
    rw [BitVec.getElem_ushiftRight, BitVec.getElem_sshiftRight]
    have hmsb : (BitVec.ofInt 64 a).msb = false := by
      rw [BitVec.msb_eq_decide, ofInt64_toNat_nonneg ha0 (by unfold i63Max i64Max at *; omega)]
      unfold i63Max at ha1
      exact decide_eq_false (by omega)
    rw [hmsb]
    split
    · rename_i hlt
      exact BitVec.getLsbD_eq_getElem hlt
    · rename_i hlt
      exact BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hlt)
  rw [hsar_eq]
  exact x64Sar_sound_val ⟨by unfold i63Min; omega, ha1⟩ hs0 hs1

/-! ## Section 5: Unified Master Soundness, Unboxed Preservation, Composition, and Zed Guard Bridge -/

/-- Master value-exact soundness theorem across all 5 bitwise/shift operations. -/
theorem bounded_i64_bitops_inline_sound_val (op : BitOp) (a b : Int)
    (hguard : canInlineLower op a b) :
    (evalX64Inline op (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)).toInt = evalSpec op a b := by
  cases op with
  | bitAnd => exact x64And_sound_val hguard.1 hguard.2
  | bitOr  => exact x64Or_sound_val hguard.1 hguard.2
  | bitXor => exact x64Xor_sound_val hguard.1 hguard.2
  | shl    => exact x64Shl_sound_val hguard.1 hguard.2.1 hguard.2.2.1 hguard.2.2.2
  | shr    => exact x64Sar_sound_val hguard.1 hguard.2.1 hguard.2.2

/-- Master bit-for-bit soundness theorem across all 5 bitwise/shift operations (all 64 bits). -/
theorem bounded_i64_bitops_inline_sound_bit (op : BitOp) (a b : Int)
    (hguard : canInlineLower op a b) :
    ∀ i (hi : i < 64),
      (evalX64Inline op (BitVec.ofInt 64 a) (BitVec.ofInt 64 b))[i] =
      intTestBit (evalSpec op a b) i := by
  cases op with
  | bitAnd => exact x64And_sound_bit hguard.1 hguard.2
  | bitOr  => exact x64Or_sound_bit hguard.1 hguard.2
  | bitXor => exact x64Xor_sound_bit hguard.1 hguard.2
  | shl    => exact x64Shl_sound_bit hguard.1 hguard.2.1 hguard.2.2.1 hguard.2.2.2
  | shr    => exact x64Sar_sound_bit hguard.1 hguard.2.1 hguard.2.2

/-- Master unboxed-invariant preservation: inline lowering never produces a BigInt-tagged bit pattern. -/
theorem bounded_i64_bitops_inline_preserves_unboxed (op : BitOp) (a b : Int)
    (hguard : canInlineLower op a b) :
    inSigned63 (evalSpec op a b) ∧
    isPlainUnboxed (evalX64Inline op (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)) = true := by
  have h63 : inSigned63 (evalSpec op a b) := by
    cases op with
    | bitAnd => exact intBitAnd_inSigned63 hguard.1 hguard.2
    | bitOr  => exact intBitOr_inSigned63 hguard.1 hguard.2
    | bitXor => exact intBitXor_inSigned63 hguard.1 hguard.2
    | shl    => exact hguard.2.2.2
    | shr    => exact intShr_inSigned63 hguard.1 hguard.2.1
  have hbv : evalX64Inline op (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) =
             BitVec.ofInt 64 (evalSpec op a b) := by
    rw [← bounded_i64_bitops_inline_sound_val op a b hguard, BitVec.ofInt_toInt]
  exact ⟨h63, by rw [hbv]; exact ofInt64_isPlainUnboxed_of_inSigned63 h63⟩

/--
  Compositional soundness: chaining two inline-lowered bounded-i64 bitops requires zero
  intermediate BigInt boxing or sanitization.
-/
theorem bounded_i64_bitops_chain_sound (op1 op2 : BitOp) (a b c : Int)
    (h1 : canInlineLower op1 a b)
    (h2 : canInlineLower op2 (evalSpec op1 a b) c) :
    (evalX64Inline op2
      (evalX64Inline op1 (BitVec.ofInt 64 a) (BitVec.ofInt 64 b))
      (BitVec.ofInt 64 c)).toInt =
    evalSpec op2 (evalSpec op1 a b) c := by
  have hbv1 : evalX64Inline op1 (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) =
              BitVec.ofInt 64 (evalSpec op1 a b) := by
    rw [← bounded_i64_bitops_inline_sound_val op1 a b h1, BitVec.ofInt_toInt]
  rw [hbv1]
  exact bounded_i64_bitops_inline_sound_val op2 (evalSpec op1 a b) c h2

/--
  Zed compiler bridge (`ir_opt_bigint_elim_aux.zed` lines 306-315):
  When `0 ≤ s ≤ hb ≤ 61` and `lim = biSafeMax / 2^hb` with `-lim ≤ a ≤ lim`,
  the arbitrary-precision shift `intShl a s` is guaranteed to lie in `inSigned63`
  (in fact in `inSafeI62`), discharging the `canInlineLower .shl` guard statically.
-/
theorem zed_shl_lim_guard_sound {a s hb : Int}
    (hs0 : 0 ≤ s) (hshb : s ≤ hb) (hhb : hb ≤ 61)
    (ha_lo : -(biSafeMax / (2 ^ hb.toNat : Nat)) ≤ a)
    (ha_hi : a ≤ biSafeMax / (2 ^ hb.toNat : Nat)) :
    canInlineLower .shl a s := by
  have hs_le_hb_nat : s.toNat ≤ hb.toNat := by omega
  have hp_s_le_hb_nat : 2 ^ s.toNat ≤ 2 ^ hb.toNat := Nat.pow_le_pow_right (by omega) hs_le_hb_nat
  have hp_s_le_hb : ((2 ^ s.toNat : Nat) : Int) ≤ ((2 ^ hb.toNat : Nat) : Int) :=
    Int.ofNat_le.mpr hp_s_le_hb_nat
  have hp_hb_pos : (0 : Int) < (2 ^ hb.toNat : Nat) := by
    have := Nat.two_pow_pos hb.toNat; omega
  have hp_s_pos : (0 : Int) < (2 ^ s.toNat : Nat) := by
    have := Nat.two_pow_pos s.toNat; omega
  have hlim_mul : (biSafeMax / (2 ^ hb.toNat : Nat)) * (2 ^ hb.toNat : Nat) ≤ biSafeMax := by
    have hdiv := Int.mul_ediv_add_emod biSafeMax (2 ^ hb.toNat : Nat)
    have hrem : 0 ≤ biSafeMax % (2 ^ hb.toNat : Nat) := Int.emod_nonneg biSafeMax (by omega)
    rw [Int.mul_comm]
    omega
  have hlim_nonneg : 0 ≤ biSafeMax / (2 ^ hb.toNat : Nat) := by
    unfold biSafeMax
    exact Int.ediv_nonneg (by omega) (by omega)
  have hlim_le_safe : biSafeMax / (2 ^ hb.toNat : Nat) ≤ biSafeMax := by
    have h1 : (1 : Int) ≤ (2 ^ hb.toNat : Nat) := by omega
    have h2 : (biSafeMax / (2 ^ hb.toNat : Nat)) * 1 ≤
              (biSafeMax / (2 ^ hb.toNat : Nat)) * (2 ^ hb.toNat : Nat) :=
      Int.mul_le_mul_of_nonneg_left h1 hlim_nonneg
    omega
  have ha63 : inSigned63 a := by
    apply inSafeI62_implies_inSigned63
    exact ⟨by omega, by omega⟩
  have hres63 : inSigned63 (intShl a s) := by
    rw [intShl_eq_mul_pow hs0]
    apply inSafeI62_implies_inSigned63
    constructor
    · have h1 : -(biSafeMax / (2 ^ hb.toNat : Nat)) * (2 ^ s.toNat : Nat) ≤ a * (2 ^ s.toNat : Nat) :=
        Int.mul_le_mul_of_nonneg_right ha_lo (by omega)
      have h2 : (biSafeMax / (2 ^ hb.toNat : Nat)) * (2 ^ s.toNat : Nat) ≤
                (biSafeMax / (2 ^ hb.toNat : Nat)) * (2 ^ hb.toNat : Nat) :=
        Int.mul_le_mul_of_nonneg_left hp_s_le_hb hlim_nonneg
      have h3 : -(biSafeMax / (2 ^ hb.toNat : Nat)) * (2 ^ s.toNat : Nat) =
                -((biSafeMax / (2 ^ hb.toNat : Nat)) * (2 ^ s.toNat : Nat)) := by
        rw [Int.neg_mul]
      omega
    · have h1 : a * (2 ^ s.toNat : Nat) ≤ (biSafeMax / (2 ^ hb.toNat : Nat)) * (2 ^ s.toNat : Nat) :=
        Int.mul_le_mul_of_nonneg_right ha_hi (by omega)
      have h2 : (biSafeMax / (2 ^ hb.toNat : Nat)) * (2 ^ s.toNat : Nat) ≤
                (biSafeMax / (2 ^ hb.toNat : Nat)) * (2 ^ hb.toNat : Nat) :=
        Int.mul_le_mul_of_nonneg_left hp_s_le_hb hlim_nonneg
      omega
  exact ⟨ha63, hs0, by omega, hres63⟩

/-! ## Section 6: Negative-Control Refutation Theorems (Proving Buggy Variants Fail) -/

/--
  Negative Control 1: Dropping the upper shift-count guard (`s ≤ 61`) on `shl` is UNSOUND.
  At `a = 1, s = 64`, x86-64 `SHL` masks `64 % 64 = 0` returning `1`, whereas `intShl 1 64 = 2^64`.
-/
theorem neg_ctrl_shl_count_64_wraps_x64 :
    ¬ (∀ a s : Int, inSigned63 a → 0 ≤ s →
        (x64Shl (BitVec.ofInt 64 a) (BitVec.ofInt 64 s)).toInt = intShl a s) := by
  intro h
  have h1 := h 1 64 (by unfold inSigned63 i63Min i63Max; omega) (by omega)
  have hneq : (x64Shl (BitVec.ofInt 64 1) (BitVec.ofInt 64 64)).toInt ≠ intShl 1 64 := by decide
  exact hneq h1

/--
  Negative Control 2: Dropping the upper shift-count guard (`s ≤ 63`) on `shr` is UNSOUND.
  At `a = 1, s = 64`, x86-64 `SAR` masks `64 % 64 = 0` returning `1`, whereas `intShr 1 64 = 0`.
-/
theorem neg_ctrl_sar_count_64_wraps_x64 :
    ¬ (∀ a s : Int, inSigned63 a → 0 ≤ s →
        (x64Sar (BitVec.ofInt 64 a) (BitVec.ofInt 64 s)).toInt = intShr a s) := by
  intro h
  have h1 := h 1 64 (by unfold inSigned63 i63Min i63Max; omega) (by omega)
  have hneq : (x64Sar (BitVec.ofInt 64 1) (BitVec.ofInt 64 64)).toInt ≠ intShr 1 64 := by decide
  exact hneq h1

/--
  Negative Control 3: Lowering `shr` to x86-64 logical `SHR` instead of arithmetic `SAR` is UNSOUND
  on negative signed-63 operands (`-2 >>> 1 = -1`, while logical `SHR` produces `2^63 - 1`).
-/
theorem neg_ctrl_shr_logical_on_negative_unsound :
    ¬ (∀ a s : Int, inSigned63 a → 0 ≤ s → s ≤ 63 →
        (x64ShrLogical (BitVec.ofInt 64 a) (BitVec.ofInt 64 s)).toInt = intShr a s) := by
  intro h
  have h1 := h (-2) 1 (by unfold inSigned63 i63Min i63Max; omega) (by omega) (by omega)
  have hneq : (x64ShrLogical (BitVec.ofInt 64 (-2)) (BitVec.ofInt 64 1)).toInt ≠ intShr (-2) 1 := by
    decide
  exact hneq h1

/--
  Negative Control 4: Dropping the non-negative shift-count guard (`0 ≤ s`) on `shl` is UNSOUND.
  At `a = 8, s = -1`, `intShl 8 (-1) = 4`, whereas x86-64 `SHL` shifts left by `(-1) mod 64 = 63`
  yielding `0`.
-/
theorem neg_ctrl_shl_negative_count_unsound :
    ¬ (∀ a s : Int, inSigned63 a → s ≤ 61 → inSigned63 (intShl a s) →
        (x64Shl (BitVec.ofInt 64 a) (BitVec.ofInt 64 s)).toInt = intShl a s) := by
  intro h
  have h1 := h 8 (-1) (by unfold inSigned63 i63Min i63Max; omega) (by omega)
    (by unfold inSigned63 i63Min i63Max intShl; decide)
  have hneq : (x64Shl (BitVec.ofInt 64 8) (BitVec.ofInt 64 (-1))).toInt ≠ intShl 8 (-1) := by decide
  exact hneq h1

/--
  Negative Control 5: Dropping the non-negative shift-count guard (`0 ≤ s`) on `shr` is UNSOUND.
  At `a = 1, s = -1`, `intShr 1 (-1) = 2`, whereas x86-64 `SAR` shifts right by `63` yielding `0`.
-/
theorem neg_ctrl_shr_negative_count_unsound :
    ¬ (∀ a s : Int, inSigned63 a → s ≤ 63 →
        (x64Sar (BitVec.ofInt 64 a) (BitVec.ofInt 64 s)).toInt = intShr a s) := by
  intro h
  have h1 := h 1 (-1) (by unfold inSigned63 i63Min i63Max; omega) (by omega)
  have hneq : (x64Sar (BitVec.ofInt 64 1) (BitVec.ofInt 64 (-1))).toInt ≠ intShr 1 (-1) := by decide
  exact hneq h1

/--
  Negative Control 6: Dropping the output signed-63 bound guard on `shl` is UNSOUND even when
  `inSigned63 a` and `0 ≤ s ≤ 61`. At `a = 2^61, s = 2`, `intShl (2^61) 2 = 2^63` overflows 64-bit
  signed two's-complement to `-2^63`.
-/
theorem neg_ctrl_shl_overflow_breaks_i64 :
    ¬ (∀ a s : Int, inSigned63 a → 0 ≤ s → s ≤ 61 →
        (x64Shl (BitVec.ofInt 64 a) (BitVec.ofInt 64 s)).toInt = intShl a s) := by
  intro h
  have h1 := h (2 ^ 61) 2 (by unfold inSigned63 i63Min i63Max; omega) (by omega) (by omega)
  have hneq : (x64Shl (BitVec.ofInt 64 (2 ^ 61)) (BitVec.ofInt 64 2)).toInt ≠ intShl (2 ^ 61) 2 := by
    decide
  exact hneq h1

/-! ## Section 7: Executable `rfl` / `decide` Witnesses -/

theorem witness_bitAnd_mixed_sign :
    (evalX64Inline .bitAnd (BitVec.ofInt 64 (-123456789)) (BitVec.ofInt 64 0xFF00FF)).toInt =
    evalSpec .bitAnd (-123456789) 0xFF00FF := by decide

theorem witness_bitOr_both_negative :
    (evalX64Inline .bitOr (BitVec.ofInt 64 (-42)) (BitVec.ofInt 64 (-17))).toInt =
    evalSpec .bitOr (-42) (-17) := by decide

theorem witness_bitXor_i63_boundaries :
    (evalX64Inline .bitXor (BitVec.ofInt 64 i63Min) (BitVec.ofInt 64 i63Max)).toInt =
    evalSpec .bitXor i63Min i63Max ∧
    evalSpec .bitXor i63Min i63Max = -1 := by decide

theorem witness_shl_negative_bounded :
    (evalX64Inline .shl (BitVec.ofInt 64 (-1024)) (BitVec.ofInt 64 12)).toInt =
    evalSpec .shl (-1024) 12 ∧
    evalSpec .shl (-1024) 12 = -4194304 := by decide

theorem witness_shr_negative_floor_div :
    (evalX64Inline .shr (BitVec.ofInt 64 (-7)) (BitVec.ofInt 64 2)).toInt =
    evalSpec .shr (-7) 2 ∧
    evalSpec .shr (-7) 2 = -2 := by decide

theorem witness_shr_i63_extremes_shift62 :
    (evalX64Inline .shr (BitVec.ofInt 64 i63Min) (BitVec.ofInt 64 62)).toInt = -1 ∧
    (evalX64Inline .shr (BitVec.ofInt 64 i63Max) (BitVec.ofInt 64 62)).toInt = 0 := by decide

theorem witness_unboxed_tag_preserved_boundaries :
    isPlainUnboxed (BitVec.ofInt 64 i63Min) = true ∧
    isPlainUnboxed (BitVec.ofInt 64 i63Max) = true ∧
    isPlainUnboxed (BitVec.ofInt 64 i64Min) = false := by decide

theorem witness_chained_unboxed_pipeline :
    (evalX64Inline .bitXor
      (evalX64Inline .shl (BitVec.ofInt 64 (-13)) (BitVec.ofInt 64 4))
      (evalX64Inline .bitAnd (BitVec.ofInt 64 0x123456) (BitVec.ofInt 64 0xFF))).toInt =
    evalSpec .bitXor (evalSpec .shl (-13) 4) (evalSpec .bitAnd 0x123456 0xFF) := by decide

end ZedVerify.BoundedI64BitopsInlineSound
