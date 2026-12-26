/-
  Wave 63 — Formal Soundness of FTLC A2 Late-IR Codegen-Prep Rewrites:
  Paired Signed/Unsigned `div`/`mod` Sharing, Disjoint-Bit `or` → `add`,
  and `(x & y) ^ x` → `ANDN` (`x & ~y`)
  (`verify/lean/FtlcA2LateIrDivModOrAddAndnSound.lean`).

  SCOPE & ALIGNMENT:
  This file is a standalone, zero-trust Lean 4.36 formal soundness proof of the
  FTLC A2 late-IR codegen-preparation rewrites in `zedc` over exact 64-bit
  two's-complement machine words (`BitVec 64`), covering:

    1. **64-Bit Two's-Complement Machine Semantics & Division/Remainder Edge Cases**:
       - Exact bit-level and integer models of `Word := BitVec 64`, `INT64_MIN`,
         `INT64_MAX`, `NEG_ONE`, `ZERO`, and `ONE`.
       - Exact hardware trap & result semantics (`DivTrap := divByZero | signedOverflow`,
         `DivOutcome α := ok v | trap t`) for:
           (a) Unsigned 64-bit `udiv64`, `urem64`, and paired `udivmod64`
               (x86-64 `div r64` producing `(RAX=q, RDX=r)` in one op).
           (b) Signed 64-bit truncating-toward-zero x86-64 `idiv` trap semantics
               (`sdiv64Trap`, `srem64Trap`, `sdivmod64Trap`), trapping identically
               on both `y = 0` (`divByZero`) and `(x = INT64_MIN ∧ y = -1)`
               (`signedOverflow`).
           (c) Signed 64-bit wrapping/non-overflowing ARM64/RISC-V semantics
               (`sdiv64Wrap`, `srem64Wrap`, `sdivmod64Wrap`), where
               `INT64_MIN / -1 = INT64_MIN` and `INT64_MIN % -1 = 0`.
       - Bit-exact reconstruction theorems (`q * y + r = x` and `r = x - q * y`)
         for BOTH unsigned and signed 64-bit division—including the remarkable
         fact that `BitVec.sdiv x y * y + BitVec.srem x y = x` holds even at
         `(INT64_MIN, -1)` in 64-bit two's-complement!
       - Signed-unsigned coincidence on non-negative operands (`msb = false`),
         unsigned power-of-2 shift/mask equivalence (`k < 64`), and signed
         power-of-2 bias / shift-count edge cases (`k = 0`, `k ≥ 64`).

    2. **Bit-Exact Disjoint-Bit `x ||| y = x + y` (and `x ^^^ y = x + y`) Soundness**:
       - Constructive proof from first principles (strong induction on `Nat`)
         of the exact bitwise-addition carry identities:
           `a + b = (a ||| b) + (a &&& b)`
           `a + b = (a ^^^ b) + 2 * (a &&& b)`
       - Lifted to arbitrary `BitVec w` and `Word = BitVec 64`, yielding the
         EXACT biconditional characterizations (with zero wraparound exceptions):
           `x ||| y = x + y ↔ x &&& y = 0#64`
           `x ^^^ y = x + y ↔ x &&& y = 0#64`
       - Overflow-absence theorems: whenever `x &&& y = 0#64`, 64-bit addition
         `x + y` has ZERO unsigned overflow (`(x + y).toNat = x.toNat + y.toNat`)
         AND ZERO signed overflow (`(x + y).toInt = x.toInt + y.toInt`), even
         when `x = INT64_MIN`!
       - Concrete FTLC A2 late-IR bit-packing idioms: shift-and-mask packing
         `(x <<< k) | (y & ((1 <<< k) - 1))`, complementary masks
         `(x & m) | (y & ~m)`, disjoint constant masks, 32-bit high/low halves,
         single-bit insertion, and `rotl`/`rotr` shift-pair disjointness
         `(x <<< k) | (x >>> (64 - k))` for `0 < k < 64`, plus explicit analysis
         of `k = 0` and x86-64 masked-shift (`k % 64`) edge cases.

    3. **Bit-Exact `ANDN` Rewrites (`(x & y) ^ x = x & ~y`) & Boolean Algebra**:
       - Bit-exact proofs of all 6 syntactic `ANDN` rewrite forms:
           `(x &&& y) ^^^ x = x &&& ~~~y`
           `(x &&& y) ^^^ y = y &&& ~~~x`
           `x ^^^ (x &&& y) = x &&& ~~~y`
           `y ^^^ (x &&& y) = y &&& ~~~x`
           `(x ||| y) ^^^ y = x &&& ~~~y`
           `x - (x &&& y) = x &&& ~~~y`
       - Explicit BMI1 `ANDN dst, src1, src2` operand order (`andn64 src1 src2 := ~~~src1 &&& src2`),
         De Morgan duals, disjoint-partition identity `(x &&& ~~~y) + (x &&& y) = x`,
         and edge cases (`0`, `-1`, `INT64_MIN`, `x = y`, `y = ~~~x`).

    4. **Sound `KnownBits` Abstract Domain for Static Disjointness Discovery**:
       - `KnownBits := { zeros : Word, ones : Word }` with well-formedness
         invariant `zeros &&& ones = 0#64` and concretization `KnownBits.models`.
       - Sound abstract transfer functions for constants, `top`, `and`, `or`,
         `xor`, `not`, `andn`, constant left/right shifts (`shl`/`lshr`), and
         lattice join (`kbJoin`).
       - Sound static disjointness test `KnownBits.disjoint a b := (a.zeros ||| b.zeros) == allOnes`
         proven to imply `x &&& y = 0#64`, `x ||| y = x + y`, and absence of
         both unsigned and signed 64-bit overflow.

    5. **Late-IR SSA Operational Semantics, FTLC A2 Rewrites & Pipeline Composition**:
       - Trap-exact SSA late-IR instruction & basic-block semantics (`evalInstr`,
         `evalBlock`) parameterized by signed-overflow trap mode (`DivMode`) and
         target BMI1 capability (`hasBmi1`).
       - Mechanized FTLC A2 passes:
           (a) `rewriteDivModPairBlock`: paired `sdiv`/`srem` and `udiv`/`urem`
               sharing (fusing into `sdivmod`/`udivmod` at the first site and
               replacing the second site with a pure `copy`, or deriving
               remainder via `x - q * y`), preserving exact trap order and all
               live register values even across intervening trapping ops.
           (b) `rewriteDisjointOrToAddBlock`: `KnownBits`-driven `or` → `add`.
           (c) `rewriteAndnBlock`: SSA-verified `(x & y) ^ x`, `(x | y) ^ y`,
               and `x - (x & y)` → BMI1 `andn`, fail-closed when `hasBmi1 = false`
               or SSA freshness is violated.
           (d) `ftlcA2LateIrPass`: full composed pipeline with master end-to-end
               semantic & trap equivalence theorem (`ftlcA2LateIrPass_sound`)
               plus `@cryptosafe` fail-closed preservation theorem.

    6. **12 Concrete Counterexample Refutation Theorems (`¬ ...`)** and
       **Kernel-Checked Executable Positive Witnesses (`rfl` / `decide`)** with
       `#guard_msgs in #print axioms` zero-trust audit.

  Aligned with Zed compiler modules:
    - `zed/backend/x64_full/superopt_peephole_core.zed` (`ANDN`, `LEA`, div/mod)
    - `zed/backend/x64_full/x64_bitboard_bmi.zed` (BMI1 `andn`)
    - `zed/selfhost/stage1_driver/ir_opt_v9_bitwise_idioms.zed`
    - `zed/selfhost/stage1_driver/ir_opt_v11_cmov_ifconv_and_div.zed`
    - `zed/selfhost/stage1_driver/ir_opt_const_divmod_sr.zed`

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib imports).
  Zero trust assumptions: zero `sorry`, zero `admit`, zero `axiom`, zero
  `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`, zero
  `native_decide`, zero `Lean.ofReduceBool`.
  Verified under `lean --trust=0 -DwarningAsError=true` and `leanchecker`.
-/

namespace ZedVerify.FtlcA2LateIrDivModOrAddAndnSound

/-! ============================================================================
    Part 1: 64-Bit Machine Words, Constants, and Bitwise-Carry Arithmetic
    ============================================================================ -/

/-- 64-bit architectural general-purpose register word (`i64` / `u64`). -/
abbrev Word := BitVec 64

/-- Minimum signed 64-bit two's-complement integer (`INT64_MIN = -2^63 = 0x8000000000000000`). -/
def INT64_MIN : Word := BitVec.intMin 64

/-- Maximum signed 64-bit two's-complement integer (`INT64_MAX = 2^63 - 1 = 0x7FFFFFFFFFFFFFFF`). -/
def INT64_MAX : Word := BitVec.intMax 64

/-- All-ones 64-bit word (`-1` in signed two's complement, `2^64 - 1` unsigned). -/
def NEG_ONE : Word := BitVec.allOnes 64

/-- Zero 64-bit word. -/
def ZERO : Word := 0#64

/-- Unit 64-bit word (`1`). -/
def ONE : Word := 1#64

/-- Mask with low 32 bits set (`0x00000000FFFFFFFF`). -/
def LO32_MASK : Word := 0x00000000FFFFFFFF#64

/-- Mask with high 32 bits set (`0xFFFFFFFF00000000`). -/
def HI32_MASK : Word := 0xFFFFFFFF00000000#64

/-- BMI1 `ANDN dst, src1, src2` semantics: `(~src1) & src2`.
    Note the x86-64 BMI1 operand order: `src1` is inverted, `src2` is kept. -/
def andn64 (src1 src2 : Word) : Word := (~~~src1) &&& src2

/-- x86-64 masked left shift (`shl r64, cl`): shift count masked to `k % 64`. -/
def shlMasked64 (x : Word) (k : Nat) : Word := x <<< (k % 64)

/-- x86-64 masked logical right shift (`shr r64, cl`): shift count masked to `k % 64`. -/
def lshrMasked64 (x : Word) (k : Nat) : Word := x >>> (k % 64)

/-- x86-64 masked arithmetic right shift (`sar r64, cl`): shift count masked to `k % 64`. -/
def ashrMasked64 (x : Word) (k : Nat) : Word := x.sshiftRight (k % 64)

theorem int64_min_toNat : INT64_MIN.toNat = 2 ^ 63 := by
  decide

theorem int64_max_toNat : INT64_MAX.toNat = 2 ^ 63 - 1 := by
  decide

theorem neg_one_toNat : NEG_ONE.toNat = 2 ^ 64 - 1 := by
  decide

theorem int64_min_toInt : INT64_MIN.toInt = -(2 ^ 63 : Int) := by
  decide

theorem int64_max_toInt : INT64_MAX.toInt = (2 ^ 63 - 1 : Int) := by
  decide

theorem neg_one_toInt : NEG_ONE.toInt = -1 := by
  decide

theorem zero_toInt : ZERO.toInt = 0 := by
  decide

theorem one_toInt : ONE.toInt = 1 := by
  decide

theorem int64_min_msb : INT64_MIN.msb = true := by
  decide

theorem int64_max_msb : INT64_MAX.msb = false := by
  decide

theorem neg_one_msb : NEG_ONE.msb = true := by
  decide

theorem neg_int64_min_eq_self : -INT64_MIN = INT64_MIN := by
  decide

theorem int64_min_mul_neg_one : INT64_MIN * NEG_ONE = INT64_MIN := by
  decide

theorem int64_min_add_int64_min : INT64_MIN + INT64_MIN = ZERO := by
  decide

theorem int64_min_or_int64_max : INT64_MIN ||| INT64_MAX = NEG_ONE := by
  decide

theorem int64_min_and_int64_max : INT64_MIN &&& INT64_MAX = ZERO := by
  decide

theorem int64_min_add_int64_max : INT64_MIN + INT64_MAX = NEG_ONE := by
  decide

theorem hi32_and_lo32_eq_zero : HI32_MASK &&& LO32_MASK = ZERO := by
  decide

theorem hi32_or_lo32_eq_neg_one : HI32_MASK ||| LO32_MASK = NEG_ONE := by
  decide

theorem not_zero_eq_neg_one : ~~~ZERO = NEG_ONE := by
  decide

theorem not_neg_one_eq_zero : ~~~NEG_ONE = ZERO := by
  decide

/-- Helper: `BitVec` equality via bit-by-bit `getLsbD` equivalence. -/
theorem word_eq_of_getLsbD {x y : Word}
    (h : ∀ i : Nat, i < 64 → x.getLsbD i = y.getLsbD i) : x = y :=
  BitVec.eq_of_getLsbD_eq h

/-- Helper: `x &&& y = 0#w` iff no bit position `< w` is set in both `x` and `y`. -/
theorem bv_and_eq_zero_iff {w : Nat} (x y : BitVec w) :
    x &&& y = 0#w ↔ ∀ i : Nat, i < w → (x.getLsbD i && y.getLsbD i) = false := by
  constructor
  · intro h i hi
    have hbit := congrArg (fun v => v.getLsbD i) h
    simpa [BitVec.getLsbD_and, BitVec.getLsbD_zero] using hbit
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.getLsbD_and, BitVec.getLsbD_zero, h i hi]

/-- Helper: `x &&& y = 0#w` implies at each bit `i < w`, `x[i] = true → y[i] = false`. -/
theorem word_and_eq_zero_iff (x y : Word) :
    x &&& y = ZERO ↔ ∀ i : Nat, i < 64 → (x.getLsbD i && y.getLsbD i) = false :=
  bv_and_eq_zero_iff x y

theorem bv_and_eq_zero_bit_disjoint {w : Nat} {x y : BitVec w}
    (h : x &&& y = 0#w) {i : Nat} (hi : i < w) (hx : x.getLsbD i = true) :
    y.getLsbD i = false := by
  have hbit := (bv_and_eq_zero_iff x y).mp h i hi
  rw [hx] at hbit
  simpa using hbit

/-! ### 1.1 Constructive `Nat` Bitwise-Carry Identities (Zero External Dependencies) -/

/-- Exact LSB identity for `Nat` bitwise OR: `(a ||| b) % 2 = (a % 2) ||| (b % 2)`. -/
private theorem nat_lor_mod_two (a b : Nat) :
    (a ||| b) % 2 = if a % 2 = 1 ∨ b % 2 = 1 then 1 else 0 := by
  have htest := Nat.testBit_or a b 0
  simp only [Nat.testBit_zero] at htest
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hor : (a ||| b) % 2 = 0 ∨ (a ||| b) % 2 = 1 := by omega
  rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1 <;> rcases hor with h0 | h1 <;>
    simp_all

/-- Exact LSB identity for `Nat` bitwise AND: `(a &&& b) % 2 = if a%2=1 ∧ b%2=1 then 1 else 0`. -/
private theorem nat_land_mod_two (a b : Nat) :
    (a &&& b) % 2 = if a % 2 = 1 ∧ b % 2 = 1 then 1 else 0 := by
  have htest := Nat.testBit_and a b 0
  simp only [Nat.testBit_zero] at htest
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hand : (a &&& b) % 2 = 0 ∨ (a &&& b) % 2 = 1 := by omega
  rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1 <;> rcases hand with h0 | h1 <;>
    simp_all

/-- Exact LSB identity for `Nat` bitwise XOR. -/
private theorem nat_xor_mod_two (a b : Nat) :
    (a ^^^ b) % 2 = if (a % 2 = 1) ≠ (b % 2 = 1) then 1 else 0 := by
  have htest := Nat.testBit_xor a b 0
  simp only [Nat.testBit_zero] at htest
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hxor : (a ^^^ b) % 2 = 0 ∨ (a ^^^ b) % 2 = 1 := by omega
  rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1 <;> rcases hxor with h0 | h1 <;>
    simp_all

/-- Exact right-shift-by-1 identity for `Nat` bitwise OR: `(a ||| b) / 2 = (a / 2) ||| (b / 2)`. -/
private theorem nat_lor_div_two (a b : Nat) :
    (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_div_two, Nat.testBit_div_two]

/-- Exact right-shift-by-1 identity for `Nat` bitwise AND: `(a &&& b) / 2 = (a / 2) &&& (b / 2)`. -/
private theorem nat_land_div_two (a b : Nat) :
    (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two, Nat.testBit_and, Nat.testBit_and,
      Nat.testBit_div_two, Nat.testBit_div_two]

/-- Exact right-shift-by-1 identity for `Nat` bitwise XOR: `(a ^^^ b) / 2 = (a / 2) ^^^ (b / 2)`. -/
private theorem nat_xor_div_two (a b : Nat) :
    (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor,
      Nat.testBit_div_two, Nat.testBit_div_two]

/-- Fundamental `Nat` bitwise-addition identity:
    `∀ a b : Nat, a + b = (a ||| b) + (a &&& b)`.
    Proved constructively by strong induction on `a + b`. -/
theorem nat_add_eq_lor_add_land : ∀ a b : Nat, a + b = (a ||| b) + (a &&& b) := by
  intro a b
  have haux : ∀ n a b : Nat, a + b ≤ n → a + b = (a ||| b) + (a &&& b) := by
    intro n
    induction n with
    | zero =>
      intro a b hle
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; rfl
    | succ n ih =>
      intro a b hle
      by_cases h0 : a = 0 ∧ b = 0
      · rcases h0 with ⟨rfl, rfl⟩; rfl
      · have hlt : a / 2 + b / 2 ≤ n := by omega
        have hrec := ih (a / 2) (b / 2) hlt
        have hlor_div := nat_lor_div_two a b
        have hland_div := nat_land_div_two a b
        have hlor_mod := nat_lor_mod_two a b
        have hland_mod := nat_land_mod_two a b
        have ha_eq : a = 2 * (a / 2) + a % 2 := by omega
        have hb_eq : b = 2 * (b / 2) + b % 2 := by omega
        have hlor_eq : a ||| b = 2 * ((a ||| b) / 2) + (a ||| b) % 2 := by omega
        have hland_eq : a &&& b = 2 * ((a &&& b) / 2) + (a &&& b) % 2 := by omega
        rw [hlor_div] at hlor_eq
        rw [hland_div] at hland_eq
        split at hlor_mod <;> split at hland_mod <;> omega
  exact haux (a + b) a b (Nat.le_refl _)

/-- Fundamental `Nat` full-adder identity:
    `∀ a b : Nat, a + b = (a ^^^ b) + 2 * (a &&& b)`.
    Proved constructively by strong induction on `a + b`. -/
theorem nat_add_eq_xor_add_two_mul_land :
    ∀ a b : Nat, a + b = (a ^^^ b) + 2 * (a &&& b) := by
  intro a b
  have haux : ∀ n a b : Nat, a + b ≤ n → a + b = (a ^^^ b) + 2 * (a &&& b) := by
    intro n
    induction n with
    | zero =>
      intro a b hle
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; rfl
    | succ n ih =>
      intro a b hle
      by_cases h0 : a = 0 ∧ b = 0
      · rcases h0 with ⟨rfl, rfl⟩; rfl
      · have hlt : a / 2 + b / 2 ≤ n := by omega
        have hrec := ih (a / 2) (b / 2) hlt
        have hxor_div := nat_xor_div_two a b
        have hland_div := nat_land_div_two a b
        have hxor_mod := nat_xor_mod_two a b
        have hland_mod := nat_land_mod_two a b
        have hxor_eq : a ^^^ b = 2 * ((a ^^^ b) / 2) + (a ^^^ b) % 2 := by omega
        have hland_eq : a &&& b = 2 * ((a &&& b) / 2) + (a &&& b) % 2 := by omega
        rw [hxor_div] at hxor_eq
        rw [hland_div] at hland_eq
        have ha_eq : a = 2 * (a / 2) + a % 2 := by omega
        have hb_eq : b = 2 * (b / 2) + b % 2 := by omega
        have h1 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have h2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases h1 with ha | ha <;> rcases h2 with hb | hb
        · have hx0 : (a ^^^ b) % 2 = 0 := by rw [hxor_mod]; simp [ha, hb]
          have hn0 : (a &&& b) % 2 = 0 := by rw [hland_mod]; simp [ha, hb]
          omega
        · have hx1 : (a ^^^ b) % 2 = 1 := by rw [hxor_mod]; simp [ha, hb]
          have hn0 : (a &&& b) % 2 = 0 := by rw [hland_mod]; simp [ha, hb]
          omega
        · have hx1 : (a ^^^ b) % 2 = 1 := by rw [hxor_mod]; simp [ha, hb]
          have hn0 : (a &&& b) % 2 = 0 := by rw [hland_mod]; simp [ha, hb]
          omega
        · have hx0 : (a ^^^ b) % 2 = 0 := by rw [hxor_mod]; simp [ha, hb]
          have hn1 : (a &&& b) % 2 = 1 := by rw [hland_mod]; simp [ha, hb]
          omega
  exact haux (a + b) a b (Nat.le_refl _)

/-! ============================================================================
    Part 2: Paired Signed/Unsigned 64-Bit `div`/`mod` Sharing & Edge Cases
    ============================================================================ -/

/-- Exact hardware division trap reasons on 64-bit targets. -/
inductive DivTrap where
  | divByZero      : DivTrap
  | signedOverflow : DivTrap
  deriving DecidableEq, Repr

/-- Exact outcome of a potentially-trapping 64-bit division/remainder operation. -/
inductive DivOutcome (α : Type) where
  | ok   : α → DivOutcome α
  | trap : DivTrap → DivOutcome α
  deriving DecidableEq, Repr

/-- Functorial map on `DivOutcome`. -/
def DivOutcome.map {α β : Type} (f : α → β) : DivOutcome α → DivOutcome β
  | .ok v   => .ok (f v)
  | .trap t => .trap t

/-- Signed division overflow mode:
    - `.trapOnMinNegOne`: x86-64 `idiv` / checked Zed semantics (`INT64_MIN / -1` traps `#DE`).
    - `.wrapOnMinNegOne`: ARM64 `sdiv` / RISC-V `div`/`rem` semantics (`INT64_MIN / -1 = (INT64_MIN, 0)`). -/
inductive DivMode where
  | trapOnMinNegOne : DivMode
  | wrapOnMinNegOne : DivMode
  deriving DecidableEq, Repr

/-! ### 2.1 Unsigned 64-Bit Division, Remainder, and Paired `udivmod64` -/

/-- Unsigned 64-bit quotient (`div r64` → `RAX`), trapping on `y = 0`. -/
def udiv64 (x y : Word) : DivOutcome Word :=
  if y = ZERO then .trap .divByZero else .ok (x.udiv y)

/-- Unsigned 64-bit remainder (`div r64` → `RDX`), trapping on `y = 0`. -/
def urem64 (x y : Word) : DivOutcome Word :=
  if y = ZERO then .trap .divByZero else .ok (x.umod y)

/-- Paired unsigned 64-bit quotient & remainder (`div r64` → `(RAX, RDX)`). -/
def udivmod64 (x y : Word) : DivOutcome (Word × Word) :=
  if y = ZERO then .trap .divByZero else .ok (x.udiv y, x.umod y)

theorem udivmod64_fst_eq_udiv64 (x y : Word) :
    (udivmod64 x y).map Prod.fst = udiv64 x y := by
  unfold udivmod64 udiv64
  split <;> rfl

theorem udivmod64_snd_eq_urem64 (x y : Word) :
    (udivmod64 x y).map Prod.snd = urem64 x y := by
  unfold udivmod64 urem64
  split <;> rfl

theorem udiv64_trap_iff (x y : Word) (t : DivTrap) :
    udiv64 x y = .trap t ↔ y = ZERO ∧ t = .divByZero := by
  unfold udiv64
  by_cases h : y = ZERO <;> simp [h, eq_comm]

theorem urem64_trap_iff (x y : Word) (t : DivTrap) :
    urem64 x y = .trap t ↔ y = ZERO ∧ t = .divByZero := by
  unfold urem64
  by_cases h : y = ZERO <;> simp [h, eq_comm]

/-- Unsigned `udiv64` and `urem64` trap on the exact same inputs with the exact same trap. -/
theorem udiv64_trap_iff_urem64_trap (x y : Word) (t : DivTrap) :
    udiv64 x y = .trap t ↔ urem64 x y = .trap t := by
  rw [udiv64_trap_iff, urem64_trap_iff]

/-- Exact `Nat` Euclidean division identity for `BitVec 64` unsigned `udiv`/`umod`. -/
theorem udiv_umod_nat_reconstruct (x y : Word) :
    (x.udiv y).toNat * y.toNat + (x.umod y).toNat = x.toNat := by
  rw [BitVec.udiv_eq, BitVec.umod_eq, BitVec.toNat_udiv, BitVec.toNat_umod]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod x.toNat y.toNat

/-- Remainder strict bound for non-zero unsigned divisor. -/
theorem umod_toNat_lt (x y : Word) (hy : y ≠ ZERO) :
    (x.umod y).toNat < y.toNat := by
  have hypos : 0 < y.toNat := by
    match Nat.eq_zero_or_pos y.toNat with
    | .inl hz =>
      exfalso
      apply hy
      apply BitVec.eq_of_toNat_eq
      simpa [ZERO] using hz
    | .inr hp => exact hp
  rw [BitVec.umod_eq, BitVec.toNat_umod]
  exact Nat.mod_lt x.toNat hypos

/-- Bit-exact 64-bit reconstruction: `x.udiv y * y + x.umod y = x` (for ALL `x y`, even `y = 0`!). -/
theorem udiv_mul_add_umod_eq (x y : Word) :
    x.udiv y * y + x.umod y = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul]
  have hrec := udiv_umod_nat_reconstruct x y
  have hlt : x.toNat < 2 ^ 64 := x.isLt
  have hmul_le : (x.udiv y).toNat * y.toNat ≤ x.toNat := by omega
  have hmul_lt : (x.udiv y).toNat * y.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hmul_le hlt
  rw [Nat.mod_eq_of_lt hmul_lt, hrec, Nat.mod_eq_of_lt hlt]

/-- Bit-exact remainder derivation from quotient (ARM64 `msub` / RISC-V `mul + sub` lowering):
    `x.umod y = x - x.udiv y * y`. -/
theorem umod_eq_sub_udiv_mul (x y : Word) :
    x.umod y = x - x.udiv y * y := by
  have h := udiv_mul_add_umod_eq x y
  have h1 : x - x.udiv y * y = (x.udiv y * y + x.umod y) - x.udiv y * y := by rw [h]
  rw [h1, BitVec.add_comm, BitVec.add_sub_cancel]

/-- Paired unsigned remainder-from-quotient soundness under `DivOutcome`. -/
theorem urem64_via_udiv64_mul_sub (x y : Word) :
    (udiv64 x y).map (fun q => x - q * y) = urem64 x y := by
  unfold udiv64 urem64
  by_cases h : y = ZERO
  · simp [h, DivOutcome.map]
  · simp only [h, ↓reduceIte, DivOutcome.map, ← umod_eq_sub_udiv_mul]

/-- Uniqueness of unsigned `(q, r)` satisfying `q * y + r = x` with `r < y` in `Nat`. -/
theorem udivmod_nat_unique (x y q r : Word) (hy : y ≠ ZERO)
    (hrec : q.toNat * y.toNat + r.toNat = x.toNat) (hr : r.toNat < y.toNat) :
    q = x.udiv y ∧ r = x.umod y := by
  have hypos : 0 < y.toNat := by
    match Nat.eq_zero_or_pos y.toNat with
    | .inl hz =>
      exfalso
      apply hy
      apply BitVec.eq_of_toNat_eq
      simpa [ZERO] using hz
    | .inr hp => exact hp
  have hq_nat : q.toNat = x.toNat / y.toNat := by
    rw [← hrec, Nat.mul_comm, Nat.mul_add_div hypos, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hr_nat : r.toNat = x.toNat % y.toNat := by
    rw [← hrec, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.udiv_eq, BitVec.toNat_udiv, hq_nat]
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.umod_eq, BitVec.toNat_umod, hr_nat]

/-- Unsigned power-of-2 division equals logical right shift for `k < 64`. -/
theorem udiv_pow2_eq_ushiftRight (x : Word) (k : Nat) (hk : k < 64) :
    x.udiv (ONE <<< k) = x >>> k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.udiv_eq, BitVec.toNat_udiv, BitVec.toNat_ushiftRight]
  have hpow : (ONE <<< k).toNat = 2 ^ k := by
    rw [ONE, BitVec.toNat_shiftLeft]
    have hlt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
    simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]
  rw [hpow, Nat.shiftRight_eq_div_pow]

/-- Unsigned power-of-2 remainder equals low-bit mask `x &&& ((1 <<< k) - 1)` for `k < 64`. -/
theorem umod_pow2_eq_and_mask (x : Word) (k : Nat) (hk : k < 64) :
    x.umod (ONE <<< k) = x &&& ((ONE <<< k) - ONE) := by
  have hpow : (ONE <<< k).toNat = 2 ^ k := by
    rw [ONE, BitVec.toNat_shiftLeft]
    have hlt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
    simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]
  have hmask : ((ONE <<< k) - ONE).toNat = 2 ^ k - 1 := by
    rw [BitVec.toNat_sub, hpow]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hlt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
    have h1 : ONE.toNat = 1 := rfl
    rw [h1]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.umod_eq, BitVec.toNat_umod, hpow, BitVec.toNat_and, hmask]
  rw [Nat.and_two_pow_sub_one_eq_mod]

/-! ### 2.2 Signed 64-Bit Division, Remainder, and Paired `sdivmod64` (Trap & Wrap Models) -/

/-- Signed 64-bit quotient parameterized by `DivMode`. -/
def sdiv64 (mode : DivMode) (x y : Word) : DivOutcome Word :=
  if y = ZERO then
    .trap .divByZero
  else if mode = .trapOnMinNegOne ∧ x = INT64_MIN ∧ y = NEG_ONE then
    .trap .signedOverflow
  else
    .ok (x.sdiv y)

/-- Signed 64-bit remainder parameterized by `DivMode`. -/
def srem64 (mode : DivMode) (x y : Word) : DivOutcome Word :=
  if y = ZERO then
    .trap .divByZero
  else if mode = .trapOnMinNegOne ∧ x = INT64_MIN ∧ y = NEG_ONE then
    .trap .signedOverflow
  else
    .ok (x.srem y)

/-- Paired signed 64-bit quotient & remainder (`idiv r64` → `(RAX, RDX)`). -/
def sdivmod64 (mode : DivMode) (x y : Word) : DivOutcome (Word × Word) :=
  if y = ZERO then
    .trap .divByZero
  else if mode = .trapOnMinNegOne ∧ x = INT64_MIN ∧ y = NEG_ONE then
    .trap .signedOverflow
  else
    .ok (x.sdiv y, x.srem y)

theorem sdivmod64_fst_eq_sdiv64 (mode : DivMode) (x y : Word) :
    (sdivmod64 mode x y).map Prod.fst = sdiv64 mode x y := by
  unfold sdivmod64 sdiv64
  split
  · rfl
  · split <;> rfl

theorem sdivmod64_snd_eq_srem64 (mode : DivMode) (x y : Word) :
    (sdivmod64 mode x y).map Prod.snd = srem64 mode x y := by
  unfold sdivmod64 srem64
  split
  · rfl
  · split <;> rfl

/-- Signed `sdiv64` and `srem64` trap on the exact same inputs (including `y = 0` and
    `INT64_MIN / -1` under `.trapOnMinNegOne`) with the exact same `DivTrap`. -/
theorem sdiv64_trap_iff_srem64_trap (mode : DivMode) (x y : Word) (t : DivTrap) :
    sdiv64 mode x y = .trap t ↔ srem64 mode x y = .trap t := by
  unfold sdiv64 srem64
  split
  · rfl
  · split <;> simp

/-- Exact `INT64_MIN / -1` behavior under `.trapOnMinNegOne` (x86-64 `idiv`). -/
theorem sdivmod64_trap_intMin_negOne :
    sdiv64 .trapOnMinNegOne INT64_MIN NEG_ONE = .trap .signedOverflow ∧
    srem64 .trapOnMinNegOne INT64_MIN NEG_ONE = .trap .signedOverflow ∧
    sdivmod64 .trapOnMinNegOne INT64_MIN NEG_ONE = .trap .signedOverflow := by
  decide

/-- Exact `INT64_MIN / -1` behavior under `.wrapOnMinNegOne` (ARM64/RISC-V). -/
theorem sdivmod64_wrap_intMin_negOne :
    sdiv64 .wrapOnMinNegOne INT64_MIN NEG_ONE = .ok INT64_MIN ∧
    srem64 .wrapOnMinNegOne INT64_MIN NEG_ONE = .ok ZERO ∧
    sdivmod64 .wrapOnMinNegOne INT64_MIN NEG_ONE = .ok (INT64_MIN, ZERO) := by
  decide

/-- Exact `INT64_MIN / 2` and `INT64_MIN % 2` behavior (no overflow!). -/
theorem sdivmod64_intMin_two (mode : DivMode) :
    sdivmod64 mode INT64_MIN 2#64 = .ok ((-4611686018427387904 : Int) |> BitVec.ofInt 64, ZERO) := by
  cases mode <;> decide

/-- Bit-exact 64-bit two's-complement reconstruction for signed division:
    `∀ x y : Word, x.sdiv y * y + x.srem y = x`.
    Notice this holds unconditionally—EVEN at `(INT64_MIN, NEG_ONE)` and `y = ZERO`! -/
private theorem int_bmod_eq_of_emod_eq (a b : Int) (m : Nat) (h : a % (m : Int) = b % (m : Int)) :
    a.bmod m = b.bmod m := by
  rw [Int.bmod_def, Int.bmod_def, h]

private theorem word_toInt_bmod (x : Word) : x.toInt.bmod (2 ^ 64) = x.toInt := by
  have hlo : -(2 ^ 63 : Int) ≤ x.toInt := by
    have := BitVec.le_toInt x
    simpa using this
  have hhi : x.toInt < (2 ^ 63 : Int) := by
    have := @BitVec.toInt_lt 64 x
    simpa using this
  rw [Int.bmod_def]
  omega

theorem sdiv_mul_add_srem_eq (x y : Word) :
    x.sdiv y * y + x.srem y = x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_add, BitVec.toInt_mul, BitVec.toInt_sdiv, BitVec.toInt_srem]
  have hbmod_mul :
      ((x.toInt.tdiv y.toInt).bmod (2 ^ 64) * y.toInt).bmod (2 ^ 64) =
      (x.toInt.tdiv y.toInt * y.toInt).bmod (2 ^ 64) := by
    apply int_bmod_eq_of_emod_eq
    rw [Int.mul_emod, Int.bmod_emod, ← Int.mul_emod]
  rw [hbmod_mul]
  have hbmod_add :
      ((x.toInt.tdiv y.toInt * y.toInt).bmod (2 ^ 64) + x.toInt.tmod y.toInt).bmod (2 ^ 64) =
      (x.toInt.tdiv y.toInt * y.toInt + x.toInt.tmod y.toInt).bmod (2 ^ 64) := by
    apply int_bmod_eq_of_emod_eq
    rw [Int.add_emod, Int.bmod_emod, ← Int.add_emod]
  rw [hbmod_add]
  have hre : x.toInt.tdiv y.toInt * y.toInt + x.toInt.tmod y.toInt = x.toInt := by
    rw [Int.mul_comm]
    exact Int.mul_tdiv_add_tmod x.toInt y.toInt
  rw [hre]
  exact word_toInt_bmod x

/-- Bit-exact signed remainder derivation from quotient (ARM64 `msub` / RISC-V `mul + sub`):
    `∀ x y : Word, x.srem y = x - x.sdiv y * y` (holds even at `INT64_MIN, -1`!). -/
theorem srem_eq_sub_sdiv_mul (x y : Word) :
    x.srem y = x - x.sdiv y * y := by
  have h := sdiv_mul_add_srem_eq x y
  have h1 : x - x.sdiv y * y = (x.sdiv y * y + x.srem y) - x.sdiv y * y := by rw [h]
  rw [h1, BitVec.add_comm, BitVec.add_sub_cancel]

/-- Paired signed remainder-from-quotient soundness under `DivOutcome` for BOTH `DivMode`s. -/
theorem srem64_via_sdiv64_mul_sub (mode : DivMode) (x y : Word) :
    (sdiv64 mode x y).map (fun q => x - q * y) = srem64 mode x y := by
  unfold sdiv64 srem64
  by_cases hy : y = ZERO
  · simp [hy, DivOutcome.map]
  · by_cases hov : mode = .trapOnMinNegOne ∧ x = INT64_MIN ∧ y = NEG_ONE
    · rcases hov with ⟨rfl, rfl, rfl⟩; decide
    · simp only [hy, hov, ↓reduceIte, DivOutcome.map, ← srem_eq_sub_sdiv_mul]

/-- Signed and unsigned division/remainder coincide on non-negative 64-bit operands
    (`x.msb = false ∧ y.msb = false`), enabling unsigned `div` lowering! -/
theorem sdiv_eq_udiv_of_nonneg (x y : Word) (hx : x.msb = false) (hy : y.msb = false) :
    x.sdiv y = x.udiv y := by
  rw [BitVec.sdiv_eq, hx, hy]

theorem srem_eq_umod_of_nonneg (x y : Word) (hx : x.msb = false) (hy : y.msb = false) :
    x.srem y = x.umod y := by
  rw [BitVec.srem_eq, BitVec.umod_eq, hx, hy]

theorem sdivmod64_eq_udivmod64_of_nonneg (mode : DivMode) (x y : Word)
    (hx : x.msb = false) (hy : y.msb = false) :
    sdivmod64 mode x y = udivmod64 x y := by
  unfold sdivmod64 udivmod64
  by_cases hz : y = ZERO
  · simp [hz]
  · have hnotmin : x ≠ INT64_MIN := by
      intro h; rw [h, int64_min_msb] at hx; cases hx
    simp [hz, hnotmin, sdiv_eq_udiv_of_nonneg x y hx hy, srem_eq_umod_of_nonneg x y hx hy]

/-- Total zero-divisor behavior of `BitVec.udiv`/`umod`/`sdiv`/`srem` (explaining why
    the `y ≠ 0` trap guard is mandatory for hardware equivalence). -/
theorem div_mod_by_zero_total (x : Word) :
    x.udiv ZERO = ZERO ∧ x.umod ZERO = x ∧ x.sdiv ZERO = ZERO ∧ x.srem ZERO = x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq; simp [BitVec.udiv_eq, ZERO]
  · apply BitVec.eq_of_toNat_eq; simp [BitVec.umod_eq, ZERO]
  · apply BitVec.eq_of_toInt_eq; simp [ZERO]
  · apply BitVec.eq_of_toInt_eq; simp [ZERO]

/-! ============================================================================
    Part 3: Bit-Exact Disjoint-Bit `x ||| y = x + y` & Zero-Overflow Theorems
    ============================================================================ -/

/-- Exact `BitVec w` addition decomposition: `x + y = (x ||| y) + (x &&& y)`. -/
theorem bv_add_eq_or_add_and {w : Nat} (x y : BitVec w) :
    x + y = (x ||| y) + (x &&& y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_or, BitVec.toNat_and]
  rw [nat_add_eq_lor_add_land x.toNat y.toNat]

/-- Exact `BitVec w` full-adder decomposition: `x + y = (x ^^^ y) + ((x &&& y) <<< 1)`. -/
theorem bv_add_eq_xor_add_shl1_and {w : Nat} (x y : BitVec w) :
    x + y = (x ^^^ y) + ((x &&& y) <<< 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_shiftLeft,
      BitVec.toNat_and]
  have hshl : (x.toNat &&& y.toNat) <<< 1 = 2 * (x.toNat &&& y.toNat) := by
    rw [Nat.shiftLeft_eq]; omega
  rw [hshl, Nat.add_mod_mod, nat_add_eq_xor_add_two_mul_land x.toNat y.toNat]

/-- **Core FTLC A2 Theorem**: Disjoint-bit `or` equals `add` IF AND ONLY IF `(x & y) == 0`
    (exact biconditional over `BitVec w`, with zero overflow exceptions!). -/
theorem bv_or_eq_add_iff {w : Nat} (x y : BitVec w) :
    x ||| y = x + y ↔ x &&& y = 0#w := by
  constructor
  · intro h
    have hdec := bv_add_eq_or_add_and x y
    rw [← h] at hdec
    have h0 : (x ||| y) + 0#w = (x ||| y) + (x &&& y) := by
      simpa using hdec
    have hsub := congrArg (fun v => v - (x ||| y)) h0
    simp only [BitVec.add_comm (x ||| y), BitVec.add_sub_cancel] at hsub
    exact hsub.symm
  · intro h
    rw [bv_add_eq_or_add_and, h, BitVec.add_zero]

/-- **Core FTLC A2 Theorem**: Disjoint-bit `xor` equals `or` when `(x & y) == 0`. -/
theorem bv_xor_eq_or_of_and_eq_zero {w : Nat} {x y : BitVec w} (h : x &&& y = 0#w) :
    x ^^^ y = x ||| y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbit := (bv_and_eq_zero_iff x y).mp h i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or]
  cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp_all

/-- Disjoint-bit `xor` equals `add` when `(x & y) == 0`. -/
theorem bv_xor_eq_add_of_and_eq_zero {w : Nat} {x y : BitVec w} (h : x &&& y = 0#w) :
    x ^^^ y = x + y := by
  rw [bv_xor_eq_or_of_and_eq_zero h, (bv_or_eq_add_iff x y).mpr h]

/-- Specialized 64-bit `Word` disjoint-bit `or ↔ add` biconditional. -/
theorem word_or_eq_add_iff (x y : Word) :
    x ||| y = x + y ↔ x &&& y = ZERO :=
  bv_or_eq_add_iff x y

/-- Specialized 64-bit `Word` forward rewrite: `(x &&& y = 0) → x ||| y = x + y`. -/
theorem word_or_eq_add_of_disjoint {x y : Word} (h : x &&& y = ZERO) :
    x ||| y = x + y :=
  (word_or_eq_add_iff x y).mpr h

/-- Specialized 64-bit `Word` `xor ↔ add` under disjointness. -/
theorem word_xor_eq_add_of_disjoint {x y : Word} (h : x &&& y = ZERO) :
    x ^^^ y = x + y :=
  bv_xor_eq_add_of_and_eq_zero h

/-- **Zero Unsigned Overflow Theorem**:
    Whenever `x &&& y = 0#64`, 64-bit addition `x + y` NEVER overflows unsigned `u64`. -/
theorem disjoint_add_no_uoverflow {x y : Word} (h : x &&& y = ZERO) :
    (x + y).toNat = x.toNat + y.toNat := by
  have hor := word_or_eq_add_of_disjoint h
  have hand0 : (x &&& y).toNat = 0 := by rw [h]; rfl
  have hnat := nat_add_eq_lor_add_land x.toNat y.toNat
  rw [← BitVec.toNat_or, ← BitVec.toNat_and, hand0, Nat.add_zero] at hnat
  rw [← hor, hnat]

/-- **Zero Signed Overflow Theorem**:
    Whenever `x &&& y = 0#64`, 64-bit addition `x + y` NEVER overflows signed `i64`
    (`(x + y).toInt = x.toInt + y.toInt`), even when `x = INT64_MIN`! -/
theorem disjoint_add_no_soverflow {x y : Word} (h : x &&& y = ZERO) :
    (x + y).toInt = x.toInt + y.toInt := by
  have hnoU := disjoint_add_no_uoverflow h
  have hor := word_or_eq_add_of_disjoint h
  have hbit63 := (bv_and_eq_zero_iff x y).mp h 63 (by omega)
  have hmsb_x : x.msb = x.getLsbD 63 := by simp [BitVec.msb_eq_getLsbD_last]
  have hmsb_y : y.msb = y.getLsbD 63 := by simp [BitVec.msb_eq_getLsbD_last]
  have hmsb_or : (x + y).msb = (x.msb || y.msb) := by
    rw [← hor, BitVec.msb_or]
  have hx_lt : x.toNat < 2 ^ 64 := x.isLt
  have hy_lt : y.toNat < 2 ^ 64 := y.isLt
  have hxy_lt : (x + y).toNat < 2 ^ 64 := (x + y).isLt
  rw [BitVec.toInt_eq_toNat_cond (x + y),
      BitVec.toInt_eq_toNat_cond x,
      BitVec.toInt_eq_toNat_cond y]
  have hmsb_true : ∀ v : Word, v.msb = true → 2 ^ 63 ≤ v.toNat := by
    intro v hv; rw [BitVec.msb_eq_decide] at hv; simp at hv; exact hv
  have hmsb_false : ∀ v : Word, v.msb = false → v.toNat < 2 ^ 63 := by
    intro v hv; rw [BitVec.msb_eq_decide] at hv; simp at hv; exact hv
  cases hx : x.msb <;> cases hy : y.msb
  · -- both non-negative
    have hxy : (x + y).msb = false := by rw [hmsb_or, hx, hy]; rfl
    have h1 : x.toNat < 2 ^ 63 := hmsb_false x hx
    have h2 : y.toNat < 2 ^ 63 := hmsb_false y hy
    have h3 : (x + y).toNat < 2 ^ 63 := hmsb_false (x + y) hxy
    have c1 : 2 * (x + y).toNat < 2 ^ 64 := by omega
    have c2 : 2 * x.toNat < 2 ^ 64 := by omega
    have c3 : 2 * y.toNat < 2 ^ 64 := by omega
    simp only [c1, c2, c3, ↓reduceIte]
    omega
  · -- x non-negative, y negative
    have hxy : (x + y).msb = true := by rw [hmsb_or, hx, hy]; rfl
    have h1 : x.toNat < 2 ^ 63 := hmsb_false x hx
    have h2 : 2 ^ 63 ≤ y.toNat := hmsb_true y hy
    have h3 : 2 ^ 63 ≤ (x + y).toNat := hmsb_true (x + y) hxy
    have c1 : ¬ (2 * (x + y).toNat < 2 ^ 64) := by omega
    have c2 : 2 * x.toNat < 2 ^ 64 := by omega
    have c3 : ¬ (2 * y.toNat < 2 ^ 64) := by omega
    simp only [c1, c2, c3, ↓reduceIte]
    omega
  · -- x negative, y non-negative
    have hxy : (x + y).msb = true := by rw [hmsb_or, hx, hy]; rfl
    have h1 : 2 ^ 63 ≤ x.toNat := hmsb_true x hx
    have h2 : y.toNat < 2 ^ 63 := hmsb_false y hy
    have h3 : 2 ^ 63 ≤ (x + y).toNat := hmsb_true (x + y) hxy
    have c1 : ¬ (2 * (x + y).toNat < 2 ^ 64) := by omega
    have c2 : ¬ (2 * x.toNat < 2 ^ 64) := by omega
    have c3 : 2 * y.toNat < 2 ^ 64 := by omega
    simp only [c1, c2, c3, ↓reduceIte]
    omega
  · -- both negative: impossible since bit 63 would be set in `x &&& y`
    rw [← hmsb_x, ← hmsb_y, hx, hy] at hbit63
    simp at hbit63

/-! ### 3.1 Concrete FTLC A2 Disjoint-Bit Packing & Shift-Edge Idioms -/

/-- Helper: bit `i` of `(1#64 <<< k) - 1#64` is `true` iff `i < k` (for `k < 64`). -/
theorem low_mask_getLsbD (k i : Nat) (hk : k < 64) :
    ((ONE <<< k) - ONE).getLsbD i = decide (i < k) := by
  have hpow : (ONE <<< k).toNat = 2 ^ k := by
    rw [ONE, BitVec.toNat_shiftLeft]
    have hlt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
    simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]
  have hmask : ((ONE <<< k) - ONE).toNat = 2 ^ k - 1 := by
    rw [BitVec.toNat_sub, hpow]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hlt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
    have h1 : ONE.toNat = 1 := rfl
    rw [h1]; omega
  rw [BitVec.getLsbD_eq_getElem?_getD]
  have htb : ((ONE <<< k) - ONE).getLsbD i = ((ONE <<< k) - ONE).toNat.testBit i := rfl
  rw [← BitVec.getLsbD_eq_getElem?_getD, htb, hmask, Nat.testBit_two_pow_sub_one]

/-- Idiom 1 (Shift-and-Mask Bit Packing):
    `(x <<< k) ||| (y &&& ((1 <<< k) - 1)) = (x <<< k) + (y &&& ((1 <<< k) - 1))`
    for all `x y : Word` and `k < 64`. -/
theorem shift_mask_pack_disjoint (x y : Word) (k : Nat) (hk : k < 64) :
    (x <<< k) &&& (y &&& ((ONE <<< k) - ONE)) = ZERO := by
  rw [word_and_eq_zero_iff]
  intro i hi
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, low_mask_getLsbD k i hk]
  by_cases hik : i < k <;> simp [hik, hi]

theorem shift_mask_pack_or_eq_add (x y : Word) (k : Nat) (hk : k < 64) :
    (x <<< k) ||| (y &&& ((ONE <<< k) - ONE)) =
    (x <<< k) + (y &&& ((ONE <<< k) - ONE)) :=
  word_or_eq_add_of_disjoint (shift_mask_pack_disjoint x y k hk)

/-- Idiom 2 (Complementary Masks):
    `(x &&& m) ||| (y &&& ~~~m) = (x &&& m) + (y &&& ~~~m)` for all `x y m : Word`. -/
theorem complementary_mask_disjoint (x y m : Word) :
    (x &&& m) &&& (y &&& ~~~m) = ZERO := by
  rw [word_and_eq_zero_iff]
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases m.getLsbD i <;> simp

theorem complementary_mask_or_eq_add (x y m : Word) :
    (x &&& m) ||| (y &&& ~~~m) = (x &&& m) + (y &&& ~~~m) :=
  word_or_eq_add_of_disjoint (complementary_mask_disjoint x y m)

/-- Idiom 3 (Disjoint Constant Masks):
    If `m1 &&& m2 = 0`, then `(x &&& m1) ||| (y &&& m2) = (x &&& m1) + (y &&& m2)`. -/
theorem disjoint_mask_or_eq_add (x y m1 m2 : Word) (hm : m1 &&& m2 = ZERO) :
    (x &&& m1) ||| (y &&& m2) = (x &&& m1) + (y &&& m2) := by
  apply word_or_eq_add_of_disjoint
  rw [word_and_eq_zero_iff]
  intro i hi
  have hmi := (word_and_eq_zero_iff m1 m2).mp hm i hi
  simp only [BitVec.getLsbD_and]
  cases hm1 : m1.getLsbD i <;> cases hm2 : m2.getLsbD i <;> simp_all

/-- Idiom 4 (32-bit High/Low Packing):
    `(x &&& HI32_MASK) ||| (y &&& LO32_MASK) = (x &&& HI32_MASK) + (y &&& LO32_MASK)`. -/
theorem hi32_lo32_or_eq_add (x y : Word) :
    (x &&& HI32_MASK) ||| (y &&& LO32_MASK) = (x &&& HI32_MASK) + (y &&& LO32_MASK) :=
  disjoint_mask_or_eq_add x y HI32_MASK LO32_MASK hi32_and_lo32_eq_zero

/-- Idiom 5 (`rotl`/`rotr` Shift-Pair Disjointness — Unmasked):
    For `0 < k < 64`, `(x <<< k) &&& (x >>> (64 - k)) = 0`, so `|||` equals `+`. -/
theorem shift_pair_disjoint (x : Word) (k : Nat) (hk0 : 0 < k) (hk64 : k < 64) :
    (x <<< k) &&& (x >>> (64 - k)) = ZERO := by
  rw [word_and_eq_zero_iff]
  intro i hi
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases hik : i < k
  · simp [hik]
  · have hge : 64 ≤ (64 - k) + i := by omega
    have hfalse : x.getLsbD ((64 - k) + i) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hge))
    simp [hfalse]

theorem shift_pair_or_eq_add (x : Word) (k : Nat) (hk0 : 0 < k) (hk64 : k < 64) :
    (x <<< k) ||| (x >>> (64 - k)) = (x <<< k) + (x >>> (64 - k)) :=
  word_or_eq_add_of_disjoint (shift_pair_disjoint x k hk0 hk64)

/-- Idiom 6 (`rotl`/`rotr` Shift-Pair Disjointness — x86-64 Masked Shifts):
    Under x86-64 masked shifts (`k % 64`), `0 < k < 64` is STRICTLY required
    (at `k = 0`, `(64 - 0) % 64 = 0`, which fails; see Counterexample 4!). -/
theorem shift_pair_masked_or_eq_add (x : Word) (k : Nat) (hk0 : 0 < k) (hk64 : k < 64) :
    shlMasked64 x k ||| lshrMasked64 x (64 - k) =
    shlMasked64 x k + lshrMasked64 x (64 - k) := by
  unfold shlMasked64 lshrMasked64
  have h1 : k % 64 = k := Nat.mod_eq_of_lt hk64
  have h2 : (64 - k) % 64 = 64 - k := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]
  exact shift_pair_or_eq_add x k hk0 hk64

/-- Idiom 7 (Sign-Bit Insertion onto Non-Negative Word):
    If `x.msb = false`, then `INT64_MIN ||| x = INT64_MIN + x`. -/
theorem int64_min_or_nonneg_eq_add (x : Word) (hx : x.msb = false) :
    INT64_MIN ||| x = INT64_MIN + x := by
  apply word_or_eq_add_of_disjoint
  rw [word_and_eq_zero_iff]
  intro i hi
  by_cases h63 : i = 63
  · subst h63
    have hx63 : x.getLsbD 63 = false := by simpa [BitVec.msb_eq_getLsbD_last] using hx
    rw [hx63]; simp
  · have hmin : INT64_MIN.getLsbD i = false := by
      change (BitVec.intMin 64).getLsbD i = false
      simp [BitVec.getLsbD_intMin, h63]
    rw [hmin]; simp

/-! ============================================================================
    Part 4: Bit-Exact `ANDN` Rewrites (`(x & y) ^ x = x & ~y`) & Boolean Algebra
    ============================================================================ -/

/-- **Core FTLC A2 Theorem (`ANDN` Form 1)**: `(x &&& y) ^^^ x = x &&& ~~~y`. -/
theorem and_xor_left_eq_andn (x y : Word) :
    (x &&& y) ^^^ x = x &&& ~~~y := by
  apply word_eq_of_getLsbD
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

/-- **Core FTLC A2 Theorem (`ANDN` Form 2)**: `(x &&& y) ^^^ y = y &&& ~~~x`. -/
theorem and_xor_right_eq_andn (x y : Word) :
    (x &&& y) ^^^ y = y &&& ~~~x := by
  apply word_eq_of_getLsbD
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

/-- **Core FTLC A2 Theorem (`ANDN` Form 3)**: `x ^^^ (x &&& y) = x &&& ~~~y`. -/
theorem xor_and_left_eq_andn (x y : Word) :
    x ^^^ (x &&& y) = x &&& ~~~y := by
  rw [BitVec.xor_comm, and_xor_left_eq_andn]

/-- **Core FTLC A2 Theorem (`ANDN` Form 4)**: `y ^^^ (x &&& y) = y &&& ~~~x`. -/
theorem xor_and_right_eq_andn (x y : Word) :
    y ^^^ (x &&& y) = y &&& ~~~x := by
  rw [BitVec.xor_comm, and_xor_right_eq_andn]

/-- **Core FTLC A2 Theorem (`ANDN` Form 5)**: `(x ||| y) ^^^ y = x &&& ~~~y`. -/
theorem or_xor_right_eq_andn (x y : Word) :
    (x ||| y) ^^^ y = x &&& ~~~y := by
  apply word_eq_of_getLsbD
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

/-- **Core FTLC A2 Theorem (`ANDN` Form 6)**: `(x ||| y) ^^^ x = y &&& ~~~x`. -/
theorem or_xor_left_eq_andn (x y : Word) :
    (x ||| y) ^^^ x = y &&& ~~~x := by
  rw [BitVec.or_comm, or_xor_right_eq_andn]

/-- Exact disjoint partition of `x` by any mask `y`:
    `(x &&& ~~~y) &&& (x &&& y) = 0`, so `(x &&& ~~~y) + (x &&& y) = x`. -/
theorem andn_and_disjoint (x y : Word) :
    (x &&& ~~~y) &&& (x &&& y) = ZERO := by
  rw [word_and_eq_zero_iff]
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

theorem andn_or_and_eq_self (x y : Word) :
    (x &&& ~~~y) ||| (x &&& y) = x := by
  apply word_eq_of_getLsbD
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

theorem andn_add_and_eq_self (x y : Word) :
    (x &&& ~~~y) + (x &&& y) = x := by
  rw [← word_or_eq_add_of_disjoint (andn_and_disjoint x y), andn_or_and_eq_self]

/-- **Core FTLC A2 Theorem (`ANDN` Form 7 — Subtraction-of-AND)**:
    `x - (x &&& y) = x &&& ~~~y` (exact 64-bit two's complement, zero borrow!). -/
theorem sub_and_eq_andn (x y : Word) :
    x - (x &&& y) = x &&& ~~~y := by
  have h := andn_add_and_eq_self x y
  have h1 : x - (x &&& y) = ((x &&& ~~~y) + (x &&& y)) - (x &&& y) := by rw [h]
  rw [h1, BitVec.add_sub_cancel]

/-- Alignment with x86-64 BMI1 `ANDN dst, src1, src2` (`~~~src1 &&& src2`):
    `(x &&& y) ^^^ x = andn64 y x` (note `y` is `src1`, `x` is `src2`!). -/
theorem and_xor_left_eq_bmi_andn (x y : Word) :
    (x &&& y) ^^^ x = andn64 y x := by
  rw [and_xor_left_eq_andn, andn64, BitVec.and_comm]

theorem or_xor_right_eq_bmi_andn (x y : Word) :
    (x ||| y) ^^^ y = andn64 y x := by
  rw [or_xor_right_eq_andn, andn64, BitVec.and_comm]

theorem sub_and_eq_bmi_andn (x y : Word) :
    x - (x &&& y) = andn64 y x := by
  rw [sub_and_eq_andn, andn64, BitVec.and_comm]

/-- De Morgan dual: `~~~(~~~x ||| y) = andn64 y x`. -/
theorem demorgan_nor_eq_bmi_andn (x y : Word) :
    ~~~(~~~x ||| y) = andn64 y x := by
  apply word_eq_of_getLsbD
  intro i hi
  simp only [andn64, BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_and,
    hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

/-- `ANDN` algebraic edge cases: `0`, `-1`, `INT64_MIN`, `x = y`, `y = ~~~x`. -/
theorem andn_edge_cases (x y : Word) :
    andn64 ZERO x = x ∧
    andn64 NEG_ONE x = ZERO ∧
    andn64 y ZERO = ZERO ∧
    andn64 x x = ZERO ∧
    andn64 (~~~x) x = x ∧
    andn64 y INT64_MIN = (INT64_MIN &&& y) ^^^ INT64_MIN := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [andn64, not_zero_eq_neg_one, NEG_ONE, BitVec.allOnes_and]
  · simp [andn64, not_neg_one_eq_zero, ZERO]
  · simp [andn64, ZERO]
  · apply word_eq_of_getLsbD; intro i hi
    simp only [andn64, BitVec.getLsbD_and, BitVec.getLsbD_not, ZERO, BitVec.getLsbD_zero,
      hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> rfl
  · apply word_eq_of_getLsbD; intro i hi
    simp only [andn64, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> rfl
  · exact (and_xor_left_eq_bmi_andn INT64_MIN y).symm

/-- `ANDN` output is always disjoint from `src1`: `(andn64 y x) &&& y = 0`. -/
theorem andn_disjoint_src1 (x y : Word) :
    andn64 y x &&& y = ZERO := by
  rw [word_and_eq_zero_iff]
  intro i hi
  simp only [andn64, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases y.getLsbD i <;> simp


/-! ============================================================================
    Part 5: Sound `KnownBits` Abstract Domain for Static Disjointness Discovery
    ============================================================================ -/

/-- `KnownBits` abstract value over 64-bit machine words:
    - bit `i` of `zeros` is `1` ⇒ concrete bit `i` is provably `0`.
    - bit `i` of `ones`  is `1` ⇒ concrete bit `i` is provably `1`. -/
structure KnownBits where
  zeros : Word
  ones  : Word
  deriving DecidableEq, Repr

/-- Well-formedness invariant: no bit position is simultaneously known-0 and known-1. -/
def KnownBits.wf (kb : KnownBits) : Prop :=
  kb.zeros &&& kb.ones = ZERO

/-- Concrete soundness relation: `kb` soundly over-approximates 64-bit word `v`. -/
def KnownBits.models (kb : KnownBits) (v : Word) : Prop :=
  (v &&& kb.zeros = ZERO) ∧ (v &&& kb.ones = kb.ones)

/-- Bit-level characterization of `KnownBits.models`. -/
theorem KnownBits.models_iff_bits (kb : KnownBits) (v : Word) :
    kb.models v ↔
      ∀ i : Nat, i < 64 →
        (kb.zeros.getLsbD i = true → v.getLsbD i = false) ∧
        (kb.ones.getLsbD i = true → v.getLsbD i = true) := by
  constructor
  · intro ⟨hz, ho⟩ i hi
    constructor
    · intro hzi
      have hbit := (word_and_eq_zero_iff v kb.zeros).mp hz i hi
      rw [hzi, Bool.and_true] at hbit
      exact hbit
    · intro hoi
      have hbit := congrArg (fun w => w.getLsbD i) ho
      rw [BitVec.getLsbD_and, hoi, Bool.and_true] at hbit
      exact hbit
  · intro h
    constructor
    · rw [word_and_eq_zero_iff]
      intro i hi
      cases hzi : kb.zeros.getLsbD i
      · simp
      · rw [(h i hi).1 hzi]; rfl
    · apply word_eq_of_getLsbD
      intro i hi
      rw [BitVec.getLsbD_and]
      cases hoi : kb.ones.getLsbD i
      · simp
      · rw [(h i hi).2 hoi]; rfl

/-- Top (unknown) abstract value: no bits known. -/
def KnownBits.top : KnownBits := { zeros := ZERO, ones := ZERO }

/-- Exact singleton abstract value for a compile-time constant `c`. -/
def KnownBits.const (c : Word) : KnownBits := { zeros := ~~~c, ones := c }

/-- Lattice join (over-approximating CFG merge / phi). -/
def KnownBits.join (a b : KnownBits) : KnownBits :=
  { zeros := a.zeros &&& b.zeros
    ones  := a.ones &&& b.ones }

/-- Abstract transfer for bitwise AND (`x &&& y`). -/
def KnownBits.and (a b : KnownBits) : KnownBits :=
  { zeros := a.zeros ||| b.zeros
    ones  := a.ones &&& b.ones }

/-- Abstract transfer for bitwise OR (`x ||| y`). -/
def KnownBits.or (a b : KnownBits) : KnownBits :=
  { zeros := a.zeros &&& b.zeros
    ones  := a.ones ||| b.ones }

/-- Abstract transfer for bitwise XOR (`x ^^^ y`). -/
def KnownBits.xor (a b : KnownBits) : KnownBits :=
  { zeros := (a.zeros &&& b.zeros) ||| (a.ones &&& b.ones)
    ones  := (a.zeros &&& b.ones) ||| (a.ones &&& b.zeros) }

/-- Abstract transfer for bitwise NOT (`~~~x`). -/
def KnownBits.not (a : KnownBits) : KnownBits :=
  { zeros := a.ones
    ones  := a.zeros }

/-- Abstract transfer for BMI1 `ANDN` (`(~src1) & src2`). -/
def KnownBits.andn (src1 src2 : KnownBits) : KnownBits :=
  KnownBits.and (KnownBits.not src1) src2

/-- Abstract transfer for constant left shift (`x <<< k`). -/
def KnownBits.shlConst (a : KnownBits) (k : Nat) : KnownBits :=
  if k < 64 then
    { zeros := (a.zeros <<< k) ||| ((ONE <<< k) - ONE)
      ones  := a.ones <<< k }
  else
    KnownBits.const ZERO

/-- Abstract transfer for constant logical right shift (`x >>> k`). -/
def KnownBits.lshrConst (a : KnownBits) (k : Nat) : KnownBits :=
  if k = 0 then
    a
  else if k < 64 then
    { zeros := (a.zeros >>> k) ||| (NEG_ONE <<< (64 - k))
      ones  := a.ones >>> k }
  else
    KnownBits.const ZERO

/-- Static disjointness check: every bit position is known-0 in `a` OR known-0 in `b`. -/
def KnownBits.disjoint (a b : KnownBits) : Bool :=
  decide (a.zeros ||| b.zeros = NEG_ONE)

/-- Static non-negativity check: sign bit (bit 63) is known-0. -/
def KnownBits.isNonNeg (a : KnownBits) : Bool :=
  a.zeros.msb

/-! ### 5.1 Soundness & Well-Formedness Proofs for All `KnownBits` Transfers -/

theorem KnownBits.top_wf : KnownBits.top.wf := by
  simp [KnownBits.wf, KnownBits.top, ZERO]

theorem KnownBits.top_models (v : Word) : KnownBits.top.models v := by
  rw [KnownBits.models_iff_bits]
  intro i _hi
  simp [KnownBits.top, ZERO]

theorem KnownBits.const_wf (c : Word) : (KnownBits.const c).wf := by
  rw [KnownBits.wf, KnownBits.const, word_and_eq_zero_iff]
  intro i hi
  simp only [BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases c.getLsbD i <;> rfl

theorem KnownBits.const_models (c : Word) : (KnownBits.const c).models c := by
  rw [KnownBits.models_iff_bits]
  intro i hi
  simp only [KnownBits.const, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases c.getLsbD i <;> simp

theorem KnownBits.join_wf {a b : KnownBits} (ha : a.wf) : (a.join b).wf := by
  rw [KnownBits.wf, KnownBits.join, word_and_eq_zero_iff]
  intro i hi
  have hai := (word_and_eq_zero_iff a.zeros a.ones).mp ha i hi
  simp only [BitVec.getLsbD_and]
  cases h1 : a.zeros.getLsbD i <;> cases h2 : a.ones.getLsbD i <;> simp_all

theorem KnownBits.join_models_left {a b : KnownBits} {v : Word} (ha : a.models v) :
    (a.join b).models v := by
  rw [KnownBits.models_iff_bits] at ha ⊢
  intro i hi
  simp only [KnownBits.join, BitVec.getLsbD_and, Bool.and_eq_true]
  exact ⟨fun ⟨h1, _⟩ => (ha i hi).1 h1, fun ⟨h1, _⟩ => (ha i hi).2 h1⟩

theorem KnownBits.join_models_right {a b : KnownBits} {v : Word} (hb : b.models v) :
    (a.join b).models v := by
  rw [KnownBits.models_iff_bits] at hb ⊢
  intro i hi
  simp only [KnownBits.join, BitVec.getLsbD_and, Bool.and_eq_true]
  exact ⟨fun ⟨_, h2⟩ => (hb i hi).1 h2, fun ⟨_, h2⟩ => (hb i hi).2 h2⟩

theorem KnownBits.and_wf {a b : KnownBits} (ha : a.wf) (hb : b.wf) :
    (a.and b).wf := by
  rw [KnownBits.wf, KnownBits.and, word_and_eq_zero_iff]
  intro i hi
  have hai := (word_and_eq_zero_iff a.zeros a.ones).mp ha i hi
  have hbi := (word_and_eq_zero_iff b.zeros b.ones).mp hb i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases h1 : a.zeros.getLsbD i <;> cases h2 : a.ones.getLsbD i <;>
    cases h3 : b.zeros.getLsbD i <;> cases h4 : b.ones.getLsbD i <;> simp_all

theorem KnownBits.and_models {a b : KnownBits} {x y : Word}
    (ha : a.models x) (hb : b.models y) :
    (a.and b).models (x &&& y) := by
  rw [KnownBits.models_iff_bits] at ha hb ⊢
  intro i hi
  simp only [KnownBits.and, BitVec.getLsbD_or, BitVec.getLsbD_and,
    Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_false_iff]
  constructor
  · intro hor
    rcases hor with hza | hzb
    · exact Or.inl ((ha i hi).1 hza)
    · exact Or.inr ((hb i hi).1 hzb)
  · intro ⟨hoa, hob⟩
    exact ⟨(ha i hi).2 hoa, (hb i hi).2 hob⟩

theorem KnownBits.or_wf {a b : KnownBits} (ha : a.wf) (hb : b.wf) :
    (a.or b).wf := by
  rw [KnownBits.wf, KnownBits.or, word_and_eq_zero_iff]
  intro i hi
  have hai := (word_and_eq_zero_iff a.zeros a.ones).mp ha i hi
  have hbi := (word_and_eq_zero_iff b.zeros b.ones).mp hb i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases h1 : a.zeros.getLsbD i <;> cases h2 : a.ones.getLsbD i <;>
    cases h3 : b.zeros.getLsbD i <;> cases h4 : b.ones.getLsbD i <;> simp_all

theorem KnownBits.or_models {a b : KnownBits} {x y : Word}
    (ha : a.models x) (hb : b.models y) :
    (a.or b).models (x ||| y) := by
  rw [KnownBits.models_iff_bits] at ha hb ⊢
  intro i hi
  simp only [KnownBits.or, BitVec.getLsbD_or, BitVec.getLsbD_and,
    Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_false_iff]
  constructor
  · intro ⟨hza, hzb⟩
    exact ⟨(ha i hi).1 hza, (hb i hi).1 hzb⟩
  · intro hor
    rcases hor with hoa | hob
    · exact Or.inl ((ha i hi).2 hoa)
    · exact Or.inr ((hb i hi).2 hob)

theorem KnownBits.xor_wf {a b : KnownBits} (ha : a.wf) (hb : b.wf) :
    (a.xor b).wf := by
  rw [KnownBits.wf, KnownBits.xor, word_and_eq_zero_iff]
  intro i hi
  have hai := (word_and_eq_zero_iff a.zeros a.ones).mp ha i hi
  have hbi := (word_and_eq_zero_iff b.zeros b.ones).mp hb i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases h1 : a.zeros.getLsbD i <;> cases h2 : a.ones.getLsbD i <;>
    cases h3 : b.zeros.getLsbD i <;> cases h4 : b.ones.getLsbD i <;> simp_all

theorem KnownBits.xor_models {a b : KnownBits} {x y : Word}
    (ha : a.models x) (hb : b.models y) :
    (a.xor b).models (x ^^^ y) := by
  rw [KnownBits.models_iff_bits] at ha hb ⊢
  intro i hi
  simp only [KnownBits.xor, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
    Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · intro hor
    rcases hor with ⟨hza, hzb⟩ | ⟨hoa, hob⟩
    · rw [(ha i hi).1 hza, (hb i hi).1 hzb]; rfl
    · rw [(ha i hi).2 hoa, (hb i hi).2 hob]; rfl
  · intro hor
    rcases hor with ⟨hza, hob⟩ | ⟨hoa, hzb⟩
    · rw [(ha i hi).1 hza, (hb i hi).2 hob]; rfl
    · rw [(ha i hi).2 hoa, (hb i hi).1 hzb]; rfl

theorem KnownBits.not_wf {a : KnownBits} (ha : a.wf) : a.not.wf := by
  rw [KnownBits.wf, KnownBits.not, BitVec.and_comm]
  exact ha

theorem KnownBits.not_models {a : KnownBits} {x : Word} (ha : a.models x) :
    a.not.models (~~~x) := by
  rw [KnownBits.models_iff_bits] at ha ⊢
  intro i hi
  simp only [KnownBits.not, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  constructor
  · intro ho; rw [(ha i hi).2 ho]; rfl
  · intro hz; rw [(ha i hi).1 hz]; rfl

theorem KnownBits.andn_models {a b : KnownBits} {x y : Word}
    (ha : a.models x) (hb : b.models y) :
    (KnownBits.andn a b).models (andn64 x y) :=
  KnownBits.and_models (KnownBits.not_models ha) hb

theorem KnownBits.shlConst_models {a : KnownBits} {x : Word} (k : Nat)
    (ha : a.models x) :
    (a.shlConst k).models (x <<< k) := by
  unfold KnownBits.shlConst
  by_cases hk : k < 64
  · simp only [hk, ↓reduceIte]
    rw [KnownBits.models_iff_bits] at ha ⊢
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, low_mask_getLsbD k i hk,
      hi, decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true]
    constructor
    · intro hor
      rcases hor with ⟨hge, hz⟩ | hlt
      · have hik : ¬ (i < k) := by simpa using hge
        have hsub : i - k < 64 := by omega
        rw [(ha (i - k) hsub).1 hz]; simp
      · have hik : i < k := by simpa using hlt
        simp [hik]
    · intro ⟨hge, ho⟩
      have hsub : i - k < 64 := by omega
      exact ⟨hge, (ha (i - k) hsub).2 ho⟩
  · simp only [hk, ↓reduceIte]
    have hzero : x <<< k = ZERO := by
      apply word_eq_of_getLsbD
      intro i hi
      rw [BitVec.getLsbD_shiftLeft, ZERO, BitVec.getLsbD_zero]
      have hik : i < k := by omega
      simp [hik]
    rw [hzero]
    exact KnownBits.const_models ZERO

theorem KnownBits.lshrConst_models {a : KnownBits} {x : Word} (k : Nat)
    (ha : a.models x) :
    (a.lshrConst k).models (x >>> k) := by
  unfold KnownBits.lshrConst
  by_cases hk0 : k = 0
  · subst hk0
    have hx0 : x >>> 0 = x := by
      apply word_eq_of_getLsbD; intro i _hi; simp
    simpa [hx0] using ha
  · simp only [hk0, ↓reduceIte]
    by_cases hk64 : k < 64
    · simp only [hk64, ↓reduceIte]
      rw [KnownBits.models_iff_bits] at ha ⊢
      intro i hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        NEG_ONE, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and, Bool.or_eq_true,
        Bool.and_eq_true]
      constructor
      · intro hor
        rcases hor with hz | ⟨hge, _⟩
        · by_cases hki : k + i < 64
          · exact (ha (k + i) hki).1 hz
          · exact Nat.testBit_lt_two_pow
              (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
        · have hik : ¬ (i < 64 - k) := by simpa using hge
          exact Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      · intro ho
        by_cases hki : k + i < 64
        · exact (ha (k + i) hki).2 ho
        · have hfalse : a.ones.getLsbD (k + i) = false :=
            Nat.testBit_lt_two_pow
              (Nat.lt_of_lt_of_le a.ones.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
          rw [hfalse] at ho; cases ho
    · simp only [hk64, ↓reduceIte]
      have hzero : x >>> k = ZERO := by
        apply word_eq_of_getLsbD
        intro i hi
        rw [BitVec.getLsbD_ushiftRight, ZERO, BitVec.getLsbD_zero]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [hzero]
      exact KnownBits.const_models ZERO

/-- **Main `KnownBits` Disjointness Soundness Theorem**:
    If `a.models x`, `b.models y`, and `a.disjoint b = true`, then:
    1. `x &&& y = 0#64`
    2. `x ||| y = x + y` (bit-exact)
    3. `x ^^^ y = x + y` (bit-exact)
    4. `(x + y).toNat = x.toNat + y.toNat` (zero unsigned overflow)
    5. `(x + y).toInt = x.toInt + y.toInt` (zero signed overflow) -/
theorem KnownBits.disjoint_sound {a b : KnownBits} {x y : Word}
    (ha : a.models x) (hb : b.models y) (hdisj : a.disjoint b = true) :
    x &&& y = ZERO ∧
    x ||| y = x + y ∧
    x ^^^ y = x + y ∧
    (x + y).toNat = x.toNat + y.toNat ∧
    (x + y).toInt = x.toInt + y.toInt := by
  have horAll : a.zeros ||| b.zeros = NEG_ONE := by
    simpa [KnownBits.disjoint] using hdisj
  have hand : x &&& y = ZERO := by
    rw [word_and_eq_zero_iff]
    intro i hi
    have hbit := congrArg (fun w => w.getLsbD i) horAll
    rw [BitVec.getLsbD_or, NEG_ONE, BitVec.getLsbD_allOnes, decide_eq_true hi] at hbit
    rw [KnownBits.models_iff_bits] at ha hb
    cases hza : a.zeros.getLsbD i
    · have hzb : b.zeros.getLsbD i = true := by simpa [hza] using hbit
      rw [(hb i hi).1 hzb]; simp
    · rw [(ha i hi).1 hza]; simp
  exact ⟨hand,
    word_or_eq_add_of_disjoint hand,
    word_xor_eq_add_of_disjoint hand,
    disjoint_add_no_uoverflow hand,
    disjoint_add_no_soverflow hand⟩

/-- Static non-negativity soundness: `a.isNonNeg = true` implies `x.msb = false`. -/
theorem KnownBits.isNonNeg_sound {a : KnownBits} {x : Word}
    (ha : a.models x) (hnn : a.isNonNeg = true) :
    x.msb = false := by
  rw [KnownBits.models_iff_bits] at ha
  have hz63 : a.zeros.getLsbD 63 = true := by
    simpa [KnownBits.isNonNeg, BitVec.msb_eq_getLsbD_last] using hnn
  have hx63 := (ha 63 (by omega)).1 hz63
  simpa [BitVec.msb_eq_getLsbD_last] using hx63

/-! ============================================================================
    Part 6: Late-IR SSA Operational Semantics & FTLC A2 Codegen-Prep Passes
    ============================================================================ -/

/-- SSA virtual register identifier. -/
abbrev VReg := Nat

/-- Total register file mapping SSA virtual registers to 64-bit words. -/
abbrev RegFile := VReg → Word

/-- Functional register update. -/
def RegFile.set (rf : RegFile) (r : VReg) (v : Word) : RegFile :=
  fun k => if k = r then v else rf k

theorem RegFile.set_eq (rf : RegFile) (r : VReg) (v : Word) :
    (rf.set r v) r = v := by
  simp [RegFile.set]

theorem RegFile.set_ne (rf : RegFile) (r k : VReg) (v : Word) (h : k ≠ r) :
    (rf.set r v) k = rf k := by
  simp [RegFile.set, h]

/-- Late-IR SSA instruction set covering pure 64-bit ALU, shifts, BMI1 `andn`,
    ARM64/RISC-V fused `msub` (`x - q * y`), and signed/unsigned `div`/`rem`/`divmod`. -/
inductive IrInstr where
  | const     (dst : VReg) (imm : Word)
  | copy      (dst src : VReg)
  | add       (dst lhs rhs : VReg)
  | sub       (dst lhs rhs : VReg)
  | mul       (dst lhs rhs : VReg)
  | subMul    (dst acc lhs rhs : VReg)   -- fused `acc - lhs * rhs` (ARM64 `msub`)
  | and       (dst lhs rhs : VReg)
  | or        (dst lhs rhs : VReg)
  | xor       (dst lhs rhs : VReg)
  | not       (dst src : VReg)
  | andn      (dst src1 src2 : VReg)     -- BMI1 `(~src1) & src2`
  | shlConst  (dst src : VReg) (k : Nat)
  | lshrConst (dst src : VReg) (k : Nat)
  | sdiv      (dst lhs rhs : VReg)
  | srem      (dst lhs rhs : VReg)
  | udiv      (dst lhs rhs : VReg)
  | urem      (dst lhs rhs : VReg)
  | sdivmod   (dstQ dstR lhs rhs : VReg) -- x86-64 paired `idiv` `(RAX=q, RDX=r)`
  | udivmod   (dstQ dstR lhs rhs : VReg) -- x86-64 paired `div`  `(RAX=q, RDX=r)`
  deriving DecidableEq, Repr

/-- List of virtual registers written by an instruction. -/
def IrInstr.defs : IrInstr → List VReg
  | .const d _          => [d]
  | .copy d _           => [d]
  | .add d _ _          => [d]
  | .sub d _ _          => [d]
  | .mul d _ _          => [d]
  | .subMul d _ _ _     => [d]
  | .and d _ _          => [d]
  | .or d _ _           => [d]
  | .xor d _ _          => [d]
  | .not d _            => [d]
  | .andn d _ _         => [d]
  | .shlConst d _ _     => [d]
  | .lshrConst d _ _    => [d]
  | .sdiv d _ _         => [d]
  | .srem d _ _         => [d]
  | .udiv d _ _         => [d]
  | .urem d _ _         => [d]
  | .sdivmod dq dr _ _  => [dq, dr]
  | .udivmod dq dr _ _  => [dq, dr]

/-- List of virtual registers read by an instruction. -/
def IrInstr.uses : IrInstr → List VReg
  | .const _ _          => []
  | .copy _ s           => [s]
  | .add _ a b          => [a, b]
  | .sub _ a b          => [a, b]
  | .mul _ a b          => [a, b]
  | .subMul _ c a b     => [c, a, b]
  | .and _ a b          => [a, b]
  | .or _ a b           => [a, b]
  | .xor _ a b          => [a, b]
  | .not _ s            => [s]
  | .andn _ a b         => [a, b]
  | .shlConst _ s _     => [s]
  | .lshrConst _ s _    => [s]
  | .sdiv _ a b         => [a, b]
  | .srem _ a b         => [a, b]
  | .udiv _ a b         => [a, b]
  | .urem _ a b         => [a, b]
  | .sdivmod _ _ a b    => [a, b]
  | .udivmod _ _ a b    => [a, b]

/-- Trap-exact single-instruction operational semantics. -/
def evalInstr (mode : DivMode) (ins : IrInstr) (rf : RegFile) : DivOutcome RegFile :=
  match ins with
  | .const d imm       => .ok (rf.set d imm)
  | .copy d s          => .ok (rf.set d (rf s))
  | .add d a b         => .ok (rf.set d (rf a + rf b))
  | .sub d a b         => .ok (rf.set d (rf a - rf b))
  | .mul d a b         => .ok (rf.set d (rf a * rf b))
  | .subMul d c a b    => .ok (rf.set d (rf c - rf a * rf b))
  | .and d a b         => .ok (rf.set d (rf a &&& rf b))
  | .or d a b          => .ok (rf.set d (rf a ||| rf b))
  | .xor d a b         => .ok (rf.set d (rf a ^^^ rf b))
  | .not d s           => .ok (rf.set d (~~~(rf s)))
  | .andn d a b        => .ok (rf.set d (andn64 (rf a) (rf b)))
  | .shlConst d s k    => .ok (rf.set d (rf s <<< k))
  | .lshrConst d s k   => .ok (rf.set d (rf s >>> k))
  | .sdiv d a b        => (sdiv64 mode (rf a) (rf b)).map (fun q => rf.set d q)
  | .srem d a b        => (srem64 mode (rf a) (rf b)).map (fun r => rf.set d r)
  | .udiv d a b        => (udiv64 (rf a) (rf b)).map (fun q => rf.set d q)
  | .urem d a b        => (urem64 (rf a) (rf b)).map (fun r => rf.set d r)
  | .sdivmod dq dr a b =>
      (sdivmod64 mode (rf a) (rf b)).map (fun qr => (rf.set dq qr.1).set dr qr.2)
  | .udivmod dq dr a b =>
      (udivmod64 (rf a) (rf b)).map (fun qr => (rf.set dq qr.1).set dr qr.2)

/-- Trap-exact basic-block operational semantics (short-circuiting on first trap). -/
def evalBlock (mode : DivMode) : List IrInstr → RegFile → DivOutcome RegFile
  | [], rf => .ok rf
  | ins :: rest, rf =>
      match evalInstr mode ins rf with
      | .ok rf'  => evalBlock mode rest rf'
      | .trap t  => .trap t

theorem evalBlock_append (mode : DivMode) (b1 b2 : List IrInstr) (rf : RegFile) :
    evalBlock mode (b1 ++ b2) rf =
      match evalBlock mode b1 rf with
      | .ok rf' => evalBlock mode b2 rf'
      | .trap t => .trap t := by
  induction b1 generalizing rf with
  | nil => rfl
  | cons ins rest ih =>
    simp only [List.cons_append, evalBlock]
    cases evalInstr mode ins rf with
    | ok rf' => exact ih rf'
    | trap t => rfl

/-- Register-file frame lemma: if `ins` does not write `r`, `rf' r = rf r`. -/
theorem evalInstr_preserves_undef (mode : DivMode) (ins : IrInstr)
    (rf rf' : RegFile) (r : VReg)
    (heval : evalInstr mode ins rf = .ok rf')
    (hnotdef : r ∉ ins.defs) :
    rf' r = rf r := by
  cases ins with
  | const d imm =>
    simp [evalInstr] at heval; subst heval
    have hne : r ≠ d := by simpa [IrInstr.defs] using hnotdef
    exact RegFile.set_ne rf d r imm hne
  | copy d s =>
    simp [evalInstr] at heval; subst heval
    have hne : r ≠ d := by simpa [IrInstr.defs] using hnotdef
    exact RegFile.set_ne rf d r _ hne
  | add d a b =>
    simp [evalInstr] at heval; subst heval
    have hne : r ≠ d := by simpa [IrInstr.defs] using hnotdef
    exact RegFile.set_ne rf d r _ hne
  | sub d a b =>
    simp [evalInstr] at heval; subst heval
    have hne : r ≠ d := by simpa [IrInstr.defs] using hnotdef
    exact RegFile.set_ne rf d r _ hne
  | mul d a b =>
    simp [evalInstr] at heval; subst heval
    have hne : r ≠ d := by simpa [IrInstr.defs] using hnotdef
    exact RegFile.set_ne rf d r _ hne
  | subMul d c a b =>
    simp [evalInstr] at heval; subst heval
    have hne : r ≠ d := by simpa [IrInstr.defs] using hnotdef
    exact RegFile.set_ne rf d r _ hne
  | and d a b =>
    simp [evalInstr] at heval; subst heval
    have hne : r ≠ d := by simpa [IrInstr.defs] using hnotdef
    exact RegFile.set_ne rf d r _ hne
  | or d a b =>
    simp [evalInstr] at heval; subst heval
    have hne : r ≠ d := by simpa [IrInstr.defs] using hnotdef
    exact RegFile.set_ne rf d r _ hne
  | xor d a b =>
    simp [evalInstr] at heval; subst heval
    have hne : r ≠ d := by simpa [IrInstr.defs] using hnotdef
    exact RegFile.set_ne rf d r _ hne
  | not d s =>
    simp [evalInstr] at heval; subst heval
    have hne : r ≠ d := by simpa [IrInstr.defs] using hnotdef
    exact RegFile.set_ne rf d r _ hne
  | andn d a b =>
    simp [evalInstr] at heval; subst heval
    have hne : r ≠ d := by simpa [IrInstr.defs] using hnotdef
    exact RegFile.set_ne rf d r _ hne
  | shlConst d s k =>
    simp [evalInstr] at heval; subst heval
    have hne : r ≠ d := by simpa [IrInstr.defs] using hnotdef
    exact RegFile.set_ne rf d r _ hne
  | lshrConst d s k =>
    simp [evalInstr] at heval; subst heval
    have hne : r ≠ d := by simpa [IrInstr.defs] using hnotdef
    exact RegFile.set_ne rf d r _ hne
  | sdiv d a b =>
    simp only [evalInstr] at heval
    cases h : sdiv64 mode (rf a) (rf b) with
    | trap t => simp [h, DivOutcome.map] at heval
    | ok v =>
      simp [h, DivOutcome.map] at heval; subst heval
      have hne : r ≠ d := by simpa [IrInstr.defs] using hnotdef
      exact RegFile.set_ne rf d r v hne
  | srem d a b =>
    simp only [evalInstr] at heval
    cases h : srem64 mode (rf a) (rf b) with
    | trap t => simp [h, DivOutcome.map] at heval
    | ok v =>
      simp [h, DivOutcome.map] at heval; subst heval
      have hne : r ≠ d := by simpa [IrInstr.defs] using hnotdef
      exact RegFile.set_ne rf d r v hne
  | udiv d a b =>
    simp only [evalInstr] at heval
    cases h : udiv64 (rf a) (rf b) with
    | trap t => simp [h, DivOutcome.map] at heval
    | ok v =>
      simp [h, DivOutcome.map] at heval; subst heval
      have hne : r ≠ d := by simpa [IrInstr.defs] using hnotdef
      exact RegFile.set_ne rf d r v hne
  | urem d a b =>
    simp only [evalInstr] at heval
    cases h : urem64 (rf a) (rf b) with
    | trap t => simp [h, DivOutcome.map] at heval
    | ok v =>
      simp [h, DivOutcome.map] at heval; subst heval
      have hne : r ≠ d := by simpa [IrInstr.defs] using hnotdef
      exact RegFile.set_ne rf d r v hne
  | sdivmod dq dr a b =>
    simp only [evalInstr] at heval
    cases h : sdivmod64 mode (rf a) (rf b) with
    | trap t => simp [h, DivOutcome.map] at heval
    | ok qr =>
      simp [h, DivOutcome.map] at heval; subst heval
      simp only [IrInstr.defs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnotdef
      rw [RegFile.set_ne _ dr r qr.2 hnotdef.2, RegFile.set_ne rf dq r qr.1 hnotdef.1]
  | udivmod dq dr a b =>
    simp only [evalInstr] at heval
    cases h : udivmod64 (rf a) (rf b) with
    | trap t => simp [h, DivOutcome.map] at heval
    | ok qr =>
      simp [h, DivOutcome.map] at heval; subst heval
      simp only [IrInstr.defs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnotdef
      rw [RegFile.set_ne _ dr r qr.2 hnotdef.2, RegFile.set_ne rf dq r qr.1 hnotdef.1]

/-- Equivalence of two register files everywhere EXCEPT possibly at one register `skip`. -/
def agreeExcept (skip : VReg) (rf1 rf2 : RegFile) : Prop :=
  ∀ r : VReg, r ≠ skip → rf1 r = rf2 r

/-- Single-instruction congruence under `agreeExcept skip`: if `skip` is not read by `ins`
    and not written by `ins`, `evalInstr` produces identical traps or `agreeExcept skip` states! -/
theorem evalInstr_agreeExcept (mode : DivMode) (ins : IrInstr) (skip : VReg)
    (rf1 rf2 : RegFile)
    (hag : agreeExcept skip rf1 rf2)
    (hnu : skip ∉ ins.uses)
    (hnd : skip ∉ ins.defs) :
    match evalInstr mode ins rf1, evalInstr mode ins rf2 with
    | .ok rf1', .ok rf2' =>
        agreeExcept skip rf1' rf2' ∧ rf1' skip = rf1 skip ∧ rf2' skip = rf2 skip
    | .trap t1, .trap t2 => t1 = t2
    | _, _ => False := by
  have hu : ∀ u, u ∈ ins.uses → rf1 u = rf2 u := by
    intro u hmem
    apply hag u
    intro heq; subst heq; exact hnu hmem
  have hd_set : ∀ (d : VReg) (v : Word), d ≠ skip →
      agreeExcept skip (rf1.set d v) (rf2.set d v) ∧
      (rf1.set d v) skip = rf1 skip ∧ (rf2.set d v) skip = rf2 skip := by
    intro d v hne
    refine ⟨?_, RegFile.set_ne rf1 d skip v hne.symm, RegFile.set_ne rf2 d skip v hne.symm⟩
    intro r hr
    by_cases hrd : r = d
    · subst hrd; simp [RegFile.set]
    · rw [RegFile.set_ne rf1 d r v hrd, RegFile.set_ne rf2 d r v hrd]; exact hag r hr
  cases ins with
  | const d imm =>
    have hne : d ≠ skip := fun h => hnd (by simp [IrInstr.defs, h])
    simpa [evalInstr] using hd_set d imm hne
  | copy d s =>
    have hne : d ≠ skip := fun h => hnd (by simp [IrInstr.defs, h])
    have hs : rf1 s = rf2 s := hu s (by simp [IrInstr.uses])
    simpa [evalInstr, hs] using hd_set d (rf2 s) hne
  | add d a b =>
    have hne : d ≠ skip := fun h => hnd (by simp [IrInstr.defs, h])
    have ha : rf1 a = rf2 a := hu a (by simp [IrInstr.uses])
    have hb : rf1 b = rf2 b := hu b (by simp [IrInstr.uses])
    simpa [evalInstr, ha, hb] using hd_set d (rf2 a + rf2 b) hne
  | sub d a b =>
    have hne : d ≠ skip := fun h => hnd (by simp [IrInstr.defs, h])
    have ha : rf1 a = rf2 a := hu a (by simp [IrInstr.uses])
    have hb : rf1 b = rf2 b := hu b (by simp [IrInstr.uses])
    simpa [evalInstr, ha, hb] using hd_set d (rf2 a - rf2 b) hne
  | mul d a b =>
    have hne : d ≠ skip := fun h => hnd (by simp [IrInstr.defs, h])
    have ha : rf1 a = rf2 a := hu a (by simp [IrInstr.uses])
    have hb : rf1 b = rf2 b := hu b (by simp [IrInstr.uses])
    simpa [evalInstr, ha, hb] using hd_set d (rf2 a * rf2 b) hne
  | subMul d c a b =>
    have hne : d ≠ skip := fun h => hnd (by simp [IrInstr.defs, h])
    have hc : rf1 c = rf2 c := hu c (by simp [IrInstr.uses])
    have ha : rf1 a = rf2 a := hu a (by simp [IrInstr.uses])
    have hb : rf1 b = rf2 b := hu b (by simp [IrInstr.uses])
    simpa [evalInstr, hc, ha, hb] using hd_set d (rf2 c - rf2 a * rf2 b) hne
  | and d a b =>
    have hne : d ≠ skip := fun h => hnd (by simp [IrInstr.defs, h])
    have ha : rf1 a = rf2 a := hu a (by simp [IrInstr.uses])
    have hb : rf1 b = rf2 b := hu b (by simp [IrInstr.uses])
    simpa [evalInstr, ha, hb] using hd_set d (rf2 a &&& rf2 b) hne
  | or d a b =>
    have hne : d ≠ skip := fun h => hnd (by simp [IrInstr.defs, h])
    have ha : rf1 a = rf2 a := hu a (by simp [IrInstr.uses])
    have hb : rf1 b = rf2 b := hu b (by simp [IrInstr.uses])
    simpa [evalInstr, ha, hb] using hd_set d (rf2 a ||| rf2 b) hne
  | xor d a b =>
    have hne : d ≠ skip := fun h => hnd (by simp [IrInstr.defs, h])
    have ha : rf1 a = rf2 a := hu a (by simp [IrInstr.uses])
    have hb : rf1 b = rf2 b := hu b (by simp [IrInstr.uses])
    simpa [evalInstr, ha, hb] using hd_set d (rf2 a ^^^ rf2 b) hne
  | not d s =>
    have hne : d ≠ skip := fun h => hnd (by simp [IrInstr.defs, h])
    have hs : rf1 s = rf2 s := hu s (by simp [IrInstr.uses])
    simpa [evalInstr, hs] using hd_set d (~~~rf2 s) hne
  | andn d a b =>
    have hne : d ≠ skip := fun h => hnd (by simp [IrInstr.defs, h])
    have ha : rf1 a = rf2 a := hu a (by simp [IrInstr.uses])
    have hb : rf1 b = rf2 b := hu b (by simp [IrInstr.uses])
    simpa [evalInstr, ha, hb] using hd_set d (andn64 (rf2 a) (rf2 b)) hne
  | shlConst d s k =>
    have hne : d ≠ skip := fun h => hnd (by simp [IrInstr.defs, h])
    have hs : rf1 s = rf2 s := hu s (by simp [IrInstr.uses])
    simpa [evalInstr, hs] using hd_set d (rf2 s <<< k) hne
  | lshrConst d s k =>
    have hne : d ≠ skip := fun h => hnd (by simp [IrInstr.defs, h])
    have hs : rf1 s = rf2 s := hu s (by simp [IrInstr.uses])
    simpa [evalInstr, hs] using hd_set d (rf2 s >>> k) hne
  | sdiv d a b =>
    have hne : d ≠ skip := fun h => hnd (by simp [IrInstr.defs, h])
    have ha : rf1 a = rf2 a := hu a (by simp [IrInstr.uses])
    have hb : rf1 b = rf2 b := hu b (by simp [IrInstr.uses])
    simp only [evalInstr, ha, hb]
    cases sdiv64 mode (rf2 a) (rf2 b) with
    | trap t => rfl
    | ok v => exact hd_set d v hne
  | srem d a b =>
    have hne : d ≠ skip := fun h => hnd (by simp [IrInstr.defs, h])
    have ha : rf1 a = rf2 a := hu a (by simp [IrInstr.uses])
    have hb : rf1 b = rf2 b := hu b (by simp [IrInstr.uses])
    simp only [evalInstr, ha, hb]
    cases srem64 mode (rf2 a) (rf2 b) with
    | trap t => rfl
    | ok v => exact hd_set d v hne
  | udiv d a b =>
    have hne : d ≠ skip := fun h => hnd (by simp [IrInstr.defs, h])
    have ha : rf1 a = rf2 a := hu a (by simp [IrInstr.uses])
    have hb : rf1 b = rf2 b := hu b (by simp [IrInstr.uses])
    simp only [evalInstr, ha, hb]
    cases udiv64 (rf2 a) (rf2 b) with
    | trap t => rfl
    | ok v => exact hd_set d v hne
  | urem d a b =>
    have hne : d ≠ skip := fun h => hnd (by simp [IrInstr.defs, h])
    have ha : rf1 a = rf2 a := hu a (by simp [IrInstr.uses])
    have hb : rf1 b = rf2 b := hu b (by simp [IrInstr.uses])
    simp only [evalInstr, ha, hb]
    cases urem64 (rf2 a) (rf2 b) with
    | trap t => rfl
    | ok v => exact hd_set d v hne
  | sdivmod dq dr a b =>
    have hneq : dq ≠ skip := fun h => hnd (by simp [IrInstr.defs, h])
    have hner : dr ≠ skip := fun h => hnd (by simp [IrInstr.defs, h])
    have ha : rf1 a = rf2 a := hu a (by simp [IrInstr.uses])
    have hb : rf1 b = rf2 b := hu b (by simp [IrInstr.uses])
    simp only [evalInstr, ha, hb]
    cases sdivmod64 mode (rf2 a) (rf2 b) with
    | trap t => rfl
    | ok qr =>
      have h1 := hd_set dq qr.1 hneq
      have h2 : agreeExcept skip ((rf1.set dq qr.1).set dr qr.2) ((rf2.set dq qr.1).set dr qr.2) := by
        intro r hr
        by_cases hdr : r = dr
        · subst hdr; simp [RegFile.set]
        · rw [RegFile.set_ne _ dr r qr.2 hdr, RegFile.set_ne _ dr r qr.2 hdr]
          exact h1.1 r hr
      refine ⟨h2, ?_, ?_⟩
      · dsimp only; rw [RegFile.set_ne _ dr skip qr.2 hner.symm, h1.2.1]
      · dsimp only; rw [RegFile.set_ne _ dr skip qr.2 hner.symm, h1.2.2]
  | udivmod dq dr a b =>
    have hneq : dq ≠ skip := fun h => hnd (by simp [IrInstr.defs, h])
    have hner : dr ≠ skip := fun h => hnd (by simp [IrInstr.defs, h])
    have ha : rf1 a = rf2 a := hu a (by simp [IrInstr.uses])
    have hb : rf1 b = rf2 b := hu b (by simp [IrInstr.uses])
    simp only [evalInstr, ha, hb]
    cases udivmod64 (rf2 a) (rf2 b) with
    | trap t => rfl
    | ok qr =>
      have h1 := hd_set dq qr.1 hneq
      have h2 : agreeExcept skip ((rf1.set dq qr.1).set dr qr.2) ((rf2.set dq qr.1).set dr qr.2) := by
        intro r hr
        by_cases hdr : r = dr
        · subst hdr; simp [RegFile.set]
        · rw [RegFile.set_ne _ dr r qr.2 hdr, RegFile.set_ne _ dr r qr.2 hdr]
          exact h1.1 r hr
      refine ⟨h2, ?_, ?_⟩
      · dsimp only; rw [RegFile.set_ne _ dr skip qr.2 hner.symm, h1.2.1]
      · dsimp only; rw [RegFile.set_ne _ dr skip qr.2 hner.symm, h1.2.2]

/-- Block-level congruence under `agreeExcept skip`. -/
theorem evalBlock_agreeExcept (mode : DivMode) (blk : List IrInstr) (skip : VReg)
    (rf1 rf2 : RegFile)
    (hag : agreeExcept skip rf1 rf2)
    (hnu : ∀ ins ∈ blk, skip ∉ ins.uses)
    (hnd : ∀ ins ∈ blk, skip ∉ ins.defs) :
    match evalBlock mode blk rf1, evalBlock mode blk rf2 with
    | .ok rf1', .ok rf2' =>
        agreeExcept skip rf1' rf2' ∧ rf1' skip = rf1 skip ∧ rf2' skip = rf2 skip
    | .trap t1, .trap t2 => t1 = t2
    | _, _ => False := by
  induction blk generalizing rf1 rf2 with
  | nil => exact ⟨hag, rfl, rfl⟩
  | cons ins rest ih =>
    simp only [evalBlock]
    have hstep := evalInstr_agreeExcept mode ins skip rf1 rf2 hag
      (hnu ins (List.mem_cons_self ..)) (hnd ins (List.mem_cons_self ..))
    cases h1 : evalInstr mode ins rf1 <;> cases h2 : evalInstr mode ins rf2
    · rw [h1, h2] at hstep
      dsimp only
      have hrest := ih _ _ hstep.1
        (fun i hi => hnu i (List.mem_cons_of_mem _ hi))
        (fun i hi => hnd i (List.mem_cons_of_mem _ hi))
      cases hr1 : evalBlock mode rest _ <;> cases hr2 : evalBlock mode rest _
      · rw [hr1, hr2] at hrest
        exact ⟨hrest.1, by rw [hrest.2.1, hstep.2.1], by rw [hrest.2.2, hstep.2.2]⟩
      · rw [hr1, hr2] at hrest; exact hrest
      · rw [hr1, hr2] at hrest; exact hrest
      · rw [hr1, hr2] at hrest; exact hrest
    · rw [h1, h2] at hstep; exact False.elim hstep
    · rw [h1, h2] at hstep; exact False.elim hstep
    · rw [h1, h2] at hstep; exact hstep

/-- Block-level frame lemma: if `r` is never defined in `blk`, `rf' r = rf r`. -/
theorem evalBlock_preserves_undef (mode : DivMode) (blk : List IrInstr)
    (rf rf' : RegFile) (r : VReg)
    (heval : evalBlock mode blk rf = .ok rf')
    (hnd : ∀ ins ∈ blk, r ∉ ins.defs) :
    rf' r = rf r := by
  induction blk generalizing rf with
  | nil => simp [evalBlock] at heval; subst heval; rfl
  | cons ins rest ih =>
    simp only [evalBlock] at heval
    cases h1 : evalInstr mode ins rf with
    | trap t => rw [h1] at heval; cases heval
    | ok rf1 =>
      rw [h1] at heval
      have hstep := evalInstr_preserves_undef mode ins rf rf1 r h1
        (hnd ins (List.mem_cons_self ..))
      have hrest := ih rf1 heval (fun i hi => hnd i (List.mem_cons_of_mem _ hi))
      rw [hrest, hstep]

/-! ### 6.1 Pass 1A: Paired `div`/`mod` Sharing via x86-64 `sdivmod` / `udivmod` Fusion -/

/-- **FTLC A2 Paired Signed `sdiv` + `srem` → `sdivmod` Fusion Soundness**:
    Given `[sdiv dstQ x y] ++ mid ++ [srem dstR x y]`, where:
    - `dstQ ≠ x`, `dstQ ≠ y`, `dstR ≠ dstQ` (SSA non-clobber),
    - `mid` neither reads nor writes `dstR` (and does not redefine `x` or `y`),
    fusing into `[sdivmod dstQ dstR x y] ++ mid` is **100% trap-and-value equivalent**
    for ALL `DivMode`s (including `y = 0` and `INT64_MIN / -1` traps AND traps inside `mid`!). -/
theorem fuse_sdiv_srem_to_sdivmod_sound
    (mode : DivMode) (dstQ dstR x y : VReg) (mid : List IrInstr) (rf : RegFile)
    (hdq_x : dstQ ≠ x) (hdq_y : dstQ ≠ y) (hdr_q : dstR ≠ dstQ)
    (hmid_nu_r : ∀ ins ∈ mid, dstR ∉ ins.uses)
    (hmid_nd_r : ∀ ins ∈ mid, dstR ∉ ins.defs)
    (hmid_nd_x : ∀ ins ∈ mid, x ∉ ins.defs)
    (hmid_nd_y : ∀ ins ∈ mid, y ∉ ins.defs) :
    evalBlock mode ([.sdivmod dstQ dstR x y] ++ mid) rf =
    evalBlock mode ([.sdiv dstQ x y] ++ mid ++ [.srem dstR x y]) rf := by
  rw [evalBlock_append, evalBlock_append, evalBlock_append]
  simp only [evalBlock, evalInstr]
  by_cases hy : rf y = ZERO
  · simp [sdivmod64, sdiv64, hy, DivOutcome.map]
  · by_cases hov : mode = .trapOnMinNegOne ∧ rf x = INT64_MIN ∧ rf y = NEG_ONE
    · rcases hov with ⟨hm, hx, hy1⟩
      have hne0 : NEG_ONE ≠ ZERO := by decide
      simp [sdivmod64, sdiv64, hm, hx, hy1, hne0, DivOutcome.map]
    · simp only [sdivmod64, sdiv64, hy, hov, ↓reduceIte, DivOutcome.map]
      let q := (rf x).sdiv (rf y)
      let r := (rf x).srem (rf y)
      let rf1 := (rf.set dstQ q).set dstR r
      let rf2 := rf.set dstQ q
      have hag : agreeExcept dstR rf1 rf2 := by
        intro k hk
        exact RegFile.set_ne rf2 dstR k r hk
      have hmid := evalBlock_agreeExcept mode mid dstR rf1 rf2 hag hmid_nu_r hmid_nd_r
      cases hm1 : evalBlock mode mid rf1 <;> cases hm2 : evalBlock mode mid rf2
      · rw [hm1, hm2] at hmid
        rename_i rf1' rf2'
        have hx_eq : rf2' x = rf x := by
          rw [evalBlock_preserves_undef mode mid rf2 rf2' x hm2 hmid_nd_x]
          exact RegFile.set_ne rf dstQ x q hdq_x.symm
        have hy_eq : rf2' y = rf y := by
          rw [evalBlock_preserves_undef mode mid rf2 rf2' y hm2 hmid_nd_y]
          exact RegFile.set_ne rf dstQ y q hdq_y.symm
        simp only [srem64, hx_eq, hy_eq, hy, hov, ↓reduceIte]
        congr 1
        funext k
        by_cases hkr : k = dstR
        · subst hkr
          rw [RegFile.set_eq, hmid.2.1]
          exact RegFile.set_eq rf2 k r
        · rw [RegFile.set_ne rf2' dstR k r hkr]
          exact hmid.1 k hkr
      · rw [hm1, hm2] at hmid; exact False.elim hmid
      · rw [hm1, hm2] at hmid; exact False.elim hmid
      · rw [hm1, hm2] at hmid; subst hmid; rfl

/-- **FTLC A2 Paired Unsigned `udiv` + `urem` → `udivmod` Fusion Soundness**:
    Exact bit-and-trap equivalence for unsigned 64-bit `div`/`mod` sharing. -/
theorem fuse_udiv_urem_to_udivmod_sound
    (mode : DivMode) (dstQ dstR x y : VReg) (mid : List IrInstr) (rf : RegFile)
    (hdq_x : dstQ ≠ x) (hdq_y : dstQ ≠ y)
    (hmid_nu_r : ∀ ins ∈ mid, dstR ∉ ins.uses)
    (hmid_nd_r : ∀ ins ∈ mid, dstR ∉ ins.defs)
    (hmid_nd_x : ∀ ins ∈ mid, x ∉ ins.defs)
    (hmid_nd_y : ∀ ins ∈ mid, y ∉ ins.defs) :
    evalBlock mode ([.udivmod dstQ dstR x y] ++ mid) rf =
    evalBlock mode ([.udiv dstQ x y] ++ mid ++ [.urem dstR x y]) rf := by
  rw [evalBlock_append, evalBlock_append, evalBlock_append]
  simp only [evalBlock, evalInstr]
  by_cases hy : rf y = ZERO
  · simp [udivmod64, udiv64, hy, DivOutcome.map]
  · simp only [udivmod64, udiv64, hy, ↓reduceIte, DivOutcome.map]
    let q := (rf x).udiv (rf y)
    let r := (rf x).umod (rf y)
    let rf1 := (rf.set dstQ q).set dstR r
    let rf2 := rf.set dstQ q
    have hag : agreeExcept dstR rf1 rf2 := by
      intro k hk
      exact RegFile.set_ne rf2 dstR k r hk
    have hmid := evalBlock_agreeExcept mode mid dstR rf1 rf2 hag hmid_nu_r hmid_nd_r
    cases hm1 : evalBlock mode mid rf1 <;> cases hm2 : evalBlock mode mid rf2
    · rw [hm1, hm2] at hmid
      rename_i rf1' rf2'
      have hx_eq : rf2' x = rf x := by
        rw [evalBlock_preserves_undef mode mid rf2 rf2' x hm2 hmid_nd_x]
        exact RegFile.set_ne rf dstQ x q hdq_x.symm
      have hy_eq : rf2' y = rf y := by
        rw [evalBlock_preserves_undef mode mid rf2 rf2' y hm2 hmid_nd_y]
        exact RegFile.set_ne rf dstQ y q hdq_y.symm
      simp only [urem64, hx_eq, hy_eq, hy, ↓reduceIte]
      congr 1
      funext k
      by_cases hkr : k = dstR
      · subst hkr
        rw [RegFile.set_eq, hmid.2.1]
        exact RegFile.set_eq rf2 k r
      · rw [RegFile.set_ne rf2' dstR k r hkr]
        exact hmid.1 k hkr
    · rw [hm1, hm2] at hmid; exact False.elim hmid
    · rw [hm1, hm2] at hmid; exact False.elim hmid
    · rw [hm1, hm2] at hmid; subst hmid; rfl

/-- **Symmetric Order (`srem` first, then `sdiv` → `sdivmod`)**:
    When `srem` precedes `sdiv`, fusing into `sdivmod` at the first site is equally sound. -/
theorem fuse_srem_sdiv_to_sdivmod_sound
    (mode : DivMode) (dstQ dstR x y : VReg) (mid : List IrInstr) (rf : RegFile)
    (hdr_x : dstR ≠ x) (hdr_y : dstR ≠ y) (hdq_r : dstQ ≠ dstR)
    (hmid_nu_q : ∀ ins ∈ mid, dstQ ∉ ins.uses)
    (hmid_nd_q : ∀ ins ∈ mid, dstQ ∉ ins.defs)
    (hmid_nd_x : ∀ ins ∈ mid, x ∉ ins.defs)
    (hmid_nd_y : ∀ ins ∈ mid, y ∉ ins.defs) :
    evalBlock mode ([.sdivmod dstQ dstR x y] ++ mid) rf =
    evalBlock mode ([.srem dstR x y] ++ mid ++ [.sdiv dstQ x y]) rf := by
  rw [evalBlock_append, evalBlock_append, evalBlock_append]
  simp only [evalBlock, evalInstr]
  by_cases hy : rf y = ZERO
  · simp [sdivmod64, srem64, hy, DivOutcome.map]
  · by_cases hov : mode = .trapOnMinNegOne ∧ rf x = INT64_MIN ∧ rf y = NEG_ONE
    · rcases hov with ⟨hm, hx, hy1⟩
      have hne0 : NEG_ONE ≠ ZERO := by decide
      simp [sdivmod64, srem64, hm, hx, hy1, hne0, DivOutcome.map]
    · simp only [sdivmod64, srem64, hy, hov, ↓reduceIte, DivOutcome.map]
      let q := (rf x).sdiv (rf y)
      let r := (rf x).srem (rf y)
      let rf1 := (rf.set dstQ q).set dstR r
      let rf2 := rf.set dstR r
      have hag : agreeExcept dstQ rf1 rf2 := by
        intro k hk
        by_cases hkr : k = dstR
        · subst hkr; simp [rf1, rf2, RegFile.set]
        · dsimp only [rf1, rf2]
          rw [RegFile.set_ne _ dstR k r hkr, RegFile.set_ne rf dstQ k q hk,
              RegFile.set_ne rf dstR k r hkr]
      have hmid := evalBlock_agreeExcept mode mid dstQ rf1 rf2 hag hmid_nu_q hmid_nd_q
      cases hm1 : evalBlock mode mid rf1 <;> cases hm2 : evalBlock mode mid rf2
      · rw [hm1, hm2] at hmid
        rename_i rf1' rf2'
        have hx_eq : rf2' x = rf x := by
          rw [evalBlock_preserves_undef mode mid rf2 rf2' x hm2 hmid_nd_x]
          exact RegFile.set_ne rf dstR x r hdr_x.symm
        have hy_eq : rf2' y = rf y := by
          rw [evalBlock_preserves_undef mode mid rf2 rf2' y hm2 hmid_nd_y]
          exact RegFile.set_ne rf dstR y r hdr_y.symm
        simp only [sdiv64, hx_eq, hy_eq, hy, hov, ↓reduceIte]
        congr 1
        funext k
        by_cases hkq : k = dstQ
        · subst hkq
          rw [RegFile.set_eq, hmid.2.1]
          dsimp only [rf1]
          rw [RegFile.set_ne _ dstR k r hdq_r, RegFile.set_eq]
        · rw [RegFile.set_ne rf2' dstQ k q hkq]
          exact hmid.1 k hkq
      · rw [hm1, hm2] at hmid; exact False.elim hmid
      · rw [hm1, hm2] at hmid; exact False.elim hmid
      · rw [hm1, hm2] at hmid; subst hmid; rfl

/-! ### 6.2 Pass 1B: Automated Block Pass for Remainder-from-Quotient (`subMul` / `msub`) -/

/-- Available-division entry: register `qReg` currently holds `lhs / rhs` (signed or unsigned)
    and the division already succeeded without trapping! -/
structure DivFact where
  isSigned : Bool
  lhs      : VReg
  rhs      : VReg
  qReg     : VReg
  deriving DecidableEq, Repr

/-- Soundness invariant for a `DivFact` list in register file `rf`. -/
def DivFact.models (mode : DivMode) (f : DivFact) (rf : RegFile) : Prop :=
  if f.isSigned then
    sdiv64 mode (rf f.lhs) (rf f.rhs) = .ok (rf f.qReg)
  else
    udiv64 (rf f.lhs) (rf f.rhs) = .ok (rf f.qReg)

/-- Kill any `DivFact` whose `lhs`, `rhs`, or `qReg` is overwritten by `defs`. -/
def killDivFacts (defs : List VReg) (facts : List DivFact) : List DivFact :=
  facts.filter (fun f => !(f.lhs ∈ defs) && !(f.rhs ∈ defs) && !(f.qReg ∈ defs))

/-- Update available `DivFact`s after executing `ins`. -/
def updateDivFacts (ins : IrInstr) (facts : List DivFact) : List DivFact :=
  let kept := killDivFacts ins.defs facts
  match ins with
  | .sdiv q a b =>
      if q != a && q != b then { isSigned := true, lhs := a, rhs := b, qReg := q } :: kept
      else kept
  | .udiv q a b =>
      if q != a && q != b then { isSigned := false, lhs := a, rhs := b, qReg := q } :: kept
      else kept
  | .sdivmod q r a b =>
      if q != a && q != b && q != r && r != a && r != b then
        { isSigned := true, lhs := a, rhs := b, qReg := q } :: kept
      else kept
  | .udivmod q r a b =>
      if q != a && q != b && q != r && r != a && r != b then
        { isSigned := false, lhs := a, rhs := b, qReg := q } :: kept
      else kept
  | _ => kept

/-- Lookup a matching quotient register for `(isSigned, lhs, rhs)`. -/
def findDivQuot (facts : List DivFact) (isSigned : Bool) (lhs rhs : VReg) : Option VReg :=
  match facts.find? (fun f => f.isSigned == isSigned && f.lhs == lhs && f.rhs == rhs) with
  | some f => some f.qReg
  | none   => none

/-- Rewrite a single `srem`/`urem` into fused `subMul dst lhs q rhs` when a matching
    dominating quotient `q` is already live and un-clobbered. -/
def rewriteDivModInstr (facts : List DivFact) (ins : IrInstr) : IrInstr :=
  match ins with
  | .srem d a b =>
      match findDivQuot facts true a b with
      | some q => .subMul d a q b
      | none   => ins
  | .urem d a b =>
      match findDivQuot facts false a b with
      | some q => .subMul d a q b
      | none   => ins
  | _ => ins

/-- Linear-pass block rewrite replacing redundant `srem`/`urem` with `subMul` (`x - q * y`). -/
def rewriteDivModBlock (facts : List DivFact) : List IrInstr → List IrInstr
  | [] => []
  | ins :: rest =>
      let ins' := rewriteDivModInstr facts ins
      ins' :: rewriteDivModBlock (updateDivFacts ins facts) rest

theorem killDivFacts_models (mode : DivMode) (ins : IrInstr) (facts : List DivFact)
    (rf rf' : RegFile)
    (hfacts : ∀ f ∈ facts, f.models mode rf)
    (heval : evalInstr mode ins rf = .ok rf') :
    ∀ f ∈ killDivFacts ins.defs facts, f.models mode rf' := by
  intro f hf
  simp only [killDivFacts, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at hf
  rcases hf with ⟨hmem, ⟨hnl, hnr⟩, hnq⟩
  have h1 := evalInstr_preserves_undef mode ins rf rf' f.lhs heval hnl
  have h2 := evalInstr_preserves_undef mode ins rf rf' f.rhs heval hnr
  have h3 := evalInstr_preserves_undef mode ins rf rf' f.qReg heval hnq
  have hm := hfacts f hmem
  unfold DivFact.models at hm ⊢
  rw [h1, h2, h3]
  exact hm

theorem updateDivFacts_models (mode : DivMode) (ins : IrInstr) (facts : List DivFact)
    (rf rf' : RegFile)
    (hfacts : ∀ f ∈ facts, f.models mode rf)
    (heval : evalInstr mode ins rf = .ok rf') :
    ∀ f ∈ updateDivFacts ins facts, f.models mode rf' := by
  have hkept := killDivFacts_models mode ins facts rf rf' hfacts heval
  cases ins with
  | sdiv q a b =>
    unfold updateDivFacts
    by_cases hne : (q != a && q != b) = true
    · simp only [hne, ↓reduceIte, List.mem_cons]
      intro f hf
      rcases hf with rfl | hmem
      · simp only [Bool.and_eq_true, bne_iff_ne] at hne
        simp only [evalInstr] at heval
        cases hs : sdiv64 mode (rf a) (rf b) with
        | trap t => simp [hs, DivOutcome.map] at heval
        | ok v =>
          simp [hs, DivOutcome.map] at heval; subst heval
          simp only [DivFact.models, ↓reduceIte,
            RegFile.set_ne rf q a v hne.1.symm,
            RegFile.set_ne rf q b v hne.2.symm,
            RegFile.set_eq rf q v, hs]
      · exact hkept f hmem
    · simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact hkept
  | udiv q a b =>
    unfold updateDivFacts
    by_cases hne : (q != a && q != b) = true
    · simp only [hne, ↓reduceIte, List.mem_cons]
      intro f hf
      rcases hf with rfl | hmem
      · simp only [Bool.and_eq_true, bne_iff_ne] at hne
        simp only [evalInstr] at heval
        cases hu : udiv64 (rf a) (rf b) with
        | trap t => simp [hu, DivOutcome.map] at heval
        | ok v =>
          simp [hu, DivOutcome.map] at heval; subst heval
          simp only [DivFact.models, Bool.false_eq_true, ↓reduceIte,
            RegFile.set_ne rf q a v hne.1.symm,
            RegFile.set_ne rf q b v hne.2.symm,
            RegFile.set_eq rf q v, hu]
      · exact hkept f hmem
    · simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact hkept
  | sdivmod q r a b =>
    unfold updateDivFacts
    by_cases hne : (q != a && q != b && q != r && r != a && r != b) = true
    · simp only [hne, ↓reduceIte, List.mem_cons]
      intro f hf
      rcases hf with rfl | hmem
      · simp only [Bool.and_eq_true, bne_iff_ne] at hne
        rcases hne with ⟨⟨⟨⟨hqa, hqb⟩, hqr⟩, hra⟩, hrb⟩
        simp only [evalInstr] at heval
        cases hs : sdivmod64 mode (rf a) (rf b) with
        | trap t => simp [hs, DivOutcome.map] at heval
        | ok qr =>
          simp [hs, DivOutcome.map] at heval; subst heval
          have hfst : sdiv64 mode (rf a) (rf b) = .ok qr.1 := by
            rw [← sdivmod64_fst_eq_sdiv64, hs]; rfl
          simp only [DivFact.models, ↓reduceIte,
            RegFile.set_ne _ r a qr.2 hra.symm, RegFile.set_ne rf q a qr.1 hqa.symm,
            RegFile.set_ne _ r b qr.2 hrb.symm, RegFile.set_ne rf q b qr.1 hqb.symm,
            RegFile.set_ne _ r q qr.2 hqr, RegFile.set_eq rf q qr.1, hfst]
      · exact hkept f hmem
    · simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact hkept
  | udivmod q r a b =>
    unfold updateDivFacts
    by_cases hne : (q != a && q != b && q != r && r != a && r != b) = true
    · simp only [hne, ↓reduceIte, List.mem_cons]
      intro f hf
      rcases hf with rfl | hmem
      · simp only [Bool.and_eq_true, bne_iff_ne] at hne
        rcases hne with ⟨⟨⟨⟨hqa, hqb⟩, hqr⟩, hra⟩, hrb⟩
        simp only [evalInstr] at heval
        cases hu : udivmod64 (rf a) (rf b) with
        | trap t => simp [hu, DivOutcome.map] at heval
        | ok qr =>
          simp [hu, DivOutcome.map] at heval; subst heval
          have hfst : udiv64 (rf a) (rf b) = .ok qr.1 := by
            rw [← udivmod64_fst_eq_udiv64, hu]; rfl
          simp only [DivFact.models, Bool.false_eq_true, ↓reduceIte,
            RegFile.set_ne _ r a qr.2 hra.symm, RegFile.set_ne rf q a qr.1 hqa.symm,
            RegFile.set_ne _ r b qr.2 hrb.symm, RegFile.set_ne rf q b qr.1 hqb.symm,
            RegFile.set_ne _ r q qr.2 hqr, RegFile.set_eq rf q qr.1, hfst]
      · exact hkept f hmem
    · simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact hkept
  | const _ _ | copy _ _ | add _ _ _ | sub _ _ _ | mul _ _ _ | subMul _ _ _ _
  | and _ _ _ | or _ _ _ | xor _ _ _ | not _ _ | andn _ _ _
  | shlConst _ _ _ | lshrConst _ _ _ | srem _ _ _ | urem _ _ _ =>
    exact hkept


/-- Soundness of single-instruction `rewriteDivModInstr`. -/
theorem rewriteDivModInstr_sound (mode : DivMode) (facts : List DivFact)
    (ins : IrInstr) (rf : RegFile)
    (hfacts : ∀ f ∈ facts, f.models mode rf) :
    evalInstr mode (rewriteDivModInstr facts ins) rf = evalInstr mode ins rf := by
  cases ins with
  | srem d a b =>
    simp only [rewriteDivModInstr]
    cases hfind : findDivQuot facts true a b with
    | none => rfl
    | some q =>
      unfold findDivQuot at hfind
      cases hmem : facts.find? (fun f => f.isSigned == true && f.lhs == a && f.rhs == b) with
      | none => rw [hmem] at hfind; cases hfind
      | some f =>
        rw [hmem] at hfind
        simp only [Option.some.injEq] at hfind
        subst hfind
        have hin := List.mem_of_find?_eq_some hmem
        have hpred := List.find?_some hmem
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        rcases hpred with ⟨⟨his, hlhs⟩, hrhs⟩
        have hm := hfacts f hin
        unfold DivFact.models at hm
        rw [his, hlhs, hrhs] at hm
        simp only [↓reduceIte] at hm
        have hrem : srem64 mode (rf a) (rf b) = .ok (rf a - rf f.qReg * rf b) := by
          rw [← srem64_via_sdiv64_mul_sub, hm]; rfl
        simp [evalInstr, hrem, DivOutcome.map]
  | urem d a b =>
    simp only [rewriteDivModInstr]
    cases hfind : findDivQuot facts false a b with
    | none => rfl
    | some q =>
      unfold findDivQuot at hfind
      cases hmem : facts.find? (fun f => f.isSigned == false && f.lhs == a && f.rhs == b) with
      | none => rw [hmem] at hfind; cases hfind
      | some f =>
        rw [hmem] at hfind
        simp only [Option.some.injEq] at hfind
        subst hfind
        have hin := List.mem_of_find?_eq_some hmem
        have hpred := List.find?_some hmem
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        rcases hpred with ⟨⟨his, hlhs⟩, hrhs⟩
        have hm := hfacts f hin
        unfold DivFact.models at hm
        rw [his, hlhs, hrhs] at hm
        simp only [Bool.false_eq_true, ↓reduceIte] at hm
        have hrem : urem64 (rf a) (rf b) = .ok (rf a - rf f.qReg * rf b) := by
          rw [← urem64_via_udiv64_mul_sub, hm]; rfl
        simp [evalInstr, hrem, DivOutcome.map]
  | const _ _ | copy _ _ | add _ _ _ | sub _ _ _ | mul _ _ _ | subMul _ _ _ _
  | and _ _ _ | or _ _ _ | xor _ _ _ | not _ _ | andn _ _ _
  | shlConst _ _ _ | lshrConst _ _ _ | sdiv _ _ _ | udiv _ _ _
  | sdivmod _ _ _ _ | udivmod _ _ _ _ =>
    rfl

/-- **Pass 1B Block Soundness Theorem**:
    `rewriteDivModBlock` preserves exact trap-and-value semantics for arbitrary blocks. -/
theorem rewriteDivModBlock_sound (mode : DivMode) (facts : List DivFact)
    (blk : List IrInstr) (rf : RegFile)
    (hfacts : ∀ f ∈ facts, f.models mode rf) :
    evalBlock mode (rewriteDivModBlock facts blk) rf = evalBlock mode blk rf := by
  induction blk generalizing facts rf with
  | nil => rfl
  | cons ins rest ih =>
    simp only [rewriteDivModBlock, evalBlock]
    rw [rewriteDivModInstr_sound mode facts ins rf hfacts]
    cases heval : evalInstr mode ins rf with
    | trap t => rfl
    | ok rf' =>
      exact ih (updateDivFacts ins facts) rf'
        (updateDivFacts_models mode ins facts rf rf' hfacts heval)

/-! ### 6.3 Pass 2: `KnownBits`-Driven Disjoint-Bit `or` → `add` Rewrite -/

/-- Abstract `KnownBits` environment mapping every SSA vreg to its sound `KnownBits`. -/
abbrev KbEnv := VReg → KnownBits

/-- Functional `KbEnv` update. -/
def KbEnv.set (env : KbEnv) (r : VReg) (kb : KnownBits) : KbEnv :=
  fun k => if k = r then kb else env k

/-- Initial sound environment: all registers start at `KnownBits.top`. -/
def KbEnv.init : KbEnv := fun _ => KnownBits.top

/-- Soundness invariant: `env` soundly abstracts every register in `rf`. -/
def KbEnv.models (env : KbEnv) (rf : RegFile) : Prop :=
  ∀ r : VReg, (env r).models (rf r)

theorem KbEnv.init_models (rf : RegFile) : KbEnv.init.models rf :=
  fun r => KnownBits.top_models (rf r)

/-- Abstract `KnownBits` transfer function for a single late-IR instruction. -/
def transferKb (ins : IrInstr) (env : KbEnv) : KbEnv :=
  match ins with
  | .const d imm       => env.set d (KnownBits.const imm)
  | .copy d s          => env.set d (env s)
  | .and d a b         => env.set d ((env a).and (env b))
  | .or d a b          => env.set d ((env a).or (env b))
  | .xor d a b         => env.set d ((env a).xor (env b))
  | .not d s           => env.set d (env s).not
  | .andn d a b        => env.set d (KnownBits.andn (env a) (env b))
  | .shlConst d s k    => env.set d ((env s).shlConst k)
  | .lshrConst d s k   => env.set d ((env s).lshrConst k)
  | .add d _ _         => env.set d KnownBits.top
  | .sub d _ _         => env.set d KnownBits.top
  | .mul d _ _         => env.set d KnownBits.top
  | .subMul d _ _ _    => env.set d KnownBits.top
  | .sdiv d _ _        => env.set d KnownBits.top
  | .srem d _ _        => env.set d KnownBits.top
  | .udiv d _ _        => env.set d KnownBits.top
  | .urem d _ _        => env.set d KnownBits.top
  | .sdivmod dq dr _ _ => (env.set dq KnownBits.top).set dr KnownBits.top
  | .udivmod dq dr _ _ => (env.set dq KnownBits.top).set dr KnownBits.top

private theorem kbEnv_set_models {env : KbEnv} {rf : RegFile} {d : VReg} {kb : KnownBits}
    {v : Word} (henv : env.models rf) (hkb : kb.models v) :
    (env.set d kb).models (rf.set d v) := by
  intro r
  by_cases h : r = d
  · subst h; simp [KbEnv.set, RegFile.set, hkb]
  · simp [KbEnv.set, RegFile.set, h, henv r]

theorem transferKb_sound (mode : DivMode) (ins : IrInstr) (env : KbEnv)
    (rf rf' : RegFile)
    (henv : env.models rf)
    (heval : evalInstr mode ins rf = .ok rf') :
    (transferKb ins env).models rf' := by
  cases ins with
  | const d imm =>
    simp [evalInstr] at heval; subst heval
    exact kbEnv_set_models henv (KnownBits.const_models imm)
  | copy d s =>
    simp [evalInstr] at heval; subst heval
    exact kbEnv_set_models henv (henv s)
  | and d a b =>
    simp [evalInstr] at heval; subst heval
    exact kbEnv_set_models henv (KnownBits.and_models (henv a) (henv b))
  | or d a b =>
    simp [evalInstr] at heval; subst heval
    exact kbEnv_set_models henv (KnownBits.or_models (henv a) (henv b))
  | xor d a b =>
    simp [evalInstr] at heval; subst heval
    exact kbEnv_set_models henv (KnownBits.xor_models (henv a) (henv b))
  | not d s =>
    simp [evalInstr] at heval; subst heval
    exact kbEnv_set_models henv (KnownBits.not_models (henv s))
  | andn d a b =>
    simp [evalInstr] at heval; subst heval
    exact kbEnv_set_models henv (KnownBits.andn_models (henv a) (henv b))
  | shlConst d s k =>
    simp [evalInstr] at heval; subst heval
    exact kbEnv_set_models henv (KnownBits.shlConst_models k (henv s))
  | lshrConst d s k =>
    simp [evalInstr] at heval; subst heval
    exact kbEnv_set_models henv (KnownBits.lshrConst_models k (henv s))
  | add d a b =>
    simp [evalInstr] at heval; subst heval
    exact kbEnv_set_models henv (KnownBits.top_models _)
  | sub d a b =>
    simp [evalInstr] at heval; subst heval
    exact kbEnv_set_models henv (KnownBits.top_models _)
  | mul d a b =>
    simp [evalInstr] at heval; subst heval
    exact kbEnv_set_models henv (KnownBits.top_models _)
  | subMul d c a b =>
    simp [evalInstr] at heval; subst heval
    exact kbEnv_set_models henv (KnownBits.top_models _)
  | sdiv d a b =>
    simp only [evalInstr] at heval
    cases h : sdiv64 mode (rf a) (rf b) with
    | trap t => simp [h, DivOutcome.map] at heval
    | ok v =>
      simp [h, DivOutcome.map] at heval; subst heval
      exact kbEnv_set_models henv (KnownBits.top_models v)
  | srem d a b =>
    simp only [evalInstr] at heval
    cases h : srem64 mode (rf a) (rf b) with
    | trap t => simp [h, DivOutcome.map] at heval
    | ok v =>
      simp [h, DivOutcome.map] at heval; subst heval
      exact kbEnv_set_models henv (KnownBits.top_models v)
  | udiv d a b =>
    simp only [evalInstr] at heval
    cases h : udiv64 (rf a) (rf b) with
    | trap t => simp [h, DivOutcome.map] at heval
    | ok v =>
      simp [h, DivOutcome.map] at heval; subst heval
      exact kbEnv_set_models henv (KnownBits.top_models v)
  | urem d a b =>
    simp only [evalInstr] at heval
    cases h : urem64 (rf a) (rf b) with
    | trap t => simp [h, DivOutcome.map] at heval
    | ok v =>
      simp [h, DivOutcome.map] at heval; subst heval
      exact kbEnv_set_models henv (KnownBits.top_models v)
  | sdivmod dq dr a b =>
    simp only [evalInstr] at heval
    cases h : sdivmod64 mode (rf a) (rf b) with
    | trap t => simp [h, DivOutcome.map] at heval
    | ok qr =>
      simp [h, DivOutcome.map] at heval; subst heval
      exact kbEnv_set_models (kbEnv_set_models henv (KnownBits.top_models qr.1))
        (KnownBits.top_models qr.2)
  | udivmod dq dr a b =>
    simp only [evalInstr] at heval
    cases h : udivmod64 (rf a) (rf b) with
    | trap t => simp [h, DivOutcome.map] at heval
    | ok qr =>
      simp [h, DivOutcome.map] at heval; subst heval
      exact kbEnv_set_models (kbEnv_set_models henv (KnownBits.top_models qr.1))
        (KnownBits.top_models qr.2)

/-- Rewrite `or dst a b` → `add dst a b` whenever `(env a).disjoint (env b) = true`. -/
def rewriteDisjointOrInstr (env : KbEnv) (ins : IrInstr) : IrInstr :=
  match ins with
  | .or d a b =>
      if (env a).disjoint (env b) then .add d a b else ins
  | _ => ins

/-- Linear-pass block rewrite lowering statically disjoint `or` to `add` (for `LEA` fusion). -/
def rewriteDisjointOrBlock (env : KbEnv) : List IrInstr → List IrInstr
  | [] => []
  | ins :: rest =>
      rewriteDisjointOrInstr env ins :: rewriteDisjointOrBlock (transferKb ins env) rest

theorem rewriteDisjointOrInstr_sound (mode : DivMode) (env : KbEnv)
    (ins : IrInstr) (rf : RegFile) (henv : env.models rf) :
    evalInstr mode (rewriteDisjointOrInstr env ins) rf = evalInstr mode ins rf := by
  cases ins with
  | or d a b =>
    unfold rewriteDisjointOrInstr
    by_cases hdisj : (env a).disjoint (env b) = true
    · simp only [hdisj, ↓reduceIte, evalInstr]
      have h := KnownBits.disjoint_sound (henv a) (henv b) hdisj
      rw [h.2.1]
    · simp [hdisj]
  | const _ _ | copy _ _ | add _ _ _ | sub _ _ _ | mul _ _ _ | subMul _ _ _ _
  | and _ _ _ | xor _ _ _ | not _ _ | andn _ _ _
  | shlConst _ _ _ | lshrConst _ _ _ | sdiv _ _ _ | srem _ _ _
  | udiv _ _ _ | urem _ _ _ | sdivmod _ _ _ _ | udivmod _ _ _ _ =>
    rfl

/-- **Pass 2 Block Soundness Theorem**:
    `rewriteDisjointOrBlock` preserves bit-exact 64-bit semantics and traps. -/
theorem rewriteDisjointOrBlock_sound (mode : DivMode) (env : KbEnv)
    (blk : List IrInstr) (rf : RegFile) (henv : env.models rf) :
    evalBlock mode (rewriteDisjointOrBlock env blk) rf = evalBlock mode blk rf := by
  induction blk generalizing env rf with
  | nil => rfl
  | cons ins rest ih =>
    simp only [rewriteDisjointOrBlock, evalBlock]
    rw [rewriteDisjointOrInstr_sound mode env ins rf henv]
    cases heval : evalInstr mode ins rf with
    | trap t => rfl
    | ok rf' =>
      exact ih (transferKb ins env) rf' (transferKb_sound mode ins env rf rf' henv heval)

/-! ### 6.4 Pass 3: SSA-Verified `ANDN` Rewrite (`(x & y) ^ x`, `(x | y) ^ y`, `x - (x & y)`) -/

/-- Tracked live bitwise definition for `ANDN` pattern matching. -/
inductive LiveBitDef where
  | andDef (a b : VReg)
  | orDef  (a b : VReg)
  deriving DecidableEq, Repr

/-- Map from virtual register to its currently valid (un-clobbered) bitwise definition. -/
abbrev DefMap := VReg → Option LiveBitDef

/-- Empty definition map. -/
def DefMap.empty : DefMap := fun _ => none

/-- Soundness invariant: every live `DefMap` entry accurately reflects `rf`. -/
def DefMap.models (dm : DefMap) (rf : RegFile) : Prop :=
  ∀ u : VReg,
    match dm u with
    | none => True
    | some (.andDef a b) => rf u = rf a &&& rf b
    | some (.orDef a b)  => rf u = rf a ||| rf b

theorem DefMap.empty_models (rf : RegFile) : DefMap.empty.models rf :=
  fun _ => trivial

/-- Kill every `DefMap` entry whose LHS `u` or operands `a, b` are overwritten by `defs`. -/
def killDefMap (defs : List VReg) (dm : DefMap) : DefMap :=
  fun u =>
    if u ∈ defs then none
    else
      match dm u with
      | none => none
      | some (.andDef a b) => if a ∈ defs || b ∈ defs then none else some (.andDef a b)
      | some (.orDef a b)  => if a ∈ defs || b ∈ defs then none else some (.orDef a b)

/-- Update `DefMap` after executing `ins` (invalidating clobbered definitions and recording
    fresh non-self-clobbering `and`/`or` definitions). -/
def updateDefMap (ins : IrInstr) (dm : DefMap) : DefMap :=
  let base := killDefMap ins.defs dm
  match ins with
  | .and d a b =>
      if d != a && d != b then
        fun u => if u = d then some (.andDef a b) else base u
      else base
  | .or d a b =>
      if d != a && d != b then
        fun u => if u = d then some (.orDef a b) else base u
      else base
  | _ => base

theorem killDefMap_models (mode : DivMode) (ins : IrInstr) (dm : DefMap)
    (rf rf' : RegFile)
    (hdm : dm.models rf)
    (heval : evalInstr mode ins rf = .ok rf') :
    (killDefMap ins.defs dm).models rf' := by
  intro u
  unfold killDefMap
  by_cases hu : u ∈ ins.defs
  · simp [hu]
  · simp only [hu, ↓reduceIte]
    have hmu := hdm u
    cases hdu : dm u with
    | none => trivial
    | some d =>
      rw [hdu] at hmu
      cases d with
      | andDef a b =>
        by_cases hab : (a ∈ ins.defs || b ∈ ins.defs) = true
        · simp [hab]
        · simp only [hab, Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hab
          rw [evalInstr_preserves_undef mode ins rf rf' u heval hu,
              evalInstr_preserves_undef mode ins rf rf' a heval hab.1,
              evalInstr_preserves_undef mode ins rf rf' b heval hab.2]
          exact hmu
      | orDef a b =>
        by_cases hab : (a ∈ ins.defs || b ∈ ins.defs) = true
        · simp [hab]
        · simp only [hab, Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hab
          rw [evalInstr_preserves_undef mode ins rf rf' u heval hu,
              evalInstr_preserves_undef mode ins rf rf' a heval hab.1,
              evalInstr_preserves_undef mode ins rf rf' b heval hab.2]
          exact hmu

theorem updateDefMap_models (mode : DivMode) (ins : IrInstr) (dm : DefMap)
    (rf rf' : RegFile)
    (hdm : dm.models rf)
    (heval : evalInstr mode ins rf = .ok rf') :
    (updateDefMap ins dm).models rf' := by
  have hbase := killDefMap_models mode ins dm rf rf' hdm heval
  cases ins with
  | and d a b =>
    unfold updateDefMap
    by_cases hne : (d != a && d != b) = true
    · simp only [hne, ↓reduceIte]
      intro u
      by_cases hud : u = d
      · subst hud
        simp only [↓reduceIte]
        simp only [Bool.and_eq_true, bne_iff_ne] at hne
        simp [evalInstr] at heval; subst heval
        rw [RegFile.set_eq, RegFile.set_ne rf u a _ hne.1.symm, RegFile.set_ne rf u b _ hne.2.symm]
      · simp only [hud, ↓reduceIte]
        exact hbase u
    · simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact hbase
  | or d a b =>
    unfold updateDefMap
    by_cases hne : (d != a && d != b) = true
    · simp only [hne, ↓reduceIte]
      intro u
      by_cases hud : u = d
      · subst hud
        simp only [↓reduceIte]
        simp only [Bool.and_eq_true, bne_iff_ne] at hne
        simp [evalInstr] at heval; subst heval
        rw [RegFile.set_eq, RegFile.set_ne rf u a _ hne.1.symm, RegFile.set_ne rf u b _ hne.2.symm]
      · simp only [hud, ↓reduceIte]
        exact hbase u
    · simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact hbase
  | const _ _ | copy _ _ | add _ _ _ | sub _ _ _ | mul _ _ _ | subMul _ _ _ _
  | xor _ _ _ | not _ _ | andn _ _ _ | shlConst _ _ _ | lshrConst _ _ _
  | sdiv _ _ _ | srem _ _ _ | udiv _ _ _ | urem _ _ _
  | sdivmod _ _ _ _ | udivmod _ _ _ _ =>
    exact hbase

/-- Rewrite `(x & y) ^ x`, `(x & y) ^ y`, `x ^ (x & y)`, `y ^ (x & y)`,
    `(x | y) ^ y`, `(x | y) ^ x`, and `x - (x & y)` into BMI1 `andn`,
    failing closed when `hasBmi1 = false`. -/
def rewriteAndnInstr (hasBmi1 : Bool) (dm : DefMap) (ins : IrInstr) : IrInstr :=
  if !hasBmi1 then ins
  else
    match ins with
    | .xor d u v =>
        match dm u with
        | some (.andDef a b) =>
            if v = a then .andn d b a
            else if v = b then .andn d a b
            else ins
        | some (.orDef a b) =>
            if v = b then .andn d b a
            else if v = a then .andn d a b
            else ins
        | none =>
            match dm v with
            | some (.andDef a b) =>
                if u = a then .andn d b a
                else if u = b then .andn d a b
                else ins
            | some (.orDef a b) =>
                if u = b then .andn d b a
                else if u = a then .andn d a b
                else ins
            | none => ins
    | .sub d x u =>
        match dm u with
        | some (.andDef a b) =>
            if x = a then .andn d b a
            else if x = b then .andn d a b
            else ins
        | _ => ins
    | _ => ins

/-- Linear-pass block rewrite folding `ANDN` patterns with live-definition tracking. -/
def rewriteAndnBlock (hasBmi1 : Bool) (dm : DefMap) : List IrInstr → List IrInstr
  | [] => []
  | ins :: rest =>
      rewriteAndnInstr hasBmi1 dm ins :: rewriteAndnBlock hasBmi1 (updateDefMap ins dm) rest

theorem rewriteAndnInstr_sound (mode : DivMode) (hasBmi1 : Bool) (dm : DefMap)
    (ins : IrInstr) (rf : RegFile) (hdm : dm.models rf) :
    evalInstr mode (rewriteAndnInstr hasBmi1 dm ins) rf = evalInstr mode ins rf := by
  cases hasBmi1 with
  | false => simp [rewriteAndnInstr]
  | true =>
    cases ins with
    | xor d u v =>
      simp only [rewriteAndnInstr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hmu := hdm u
      cases hdu : dm u with
      | some defu =>
        rw [hdu] at hmu
        cases defu with
        | andDef a b =>
          by_cases hva : v = a
          · subst hva
            simp only [↓reduceIte, evalInstr, hmu, and_xor_left_eq_bmi_andn]
          · by_cases hvb : v = b
            · subst hvb
              simp only [hva, ↓reduceIte, evalInstr, hmu]
              rw [and_xor_right_eq_andn, andn64, BitVec.and_comm]
            · simp [hva, hvb]
        | orDef a b =>
          by_cases hvb : v = b
          · subst hvb
            simp only [↓reduceIte, evalInstr, hmu, or_xor_right_eq_bmi_andn]
          · by_cases hva : v = a
            · subst hva
              simp only [hvb, ↓reduceIte, evalInstr, hmu]
              rw [or_xor_left_eq_andn, andn64, BitVec.and_comm]
            · simp [hvb, hva]
      | none =>
        have hmv := hdm v
        cases hdv : dm v with
        | none => rfl
        | some defv =>
          rw [hdv] at hmv
          cases defv with
          | andDef a b =>
            by_cases hua : u = a
            · subst hua
              simp only [↓reduceIte, evalInstr, hmv]
              rw [xor_and_left_eq_andn, andn64, BitVec.and_comm]
            · by_cases hub : u = b
              · subst hub
                simp only [hua, ↓reduceIte, evalInstr, hmv]
                rw [xor_and_right_eq_andn, andn64, BitVec.and_comm]
              · simp [hua, hub]
          | orDef a b =>
            by_cases hub : u = b
            · subst hub
              simp only [↓reduceIte, evalInstr, hmv]
              rw [BitVec.xor_comm, or_xor_right_eq_bmi_andn]
            · by_cases hua : u = a
              · subst hua
                simp only [hub, ↓reduceIte, evalInstr, hmv]
                rw [BitVec.xor_comm, or_xor_left_eq_andn, andn64, BitVec.and_comm]
              · simp [hub, hua]
    | sub d x u =>
      simp only [rewriteAndnInstr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hmu := hdm u
      cases hdu : dm u with
      | none => rfl
      | some defu =>
        rw [hdu] at hmu
        cases defu with
        | andDef a b =>
          by_cases hxa : x = a
          · subst hxa
            simp only [↓reduceIte, evalInstr, hmu, sub_and_eq_bmi_andn]
          · by_cases hxb : x = b
            · subst hxb
              simp only [hxa, ↓reduceIte, evalInstr, hmu]
              rw [BitVec.and_comm (rf a) (rf x), sub_and_eq_bmi_andn]
            · simp [hxa, hxb]
        | orDef _ _ => rfl
    | const _ _ | copy _ _ | add _ _ _ | mul _ _ _ | subMul _ _ _ _
    | and _ _ _ | or _ _ _ | not _ _ | andn _ _ _
    | shlConst _ _ _ | lshrConst _ _ _ | sdiv _ _ _ | srem _ _ _
    | udiv _ _ _ | urem _ _ _ | sdivmod _ _ _ _ | udivmod _ _ _ _ =>
      rfl

/-- **Pass 3 Block Soundness Theorem**:
    `rewriteAndnBlock` preserves bit-exact 64-bit semantics and traps. -/
theorem rewriteAndnBlock_sound (mode : DivMode) (hasBmi1 : Bool) (dm : DefMap)
    (blk : List IrInstr) (rf : RegFile) (hdm : dm.models rf) :
    evalBlock mode (rewriteAndnBlock hasBmi1 dm blk) rf = evalBlock mode blk rf := by
  induction blk generalizing dm rf with
  | nil => rfl
  | cons ins rest ih =>
    simp only [rewriteAndnBlock, evalBlock]
    rw [rewriteAndnInstr_sound mode hasBmi1 dm ins rf hdm]
    cases heval : evalInstr mode ins rf with
    | trap t => rfl
    | ok rf' =>
      exact ih (updateDefMap ins dm) rf' (updateDefMap_models mode ins dm rf rf' hdm heval)

theorem rewriteAndnBlock_disabled_id (dm : DefMap) (blk : List IrInstr) :
    rewriteAndnBlock false dm blk = blk := by
  induction blk generalizing dm with
  | nil => rfl
  | cons ins rest ih =>
    simp [rewriteAndnBlock, rewriteAndnInstr, ih]

/-! ### 6.5 Master Composed FTLC A2 Late-IR Codegen-Prep Pipeline -/

/-- Configuration for the FTLC A2 late-IR codegen-prep pass. -/
structure FtlcA2Config where
  divMode    : DivMode
  hasBmi1    : Bool
  cryptoSafe : Bool
  deriving DecidableEq, Repr

/-- Master FTLC A2 Late-IR Codegen-Prep Pipeline:
    1. Fail closed verbatim on `@cryptosafe` functions (`cryptoSafe = true`).
    2. Run paired `div`/`mod` sharing (`rewriteDivModBlock`).
    3. Run `KnownBits`-driven disjoint `or` → `add` (`rewriteDisjointOrBlock`).
    4. Run SSA-verified BMI1 `ANDN` folding (`rewriteAndnBlock`). -/
def ftlcA2LateIrPass (cfg : FtlcA2Config) (blk : List IrInstr) : List IrInstr :=
  if cfg.cryptoSafe then
    blk
  else
    let b1 := rewriteDivModBlock [] blk
    let b2 := rewriteDisjointOrBlock KbEnv.init b1
    rewriteAndnBlock cfg.hasBmi1 DefMap.empty b2

/-- **Master `@cryptosafe` Fail-Closed Barrier Theorem**:
    On `@cryptosafe` functions, `ftlcA2LateIrPass` leaves the IR untouched verbatim. -/
theorem ftlcA2LateIrPass_cryptosafe_identity (cfg : FtlcA2Config) (blk : List IrInstr)
    (hcs : cfg.cryptoSafe = true) :
    ftlcA2LateIrPass cfg blk = blk := by
  simp [ftlcA2LateIrPass, hcs]

/-- **MASTER END-TO-END FTLC A2 SOUNDNESS THEOREM**:
    For every configuration `cfg`, every late-IR basic block `blk`, and every
    initial 64-bit register file `rf`, executing `ftlcA2LateIrPass cfg blk`
    produces the **exact same `DivOutcome RegFile`** (identical traps and
    bit-identical 64-bit register values) as executing `blk`! -/
theorem ftlcA2LateIrPass_sound (cfg : FtlcA2Config) (blk : List IrInstr) (rf : RegFile) :
    evalBlock cfg.divMode (ftlcA2LateIrPass cfg blk) rf = evalBlock cfg.divMode blk rf := by
  unfold ftlcA2LateIrPass
  cases hcs : cfg.cryptoSafe
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [rewriteAndnBlock_sound cfg.divMode cfg.hasBmi1 DefMap.empty _ rf (DefMap.empty_models rf)]
    rw [rewriteDisjointOrBlock_sound cfg.divMode KbEnv.init _ rf (KbEnv.init_models rf)]
    rw [rewriteDivModBlock_sound cfg.divMode [] blk rf (by intro f hf; cases hf)]
  · simp only [↓reduceIte]

/-! ============================================================================
    Part 7: 12 Concrete Counterexample Refutation Theorems (`¬ ...`)
    ============================================================================ -/

/-- Counterexample 1 (Non-Disjoint `or` ≠ `add` — Unit Overlap):
    Without `(x & y) == 0`, `x | y ≠ x + y` (`1 | 1 = 1 ≠ 2 = 1 + 1`). -/
theorem ce01_nondisjoint_or_ne_add_unit :
    ¬ (∀ x y : Word, x ||| y = x + y) := by
  intro h
  have h1 := h 1#64 1#64
  have hne : (1#64 ||| 1#64) ≠ (1#64 + 1#64) := by decide
  exact hne h1

/-- Counterexample 2 (Non-Disjoint `INT64_MIN` Overflow):
    `INT64_MIN | INT64_MIN = INT64_MIN ≠ 0 = INT64_MIN + INT64_MIN`. -/
theorem ce02_int64_min_or_ne_add :
    INT64_MIN ||| INT64_MIN ≠ INT64_MIN + INT64_MIN ∧
    INT64_MIN &&& INT64_MIN ≠ ZERO := by
  decide

/-- Counterexample 3 (`INT64_MIN / -1` Signed Overflow vs Unsigned):
    Confusing signed `sdiv64 .trapOnMinNegOne` with `udiv64` at `(INT64_MIN, -1)`
    loses the `#DE` signed overflow trap (`trap signedOverflow` vs `ok 0`). -/
theorem ce03_int64_min_neg_one_signed_vs_unsigned :
    sdiv64 .trapOnMinNegOne INT64_MIN NEG_ONE = .trap .signedOverflow ∧
    udiv64 INT64_MIN NEG_ONE = .ok ZERO ∧
    sdiv64 .trapOnMinNegOne INT64_MIN NEG_ONE ≠ udiv64 INT64_MIN NEG_ONE := by
  decide

/-- Counterexample 4 (Masked x86-64 Shift-Pair `k = 0` Disjointness Failure):
    Under x86-64 masked shifts (`k % 64`), `(x <<< 0) | (x >>> ((64 - 0) % 64))`
    has `(64 - 0) % 64 = 0`, so `x & x = x ≠ 0` and `|||` ≠ `+` at `x = 1`! -/
theorem ce04_masked_shift_pair_zero_not_disjoint :
    ¬ (∀ (x : Word) (k : Nat),
        shlMasked64 x k ||| lshrMasked64 x (64 - k) =
        shlMasked64 x k + lshrMasked64 x (64 - k)) := by
  intro h
  have h0 := h 1#64 0
  have hne : shlMasked64 1#64 0 ||| lshrMasked64 1#64 64 ≠
             shlMasked64 1#64 0 + lshrMasked64 1#64 64 := by decide
  exact hne h0

/-- Counterexample 5 (Shift Count `k = 64` Unmasked vs Masked Divergence):
    Unmasked `1#64 <<< 64 = 0#64`, whereas x86-64 masked `shlMasked64 1#64 64 = 1#64`. -/
theorem ce05_shift_count_64_unmasked_vs_masked :
    (1#64 <<< 64) = ZERO ∧
    shlMasked64 1#64 64 = ONE ∧
    (1#64 <<< 64) ≠ shlMasked64 1#64 64 := by
  decide

/-- Counterexample 6 (Signed Power-of-2 Division ≠ Arithmetic Right Shift on Negatives):
    `(-1) /ₜ 2 = 0`, whereas `(-1) >>>ₐ 1 = -1` (missing negative-dividend bias). -/
theorem ce06_signed_div_pow2_ne_ashr_negative :
    NEG_ONE.sdiv 2#64 = ZERO ∧
    NEG_ONE.sshiftRight 1 = NEG_ONE ∧
    NEG_ONE.sdiv 2#64 ≠ NEG_ONE.sshiftRight 1 := by
  decide

/-- Counterexample 7 (Swapped BMI1 `ANDN` Operand Order):
    `andn64 x y = ~x & y ≠ x & ~y = (x & y) ^ x` (witness `x = 1, y = 0`). -/
theorem ce07_bmi_andn_swapped_operands_unsound :
    ¬ (∀ x y : Word, (x &&& y) ^^^ x = andn64 x y) := by
  intro h
  have h1 := h 1#64 0#64
  have hne : (1#64 &&& 0#64) ^^^ 1#64 ≠ andn64 1#64 0#64 := by decide
  exact hne h1

/-- Counterexample 8 (Mismatched Signed/Unsigned `div`/`mod` Pairing):
    Pairing `sdiv` with `urem` (or `udiv` with `srem`) on `x = -3, y = 2` fails:
    `(-3).sdiv 2 = -1`, `(-3).srem 2 = -1`, whereas `(-3).umod 2 = 1`. -/
theorem ce08_signed_unsigned_divmod_mismatch :
    let x : Word := BitVec.ofInt 64 (-3)
    x.srem 2#64 ≠ x.umod 2#64 ∧
    x.sdiv 2#64 ≠ x.udiv 2#64 := by
  decide

/-- Extract the trap reason from a `DivOutcome`, if any (`DecidableEq`-friendly). -/
def DivOutcome.trapOf {α : Type} : DivOutcome α → Option DivTrap
  | .ok _   => none
  | .trap t => some t

/-- Counterexample 9 (Hoisting `sdivmod` Across a Prior Trapping Instruction):
    Hoisting `sdivmod` for `(INT64_MIN, -1)` above a `udiv` by `0` changes the
    observable trap from `.divByZero` to `.signedOverflow`! -/
theorem ce09_hoist_sdivmod_changes_trap_order :
    let rf : RegFile := fun r =>
      if r = 0 then INT64_MIN else if r = 1 then NEG_ONE else ZERO
    let orig := [IrInstr.udiv 3 0 2, IrInstr.sdiv 4 0 1, IrInstr.srem 5 0 1]
    let badHoist := [IrInstr.sdivmod 4 5 0 1, IrInstr.udiv 3 0 2]
    (evalBlock .trapOnMinNegOne orig rf).trapOf = some .divByZero ∧
    (evalBlock .trapOnMinNegOne badHoist rf).trapOf = some .signedOverflow ∧
    (evalBlock .trapOnMinNegOne orig rf).trapOf ≠ (evalBlock .trapOnMinNegOne badHoist rf).trapOf := by
  decide

/-- Counterexample 10 (Stale `DefMap` / Operand Clobber Before `ANDN` Rewrite):
    If `r2 := r0 & r1`, then `r0` is overwritten (`r0 := 0`), then `r3 := r2 ^ r0`:
    rewriting `r3` to `andn r1 r0` produces `0` instead of `r2`!
    Our `killDefMap` catches this clobber and preserves exact semantics. -/
theorem ce10_clobbered_operand_andn_unsound :
    let rf : RegFile := fun r => if r = 0 then 3#64 else if r = 1 then 1#64 else ZERO
    let blk := [IrInstr.and 2 0 1, IrInstr.const 0 ZERO, IrInstr.xor 3 2 0]
    let bad := [IrInstr.and 2 0 1, IrInstr.const 0 ZERO, IrInstr.andn 3 1 0]
    (match evalBlock .trapOnMinNegOne blk rf with | .ok rf' => rf' 3 | .trap _ => NEG_ONE) = 1#64 ∧
    (match evalBlock .trapOnMinNegOne bad rf with | .ok rf' => rf' 3 | .trap _ => NEG_ONE) = ZERO ∧
    rewriteAndnBlock true DefMap.empty blk = blk := by
  decide

/-- Counterexample 11 (Unsound `KnownBits` Join Using `|||` Instead of `&&&`):
    Joining `const 0` (`zeros = -1`) and `const 1` (`zeros = ~1`) with `|||`
    falsely claims bit 0 is known-0, failing to model `1#64`. -/
theorem ce11_unsound_kb_join_or :
    let badJoin : KnownBits :=
      { zeros := (KnownBits.const ZERO).zeros ||| (KnownBits.const ONE).zeros
        ones  := (KnownBits.const ZERO).ones &&& (KnownBits.const ONE).ones }
    ¬ badJoin.models ONE := by
  intro badJoin h
  have hz : ONE &&& ((KnownBits.const ZERO).zeros ||| (KnownBits.const ONE).zeros) = ZERO := h.1
  have hne : ONE &&& ((KnownBits.const ZERO).zeros ||| (KnownBits.const ONE).zeros) ≠ ZERO := by
    decide
  exact hne hz

/-- Counterexample 12 (Divisor `y = 0` Fails Remainder Bound `r < y` and Traps):
    In hardware, `y = 0` always traps `.divByZero`; total `BitVec.umod x 0 = x`
    violates `r.toNat < y.toNat`. -/
theorem ce12_zero_divisor_traps_and_no_rem_bound :
    udiv64 42#64 ZERO = .trap .divByZero ∧
    urem64 42#64 ZERO = .trap .divByZero ∧
    sdiv64 .trapOnMinNegOne 42#64 ZERO = .trap .divByZero ∧
    srem64 .trapOnMinNegOne 42#64 ZERO = .trap .divByZero ∧
    ¬ ((42#64).umod ZERO).toNat < ZERO.toNat := by
  decide

/-! ============================================================================
    Part 8: Kernel-Checked Executable Positive Witnesses & Zero-Trust Audit
    ============================================================================ -/

/-- Witness 1: Paired signed `sdiv` + `srem` block rewritten by `ftlcA2LateIrPass`
    matches original on positive, negative, `INT64_MIN / 2`, `INT64_MIN / -1` trap,
    and `y = 0` trap. -/
theorem witness_01_paired_sdiv_srem_block :
    let cfg : FtlcA2Config := { divMode := .trapOnMinNegOne, hasBmi1 := true, cryptoSafe := false }
    let blk : List IrInstr := [IrInstr.sdiv 2 0 1, IrInstr.srem 3 0 1]
    let opt := ftlcA2LateIrPass cfg blk
    let rfPos : RegFile := fun r => if r = 0 then 100#64 else if r = 1 then 7#64 else ZERO
    let rfNeg : RegFile := fun r =>
      if r = 0 then BitVec.ofInt 64 (-100) else if r = 1 then 7#64 else ZERO
    let rfMinNeg1 : RegFile := fun r =>
      if r = 0 then INT64_MIN else if r = 1 then NEG_ONE else ZERO
    let rfZero : RegFile := fun r => if r = 0 then 100#64 else ZERO
    opt = [IrInstr.sdiv 2 0 1, IrInstr.subMul 3 0 2 1] ∧
    (match evalBlock cfg.divMode opt rfPos with | .ok rf' => (rf' 2, rf' 3) | .trap _ => (ZERO, ZERO)) =
      (14#64, 2#64) ∧
    (match evalBlock cfg.divMode opt rfNeg with | .ok rf' => (rf' 2, rf' 3) | .trap _ => (ZERO, ZERO)) =
      (BitVec.ofInt 64 (-14), BitVec.ofInt 64 (-2)) ∧
    (evalBlock cfg.divMode opt rfMinNeg1).trapOf = some .signedOverflow ∧
    (evalBlock cfg.divMode opt rfZero).trapOf = some .divByZero := by
  decide

/-- Witness 2: Paired unsigned `udiv` + `urem` on large unsigned dividend `> INT64_MAX`
    (`0xFFFFFFFFFFFFFFFF / 10 = (1844674407370955161, 5)`). -/
theorem witness_02_paired_udiv_urem_large :
    let cfg : FtlcA2Config := { divMode := .trapOnMinNegOne, hasBmi1 := true, cryptoSafe := false }
    let blk : List IrInstr := [IrInstr.udiv 2 0 1, IrInstr.urem 3 0 1]
    let opt := ftlcA2LateIrPass cfg blk
    let rfLarge : RegFile := fun r => if r = 0 then NEG_ONE else if r = 1 then 10#64 else ZERO
    opt = [IrInstr.udiv 2 0 1, IrInstr.subMul 3 0 2 1] ∧
    (match evalBlock cfg.divMode opt rfLarge with | .ok rf' => (rf' 2, rf' 3) | .trap _ => (ZERO, ZERO)) =
      (1844674407370955161#64, 5#64) := by
  decide

/-- Witness 3: `KnownBits`-driven disjoint-bit `or` → `add` on shift-and-mask packing
    `(r0 <<< 8) | (r1 & 0xFF)` rewrites `or` into `add` and preserves exact output. -/
theorem witness_03_knownbits_disjoint_or_to_add :
    let cfg : FtlcA2Config := { divMode := .trapOnMinNegOne, hasBmi1 := true, cryptoSafe := false }
    let blk : List IrInstr :=
      [ IrInstr.shlConst 2 0 8
      , IrInstr.const 3 0xFF#64
      , IrInstr.and 4 1 3
      , IrInstr.or 5 2 4 ]
    let opt := ftlcA2LateIrPass cfg blk
    let rf : RegFile := fun r => if r = 0 then 0x1234#64 else if r = 1 then 0xAB56#64 else ZERO
    opt =
      [ IrInstr.shlConst 2 0 8
      , IrInstr.const 3 0xFF#64
      , IrInstr.and 4 1 3
      , IrInstr.add 5 2 4 ] ∧
    (match evalBlock cfg.divMode opt rf with | .ok rf' => rf' 5 | .trap _ => ZERO) = 0x123456#64 := by
  decide

/-- Witness 4: `ANDN` folding of `(r0 & r1) ^ r0`, `(r0 | r1) ^ r1`, and `r0 - (r0 & r1)`
    when `hasBmi1 = true`, and fail-closed preservation when `hasBmi1 = false`. -/
theorem witness_04_andn_folding_and_bmi1_gate :
    let cfgBmi : FtlcA2Config := { divMode := .trapOnMinNegOne, hasBmi1 := true, cryptoSafe := false }
    let cfgNoBmi : FtlcA2Config := { divMode := .trapOnMinNegOne, hasBmi1 := false, cryptoSafe := false }
    let blk : List IrInstr :=
      [ IrInstr.and 2 0 1
      , IrInstr.xor 3 2 0
      , IrInstr.or 4 0 1
      , IrInstr.xor 5 4 1
      , IrInstr.sub 6 0 2 ]
    let optBmi := ftlcA2LateIrPass cfgBmi blk
    let optNoBmi := ftlcA2LateIrPass cfgNoBmi blk
    let rf : RegFile := fun r => if r = 0 then INT64_MIN ||| 0xF0#64 else if r = 1 then 0x3C#64 else ZERO
    optBmi =
      [ IrInstr.and 2 0 1
      , IrInstr.andn 3 1 0
      , IrInstr.or 4 0 1
      , IrInstr.andn 5 1 0
      , IrInstr.andn 6 1 0 ] ∧
    optNoBmi = blk ∧
    (match evalBlock cfgBmi.divMode optBmi rf with
     | .ok rf' => (rf' 3, rf' 5, rf' 6)
     | .trap _ => (ZERO, ZERO, ZERO)) =
      (INT64_MIN ||| 0xC0#64, INT64_MIN ||| 0xC0#64, INT64_MIN ||| 0xC0#64) := by
  decide

/-- Witness 5: Full composed FTLC A2 pipeline firing ALL THREE rewrites simultaneously
    in one basic block, plus `@cryptosafe = true` verbatim preservation. -/
theorem witness_05_full_composed_pipeline_and_cryptosafe :
    let cfg : FtlcA2Config := { divMode := .trapOnMinNegOne, hasBmi1 := true, cryptoSafe := false }
    let cfgCs : FtlcA2Config := { divMode := .trapOnMinNegOne, hasBmi1 := true, cryptoSafe := true }
    let blk : List IrInstr :=
      [ IrInstr.sdiv 2 0 1
      , IrInstr.srem 3 0 1
      , IrInstr.shlConst 4 2 16
      , IrInstr.const 5 0xFFFF#64
      , IrInstr.and 6 3 5
      , IrInstr.or 7 4 6
      , IrInstr.and 8 7 1
      , IrInstr.xor 9 8 7 ]
    let opt := ftlcA2LateIrPass cfg blk
    opt =
      [ IrInstr.sdiv 2 0 1
      , IrInstr.subMul 3 0 2 1
      , IrInstr.shlConst 4 2 16
      , IrInstr.const 5 0xFFFF#64
      , IrInstr.and 6 3 5
      , IrInstr.add 7 4 6
      , IrInstr.and 8 7 1
      , IrInstr.andn 9 1 7 ] ∧
    ftlcA2LateIrPass cfgCs blk = blk := by
  decide

/-! ### 8.1 Zero-Trust Kernel Axiom Audit (`#guard_msgs in #print axioms`) -/

/--
info: 'ZedVerify.FtlcA2LateIrDivModOrAddAndnSound.sdiv_mul_add_srem_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sdiv_mul_add_srem_eq

/--
info: 'ZedVerify.FtlcA2LateIrDivModOrAddAndnSound.word_or_eq_add_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms word_or_eq_add_iff

/--
info: 'ZedVerify.FtlcA2LateIrDivModOrAddAndnSound.disjoint_add_no_soverflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms disjoint_add_no_soverflow

/--
info: 'ZedVerify.FtlcA2LateIrDivModOrAddAndnSound.and_xor_left_eq_bmi_andn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms and_xor_left_eq_bmi_andn

/--
info: 'ZedVerify.FtlcA2LateIrDivModOrAddAndnSound.KnownBits.disjoint_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms KnownBits.disjoint_sound

/-- info: 'ZedVerify.FtlcA2LateIrDivModOrAddAndnSound.fuse_sdiv_srem_to_sdivmod_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fuse_sdiv_srem_to_sdivmod_sound

/--
info: 'ZedVerify.FtlcA2LateIrDivModOrAddAndnSound.ftlcA2LateIrPass_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ftlcA2LateIrPass_sound

end ZedVerify.FtlcA2LateIrDivModOrAddAndnSound
