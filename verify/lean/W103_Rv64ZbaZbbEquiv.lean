/-!
# RISC-V 64 Zba & Zbb Bitmanip Equivalence and Rotation Inverse

Standalone zero-trust Lean 4 formalization (`Init` only, no Mathlib, zero custom
axioms) of RISC-V 64-bit Zba address-generation instructions (`sh1add`, `sh2add`,
`sh3add`) and Zbb 64-bit bit-rotation instructions (`rol64`, `ror64`) over
`BitVec 64`.

Proves:
1. **Zba scaled-addition equivalence**:
   - `shkadd k a b = (a <<< k) + b` for all `k : Nat` and `a b : BitVec 64`,
   - Instantiations `sh1add a b = (a <<< 1) + b`, `sh2add a b = (a <<< 2) + b`,
     and `sh3add a b = (a <<< 3) + b`,
   - Equivalence with modular scaled indexing `b + a * BitVec.ofNat 64 (2 ^ k)`,
   - Low-bit preservation: bits `< k` of `shkadd k a b` equal bits `< k` of `b`.
2. **Zbb 64-bit rotation inverse & algebra**:
   - Exact bit-level characterizations `rol64_getLsbD` and `ror64_getLsbD`,
   - Exact two-sided inverses `ror64 (rol64 x r) r = x` and
     `rol64 (ror64 x r) r = x` for all `x : BitVec 64` and `r : Nat`,
   - Register-operand (`BitVec 64`) masked-shift variants (`rol64bv` / `ror64bv`),
   - Equivalence with Lean 4 core `BitVec.rotateLeft` and `BitVec.rotateRight`,
   - Cyclic group action (`Z/64Z`), complement duality, injectivity, and
     commutation with bitwise `&&&`, `|||`, `^^^`, `~~~`.
3. **RV64 peephole lowering soundness**:
   - Lowering `SLLI + ADD` to `SH1ADD`/`SH2ADD`/`SH3ADD` preserves `BitVec 64`
     semantics,
   - Canceling adjacent `ROL`/`ROR` pairs with equal shift amounts preserves `x`.
4. **Negative / boundary controls**:
   - Non-commutativity of `sh1add`, distinctness of `sh1add`/`sh2add`/`sh3add`,
   - Failure of unmasked rotation shift formulas for `r ≥ 64`,
   - Failure of `ror64 (rol64 x r1) r2 = x` when `r1 % 64 ≠ r2 % 64`.
-/

namespace W103Rv64ZbaZbbEquiv

/-! ## 1. RISC-V 64 Zba: Scaled Shift-and-Add (`sh1add`, `sh2add`, `sh3add`) -/

/-- Architectural Zba scaled-addition semantics over 64-bit two's-complement
    words: computes `(a * 2^k + b) mod 2^64`. -/
def shkadd (k : Nat) (a b : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (a.toNat * 2 ^ k + b.toNat)

/-- RV64 Zba `SH1ADD rd, rs1, rs2`: `(rs1 << 1) + rs2`. -/
def sh1add (a b : BitVec 64) : BitVec 64 := shkadd 1 a b

/-- RV64 Zba `SH2ADD rd, rs1, rs2`: `(rs1 << 2) + rs2`. -/
def sh2add (a b : BitVec 64) : BitVec 64 := shkadd 2 a b

/-- RV64 Zba `SH3ADD rd, rs1, rs2`: `(rs1 << 3) + rs2`. -/
def sh3add (a b : BitVec 64) : BitVec 64 := shkadd 3 a b

/-- Core Zba equivalence: `shkadd k a b = (a <<< k) + b` over `BitVec 64`. -/
theorem shkadd_eq_shl_add (k : Nat) (a b : BitVec 64) :
    shkadd k a b = (a <<< k) + b := by
  apply BitVec.eq_of_toNat_eq
  simp only [shkadd, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_shiftLeft]
  rw [Nat.shiftLeft_eq, Nat.mod_add_mod]

/-- RV64 Zba `sh1add` equivalence: `sh1add a b = (a <<< 1) + b`. -/
theorem sh1add_eq_shl_add (a b : BitVec 64) :
    sh1add a b = (a <<< 1) + b :=
  shkadd_eq_shl_add 1 a b

/-- RV64 Zba `sh2add` equivalence: `sh2add a b = (a <<< 2) + b`. -/
theorem sh2add_eq_shl_add (a b : BitVec 64) :
    sh2add a b = (a <<< 2) + b :=
  shkadd_eq_shl_add 2 a b

/-- RV64 Zba `sh3add` equivalence: `sh3add a b = (a <<< 3) + b`. -/
theorem sh3add_eq_shl_add (a b : BitVec 64) :
    sh3add a b = (a <<< 3) + b :=
  shkadd_eq_shl_add 3 a b

/-- Scaled address-indexing equivalence: `shkadd k a b = b + a * (2^k mod 2^64)`. -/
theorem shkadd_eq_add_mul_pow2 (k : Nat) (a b : BitVec 64) :
    shkadd k a b = b + a * BitVec.ofNat 64 (2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [shkadd, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul]
  rw [Nat.add_comm b.toNat, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mod_add_mod]

theorem sh1add_eq_double_add (a b : BitVec 64) :
    sh1add a b = a + a + b := by
  apply BitVec.eq_of_toNat_eq
  simp only [sh1add, shkadd, BitVec.toNat_ofNat, BitVec.toNat_add]
  have h : a.toNat * 2 ^ 1 = a.toNat + a.toNat := by omega
  rw [h, Nat.mod_add_mod]

theorem sh2add_eq_mul4_add (a b : BitVec 64) :
    sh2add a b = a * 4#64 + b := by
  rw [sh2add, shkadd_eq_add_mul_pow2, BitVec.add_comm]

theorem sh3add_eq_mul8_add (a b : BitVec 64) :
    sh3add a b = a * 8#64 + b := by
  rw [sh3add, shkadd_eq_add_mul_pow2, BitVec.add_comm]

theorem shkadd_zero_shift (a b : BitVec 64) :
    shkadd 0 a b = a + b := by
  rw [shkadd_eq_shl_add]
  simp

theorem shkadd_zero_lhs (k : Nat) (b : BitVec 64) :
    shkadd k 0#64 b = b := by
  rw [shkadd_eq_shl_add]
  simp

theorem shkadd_zero_rhs (k : Nat) (a : BitVec 64) :
    shkadd k a 0#64 = a <<< k := by
  rw [shkadd_eq_shl_add]
  simp

/-- Low-bit preservation: shifting `a` left by `k` contributes zero to bits `< k`,
    so `(shkadd k a b)` preserves all bits of `b` below index `k`. -/
theorem shkadd_getLsbD_lt (k : Nat) (a b : BitVec 64) (i : Nat) (hi : i < k) (hi64 : i < 64) :
    (shkadd k a b).getLsbD i = b.getLsbD i := by
  simp only [shkadd, BitVec.getLsbD, BitVec.toNat_ofNat]
  rw [Nat.testBit_mod_two_pow]
  simp only [hi64, decide_true, Bool.true_and]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]
    congr 1
    omega
  rw [hpow, Nat.mul_left_comm, Nat.mul_add_div (Nat.two_pow_pos i)]
  rw [Nat.mul_comm a.toNat (2 * 2 ^ (k - i - 1)), Nat.mul_assoc, Nat.mul_add_mod]

/-! ## 2. RISC-V 64 Zbb: 64-Bit Rotations (`rol64` and `ror64`) -/

/-- RV64 Zbb `ROL` (rotate left 64-bit) with shift amount masked mod 64. -/
def rol64 (x : BitVec 64) (r : Nat) : BitVec 64 :=
  let s := r % 64
  (x <<< s) ||| (x >>> ((64 - s) % 64))

/-- RV64 Zbb `ROR` (rotate right 64-bit) with shift amount masked mod 64. -/
def ror64 (x : BitVec 64) (r : Nat) : BitVec 64 :=
  let s := r % 64
  (x >>> s) ||| (x <<< ((64 - s) % 64))

/-- RV64 Zbb register-operand `ROL rd, rs1, rs2` using `rs2[5:0]`. -/
def rol64bv (x r : BitVec 64) : BitVec 64 :=
  rol64 x r.toNat

/-- RV64 Zbb register-operand `ROR rd, rs1, rs2` using `rs2[5:0]`. -/
def ror64bv (x r : BitVec 64) : BitVec 64 :=
  ror64 x r.toNat

/-- Bit-level characterization of `rol64`: bit `i` of `rol64 x r` equals
    bit `(i + (64 - r % 64)) % 64` of `x`. -/
theorem rol64_getLsbD (x : BitVec 64) (r i : Nat) (hi : i < 64) :
    (rol64 x r).getLsbD i = x.getLsbD ((i + (64 - r % 64)) % 64) := by
  unfold rol64
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  have hr : r % 64 < 64 := Nat.mod_lt r (by decide)
  by_cases hs0 : r % 64 = 0
  · have hidx : (i + (64 - 0)) % 64 = i := by omega
    simp only [hs0, Nat.sub_zero, Nat.mod_self, hi, decide_true, Nat.not_lt_zero,
      decide_false, Bool.not_false, Bool.true_and, Nat.zero_add, Bool.or_self, hidx]
  · have hcomp : (64 - r % 64) % 64 = 64 - r % 64 := Nat.mod_eq_of_lt (by omega)
    rw [hcomp]
    by_cases hlt : i < r % 64
    · have h1 : decide (i < r % 64) = true := decide_eq_true hlt
      have hidx : (i + (64 - r % 64)) % 64 = 64 - r % 64 + i := by omega
      simp only [hi, decide_true, h1, Bool.not_true, Bool.and_false, Bool.false_and,
        Bool.false_or, hidx]
    · have h1 : decide (i < r % 64) = false := decide_eq_false hlt
      have h2 : x.getLsbD (64 - r % 64 + i) = false :=
        BitVec.getLsbD_of_ge x (64 - r % 64 + i) (by omega)
      have hidx : (i + (64 - r % 64)) % 64 = i - r % 64 := by omega
      simp only [hi, decide_true, h1, Bool.not_false, Bool.true_and, h2, Bool.or_false, hidx]

/-- Bit-level characterization of `ror64`: bit `i` of `ror64 x r` equals
    bit `(i + r % 64) % 64` of `x`. -/
theorem ror64_getLsbD (x : BitVec 64) (r i : Nat) (hi : i < 64) :
    (ror64 x r).getLsbD i = x.getLsbD ((i + r % 64) % 64) := by
  unfold ror64
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  have hr : r % 64 < 64 := Nat.mod_lt r (by decide)
  by_cases hs0 : r % 64 = 0
  · have hidx : (i + 0) % 64 = i := by omega
    simp only [hs0, Nat.sub_zero, Nat.mod_self, hi, decide_true, Nat.not_lt_zero,
      decide_false, Bool.not_false, Bool.true_and, Nat.zero_add, Bool.or_self, hidx]
  · have hcomp : (64 - r % 64) % 64 = 64 - r % 64 := Nat.mod_eq_of_lt (by omega)
    rw [hcomp]
    by_cases hlt : i < 64 - r % 64
    · have h1 : decide (i < 64 - r % 64) = true := decide_eq_true hlt
      have hidx : (i + r % 64) % 64 = r % 64 + i := by omega
      simp only [hi, decide_true, h1, Bool.not_true, Bool.and_false, Bool.false_and,
        Bool.or_false, hidx]
    · have h1 : decide (i < 64 - r % 64) = false := decide_eq_false hlt
      have h2 : x.getLsbD (r % 64 + i) = false :=
        BitVec.getLsbD_of_ge x (r % 64 + i) (by omega)
      have hidx : (i + r % 64) % 64 = i - (64 - r % 64) := by omega
      simp only [hi, decide_true, h1, Bool.not_false, Bool.true_and, h2, Bool.false_or, hidx]

/-- Core Zbb rotation inverse: `ror64 (rol64 x r) r = x` over `BitVec 64`. -/
theorem ror64_rol64 (x : BitVec 64) (r : Nat) :
    ror64 (rol64 x r) r = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [ror64_getLsbD _ r i hi]
  have h1 : (i + r % 64) % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [rol64_getLsbD x r _ h1]
  congr 1
  omega

/-- Dual Zbb rotation inverse: `rol64 (ror64 x r) r = x` over `BitVec 64`. -/
theorem rol64_ror64 (x : BitVec 64) (r : Nat) :
    rol64 (ror64 x r) r = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rol64_getLsbD _ r i hi]
  have h1 : (i + (64 - r % 64)) % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [ror64_getLsbD x r _ h1]
  congr 1
  omega

/-- Register-operand Zbb inverse: `ror64bv (rol64bv x r) r = x`. -/
theorem ror64bv_rol64bv (x r : BitVec 64) :
    ror64bv (rol64bv x r) r = x :=
  ror64_rol64 x r.toNat

/-- Dual register-operand Zbb inverse: `rol64bv (ror64bv x r) r = x`. -/
theorem rol64bv_ror64bv (x r : BitVec 64) :
    rol64bv (ror64bv x r) r = x :=
  rol64_ror64 x r.toNat

/-! ## 3. Equivalence with Lean Core `BitVec.rotateLeft` / `BitVec.rotateRight` & Group Laws -/

/-- `rol64` agrees with Lean 4 standard library `BitVec.rotateLeft`. -/
theorem rol64_eq_rotateLeft (x : BitVec 64) (r : Nat) :
    rol64 x r = x.rotateLeft r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rol64_getLsbD x r i hi, BitVec.getLsbD_rotateLeft]
  simp only [hi, decide_true, Bool.true_and]
  split <;> congr 1 <;> omega

/-- `ror64` agrees with Lean 4 standard library `BitVec.rotateRight`. -/
theorem ror64_eq_rotateRight (x : BitVec 64) (r : Nat) :
    ror64 x r = x.rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [ror64_getLsbD x r i hi, BitVec.getLsbD_rotateRight]
  simp only [hi, decide_true, Bool.true_and]
  split <;> congr 1 <;> omega

theorem rol64_zero (x : BitVec 64) : rol64 x 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rol64_getLsbD x 0 i hi]
  congr 1
  omega

theorem ror64_zero (x : BitVec 64) : ror64 x 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [ror64_getLsbD x 0 i hi]
  congr 1
  omega

theorem rol64_mod64 (x : BitVec 64) (r : Nat) :
    rol64 x (r % 64) = rol64 x r := by
  unfold rol64
  rw [Nat.mod_mod]

theorem ror64_mod64 (x : BitVec 64) (r : Nat) :
    ror64 x (r % 64) = ror64 x r := by
  unfold ror64
  rw [Nat.mod_mod]

/-- Cyclic group action law for `rol64`: `rol64 (rol64 x r1) r2 = rol64 x (r1 + r2)`. -/
theorem rol64_rol64 (x : BitVec 64) (r1 r2 : Nat) :
    rol64 (rol64 x r1) r2 = rol64 x (r1 + r2) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rol64_getLsbD _ r2 i hi]
  have h1 : (i + (64 - r2 % 64)) % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [rol64_getLsbD x r1 _ h1, rol64_getLsbD x (r1 + r2) i hi]
  congr 1
  omega

/-- Cyclic group action law for `ror64`: `ror64 (ror64 x r1) r2 = ror64 x (r1 + r2)`. -/
theorem ror64_ror64 (x : BitVec 64) (r1 r2 : Nat) :
    ror64 (ror64 x r1) r2 = ror64 x (r1 + r2) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [ror64_getLsbD _ r2 i hi]
  have h1 : (i + r2 % 64) % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [ror64_getLsbD x r1 _ h1, ror64_getLsbD x (r1 + r2) i hi]
  congr 1
  omega

/-- Complement duality: rotating left by `r` equals rotating right by `64 - r % 64`. -/
theorem rol64_eq_ror64_complement (x : BitVec 64) (r : Nat) :
    rol64 x r = ror64 x (64 - r % 64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rol64_getLsbD x r i hi, ror64_getLsbD x (64 - r % 64) i hi]
  congr 1
  omega

/-- Complement duality: rotating right by `r` equals rotating left by `64 - r % 64`. -/
theorem ror64_eq_rol64_complement (x : BitVec 64) (r : Nat) :
    ror64 x r = rol64 x (64 - r % 64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [ror64_getLsbD x r i hi, rol64_getLsbD x (64 - r % 64) i hi]
  congr 1
  omega

/-- Half-width rotation by 32 bits is self-dual (`rol64 x 32 = ror64 x 32`). -/
theorem rol64_32_eq_ror64_32 (x : BitVec 64) :
    rol64 x 32 = ror64 x 32 := by
  rw [rol64_eq_ror64_complement]

theorem rol64_injective (r : Nat) {x y : BitVec 64} (h : rol64 x r = rol64 y r) :
    x = y := by
  have h' := congrArg (fun v => ror64 v r) h
  simpa only [ror64_rol64] using h'

theorem ror64_injective (r : Nat) {x y : BitVec 64} (h : ror64 x r = ror64 y r) :
    x = y := by
  have h' := congrArg (fun v => rol64 v r) h
  simpa only [rol64_ror64] using h'

/-- Bitwise homomorphism laws for `rol64` (used by Zbb peephole & crypto lowering). -/
theorem rol64_and (x y : BitVec 64) (r : Nat) :
    rol64 (x &&& y) r = rol64 x r &&& rol64 y r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rol64_getLsbD _ r i hi, BitVec.getLsbD_and, BitVec.getLsbD_and,
    rol64_getLsbD x r i hi, rol64_getLsbD y r i hi]

theorem rol64_or (x y : BitVec 64) (r : Nat) :
    rol64 (x ||| y) r = rol64 x r ||| rol64 y r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rol64_getLsbD _ r i hi, BitVec.getLsbD_or, BitVec.getLsbD_or,
    rol64_getLsbD x r i hi, rol64_getLsbD y r i hi]

theorem rol64_xor (x y : BitVec 64) (r : Nat) :
    rol64 (x ^^^ y) r = rol64 x r ^^^ rol64 y r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rol64_getLsbD _ r i hi, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
    rol64_getLsbD x r i hi, rol64_getLsbD y r i hi]

theorem rol64_not (x : BitVec 64) (r : Nat) :
    rol64 (~~~x) r = ~~~(rol64 x r) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hidx : (i + (64 - r % 64)) % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [rol64_getLsbD _ r i hi, BitVec.getLsbD_not, BitVec.getLsbD_not,
    rol64_getLsbD x r i hi]
  simp only [hi, hidx, decide_true, Bool.true_and]

/-! ## 4. RV64 Zba/Zbb Peephole Lowering Soundness -/

/-- Zba shift-add opcodes supported by RV64 Zba. -/
inductive ZbaOp where
  | sh1add
  | sh2add
  | sh3add
  deriving DecidableEq, Repr

/-- Shift amount encoded by a `ZbaOp`. -/
def ZbaOp.shiftAmt : ZbaOp → Nat
  | .sh1add => 1
  | .sh2add => 2
  | .sh3add => 3

/-- Architectural evaluation of a Zba instruction. -/
def evalZba : ZbaOp → BitVec 64 → BitVec 64 → BitVec 64
  | .sh1add, a, b => sh1add a b
  | .sh2add, a, b => sh2add a b
  | .sh3add, a, b => sh3add a b

/-- Baseline RV64I two-instruction sequence `SLLI tmp, a, k; ADD rd, tmp, b`. -/
def evalBaseShiftAdd (k : Nat) (a b : BitVec 64) : BitVec 64 :=
  (a <<< k) + b

/-- Peephole fusion soundness: fusing `SLLI + ADD` into `SH{1,2,3}ADD` is exact. -/
theorem rv64_zba_peephole_sound (op : ZbaOp) (a b : BitVec 64) :
    evalZba op a b = evalBaseShiftAdd op.shiftAmt a b := by
  cases op
  · exact sh1add_eq_shl_add a b
  · exact sh2add_eq_shl_add a b
  · exact sh3add_eq_shl_add a b

/-- Peephole rotation-pair elimination soundness for RV64 Zbb. -/
theorem rv64_zbb_rot_cancel_sound (x r : BitVec 64) :
    ror64bv (rol64bv x r) r = x ∧ rol64bv (ror64bv x r) r = x :=
  ⟨ror64bv_rol64bv x r, rol64bv_ror64bv x r⟩

/-! ## 5. Negative & Boundary Controls -/

/-- `sh1add` is not commutative in general. -/
theorem neg_sh1add_not_comm : ∃ a b : BitVec 64, sh1add a b ≠ sh1add b a :=
  ⟨1#64, 0#64, by decide⟩

/-- `sh1add`, `sh2add`, and `sh3add` are pairwise distinct operations. -/
theorem neg_zba_ops_distinct :
    (∃ a b : BitVec 64, sh1add a b ≠ sh2add a b) ∧
    (∃ a b : BitVec 64, sh2add a b ≠ sh3add a b) ∧
    (∃ a b : BitVec 64, sh1add a b ≠ sh3add a b) :=
  ⟨⟨1#64, 0#64, by decide⟩, ⟨1#64, 0#64, by decide⟩, ⟨1#64, 0#64, by decide⟩⟩

/-- Naive unmasked rotation `(x <<< r) ||| (x >>> (64 - r))` fails for `r ≥ 64`. -/
def naiveUnmaskedRol64 (x : BitVec 64) (r : Nat) : BitVec 64 :=
  (x <<< r) ||| (x >>> (64 - r))

theorem neg_unmasked_rol64_fails_at_65 :
    ∃ x : BitVec 64, naiveUnmaskedRol64 x 65 ≠ rol64 x 65 :=
  ⟨1#64, by decide⟩

/-- Mismatched rotation amounts do not cancel in general. -/
theorem neg_mismatched_rot_does_not_cancel :
    ∃ (x : BitVec 64) (r1 r2 : Nat), r1 % 64 ≠ r2 % 64 ∧ ror64 (rol64 x r1) r2 ≠ x :=
  ⟨1#64, 7, 3, by decide, by decide⟩

/-! ## 6. End-to-End Certificate -/

/-- Complete RV64 Zba (`sh1add`/`sh2add`/`sh3add`) and Zbb (`rol64`/`ror64`)
    equivalence and rotation-inverse certificate over `BitVec 64`. -/
theorem rv64_zba_zbb_equiv_certificate :
    (∀ k : Nat, ∀ a b : BitVec 64, shkadd k a b = (a <<< k) + b) ∧
    (∀ a b : BitVec 64, sh1add a b = (a <<< 1) + b) ∧
    (∀ a b : BitVec 64, sh2add a b = (a <<< 2) + b) ∧
    (∀ a b : BitVec 64, sh3add a b = (a <<< 3) + b) ∧
    (∀ x : BitVec 64, ∀ r : Nat, ror64 (rol64 x r) r = x) ∧
    (∀ x : BitVec 64, ∀ r : Nat, rol64 (ror64 x r) r = x) ∧
    (∀ x r : BitVec 64, ror64bv (rol64bv x r) r = x) :=
  ⟨shkadd_eq_shl_add,
   sh1add_eq_shl_add,
   sh2add_eq_shl_add,
   sh3add_eq_shl_add,
   ror64_rol64,
   rol64_ror64,
   ror64bv_rol64bv⟩

/-! ## 7. Zero-Trust Axiom Audit -/

/-- info: 'W103Rv64ZbaZbbEquiv.shkadd_eq_shl_add' depends on axioms: [propext] -/
#guard_msgs in #print axioms shkadd_eq_shl_add

/-- info: 'W103Rv64ZbaZbbEquiv.sh1add_eq_shl_add' depends on axioms: [propext] -/
#guard_msgs in #print axioms sh1add_eq_shl_add

/-- info: 'W103Rv64ZbaZbbEquiv.sh2add_eq_shl_add' depends on axioms: [propext] -/
#guard_msgs in #print axioms sh2add_eq_shl_add

/-- info: 'W103Rv64ZbaZbbEquiv.sh3add_eq_shl_add' depends on axioms: [propext] -/
#guard_msgs in #print axioms sh3add_eq_shl_add

/-- info: 'W103Rv64ZbaZbbEquiv.ror64_rol64' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ror64_rol64

/-- info: 'W103Rv64ZbaZbbEquiv.rol64_ror64' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rol64_ror64

/-- info: 'W103Rv64ZbaZbbEquiv.rv64_zba_peephole_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms rv64_zba_peephole_sound

/-- info: 'W103Rv64ZbaZbbEquiv.rv64_zba_zbb_equiv_certificate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rv64_zba_zbb_equiv_certificate

end W103Rv64ZbaZbbEquiv
