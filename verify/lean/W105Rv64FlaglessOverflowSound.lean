/-!
# RISC-V 64 (RV64IM) Flagless Signed 64-Bit Add/Sub/Mul Overflow Detection Soundness

Standalone zero-trust Lean 4.36.0 formalization (pure `Init` only, total kernel-checked proofs,
standard axioms only) proving biconditional
equivalence between flagless RISC-V 64 (`sltu` / `slt` / `xor` / `and` / `srli` / `srai` / `mulh`)
signed 64-bit overflow detection idioms and mathematical `i64` overflow (`∉ [-2^63, 2^63 - 1]`):

  1. Core `i64` / `BitVec 64` two's-complement bridge lemmas (`toInt`, `toNat`, `msb`, `slt`, `ult`).
  2. RV64IM primitive instruction semantics (`add`, `sub`, `mul`, `mulh`, `xor`, `and`,
     `srli 63`, `srai 63`, `slt`, `sltu`, `snez = sltu x0`).
  3. Flagless signed 64-bit `add` overflow: biconditional soundness and 3-way equivalence of
     - Carry-out `sltu` XOR carry-in-63 `xor` (`V = C_64 ⊕ C_63`),
     - 4-insn `slt` + `slt` + `xor`,
     - Sign-bit `xor` + `and` + `srli 63`.
  4. Flagless signed 64-bit `sub` overflow: biconditional soundness and 3-way equivalence of
     - Borrow-out `sltu` XOR borrow-in-63 `xor` (`V = B_64 ⊕ B_63`),
     - 4-insn `slt` + `slt` + `xor`,
     - Sign-bit `xor` + `and` + `srli 63`.
  5. Flagless signed 64-bit `mul` overflow: exact 128-bit `mul`/`mulh` decomposition and
     biconditional soundness of `mul` + `mulh` + `srai 63` + `xor` + `sltu x0`.
  6. Executable RV64 register-machine instruction-sequence semantics with end-to-end proofs.
  7. Algebraic identities, fail-closed negative-control counterexamples, kernel-checked
     boundary witnesses, and the master soundness theorem.
-/

namespace W105Rv64FlaglessOverflowSound

/-! ## 1. Signed 64-Bit Domain (`InI64`) and Two's-Complement Bridge Lemmas -/

/-- Minimum signed 64-bit integer (`-2^63`). -/
def I64_MIN : Int := -9223372036854775808

/-- Maximum signed 64-bit integer (`2^63 - 1`). -/
def I64_MAX : Int := 9223372036854775807

/-- Half-modulus `2^63` as an `Int`. -/
def U64_HALF : Int := 9223372036854775808

/-- Full 64-bit modulus `2^64` as an `Int`. -/
def U64_MOD : Int := 18446744073709551616

/-- Minimum signed 64-bit bitvector (`0x8000_0000_0000_0000`). -/
def INT64_MIN : BitVec 64 := BitVec.intMin 64

/-- Maximum signed 64-bit bitvector (`0x7fff_ffff_ffff_ffff`). -/
def INT64_MAX : BitVec 64 := BitVec.intMax 64

/-- Sign-bit mask `0x8000_0000_0000_0000 = 2^63`. -/
def SIGN_BIT_MASK : BitVec 64 := BitVec.ofNat 64 (2 ^ 63)

/-- Mathematical signed 64-bit representability predicate (`-2^63 ≤ z ≤ 2^63 - 1`). -/
def InI64 (z : Int) : Prop :=
  I64_MIN ≤ z ∧ z ≤ I64_MAX

/-- Mathematical signed 64-bit addition overflow predicate. -/
def i64AddOverflow (a b : BitVec 64) : Prop :=
  ¬ InI64 (a.toInt + b.toInt)

/-- Mathematical signed 64-bit subtraction overflow predicate. -/
def i64SubOverflow (a b : BitVec 64) : Prop :=
  ¬ InI64 (a.toInt - b.toInt)

/-- Mathematical signed 64-bit multiplication overflow predicate. -/
def i64MulOverflow (a b : BitVec 64) : Prop :=
  ¬ InI64 (a.toInt * b.toInt)

theorem bv64_toInt_bounds (x : BitVec 64) : InI64 x.toInt := by
  have hlo := BitVec.le_toInt x
  have hhi := BitVec.toInt_lt (x := x)
  simp only [InI64, I64_MIN, I64_MAX] at *
  omega

theorem bv64_toNat_lt (x : BitVec 64) : x.toNat < 2 ^ 64 :=
  x.isLt

theorem bv64_toInt_eq_of_lt_half (x : BitVec 64) (h : x.toNat < 2 ^ 63) :
    x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have h2 : 2 * x.toNat < 2 ^ 64 := by omega
  simp [h2]

theorem bv64_toInt_eq_of_ge_half (x : BitVec 64) (h : 2 ^ 63 ≤ x.toNat) :
    x.toInt = (x.toNat : Int) - U64_MOD := by
  rw [BitVec.toInt_eq_toNat_cond]
  have h2 : ¬ (2 * x.toNat < 2 ^ 64) := by omega
  simp [h2, U64_MOD]

theorem bv64_msb_eq_decide_ge_half (x : BitVec 64) :
    x.msb = decide (2 ^ 63 ≤ x.toNat) :=
  BitVec.msb_eq_decide x

theorem bv64_msb_eq_true_iff_ge_half (x : BitVec 64) :
    x.msb = true ↔ 2 ^ 63 ≤ x.toNat := by
  rw [bv64_msb_eq_decide_ge_half]
  simp

theorem bv64_msb_eq_false_iff_lt_half (x : BitVec 64) :
    x.msb = false ↔ x.toNat < 2 ^ 63 := by
  rw [bv64_msb_eq_decide_ge_half]
  simp

theorem bv64_msb_eq_true_iff_toInt_neg (x : BitVec 64) :
    x.msb = true ↔ x.toInt < 0 := by
  rw [bv64_msb_eq_true_iff_ge_half]
  have hlt := x.isLt
  by_cases h : 2 ^ 63 ≤ x.toNat
  · have hi := bv64_toInt_eq_of_ge_half x h
    simp only [U64_MOD] at hi
    constructor <;> intro _ <;> omega
  · have h' : x.toNat < 2 ^ 63 := by omega
    have hi := bv64_toInt_eq_of_lt_half x h'
    constructor <;> intro _ <;> omega

theorem bv64_msb_eq_false_iff_toInt_nonneg (x : BitVec 64) :
    x.msb = false ↔ 0 ≤ x.toInt := by
  have h := bv64_msb_eq_true_iff_toInt_neg x
  cases hmsb : x.msb <;> simp [hmsb] at h ⊢ <;> omega

theorem bv64_toInt_eq_toNat_sub_msb (x : BitVec 64) :
    x.toInt = (x.toNat : Int) - (if x.msb then U64_MOD else 0) := by
  cases hmsb : x.msb
  · have hlt : x.toNat < 2 ^ 63 := (bv64_msb_eq_false_iff_lt_half x).mp hmsb
    rw [bv64_toInt_eq_of_lt_half x hlt]
    simp
  · have hge : 2 ^ 63 ≤ x.toNat := (bv64_msb_eq_true_iff_ge_half x).mp hmsb
    rw [bv64_toInt_eq_of_ge_half x hge]
    simp

theorem bv64_slt_iff (x y : BitVec 64) :
    BitVec.slt x y = true ↔ x.toInt < y.toInt := by
  rw [BitVec.slt_eq_decide]
  simp

theorem bv64_ult_iff (x y : BitVec 64) :
    BitVec.ult x y = true ↔ x.toNat < y.toNat := by
  rw [BitVec.ult_eq_decide]
  simp

theorem bv64_toInt_inj {x y : BitVec 64} (h : x.toInt = y.toInt) : x = y :=
  BitVec.eq_of_toInt_eq h

theorem bv64_eq_int64_min_iff (a : BitVec 64) :
    a = INT64_MIN ↔ a.toInt = I64_MIN := by
  constructor
  · intro h
    rw [h]
    decide
  · intro h
    apply bv64_toInt_inj
    have hm : INT64_MIN.toInt = I64_MIN := by decide
    omega

theorem bv64_add_toInt_cases (a b : BitVec 64) :
    (InI64 (a.toInt + b.toInt) ∧ (a + b).toInt = a.toInt + b.toInt) ∨
    (I64_MAX < a.toInt + b.toInt ∧ (a + b).toInt = a.toInt + b.toInt - U64_MOD) ∨
    (a.toInt + b.toInt < I64_MIN ∧ (a + b).toInt = a.toInt + b.toInt + U64_MOD) := by
  have ha := a.isLt
  have hb := b.isLt
  have hai := bv64_toInt_eq_toNat_sub_msb a
  have hbi := bv64_toInt_eq_toNat_sub_msb b
  have hsi := bv64_toInt_eq_toNat_sub_msb (a + b)
  rw [bv64_msb_eq_decide_ge_half] at hai hbi hsi
  rw [BitVec.toNat_add] at hsi
  simp only [InI64, I64_MIN, I64_MAX, U64_MOD] at hai hbi hsi ⊢
  by_cases haH : 2 ^ 63 ≤ a.toNat <;> by_cases hbH : 2 ^ 63 ≤ b.toNat <;>
    by_cases hcarry : 2 ^ 64 ≤ a.toNat + b.toNat <;>
    by_cases hsH : 2 ^ 63 ≤ (a.toNat + b.toNat) % 2 ^ 64 <;>
    simp only [haH, hbH, hsH, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] at hai hbi hsi
  all_goals
    first
    | (left; omega)
    | (right; left; omega)
    | (right; right; omega)

theorem bv64_add_toInt_exact (a b : BitVec 64) (h : InI64 (a.toInt + b.toInt)) :
    (a + b).toInt = a.toInt + b.toInt := by
  rcases bv64_add_toInt_cases a b with ⟨_, heq⟩ | ⟨hhi, _⟩ | ⟨hlo, _⟩
  · exact heq
  · rcases h with ⟨_, h2⟩; simp only [I64_MAX] at hhi h2; omega
  · rcases h with ⟨h1, _⟩; simp only [I64_MIN] at hlo h1; omega

theorem bv64_sub_toInt_cases (a b : BitVec 64) :
    (InI64 (a.toInt - b.toInt) ∧ (a - b).toInt = a.toInt - b.toInt) ∨
    (I64_MAX < a.toInt - b.toInt ∧ (a - b).toInt = a.toInt - b.toInt - U64_MOD) ∨
    (a.toInt - b.toInt < I64_MIN ∧ (a - b).toInt = a.toInt - b.toInt + U64_MOD) := by
  have ha := a.isLt
  have hb := b.isLt
  have hai := bv64_toInt_eq_toNat_sub_msb a
  have hbi := bv64_toInt_eq_toNat_sub_msb b
  have hdi := bv64_toInt_eq_toNat_sub_msb (a - b)
  rw [bv64_msb_eq_decide_ge_half] at hai hbi hdi
  rw [BitVec.toNat_sub] at hdi
  simp only [InI64, I64_MIN, I64_MAX, U64_MOD] at hai hbi hdi ⊢
  by_cases haH : 2 ^ 63 ≤ a.toNat <;> by_cases hbH : 2 ^ 63 ≤ b.toNat <;>
    by_cases hborrow : a.toNat < b.toNat <;>
    by_cases hdH : 2 ^ 63 ≤ (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 <;>
    simp only [haH, hbH, hdH, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] at hai hbi hdi
  all_goals
    first
    | (left; omega)
    | (right; left; omega)
    | (right; right; omega)

theorem bv64_sub_toInt_exact (a b : BitVec 64) (h : InI64 (a.toInt - b.toInt)) :
    (a - b).toInt = a.toInt - b.toInt := by
  rcases bv64_sub_toInt_cases a b with ⟨_, heq⟩ | ⟨hhi, _⟩ | ⟨hlo, _⟩
  · exact heq
  · rcases h with ⟨_, h2⟩; simp only [I64_MAX] at hhi h2; omega
  · rcases h with ⟨h1, _⟩; simp only [I64_MIN] at hlo h1; omega

theorem bv64_ushiftRight63_eq (x : BitVec 64) :
    x >>> 63 = if x.msb then (1 : BitVec 64) else (0 : BitVec 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlt := x.isLt
  cases hmsb : x.msb
  · have h := (bv64_msb_eq_false_iff_lt_half x).mp hmsb
    have hdiv : x.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt h
    simp [hdiv]
  · have h := (bv64_msb_eq_true_iff_ge_half x).mp hmsb
    have hdiv : x.toNat / 2 ^ 63 = 1 := by omega
    simp [hdiv]

theorem bv64_sshiftRight63_eq (x : BitVec 64) :
    BitVec.sshiftRight x 63 = if x.msb then (-1 : BitVec 64) else (0 : BitVec 64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  have hget : x.getLsbD 63 = x.msb := (BitVec.msb_eq_getLsbD_last (x := x)).symm
  cases hmsb : x.msb
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hzero : (0 : BitVec 64).getLsbD i = false := by simp
    rw [hzero]
    by_cases h0 : i = 0
    · subst h0
      simp only [Nat.add_zero, show (63 : Nat) < 64 by decide,
        show ¬ (64 ≤ (0 : Nat)) by decide, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte]
      rw [hget, hmsb]
    · have hnot : ¬ (63 + i < 64) := by omega
      simp [hnot]
  · simp only [↓reduceIte]
    have hneg1 : (-1 : BitVec 64).getLsbD i = true := by
      have h1 : (-1 : BitVec 64) = BitVec.allOnes 64 := by decide
      rw [h1, BitVec.getLsbD_allOnes]
      simp [hi]
    rw [hneg1]
    by_cases h0 : i = 0
    · subst h0
      simp only [Nat.add_zero, show (63 : Nat) < 64 by decide,
        show ¬ (64 ≤ (0 : Nat)) by decide, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte]
      rw [hget, hmsb]
    · have hnot : ¬ (63 + i < 64) := by omega
      have hle : ¬ (64 ≤ i) := by omega
      simp [hnot, hle]

theorem bv64_xor_msb (x y : BitVec 64) :
    (x ^^^ y).msb = xor x.msb y.msb :=
  BitVec.msb_xor

theorem bv64_and_msb (x y : BitVec 64) :
    (x &&& y).msb = (x.msb && y.msb) :=
  BitVec.msb_and

theorem bv64_bit_eq_of_iff {x y : BitVec 64} {P : Prop}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (h1 : x = 1 ↔ P) (h2 : y = 1 ↔ P) : x = y := by
  have hne : (0 : BitVec 64) ≠ 1 := by decide
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exfalso; exact hne (h1.mpr (h2.mp rfl))
  · exfalso; exact hne (h2.mpr (h1.mp rfl))
  · rfl

/-! ## 2. RV64IM Primitive Instruction Semantics -/

/-- RV64I `add rd, rs1, rs2`. -/
def rvAdd (a b : BitVec 64) : BitVec 64 := a + b

/-- RV64I `sub rd, rs1, rs2`. -/
def rvSub (a b : BitVec 64) : BitVec 64 := a - b

/-- RV64M `mul rd, rs1, rs2` (low 64 bits of product). -/
def rvMul (a b : BitVec 64) : BitVec 64 := a * b

/-- RV64M `mulh rd, rs1, rs2` (upper 64 bits of signed 64x64 → 128-bit product). -/
def rvMulh (a b : BitVec 64) : BitVec 64 :=
  BitVec.truncate 64 ((BitVec.signExtend 128 a * BitVec.signExtend 128 b) >>> 64)

/-- RV64I `xor rd, rs1, rs2`. -/
def rvXor (a b : BitVec 64) : BitVec 64 := a ^^^ b

/-- RV64I `and rd, rs1, rs2`. -/
def rvAnd (a b : BitVec 64) : BitVec 64 := a &&& b

/-- RV64I `srli rd, rs1, 63` (extract sign bit into bit 0). -/
def rvSrli63 (a : BitVec 64) : BitVec 64 := a >>> 63

/-- RV64I `srai rd, rs1, 63` (sign-bit broadcast: `0` or `-1`). -/
def rvSrai63 (a : BitVec 64) : BitVec 64 := BitVec.sshiftRight a 63

/-- RV64I `slt rd, rs1, rs2` (signed less-than returning `0` or `1`). -/
def rvSlt (a b : BitVec 64) : BitVec 64 := if BitVec.slt a b then 1 else 0

/-- RV64I `sltu rd, rs1, rs2` (unsigned less-than returning `0` or `1`). -/
def rvSltu (a b : BitVec 64) : BitVec 64 := if BitVec.ult a b then 1 else 0

/-- RV64I `snez rd, rs` pseudo-instruction (`sltu rd, x0, rs`). -/
def rvSnez (a : BitVec 64) : BitVec 64 := rvSltu 0 a

theorem rvSnez_eq_one_iff (x : BitVec 64) :
    rvSnez x = 1 ↔ x ≠ 0 := by
  unfold rvSnez rvSltu
  rw [BitVec.ult_eq_decide]
  have hz : (0 : BitVec 64).toNat = 0 := rfl
  rw [hz]
  by_cases hx : x = 0
  · subst hx
    simp
  · have hpos : 0 < x.toNat :=
      Nat.pos_of_ne_zero (fun h0 => hx (BitVec.eq_of_toNat_eq h0))
    simp only [hpos, decide_true, ↓reduceIte, true_iff]
    exact hx

theorem rvSnez_eq_zero_iff (x : BitVec 64) :
    rvSnez x = 0 ↔ x = 0 := by
  unfold rvSnez rvSltu
  rw [BitVec.ult_eq_decide]
  have hz : (0 : BitVec 64).toNat = 0 := rfl
  rw [hz]
  by_cases hx : x = 0
  · subst hx
    simp
  · have hpos : 0 < x.toNat :=
      Nat.pos_of_ne_zero (fun h0 => hx (BitVec.eq_of_toNat_eq h0))
    have hne : (1 : BitVec 64) ≠ 0 := by decide
    simp only [hpos, decide_true, ↓reduceIte, hne, false_iff]
    exact hx

/-- Exact unsigned 64-bit carry-out via `sltu carry, (a + b), a`. -/
theorem rvSltu_add_carry_iff (a b : BitVec 64) :
    rvSltu (rvAdd a b) a = 1 ↔ 2 ^ 64 ≤ a.toNat + b.toNat := by
  unfold rvSltu rvAdd
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.ult_eq_decide, BitVec.toNat_add]
  by_cases h : 2 ^ 64 ≤ a.toNat + b.toNat
  · have hlt : (a.toNat + b.toNat) % 2 ^ 64 < a.toNat := by omega
    simp [h, hlt]
  · have hge : ¬ ((a.toNat + b.toNat) % 2 ^ 64 < a.toNat) := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    simp [h, hge]

/-- Exact unsigned 64-bit borrow-out via `sltu borrow, a, b`. -/
theorem rvSltu_sub_borrow_iff (a b : BitVec 64) :
    rvSltu a b = 1 ↔ a.toNat < b.toNat := by
  unfold rvSltu
  rw [BitVec.ult_eq_decide]
  by_cases h : a.toNat < b.toNat <;> simp [h]

/-- Signed `slt` equals biased unsigned `sltu` after flipping bit 63 via `xor SIGN_BIT_MASK`. -/
theorem rvSlt_eq_sltu_xor_sign (a b : BitVec 64) :
    rvSlt a b = rvSltu (rvXor a SIGN_BIT_MASK) (rvXor b SIGN_BIT_MASK) := by
  unfold rvSlt rvSltu rvXor
  have hflip : ∀ x : BitVec 64, (x ^^^ SIGN_BIT_MASK).toNat = (x.toInt + U64_HALF).toNat := by
    intro x
    have hmsb_eq : x ^^^ SIGN_BIT_MASK = x + SIGN_BIT_MASK := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases h63 : i = 63
      · subst h63
        have h1 : (x ^^^ SIGN_BIT_MASK).getLsbD 63 = !x.getLsbD 63 := by
          rw [BitVec.getLsbD_xor]
          have hs : SIGN_BIT_MASK.getLsbD 63 = true := by decide
          rw [hs]; cases x.getLsbD 63 <;> rfl
        have h2 : (x + SIGN_BIT_MASK).getLsbD 63 = !x.getLsbD 63 := by
          have hget_add : (x + SIGN_BIT_MASK).getLsbD 63 = (x + SIGN_BIT_MASK).msb :=
            (BitVec.msb_eq_getLsbD_last (x := x + SIGN_BIT_MASK)).symm
          have hget_x : x.getLsbD 63 = x.msb :=
            (BitVec.msb_eq_getLsbD_last (x := x)).symm
          rw [hget_add, hget_x, bv64_msb_eq_decide_ge_half, bv64_msb_eq_decide_ge_half,
              BitVec.toNat_add]
          have hsn : SIGN_BIT_MASK.toNat = 2 ^ 63 := by decide
          rw [hsn]
          have hlt := x.isLt
          by_cases hge : 2 ^ 63 ≤ x.toNat
          · have hlt2 : ¬ (2 ^ 63 ≤ (x.toNat + 2 ^ 63) % 2 ^ 64) := by omega
            simp [hge, hlt2]
          · have hge2 : 2 ^ 63 ≤ (x.toNat + 2 ^ 63) % 2 ^ 64 := by omega
            simp [hge, hge2]
        rw [h1, h2]
      · have hlt63 : i < 63 := by omega
        have h1 : (x ^^^ SIGN_BIT_MASK).getLsbD i = x.getLsbD i := by
          rw [BitVec.getLsbD_xor]
          have hs : SIGN_BIT_MASK.getLsbD i = false := by
            rw [SIGN_BIT_MASK, BitVec.getLsbD_ofNat]
            have hdiv : 2 ^ 63 / 2 ^ i = 2 ^ (63 - i) := by
              rw [Nat.pow_div (by omega) (by decide)]
            have heven : 2 ^ (63 - i) % 2 = 0 := by
              obtain ⟨k, hk⟩ : ∃ k, 63 - i = k + 1 := ⟨63 - i - 1, by omega⟩
              rw [hk, Nat.pow_succ]; omega
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, heven]
          rw [hs]; simp
        have h2 : (x + SIGN_BIT_MASK).getLsbD i = x.getLsbD i := by
          have htb : ∀ v : BitVec 64, v.getLsbD i = (v.toNat / 2 ^ i % 2 == 1) := by
            intro v
            change v.toNat.testBit i = _
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
          rw [htb, htb, BitVec.toNat_add]
          have hsn : SIGN_BIT_MASK.toNat = 2 ^ 63 := by decide
          rw [hsn]
          have hlt := x.isLt
          have hpow : 2 ^ 63 = 2 ^ (63 - i) * 2 ^ i := by
            rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          have heven63 : 2 ^ (63 - i) % 2 = 0 := by
            obtain ⟨k, hk⟩ : ∃ k, 63 - i = k + 1 := ⟨63 - i - 1, by omega⟩
            rw [hk, Nat.pow_succ]; omega
          have hdiv_mod : ((x.toNat + 2 ^ 63) % 2 ^ 64) / 2 ^ i % 2 = x.toNat / 2 ^ i % 2 := by
            by_cases hge : 2 ^ 63 ≤ x.toNat
            · have hmod : (x.toNat + 2 ^ 63) % 2 ^ 64 = x.toNat - 2 ^ 63 := by omega
              rw [hmod]
              have hd : x.toNat / 2 ^ i = (x.toNat - 2 ^ 63) / 2 ^ i + 2 ^ (63 - i) := by
                have hsplit : x.toNat = (x.toNat - 2 ^ 63) + 2 ^ (63 - i) * 2 ^ i := by omega
                have hdiv2 : ((x.toNat - 2 ^ 63) + 2 ^ (63 - i) * 2 ^ i) / 2 ^ i =
                    (x.toNat - 2 ^ 63) / 2 ^ i + 2 ^ (63 - i) :=
                  Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)
                rw [← hdiv2, ← hsplit]
              omega
            · have hmod : (x.toNat + 2 ^ 63) % 2 ^ 64 = x.toNat + 2 ^ 63 := by omega
              rw [hmod]
              have hd : (x.toNat + 2 ^ 63) / 2 ^ i = x.toNat / 2 ^ i + 2 ^ (63 - i) := by
                rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
              omega
          rw [hdiv_mod]
        rw [h1, h2]
    rw [hmsb_eq, BitVec.toNat_add]
    have hsn : SIGN_BIT_MASK.toNat = 2 ^ 63 := by decide
    rw [hsn]
    have hlt := x.isLt
    by_cases hge : 2 ^ 63 ≤ x.toNat
    · have hi := bv64_toInt_eq_of_ge_half x hge
      simp only [U64_MOD, U64_HALF] at hi ⊢
      omega
    · have hi := bv64_toInt_eq_of_lt_half x (by omega)
      simp only [U64_HALF] at ⊢
      omega
  rw [BitVec.slt_eq_decide, BitVec.ult_eq_decide, hflip a, hflip b]
  have ha := bv64_toInt_bounds a
  have hb := bv64_toInt_bounds b
  rcases ha with ⟨ha1, ha2⟩
  rcases hb with ⟨hb1, hb2⟩
  simp only [I64_MIN, I64_MAX, U64_HALF] at *
  by_cases hlt : a.toInt < b.toInt
  · have hlt2 : (a.toInt + 9223372036854775808).toNat <
        (b.toInt + 9223372036854775808).toNat := by omega
    simp [hlt, hlt2]
  · have hge2 : ¬ ((a.toInt + 9223372036854775808).toNat <
        (b.toInt + 9223372036854775808).toNat) := by omega
    simp [hlt, hge2]

/-- Helper: XOR of two `{0, 1}` bitvectors equals `1` iff they differ. -/
theorem bv64_bit_xor_eq_one_iff (p q : Bool) :
    ((if p then (1 : BitVec 64) else 0) ^^^ (if q then (1 : BitVec 64) else 0)) = 1 ↔ p ≠ q := by
  cases p <;> cases q <;> decide

/-! ## 3. Flagless RV64 Signed 64-Bit Addition Overflow Idioms -/

/-- RV64 Idiom A1 (ALU Carry-Out `sltu` XOR Carry-In-63 `xor` + `srli 63`):
    `s = a + b; cout = sltu s, a; cin63 = (a ^ b ^ s) >>> 63; ov = cout ^ cin63`. -/
def rvAddOvSltuXor (a b : BitVec 64) : BitVec 64 :=
  let s := rvAdd a b
  let cout := rvSltu s a
  let cin63 := rvSrli63 (rvXor (rvXor a b) s)
  rvXor cout cin63

/-- RV64 Idiom A2 (4-insn `add; slt; slt; xor`):
    `s = a + b; ov = (slt s, a) ^ (slt b, 0)`. -/
def rvAddOvSltXor (a b : BitVec 64) : BitVec 64 :=
  let s := rvAdd a b
  rvXor (rvSlt s a) (rvSlt b 0)

/-- RV64 Idiom A3 (Sign-bit `xor` + `and` + `srli 63`):
    `s = a + b; ov = ((a ^ s) & (b ^ s)) >>> 63`. -/
def rvAddOvXorAnd (a b : BitVec 64) : BitVec 64 :=
  let s := rvAdd a b
  rvSrli63 (rvAnd (rvXor a s) (rvXor b s))

/-- Theorem 1: Biconditional equivalence of RV64 `sltu`/`xor` signed 64-bit add overflow
    (`V = C_64 ⊕ C_63`) with mathematical `i64` overflow. -/
theorem rvAddOvSltuXor_iff (a b : BitVec 64) :
    rvAddOvSltuXor a b = 1 ↔ i64AddOverflow a b := by
  unfold rvAddOvSltuXor rvSrli63 rvXor rvSltu rvAdd i64AddOverflow
  dsimp only
  rw [bv64_ushiftRight63_eq, bv64_xor_msb, bv64_xor_msb, bv64_bit_xor_eq_one_iff]
  have hult : BitVec.ult (a + b) a = decide (2 ^ 64 ≤ a.toNat + b.toNat) := by
    rw [BitVec.ult_eq_decide, BitVec.toNat_add]
    have ha := a.isLt; have hb := b.isLt
    by_cases h : 2 ^ 64 ≤ a.toNat + b.toNat
    · have hlt : (a.toNat + b.toNat) % 2 ^ 64 < a.toNat := by omega
      simp [h, hlt]
    · have hge : ¬ ((a.toNat + b.toNat) % 2 ^ 64 < a.toNat) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp [h, hge]
  rw [hult]
  have hma := bv64_msb_eq_decide_ge_half a
  have hmb := bv64_msb_eq_decide_ge_half b
  have hms := bv64_msb_eq_decide_ge_half (a + b)
  rw [hma, hmb, hms, BitVec.toNat_add]
  have ha := a.isLt; have hb := b.isLt
  have hai := bv64_toInt_eq_toNat_sub_msb a
  have hbi := bv64_toInt_eq_toNat_sub_msb b
  rw [hma] at hai; rw [hmb] at hbi
  simp only [InI64, I64_MIN, I64_MAX, U64_MOD] at hai hbi ⊢
  by_cases haH : 2 ^ 63 ≤ a.toNat <;> by_cases hbH : 2 ^ 63 ≤ b.toNat <;>
    by_cases hcarry : 2 ^ 64 ≤ a.toNat + b.toNat <;>
    by_cases hsH : 2 ^ 63 ≤ (a.toNat + b.toNat) % 2 ^ 64 <;>
    simp only [haH, hbH, hcarry, hsH, decide_true, decide_false, ↓reduceIte,
      Bool.false_eq_true] at hai hbi ⊢
  all_goals
    first
    | omega
    | (constructor
       · intro h; first | exact absurd h (by decide) | (intro hIn; rcases hIn with ⟨_, _⟩; omega)
       · intro h; first | decide | exact absurd ⟨by omega, by omega⟩ h | omega)

/-- Theorem 2: Biconditional equivalence of RV64 `slt`+`slt`+`xor` signed 64-bit add overflow
    with mathematical `i64` overflow. -/
theorem rvAddOvSltXor_iff (a b : BitVec 64) :
    rvAddOvSltXor a b = 1 ↔ i64AddOverflow a b := by
  unfold rvAddOvSltXor rvXor rvSlt rvAdd i64AddOverflow
  dsimp only
  rw [bv64_bit_xor_eq_one_iff]
  have h1 : BitVec.slt (a + b) a = decide ((a + b).toInt < a.toInt) := BitVec.slt_eq_decide
  have h2 : BitVec.slt b 0 = decide (b.toInt < 0) := by
    rw [BitVec.slt_eq_decide]
    have hz : (0 : BitVec 64).toInt = 0 := by decide
    rw [hz]
  rw [h1, h2]
  have hcases := bv64_add_toInt_cases a b
  have ha := bv64_toInt_bounds a
  have hb := bv64_toInt_bounds b
  rcases ha with ⟨ha1, ha2⟩
  rcases hb with ⟨hb1, hb2⟩
  rcases hcases with ⟨hin, heq⟩ | ⟨hhi, heq⟩ | ⟨hlo, heq⟩
  · rw [heq]
    simp only [InI64, I64_MIN, I64_MAX] at *
    by_cases hbn : b.toInt < 0
    · have hs : a.toInt + b.toInt < a.toInt := by omega
      simp only [hbn, hs, decide_true, ne_eq, not_true_eq_false, false_iff]
      intro h; exact h hin
    · have hs : ¬ (a.toInt + b.toInt < a.toInt) := by omega
      simp only [hbn, hs, decide_false, ne_eq, not_true_eq_false, false_iff]
      intro h; exact h hin
  · rw [heq]
    simp only [InI64, I64_MIN, I64_MAX, U64_MOD] at *
    have hbn : ¬ (b.toInt < 0) := by omega
    have hs : a.toInt + b.toInt - 18446744073709551616 < a.toInt := by omega
    simp only [hbn, hs, decide_true, decide_false, ne_eq, Bool.true_eq_false, not_false_eq_true,
      true_iff]
    omega
  · rw [heq]
    simp only [InI64, I64_MIN, I64_MAX, U64_MOD] at *
    have hbn : b.toInt < 0 := by omega
    have hs : ¬ (a.toInt + b.toInt + 18446744073709551616 < a.toInt) := by omega
    simp only [hbn, hs, decide_true, decide_false, ne_eq, Bool.false_eq_true, not_false_eq_true,
      true_iff]
    omega

/-- Theorem 3: Biconditional equivalence of RV64 sign-bit `xor`+`and`+`srli 63` signed 64-bit
    add overflow with mathematical `i64` overflow. -/
theorem rvAddOvXorAnd_iff (a b : BitVec 64) :
    rvAddOvXorAnd a b = 1 ↔ i64AddOverflow a b := by
  unfold rvAddOvXorAnd rvSrli63 rvAnd rvXor rvAdd i64AddOverflow
  dsimp only
  rw [bv64_ushiftRight63_eq, bv64_and_msb, bv64_xor_msb, bv64_xor_msb]
  have hif : ∀ c : Bool, (if c then (1 : BitVec 64) else 0) = 1 ↔ c = true := by
    intro c; cases c <;> decide
  rw [hif, Bool.and_eq_true]
  have hma := bv64_msb_eq_true_iff_toInt_neg a
  have hmb := bv64_msb_eq_true_iff_toInt_neg b
  have hms := bv64_msb_eq_true_iff_toInt_neg (a + b)
  have hcases := bv64_add_toInt_cases a b
  have ha := bv64_toInt_bounds a
  have hb := bv64_toInt_bounds b
  rcases ha with ⟨ha1, ha2⟩; rcases hb with ⟨hb1, hb2⟩
  rcases hcases with ⟨hin, heq⟩ | ⟨hhi, heq⟩ | ⟨hlo, heq⟩
  · rw [heq] at hms
    simp only [InI64, I64_MIN, I64_MAX] at *
    cases h1 : a.msb <;> cases h2 : b.msb <;> cases h3 : (a + b).msb <;>
      simp [h1] at hma <;> simp [h2] at hmb <;> simp [h3] at hms <;> simp <;> omega
  · simp only [InI64, I64_MIN, I64_MAX, U64_MOD] at *
    have h1 : a.msb = false := (bv64_msb_eq_false_iff_toInt_nonneg a).mpr (by omega)
    have h2 : b.msb = false := (bv64_msb_eq_false_iff_toInt_nonneg b).mpr (by omega)
    have h3 : (a + b).msb = true := hms.mpr (by omega)
    simp [h1, h2, h3]; omega
  · simp only [InI64, I64_MIN, I64_MAX, U64_MOD] at *
    have h1 : a.msb = true := hma.mpr (by omega)
    have h2 : b.msb = true := hmb.mpr (by omega)
    have h3 : (a + b).msb = false := (bv64_msb_eq_false_iff_toInt_nonneg (a + b)).mpr (by omega)
    simp [h1, h2, h3]; omega

/-- Helper: each RV64 overflow flag idiom returns strictly `0` or `1`. -/
theorem rvAddOvSltuXor_is_bit (a b : BitVec 64) :
    rvAddOvSltuXor a b = 0 ∨ rvAddOvSltuXor a b = 1 := by
  unfold rvAddOvSltuXor rvSrli63 rvXor rvSltu
  dsimp only
  rw [bv64_ushiftRight63_eq]
  cases BitVec.ult (rvAdd a b) a <;> cases (a ^^^ b ^^^ rvAdd a b).msb <;> decide

theorem rvAddOvSltXor_is_bit (a b : BitVec 64) :
    rvAddOvSltXor a b = 0 ∨ rvAddOvSltXor a b = 1 := by
  unfold rvAddOvSltXor rvXor rvSlt
  dsimp only
  cases BitVec.slt (rvAdd a b) a <;> cases BitVec.slt b 0 <;> decide

theorem rvAddOvXorAnd_is_bit (a b : BitVec 64) :
    rvAddOvXorAnd a b = 0 ∨ rvAddOvXorAnd a b = 1 := by
  unfold rvAddOvXorAnd rvSrli63
  dsimp only
  rw [bv64_ushiftRight63_eq]
  cases (rvAnd (rvXor a (rvAdd a b)) (rvXor b (rvAdd a b))).msb <;> decide

/-- Theorem 4: All three flagless RV64 signed addition overflow idioms are bit-identical. -/
theorem rvAddOv_three_way_equiv (a b : BitVec 64) :
    rvAddOvSltuXor a b = rvAddOvSltXor a b ∧
    rvAddOvSltXor a b = rvAddOvXorAnd a b :=
  ⟨ bv64_bit_eq_of_iff (rvAddOvSltuXor_is_bit a b) (rvAddOvSltXor_is_bit a b)
      (rvAddOvSltuXor_iff a b) (rvAddOvSltXor_iff a b)
  , bv64_bit_eq_of_iff (rvAddOvSltXor_is_bit a b) (rvAddOvXorAnd_is_bit a b)
      (rvAddOvSltXor_iff a b) (rvAddOvXorAnd_iff a b) ⟩

/-- Theorem 5: When the flagless RV64 add overflow idiom returns `0`, `add` is exact in `Int`. -/
theorem rvAdd_exact_of_no_overflow (a b : BitVec 64) (h : rvAddOvSltuXor a b = 0) :
    (rvAdd a b).toInt = a.toInt + b.toInt := by
  have hno : ¬ i64AddOverflow a b := by
    intro hov
    have h1 := (rvAddOvSltuXor_iff a b).mpr hov
    rw [h] at h1
    exact (by decide : (0 : BitVec 64) ≠ 1) h1
  unfold i64AddOverflow at hno
  have hin : InI64 (a.toInt + b.toInt) := Classical.byContradiction hno
  exact bv64_add_toInt_exact a b hin

/-! ## 4. Flagless RV64 Signed 64-Bit Subtraction Overflow Idioms -/

/-- RV64 Idiom S1 (Unsigned Borrow-Out `sltu` XOR Borrow-In-63 `xor` + `srli 63`):
    `d = a - b; bout = sltu a, b; bin63 = (a ^ b ^ d) >>> 63; ov = bout ^ bin63`. -/
def rvSubOvSltuXor (a b : BitVec 64) : BitVec 64 :=
  let d := rvSub a b
  let bout := rvSltu a b
  let bin63 := rvSrli63 (rvXor (rvXor a b) d)
  rvXor bout bin63

/-- RV64 Idiom S2 (4-insn `sub; slt; slt; xor`):
    `d = a - b; ov = (slt a, d) ^ (slt b, 0)`. -/
def rvSubOvSltXor (a b : BitVec 64) : BitVec 64 :=
  let d := rvSub a b
  rvXor (rvSlt a d) (rvSlt b 0)

/-- RV64 Idiom S3 (Sign-bit `xor` + `and` + `srli 63`):
    `d = a - b; ov = ((a ^ b) & (a ^ d)) >>> 63`. -/
def rvSubOvXorAnd (a b : BitVec 64) : BitVec 64 :=
  let d := rvSub a b
  rvSrli63 (rvAnd (rvXor a b) (rvXor a d))

/-- Theorem 6: Biconditional equivalence of RV64 `sltu`/`xor` signed 64-bit sub overflow
    (`V = B_64 ⊕ B_63`) with mathematical `i64` overflow. -/
theorem rvSubOvSltuXor_iff (a b : BitVec 64) :
    rvSubOvSltuXor a b = 1 ↔ i64SubOverflow a b := by
  unfold rvSubOvSltuXor rvSrli63 rvXor rvSltu rvSub i64SubOverflow
  dsimp only
  rw [bv64_ushiftRight63_eq, bv64_xor_msb, bv64_xor_msb, bv64_bit_xor_eq_one_iff]
  rw [BitVec.ult_eq_decide]
  have hma := bv64_msb_eq_decide_ge_half a
  have hmb := bv64_msb_eq_decide_ge_half b
  have hmd := bv64_msb_eq_decide_ge_half (a - b)
  rw [hma, hmb, hmd, BitVec.toNat_sub]
  have ha := a.isLt; have hb := b.isLt
  have hai := bv64_toInt_eq_toNat_sub_msb a
  have hbi := bv64_toInt_eq_toNat_sub_msb b
  rw [hma] at hai; rw [hmb] at hbi
  simp only [InI64, I64_MIN, I64_MAX, U64_MOD] at hai hbi ⊢
  by_cases haH : 2 ^ 63 ≤ a.toNat <;> by_cases hbH : 2 ^ 63 ≤ b.toNat <;>
    by_cases hborrow : a.toNat < b.toNat <;>
    by_cases hdH : 2 ^ 63 ≤ (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 <;>
    simp only [haH, hbH, hborrow, hdH, decide_true, decide_false, ↓reduceIte,
      Bool.false_eq_true] at hai hbi ⊢
  all_goals
    first
    | omega
    | (constructor
       · intro h; first | exact absurd h (by decide) | (intro hIn; rcases hIn with ⟨_, _⟩; omega)
       · intro h; first | decide | exact absurd ⟨by omega, by omega⟩ h | omega)

/-- Theorem 7: Biconditional equivalence of RV64 `slt`+`slt`+`xor` signed 64-bit sub overflow
    with mathematical `i64` overflow. -/
theorem rvSubOvSltXor_iff (a b : BitVec 64) :
    rvSubOvSltXor a b = 1 ↔ i64SubOverflow a b := by
  unfold rvSubOvSltXor rvXor rvSlt rvSub i64SubOverflow
  dsimp only
  rw [bv64_bit_xor_eq_one_iff]
  have h1 : BitVec.slt a (a - b) = decide (a.toInt < (a - b).toInt) := BitVec.slt_eq_decide
  have h2 : BitVec.slt b 0 = decide (b.toInt < 0) := by
    rw [BitVec.slt_eq_decide]
    have hz : (0 : BitVec 64).toInt = 0 := by decide
    rw [hz]
  rw [h1, h2]
  have hcases := bv64_sub_toInt_cases a b
  have ha := bv64_toInt_bounds a
  have hb := bv64_toInt_bounds b
  rcases ha with ⟨ha1, ha2⟩
  rcases hb with ⟨hb1, hb2⟩
  rcases hcases with ⟨hin, heq⟩ | ⟨hhi, heq⟩ | ⟨hlo, heq⟩
  · rw [heq]
    simp only [InI64, I64_MIN, I64_MAX] at *
    by_cases hbn : b.toInt < 0
    · have hs : a.toInt < a.toInt - b.toInt := by omega
      simp only [hbn, hs, decide_true, ne_eq, not_true_eq_false, false_iff]
      intro h; exact h hin
    · have hs : ¬ (a.toInt < a.toInt - b.toInt) := by omega
      simp only [hbn, hs, decide_false, ne_eq, not_true_eq_false, false_iff]
      intro h; exact h hin
  · rw [heq]
    simp only [InI64, I64_MIN, I64_MAX, U64_MOD] at *
    have hbn : b.toInt < 0 := by omega
    have hs : ¬ (a.toInt < a.toInt - b.toInt - 18446744073709551616) := by omega
    simp only [hbn, hs, decide_true, decide_false, ne_eq, Bool.false_eq_true, not_false_eq_true,
      true_iff]
    omega
  · rw [heq]
    simp only [InI64, I64_MIN, I64_MAX, U64_MOD] at *
    have hbn : ¬ (b.toInt < 0) := by omega
    have hs : a.toInt < a.toInt - b.toInt + 18446744073709551616 := by omega
    simp only [hbn, hs, decide_true, decide_false, ne_eq, Bool.true_eq_false, not_false_eq_true,
      true_iff]
    omega

/-- Theorem 8: Biconditional equivalence of RV64 sign-bit `xor`+`and`+`srli 63` signed 64-bit
    sub overflow with mathematical `i64` overflow. -/
theorem rvSubOvXorAnd_iff (a b : BitVec 64) :
    rvSubOvXorAnd a b = 1 ↔ i64SubOverflow a b := by
  unfold rvSubOvXorAnd rvSrli63 rvAnd rvXor rvSub i64SubOverflow
  dsimp only
  rw [bv64_ushiftRight63_eq, bv64_and_msb, bv64_xor_msb, bv64_xor_msb]
  have hif : ∀ c : Bool, (if c then (1 : BitVec 64) else 0) = 1 ↔ c = true := by
    intro c; cases c <;> decide
  rw [hif, Bool.and_eq_true]
  have hma := bv64_msb_eq_true_iff_toInt_neg a
  have hmb := bv64_msb_eq_true_iff_toInt_neg b
  have hmd := bv64_msb_eq_true_iff_toInt_neg (a - b)
  have hcases := bv64_sub_toInt_cases a b
  have ha := bv64_toInt_bounds a
  have hb := bv64_toInt_bounds b
  rcases ha with ⟨ha1, ha2⟩; rcases hb with ⟨hb1, hb2⟩
  rcases hcases with ⟨hin, heq⟩ | ⟨hhi, heq⟩ | ⟨hlo, heq⟩
  · rw [heq] at hmd
    simp only [InI64, I64_MIN, I64_MAX] at *
    cases h1 : a.msb <;> cases h2 : b.msb <;> cases h3 : (a - b).msb <;>
      simp [h1] at hma <;> simp [h2] at hmb <;> simp [h3] at hmd <;> simp <;> omega
  · simp only [InI64, I64_MIN, I64_MAX, U64_MOD] at *
    have h1 : a.msb = false := (bv64_msb_eq_false_iff_toInt_nonneg a).mpr (by omega)
    have h2 : b.msb = true := hmb.mpr (by omega)
    have h3 : (a - b).msb = true := hmd.mpr (by omega)
    simp [h1, h2, h3]; omega
  · simp only [InI64, I64_MIN, I64_MAX, U64_MOD] at *
    have h1 : a.msb = true := hma.mpr (by omega)
    have h2 : b.msb = false := (bv64_msb_eq_false_iff_toInt_nonneg b).mpr (by omega)
    have h3 : (a - b).msb = false := (bv64_msb_eq_false_iff_toInt_nonneg (a - b)).mpr (by omega)
    simp [h1, h2, h3]; omega

theorem rvSubOvSltuXor_is_bit (a b : BitVec 64) :
    rvSubOvSltuXor a b = 0 ∨ rvSubOvSltuXor a b = 1 := by
  unfold rvSubOvSltuXor rvSrli63 rvXor rvSltu
  dsimp only
  rw [bv64_ushiftRight63_eq]
  cases BitVec.ult a b <;> cases (a ^^^ b ^^^ rvSub a b).msb <;> decide

theorem rvSubOvSltXor_is_bit (a b : BitVec 64) :
    rvSubOvSltXor a b = 0 ∨ rvSubOvSltXor a b = 1 := by
  unfold rvSubOvSltXor rvXor rvSlt
  dsimp only
  cases BitVec.slt a (rvSub a b) <;> cases BitVec.slt b 0 <;> decide

theorem rvSubOvXorAnd_is_bit (a b : BitVec 64) :
    rvSubOvXorAnd a b = 0 ∨ rvSubOvXorAnd a b = 1 := by
  unfold rvSubOvXorAnd rvSrli63
  dsimp only
  rw [bv64_ushiftRight63_eq]
  cases (rvAnd (rvXor a b) (rvXor a (rvSub a b))).msb <;> decide

/-- Theorem 9: All three flagless RV64 signed subtraction overflow idioms are bit-identical. -/
theorem rvSubOv_three_way_equiv (a b : BitVec 64) :
    rvSubOvSltuXor a b = rvSubOvSltXor a b ∧
    rvSubOvSltXor a b = rvSubOvXorAnd a b :=
  ⟨ bv64_bit_eq_of_iff (rvSubOvSltuXor_is_bit a b) (rvSubOvSltXor_is_bit a b)
      (rvSubOvSltuXor_iff a b) (rvSubOvSltXor_iff a b)
  , bv64_bit_eq_of_iff (rvSubOvSltXor_is_bit a b) (rvSubOvXorAnd_is_bit a b)
      (rvSubOvSltXor_iff a b) (rvSubOvXorAnd_iff a b) ⟩

/-- Theorem 10: When the flagless RV64 sub overflow idiom returns `0`, `sub` is exact in `Int`. -/
theorem rvSub_exact_of_no_overflow (a b : BitVec 64) (h : rvSubOvSltuXor a b = 0) :
    (rvSub a b).toInt = a.toInt - b.toInt := by
  have hno : ¬ i64SubOverflow a b := by
    intro hov
    have h1 := (rvSubOvSltuXor_iff a b).mpr hov
    rw [h] at h1
    exact (by decide : (0 : BitVec 64) ≠ 1) h1
  unfold i64SubOverflow at hno
  have hin : InI64 (a.toInt - b.toInt) := Classical.byContradiction hno
  exact bv64_sub_toInt_exact a b hin

/-! ## 5. Flagless RV64 Signed 64-Bit Multiplication Overflow (`mul`/`mulh`/`srai`/`xor`/`sltu`) -/

/-- RV64M Idiom M1 (`mul; mulh; srai 63; xor; sltu x0`):
    `lo = mul a, b; hi = mulh a, b; sgn = srai lo, 63; ov = sltu x0, (hi ^ sgn)`. -/
def rvMulOvMulhXorSltu (a b : BitVec 64) : BitVec 64 :=
  let lo := rvMul a b
  let hi := rvMulh a b
  let sgn := rvSrai63 lo
  rvSnez (rvXor hi sgn)

/-- Exact 128-bit signed product equals `a.toInt * b.toInt` with zero 128-bit wraparound. -/
theorem bv128_signExtend_mul_toInt (a b : BitVec 64) :
    (BitVec.signExtend 128 a * BitVec.signExtend 128 b).toInt = a.toInt * b.toInt := by
  rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide),
      BitVec.toInt_signExtend_of_le (by decide)]
  have ha := bv64_toInt_bounds a
  have hb := bv64_toInt_bounds b
  rcases ha with ⟨ha1, ha2⟩
  rcases hb with ⟨hb1, hb2⟩
  simp only [I64_MIN, I64_MAX] at *
  have h_abs : ∀ u v : Int, 0 ≤ u → u ≤ 9223372036854775808 →
      0 ≤ v → v ≤ 9223372036854775808 → u * v ≤ 9223372036854775808 * 9223372036854775808 := by
    intro u v hu1 hu2 hv1 hv2
    have h1 := Int.mul_le_mul_of_nonneg_left hv2 hu1
    have h2 := Int.mul_le_mul_of_nonneg_right hu2 (by decide : (0 : Int) ≤ 9223372036854775808)
    omega
  have hlo : -(2 ^ 127 : Int) ≤ a.toInt * b.toInt := by
    by_cases hpa : 0 ≤ a.toInt
    · by_cases hpb : 0 ≤ b.toInt
      · have := Int.mul_nonneg hpa hpb; omega
      · have hb' := h_abs a.toInt (-b.toInt) hpa (by omega) (by omega) (by omega)
        have hm : a.toInt * (-b.toInt) = -(a.toInt * b.toInt) := Int.mul_neg _ _
        omega
    · by_cases hpb : 0 ≤ b.toInt
      · have ha' := h_abs (-a.toInt) b.toInt (by omega) (by omega) hpb (by omega)
        have hm : (-a.toInt) * b.toInt = -(a.toInt * b.toInt) := Int.neg_mul _ _
        omega
      · have := Int.mul_nonneg (show 0 ≤ -a.toInt by omega) (show 0 ≤ -b.toInt by omega)
        have hm : (-a.toInt) * (-b.toInt) = a.toInt * b.toInt := Int.neg_mul_neg _ _
        omega
  have hhi : a.toInt * b.toInt < (2 ^ 127 : Int) := by
    by_cases hpa : 0 ≤ a.toInt
    · by_cases hpb : 0 ≤ b.toInt
      · have := h_abs a.toInt b.toInt hpa (by omega) hpb (by omega); omega
      · have := Int.mul_nonpos_of_nonneg_of_nonpos hpa (by omega : b.toInt ≤ 0); omega
    · by_cases hpb : 0 ≤ b.toInt
      · have := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : a.toInt ≤ 0) hpb; omega
      · have := h_abs (-a.toInt) (-b.toInt) (by omega) (by omega) (by omega) (by omega)
        have hm : (-a.toInt) * (-b.toInt) = a.toInt * b.toInt := Int.neg_mul_neg _ _
        omega
  rw [Int.bmod_eq_of_le_mul_two] <;> omega

/-- Low 64 bits of the 128-bit signed product equal `rvMul a b`. -/
theorem bv128_signExtend_mul_low64 (a b : BitVec 64) :
    BitVec.truncate 64 (BitVec.signExtend 128 a * BitVec.signExtend 128 b) = rvMul a b := by
  unfold rvMul
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_mul]
  have htr : ∀ x : BitVec 64, (BitVec.signExtend 128 x).toNat % 2 ^ 64 = x.toNat := by
    intro x
    have h1 : BitVec.truncate 64 (BitVec.signExtend 128 x) = x := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
      simp [hi, show i < 128 by omega]
    have h2 := congrArg BitVec.toNat h1
    simpa [BitVec.toNat_setWidth] using h2
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 128)]
  rw [Nat.mul_mod, htr a, htr b]

/-- Theorem 11: Exact 128-bit decomposition of RV64M `mul` and `mulh`:
    `a.toInt * b.toInt = (rvMulh a b).toInt * 2^64 + (rvMul a b).toNat`. -/
theorem rvMul_rvMulh_exact_128 (a b : BitVec 64) :
    a.toInt * b.toInt = (rvMulh a b).toInt * U64_MOD + (rvMul a b).toNat := by
  let p : BitVec 128 := BitVec.signExtend 128 a * BitVec.signExtend 128 b
  have hp_int : p.toInt = a.toInt * b.toInt := bv128_signExtend_mul_toInt a b
  have hlo : (rvMul a b).toNat = p.toNat % 2 ^ 64 := by
    rw [← bv128_signExtend_mul_low64 a b, BitVec.toNat_setWidth]
  have hhi_nat : (rvMulh a b).toNat = p.toNat / 2 ^ 64 := by
    unfold rvMulh
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hp_lt := p.isLt
    exact Nat.mod_eq_of_lt (by omega)
  have hhi_msb : (rvMulh a b).msb = p.msb := by
    rw [bv64_msb_eq_decide_ge_half, hhi_nat, BitVec.msb_eq_decide]
    have hp_lt := p.isLt
    by_cases h : 2 ^ 63 ≤ p.toNat / 2 ^ 64
    · have h2 : 2 ^ 127 ≤ p.toNat := by omega
      simp [h, h2]
    · have h2 : ¬ (2 ^ 127 ≤ p.toNat) := by omega
      simp [h, h2]
  have hhi_int : (rvMulh a b).toInt =
      ((p.toNat / 2 ^ 64 : Nat) : Int) - (if p.msb then U64_MOD else 0) := by
    rw [bv64_toInt_eq_toNat_sub_msb, hhi_nat, hhi_msb]
  have hp_decomp : p.toInt = (p.toNat : Int) - (if p.msb then (2 ^ 128 : Int) else 0) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.msb_eq_decide]
    have hp_lt := p.isLt
    by_cases h : 2 * p.toNat < 2 ^ 128
    · have hnot : ¬ (2 ^ 127 ≤ p.toNat) := by omega
      simp [h, hnot]
    · have hge : 2 ^ 127 ≤ p.toNat := by omega
      simp only [h, hge, ↓reduceIte, decide_true]
      omega
  rw [← hp_int, hp_decomp, hhi_int, hlo]
  have hnat : p.toNat = (p.toNat / 2 ^ 64) * 2 ^ 64 + p.toNat % 2 ^ 64 := by omega
  cases p.msb <;> simp only [U64_MOD, ↓reduceIte, Bool.false_eq_true] <;> omega

/-- Signed decomposition relating `mul`, `mulh`, and `srai 63`:
    `a.toInt * b.toInt = ((rvMulh a b).toInt - (rvSrai63 (rvMul a b)).toInt) * 2^64 + (rvMul a b).toInt`. -/
theorem rvMul_rvMulh_signed_decomp (a b : BitVec 64) :
    a.toInt * b.toInt =
      ((rvMulh a b).toInt - (rvSrai63 (rvMul a b)).toInt) * U64_MOD + (rvMul a b).toInt := by
  rw [rvMul_rvMulh_exact_128 a b]
  unfold rvSrai63
  rw [bv64_sshiftRight63_eq]
  have hlo := bv64_toInt_eq_toNat_sub_msb (rvMul a b)
  cases hmsb : (rvMul a b).msb
  · simp only [hmsb, ↓reduceIte, Bool.false_eq_true] at hlo ⊢
    have hz : (0 : BitVec 64).toInt = 0 := by decide
    rw [hz, hlo]
    simp only [U64_MOD]
    omega
  · simp only [hmsb, ↓reduceIte] at hlo ⊢
    have hm1 : (-1 : BitVec 64).toInt = -1 := by decide
    rw [hm1, hlo]
    simp only [U64_MOD]
    omega

theorem bv64_xor_eq_zero_iff (x y : BitVec 64) :
    (x ^^^ y) = 0 ↔ x = y := by
  constructor
  · intro hzero
    have h1 : (x ^^^ y) ^^^ y = 0 ^^^ y := congrArg (· ^^^ y) hzero
    rw [BitVec.xor_assoc, BitVec.xor_self] at h1
    change x ^^^ 0#64 = 0#64 ^^^ y at h1
    rw [BitVec.xor_zero, BitVec.zero_xor] at h1
    exact h1
  · intro heq
    rw [heq, BitVec.xor_self]
    rfl

/-- Theorem 12: Biconditional equivalence of RV64M `mul`+`mulh`+`srai 63`+`xor`+`sltu x0`
    signed 64-bit multiplication overflow detection with mathematical `i64` overflow. -/
theorem rvMulOvMulhXorSltu_iff (a b : BitVec 64) :
    rvMulOvMulhXorSltu a b = 1 ↔ i64MulOverflow a b := by
  unfold rvMulOvMulhXorSltu rvXor i64MulOverflow
  dsimp only
  rw [rvSnez_eq_one_iff]
  have hxor_ne : (rvMulh a b ^^^ rvSrai63 (rvMul a b)) ≠ 0 ↔
      rvMulh a b ≠ rvSrai63 (rvMul a b) :=
    not_congr (bv64_xor_eq_zero_iff (rvMulh a b) (rvSrai63 (rvMul a b)))
  rw [hxor_ne]
  have hdecomp := rvMul_rvMulh_signed_decomp a b
  have hlo_bounds := bv64_toInt_bounds (rvMul a b)
  rcases hlo_bounds with ⟨hlo1, hlo2⟩
  constructor
  · intro hne hin
    have hdiff_ne : (rvMulh a b).toInt ≠ (rvSrai63 (rvMul a b)).toInt := by
      intro heq
      exact hne (bv64_toInt_inj heq)
    rcases hin with ⟨hin1, hin2⟩
    simp only [I64_MIN, I64_MAX, U64_MOD] at *
    omega
  · intro hnot_in heq
    apply hnot_in
    rw [heq] at hdecomp
    have hprod : a.toInt * b.toInt = (rvMul a b).toInt := by
      simp only [U64_MOD] at hdecomp
      omega
    rw [hprod]
    exact ⟨hlo1, hlo2⟩

theorem rvMulOvMulhXorSltu_is_bit (a b : BitVec 64) :
    rvMulOvMulhXorSltu a b = 0 ∨ rvMulOvMulhXorSltu a b = 1 := by
  unfold rvMulOvMulhXorSltu rvSnez rvSltu
  dsimp only
  cases BitVec.ult 0 (rvXor (rvMulh a b) (rvSrai63 (rvMul a b))) <;> decide

/-- Theorem 13: When the flagless RV64M mul overflow idiom returns `0`, `mul` is exact in `Int`. -/
theorem rvMul_exact_of_no_overflow (a b : BitVec 64) (h : rvMulOvMulhXorSltu a b = 0) :
    (rvMul a b).toInt = a.toInt * b.toInt := by
  unfold rvMulOvMulhXorSltu rvXor at h
  dsimp only at h
  have hzero : rvMulh a b ^^^ rvSrai63 (rvMul a b) = 0 := (rvSnez_eq_zero_iff _).mp h
  have heq : rvMulh a b = rvSrai63 (rvMul a b) := (bv64_xor_eq_zero_iff _ _).mp hzero
  have hdecomp := rvMul_rvMulh_signed_decomp a b
  rw [heq] at hdecomp
  simp only [U64_MOD] at hdecomp
  omega

/-! ## 6. Executable RV64IM Register-Machine Instruction-Sequence Semantics -/

/-- Minimal RV64 register slice modeling `x0` (hardwired zero) and scratch/result registers. -/
inductive RvReg where
  | x0
  | a0
  | a1
  | rd
  | t0
  | t1
  | rov
  deriving DecidableEq

/-- RV64IM instruction subset used by flagless signed overflow detection sequences. -/
inductive RvInsn where
  | add (dst s1 s2 : RvReg)
  | sub (dst s1 s2 : RvReg)
  | mul (dst s1 s2 : RvReg)
  | mulh (dst s1 s2 : RvReg)
  | xor (dst s1 s2 : RvReg)
  | and (dst s1 s2 : RvReg)
  | srli63 (dst s1 : RvReg)
  | srai63 (dst s1 : RvReg)
  | slt (dst s1 s2 : RvReg)
  | sltu (dst s1 s2 : RvReg)

/-- Architectural RV64 register file (`x0` is hardwired to `0`). -/
structure RvState where
  regs : RvReg → BitVec 64

def RvState.read (st : RvState) (r : RvReg) : BitVec 64 :=
  match r with
  | .x0 => 0
  | _ => st.regs r

def RvState.write (st : RvState) (r : RvReg) (v : BitVec 64) : RvState :=
  match r with
  | .x0 => st
  | _ => ⟨fun r' => if r' = r then v else st.regs r'⟩

def execInsn (st : RvState) : RvInsn → RvState
  | .add d s1 s2    => st.write d (rvAdd (st.read s1) (st.read s2))
  | .sub d s1 s2    => st.write d (rvSub (st.read s1) (st.read s2))
  | .mul d s1 s2    => st.write d (rvMul (st.read s1) (st.read s2))
  | .mulh d s1 s2   => st.write d (rvMulh (st.read s1) (st.read s2))
  | .xor d s1 s2    => st.write d (rvXor (st.read s1) (st.read s2))
  | .and d s1 s2    => st.write d (rvAnd (st.read s1) (st.read s2))
  | .srli63 d s1    => st.write d (rvSrli63 (st.read s1))
  | .srai63 d s1    => st.write d (rvSrai63 (st.read s1))
  | .slt d s1 s2    => st.write d (rvSlt (st.read s1) (st.read s2))
  | .sltu d s1 s2   => st.write d (rvSltu (st.read s1) (st.read s2))

def execProg (st : RvState) : List RvInsn → RvState
  | [] => st
  | i :: is => execProg (execInsn st i) is

/-- 6-instruction RV64I flagless signed add with `sltu`+`xor` overflow flag (`rd`, `rov`). -/
def progAddSltuXor : List RvInsn :=
  [ .add .rd .a0 .a1
  , .sltu .t0 .rd .a0
  , .xor .t1 .a0 .a1
  , .xor .t1 .t1 .rd
  , .srli63 .t1 .t1
  , .xor .rov .t0 .t1
  ]

/-- 4-instruction RV64I flagless signed add with `slt`+`slt`+`xor` overflow flag (`rd`, `rov`). -/
def progAddSltXor : List RvInsn :=
  [ .add .rd .a0 .a1
  , .slt .t0 .rd .a0
  , .slt .t1 .a1 .x0
  , .xor .rov .t0 .t1
  ]

/-- 6-instruction RV64I flagless signed sub with `sltu`+`xor` overflow flag (`rd`, `rov`). -/
def progSubSltuXor : List RvInsn :=
  [ .sub .rd .a0 .a1
  , .sltu .t0 .a0 .a1
  , .xor .t1 .a0 .a1
  , .xor .t1 .t1 .rd
  , .srli63 .t1 .t1
  , .xor .rov .t0 .t1
  ]

/-- 5-instruction RV64IM flagless signed mul with `mulh`+`srai 63`+`xor`+`sltu` overflow flag. -/
def progMulMulhXorSltu : List RvInsn :=
  [ .mul .rd .a0 .a1
  , .mulh .t0 .a0 .a1
  , .srai63 .t1 .rd
  , .xor .t0 .t0 .t1
  , .sltu .rov .x0 .t0
  ]

/-- Theorem 14: End-to-end execution of `progAddSltuXor` computes `rvAdd` in `rd` and sets
    `rov = 1` iff mathematical `i64` addition overflows. -/
theorem exec_progAddSltuXor_sound (st : RvState) :
    let st' := execProg st progAddSltuXor
    let a := st.read .a0
    let b := st.read .a1
    st'.read .rd = rvAdd a b ∧
    (st'.read .rov = 1 ↔ i64AddOverflow a b) ∧
    (st'.read .rov = 0 → (st'.read .rd).toInt = a.toInt + b.toInt) := by
  dsimp only [progAddSltuXor, execProg, execInsn, RvState.read, RvState.write]
  refine ⟨rfl, ?_, ?_⟩
  · exact rvAddOvSltuXor_iff (st.regs .a0) (st.regs .a1)
  · intro h0
    exact rvAdd_exact_of_no_overflow (st.regs .a0) (st.regs .a1) h0

/-- Theorem 15: End-to-end execution of `progAddSltXor` computes `rvAdd` in `rd` and sets
    `rov = 1` iff mathematical `i64` addition overflows. -/
theorem exec_progAddSltXor_sound (st : RvState) :
    let st' := execProg st progAddSltXor
    let a := st.read .a0
    let b := st.read .a1
    st'.read .rd = rvAdd a b ∧
    (st'.read .rov = 1 ↔ i64AddOverflow a b) := by
  dsimp only [progAddSltXor, execProg, execInsn, RvState.read, RvState.write]
  exact ⟨rfl, rvAddOvSltXor_iff (st.regs .a0) (st.regs .a1)⟩

/-- Theorem 16: End-to-end execution of `progSubSltuXor` computes `rvSub` in `rd` and sets
    `rov = 1` iff mathematical `i64` subtraction overflows. -/
theorem exec_progSubSltuXor_sound (st : RvState) :
    let st' := execProg st progSubSltuXor
    let a := st.read .a0
    let b := st.read .a1
    st'.read .rd = rvSub a b ∧
    (st'.read .rov = 1 ↔ i64SubOverflow a b) ∧
    (st'.read .rov = 0 → (st'.read .rd).toInt = a.toInt - b.toInt) := by
  dsimp only [progSubSltuXor, execProg, execInsn, RvState.read, RvState.write]
  refine ⟨rfl, ?_, ?_⟩
  · exact rvSubOvSltuXor_iff (st.regs .a0) (st.regs .a1)
  · intro h0
    exact rvSub_exact_of_no_overflow (st.regs .a0) (st.regs .a1) h0

/-- Theorem 17: End-to-end execution of `progMulMulhXorSltu` computes `rvMul` in `rd` and sets
    `rov = 1` iff mathematical `i64` multiplication overflows. -/
theorem exec_progMulMulhXorSltu_sound (st : RvState) :
    let st' := execProg st progMulMulhXorSltu
    let a := st.read .a0
    let b := st.read .a1
    st'.read .rd = rvMul a b ∧
    (st'.read .rov = 1 ↔ i64MulOverflow a b) ∧
    (st'.read .rov = 0 → (st'.read .rd).toInt = a.toInt * b.toInt) := by
  dsimp only [progMulMulhXorSltu, execProg, execInsn, RvState.read, RvState.write]
  refine ⟨rfl, ?_, ?_⟩
  · exact rvMulOvMulhXorSltu_iff (st.regs .a0) (st.regs .a1)
  · intro h0
    exact rvMul_exact_of_no_overflow (st.regs .a0) (st.regs .a1) h0

/-! ## 7. Algebraic Symmetries, Boundary Laws, and Fail-Closed Negative Controls -/

theorem i64AddOverflow_comm (a b : BitVec 64) :
    i64AddOverflow a b ↔ i64AddOverflow b a := by
  unfold i64AddOverflow
  rw [Int.add_comm]

theorem i64MulOverflow_comm (a b : BitVec 64) :
    i64MulOverflow a b ↔ i64MulOverflow b a := by
  unfold i64MulOverflow
  rw [Int.mul_comm]

theorem rvAddOvSltuXor_zero_right (a : BitVec 64) :
    rvAddOvSltuXor a 0 = 0 := by
  rcases rvAddOvSltuXor_is_bit a 0 with h0 | h1
  · exact h0
  · exfalso
    have hov := (rvAddOvSltuXor_iff a 0).mp h1
    apply hov
    have hz : (0 : BitVec 64).toInt = 0 := by decide
    rw [hz, Int.add_zero]
    exact bv64_toInt_bounds a

theorem rvSubOvSltuXor_zero_right (a : BitVec 64) :
    rvSubOvSltuXor a 0 = 0 := by
  rcases rvSubOvSltuXor_is_bit a 0 with h0 | h1
  · exact h0
  · exfalso
    have hov := (rvSubOvSltuXor_iff a 0).mp h1
    apply hov
    have hz : (0 : BitVec 64).toInt = 0 := by decide
    rw [hz, Int.sub_zero]
    exact bv64_toInt_bounds a

theorem rvMulOvMulhXorSltu_zero_right (a : BitVec 64) :
    rvMulOvMulhXorSltu a 0 = 0 := by
  rcases rvMulOvMulhXorSltu_is_bit a 0 with h0 | h1
  · exact h0
  · exfalso
    have hov := (rvMulOvMulhXorSltu_iff a 0).mp h1
    apply hov
    have hz : (0 : BitVec 64).toInt = 0 := by decide
    rw [hz, Int.mul_zero]
    simp only [InI64, I64_MIN, I64_MAX]
    omega

theorem rvMulOvMulhXorSltu_one_right (a : BitVec 64) :
    rvMulOvMulhXorSltu a 1 = 0 := by
  rcases rvMulOvMulhXorSltu_is_bit a 1 with h0 | h1
  · exact h0
  · exfalso
    have hov := (rvMulOvMulhXorSltu_iff a 1).mp h1
    apply hov
    have h1i : (1 : BitVec 64).toInt = 1 := by decide
    rw [h1i, Int.mul_one]
    exact bv64_toInt_bounds a

/-- Negating via `0 - b` overflows iff `b = INT64_MIN`. -/
theorem rvSubOvSltuXor_zero_left_iff (b : BitVec 64) :
    rvSubOvSltuXor 0 b = 1 ↔ b = INT64_MIN := by
  rw [rvSubOvSltuXor_iff, bv64_eq_int64_min_iff]
  unfold i64SubOverflow InI64
  have hz : (0 : BitVec 64).toInt = 0 := by decide
  have hb := bv64_toInt_bounds b
  rcases hb with ⟨hb1, hb2⟩
  rw [hz]
  simp only [I64_MIN, I64_MAX] at *
  omega

/-- Multiplying by `-1` overflows iff `a = INT64_MIN`. -/
theorem rvMulOvMulhXorSltu_neg_one_iff (a : BitVec 64) :
    rvMulOvMulhXorSltu a (-1) = 1 ↔ a = INT64_MIN := by
  rw [rvMulOvMulhXorSltu_iff, bv64_eq_int64_min_iff]
  unfold i64MulOverflow InI64
  have hm1 : (-1 : BitVec 64).toInt = -1 := by decide
  have ha := bv64_toInt_bounds a
  rcases ha with ⟨ha1, ha2⟩
  rw [hm1]
  simp only [I64_MIN, I64_MAX] at *
  omega

/-- Negative control 1: Naive unsigned carry `sltu (a + b), a` alone is UNSOUND for signed `i64`
    overflow (both false positives like `(-1) + 1` and false negatives like `INT64_MAX + 1`). -/
theorem neg_control_unsigned_carry_not_signed_add_ov :
    (∃ a b : BitVec 64, rvSltu (rvAdd a b) a = 1 ∧ ¬ i64AddOverflow a b) ∧
    (∃ a b : BitVec 64, rvSltu (rvAdd a b) a = 0 ∧ i64AddOverflow a b) := by
  constructor
  · refine ⟨-1, 1, by decide, ?_⟩
    unfold i64AddOverflow InI64 I64_MIN I64_MAX
    decide
  · refine ⟨INT64_MAX, 1, by decide, ?_⟩
    unfold i64AddOverflow InI64 I64_MIN I64_MAX
    decide

/-- Negative control 2: Naive `mulh a b ≠ 0` is UNSOUND for signed `i64` multiply overflow
    (false positive on `(-1) * 1 = -1` where `mulh = -1`, and false negative on `2^62 * 2 = 2^63`
    where `mulh = 0` yet signed overflow occurs). -/
theorem neg_control_mulh_nonzero_unsound :
    (∃ a b : BitVec 64, rvMulh a b ≠ 0 ∧ ¬ i64MulOverflow a b) ∧
    (∃ a b : BitVec 64, rvMulh a b = 0 ∧ i64MulOverflow a b) := by
  constructor
  · refine ⟨-1, 1, by decide, ?_⟩
    unfold i64MulOverflow InI64 I64_MIN I64_MAX
    decide
  · refine ⟨BitVec.ofNat 64 (2 ^ 62), 2, by decide, ?_⟩
    unfold i64MulOverflow InI64 I64_MIN I64_MAX
    decide

/-- Kernel-checked concrete boundary witnesses across add, sub, and mul. -/
theorem rv64_boundary_witnesses :
    rvAddOvSltuXor INT64_MAX 1 = 1 ∧
    rvAddOvSltuXor INT64_MIN (-1) = 1 ∧
    rvAddOvSltuXor INT64_MAX INT64_MIN = 0 ∧
    rvSubOvSltuXor INT64_MIN 1 = 1 ∧
    rvSubOvSltuXor INT64_MAX (-1) = 1 ∧
    rvSubOvSltuXor 0 INT64_MIN = 1 ∧
    rvMulOvMulhXorSltu INT64_MIN (-1) = 1 ∧
    rvMulOvMulhXorSltu INT64_MIN 1 = 0 ∧
    rvMulOvMulhXorSltu (BitVec.ofNat 64 (2 ^ 32)) (BitVec.ofNat 64 (2 ^ 31)) = 1 ∧
    rvMulOvMulhXorSltu (BitVec.ofInt 64 (-(2 ^ 32))) (BitVec.ofNat 64 (2 ^ 31)) = 0 := by
  decide

/-! ## 8. Master End-to-End Soundness Theorem -/

/-- Master W105 RV64 Flagless Signed 64-Bit Overflow Soundness Theorem:
    For all `a b : BitVec 64`, every flagless RISC-V 64 overflow idiom (`sltu`/`xor`/`slt`/`mulh`)
    is biconditionally equivalent to mathematical `i64` overflow, yields the exact mathematical
    `Int` result whenever overflow is `0`, and executes identically through the RV64IM instruction
    sequences `progAddSltuXor`, `progSubSltuXor`, and `progMulMulhXorSltu`. -/
theorem w105_rv64_flagless_overflow_sound (a b : BitVec 64) :
    (rvAddOvSltuXor a b = 1 ↔ i64AddOverflow a b) ∧
    (rvAddOvSltXor a b = 1 ↔ i64AddOverflow a b) ∧
    (rvAddOvXorAnd a b = 1 ↔ i64AddOverflow a b) ∧
    (rvAddOvSltuXor a b = 0 → (rvAdd a b).toInt = a.toInt + b.toInt) ∧
    (rvSubOvSltuXor a b = 1 ↔ i64SubOverflow a b) ∧
    (rvSubOvSltXor a b = 1 ↔ i64SubOverflow a b) ∧
    (rvSubOvXorAnd a b = 1 ↔ i64SubOverflow a b) ∧
    (rvSubOvSltuXor a b = 0 → (rvSub a b).toInt = a.toInt - b.toInt) ∧
    (rvMulOvMulhXorSltu a b = 1 ↔ i64MulOverflow a b) ∧
    (rvMulOvMulhXorSltu a b = 0 → (rvMul a b).toInt = a.toInt * b.toInt) :=
  ⟨ rvAddOvSltuXor_iff a b
  , rvAddOvSltXor_iff a b
  , rvAddOvXorAnd_iff a b
  , rvAdd_exact_of_no_overflow a b
  , rvSubOvSltuXor_iff a b
  , rvSubOvSltXor_iff a b
  , rvSubOvXorAnd_iff a b
  , rvSub_exact_of_no_overflow a b
  , rvMulOvMulhXorSltu_iff a b
  , rvMul_exact_of_no_overflow a b
  ⟩

end W105Rv64FlaglessOverflowSound
