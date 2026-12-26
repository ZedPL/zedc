/-
  CLAUDE_AUDIT N17: ChaCha20 Unrolled Flat-State Quarter-Round & Round-Schedule Equivalence
  Standalone zero-trust Lean 4.36 mechanization for `zed/lib/crypto/chacha20_poly1305.zed`
  (`add32`, `rotl32`, `chacha20_qr`, `chacha20_rounds`, `chacha20_double_round`, `chacha20_block_words`).

  Models and proves:
    1. Spec 32-bit modular arithmetic (`UInt32`) vs. Zed masked `Nat` (`bitAnd(..., 0xFFFF_FFFF)`)
       equivalence (`mask32_eq_mod`, `zedAdd32_eq_specAdd32`, `zedXor32_eq_specXor32`,
       `zedRotl32_eq_specRotl32`), range preservation (`< 2^32`), and full ARX invertibility
       (`specRotr32_specRotl32_inv`, `qr4Inv_qr4`, `qr4_qr4Inv`).
    2. Concrete 16-register flat scalar state (`FlatState`, mirroring N17's 16 scalar loop
       variables `.x0 .. .x15` with zero array rebuilds), array-state isomorphism (`toArray` /
       `ofArray`), and an inductive ARX/permutation IR (`ArxInstr`, `ArxProgram`) with total,
       deterministic operational semantics and frame/non-interference properties.
    3. Quarter-round soundness (`execProg_qrProg_eq_specQrFlat`, `toArray_specQrFlat_eq_specQrArray`),
       disjoint quarter-round commutativity (`specQrFlat_comm`, justifying N17's 4-way interleaved
       column schedule), row-rotation conjugation (`n17OddConjugate_eq_specDiagRound`),
       double-round equivalence (`n17DoubleRound_eq_specDoubleRound`,
       `execProg_n17DoubleRoundProg_eq_spec`), arbitrary `2k`-round and 20-round ChaCha20
       block-word equivalence (`n17BlockWords_eq_specBlockWords`), and round bijectivity
       (`n17DoubleRoundInv_left`).
    4. Executable RFC 8439 §2.1.1, §2.2.1, and §2.3.2 test vector proofs and concrete
       bug-refutation counterexample theorems via `decide`.

  Standalone zero-trust file: no external imports, purely constructive proofs (at most `propext`/`Quot.sound`).
-/

namespace ZedVerify.LibCryptoN17ChaChaQuarterRoundSound

/-! === PART 1: 32-BIT MODULAR ARITHMETIC, MASKED NAT EQUIVALENCE & ARX INVERTIBILITY === -/

/-- Bitmask `0xFFFF_FFFF = 2^32 - 1` used by Zed `add32`, `rotl32`, and `bw`. -/
def U32_MASK : Nat := 0xFFFF_FFFF

/-- Modulus `2^32 = 4294967296` for 32-bit modular arithmetic. -/
def U32_MOD : Nat := 0x1_0000_0000

/-- Zed masked 32-bit projection `bitAnd(n, 0xFFFF_FFFF)`. -/
def mask32 (n : Nat) : Nat := n &&& U32_MASK

/-- Zed `add32(a, b) = bitAnd(a + b, 0xFFFF_FFFF)`. -/
def zedAdd32 (a b : Nat) : Nat := mask32 (a + b)

/-- Zed `bitXor(a, b)` masked to 32 bits. -/
def zedXor32 (a b : Nat) : Nat := mask32 (a ^^^ b)

/-- Zed `rotl32(x, r) = bitAnd(bitOr(shl(x, r), shr(x, 32 - r)), 0xFFFF_FFFF)`. -/
def zedRotl32 (x r : Nat) : Nat :=
  mask32 ((x <<< r) ||| (x >>> (32 - r)))

/-- Spec 32-bit modular addition on `UInt32`. -/
def specAdd32 (a b : UInt32) : UInt32 := a + b

/-- Spec 32-bit XOR on `UInt32`. -/
def specXor32 (a b : UInt32) : UInt32 := a ^^^ b

/-- Spec 32-bit left rotation on `UInt32` for `1 ≤ r ≤ 31`. -/
def specRotl32 (x : UInt32) (r : UInt32) : UInt32 :=
  (x <<< r) ||| (x >>> (32 - r))

/-- Spec 32-bit right rotation on `UInt32` for `1 ≤ r ≤ 31`. -/
def specRotr32 (x : UInt32) (r : UInt32) : UInt32 :=
  (x >>> r) ||| (x <<< (32 - r))

private theorem ite_eq_true_rfl {α : Type} (a b : α) : (if true = true then a else b) = a := rfl
private theorem ite_eq_false_rfl {α : Type} (a b : α) : (if false = true then a else b) = b := rfl

theorem u32_mask_eq_two_pow_sub_one : U32_MASK = 2 ^ 32 - 1 := by
  decide

theorem u32_mod_eq_two_pow : U32_MOD = 2 ^ 32 := by
  decide

private theorem u32_eq_of_toNat_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u32_ofNat_toNat_lt (r : Nat) (hr : r < 2 ^ 32) :
    (UInt32.ofNat r).toNat = r := by
  rw [UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt hr

private theorem u32_mask_testBit_lt : ∀ i : Fin 32, U32_MASK.testBit i.val = true := by
  decide

private theorem u32_mask_testBit (i : Nat) : U32_MASK.testBit i = decide (i < 32) := by
  if hi : i < 32 then
    rw [decide_eq_true hi]
    exact u32_mask_testBit_lt ⟨i, hi⟩
  else
    rw [decide_eq_false hi]
    have hge : 32 ≤ i := Nat.le_of_not_lt hi
    have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : U32_MASK < 2 ^ 32) hpow)

/-- Masking a `Nat` with `0xFFFF_FFFF` is identical to reduction modulo `2^32`. -/
theorem mask32_eq_mod (n : Nat) : mask32 n = n % 2 ^ 32 := by
  unfold mask32
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, u32_mask_testBit, Nat.testBit_mod_two_pow, Bool.and_comm]

/-- Every `mask32` result is strictly below `2^32`. -/
theorem mask32_lt_mod (n : Nat) : mask32 n < U32_MOD := by
  rw [mask32_eq_mod, u32_mod_eq_two_pow]
  exact Nat.mod_lt n (by decide)

theorem zedAdd32_lt_mod (a b : Nat) : zedAdd32 a b < U32_MOD :=
  mask32_lt_mod (a + b)

theorem zedXor32_lt_mod (a b : Nat) : zedXor32 a b < U32_MOD :=
  mask32_lt_mod (a ^^^ b)

theorem zedRotl32_lt_mod (x r : Nat) : zedRotl32 x r < U32_MOD :=
  mask32_lt_mod ((x <<< r) ||| (x >>> (32 - r)))

/-- Zed `add32` on `UInt32` operands equals spec 32-bit modular addition. -/
theorem zedAdd32_eq_specAdd32 (a b : UInt32) :
    zedAdd32 a.toNat b.toNat = (specAdd32 a b).toNat := by
  unfold zedAdd32 specAdd32
  rw [mask32_eq_mod, UInt32.toNat_add]

/-- Zed `bitXor` masked to 32 bits equals spec `UInt32` XOR. -/
theorem zedXor32_eq_specXor32 (a b : UInt32) :
    zedXor32 a.toNat b.toNat = (specXor32 a b).toNat := by
  unfold zedXor32 specXor32
  rw [mask32_eq_mod, UInt32.toNat_xor]
  exact Nat.mod_eq_of_lt (UInt32.toNat_lt_size (a ^^^ b))

private theorem rot_sub_lt32 {r : Nat} (hr1 : 1 ≤ r) : 32 - r < 32 :=
  Nat.sub_lt (by decide) hr1

private theorem rot_lt_pow32 {r : Nat} (hr2 : r ≤ 31) : r < 2 ^ 32 :=
  Nat.lt_of_le_of_lt hr2 (by decide)

/-- Zed `rotl32` on `UInt32` operands equals spec `UInt32` left rotation for `1 ≤ r ≤ 31`. -/
theorem zedRotl32_eq_specRotl32 (x : UInt32) (r : Nat) (hr1 : 1 ≤ r) (hr2 : r ≤ 31) :
    zedRotl32 x.toNat r = (specRotl32 x (UInt32.ofNat r)).toNat := by
  have hr_lt32 : r < 32 := Nat.lt_of_le_of_lt hr2 (by decide)
  have hsub_lt32 : 32 - r < 32 := rot_sub_lt32 hr1
  have hr_toNat : (UInt32.ofNat r).toNat = r := u32_ofNat_toNat_lt r (rot_lt_pow32 hr2)
  have h32 : (32 : UInt32).toNat = 32 := by decide
  have hr_mod : (UInt32.ofNat r).toNat % 32 = r := by
    rw [hr_toNat]
    exact Nat.mod_eq_of_lt hr_lt32
  have hsub_mod : (32 - UInt32.ofNat r).toNat % 32 = 32 - r := by
    rw [UInt32.toNat_sub_of_le]
    · rw [hr_toNat, h32]
      exact Nat.mod_eq_of_lt hsub_lt32
    · rw [UInt32.le_iff_toNat_le, hr_toNat, h32]
      exact Nat.le_of_lt hr_lt32
  have hshl : (x <<< UInt32.ofNat r).toNat = (x.toNat <<< r) % 2 ^ 32 := by
    rw [UInt32.toNat_shiftLeft, hr_mod]
  have hshr : (x >>> (32 - UInt32.ofNat r)).toNat = x.toNat >>> (32 - r) := by
    rw [UInt32.toNat_shiftRight, hsub_mod]
  unfold zedRotl32 specRotl32
  rw [mask32_eq_mod, UInt32.toNat_or, hshl, hshr]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_or, Nat.testBit_mod_two_pow]
  if hi : i < 32 then
    simp [hi]
  else
    simp [hi]
    have hge : 32 ≤ 32 - r + i := Nat.le_trans (Nat.le_of_not_lt hi) (Nat.le_add_left i (32 - r))
    have hpow : 2 ^ 32 ≤ 2 ^ (32 - r + i) := Nat.pow_le_pow_right (by decide) hge
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt32.toNat_lt_size x) hpow)

/-- Bitwise characterization of `specRotl32` on bit `i < 32`. -/
theorem testBit_specRotl32 (x : UInt32) (r : Nat) (hr1 : 1 ≤ r) (hr2 : r ≤ 31)
    (i : Nat) (hi : i < 32) :
    (specRotl32 x (UInt32.ofNat r)).toNat.testBit i =
      if i < r then x.toNat.testBit (i + (32 - r)) else x.toNat.testBit (i - r) := by
  rw [← zedRotl32_eq_specRotl32 x r hr1 hr2]
  unfold zedRotl32
  rw [mask32_eq_mod, Nat.testBit_mod_two_pow]
  simp only [hi, decide_true, Bool.true_and]
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  have hx : x.toNat < 2 ^ 32 := UInt32.toNat_lt_size x
  if hir : i < r then
    have hge : ¬ (r ≤ i) := Nat.not_le_of_gt hir
    simp [hir, hge, Nat.add_comm]
  else
    have hge : r ≤ i := Nat.le_of_not_lt hir
    have hr_le32 : r ≤ 32 := Nat.le_trans hr2 (by decide)
    have hhi : 32 ≤ (32 - r) + i := by
      have h1 : (32 - r) + r ≤ (32 - r) + i := Nat.add_le_add_left hge (32 - r)
      rwa [Nat.sub_add_cancel hr_le32] at h1
    have hzero : x.toNat.testBit ((32 - r) + i) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hhi))
    simp [hir, hge, hzero]

/-- `specRotr32 x r` equals `specRotl32 x (32 - r)` for `1 ≤ r ≤ 31`. -/
theorem specRotr32_eq_specRotl32_sub (x : UInt32) (r : Nat) (hr1 : 1 ≤ r) (hr2 : r ≤ 31) :
    specRotr32 x (UInt32.ofNat r) = specRotl32 x (UInt32.ofNat (32 - r)) := by
  have h32 : (32 : UInt32).toNat = 32 := by decide
  have hr_le32 : r ≤ 32 := Nat.le_trans hr2 (by decide)
  have hsub_le32 : 32 - r ≤ 32 := Nat.sub_le 32 r
  have hr_toNat : (UInt32.ofNat r).toNat = r := u32_ofNat_toNat_lt r (rot_lt_pow32 hr2)
  have hsub_toNat : (UInt32.ofNat (32 - r)).toNat = 32 - r :=
    u32_ofNat_toNat_lt (32 - r) (Nat.lt_trans (rot_sub_lt32 hr1) (by decide))
  have h1 : (32 : UInt32) - UInt32.ofNat r = UInt32.ofNat (32 - r) := by
    apply u32_eq_of_toNat_eq
    rw [UInt32.toNat_sub_of_le]
    · rw [h32, hr_toNat, hsub_toNat]
    · rw [UInt32.le_iff_toNat_le, h32, hr_toNat]; exact hr_le32
  have h2 : (32 : UInt32) - UInt32.ofNat (32 - r) = UInt32.ofNat r := by
    apply u32_eq_of_toNat_eq
    rw [UInt32.toNat_sub_of_le]
    · rw [h32, hr_toNat, hsub_toNat]
      exact Nat.sub_sub_self hr_le32
    · rw [UInt32.le_iff_toNat_le, h32, hsub_toNat]; exact hsub_le32
  unfold specRotr32 specRotl32
  rw [h1, h2]
  apply u32_eq_of_toNat_eq
  rw [UInt32.toNat_or, UInt32.toNat_or, Nat.or_comm]

/-- Right rotation by `r` is the exact left inverse of left rotation by `r` (`1 ≤ r ≤ 31`). -/
theorem specRotr32_specRotl32_inv (x : UInt32) (r : Nat) (hr1 : 1 ≤ r) (hr2 : r ≤ 31) :
    specRotr32 (specRotl32 x (UInt32.ofNat r)) (UInt32.ofNat r) = x := by
  have hr_le32 : r ≤ 32 := Nat.le_trans hr2 (by decide)
  have hsub1 : 1 ≤ 32 - r := Nat.le_sub_of_add_le (Nat.add_le_add_left hr2 1)
  have hsub2 : 32 - r ≤ 31 := Nat.le_pred_of_lt (rot_sub_lt32 hr1)
  have hsub_sub : 32 - (32 - r) = r := Nat.sub_sub_self hr_le32
  rw [specRotr32_eq_specRotl32_sub _ r hr1 hr2]
  apply u32_eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  if hi : i < 32 then
    rw [testBit_specRotl32 _ (32 - r) hsub1 hsub2 i hi]
    if h1 : i < 32 - r then
      simp only [h1, ↓reduceIte, hsub_sub]
      have hidx : i + r < 32 := by
        have hlt : i + r < (32 - r) + r := Nat.add_lt_add_right h1 r
        rwa [Nat.sub_add_cancel hr_le32] at hlt
      rw [testBit_specRotl32 x r hr1 hr2 (i + r) hidx]
      have h2 : ¬ (i + r < r) := Nat.not_lt_of_ge (Nat.le_add_left r i)
      simp only [h2, ↓reduceIte, Nat.add_sub_cancel]
    else
      simp only [h1, ↓reduceIte]
      have hge1 : 32 - r ≤ i := Nat.le_of_not_lt h1
      have hidx : i - (32 - r) < 32 := Nat.lt_of_le_of_lt (Nat.sub_le i (32 - r)) hi
      rw [testBit_specRotl32 x r hr1 hr2 (i - (32 - r)) hidx]
      have h2 : i - (32 - r) < r := by
        have hlt : i - (32 - r) < 32 - (32 - r) := Nat.sub_lt_sub_right hge1 hi
        rwa [hsub_sub] at hlt
      simp only [h2, ↓reduceIte, Nat.sub_add_cancel hge1]
  else
    have hge : 32 ≤ i := Nat.le_of_not_lt hi
    have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
    have hlhs : (specRotl32 (specRotl32 x (UInt32.ofNat r)) (UInt32.ofNat (32 - r))).toNat < 2 ^ 32 :=
      UInt32.toNat_lt_size _
    have hrhs : x.toNat < 2 ^ 32 := UInt32.toNat_lt_size x
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlhs hpow)]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hrhs hpow)]

/-- Left rotation by `r` is the exact left inverse of right rotation by `r` (`1 ≤ r ≤ 31`). -/
theorem specRotl32_specRotr32_inv (x : UInt32) (r : Nat) (hr1 : 1 ≤ r) (hr2 : r ≤ 31) :
    specRotl32 (specRotr32 x (UInt32.ofNat r)) (UInt32.ofNat r) = x := by
  have hr_le32 : r ≤ 32 := Nat.le_trans hr2 (by decide)
  have hsub1 : 1 ≤ 32 - r := Nat.le_sub_of_add_le (Nat.add_le_add_left hr2 1)
  have hsub2 : 32 - r ≤ 31 := Nat.le_pred_of_lt (rot_sub_lt32 hr1)
  have h := specRotr32_specRotl32_inv x (32 - r) hsub1 hsub2
  rw [specRotr32_eq_specRotl32_sub _ (32 - r) hsub1 hsub2] at h
  rw [Nat.sub_sub_self hr_le32] at h
  rw [specRotr32_eq_specRotl32_sub x r hr1 hr2]
  exact h

/-- `UInt32` modular addition/subtraction cancellation. -/
theorem u32_add_sub_cancel (a b : UInt32) : (a + b) - b = a := by
  apply UInt32.eq_of_toBitVec_eq
  simp

theorem u32_sub_add_cancel (a b : UInt32) : (a - b) + b = a := by
  apply UInt32.eq_of_toBitVec_eq
  simp

/-- `UInt32` XOR self-cancellation. -/
theorem u32_xor_cancel (a b : UInt32) : (a ^^^ b) ^^^ b = a := by
  apply UInt32.eq_of_toBitVec_eq
  simp [BitVec.xor_assoc]

/-- RFC 8439 §2.1 4-word ChaCha20 quarter-round over `UInt32`. -/
def qr4 (a0 b0 c0 d0 : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a1 := specAdd32 a0 b0
  let d1 := specRotl32 (specXor32 d0 a1) 16
  let c1 := specAdd32 c0 d1
  let b1 := specRotl32 (specXor32 b0 c1) 12
  let a2 := specAdd32 a1 b1
  let d2 := specRotl32 (specXor32 d1 a2) 8
  let c2 := specAdd32 c1 d2
  let b2 := specRotl32 (specXor32 b1 c2) 7
  (a2, b2, c2, d2)

/-- Exact algebraic inverse of the RFC 8439 §2.1 ChaCha20 quarter-round. -/
def qr4Inv (a2 b2 c2 d2 : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let b1 := specXor32 (specRotr32 b2 7) c2
  let c1 := c2 - d2
  let d1 := specXor32 (specRotr32 d2 8) a2
  let a1 := a2 - b1
  let b0 := specXor32 (specRotr32 b1 12) c1
  let c0 := c1 - d1
  let d0 := specXor32 (specRotr32 d1 16) a1
  let a0 := a1 - b0
  (a0, b0, c0, d0)

/-- Left-invertibility of `qr4` (proving `qr4` is injective on all `UInt32^4`). -/
theorem qr4Inv_qr4 (a b c d : UInt32) :
    let (a', b', c', d') := qr4 a b c d
    qr4Inv a' b' c' d' = (a, b, c, d) := by
  dsimp only [qr4, qr4Inv, specAdd32, specXor32]
  have h7 : specRotr32 (specRotl32 (((specRotl32 (b ^^^ (c + specRotl32 (d ^^^ (a + b)) 16)) 12) ^^^
      ((c + specRotl32 (d ^^^ (a + b)) 16) +
        specRotl32 ((specRotl32 (d ^^^ (a + b)) 16) ^^^
          ((a + b) + specRotl32 (b ^^^ (c + specRotl32 (d ^^^ (a + b)) 16)) 12)) 8))) 7) 7 =
      (specRotl32 (b ^^^ (c + specRotl32 (d ^^^ (a + b)) 16)) 12) ^^^
      ((c + specRotl32 (d ^^^ (a + b)) 16) +
        specRotl32 ((specRotl32 (d ^^^ (a + b)) 16) ^^^
          ((a + b) + specRotl32 (b ^^^ (c + specRotl32 (d ^^^ (a + b)) 16)) 12)) 8) :=
    specRotr32_specRotl32_inv _ 7 (by decide) (by decide)
  rw [h7, u32_xor_cancel, u32_add_sub_cancel]
  have h8 : specRotr32 (specRotl32 ((specRotl32 (d ^^^ (a + b)) 16) ^^^
      ((a + b) + specRotl32 (b ^^^ (c + specRotl32 (d ^^^ (a + b)) 16)) 12)) 8) 8 =
      (specRotl32 (d ^^^ (a + b)) 16) ^^^
      ((a + b) + specRotl32 (b ^^^ (c + specRotl32 (d ^^^ (a + b)) 16)) 12) :=
    specRotr32_specRotl32_inv _ 8 (by decide) (by decide)
  rw [h8, u32_xor_cancel, u32_add_sub_cancel]
  have h12 : specRotr32 (specRotl32 (b ^^^ (c + specRotl32 (d ^^^ (a + b)) 16)) 12) 12 =
      b ^^^ (c + specRotl32 (d ^^^ (a + b)) 16) :=
    specRotr32_specRotl32_inv _ 12 (by decide) (by decide)
  rw [h12, u32_xor_cancel, u32_add_sub_cancel]
  have h16 : specRotr32 (specRotl32 (d ^^^ (a + b)) 16) 16 = d ^^^ (a + b) :=
    specRotr32_specRotl32_inv _ 16 (by decide) (by decide)
  rw [h16, u32_xor_cancel, u32_add_sub_cancel]

/-- Right-invertibility of `qr4` (proving `qr4` is surjective on all `UInt32^4`). -/
theorem qr4_qr4Inv (a b c d : UInt32) :
    let (a0, b0, c0, d0) := qr4Inv a b c d
    qr4 a0 b0 c0 d0 = (a, b, c, d) := by
  dsimp only [qr4, qr4Inv, specAdd32, specXor32]
  rw [u32_sub_add_cancel, u32_xor_cancel]
  have h16 : specRotl32 (specRotr32 (specRotr32 d 8 ^^^ a) 16) 16 = specRotr32 d 8 ^^^ a :=
    specRotl32_specRotr32_inv _ 16 (by decide) (by decide)
  rw [h16, u32_sub_add_cancel, u32_xor_cancel]
  have h12 : specRotl32 (specRotr32 (specRotr32 b 7 ^^^ c) 12) 12 = specRotr32 b 7 ^^^ c :=
    specRotl32_specRotr32_inv _ 12 (by decide) (by decide)
  rw [h12, u32_sub_add_cancel, u32_xor_cancel]
  have h8 : specRotl32 (specRotr32 d 8) 8 = d :=
    specRotl32_specRotr32_inv _ 8 (by decide) (by decide)
  rw [h8, u32_sub_add_cancel, u32_xor_cancel]
  have h7 : specRotl32 (specRotr32 b 7) 7 = b :=
    specRotl32_specRotr32_inv _ 7 (by decide) (by decide)
  rw [h7]

/-- Zed masked-`Nat` quarter-round matching `chacha20_qr` lines 113–120 verbatim. -/
def zedQr4 (a0 b0 c0 d0 : Nat) : Nat × Nat × Nat × Nat :=
  let a1 := zedAdd32 a0 b0
  let d1 := zedRotl32 (zedXor32 d0 a1) 16
  let c1 := zedAdd32 c0 d1
  let b1 := zedRotl32 (zedXor32 b0 c1) 12
  let a2 := zedAdd32 a1 b1
  let d2 := zedRotl32 (zedXor32 d1 a2) 8
  let c2 := zedAdd32 c1 d2
  let b2 := zedRotl32 (zedXor32 b1 c2) 7
  (a2, b2, c2, d2)

/-- Exact equivalence between Zed's masked-`Nat` `zedQr4` and RFC 8439 `UInt32` `qr4`. -/
theorem zedQr4_eq_qr4 (a b c d : UInt32) :
    zedQr4 a.toNat b.toNat c.toNat d.toNat =
      let (a', b', c', d') := qr4 a b c d
      (a'.toNat, b'.toNat, c'.toNat, d'.toNat) := by
  dsimp only [zedQr4, qr4]
  rw [zedAdd32_eq_specAdd32]
  rw [zedXor32_eq_specXor32]
  rw [zedRotl32_eq_specRotl32 _ 16 (by decide) (by decide)]
  rw [zedAdd32_eq_specAdd32]
  rw [zedXor32_eq_specXor32]
  rw [zedRotl32_eq_specRotl32 _ 12 (by decide) (by decide)]
  rw [zedAdd32_eq_specAdd32]
  rw [zedXor32_eq_specXor32]
  rw [zedRotl32_eq_specRotl32 _ 8 (by decide) (by decide)]
  rw [zedAdd32_eq_specAdd32]
  rw [zedXor32_eq_specXor32]
  rw [zedRotl32_eq_specRotl32 _ 7 (by decide) (by decide)]
  rfl

/-! === PART 2: FLAT-STATE SCALAR MODEL, ARRAY ISOMORPHISM & ARX IR === -/

/-- The 16 scalar register slots of the ChaCha20 4×4 matrix (`x0 .. x15`). -/
inductive Reg16 where
  | x0 | x1 | x2 | x3
  | x4 | x5 | x6 | x7
  | x8 | x9 | x10 | x11
  | x12 | x13 | x14 | x15
deriving DecidableEq, Repr

/-- Convert `Reg16` to `Fin 16`. -/
def Reg16.toFin : Reg16 → Fin 16
  | .x0 => ⟨0, by decide⟩   | .x1 => ⟨1, by decide⟩
  | .x2 => ⟨2, by decide⟩   | .x3 => ⟨3, by decide⟩
  | .x4 => ⟨4, by decide⟩   | .x5 => ⟨5, by decide⟩
  | .x6 => ⟨6, by decide⟩   | .x7 => ⟨7, by decide⟩
  | .x8 => ⟨8, by decide⟩   | .x9 => ⟨9, by decide⟩
  | .x10 => ⟨10, by decide⟩ | .x11 => ⟨11, by decide⟩
  | .x12 => ⟨12, by decide⟩ | .x13 => ⟨13, by decide⟩
  | .x14 => ⟨14, by decide⟩ | .x15 => ⟨15, by decide⟩

/-- Convert `Fin 16` back to `Reg16`. -/
def Reg16.ofFin : Fin 16 → Reg16
  | ⟨0, _⟩ => .x0   | ⟨1, _⟩ => .x1   | ⟨2, _⟩ => .x2   | ⟨3, _⟩ => .x3
  | ⟨4, _⟩ => .x4   | ⟨5, _⟩ => .x5   | ⟨6, _⟩ => .x6   | ⟨7, _⟩ => .x7
  | ⟨8, _⟩ => .x8   | ⟨9, _⟩ => .x9   | ⟨10, _⟩ => .x10 | ⟨11, _⟩ => .x11
  | ⟨12, _⟩ => .x12 | ⟨13, _⟩ => .x13 | ⟨14, _⟩ => .x14 | ⟨15, _⟩ => .x15
  | ⟨n + 16, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 16 n))

theorem Reg16.ofFin_toFin (r : Reg16) : Reg16.ofFin r.toFin = r := by
  cases r <;> rfl

theorem Reg16.toFin_ofFin (i : Fin 16) : (Reg16.ofFin i).toFin = i := by
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩
  | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩
  | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩
  | ⟨12, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩ => rfl
  | ⟨n + 16, h⟩ => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 16 n))

/-- Flat 16-word scalar ChaCha20 state mirroring N17's 16 loop variables `.x0 .. .x15`. -/
structure FlatState where
  x0  : UInt32
  x1  : UInt32
  x2  : UInt32
  x3  : UInt32
  x4  : UInt32
  x5  : UInt32
  x6  : UInt32
  x7  : UInt32
  x8  : UInt32
  x9  : UInt32
  x10 : UInt32
  x11 : UInt32
  x12 : UInt32
  x13 : UInt32
  x14 : UInt32
  x15 : UInt32
deriving DecidableEq, Repr

/-- Read one register from a `FlatState`. -/
def FlatState.get (st : FlatState) : Reg16 → UInt32
  | .x0 => st.x0   | .x1 => st.x1   | .x2 => st.x2   | .x3 => st.x3
  | .x4 => st.x4   | .x5 => st.x5   | .x6 => st.x6   | .x7 => st.x7
  | .x8 => st.x8   | .x9 => st.x9   | .x10 => st.x10 | .x11 => st.x11
  | .x12 => st.x12 | .x13 => st.x13 | .x14 => st.x14 | .x15 => st.x15

/-- Functional update of a single register in a `FlatState`. -/
def FlatState.set (st : FlatState) (r : Reg16) (v : UInt32) : FlatState :=
  match r with
  | .x0 => { st with x0 := v }   | .x1 => { st with x1 := v }
  | .x2 => { st with x2 := v }   | .x3 => { st with x3 := v }
  | .x4 => { st with x4 := v }   | .x5 => { st with x5 := v }
  | .x6 => { st with x6 := v }   | .x7 => { st with x7 := v }
  | .x8 => { st with x8 := v }   | .x9 => { st with x9 := v }
  | .x10 => { st with x10 := v } | .x11 => { st with x11 := v }
  | .x12 => { st with x12 := v } | .x13 => { st with x13 := v }
  | .x14 => { st with x14 := v } | .x15 => { st with x15 := v }

/-- Read-after-write on the same register. -/
theorem FlatState.get_set_same (st : FlatState) (r : Reg16) (v : UInt32) :
    (st.set r v).get r = v := by
  cases r <;> rfl

/-- Read-after-write frame property on distinct registers. -/
theorem FlatState.get_set_ne (st : FlatState) (r1 r2 : Reg16) (v : UInt32) (hne : r1 ≠ r2) :
    (st.set r1 v).get r2 = st.get r2 := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl hne | rfl

/-- Extensionality for `FlatState`. -/
theorem FlatState.ext {s1 s2 : FlatState} (h : ∀ r : Reg16, s1.get r = s2.get r) : s1 = s2 := by
  cases s1; cases s2
  have h0 := h .x0; have h1 := h .x1; have h2 := h .x2; have h3 := h .x3
  have h4 := h .x4; have h5 := h .x5; have h6 := h .x6; have h7 := h .x7
  have h8 := h .x8; have h9 := h .x9; have h10 := h .x10; have h11 := h .x11
  have h12 := h .x12; have h13 := h .x13; have h14 := h .x14; have h15 := h .x15
  simp only [FlatState.get] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  rfl

/-- Array view of a 16-word ChaCha20 state (`Fin 16 → UInt32`), modeling `chacha20_qr`'s `[U32]`. -/
abbrev ArrayState := Fin 16 → UInt32

def FlatState.toArray (st : FlatState) : ArrayState :=
  fun i => st.get (Reg16.ofFin i)

def FlatState.ofArray (arr : ArrayState) : FlatState where
  x0 := arr ⟨0, by decide⟩   ; x1 := arr ⟨1, by decide⟩
  x2 := arr ⟨2, by decide⟩   ; x3 := arr ⟨3, by decide⟩
  x4 := arr ⟨4, by decide⟩   ; x5 := arr ⟨5, by decide⟩
  x6 := arr ⟨6, by decide⟩   ; x7 := arr ⟨7, by decide⟩
  x8 := arr ⟨8, by decide⟩   ; x9 := arr ⟨9, by decide⟩
  x10 := arr ⟨10, by decide⟩ ; x11 := arr ⟨11, by decide⟩
  x12 := arr ⟨12, by decide⟩ ; x13 := arr ⟨13, by decide⟩
  x14 := arr ⟨14, by decide⟩ ; x15 := arr ⟨15, by decide⟩

theorem FlatState.ofArray_toArray (st : FlatState) :
    FlatState.ofArray st.toArray = st := by
  cases st; rfl

theorem FlatState.toArray_ofArray (arr : ArrayState) (i : Fin 16) :
    (FlatState.ofArray arr).toArray i = arr i := by
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩
  | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩
  | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩
  | ⟨12, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩ => rfl
  | ⟨n + 16, h⟩ => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 16 n))

/-- Row-rotation direction in N17's `chacha20_rounds` (lines 166–172):
    - `toDiag` (even round `r % 2 == 0`): shifts row 1 left by 1, row 2 by 2, row 3 by 3
    - `fromDiag` (odd round `r % 2 == 1`): shifts row 1 right by 1, row 2 by 2, row 3 by 3 -/
inductive PermDir where
  | toDiag
  | fromDiag
deriving DecidableEq, Repr

/-- Apply the N17 row-rotation permutation to a `FlatState`. -/
def permuteRows (dir : PermDir) (st : FlatState) : FlatState :=
  match dir with
  | .toDiag =>
    { x0 := st.x0,  x1 := st.x1,  x2 := st.x2,  x3 := st.x3,
      x4 := st.x5,  x5 := st.x6,  x6 := st.x7,  x7 := st.x4,
      x8 := st.x10, x9 := st.x11, x10 := st.x8, x11 := st.x9,
      x12 := st.x15, x13 := st.x12, x14 := st.x13, x15 := st.x14 }
  | .fromDiag =>
    { x0 := st.x0,  x1 := st.x1,  x2 := st.x2,  x3 := st.x3,
      x4 := st.x7,  x5 := st.x4,  x6 := st.x5,  x7 := st.x6,
      x8 := st.x10, x9 := st.x11, x10 := st.x8, x11 := st.x9,
      x12 := st.x13, x13 := st.x14, x14 := st.x15, x15 := st.x12 }

/-- Even and odd row rotations are exact mutual inverses. -/
theorem permuteRows_fromDiag_toDiag (st : FlatState) :
    permuteRows .fromDiag (permuteRows .toDiag st) = st := by
  cases st; rfl

theorem permuteRows_toDiag_fromDiag (st : FlatState) :
    permuteRows .toDiag (permuteRows .fromDiag st) = st := by
  cases st; rfl

/-- Concrete inductive ARX + row-permutation IR for flat-state ChaCha20 rounds. -/
inductive ArxInstr where
  | addAssign     (dst src : Reg16)
  | xorRotlAssign (dst src : Reg16) (rot : UInt32)
  | permute       (dir : PermDir)
deriving DecidableEq, Repr

abbrev ArxProgram := List ArxInstr

/-- Total single-step operational semantics of `ArxInstr` on `FlatState`. -/
def execInstr (ins : ArxInstr) (st : FlatState) : FlatState :=
  match ins with
  | .addAssign dst src =>
    st.set dst (specAdd32 (st.get dst) (st.get src))
  | .xorRotlAssign dst src rot =>
    st.set dst (specRotl32 (specXor32 (st.get dst) (st.get src)) rot)
  | .permute dir =>
    permuteRows dir st

/-- Total big-step operational semantics of an `ArxProgram`. -/
def execProg : ArxProgram → FlatState → FlatState
  | [], st => st
  | ins :: rest, st => execProg rest (execInstr ins st)

/-- Program composition law (`execProg (p1 ++ p2) st = execProg p2 (execProg p1 st)`). -/
theorem execProg_append (p1 p2 : ArxProgram) (st : FlatState) :
    execProg (p1 ++ p2) st = execProg p2 (execProg p1 st) := by
  induction p1 generalizing st with
  | nil => rfl
  | cons ins rest ih =>
    simp only [List.cons_append, execProg]
    exact ih (execInstr ins st)

/-- Frame property for `addAssign`: untouched registers are preserved. -/
theorem execInstr_addAssign_frame (dst src r : Reg16) (st : FlatState) (hne : dst ≠ r) :
    (execInstr (.addAssign dst src) st).get r = st.get r :=
  FlatState.get_set_ne st dst r _ hne

/-- Frame property for `xorRotlAssign`: untouched registers are preserved. -/
theorem execInstr_xorRotlAssign_frame (dst src r : Reg16) (rot : UInt32) (st : FlatState)
    (hne : dst ≠ r) :
    (execInstr (.xorRotlAssign dst src rot) st).get r = st.get r :=
  FlatState.get_set_ne st dst r _ hne

/-- The 8-instruction RFC 8439 §2.1 quarter-round IR program on `(a, b, c, d)`. -/
def qrProg (a b c d : Reg16) : ArxProgram :=
  [ .addAssign a b,
    .xorRotlAssign d a 16,
    .addAssign c d,
    .xorRotlAssign b c 12,
    .addAssign a b,
    .xorRotlAssign d a 8,
    .addAssign c d,
    .xorRotlAssign b c 7 ]

/-- Spec array-based quarter-round mirroring `chacha20_qr` lines 121–125. -/
def specQrArray (arr : ArrayState) (ia ib ic id : Fin 16) : ArrayState :=
  let (a2, b2, c2, d2) := qr4 (arr ia) (arr ib) (arr ic) (arr id)
  fun k =>
    if k = ia then a2
    else if k = ib then b2
    else if k = ic then c2
    else if k = id then d2
    else arr k

/-- Spec flat-state quarter-round updating `(a, b, c, d)` and leaving the other 12 words fixed. -/
def specQrFlat (st : FlatState) (a b c d : Reg16) : FlatState :=
  let (a2, b2, c2, d2) := qr4 (st.get a) (st.get b) (st.get c) (st.get d)
  (((st.set a a2).set b b2).set c c2).set d d2

/-- Pairwise distinctness predicate for the 4 register arguments of a quarter-round. -/
abbrev Distinct4 (a b c d : Reg16) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

/-- **Quarter-Round IR Soundness**: For any 4 distinct registers `(a, b, c, d)`,
    executing `qrProg a b c d` produces the exact same `FlatState` as `specQrFlat`. -/
theorem execProg_qrProg_eq_specQrFlat (st : FlatState) (a b c d : Reg16)
    (hdist : Distinct4 a b c d) :
    execProg (qrProg a b c d) st = specQrFlat st a b c d := by
  rcases hdist with ⟨hab, hac, had, hbc, hbd, hcd⟩
  have hba : b ≠ a := hab.symm
  have hca : c ≠ a := hac.symm
  have hda : d ≠ a := had.symm
  have hcb : c ≠ b := hbc.symm
  have hdb : d ≠ b := hbd.symm
  have hdc : d ≠ c := hcd.symm
  apply FlatState.ext
  intro r
  dsimp only [qrProg, execProg, execInstr, specQrFlat, qr4]
  simp only [FlatState.get_set_same,
    FlatState.get_set_ne _ a b _ hab, FlatState.get_set_ne _ a c _ hac,
    FlatState.get_set_ne _ a d _ had, FlatState.get_set_ne _ b a _ hba,
    FlatState.get_set_ne _ b c _ hbc, FlatState.get_set_ne _ b d _ hbd,
    FlatState.get_set_ne _ c a _ hca, FlatState.get_set_ne _ c b _ hcb,
    FlatState.get_set_ne _ c d _ hcd, FlatState.get_set_ne _ d a _ hda,
    FlatState.get_set_ne _ d b _ hdb, FlatState.get_set_ne _ d c _ hdc]
  if hrd : d = r then
    subst hrd
    simp only [FlatState.get_set_same,
      FlatState.get_set_ne _ b d _ hbd, FlatState.get_set_ne _ c d _ hcd]
  else if hrc : c = r then
    subst hrc
    simp only [FlatState.get_set_same,
      FlatState.get_set_ne _ d c _ hdc, FlatState.get_set_ne _ b c _ hbc]
  else if hrb : b = r then
    subst hrb
    simp only [FlatState.get_set_same,
      FlatState.get_set_ne _ d b _ hdb, FlatState.get_set_ne _ c b _ hcb]
  else if hra : a = r then
    subst hra
    simp only [FlatState.get_set_same,
      FlatState.get_set_ne _ d a _ hda, FlatState.get_set_ne _ c a _ hca,
      FlatState.get_set_ne _ b a _ hba]
  else
    simp only [
      FlatState.get_set_ne _ d r _ hrd, FlatState.get_set_ne _ c r _ hrc,
      FlatState.get_set_ne _ b r _ hrb, FlatState.get_set_ne _ a r _ hra]

/-- **Flat-State vs. Array-State Quarter-Round Isomorphism**:
    `toArray (specQrFlat st a b c d)` agrees pointwise with `specQrArray st.toArray`
    whenever `(a, b, c, d)` are pairwise distinct. -/
theorem toArray_specQrFlat_eq_specQrArray (st : FlatState) (a b c d : Reg16)
    (hdist : Distinct4 a b c d) (k : Fin 16) :
    (specQrFlat st a b c d).toArray k =
      specQrArray st.toArray a.toFin b.toFin c.toFin d.toFin k := by
  rcases hdist with ⟨hab, hac, had, hbc, hbd, hcd⟩
  unfold FlatState.toArray specQrFlat specQrArray
  simp only [Reg16.ofFin_toFin]
  have hiff : ∀ x : Reg16, k = x.toFin ↔ Reg16.ofFin k = x := by
    intro x
    constructor
    · intro h; rw [h]; exact Reg16.ofFin_toFin x
    · intro h; rw [← Reg16.toFin_ofFin k, h]
  if hka : k = a.toFin then
    rw [hka, Reg16.ofFin_toFin, ite_eq_left rfl,
      FlatState.get_set_ne _ d a _ had.symm, FlatState.get_set_ne _ c a _ hac.symm,
      FlatState.get_set_ne _ b a _ hab.symm, FlatState.get_set_same]
  else if hkb : k = b.toFin then
    rw [ite_eq_right (fun h => absurd h hka), hkb, Reg16.ofFin_toFin, ite_eq_left rfl,
      FlatState.get_set_ne _ d b _ hbd.symm, FlatState.get_set_ne _ c b _ hbc.symm,
      FlatState.get_set_same]
  else if hkc : k = c.toFin then
    rw [ite_eq_right (fun h => absurd h hka), ite_eq_right (fun h => absurd h hkb),
      hkc, Reg16.ofFin_toFin, ite_eq_left rfl,
      FlatState.get_set_ne _ d c _ hcd.symm, FlatState.get_set_same]
  else if hkd : k = d.toFin then
    rw [ite_eq_right (fun h => absurd h hka), ite_eq_right (fun h => absurd h hkb),
      ite_eq_right (fun h => absurd h hkc), hkd, Reg16.ofFin_toFin, ite_eq_left rfl,
      FlatState.get_set_same]
  else
    have hra : a ≠ Reg16.ofFin k := fun h => hka ((hiff a).mpr h.symm)
    have hrb : b ≠ Reg16.ofFin k := fun h => hkb ((hiff b).mpr h.symm)
    have hrc : c ≠ Reg16.ofFin k := fun h => hkc ((hiff c).mpr h.symm)
    have hrd : d ≠ Reg16.ofFin k := fun h => hkd ((hiff d).mpr h.symm)
    rw [ite_eq_right (fun h => absurd h hka), ite_eq_right (fun h => absurd h hkb),
      ite_eq_right (fun h => absurd h hkc), ite_eq_right (fun h => absurd h hkd),
      FlatState.get_set_ne _ d _ _ hrd, FlatState.get_set_ne _ c _ _ hrc,
      FlatState.get_set_ne _ b _ _ hrb, FlatState.get_set_ne _ a _ _ hra]

/-- Disjointness of two quarter-round register 4-tuples. -/
abbrev Disjoint4 (a1 b1 c1 d1 a2 b2 c2 d2 : Reg16) : Prop :=
  a1 ≠ a2 ∧ a1 ≠ b2 ∧ a1 ≠ c2 ∧ a1 ≠ d2 ∧
  b1 ≠ a2 ∧ b1 ≠ b2 ∧ b1 ≠ c2 ∧ b1 ≠ d2 ∧
  c1 ≠ a2 ∧ c1 ≠ b2 ∧ c1 ≠ c2 ∧ c1 ≠ d2 ∧
  d1 ≠ a2 ∧ d1 ≠ b2 ∧ d1 ≠ c2 ∧ d1 ≠ d2

/-- **Disjoint Quarter-Round Commutativity**:
    Two quarter-rounds operating on disjoint sets of 4 registers commute unconditionally.
    This justifies executing all 4 column (or 4 diagonal) quarter-rounds in parallel or
    in any interleaved SIMD/unrolled schedule. -/
theorem specQrFlat_comm (st : FlatState) (a1 b1 c1 d1 a2 b2 c2 d2 : Reg16)
    (h1 : Distinct4 a1 b1 c1 d1) (h2 : Distinct4 a2 b2 c2 d2)
    (hdisj : Disjoint4 a1 b1 c1 d1 a2 b2 c2 d2) :
    specQrFlat (specQrFlat st a1 b1 c1 d1) a2 b2 c2 d2 =
      specQrFlat (specQrFlat st a2 b2 c2 d2) a1 b1 c1 d1 := by
  rcases h1 with ⟨ha1b1, ha1c1, ha1d1, hb1c1, hb1d1, hc1d1⟩
  rcases h2 with ⟨ha2b2, ha2c2, ha2d2, hb2c2, hb2d2, hc2d2⟩
  rcases hdisj with
    ⟨ha1a2, ha1b2, ha1c2, ha1d2,
     hb1a2, hb1b2, hb1c2, hb1d2,
     hc1a2, hc1b2, hc1c2, hc1d2,
     hd1a2, hd1b2, hd1c2, hd1d2⟩
  apply FlatState.ext
  intro r
  unfold specQrFlat
  simp only [
    FlatState.get_set_ne _ d1 a2 _ hd1a2, FlatState.get_set_ne _ c1 a2 _ hc1a2,
    FlatState.get_set_ne _ b1 a2 _ hb1a2, FlatState.get_set_ne _ a1 a2 _ ha1a2,
    FlatState.get_set_ne _ d1 b2 _ hd1b2, FlatState.get_set_ne _ c1 b2 _ hc1b2,
    FlatState.get_set_ne _ b1 b2 _ hb1b2, FlatState.get_set_ne _ a1 b2 _ ha1b2,
    FlatState.get_set_ne _ d1 c2 _ hd1c2, FlatState.get_set_ne _ c1 c2 _ hc1c2,
    FlatState.get_set_ne _ b1 c2 _ hb1c2, FlatState.get_set_ne _ a1 c2 _ ha1c2,
    FlatState.get_set_ne _ d1 d2 _ hd1d2, FlatState.get_set_ne _ c1 d2 _ hc1d2,
    FlatState.get_set_ne _ b1 d2 _ hb1d2, FlatState.get_set_ne _ a1 d2 _ ha1d2,
    FlatState.get_set_ne _ d2 a1 _ ha1d2.symm, FlatState.get_set_ne _ c2 a1 _ ha1c2.symm,
    FlatState.get_set_ne _ b2 a1 _ ha1b2.symm, FlatState.get_set_ne _ a2 a1 _ ha1a2.symm,
    FlatState.get_set_ne _ d2 b1 _ hb1d2.symm, FlatState.get_set_ne _ c2 b1 _ hb1c2.symm,
    FlatState.get_set_ne _ b2 b1 _ hb1b2.symm, FlatState.get_set_ne _ a2 b1 _ hb1a2.symm,
    FlatState.get_set_ne _ d2 c1 _ hc1d2.symm, FlatState.get_set_ne _ c2 c1 _ hc1c2.symm,
    FlatState.get_set_ne _ b2 c1 _ hc1b2.symm, FlatState.get_set_ne _ a2 c1 _ hc1a2.symm,
    FlatState.get_set_ne _ d2 d1 _ hd1d2.symm, FlatState.get_set_ne _ c2 d1 _ hd1c2.symm,
    FlatState.get_set_ne _ b2 d1 _ hd1b2.symm, FlatState.get_set_ne _ a2 d1 _ hd1a2.symm]
  if h : r = a1 ∨ r = b1 ∨ r = c1 ∨ r = d1 then
    rcases h with h | h | h | h
    · subst h
      simp only [FlatState.get_set_same,
        FlatState.get_set_ne _ d2 r _ ha1d2.symm, FlatState.get_set_ne _ c2 r _ ha1c2.symm,
        FlatState.get_set_ne _ b2 r _ ha1b2.symm, FlatState.get_set_ne _ a2 r _ ha1a2.symm,
        FlatState.get_set_ne _ d1 r _ ha1d1.symm, FlatState.get_set_ne _ c1 r _ ha1c1.symm,
        FlatState.get_set_ne _ b1 r _ ha1b1.symm]
    · subst h
      simp only [FlatState.get_set_same,
        FlatState.get_set_ne _ d2 r _ hb1d2.symm, FlatState.get_set_ne _ c2 r _ hb1c2.symm,
        FlatState.get_set_ne _ b2 r _ hb1b2.symm, FlatState.get_set_ne _ a2 r _ hb1a2.symm,
        FlatState.get_set_ne _ d1 r _ hb1d1.symm, FlatState.get_set_ne _ c1 r _ hb1c1.symm]
    · subst h
      simp only [FlatState.get_set_same,
        FlatState.get_set_ne _ d2 r _ hc1d2.symm, FlatState.get_set_ne _ c2 r _ hc1c2.symm,
        FlatState.get_set_ne _ b2 r _ hc1b2.symm, FlatState.get_set_ne _ a2 r _ hc1a2.symm,
        FlatState.get_set_ne _ d1 r _ hc1d1.symm]
    · subst h
      simp only [FlatState.get_set_same,
        FlatState.get_set_ne _ d2 r _ hd1d2.symm, FlatState.get_set_ne _ c2 r _ hd1c2.symm,
        FlatState.get_set_ne _ b2 r _ hd1b2.symm, FlatState.get_set_ne _ a2 r _ hd1a2.symm]
  else
    have hra1 : a1 ≠ r := fun heq => h (Or.inl heq.symm)
    have hrb1 : b1 ≠ r := fun heq => h (Or.inr (Or.inl heq.symm))
    have hrc1 : c1 ≠ r := fun heq => h (Or.inr (Or.inr (Or.inl heq.symm)))
    have hrd1 : d1 ≠ r := fun heq => h (Or.inr (Or.inr (Or.inr heq.symm)))
    if h' : r = a2 ∨ r = b2 ∨ r = c2 ∨ r = d2 then
      rcases h' with h' | h' | h' | h'
      · subst h'
        simp only [FlatState.get_set_same,
          FlatState.get_set_ne _ d1 r _ hd1a2, FlatState.get_set_ne _ c1 r _ hc1a2,
          FlatState.get_set_ne _ b1 r _ hb1a2, FlatState.get_set_ne _ a1 r _ ha1a2,
          FlatState.get_set_ne _ d2 r _ ha2d2.symm, FlatState.get_set_ne _ c2 r _ ha2c2.symm,
          FlatState.get_set_ne _ b2 r _ ha2b2.symm]
      · subst h'
        simp only [FlatState.get_set_same,
          FlatState.get_set_ne _ d1 r _ hd1b2, FlatState.get_set_ne _ c1 r _ hc1b2,
          FlatState.get_set_ne _ b1 r _ hb1b2, FlatState.get_set_ne _ a1 r _ ha1b2,
          FlatState.get_set_ne _ d2 r _ hb2d2.symm, FlatState.get_set_ne _ c2 r _ hb2c2.symm]
      · subst h'
        simp only [FlatState.get_set_same,
          FlatState.get_set_ne _ d1 r _ hd1c2, FlatState.get_set_ne _ c1 r _ hc1c2,
          FlatState.get_set_ne _ b1 r _ hb1c2, FlatState.get_set_ne _ a1 r _ ha1c2,
          FlatState.get_set_ne _ d2 r _ hc2d2.symm]
      · subst h'
        simp only [FlatState.get_set_same,
          FlatState.get_set_ne _ d1 r _ hd1d2, FlatState.get_set_ne _ c1 r _ hc1d2,
          FlatState.get_set_ne _ b1 r _ hb1d2, FlatState.get_set_ne _ a1 r _ ha1d2]
    else
      have hra2 : a2 ≠ r := fun heq => h' (Or.inl heq.symm)
      have hrb2 : b2 ≠ r := fun heq => h' (Or.inr (Or.inl heq.symm))
      have hrc2 : c2 ≠ r := fun heq => h' (Or.inr (Or.inr (Or.inl heq.symm)))
      have hrd2 : d2 ≠ r := fun heq => h' (Or.inr (Or.inr (Or.inr heq.symm)))
      simp only [
        FlatState.get_set_ne _ d2 r _ hrd2, FlatState.get_set_ne _ c2 r _ hrc2,
        FlatState.get_set_ne _ b2 r _ hrb2, FlatState.get_set_ne _ a2 r _ hra2,
        FlatState.get_set_ne _ d1 r _ hrd1, FlatState.get_set_ne _ c1 r _ hrc1,
        FlatState.get_set_ne _ b1 r _ hrb1, FlatState.get_set_ne _ a1 r _ hra1]

/-! === PART 3: N17 INTERLEAVED FLAT-STATE ROUNDS VS. RFC 8439 SPEC EQUIVALENCE === -/

/-- N17 4-way interleaved column step mirroring `chacha20_rounds` lines 150–165 verbatim. -/
def n17InterleavedColStep (st : FlatState) : FlatState :=
  let a0 := specAdd32 st.x0 st.x4
  let a1 := specAdd32 st.x1 st.x5
  let a2 := specAdd32 st.x2 st.x6
  let a3 := specAdd32 st.x3 st.x7
  let d0 := specRotl32 (specXor32 st.x12 a0) 16
  let d1 := specRotl32 (specXor32 st.x13 a1) 16
  let d2 := specRotl32 (specXor32 st.x14 a2) 16
  let d3 := specRotl32 (specXor32 st.x15 a3) 16
  let c0 := specAdd32 st.x8 d0
  let c1 := specAdd32 st.x9 d1
  let c2 := specAdd32 st.x10 d2
  let c3 := specAdd32 st.x11 d3
  let b0 := specRotl32 (specXor32 st.x4 c0) 12
  let b1 := specRotl32 (specXor32 st.x5 c1) 12
  let b2 := specRotl32 (specXor32 st.x6 c2) 12
  let b3 := specRotl32 (specXor32 st.x7 c3) 12
  let a0b := specAdd32 a0 b0
  let a1b := specAdd32 a1 b1
  let a2b := specAdd32 a2 b2
  let a3b := specAdd32 a3 b3
  let d0b := specRotl32 (specXor32 d0 a0b) 8
  let d1b := specRotl32 (specXor32 d1 a1b) 8
  let d2b := specRotl32 (specXor32 d2 a2b) 8
  let d3b := specRotl32 (specXor32 d3 a3b) 8
  let c0b := specAdd32 c0 d0b
  let c1b := specAdd32 c1 d1b
  let c2b := specAdd32 c2 d2b
  let c3b := specAdd32 c3 d3b
  let b0b := specRotl32 (specXor32 b0 c0b) 7
  let b1b := specRotl32 (specXor32 b1 c1b) 7
  let b2b := specRotl32 (specXor32 b2 c2b) 7
  let b3b := specRotl32 (specXor32 b3 c3b) 7
  { x0 := a0b,  x1 := a1b,  x2 := a2b,  x3 := a3b,
    x4 := b0b,  x5 := b1b,  x6 := b2b,  x7 := b3b,
    x8 := c0b,  x9 := c1b,  x10 := c2b, x11 := c3b,
    x12 := d0b, x13 := d1b, x14 := d2b, x15 := d3b }

/-- One iteration `r` of N17's `chacha20_rounds` loop (lines 150–172):
    interleaved column step followed by `toDiag` (when `r` is even) or `fromDiag` (when `r` is odd). -/
def n17RoundStep (r : Nat) (st : FlatState) : FlatState :=
  let afterQr := n17InterleavedColStep st
  if (r &&& 1) == 0 then
    permuteRows .toDiag afterQr
  else
    permuteRows .fromDiag afterQr

/-- Exact loop semantics of `chacha20_rounds` running `n` iterations starting at counter `r0`. -/
def n17RoundsAux : Nat → Nat → FlatState → FlatState
  | _, 0, st => st
  | r0, n + 1, st => n17RoundsAux (r0 + 1) n (n17RoundStep r0 st)

/-- N17 `chacha20_rounds(st, n_rounds)` starting from `r = 0`. -/
def n17Rounds (st : FlatState) (n : Nat) : FlatState :=
  n17RoundsAux 0 n st

/-- RFC 8439 §2.3 spec column round on `FlatState` (4 sequential quarter-rounds). -/
def specColRound (st : FlatState) : FlatState :=
  let s1 := specQrFlat st .x0 .x4 .x8  .x12
  let s2 := specQrFlat s1 .x1 .x5 .x9  .x13
  let s3 := specQrFlat s2 .x2 .x6 .x10 .x14
  specQrFlat s3 .x3 .x7 .x11 .x15

/-- RFC 8439 §2.3 spec diagonal round on `FlatState` (4 sequential quarter-rounds). -/
def specDiagRound (st : FlatState) : FlatState :=
  let s1 := specQrFlat st .x0 .x5 .x10 .x15
  let s2 := specQrFlat s1 .x1 .x6 .x11 .x12
  let s3 := specQrFlat s2 .x2 .x7 .x8  .x13
  specQrFlat s3 .x3 .x4 .x9  .x14

/-- RFC 8439 §2.3 spec double round (1 column round followed by 1 diagonal round). -/
def specDoubleRound (st : FlatState) : FlatState :=
  specDiagRound (specColRound st)

/-- `k` sequential RFC 8439 double rounds (`2k` rounds total). -/
def specDoubleRounds : Nat → FlatState → FlatState
  | 0, st => st
  | k + 1, st => specDoubleRounds k (specDoubleRound st)

/-- Spec array-based column round mirroring 4 calls to `chacha20_qr`. -/
def specColRoundArray (arr : ArrayState) : ArrayState :=
  let a1 := specQrArray arr ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨8, by decide⟩  ⟨12, by decide⟩
  let a2 := specQrArray a1  ⟨1, by decide⟩ ⟨5, by decide⟩ ⟨9, by decide⟩  ⟨13, by decide⟩
  let a3 := specQrArray a2  ⟨2, by decide⟩ ⟨6, by decide⟩ ⟨10, by decide⟩ ⟨14, by decide⟩
  specQrArray a3 ⟨3, by decide⟩ ⟨7, by decide⟩ ⟨11, by decide⟩ ⟨15, by decide⟩

/-- Spec array-based diagonal round mirroring 4 calls to `chacha20_qr`. -/
def specDiagRoundArray (arr : ArrayState) : ArrayState :=
  let a1 := specQrArray arr ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨10, by decide⟩ ⟨15, by decide⟩
  let a2 := specQrArray a1  ⟨1, by decide⟩ ⟨6, by decide⟩ ⟨11, by decide⟩ ⟨12, by decide⟩
  let a3 := specQrArray a2  ⟨2, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩  ⟨13, by decide⟩
  specQrArray a3 ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨9, by decide⟩  ⟨14, by decide⟩

/-- Spec array-based double round. -/
def specDoubleRoundArray (arr : ArrayState) : ArrayState :=
  specDiagRoundArray (specColRoundArray arr)

/-- IR programs for spec column/diagonal rounds and N17 even/odd rounds. -/
def colRoundProg : ArxProgram :=
  qrProg .x0 .x4 .x8 .x12 ++ qrProg .x1 .x5 .x9 .x13 ++
  qrProg .x2 .x6 .x10 .x14 ++ qrProg .x3 .x7 .x11 .x15

def diagRoundProg : ArxProgram :=
  qrProg .x0 .x5 .x10 .x15 ++ qrProg .x1 .x6 .x11 .x12 ++
  qrProg .x2 .x7 .x8 .x13  ++ qrProg .x3 .x4 .x9 .x14

def n17DoubleRoundProg : ArxProgram :=
  colRoundProg ++ [.permute .toDiag] ++ colRoundProg ++ [.permute .fromDiag]

def specDoubleRoundProg : ArxProgram :=
  colRoundProg ++ diagRoundProg

/-- **Interleaved Column Equivalence**: N17's 4-way interleaved column step is identically
    equal to 4 sequential RFC 8439 column quarter-rounds. -/
theorem n17InterleavedColStep_eq_specColRound (st : FlatState) :
    n17InterleavedColStep st = specColRound st := by
  cases st; rfl

/-- **Conjugation Theorem (Diagonal Round via Row-Rotation)**:
    Conjugating N17's interleaved column step by `permuteRows .toDiag` and `permuteRows .fromDiag`
    yields the exact RFC 8439 diagonal round. -/
theorem n17OddConjugate_eq_specDiagRound (st : FlatState) :
    permuteRows .fromDiag (n17InterleavedColStep (permuteRows .toDiag st)) = specDiagRound st := by
  cases st; rfl

/-- Parity helper: `(2 * m) &&& 1 = 0`. -/
private theorem and_one_two_mul (m : Nat) : ((2 * m) &&& 1) = 0 := by
  rw [Nat.and_one_is_mod]
  exact Nat.mul_mod_right 2 m

/-- Parity helper: `(2 * m + 1) &&& 1 = 1`. -/
private theorem and_one_two_mul_succ (m : Nat) : ((2 * m + 1) &&& 1) = 1 := by
  rw [Nat.and_one_is_mod, Nat.add_mod, Nat.mul_mod_right]

/-- Two consecutive N17 rounds starting at any even index `2 * m` equal one RFC 8439 double round. -/
theorem n17TwoSteps_even_eq_specDoubleRound (m : Nat) (st : FlatState) :
    n17RoundStep (2 * m + 1) (n17RoundStep (2 * m) st) = specDoubleRound st := by
  unfold n17RoundStep specDoubleRound
  rw [and_one_two_mul m, and_one_two_mul_succ m]
  have h0 : ((0 : Nat) == 0) = true := rfl
  have h1 : ((1 : Nat) == 0) = false := rfl
  rw [h0, h1, ite_eq_true_rfl, ite_eq_false_rfl]
  rw [n17InterleavedColStep_eq_specColRound st]
  exact n17OddConjugate_eq_specDiagRound (specColRound st)

/-- **Main Double-Round Equivalence Theorem**:
    `chacha20_double_round(st) = chacha20_rounds(st, 2)` equals `specDoubleRound st` for all states. -/
theorem n17DoubleRound_eq_specDoubleRound (st : FlatState) :
    n17Rounds st 2 = specDoubleRound st := by
  unfold n17Rounds n17RoundsAux
  exact n17TwoSteps_even_eq_specDoubleRound 0 st

/-- Column IR program equals `specColRound`. -/
theorem execProg_colRoundProg_eq (st : FlatState) :
    execProg colRoundProg st = specColRound st := by
  unfold colRoundProg specColRound
  simp only [execProg_append]
  rw [execProg_qrProg_eq_specQrFlat _ .x0 .x4 .x8 .x12 (by decide)]
  rw [execProg_qrProg_eq_specQrFlat _ .x1 .x5 .x9 .x13 (by decide)]
  rw [execProg_qrProg_eq_specQrFlat _ .x2 .x6 .x10 .x14 (by decide)]
  rw [execProg_qrProg_eq_specQrFlat _ .x3 .x7 .x11 .x15 (by decide)]

/-- Diagonal IR program equals `specDiagRound`. -/
theorem execProg_diagRoundProg_eq (st : FlatState) :
    execProg diagRoundProg st = specDiagRound st := by
  unfold diagRoundProg specDiagRound
  simp only [execProg_append]
  rw [execProg_qrProg_eq_specQrFlat _ .x0 .x5 .x10 .x15 (by decide)]
  rw [execProg_qrProg_eq_specQrFlat _ .x1 .x6 .x11 .x12 (by decide)]
  rw [execProg_qrProg_eq_specQrFlat _ .x2 .x7 .x8 .x13 (by decide)]
  rw [execProg_qrProg_eq_specQrFlat _ .x3 .x4 .x9 .x14 (by decide)]

/-- **IR Double-Round Equivalence Theorem**:
    Executing `n17DoubleRoundProg` equals executing `specDoubleRoundProg` for all states. -/
theorem execProg_n17DoubleRoundProg_eq_spec (st : FlatState) :
    execProg n17DoubleRoundProg st = execProg specDoubleRoundProg st := by
  unfold n17DoubleRoundProg specDoubleRoundProg
  simp only [execProg_append, execProg_colRoundProg_eq, execProg_diagRoundProg_eq,
    execProg, execInstr]
  rw [← n17InterleavedColStep_eq_specColRound (permuteRows .toDiag (specColRound st))]
  exact n17OddConjugate_eq_specDiagRound (specColRound st)

/-- **Arbitrary `2k`-Round Equivalence Theorem**:
    For every `k : Nat`, `m : Nat`, and `st : FlatState`, running `2 * k` N17 flat-state
    iterations starting at even round `2 * m` equals `k` RFC 8439 double rounds. -/
theorem n17RoundsAux_even_eq_specDoubleRounds (k : Nat) :
    ∀ (m : Nat) (st : FlatState),
      n17RoundsAux (2 * m) (2 * k) st = specDoubleRounds k st := by
  induction k with
  | zero =>
    intro m st
    rfl
  | succ k ih =>
    intro m st
    have hstep : 2 * (k + 1) = (2 * k) + 2 := Nat.mul_succ 2 k
    rw [hstep]
    simp only [n17RoundsAux, specDoubleRounds]
    have hm : 2 * m + 1 + 1 = 2 * (m + 1) := (Nat.mul_succ 2 m).symm
    rw [hm, n17TwoSteps_even_eq_specDoubleRound m st]
    exact ih (m + 1) (specDoubleRound st)

/-- **20-Round ChaCha20 Core Equivalence Theorem**:
    `n17Rounds st 20 = specDoubleRounds 10 st` for all 16-word states `st`. -/
theorem n17Rounds20_eq_specDoubleRounds10 (st : FlatState) :
    n17Rounds st 20 = specDoubleRounds 10 st :=
  n17RoundsAux_even_eq_specDoubleRounds 10 0 st

/-- Pointwise array-state equivalence for one double round. -/
theorem toArray_n17DoubleRound_eq_specDoubleRoundArray (st : FlatState) (k : Fin 16) :
    (n17Rounds st 2).toArray k = specDoubleRoundArray st.toArray k := by
  rw [n17DoubleRound_eq_specDoubleRound]
  cases st
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩
  | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩
  | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩
  | ⟨12, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩ => rfl
  | ⟨n + 16, h⟩ => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 16 n))

/-- Word-wise 32-bit feed-forward addition (`chacha20_block_words` line 197). -/
def addStates (a b : FlatState) : FlatState where
  x0 := specAdd32 a.x0 b.x0   ; x1 := specAdd32 a.x1 b.x1
  x2 := specAdd32 a.x2 b.x2   ; x3 := specAdd32 a.x3 b.x3
  x4 := specAdd32 a.x4 b.x4   ; x5 := specAdd32 a.x5 b.x5
  x6 := specAdd32 a.x6 b.x6   ; x7 := specAdd32 a.x7 b.x7
  x8 := specAdd32 a.x8 b.x8   ; x9 := specAdd32 a.x9 b.x9
  x10 := specAdd32 a.x10 b.x10 ; x11 := specAdd32 a.x11 b.x11
  x12 := specAdd32 a.x12 b.x12 ; x13 := specAdd32 a.x13 b.x13
  x14 := specAdd32 a.x14 b.x14 ; x15 := specAdd32 a.x15 b.x15

/-- N17 20-round ChaCha20 block-word function (`chacha20_block_words`). -/
def n17BlockWords (st0 : FlatState) : FlatState :=
  addStates (n17Rounds st0 20) st0

/-- RFC 8439 §2.3 spec 20-round ChaCha20 block-word function. -/
def specBlockWords (st0 : FlatState) : FlatState :=
  addStates (specDoubleRounds 10 st0) st0

/-- **Full ChaCha20 Block-Words Soundness Theorem**:
    For every initial 16-word state `st0`, N17's `n17BlockWords` equals RFC 8439 `specBlockWords`. -/
theorem n17BlockWords_eq_specBlockWords (st0 : FlatState) :
    n17BlockWords st0 = specBlockWords st0 := by
  unfold n17BlockWords specBlockWords
  rw [n17Rounds20_eq_specDoubleRounds10]

/-- Inverse of `n17InterleavedColStep` (column-wise `qr4Inv`). -/
def n17InterleavedColStepInv (st : FlatState) : FlatState :=
  let (a0, b0, c0, d0) := qr4Inv st.x0 st.x4 st.x8  st.x12
  let (a1, b1, c1, d1) := qr4Inv st.x1 st.x5 st.x9  st.x13
  let (a2, b2, c2, d2) := qr4Inv st.x2 st.x6 st.x10 st.x14
  let (a3, b3, c3, d3) := qr4Inv st.x3 st.x7 st.x11 st.x15
  { x0 := a0, x1 := a1, x2 := a2, x3 := a3,
    x4 := b0, x5 := b1, x6 := b2, x7 := b3,
    x8 := c0, x9 := c1, x10 := c2, x11 := c3,
    x12 := d0, x13 := d1, x14 := d2, x15 := d3 }

theorem n17InterleavedColStepInv_left (st : FlatState) :
    n17InterleavedColStepInv (n17InterleavedColStep st) = st := by
  cases st with
  | mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 =>
    have h0 := qr4Inv_qr4 x0 x4 x8 x12
    have h1 := qr4Inv_qr4 x1 x5 x9 x13
    have h2 := qr4Inv_qr4 x2 x6 x10 x14
    have h3 := qr4Inv_qr4 x3 x7 x11 x15
    dsimp only [n17InterleavedColStep, n17InterleavedColStepInv]
    dsimp only [qr4] at h0 h1 h2 h3
    rw [h0, h1, h2, h3]

/-- Exact inverse of one N17 double round. -/
def n17DoubleRoundInv (st : FlatState) : FlatState :=
  n17InterleavedColStepInv (permuteRows .fromDiag (n17InterleavedColStepInv (permuteRows .toDiag st)))

/-- **N17 Double-Round Bijectivity (Left Inverse)**:
    No information or entropy is lost in any N17 double round. -/
theorem n17DoubleRoundInv_left (st : FlatState) :
    n17DoubleRoundInv (n17Rounds st 2) = st := by
  simp only [n17DoubleRoundInv, n17Rounds, n17RoundsAux, n17RoundStep]
  change n17InterleavedColStepInv
    (permuteRows .fromDiag
      (n17InterleavedColStepInv
        (permuteRows .toDiag
          (permuteRows .fromDiag
            (n17InterleavedColStep
              (permuteRows .toDiag (n17InterleavedColStep st))))))) = st
  rw [permuteRows_toDiag_fromDiag, n17InterleavedColStepInv_left,
    permuteRows_fromDiag_toDiag, n17InterleavedColStepInv_left]

/-! === PART 4: RFC 8439 CONCRETE TEST VECTORS & COUNTEREXAMPLE REFUTATIONS (`decide`) === -/

/-- RFC 8439 §2.1.1 quarter-round test vector verified by kernel reduction (`decide`). -/
theorem rfc8439_s2_1_1_quarter_round_vector :
    qr4 0x11111111 0x01020304 0x9b8d6f43 0x01234567 =
      (0xea2a92f4, 0xcb1cf8ce, 0x4581472e, 0x5881c4bb) := by
  decide

/-- RFC 8439 §2.1.1 Zed masked-`Nat` quarter-round parity verified by `decide`. -/
theorem rfc8439_s2_1_1_zed_qr4_vector :
    zedQr4 0x11111111 0x01020304 0x9b8d6f43 0x01234567 =
      (0xea2a92f4, 0xcb1cf8ce, 0x4581472e, 0x5881c4bb) := by
  decide

/-- RFC 8439 §2.2.1 16-word state input for `QR(2, 7, 8, 13)`. -/
def rfc8439_s2_2_1_in : FlatState where
  x0 := 0x879531e0; x1 := 0xc5ecf37d; x2 := 0x516461b1; x3 := 0xc9a62f8a
  x4 := 0x44c20ef3; x5 := 0x3390af7f; x6 := 0xd9fc690b; x7 := 0x2a5f714c
  x8 := 0x53372767; x9 := 0xb00a5631; x10 := 0x974c541a; x11 := 0x359e9963
  x12 := 0x5c971061; x13 := 0x3d631689; x14 := 0x2098d9d6; x15 := 0x91dbd320

/-- RFC 8439 §2.2.1 expected 16-word state after `QR(2, 7, 8, 13)`. -/
def rfc8439_s2_2_1_out : FlatState where
  x0 := 0x879531e0; x1 := 0xc5ecf37d; x2 := 0xbdb886dc; x3 := 0xc9a62f8a
  x4 := 0x44c20ef3; x5 := 0x3390af7f; x6 := 0xd9fc690b; x7 := 0xcfacafd2
  x8 := 0xe46bea80; x9 := 0xb00a5631; x10 := 0x974c541a; x11 := 0x359e9963
  x12 := 0x5c971061; x13 := 0xccc07c79; x14 := 0x2098d9d6; x15 := 0x91dbd320

/-- RFC 8439 §2.2.1 `QR(2, 7, 8, 13)` on 16-word state verified by `decide`. -/
theorem rfc8439_s2_2_1_state_vector :
    execProg (qrProg .x2 .x7 .x8 .x13) rfc8439_s2_2_1_in = rfc8439_s2_2_1_out := by
  decide

/-- RFC 8439 §2.3.2 initial 16-word state (key `00..1f`, counter `1`, nonce `00000009 0000004a 00000000`). -/
def rfc8439_s2_3_2_init : FlatState where
  x0 := 0x61707865; x1 := 0x3320646e; x2 := 0x79622d32; x3 := 0x6b206574
  x4 := 0x03020100; x5 := 0x07060504; x6 := 0x0b0a0908; x7 := 0x0f0e0d0c
  x8 := 0x13121110; x9 := 0x17161514; x10 := 0x1b1a1918; x11 := 0x1f1e1d1c
  x12 := 0x00000001; x13 := 0x09000000; x14 := 0x4a000000; x15 := 0x00000000

/-- RFC 8439 §2.3.2 expected 16-word block output after 20 rounds + feed-forward. -/
def rfc8439_s2_3_2_expected : FlatState where
  x0 := 0xe4e7f110; x1 := 0x15593bd1; x2 := 0x1fdd0f50; x3 := 0xc47120a3
  x4 := 0xc7f4d1c7; x5 := 0x0368c033; x6 := 0x9aaa2204; x7 := 0x4e6cd4c3
  x8 := 0x466482d2; x9 := 0x09aa9f07; x10 := 0x05d7c214; x11 := 0xa2028bd9
  x12 := 0xd19c12b5; x13 := 0xb94e16de; x14 := 0xe883d0cb; x15 := 0x4e3c50a2

/-- RFC 8439 §2.3.2 full 20-round block output for N17 flat-state `n17BlockWords` (`decide`). -/
theorem rfc8439_s2_3_2_n17_block_vector :
    n17BlockWords rfc8439_s2_3_2_init = rfc8439_s2_3_2_expected := by
  decide

/-- RFC 8439 §2.3.2 full 20-round block output for RFC spec `specBlockWords` (`decide`). -/
theorem rfc8439_s2_3_2_spec_block_vector :
    specBlockWords rfc8439_s2_3_2_init = rfc8439_s2_3_2_expected := by
  decide

/-! ### Executable Counterexample & Refutation Theorems (`decide`) -/

/-- Counterexample 1: Unmasked `Nat` addition diverges from 32-bit modular arithmetic on overflow. -/
theorem refute_unmasked_nat_add_overflow :
    (0xFFFF_FFFF : Nat) + 1 ≠ zedAdd32 0xFFFF_FFFF 1 := by
  decide

/-- Buggy quarter-round with swapped rotation constants `(16, 8, 12, 7)` instead of `(16, 12, 8, 7)`. -/
def buggyQr4SwappedRot (a0 b0 c0 d0 : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a1 := specAdd32 a0 b0
  let d1 := specRotl32 (specXor32 d0 a1) 16
  let c1 := specAdd32 c0 d1
  let b1 := specRotl32 (specXor32 b0 c1) 8
  let a2 := specAdd32 a1 b1
  let d2 := specRotl32 (specXor32 d1 a2) 12
  let c2 := specAdd32 c1 d2
  let b2 := specRotl32 (specXor32 b1 c2) 7
  (a2, b2, c2, d2)

/-- Counterexample 2: Swapping the `12` and `8` rotation constants breaks RFC 8439 §2.1.1 parity. -/
theorem refute_swapped_rotation_constants :
    buggyQr4SwappedRot 0x11111111 0x01020304 0x9b8d6f43 0x01234567 ≠
      qr4 0x11111111 0x01020304 0x9b8d6f43 0x01234567 := by
  decide

/-- Buggy N17 double round that mistakenly applies `toDiag` on the odd round instead of `fromDiag`. -/
def buggyN17DoubleRoundNoUnpermute (st : FlatState) : FlatState :=
  let afterCol := permuteRows .toDiag (n17InterleavedColStep st)
  permuteRows .toDiag (n17InterleavedColStep afterCol)

/-- Counterexample 3: Failing to invert the row permutation (`fromDiag`) on odd rounds
    diverges from `specDoubleRound`. -/
theorem refute_missing_odd_unpermute :
    buggyN17DoubleRoundNoUnpermute rfc8439_s2_3_2_init ≠
      specDoubleRound rfc8439_s2_3_2_init := by
  decide

/-- Counterexample 4: Non-distinct quarter-round registers `(x0, x0, x8, x12)` violate
    the sequential IR vs. parallel-read `specQrFlat` equivalence, proving `Distinct4` is necessary. -/
theorem refute_aliased_qr_registers :
    execProg (qrProg .x0 .x0 .x8 .x12) rfc8439_s2_3_2_init ≠
      specQrFlat rfc8439_s2_3_2_init .x0 .x0 .x8 .x12 := by
  decide

/-- Counterexample 5: Omitting the final feed-forward addition (`addStates fin st0`)
    diverges from the RFC 8439 §2.3.2 block output. -/
theorem refute_missing_feedforward :
    n17Rounds rfc8439_s2_3_2_init 20 ≠ rfc8439_s2_3_2_expected := by
  decide

end ZedVerify.LibCryptoN17ChaChaQuarterRoundSound
