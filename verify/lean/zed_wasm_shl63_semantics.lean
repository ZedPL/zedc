/-
  Wave 97 — Zero-Trust Lean 4.36 Formal Proof (`w97_lean_06_wasm_shl63_s80`)
  Repository: ZedPL/zedc — Module: verify/lean/zed_wasm_shl63_semantics.lean

  Proves exact signed 64-bit two's-complement left-shift and arithmetic-right-shift
  bit-63 semantics (`ZED-025`) matching x86-64 `shl`/`sar` and Wasm `i64.shl`/`i64.shr_s`:
  (1) Exact two's-complement `i64` bounds, bit-63 sign characterization, and round-trip.
  (2) Bit-exact equivalence of x86-64 `shl`/`sar` and Wasm `i64.shl`/`i64.shr_s`.
  (3) Exact signed arithmetic laws: wrapping `shl` multiplication by `2^s` (and exact
      non-overflowing equality) and floor-division `sar` (`x.toInt / 2^s`).
  (4) Bit-63 exact geometry (`s = 63`), `shl`-then-`sar` sign-extension, and the full
      biconditional `sar(shl(x, s), s) = x ↔ x.toInt * 2^s ∈ [-2^63, 2^63 - 1]`.
  (5) Soundness of ZED-025 guarded Wasm lowering (`i64.ge_u 64` in
      `zed/backend/wasm_full/genie_ops.zed::emit_safe_i64_shift_seq`), proving single-branch
      capture of both `s < 0` and `s ≥ 64`, in-range parity with x86-64/Wasm, OOB zeroing
      (`shl`) / sign-saturation (`shr_s`), and sign/range preservation.
  (6) Negative-control counterexamples and zero-trust `#guard_msgs in #print axioms` audit.

  Standalone core Lean 4 (`Init` only): zero Mathlib, zero `sorry`/`admit`/`axiom`.
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/zed_wasm_shl63_semantics.lean
-/

namespace ZedVerify.WasmShl63Semantics

/-! ## Section 1: Two's-Complement `i64` Representation & Bit-63 Sign Geometry -/

abbrev Word64 := BitVec 64

def I64_MIN : Int := -(2 ^ 63)
def I64_MAX : Int := 2 ^ 63 - 1
def SIGN_BIT63 : Word64 := 0x8000000000000000#64
def ALL_ONES : Word64 := 0xFFFFFFFFFFFFFFFF#64
def MASK_LO32 : Word64 := 0x00000000FFFFFFFF#64
def MASK_HI32 : Word64 := 0xFFFFFFFF00000000#64

def inI64Range (z : Int) : Prop := I64_MIN ≤ z ∧ z ≤ I64_MAX

private theorem pow2_pos_nat (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by decide)
private theorem pow2_pos_int (n : Nat) : (0 : Int) < (2 ^ n : Nat) := by
  have := pow2_pos_nat n; omega

private theorem bmod_eq_of_emod_eq {a b : Int} {m : Nat} (h : a % m = b % m) :
    a.bmod m = b.bmod m := by
  simp only [Int.bmod_def, h]

/-- Every 64-bit word's two's-complement interpretation lies in `[-2^63, 2^63 - 1]`. -/
theorem toInt_inI64Range (x : Word64) : inI64Range x.toInt := by
  have h1 := BitVec.le_toInt x
  have h2 := BitVec.toInt_lt (x := x)
  unfold inI64Range I64_MIN I64_MAX
  omega

/-- Bit 63 (`msb`) is set iff the signed two's-complement value is negative. -/
theorem msb_true_iff_toInt_neg (x : Word64) : x.msb = true ↔ x.toInt < 0 := by
  rw [BitVec.msb_eq_toInt]; simp

/-- Bit 63 (`msb`) is clear iff the signed two's-complement value is non-negative. -/
theorem msb_false_iff_toInt_nonneg (x : Word64) : x.msb = false ↔ 0 ≤ x.toInt := by
  rw [BitVec.msb_eq_toInt]; simp

/-- Exact `BitVec.ofInt 64` round-trip for every integer in `[-2^63, 2^63 - 1]`. -/
theorem toInt_ofInt_of_inI64Range (z : Int) (hz : inI64Range z) :
    (BitVec.ofInt 64 z).toInt = z := by
  rw [BitVec.toInt_ofInt]
  unfold inI64Range I64_MIN I64_MAX at hz
  rw [Int.bmod_eq_of_le] <;> omega

/-! ## Section 2: x86-64 `shl`/`sar` vs Wasm `i64.shl`/`i64.shr_s` Equivalence -/

/-- x86-64 `SHL r64, cl`: masks shift count with `0x3F` (low 6 bits). -/
def x64Shl (x k : Word64) : Word64 := x <<< (k &&& 63#64).toNat

/-- x86-64 `SAR r64, cl`: arithmetic right shift with 6-bit masked count `k & 0x3F`. -/
def x64Sar (x k : Word64) : Word64 := BitVec.sshiftRight x (k &&& 63#64).toNat

/-- Wasm Core 2.0 `i64.shl`: wrapping 64-bit left shift by `k mod 64`. -/
def wasmI64Shl (x k : Word64) : Word64 := x <<< (k.toNat % 64)

/-- Wasm Core 2.0 `i64.shr_s`: arithmetic 64-bit right shift by `k mod 64`. -/
def wasmI64ShrS (x k : Word64) : Word64 := BitVec.sshiftRight x (k.toNat % 64)

/-- Low-6-bit masking `k & 0x3F` equals `k.toNat % 64`. -/
theorem x64_mask_eq_wasm_mod (k : Word64) : (k &&& 63#64).toNat = k.toNat % 64 := by
  have h63 : (63#64 : Word64).toNat = 2 ^ 6 - 1 := rfl
  rw [BitVec.toNat_and, h63, Nat.and_two_pow_sub_one_eq_mod]

/-- Theorem 1: Bit-exact equivalence between x86-64 `shl` and Wasm `i64.shl`. -/
theorem x64Shl_eq_wasmI64Shl (x k : Word64) : x64Shl x k = wasmI64Shl x k := by
  unfold x64Shl wasmI64Shl; rw [x64_mask_eq_wasm_mod]

/-- Theorem 2: Bit-exact equivalence between x86-64 `sar` and Wasm `i64.shr_s`. -/
theorem x64Sar_eq_wasmI64ShrS (x k : Word64) : x64Sar x k = wasmI64ShrS x k := by
  unfold x64Sar wasmI64ShrS; rw [x64_mask_eq_wasm_mod]

/-! ## Section 3: Exact Two's-Complement Arithmetic Semantics of `shl` and `sar` -/

/-- Theorem 3: Wrapping left shift `x <<< s` equals two's-complement `ofInt 64 (x.toInt * 2^s)`. -/
theorem shl_eq_ofInt_mul_pow2 (x : Word64) (s : Nat) :
    x <<< s = BitVec.ofInt 64 (x.toInt * (2 ^ s : Nat)) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_shiftLeft]
  have hnat : (x.toNat <<< s : Nat) = x.toNat * 2 ^ s := Nat.shiftLeft_eq x.toNat s
  have hmod : ((x.toNat * 2 ^ s : Nat) : Int).bmod (2 ^ 64) =
              (x.toInt * (2 ^ s : Nat)).bmod (2 ^ 64) := by
    rw [BitVec.toInt_eq_toNat_bmod]
    apply bmod_eq_of_emod_eq
    rw [Int.natCast_mul, Int.mul_emod (a := (x.toNat : Int)),
        Int.mul_emod (a := (x.toNat : Int).bmod (2 ^ 64)), Int.bmod_emod]
  rw [hnat]; exact hmod

/-- Theorem 4: When `x.toInt * 2^s` stays within signed `i64` bounds, `x <<< s` is exact. -/
theorem shl_toInt_exact_of_no_overflow (x : Word64) (s : Nat)
    (hfit : inI64Range (x.toInt * (2 ^ s : Nat))) :
    (x <<< s).toInt = x.toInt * (2 ^ s : Nat) := by
  rw [shl_eq_ofInt_mul_pow2, toInt_ofInt_of_inI64Range _ hfit]

/-- Theorem 5: Arithmetic right shift `sshiftRight x s` is exact floor division by `2^s`. -/
theorem sar_toInt_eq_ediv_pow2 (x : Word64) (s : Nat) :
    (BitVec.sshiftRight x s).toInt = x.toInt / (2 ^ s : Nat) := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]

/-- Theorem 6: `wasmI64ShrS` / `x64Sar` equals exact floor division by `2^(k mod 64)`. -/
theorem wasmI64ShrS_toInt_eq_ediv (x k : Word64) :
    (wasmI64ShrS x k).toInt = x.toInt / (2 ^ (k.toNat % 64) : Nat) :=
  sar_toInt_eq_ediv_pow2 x (k.toNat % 64)

/-- Theorem 7: `shl` composition `(x <<< a) <<< b = x <<< (a + b)`. -/
theorem shl_compose (x : Word64) (a b : Nat) : (x <<< a) <<< b = x <<< (a + b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_shiftLeft]
  by_cases hi : i < 64
  · by_cases h1 : i < b
    · have h2 : i < a + b := by omega
      simp [hi, h1, h2]
    · by_cases h2 : i - b < a
      · have h3 : i < a + b := by omega
        simp [hi, h1, h2, h3]
      · have h3 : ¬ (i < a + b) := by omega
        have h4 : i - b < 64 := by omega
        have h5 : i - b - a = i - (a + b) := by omega
        simp [hi, h1, h2, h3, h4, h5]
  · simp [hi]

/-- Theorem 8: `sar` composition `sar (sar x a) b = sar x (a + b)`. -/
theorem sar_compose (x : Word64) (a b : Nat) :
    BitVec.sshiftRight (BitVec.sshiftRight x a) b = BitVec.sshiftRight x (a + b) := by
  apply BitVec.eq_of_toInt_eq
  rw [sar_toInt_eq_ediv_pow2, sar_toInt_eq_ediv_pow2, sar_toInt_eq_ediv_pow2]
  rw [Int.ediv_ediv_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_mul, ← Nat.pow_add]

/-! ## Section 4: Exact Bit-63 Semantics (`s = 63`) & Signed `shl`–`sar` Round-Trip -/

/-- Theorem 9 (Bit-63 Left Shift): `x <<< 63` isolates bit 0 into bit 63 (`SIGN_BIT63` or `0`). -/
theorem shl63_eq_ite_lsb (x : Word64) :
    x <<< 63 = if x.getLsbD 0 then SIGN_BIT63 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hlsb : x.getLsbD 0 = decide (x.toNat % 2 = 1) := by
    rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
  rw [hlsb]
  have hmod : (x.toNat * 2 ^ 63) % 2 ^ 64 = (x.toNat % 2) * 2 ^ 63 := by omega
  have hsb : SIGN_BIT63.toNat = 2 ^ 63 := by decide
  have hz : (0#64 : Word64).toNat = 0 := rfl
  rw [hmod]
  by_cases hodd : x.toNat % 2 = 1
  · simp [hodd, hsb]
  · have heven : x.toNat % 2 = 0 := by omega
    simp [heven, hz]

/-- Theorem 10 (Signed Bit-63 Left Shift): `(x <<< 63).toInt` is `I64_MIN` if bit 0 is 1 else `0`. -/
theorem shl63_toInt (x : Word64) :
    (x <<< 63).toInt = if x.getLsbD 0 then I64_MIN else 0 := by
  rw [shl63_eq_ite_lsb]; cases x.getLsbD 0 <;> decide

/-- Theorem 11 (Signed Bit-63 `sar`): `(sar x 63).toInt = -1` if `x.toInt < 0` else `0`. -/
theorem sar63_toInt (x : Word64) :
    (BitVec.sshiftRight x 63).toInt = if x.toInt < 0 then -1 else 0 := by
  rw [sar_toInt_eq_ediv_pow2]
  have hr := toInt_inI64Range x
  unfold inI64Range I64_MIN I64_MAX at hr
  by_cases hneg : x.toInt < 0
  · simp only [hneg, ↓reduceIte]; omega
  · simp only [hneg, ↓reduceIte]; omega

/-- Theorem 12 (Bit-63 Arithmetic Right Shift): `sar x 63` broadcasts bit 63 across all 64 bits. -/
theorem sar63_eq_sign_mask (x : Word64) :
    BitVec.sshiftRight x 63 = if x.msb then ALL_ONES else 0#64 := by
  apply BitVec.eq_of_toInt_eq
  rw [sar63_toInt]
  have hall : ALL_ONES.toInt = -1 := by decide
  have hz : (0#64 : Word64).toInt = 0 := rfl
  by_cases hneg : x.toInt < 0
  · have hm : x.msb = true := (msb_true_iff_toInt_neg x).mpr hneg
    simp [hneg, hm, hall]
  · have hm : x.msb = false := (msb_false_iff_toInt_nonneg x).mpr (by omega)
    simp [hneg, hm, hz]

/-- Theorem 13 (`shl 63` followed by `sar 63` sign-extends bit 0 to all 64 bits). -/
theorem sar63_shl63_eq_lsb_mask (x : Word64) :
    BitVec.sshiftRight (x <<< 63) 63 = if x.getLsbD 0 then ALL_ONES else 0#64 := by
  rw [shl63_eq_ite_lsb]; cases x.getLsbD 0 <;> decide

/-- Theorem 14 (Sign-Extension Bit-Level Law): for `s < 64`, `sar (x <<< s) s` preserves
    low `64 - s` bits of `x` and sign-extends bit `63 - s` across upper bits. -/
theorem sar_shl_getLsbD (x : Word64) (s : Nat) (hs : s < 64) (i : Nat) (hi : i < 64) :
    (BitVec.sshiftRight (x <<< s) s).getLsbD i =
      if i < 64 - s then x.getLsbD i else x.getLsbD (63 - s) := by
  have hnotge : ¬ (64 ≤ i) := by omega
  rw [BitVec.getLsbD_sshiftRight]
  by_cases hlt : i < 64 - s
  · have hsum : s + i < 64 := by omega
    have hge : ¬ (s + i < s) := by omega
    have hsub : s + i - s = i := by omega
    simp [hlt, hsum, hnotge, hge, hsub, BitVec.getLsbD_eq_getElem hi]
  · have hsum : ¬ (s + i < 64) := by omega
    have h63 : (64 - 1 : Nat) < 64 := by decide
    have hge : ¬ ((64 - 1 : Nat) < s) := by omega
    have hlt63 : 63 - s < 64 := by omega
    simp [hlt, hsum, hnotge, BitVec.msb_eq_getLsbD_last, h63, hge, BitVec.getLsbD_eq_getElem hlt63]

/-- Theorem 15 (Exact Signed `shl`–`sar` Round-Trip Biconditional):
    For `s < 64`, `sar (x <<< s) s = x` holds if and only if `x.toInt * 2^s` does not
    overflow signed `i64` (`inI64Range (x.toInt * 2^s)`). -/
theorem sar_shl_eq_self_iff_no_overflow (x : Word64) (s : Nat) (hs : s < 64) :
    BitVec.sshiftRight (x <<< s) s = x ↔ inI64Range (x.toInt * (2 ^ s : Nat)) := by
  constructor
  · intro heq
    have hmul : (x <<< s).toInt = x.toInt * (2 ^ s : Nat) := by
      have hdiv : (x <<< s).toInt / (2 ^ s : Nat) = x.toInt := by
        rw [← sar_toInt_eq_ediv_pow2, heq]
      have hrem : (x <<< s).toInt % (2 ^ s : Nat) = 0 := by
        rw [shl_eq_ofInt_mul_pow2, BitVec.toInt_ofInt]
        have hdvd : ((2 ^ s : Nat) : Int) ∣ (2 ^ 64 : Nat) := by
          have : 2 ^ 64 = 2 ^ s * 2 ^ (64 - s) := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hs)]
          exact ⟨(2 ^ (64 - s) : Nat), by exact_mod_cast this⟩
        have hbmod_mod : ((x.toInt * (2 ^ s : Nat)).bmod (2 ^ 64)) % (2 ^ s : Nat) =
                         (x.toInt * (2 ^ s : Nat)) % (2 ^ s : Nat) := by
          have hmod64 : ((x.toInt * (2 ^ s : Nat)).bmod (2 ^ 64)) % (2 ^ 64 : Nat) =
                        (x.toInt * (2 ^ s : Nat)) % (2 ^ 64 : Nat) := Int.bmod_emod
          rw [← Int.emod_emod_of_dvd ((x.toInt * (2 ^ s : Nat)).bmod (2 ^ 64)) hdvd,
              hmod64, Int.emod_emod_of_dvd _ hdvd]
        rw [hbmod_mod, Int.mul_emod_left]
      have hdecomp := Int.mul_ediv_add_emod (x <<< s).toInt (2 ^ s : Nat)
      rw [hdiv, hrem, Int.add_zero, Int.mul_comm] at hdecomp
      exact hdecomp.symm
    rw [← hmul]; exact toInt_inI64Range (x <<< s)
  · intro hfit
    apply BitVec.eq_of_toInt_eq
    rw [sar_toInt_eq_ediv_pow2, shl_toInt_exact_of_no_overflow x s hfit]
    exact Int.mul_ediv_cancel x.toInt (Int.ne_of_gt (pow2_pos_int s))

/-- Theorem 16 (Bit-63 Exact Round-Trip Classification):
    `sar (x <<< 63) 63 = x` holds iff `x = 0` or `x = -1` (`ALL_ONES`). -/
theorem sar63_shl63_eq_self_iff (x : Word64) :
    BitVec.sshiftRight (x <<< 63) 63 = x ↔ x = 0#64 ∨ x = ALL_ONES := by
  rw [sar63_shl63_eq_lsb_mask]
  cases h0 : x.getLsbD 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => Or.inl h.symm, fun h => by rcases h with rfl | rfl; exact rfl; revert h0; decide⟩
  · simp only [↓reduceIte]
    exact ⟨fun h => Or.inr h.symm, fun h => by rcases h with rfl | rfl; (revert h0; decide); exact rfl⟩

/-! ## Section 5: ZED-025 Guarded Wasm Lowering (`emit_safe_i64_shift_seq`) -/

/-- Wasm `i64.ge_u(s, 64)` out-of-range guard predicate from `genie_ops.zed`. -/
def wasmGeU64 (s : Word64) : Bool := decide (64 ≤ s.toNat)

/-- ZED-025 guarded Wasm `shl_i64`: returns `0` when `i64.ge_u(s, 64)` else `wasmI64Shl x s`. -/
def zed025SafeShl (x s : Word64) : Word64 :=
  if wasmGeU64 s then 0#64 else wasmI64Shl x s

/-- ZED-025 guarded Wasm `shrs_i64`: returns `sar x 63` when `i64.ge_u(s, 64)` else `wasmI64ShrS x s`. -/
def zed025SafeShrS (x s : Word64) : Word64 :=
  if wasmGeU64 s then BitVec.sshiftRight x 63 else wasmI64ShrS x s

/-- Theorem 17 (Single Unsigned Guard Captures Both Signed OOB Sides):
    `i64.ge_u(s, 64)` is true iff `s.toInt < 0 ∨ 64 ≤ s.toInt`. -/
theorem wasmGeU64_iff_signed_oob (s : Word64) :
    wasmGeU64 s = true ↔ s.toInt < 0 ∨ 64 ≤ s.toInt := by
  unfold wasmGeU64; rw [decide_eq_true_eq]
  have hlt := s.isLt
  by_cases hneg : s.toInt < 0
  · have hmsb : s.msb = true := (msb_true_iff_toInt_neg s).mpr hneg
    have hge : 2 ^ 63 ≤ s.toNat := by
      have := BitVec.msb_eq_decide s; rw [hmsb] at this
      have := of_decide_eq_true this.symm; omega
    exact ⟨fun _ => Or.inl hneg, fun _ => by omega⟩
  · have hnn : 0 ≤ s.toInt := by omega
    have htoInt : s.toInt = (s.toNat : Int) := by
      have hmsb : s.msb = false := (msb_false_iff_toInt_nonneg s).mpr hnn
      rw [BitVec.toInt_eq_msb_cond, hmsb]; simp
    omega

/-- Theorem 18 (In-Range Parity for `shl`): For `0 ≤ s.toInt < 64`, ZED-025 guarded `shl`
    matches both x86-64 `shl` and Wasm `i64.shl` bit-for-bit. -/
theorem zed025SafeShl_in_range_parity (x s : Word64)
    (hs0 : 0 ≤ s.toInt) (hs64 : s.toInt < 64) :
    zed025SafeShl x s = x64Shl x s ∧ zed025SafeShl x s = wasmI64Shl x s := by
  have hguard : wasmGeU64 s = false := by
    cases hg : wasmGeU64 s
    · rfl
    · have hoob := (wasmGeU64_iff_signed_oob s).mp hg; omega
  simp only [zed025SafeShl, hguard, Bool.false_eq_true, ↓reduceIte, x64Shl_eq_wasmI64Shl, and_self]

/-- Theorem 19 (In-Range Parity for `shr_s`/`sar`): For `0 ≤ s.toInt < 64`, ZED-025 guarded
    `shr_s` matches both x86-64 `sar` and Wasm `i64.shr_s` bit-for-bit. -/
theorem zed025SafeShrS_in_range_parity (x s : Word64)
    (hs0 : 0 ≤ s.toInt) (hs64 : s.toInt < 64) :
    zed025SafeShrS x s = x64Sar x s ∧ zed025SafeShrS x s = wasmI64ShrS x s := by
  have hguard : wasmGeU64 s = false := by
    cases hg : wasmGeU64 s
    · rfl
    · have hoob := (wasmGeU64_iff_signed_oob s).mp hg; omega
  simp only [zed025SafeShrS, hguard, Bool.false_eq_true, ↓reduceIte, x64Sar_eq_wasmI64ShrS, and_self]

/-- Theorem 20 (OOB `shl` Zeroing): Both negative and `≥ 64` shift counts yield `0`. -/
theorem zed025SafeShl_oob_zero (x s : Word64) (hoob : s.toInt < 0 ∨ 64 ≤ s.toInt) :
    zed025SafeShl x s = 0#64 := by
  have hg : wasmGeU64 s = true := (wasmGeU64_iff_signed_oob s).mpr hoob
  simp [zed025SafeShl, hg]

/-- Theorem 21 (OOB `shr_s` Sign Saturation): Both negative and `≥ 64` shift counts saturate
    to `sar x 63` (`-1` if `x.toInt < 0`, `0` otherwise). -/
theorem zed025SafeShrS_oob_saturate (x s : Word64) (hoob : s.toInt < 0 ∨ 64 ≤ s.toInt) :
    zed025SafeShrS x s = BitVec.sshiftRight x 63 ∧
    (zed025SafeShrS x s).toInt = if x.toInt < 0 then -1 else 0 := by
  have hg : wasmGeU64 s = true := (wasmGeU64_iff_signed_oob s).mpr hoob
  have heq : zed025SafeShrS x s = BitVec.sshiftRight x 63 := by simp [zed025SafeShrS, hg]
  exact ⟨heq, by rw [heq]; exact sar63_toInt x⟩

/-- Theorem 22 (Signed Range Contraction of ZED-025 `shr_s`):
    Non-negative inputs stay in `[0, x.toInt]`; negative inputs stay in `[x.toInt, -1]`. -/
theorem zed025SafeShrS_signed_bounds (x s : Word64) :
    (0 ≤ x.toInt → 0 ≤ (zed025SafeShrS x s).toInt ∧ (zed025SafeShrS x s).toInt ≤ x.toInt) ∧
    (x.toInt < 0 → x.toInt ≤ (zed025SafeShrS x s).toInt ∧ (zed025SafeShrS x s).toInt ≤ -1) := by
  have hsar_bounds : ∀ n : Nat,
      (0 ≤ x.toInt → 0 ≤ (BitVec.sshiftRight x n).toInt ∧ (BitVec.sshiftRight x n).toInt ≤ x.toInt) ∧
      (x.toInt < 0 → x.toInt ≤ (BitVec.sshiftRight x n).toInt ∧ (BitVec.sshiftRight x n).toInt ≤ -1) := by
    intro n
    rw [sar_toInt_eq_ediv_pow2]
    have hd : (1 : Int) ≤ (2 ^ n : Nat) := by have := pow2_pos_nat n; omega
    constructor
    · intro hnn
      exact ⟨Int.ediv_nonneg hnn (by omega), Int.ediv_le_self (2 ^ n : Nat) hnn⟩
    · intro hneg
      have hdec := Int.mul_ediv_add_emod x.toInt (2 ^ n : Nat)
      have hrem : 0 ≤ x.toInt % (2 ^ n : Nat) := Int.emod_nonneg x.toInt (by omega)
      have hle : x.toInt / (2 ^ n : Nat) ≤ -1 := by
        by_cases hqnn : 0 ≤ x.toInt / (2 ^ n : Nat)
        · have hmul : 0 ≤ (2 ^ n : Nat) * (x.toInt / (2 ^ n : Nat)) :=
            Int.mul_nonneg (by omega) hqnn
          omega
        · omega
      have hge : x.toInt ≤ x.toInt / (2 ^ n : Nat) := by
        have hrem_lt : x.toInt % (2 ^ n : Nat) < (2 ^ n : Nat) := Int.emod_lt_of_pos x.toInt (by omega)
        have hmul : ((2 ^ n : Nat) - 1 : Int) * (x.toInt / (2 ^ n : Nat)) ≤ ((2 ^ n : Nat) - 1 : Int) * (-1) :=
          Int.mul_le_mul_of_nonneg_left hle (by omega)
        rw [Int.sub_mul, Int.one_mul] at hmul
        omega
      exact ⟨hge, hle⟩
  unfold zed025SafeShrS wasmI64ShrS
  split <;> exact hsar_bounds _

/-- Theorem 23 (Universal Sign Preservation of ZED-025 `shr_s` for ALL `x, s : Word64`). -/
theorem zed025SafeShrS_preserves_msb (x s : Word64) :
    (zed025SafeShrS x s).msb = x.msb := by
  have hb := zed025SafeShrS_signed_bounds x s
  by_cases hneg : x.toInt < 0
  · have h1 : x.msb = true := (msb_true_iff_toInt_neg x).mpr hneg
    have h2 : (zed025SafeShrS x s).msb = true := (msb_true_iff_toInt_neg _).mpr (by have := hb.2 hneg; omega)
    rw [h1, h2]
  · have h1 : x.msb = false := (msb_false_iff_toInt_nonneg x).mpr (by omega)
    have h2 : (zed025SafeShrS x s).msb = false := (msb_false_iff_toInt_nonneg _).mpr (hb.1 (by omega)).1
    rw [h1, h2]

/-! ## Section 6: Negative-Control Counterexamples -/

/-- Negative Control 1: `shl(1, 63)` wraps into `I64_MIN` (`SIGN_BIT63`) and breaks signed
    `sar(shl(x, 63), 63) = x` round-trip (why pre-ZED-025 checked `shl` trapped). -/
theorem neg_ctrl_shl_1_63_signed_wrap :
    wasmI64Shl 1#64 63#64 = SIGN_BIT63 ∧
    (wasmI64Shl 1#64 63#64).toInt = I64_MIN ∧
    wasmI64ShrS (wasmI64Shl 1#64 63#64) 63#64 ≠ 1#64 := by decide

/-- Negative Control 2: Canonical ZED-025 mask `shl(0xffffffff, 32) = 0xffffffff00000000`
    sets bit 63 (`msb = true`) and fails signed `sar` round-trip. -/
theorem neg_ctrl_shl_lo32_32_bit63 :
    wasmI64Shl MASK_LO32 32#64 = MASK_HI32 ∧
    (wasmI64Shl MASK_LO32 32#64).msb = true ∧
    wasmI64ShrS (wasmI64Shl MASK_LO32 32#64) 32#64 ≠ MASK_LO32 := by decide

/-- Negative Control 3: Arithmetic right shift is floor division (`-1 >>s 1 = -1`),
    NOT truncating C-style division (`(-1).tdiv 2 = 0`). -/
theorem neg_ctrl_sar_ne_tdiv_neg_odd :
    (wasmI64ShrS ALL_ONES 1#64).toInt = -1 ∧
    (-1 : Int).tdiv 2 = 0 ∧
    (wasmI64ShrS ALL_ONES 1#64).toInt ≠ (-1 : Int).tdiv 2 := by decide

/-- Negative Control 4: Raw Wasm/x64 mod-64 masking diverges from ZED-025 guarded shifts at `s = 64`. -/
theorem neg_ctrl_raw_vs_zed025_at_64 :
    wasmI64Shl 1#64 64#64 ≠ zed025SafeShl 1#64 64#64 ∧
    wasmI64ShrS (BitVec.ofInt 64 (-8)) 64#64 ≠ zed025SafeShrS (BitVec.ofInt 64 (-8)) 64#64 := by decide

/-- Negative Control 5: Signed `s.toInt ≥ 64` misses negative shift count `s = -1`,
    whereas ZED-025 unsigned `i64.ge_u(s, 64)` catches it cleanly. -/
theorem neg_ctrl_signed_guard_misses_neg_count :
    ¬ (64 ≤ ALL_ONES.toInt) ∧
    wasmGeU64 ALL_ONES = true ∧
    zed025SafeShl 1#64 ALL_ONES = 0#64 ∧
    wasmI64Shl 1#64 ALL_ONES = SIGN_BIT63 := by decide

/-! ## Section 7: Zero-Trust Axiom Audit -/

/-- info: 'ZedVerify.WasmShl63Semantics.x64Shl_eq_wasmI64Shl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x64Shl_eq_wasmI64Shl

/-- info: 'ZedVerify.WasmShl63Semantics.x64Sar_eq_wasmI64ShrS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x64Sar_eq_wasmI64ShrS

/-- info: 'ZedVerify.WasmShl63Semantics.shl_eq_ofInt_mul_pow2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms shl_eq_ofInt_mul_pow2

/--
info: 'ZedVerify.WasmShl63Semantics.sar_shl_eq_self_iff_no_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sar_shl_eq_self_iff_no_overflow

/-- info: 'ZedVerify.WasmShl63Semantics.zed025SafeShl_in_range_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zed025SafeShl_in_range_parity

/-- info: 'ZedVerify.WasmShl63Semantics.zed025SafeShrS_signed_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zed025SafeShrS_signed_bounds

end ZedVerify.WasmShl63Semantics
