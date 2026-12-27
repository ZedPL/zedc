/-!
# ARM64 NEON 2x64-bit (`2D`) & 4x32-bit (`4S`) Lane-Wise Vector Equivalence

Standalone zero-trust Lean 4 formalization (`Init` only, no Mathlib, zero custom
axioms) of ARM64 NEON 128-bit Q-register lane-wise vector `ADD`, `EOR`, `BSL`,
and lane-predicate `select` over `BitVec`:
1. `2D` (`2 × 64-bit`) and `4S` (`4 × 32-bit`) pack/extract round-trip & extensionality.
2. Vectorized lane evaluation equals scalar per-lane evaluation (`ADD`, `EOR`, `BSL`, `select`).
3. Equivalence of lane-wise `ADD` and bit-parallel 128-bit SWAR carry-suppressed addition.
4. Zero cross-lane carry leak & non-interference under adjacent-lane overflow (`2^64` / `2^32`).
5. Compositional equivalence for `NeonExpr` programs and flat-128-bit carry-leak negative controls.
-/

namespace W103Arm64NeonLaneEquiv

/-! ## 1. Bit-Level Extraction Helpers -/

private theorem extractLsb'_xor {w : Nat} (a b : BitVec w) (s len : Nat) :
    (a ^^^ b).extractLsb' s len = a.extractLsb' s len ^^^ b.extractLsb' s len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem extractLsb'_and {w : Nat} (a b : BitVec w) (s len : Nat) :
    (a &&& b).extractLsb' s len = a.extractLsb' s len &&& b.extractLsb' s len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem extractLsb'_or {w : Nat} (a b : BitVec w) (s len : Nat) :
    (a ||| b).extractLsb' s len = a.extractLsb' s len ||| b.extractLsb' s len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem extractLsb'_not {w : Nat} (a : BitVec w) (s len : Nat) (h : s + len ≤ w) :
    (~~~a).extractLsb' s len = ~~~(a.extractLsb' s len) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hsi : s + i < w := by omega
  simp [hi, hsi]

/-! ## 2. 2x64-Bit (`2D`) & 4x32-Bit (`4S`) Layouts -/

/-- Extract 64-bit lane `i` (`0` = `[63:0]`, `1` = `[127:64]`) from a 128-bit Q-register. -/
def lane2D (v : BitVec 128) (i : Fin 2) : BitVec 64 := v.extractLsb' (i.val * 64) 64

/-- Pack two 64-bit lanes into a 128-bit Q-register in little-endian lane order. -/
def pack2D (f : Fin 2 → BitVec 64) : BitVec 128 := f ⟨1, by omega⟩ ++ f ⟨0, by omega⟩

theorem lane2D_pack2D (f : Fin 2 → BitVec 64) (i : Fin 2) : lane2D (pack2D f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rcases i with ⟨i, hi⟩
  have hcases : i = 0 ∨ i = 1 := by omega
  rcases hcases with rfl | rfl
  · simp only [lane2D, pack2D, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      Nat.zero_mul, Nat.zero_add, hk, decide_true, Bool.true_and, ↓reduceIte]
  · have h1 : ¬ (64 + k < 64) := by omega
    have h2 : 64 + k - 64 = k := by omega
    simp only [lane2D, pack2D, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      Nat.one_mul, hk, decide_true, Bool.true_and, h1, ↓reduceIte, h2]

theorem pack2D_lane2D (v : BitVec 128) : pack2D (lane2D v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [pack2D, lane2D, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases hlt : k < 64
  · simp [hlt]
  · have hsub : k - 64 < 64 := by omega
    have hadd : 64 + (k - 64) = k := by omega
    simp [hlt, hsub, hadd]

theorem eq_of_lane2D_eq {a b : BitVec 128} (h : ∀ i : Fin 2, lane2D a i = lane2D b i) : a = b := by
  rw [← pack2D_lane2D a, ← pack2D_lane2D b]; congr 1; funext i; exact h i

/-- Extract 32-bit lane `i` (`0..3`, bits `[32*i+31 : 32*i]`) from a 128-bit Q-register. -/
def lane4S (v : BitVec 128) (i : Fin 4) : BitVec 32 := v.extractLsb' (i.val * 32) 32

/-- Pack four 32-bit lanes into a 128-bit Q-register in little-endian lane order. -/
def pack4S (f : Fin 4 → BitVec 32) : BitVec 128 :=
  (f ⟨3, by omega⟩ ++ f ⟨2, by omega⟩) ++ (f ⟨1, by omega⟩ ++ f ⟨0, by omega⟩)

theorem lane4S_pack4S (f : Fin 4 → BitVec 32) (i : Fin 4) : lane4S (pack4S f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rcases i with ⟨i, hi⟩
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · have h64 : k < 64 := by omega
    simp only [lane4S, pack4S, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      Nat.zero_mul, Nat.zero_add, hk, h64, decide_true, Bool.true_and, ↓reduceIte]
  · have h64 : 32 + k < 64 := by omega
    have h32 : ¬ (32 + k < 32) := by omega
    have hs : 32 + k - 32 = k := by omega
    simp only [lane4S, pack4S, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      Nat.one_mul, hk, h64, h32, hs, decide_true, Bool.true_and, ↓reduceIte]
  · have h64 : ¬ (64 + k < 64) := by omega
    have hs : 64 + k - 64 = k := by omega
    simp only [lane4S, pack4S, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      hk, h64, hs, decide_true, Bool.true_and, ↓reduceIte]
  · have h64 : ¬ (96 + k < 64) := by omega
    have h32 : ¬ (96 + k - 64 < 32) := by omega
    have hs : 96 + k - 64 - 32 = k := by omega
    simp only [lane4S, pack4S, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      hk, h64, h32, hs, decide_true, Bool.true_and, ↓reduceIte]

theorem pack4S_lane4S (v : BitVec 128) : pack4S (lane4S v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [pack4S, lane4S, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h64 : k < 64
  · by_cases h32 : k < 32
    · simp [h64, h32]
    · have hs : k - 32 < 32 := by omega
      have ha : 32 + (k - 32) = k := by omega
      simp [h64, h32, hs, ha]
  · by_cases h96 : k - 64 < 32
    · have ha : 64 + (k - 64) = k := by omega
      simp [h64, h96, ha]
    · have hs : k - 64 - 32 < 32 := by omega
      have ha : 96 + (k - 64 - 32) = k := by omega
      simp [h64, h96, hs, ha]

theorem eq_of_lane4S_eq {a b : BitVec 128} (h : ∀ i : Fin 4, lane4S a i = lane4S b i) : a = b := by
  rw [← pack4S_lane4S a, ← pack4S_lane4S b]; congr 1; funext i; exact h i

/-! ## 3. Bit-Parallel 128-Bit SWAR Carry-Free Addition & NEON `ADD` -/

/-- Lane-wise 2x64-bit NEON addition (`ADD Vd.2D, Vn.2D, Vm.2D`). -/
def neonAdd2D (a b : BitVec 128) : BitVec 128 := pack2D (fun i => lane2D a i + lane2D b i)

/-- Lane-wise 4x32-bit NEON addition (`ADD Vd.4S, Vn.4S, Vm.4S`). -/
def neonAdd4S (a b : BitVec 128) : BitVec 128 := pack4S (fun i => lane4S a i + lane4S b i)

/-- 128-bit mask clearing / selecting the MSB of each 64-bit lane. -/
def swarLowMask2D : BitVec 128 := pack2D (fun _ => BitVec.ofNat 64 (2 ^ 63 - 1))
def swarHiMask2D  : BitVec 128 := pack2D (fun _ => BitVec.ofNat 64 (2 ^ 63))

/-- Bit-parallel 128-bit SWAR realization of `ADD.2D` using a single flat 128-bit `+`. -/
def swarAdd2D (a b : BitVec 128) : BitVec 128 :=
  ((a &&& swarLowMask2D) + (b &&& swarLowMask2D)) ^^^ ((a ^^^ b) &&& swarHiMask2D)

/-- 128-bit mask clearing / selecting the MSB of each 32-bit lane. -/
def swarLowMask4S : BitVec 128 := pack4S (fun _ => BitVec.ofNat 32 (2 ^ 31 - 1))
def swarHiMask4S  : BitVec 128 := pack4S (fun _ => BitVec.ofNat 32 (2 ^ 31))

/-- Bit-parallel 128-bit SWAR realization of `ADD.4S` using a single flat 128-bit `+`. -/
def swarAdd4S (a b : BitVec 128) : BitVec 128 :=
  ((a &&& swarLowMask4S) + (b &&& swarLowMask4S)) ^^^ ((a ^^^ b) &&& swarHiMask4S)

theorem lane2D_neonAdd2D (a b : BitVec 128) (i : Fin 2) :
    lane2D (neonAdd2D a b) i = lane2D a i + lane2D b i := lane2D_pack2D _ i

theorem lane4S_neonAdd4S (a b : BitVec 128) (i : Fin 4) :
    lane4S (neonAdd4S a b) i = lane4S a i + lane4S b i := lane4S_pack4S _ i

private theorem toNat_and_pow_sub_one {w : Nat} (x : BitVec w) (k : Nat) (hk : k ≤ w) :
    (x &&& BitVec.ofNat w (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  have h1 : (x &&& BitVec.ofNat w (2 ^ k - 1)) = BitVec.ofNat w (x.toNat % 2 ^ k) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
      Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    exact Bool.and_comm _ _
  rw [h1, BitVec.toNat_ofNat]
  have hlt : x.toNat % 2 ^ k < 2 ^ w :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) (Nat.pow_le_pow_right (by omega) hk)
  exact Nat.mod_eq_of_lt hlt

private theorem swar_single_lane_add {w : Nat} (hw : 1 ≤ w) (x y : BitVec w) :
    ((x &&& BitVec.ofNat w (2 ^ (w - 1) - 1)) + (y &&& BitVec.ofNat w (2 ^ (w - 1) - 1))) ^^^
      ((x ^^^ y) &&& BitVec.ofNat w (2 ^ (w - 1))) = x + y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hlo_x := toNat_and_pow_sub_one x (w - 1) (by omega)
  have hlo_y := toNat_and_pow_sub_one y (w - 1) (by omega)
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    cases w with
    | zero => omega
    | succ n => simp [Nat.pow_succ]; omega
  have hsum_lt : x.toNat % 2 ^ (w - 1) + y.toNat % 2 ^ (w - 1) < 2 ^ w := by
    have hx := Nat.mod_lt x.toNat (Nat.two_pow_pos (w - 1))
    have hy := Nat.mod_lt y.toNat (Nat.two_pow_pos (w - 1))
    omega
  have hadd_nat :
      ((x &&& BitVec.ofNat w (2 ^ (w - 1) - 1)) +
        (y &&& BitVec.ofNat w (2 ^ (w - 1) - 1))).toNat =
      x.toNat % 2 ^ (w - 1) + y.toNat % 2 ^ (w - 1) := by
    rw [BitVec.toNat_add, hlo_x, hlo_y, Nat.mod_eq_of_lt hsum_lt]
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ofNat,
    hi, decide_true, Bool.true_and, Nat.testBit_two_pow]
  simp only [BitVec.getLsbD, hadd_nat]
  by_cases himsb : w - 1 = i
  · subst himsb
    simp only [decide_true, Bool.and_true]
    have hx_split : x.toNat = x.toNat % 2 ^ (w - 1) + 2 ^ (w - 1) * (x.toNat / 2 ^ (w - 1)) := by
      have := Nat.div_add_mod x.toNat (2 ^ (w - 1)); omega
    have hy_split : y.toNat = y.toNat % 2 ^ (w - 1) + 2 ^ (w - 1) * (y.toNat / 2 ^ (w - 1)) := by
      have := Nat.div_add_mod y.toNat (2 ^ (w - 1)); omega
    have hdiv_add :
        ((x.toNat + y.toNat) % 2 ^ w) / 2 ^ (w - 1) =
        ((x.toNat % 2 ^ (w - 1) + y.toNat % 2 ^ (w - 1)) / 2 ^ (w - 1) +
          x.toNat / 2 ^ (w - 1) + y.toNat / 2 ^ (w - 1)) % 2 := by
      rw [hpow]
      have hpos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos (w - 1)
      have hre : x.toNat + y.toNat =
          (x.toNat % 2 ^ (w - 1) + y.toNat % 2 ^ (w - 1)) +
          2 ^ (w - 1) * (x.toNat / 2 ^ (w - 1) + y.toNat / 2 ^ (w - 1)) := by
        rw [Nat.mul_add]; omega
      have h1 : (x.toNat + y.toNat) / 2 ^ (w - 1) =
          (x.toNat % 2 ^ (w - 1) + y.toNat % 2 ^ (w - 1)) / 2 ^ (w - 1) +
            x.toNat / 2 ^ (w - 1) + y.toNat / 2 ^ (w - 1) := by
        rw [hre, Nat.add_mul_div_left _ _ hpos]; omega
      rw [Nat.mod_mul_left_div_self, h1]
    simp only [BitVec.toNat_add, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv_add]
    have hmod2 : ∀ a b c : Nat,
        (1 &&& (a + b + c) % 2 != 0) =
          ((1 &&& a != 0) ^^ ((1 &&& b != 0) ^^ (1 &&& c != 0))) := by
      intro a b c
      simp only [Nat.one_and_eq_mod_two]
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
        rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
        simp [Nat.add_mod, ha, hb, hc]
    exact (hmod2 _ _ _).symm
  · simp only [himsb, decide_false, Bool.and_false, Bool.xor_false, BitVec.toNat_add]
    have hpow_dvd : 2 ^ (i + 1) ∣ 2 ^ (w - 1) := Nat.pow_dvd_pow 2 (by omega)
    have hpow_dvd_w : 2 ^ (i + 1) ∣ 2 ^ w := Nat.pow_dvd_pow 2 (by omega)
    have hmod_eq :
        (x.toNat % 2 ^ (w - 1) + y.toNat % 2 ^ (w - 1)) % 2 ^ (i + 1) =
        ((x.toNat + y.toNat) % 2 ^ w) % 2 ^ (i + 1) := by
      rw [Nat.mod_mod_of_dvd _ hpow_dvd_w, Nat.add_mod,
          Nat.mod_mod_of_dvd _ hpow_dvd, Nat.mod_mod_of_dvd _ hpow_dvd, ← Nat.add_mod]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    have hdiv_mod : ∀ n : Nat, (n / 2 ^ i) % 2 = (n % 2 ^ (i + 1)) / 2 ^ i := by
      intro n; rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_left_div_self]
    rw [hdiv_mod, hdiv_mod, hmod_eq]

private theorem shift_or_eq_add {n a b : Nat} (hb : b < 2 ^ n) :
    (a <<< n ||| b) = a * 2 ^ n + b := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt hb a, Nat.shiftLeft_eq]

private theorem pack2D_add_no_carry (f g : Fin 2 → BitVec 64)
    (h0 : (f ⟨0, by omega⟩).toNat + (g ⟨0, by omega⟩).toNat < 2 ^ 64) :
    pack2D f + pack2D g = pack2D (fun i => f i + g i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [pack2D, BitVec.toNat_add, BitVec.toNat_append]
  rw [shift_or_eq_add (f ⟨0, by omega⟩).isLt, shift_or_eq_add (g ⟨0, by omega⟩).isLt,
      shift_or_eq_add (Nat.mod_lt _ (by omega)), Nat.mod_eq_of_lt h0]
  omega

private theorem pack4S_add_no_carry (f g : Fin 4 → BitVec 32)
    (h0 : (f ⟨0, by omega⟩).toNat + (g ⟨0, by omega⟩).toNat < 2 ^ 32)
    (h1 : (f ⟨1, by omega⟩).toNat + (g ⟨1, by omega⟩).toNat < 2 ^ 32)
    (h2 : (f ⟨2, by omega⟩).toNat + (g ⟨2, by omega⟩).toNat < 2 ^ 32) :
    pack4S f + pack4S g = pack4S (fun i => f i + g i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [pack4S, BitVec.toNat_add, BitVec.toNat_append]
  have hf0 := (f ⟨0, by omega⟩).isLt; have hg0 := (g ⟨0, by omega⟩).isLt
  have hf1 := (f ⟨1, by omega⟩).isLt; have hg1 := (g ⟨1, by omega⟩).isLt
  have hf2 := (f ⟨2, by omega⟩).isLt; have hg2 := (g ⟨2, by omega⟩).isLt
  have hf3 := (f ⟨3, by omega⟩).isLt; have hg3 := (g ⟨3, by omega⟩).isLt
  rw [shift_or_eq_add hf2, shift_or_eq_add hf0, shift_or_eq_add hg2, shift_or_eq_add hg0,
      shift_or_eq_add (Nat.mod_lt _ (by omega)), shift_or_eq_add (Nat.mod_lt _ (by omega))]
  rw [shift_or_eq_add (n := 64) (by omega), shift_or_eq_add (n := 64) (by omega),
      shift_or_eq_add (n := 64) (by omega)]
  rw [Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  omega

/-- Bit-parallel 128-bit SWAR addition equals lane-wise `ADD.2D` with zero cross-lane carry. -/
theorem swarAdd2D_eq_neonAdd2D (a b : BitVec 128) : swarAdd2D a b = neonAdd2D a b := by
  have hmask : ∀ x : BitVec 128, x &&& swarLowMask2D =
      pack2D (fun i => lane2D x i &&& BitVec.ofNat 64 (2 ^ 63 - 1)) := by
    intro x; apply eq_of_lane2D_eq; intro i
    rw [lane2D_pack2D, lane2D, extractLsb'_and, ← lane2D, ← lane2D, swarLowMask2D, lane2D_pack2D]
  have hnc : (lane2D a ⟨0, by omega⟩ &&& BitVec.ofNat 64 (2 ^ 63 - 1)).toNat +
      (lane2D b ⟨0, by omega⟩ &&& BitVec.ofNat 64 (2 ^ 63 - 1)).toNat < 2 ^ 64 := by
    rw [toNat_and_pow_sub_one _ 63 (by omega), toNat_and_pow_sub_one _ 63 (by omega)]
    have := Nat.mod_lt (lane2D a ⟨0, by omega⟩).toNat (Nat.two_pow_pos 63)
    have := Nat.mod_lt (lane2D b ⟨0, by omega⟩).toNat (Nat.two_pow_pos 63)
    omega
  apply eq_of_lane2D_eq; intro i
  rw [swarAdd2D, hmask a, hmask b, pack2D_add_no_carry _ _ hnc]
  rw [lane2D, extractLsb'_xor, extractLsb'_and, extractLsb'_xor]
  rw [← lane2D, ← lane2D, ← lane2D, ← lane2D, lane2D_pack2D, swarHiMask2D, lane2D_pack2D,
      lane2D_neonAdd2D]
  exact swar_single_lane_add (w := 64) (by omega) (lane2D a i) (lane2D b i)

/-- Bit-parallel 128-bit SWAR addition equals lane-wise `ADD.4S` with zero cross-lane carry. -/
theorem swarAdd4S_eq_neonAdd4S (a b : BitVec 128) : swarAdd4S a b = neonAdd4S a b := by
  have hmask : ∀ x : BitVec 128, x &&& swarLowMask4S =
      pack4S (fun i => lane4S x i &&& BitVec.ofNat 32 (2 ^ 31 - 1)) := by
    intro x; apply eq_of_lane4S_eq; intro i
    rw [lane4S_pack4S, lane4S, extractLsb'_and, ← lane4S, ← lane4S, swarLowMask4S, lane4S_pack4S]
  have hnc : ∀ j : Fin 4, (lane4S a j &&& BitVec.ofNat 32 (2 ^ 31 - 1)).toNat +
      (lane4S b j &&& BitVec.ofNat 32 (2 ^ 31 - 1)).toNat < 2 ^ 32 := by
    intro j
    rw [toNat_and_pow_sub_one _ 31 (by omega), toNat_and_pow_sub_one _ 31 (by omega)]
    have := Nat.mod_lt (lane4S a j).toNat (Nat.two_pow_pos 31)
    have := Nat.mod_lt (lane4S b j).toNat (Nat.two_pow_pos 31)
    omega
  apply eq_of_lane4S_eq; intro i
  rw [swarAdd4S, hmask a, hmask b,
      pack4S_add_no_carry _ _ (hnc ⟨0, by omega⟩) (hnc ⟨1, by omega⟩) (hnc ⟨2, by omega⟩)]
  rw [lane4S, extractLsb'_xor, extractLsb'_and, extractLsb'_xor]
  rw [← lane4S, ← lane4S, ← lane4S, ← lane4S, lane4S_pack4S, swarHiMask4S, lane4S_pack4S,
      lane4S_neonAdd4S]
  exact swar_single_lane_add (w := 32) (by omega) (lane4S a i) (lane4S b i)

/-! ## 4. NEON `EOR` (XOR) and `BSL` (Bitwise & Lane-Predicate Select) -/

/-- 128-bit NEON bitwise XOR (`EOR Vd.16B, Vn.16B, Vm.16B`). -/
def neonXor (a b : BitVec 128) : BitVec 128 := a ^^^ b

/-- Scalar bitwise select over any bit-width `w`: `(m &&& a) ||| (~~~m &&& b)`. -/
def bsl {w : Nat} (m a b : BitVec w) : BitVec w := (m &&& a) ||| (~~~m &&& b)

/-- 128-bit NEON bitwise select (`BSL Vd.16B, Vn.16B, Vm.16B`). -/
def neonBsl (m a b : BitVec 128) : BitVec 128 := bsl m a b

/-- Canonical 2x64-bit & 4x32-bit lane-predicate masks (`allOnes` per true lane, `0` per false). -/
def mask2D (p : Fin 2 → Bool) : BitVec 128 := pack2D (fun i => if p i then BitVec.allOnes 64 else 0)
def mask4S (p : Fin 4 → Bool) : BitVec 128 := pack4S (fun i => if p i then BitVec.allOnes 32 else 0)

theorem bsl_eq_xor_form {w : Nat} (m a b : BitVec w) : bsl m a b = b ^^^ ((a ^^^ b) &&& m) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [bsl, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_xor, hk, decide_true, Bool.true_and]
  cases m.getLsbD k <;> cases a.getLsbD k <;> cases b.getLsbD k <;> rfl

theorem bsl_allOnes {w : Nat} (a b : BitVec w) : bsl (BitVec.allOnes w) a b = a := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [bsl, hk]

theorem bsl_zero {w : Nat} (a b : BitVec w) : bsl (0 : BitVec w) a b = b := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [bsl, hk]

theorem lane2D_neonXor (a b : BitVec 128) (i : Fin 2) :
    lane2D (neonXor a b) i = lane2D a i ^^^ lane2D b i := extractLsb'_xor a b (i.val * 64) 64

theorem lane4S_neonXor (a b : BitVec 128) (i : Fin 4) :
    lane4S (neonXor a b) i = lane4S a i ^^^ lane4S b i := extractLsb'_xor a b (i.val * 32) 32

theorem lane2D_neonBsl (m a b : BitVec 128) (i : Fin 2) :
    lane2D (neonBsl m a b) i = bsl (lane2D m i) (lane2D a i) (lane2D b i) := by
  have hbnd : i.val * 64 + 64 ≤ 128 := by omega
  simp only [lane2D, neonBsl, bsl, extractLsb'_or, extractLsb'_and, extractLsb'_not _ _ _ hbnd]

theorem lane4S_neonBsl (m a b : BitVec 128) (i : Fin 4) :
    lane4S (neonBsl m a b) i = bsl (lane4S m i) (lane4S a i) (lane4S b i) := by
  have hbnd : i.val * 32 + 32 ≤ 128 := by omega
  simp only [lane4S, neonBsl, bsl, extractLsb'_or, extractLsb'_and, extractLsb'_not _ _ _ hbnd]

theorem lane2D_select (p : Fin 2 → Bool) (a b : BitVec 128) (i : Fin 2) :
    lane2D (neonBsl (mask2D p) a b) i = if p i then lane2D a i else lane2D b i := by
  rw [lane2D_neonBsl, mask2D, lane2D_pack2D]
  cases p i
  · exact bsl_zero _ _
  · exact bsl_allOnes _ _

theorem lane4S_select (p : Fin 4 → Bool) (a b : BitVec 128) (i : Fin 4) :
    lane4S (neonBsl (mask4S p) a b) i = if p i then lane4S a i else lane4S b i := by
  rw [lane4S_neonBsl, mask4S, lane4S_pack4S]
  cases p i
  · exact bsl_zero _ _
  · exact bsl_allOnes _ _

/-! ## 5. Zero Cross-Lane Carry Leak & Non-Interference -/

theorem neonAdd2D_no_carry_leak {a1 a2 b1 b2 : BitVec 128} {i : Fin 2}
    (ha : lane2D a1 i = lane2D a2 i) (hb : lane2D b1 i = lane2D b2 i) :
    lane2D (swarAdd2D a1 b1) i = lane2D (swarAdd2D a2 b2) i := by
  rw [swarAdd2D_eq_neonAdd2D, swarAdd2D_eq_neonAdd2D, lane2D_neonAdd2D, lane2D_neonAdd2D, ha, hb]

theorem neonAdd2D_overflow_no_leak (a b : BitVec 128)
    (_hovf : 2 ^ 64 ≤ (lane2D a ⟨0, by omega⟩).toNat + (lane2D b ⟨0, by omega⟩).toNat) :
    lane2D (swarAdd2D a b) ⟨1, by omega⟩ = lane2D a ⟨1, by omega⟩ + lane2D b ⟨1, by omega⟩ := by
  rw [swarAdd2D_eq_neonAdd2D, lane2D_neonAdd2D]

theorem neonAdd4S_no_carry_leak {a1 a2 b1 b2 : BitVec 128} {i : Fin 4}
    (ha : lane4S a1 i = lane4S a2 i) (hb : lane4S b1 i = lane4S b2 i) :
    lane4S (swarAdd4S a1 b1) i = lane4S (swarAdd4S a2 b2) i := by
  rw [swarAdd4S_eq_neonAdd4S, swarAdd4S_eq_neonAdd4S, lane4S_neonAdd4S, lane4S_neonAdd4S, ha, hb]

theorem neonAdd4S_overflow_no_leak (a b : BitVec 128) (k : Nat) (hk : k < 3)
    (_hovf : 2 ^ 32 ≤ (lane4S a ⟨k, by omega⟩).toNat + (lane4S b ⟨k, by omega⟩).toNat) :
    lane4S (swarAdd4S a b) ⟨k + 1, by omega⟩ =
      lane4S a ⟨k + 1, by omega⟩ + lane4S b ⟨k + 1, by omega⟩ := by
  rw [swarAdd4S_eq_neonAdd4S, lane4S_neonAdd4S]

/-! ## 6. Compositional Program Equivalence, Negative Controls & Master Theorem -/

/-- Expression language over NEON vector `ADD`, `EOR`, `BSL`, and lane-predicate `select`. -/
inductive NeonExpr (n : Nat) where
  | var    : Nat → NeonExpr n
  | add    : NeonExpr n → NeonExpr n → NeonExpr n
  | xor    : NeonExpr n → NeonExpr n → NeonExpr n
  | bsl    : NeonExpr n → NeonExpr n → NeonExpr n → NeonExpr n
  | select : (Fin n → Bool) → NeonExpr n → NeonExpr n → NeonExpr n

def evalVec2D (env : Nat → BitVec 128) : NeonExpr 2 → BitVec 128
  | .var k        => env k
  | .add e1 e2    => swarAdd2D (evalVec2D env e1) (evalVec2D env e2)
  | .xor e1 e2    => neonXor (evalVec2D env e1) (evalVec2D env e2)
  | .bsl em e1 e2 => neonBsl (evalVec2D env em) (evalVec2D env e1) (evalVec2D env e2)
  | .select p t f => neonBsl (mask2D p) (evalVec2D env t) (evalVec2D env f)

def evalScalar64 (env : Nat → BitVec 64) (i : Fin 2) : NeonExpr 2 → BitVec 64
  | .var k        => env k
  | .add e1 e2    => evalScalar64 env i e1 + evalScalar64 env i e2
  | .xor e1 e2    => evalScalar64 env i e1 ^^^ evalScalar64 env i e2
  | .bsl em e1 e2 => bsl (evalScalar64 env i em) (evalScalar64 env i e1) (evalScalar64 env i e2)
  | .select p t f => if p i then evalScalar64 env i t else evalScalar64 env i f

def evalVec4S (env : Nat → BitVec 128) : NeonExpr 4 → BitVec 128
  | .var k        => env k
  | .add e1 e2    => swarAdd4S (evalVec4S env e1) (evalVec4S env e2)
  | .xor e1 e2    => neonXor (evalVec4S env e1) (evalVec4S env e2)
  | .bsl em e1 e2 => neonBsl (evalVec4S env em) (evalVec4S env e1) (evalVec4S env e2)
  | .select p t f => neonBsl (mask4S p) (evalVec4S env t) (evalVec4S env f)

def evalScalar32 (env : Nat → BitVec 32) (i : Fin 4) : NeonExpr 4 → BitVec 32
  | .var k        => env k
  | .add e1 e2    => evalScalar32 env i e1 + evalScalar32 env i e2
  | .xor e1 e2    => evalScalar32 env i e1 ^^^ evalScalar32 env i e2
  | .bsl em e1 e2 => bsl (evalScalar32 env i em) (evalScalar32 env i e1) (evalScalar32 env i e2)
  | .select p t f => if p i then evalScalar32 env i t else evalScalar32 env i f

theorem evalVec2D_lane_equiv (env : Nat → BitVec 128) (e : NeonExpr 2) (i : Fin 2) :
    lane2D (evalVec2D env e) i = evalScalar64 (fun k => lane2D (env k) i) i e := by
  induction e with
  | var k => rfl
  | add _ _ ih1 ih2 =>
      simp only [evalVec2D, evalScalar64, swarAdd2D_eq_neonAdd2D, lane2D_neonAdd2D, ih1, ih2]
  | xor _ _ ih1 ih2 => simp only [evalVec2D, evalScalar64, lane2D_neonXor, ih1, ih2]
  | bsl _ _ _ ihm ih1 ih2 => simp only [evalVec2D, evalScalar64, lane2D_neonBsl, ihm, ih1, ih2]
  | select _ _ _ iht ihf => simp only [evalVec2D, evalScalar64, lane2D_select, iht, ihf]

theorem evalVec4S_lane_equiv (env : Nat → BitVec 128) (e : NeonExpr 4) (i : Fin 4) :
    lane4S (evalVec4S env e) i = evalScalar32 (fun k => lane4S (env k) i) i e := by
  induction e with
  | var k => rfl
  | add _ _ ih1 ih2 =>
      simp only [evalVec4S, evalScalar32, swarAdd4S_eq_neonAdd4S, lane4S_neonAdd4S, ih1, ih2]
  | xor _ _ ih1 ih2 => simp only [evalVec4S, evalScalar32, lane4S_neonXor, ih1, ih2]
  | bsl _ _ _ ihm ih1 ih2 => simp only [evalVec4S, evalScalar32, lane4S_neonBsl, ihm, ih1, ih2]
  | select _ _ _ iht ihf => simp only [evalVec4S, evalScalar32, lane4S_select, iht, ihf]

/-- Negative control: flat 128-bit `BitVec.add` leaks a carry across the `2D` lane boundary. -/
theorem flat_add128_leaks_carry_2D :
    ∃ a b : BitVec 128,
      lane2D (a + b) ⟨1, by omega⟩ ≠ lane2D a ⟨1, by omega⟩ + lane2D b ⟨1, by omega⟩ := by
  refine ⟨BitVec.ofNat 128 (2 ^ 64 - 1), BitVec.ofNat 128 1, ?_⟩; decide

/-- Negative control: flat 128-bit `BitVec.add` leaks a carry across the `4S` lane boundary. -/
theorem flat_add128_leaks_carry_4S :
    ∃ a b : BitVec 128,
      lane4S (a + b) ⟨1, by omega⟩ ≠ lane4S a ⟨1, by omega⟩ + lane4S b ⟨1, by omega⟩ := by
  refine ⟨BitVec.ofNat 128 (2 ^ 32 - 1), BitVec.ofNat 128 1, ?_⟩; decide

/-- Master theorem bundling `2D`/`4S` lane equivalence, SWAR zero-carry equivalence,
    and flat 128-bit carry-leak negative controls. -/
theorem arm64_neon_lane_equiv_master :
    (∀ env (e : NeonExpr 2) i,
        lane2D (evalVec2D env e) i = evalScalar64 (fun k => lane2D (env k) i) i e) ∧
    (∀ env (e : NeonExpr 4) i,
        lane4S (evalVec4S env e) i = evalScalar32 (fun k => lane4S (env k) i) i e) ∧
    (∀ a b, swarAdd2D a b = neonAdd2D a b) ∧
    (∀ a b, swarAdd4S a b = neonAdd4S a b) ∧
    (∃ a b : BitVec 128,
        lane2D (a + b) ⟨1, by omega⟩ ≠ lane2D a ⟨1, by omega⟩ + lane2D b ⟨1, by omega⟩) ∧
    (∃ a b : BitVec 128,
        lane4S (a + b) ⟨1, by omega⟩ ≠ lane4S a ⟨1, by omega⟩ + lane4S b ⟨1, by omega⟩) :=
  ⟨evalVec2D_lane_equiv, evalVec4S_lane_equiv, swarAdd2D_eq_neonAdd2D, swarAdd4S_eq_neonAdd4S,
   flat_add128_leaks_carry_2D, flat_add128_leaks_carry_4S⟩

end W103Arm64NeonLaneEquiv
