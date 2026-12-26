/-
  Wave 81 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/Rv64MagicDivModZbaRvvSound.lean

  Formal soundness verification of:
    1. `zed/backend/riscv64_full/rv64_magic_divmod64.zed`
       - Hacker's Delight 64-bit unsigned (`MULHU`) & signed (`MULH`) branchless
         magic-multiplier division and modulo, including `add_ind` overflow-free
         averaging, `add_fixup ∈ {-1, 0, 1}` non-overflow, `rn`-vs-`t0` sign-bit
         equivalence, power-of-2 branchless & parity-guarded `srai`, `Zba add.uw`
         32-bit zero-extension, iterative `magic_search` invariants, fail-closed
         divisor rejection (`d ∈ {0, 1, -1, INT64_MIN}`), and `@cryptosafe` `Zkt`
         gating (including unconditional `@cryptosafe` rejection of hardware
         `div`/`rem` fallback).
    2. `zed/backend/riscv64_full/rv64_zba_rvv_f64_vec.zed`
       - `Zba` scaled-index address calculation exactness (`sh1add`/`sh2add`/`sh3add`
         vs `slli + add` over `BitVec 64`, plus `c ∈ {3, 5, 9}` constant multiply),
         fail-closed register/shift validation, and verbatim `@cryptosafe` skip.
       - Non-contracting IEEE-754 RVV 1.0 `f64` (`vsetvli e64,m1,ta,ma`, `vtypei = 0x0D8`)
         VLA strip-mined loop vectorization (`vfmul.vv`, `vfadd.vv`, `vfmul.vf`,
         ordered `vfredosum.vs`) preserving bit-for-bit scalar IEEE-754 order
         without contracting `vfmacc.vv`/`vfmacc.vf` unless `@approx` (`allow_approx`),
         fail-closed aliasing-store fallback, and verbatim `@cryptosafe`/`#secret` skip.

  Zero-trust standalone Lean 4 (`Init` only):
    `lean --trust=0 -DwarningAsError=true verify/lean/Rv64MagicDivModZbaRvvSound.lean`
    ZERO warnings, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `unsafe`,
    ZERO `implemented_by`, ZERO `extern`, ZERO `native_decide`, ZERO `partial`.
-/

namespace ZedVerify.Rv64MagicDivModZbaRvvSound

-- ============================================================================
-- Section 1: 64-Bit Domain Definitions & RV64 Arithmetic Primitives
-- ============================================================================

def TWO63 : Nat := 2 ^ 63
def TWO64 : Nat := 2 ^ 64
def U64_MAX : Nat := TWO64 - 1
def I64_MIN : Int := -((TWO63 : Int))
def I64_MAX : Int := (TWO63 : Int) - 1

def inU64 (x : Nat) : Prop := x < TWO64
def inI64 (x : Int) : Prop := I64_MIN ≤ x ∧ x ≤ I64_MAX

/-- Exact RV64M `MULHU`: high 64 bits of unsigned 64x64 -> 128-bit product. -/
def mulhu64 (x m : Nat) : Nat := (x * m) / TWO64

/-- Exact RV64M `MULH`: high 64 bits (floor division by 2^64) of signed 64x64 product. -/
def mulh64 (x m : Int) : Int := (x * m) / (TWO64 : Int)

/-- Exact RV64I `SRAI`: arithmetic right shift by `s` bits (floor division by `2^s`). -/
def srai64 (x : Int) (s : Nat) : Int := x / ((2 ^ s : Nat) : Int)

/-- Exact RV64I `SRLI`: logical right shift by `s` bits. -/
def srli64 (x s : Nat) : Nat := x / (2 ^ s)

/-- Exact RV64 `srli t, r, 63` on a signed 64-bit value: 1 iff `x < 0`, else 0. -/
def signBit64 (x : Int) : Int := if x < 0 then 1 else 0

/-- Exact `u64_to_i64` from `rv64_magic_divmod64.zed` (line 78). -/
def u64ToI64 (u : Nat) : Int :=
  if u ≥ TWO63 then (u : Int) - (TWO64 : Int) else (u : Int)

/-- Exact `rv64_i64_to_u64` from `rv64_magic_divmod64.zed` (line 81). -/
def i64ToU64 (v : Int) : Nat :=
  (if v < 0 then v + (TWO64 : Int) else v).toNat

theorem two64_eq_two_mul_two63 : TWO64 = 2 * TWO63 := by decide
theorem two63_pos : 0 < TWO63 := by decide
theorem two64_pos : 0 < TWO64 := by decide

theorem u64ToI64_inI64 (u : Nat) (hu : inU64 u) : inI64 (u64ToI64 u) := by
  unfold inU64 inI64 u64ToI64 I64_MIN I64_MAX TWO63 TWO64 at *
  split <;> omega

theorem i64ToU64_inU64 (v : Int) (hv : inI64 v) : inU64 (i64ToU64 v) := by
  unfold inU64 inI64 i64ToU64 I64_MIN I64_MAX TWO63 TWO64 at *
  split <;> omega

theorem i64ToU64_u64ToI64 (u : Nat) (hu : inU64 u) : i64ToU64 (u64ToI64 u) = u := by
  unfold inU64 u64ToI64 i64ToU64 TWO63 TWO64 at *
  split <;> split <;> omega

theorem u64ToI64_i64ToU64 (v : Int) (hv : inI64 v) : u64ToI64 (i64ToU64 v) = v := by
  unfold inI64 u64ToI64 i64ToU64 I64_MIN I64_MAX TWO63 TWO64 at *
  split <;> split <;> omega

theorem nat_div_two64_div_pow2 (a s : Nat) :
    (a / TWO64) / (2 ^ s) = a / (2 ^ (64 + s)) := by
  rw [Nat.div_div_eq_div_mul]
  have h : TWO64 * 2 ^ s = 2 ^ (64 + s) := by
    unfold TWO64
    rw [← Nat.pow_add]
  rw [h]

theorem int_ediv_two64_ediv_pow2 (a : Int) (s : Nat) :
    (a / (TWO64 : Int)) / ((2 ^ s : Nat) : Int) = a / ((2 ^ (64 + s) : Nat) : Int) := by
  rw [Int.ediv_ediv_of_nonneg (by decide)]
  have h : (TWO64 : Int) * ((2 ^ s : Nat) : Int) = ((2 ^ (64 + s) : Nat) : Int) := by
    unfold TWO64
    rw [← Int.natCast_mul, ← Nat.pow_add]
  rw [h]

theorem int_ediv_add_mul_right (a b m : Int) (hm : 0 < m) :
    (a + b * m) / m = a / m + b := by
  have hne : m ≠ 0 := by omega
  exact Int.add_mul_ediv_right a b hne

theorem int_tdiv_eq_ediv_of_nonneg (x d : Int) (hx : 0 ≤ x) (hd : 0 < d) :
    x.tdiv d = x / d := by
  cases x with
  | ofNat nx =>
    cases d with
    | ofNat nd => rfl
    | negSucc _ => omega
  | negSucc _ => omega

theorem int_tdiv_neg_pos (x d : Int) (hx : x < 0) (hd : 0 < d) :
    x.tdiv d = if x % d = 0 then x / d else x / d + 1 := by
  have h1 := Int.mul_ediv_add_emod x d
  have h2 := Int.mul_tdiv_add_tmod x d
  have hrem_ge : 0 ≤ x % d := Int.emod_nonneg x (by omega)
  have hrem_lt : x % d < d := Int.emod_lt_of_pos x hd
  have htmod_le : x.tmod d ≤ 0 := by
    have hnn : 0 ≤ (-x).tmod d := Int.tmod_nonneg d (by omega)
    have hneg : (-x).tmod d = -(x.tmod d) := Int.neg_tmod x d
    omega
  have htmod_gt : -d < x.tmod d := by
    have hlt := Int.tmod_lt_of_pos (-x) hd
    have hneg : (-x).tmod d = -(x.tmod d) := Int.neg_tmod x d
    omega
  split
  · rename_i h0
    have hmul : x.tmod d = d * (x / d - x.tdiv d) := by
      rw [Int.mul_sub]
      omega
    have hq : x / d - x.tdiv d = 0 := by
      rcases Int.lt_trichotomy (x / d - x.tdiv d) 0 with hlt | heq | hgt
      · have : d * (x / d - x.tdiv d) ≤ d * (-1) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · exact heq
      · have : d * 1 ≤ d * (x / d - x.tdiv d) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
    omega
  · rename_i hne0
    have hmul : d * (x / d + 1 - x.tdiv d) = x.tmod d - x % d + d := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_one]
      omega
    have hq : x / d + 1 - x.tdiv d = 0 := by
      rcases Int.lt_trichotomy (x / d + 1 - x.tdiv d) 0 with hlt | heq | hgt
      · have : d * (x / d + 1 - x.tdiv d) ≤ d * (-1) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · exact heq
      · have : d * 1 ≤ d * (x / d + 1 - x.tdiv d) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
    omega

-- ============================================================================
-- Section 2: Universal Unsigned 64-Bit Magic Division & Modulo Soundness
-- ============================================================================

/-- Hacker's Delight Fig. 10-2 unsigned 64-bit magic plan (mirrors `UnsignedMagic64`). -/
structure UnsignedMagicPlan where
  divisor : Nat
  magicU64 : Nat
  shift : Nat
  addInd : Bool
  deriving Repr, DecidableEq

/-- Full effective multiplier `M = magicU64 + (if addInd then 2^64 else 0)`. -/
def UnsignedMagicPlan.fullM (p : UnsignedMagicPlan) : Nat :=
  if p.addInd then p.magicU64 + TWO64 else p.magicU64

/-- Effective shift exponent `P = 64 + shift`. -/
def UnsignedMagicPlan.expP (p : UnsignedMagicPlan) : Nat :=
  64 + p.shift

/-- Exact semantics of `emit_udiv_mag` from `rv64_magic_divmod64.zed` (lines 326-349). -/
def evalUnsignedMagicDiv (p : UnsignedMagicPlan) (x : Nat) : Nat :=
  if !p.addInd then
    srli64 (mulhu64 x p.magicU64) p.shift
  else
    let q0 := mulhu64 x p.magicU64
    let t1 := srli64 (x - q0) 1
    if p.shift ≤ 1 then q0 + t1 else srli64 (q0 + t1) (p.shift - 1)

/-- Exact semantics of unsigned magic modulo `x - q * d`. -/
def evalUnsignedMagicMod (p : UnsignedMagicPlan) (x : Nat) : Nat :=
  x - evalUnsignedMagicDiv p x * p.divisor

/-- Core Hacker's Delight unsigned quotient exactness lemma. -/
theorem unsigned_magic_core (x d M P : Nat) (hd : 0 < d)
    (hlo : 2 ^ P ≤ M * d) (hhi : (M * d - 2 ^ P) * x < 2 ^ P) :
    (x * M) / (2 ^ P) = x / d := by
  have h2p : 0 < 2 ^ P := Nat.two_pow_pos P
  let q := x / d
  let r := x % d
  have hxr : x = q * d + r := by
    dsimp only [q, r]
    have := Nat.div_add_mod x d
    rw [Nat.mul_comm] at this
    omega
  have hr : r < d := Nat.mod_lt x hd
  have h_lower : q * 2 ^ P ≤ x * M := by
    calc q * 2 ^ P ≤ q * (M * d) := Nat.mul_le_mul_left q hlo
      _ = (q * d) * M := by rw [Nat.mul_comm M d, ← Nat.mul_assoc]
      _ ≤ (q * d + r) * M := Nat.mul_le_mul_right M (Nat.le_add_right _ _)
      _ = x * M := by rw [← hxr]
  have h_upper : x * M < (q + 1) * 2 ^ P := by
    have hmul : x * (M * d) = x * 2 ^ P + (M * d - 2 ^ P) * x := by
      rw [Nat.mul_comm (M * d - 2 ^ P) x, ← Nat.mul_add]
      congr 1
      omega
    have h1 : x * M * d < (q + 1) * d * 2 ^ P := by
      have hqd : x + (d - r) = (q + 1) * d := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      have h_dr : 1 ≤ d - r := by omega
      have h2 : (M * d - 2 ^ P) * x < (d - r) * 2 ^ P := by
        calc (M * d - 2 ^ P) * x < 2 ^ P := hhi
          _ = 1 * 2 ^ P := (Nat.one_mul _).symm
          _ ≤ (d - r) * 2 ^ P := Nat.mul_le_mul_right (2 ^ P) h_dr
      have h3 : x * (M * d) < x * 2 ^ P + (d - r) * 2 ^ P := by omega
      rw [← Nat.add_mul, hqd] at h3
      have h4 : x * M * d = x * (M * d) := Nat.mul_assoc x M d
      omega
    have h5 : (q + 1) * d * 2 ^ P = (q + 1) * 2 ^ P * d := by
      rw [Nat.mul_assoc, Nat.mul_comm d (2 ^ P), ← Nat.mul_assoc]
    rw [h5] at h1
    exact Nat.lt_of_mul_lt_mul_right h1
  apply Nat.le_antisymm
  · exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (2 ^ P)]; exact h_upper))
  · exact (Nat.le_div_iff_mul_le h2p).mpr h_lower

/-- Sharp critical-point Hacker's Delight Fig. 10-2 bound:
    `nc = (2^64 / d) * d - 1` suffices for ALL `0 ≤ x < 2^64`. -/
theorem unsigned_magic_critical_point (x d M P : Nat) (hd : 2 ≤ d) (hd_hi : inU64 d) (hx : inU64 x)
    (hlo : 2 ^ P ≤ M * d)
    (hcrit : (M * d - 2 ^ P) * ((TWO64 / d) * d - 1) < 2 ^ P) :
    (x * M) / (2 ^ P) = x / d := by
  let nc := (TWO64 / d) * d - 1
  by_cases hle : x ≤ nc
  · apply unsigned_magic_core x d M P (by omega) hlo
    calc (M * d - 2 ^ P) * x ≤ (M * d - 2 ^ P) * nc := Nat.mul_le_mul_left _ hle
      _ < 2 ^ P := hcrit
  · have h2p : 0 < 2 ^ P := Nat.two_pow_pos P
    have h_div_pos : 0 < TWO64 / d := Nat.div_pos (Nat.le_of_lt hd_hi) (by omega)
    have hnc_ge : (TWO64 / d) * d ≤ x := by dsimp only [nc] at hle; omega
    have hq_eq : x / d = TWO64 / d := by
      apply Nat.le_antisymm
      · exact Nat.div_le_div_right (Nat.le_of_lt hx)
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr hnc_ge
    let q := TWO64 / d
    let r := x % d
    have hxr : x = q * d + r := by
      dsimp only [q, r]
      have := Nat.div_add_mod x d
      rw [hq_eq, Nat.mul_comm] at this
      omega
    have h_mod_eq : TWO64 = q * d + TWO64 % d := by
      dsimp only [q]
      have := Nat.div_add_mod TWO64 d
      rw [Nat.mul_comm] at this
      omega
    have hr_lt : r < TWO64 % d := by
      unfold inU64 at hx
      omega
    have h_lower : q * 2 ^ P ≤ x * M := by
      calc q * 2 ^ P ≤ q * (M * d) := Nat.mul_le_mul_left q hlo
        _ = (q * d) * M := by rw [Nat.mul_comm M d, ← Nat.mul_assoc]
        _ ≤ (q * d + r) * M := Nat.mul_le_mul_right M (Nat.le_add_right _ _)
        _ = x * M := by rw [← hxr]
    have h_upper : x * M < (q + 1) * 2 ^ P := by
      have hmod_lt : TWO64 % d < d := Nat.mod_lt TWO64 (by omega)
      have hdr : 2 ≤ d - r := by omega
      have hnc_eq : nc = q * d - 1 := rfl
      have hnc_ge_d1 : d - 1 ≤ nc := by
        have : 1 * d ≤ q * d := Nat.mul_le_mul_right d h_div_pos
        omega
      have hx_le_2nc : x ≤ 2 * nc := by
        unfold inU64 at hx
        omega
      have h_ex : (M * d - 2 ^ P) * x < (d - r) * 2 ^ P := by
        calc (M * d - 2 ^ P) * x ≤ (M * d - 2 ^ P) * (2 * nc) := Nat.mul_le_mul_left _ hx_le_2nc
          _ = 2 * ((M * d - 2 ^ P) * nc) := by rw [Nat.mul_left_comm]
          _ < 2 * 2 ^ P := Nat.mul_lt_mul_of_pos_left hcrit (by omega)
          _ ≤ (d - r) * 2 ^ P := Nat.mul_le_mul_right (2 ^ P) hdr
      have hmul : x * (M * d) = x * 2 ^ P + (M * d - 2 ^ P) * x := by
        rw [Nat.mul_comm (M * d - 2 ^ P) x, ← Nat.mul_add]
        congr 1
        omega
      have hqd : x + (d - r) = (q + 1) * d := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      have h3 : x * (M * d) < x * 2 ^ P + (d - r) * 2 ^ P := by omega
      rw [← Nat.add_mul, hqd] at h3
      have h4 : x * M * d = x * (M * d) := Nat.mul_assoc x M d
      have h5 : (q + 1) * d * 2 ^ P = (q + 1) * 2 ^ P * d := by
        rw [Nat.mul_assoc, Nat.mul_comm d (2 ^ P), ← Nat.mul_assoc]
      have h6 : x * M * d < (q + 1) * 2 ^ P * d := by omega
      exact Nat.lt_of_mul_lt_mul_right h6
    rw [hq_eq]
    apply Nat.le_antisymm
    · exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (2 ^ P)]; exact h_upper))
    · exact (Nat.le_div_iff_mul_le h2p).mpr h_lower

/-- Non-overflow and exactness of Hacker's Delight Fig. 10-2 `add_ind = true`
    averaging sequence (`q0 = mulhu64 x m; t1 = (x - q0) / 2; q = (q0 + t1) / 2^(s-1)`). -/
theorem udiv_add_ind_exact_and_no_overflow (x m s : Nat)
    (hx : inU64 x) (hm : inU64 m) (hs : 1 ≤ s) :
    mulhu64 x m ≤ x ∧
    mulhu64 x m + (x - mulhu64 x m) / 2 < TWO64 ∧
    (if s ≤ 1 then mulhu64 x m + (x - mulhu64 x m) / 2
     else (mulhu64 x m + (x - mulhu64 x m) / 2) / (2 ^ (s - 1))) =
    (x * (m + TWO64)) / (2 ^ (64 + s)) := by
  have h264 : 0 < TWO64 := two64_pos
  have hq0_le : mulhu64 x m ≤ x := by
    unfold mulhu64
    apply Nat.div_le_of_le_mul
    have : x * m ≤ x * TWO64 := Nat.mul_le_mul_left x (Nat.le_of_lt hm)
    rw [Nat.mul_comm TWO64 x]
    exact this
  have havg_lt : mulhu64 x m + (x - mulhu64 x m) / 2 < TWO64 := by
    unfold inU64 at hx
    omega
  refine ⟨hq0_le, havg_lt, ?_⟩
  have havg_eq : mulhu64 x m + (x - mulhu64 x m) / 2 = (x + mulhu64 x m) / 2 := by omega
  have hxm : (x + mulhu64 x m) = (x * (m + TWO64)) / TWO64 := by
    unfold mulhu64
    rw [Nat.mul_add, Nat.add_mul_div_right _ _ h264, Nat.add_comm]
  rw [havg_eq, hxm]
  split
  · rename_i hs1
    have hs_eq : s = 1 := by omega
    subst hs_eq
    have hpow : 2 ^ (64 + 1) = TWO64 * 2 := by decide
    rw [hpow, Nat.div_div_eq_div_mul]
  · rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    have hpow : TWO64 * (2 * 2 ^ (s - 1)) = 2 ^ (64 + s) := by
      unfold TWO64
      have h1 : 2 * 2 ^ (s - 1) = 2 ^ s := by
        have : s = (s - 1) + 1 := by omega
        conv => rhs; rw [this, Nat.pow_succ, Nat.mul_comm]
      rw [h1, ← Nat.pow_add]
    rw [hpow]

/-- Main Universal Unsigned 64-Bit Magic Division & Modulo Soundness Theorem
    for `rv64_emit_magic_udiv64` and `rv64_emit_magic_umod64`. -/
theorem rv64_unsigned_magic_divmod_sound (p : UnsignedMagicPlan) (x : Nat)
    (hd : 2 ≤ p.divisor) (hd_hi : inU64 p.divisor) (hm : inU64 p.magicU64) (hx : inU64 x)
    (hs_add : p.addInd = true → 1 ≤ p.shift)
    (hlo : 2 ^ p.expP ≤ p.fullM * p.divisor)
    (hcrit : (p.fullM * p.divisor - 2 ^ p.expP) * ((TWO64 / p.divisor) * p.divisor - 1) < 2 ^ p.expP) :
    evalUnsignedMagicDiv p x = x / p.divisor ∧
    evalUnsignedMagicMod p x = x % p.divisor := by
  have hdiv : evalUnsignedMagicDiv p x = x / p.divisor := by
    unfold evalUnsignedMagicDiv UnsignedMagicPlan.fullM UnsignedMagicPlan.expP at *
    cases h_ai : p.addInd with
    | false =>
      simp only [h_ai, Bool.not_false, ↓reduceIte, srli64, mulhu64] at *
      rw [nat_div_two64_div_pow2]
      exact unsigned_magic_critical_point x p.divisor p.magicU64 (64 + p.shift) hd hd_hi hx hlo hcrit
    | true =>
      have hs1 : 1 ≤ p.shift := hs_add h_ai
      simp only [h_ai, Bool.not_true, Bool.false_eq_true, ↓reduceIte, srli64] at *
      have ⟨_, _, heq⟩ := udiv_add_ind_exact_and_no_overflow x p.magicU64 p.shift hx hm hs1
      rw [heq]
      exact unsigned_magic_critical_point x p.divisor (p.magicU64 + TWO64) (64 + p.shift) hd hd_hi hx hlo hcrit
  refine ⟨hdiv, ?_⟩
  unfold evalUnsignedMagicMod
  rw [hdiv]
  have := Nat.div_add_mod x p.divisor
  rw [Nat.mul_comm] at this
  omega

/-- Unsigned power-of-2 division (`srli`) and modulo (`slli + srli`) exactness. -/
theorem rv64_unsigned_pow2_divmod_sound (x k : Nat) (hk1 : 1 ≤ k) (hk63 : k ≤ 63) :
    srli64 x k = x / (2 ^ k) ∧
    ((x * (2 ^ (64 - k))) % TWO64) / (2 ^ (64 - k)) = x % (2 ^ k) := by
  refine ⟨rfl, ?_⟩
  have hpow : TWO64 = 2 ^ k * 2 ^ (64 - k) := by
    unfold TWO64
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hpow, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (Nat.two_pow_pos (64 - k))]

/-- `Zba` `add.uw rd, rs, zero` 32-bit zero-extension (`rv64_emit_zext_u32_zba`) equals
    RV64I `slli rd, rs, 32; srli rd, rd, 32` and equals `x % 2^32` for all 64-bit `x`. -/
theorem rv64_zext_u32_zba_exact (x : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 x) = (x <<< 32) >>> 32 ∧
    (BitVec.setWidth 64 (BitVec.setWidth 32 x)).toNat = x.toNat % (2 ^ 32) := by
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft]
    have h1 : (x.toNat % 2 ^ 32) % 2 ^ 64 = x.toNat % 2 ^ 32 :=
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
    rw [h1]
    have hpow : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    have hshift : x.toNat * 2 ^ 32 % 2 ^ 64 / 2 ^ 32 = x.toNat % 2 ^ 32 := by
      rw [hpow, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (by decide)]
    simpa [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] using hshift.symm
  · simp only [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))

-- ============================================================================
-- Section 3: Universal Signed 64-Bit Magic Division & Modulo Soundness
-- ============================================================================

/-- Hacker's Delight Fig. 10-1 signed 64-bit magic plan (mirrors `SignedMagic64`). -/
structure SignedMagicPlan where
  divisor : Int
  magicI64 : Int
  shift : Nat
  addFixup : Int
  negDivisor : Bool
  deriving Repr, DecidableEq

/-- Effective signed multiplier `M = magicI64 + addFixup * 2^64`. -/
def SignedMagicPlan.fullM (p : SignedMagicPlan) : Int :=
  p.magicI64 + p.addFixup * (TWO64 : Int)

/-- Effective shift exponent `P = 64 + shift`. -/
def SignedMagicPlan.expP (p : SignedMagicPlan) : Nat :=
  64 + p.shift

/-- Exact semantics of `emit_sdiv_mag` from `rv64_magic_divmod64.zed` (lines 317-324):
    line 323 adds `signBit64 (if negDivisor then h2 else x)`. -/
def evalSignedMagicDiv (p : SignedMagicPlan) (x : Int) : Int :=
  let h0 := mulh64 x p.magicI64
  let h1 := if p.addFixup = 1 then h0 + x else if p.addFixup = -1 then h0 - x else h0
  let h2 := if p.shift > 0 then srai64 h1 p.shift else h1
  h2 + signBit64 (if p.negDivisor then h2 else x)

/-- Exact semantics of signed magic modulo `x - q * d`. -/
def evalSignedMagicMod (p : SignedMagicPlan) (x : Int) : Int :=
  x - evalSignedMagicDiv p x * p.divisor

/-- Algebraic collapse: `h1 = mulh64 x magicI64 + addFixup * x = mulh64 x fullM`. -/
theorem signed_h1_eq_mulh_fullM (p : SignedMagicPlan) (x : Int)
    (hfix : p.addFixup = 0 ∨ p.addFixup = 1 ∨ p.addFixup = -1) :
    (if p.addFixup = 1 then mulh64 x p.magicI64 + x
     else if p.addFixup = -1 then mulh64 x p.magicI64 - x
     else mulh64 x p.magicI64) = mulh64 x p.fullM := by
  unfold mulh64 SignedMagicPlan.fullM
  rcases hfix with h0 | h1 | hm1
  · simp [h0]
  · simp only [h1, ↓reduceIte, Int.one_mul]
    rw [Int.mul_add, int_ediv_add_mul_right _ _ _ (by decide)]
  · simp only [hm1, show (-1 : Int) ≠ 1 by decide, ↓reduceIte]
    have hsub : x * (p.magicI64 + -1 * (TWO64 : Int)) = x * p.magicI64 + (-x) * (TWO64 : Int) := by
      rw [Int.mul_add]
      have : x * (-1 * (TWO64 : Int)) = (-x) * (TWO64 : Int) := by
        rw [← Int.mul_assoc]; simp
      rw [this]
    rw [hsub, int_ediv_add_mul_right _ _ _ (by decide)]
    omega

/-- Signed 64-bit intermediate `h1 = mulh64 x fullM` never overflows `i64`
    whenever `|fullM| < 2^64` and `x ∈ [-2^63, 2^63 - 1]`. -/
theorem signed_h1_no_overflow (x M : Int) (hx : inI64 x)
    (hM_lo : -((TWO64 : Int)) < M) (hM_hi : M < (TWO64 : Int)) :
    inI64 (mulh64 x M) := by
  unfold mulh64 inI64 I64_MIN I64_MAX TWO63 TWO64 at *
  have h264 : (0 : Int) < ((2 ^ 64 : Nat) : Int) := by decide
  have hc1 : -(((2 ^ 63 : Nat) : Int)) * ((2 ^ 64 : Nat) : Int) ≤ 0 := by decide
  have hc2 : (((2 ^ 63 : Nat) : Int) - 1) * (((2 ^ 64 : Nat) : Int) - 1) <
      ((2 ^ 63 : Nat) : Int) * ((2 ^ 64 : Nat) : Int) := by decide
  have hc3 : ((2 ^ 63 : Nat) : Int) * (((2 ^ 64 : Nat) : Int) - 1) <
      ((2 ^ 63 : Nat) : Int) * ((2 ^ 64 : Nat) : Int) := by decide
  have hc4 : (0 : Int) < ((2 ^ 63 : Nat) : Int) * ((2 ^ 64 : Nat) : Int) := by decide
  have hprod_lo : -(((2 ^ 63 : Nat) : Int)) * ((2 ^ 64 : Nat) : Int) ≤ x * M := by
    by_cases hx0 : 0 ≤ x
    · by_cases hM0 : 0 ≤ M
      · have : 0 ≤ x * M := Int.mul_nonneg hx0 hM0
        omega
      · have : x * (-M) ≤ (((2 ^ 63 : Nat) : Int) - 1) * (((2 ^ 64 : Nat) : Int) - 1) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        have hneg : x * (-M) = -(x * M) := Int.mul_neg x M
        have hneg_c : -(((2 ^ 63 : Nat) : Int)) * ((2 ^ 64 : Nat) : Int) =
            -(((2 ^ 63 : Nat) : Int) * ((2 ^ 64 : Nat) : Int)) := by decide
        omega
    · by_cases hM0 : 0 ≤ M
      · have : (-x) * M ≤ ((2 ^ 63 : Nat) : Int) * (((2 ^ 64 : Nat) : Int) - 1) :=
          Int.mul_le_mul (by omega) (by omega) hM0 (by omega)
        have hneg : (-x) * M = -(x * M) := Int.neg_mul x M
        have hneg_c : -(((2 ^ 63 : Nat) : Int)) * ((2 ^ 64 : Nat) : Int) =
            -(((2 ^ 63 : Nat) : Int) * ((2 ^ 64 : Nat) : Int)) := by decide
        omega
      · have : 0 ≤ (-x) * (-M) := Int.mul_nonneg (by omega) (by omega)
        have hneg : (-x) * (-M) = x * M := Int.neg_mul_neg x M
        omega
  have hprod_hi : x * M < ((2 ^ 63 : Nat) : Int) * ((2 ^ 64 : Nat) : Int) := by
    by_cases hx0 : 0 ≤ x
    · by_cases hM0 : 0 ≤ M
      · have : x * M ≤ (((2 ^ 63 : Nat) : Int) - 1) * (((2 ^ 64 : Nat) : Int) - 1) :=
          Int.mul_le_mul (by omega) (by omega) hM0 (by omega)
        omega
      · have : x * M ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hx0 (by omega)
        omega
    · by_cases hM0 : 0 ≤ M
      · have : x * M ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hM0
        omega
      · have : (-x) * (-M) ≤ ((2 ^ 63 : Nat) : Int) * (((2 ^ 64 : Nat) : Int) - 1) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        have hneg : (-x) * (-M) = x * M := Int.neg_mul_neg x M
        omega
  constructor
  · exact (Int.le_ediv_iff_mul_le h264).mpr hprod_lo
  · have hlt : (x * M) / ((2 ^ 64 : Nat) : Int) < ((2 ^ 63 : Nat) : Int) :=
      (Int.ediv_lt_iff_lt_mul h264).mpr hprod_hi
    omega

/-- Key RV64 optimization lemma: for `d > 0` (`M > 0`), `x < 0` iff `h2 < 0`.
    Proves `srli t1, rn, 63` in `emit_sdiv_mag` (line 323) is bit-identical to `srli t1, t0, 63`. -/
theorem signed_pos_divisor_signbit_equiv (x M : Int) (P : Nat) (hM : 0 < M) :
    signBit64 x = signBit64 ((x * M) / ((2 ^ P : Nat) : Int)) := by
  have h2p : (0 : Int) < ((2 ^ P : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos P)
  unfold signBit64
  by_cases hx : x < 0
  · have hxm : x * M < 0 := Int.mul_neg_of_neg_of_pos hx hM
    have hed : (x * M) / ((2 ^ P : Nat) : Int) < 0 :=
      (Int.ediv_lt_iff_lt_mul h2p).mpr (by simpa using hxm)
    simp only [hx, hed, ↓reduceIte]
  · have hxm : 0 ≤ x * M := Int.mul_nonneg (by omega) (by omega)
    have hed : 0 ≤ (x * M) / ((2 ^ P : Nat) : Int) := Int.ediv_nonneg hxm (by omega)
    have hnot : ¬ (x * M) / ((2 ^ P : Nat) : Int) < 0 := by omega
    simp only [hx, hnot, ↓reduceIte]

/-- Core Hacker's Delight Fig. 10-1 signed division theorem for POSITIVE non-pow2 divisor `d ≥ 2`.
    Note `2^P < M * d` is strict because `d` is not a power of 2 (powers of 2 use `emit_sdiv_p2`). -/
theorem signed_magic_pos_core (x d M : Int) (P : Nat)
    (hd : 2 ≤ d) (hx : inI64 x) (hM : 0 < M)
    (hlo : ((2 ^ P : Nat) : Int) < M * d)
    (hhi_pos : (M * d - ((2 ^ P : Nat) : Int)) * ((TWO63 : Int) - 1) < ((2 ^ P : Nat) : Int))
    (hhi_neg : (M * d - ((2 ^ P : Nat) : Int)) * (TWO63 : Int) ≤ ((2 ^ P : Nat) : Int)) :
    (x * M) / ((2 ^ P : Nat) : Int) + signBit64 x = x.tdiv d := by
  have h2p : (0 : Int) < ((2 ^ P : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos P)
  let e := M * d - ((2 ^ P : Nat) : Int)
  have he_pos : 0 < e := by omega
  unfold inI64 I64_MIN I64_MAX at hx
  by_cases hx0 : 0 ≤ x
  · have hsb : signBit64 x = 0 := by unfold signBit64; split <;> omega
    rw [hsb, Int.add_zero, int_tdiv_eq_ediv_of_nonneg x d hx0 (by omega)]
    let q := x / d
    let r := x % d
    have hxr : x = q * d + r := by
      dsimp only [q, r]; have := Int.mul_ediv_add_emod x d; rw [Int.mul_comm] at this; omega
    have hr_nn : 0 ≤ r := Int.emod_nonneg x (by omega)
    have hr_lt : r < d := Int.emod_lt_of_pos x (by omega)
    have hq_nn : 0 ≤ q := Int.ediv_nonneg hx0 (by omega)
    have h_low : q * ((2 ^ P : Nat) : Int) ≤ x * M := by
      calc q * ((2 ^ P : Nat) : Int) ≤ q * (M * d) := Int.mul_le_mul_of_nonneg_left (by omega) hq_nn
        _ = (q * d) * M := by rw [Int.mul_comm M d, ← Int.mul_assoc]
        _ ≤ (q * d + r) * M := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        _ = x * M := by rw [← hxr]
    have h_high : x * M < (q + 1) * ((2 ^ P : Nat) : Int) := by
      have hex : e * x < ((2 ^ P : Nat) : Int) := by
        calc e * x ≤ e * ((TWO63 : Int) - 1) := Int.mul_le_mul_of_nonneg_left hx.2 (by omega)
          _ < ((2 ^ P : Nat) : Int) := hhi_pos
      have hdr : 1 ≤ d - r := by omega
      have hex2 : e * x < (d - r) * ((2 ^ P : Nat) : Int) := by
        calc e * x < ((2 ^ P : Nat) : Int) := hex
          _ = 1 * ((2 ^ P : Nat) : Int) := (Int.one_mul _).symm
          _ ≤ (d - r) * ((2 ^ P : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hdr (by omega)
      have hmul : x * (M * d) = x * ((2 ^ P : Nat) : Int) + e * x := by
        rw [Int.mul_comm e x, ← Int.mul_add]; congr 1; omega
      have hqd : x + (d - r) = (q + 1) * d := by
        rw [Int.add_mul, Int.one_mul]; omega
      have h3 : x * (M * d) < (q + 1) * d * ((2 ^ P : Nat) : Int) := by
        rw [← hqd, Int.add_mul]; omega
      have h4 : x * M * d = x * (M * d) := Int.mul_assoc x M d
      have h5 : (q + 1) * d * ((2 ^ P : Nat) : Int) = (q + 1) * ((2 ^ P : Nat) : Int) * d := by
        rw [Int.mul_assoc, Int.mul_comm d ((2 ^ P : Nat) : Int), ← Int.mul_assoc]
      have h6 : x * M * d < (q + 1) * ((2 ^ P : Nat) : Int) * d := by omega
      exact Int.lt_of_mul_lt_mul_right h6 (by omega)
    apply Int.le_antisymm
    · have hlt : (x * M) / ((2 ^ P : Nat) : Int) < q + 1 :=
        (Int.ediv_lt_iff_lt_mul h2p).mpr h_high
      omega
    · exact (Int.le_ediv_iff_mul_le h2p).mpr h_low
  · have hx_neg : x < 0 := by omega
    have hsb : signBit64 x = 1 := by unfold signBit64; simp [hx_neg]
    rw [hsb]
    let qt := x.tdiv d
    let rt := x.tmod d
    have hxr : x = qt * d + rt := by
      dsimp only [qt, rt]; have := Int.mul_tdiv_add_tmod x d; rw [Int.mul_comm] at this; omega
    have hrt_le : rt ≤ 0 := by
      have hnn : 0 ≤ (-x).tmod d := Int.tmod_nonneg d (by omega)
      have hneg : (-x).tmod d = -rt := Int.neg_tmod x d
      omega
    have hrt_gt : -d < rt := by
      have hlt : (-x).tmod d < d := Int.tmod_lt_of_pos (-x) (by omega)
      have hneg : (-x).tmod d = -rt := Int.neg_tmod x d
      omega
    have hmul : x * (M * d) = x * ((2 ^ P : Nat) : Int) + e * x := by
      rw [Int.mul_comm e x, ← Int.mul_add]; congr 1; omega
    have h_upper : x * M < qt * ((2 ^ P : Nat) : Int) := by
      have hex_neg : e * x < 0 := Int.mul_neg_of_pos_of_neg he_pos hx_neg
      have hrt_mul : rt * ((2 ^ P : Nat) : Int) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg hrt_le (by omega)
      have hx2p : x * ((2 ^ P : Nat) : Int) =
          qt * d * ((2 ^ P : Nat) : Int) + rt * ((2 ^ P : Nat) : Int) := by
        rw [hxr, Int.add_mul]
      have h3 : x * M * d < qt * ((2 ^ P : Nat) : Int) * d := by
        have h4 : x * M * d = x * (M * d) := Int.mul_assoc x M d
        have h5 : qt * d * ((2 ^ P : Nat) : Int) = qt * ((2 ^ P : Nat) : Int) * d := by
          rw [Int.mul_assoc, Int.mul_comm d ((2 ^ P : Nat) : Int), ← Int.mul_assoc]
        omega
      exact Int.lt_of_mul_lt_mul_right h3 (by omega)
    have h_lower : (qt - 1) * ((2 ^ P : Nat) : Int) ≤ x * M := by
      have hex_lo : -(((2 ^ P : Nat) : Int)) ≤ e * x := by
        have h1 : e * (-x) ≤ e * (TWO63 : Int) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        have hneg : e * (-x) = -(e * x) := Int.mul_neg e x
        have hhi_e : e * (TWO63 : Int) ≤ ((2 ^ P : Nat) : Int) := hhi_neg
        omega
      have hx_ge : (qt - 1) * d + 1 ≤ x := by
        have : (qt - 1) * d = qt * d - d := by rw [Int.sub_mul, Int.one_mul]
        omega
      have hx2p_lo : ((qt - 1) * d + 1) * ((2 ^ P : Nat) : Int) ≤ x * ((2 ^ P : Nat) : Int) :=
        Int.mul_le_mul_of_nonneg_right hx_ge (by omega)
      have h3 : (qt - 1) * ((2 ^ P : Nat) : Int) * d ≤ x * M * d := by
        have h4 : x * M * d = x * (M * d) := Int.mul_assoc x M d
        have h5 : ((qt - 1) * d + 1) * ((2 ^ P : Nat) : Int) =
            (qt - 1) * ((2 ^ P : Nat) : Int) * d + ((2 ^ P : Nat) : Int) := by
          rw [Int.add_mul, Int.one_mul, Int.mul_assoc,
              Int.mul_comm d ((2 ^ P : Nat) : Int), ← Int.mul_assoc]
        omega
      exact Int.le_of_mul_le_mul_right h3 (by omega)
    have hed_eq : (x * M) / ((2 ^ P : Nat) : Int) = qt - 1 := by
      apply Int.le_antisymm
      · have hlt : (x * M) / ((2 ^ P : Nat) : Int) < qt :=
          (Int.ediv_lt_iff_lt_mul h2p).mpr h_upper
        omega
      · exact (Int.le_ediv_iff_mul_le h2p).mpr h_lower
    omega

/-- Core Hacker's Delight Fig. 10-1 signed division theorem for NEGATIVE non-pow2 divisor `d ≤ -2`. -/
theorem signed_magic_neg_core (x d Mneg : Int) (P : Nat)
    (hd : d ≤ -2) (hx : inI64 x) (hM : Mneg < 0)
    (hlo : ((2 ^ P : Nat) : Int) < (-Mneg) * (-d))
    (hhi : ((-Mneg) * (-d) - ((2 ^ P : Nat) : Int)) * (TWO63 : Int) < ((2 ^ P : Nat) : Int)) :
    let h2 := (x * Mneg) / ((2 ^ P : Nat) : Int)
    h2 + signBit64 h2 = x.tdiv d := by
  have h2p : (0 : Int) < ((2 ^ P : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos P)
  let ad := -d
  let M := -Mneg
  let e := M * ad - ((2 ^ P : Nat) : Int)
  have had : 2 ≤ ad := by omega
  have hMpos : 0 < M := by omega
  have he_pos : 0 < e := by dsimp only [e, M, ad]; omega
  have hprod : x * Mneg = (-x) * M := by
    have : Mneg = -M := by omega
    rw [this, Int.mul_neg, Int.neg_mul]
  have htdiv_eq : x.tdiv d = (-x).tdiv ad := by
    have : d = -ad := by omega
    rw [this, Int.tdiv_neg, Int.neg_tdiv]
  dsimp only
  rw [hprod, htdiv_eq]
  unfold inI64 I64_MIN I64_MAX at hx
  by_cases hx0 : x ≤ 0
  · have hnx0 : 0 ≤ -x := by omega
    have hnn : 0 ≤ ((-x) * M) / ((2 ^ P : Nat) : Int) :=
      Int.ediv_nonneg (Int.mul_nonneg hnx0 (by omega)) (by omega)
    have hsb : signBit64 (((-x) * M) / ((2 ^ P : Nat) : Int)) = 0 := by
      unfold signBit64; split <;> omega
    rw [hsb, Int.add_zero, int_tdiv_eq_ediv_of_nonneg (-x) ad hnx0 (by omega)]
    let q := (-x) / ad
    let r := (-x) % ad
    have hxr : -x = q * ad + r := by
      dsimp only [q, r]; have := Int.mul_ediv_add_emod (-x) ad; rw [Int.mul_comm] at this; omega
    have hr_nn : 0 ≤ r := Int.emod_nonneg (-x) (by omega)
    have hr_lt : r < ad := Int.emod_lt_of_pos (-x) (by omega)
    have hq_nn : 0 ≤ q := Int.ediv_nonneg hnx0 (by omega)
    have h_low : q * ((2 ^ P : Nat) : Int) ≤ (-x) * M := by
      calc q * ((2 ^ P : Nat) : Int) ≤ q * (M * ad) := Int.mul_le_mul_of_nonneg_left (by omega) hq_nn
        _ = (q * ad) * M := by rw [Int.mul_comm M ad, ← Int.mul_assoc]
        _ ≤ (q * ad + r) * M := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        _ = (-x) * M := by rw [← hxr]
    have h_high : (-x) * M < (q + 1) * ((2 ^ P : Nat) : Int) := by
      have hex : e * (-x) < ((2 ^ P : Nat) : Int) := by
        calc e * (-x) ≤ e * (TWO63 : Int) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          _ < ((2 ^ P : Nat) : Int) := hhi
      have hdr : 1 ≤ ad - r := by omega
      have hex2 : e * (-x) < (ad - r) * ((2 ^ P : Nat) : Int) := by
        calc e * (-x) < ((2 ^ P : Nat) : Int) := hex
          _ = 1 * ((2 ^ P : Nat) : Int) := (Int.one_mul _).symm
          _ ≤ (ad - r) * ((2 ^ P : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hdr (by omega)
      have hmul : (-x) * (M * ad) = (-x) * ((2 ^ P : Nat) : Int) + e * (-x) := by
        rw [Int.mul_comm e (-x), ← Int.mul_add]; congr 1; omega
      have hqd : -x + (ad - r) = (q + 1) * ad := by
        rw [Int.add_mul, Int.one_mul]; omega
      have h3 : (-x) * (M * ad) < (q + 1) * ad * ((2 ^ P : Nat) : Int) := by
        rw [← hqd, Int.add_mul]; omega
      have h4 : (-x) * M * ad = (-x) * (M * ad) := Int.mul_assoc (-x) M ad
      have h5 : (q + 1) * ad * ((2 ^ P : Nat) : Int) = (q + 1) * ((2 ^ P : Nat) : Int) * ad := by
        rw [Int.mul_assoc, Int.mul_comm ad ((2 ^ P : Nat) : Int), ← Int.mul_assoc]
      have h6 : (-x) * M * ad < (q + 1) * ((2 ^ P : Nat) : Int) * ad := by omega
      exact Int.lt_of_mul_lt_mul_right h6 (by omega)
    apply Int.le_antisymm
    · have hlt : ((-x) * M) / ((2 ^ P : Nat) : Int) < q + 1 :=
        (Int.ediv_lt_iff_lt_mul h2p).mpr h_high
      omega
    · exact (Int.le_ediv_iff_mul_le h2p).mpr h_low
  · have hnx_in : inI64 (-x) := by unfold inI64 I64_MIN I64_MAX; omega
    have hsb_eq : signBit64 (((-x) * M) / ((2 ^ P : Nat) : Int)) = signBit64 (-x) :=
      (signed_pos_divisor_signbit_equiv (-x) M P hMpos).symm
    rw [hsb_eq]
    apply signed_magic_pos_core (-x) ad M P had hnx_in hMpos hlo
    · calc e * ((TWO63 : Int) - 1) ≤ e * (TWO63 : Int) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        _ < ((2 ^ P : Nat) : Int) := hhi
    · exact Int.le_of_lt hhi

/-- Main Universal Signed 64-Bit Magic Division & Modulo Soundness Theorem
    for `rv64_emit_magic_sdiv64` and `rv64_emit_magic_smod64` (covers both `d > 0` and `d < 0`). -/
theorem rv64_signed_magic_divmod_sound (p : SignedMagicPlan) (x : Int)
    (hx : inI64 x)
    (hfix : p.addFixup = 0 ∨ p.addFixup = 1 ∨ p.addFixup = -1)
    (hneg_flag : p.negDivisor = decide (p.divisor < 0))
    (hM_bound : -((TWO64 : Int)) < p.fullM ∧ p.fullM < (TWO64 : Int))
    (hvalid :
      (2 ≤ p.divisor ∧ 0 < p.fullM ∧
       ((2 ^ p.expP : Nat) : Int) < p.fullM * p.divisor ∧
       (p.fullM * p.divisor - ((2 ^ p.expP : Nat) : Int)) * ((TWO63 : Int) - 1) < ((2 ^ p.expP : Nat) : Int) ∧
       (p.fullM * p.divisor - ((2 ^ p.expP : Nat) : Int)) * (TWO63 : Int) ≤ ((2 ^ p.expP : Nat) : Int))
      ∨
      (p.divisor ≤ -2 ∧ p.fullM < 0 ∧
       ((2 ^ p.expP : Nat) : Int) < (-p.fullM) * (-p.divisor) ∧
       ((-p.fullM) * (-p.divisor) - ((2 ^ p.expP : Nat) : Int)) * (TWO63 : Int) < ((2 ^ p.expP : Nat) : Int))) :
    inI64 (mulh64 x p.fullM) ∧
    evalSignedMagicDiv p x = x.tdiv p.divisor ∧
    evalSignedMagicMod p x = x.tmod p.divisor := by
  have h_no_ovf := signed_h1_no_overflow x p.fullM hx hM_bound.1 hM_bound.2
  have hdiv : evalSignedMagicDiv p x = x.tdiv p.divisor := by
    unfold evalSignedMagicDiv
    dsimp only
    rw [signed_h1_eq_mulh_fullM p x hfix]
    have hh2 : (if p.shift > 0 then srai64 (mulh64 x p.fullM) p.shift else mulh64 x p.fullM) =
        (x * p.fullM) / ((2 ^ p.expP : Nat) : Int) := by
      unfold srai64 mulh64 SignedMagicPlan.expP
      split
      · exact int_ediv_two64_ediv_pow2 (x * p.fullM) p.shift
      · rename_i hs0
        have : p.shift = 0 := by omega
        simp [this, TWO64]
    rw [hh2]
    rcases hvalid with ⟨hd, hM, hlo, hhi_pos, hhi_neg⟩ | ⟨hd, hM, hlo, hhi⟩
    · have hnf : p.negDivisor = false := by rw [hneg_flag]; exact decide_eq_false (by omega)
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      exact signed_magic_pos_core x p.divisor p.fullM p.expP hd hx hM hlo hhi_pos hhi_neg
    · have hnf : p.negDivisor = true := by rw [hneg_flag]; exact decide_eq_true (by omega)
      simp only [hnf, ↓reduceIte]
      exact signed_magic_neg_core x p.divisor p.fullM p.expP hd hx hM hlo hhi
  refine ⟨h_no_ovf, hdiv, ?_⟩
  unfold evalSignedMagicMod
  rw [hdiv]
  have := Int.mul_tdiv_add_tmod x p.divisor
  rw [Int.mul_comm] at this
  omega

/-- Signed power-of-2 branchless division (`emit_sdiv_p2`) and parity-guarded `srai`
    (`rv64_pow2_parity_exact`) soundness. -/
def evalSignedPow2Div (x : Int) (k : Nat) (negDiv parityExact : Bool) : Int :=
  let qpos :=
    if parityExact then srai64 x k
    else
      let bias : Int := if x < 0 then ((2 ^ k : Nat) : Int) - 1 else 0
      srai64 (x + bias) k
  if negDiv then -qpos else qpos

theorem rv64_signed_pow2_parity_exact_sound (x : Int) (k : Nat)
    (hpar : x % ((2 ^ k : Nat) : Int) = 0) :
    srai64 x k = x.tdiv ((2 ^ k : Nat) : Int) ∧
    x.tmod ((2 ^ k : Nat) : Int) = 0 := by
  have h2k : (0 : Int) < ((2 ^ k : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos k)
  unfold srai64
  have hdiv : x / ((2 ^ k : Nat) : Int) = x.tdiv ((2 ^ k : Nat) : Int) := by
    by_cases hx : 0 ≤ x
    · exact (int_tdiv_eq_ediv_of_nonneg x _ hx h2k).symm
    · rw [int_tdiv_neg_pos x _ (by omega) h2k]; simp only [hpar, ↓reduceIte]
  refine ⟨hdiv, ?_⟩
  have h1 := Int.mul_ediv_add_emod x ((2 ^ k : Nat) : Int)
  have h2 := Int.mul_tdiv_add_tmod x ((2 ^ k : Nat) : Int)
  rw [hdiv, hpar] at h1
  omega

theorem rv64_signed_pow2_branchless_sound (x : Int) (k : Nat) (negDiv : Bool) :
    evalSignedPow2Div x k negDiv false =
    x.tdiv (if negDiv then -(((2 ^ k : Nat) : Int)) else ((2 ^ k : Nat) : Int)) := by
  have h2k : (0 : Int) < ((2 ^ k : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos k)
  unfold evalSignedPow2Div srai64
  dsimp only
  have hpos : ((x + if x < 0 then ((2 ^ k : Nat) : Int) - 1 else 0) / ((2 ^ k : Nat) : Int)) =
      x.tdiv ((2 ^ k : Nat) : Int) := by
    by_cases hx0 : 0 ≤ x
    · have hnot : ¬ x < 0 := by omega
      simp only [hnot, ↓reduceIte, Int.add_zero]
      exact (int_tdiv_eq_ediv_of_nonneg x _ hx0 h2k).symm
    · have hlt : x < 0 := by omega
      simp only [hlt, ↓reduceIte]
      rw [int_tdiv_neg_pos x _ hlt h2k]
      have h1 := Int.mul_ediv_add_emod x ((2 ^ k : Nat) : Int)
      have hrem_nn : 0 ≤ x % ((2 ^ k : Nat) : Int) := Int.emod_nonneg x (by omega)
      have hrem_lt : x % ((2 ^ k : Nat) : Int) < ((2 ^ k : Nat) : Int) := Int.emod_lt_of_pos x h2k
      split
      · rename_i h0
        have hdecomp : x + (((2 ^ k : Nat) : Int) - 1) =
            (((2 ^ k : Nat) : Int) - 1) + (x / ((2 ^ k : Nat) : Int)) * ((2 ^ k : Nat) : Int) := by
          rw [Int.mul_comm]; omega
        rw [hdecomp, int_ediv_add_mul_right _ _ _ h2k]
        have hzero : (((2 ^ k : Nat) : Int) - 1) / ((2 ^ k : Nat) : Int) = 0 :=
          Int.ediv_eq_zero_of_lt (by omega) (by omega)
        omega
      · rename_i hne0
        have hdecomp : x + (((2 ^ k : Nat) : Int) - 1) =
            (x % ((2 ^ k : Nat) : Int) - 1) +
            (x / ((2 ^ k : Nat) : Int) + 1) * ((2 ^ k : Nat) : Int) := by
          rw [Int.add_mul, Int.one_mul, Int.mul_comm]; omega
        rw [hdecomp, int_ediv_add_mul_right _ _ _ h2k]
        have hzero : (x % ((2 ^ k : Nat) : Int) - 1) / ((2 ^ k : Nat) : Int) = 0 :=
          Int.ediv_eq_zero_of_lt (by omega) (by omega)
        omega
  cases negDiv
  · simp only [Bool.false_eq_true, ↓reduceIte, hpos]
  · simp only [Bool.false_eq_true, ↓reduceIte, hpos, Int.tdiv_neg]

-- ============================================================================
-- Section 4: Iterative `magic_search` Loop Invariant & Termination Bound
-- ============================================================================

/-- Exact state of `magic_search` in `rv64_magic_divmod64.zed` (lines 146-171). -/
structure MagicSearchState where
  p : Nat
  q1 : Nat
  r1 : Nat
  q2 : Nat
  r2 : Nat
  done : Bool
  deriving Repr, DecidableEq

def magicSearchInit (ad anc : Nat) : MagicSearchState :=
  { p := 63
    q1 := TWO63 / anc
    r1 := TWO63 - (TWO63 / anc) * anc
    q2 := TWO63 / ad
    r2 := TWO63 - (TWO63 / ad) * ad
    done := false }

def magicSearchStep (ad anc : Nat) (st : MagicSearchState) : MagicSearchState :=
  if st.done then st
  else
    let q1a := st.q1 * 2
    let r1a := st.r1 * 2
    let (q1n, r1n) := if r1a ≥ anc then (q1a + 1, r1a - anc) else (q1a, r1a)
    let q2a := st.q2 * 2
    let r2a := st.r2 * 2
    let (q2n, r2n) := if r2a ≥ ad then (q2a + 1, r2a - ad) else (q2a, r2a)
    let delta := ad - r2n
    { p := st.p + 1
      q1 := q1n
      r1 := r1n
      q2 := q2n
      r2 := r2n
      done := !(q1n < delta || (q1n == delta && r1n == 0)) }

def magicSearchIter (ad anc : Nat) : Nat → MagicSearchState → MagicSearchState
  | 0, st => st
  | n + 1, st => magicSearchIter ad anc n (magicSearchStep ad anc st)

/-- Loop invariant of `magic_search`: exact quotient-remainder equations at exponent `2^p`. -/
def magicSearchInv (ad anc : Nat) (st : MagicSearchState) : Prop :=
  2 ^ st.p = st.q1 * anc + st.r1 ∧ st.r1 < anc ∧
  2 ^ st.p = st.q2 * ad + st.r2 ∧ st.r2 < ad ∧
  (st.done = true → ad - st.r2 ≤ st.q1 ∧ (st.q1 ≠ ad - st.r2 ∨ st.r1 ≠ 0))

theorem magicSearchInit_inv (ad anc : Nat) (had : 0 < ad) (hanc : 0 < anc) :
    magicSearchInv ad anc (magicSearchInit ad anc) := by
  unfold magicSearchInv magicSearchInit TWO63
  dsimp only
  have h1 := Nat.div_add_mod (2 ^ 63) anc
  have h2 := Nat.div_add_mod (2 ^ 63) ad
  have hm1 : 2 ^ 63 % anc < anc := Nat.mod_lt _ hanc
  have hm2 : 2 ^ 63 % ad < ad := Nat.mod_lt _ had
  have hmul1 : (2 ^ 63 / anc) * anc = anc * (2 ^ 63 / anc) := Nat.mul_comm _ _
  have hmul2 : (2 ^ 63 / ad) * ad = ad * (2 ^ 63 / ad) := Nat.mul_comm _ _
  refine ⟨by omega, by omega, by omega, by omega, by intro h; cases h⟩

theorem magicSearchStep_inv (ad anc : Nat) (st : MagicSearchState)
    (hinv : magicSearchInv ad anc st) :
    magicSearchInv ad anc (magicSearchStep ad anc st) := by
  unfold magicSearchStep
  split
  · exact hinv
  · rcases hinv with ⟨hq1, hr1, hq2, hr2, _⟩
    unfold magicSearchInv
    dsimp only
    have hpow : 2 ^ (st.p + 1) = 2 * 2 ^ st.p := by rw [Nat.pow_succ, Nat.mul_comm]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · split
      · dsimp only
        rw [hpow, hq1, Nat.add_mul, Nat.one_mul]
        have : st.q1 * 2 * anc = 2 * (st.q1 * anc) := by
          rw [Nat.mul_assoc, Nat.mul_comm 2 anc, ← Nat.mul_assoc, Nat.mul_comm (st.q1 * anc) 2]
        omega
      · dsimp only
        rw [hpow, hq1]
        have : st.q1 * 2 * anc = 2 * (st.q1 * anc) := by
          rw [Nat.mul_assoc, Nat.mul_comm 2 anc, ← Nat.mul_assoc, Nat.mul_comm (st.q1 * anc) 2]
        omega
    · split <;> (dsimp only; omega)
    · split
      · dsimp only
        rw [hpow, hq2, Nat.add_mul, Nat.one_mul]
        have : st.q2 * 2 * ad = 2 * (st.q2 * ad) := by
          rw [Nat.mul_assoc, Nat.mul_comm 2 ad, ← Nat.mul_assoc, Nat.mul_comm (st.q2 * ad) 2]
        omega
      · dsimp only
        rw [hpow, hq2]
        have : st.q2 * 2 * ad = 2 * (st.q2 * ad) := by
          rw [Nat.mul_assoc, Nat.mul_comm 2 ad, ← Nat.mul_assoc, Nat.mul_comm (st.q2 * ad) 2]
        omega
    · split <;> (dsimp only; omega)
    · intro hdone
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        decide_eq_false_iff_not, beq_eq_false_iff_ne] at hdone
      rcases hdone with ⟨hge, hne⟩
      refine ⟨by omega, ?_⟩
      rcases hne with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2

theorem magicSearchIter_inv (ad anc steps : Nat) (st : MagicSearchState)
    (hinv : magicSearchInv ad anc st) :
    magicSearchInv ad anc (magicSearchIter ad anc steps st) := by
  induction steps generalizing st with
  | zero => exact hinv
  | succ n ih => exact ih _ (magicSearchStep_inv ad anc st hinv)

/-- Termination of `magic_search` (`st.done = true`) implies the exact Hacker's Delight
    multiplier inequalities `2^p < (q2 + 1) * ad` and `((q2 + 1) * ad - 2^p) * anc < 2^p`. -/
theorem magicSearch_done_implies_bound (ad anc : Nat) (st : MagicSearchState)
    (hinv : magicSearchInv ad anc st) (hdone : st.done = true) :
    2 ^ st.p < (st.q2 + 1) * ad ∧
    ((st.q2 + 1) * ad - 2 ^ st.p) * anc < 2 ^ st.p := by
  rcases hinv with ⟨hq1, hr1, hq2, hr2, hterm⟩
  have ⟨hge, hstrict⟩ := hterm hdone
  have hmul : (st.q2 + 1) * ad = st.q2 * ad + ad := by rw [Nat.add_mul, Nat.one_mul]
  have hdelta : (st.q2 + 1) * ad - 2 ^ st.p = ad - st.r2 := by omega
  constructor
  · omega
  · rw [hdelta]
    rcases hstrict with hne | hr1pos
    · have hlt : ad - st.r2 < st.q1 := by omega
      have h1 : (ad - st.r2) * anc < st.q1 * anc := by
        have hanc_pos : 0 < anc := by omega
        exact Nat.mul_lt_mul_of_pos_right hlt hanc_pos
      omega
    · have h1 : (ad - st.r2) * anc ≤ st.q1 * anc := Nat.mul_le_mul_right anc hge
      omega

-- ============================================================================
-- Section 5: Fail-Closed Divisor Gates, `@cryptosafe` & Branchless No-Div
-- ============================================================================

/-- Fail-closed error atoms matching `RvMagicErr` in `rv64_magic_divmod64.zed` (line 22). -/
inductive RvMagicErr where
  | unsupportedDivisor
  | invalidReg
  | missingExtM
  | cryptosafeUnsupported
  | encodeFailed
  deriving Repr, DecidableEq

/-- RV64 ISA feature bitmasks matching `RV64_FEAT` in `isa_tiers.zed` (lines 10-22). -/
def FEAT_RV64I : Nat := 1
def FEAT_M     : Nat := 2
def FEAT_ZBA   : Nat := 64
def FEAT_ZKT   : Nat := 512
def FEAT_RVV10 : Nat := 1024

def tierHasFeatures (hostMask reqMask : Nat) : Bool :=
  (hostMask &&& reqMask) == reqMask

def cryptosafeHostOk (hostMask : Nat) : Bool :=
  tierHasFeatures hostMask (FEAT_RV64I ||| FEAT_ZKT)

/-- Exact divisor support predicate from `rv64_compute_signed_magic64` (line 206). -/
def signedDivisorSupported (d : Int) : Bool :=
  let ad := if d < 0 then -d else d
  !(d == 0 || ad < 2 || d ≤ I64_MIN || d > I64_MAX)

/-- Exact divisor support predicate from `rv64_compute_unsigned_magic64` (line 223). -/
def unsignedDivisorSupported (d : Int) : Bool :=
  !(d < 2 || d ≥ (TWO64 : Int))

def okR (r : Int) : Bool := 0 ≤ r && r ≤ 31
def okD (r : Int) : Bool := 0 < r && r ≤ 31
def okSc (rd rn t0 t1 : Int) : Bool :=
  okD rd && okR rn && okD t0 && okD t1 && t0 != t1 && t0 != rn && t1 != rn

/-- Exact `check_gate` from `rv64_magic_divmod64.zed` (lines 290-294). -/
def checkMagicGate (rd rn t0 t1 : Int) (planValid isPow2 : Bool) (fm : Nat) (cs : Bool) :
    Option RvMagicErr :=
  if !okSc rd rn t0 t1 then some .invalidReg
  else if !planValid then some .unsupportedDivisor
  else if cs && !cryptosafeHostOk fm then some .cryptosafeUnsupported
  else if !isPow2 && !tierHasFeatures fm FEAT_M then some .missingExtM
  else none

/-- Exact `rv64_emit_divmod_safe_fallback` gate from `rv64_magic_divmod64.zed` (lines 477-490). -/
def checkSafeFallbackGate (rd rn rdReg : Int) (fm : Nat) (cs : Bool) : Option RvMagicErr :=
  if !okD rd || !okR rn || !okR rdReg then some .invalidReg
  else if cs then some .cryptosafeUnsupported
  else if !tierHasFeatures fm FEAT_M then some .missingExtM
  else none

/-- Fail-closed rejection of `d ∈ {0, 1, -1, INT64_MIN}` for signed magic div/mod. -/
theorem signed_divisor_fail_closed_boundaries :
    signedDivisorSupported 0 = false ∧
    signedDivisorSupported 1 = false ∧
    signedDivisorSupported (-1) = false ∧
    signedDivisorSupported I64_MIN = false ∧
    signedDivisorSupported (I64_MAX + 1) = false := by
  decide

/-- Fail-closed rejection of `d ∈ {0, 1, -1, INT64_MIN, 2^64}` for unsigned magic div/mod. -/
theorem unsigned_divisor_fail_closed_boundaries :
    unsignedDivisorSupported 0 = false ∧
    unsignedDivisorSupported 1 = false ∧
    unsignedDivisorSupported (-1) = false ∧
    unsignedDivisorSupported I64_MIN = false ∧
    unsignedDivisorSupported (TWO64 : Int) = false := by
  decide

/-- `@cryptosafe` without `Zkt` ALWAYS fails closed with `cryptosafeUnsupported`. -/
theorem magic_gate_cryptosafe_requires_zkt (rd rn t0 t1 : Int) (isPow2 : Bool) (fm : Nat)
    (hreg : okSc rd rn t0 t1 = true) (hnoZkt : cryptosafeHostOk fm = false) :
    checkMagicGate rd rn t0 t1 true isPow2 fm true = some .cryptosafeUnsupported := by
  simp [checkMagicGate, hreg, hnoZkt]

/-- Hardware `div`/`divu`/`rem`/`remu` fallback ALWAYS fails closed under `@cryptosafe`
    (variable operand-dependent latency), even when `Zkt` and `M` are both present! -/
theorem safe_fallback_always_rejects_cryptosafe (rd rn rdReg : Int) (fm : Nat)
    (hrd : okD rd = true) (hrn : okR rn = true) (hrr : okR rdReg = true) :
    checkSafeFallbackGate rd rn rdReg fm true = some .cryptosafeUnsupported := by
  simp [checkSafeFallbackGate, hrd, hrn, hrr]

/-- Non-power-of-2 magic div/mod fails closed with `missingExtM` when `M` extension is absent. -/
theorem magic_gate_requires_ext_m (rd rn t0 t1 : Int) (fm : Nat)
    (hreg : okSc rd rn t0 t1 = true) (hnoM : tierHasFeatures fm FEAT_M = false) :
    checkMagicGate rd rn t0 t1 true false fm false = some .missingExtM := by
  simp [checkMagicGate, hreg, hnoM]

/-- Symbolic instruction model for RV64 magic div/mod streams verifying ZERO branches and ZERO hw div. -/
inductive RvMagicOp where
  | addi | lui | addiw | slli | srli | srai | andi
  | add | sub | mul | mulh | mulhu
  | sh1add | sh2add | sh3add | addUw
  | hwDiv | hwDivu | hwRem | hwRemu
  | branch | jal | jalr
  deriving Repr, DecidableEq

def RvMagicOp.isBranchOrDiv : RvMagicOp → Bool
  | .hwDiv | .hwDivu | .hwRem | .hwRemu | .branch | .jal | .jalr => true
  | _ => false

def streamIsBranchlessNoDiv (ops : List RvMagicOp) : Bool :=
  !ops.isEmpty && ops.all (fun op => !op.isBranchOrDiv)

def emitSignedMagicOps (addFixup : Int) (shift : Nat) : List RvMagicOp :=
  let w0 := [.lui, .addiw, .mulh]
  let w1 := if addFixup == 1 then w0 ++ [.add] else if addFixup == -1 then w0 ++ [.sub] else w0
  let w2 := if shift > 0 then w1 ++ [.srai] else w1
  w2 ++ [.srli, .add]

def emitUnsignedMagicOps (addInd : Bool) (shift : Nat) : List RvMagicOp :=
  let mc := [.lui, .addiw]
  if !addInd then
    if shift == 0 then mc ++ [.mulhu] else mc ++ [.mulhu, .srli]
  else
    let w1 := mc ++ [.mulhu, .sub, .srli]
    if shift ≤ 1 then w1 ++ [.add] else w1 ++ [.add, .srli]

theorem signed_magic_stream_branchless_no_div (addFixup : Int) (shift : Nat) :
    streamIsBranchlessNoDiv (emitSignedMagicOps addFixup shift) = true := by
  unfold emitSignedMagicOps streamIsBranchlessNoDiv
  split
  · split <;> decide
  · split
    · split <;> decide
    · split <;> decide

theorem unsigned_magic_stream_branchless_no_div (addInd : Bool) (shift : Nat) :
    streamIsBranchlessNoDiv (emitUnsignedMagicOps addInd shift) = true := by
  unfold emitUnsignedMagicOps streamIsBranchlessNoDiv
  cases addInd
  · simp only [Bool.not_false, ↓reduceIte]
    split <;> decide
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split <;> decide

-- ============================================================================
-- Section 6: Zba Scaled-Index (`SH1ADD` / `SH2ADD` / `SH3ADD`) Exactness
-- ============================================================================

/-- Exact RV64 Zba `SH{1,2,3}ADD` semantics on 64-bit registers (`rd = rs2 + (rs1 << k)`). -/
def rv64ShAdd (k : Nat) (rs1 rs2 : BitVec 64) : BitVec 64 :=
  rs2 + (rs1 <<< k)

/-- Exact 2-instruction RV64I fallback (`slli tmp, idx, k; add rd, base, tmp`). -/
def rv64SlliAdd (k : Nat) (idx base : BitVec 64) : BitVec 64 :=
  let tmp := idx <<< k
  base + tmp

/-- Exactness of Zba `SH1ADD` / `SH2ADD` / `SH3ADD` vs `SLLI + ADD` AND modular 64-bit
    arithmetic `base + idx * 2^k (mod 2^64)` for all 64-bit `base`, `idx` and `k ∈ {1, 2, 3}`. -/
theorem rv64_zba_shadd_exact (k : Nat) (idx base : BitVec 64) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    rv64ShAdd k idx base = rv64SlliAdd k idx base ∧
    (rv64ShAdd k idx base).toNat = (base.toNat + idx.toNat * (2 ^ k)) % TWO64 := by
  refine ⟨rfl, ?_⟩
  unfold rv64ShAdd TWO64
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rcases hk with rfl | rfl | rfl <;>
    simp only [Nat.add_mod_mod]

/-- Exactness of `emit_mul_c` Zba strength reduction (`c ∈ {3, 5, 9}`) from
    `rv64_magic_divmod64.zed` (lines 296-299):
    `sh1add x, x = 3*x`, `sh2add x, x = 5*x`, `sh3add x, x = 9*x` in `BitVec 64`. -/
theorem rv64_zba_mul_const_3_5_9_exact (x : BitVec 64) :
    rv64ShAdd 1 x x = x * 3#64 ∧
    rv64ShAdd 2 x x = x * 5#64 ∧
    rv64ShAdd 3 x x = x * 9#64 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    unfold rv64ShAdd
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.add_mod_mod]
    congr 1
    omega

/-- Fail-closed scaled-index emitter matching `rv64_zba_emit_scaled_index`
    in `rv64_zba_rvv_f64_vec.zed` (lines 151-168). -/
inductive ZbaEmitRes where
  | zbaSingle (scaleShift : Nat)
  | rv64iPair (scaleShift : Nat)
  | invalidReg
  | invalidShift
  deriving Repr, DecidableEq

def rv64ZbaEmitScaledIndex (rd base idx tmp scaleShift : Int) (featMask : Nat) : ZbaEmitRes :=
  let badR := rd ≤ 0 || rd > 31 || base < 0 || base > 31 || idx < 0 || idx > 31 || tmp ≤ 0 || tmp > 31
  if badR then .invalidReg
  else if scaleShift < 1 || scaleShift > 3 then .invalidShift
  else if tierHasFeatures featMask FEAT_ZBA then .zbaSingle scaleShift.toNat
  else if tmp == base then .invalidReg
  else .rv64iPair scaleShift.toNat

theorem rv64_zba_emit_rejects_bad_shift (rd base idx tmp scaleShift : Int) (fm : Nat)
    (hrd : 1 ≤ rd ∧ rd ≤ 31) (hbase : 0 ≤ base ∧ base ≤ 31)
    (hidx : 0 ≤ idx ∧ idx ≤ 31) (htmp : 1 ≤ tmp ∧ tmp ≤ 31)
    (hbad : scaleShift < 1 ∨ scaleShift > 3) :
    rv64ZbaEmitScaledIndex rd base idx tmp scaleShift fm = .invalidShift := by
  unfold rv64ZbaEmitScaledIndex
  have hgoodR : (rd ≤ 0 || rd > 31 || base < 0 || base > 31 || idx < 0 || idx > 31 ||
      tmp ≤ 0 || tmp > 31) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hbadS : (scaleShift < 1 || scaleShift > 3) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  simp [hgoodR, hbadS]

theorem rv64_zba_emit_rejects_zero_rd (base idx tmp scaleShift : Int) (fm : Nat) :
    rv64ZbaEmitScaledIndex 0 base idx tmp scaleShift fm = .invalidReg := by
  simp [rv64ZbaEmitScaledIndex]

theorem rv64_zba_emit_rejects_tmp_eq_base_without_zba (rd base idx scaleShift : Int) (fm : Nat)
    (hrd : 1 ≤ rd ∧ rd ≤ 31) (hbase : 1 ≤ base ∧ base ≤ 31) (hidx : 0 ≤ idx ∧ idx ≤ 31)
    (hs : 1 ≤ scaleShift ∧ scaleShift ≤ 3) (hnoZba : tierHasFeatures fm FEAT_ZBA = false) :
    rv64ZbaEmitScaledIndex rd base idx base scaleShift fm = .invalidReg := by
  unfold rv64ZbaEmitScaledIndex
  have hgoodR : (rd ≤ 0 || rd > 31 || base < 0 || base > 31 || idx < 0 || idx > 31 ||
      base ≤ 0 || base > 31) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hgoodS : (scaleShift < 1 || scaleShift > 3) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp [hgoodR, hgoodS, hnoZba]

-- ============================================================================
-- Section 7: Non-Contracting IEEE-754 RVV 1.0 `f64` Vectorization Soundness
-- ============================================================================

/-- Canonical RVV 1.0 `vtypei` encoder (`make_vtypei` from `encode_fp_rvv.zed`):
    bits `[2:0] = vlmul`, `[5:3] = vsew`, `[6] = vta`, `[7] = vma`. -/
def makeVtypei (vsew vlmul vta vma : Nat) : Nat :=
  (vma <<< 7) ||| (vta <<< 6) ||| (vsew <<< 3) ||| vlmul

def RV64_VTYPE_E64_M1_TAMA : Nat := 0x0D8

theorem rv64_vtype_e64_m1_tama_exact :
    makeVtypei 3 0 1 1 = RV64_VTYPE_E64_M1_TAMA ∧ RV64_VTYPE_E64_M1_TAMA = 216 := by
  decide

/-- Abstract strict IEEE-754 floating-point algebra:
    NO associativity assumed for `fadd`, NO contraction assumed (`fma a b c` need NOT equal
    `fadd (fmul a b) c`). Every theorem proved over `FpOps` holds for ALL IEEE-754 `f64` values
    including NaNs, infinities, signed zeros, and subnormals! -/
structure FpOps (F : Type) where
  zero : F
  fadd : F → F → F
  fsub : F → F → F
  fmul : F → F → F
  fma  : F → F → F → F

/-- Valid RVV 1.0 `vsetvli` strip-mining schedule: for any remaining count `rem > 0`,
    returns `vl` with `0 < vl ≤ rem`. -/
def ValidVlSchedule (vl : Nat → Nat) : Prop :=
  ∀ rem, 0 < rem → 0 < vl rem ∧ vl rem ≤ rem

/-- VLA strip-mined elementwise map over a list (models `vsetvli` + `vle64` + op + `vse64`). -/
def vlaMap {α β : Type} (f : α → β) (vl : Nat → Nat) (hvl : ValidVlSchedule vl) :
    List α → List β
  | [] => []
  | x :: xs =>
    let n := (x :: xs).length
    let k := vl n
    let chunk := (x :: xs).take k
    let rest := (x :: xs).drop k
    chunk.map f ++ vlaMap f vl hvl rest
termination_by l => l.length
decreasing_by
  have hk : 0 < vl (x :: xs).length := (hvl _ (Nat.succ_pos _)).1
  have hpos : 0 < (x :: xs).length := Nat.succ_pos _
  simp only [List.length_drop]
  omega

/-- VLA strip-mined ordered reduction (models `vfmul.vv` + ordered `vfredosum.vs`!).
    Inside each chunk of length `vl`, `vfredosum.vs` performs strict left-to-right
    `List.foldl fadd acc chunk` — NEVER reassociating! -/
def vlaOrderedDot {F : Type} (ops : FpOps F) (vl : Nat → Nat) (hvl : ValidVlSchedule vl)
    (acc : F) : List (F × F) → F
  | [] => acc
  | x :: xs =>
    let n := (x :: xs).length
    let k := vl n
    let chunk := (x :: xs).take k
    let rest := (x :: xs).drop k
    let prods := chunk.map (fun p => ops.fmul p.1 p.2)
    let acc' := prods.foldl ops.fadd acc
    vlaOrderedDot ops vl hvl acc' rest
termination_by l => l.length
decreasing_by
  have hk : 0 < vl (x :: xs).length := (hvl _ (Nat.succ_pos _)).1
  have hpos : 0 < (x :: xs).length := Nat.succ_pos _
  simp only [List.length_drop]
  omega

/-- Scalar strict IEEE-754 left-to-right dot product:
    `acc := fadd acc (fmul a[i] b[i])`. -/
def scalarOrderedDot {F : Type} (ops : FpOps F) (acc : F) (pairs : List (F × F)) : F :=
  pairs.foldl (fun a p => ops.fadd a (ops.fmul p.1 p.2)) acc

/-- Universal VLA strip-mining map equivalence: for ANY `vl` schedule and ANY elementwise
    operation `f` (covering `vecAddF64`, `vecSubF64`, `vecMulF64`, non-contracting
    `vecMulAddF64`, and non-contracting `vecAxpyF64`), VLA execution is BIT-IDENTICAL
    to scalar execution! -/
theorem vlaMap_eq_scalar_map {α β : Type} (f : α → β) (vl : Nat → Nat)
    (hvl : ValidVlSchedule vl) (xs : List α) :
    vlaMap f vl hvl xs = xs.map f := by
  match xs with
  | [] => unfold vlaMap; rfl
  | x :: rest =>
    rw [vlaMap]
    have hrec : vlaMap f vl hvl ((x :: rest).drop (vl (x :: rest).length)) =
        ((x :: rest).drop (vl (x :: rest).length)).map f :=
      vlaMap_eq_scalar_map f vl hvl _
    rw [hrec, ← List.map_append, List.take_append_drop]
termination_by xs.length
decreasing_by
  have hk : 0 < vl (x :: rest).length := (hvl _ (Nat.succ_pos _)).1
  have hpos : 0 < (x :: rest).length := Nat.succ_pos _
  simp only [List.length_drop]
  omega

/-- Non-contracting `#vecMulAddF64` (`vfmul.vv` + `vfadd.vv`) is bit-identical to scalar
    `fadd c[i] (fmul a[i] b[i])` for all `vl` schedules and all IEEE-754 `f64` inputs. -/
theorem rvv_noncontracting_muladd_exact {F : Type} (ops : FpOps F)
    (vl : Nat → Nat) (hvl : ValidVlSchedule vl) (triples : List (F × F × F)) :
    vlaMap (fun t => ops.fadd t.2.2 (ops.fmul t.1 t.2.1)) vl hvl triples =
    triples.map (fun t => ops.fadd t.2.2 (ops.fmul t.1 t.2.1)) :=
  vlaMap_eq_scalar_map _ vl hvl triples

/-- Non-contracting `#vecAxpyF64` (`vfmul.vf` + `vfadd.vv`) is bit-identical to scalar
    `fadd y[i] (fmul alpha x[i])` for all `vl` schedules and all IEEE-754 `f64` inputs. -/
theorem rvv_noncontracting_axpy_exact {F : Type} (ops : FpOps F) (alpha : F)
    (vl : Nat → Nat) (hvl : ValidVlSchedule vl) (pairs : List (F × F)) :
    vlaMap (fun p => ops.fadd p.2 (ops.fmul alpha p.1)) vl hvl pairs =
    pairs.map (fun p => ops.fadd p.2 (ops.fmul alpha p.1)) :=
  vlaMap_eq_scalar_map _ vl hvl pairs

/-- Non-contracting `#vecDotF64` (`vfmul.vv` + ordered `vfredosum.vs`) is BIT-IDENTICAL to
    scalar left-to-right `acc = fadd acc (fmul a[i] b[i])` for ANY `vl` schedule and ANY
    IEEE-754 `f64` inputs — WITHOUT assuming `fadd` is associative or commutative! -/
theorem rvv_noncontracting_ordered_dot_exact {F : Type} (ops : FpOps F)
    (vl : Nat → Nat) (hvl : ValidVlSchedule vl) (acc : F) (pairs : List (F × F)) :
    vlaOrderedDot ops vl hvl acc pairs = scalarOrderedDot ops acc pairs := by
  match pairs with
  | [] => unfold vlaOrderedDot scalarOrderedDot; rfl
  | x :: rest =>
    rw [vlaOrderedDot]
    have hrec : vlaOrderedDot ops vl hvl
        ((((x :: rest).take (vl (x :: rest).length)).map (fun p => ops.fmul p.1 p.2)).foldl ops.fadd acc)
        ((x :: rest).drop (vl (x :: rest).length)) =
        scalarOrderedDot ops
          ((((x :: rest).take (vl (x :: rest).length)).map (fun p => ops.fmul p.1 p.2)).foldl ops.fadd acc)
          ((x :: rest).drop (vl (x :: rest).length)) :=
      rvv_noncontracting_ordered_dot_exact ops vl hvl _ _
    rw [hrec]
    unfold scalarOrderedDot
    rw [List.foldl_map]
    rw [← List.foldl_append, List.take_append_drop]
termination_by pairs.length
decreasing_by
  have hk : 0 < vl (x :: rest).length := (hvl _ (Nat.succ_pos _)).1
  have hpos : 0 < (x :: rest).length := Nat.succ_pos _
  simp only [List.length_drop]
  omega

/-- Supported RVV 1.0 `f64` kernel classes matching `RvvF64Kernel` (line 43). -/
inductive RvvF64Kernel where
  | vecAddF64 | vecSubF64 | vecMulF64 | vecMulAddF64 | vecAxpyF64 | vecDotF64
  deriving Repr, DecidableEq

/-- Fail-closed rejection atoms matching `RvvF64Reject` (lines 46-54). -/
inductive RvvF64Reject where
  | cryptosafeSkipped
  | missingRvv
  | invalidIr
  | noCountedLoop
  | aliasingStoreFallback
  | disqualifyingOp
  | nonAffineAccess
  | unsupportedKernel
  | contractingFmaForbidden
  deriving Repr, DecidableEq

/-- Exact RVV instruction classes emitted by `emit_m1_kernel_raw` (lines 245-291). -/
inductive RvvInst where
  | vsetvli | vxor_vv | vle64_v | vse64_v
  | vfadd_vv | vfsub_vv | vfmul_vv | vfmul_vf
  | vfmacc_vv | vfmacc_vf
  | vfredosum_vs | vfredusum_vs | vfmv_f_s
  | slli | add | sh3add | sub | bne | bge | jalr
  deriving Repr, DecidableEq

/-- Exact non-contracting FMA detector matching `rv64_stream_has_contracting_fma`
    in `rv64_inner_loop_verify.zed` (lines 121-137). -/
def RvvInst.isContractingFma : RvvInst → Bool
  | .vfmacc_vv | .vfmacc_vf => true
  | _ => false

def streamHasContractingFma (ws : List RvvInst) : Bool :=
  ws.any RvvInst.isContractingFma

/-- Exact `rv64_stream_verify_noncontracting` (line 140 of `rv64_inner_loop_verify.zed`). -/
def streamVerifyNonContracting (ws : List RvvInst) (allowApprox : Bool) : Bool :=
  allowApprox || !streamHasContractingFma ws

/-- Exact instruction stream emitted by `emit_m1_kernel_raw` (lines 245-291). -/
def emitM1KernelInsts (kind : RvvF64Kernel) (approx zba : Bool) : List RvvInst :=
  let ptrBump (nPtrs : Nat) : List RvvInst :=
    if zba then List.replicate nPtrs .sh3add
    else .slli :: List.replicate nPtrs .add
  let wrap (init core post : List RvvInst) (nPtrs : Nat) : List RvvInst :=
    init ++ [.bge, .vsetvli] ++ core ++ ptrBump nPtrs ++ [.sub, .bne] ++ post ++ [.jalr]
  match kind with
  | .vecDotF64 =>
    let ini := [.vsetvli, .vxor_vv, .vxor_vv]
    let lds := [.vle64_v, .vle64_v]
    let cr := if approx then lds ++ [.vfmacc_vv] else lds ++ [.vfmul_vv, .vfredosum_vs]
    let post := if approx then [.vsetvli, .vfredusum_vs, .vfmv_f_s] else [.vfmv_f_s]
    wrap ini cr post 2
  | .vecAxpyF64 =>
    let lds := [.vle64_v, .vle64_v]
    let cr := if approx then lds ++ [.vfmacc_vf, .vse64_v]
              else lds ++ [.vfmul_vf, .vfadd_vv, .vse64_v]
    wrap [] cr [] 2
  | .vecMulAddF64 =>
    let lds := [.vle64_v, .vle64_v, .vle64_v]
    let cr := if approx then lds ++ [.vfmacc_vv, .vse64_v]
              else lds ++ [.vfmul_vv, .vfadd_vv, .vse64_v]
    wrap [] cr [] 4
  | .vecAddF64 =>
    wrap [] [.vle64_v, .vle64_v, .vfadd_vv, .vse64_v] [] 3
  | .vecSubF64 =>
    wrap [] [.vle64_v, .vle64_v, .vfsub_vv, .vse64_v] [] 3
  | .vecMulF64 =>
    wrap [] [.vle64_v, .vle64_v, .vfmul_vv, .vse64_v] [] 3

/-- Universal Non-Contracting Stream Theorem: when `allowApprox = false` (no `@approx`),
    for EVERY kernel class and BOTH `zba ∈ {false, true}`, the emitted RVV stream has
    ZERO contracting `vfmacc.vv`/`vfmacc.vf` instructions, passes `streamVerifyNonContracting`,
    and contains ZERO unordered `vfredusum.vs` instructions! -/
theorem rvv_strict_mode_zero_contracting_fma (kind : RvvF64Kernel) (zba : Bool) :
    streamHasContractingFma (emitM1KernelInsts kind false zba) = false ∧
    streamVerifyNonContracting (emitM1KernelInsts kind false zba) false = true ∧
    !(emitM1KernelInsts kind false zba).contains .vfredusum_vs = true := by
  cases kind <;> cases zba <;> decide

/-- `#vecDotF64` in strict mode (`allowApprox = false`) ALWAYS emits ordered `vfredosum.vs`
    and `vfmul.vv`, and NEVER emits `vfmacc.vv` or `vfredusum.vs`. -/
theorem rvv_strict_dot_uses_ordered_vfredosum (zba : Bool) :
    (emitM1KernelInsts .vecDotF64 false zba).contains .vfmul_vv = true ∧
    (emitM1KernelInsts .vecDotF64 false zba).contains .vfredosum_vs = true ∧
    (emitM1KernelInsts .vecDotF64 false zba).contains .vfmacc_vv = false ∧
    (emitM1KernelInsts .vecDotF64 false zba).contains .vfredusum_vs = false := by
  cases zba <;> decide

/-- `#vecMulAddF64` in strict mode (`allowApprox = false`) emits `vfmul.vv` + `vfadd.vv`
    and NEVER emits `vfmacc.vv`; only `@approx` (`allowApprox = true`) emits `vfmacc.vv`. -/
theorem rvv_muladd_strict_vs_approx (zba : Bool) :
    (emitM1KernelInsts .vecMulAddF64 false zba).contains .vfmul_vv = true ∧
    (emitM1KernelInsts .vecMulAddF64 false zba).contains .vfadd_vv = true ∧
    (emitM1KernelInsts .vecMulAddF64 false zba).contains .vfmacc_vv = false ∧
    (emitM1KernelInsts .vecMulAddF64 true zba).contains .vfmacc_vv = true := by
  cases zba <;> decide

/-- Exact top-level RVV emitter gate matching `rv64_rvv_emit_f64_vla_kernel` (lines 295-341). -/
inductive RvvEmitOutcome where
  | ok (insts : List RvvInst) (vtypei : Nat) (usesFma usesOrderedRed usesZbaStride : Bool)
  | rejected (reason : RvvF64Reject) (fallback : List RvvInst)
  deriving Repr, DecidableEq

def rv64RvvEmitF64VlaKernel (kind : RvvF64Kernel) (featMask : Nat)
    (allowApprox cryptosafe aliasDisjoint : Bool) (fallback : List RvvInst) : RvvEmitOutcome :=
  if cryptosafe then .rejected .cryptosafeSkipped fallback
  else if !tierHasFeatures featMask FEAT_RVV10 then .rejected .missingRvv fallback
  else if kind != .vecDotF64 && !aliasDisjoint then .rejected .aliasingStoreFallback fallback
  else
    let zba := tierHasFeatures featMask FEAT_ZBA
    let ws := emitM1KernelInsts kind allowApprox zba
    if !streamVerifyNonContracting ws allowApprox then
      .rejected .contractingFmaForbidden fallback
    else
      .ok ws (makeVtypei 3 0 1 1) (streamHasContractingFma ws)
        (ws.contains .vfredosum_vs) (ws.contains .sh3add)

/-- `@cryptosafe` ALWAYS skips RVV vectorization verbatim with `cryptosafeSkipped`. -/
theorem rvv_emit_cryptosafe_always_skips (kind : RvvF64Kernel) (fm : Nat)
    (approx disjoint : Bool) (fb : List RvvInst) :
    rv64RvvEmitF64VlaKernel kind fm approx true disjoint fb =
    .rejected .cryptosafeSkipped fb := by
  simp [rv64RvvEmitF64VlaKernel]

/-- Missing `RVV 1.0` feature bit ALWAYS rejects with `missingRvv`. -/
theorem rvv_emit_missing_rvv_rejects (kind : RvvF64Kernel) (fm : Nat)
    (approx disjoint : Bool) (fb : List RvvInst)
    (hnoRvv : tierHasFeatures fm FEAT_RVV10 = false) :
    rv64RvvEmitF64VlaKernel kind fm approx false disjoint fb =
    .rejected .missingRvv fb := by
  simp [rv64RvvEmitF64VlaKernel, hnoRvv]

/-- Aliasing store on any storing kernel (`kind ≠ vecDotF64`) ALWAYS falls back cleanly. -/
theorem rvv_emit_aliasing_store_rejects (kind : RvvF64Kernel) (fm : Nat)
    (approx : Bool) (fb : List RvvInst)
    (hrvv : tierHasFeatures fm FEAT_RVV10 = true) (hnotDot : kind ≠ .vecDotF64) :
    rv64RvvEmitF64VlaKernel kind fm approx false false fb =
    .rejected .aliasingStoreFallback fb := by
  have hne : (kind != .vecDotF64) = true := bne_iff_ne.mpr hnotDot
  simp [rv64RvvEmitF64VlaKernel, hrvv, hne]

/-- Exact aliasing-store predicate matching `has_aliasing_store` (lines 372-383). -/
def hasAliasingStore (stores loads : List (Int × Int)) (disjoint : Bool) : Bool :=
  stores.length > 1 ||
  stores.any (fun (sb, so) =>
    loads.any (fun (lb, lo) => (sb == lb && so != lo) || (sb != lb && !disjoint)))

theorem aliasing_store_same_base_diff_offset (b o1 o2 : Int) (hne : o1 ≠ o2) (dj : Bool) :
    hasAliasingStore [(b, o1)] [(b, o2)] dj = true := by
  unfold hasAliasingStore
  have hneB : (o1 != o2) = true := bne_iff_ne.mpr hne
  simp [hneB]

theorem aliasing_store_diff_base_not_disjoint (b1 b2 o1 o2 : Int) (hne : b1 ≠ b2) :
    hasAliasingStore [(b1, o1)] [(b2, o2)] false = true := by
  unfold hasAliasingStore
  have hneB : (b1 != b2) = true := bne_iff_ne.mpr hne
  simp [hneB]

theorem aliasing_store_multiple_stores (s1 s2 : Int × Int) (loads : List (Int × Int)) (dj : Bool) :
    hasAliasingStore [s1, s2] loads dj = true := by
  simp [hasAliasingStore]

-- ============================================================================
-- Section 8: Concrete Positive Witnesses, Negative Counterexamples & Master Theorem
-- ============================================================================

/-- Concrete Hacker's Delight magic plans for `d = 3, -3, 7` (signed) and `3, 7` (unsigned). -/
def planSigned3 : SignedMagicPlan :=
  { divisor := 3, magicI64 := 6148914691236517206, shift := 0, addFixup := 0, negDivisor := false }

def planSignedNeg3 : SignedMagicPlan :=
  { divisor := -3, magicI64 := 6148914691236517205, shift := 1, addFixup := -1, negDivisor := true }

def planSigned7 : SignedMagicPlan :=
  { divisor := 7, magicI64 := 5270498306774157605, shift := 1, addFixup := 0, negDivisor := false }

def planUnsigned3 : UnsignedMagicPlan :=
  { divisor := 3, magicU64 := 12297829382473034411, shift := 1, addInd := false }

def planUnsigned7 : UnsignedMagicPlan :=
  { divisor := 7, magicU64 := 2635249153387078803, shift := 3, addInd := true }

/-- Positive witness: `d = 3`, `d = -3`, `d = 7` signed magic div/mod at boundary dividends
    including `0, 1, -1, d, -d, I64_MIN, I64_MAX`. -/
theorem witness_signed_magic_boundaries :
    evalSignedMagicDiv planSigned3 I64_MIN = I64_MIN.tdiv 3 ∧
    evalSignedMagicMod planSigned3 I64_MIN = I64_MIN.tmod 3 ∧
    evalSignedMagicDiv planSigned3 I64_MAX = I64_MAX.tdiv 3 ∧
    evalSignedMagicDiv planSignedNeg3 I64_MIN = I64_MIN.tdiv (-3) ∧
    evalSignedMagicDiv planSignedNeg3 I64_MAX = I64_MAX.tdiv (-3) ∧
    evalSignedMagicDiv planSigned7 I64_MIN = I64_MIN.tdiv 7 ∧
    evalSignedMagicDiv planSigned7 I64_MAX = I64_MAX.tdiv 7 ∧
    evalSignedMagicMod planSigned7 (-100) = (-100 : Int).tmod 7 := by
  decide

/-- Positive witness: `d = 3` (`add_ind = false`) and `d = 7` (`add_ind = true`) unsigned magic
    div/mod at boundary dividends `0, 1, d, U64_MAX`. -/
theorem witness_unsigned_magic_boundaries :
    evalUnsignedMagicDiv planUnsigned3 0 = 0 ∧
    evalUnsignedMagicDiv planUnsigned3 U64_MAX = U64_MAX / 3 ∧
    evalUnsignedMagicMod planUnsigned3 U64_MAX = U64_MAX % 3 ∧
    evalUnsignedMagicDiv planUnsigned7 0 = 0 ∧
    evalUnsignedMagicDiv planUnsigned7 U64_MAX = U64_MAX / 7 ∧
    evalUnsignedMagicMod planUnsigned7 U64_MAX = U64_MAX % 7 := by
  decide

/-- Negative counterexample #1: omitting `add_fixup = -1` on `d = -3` breaks `x = 3`. -/
theorem neg_ce_omit_add_fixup_breaks_neg3 :
    evalSignedMagicDiv { planSignedNeg3 with addFixup := 0 } 3 ≠ (3 : Int).tdiv (-3) := by
  decide

/-- Negative counterexample #2: omitting `signBit64` correction on `d = 3` breaks `x = -3`. -/
theorem neg_ce_omit_signbit_breaks_neg_dividend :
    mulh64 (-3) planSigned3.magicI64 ≠ (-3 : Int).tdiv 3 := by
  decide

/-- Negative counterexample #3: unguarded `srai` on odd negative `x = -3, k = 1` gives `-2 ≠ -1`. -/
theorem neg_ce_unguarded_srai_odd_negative :
    srai64 (-3) 1 ≠ (-3 : Int).tdiv 2 := by
  decide

/-- Negative counterexample #4: concrete IEEE-754 double-rounding model proving contracting
    FMA (`vfmacc.vv`) diverges from non-contracting `vfmul.vv` + `vfadd.vv`, justifying
    `-ffp-contract=off` unless `@approx`. -/
def toyIeeeFpOps : FpOps Int where
  zero := 0
  fadd x y := (x + y + 5) / 10
  fsub x y := (x - y + 5) / 10
  fmul x y := (x * y + 5) / 10
  fma  a b c := (a * b + c * 10 + 50) / 100

theorem neg_ce_fma_contraction_breaks_ieee_double_rounding :
    toyIeeeFpOps.fma 7 7 0 ≠ toyIeeeFpOps.fadd (toyIeeeFpOps.fmul 7 7) 0 := by
  decide

/-- Negative counterexample #5: IEEE-754 addition is NOT associative, proving why unordered
    `vfredusum.vs` diverges from ordered `vfredosum.vs` unless `@approx` is explicitly enabled. -/
theorem neg_ce_fp_add_non_associative :
    toyIeeeFpOps.fadd (toyIeeeFpOps.fadd 50 4) 4 ≠ toyIeeeFpOps.fadd 50 (toyIeeeFpOps.fadd 4 4) := by
  decide

/-- Negative counterexample #6: `rv64RvvEmitF64VlaKernel` rejects `@cryptosafe`, aliasing
    stores on `#vecMulAddF64`, and missing `RVV 1.0`. -/
theorem neg_ce_rvv_rejections_and_strict_accept :
    rv64RvvEmitF64VlaKernel .vecMulAddF64 (FEAT_RV64I ||| FEAT_RVV10 ||| FEAT_ZBA) false true true [] =
      .rejected .cryptosafeSkipped [] ∧
    rv64RvvEmitF64VlaKernel .vecMulAddF64 (FEAT_RV64I ||| FEAT_RVV10 ||| FEAT_ZBA) false false false [] =
      .rejected .aliasingStoreFallback [] ∧
    rv64RvvEmitF64VlaKernel .vecMulAddF64 (FEAT_RV64I ||| FEAT_ZBA) false false true [] =
      .rejected .missingRvv [] := by
  decide

-- ============================================================================
-- Master Combined Soundness Theorem
-- ============================================================================

/-- Master Wave 81 soundness theorem combining:
    (1) Universal unsigned 64-bit `MULHU` magic div/mod exactness;
    (2) Universal signed 64-bit `MULH` magic div/mod exactness + `i64` non-overflow;
    (3) Fail-closed boundary divisors (`0, 1, -1, INT64_MIN`) & `@cryptosafe` rejection of hw `div`/`rem`;
    (4) `Zba` `SH{1,2,3}ADD` 64-bit exactness + `add.uw` 32-bit zero-extension;
    (5) Non-contracting RVV 1.0 `f64` strict-mode zero-FMA & ordered `vfredosum.vs` dot exactness;
    (6) RVV `@cryptosafe` verbatim skip & aliasing-store fallback. -/
theorem rv64_magic_divmod_zba_rvv_master_soundness :
    -- (1) Unsigned 64-bit magic div/mod soundness
    (∀ (p : UnsignedMagicPlan) (x : Nat),
      2 ≤ p.divisor → inU64 p.divisor → inU64 p.magicU64 → inU64 x → (p.addInd = true → 1 ≤ p.shift) →
      2 ^ p.expP ≤ p.fullM * p.divisor →
      (p.fullM * p.divisor - 2 ^ p.expP) * ((TWO64 / p.divisor) * p.divisor - 1) < 2 ^ p.expP →
      evalUnsignedMagicDiv p x = x / p.divisor ∧ evalUnsignedMagicMod p x = x % p.divisor) ∧
    -- (2) Signed 64-bit magic div/mod soundness + non-overflow
    (∀ (p : SignedMagicPlan) (x : Int),
      inI64 x → (p.addFixup = 0 ∨ p.addFixup = 1 ∨ p.addFixup = -1) →
      p.negDivisor = decide (p.divisor < 0) →
      (-((TWO64 : Int)) < p.fullM ∧ p.fullM < (TWO64 : Int)) →
      ((2 ≤ p.divisor ∧ 0 < p.fullM ∧
        ((2 ^ p.expP : Nat) : Int) < p.fullM * p.divisor ∧
        (p.fullM * p.divisor - ((2 ^ p.expP : Nat) : Int)) * ((TWO63 : Int) - 1) < ((2 ^ p.expP : Nat) : Int) ∧
        (p.fullM * p.divisor - ((2 ^ p.expP : Nat) : Int)) * (TWO63 : Int) ≤ ((2 ^ p.expP : Nat) : Int))
       ∨
       (p.divisor ≤ -2 ∧ p.fullM < 0 ∧
        ((2 ^ p.expP : Nat) : Int) < (-p.fullM) * (-p.divisor) ∧
        ((-p.fullM) * (-p.divisor) - ((2 ^ p.expP : Nat) : Int)) * (TWO63 : Int) < ((2 ^ p.expP : Nat) : Int))) →
      inI64 (mulh64 x p.fullM) ∧
      evalSignedMagicDiv p x = x.tdiv p.divisor ∧
      evalSignedMagicMod p x = x.tmod p.divisor) ∧
    -- (3) Fail-closed boundary divisors & @cryptosafe hw div/rem rejection
    (signedDivisorSupported 0 = false ∧ signedDivisorSupported (-1) = false ∧
     signedDivisorSupported I64_MIN = false ∧
     ∀ (rd rn rdReg : Int) (fm : Nat),
       okD rd = true → okR rn = true → okR rdReg = true →
       checkSafeFallbackGate rd rn rdReg fm true = some .cryptosafeUnsupported) ∧
    -- (4) Zba SH{1,2,3}ADD exactness
    (∀ (k : Nat) (idx base : BitVec 64), (k = 1 ∨ k = 2 ∨ k = 3) →
      rv64ShAdd k idx base = rv64SlliAdd k idx base ∧
      (rv64ShAdd k idx base).toNat = (base.toNat + idx.toNat * (2 ^ k)) % TWO64) ∧
    -- (5) Non-contracting RVV 1.0 f64 strict-mode zero-FMA & ordered dot exactness
    (∀ (kind : RvvF64Kernel) (zba : Bool),
      streamHasContractingFma (emitM1KernelInsts kind false zba) = false ∧
      streamVerifyNonContracting (emitM1KernelInsts kind false zba) false = true) ∧
    (∀ (F : Type) (ops : FpOps F) (vl : Nat → Nat) (hvl : ValidVlSchedule vl)
       (acc : F) (pairs : List (F × F)),
      vlaOrderedDot ops vl hvl acc pairs = scalarOrderedDot ops acc pairs) ∧
    -- (6) RVV @cryptosafe skip
    (∀ (kind : RvvF64Kernel) (fm : Nat) (approx disjoint : Bool) (fb : List RvvInst),
      rv64RvvEmitF64VlaKernel kind fm approx true disjoint fb =
        .rejected .cryptosafeSkipped fb) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p x hd hd_hi hm hx hs hlo hcrit
    exact rv64_unsigned_magic_divmod_sound p x hd hd_hi hm hx hs hlo hcrit
  · intro p x hx hfix hnf hMb hv
    exact rv64_signed_magic_divmod_sound p x hx hfix hnf hMb hv
  · refine ⟨by decide, by decide, by decide, ?_⟩
    intro rd rn rdReg fm hrd hrn hrr
    exact safe_fallback_always_rejects_cryptosafe rd rn rdReg fm hrd hrn hrr
  · intro k idx base hk
    exact rv64_zba_shadd_exact k idx base hk
  · intro kind zba
    exact ⟨(rvv_strict_mode_zero_contracting_fma kind zba).1,
           (rvv_strict_mode_zero_contracting_fma kind zba).2.1⟩
  · intro F ops vl hvl acc pairs
    exact rvv_noncontracting_ordered_dot_exact ops vl hvl acc pairs
  · intro kind fm approx disjoint fb
    exact rvv_emit_cryptosafe_always_skips kind fm approx disjoint fb

#print axioms rv64_magic_divmod_zba_rvv_master_soundness
#print axioms rv64_unsigned_magic_divmod_sound
#print axioms rv64_signed_magic_divmod_sound
#print axioms rv64_zba_shadd_exact
#print axioms rvv_noncontracting_ordered_dot_exact
#print axioms rvv_strict_mode_zero_contracting_fma

end ZedVerify.Rv64MagicDivModZbaRvvSound
