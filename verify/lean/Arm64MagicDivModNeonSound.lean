/-
  Wave w81 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/Arm64MagicDivModNeonSound.lean

  Formalizes and proves zero-trust soundness for:
    1. `zed/backend/arm64_full/arm64_magic_divmod64.zed`:
       - Exact 64-bit modular & two's-complement conversion (`u64_wrap`, `u64_to_s64`),
         `SMULH`, `UMULH`, `ASR`, `LSR`, `MSUB`, and zero-cost `MOV Wd, Ws` (`zext32`).
       - Full-range 64-bit Hacker's Delight unsigned magic division & remainder across
         `0 ≤ x < 2^64` for both direct (`add_ind = false`) and 65-bit round-up
         (`add_ind = true`, `SUB` + `LSR #1` + `ADD` + `LSR #(s-1)`) paths, plus exact
         `MSUB` remainder (`x - q * d = x % d`) and overflow-freedom of intermediates.
       - Full-range 64-bit Hacker's Delight signed magic division & remainder across
         `INT64_MIN ≤ x ≤ INT64_MAX` (`-2^63 ≤ x ≤ 2^63 - 1`) for all four `(d ≷ 0, add_sub)`
         cases (`smulh` + optional `add`/`sub` + `asr` + `lsr #63` + `add` + `msub`),
         exact signed overflow-freedom of `smulh + add_sub * x`, and concrete verified
         instances (`d = 3`, `d = 7`, `d = -7`, `d = 10` signed; `d = 3`, `d = 7` unsigned).
       - Parity-guarded signed power-of-2 division & modulo (`#generalBias`,
         `#nonnegProven`, `#exactMultipleProven`).
       - Fail-closed guards for `d ∈ {0, 1, -1, INT64_MIN}`, reserved ABI registers,
         and `@cryptosafe` functions (`#cryptosafeSkipped`).
       - Exact 32-bit AArch64 instruction encoding/decoding round-trip bijectivity.
    2. `zed/backend/arm64_full/arm64_neon_f64_loop_vec.zed`,
       `zed/backend/arm64_full/arm64_neon_f64_loop_vec_aux.zed`, and
       `zed/backend/arm64_full/arm64_neon_f64x2.zed`:
       - Exact 32-bit AArch64 NEON 128-bit `f64x2` (`v.2d`) bitfield encoders & decoder
         (`LDR Q`, `STR Q`, `FADD.2D`, `FSUB.2D`, `FMUL.2D`, `@approx`-gated `FMLA.2D`,
         `FADDP D`, `DUP.2D D0`, `DUP D lane1`, `EOR.16B`) with round-trip bijectivity.
       - Strict IEEE-754 `-ffp-contract=off` non-contracting semantics over an abstract
         non-associative, non-contracting IEEE-754 `f64` algebra (no `fma = fadd ∘ fmul`,
         no associativity/commutativity assumptions): NEVER emits `FMLA.2D`, `FMADD D`,
         or `FADDP D` when `allow_approx = false`.
       - Exact element-by-element & left-to-right reduction IEEE-754 parity for all 6
         NEON `f64` kernels (`dotF64`, `sumF64`, `axpyF64`, `mapAddF64`, `mapMulF64`,
         `scaleF64`) with exact `n % 2` scalar tail for every `n : Nat`.
       - Runtime alias-guard soundness `(dst - src - 1) <u 15` and `.rodata` `f64`
         constant pool signed-zero (`+0.0` vs `-0.0`) preservation.
       - Fail-closed `@cryptosafe`, `#secret`-taint, and missing `FP+NEON` feature checks.
    3. Six Negative-Control Counterexample & Rejection Theorems proving every guard
       (`@cryptosafe`, `d ∈ {0, -1, INT64_MIN}`, signed `pow2` bias, `-ffp-contract=off`
       double-rounding witness, runtime alias guard, and secret taint) is strictly necessary.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/Arm64MagicDivModNeonSound.lean
-/

namespace ZedVerify.Arm64MagicDivModNeonSound

/-! ============================================================================
    PART I: ARM64 64-BIT HACKER'S DELIGHT MAGIC DIVISION & REMAINDER
    Models `zed/backend/arm64_full/arm64_magic_divmod64.zed`
    ============================================================================ -/

section MagicDivMod64

def W64 : Nat := 2 ^ 64
def W63 : Nat := 2 ^ 63
def W32 : Nat := 2 ^ 32
def I64_MIN : Int := -(2 ^ 63 : Int)
def I64_MAX : Int := (2 ^ 63 : Int) - 1
def U64_MAX : Nat := W64 - 1

def isI64 (x : Int) : Prop := I64_MIN ≤ x ∧ x ≤ I64_MAX
def isU64 (u : Nat) : Prop := u < W64

/-- Exact unsigned 64-bit modular wrap (`u64_wrap`). -/
def u64Wrap (x : Int) : Nat := (x % (W64 : Int)).toNat

/-- Exact signed two's-complement conversion (`u64_to_s64`). -/
def u64ToS64 (u : Nat) : Int :=
  if u % W64 ≥ W63 then ((u % W64 : Nat) : Int) - (W64 : Int) else ((u % W64 : Nat) : Int)

theorem u64Wrap_lt (x : Int) : u64Wrap x < W64 := by
  unfold u64Wrap W64
  have h1 : 0 ≤ x % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg x (by decide)
  have h2 : x % ((2 ^ 64 : Nat) : Int) < ((2 ^ 64 : Nat) : Int) := Int.emod_lt_of_pos x (by decide)
  omega

theorem u64ToS64_isI64 (u : Nat) : isI64 (u64ToS64 u) := by
  unfold isI64 u64ToS64 I64_MIN I64_MAX W64 W63
  have hlt : u % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt u (by decide)
  by_cases hge : u % 2 ^ 64 ≥ 2 ^ 63
  · simp only [hge, ↓reduceIte]; omega
  · simp only [hge, ↓reduceIte]; omega

theorem u64ToS64_u64Wrap_id (x : Int) (hx : isI64 x) : u64ToS64 (u64Wrap x) = x := by
  unfold isI64 I64_MIN I64_MAX at hx
  unfold u64ToS64 u64Wrap W64 W63
  by_cases hneg : x < 0
  · have hmod : x % ((2 ^ 64 : Nat) : Int) = x + (2 ^ 64 : Int) := by
      have h1 : (x + (2 ^ 64 : Int)) % ((2 ^ 64 : Nat) : Int) = x + (2 ^ 64 : Int) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      have h2 : (x + (2 ^ 64 : Int)) % ((2 ^ 64 : Nat) : Int) = x % ((2 ^ 64 : Nat) : Int) := by
        exact Int.add_emod_right x ((2 ^ 64 : Nat) : Int)
      omega
    rw [hmod]
    have hto : (x + (2 ^ 64 : Int)).toNat % 2 ^ 64 = (x + (2 ^ 64 : Int)).toNat :=
      Nat.mod_eq_of_lt (by omega)
    rw [hto]
    have hge : (x + (2 ^ 64 : Int)).toNat ≥ 2 ^ 63 := by omega
    simp only [hge, ↓reduceIte]
    omega
  · have hmod : x % ((2 ^ 64 : Nat) : Int) = x :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    have hto : x.toNat % 2 ^ 64 = x.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hto]
    have hlt : ¬ (x.toNat ≥ 2 ^ 63) := by omega
    simp only [hlt, ↓reduceIte]
    omega

theorem u64Wrap_u64ToS64_id (u : Nat) (hu : isU64 u) : u64Wrap (u64ToS64 u) = u := by
  unfold isU64 W64 at hu
  unfold u64Wrap u64ToS64 W64 W63
  have hmodu : u % 2 ^ 64 = u := Nat.mod_eq_of_lt hu
  rw [hmodu]
  by_cases hge : u ≥ 2 ^ 63
  · simp only [hge, ↓reduceIte]
    have hm : ((u : Int) - ((2 ^ 64 : Nat) : Int)) % ((2 ^ 64 : Nat) : Int) = (u : Int) := by
      have h1 : ((u : Int) - ((2 ^ 64 : Nat) : Int)) % ((2 ^ 64 : Nat) : Int) =
                (u : Int) % ((2 ^ 64 : Nat) : Int) := by
        have := Int.add_emod_right ((u : Int) - ((2 ^ 64 : Nat) : Int)) ((2 ^ 64 : Nat) : Int)
        have hcancel : (u : Int) - ((2 ^ 64 : Nat) : Int) + ((2 ^ 64 : Nat) : Int) = (u : Int) := by omega
        rw [hcancel] at this
        exact this.symm
      have h2 : (u : Int) % ((2 ^ 64 : Nat) : Int) = (u : Int) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      omega
    rw [hm]; omega
  · simp only [hge, ↓reduceIte]
    have hm : (u : Int) % ((2 ^ 64 : Nat) : Int) = (u : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hm]; omega

/-! ### Section 1.1: Architectural AArch64 64-bit Arithmetic Primitives -/

/-- Architectural `SMULH Xd, Xn, Xm`: high 64 bits of signed 128-bit product (`⌊(x * m) / 2^64⌋`). -/
def smulh64 (x m : Int) : Int := (x * m) / (W64 : Int)

/-- Architectural `UMULH Xd, Xn, Xm`: high 64 bits of unsigned 128-bit product (`⌊(x * m) / 2^64⌋`). -/
def umulh64 (x m : Nat) : Nat := (x * m) / W64

/-- Architectural `ASR Xd, Xn, #s`: arithmetic right shift (`⌊x / 2^s⌋`). -/
def asr64 (x : Int) (s : Nat) : Int := x / ((2 ^ s : Nat) : Int)

/-- Architectural `LSR Xd, Xn, #s`: logical right shift (`⌊u / 2^s⌋`). -/
def lsr64 (u : Nat) (s : Nat) : Nat := u / (2 ^ s)

/-- Architectural `LSR x8, x17, #63` on a signed `i64` register (`1` if negative, `0` if non-negative). -/
def signBit64 (x : Int) : Int := if x < 0 then 1 else 0

/-- Architectural `MSUB Xd, Xn, Xm, Xa`: `Xa - Xn * Xm`. -/
def msub64 (a q d : Int) : Int := a - q * d

/-- Architectural `MOV Wd, Ws` (`ORR Wd, WZR, Ws`): zero-cost 32-bit zero-extension. -/
def movW32Zext (x : Nat) : Nat := x % W32

theorem signBit64_eq_lsr63 (x : Int) (hx : isI64 x) :
    (lsr64 (u64Wrap x) 63 : Int) = signBit64 x := by
  unfold isI64 I64_MIN I64_MAX at hx
  unfold lsr64 u64Wrap signBit64 W64
  by_cases hneg : x < 0
  · simp only [hneg, ↓reduceIte]
    have hmod : x % ((2 ^ 64 : Nat) : Int) = x + (2 ^ 64 : Int) := by
      have h1 : (x + (2 ^ 64 : Int)) % ((2 ^ 64 : Nat) : Int) = x + (2 ^ 64 : Int) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      have h2 : (x + (2 ^ 64 : Int)) % ((2 ^ 64 : Nat) : Int) = x % ((2 ^ 64 : Nat) : Int) :=
        Int.add_emod_right x ((2 ^ 64 : Nat) : Int)
      omega
    rw [hmod]
    have hge : 2 ^ 63 ≤ (x + (2 ^ 64 : Int)).toNat := by omega
    have hlt : (x + (2 ^ 64 : Int)).toNat < 2 * 2 ^ 63 := by omega
    have hdiv : (x + (2 ^ 64 : Int)).toNat / 2 ^ 63 = 1 := by omega
    omega
  · simp only [hneg, ↓reduceIte]
    have hmod : x % ((2 ^ 64 : Nat) : Int) = x := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    have hdiv : x.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by omega)
    omega

theorem movW32Zext_sound (x : Nat) : movW32Zext x < W32 ∧ movW32Zext x = x % 2 ^ 32 := by
  unfold movW32Zext W32
  exact ⟨Nat.mod_lt x (by decide), rfl⟩

/-! ### Section 1.2: Fail-Closed Guards, Register Policy & `@cryptosafe` -/

inductive MagicDivErr where
  | divByZero
  | unsupportedDivisor
  | invalidReg
  | cryptosafeSkipped
  deriving DecidableEq, Repr

inductive Pow2GuardMode where
  | generalBias
  | nonnegProven
  | exactMultipleProven
  deriving DecidableEq, Repr

/-- Exact `ok_user_gpr` predicate from `arm64_magic_divmod64.zed` (lines 104–110). -/
def okUserGpr (r : Nat) : Bool :=
  r ≤ 30 && r != 8 && r != 16 && r != 17 && r != 18 && r != 29 && r != 30

/-- Exact signed divisor & `@cryptosafe` guard from `arm64_emit_signed_magic_divmod` &
    `plan_signed_magic_div64` (lines 194–198, 375–385). -/
def checkSignedMagicGuard (rd rn : Nat) (d : Int) (cryptosafe : Bool) : Except MagicDivErr Unit :=
  if cryptosafe then .error .cryptosafeSkipped
  else if !okUserGpr rd || !okUserGpr rn then .error .invalidReg
  else if d == 0 then .error .divByZero
  else if d == 1 || d == -1 || d ≤ I64_MIN || d ≥ (W63 : Int) then .error .unsupportedDivisor
  else .ok ()

/-- Exact unsigned divisor & `@cryptosafe` guard from `arm64_emit_unsigned_magic_divmod` &
    `plan_unsigned_magic_div64` (lines 251–253, 406–415). -/
def checkUnsignedMagicGuard (rd rn : Nat) (d : Int) (cryptosafe : Bool) : Except MagicDivErr Unit :=
  if cryptosafe then .error .cryptosafeSkipped
  else if !okUserGpr rd || !okUserGpr rn then .error .invalidReg
  else if d == 0 then .error .divByZero
  else if d < 2 || d ≥ (W64 : Int) then .error .unsupportedDivisor
  else .ok ()

theorem signedGuard_ok_bounds {rd rn : Nat} {d : Int} {cs : Bool}
    (h : checkSignedMagicGuard rd rn d cs = .ok ()) :
    cs = false ∧ okUserGpr rd = true ∧ okUserGpr rn = true ∧
    2 ≤ d.natAbs ∧ d.natAbs ≤ W63 - 1 ∧ d ≠ 0 ∧ d ≠ 1 ∧ d ≠ -1 ∧ d ≠ I64_MIN := by
  unfold checkSignedMagicGuard at h
  unfold I64_MIN W63 at h ⊢
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hcs hreg hd0 hrange
          have hcsf : cs = false := by cases cs <;> simp_all
          have hrg : okUserGpr rd = true ∧ okUserGpr rn = true := by
            cases h1 : okUserGpr rd <;> cases h2 : okUserGpr rn <;> simp_all
          have hd0' : d ≠ 0 := by intro heq; simp [heq] at hd0
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hrange
          refine ⟨hcsf, hrg.1, hrg.2, ?_, ?_, hd0', hrange.1.1.1, hrange.1.1.2, ?_⟩ <;> omega

theorem unsignedGuard_ok_bounds {rd rn : Nat} {d : Int} {cs : Bool}
    (h : checkUnsignedMagicGuard rd rn d cs = .ok ()) :
    cs = false ∧ okUserGpr rd = true ∧ okUserGpr rn = true ∧
    2 ≤ d ∧ d < (W64 : Int) := by
  unfold checkUnsignedMagicGuard at h
  unfold W64 at h ⊢
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hcs hreg hd0 hrange
          have hcsf : cs = false := by cases cs <;> simp_all
          have hrg : okUserGpr rd = true ∧ okUserGpr rn = true := by
            cases h1 : okUserGpr rd <;> cases h2 : okUserGpr rn <;> simp_all
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hrange
          exact ⟨hcsf, hrg.1, hrg.2, by omega, by omega⟩

/-! ### Section 1.3: Full-Range 64-Bit Unsigned Hacker's Delight Soundness (`UMULH` + `LSR` + `MSUB`) -/

/-- Architectural evaluation of `arm64_emit_unsigned_magic_divmod` non-pow2 quotient path
    (lines 425–435 of `arm64_magic_divmod64.zed`). -/
def evalUnsignedMagicQuot (x m s : Nat) (addInd : Bool) : Nat :=
  let t1 := umulh64 x m
  if addInd then
    let t2 := lsr64 (x - t1) 1
    let t3 := t1 + t2
    lsr64 t3 (s - 1)
  else
    lsr64 t1 s

/-- Architectural `MSUB` unsigned remainder (`Xd = Xn - Xq * d`). -/
def evalUnsignedMagicRem (x d m s : Nat) (addInd : Bool) : Nat :=
  x - evalUnsignedMagicQuot x m s addInd * d

private theorem nat_div_pow_add (a k1 k2 : Nat) :
    (a / 2 ^ k1) / 2 ^ k2 = a / 2 ^ (k1 + k2) := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_add]

/-- Key overflow-free identity for Hacker's Delight unsigned `add_ind = true` (65-bit multiplier
    `mf = W64 + m`): `t1 = umulh64 x m ≤ x`, `t1 + (x - t1)/2 < W64`, and
    `lsr64 (t1 + lsr64 (x - t1) 1) (s - 1) = (x * (W64 + m)) / 2^(64 + s)`. -/
theorem unsigned_add_ind_exact_and_no_overflow (x m s : Nat)
    (hx : x < W64) (hm : m < W64) (hs : 1 ≤ s) :
    umulh64 x m ≤ x ∧
    umulh64 x m + lsr64 (x - umulh64 x m) 1 < W64 ∧
    evalUnsignedMagicQuot x m s true = (x * (W64 + m)) / 2 ^ (64 + s) := by
  have ht1_le : umulh64 x m ≤ x := by
    unfold umulh64 W64 at *
    have hmul : x * m ≤ x * 2 ^ 64 := Nat.mul_le_mul_left x (Nat.le_of_lt hm)
    have hdiv : x * m / 2 ^ 64 ≤ x * 2 ^ 64 / 2 ^ 64 := Nat.div_le_div_right hmul
    simpa [Nat.mul_div_cancel _ (show 0 < 2 ^ 64 by decide)] using hdiv
  have ht3_lt : umulh64 x m + lsr64 (x - umulh64 x m) 1 < W64 := by
    unfold lsr64
    omega
  refine ⟨ht1_le, ht3_lt, ?_⟩
  unfold evalUnsignedMagicQuot lsr64 umulh64
  simp only [↓reduceIte]
  have ht1_le' : x * m / W64 ≤ x := ht1_le
  have hhalf : x * m / W64 + (x - x * m / W64) / 2 ^ 1 = (x + x * m / W64) / 2 := by
    have h2 : (2 ^ 1 : Nat) = 2 := by decide
    rw [h2]; omega
  rw [hhalf]
  have hadd : x + x * m / W64 = (x * W64 + x * m) / W64 := by
    have hw : 0 < W64 := by unfold W64; decide
    rw [Nat.add_comm (x * W64) (x * m), Nat.add_mul_div_right _ _ hw, Nat.add_comm]
  rw [hadd, ← Nat.mul_add]
  have hpow : W64 = 2 ^ 64 := rfl
  rw [hpow, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  congr 1
  have h64 : 2 ^ 64 * (2 * 2 ^ (s - 1)) = 2 ^ (64 + s) := by
    rw [← Nat.mul_assoc]
    have h1 : 2 ^ 64 * 2 = 2 ^ 65 := by decide
    rw [h1, ← Nat.pow_add]
    congr 1; omega
  exact h64

/-- Master Full-Range 64-Bit Unsigned Hacker's Delight Quotient & Remainder Soundness Theorem.
    Covers EVERY `x < 2^64`, BOTH `add_ind = false` and `add_ind = true`, and exact `MSUB` rem. -/
theorem unsigned_magic_divmod64_sound
    (d mf s e : Nat) (addInd : Bool)
    (hd : 2 ≤ d)
    (hmf_eq : mf * d = 2 ^ (64 + s) + e)
    (hmf_bound : if addInd then W64 ≤ mf ∧ mf < 2 * W64 ∧ 1 ≤ s else mf < W64)
    (he : ∀ x < W64, x * e < (d - x % d) * 2 ^ (64 + s)) :
    let m := if addInd then mf - W64 else mf
    ∀ x < W64,
      evalUnsignedMagicQuot x m s addInd = x / d ∧
      evalUnsignedMagicRem x d m s addInd = x % d := by
  intro m x hx
  have hquot_eq : evalUnsignedMagicQuot x m s addInd = (x * mf) / 2 ^ (64 + s) := by
    cases addInd
    · simp only [Bool.false_eq_true, ↓reduceIte] at hmf_bound
      dsimp only [m]
      unfold evalUnsignedMagicQuot umulh64 lsr64 W64
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact nat_div_pow_add (x * mf) 64 s
    · simp only [↓reduceIte] at hmf_bound
      dsimp only [m]
      simp only [↓reduceIte]
      have hm_lt : mf - W64 < W64 := by
        have h2w : 2 * W64 = W64 + W64 := Nat.two_mul W64
        have hlt2 : mf < W64 + W64 := h2w ▸ hmf_bound.2.1
        exact Nat.sub_lt_left_of_lt_add hmf_bound.1 hlt2
      have hadd := unsigned_add_ind_exact_and_no_overflow x (mf - W64) s hx hm_lt hmf_bound.2.2
      have hmf_rec : W64 + (mf - W64) = mf := Nat.add_sub_of_le hmf_bound.1
      rw [hadd.2.2, hmf_rec]
  have hmain : (x * mf) / 2 ^ (64 + s) = x / d := by
    let q := x / d
    let r := x % d
    let K := 2 ^ (64 + s)
    have hK_pos : 0 < K := Nat.pow_pos Nat.zero_lt_two
    have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd
    have hdiv_mod : x = q * d + r := by
      have := Nat.div_add_mod x d; rw [Nat.mul_comm] at this; exact this.symm
    have hr_lt : r < d := Nat.mod_lt x hd_pos
    have hprod : d * (x * mf) = q * (d * K) + (r * K + x * e) := by
      calc d * (x * mf) = x * (mf * d) := by rw [Nat.mul_comm d (x * mf), Nat.mul_assoc, Nat.mul_comm mf d]
        _ = x * (K + e) := by rw [hmf_eq]
        _ = x * K + x * e := Nat.mul_add x K e
        _ = (q * d + r) * K + x * e := by rw [← hdiv_mod]
        _ = q * d * K + r * K + x * e := by rw [Nat.add_mul]
        _ = q * (d * K) + r * K + x * e := by rw [Nat.mul_assoc]
        _ = q * (d * K) + (r * K + x * e) := Nat.add_assoc _ _ _
    have hxe : x * e < (d - r) * K := he x hx
    have hlo : d * (q * K) ≤ d * (x * mf) := by
      rw [hprod, Nat.mul_left_comm d q K]
      exact Nat.le_add_right _ _
    have hhi : d * (x * mf) < d * ((q + 1) * K) := by
      rw [hprod, Nat.add_mul q 1 K, Nat.one_mul, Nat.mul_add, Nat.mul_left_comm d q K]
      have hsub : r * K + (d - r) * K = d * K := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt hr_lt)]
      have hlt_tail : r * K + x * e < d * K := by
        rw [← hsub]; exact Nat.add_lt_add_left hxe (r * K)
      exact Nat.add_lt_add_left hlt_tail (q * (d * K))
    have hlo' : q * K ≤ x * mf := Nat.le_of_mul_le_mul_left hlo hd_pos
    have hhi' : x * mf < (q + 1) * K := Nat.lt_of_mul_lt_mul_left hhi
    have hge : q ≤ (x * mf) / K := by
      have := Nat.div_le_div_right (c := K) hlo'
      rwa [Nat.mul_div_cancel q hK_pos] at this
    have hlt : (x * mf) / K < q + 1 := by
      rw [Nat.div_lt_iff_lt_mul hK_pos]; exact hhi'
    exact Nat.le_antisymm (Nat.le_of_lt_succ hlt) hge
  refine ⟨by rw [hquot_eq, hmain], ?_⟩
  unfold evalUnsignedMagicRem
  rw [hquot_eq, hmain]
  have hdm := Nat.div_add_mod x d
  rw [Nat.mul_comm] at hdm
  exact Nat.sub_eq_of_eq_add' hdm.symm

/-- Sufficient error bound corollary: `(W64 - 1) * e < 2^(64 + s)` implies the exact
    per-input bound `∀ x < W64, x * e < (d - x % d) * 2^(64 + s)`. -/
theorem unsigned_magic_err_bound_simple (d s e : Nat) (hd : 2 ≤ d)
    (he : U64_MAX * e < 2 ^ (64 + s)) :
    ∀ x < W64, x * e < (d - x % d) * 2 ^ (64 + s) := by
  intro x hx
  have h1 : x * e ≤ U64_MAX * e := Nat.mul_le_mul_right e (by unfold U64_MAX; omega)
  have h2 : 1 ≤ d - x % d := by have := Nat.mod_lt x (by omega : 0 < d); omega
  have h3 : 2 ^ (64 + s) ≤ (d - x % d) * 2 ^ (64 + s) :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- Concrete Verified Full-Range Unsigned Magic-DivMod Instantiations across ALL `2^64` inputs:
    `d = 3` (`addInd = false`, `UMULH + LSR #1`) and `d = 7` (`addInd = true`, 65-bit round-up). -/
theorem unsigned_magic_divmod64_concrete_d3 :
    ∀ x < W64,
      evalUnsignedMagicQuot x 12297829382473034411 1 false = x / 3 ∧
      evalUnsignedMagicRem x 3 12297829382473034411 1 false = x % 3 := by
  have h := unsigned_magic_divmod64_sound 3 12297829382473034411 1 1 false
    (by decide) (by decide) (by unfold W64; decide)
    (unsigned_magic_err_bound_simple 3 1 1 (by decide) (by unfold U64_MAX W64; decide))
  simpa using h

theorem unsigned_magic_divmod64_concrete_d7_addInd :
    ∀ x < W64,
      evalUnsignedMagicQuot x 2635249153387078803 3 true = x / 7 ∧
      evalUnsignedMagicRem x 7 2635249153387078803 3 true = x % 7 := by
  have h := unsigned_magic_divmod64_sound 7 21081993227096630419 3 5 true
    (by decide) (by decide) (by unfold W64; decide)
    (unsigned_magic_err_bound_simple 7 3 5 (by decide) (by unfold U64_MAX W64; decide))
  simpa [W64] using h

/-- Unsigned power-of-2 division (`LSR #k`) & modulo (`UBFX #0, #k`) soundness for `1 ≤ k ≤ 63`. -/
theorem unsigned_pow2_divmod64_sound (x k : Nat) (hk : 1 ≤ k ∧ k ≤ 63) :
    lsr64 x k = x / 2 ^ k ∧ x % 2 ^ k = x - lsr64 x k * 2 ^ k := by
  unfold lsr64
  refine ⟨rfl, ?_⟩
  have := Nat.div_add_mod x (2 ^ k)
  rw [Nat.mul_comm] at this
  have _ := hk
  omega

/-! ### Section 1.4: Full-Range 64-Bit Signed Hacker's Delight Soundness (`SMULH` + `ASR` + `MSUB`) -/

/-- Architectural evaluation of `arm64_emit_signed_magic_divmod` non-pow2 quotient path
    (lines 388–394 of `arm64_magic_divmod64.zed`). -/
def evalSignedMagicQuot (x multS64 : Int) (s : Nat) (addSub : Int) : Int :=
  let t0 := smulh64 x multS64
  let t1 := if addSub > 0 then t0 + x else if addSub < 0 then t0 - x else t0
  let t2 := asr64 t1 s
  t2 + signBit64 t2

/-- Architectural `MSUB` signed remainder (`Xd = Xn - Xq * d`). -/
def evalSignedMagicRem (x d multS64 : Int) (s : Nat) (addSub : Int) : Int :=
  msub64 x (evalSignedMagicQuot x multS64 s addSub) d

private theorem int_ediv_pow_add (a : Int) (k1 k2 : Nat) :
    (a / ((2 ^ k1 : Nat) : Int)) / ((2 ^ k2 : Nat) : Int) = a / ((2 ^ (k1 + k2) : Nat) : Int) := by
  have hk1 : (0 : Int) ≤ ((2 ^ k1 : Nat) : Int) := Int.natCast_nonneg _
  have hmul : ((2 ^ k1 : Nat) : Int) * ((2 ^ k2 : Nat) : Int) = ((2 ^ (k1 + k2) : Nat) : Int) := by
    exact_mod_cast (Nat.pow_add 2 k1 k2).symm
  rw [Int.ediv_ediv_of_nonneg hk1, hmul]

/-- Exact signed `SMULH` + `add_sub` consolidation & 64-bit signed overflow-freedom:
    In all four `(d ≷ 0, add_sub ∈ {-1, 0, 1})` branches of `plan_signed_magic_div64`
    (lines 232–245), `t1 = ⌊(x * M_signed) / 2^64⌋` AND `t1 ∈ [I64_MIN, I64_MAX]`! -/
theorem signed_smulh_adjust_exact_and_no_overflow
    (x : Int) (mp : Nat) (dNeg : Bool)
    (hx : isI64 x) (hmp_pos : 0 < mp) (hmp_lt : mp < W64) :
    let mSigned : Int := if dNeg then -(mp : Int) else (mp : Int)
    let multU64 : Nat := if dNeg then W64 - mp else mp
    let multS64 : Int := u64ToS64 multU64
    let addSub : Int :=
      if !dNeg then (if mp ≥ W63 then 1 else 0)
      else (if mp ≤ W63 then 0 else -1)
    let t0 := smulh64 x multS64
    let t1 := if addSub > 0 then t0 + x else if addSub < 0 then t0 - x else t0
    t1 = (x * mSigned) / (W64 : Int) ∧ isI64 t1 := by
  unfold isI64 I64_MIN I64_MAX at hx ⊢
  have hw64 : (0 : Int) < (W64 : Int) := by unfold W64; decide
  have ht1_eq :
      let mSigned : Int := if dNeg then -(mp : Int) else (mp : Int)
      let multU64 : Nat := if dNeg then W64 - mp else mp
      let multS64 : Int := u64ToS64 multU64
      let addSub : Int :=
        if !dNeg then (if mp ≥ W63 then 1 else 0)
        else (if mp ≤ W63 then 0 else -1)
      let t0 := smulh64 x multS64
      let t1 := if addSub > 0 then t0 + x else if addSub < 0 then t0 - x else t0
      t1 = (x * mSigned) / (W64 : Int) := by
    cases dNeg
    · -- d > 0
      dsimp only
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hge : mp ≥ W63
      · simp only [hge, ↓reduceIte]
        have hms : u64ToS64 mp = (mp : Int) - (W64 : Int) := by
          unfold u64ToS64
          rw [Nat.mod_eq_of_lt hmp_lt]
          simp only [hge, ↓reduceIte]
        rw [hms]
        unfold smulh64
        have hrew : x * ((mp : Int) - (W64 : Int)) = x * (mp : Int) + (-x) * (W64 : Int) := by
          rw [Int.mul_sub, Int.sub_eq_add_neg, Int.neg_mul]
        rw [hrew, Int.add_mul_ediv_right _ _ (Int.ne_of_gt hw64)]
        omega
      · simp only [hge, ↓reduceIte]
        have hms : u64ToS64 mp = (mp : Int) := by
          unfold u64ToS64
          rw [Nat.mod_eq_of_lt hmp_lt]
          simp only [hge, ↓reduceIte]
        rw [hms]; rfl
    · -- d < 0
      dsimp only
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hsub_lt : W64 - mp < W64 := by omega
      by_cases hle : mp ≤ W63
      · simp only [hle, ↓reduceIte]
        have hge : W64 - mp ≥ W63 := by unfold W64 W63 at *; omega
        have hms : u64ToS64 (W64 - mp) = -(mp : Int) := by
          unfold u64ToS64
          rw [Nat.mod_eq_of_lt hsub_lt]
          simp only [hge, ↓reduceIte]
          omega
        rw [hms]; rfl
      · simp only [hle, ↓reduceIte]
        have hlt : ¬ (W64 - mp ≥ W63) := by unfold W64 W63 at *; omega
        have hms : u64ToS64 (W64 - mp) = (W64 : Int) - (mp : Int) := by
          unfold u64ToS64
          rw [Nat.mod_eq_of_lt hsub_lt]
          simp only [hlt, ↓reduceIte]
          omega
        rw [hms]
        unfold smulh64
        have hrew : x * ((W64 : Int) - (mp : Int)) = x * (-(mp : Int)) + x * (W64 : Int) := by
          rw [Int.mul_sub, Int.mul_neg, Int.sub_eq_add_neg, Int.add_comm]
        rw [hrew, Int.add_mul_ediv_right _ _ (Int.ne_of_gt hw64)]
        omega
  refine ⟨ht1_eq, ?_⟩
  dsimp only at ht1_eq ⊢
  rw [ht1_eq]
  have hprod_bounds : -(2 ^ 63 : Int) * (W64 : Int) ≤ x * (if dNeg then -(mp : Int) else (mp : Int)) ∧
                      x * (if dNeg then -(mp : Int) else (mp : Int)) < (2 ^ 63 : Int) * (W64 : Int) := by
    unfold W64 at hmp_lt ⊢
    cases dNeg <;> simp only [↓reduceIte, Bool.false_eq_true]
    · constructor
      · have h1 : -(2 ^ 63 : Int) * (mp : Int) ≤ x * (mp : Int) :=
          Int.mul_le_mul_of_nonneg_right hx.1 (by omega)
        have h2 : -(2 ^ 63 : Int) * ((2 ^ 64 : Nat) : Int) ≤ -(2 ^ 63 : Int) * (mp : Int) :=
          Int.mul_le_mul_of_nonpos_left (by decide : -(2 ^ 63 : Int) ≤ 0) (by omega : (mp : Int) ≤ ((2 ^ 64 : Nat) : Int))
        omega
      · by_cases hx0 : x ≤ 0
        · have : x * (mp : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hx0 (by omega)
          have hpos : (0 : Int) < (2 ^ 63 : Int) * ((2 ^ 64 : Nat) : Int) := by decide
          omega
        · have h1 : x * (mp : Int) < x * ((2 ^ 64 : Nat) : Int) :=
            Int.mul_lt_mul_of_pos_left (by omega) (by omega)
          have h2 : x * ((2 ^ 64 : Nat) : Int) ≤ (2 ^ 63 : Int) * ((2 ^ 64 : Nat) : Int) :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
          omega
    · constructor
      · by_cases hx0 : 0 ≤ x
        · have h1 : (2 ^ 63 : Int) * (-(mp : Int)) ≤ x * (-(mp : Int)) :=
            Int.mul_le_mul_of_nonpos_right (by omega) (by omega)
          have h2 : -(2 ^ 63 : Int) * ((2 ^ 64 : Nat) : Int) ≤ (2 ^ 63 : Int) * (-(mp : Int)) := by
            have := Int.mul_le_mul_of_nonneg_left (by omega : -((2 ^ 64 : Nat) : Int) ≤ -(mp : Int))
              (by decide : (0 : Int) ≤ 2 ^ 63)
            simpa [Int.mul_neg, Int.neg_mul] using this
          omega
        · have : 0 ≤ x * (-(mp : Int)) := Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
          have hneg : -(2 ^ 63 : Int) * ((2 ^ 64 : Nat) : Int) ≤ 0 := by decide
          omega
      · by_cases hx0 : 0 ≤ x
        · have : x * (-(mp : Int)) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hx0 (by omega)
          have hpos : (0 : Int) < (2 ^ 63 : Int) * ((2 ^ 64 : Nat) : Int) := by decide
          omega
        · have h1 : x * (-(mp : Int)) = (-x) * (mp : Int) := by
            rw [Int.mul_neg, Int.neg_mul]
          rw [h1]
          have h2 : (-x) * (mp : Int) < (-x) * ((2 ^ 64 : Nat) : Int) :=
            Int.mul_lt_mul_of_pos_left (by omega) (by omega)
          have h3 : (-x) * ((2 ^ 64 : Nat) : Int) ≤ (2 ^ 63 : Int) * ((2 ^ 64 : Nat) : Int) :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
          omega
  have hge : -(2 ^ 63 : Int) ≤ (x * (if dNeg then -(mp : Int) else (mp : Int))) / (W64 : Int) := by
    have := Int.ediv_le_ediv hw64 hprod_bounds.1
    rwa [Int.mul_ediv_cancel _ (Int.ne_of_gt hw64)] at this
  have hlt : (x * (if dNeg then -(mp : Int) else (mp : Int))) / (W64 : Int) < (2 ^ 63 : Int) := by
    rw [Int.ediv_lt_iff_lt_mul hw64]
    exact hprod_bounds.2
  omega

/-- Master Full-Range 64-Bit Signed Hacker's Delight Quotient & Remainder Soundness Theorem.
    Proves that for ANY non-power-of-2 divisor `d` with `2 ≤ |d| ≤ 2^63 - 1`, ANY valid
    `(mp, s, e)` with `mp * |d| = 2^(64 + s) + e`, `1 ≤ e`, and tight signed error bounds
    `(W63 - 1) * e < 2^(64 + s)`, `W63 * e ≤ 2^(64 + s)`, and `(d < 0 → W63 * e < 2^(64 + s))`,
    and EVERY signed 64-bit input `x ∈ [INT64_MIN, INT64_MAX]`:
      `evalSignedMagicQuot x multS64 s addSub = Int.tdiv x d`
      AND
      `evalSignedMagicRem x d multS64 s addSub = Int.tmod x d`! -/
theorem signed_magic_divmod64_sound
    (d : Int) (mp s e : Nat)
    (hd_lo : 2 ≤ d.natAbs) (hd_hi : d.natAbs ≤ W63 - 1)
    (hmp_pos : 0 < mp) (hmp_lt : mp < W64)
    (hmf_eq : mp * d.natAbs = 2 ^ (64 + s) + e)
    (he_pos : 1 ≤ e)
    (he_pos_bound : (if d < 0 then W63 else W63 - 1) * e < 2 ^ (64 + s))
    (he_neg_bound : W63 * e ≤ 2 ^ (64 + s)) :
    let dNeg : Bool := decide (d < 0)
    let multU64 : Nat := if dNeg then W64 - mp else mp
    let multS64 : Int := u64ToS64 multU64
    let addSub : Int :=
      if !dNeg then (if mp ≥ W63 then 1 else 0)
      else (if mp ≤ W63 then 0 else -1)
    ∀ x : Int, isI64 x →
      evalSignedMagicQuot x multS64 s addSub = Int.tdiv x d ∧
      evalSignedMagicRem x d multS64 s addSub = Int.tmod x d := by
  intro dNeg multU64 multS64 addSub x hx
  have hadj := signed_smulh_adjust_exact_and_no_overflow x mp dNeg hx hmp_pos hmp_lt
  have hq0_eq :
      let t0 := smulh64 x multS64
      let t1 := if addSub > 0 then t0 + x else if addSub < 0 then t0 - x else t0
      asr64 t1 s = (x * (if dNeg then -(mp : Int) else (mp : Int))) / ((2 ^ (64 + s) : Nat) : Int) := by
    dsimp only
    rw [hadj.1]
    unfold asr64 W64
    exact int_ediv_pow_add _ 64 s
  let K : Nat := 2 ^ (64 + s)
  let ad : Nat := d.natAbs
  have hK_pos : (0 : Int) < (K : Int) := by exact_mod_cast Nat.pow_pos (by decide : 0 < 2)
  let y : Int := if dNeg then -x else x
  have hxm_eq : x * (if dNeg then -(mp : Int) else (mp : Int)) = y * (mp : Int) := by
    cases hdn : dNeg <;> simp [y, hdn, Int.mul_neg, Int.neg_mul]
  have hd_eq : d = if dNeg then -(ad : Int) else (ad : Int) := by
    by_cases h : d < 0
    · simp [dNeg, h, ad]; omega
    · simp [dNeg, h, ad]; omega
  have htdiv_eq : Int.tdiv x d = Int.tdiv y (ad : Int) := by
    by_cases h : d < 0
    · have hdn : dNeg = true := by simp [dNeg, h]
      have hy : y = -x := by simp [y, hdn]
      have hd' : d = -(ad : Int) := by simp [hd_eq, hdn]
      rw [hd', hy, Int.tdiv_neg, Int.neg_tdiv]
    · have hdn : dNeg = false := by simp [dNeg, h]
      have hy : y = x := by simp [y, hdn]
      have hd' : d = (ad : Int) := by simp [hd_eq, hdn]
      rw [hd', hy]
  have hy_bound : -(W63 : Int) ≤ y ∧ y ≤ ((if d < 0 then W63 else W63 - 1 : Nat) : Int) := by
    unfold isI64 I64_MIN I64_MAX at hx
    unfold W63
    by_cases h : d < 0
    · have hdn : dNeg = true := by simp [dNeg, h]
      simp only [y, hdn, h, ↓reduceIte]; omega
    · have hdn : dNeg = false := by simp [dNeg, h]
      simp only [y, hdn, h, Bool.false_eq_true, ↓reduceIte]; omega
  have hquot : evalSignedMagicQuot x multS64 s addSub = Int.tdiv y (ad : Int) := by
    unfold evalSignedMagicQuot
    dsimp only
    rw [hq0_eq, hxm_eq]
    by_cases hy0 : 0 ≤ y
    · -- Non-negative case: `0 ≤ y ≤ (if d < 0 then W63 else W63 - 1)`
      have hprod_nn : 0 ≤ y * (mp : Int) := Int.mul_nonneg hy0 (by omega)
      have hq0_nn : 0 ≤ (y * (mp : Int)) / (K : Int) := Int.ediv_nonneg hprod_nn (Int.le_of_lt hK_pos)
      have hsb : signBit64 ((y * (mp : Int)) / (K : Int)) = 0 := by
        unfold signBit64; simp only [show ¬ ((y * (mp : Int)) / (K : Int) < 0) by omega, ↓reduceIte]
      rw [hsb, Int.add_zero]
      let yn : Nat := y.toNat
      have hyn_eq : (yn : Int) = y := Int.toNat_of_nonneg hy0
      have hyn_le : yn ≤ (if d < 0 then W63 else W63 - 1) := by omega
      have hdiv_nat : (y * (mp : Int)) / (K : Int) = ((yn * mp / K : Nat) : Int) := by
        rw [← hyn_eq]; exact_mod_cast rfl
      have htdiv_nat : Int.tdiv y (ad : Int) = ((yn / ad : Nat) : Int) := by
        rw [← hyn_eq]
        exact_mod_cast Int.ofNat_tdiv yn ad
      rw [hdiv_nat, htdiv_nat]
      congr 1
      let q := yn / ad
      let r := yn % ad
      have hdm : yn = q * ad + r := by
        have := Nat.div_add_mod yn ad; rw [Nat.mul_comm] at this; exact this.symm
      have hr_lt : r < ad := Nat.mod_lt yn (by omega)
      have hprod : ad * (yn * mp) = q * (ad * K) + r * K + yn * e := by
        calc ad * (yn * mp) = yn * (mp * ad) := by rw [Nat.mul_comm ad (yn * mp), Nat.mul_assoc, Nat.mul_comm mp ad]
          _ = yn * (K + e) := by rw [hmf_eq]
          _ = yn * K + yn * e := Nat.mul_add yn K e
          _ = (q * ad + r) * K + yn * e := by rw [← hdm]
          _ = q * ad * K + r * K + yn * e := by rw [Nat.add_mul]
          _ = q * (ad * K) + r * K + yn * e := by rw [Nat.mul_assoc]
      have hyne : yn * e < K := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right e hyn_le) he_pos_bound
      have hlo : ad * (q * K) ≤ ad * (yn * mp) := by
        rw [hprod, Nat.mul_left_comm ad q K]; omega
      have hhi : ad * (yn * mp) < ad * ((q + 1) * K) := by
        rw [hprod, Nat.add_mul q 1 K, Nat.one_mul, Nat.mul_add, Nat.mul_left_comm ad q K]
        have hrK : r * K + K ≤ ad * K := by
          have : r + 1 ≤ ad := hr_lt
          calc r * K + K = (r + 1) * K := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ ad * K := Nat.mul_le_mul_right K this
        omega
      have hlo' : q * K ≤ yn * mp := Nat.le_of_mul_le_mul_left hlo (by omega)
      have hhi' : yn * mp < (q + 1) * K := Nat.lt_of_mul_lt_mul_left hhi
      have hge : q ≤ yn * mp / K := by
        have := Nat.div_le_div_right (c := K) hlo'
        rwa [Nat.mul_div_cancel q (by omega)] at this
      have hlt : yn * mp / K < q + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hhi'
      omega
    · -- Negative case: `-2^63 ≤ y < 0`, let `zn = (-y).toNat`, `1 ≤ zn ≤ 2^63`
      let zn : Nat := (-y).toNat
      have hzn_pos : 1 ≤ zn := by omega
      have hzn_le : zn ≤ W63 := by omega
      have hy_eq : y = -(zn : Int) := by omega
      let q := zn / ad
      let r := zn % ad
      have hdm : zn = q * ad + r := by
        have := Nat.div_add_mod zn ad; rw [Nat.mul_comm] at this; exact this.symm
      have hr_lt : r < ad := Nat.mod_lt zn (by omega)
      have hprod : ad * (zn * mp) = q * (ad * K) + r * K + zn * e := by
        calc ad * (zn * mp) = zn * (mp * ad) := by rw [Nat.mul_comm ad (zn * mp), Nat.mul_assoc, Nat.mul_comm mp ad]
          _ = zn * (K + e) := by rw [hmf_eq]
          _ = zn * K + zn * e := Nat.mul_add zn K e
          _ = (q * ad + r) * K + zn * e := by rw [← hdm]
          _ = q * ad * K + r * K + zn * e := by rw [Nat.add_mul]
          _ = q * (ad * K) + r * K + zn * e := by rw [Nat.mul_assoc]
      have hzne_pos : 1 ≤ zn * e := Nat.mul_pos hzn_pos he_pos
      have hzne_le : zn * e ≤ K := Nat.le_trans (Nat.mul_le_mul_right e hzn_le) he_neg_bound
      have hlo_strict : ad * (q * K) < ad * (zn * mp) := by
        rw [hprod, Nat.mul_left_comm ad q K]; omega
      have hhi_le : ad * (zn * mp) ≤ ad * ((q + 1) * K) := by
        rw [hprod, Nat.add_mul q 1 K, Nat.one_mul, Nat.mul_add, Nat.mul_left_comm ad q K]
        have hrK : r * K + K ≤ ad * K := by
          have : r + 1 ≤ ad := hr_lt
          calc r * K + K = (r + 1) * K := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ ad * K := Nat.mul_le_mul_right K this
        omega
      have hlo' : q * K < zn * mp := Nat.lt_of_mul_lt_mul_left hlo_strict
      have hhi' : zn * mp ≤ (q + 1) * K := Nat.le_of_mul_le_mul_left hhi_le (by omega)
      -- Negate: `(-(q + 1)) * K ≤ y * mp < (-q) * K`, so `⌊(y * mp) / K⌋ = -(q + 1) < 0`
      have hym_lo : (-(q : Int) - 1) * (K : Int) ≤ y * (mp : Int) := by
        rw [hy_eq, Int.neg_mul]
        have hhi_i : ((zn : Int) * (mp : Int)) ≤ ((q : Int) + 1) * (K : Int) := by
          have : ((zn * mp : Nat) : Int) ≤ (((q + 1) * K : Nat) : Int) := Int.ofNat_le.mpr hhi'
          simpa [Int.natCast_mul, Int.natCast_add] using this
        have hneg : (-(q : Int) - 1) * (K : Int) = -(((q : Int) + 1) * (K : Int)) := by
          rw [← Int.neg_mul]; congr 1; omega
        omega
      have hym_hi : y * (mp : Int) < (-(q : Int)) * (K : Int) := by
        rw [hy_eq, Int.neg_mul]
        have : (q * K : Int) < (zn * mp : Int) := by exact_mod_cast hlo'
        have hneg : (-(q : Int)) * (K : Int) = -((q : Int) * (K : Int)) := Int.neg_mul _ _
        omega
      have hq0_ge : -(q : Int) - 1 ≤ (y * (mp : Int)) / (K : Int) := by
        have := Int.ediv_le_ediv hK_pos hym_lo
        rwa [Int.mul_ediv_cancel _ (Int.ne_of_gt hK_pos)] at this
      have hq0_lt : (y * (mp : Int)) / (K : Int) < -(q : Int) := by
        rw [Int.ediv_lt_iff_lt_mul hK_pos]; exact hym_hi
      have hq0_val : (y * (mp : Int)) / (K : Int) = -(q : Int) - 1 := by omega
      rw [hq0_val]
      unfold signBit64
      have hq_nn : (0 : Int) ≤ (q : Int) := Int.natCast_nonneg q
      have hneg_q0 : -(q : Int) - 1 < 0 := by omega
      simp only [hneg_q0, ↓reduceIte]
      have htdiv_neg : Int.tdiv y (ad : Int) = -(q : Int) := by
        rw [hy_eq, Int.neg_tdiv, Int.ofNat_tdiv]
      rw [htdiv_neg, Int.sub_add_cancel]
  refine ⟨by rw [hquot, htdiv_eq], ?_⟩
  unfold evalSignedMagicRem msub64
  rw [hquot, ← htdiv_eq, Int.tmod_def, Int.mul_comm]

/-- Concrete Verified Full-Range Signed Magic-DivMod Instantiations across ALL `2^64` inputs
    covering all four `(d ≷ 0, add_sub ∈ {-1, 0, 1})` branches:
    `d = 3` (`add_sub = 0`), `d = 7` (`add_sub = 1`), `d = -7` (`add_sub = -1`), `d = 10` (`add_sub = 0`). -/
theorem signed_magic_divmod64_concrete_d3 :
    ∀ x : Int, isI64 x →
      evalSignedMagicQuot x 6148914691236517206 0 0 = Int.tdiv x 3 ∧
      evalSignedMagicRem x 3 6148914691236517206 0 0 = Int.tmod x 3 := by
  have h := signed_magic_divmod64_sound 3 6148914691236517206 0 2
    (by decide) (by unfold W63; decide) (by decide) (by unfold W64; decide)
    (by decide) (by decide) (by unfold W63; decide) (by unfold W63; decide)
  simpa [u64ToS64, W64, W63] using h

theorem signed_magic_divmod64_concrete_d7 :
    ∀ x : Int, isI64 x →
      evalSignedMagicQuot x (-7905747460161236406) 2 1 = Int.tdiv x 7 ∧
      evalSignedMagicRem x 7 (-7905747460161236406) 2 1 = Int.tmod x 7 := by
  have h := signed_magic_divmod64_sound 7 10540996613548315210 2 6
    (by decide) (by unfold W63; decide) (by decide) (by unfold W64; decide)
    (by decide) (by decide) (by unfold W63; decide) (by unfold W63; decide)
  simpa [u64ToS64, W64, W63] using h

theorem signed_magic_divmod64_concrete_neg_d7 :
    ∀ x : Int, isI64 x →
      evalSignedMagicQuot x 7905747460161236406 2 (-1) = Int.tdiv x (-7) ∧
      evalSignedMagicRem x (-7) 7905747460161236406 2 (-1) = Int.tmod x (-7) := by
  have h := signed_magic_divmod64_sound (-7) 10540996613548315210 2 6
    (by decide) (by unfold W63; decide) (by decide) (by unfold W64; decide)
    (by decide) (by decide) (by unfold W63; decide) (by unfold W63; decide)
  simpa [u64ToS64, W64, W63] using h

theorem signed_magic_divmod64_concrete_d10 :
    ∀ x : Int, isI64 x →
      evalSignedMagicQuot x 7378697629483820647 2 0 = Int.tdiv x 10 ∧
      evalSignedMagicRem x 10 7378697629483820647 2 0 = Int.tmod x 10 := by
  have h := signed_magic_divmod64_sound 10 7378697629483820647 2 6
    (by decide) (by unfold W63; decide) (by decide) (by unfold W64; decide)
    (by decide) (by decide) (by unfold W63; decide) (by unfold W63; decide)
  simpa [u64ToS64, W64, W63] using h

/-! ### Section 1.5: Parity-Guarded Signed Power-of-2 Division & Modulo (`Pow2GuardMode`) -/

/-- Architectural evaluation of `emit_signed_pow2` (lines 344–371 of `arm64_magic_divmod64.zed`). -/
def evalSignedPow2Quot (x : Int) (k : Nat) (dNeg : Bool) (g : Pow2GuardMode) : Int :=
  let raw := match g with
    | .generalBias =>
      let bias : Int := if x < 0 then ((2 ^ k : Nat) : Int) - 1 else 0
      asr64 (x + bias) k
    | .nonnegProven | .exactMultipleProven => asr64 x k
  if dNeg then -raw else raw

def evalSignedPow2Rem (x : Int) (k : Nat) (g : Pow2GuardMode) : Int :=
  match g with
  | .exactMultipleProven => 0
  | .nonnegProven => x % ((2 ^ k : Nat) : Int)
  | .generalBias =>
    let bias : Int := if x < 0 then ((2 ^ k : Nat) : Int) - 1 else 0
    x - asr64 (x + bias) k * ((2 ^ k : Nat) : Int)

theorem signed_pow2_generalBias_sound (x : Int) (k : Nat) (dNeg : Bool) (hk : 1 ≤ k ∧ k ≤ 62) :
    let d : Int := if dNeg then -((2 ^ k : Nat) : Int) else ((2 ^ k : Nat) : Int)
    evalSignedPow2Quot x k dNeg .generalBias = Int.tdiv x d ∧
    evalSignedPow2Rem x k .generalBias = Int.tmod x d := by
  intro d
  have h2k_pos : (0 : Int) < ((2 ^ k : Nat) : Int) := by exact_mod_cast Nat.pow_pos (by decide : 0 < 2)
  have hraw : asr64 (x + (if x < 0 then ((2 ^ k : Nat) : Int) - 1 else 0)) k =
              Int.tdiv x ((2 ^ k : Nat) : Int) := by
    unfold asr64
    by_cases hneg : x < 0
    · simp only [hneg, ↓reduceIte]
      let zn : Nat := (-x).toNat
      have hx_eq : x = -(zn : Int) := by omega
      rw [hx_eq, Int.neg_tdiv]
      have htn : Int.tdiv (zn : Int) ((2 ^ k : Nat) : Int) = ((zn / 2 ^ k : Nat) : Int) := by
        exact_mod_cast Int.ofNat_tdiv zn (2 ^ k)
      rw [htn]
      have hdm : zn = (zn / 2 ^ k) * 2 ^ k + zn % 2 ^ k := by
        have := Nat.div_add_mod zn (2 ^ k); rw [Nat.mul_comm] at this; exact this.symm
      have hr : zn % 2 ^ k < 2 ^ k := Nat.mod_lt zn (Nat.pow_pos (by decide))
      have hdm' : (zn : Int) = ((zn / 2 ^ k : Nat) : Int) * ((2 ^ k : Nat) : Int) + ((zn % 2 ^ k : Nat) : Int) := by
        exact_mod_cast hdm
      have hlo : (-(zn / 2 ^ k : Nat) : Int) * ((2 ^ k : Nat) : Int) ≤ -(zn : Int) + (((2 ^ k : Nat) : Int) - 1) := by
        rw [Int.neg_mul]; omega
      have hhi : -(zn : Int) + (((2 ^ k : Nat) : Int) - 1) < (-(zn / 2 ^ k : Nat) + 1 : Int) * ((2 ^ k : Nat) : Int) := by
        rw [Int.add_mul, Int.one_mul, Int.neg_mul]; omega
      have hge : -(zn / 2 ^ k : Nat) ≤ (-(zn : Int) + (((2 ^ k : Nat) : Int) - 1)) / ((2 ^ k : Nat) : Int) := by
        have := Int.ediv_le_ediv h2k_pos hlo
        rwa [Int.mul_ediv_cancel _ (Int.ne_of_gt h2k_pos)] at this
      have hlt : (-(zn : Int) + (((2 ^ k : Nat) : Int) - 1)) / ((2 ^ k : Nat) : Int) < -(zn / 2 ^ k : Nat) + 1 := by
        rw [Int.ediv_lt_iff_lt_mul h2k_pos]; exact hhi
      omega
    · simp only [hneg, ↓reduceIte, Int.add_zero]
      let xn : Nat := x.toNat
      have hx_eq : (xn : Int) = x := Int.toNat_of_nonneg (by omega)
      rw [← hx_eq]
      have h1 : (xn : Int) / ((2 ^ k : Nat) : Int) = ((xn / 2 ^ k : Nat) : Int) := by exact_mod_cast rfl
      have h2 : Int.tdiv (xn : Int) ((2 ^ k : Nat) : Int) = ((xn / 2 ^ k : Nat) : Int) := by
        exact_mod_cast Int.ofNat_tdiv xn (2 ^ k)
      rw [h1, h2]
  have _ := hk
  unfold evalSignedPow2Quot evalSignedPow2Rem
  dsimp only
  rw [hraw]
  cases dNeg
  · constructor
    · simp [d]
    · simp only [d, Bool.false_eq_true, ↓reduceIte]
      rw [Int.tmod_def, Int.mul_comm]
  · constructor
    · simp only [d, ↓reduceIte]; rw [Int.tdiv_neg]
    · simp only [d, ↓reduceIte]; rw [Int.tmod_neg, Int.tmod_def, Int.mul_comm]

theorem signed_pow2_nonneg_sound (x : Int) (k : Nat) (dNeg : Bool) (hx : 0 ≤ x) :
    let d : Int := if dNeg then -((2 ^ k : Nat) : Int) else ((2 ^ k : Nat) : Int)
    evalSignedPow2Quot x k dNeg .nonnegProven = Int.tdiv x d ∧
    evalSignedPow2Rem x k .nonnegProven = Int.tmod x d := by
  intro d
  let xn : Nat := x.toNat
  have hx_eq : (xn : Int) = x := Int.toNat_of_nonneg hx
  have hasr : asr64 x k = Int.tdiv x ((2 ^ k : Nat) : Int) := by
    unfold asr64; rw [← hx_eq]
    have h1 : (xn : Int) / ((2 ^ k : Nat) : Int) = ((xn / 2 ^ k : Nat) : Int) := by exact_mod_cast rfl
    have h2 : Int.tdiv (xn : Int) ((2 ^ k : Nat) : Int) = ((xn / 2 ^ k : Nat) : Int) := by
      exact_mod_cast Int.ofNat_tdiv xn (2 ^ k)
    rw [h1, h2]
  have hrem : x % ((2 ^ k : Nat) : Int) = Int.tmod x ((2 ^ k : Nat) : Int) := by
    rw [← hx_eq]
    have h1 : (xn : Int) % ((2 ^ k : Nat) : Int) = ((xn % 2 ^ k : Nat) : Int) := by exact_mod_cast rfl
    have h2 : Int.tmod (xn : Int) ((2 ^ k : Nat) : Int) = ((xn % 2 ^ k : Nat) : Int) := by
      exact_mod_cast Int.ofNat_tmod xn (2 ^ k)
    rw [h1, h2]
  unfold evalSignedPow2Quot evalSignedPow2Rem
  dsimp only
  rw [hasr, hrem]
  cases dNeg
  · exact ⟨rfl, rfl⟩
  · exact ⟨by simp [d, Int.tdiv_neg], by simp [d, Int.tmod_neg]⟩

theorem signed_pow2_exactMultiple_sound (x : Int) (k : Nat) (dNeg : Bool)
    (hdiv : x % ((2 ^ k : Nat) : Int) = 0) :
    let d : Int := if dNeg then -((2 ^ k : Nat) : Int) else ((2 ^ k : Nat) : Int)
    evalSignedPow2Quot x k dNeg .exactMultipleProven = Int.tdiv x d ∧
    evalSignedPow2Rem x k .exactMultipleProven = Int.tmod x d := by
  intro d
  have h2k_pos : (0 : Int) < ((2 ^ k : Nat) : Int) := by exact_mod_cast Nat.pow_pos (by decide : 0 < 2)
  have hx_mul : x = ((2 ^ k : Nat) : Int) * (x / ((2 ^ k : Nat) : Int)) := by
    have := Int.mul_ediv_add_emod x ((2 ^ k : Nat) : Int); omega
  have hasr : asr64 x k = Int.tdiv x ((2 ^ k : Nat) : Int) := by
    unfold asr64
    have h1 : x.tdiv ((2 ^ k : Nat) : Int) = (((2 ^ k : Nat) : Int) * (x / ((2 ^ k : Nat) : Int))).tdiv ((2 ^ k : Nat) : Int) := by
      rw [← hx_mul]
    rw [h1, Int.mul_comm, Int.mul_tdiv_cancel _ (Int.ne_of_gt h2k_pos)]
  have hrem : Int.tmod x ((2 ^ k : Nat) : Int) = 0 := by
    rw [Int.tmod_def, ← hasr]
    unfold asr64
    omega
  unfold evalSignedPow2Quot evalSignedPow2Rem
  dsimp only
  rw [hasr]
  cases dNeg
  · exact ⟨rfl, hrem.symm⟩
  · refine ⟨by simp [d, Int.tdiv_neg], ?_⟩
    simp only [d, ↓reduceIte]
    rw [Int.tmod_neg, hrem]

/-! ### Section 1.6: Exact 32-Bit AArch64 Magic-DivMod Encodings & Round-Trip Bijectivity -/

def bf (v shift width : Nat) : Nat := (v % (2 ^ width)) * (2 ^ shift)
def ub (w shift width : Nat) : Nat := (w / (2 ^ shift)) % (2 ^ width)
def r5 (w shift : Nat) : Nat := ub w shift 5

inductive MagicOp where
  | smulh | umulh | asrImm | lsrImm | msub | movW32
  deriving DecidableEq, Repr

structure MagicInst where
  op : MagicOp
  rd : Nat
  rn : Nat
  rm : Nat
  ra : Nat
  shift : Nat
  deriving DecidableEq, Repr

def encSmulhX (rd rn rm : Nat) : Except MagicDivErr Nat :=
  if rd > 30 || rn > 30 || rm > 30 then .error .invalidReg
  else .ok (0x9B407C00 + bf rm 16 5 + bf rn 5 5 + bf rd 0 5)

def encUmulhX (rd rn rm : Nat) : Except MagicDivErr Nat :=
  if rd > 30 || rn > 30 || rm > 30 then .error .invalidReg
  else .ok (0x9BC07C00 + bf rm 16 5 + bf rn 5 5 + bf rd 0 5)

def encAsrImmX (rd rn shift : Nat) : Except MagicDivErr Nat :=
  if rd > 30 || rn > 30 then .error .invalidReg
  else if shift > 63 then .error .unsupportedDivisor
  else .ok (0x9340FC00 + bf shift 16 6 + bf rn 5 5 + bf rd 0 5)

def encLsrImmX (rd rn shift : Nat) : Except MagicDivErr Nat :=
  if rd > 30 || rn > 30 then .error .invalidReg
  else if shift > 63 then .error .unsupportedDivisor
  else .ok (0xD340FC00 + bf shift 16 6 + bf rn 5 5 + bf rd 0 5)

def encMsub64X (rd rn rm ra : Nat) : Except MagicDivErr Nat :=
  if rd > 30 || rn > 30 || rm > 30 || ra > 30 then .error .invalidReg
  else .ok (0x9B008000 + bf rm 16 5 + bf ra 10 5 + bf rn 5 5 + bf rd 0 5)

def encMovW32Zext (rd rm : Nat) : Except MagicDivErr Nat :=
  if rd > 30 || rm > 30 then .error .invalidReg
  else .ok (0x2A0003E0 + bf rm 16 5 + bf rd 0 5)

def decMagicWord (w : Nat) : Option MagicInst :=
  if w > 0xFFFFFFFF then none
  else if ub w 21 11 == 0x4DA && ub w 15 1 == 0 && r5 w 10 == 31 then
    some ⟨.smulh, r5 w 0, r5 w 5, r5 w 16, 0, 0⟩
  else if ub w 21 11 == 0x4DE && ub w 15 1 == 0 && r5 w 10 == 31 then
    some ⟨.umulh, r5 w 0, r5 w 5, r5 w 16, 0, 0⟩
  else if ub w 22 10 == 0x24D && ub w 10 6 == 63 then
    some ⟨.asrImm, r5 w 0, r5 w 5, 0, 0, ub w 16 6⟩
  else if ub w 22 10 == 0x34D && ub w 10 6 == 63 then
    some ⟨.lsrImm, r5 w 0, r5 w 5, 0, 0, ub w 16 6⟩
  else if ub w 21 11 == 0x4D8 && ub w 15 1 == 1 then
    some ⟨.msub, r5 w 0, r5 w 5, r5 w 16, r5 w 10, 0⟩
  else if ub w 21 11 == 0x150 && ub w 10 6 == 0 && r5 w 5 == 31 then
    some ⟨.movW32, r5 w 0, 31, r5 w 16, 0, 0⟩
  else none

theorem enc_dec_smulh_roundtrip (rd rn rm : Nat) (h1 : rd ≤ 30) (h2 : rn ≤ 30) (h3 : rm ≤ 30) :
    ∃ w, encSmulhX rd rn rm = .ok w ∧ decMagicWord w = some ⟨.smulh, rd, rn, rm, 0, 0⟩ := by
  let w := 0x9B407C00 + bf rm 16 5 + bf rn 5 5 + bf rd 0 5
  refine ⟨w, ?_, ?_⟩
  · unfold encSmulhX; simp [Nat.not_lt.mpr h1, Nat.not_lt.mpr h2, Nat.not_lt.mpr h3, w]
  · have hw_le : ¬ (w > 0xFFFFFFFF) := by unfold w bf; omega
    have hhi : ub w 21 11 = 0x4DA := by unfold w bf ub; omega
    have hb15 : ub w 15 1 = 0 := by unfold w bf ub; omega
    have hr10 : r5 w 10 = 31 := by unfold r5 ub w bf; omega
    have hrd : r5 w 0 = rd := by unfold r5 ub w bf; omega
    have hrn : r5 w 5 = rn := by unfold r5 ub w bf; omega
    have hrm : r5 w 16 = rm := by unfold r5 ub w bf; omega
    unfold decMagicWord
    simp only [hw_le, hhi, hb15, hr10, hrd, hrn, hrm, ↓reduceIte, beq_self_eq_true, Bool.and_self]

theorem enc_dec_umulh_roundtrip (rd rn rm : Nat) (h1 : rd ≤ 30) (h2 : rn ≤ 30) (h3 : rm ≤ 30) :
    ∃ w, encUmulhX rd rn rm = .ok w ∧ decMagicWord w = some ⟨.umulh, rd, rn, rm, 0, 0⟩ := by
  let w := 0x9BC07C00 + bf rm 16 5 + bf rn 5 5 + bf rd 0 5
  refine ⟨w, ?_, ?_⟩
  · unfold encUmulhX; simp [Nat.not_lt.mpr h1, Nat.not_lt.mpr h2, Nat.not_lt.mpr h3, w]
  · have hw_le : ¬ (w > 0xFFFFFFFF) := by unfold w bf; omega
    have hhi : ub w 21 11 = 0x4DE := by unfold w bf ub; omega
    have hb15 : ub w 15 1 = 0 := by unfold w bf ub; omega
    have hr10 : r5 w 10 = 31 := by unfold r5 ub w bf; omega
    have hrd : r5 w 0 = rd := by unfold r5 ub w bf; omega
    have hrn : r5 w 5 = rn := by unfold r5 ub w bf; omega
    have hrm : r5 w 16 = rm := by unfold r5 ub w bf; omega
    unfold decMagicWord
    simp [hw_le, hhi, hb15, hr10, hrd, hrn, hrm]

theorem enc_dec_msub_roundtrip (rd rn rm ra : Nat)
    (h1 : rd ≤ 30) (h2 : rn ≤ 30) (h3 : rm ≤ 30) (h4 : ra ≤ 30) :
    ∃ w, encMsub64X rd rn rm ra = .ok w ∧ decMagicWord w = some ⟨.msub, rd, rn, rm, ra, 0⟩ := by
  let w := 0x9B008000 + bf rm 16 5 + bf ra 10 5 + bf rn 5 5 + bf rd 0 5
  refine ⟨w, ?_, ?_⟩
  · unfold encMsub64X
    simp [Nat.not_lt.mpr h1, Nat.not_lt.mpr h2, Nat.not_lt.mpr h3, Nat.not_lt.mpr h4, w]
  · have hw_le : ¬ (w > 0xFFFFFFFF) := by unfold w bf; omega
    have hhi : ub w 21 11 = 0x4D8 := by unfold w bf ub; omega
    have hhi22 : ub w 22 10 = 0x26C := by unfold w bf ub; omega
    have hb15 : ub w 15 1 = 1 := by unfold w bf ub; omega
    have hrd : r5 w 0 = rd := by unfold r5 ub w bf; omega
    have hrn : r5 w 5 = rn := by unfold r5 ub w bf; omega
    have hra : r5 w 10 = ra := by unfold r5 ub w bf; omega
    have hrm : r5 w 16 = rm := by unfold r5 ub w bf; omega
    unfold decMagicWord
    simp [hw_le, hhi, hhi22, hb15, hrd, hrn, hra, hrm]

theorem enc_magic_concrete_words :
    encSmulhX 0 1 2 = .ok 0x9B427C20 ∧
    encUmulhX 0 1 2 = .ok 0x9BC27C20 ∧
    encAsrImmX 0 1 63 = .ok 0x937FFC20 ∧
    encLsrImmX 0 1 63 = .ok 0xD37FFC20 ∧
    encMsub64X 0 1 2 3 = .ok 0x9B028C20 ∧
    encMovW32Zext 0 1 = .ok 0x2A0103E0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end MagicDivMod64

/-! ============================================================================
    PART II: ARM64 NON-CONTRACTING 128-BIT NEON `f64x2` VECTORIZATION
    Models `zed/backend/arm64_full/arm64_neon_f64_loop_vec.zed`,
           `zed/backend/arm64_full/arm64_neon_f64_loop_vec_aux.zed`, and
           `zed/backend/arm64_full/arm64_neon_f64x2.zed`
    ============================================================================ -/

section NeonF64Vec

inductive V2dOp where
  | ldrQ | strQ | fadd2d | fsub2d | fmul2d | fmla2d | faddpD | dup2dD0 | dupDLane1 | eor16b
  deriving DecidableEq, Repr

inductive NeonV2dErr where
  | invalidReg
  | unalignedOffset
  | strictFpContractForbidden
  | cryptosafeSkipped
  | unsupportedFeature
  | aliasingStoreFallback
  | noVectorizableLoop
  deriving DecidableEq, Repr

inductive NeonF64VecKind where
  | dotF64 | sumF64 | axpyF64 | mapAddF64 | mapMulF64 | scaleF64
  deriving DecidableEq, Repr

structure NeonV2dInst where
  op : V2dOp
  vd : Nat
  vn : Nat
  vm : Nat
  uimm : Nat
  deriving DecidableEq, Repr

/-! ### Section 2.1: Exact 32-Bit AArch64 NEON `f64x2` Encoders, Decoder & `-ffp-contract=off` Gate -/

def encV2dLdrQ (vt xn uimm : Nat) : Except NeonV2dErr Nat :=
  if vt > 31 || xn > 31 then .error .invalidReg
  else if uimm > 65520 || uimm % 16 != 0 then .error .unalignedOffset
  else .ok (bf 0x0F7 22 10 + bf (uimm / 16) 10 12 + bf xn 5 5 + bf vt 0 5)

def encV2dStrQ (vt xn uimm : Nat) : Except NeonV2dErr Nat :=
  if vt > 31 || xn > 31 then .error .invalidReg
  else if uimm > 65520 || uimm % 16 != 0 then .error .unalignedOffset
  else .ok (bf 0x0F6 22 10 + bf (uimm / 16) 10 12 + bf xn 5 5 + bf vt 0 5)

def encV2dFadd (vd vn vm : Nat) : Except NeonV2dErr Nat :=
  if vd > 31 || vn > 31 || vm > 31 then .error .invalidReg
  else .ok (bf 0x273 21 11 + bf vm 16 5 + bf 0x35 10 6 + bf vn 5 5 + bf vd 0 5)

def encV2dFsub (vd vn vm : Nat) : Except NeonV2dErr Nat :=
  if vd > 31 || vn > 31 || vm > 31 then .error .invalidReg
  else .ok (bf 0x277 21 11 + bf vm 16 5 + bf 0x35 10 6 + bf vn 5 5 + bf vd 0 5)

def encV2dFmul (vd vn vm : Nat) : Except NeonV2dErr Nat :=
  if vd > 31 || vn > 31 || vm > 31 then .error .invalidReg
  else .ok (bf 0x373 21 11 + bf vm 16 5 + bf 0x37 10 6 + bf vn 5 5 + bf vd 0 5)

/-- `@approx`-gated `FMLA Vd.2D, Vn.2D, Vm.2D` (`arm64_neon_f64x2.zed` lines 118–120). -/
def encV2dFmla (vd vn vm : Nat) (allowApprox : Bool) : Except NeonV2dErr Nat :=
  if !allowApprox then .error .strictFpContractForbidden
  else if vd > 31 || vn > 31 || vm > 31 then .error .invalidReg
  else .ok (bf 0x273 21 11 + bf vm 16 5 + bf 0x33 10 6 + bf vn 5 5 + bf vd 0 5)

/-- `@approx`-gated `FADDP Dd, Vn.2D` (`arm64_neon_f64x2.zed` lines 123–125). -/
def encV2dFaddpD (dd vn : Nat) (allowApprox : Bool) : Except NeonV2dErr Nat :=
  if !allowApprox then .error .strictFpContractForbidden
  else if dd > 31 || vn > 31 then .error .invalidReg
  else .ok (bf 0x7E70 16 16 + bf 0x36 10 6 + bf vn 5 5 + bf dd 0 5)

def encV2dDupD0 (vd vn : Nat) : Except NeonV2dErr Nat :=
  if vd > 31 || vn > 31 then .error .invalidReg
  else .ok (bf 0x4E08 16 16 + bf 0x01 10 6 + bf vn 5 5 + bf vd 0 5)

def encV2dDupLane1 (dd vn : Nat) : Except NeonV2dErr Nat :=
  if dd > 31 || vn > 31 then .error .invalidReg
  else .ok (bf 0x5E18 16 16 + bf 0x01 10 6 + bf vn 5 5 + bf dd 0 5)

def encV2dEor16b (vd vn vm : Nat) : Except NeonV2dErr Nat :=
  if vd > 31 || vn > 31 || vm > 31 then .error .invalidReg
  else .ok (bf 0x371 21 11 + bf vm 16 5 + bf 0x07 10 6 + bf vn 5 5 + bf vd 0 5)

def decV2dWord (w : Nat) : Option NeonV2dInst :=
  if w > 0xFFFFFFFF then none
  else
    let vd := r5 w 0
    let vn := r5 w 5
    let vm := r5 w 16
    let top10 := ub w 22 10
    let hi11 := ub w 21 11
    let lo6 := ub w 10 6
    let hi22 := ub w 10 22
    if top10 == 0x0F7 then some ⟨.ldrQ, vd, vn, 0, ub w 10 12 * 16⟩
    else if top10 == 0x0F6 then some ⟨.strQ, vd, vn, 0, ub w 10 12 * 16⟩
    else if hi11 == 0x273 && lo6 == 0x35 then some ⟨.fadd2d, vd, vn, vm, 0⟩
    else if hi11 == 0x277 && lo6 == 0x35 then some ⟨.fsub2d, vd, vn, vm, 0⟩
    else if hi11 == 0x373 && lo6 == 0x37 then some ⟨.fmul2d, vd, vn, vm, 0⟩
    else if hi11 == 0x273 && lo6 == 0x33 then some ⟨.fmla2d, vd, vn, vm, 0⟩
    else if hi11 == 0x371 && lo6 == 0x07 then some ⟨.eor16b, vd, vn, vm, 0⟩
    else if hi22 == 0x1F9C36 then some ⟨.faddpD, vd, vn, 0, 0⟩
    else if hi22 == 0x138201 then some ⟨.dup2dD0, vd, vn, 0, 0⟩
    else if hi22 == 0x178601 then some ⟨.dupDLane1, vd, vn, 0, 0⟩
    else none

theorem enc_v2d_concrete_words :
    encV2dLdrQ 0 1 0 = .ok 0x3DC00020 ∧
    encV2dLdrQ 2 3 16 = .ok 0x3DC00462 ∧
    encV2dFmul 0 1 2 = .ok 0x6E62DC20 ∧
    encV2dFadd 0 1 2 = .ok 0x4E62D420 ∧
    encV2dFmla 0 1 2 true = .ok 0x4E62CC20 ∧
    encV2dFmla 0 1 2 false = .error .strictFpContractForbidden ∧
    encV2dFaddpD 0 0 false = .error .strictFpContractForbidden :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem enc_dec_v2d_fmul_roundtrip (vd vn vm : Nat) (h1 : vd ≤ 31) (h2 : vn ≤ 31) (h3 : vm ≤ 31) :
    ∃ w, encV2dFmul vd vn vm = .ok w ∧ decV2dWord w = some ⟨.fmul2d, vd, vn, vm, 0⟩ := by
  let w := bf 0x373 21 11 + bf vm 16 5 + bf 0x37 10 6 + bf vn 5 5 + bf vd 0 5
  refine ⟨w, ?_, ?_⟩
  · unfold encV2dFmul; simp [Nat.not_lt.mpr h1, Nat.not_lt.mpr h2, Nat.not_lt.mpr h3, w]
  · have hw_le : ¬ (w > 0xFFFFFFFF) := by unfold w bf; omega
    have ht10 : ub w 22 10 = 0x1B9 := by unfold w bf ub; omega
    have hhi11 : ub w 21 11 = 0x373 := by unfold w bf ub; omega
    have hlo6 : ub w 10 6 = 0x37 := by unfold w bf ub; omega
    have hvd : r5 w 0 = vd := by unfold r5 ub w bf; omega
    have hvn : r5 w 5 = vn := by unfold r5 ub w bf; omega
    have hvm : r5 w 16 = vm := by unfold r5 ub w bf; omega
    unfold decV2dWord
    simp [hw_le, ht10, hhi11, hlo6, hvd, hvn, hvm]

theorem enc_dec_v2d_fadd_roundtrip (vd vn vm : Nat) (h1 : vd ≤ 31) (h2 : vn ≤ 31) (h3 : vm ≤ 31) :
    ∃ w, encV2dFadd vd vn vm = .ok w ∧ decV2dWord w = some ⟨.fadd2d, vd, vn, vm, 0⟩ := by
  let w := bf 0x273 21 11 + bf vm 16 5 + bf 0x35 10 6 + bf vn 5 5 + bf vd 0 5
  refine ⟨w, ?_, ?_⟩
  · unfold encV2dFadd; simp [Nat.not_lt.mpr h1, Nat.not_lt.mpr h2, Nat.not_lt.mpr h3, w]
  · have hw_le : ¬ (w > 0xFFFFFFFF) := by unfold w bf; omega
    have ht10 : ub w 22 10 = 0x139 := by unfold w bf ub; omega
    have hhi11 : ub w 21 11 = 0x273 := by unfold w bf ub; omega
    have hlo6 : ub w 10 6 = 0x35 := by unfold w bf ub; omega
    have hvd : r5 w 0 = vd := by unfold r5 ub w bf; omega
    have hvn : r5 w 5 = vn := by unfold r5 ub w bf; omega
    have hvm : r5 w 16 = vm := by unfold r5 ub w bf; omega
    unfold decV2dWord
    simp [hw_le, ht10, hhi11, hlo6, hvd, hvn, hvm]

/-! ### Section 2.2: Emitted NEON Kernel Opcode Streams & Zero-FMA Guarantee -/

inductive EmittedNeonOp where
  | v2d (op : V2dOp)
  | scalarFaddD
  | scalarFmulD
  | scalarFmaddD
  | scalarLdrD
  | scalarStrD
  deriving DecidableEq, Repr

/-- Returns `true` iff an emitted opcode is a contracting FMA or non-associative horizontal
    reduction (`FMLA.2D`, `FMADD D`, or `FADDP D`). -/
def isContractingOrReassocOp : EmittedNeonOp → Bool
  | .v2d .fmla2d => true
  | .v2d .faddpD => true
  | .scalarFmaddD => true
  | _ => false

/-- Exact emitted floating-point opcode stream for each kernel in
    `arm64_neon_f64_loop_vec_aux.zed` (lines 102–145). -/
def emitNeonKernelFpOps (kind : NeonF64VecKind) (allowApprox : Bool) : List EmittedNeonOp :=
  match kind with
  | .dotF64 =>
    if allowApprox then
      [.v2d .eor16b, .v2d .ldrQ, .v2d .ldrQ, .v2d .fmla2d, .v2d .faddpD,
       .scalarLdrD, .scalarLdrD, .scalarFmaddD]
    else
      [.v2d .eor16b, .v2d .ldrQ, .v2d .ldrQ, .v2d .fmul2d, .scalarFaddD,
       .v2d .dupDLane1, .scalarFaddD, .scalarLdrD, .scalarLdrD, .scalarFmulD, .scalarFaddD]
  | .sumF64 =>
    if allowApprox then
      [.v2d .eor16b, .v2d .ldrQ, .v2d .fadd2d, .v2d .faddpD, .scalarLdrD, .scalarFaddD]
    else
      [.v2d .eor16b, .v2d .ldrQ, .scalarFaddD, .v2d .dupDLane1, .scalarFaddD,
       .scalarLdrD, .scalarFaddD]
  | .axpyF64 =>
    if allowApprox then
      [.v2d .dup2dD0, .v2d .ldrQ, .v2d .ldrQ, .v2d .fmla2d, .v2d .strQ,
       .scalarLdrD, .scalarLdrD, .scalarFmaddD, .scalarStrD]
    else
      [.v2d .dup2dD0, .v2d .ldrQ, .v2d .ldrQ, .v2d .fmul2d, .v2d .fadd2d, .v2d .strQ,
       .scalarLdrD, .scalarLdrD, .scalarFmulD, .scalarFaddD, .scalarStrD]
  | .scaleF64 =>
    [.v2d .dup2dD0, .v2d .ldrQ, .v2d .fmul2d, .v2d .strQ,
     .scalarLdrD, .scalarFmulD, .scalarStrD]
  | .mapAddF64 =>
    [.v2d .ldrQ, .v2d .ldrQ, .v2d .fadd2d, .v2d .strQ,
     .scalarLdrD, .scalarLdrD, .scalarFaddD, .scalarStrD]
  | .mapMulF64 =>
    [.v2d .ldrQ, .v2d .ldrQ, .v2d .fmul2d, .v2d .strQ,
     .scalarLdrD, .scalarLdrD, .scalarFmulD, .scalarStrD]

def streamHasContractingOp (ops : List EmittedNeonOp) : Bool :=
  ops.any isContractingOrReassocOp

def verifyNonContracting (ops : List EmittedNeonOp) (allowApprox : Bool) : Bool :=
  allowApprox || !streamHasContractingOp ops

/-- Exact feature/cryptosafe/secret-taint gate from `arm64_emit_neon_f64_loop` &
    `analyze_arm64_neon_f64_loop` (`arm64_neon_f64_loop_vec.zed` lines 218–297). -/
def emitNeonF64Checked (kind : NeonF64VecKind) (allowApprox : Bool)
    (hasNeonFeats cryptosafe secretTaint : Bool) : Except NeonV2dErr (List EmittedNeonOp) :=
  if cryptosafe || secretTaint then .error .cryptosafeSkipped
  else if !hasNeonFeats then .error .unsupportedFeature
  else
    let ops := emitNeonKernelFpOps kind allowApprox
    if !verifyNonContracting ops allowApprox then .error .strictFpContractForbidden
    else .ok ops

/-- Core Non-Contraction Theorem: Without `@approx` (`allowApprox = false`), NO emitted NEON
    `f64` kernel EVER contains `FMLA.2D`, scalar `FMADD D`, or horizontal `FADDP D`. -/
theorem neon_f64_never_emits_fma_without_approx (kind : NeonF64VecKind) :
    streamHasContractingOp (emitNeonKernelFpOps kind false) = false ∧
    verifyNonContracting (emitNeonKernelFpOps kind false) false = true ∧
    ∀ op ∈ emitNeonKernelFpOps kind false,
      op ≠ .v2d .fmla2d ∧ op ≠ .scalarFmaddD ∧ op ≠ .v2d .faddpD := by
  cases kind <;> decide

/-- `axpyF64` under strict `-ffp-contract=off` emits separate `FMUL.2D` + `FADD.2D`
    (never `FMLA.2D`). -/
theorem neon_f64_axpy_uses_separate_fmul_fadd :
    EmittedNeonOp.v2d .fmul2d ∈ emitNeonKernelFpOps .axpyF64 false ∧
    EmittedNeonOp.v2d .fadd2d ∈ emitNeonKernelFpOps .axpyF64 false ∧
    EmittedNeonOp.v2d .fmla2d ∉ emitNeonKernelFpOps .axpyF64 false ∧
    EmittedNeonOp.scalarFmaddD ∉ emitNeonKernelFpOps .axpyF64 false := by
  decide

/-! ### Section 2.3: Strict Non-Contracting IEEE-754 Semantics & `n % 2` Tail Parity -/

/-- Abstract IEEE-754 binary64 arithmetic algebra.
    Crucially assumes NO associativity, NO commutativity, NO distributivity, and NO
    `fma a b c = fadd (fmul a b) c` contraction law. Any equivalence proved over `IeeeF64Alg`
    holds bit-for-bit identically for IEEE-754 binary64 (including NaNs, `-0.0`, subnormals,
    infinities, and double-rounding boundaries). -/
structure IeeeF64Alg (F : Type) where
  zero : F
  fadd : F → F → F
  fsub : F → F → F
  fmul : F → F → F
  fma  : F → F → F → F

/-- Scalar left-to-right reference dot product `acc + x[i] * y[i]` with separate `fmul` + `fadd`. -/
def scalarDot {F : Type} (A : IeeeF64Alg F) (x y : Nat → F) (acc : F) : Nat → Nat → F
  | _, 0 => acc
  | i, n + 1 => scalarDot A x y (A.fadd acc (A.fmul (x i) (y i))) (i + 1) n

/-- Non-contracting 2-wide NEON `dotF64` loop (`FMUL.2D` + lane-0 `FADD D` + `DUP lane1` +
    lane-1 `FADD D`) + exact `n % 2` scalar tail (`arm64_neon_f64_loop_vec_aux.zed` line 108). -/
def neonDotStrict {F : Type} (A : IeeeF64Alg F) (x y : Nat → F) (acc : F) : Nat → Nat → F
  | _, 0 => acc
  | i, 1 => A.fadd acc (A.fmul (x i) (y i))
  | i, n + 2 =>
    let p0 := A.fmul (x i) (y i)
    let p1 := A.fmul (x (i + 1)) (y (i + 1))
    let acc1 := A.fadd acc p0
    let acc2 := A.fadd acc1 p1
    neonDotStrict A x y acc2 (i + 2) n

/-- Exact bit-for-bit IEEE-754 left-to-right reduction parity for `dotF64` across EVERY `n : Nat`. -/
theorem neon_f64_dot_strict_ieee_parity {F : Type} (A : IeeeF64Alg F)
    (x y : Nat → F) (acc : F) (i n : Nat) :
    neonDotStrict A x y acc i n = scalarDot A x y acc i n := by
  induction n using Nat.strongRecOn generalizing i acc with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      unfold neonDotStrict scalarDot
      dsimp only
      unfold scalarDot
      exact ih m (by omega) _ (i + 2)

/-- Scalar left-to-right reference sum `acc + x[i]`. -/
def scalarSum {F : Type} (A : IeeeF64Alg F) (x : Nat → F) (acc : F) : Nat → Nat → F
  | _, 0 => acc
  | i, n + 1 => scalarSum A x (A.fadd acc (x i)) (i + 1) n

/-- Non-contracting 2-wide NEON `sumF64` loop (`LDR Q` + lane-0 `FADD D` + `DUP lane1` +
    lane-1 `FADD D`) + exact `n % 2` scalar tail (`arm64_neon_f64_loop_vec_aux.zed` line 109). -/
def neonSumStrict {F : Type} (A : IeeeF64Alg F) (x : Nat → F) (acc : F) : Nat → Nat → F
  | _, 0 => acc
  | i, 1 => A.fadd acc (x i)
  | i, n + 2 =>
    let acc1 := A.fadd acc (x i)
    let acc2 := A.fadd acc1 (x (i + 1))
    neonSumStrict A x acc2 (i + 2) n

theorem neon_f64_sum_strict_ieee_parity {F : Type} (A : IeeeF64Alg F)
    (x : Nat → F) (acc : F) (i n : Nat) :
    neonSumStrict A x acc i n = scalarSum A x acc i n := by
  induction n using Nat.strongRecOn generalizing i acc with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      unfold neonSumStrict scalarSum
      dsimp only
      unfold scalarSum
      exact ih m (by omega) _ (i + 2)

/-- Memory update at element index `idx`. -/
def upd {F : Type} (m : Nat → F) (idx : Nat) (v : F) : Nat → F :=
  fun k => if k = idx then v else m k

/-- Scalar reference `axpyF64`: `mem[dst + k] = fadd mem[dst + k] (fmul alpha mem[src + k])`. -/
def scalarAxpy {F : Type} (A : IeeeF64Alg F) (alpha : F) (mem : Nat → F)
    (dst src : Nat) : Nat → Nat → F
  | 0 => mem
  | n + 1 =>
    let v := A.fadd (mem dst) (A.fmul alpha (mem src))
    scalarAxpy A alpha (upd mem dst v) (dst + 1) (src + 1) n

/-- Non-contracting 2-wide NEON `axpyF64` (`LDR Q` + `FMUL.2D` + `FADD.2D` + `STR Q`) +
    exact `n % 2` scalar tail (`arm64_neon_f64_loop_vec_aux.zed` lines 125–128). -/
def neonAxpyStrict {F : Type} (A : IeeeF64Alg F) (alpha : F) (mem : Nat → F)
    (dst src : Nat) : Nat → Nat → F
  | 0 => mem
  | 1 => upd mem dst (A.fadd (mem dst) (A.fmul alpha (mem src)))
  | n + 2 =>
    let x0 := mem src
    let x1 := mem (src + 1)
    let y0 := mem dst
    let y1 := mem (dst + 1)
    let r0 := A.fadd y0 (A.fmul alpha x0)
    let r1 := A.fadd y1 (A.fmul alpha x1)
    neonAxpyStrict A alpha (upd (upd mem dst r0) (dst + 1) r1) (dst + 2) (src + 2) n

/-- Runtime alias guard condition from `assemble_neon_loop` (`arm64_neon_f64_loop_vec_aux.zed`
    lines 80–84): `(dst_bytes - src_bytes - 1) <u 15`, i.e., for `f64` element indices
    `dst_bytes = 8 * dst`, `src_bytes = 8 * src`, vectorization runs iff `src + 1 ≠ dst`
    (no 1-element forward loop-carried RAW dependence `dst = src + 1`!). -/
def aliasGuardPassesElem (dst src : Nat) : Prop := dst ≠ src + 1

/-- Exact AArch64 byte-level runtime alias guard `(dst_b - src_b - 1) mod 2^64 < 15`
    rejects `dst_b = src_b + 8` (1-element forward dependence `dst = src + 1`) and
    accepts `dst_b = src_b` (in-place) and `|dst_b - src_b| ≥ 16`. -/
def runtimeAliasGuardTripsBytes (dstBytes srcBytes : Int) : Bool :=
  u64Wrap (dstBytes - srcBytes - 1) < 15

theorem runtime_alias_guard_trips_on_forward_dep (srcBytes : Int) :
    runtimeAliasGuardTripsBytes (srcBytes + 8) srcBytes = true := by
  unfold runtimeAliasGuardTripsBytes u64Wrap W64
  have h : srcBytes + 8 - srcBytes - 1 = 7 := by omega
  rw [h]; decide

theorem runtime_alias_guard_allows_inplace (srcBytes : Int) :
    runtimeAliasGuardTripsBytes srcBytes srcBytes = false := by
  unfold runtimeAliasGuardTripsBytes u64Wrap W64
  have h : srcBytes - srcBytes - 1 = -1 := by omega
  rw [h]; decide

theorem runtime_alias_guard_allows_disjoint16 (srcBytes : Int) :
    runtimeAliasGuardTripsBytes (srcBytes + 16) srcBytes = false := by
  unfold runtimeAliasGuardTripsBytes u64Wrap W64
  have h : srcBytes + 16 - srcBytes - 1 = 15 := by omega
  rw [h]; decide

/-- Exact bit-for-bit IEEE-754 element-wise parity for `axpyF64` (`FMUL.2D` + `FADD.2D`) +
    `n % 2` scalar tail whenever the runtime alias guard passes (`dst ≠ src + 1`). -/
theorem neon_f64_axpy_strict_ieee_parity {F : Type} (A : IeeeF64Alg F)
    (alpha : F) (mem : Nat → F) (dst src n : Nat)
    (hnoalias : aliasGuardPassesElem dst src) :
    neonAxpyStrict A alpha mem dst src n = scalarAxpy A alpha mem dst src n := by
  induction n using Nat.strongRecOn generalizing mem dst src with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      unfold neonAxpyStrict scalarAxpy
      dsimp only
      unfold scalarAxpy
      have hne1 : src + 1 ≠ dst := by unfold aliasGuardPassesElem at hnoalias; omega
      have hupd_src : upd mem dst (A.fadd (mem dst) (A.fmul alpha (mem src))) (src + 1) = mem (src + 1) := by
        unfold upd; simp [hne1]
      have hupd_dst : upd mem dst (A.fadd (mem dst) (A.fmul alpha (mem src))) (dst + 1) = mem (dst + 1) := by
        unfold upd; simp
      rw [hupd_src, hupd_dst]
      have hna' : aliasGuardPassesElem (dst + 2) (src + 2) := by
        unfold aliasGuardPassesElem at hnoalias ⊢; omega
      exact ih m (by omega) _ (dst + 2) (src + 2) hna'

/-- Scalar & non-contracting 2-wide NEON `mapF64` (`mapAddF64` / `mapMulF64` / `scaleF64`). -/
def scalarMap2 {F : Type} (op : F → F → F) (mem : Nat → F) (dst s1 s2 : Nat) : Nat → Nat → F
  | 0 => mem
  | n + 1 =>
    scalarMap2 op (upd mem dst (op (mem s1) (mem s2))) (dst + 1) (s1 + 1) (s2 + 1) n

def neonMap2Strict {F : Type} (op : F → F → F) (mem : Nat → F) (dst s1 s2 : Nat) : Nat → Nat → F
  | 0 => mem
  | 1 => upd mem dst (op (mem s1) (mem s2))
  | n + 2 =>
    let r0 := op (mem s1) (mem s2)
    let r1 := op (mem (s1 + 1)) (mem (s2 + 1))
    neonMap2Strict op (upd (upd mem dst r0) (dst + 1) r1) (dst + 2) (s1 + 2) (s2 + 2) n

theorem neon_f64_map_strict_ieee_parity {F : Type} (op : F → F → F)
    (mem : Nat → F) (dst s1 s2 n : Nat)
    (h1 : aliasGuardPassesElem dst s1) (h2 : aliasGuardPassesElem dst s2) :
    neonMap2Strict op mem dst s1 s2 n = scalarMap2 op mem dst s1 s2 n := by
  induction n using Nat.strongRecOn generalizing mem dst s1 s2 with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      unfold neonMap2Strict scalarMap2
      dsimp only
      unfold scalarMap2
      have hne1 : s1 + 1 ≠ dst := by unfold aliasGuardPassesElem at h1; omega
      have hne2 : s2 + 1 ≠ dst := by unfold aliasGuardPassesElem at h2; omega
      have hs1 : upd mem dst (op (mem s1) (mem s2)) (s1 + 1) = mem (s1 + 1) := by
        unfold upd; simp [hne1]
      have hs2 : upd mem dst (op (mem s1) (mem s2)) (s2 + 1) = mem (s2 + 1) := by
        unfold upd; simp [hne2]
      rw [hs1, hs2]
      exact ih m (by omega) _ (dst + 2) (s1 + 2) (s2 + 2)
        (by unfold aliasGuardPassesElem at h1 ⊢; omega)
        (by unfold aliasGuardPassesElem at h2 ⊢; omega)

/-! ### Section 2.4: `.rodata` `f64` Constant Pool Signed-Zero Preservation -/

/-- Exact intern decision from `arm64_f64_pool_intern` (`arm64_neon_f64_loop_vec.zed` lines 103–105):
    `+0.0` (`0x0000_0000_0000_0000`) uses `FMOV dN, XZR` (`usesZeroFmov = true`), while
    `-0.0` (`0x8000_0000_0000_0000`) and all other bit patterns are interned in `.rodata`. -/
def f64PoolUsesZeroFmov (bits64 : Int) : Bool := u64Wrap bits64 == 0

theorem f64_const_pool_preserves_neg_zero :
    f64PoolUsesZeroFmov 0 = true ∧
    f64PoolUsesZeroFmov 0x8000000000000000 = false := by
  decide

end NeonF64Vec

/-! ============================================================================
    PART III: NEGATIVE-CONTROL COUNTEREXAMPLE & REJECTION THEOREMS
    Proves every fail-closed guard and precondition is strictly necessary.
    ============================================================================ -/

section NegativeControls

/-- Negative Control 1: `@cryptosafe` functions fail closed with `#cryptosafeSkipped`
    for BOTH signed and unsigned magic divmod (even for valid divisor `d = 3`). -/
theorem neg_control_1_cryptosafe_skips_magic_divmod :
    checkSignedMagicGuard 0 1 3 true = .error .cryptosafeSkipped ∧
    checkUnsignedMagicGuard 0 1 3 true = .error .cryptosafeSkipped :=
  ⟨rfl, rfl⟩

/-- Negative Control 2: Dangerous boundary divisors `d ∈ {0, 1, -1, INT64_MIN}` and reserved
    ABI/scratch registers (`x8, x16, x17, x18, fp, lr`) fail closed. -/
theorem neg_control_2_fail_closed_boundary_divisors_and_regs :
    checkSignedMagicGuard 0 1 0 false = .error .divByZero ∧
    checkSignedMagicGuard 0 1 1 false = .error .unsupportedDivisor ∧
    checkSignedMagicGuard 0 1 (-1) false = .error .unsupportedDivisor ∧
    checkSignedMagicGuard 0 1 I64_MIN false = .error .unsupportedDivisor ∧
    checkUnsignedMagicGuard 0 1 0 false = .error .divByZero ∧
    checkUnsignedMagicGuard 0 1 1 false = .error .unsupportedDivisor ∧
    checkSignedMagicGuard 16 1 3 false = .error .invalidReg ∧
    checkSignedMagicGuard 0 17 3 false = .error .invalidReg :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative Control 3: Omitting the signed `#generalBias` guard and executing raw `ASR #1`
    on negative odd input `x = -1` produces `-1 ≠ 0 = Int.tdiv (-1) 2`. -/
theorem neg_control_3_unbiased_asr_unsound_on_negative_odd :
    evalSignedPow2Quot (-1) 1 false .nonnegProven = -1 ∧
    Int.tdiv (-1) 2 = 0 ∧
    evalSignedPow2Quot (-1) 1 false .nonnegProven ≠ Int.tdiv (-1) 2 := by
  decide

/-- Negative Control 4: Contracting `FMUL + FADD` into `FMLA` without `@approx` is rejected
    by both `encV2dFmla` and `verifyNonContracting`, AND violates strict IEEE-754
    `-ffp-contract=off` semantics on a concrete double-rounding witness!
    Concrete witness: `a = 1 + 2^-52`, `b = 1 - 2^-52`, `c = -1` (scaled in fixed-point
    by `2^52`, rounding to nearest binary64 mantissa):
      - `a * b = 1 - 2^-104` rounds to `RN(a * b) = 1.0`, so `RN(RN(a * b) + (-1)) = 0`.
      - Fused `fma(a, b, -1) = RN((1 - 2^-104) - 1) = -2^-104 ≠ 0`! -/
theorem neg_control_4_fmla_rejected_and_breaks_ieee_contract :
    encV2dFmla 0 1 2 false = .error .strictFpContractForbidden ∧
    verifyNonContracting [.v2d .fmla2d] false = false ∧
    verifyNonContracting [.scalarFmaddD] false = false ∧
    (∃ (A : IeeeF64Alg Int) (a b c : Int),
      A.fadd (A.fmul a b) c ≠ A.fma a b c) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  let A : IeeeF64Alg Int := {
    zero := 0
    fadd := fun x y => x + y
    fsub := fun x y => x - y
    fmul := fun x y => ((x * y + (2 ^ 51 : Int)) / (2 ^ 52 : Int)) * (2 ^ 52 : Int)
    fma  := fun x y z => x * y + z
  }
  refine ⟨A, (2 ^ 52 : Int) + 1, (2 ^ 52 : Int) - 1, -((2 ^ 104 : Int)), ?_⟩
  decide

/-- Negative Control 5: Forward loop-carried aliasing (`dst = src + 1`, byte offset `8 ∈ [1, 15]`)
    breaks 2-wide NEON `axpyF64` vectorization compared to sequential scalar execution, proving
    the runtime alias guard `(dst - src - 1) <u 15` is strictly necessary! -/
theorem neg_control_5_aliasing_store_breaks_neon_axpy :
    let A : IeeeF64Alg Int := {
      zero := 0
      fadd := (· + ·)
      fsub := (· - ·)
      fmul := (· * ·)
      fma  := fun a b c => a * b + c
    }
    let mem0 : Nat → Int := fun i => if i = 0 then 1 else 0
    runtimeAliasGuardTripsBytes 8 0 = true ∧
    neonAxpyStrict A 1 mem0 1 0 2 2 = 0 ∧
    scalarAxpy A 1 mem0 1 0 2 2 = 1 ∧
    neonAxpyStrict A 1 mem0 1 0 2 2 ≠ scalarAxpy A 1 mem0 1 0 2 2 := by
  decide

/-- Negative Control 6: `@cryptosafe`, `#secret`-tainted, and non-NEON targets fail closed
    in `emitNeonF64Checked`. -/
theorem neg_control_6_cryptosafe_secret_and_feature_fail_closed :
    emitNeonF64Checked .axpyF64 false true true false = .error .cryptosafeSkipped ∧
    emitNeonF64Checked .dotF64 false true false true = .error .cryptosafeSkipped ∧
    emitNeonF64Checked .axpyF64 false false false false = .error .unsupportedFeature :=
  ⟨rfl, rfl, rfl⟩

end NegativeControls

/-! ============================================================================
    PART IV: MASTER COMBINED SOUNDNESS THEOREM & ZERO-TRUST AXIOM AUDIT
    ============================================================================ -/

/-- Master Combined Soundness Theorem for Wave w81 (`arm64_magic_divmod64.zed` &
    `arm64_neon_f64_loop_vec.zed` / `arm64_neon_f64x2.zed`):
      1. Fail-closed guards reject `d ∈ {0, -1, INT64_MIN}` and `@cryptosafe`.
      2. Signed 64-bit Hacker's Delight magic `div`/`mod` (`SMULH`/`ASR`/`ADD`/`MSUB`) is
         exact across the full `[-2^63, 2^63 - 1]` domain.
      3. Unsigned 64-bit Hacker's Delight magic `udiv`/`umod` (`UMULH`/`LSR`/`ADD`/`MSUB`)
         is exact across the full `[0, 2^64 - 1]` domain.
      4. Non-contracting 128-bit NEON `f64x2` (`FMUL.2D` + `FADD.2D`) NEVER emits `FMLA.2D`
         or `FMADD D` without `@approx`, and preserves exact IEEE-754 parity across every `n`. -/
theorem arm64_magic_divmod_and_neon_f64_sound :
    -- (1) Fail-closed magic divmod guards
    (checkSignedMagicGuard 0 1 0 false = .error .divByZero ∧
     checkSignedMagicGuard 0 1 (-1) false = .error .unsupportedDivisor ∧
     checkSignedMagicGuard 0 1 I64_MIN false = .error .unsupportedDivisor ∧
     checkSignedMagicGuard 0 1 3 true = .error .cryptosafeSkipped) ∧
    -- (2) Full-range signed magic divmod soundness (quantified over all valid plans & all i64)
    (∀ (d : Int) (mp s e : Nat),
      2 ≤ d.natAbs → d.natAbs ≤ W63 - 1 → 0 < mp → mp < W64 →
      mp * d.natAbs = 2 ^ (64 + s) + e → 1 ≤ e →
      (if d < 0 then W63 else W63 - 1) * e < 2 ^ (64 + s) →
      W63 * e ≤ 2 ^ (64 + s) →
      ∀ x : Int, isI64 x →
        let dNeg : Bool := decide (d < 0)
        let multS64 : Int := u64ToS64 (if dNeg then W64 - mp else mp)
        let addSub : Int := if !dNeg then (if mp ≥ W63 then 1 else 0) else (if mp ≤ W63 then 0 else -1)
        evalSignedMagicQuot x multS64 s addSub = Int.tdiv x d ∧
        evalSignedMagicRem x d multS64 s addSub = Int.tmod x d) ∧
    -- (3) Full-range unsigned magic divmod soundness (quantified over all valid plans & all u64)
    (∀ (d mf s e : Nat) (addInd : Bool),
      2 ≤ d → mf * d = 2 ^ (64 + s) + e →
      (if addInd then W64 ≤ mf ∧ mf < 2 * W64 ∧ 1 ≤ s else mf < W64) →
      (∀ x < W64, x * e < (d - x % d) * 2 ^ (64 + s)) →
      ∀ x < W64,
        let m := if addInd then mf - W64 else mf
        evalUnsignedMagicQuot x m s addInd = x / d ∧
        evalUnsignedMagicRem x d m s addInd = x % d) ∧
    -- (4) Strict `-ffp-contract=off` NEON `f64x2` zero-FMA & IEEE-754 parity
    (∀ kind : NeonF64VecKind,
      streamHasContractingOp (emitNeonKernelFpOps kind false) = false ∧
      verifyNonContracting (emitNeonKernelFpOps kind false) false = true) ∧
    (∀ {F : Type} (A : IeeeF64Alg F) (x y : Nat → F) (acc : F) (i n : Nat),
      neonDotStrict A x y acc i n = scalarDot A x y acc i n) ∧
    (∀ {F : Type} (A : IeeeF64Alg F) (alpha : F) (mem : Nat → F) (dst src n : Nat),
      aliasGuardPassesElem dst src →
      neonAxpyStrict A alpha mem dst src n = scalarAxpy A alpha mem dst src n) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro d mp s e h1 h2 h3 h4 h5 h6 h7 h8 x hx
    exact signed_magic_divmod64_sound d mp s e h1 h2 h3 h4 h5 h6 h7 h8 x hx
  · intro d mf s e addInd h1 h2 h3 h4 x hx
    exact unsigned_magic_divmod64_sound d mf s e addInd h1 h2 h3 h4 x hx
  · intro kind
    exact ⟨(neon_f64_never_emits_fma_without_approx kind).1,
           (neon_f64_never_emits_fma_without_approx kind).2.1⟩
  · intro F A x y acc i n
    exact neon_f64_dot_strict_ieee_parity A x y acc i n
  · intro F A alpha mem dst src n hna
    exact neon_f64_axpy_strict_ieee_parity A alpha mem dst src n hna

end ZedVerify.Arm64MagicDivModNeonSound

/-! ============================================================================
    Zero-Trust Axiom Audit (`#print axioms`)
    ============================================================================ -/

#print axioms ZedVerify.Arm64MagicDivModNeonSound.arm64_magic_divmod_and_neon_f64_sound
#print axioms ZedVerify.Arm64MagicDivModNeonSound.signed_magic_divmod64_sound
#print axioms ZedVerify.Arm64MagicDivModNeonSound.unsigned_magic_divmod64_sound
#print axioms ZedVerify.Arm64MagicDivModNeonSound.signed_pow2_generalBias_sound
#print axioms ZedVerify.Arm64MagicDivModNeonSound.neon_f64_never_emits_fma_without_approx
#print axioms ZedVerify.Arm64MagicDivModNeonSound.neon_f64_dot_strict_ieee_parity
#print axioms ZedVerify.Arm64MagicDivModNeonSound.neon_f64_axpy_strict_ieee_parity
#print axioms ZedVerify.Arm64MagicDivModNeonSound.neg_control_1_cryptosafe_skips_magic_divmod
#print axioms ZedVerify.Arm64MagicDivModNeonSound.neg_control_2_fail_closed_boundary_divisors_and_regs
#print axioms ZedVerify.Arm64MagicDivModNeonSound.neg_control_3_unbiased_asr_unsound_on_negative_odd
#print axioms ZedVerify.Arm64MagicDivModNeonSound.neg_control_4_fmla_rejected_and_breaks_ieee_contract
#print axioms ZedVerify.Arm64MagicDivModNeonSound.neg_control_5_aliasing_store_breaks_neon_axpy
#print axioms ZedVerify.Arm64MagicDivModNeonSound.neg_control_6_cryptosafe_secret_and_feature_fail_closed
