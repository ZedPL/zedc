/-
  Wave 80 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/PillMagicDivMod64Sound.lean

  Hacker's Delight 64-Bit Unsigned & Signed Magic-Multiplier Division/Modulo
  Exactness (`mulh` / `umulh` + Shift + Sign/Add-Overflow Correction) &
  Parity-Guarded Power-of-Two Arithmetic Right Shift (`sar`):

  Models and proves the exact algorithms implemented in
  `zed/backend/x64_full/x64_magic_divmod64.zed` (Pill #3, commit 8dc65b84).

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs with ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`,
  ZERO `unsafe`, and ZERO `partial`:

    Section 1 — 64-Bit Domain Definitions & Core Division/Shift Lemmas
      - Defines exact 64-bit unsigned (`0 ≤ x < 2^64`) and signed (`-2^63 ≤ x ≤ 2^63 - 1`)
        domains, valid divisor ranges (`2 ≤ |d| ≤ 2^63 - 1`), `umulh64`, `smulh64`, and
        floor/truncating division relations (`Int.ediv` / `Int.tdiv` / `Int.tmod`).

    Section 2 — Universal Unsigned 64-Bit Magic-Multiplier Division & Modulo Exactness
      - Proves the general Hacker's Delight unsigned magic-multiplier theorem for both
        the direct range bound `(M * d - 2^p) * Nmax < 2^p` and the sharp critical-point
        `nc = ((Nmax + 1) / d) * d - 1` bound used by Fig. 10-2.
      - Proves exactness of `umulh64` + logical right shift (`add_ind = false`) for all
        `0 ≤ x < 2^64`.
      - Proves exactness and 64-bit non-overflow of the Hacker's Delight Fig. 10-2
        add-shift sequence `t = ((x - hi) / 2) + hi; t / 2^(s - 1)` (`add_ind = true`,
        `2^64 ≤ M < 2^65`) for all `0 ≤ x < 2^64`.
      - Proves unsigned modulo exactness `x - q * d = x % d` with zero underflow/overflow.

    Section 3 — Universal Signed 64-Bit Magic-Multiplier Division & Modulo Exactness
      - Proves exactness of Hacker's Delight Fig. 10-1 signed 64-bit magic division:
          `h0 = smulh64 x m_s`
          `h1 = h0 + adj * x`  (`adj ∈ {-1, 0, 1}`, proven 64-bit signed non-overflowing!)
          `h2 = sar64 h1 s`    (`Int.ediv h1 (2^s)`)
          `q  = h2 + (if h2 < 0 then 1 else 0)`
        equals exact `Int.tdiv x d` for ALL `x ∈ [-2^63, 2^63 - 1]` and ALL signed
        divisors `2 ≤ |d| ≤ 2^63 - 1` (covering both `d > 0` and `d < 0`, including the
        exact boundary `x = -2^63` where `e * 2^63 = 2^p` for `d = 3`).
      - Proves signed modulo exactness `x - q * d = Int.tmod x d` and proves that both
        `q * d` and `x - q * d` remain within `[-2^63, 2^63 - 1]` (no 64-bit overflow).
      - Proves the non-negative fast path (`0 ≤ x ≤ 2^63 - 1`, `mul r64` + `shr` +
        optional `neg` when `d < 0`) matches `Int.tdiv x d` and `Int.tmod x d`.

    Section 4 — Universal Existence & Inductive Iterative-Planner Invariants
      - Proves by constructive arithmetic that for EVERY `2 ≤ d ≤ 2^63 - 1`, a valid
        64-bit unsigned magic plan (`M < 2^65`, `s ≤ 63`, `add_ind = (M ≥ 2^64)`) EXISTS.
      - Proves by constructive arithmetic that for EVERY `2 ≤ |d| ≤ 2^63 - 1`, a valid
        64-bit signed magic plan (`m_s ∈ [-2^63, 2^63 - 1]`, `s ≤ 62`, `adj ∈ {-1, 0, 1}`)
        EXISTS.
      - Models the iterative doubling loop (`p, q1, r1, q2, r2`) from `x64_magic_sdiv64_plan`
        and proves by structural induction on `steps : Nat` that it preserves the exact
        quotient-remainder invariants `2^p = q1 * anc + r1` and `2^p = q2 * ad + r2`, and
        that loop termination (`q1 ≥ ad - r2 ∧ (q1 ≠ ad - r2 ∨ r1 ≠ 0)`) implies the
        exact Hacker's Delight error bound `(M * ad - 2^p) * anc < 2^p`.

    Section 5 — Parity-Guarded Power-of-Two Arithmetic Right Shift (`sar`) Soundness
      - Proves that whenever `Int.emod x (2^k) = 0` (i.e. `2^k ∣ x`), arithmetic right
        shift `Int.ediv x (2^k)` equals exact truncating division `Int.tdiv x (2^k)` and
        `Int.tmod x (2^k) = 0` for ALL `x : Int` (positive, zero, and negative!).
      - Proves monotonicity of proven trailing-zero counts (`m ≥ k → 2^m ∣ x → 2^k ∣ x`),
        `def_ctz` soundness (`const_i64`, `shl y s`, `and y mask`), single-predecessor
        CFG parity-guard soundness (`predCount = 1`), and `@cryptosafe` fail-closed gating.

    Section 6 — Concrete Decidable Witnesses & Negative-Control Counterexamples
      - Machine-checks positive witnesses for `d ∈ {3, -3, 4, 7, -7, 10, -10, 2^63-1}`
        at boundary dividends `0, 1, -1, d, -d, MAX_I64, MIN_I64, MAX_U64`.
      - Machine-checks 10 explicit negative-control counterexample theorems proving soundness
        breaks whenever any precondition or correction step is omitted.
-/

namespace ZedVerify.PillMagicDivMod64Sound

-- ============================================================================
-- Section 1: 64-Bit Domain Definitions & Core Division/Shift Lemmas
-- ============================================================================

def TWO63 : Nat := 2 ^ 63
def TWO64 : Nat := 2 ^ 64
def MAX_U64 : Nat := TWO64 - 1
def MAX_I64 : Int := (TWO63 : Int) - 1
def MIN_I64 : Int := -(TWO63 : Int)

def isU64 (x : Nat) : Prop := x < TWO64
def isI64 (x : Int) : Prop := MIN_I64 ≤ x ∧ x ≤ MAX_I64
def validUnsignedDivisor (d : Nat) : Prop := 2 ≤ d ∧ d ≤ TWO63 - 1
def validSignedDivisor (d : Int) : Prop := 2 ≤ d.natAbs ∧ d.natAbs ≤ TWO63 - 1

/-- Unsigned 64x64 -> high-64-bit product (`mul r64` -> `RDX`). -/
def umulh64 (x m : Nat) : Nat := (x * m) / TWO64

/-- Signed 64x64 -> high-64-bit product (`imul r64` -> `RDX`, floor toward `-∞`). -/
def smulh64 (x m : Int) : Int := Int.ediv (x * m) (TWO64 : Int)

/-- Arithmetic right shift by `s` bits on signed integers (`sar r64, s`). -/
def sar (x : Int) (s : Nat) : Int := Int.ediv x ((2 ^ s : Nat) : Int)

/-- Logical right shift by `s` bits on unsigned integers (`shr r64, s`). -/
def shrU (x : Nat) (s : Nat) : Nat := x / (2 ^ s)

/-- Extracts the sign bit `0` or `1` (`u64_shr(h, 63)` on two's complement `i64`). -/
def signBit (x : Int) : Int := if x < 0 then 1 else 0

theorem two63_pos : 0 < TWO63 := by
  decide

theorem two64_eq_two_mul_two63 : TWO64 = 2 * TWO63 := by
  decide

theorem nat_div_eq_of_bounds {a b q : Nat} (hb : 0 < b)
    (hlo : q * b ≤ a) (hhi : a < (q + 1) * b) : a / b = q := by
  have h1 : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
  have h2 : a % b < b := Nat.mod_lt a hb
  have hmul_lo : b * q ≤ b * (a / b) + a % b := by
    rw [Nat.mul_comm]; omega
  have hmul_hi : b * (a / b) + a % b < b * (q + 1) := by
    rw [Nat.mul_comm b (q + 1)]; omega
  have hle : q ≤ a / b := by
    match Nat.lt_or_ge (a / b) q with
    | Or.inr h => exact h
    | Or.inl hlt =>
      have hq : a / b + 1 ≤ q := by omega
      have hstep : b * (a / b + 1) ≤ b * q := Nat.mul_le_mul_left b hq
      rw [Nat.mul_add, Nat.mul_one] at hstep
      omega
  have hge : a / b ≤ q := by
    match Nat.lt_or_ge q (a / b) with
    | Or.inr h => exact h
    | Or.inl hlt =>
      have hq : q + 1 ≤ a / b := by omega
      have hstep : b * (q + 1) ≤ b * (a / b) := Nat.mul_le_mul_left b hq
      omega
  omega

theorem int_ediv_eq_of_bounds {a b q : Int} (hb : 0 < b)
    (hlo : q * b ≤ a) (hhi : a < (q + 1) * b) : Int.ediv a b = q := by
  have h1 : b * Int.ediv a b + Int.emod a b = a := Int.mul_ediv_add_emod a b
  have h2 : 0 ≤ Int.emod a b := Int.emod_nonneg a (by omega)
  have h3 : Int.emod a b < b := Int.emod_lt_of_pos a hb
  have hle : q ≤ Int.ediv a b := by
    by_cases hlt : Int.ediv a b < q
    · have hq : Int.ediv a b + 1 ≤ q := by omega
      have hstep : (Int.ediv a b + 1) * b ≤ q * b := Int.mul_le_mul_of_nonneg_right hq (by omega)
      have hlin : (Int.ediv a b + 1) * b = b * Int.ediv a b + b := by
        rw [Int.add_mul, Int.one_mul, Int.mul_comm]
      omega
    · omega
  have hge : Int.ediv a b ≤ q := by
    by_cases hlt : q < Int.ediv a b
    · have hq : q + 1 ≤ Int.ediv a b := by omega
      have hstep : (q + 1) * b ≤ Int.ediv a b * b := Int.mul_le_mul_of_nonneg_right hq (by omega)
      have hcomm : Int.ediv a b * b = b * Int.ediv a b := Int.mul_comm _ _
      omega
    · omega
  omega

theorem int_ediv_ediv_pos (a : Int) {b c : Int} (hb : 0 < b) (hc : 0 < c) :
    Int.ediv (Int.ediv a b) c = Int.ediv a (b * c) := by
  have hbc : 0 < b * c := Int.mul_pos hb hc
  have h1 : b * Int.ediv a b + Int.emod a b = a := Int.mul_ediv_add_emod a b
  have h2 : 0 ≤ Int.emod a b := Int.emod_nonneg a (by omega)
  have h3 : Int.emod a b < b := Int.emod_lt_of_pos a hb
  have h4 : c * Int.ediv (Int.ediv a b) c + Int.emod (Int.ediv a b) c = Int.ediv a b :=
    Int.mul_ediv_add_emod (Int.ediv a b) c
  have h5 : 0 ≤ Int.emod (Int.ediv a b) c := Int.emod_nonneg (Int.ediv a b) (by omega)
  have h6 : Int.emod (Int.ediv a b) c < c := Int.emod_lt_of_pos (Int.ediv a b) hc
  have hlo : Int.ediv (Int.ediv a b) c * (b * c) ≤ a := by
    have hqle : c * Int.ediv (Int.ediv a b) c ≤ Int.ediv a b := by omega
    have hm : b * (c * Int.ediv (Int.ediv a b) c) ≤ b * Int.ediv a b :=
      Int.mul_le_mul_of_nonneg_left hqle (by omega)
    have hassoc : Int.ediv (Int.ediv a b) c * (b * c) = b * (c * Int.ediv (Int.ediv a b) c) := by
      rw [Int.mul_comm (Int.ediv (Int.ediv a b) c) (b * c), Int.mul_assoc]
    omega
  have hhi : a < (Int.ediv (Int.ediv a b) c + 1) * (b * c) := by
    have hqlt : Int.ediv a b + 1 ≤ c * (Int.ediv (Int.ediv a b) c + 1) := by
      rw [Int.mul_add, Int.mul_one]
      omega
    have hm : b * (Int.ediv a b + 1) ≤ b * (c * (Int.ediv (Int.ediv a b) c + 1)) :=
      Int.mul_le_mul_of_nonneg_left hqlt (by omega)
    rw [Int.mul_add, Int.mul_one] at hm
    have hassoc : (Int.ediv (Int.ediv a b) c + 1) * (b * c) =
        b * (c * (Int.ediv (Int.ediv a b) c + 1)) := by
      rw [Int.mul_comm (Int.ediv (Int.ediv a b) c + 1) (b * c), Int.mul_assoc]
    omega
  exact (int_ediv_eq_of_bounds hbc hlo hhi).symm

theorem int_ediv_add_mul_right (a k : Int) {b : Int} (hb : 0 < b) :
    Int.ediv (a + k * b) b = Int.ediv a b + k := by
  have h1 : b * Int.ediv a b + Int.emod a b = a := Int.mul_ediv_add_emod a b
  have h2 : 0 ≤ Int.emod a b := Int.emod_nonneg a (by omega)
  have h3 : Int.emod a b < b := Int.emod_lt_of_pos a hb
  apply int_ediv_eq_of_bounds hb
  · have : (Int.ediv a b + k) * b = b * Int.ediv a b + k * b := by
      rw [Int.add_mul, Int.mul_comm (Int.ediv a b) b]
    omega
  · have : (Int.ediv a b + k + 1) * b = b * Int.ediv a b + k * b + b := by
      rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.mul_comm (Int.ediv a b) b]
    omega

theorem int_ediv_ofNat_ofNat (a b : Nat) :
    Int.ediv (a : Int) (b : Int) = ((a / b : Nat) : Int) := by
  rfl

theorem int_zero_ediv (b : Int) : Int.ediv 0 b = 0 := Int.zero_ediv b

theorem int_ediv_neg_ofNat {a b : Nat} (ha : 1 ≤ a) (hb : 0 < b) :
    Int.ediv (-(a : Int)) (b : Int) = -((((a - 1) / b + 1 : Nat) : Int)) := by
  have hb_int : (0 : Int) < (b : Int) := by omega
  have hdiv : b * ((a - 1) / b) + (a - 1) % b = a - 1 := Nat.div_add_mod (a - 1) b
  have hmod : (a - 1) % b < b := Nat.mod_lt (a - 1) hb
  have hcomm : ((a - 1) / b) * b = b * ((a - 1) / b) := Nat.mul_comm _ b
  apply int_ediv_eq_of_bounds hb_int
  · have hmul : (-(((a - 1) / b + 1 : Nat) : Int)) * (b : Int) =
        -((((a - 1) / b * b + b : Nat) : Int)) := by
      rw [Int.neg_mul]
      have hnat : ((a - 1) / b + 1) * b = (a - 1) / b * b + b := by rw [Nat.add_mul, Nat.one_mul]
      have hcast : (((a - 1) / b + 1 : Nat) : Int) * (b : Int) =
          ((((a - 1) / b + 1) * b : Nat) : Int) := rfl
      rw [hcast, hnat]
    rw [hmul]
    omega
  · have hmul : (-(((a - 1) / b + 1 : Nat) : Int) + 1) * (b : Int) =
        -((((a - 1) / b * b : Nat) : Int)) := by
      have h1 : -(((a - 1) / b + 1 : Nat) : Int) + 1 = -(((a - 1) / b : Nat) : Int) := by omega
      rw [h1, Int.neg_mul]
      rfl
    rw [hmul]
    omega

theorem int_tdiv_ofNat_ofNat (a b : Nat) :
    Int.tdiv (a : Int) (b : Int) = ((a / b : Nat) : Int) := by
  rfl

theorem int_tdiv_neg_ofNat (a b : Nat) :
    Int.tdiv (-(a : Int)) (b : Int) = -(((a / b : Nat) : Int)) := by
  cases a with
  | zero => simp [Int.tdiv]
  | succ k =>
    change Int.tdiv (Int.negSucc k) (Int.ofNat b) = -(((k + 1) / b : Nat) : Int)
    rfl

theorem int_tdiv_ofNat_neg (a b : Nat) :
    Int.tdiv (a : Int) (-(b : Int)) = -(((a / b : Nat) : Int)) := by
  cases b with
  | zero => simp [Int.tdiv]
  | succ k =>
    change Int.tdiv (Int.ofNat a) (Int.negSucc k) = -(((a / (k + 1) : Nat) : Int))
    rfl

theorem int_tdiv_neg_neg (a b : Nat) :
    Int.tdiv (-(a : Int)) (-(b : Int)) = ((a / b : Nat) : Int) := by
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ l =>
      change Int.tdiv (Int.ofNat 0) (Int.negSucc l) = ((0 / (l + 1) : Nat) : Int)
      simp [Int.tdiv]
  | succ k =>
    cases b with
    | zero =>
      change Int.tdiv (Int.negSucc k) (Int.ofNat 0) = (((k + 1) / 0 : Nat) : Int)
      simp [Int.tdiv]
    | succ l =>
      change Int.tdiv (Int.negSucc k) (Int.negSucc l) = (((k + 1) / (l + 1) : Nat) : Int)
      rfl

-- ============================================================================
-- Section 2: Universal Unsigned 64-Bit Magic-Multiplier Division & Modulo
-- ============================================================================

/-- Core Hacker's Delight unsigned magic-multiplier exactness lemma:
    for ANY `d > 0`, `p`, `M`, `n`, if `2^p ≤ M * d` and
    `(M * d - 2^p) * n < 2^p * (d - n % d)`, then `(M * n) / 2^p = n / d`. -/
theorem magic_udiv_core {d p M n : Nat} (hd : 0 < d)
    (hlo : 2 ^ p ≤ M * d)
    (herr : (M * d - 2 ^ p) * n < 2 ^ p * (d - n % d)) :
    (M * n) / (2 ^ p) = n / d := by
  have hp : 0 < 2 ^ p := Nat.pow_pos (by decide : 0 < 2)
  have hn : d * (n / d) + n % d = n := Nat.div_add_mod n d
  have hr : n % d < d := Nat.mod_lt n hd
  apply nat_div_eq_of_bounds hp
  · -- Lower bound: (n / d) * 2^p ≤ M * n
    have h1 : (n / d) * 2 ^ p ≤ (n / d) * (M * d) := Nat.mul_le_mul_left (n / d) hlo
    have h2 : (n / d) * (M * d) = M * (d * (n / d)) := by
      rw [Nat.mul_comm M d, ← Nat.mul_assoc, Nat.mul_comm (n / d) d, Nat.mul_comm (d * (n / d)) M]
    have h3 : M * (d * (n / d)) ≤ M * n := Nat.mul_le_mul_left M (by omega)
    exact Nat.le_trans h1 (by rw [h2]; exact h3)
  · -- Upper bound: M * n < (n / d + 1) * 2^p (shown by multiplying both sides by d > 0)
    have hmd : M * d = 2 ^ p + (M * d - 2 ^ p) := by omega
    have hmul_lt : (M * n) * d < ((n / d + 1) * 2 ^ p) * d := by
      have lhs_eq : (M * n) * d = (M * d) * n := by
        rw [Nat.mul_assoc, Nat.mul_comm n d, ← Nat.mul_assoc]
      have rhs_eq : ((n / d + 1) * 2 ^ p) * d = 2 ^ p * (d * (n / d)) + 2 ^ p * d := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
        have t1 : (n / d) * 2 ^ p * d = 2 ^ p * (d * (n / d)) := by
          rw [Nat.mul_comm (n / d) (2 ^ p), Nat.mul_assoc, Nat.mul_comm (n / d) d]
        omega
      have expand_lhs : (M * d) * n = 2 ^ p * (d * (n / d)) + 2 ^ p * (n % d) + (M * d - 2 ^ p) * n := by
        have hpart : 2 ^ p * n = 2 ^ p * (d * (n / d)) + 2 ^ p * (n % d) := by
          conv => lhs; rw [← hn]
          rw [Nat.mul_add]
        conv => lhs; rw [hmd]
        rw [Nat.add_mul, hpart]
      have hsub : 2 ^ p * (n % d) + 2 ^ p * (d - n % d) = 2 ^ p * d := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hr)]
      rw [lhs_eq, expand_lhs, rhs_eq]
      omega
    exact Nat.lt_of_mul_lt_mul_right hmul_lt

/-- Sufficient universal unsigned bound: if `(M * d - 2^p) * Nmax < 2^p`,
    then `(M * n) / 2^p = n / d` for ALL `n ≤ Nmax`. -/
theorem magic_udiv_forall_le {d p M Nmax : Nat} (hd : 0 < d)
    (hlo : 2 ^ p ≤ M * d)
    (herr : (M * d - 2 ^ p) * Nmax < 2 ^ p) :
    ∀ n : Nat, n ≤ Nmax → (M * n) / (2 ^ p) = n / d := by
  intro n hn
  have h1 : (M * d - 2 ^ p) * n ≤ (M * d - 2 ^ p) * Nmax := Nat.mul_le_mul_left _ hn
  have h2 : 1 ≤ d - n % d := by
    have := Nat.mod_lt n hd
    omega
  have h3 : 2 ^ p ≤ 2 ^ p * (d - n % d) := by
    calc 2 ^ p = 2 ^ p * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ p * (d - n % d) := Nat.mul_le_mul_left _ h2
  exact magic_udiv_core hd hlo (by omega)

/-- Sharp Hacker's Delight Fig. 10-2 critical-point `nc` theorem:
    Let `nc = ((Nmax + 1) / d) * d - 1`. Whenever `2 * d ≤ Nmax + 1`, `2^p ≤ M * d`,
    and `(M * d - 2^p) * nc < 2^p`, magic division is exact for ALL `n ≤ Nmax`
    (even when `nc < n ≤ Nmax`!). -/
theorem magic_udiv_forall_nc {d p M Nmax : Nat} (hd : 2 ≤ d)
    (h2d : 2 * d ≤ Nmax + 1)
    (hlo : 2 ^ p ≤ M * d)
    (herr : (M * d - 2 ^ p) * (((Nmax + 1) / d) * d - 1) < 2 ^ p) :
    ∀ n : Nat, n ≤ Nmax → (M * n) / (2 ^ p) = n / d := by
  have hd0 : 0 < d := by omega
  have hN : d * ((Nmax + 1) / d) + (Nmax + 1) % d = Nmax + 1 := Nat.div_add_mod (Nmax + 1) d
  have hrmax : (Nmax + 1) % d < d := Nat.mod_lt (Nmax + 1) hd0
  have hqmax : 2 ≤ (Nmax + 1) / d := by
    match Nat.lt_or_ge ((Nmax + 1) / d) 2 with
    | Or.inr h => exact h
    | Or.inl hlt =>
      have hq1 : (Nmax + 1) / d ≤ 1 := by omega
      have hm : d * ((Nmax + 1) / d) ≤ d * 1 := Nat.mul_le_mul_left d hq1
      omega
  have hcomm_qd : ((Nmax + 1) / d) * d = d * ((Nmax + 1) / d) := Nat.mul_comm _ d
  have hnc_ge_d : d ≤ ((Nmax + 1) / d) * d - 1 := by
    have : 2 * d ≤ ((Nmax + 1) / d) * d := Nat.mul_le_mul_right d hqmax
    omega
  intro n hn
  by_cases hle : n ≤ ((Nmax + 1) / d) * d - 1
  · have h1 : (M * d - 2 ^ p) * n ≤ (M * d - 2 ^ p) * (((Nmax + 1) / d) * d - 1) :=
      Nat.mul_le_mul_left _ hle
    have h2 : 1 ≤ d - n % d := by
      have := Nat.mod_lt n hd0
      omega
    have h3 : 2 ^ p ≤ 2 ^ p * (d - n % d) := by
      calc 2 ^ p = 2 ^ p * 1 := (Nat.mul_one _).symm
        _ ≤ 2 ^ p * (d - n % d) := Nat.mul_le_mul_left _ h2
    exact magic_udiv_core hd0 hlo (by omega)
  · -- Case `nc < n ≤ Nmax`: here `qmax * d ≤ n ≤ Nmax`, so `n % d ≤ d - 2`,
    -- hence `d - n % d ≥ 2`, while `n ≤ 2 * nc`.
    have hn_ge : d * ((Nmax + 1) / d) ≤ n := by omega
    have hn_lt : n < d * ((Nmax + 1) / d + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hdiv_n : n / d = (Nmax + 1) / d := by
      apply nat_div_eq_of_bounds hd0
      · rw [Nat.mul_comm]; exact hn_ge
      · rw [Nat.mul_comm]; exact hn_lt
    have hmod_n : n % d = n - d * ((Nmax + 1) / d) := by
      have hdm := Nat.div_add_mod n d
      rw [hdiv_n] at hdm
      omega
    have hmod_le : n % d ≤ d - 2 := by omega
    have hdr : 2 ≤ d - n % d := by omega
    have hn_le_2nc : n ≤ 2 * (((Nmax + 1) / d) * d - 1) := by omega
    have h1 : (M * d - 2 ^ p) * n ≤ (M * d - 2 ^ p) * (2 * (((Nmax + 1) / d) * d - 1)) :=
      Nat.mul_le_mul_left _ hn_le_2nc
    have h2 : (M * d - 2 ^ p) * (2 * (((Nmax + 1) / d) * d - 1)) =
        2 * ((M * d - 2 ^ p) * (((Nmax + 1) / d) * d - 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (M * d - 2 ^ p) 2, Nat.mul_assoc]
    have h3 : 2 * ((M * d - 2 ^ p) * (((Nmax + 1) / d) * d - 1)) < 2 * 2 ^ p := by omega
    have h4 : 2 * 2 ^ p ≤ 2 ^ p * (d - n % d) := by
      rw [Nat.mul_comm 2 (2 ^ p)]
      exact Nat.mul_le_mul_left (2 ^ p) hdr
    exact magic_udiv_core hd0 hlo (by omega)

/-- Unsigned 64-bit magic-multiplier plan mirroring `X64MagicU64`. -/
structure MagicU64Plan where
  divisor : Nat
  magic   : Nat   -- 64-bit stored multiplier `m` (`0 ≤ m < 2^64`)
  shift   : Nat   -- `s = p - 64` (`0 ≤ s ≤ 63`, and `1 ≤ s` when `addInd = true`)
  addInd  : Bool
  deriving DecidableEq, Repr

/-- True effective multiplier `M` represented by `MagicU64Plan`:
    `m` when `addInd = false`, and `2^64 + m` when `addInd = true`. -/
def MagicU64Plan.effectiveMagic (p : MagicU64Plan) : Nat :=
  if p.addInd then TWO64 + p.magic else p.magic

/-- Exact hardware evaluator mirroring `x64_eval_magic_udiv64` in `x64_magic_divmod64.zed`. -/
def evalMagicUdiv64 (x : Nat) (p : MagicU64Plan) : Nat :=
  let hi := umulh64 x p.magic
  if p.addInd then
    let t := ((x - hi) / 2) + hi
    shrU t (p.shift - 1)
  else
    shrU hi p.shift

/-- Exact hardware evaluator mirroring `x64_eval_magic_umod64`. -/
def evalMagicUmod64 (x : Nat) (p : MagicU64Plan) : Nat :=
  x - evalMagicUdiv64 x p * p.divisor

/-- Soundness predicate for a 64-bit unsigned magic-multiplier plan. -/
def MagicU64Plan.Sound (p : MagicU64Plan) : Prop :=
  2 ≤ p.divisor ∧
  p.divisor ≤ TWO63 - 1 ∧
  p.magic < TWO64 ∧
  (p.addInd = true → 1 ≤ p.shift) ∧
  2 ^ (64 + p.shift) ≤ p.effectiveMagic * p.divisor ∧
  (p.effectiveMagic * p.divisor - 2 ^ (64 + p.shift)) *
    (((TWO64) / p.divisor) * p.divisor - 1) < 2 ^ (64 + p.shift)

/-- Key overflow-free lemma for `add_ind = true`:
    for any `m < 2^64` and `x < 2^64`, `hi = umulh64 x m ≤ x`,
    so `x - hi` never underflows and `((x - hi) / 2) + hi = (x + hi) / 2 < 2^64`. -/
theorem umulh64_le_self {x m : Nat} (hm : m < TWO64) : umulh64 x m ≤ x := by
  unfold umulh64
  have hpos : 0 < TWO64 := by decide
  have hmul : x * m ≤ x * TWO64 := Nat.mul_le_mul_left x (Nat.le_of_lt hm)
  have hdiv : (x * m) / TWO64 ≤ (x * TWO64) / TWO64 := Nat.div_le_div_right hmul
  rw [Nat.mul_div_cancel x hpos] at hdiv
  exact hdiv

theorem add_ind_avg_exact_and_no_overflow {x hi : Nat} (hle : hi ≤ x) (hx : isU64 x) :
    ((x - hi) / 2) + hi = (x + hi) / 2 ∧ isU64 (((x - hi) / 2) + hi) := by
  have heq : ((x - hi) / 2) + hi = (x + hi) / 2 := by
    have h1 : x + hi = (x - hi) + 2 * hi := by omega
    rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  have hno : isU64 (((x - hi) / 2) + hi) := by
    unfold isU64 at hx ⊢
    omega
  exact ⟨heq, hno⟩

/-- Main Unsigned 64-Bit Magic Division Exactness Theorem:
    For EVERY sound `MagicU64Plan` (both `addInd = false` and `addInd = true`) and
    EVERY 64-bit unsigned dividend `x < 2^64`, `evalMagicUdiv64 x p = x / p.divisor`
    with zero 64-bit intermediate overflow or underflow! -/
theorem evalMagicUdiv64_sound {p : MagicU64Plan} (hp : p.Sound) :
    ∀ x : Nat, isU64 x → evalMagicUdiv64 x p = x / p.divisor := by
  rcases hp with ⟨hd2, hd_hi, hm_lt, hs_ge, hlo, herr⟩
  have h2d : 2 * p.divisor ≤ MAX_U64 + 1 := by
    unfold MAX_U64 TWO64 TWO63 at *
    omega
  have hN : MAX_U64 + 1 = TWO64 := by decide
  have hcore : ∀ x : Nat, x ≤ MAX_U64 →
      (p.effectiveMagic * x) / (2 ^ (64 + p.shift)) = x / p.divisor := by
    apply magic_udiv_forall_nc hd2 h2d hlo
    rw [hN]
    exact herr
  intro x hx
  have hx_le : x ≤ MAX_U64 := by
    unfold isU64 MAX_U64 TWO64 at *
    omega
  have hmain := hcore x hx_le
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul] at hmain
  change (p.effectiveMagic * x) / TWO64 / (2 ^ p.shift) = x / p.divisor at hmain
  unfold evalMagicUdiv64 shrU MagicU64Plan.effectiveMagic at *
  cases hadd : p.addInd with
  | false =>
    simp only [hadd] at hmain ⊢
    rw [Nat.mul_comm] at hmain
    exact hmain
  | true =>
    simp only [hadd, ↓reduceIte] at hmain ⊢
    have hs1 : 1 ≤ p.shift := hs_ge hadd
    have hhi_le : umulh64 x p.magic ≤ x := umulh64_le_self hm_lt
    have havg := (add_ind_avg_exact_and_no_overflow hhi_le hx).1
    rw [havg]
    have h2pos : 0 < TWO64 := by decide
    have htop : ((TWO64 + p.magic) * x) / TWO64 = x + umulh64 x p.magic := by
      rw [Nat.add_mul, Nat.mul_comm p.magic x]
      rw [Nat.mul_add_div h2pos]
      rfl
    rw [htop] at hmain
    have hpow : 2 ^ p.shift = 2 * 2 ^ (p.shift - 1) := by
      have : p.shift = 1 + (p.shift - 1) := by omega
      conv => lhs; rw [this, Nat.pow_add, Nat.pow_one]
    rw [hpow, ← Nat.div_div_eq_div_mul] at hmain
    exact hmain

/-- Main Unsigned 64-Bit Magic Modulo Exactness Theorem:
    For EVERY sound `MagicU64Plan` and EVERY `x < 2^64`,
    `evalMagicUmod64 x p = x % p.divisor`, and `q * d ≤ x < 2^64` (no underflow/overflow). -/
theorem evalMagicUmod64_sound {p : MagicU64Plan} (hp : p.Sound) :
    ∀ x : Nat, isU64 x →
      evalMagicUmod64 x p = x % p.divisor ∧
      evalMagicUdiv64 x p * p.divisor ≤ x := by
  intro x hx
  have hq : evalMagicUdiv64 x p = x / p.divisor := evalMagicUdiv64_sound hp x hx
  unfold evalMagicUmod64
  rw [hq]
  have hdm : p.divisor * (x / p.divisor) + x % p.divisor = x := Nat.div_add_mod x p.divisor
  have hcomm : (x / p.divisor) * p.divisor = p.divisor * (x / p.divisor) := Nat.mul_comm _ _
  constructor <;> omega

-- ============================================================================
-- Section 3: Universal Signed 64-Bit Magic-Multiplier Division & Modulo
-- ============================================================================

/-- Core negative-dividend lemma for signed magic division:
    for `u ≥ 1`, `d ≥ 1`, `2^p < M * d` (STRICT!), and
    `(M * d - 2^p) * u ≤ 2^p * (d - u % d)` (NON-STRICT `≤`!),
    we have `Int.ediv (-(u * M)) (2^p) + 1 = -(u / d)`. -/
theorem magic_sdiv_neg_core {d p M u : Nat} (hd : 0 < d) (hu : 1 ≤ u)
    (hstrict : 2 ^ p < M * d)
    (herr : (M * d - 2 ^ p) * u ≤ 2 ^ p * (d - u % d)) :
    Int.ediv (-((u * M : Nat) : Int)) ((2 ^ p : Nat) : Int) + 1 = -(((u / d : Nat) : Int)) := by
  have hp : 0 < 2 ^ p := Nat.pow_pos (by decide : 0 < 2)
  have hMpos : 1 ≤ M := by
    match M with
    | 0 => simp at hstrict
    | k + 1 => omega
  have huM : 1 ≤ u * M := Nat.mul_pos hu hMpos
  rw [int_ediv_neg_ofNat huM hp]
  suffices hnat : (u * M - 1) / (2 ^ p) = u / d by
    have : -((((u * M - 1) / 2 ^ p + 1 : Nat) : Int)) + 1 = -(((u / d : Nat) : Int)) := by
      rw [hnat]
      omega
    exact this
  have hu_eq : d * (u / d) + u % d = u := Nat.div_add_mod u d
  have hr : u % d < d := Nat.mod_lt u hd
  apply nat_div_eq_of_bounds hp
  · -- Lower bound: (u / d) * 2^p ≤ u * M - 1, i.e., (u / d) * 2^p < u * M
    suffices hlt : (u / d) * 2 ^ p < u * M by omega
    have hmul_lt : ((u / d) * 2 ^ p) * d < (u * M) * d := by
      have h1 : ((u / d) * 2 ^ p) * d = (d * (u / d)) * 2 ^ p := by
        rw [Nat.mul_assoc, Nat.mul_comm (2 ^ p) d, ← Nat.mul_assoc, Nat.mul_comm (u / d) d]
      have h2 : (u * M) * d = u * (M * d) := Nat.mul_assoc u M d
      rw [h1, h2]
      conv => rhs; rw [← hu_eq, Nat.add_mul]
      by_cases hr0 : u % d = 0
      · have hq1 : 1 ≤ d * (u / d) := by omega
        have hstep : (d * (u / d)) * 2 ^ p < (d * (u / d)) * (M * d) :=
          Nat.mul_lt_mul_of_pos_left hstrict hq1
        omega
      · have hstep1 : (d * (u / d)) * 2 ^ p ≤ (d * (u / d)) * (M * d) :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt hstrict)
        have hstep2 : 0 < (u % d) * (M * d) := Nat.mul_pos (by omega) (by omega)
        omega
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  · -- Upper bound: u * M - 1 < (u / d + 1) * 2^p, i.e., u * M ≤ (u / d + 1) * 2^p
    suffices hle : u * M ≤ (u / d + 1) * 2 ^ p by omega
    have hmd : M * d = 2 ^ p + (M * d - 2 ^ p) := by omega
    have hmul_le : (u * M) * d ≤ ((u / d + 1) * 2 ^ p) * d := by
      have lhs_eq : (u * M) * d = (M * d) * u := by
        rw [Nat.mul_assoc, Nat.mul_comm u (M * d)]
      have rhs_eq : ((u / d + 1) * 2 ^ p) * d = 2 ^ p * (d * (u / d)) + 2 ^ p * d := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
        have t1 : (u / d) * 2 ^ p * d = 2 ^ p * (d * (u / d)) := by
          rw [Nat.mul_comm (u / d) (2 ^ p), Nat.mul_assoc, Nat.mul_comm (u / d) d]
        omega
      have expand_lhs : (M * d) * u = 2 ^ p * (d * (u / d)) + 2 ^ p * (u % d) + (M * d - 2 ^ p) * u := by
        have hpart : 2 ^ p * u = 2 ^ p * (d * (u / d)) + 2 ^ p * (u % d) := by
          conv => lhs; rw [← hu_eq]
          rw [Nat.mul_add]
        conv => lhs; rw [hmd]
        rw [Nat.add_mul, hpart]
      have hsub : 2 ^ p * (u % d) + 2 ^ p * (d - u % d) = 2 ^ p * d := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hr)]
      rw [lhs_eq, expand_lhs, rhs_eq]
      omega
    exact Nat.le_of_mul_le_mul_right hmul_le hd

/-- Signed 64-bit magic-multiplier plan mirroring `X64MagicS64`. -/
structure MagicS64Plan where
  divisor : Int   -- `2 ≤ |divisor| ≤ 2^63 - 1`
  magic   : Int   -- signed 64-bit stored multiplier `m_s ∈ [MIN_I64, MAX_I64]`
  shift   : Nat   -- `s = p - 64` (`0 ≤ s ≤ 62`)
  adj     : Int   -- `-1`, `0`, or `1`
  deriving DecidableEq, Repr

/-- True signed effective multiplier `M_true = m_s + adj * 2^64`. -/
def MagicS64Plan.effectiveMagic (p : MagicS64Plan) : Int :=
  p.magic + p.adj * (TWO64 : Int)

/-- Exact hardware evaluator mirroring `x64_eval_magic_sdiv64` in `x64_magic_divmod64.zed`. -/
def evalMagicSdiv64 (x : Int) (p : MagicS64Plan) : Int :=
  let h0 := smulh64 x p.magic
  let h1 := h0 + p.adj * x
  let h2 := sar h1 p.shift
  h2 + signBit h2

/-- Exact hardware evaluator mirroring `x64_eval_magic_smod64`. -/
def evalMagicSmod64 (x : Int) (p : MagicS64Plan) : Int :=
  x - evalMagicSdiv64 x p * p.divisor

/-- Soundness predicate for a 64-bit signed magic-multiplier plan (Hacker's Delight Fig. 10-1). -/
def MagicS64Plan.Sound (p : MagicS64Plan) : Prop :=
  let ad := p.divisor.natAbs
  let mpos := p.effectiveMagic.natAbs
  let powP := 2 ^ (64 + p.shift)
  validSignedDivisor p.divisor ∧
  isI64 p.magic ∧
  (p.adj = -1 ∨ p.adj = 0 ∨ p.adj = 1) ∧
  (0 < p.divisor → p.effectiveMagic = (mpos : Int)) ∧
  (p.divisor < 0 → p.effectiveMagic = -(mpos : Int)) ∧
  0 < mpos ∧ mpos < TWO64 ∧
  powP < mpos * ad ∧
  (∀ u : Nat, u ≤ TWO63 - 1 → (mpos * ad - powP) * u < powP * (ad - u % ad)) ∧
  (0 < p.divisor → (mpos * ad - powP) * TWO63 ≤ powP * (ad - TWO63 % ad)) ∧
  (p.divisor < 0 → (mpos * ad - powP) * TWO63 < powP * (ad - TWO63 % ad))

/-- Proves that the intermediate `h1 = smulh64 x m_s + adj * x` equals
    `Int.ediv (x * M_true) (2^64)` AND NEVER overflows signed 64-bit `Int64`! -/
theorem sdiv64_h1_exact_and_no_overflow {p : MagicS64Plan} (hp : p.Sound) {x : Int} (hx : isI64 x) :
    let h1 := smulh64 x p.magic + p.adj * x
    h1 = Int.ediv (x * p.effectiveMagic) (TWO64 : Int) ∧ isI64 h1 := by
  rcases hp with ⟨_, _, _, _, _, _, hm_lt, _, _, _, _⟩
  have h264_pos : (0 : Int) < (TWO64 : Int) := by decide
  have heq : smulh64 x p.magic + p.adj * x = Int.ediv (x * p.effectiveMagic) (TWO64 : Int) := by
    unfold smulh64 MagicS64Plan.effectiveMagic
    have hmul : x * (p.magic + p.adj * (TWO64 : Int)) =
        x * p.magic + (p.adj * x) * (TWO64 : Int) := by
      rw [Int.mul_add]
      have : x * (p.adj * (TWO64 : Int)) = (p.adj * x) * (TWO64 : Int) := by
        rw [← Int.mul_assoc, Int.mul_comm x p.adj]
      rw [this]
    rw [hmul, int_ediv_add_mul_right (x * p.magic) (p.adj * x) h264_pos]
  refine ⟨heq, ?_⟩
  rw [heq]
  unfold isI64 MIN_I64 MAX_I64 at hx ⊢
  have habs_lt : (x * p.effectiveMagic).natAbs < TWO63 * TWO64 := by
    have h1 : x.natAbs ≤ TWO63 := by omega
    have h2 : p.effectiveMagic.natAbs ≤ TWO64 - 1 := by omega
    have h3 : (x * p.effectiveMagic).natAbs = x.natAbs * p.effectiveMagic.natAbs :=
      Int.natAbs_mul x p.effectiveMagic
    have h4 : x.natAbs * p.effectiveMagic.natAbs ≤ TWO63 * (TWO64 - 1) :=
      Nat.mul_le_mul h1 h2
    have h5 : TWO63 * (TWO64 - 1) < TWO63 * TWO64 := by decide
    omega
  have hprod_cast : ((TWO63 * TWO64 : Nat) : Int) = (TWO63 : Int) * (TWO64 : Int) := rfl
  have hlo : (-(TWO63 : Int)) * (TWO64 : Int) ≤ x * p.effectiveMagic := by
    rw [Int.neg_mul]
    have : -(((TWO63 * TWO64 : Nat) : Int)) ≤ x * p.effectiveMagic := by omega
    rw [hprod_cast] at this
    exact this
  have hhi : x * p.effectiveMagic < (TWO63 : Int) * (TWO64 : Int) := by
    have : x * p.effectiveMagic < ((TWO63 * TWO64 : Nat) : Int) := by omega
    rw [hprod_cast] at this
    exact this
  have hq_lo : -(TWO63 : Int) ≤ Int.ediv (x * p.effectiveMagic) (TWO64 : Int) := by
    have hdm : (TWO64 : Int) * Int.ediv (x * p.effectiveMagic) (TWO64 : Int) +
        Int.emod (x * p.effectiveMagic) (TWO64 : Int) = x * p.effectiveMagic :=
      Int.mul_ediv_add_emod (x * p.effectiveMagic) (TWO64 : Int)
    have hrem_lt : Int.emod (x * p.effectiveMagic) (TWO64 : Int) < (TWO64 : Int) :=
      Int.emod_lt_of_pos (x * p.effectiveMagic) h264_pos
    by_cases hlt : Int.ediv (x * p.effectiveMagic) (TWO64 : Int) < -(TWO63 : Int)
    · have hstep : Int.ediv (x * p.effectiveMagic) (TWO64 : Int) + 1 ≤ -(TWO63 : Int) := by omega
      have hm := Int.mul_le_mul_of_nonneg_right hstep (by omega : (0 : Int) ≤ (TWO64 : Int))
      rw [Int.add_mul, Int.one_mul, Int.mul_comm (Int.ediv _ _) (TWO64 : Int)] at hm
      omega
    · omega
  have hq_hi : Int.ediv (x * p.effectiveMagic) (TWO64 : Int) ≤ (TWO63 : Int) - 1 := by
    have hdm : (TWO64 : Int) * Int.ediv (x * p.effectiveMagic) (TWO64 : Int) +
        Int.emod (x * p.effectiveMagic) (TWO64 : Int) = x * p.effectiveMagic :=
      Int.mul_ediv_add_emod (x * p.effectiveMagic) (TWO64 : Int)
    have hrem_nn : 0 ≤ Int.emod (x * p.effectiveMagic) (TWO64 : Int) :=
      Int.emod_nonneg (x * p.effectiveMagic) (by omega)
    by_cases hgt : (TWO63 : Int) - 1 < Int.ediv (x * p.effectiveMagic) (TWO64 : Int)
    · have hstep : (TWO63 : Int) ≤ Int.ediv (x * p.effectiveMagic) (TWO64 : Int) := by omega
      have hm := Int.mul_le_mul_of_nonneg_right hstep (by omega : (0 : Int) ≤ (TWO64 : Int))
      rw [Int.mul_comm (Int.ediv _ _) (TWO64 : Int)] at hm
      omega
    · omega
  exact ⟨hq_lo, hq_hi⟩

/-- Helper: `h2 = Int.ediv (x * M_true) (2^(64 + s))`. -/
theorem sdiv64_h2_eq {p : MagicS64Plan} (hp : p.Sound) {x : Int} (hx : isI64 x) :
    sar (smulh64 x p.magic + p.adj * x) p.shift =
      Int.ediv (x * p.effectiveMagic) ((2 ^ (64 + p.shift) : Nat) : Int) := by
  have h1 := (sdiv64_h1_exact_and_no_overflow hp hx).1
  unfold sar
  rw [h1]
  have h264 : (0 : Int) < (TWO64 : Int) := by decide
  have h2s : (0 : Int) < ((2 ^ p.shift : Nat) : Int) := by
    have := Nat.pow_pos (n := p.shift) (by decide : 0 < 2)
    omega
  rw [int_ediv_ediv_pos (x * p.effectiveMagic) h264 h2s]
  have hpow : (TWO64 : Int) * ((2 ^ p.shift : Nat) : Int) = ((2 ^ (64 + p.shift) : Nat) : Int) := by
    unfold TWO64
    rw [Nat.pow_add]
    rfl
  rw [hpow]

theorem signBit_ofNat (n : Nat) : signBit (n : Int) = 0 := by
  unfold signBit
  have h : ¬ ((n : Int) < 0) := by omega
  simp [h]

theorem signBit_neg_of_neg {a : Int} (ha : a < 0) : signBit a = 1 := by
  unfold signBit
  simp [ha]

/-- Main Signed 64-Bit Magic Division Exactness Theorem:
    For EVERY sound `MagicS64Plan` (`2 ≤ |d| ≤ 2^63 - 1`) and EVERY signed 64-bit
    dividend `x ∈ [-2^63, 2^63 - 1]`, `evalMagicSdiv64 x p = Int.tdiv x p.divisor`! -/
theorem evalMagicSdiv64_sound {p : MagicS64Plan} (hp : p.Sound) :
    ∀ x : Int, isI64 x → evalMagicSdiv64 x p = Int.tdiv x p.divisor := by
  intro x hx
  have hh2 := sdiv64_h2_eq hp hx
  unfold evalMagicSdiv64
  change sar (smulh64 x p.magic + p.adj * x) p.shift +
      signBit (sar (smulh64 x p.magic + p.adj * x) p.shift) = Int.tdiv x p.divisor
  rw [hh2]
  rcases hp with ⟨⟨had2, _⟩, _, _, hposM, hnegM, hm_pos, _, hstrict, herr_u, herr_pos_min, herr_neg_min⟩
  have had0 : 0 < p.divisor.natAbs := by omega
  have hpowP_pos : 0 < 2 ^ (64 + p.shift) := Nat.pow_pos (by decide : 0 < 2)
  by_cases hd_pos : 0 < p.divisor
  · -- Case 1: `d > 0`
    have hd_eq : p.divisor = (p.divisor.natAbs : Int) := by omega
    have hM_eq : p.effectiveMagic = (p.effectiveMagic.natAbs : Int) := hposM hd_pos
    rw [hd_eq, hM_eq]
    by_cases hx_nn : 0 ≤ x
    · -- Subcase 1a: `d > 0, x ≥ 0`
      have hx_eq : x = (x.natAbs : Int) := by omega
      have hu_le : x.natAbs ≤ TWO63 - 1 := by
        unfold isI64 MAX_I64 at hx; omega
      rw [hx_eq]
      have hmul_eq : (x.natAbs : Int) * (p.effectiveMagic.natAbs : Int) =
          ((x.natAbs * p.effectiveMagic.natAbs : Nat) : Int) := rfl
      rw [hmul_eq, int_ediv_ofNat_ofNat, int_tdiv_ofNat_ofNat, signBit_ofNat, Int.add_zero]
      have hnat : (p.effectiveMagic.natAbs * x.natAbs) / (2 ^ (64 + p.shift)) =
          x.natAbs / p.divisor.natAbs :=
        magic_udiv_core had0 (Nat.le_of_lt hstrict) (herr_u x.natAbs hu_le)
      rw [Nat.mul_comm x.natAbs p.effectiveMagic.natAbs, hnat]
    · -- Subcase 1b: `d > 0, x < 0`
      have hx_eq : x = -(x.natAbs : Int) := by omega
      have hu_ge1 : 1 ≤ x.natAbs := by omega
      have hu_le : x.natAbs ≤ TWO63 := by
        unfold isI64 MIN_I64 at hx; omega
      rw [hx_eq]
      have hmul_eq : -(x.natAbs : Int) * (p.effectiveMagic.natAbs : Int) =
          -((x.natAbs * p.effectiveMagic.natAbs : Nat) : Int) := by
        rw [Int.neg_mul]; rfl
      rw [hmul_eq, int_tdiv_neg_ofNat]
      have huM_pos : 1 ≤ x.natAbs * p.effectiveMagic.natAbs := Nat.mul_pos hu_ge1 hm_pos
      have hneg_ediv : Int.ediv (-((x.natAbs * p.effectiveMagic.natAbs : Nat) : Int))
          ((2 ^ (64 + p.shift) : Nat) : Int) < 0 := by
        rw [int_ediv_neg_ofNat huM_pos hpowP_pos]
        have hnn : (0 : Int) ≤ (((x.natAbs * p.effectiveMagic.natAbs - 1) / 2 ^ (64 + p.shift) : Nat) : Int) :=
          Int.natCast_nonneg _
        omega
      rw [signBit_neg_of_neg hneg_ediv]
      have herr_case : (p.effectiveMagic.natAbs * p.divisor.natAbs - 2 ^ (64 + p.shift)) * x.natAbs ≤
          2 ^ (64 + p.shift) * (p.divisor.natAbs - x.natAbs % p.divisor.natAbs) := by
        by_cases hu_max : x.natAbs = TWO63
        · rw [hu_max]; exact herr_pos_min hd_pos
        · exact Nat.le_of_lt (herr_u x.natAbs (by omega))
      exact magic_sdiv_neg_core had0 hu_ge1 hstrict herr_case
  · -- Case 2: `d < 0`
    have hd_neg : p.divisor < 0 := by omega
    have hd_eq : p.divisor = -(p.divisor.natAbs : Int) := by omega
    have hM_eq : p.effectiveMagic = -(p.effectiveMagic.natAbs : Int) := hnegM hd_neg
    rw [hd_eq, hM_eq]
    by_cases hx_nn : 0 ≤ x
    · -- Subcase 2a: `d < 0, x ≥ 0`
      have hx_eq : x = (x.natAbs : Int) := by omega
      have hu_le : x.natAbs ≤ TWO63 - 1 := by
        unfold isI64 MAX_I64 at hx; omega
      rw [hx_eq]
      by_cases hu0 : x.natAbs = 0
      · rw [hu0]
        change Int.ediv ((0 : Int) * -(p.effectiveMagic.natAbs : Int)) ((2 ^ (64 + p.shift) : Nat) : Int) +
            signBit (Int.ediv ((0 : Int) * -(p.effectiveMagic.natAbs : Int)) ((2 ^ (64 + p.shift) : Nat) : Int)) =
            Int.tdiv (0 : Int) (-(p.divisor.natAbs : Int))
        have hsb0 : signBit 0 = 0 := by decide
        rw [Int.zero_mul, int_zero_ediv, hsb0, Int.add_zero]
        change (0 : Int) = Int.tdiv ((0 : Nat) : Int) (-(p.divisor.natAbs : Int))
        rw [int_tdiv_ofNat_neg]
        simp
      · have hu_ge1 : 1 ≤ x.natAbs := by omega
        have hmul_eq : (x.natAbs : Int) * -(p.effectiveMagic.natAbs : Int) =
            -((x.natAbs * p.effectiveMagic.natAbs : Nat) : Int) := by
          rw [Int.mul_neg]; rfl
        rw [hmul_eq, int_tdiv_ofNat_neg]
        have huM_pos : 1 ≤ x.natAbs * p.effectiveMagic.natAbs := Nat.mul_pos hu_ge1 hm_pos
        have hneg_ediv : Int.ediv (-((x.natAbs * p.effectiveMagic.natAbs : Nat) : Int))
            ((2 ^ (64 + p.shift) : Nat) : Int) < 0 := by
          rw [int_ediv_neg_ofNat huM_pos hpowP_pos]
          have hnn : (0 : Int) ≤ (((x.natAbs * p.effectiveMagic.natAbs - 1) / 2 ^ (64 + p.shift) : Nat) : Int) :=
            Int.natCast_nonneg _
          omega
        rw [signBit_neg_of_neg hneg_ediv]
        exact magic_sdiv_neg_core had0 hu_ge1 hstrict (Nat.le_of_lt (herr_u x.natAbs hu_le))
    · -- Subcase 2b: `d < 0, x < 0`
      have hx_eq : x = -(x.natAbs : Int) := by omega
      have hu_le : x.natAbs ≤ TWO63 := by
        unfold isI64 MIN_I64 at hx; omega
      rw [hx_eq]
      have hmul_eq : -(x.natAbs : Int) * -(p.effectiveMagic.natAbs : Int) =
          ((x.natAbs * p.effectiveMagic.natAbs : Nat) : Int) := by
        rw [Int.neg_mul_neg]; rfl
      rw [hmul_eq, int_ediv_ofNat_ofNat, int_tdiv_neg_neg, signBit_ofNat, Int.add_zero]
      have herr_case : (p.effectiveMagic.natAbs * p.divisor.natAbs - 2 ^ (64 + p.shift)) * x.natAbs <
          2 ^ (64 + p.shift) * (p.divisor.natAbs - x.natAbs % p.divisor.natAbs) := by
        by_cases hu_max : x.natAbs = TWO63
        · rw [hu_max]; exact herr_neg_min hd_neg
        · exact herr_u x.natAbs (by omega)
      have hnat : (p.effectiveMagic.natAbs * x.natAbs) / (2 ^ (64 + p.shift)) =
          x.natAbs / p.divisor.natAbs :=
        magic_udiv_core had0 (Nat.le_of_lt hstrict) herr_case
      rw [Nat.mul_comm x.natAbs p.effectiveMagic.natAbs, hnat]

/-- Main Signed 64-Bit Magic Modulo Exactness & Non-Overflow Theorem:
    For EVERY sound `MagicS64Plan` and EVERY `x ∈ [-2^63, 2^63 - 1]`,
    `evalMagicSmod64 x p = Int.tmod x p.divisor`, AND both `q * d` and `x - q * d`
    stay strictly within signed 64-bit `Int64` bounds (zero wraparound)! -/
theorem evalMagicSmod64_sound {p : MagicS64Plan} (hp : p.Sound) :
    ∀ x : Int, isI64 x →
      evalMagicSmod64 x p = Int.tmod x p.divisor ∧
      isI64 (evalMagicSdiv64 x p * p.divisor) ∧
      isI64 (evalMagicSmod64 x p) := by
  intro x hx
  have hq : evalMagicSdiv64 x p = Int.tdiv x p.divisor := evalMagicSdiv64_sound hp x hx
  unfold evalMagicSmod64
  rw [hq]
  have hident : p.divisor * Int.tdiv x p.divisor + Int.tmod x p.divisor = x :=
    Int.mul_tdiv_add_tmod x p.divisor
  have hcomm : Int.tdiv x p.divisor * p.divisor = p.divisor * Int.tdiv x p.divisor :=
    Int.mul_comm _ _
  have hmod_eq : x - Int.tdiv x p.divisor * p.divisor = Int.tmod x p.divisor := by omega
  have hqd_abs : (Int.tdiv x p.divisor * p.divisor).natAbs ≤ x.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_tdiv]
    exact Nat.div_mul_le_self x.natAbs p.divisor.natAbs
  have hqd_i64 : isI64 (Int.tdiv x p.divisor * p.divisor) := by
    unfold isI64 MIN_I64 MAX_I64 at hx ⊢
    by_cases hx_nn : 0 ≤ x
    · have hx_le : x.natAbs ≤ TWO63 - 1 := by omega
      omega
    · have hqd_nonpos : Int.tdiv x p.divisor * p.divisor ≤ 0 := by
        have hx_eq : x = -(x.natAbs : Int) := by omega
        rw [hx_eq]
        by_cases hd_pos : 0 < p.divisor
        · have hd_eq : p.divisor = (p.divisor.natAbs : Int) := by omega
          rw [hd_eq, int_tdiv_neg_ofNat, Int.neg_mul]
          have hnn : (0 : Int) ≤ (((x.natAbs / p.divisor.natAbs : Nat) : Int)) * (p.divisor.natAbs : Int) :=
            Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          omega
        · have hd_eq : p.divisor = -(p.divisor.natAbs : Int) := by omega
          rw [hd_eq, int_tdiv_neg_neg, Int.mul_neg]
          have hnn : (0 : Int) ≤ (((x.natAbs / p.divisor.natAbs : Nat) : Int)) * (p.divisor.natAbs : Int) :=
            Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          omega
      omega
  have hrem_i64 : isI64 (Int.tmod x p.divisor) := by
    unfold isI64 MIN_I64 MAX_I64 at hx ⊢
    have had_le : p.divisor.natAbs ≤ TWO63 - 1 := hp.1.2
    have had0 : 0 < p.divisor.natAbs := by have := hp.1.1; omega
    have hlt : (Int.tmod x p.divisor).natAbs < p.divisor.natAbs := by
      rw [Int.natAbs_tmod]
      exact Nat.mod_lt x.natAbs had0
    omega
  exact ⟨hmod_eq, hqd_i64, by rw [hmod_eq]; exact hrem_i64⟩

/-- Non-Negative Fast Path (`x64_emit_magic_sdivmod64` with `is_nn = true`):
    When `0 ≤ x ≤ 2^63 - 1`, using unsigned `umulh64 x m / 2^s` (and negating iff `d < 0`)
    matches `Int.tdiv x d` and `x - (x / |d|) * |d| = Int.tmod x d`. -/
theorem evalMagicSdiv64_nn_fast_sound {d m s : Nat} (hd : 2 ≤ d)
    (_hm_lt : m < TWO64)
    (hlo : 2 ^ (64 + s) ≤ m * d)
    (herr : (m * d - 2 ^ (64 + s)) * (TWO63 - 1) < 2 ^ (64 + s))
    (x : Nat) (hx : x ≤ TWO63 - 1) :
    let q := shrU (umulh64 x m) s
    (q : Int) = Int.tdiv (x : Int) (d : Int) ∧
    -(q : Int) = Int.tdiv (x : Int) (-(d : Int)) ∧
    ((x - q * d : Nat) : Int) = Int.tmod (x : Int) (d : Int) ∧
    ((x - q * d : Nat) : Int) = Int.tmod (x : Int) (-(d : Int)) := by
  have hd0 : 0 < d := by omega
  have hcore := magic_udiv_forall_le hd0 hlo herr x hx
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul] at hcore
  have hq : shrU (umulh64 x m) s = x / d := by
    unfold shrU umulh64 TWO64
    rw [Nat.mul_comm]
    exact hcore
  have hdm : d * (x / d) + x % d = x := Nat.div_add_mod x d
  have hcomm : (x / d) * d = d * (x / d) := Nat.mul_comm _ _
  have hsub : x - (x / d) * d = x % d := by omega
  have htmod_pos : Int.tmod (x : Int) (d : Int) = ((x % d : Nat) : Int) := rfl
  have htmod_neg : Int.tmod (x : Int) (-(d : Int)) = ((x % d : Nat) : Int) := by
    have h1 := Int.mul_tdiv_add_tmod (x : Int) (-(d : Int))
    rw [int_tdiv_ofNat_neg] at h1
    have h3 : -(d : Int) * -(((x / d : Nat) : Int)) = ((d * (x / d) : Nat) : Int) := by
      rw [Int.neg_mul_neg]; rfl
    rw [h3] at h1
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hq, int_tdiv_ofNat_ofNat]
  · rw [hq, int_tdiv_ofNat_neg]
  · rw [hq, hsub, htmod_pos]
  · rw [hq, hsub, htmod_neg]

-- ============================================================================
-- Section 4: Universal Existence & Inductive Iterative-Planner Invariants
-- ============================================================================

/-- Finds the minimal `s` (`1 ≤ s ≤ 63`) with `2^(s-1) < d ≤ 2^s` for `2 ≤ d ≤ 2^63 - 1`. -/
def ceilLog2Bound (d : Nat) : Nat :=
  let l := Nat.log2 d
  if 2 ^ l = d then l else l + 1

theorem ceilLog2Bound_spec {d : Nat} (hd2 : 2 ≤ d) (hd_hi : d ≤ TWO63 - 1) :
    1 ≤ ceilLog2Bound d ∧ ceilLog2Bound d ≤ 63 ∧
    2 ^ (ceilLog2Bound d - 1) < d ∧ d ≤ 2 ^ ceilLog2Bound d := by
  have hd0 : d ≠ 0 := by omega
  have hle : 2 ^ Nat.log2 d ≤ d := Nat.log2_self_le hd0
  have hlt : d < 2 ^ (Nat.log2 d + 1) := (Nat.log2_lt hd0).mp (Nat.lt_succ_self _)
  have hl_ge1 : 1 ≤ Nat.log2 d := by
    match h : Nat.log2 d with
    | 0 => rw [h] at hlt; omega
    | k + 1 => omega
  have hl_le62 : Nat.log2 d ≤ 62 := by
    match Nat.lt_or_ge 62 (Nat.log2 d) with
    | Or.inr h => exact h
    | Or.inl hgt =>
      have h63 : 63 ≤ Nat.log2 d := by omega
      have hpow : 2 ^ 63 ≤ 2 ^ Nat.log2 d := Nat.pow_le_pow_right (by decide : 0 < 2) h63
      unfold TWO63 at hd_hi
      omega
  unfold ceilLog2Bound
  by_cases heq : 2 ^ Nat.log2 d = d
  · simp only [heq, ↓reduceIte]
    refine ⟨hl_ge1, by omega, ?_, by omega⟩
    have hlt_prev : 2 ^ (Nat.log2 d - 1) < 2 ^ Nat.log2 d :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    omega
  · simp only [heq, ↓reduceIte]
    have hsub : Nat.log2 d + 1 - 1 = Nat.log2 d := by omega
    rw [hsub]
    refine ⟨by omega, by omega, by omega, by omega⟩

/-- Universal Existence Theorem (Unsigned 64-Bit):
    For EVERY `2 ≤ d ≤ 2^63 - 1`, there EXISTS a valid `MagicU64Plan` satisfying
    `MagicU64Plan.Sound` (hence exact for all `0 ≤ x < 2^64`). -/
theorem exists_sound_magicU64Plan {d : Nat} (hd2 : 2 ≤ d) (hd_hi : d ≤ TWO63 - 1) :
    ∃ p : MagicU64Plan, p.divisor = d ∧ p.Sound := by
  rcases ceilLog2Bound_spec hd2 hd_hi with ⟨hs1, hs63, hpow_lo, hpow_hi⟩
  generalize hs_eq : ceilLog2Bound d = s at hs1 hs63 hpow_lo hpow_hi
  have hd0 : 0 < d := by omega
  have hdm : d * ((2 ^ (64 + s)) / d) + (2 ^ (64 + s)) % d = 2 ^ (64 + s) :=
    Nat.div_add_mod (2 ^ (64 + s)) d
  have hmod_lt : (2 ^ (64 + s)) % d < d := Nat.mod_lt _ hd0
  generalize hM_eq : (2 ^ (64 + s)) / d + 1 = M
  have hM_mul : M * d = d * ((2 ^ (64 + s)) / d) + d := by
    rw [← hM_eq, Nat.add_mul, Nat.one_mul, Nat.mul_comm _ d]
  have hM_lo : 2 ^ (64 + s) ≤ M * d := by omega
  have hM_err_le_d : M * d - 2 ^ (64 + s) ≤ d := by omega
  have hM_lt_two65 : M < 2 * TWO64 := by
    have hpow_eq : 2 ^ (64 + s) = 2 * TWO64 * 2 ^ (s - 1) := by
      have : 64 + s = 1 + 64 + (s - 1) := by omega
      rw [this, Nat.pow_add, Nat.pow_add, Nat.pow_one]
      rfl
    have hsmall : 2 ^ (s - 1) + 1 < 2 * TWO64 := by
      have : 2 ^ (s - 1) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      unfold TWO64
      omega
    have hprod : 2 ^ (64 + s) < (2 * TWO64 - 1) * d := by
      have hd_ge : 2 ^ (s - 1) + 1 ≤ d := by omega
      have h1 : (2 * TWO64 - 1) * (2 ^ (s - 1) + 1) ≤ (2 * TWO64 - 1) * d :=
        Nat.mul_le_mul_left _ hd_ge
      have h2 : (2 * TWO64 - 1) * (2 ^ (s - 1) + 1) + (2 ^ (s - 1) + 1) =
          2 * TWO64 * (2 ^ (s - 1) + 1) := by
        have hpos : 1 ≤ 2 * TWO64 := by decide
        have := Nat.sub_mul (2 * TWO64) 1 (2 ^ (s - 1) + 1)
        rw [Nat.one_mul] at this
        have hle : 2 ^ (s - 1) + 1 ≤ 2 * TWO64 * (2 ^ (s - 1) + 1) :=
          Nat.le_mul_of_pos_left _ (by decide)
        omega
      have h3 : 2 * TWO64 * (2 ^ (s - 1) + 1) = 2 * TWO64 * 2 ^ (s - 1) + 2 * TWO64 := by
        rw [Nat.mul_add, Nat.mul_one]
      omega
    have hdiv_lt : (2 ^ (64 + s)) / d < 2 * TWO64 - 1 := by
      match Nat.lt_or_ge ((2 ^ (64 + s)) / d) (2 * TWO64 - 1) with
      | Or.inl h => exact h
      | Or.inr h1 =>
        have h2 : (2 * TWO64 - 1) * d ≤ ((2 ^ (64 + s)) / d) * d := Nat.mul_le_mul_right d h1
        have h3 : ((2 ^ (64 + s)) / d) * d ≤ 2 ^ (64 + s) := Nat.div_mul_le_self _ d
        omega
    rw [← hM_eq]
    unfold TWO64 at hdiv_lt ⊢
    omega
  have herr_nc : (M * d - 2 ^ (64 + s)) * (((TWO64) / d) * d - 1) < 2 ^ (64 + s) := by
    have hnc_le : ((TWO64) / d) * d - 1 ≤ TWO64 - 1 := by
      have : ((TWO64) / d) * d ≤ TWO64 := Nat.div_mul_le_self TWO64 d
      omega
    have h1 : (M * d - 2 ^ (64 + s)) * (((TWO64) / d) * d - 1) ≤ d * (TWO64 - 1) :=
      Nat.mul_le_mul hM_err_le_d hnc_le
    have h2 : d * (TWO64 - 1) ≤ 2 ^ s * (TWO64 - 1) := Nat.mul_le_mul_right _ hpow_hi
    have h3 : 2 ^ s * (TWO64 - 1) < 2 ^ (64 + s) := by
      rw [Nat.pow_add, Nat.mul_comm (2 ^ 64) (2 ^ s)]
      have h2s_pos : 0 < 2 ^ s := Nat.pow_pos (by decide : 0 < 2)
      have hlt : TWO64 - 1 < 2 ^ 64 := by decide
      exact Nat.mul_lt_mul_of_pos_left hlt h2s_pos
    omega
  by_cases hbig : TWO64 ≤ M
  · refine ⟨⟨d, M - TWO64, s, true⟩, rfl, ?_⟩
    unfold MagicU64Plan.Sound MagicU64Plan.effectiveMagic
    dsimp only
    have hsum : TWO64 + (M - TWO64) = M := by omega
    rw [hsum]
    exact ⟨hd2, hd_hi, by omega, fun _ => hs1, hM_lo, herr_nc⟩
  · refine ⟨⟨d, M, s, false⟩, rfl, ?_⟩
    unfold MagicU64Plan.Sound MagicU64Plan.effectiveMagic
    dsimp only
    exact ⟨hd2, hd_hi, by omega, fun h => Bool.noConfusion h, hM_lo, herr_nc⟩

/-- Universal Existence Theorem (Signed 64-Bit):
    For EVERY signed divisor `2 ≤ |d| ≤ 2^63 - 1`, there EXISTS a valid `MagicS64Plan`
    satisfying `MagicS64Plan.Sound` (hence exact for all `x ∈ [-2^63, 2^63 - 1]`). -/
theorem exists_sound_magicS64Plan {d : Int} (hd : validSignedDivisor d) :
    ∃ p : MagicS64Plan, p.divisor = d ∧ p.Sound := by
  have hd_lo : 2 ≤ d.natAbs := hd.1
  have hd_hi : d.natAbs ≤ TWO63 - 1 := hd.2
  rcases ceilLog2Bound_spec hd_lo hd_hi with ⟨hs1, hs63, hpow_lo, hpow_hi⟩
  generalize hs_eq : ceilLog2Bound d.natAbs = s at hs1 hs63 hpow_lo hpow_hi
  generalize had_eq : d.natAbs = ad at hd_lo hd_hi hpow_lo hpow_hi
  have had0 : 0 < ad := by omega
  generalize hsh_eq : s - 1 = sh
  have hpowP_eq : 64 + sh = 63 + s := by omega
  generalize hpowP_def : 2 ^ (64 + sh) = powP
  have hdm : ad * (powP / ad) + powP % ad = powP := Nat.div_add_mod powP ad
  have hmod_lt : powP % ad < ad := Nat.mod_lt powP had0
  generalize hmpos_def : powP / ad + 1 = mpos
  have hmpos_mul : mpos * ad = ad * (powP / ad) + ad := by
    rw [← hmpos_def, Nat.add_mul, Nat.one_mul, Nat.mul_comm _ ad]
  have hstrict : powP < mpos * ad := by omega
  have herr_le_ad : mpos * ad - powP ≤ ad := by omega
  have hmpos_pos : 0 < mpos := by rw [← hmpos_def]; exact Nat.succ_pos _
  have hmpos_lt_two64 : mpos < TWO64 := by
    have hpow_split : powP = TWO64 * 2 ^ sh := by
      rw [← hpowP_def, Nat.pow_add]; rfl
    have hsmall : 2 ^ sh + 1 < TWO64 := by
      have : 2 ^ sh ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      unfold TWO64
      omega
    have hprod : powP < (TWO64 - 1) * ad := by
      have had_ge : 2 ^ sh + 1 ≤ ad := by rw [← hsh_eq]; omega
      have h1 : (TWO64 - 1) * (2 ^ sh + 1) ≤ (TWO64 - 1) * ad :=
        Nat.mul_le_mul_left _ had_ge
      have h2 : (TWO64 - 1) * (2 ^ sh + 1) + (2 ^ sh + 1) = TWO64 * (2 ^ sh + 1) := by
        have := Nat.sub_mul TWO64 1 (2 ^ sh + 1)
        rw [Nat.one_mul] at this
        have hle : 2 ^ sh + 1 ≤ TWO64 * (2 ^ sh + 1) := Nat.le_mul_of_pos_left _ (by decide)
        omega
      have h3 : TWO64 * (2 ^ sh + 1) = TWO64 * 2 ^ sh + TWO64 := by
        rw [Nat.mul_add, Nat.mul_one]
      omega
    have hdiv_lt : powP / ad < TWO64 - 1 := by
      match Nat.lt_or_ge (powP / ad) (TWO64 - 1) with
      | Or.inl h => exact h
      | Or.inr h1 =>
        have h2 : (TWO64 - 1) * ad ≤ (powP / ad) * ad := Nat.mul_le_mul_right ad h1
        have h3 : (powP / ad) * ad ≤ powP := Nat.div_mul_le_self powP ad
        omega
    omega
  have h2s_two63 : 2 ^ s * TWO63 = powP := by
    rw [← hpowP_def, hpowP_eq, Nat.pow_add, Nat.mul_comm]; rfl
  have herr_u : ∀ u : Nat, u ≤ TWO63 - 1 → (mpos * ad - powP) * u < powP * (ad - u % ad) := by
    intro u hu
    have h1 : (mpos * ad - powP) * u ≤ 2 ^ s * (TWO63 - 1) :=
      Nat.mul_le_mul (Nat.le_trans herr_le_ad hpow_hi) hu
    have h2 : 2 ^ s * (TWO63 - 1) < powP := by
      rw [← h2s_two63]
      have h2s_pos : 0 < 2 ^ s := Nat.pow_pos (by decide : 0 < 2)
      have hlt : TWO63 - 1 < TWO63 := by decide
      exact Nat.mul_lt_mul_of_pos_left hlt h2s_pos
    have h3 : 1 ≤ ad - u % ad := by
      have := Nat.mod_lt u had0
      omega
    have h4 : powP ≤ powP * (ad - u % ad) := by
      calc powP = powP * 1 := (Nat.mul_one _).symm
        _ ≤ powP * (ad - u % ad) := Nat.mul_le_mul_left _ h3
    omega
  have herr_263_le : (mpos * ad - powP) * TWO63 ≤ powP * (ad - TWO63 % ad) := by
    have h1 : (mpos * ad - powP) * TWO63 ≤ 2 ^ s * TWO63 :=
      Nat.mul_le_mul_right TWO63 (Nat.le_trans herr_le_ad hpow_hi)
    have h3 : 1 ≤ ad - TWO63 % ad := by
      have := Nat.mod_lt TWO63 had0
      omega
    have h4 : powP ≤ powP * (ad - TWO63 % ad) := by
      calc powP = powP * 1 := (Nat.mul_one _).symm
        _ ≤ powP * (ad - TWO63 % ad) := Nat.mul_le_mul_left _ h3
    omega
  have herr_263_lt : (mpos * ad - powP) * TWO63 < powP * (ad - TWO63 % ad) := by
    by_cases hpow_eq_ad : ad = 2 ^ s
    · have hs62 : s ≤ 62 := by
        match Nat.lt_or_ge 62 s with
        | Or.inr h => exact h
        | Or.inl hgt =>
          have hs63' : s = 63 := by omega
          rw [hs63'] at hpow_eq_ad
          unfold TWO63 at hd_hi
          omega
      have hdvd : ad ∣ TWO63 := by
        rw [hpow_eq_ad]
        refine ⟨2 ^ (63 - s), ?_⟩
        unfold TWO63
        rw [← Nat.pow_add]
        have : s + (63 - s) = 63 := by omega
        rw [this]
      have hmod0 : TWO63 % ad = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have h1 : (mpos * ad - powP) * TWO63 ≤ powP := by
        have ha : (mpos * ad - powP) * TWO63 ≤ 2 ^ s * TWO63 :=
          Nat.mul_le_mul_right TWO63 (Nat.le_trans herr_le_ad hpow_hi)
        omega
      have hpowP_pos : 0 < powP := by
        rw [← hpowP_def]; exact Nat.pow_pos (by decide : 0 < 2)
      have h2 : powP < powP * 2 := by omega
      have h3 : powP * 2 ≤ powP * (ad - TWO63 % ad) := by
        rw [hmod0, Nat.sub_zero]
        exact Nat.mul_le_mul_left powP hd_lo
      omega
    · have had_lt : ad < 2 ^ s := by omega
      have h1 : (mpos * ad - powP) * TWO63 ≤ ad * TWO63 :=
        Nat.mul_le_mul_right TWO63 herr_le_ad
      have h2 : ad * TWO63 < 2 ^ s * TWO63 := Nat.mul_lt_mul_of_pos_right had_lt two63_pos
      have h4 : 1 ≤ ad - TWO63 % ad := by
        have := Nat.mod_lt TWO63 had0
        omega
      have h5 : powP ≤ powP * (ad - TWO63 % ad) := by
        calc powP = powP * 1 := (Nat.mul_one _).symm
          _ ≤ powP * (ad - TWO63 % ad) := Nat.mul_le_mul_left _ h4
      omega
  -- Construct `(m_s, adj)` matching `x64_magic_sdiv64_plan` lines 120-122
  by_cases hd_pos : 0 < d
  · by_cases hbig : TWO63 ≤ mpos
    · refine ⟨⟨d, (mpos : Int) - (TWO64 : Int), sh, 1⟩, rfl, ?_⟩
      unfold MagicS64Plan.Sound MagicS64Plan.effectiveMagic
      dsimp only
      have hsimp : (mpos : Int) - (TWO64 : Int) + 1 * (TWO64 : Int) = (mpos : Int) := by omega
      rw [hsimp, Int.natAbs_natCast, had_eq, hpowP_def]
      refine ⟨hd, ?_, Or.inr (Or.inr rfl), fun _ => rfl, fun h => by omega,
        hmpos_pos, hmpos_lt_two64, hstrict, herr_u, fun _ => herr_263_le, fun h => by omega⟩
      unfold isI64 MIN_I64 MAX_I64; unfold TWO64 at hmpos_lt_two64 ⊢; unfold TWO63 at hbig ⊢; omega
    · refine ⟨⟨d, (mpos : Int), sh, 0⟩, rfl, ?_⟩
      unfold MagicS64Plan.Sound MagicS64Plan.effectiveMagic
      dsimp only
      have hsimp : (mpos : Int) + 0 * (TWO64 : Int) = (mpos : Int) := by omega
      rw [hsimp, Int.natAbs_natCast, had_eq, hpowP_def]
      refine ⟨hd, ?_, Or.inr (Or.inl rfl), fun _ => rfl, fun h => by omega,
        hmpos_pos, hmpos_lt_two64, hstrict, herr_u, fun _ => herr_263_le, fun h => by omega⟩
      unfold isI64 MIN_I64 MAX_I64; unfold TWO63 at hbig ⊢; omega
  · have hd_neg : d < 0 := by omega
    by_cases hbig : TWO63 < mpos
    · refine ⟨⟨d, (TWO64 : Int) - (mpos : Int), sh, -1⟩, rfl, ?_⟩
      unfold MagicS64Plan.Sound MagicS64Plan.effectiveMagic
      dsimp only
      have hsimp : (TWO64 : Int) - (mpos : Int) + -1 * (TWO64 : Int) = -(mpos : Int) := by omega
      rw [hsimp, Int.natAbs_neg, Int.natAbs_natCast, had_eq, hpowP_def]
      refine ⟨hd, ?_, Or.inl rfl, fun h => by omega, fun _ => rfl,
        hmpos_pos, hmpos_lt_two64, hstrict, herr_u, fun h => by omega, fun _ => herr_263_lt⟩
      unfold isI64 MIN_I64 MAX_I64; unfold TWO64 at hmpos_lt_two64 ⊢; unfold TWO63 at hbig ⊢; omega
    · refine ⟨⟨d, -(mpos : Int), sh, 0⟩, rfl, ?_⟩
      unfold MagicS64Plan.Sound MagicS64Plan.effectiveMagic
      dsimp only
      have hsimp : -(mpos : Int) + 0 * (TWO64 : Int) = -(mpos : Int) := by omega
      rw [hsimp, Int.natAbs_neg, Int.natAbs_natCast, had_eq, hpowP_def]
      refine ⟨hd, ?_, Or.inr (Or.inl rfl), fun h => by omega, fun _ => rfl,
        hmpos_pos, hmpos_lt_two64, hstrict, herr_u, fun h => by omega, fun _ => herr_263_lt⟩
      unfold isI64 MIN_I64 MAX_I64; unfold TWO63 at hbig ⊢; omega

/-- State of the Hacker's Delight Fig. 10-1 iterative doubling planner
    (`x64_magic_sdiv64_plan` lines 101-118). -/
structure PlannerState where
  p  : Nat
  q1 : Nat
  r1 : Nat
  q2 : Nat
  r2 : Nat
  deriving DecidableEq, Repr

/-- Exact quotient-remainder invariant maintained at every iteration of the planner. -/
def PlannerInv (anc ad : Nat) (st : PlannerState) : Prop :=
  st.q1 * anc + st.r1 = 2 ^ st.p ∧ st.r1 < anc ∧
  st.q2 * ad + st.r2 = 2 ^ st.p ∧ st.r2 < ad

/-- One doubling step of the Hacker's Delight planner (`p -> p + 1`). -/
def plannerStep (anc ad : Nat) (st : PlannerState) : PlannerState :=
  let (nq1, nr1) :=
    if st.r1 ≥ anc - st.r1 then (2 * st.q1 + 1, 2 * st.r1 - anc) else (2 * st.q1, 2 * st.r1)
  let (nq2, nr2) :=
    if st.r2 ≥ ad - st.r2 then (2 * st.q2 + 1, 2 * st.r2 - ad) else (2 * st.q2, 2 * st.r2)
  { p := st.p + 1, q1 := nq1, r1 := nr1, q2 := nq2, r2 := nr2 }

/-- Iterates `plannerStep` for `k` steps (structural recursion on `k : Nat`). -/
def plannerRun (anc ad : Nat) : Nat → PlannerState → PlannerState
  | 0, st => st
  | k + 1, st => plannerRun anc ad k (plannerStep anc ad st)

theorem plannerStep_preserves_inv {anc ad : Nat} {st : PlannerState}
    (hinv : PlannerInv anc ad st) :
    PlannerInv anc ad (plannerStep anc ad st) := by
  rcases hinv with ⟨hq1, hr1, hq2, hr2⟩
  unfold PlannerInv plannerStep
  have hpow : 2 ^ (st.p + 1) = 2 * 2 ^ st.p := by
    rw [Nat.pow_succ, Nat.mul_comm]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · split
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, hpow]; omega
    · rw [Nat.mul_assoc, hpow]; omega
  · split <;> omega
  · split
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, hpow]; omega
    · rw [Nat.mul_assoc, hpow]; omega
  · split <;> omega

/-- Inductive invariant theorem: for ALL `steps : Nat`, `plannerRun` preserves `PlannerInv`. -/
theorem plannerRun_preserves_inv {anc ad : Nat} (steps : Nat) :
    ∀ st : PlannerState, PlannerInv anc ad st → PlannerInv anc ad (plannerRun anc ad steps st) := by
  induction steps with
  | zero => intro st h; exact h
  | succ k ih =>
    intro st h
    exact ih (plannerStep anc ad st) (plannerStep_preserves_inv h)

/-- Planner Termination Implies Exact Magic Error Bound:
    When `PlannerInv anc ad st` holds and the loop exits (`¬(q1 < delta ∨ (q1 = delta ∧ r1 = 0))`
    where `delta = ad - r2`), choosing `M = q2 + 1` satisfies BOTH `2^p < M * ad` AND
    `(M * ad - 2^p) * anc < 2^p`! -/
theorem planner_exit_implies_magic_bound {anc ad : Nat} {st : PlannerState}
    (hinv : PlannerInv anc ad st)
    (hdone : ¬ (st.q1 < ad - st.r2 ∨ (st.q1 = ad - st.r2 ∧ st.r1 = 0))) :
    let M := st.q2 + 1
    2 ^ st.p < M * ad ∧ (M * ad - 2 ^ st.p) * anc < 2 ^ st.p := by
  rcases hinv with ⟨hq1, hr1, hq2, hr2⟩
  have hM : (st.q2 + 1) * ad = 2 ^ st.p + (ad - st.r2) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hstrict : 2 ^ st.p < (st.q2 + 1) * ad := by omega
  have herr_eq : (st.q2 + 1) * ad - 2 ^ st.p = ad - st.r2 := by omega
  refine ⟨hstrict, ?_⟩
  rw [herr_eq]
  by_cases hlt : ad - st.r2 < st.q1
  · have hstep : (ad - st.r2 + 1) * anc ≤ st.q1 * anc := Nat.mul_le_mul_right anc hlt
    rw [Nat.add_mul, Nat.one_mul] at hstep
    omega
  · have heq : st.q1 = ad - st.r2 := by omega
    have hr1_pos : 0 < st.r1 := by omega
    rw [heq] at hq1
    omega

-- ============================================================================
-- Section 5: Parity-Guarded Power-of-Two Arithmetic Right Shift (`sar`)
-- ============================================================================

/-- Main Parity-Guarded `sar` Exactness Theorem:
    For ALL signed integers `x : Int` (positive, zero, or negative!) and ALL shift
    amounts `k : Nat`, if `Int.emod x (2^k) = 0` (equivalently `(x & (2^k - 1)) == 0`),
    then arithmetic right shift `sar x k = Int.ediv x (2^k)` equals exact truncating
    division `Int.tdiv x (2^k)` AND `Int.tmod x (2^k) = 0`! -/
theorem parity_guarded_sar_exact (x : Int) (k : Nat)
    (hpar : Int.emod x ((2 ^ k : Nat) : Int) = 0) :
    sar x k = Int.tdiv x ((2 ^ k : Nat) : Int) ∧
    Int.tmod x ((2 ^ k : Nat) : Int) = 0 := by
  have hd_pos : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
  have hdm : ((2 ^ k : Nat) : Int) * Int.ediv x ((2 ^ k : Nat) : Int) +
      Int.emod x ((2 ^ k : Nat) : Int) = x := Int.mul_ediv_add_emod x ((2 ^ k : Nat) : Int)
  rw [hpar, Int.add_zero] at hdm
  generalize hq_def : Int.ediv x ((2 ^ k : Nat) : Int) = q at hdm
  have hx_eq : x = ((2 ^ k : Nat) : Int) * q := hdm.symm
  unfold sar
  rw [hq_def]
  have hqt : Int.tdiv (((2 ^ k : Nat) : Int) * q) ((2 ^ k : Nat) : Int) = q := by
    by_cases hq_nn : 0 ≤ q
    · have hq_eq : q = (q.natAbs : Int) := by omega
      rw [hq_eq]
      have : ((2 ^ k : Nat) : Int) * (q.natAbs : Int) = ((2 ^ k * q.natAbs : Nat) : Int) := rfl
      rw [this, int_tdiv_ofNat_ofNat, Nat.mul_div_right q.natAbs hd_pos]
    · have hq_eq : q = -(q.natAbs : Int) := by omega
      rw [hq_eq, Int.mul_neg]
      have : -(((2 ^ k : Nat) : Int) * (q.natAbs : Int)) = -((2 ^ k * q.natAbs : Nat) : Int) := rfl
      rw [this, int_tdiv_neg_ofNat, Nat.mul_div_right q.natAbs hd_pos]
  rw [hx_eq, hqt]
  have htm := Int.mul_tdiv_add_tmod (((2 ^ k : Nat) : Int) * q) ((2 ^ k : Nat) : Int)
  rw [hqt] at htm
  exact ⟨rfl, by omega⟩

/-- Divisibility equivalence: `Int.emod x (2^k) = 0 ↔ ∃ c : Int, x = c * 2^k`. -/
theorem emod_pow2_eq_zero_iff_dvd (x : Int) (k : Nat) :
    Int.emod x ((2 ^ k : Nat) : Int) = 0 ↔ ∃ c : Int, x = c * ((2 ^ k : Nat) : Int) := by
  constructor
  · intro h
    refine ⟨Int.ediv x ((2 ^ k : Nat) : Int), ?_⟩
    have hdm : ((2 ^ k : Nat) : Int) * Int.ediv x ((2 ^ k : Nat) : Int) +
        Int.emod x ((2 ^ k : Nat) : Int) = x := Int.mul_ediv_add_emod x ((2 ^ k : Nat) : Int)
    rw [h, Int.add_zero, Int.mul_comm] at hdm
    exact hdm.symm
  · rintro ⟨c, rfl⟩
    have hd_pos : (0 : Int) < ((2 ^ k : Nat) : Int) := by
      have := Nat.pow_pos (n := k) (by decide : 0 < 2)
      omega
    have h1 := int_ediv_add_mul_right 0 c hd_pos
    have hdm : ((2 ^ k : Nat) : Int) * Int.ediv (c * ((2 ^ k : Nat) : Int)) ((2 ^ k : Nat) : Int) +
        Int.emod (c * ((2 ^ k : Nat) : Int)) ((2 ^ k : Nat) : Int) = c * ((2 ^ k : Nat) : Int) :=
      Int.mul_ediv_add_emod (c * ((2 ^ k : Nat) : Int)) ((2 ^ k : Nat) : Int)
    rw [Int.zero_add] at h1
    rw [h1, int_zero_ediv, Int.zero_add, Int.mul_comm] at hdm
    omega

/-- Monotonicity of proven trailing-zero counts (`best = max kb kd ≥ k`):
    if `m ≥ k` and `2^m ∣ x`, then `2^k ∣ x` (so `sar x k = Int.tdiv x (2^k)`). -/
theorem parity_monotone {x : Int} {k m : Nat} (hkm : k ≤ m)
    (hm : Int.emod x ((2 ^ m : Nat) : Int) = 0) :
    Int.emod x ((2 ^ k : Nat) : Int) = 0 := by
  rcases (emod_pow2_eq_zero_iff_dvd x m).mp hm with ⟨c, rfl⟩
  apply (emod_pow2_eq_zero_iff_dvd _ k).mpr
  refine ⟨c * ((2 ^ (m - k) : Nat) : Int), ?_⟩
  rw [Int.mul_assoc]
  have hpow : ((2 ^ (m - k) : Nat) : Int) * ((2 ^ k : Nat) : Int) = ((2 ^ m : Nat) : Int) := by
    have hnat : 2 ^ (m - k) * 2 ^ k = 2 ^ m := by
      rw [← Nat.pow_add]
      have : m - k + k = m := by omega
      rw [this]
    have hcast : ((2 ^ (m - k) : Nat) : Int) * ((2 ^ k : Nat) : Int) =
        ((2 ^ (m - k) * 2 ^ k : Nat) : Int) := rfl
    rw [hcast, hnat]
  rw [hpow]

/-- `def_ctz` Rule 1 (`shl y s` with `s ≥ k`): shifting left by `s` guarantees `2^k ∣ (y * 2^s)`. -/
theorem def_ctz_shl_sound (y : Int) {k s : Nat} (hks : k ≤ s) :
    sar (y * ((2 ^ s : Nat) : Int)) k = Int.tdiv (y * ((2 ^ s : Nat) : Int)) ((2 ^ k : Nat) : Int) := by
  have hm : Int.emod (y * ((2 ^ s : Nat) : Int)) ((2 ^ s : Nat) : Int) = 0 :=
    (emod_pow2_eq_zero_iff_dvd _ s).mpr ⟨y, rfl⟩
  exact (parity_guarded_sar_exact _ k (parity_monotone hks hm)).1

/-- `def_ctz` Rule 2 (`and y mask` on unsigned `Nat`):
    if `mask % 2^k = 0`, then `(y &&& mask) % 2^k = 0`. -/
theorem nat_land_mod_pow2_zero (y mask k : Nat) (hmask : mask % (2 ^ k) = 0) :
    (y &&& mask) % (2 ^ k) = 0 := by
  have hbits : ∀ i : Nat, i < k → (y &&& mask).testBit i = false := by
    intro i hi
    rw [Nat.testBit_and]
    have hmi : mask.testBit i = false := by
      have hdvd : 2 ^ k ∣ mask := Nat.dvd_of_mod_eq_zero hmask
      rcases hdvd with ⟨q, rfl⟩
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : (2 ^ k * q) / 2 ^ i = 2 ^ (k - i) * q := by
        have hsplit : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
          rw [← Nat.pow_add]
          have : i + (k - i) = k := by omega
          rw [this]
        rw [hsplit, Nat.mul_assoc, Nat.mul_div_right _ (Nat.pow_pos (by decide : 0 < 2))]
      rw [hdiv]
      have h2 : 2 ∣ 2 ^ (k - i) := by
        refine ⟨2 ^ (k - i - 1), ?_⟩
        have : k - i = 1 + (k - i - 1) := by omega
        conv => lhs; rw [this, Nat.pow_add, Nat.pow_one]
      rcases h2 with ⟨t, ht⟩
      rw [ht, Nat.mul_assoc, Nat.mul_mod_right]
      decide
    rw [hmi, Bool.and_false]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < k
  · simp [hi, hbits i hi]
  · simp [hi]

/-- CFG Parity-Guard & `@cryptosafe` Policy Gate (`x64_find_parity_guarded_pow2_divs`). -/
structure ParityGuardSite where
  cryptosafe : Bool
  predCount  : Nat
  guardK     : Nat
  defK       : Nat
  divK       : Nat
  deriving DecidableEq, Repr

/-- Mirrors the exact eligibility predicate in `x64_find_parity_guarded_pow2_divs`:
    disabled under `@cryptosafe`, requires `1 ≤ divK ≤ 62`, and either a single-predecessor
    dominating parity guard (`predCount = 1 ∧ guardK ≥ divK`) or a def-site `ctz` (`defK ≥ divK`). -/
def paritySarEligible (site : ParityGuardSite) : Bool :=
  !site.cryptosafe &&
  (1 ≤ site.divK && site.divK ≤ 62) &&
  ((site.predCount == 1 && site.divK ≤ site.guardK) || site.divK ≤ site.defK)

/-- End-to-End Parity-Guarded `sar` Policy Soundness Theorem:
    Whenever `paritySarEligible site = true`, and the runtime value `x` satisfies the
    proven incoming invariant (guard invariant when `predCount = 1`, def invariant from `defK`),
    replacing `x / 2^divK` with `sar x divK` is exact for ALL `x : Int`, AND `@cryptosafe`
    is strictly fail-closed. -/
theorem paritySarEligible_sound (site : ParityGuardSite) (x : Int)
    (helig : paritySarEligible site = true)
    (hguard : site.predCount = 1 → Int.emod x ((2 ^ site.guardK : Nat) : Int) = 0)
    (hdef : Int.emod x ((2 ^ site.defK : Nat) : Int) = 0) :
    site.cryptosafe = false ∧
    sar x site.divK = Int.tdiv x ((2 ^ site.divK : Nat) : Int) ∧
    Int.tmod x ((2 ^ site.divK : Nat) : Int) = 0 := by
  unfold paritySarEligible at helig
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at helig
  rcases helig with ⟨⟨hcs, _⟩, hsrc⟩
  refine ⟨hcs, ?_⟩
  rcases hsrc with ⟨hpred, hgk⟩ | hdk
  · exact parity_guarded_sar_exact x site.divK (parity_monotone hgk (hguard hpred))
  · exact parity_guarded_sar_exact x site.divK (parity_monotone hdk hdef)

theorem cryptosafe_disables_parity_sar (site : ParityGuardSite)
    (hcs : site.cryptosafe = true) :
    paritySarEligible site = false := by
  unfold paritySarEligible
  simp [hcs]

-- ============================================================================
-- Section 6: Concrete Decidable Witnesses & Negative-Control Counterexamples
-- ============================================================================

-- Concrete 64-bit unsigned & signed magic plans computed by Hacker's Delight Fig. 10-1 / 10-2:
def planU64_3   : MagicU64Plan := ⟨3, 12297829382473034411, 1, false⟩
def planU64_7   : MagicU64Plan := ⟨7, 2635249153387078803, 3, true⟩
def planU64_10  : MagicU64Plan := ⟨10, 14757395258967641293, 3, false⟩
def planU64_max : MagicU64Plan := ⟨TWO63 - 1, 3, 63, true⟩

def planS64_3     : MagicS64Plan := ⟨3, 6148914691236517206, 0, 0⟩
def planS64_neg3  : MagicS64Plan := ⟨-3, 6148914691236517205, 1, -1⟩
def planS64_4     : MagicS64Plan := ⟨4, -9223372036854775807, 1, 1⟩
def planS64_7     : MagicS64Plan := ⟨7, 5270498306774157605, 1, 0⟩
def planS64_7adj  : MagicS64Plan := ⟨7, -7905747460161236406, 2, 1⟩
def planS64_neg7  : MagicS64Plan := ⟨-7, 7905747460161236406, 2, -1⟩
def planS64_10    : MagicS64Plan := ⟨10, 7378697629483820647, 2, 0⟩
def planS64_neg10 : MagicS64Plan := ⟨-10, -7378697629483820647, 2, 0⟩

/-- POSITIVE WITNESS 1 (Unsigned 64-bit, `addInd = false` & `addInd = true`):
    Exact division & modulo across `d ∈ {3, 7, 10, 2^63 - 1}` at boundary dividends
    `0, 1, d - 1, d, d + 1, 2^63 - 1, 2^63, 2^64 - 1`. -/
theorem witness_unsigned_64_exact :
    let xs : List Nat := [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, TWO63 - 1, TWO63, MAX_U64]
    xs.all (fun x =>
      evalMagicUdiv64 x planU64_3 == x / 3 &&
      evalMagicUmod64 x planU64_3 == x % 3 &&
      evalMagicUdiv64 x planU64_7 == x / 7 &&
      evalMagicUmod64 x planU64_7 == x % 7 &&
      evalMagicUdiv64 x planU64_10 == x / 10 &&
      evalMagicUmod64 x planU64_10 == x % 10 &&
      evalMagicUdiv64 x planU64_max == x / (TWO63 - 1) &&
      evalMagicUmod64 x planU64_max == x % (TWO63 - 1)) = true := by
  decide

/-- POSITIVE WITNESS 2 (Signed 64-bit, `adj ∈ {-1, 0, 1}` including `MIN_I64` & `MAX_I64`):
    Exact `Int.tdiv` & `Int.tmod` across `d ∈ {3, -3, 4, 7, -7, 10, -10}` at all critical
    signed 64-bit edge values including `MIN_I64 = -2^63` and `MAX_I64 = 2^63 - 1`. -/
theorem witness_signed_64_exact :
    let xs : List Int := [MIN_I64, MIN_I64 + 1, -100, -10, -7, -4, -3, -1, 0, 1, 3, 4, 7, 10, 100, MAX_I64]
    let plans : List MagicS64Plan :=
      [planS64_3, planS64_neg3, planS64_4, planS64_7, planS64_7adj, planS64_neg7, planS64_10, planS64_neg10]
    plans.all (fun p =>
      xs.all (fun x =>
        evalMagicSdiv64 x p == Int.tdiv x p.divisor &&
        evalMagicSmod64 x p == Int.tmod x p.divisor)) = true := by
  decide

/-- POSITIVE WITNESS 3 (Parity-guarded `sar` on negative multiples of `2^k`):
    Exact agreement with `Int.tdiv` and `Int.tmod = 0` on negative and positive multiples. -/
theorem witness_parity_sar_exact :
    let ks : List Nat := [1, 2, 3, 4, 8, 16, 31, 62]
    ks.all (fun k =>
      let d : Int := ((2 ^ k : Nat) : Int)
      let x1 : Int := -3 * d
      let x2 : Int := -1 * d
      let x3 : Int := 5 * d
      sar x1 k == Int.tdiv x1 d &&
      sar x2 k == Int.tdiv x2 d &&
      sar x3 k == Int.tdiv x3 d) = true := by
  decide

/-- NEGATIVE CONTROL 1 (Unsigned `addInd = true` omitting the add-shift correction):
    For `d = 7`, `M = 2^64 + 2635249153387078803`. Dropping `addInd` (computing only
    `umulh64 x m / 2^3`) yields `0` instead of `1` on `x = 7`. -/
theorem neg_ctrl_1_unsigned_missing_add_ind :
    let badPlan : MagicU64Plan := { planU64_7 with addInd := false }
    evalMagicUdiv64 7 badPlan = 0 ∧
    7 / 7 = 1 ∧
    evalMagicUdiv64 7 badPlan ≠ 7 / 7 := by
  decide

/-- NEGATIVE CONTROL 2 (Signed `adj = 1` omitting `+ x` correction for `d > 0, m_s < 0`):
    For `d = 7` with negative stored `m_s = -7905747460161236406` (`adj = 1`),
    zeroing `adj := 0` gives `0` instead of `1` on `x = 7`. -/
theorem neg_ctrl_2_signed_missing_pos_adj :
    let badPlan : MagicS64Plan := { planS64_7adj with adj := 0 }
    evalMagicSdiv64 7 badPlan = 0 ∧
    Int.tdiv 7 7 = 1 ∧
    evalMagicSdiv64 7 badPlan ≠ Int.tdiv 7 7 := by
  decide

/-- NEGATIVE CONTROL 3 (Signed `adj = -1` omitting `- x` correction for `d < 0, m_s > 0`):
    For `d = -7` with positive stored `m_s = 7905747460161236406` (`adj = -1`),
    zeroing `adj := 0` gives `0` instead of `-1` on `x = 7`. -/
theorem neg_ctrl_3_signed_missing_neg_adj :
    let badPlan : MagicS64Plan := { planS64_neg7 with adj := 0 }
    evalMagicSdiv64 7 badPlan = 0 ∧
    Int.tdiv 7 (-7) = -1 ∧
    evalMagicSdiv64 7 badPlan ≠ Int.tdiv 7 (-7) := by
  decide

/-- NEGATIVE CONTROL 4 (Signed omitting `+ signBit h2` correction):
    Without adding the sign bit of `h2`, dividing `-5` by `3` yields `-2` instead of `-1`. -/
theorem neg_ctrl_4_signed_missing_sign_correction :
    let h0 := smulh64 (-5) planS64_3.magic
    let h1 := h0 + planS64_3.adj * (-5)
    let h2 := sar h1 planS64_3.shift
    h2 = -2 ∧
    Int.tdiv (-5) 3 = -1 ∧
    h2 ≠ Int.tdiv (-5) 3 := by
  decide

/-- NEGATIVE CONTROL 5 (Signed non-strict multiplier `M * d = 2^p`, i.e., `e = 0`):
    For `d = 4`, using `m_s = 2^62` (`m_s * 4 = 2^64`, violating strict `2^p < M * d`)
    fails on `x = -4`, producing `0` instead of `-1`! -/
theorem neg_ctrl_5_signed_nonstrict_multiplier_fails :
    let badPlan : MagicS64Plan := ⟨4, (2 ^ 62 : Nat), 0, 0⟩
    evalMagicSdiv64 (-4) badPlan = 0 ∧
    Int.tdiv (-4) 4 = -1 ∧
    evalMagicSdiv64 (-4) badPlan ≠ Int.tdiv (-4) 4 := by
  decide

/-- NEGATIVE CONTROL 6 (Negating `d = +3`'s `s = 0` multiplier for `d = -3` fails at `MIN_I64`):
    Because `d > 0` only needs non-strict `e * 2^63 ≤ 2^p` while `d < 0` requires strict `<`,
    using `m_s = -6148914691236517206, s = 0, adj = 0` for `d = -3` fails at `x = MIN_I64`! -/
theorem neg_ctrl_6_neg_divisor_boundary_strictness :
    let badNeg3 : MagicS64Plan := ⟨-3, -6148914691236517206, 0, 0⟩
    evalMagicSdiv64 MIN_I64 badNeg3 = 3074457345618258603 ∧
    Int.tdiv MIN_I64 (-3) = 3074457345618258602 ∧
    evalMagicSdiv64 MIN_I64 badNeg3 ≠ Int.tdiv MIN_I64 (-3) := by
  decide

/-- NEGATIVE CONTROL 7 (Forbidden divisor `d = -1` on `MIN_I64` overflows `Int64`):
    `Int.tdiv MIN_I64 (-1) = 2^63 > MAX_I64`, violating `isI64` and justifying why
    `validSignedDivisor` requires `2 ≤ |d| ≤ 2^63 - 1`. -/
theorem neg_ctrl_7_min_i64_div_neg1_overflows :
    ¬ validSignedDivisor (-1) ∧
    Int.tdiv MIN_I64 (-1) = (TWO63 : Int) ∧
    ¬ isI64 (Int.tdiv MIN_I64 (-1)) := by
  have h1 : ¬ validSignedDivisor (-1) := by
    unfold validSignedDivisor
    omega
  have h2 : Int.tdiv MIN_I64 (-1) = (TWO63 : Int) := by decide
  have h3 : ¬ isI64 (Int.tdiv MIN_I64 (-1)) := by
    rw [h2]
    unfold isI64 MAX_I64 TWO63
    omega
  exact ⟨h1, h2, h3⟩

/-- NEGATIVE CONTROL 8 (Parity-guarded `sar` without parity precondition):
    On odd negative `x = -3` (`Int.emod (-3) 2 = 1 ≠ 0`), `sar (-3) 1 = -2 ≠ -1 = Int.tdiv (-3) 2`. -/
theorem neg_ctrl_8_sar_without_parity_diverges :
    Int.emod (-3) 2 = 1 ∧
    sar (-3) 1 = -2 ∧
    Int.tdiv (-3) 2 = -1 ∧
    sar (-3) 1 ≠ Int.tdiv (-3) 2 := by
  decide

/-- NEGATIVE CONTROL 9 (Parity-guarded `sar` with insufficient proven trailing zeros `pk < k`):
    `x = -2` has 1 trailing zero (`Int.emod (-2) 2 = 0`), which is NOT enough for `div 4` (`k = 2`):
    `sar (-2) 2 = -1 ≠ 0 = Int.tdiv (-2) 4`. -/
theorem neg_ctrl_9_sar_insufficient_ctz_diverges :
    Int.emod (-2) 2 = 0 ∧
    Int.emod (-2) 4 = 2 ∧
    sar (-2) 2 = -1 ∧
    Int.tdiv (-2) 4 = 0 ∧
    sar (-2) 2 ≠ Int.tdiv (-2) 4 := by
  decide

/-- NEGATIVE CONTROL 10 (Multi-predecessor CFG merge & `@cryptosafe` rejection):
    `paritySarEligible` rejects BOTH a multi-predecessor block (`predCount = 2`, where an
    unguarded predecessor can supply `x = -3`) AND a `@cryptosafe` function (`cryptosafe = true`). -/
theorem neg_ctrl_10_multi_pred_and_cryptosafe_rejected :
    let multiPredSite : ParityGuardSite := ⟨false, 2, 1, 0, 1⟩
    let cryptoSite    : ParityGuardSite := ⟨true, 1, 1, 1, 1⟩
    paritySarEligible multiPredSite = false ∧
    paritySarEligible cryptoSite = false ∧
    sar (-3) 1 ≠ Int.tdiv (-3) 2 := by
  decide

end ZedVerify.PillMagicDivMod64Sound
