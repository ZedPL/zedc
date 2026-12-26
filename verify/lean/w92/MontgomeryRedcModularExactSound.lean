/-
  Wave 92 — Formal Zero-Trust Lean 4 Soundness Proof
  Task: w92_lean_17_montgomery_redc
  Repository: ZedPL/zedc
  Module: verify/lean/w92/MontgomeryRedcModularExactSound.lean

  Number-Theoretic Correctness of Montgomery REDC Modular Multiplication
  for Odd Modulus N:
    1. Core modular arithmetic, divisibility, coprimality of powers of two
       with any odd modulus `N`, and modular cancellation.
    2. Constructive Hensel-Newton quadratic lifting modulo `2^k` proving every
       odd `N` has a computable multiplicative inverse modulo `2^k` and a
       computable Montgomery constant `N'` satisfying `(N * N' + 1) % 2^k = 0`,
       together with a constructive structural extended Euclidean algorithm
       yielding `Rinv` with `(R * Rinv) % N = 1 % N`.
    3. Exact Montgomery REDC specification (`redcUnreduced`, `redc`) and its
       three fundamental theorems:
         - Exact divisibility: `R ∣ (T + m * N)` (`R * redcUnreduced = T + m * N`)
         - Single-subtraction range bound: `T < N * R → redcUnreduced < 2 * N`
           and `redc N R N' T < N`
         - Exact modular congruence: `T < N * R → redc N R N' T = (T * Rinv) % N`
    4. Montgomery domain representation (`toMont`, `toMontViaRedc`, `fromMont`,
       `montMul`, `montAdd`, `montSub`, `montOne`): round-trip bijection,
       division-free encoding via `R^2 mod N`, multiplicative homomorphism
       `montMul (toMont a) (toMont b) = toMont (a * b)`, associativity,
       commutativity, and multiplicative identity.
    5. Multi-limb word-wise Montgomery reduction (`redcIter`) using only a
       single-word inverse `n0` (`(N * n0 + 1) % B = 0`) iterated `k` times:
       exact equivalence to full-radix REDC with `R = B^k`.
    6. Binary Montgomery modular exponentiation (`montPow`): loop invariant
       preservation and exact soundness
       `fromMont p (montPow p (toMont p base) exp) = (base ^ exp) % p.N`.
    7. Concrete executable witnesses verified by kernel reduction (`rfl`/`decide`).
    8. Negative counterexample theorems proving necessity of odd modulus `N`,
       input bound `T < N * R`, final conditional subtraction, valid `N'`,
       and radix bound `N ≤ R` for `montMul` closure.

  Zero-Trust Guarantee:
    ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `unsafe`, ZERO `partial`,
    ZERO `native_decide`, ZERO external imports (pure core Lean 4).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/w92/MontgomeryRedcModularExactSound.lean
-/

namespace ZedVerify.MontgomeryRedcModularExactSound

/-! ## Section 1: Modular Arithmetic, Coprimality & Cancellation Foundations -/

/-- Congruence modulo `N` on natural numbers. -/
def ModEq (N a b : Nat) : Prop := a % N = b % N

theorem ModEq.refl (N a : Nat) : ModEq N a a := rfl

theorem ModEq.symm {N a b : Nat} (h : ModEq N a b) : ModEq N b a := Eq.symm h

theorem ModEq.trans {N a b c : Nat} (h1 : ModEq N a b) (h2 : ModEq N b c) :
    ModEq N a c := Eq.trans h1 h2

theorem modEq_add {N a b c d : Nat} (h1 : ModEq N a b) (h2 : ModEq N c d) :
    ModEq N (a + c) (b + d) := by
  unfold ModEq at *
  rw [Nat.add_mod, h1, h2, ← Nat.add_mod]

theorem modEq_mul {N a b c d : Nat} (h1 : ModEq N a b) (h2 : ModEq N c d) :
    ModEq N (a * c) (b * d) := by
  unfold ModEq at *
  rw [Nat.mul_mod, h1, h2, ← Nat.mul_mod]

theorem modEq_mul_left (N c : Nat) {a b : Nat} (h : ModEq N a b) :
    ModEq N (c * a) (c * b) :=
  modEq_mul (ModEq.refl N c) h

theorem modEq_mul_right (N c : Nat) {a b : Nat} (h : ModEq N a b) :
    ModEq N (a * c) (b * c) :=
  modEq_mul h (ModEq.refl N c)

theorem modEq_pow (N : Nat) {a b : Nat} (h : ModEq N a b) :
    ∀ k : Nat, ModEq N (a ^ k) (b ^ k)
  | 0 => ModEq.refl N 1
  | k + 1 => by
      simp only [Nat.pow_succ]
      exact modEq_mul (modEq_pow N h k) h

theorem modEq_zero_of_mul (N k : Nat) : ModEq N (k * N) 0 := by
  unfold ModEq
  simp [Nat.mul_mod_left]

theorem add_mul_mod_self_right (a b N : Nat) : (a + b * N) % N = a % N :=
  Nat.add_mul_mod_self_right a b N

/-- Exact division identity when `b % d = 0`. -/
theorem mul_div_eq_of_mod_eq_zero {b d : Nat} (h : b % d = 0) :
    d * (b / d) = b := by
  have hdiv := Nat.div_add_mod b d
  omega

/-- Commuted exact division identity when `b % d = 0`. -/
theorem div_mul_eq_of_mod_eq_zero {b d : Nat} (h : b % d = 0) :
    (b / d) * d = b := by
  rw [Nat.mul_comm]
  exact mul_div_eq_of_mod_eq_zero h

/-- Cancellation of a factor `R` modulo `N` given a modular inverse `Rinv`. -/
theorem modEq_cancel_left {N R Rinv a b : Nat}
    (hInv : (R * Rinv) % N = 1 % N)
    (hEq : (R * a) % N = (R * b) % N) :
    a % N = b % N := by
  have h1 : (Rinv * (R * a)) % N = (Rinv * (R * b)) % N :=
    modEq_mul_left N Rinv hEq
  have hL : (Rinv * (R * a)) % N = a % N := by
    calc (Rinv * (R * a)) % N
        = ((R * Rinv) * a) % N := by rw [← Nat.mul_assoc, Nat.mul_comm Rinv R]
      _ = (((R * Rinv) % N) * (a % N)) % N := Nat.mul_mod (R * Rinv) a N
      _ = ((1 % N) * (a % N)) % N := by rw [hInv]
      _ = (1 * a) % N := (Nat.mul_mod 1 a N).symm
      _ = a % N := by simp
  have hR : (Rinv * (R * b)) % N = b % N := by
    calc (Rinv * (R * b)) % N
        = ((R * Rinv) * b) % N := by rw [← Nat.mul_assoc, Nat.mul_comm Rinv R]
      _ = (((R * Rinv) % N) * (b % N)) % N := Nat.mul_mod (R * Rinv) b N
      _ = ((1 % N) * (b % N)) % N := by rw [hInv]
      _ = (1 * b) % N := (Nat.mul_mod 1 b N).symm
      _ = b % N := by simp
  rw [← hL, ← hR]
  exact h1

/-- Any odd natural number is coprime to `2`. -/
theorem coprime_two_of_odd {N : Nat} (hOdd : N % 2 = 1) : Nat.gcd 2 N = 1 := by
  rw [Nat.gcd_rec, hOdd]
  decide

/-- Any odd natural number is coprime to `2^k` for all `k`. -/
theorem coprime_pow2_of_odd {N : Nat} (hOdd : N % 2 = 1) :
    ∀ k : Nat, Nat.gcd (2 ^ k) N = 1
  | 0 => by simp
  | k + 1 => by
      rw [Nat.pow_succ]
      exact Nat.Coprime.mul_left (coprime_pow2_of_odd hOdd k) (coprime_two_of_odd hOdd)

/-- Oddness is preserved under multiplication. -/
theorem odd_mul {a b : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (a * b) % 2 = 1 := by
  rw [Nat.mul_mod, ha, hb]

/-- `2^k` is positive for all `k`. -/
theorem pow2_pos (k : Nat) : 2 ^ k > 0 :=
  Nat.pow_pos (by decide : 2 > 0)

/-! ## Section 2: Constructive Hensel-Newton Inverse Modulo `2^k` & Bezout Inverse -/

/-- One Hensel-Newton doubling step modulo `M^2`:
    Given `x` with `N * x ≡ 1 (mod M)`, returns `x' < M^2` with `N * x' ≡ 1 (mod M^2)`.
    Uses `M^2 + 2 - (N * x) % M^2` to avoid `Nat` subtraction underflow. -/
def henselStep (N M x : Nat) : Nat :=
  let M2 := M * M
  (x * (M2 + 2 - (N * x) % M2)) % M2

/-- Quadratic convergence of Hensel-Newton lifting:
    if `(N * x) % M = 1 % M` and `M > 0`, then `(N * henselStep N M x) % (M * M) = 1 % (M * M)`. -/
theorem henselStep_spec (N M x : Nat) (hM : M > 0)
    (hInv : (N * x) % M = 1 % M) :
    (N * henselStep N M x) % (M * M) = 1 % (M * M) := by
  unfold henselStep
  dsimp only
  let M2 := M * M
  have hM2_pos : M2 > 0 := Nat.mul_pos hM hM
  let r := (N * x) % M2
  have hr_lt : r < M2 := Nat.mod_lt (N * x) hM2_pos
  have hr_modM : r % M = 1 % M := by
    have h1 : (N * x) % M2 % M = (N * x) % M :=
      Nat.mod_mod_of_dvd (N * x) (Nat.dvd_mul_right M M)
    rw [h1, hInv]
  by_cases hM1 : M = 1
  · subst hM1
    simp [Nat.mod_one]
  · have hM_ge2 : M ≥ 2 := by omega
    have h1_modM : 1 % M = 1 := Nat.mod_eq_of_lt (by omega)
    have h1_modM2 : 1 % M2 = 1 := Nat.mod_eq_of_lt (by
      have : M * M ≥ 2 * 2 := Nat.mul_le_mul hM_ge2 hM_ge2
      omega)
    rw [h1_modM] at hr_modM
    let q := r / M
    have hr_eq : r = q * M + 1 := by
      have hdm := Nat.div_add_mod r M
      have hcomm : M * (r / M) = q * M := Nat.mul_comm M (r / M)
      omega
    have hStep1 :
        (N * ((x * (M2 + 2 - r)) % M2)) % M2 = (r * (M2 + 2 - r)) % M2 := by
      calc (N * ((x * (M2 + 2 - r)) % M2)) % M2
          = ((N % M2) * (((x * (M2 + 2 - r)) % M2) % M2)) % M2 := Nat.mul_mod _ _ _
        _ = ((N % M2) * ((x * (M2 + 2 - r)) % M2)) % M2 := by rw [Nat.mod_mod]
        _ = (N * (x * (M2 + 2 - r))) % M2 := (Nat.mul_mod _ _ _).symm
        _ = ((N * x) * (M2 + 2 - r)) % M2 := by rw [Nat.mul_assoc]
        _ = (((N * x) % M2) * ((M2 + 2 - r) % M2)) % M2 := Nat.mul_mod _ _ _
        _ = (r * ((M2 + 2 - r) % M2)) % M2 := rfl
        _ = ((r % M2) * ((M2 + 2 - r) % M2)) % M2 := by
            rw [Nat.mod_eq_of_lt hr_lt]
        _ = (r * (M2 + 2 - r)) % M2 := (Nat.mul_mod _ _ _).symm
    change (N * ((x * (M2 + 2 - r)) % M2)) % M2 = 1 % M2
    rw [hStep1, h1_modM2]
    have hq_lt_M : q < M := by
      have : q * M + 1 < M * M := by rw [← hr_eq]; exact hr_lt
      by_cases hq : q ≥ M
      · have hmul : q * M ≥ M * M := Nat.mul_le_mul_right M hq
        omega
      · omega
    have hqq_le_r : q * q ≤ r := by
      have h1 : q * q ≤ q * M := Nat.mul_le_mul_left q (Nat.le_of_lt hq_lt_M)
      omega
    have halg : r * (M2 + 2 - r) = 1 + (r - q * q) * M2 := by
      have hrr : r * r = q * q * M2 + 2 * q * M + 1 := by
        rw [hr_eq]
        have h1 : (q * M + 1) * (q * M + 1) = q * M * (q * M) + 2 * (q * M) + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
        have h2 : q * M * (q * M) = q * q * (M * M) := by
          calc q * M * (q * M)
              = q * (M * (q * M)) := Nat.mul_assoc q M (q * M)
            _ = q * ((M * q) * M) := by rw [← Nat.mul_assoc M q M]
            _ = q * ((q * M) * M) := by rw [Nat.mul_comm M q]
            _ = q * (q * (M * M)) := by rw [Nat.mul_assoc q M M]
            _ = (q * q) * (M * M) := (Nat.mul_assoc q q (M * M)).symm
        have h3 : 2 * (q * M) = 2 * q * M := (Nat.mul_assoc 2 q M).symm
        rw [h1, h2, h3]
      have hmul_sub : r * (M2 + 2 - r) + r * r = r * (M2 + 2) := by
        rw [← Nat.mul_add]
        have hle : r ≤ M2 + 2 := by omega
        rw [Nat.sub_add_cancel hle]
      have hrM2 : r * (M2 + 2) = r * M2 + 2 * q * M + 2 := by
        rw [Nat.mul_add, hr_eq]
        have : (q * M + 1) * 2 = 2 * q * M + 2 := by
          rw [Nat.add_mul]
          have : q * M * 2 = 2 * q * M := by
            rw [Nat.mul_comm (q * M) 2, Nat.mul_assoc]
          omega
        omega
      have hsub_mul : (r - q * q) * M2 + q * q * M2 = r * M2 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hqq_le_r]
      omega
    rw [halg, Nat.add_mul_mod_self_right, h1_modM2]

/-- Iterative Hensel-Newton lifting: after `d` doubling steps starting from `x = 1`,
    computes `N^{-1} mod 2^(2^d)` for any odd `N`. -/
def henselLift (N : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => henselStep N (2 ^ (2 ^ d)) (henselLift N d)

theorem henselLift_spec (N : Nat) (hOdd : N % 2 = 1) :
    ∀ d : Nat, (N * henselLift N d) % (2 ^ (2 ^ d)) = 1 % (2 ^ (2 ^ d))
  | 0 => by
      simp [henselLift, hOdd]
  | d + 1 => by
      unfold henselLift
      have hPow : 2 ^ (2 ^ (d + 1)) = 2 ^ (2 ^ d) * 2 ^ (2 ^ d) := by
        rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]
      rw [hPow]
      exact henselStep_spec N (2 ^ (2 ^ d)) (henselLift N d)
        (pow2_pos (2 ^ d)) (henselLift_spec N hOdd d)

/-- Structural fuel-bounded binary logarithm ceiling: smallest `d` with `k ≤ 2^d`
    (computed structurally for fast kernel reduction). -/
def ceilLog2Aux : Nat → Nat → Nat → Nat
  | 0, _, d => d
  | fuel + 1, k, d => if k ≤ 2 ^ d then d else ceilLog2Aux fuel k (d + 1)

def ceilLog2 (k : Nat) : Nat := ceilLog2Aux k k 0

theorem le_pow2 : ∀ k : Nat, k ≤ 2 ^ k
  | 0 => by decide
  | k + 1 => by
      have ih := le_pow2 k
      have hpos : 2 ^ k ≥ 1 := pow2_pos k
      rw [Nat.pow_succ]
      omega

theorem ceilLog2Aux_spec : ∀ fuel k d : Nat, k ≤ 2 ^ (d + fuel) → k ≤ 2 ^ (ceilLog2Aux fuel k d)
  | 0, k, d, h => by simpa [ceilLog2Aux] using h
  | fuel + 1, k, d, h => by
      unfold ceilLog2Aux
      split
      · next hle => exact hle
      · apply ceilLog2Aux_spec fuel k (d + 1)
        have : d + 1 + fuel = d + (fuel + 1) := by omega
        rw [this]
        exact h

theorem le_pow2_ceilLog2 (k : Nat) : k ≤ 2 ^ (ceilLog2 k) := by
  unfold ceilLog2
  apply ceilLog2Aux_spec k k 0
  simpa using le_pow2 k

/-- Constructive multiplicative inverse of any odd `N` modulo `2^k`,
    using only `ceilLog2 k` quadratic Hensel-Newton doubling steps! -/
def invModPow2 (N k : Nat) : Nat :=
  (henselLift N (ceilLog2 k)) % (2 ^ k)

theorem invModPow2_spec (N k : Nat) (hOdd : N % 2 = 1) :
    (N * invModPow2 N k) % (2 ^ k) = 1 % (2 ^ k) := by
  unfold invModPow2
  have hBig := henselLift_spec N hOdd (ceilLog2 k)
  have hLe : k ≤ 2 ^ (ceilLog2 k) := le_pow2_ceilLog2 k
  have hDvd : 2 ^ k ∣ 2 ^ (2 ^ (ceilLog2 k)) := Nat.pow_dvd_pow 2 hLe
  calc (N * (henselLift N (ceilLog2 k) % 2 ^ k)) % 2 ^ k
      = ((N % 2 ^ k) * ((henselLift N (ceilLog2 k) % 2 ^ k) % 2 ^ k)) % 2 ^ k := Nat.mul_mod _ _ _
    _ = ((N % 2 ^ k) * (henselLift N (ceilLog2 k) % 2 ^ k)) % 2 ^ k := by rw [Nat.mod_mod]
    _ = (N * henselLift N (ceilLog2 k)) % 2 ^ k := (Nat.mul_mod _ _ _).symm
    _ = ((N * henselLift N (ceilLog2 k)) % 2 ^ (2 ^ (ceilLog2 k))) % 2 ^ k :=
        (Nat.mod_mod_of_dvd (N * henselLift N (ceilLog2 k)) hDvd).symm
    _ = (1 % 2 ^ (2 ^ (ceilLog2 k))) % 2 ^ k := by rw [hBig]
    _ = 1 % 2 ^ k := Nat.mod_mod_of_dvd 1 hDvd

/-- Constructive Montgomery constant `N' = (-N^{-1}) mod 2^k` for any odd `N`. -/
def montNPrimePow2 (N k : Nat) : Nat :=
  (2 ^ k - invModPow2 N k) % (2 ^ k)

theorem montNPrimePow2_lt (N k : Nat) : montNPrimePow2 N k < 2 ^ k :=
  Nat.mod_lt _ (pow2_pos k)

/-- Fundamental theorem: for EVERY odd `N` and every `k`, `montNPrimePow2 N k`
    satisfies `(N * N' + 1) % 2^k = 0`. -/
theorem montNPrimePow2_spec (N k : Nat) (hOdd : N % 2 = 1) :
    (N * montNPrimePow2 N k + 1) % (2 ^ k) = 0 := by
  unfold montNPrimePow2
  let R := 2 ^ k
  have hR_pos : R > 0 := pow2_pos k
  let inv := invModPow2 N k
  have hInv_lt : inv < R := Nat.mod_lt _ hR_pos
  have hInv_spec : (N * inv) % R = 1 % R := invModPow2_spec N k hOdd
  have hAdd : (N * ((R - inv) % R) + N * inv) % R = 0 := by
    have h1 : (N * ((R - inv) % R)) % R = (N * (R - inv)) % R := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [Nat.add_mod, h1, ← Nat.add_mod, ← Nat.mul_add]
    rw [Nat.sub_add_cancel (Nat.le_of_lt hInv_lt)]
    exact Nat.mul_mod_left N R
  change (N * ((R - inv) % R) + 1) % R = 0
  rw [Nat.add_mod] at hAdd ⊢
  rw [hInv_spec] at hAdd
  exact hAdd

/-- Structurally recursive extended Euclidean algorithm with fuel `fuel ≥ b`:
    returns `(g, x, y)` such that `g = Nat.gcd a b` and `(g : Int) = a * x + b * y`.
    Structural recursion on `fuel` ensures instant kernel reduction (`rfl` / `decide`). -/
def extGcdFuel : Nat → Nat → Nat → Nat × Int × Int
  | 0, a, _ => (a, 1, 0)
  | fuel + 1, a, b =>
      if b = 0 then
        (a, 1, 0)
      else
        let res := extGcdFuel fuel b (a % b)
        (res.1, res.2.2, res.2.1 - ((a / b : Nat) : Int) * res.2.2)

def extGcd (a b : Nat) : Nat × Int × Int := extGcdFuel b a b

theorem extGcdFuel_spec :
    ∀ fuel a b : Nat, b ≤ fuel →
      (extGcdFuel fuel a b).1 = Nat.gcd a b ∧
      ((extGcdFuel fuel a b).1 : Int) =
        (a : Int) * (extGcdFuel fuel a b).2.1 + (b : Int) * (extGcdFuel fuel a b).2.2
  | 0, a, b, hb => by
      have hb0 : b = 0 := by omega
      subst hb0
      simp [extGcdFuel]
  | fuel + 1, a, b, hb => by
      unfold extGcdFuel
      split
      · next hb0 =>
          subst hb0
          simp
      · next hbne =>
          have hmod_lt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hbne)
          have hih := extGcdFuel_spec fuel b (a % b) (by omega)
          dsimp only
          constructor
          · rw [hih.1, Nat.gcd_comm b (a % b), ← Nat.gcd_rec b a, Nat.gcd_comm]
          · have hdiv : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
              have hnat : b * (a / b) + a % b = a := Nat.div_add_mod a b
              exact_mod_cast hnat.symm
            have hrem : ((a % b : Nat) : Int) = (a : Int) - (b : Int) * ((a / b : Nat) : Int) := by
              omega
            calc ((extGcdFuel fuel b (a % b)).1 : Int)
                = (b : Int) * (extGcdFuel fuel b (a % b)).2.1 +
                  ((a % b : Nat) : Int) * (extGcdFuel fuel b (a % b)).2.2 := hih.2
              _ = (b : Int) * (extGcdFuel fuel b (a % b)).2.1 +
                  ((a : Int) - (b : Int) * ((a / b : Nat) : Int)) * (extGcdFuel fuel b (a % b)).2.2 := by
                  rw [hrem]
              _ = (a : Int) * (extGcdFuel fuel b (a % b)).2.2 +
                  (b : Int) * ((extGcdFuel fuel b (a % b)).2.1 -
                    ((a / b : Nat) : Int) * (extGcdFuel fuel b (a % b)).2.2) := by
                  rw [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
                  omega

theorem extGcd_fst (a b : Nat) : (extGcd a b).1 = Nat.gcd a b :=
  (extGcdFuel_spec b a b (Nat.le_refl b)).1

theorem extGcd_bezout (a b : Nat) :
    ((extGcd a b).1 : Int) =
      (a : Int) * (extGcd a b).2.1 + (b : Int) * (extGcd a b).2.2 :=
  (extGcdFuel_spec b a b (Nat.le_refl b)).2

/-- Constructive modular inverse of `a` modulo `N` when `Nat.gcd a N = 1` and `N > 0`. -/
def modInvCoprime (a N : Nat) : Nat :=
  let x := (extGcd a N).2.1
  ((x % (N : Int) + (N : Int)) % (N : Int)).toNat

theorem modInvCoprime_lt (a N : Nat) (hN : N > 0) : modInvCoprime a N < N := by
  unfold modInvCoprime
  dsimp only
  let x := (extGcd a N).2.1
  have hNi : (N : Int) > 0 := by omega
  have h1 : (x % (N : Int) + (N : Int)) % (N : Int) ≥ 0 :=
    Int.emod_nonneg _ (by omega)
  have h2 : (x % (N : Int) + (N : Int)) % (N : Int) < (N : Int) :=
    Int.emod_lt_of_pos _ hNi
  change ((x % (N : Int) + (N : Int)) % (N : Int)).toNat < N
  omega

theorem modInvCoprime_spec (a N : Nat) (hN : N > 0) (hCop : Nat.gcd a N = 1) :
    (a * modInvCoprime a N) % N = 1 % N := by
  unfold modInvCoprime
  dsimp only
  let res := extGcd a N
  have hBez : (res.1 : Int) = (a : Int) * res.2.1 + (N : Int) * res.2.2 :=
    extGcd_bezout a N
  have hGcd : res.1 = 1 := (extGcd_fst a N).trans hCop
  rw [hGcd] at hBez
  let m : Int := (res.2.1 % (N : Int) + (N : Int)) % (N : Int)
  have hNi : (N : Int) > 0 := by omega
  have hm_nonneg : 0 ≤ m := Int.emod_nonneg _ (by omega)
  have hm_eq : (m.toNat : Int) = m := Int.toNat_of_nonneg hm_nonneg
  have hm_mod : m % (N : Int) = res.2.1 % (N : Int) := by
    show ((res.2.1 % (N : Int) + (N : Int)) % (N : Int)) % (N : Int) = res.2.1 % (N : Int)
    rw [Int.emod_emod, Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod, Int.emod_emod]
  have hInt : ((a : Int) * (m.toNat : Int)) % (N : Int) = (1 : Int) % (N : Int) := by
    rw [hm_eq]
    calc ((a : Int) * m) % (N : Int)
        = (((a : Int) % (N : Int)) * (m % (N : Int))) % (N : Int) := Int.mul_emod _ _ _
      _ = (((a : Int) % (N : Int)) * (res.2.1 % (N : Int))) % (N : Int) := by rw [hm_mod]
      _ = ((a : Int) * res.2.1) % (N : Int) := (Int.mul_emod _ _ _).symm
      _ = ((a : Int) * res.2.1 + (N : Int) * res.2.2) % (N : Int) := by
          rw [Int.add_mul_emod_self_left]
      _ = (1 : Int) % (N : Int) := by rw [← hBez]; rfl
  change (a * m.toNat) % N = 1 % N
  have hCast : (((a * m.toNat) % N : Nat) : Int) = ((1 % N : Nat) : Int) := by
    simpa [Int.natCast_mul, Int.natCast_emod] using hInt
  exact Int.ofNat.inj hCast

/-! ## Section 3: Montgomery Context & Exact REDC Algorithm -/

/-- Validated Montgomery arithmetic parameter bundle for modulus `N` and radix `R`. -/
structure MontParams where
  N          : Nat
  R          : Nat
  N'         : Nat
  Rinv       : Nat
  hN_pos     : N > 0
  hR_pos     : R > 0
  hN'_spec   : (N * N' + 1) % R = 0
  hRinv_spec : (R * Rinv) % N = 1 % N

/-- Construct a `MontParams` bundle for ANY odd modulus `N` and power-of-two radix `2^k`. -/
def mkPow2MontParams (N k : Nat) (hOdd : N % 2 = 1) : MontParams where
  N := N
  R := 2 ^ k
  N' := montNPrimePow2 N k
  Rinv := modInvCoprime (2 ^ k) N
  hN_pos := by omega
  hR_pos := pow2_pos k
  hN'_spec := montNPrimePow2_spec N k hOdd
  hRinv_spec := modInvCoprime_spec (2 ^ k) N (by omega) (coprime_pow2_of_odd hOdd k)

/-- Unreduced Montgomery REDC step: computes `t = (T + ((T mod R) * N' mod R) * N) / R`. -/
def redcUnreduced (N R N' T : Nat) : Nat :=
  let m := ((T % R) * N') % R
  (T + m * N) / R

/-- Full Montgomery REDC with single conditional subtraction. -/
def redc (N R N' T : Nat) : Nat :=
  let t := redcUnreduced N R N' T
  if t ≥ N then t - N else t

/-- **Theorem 1 (Exact Divisibility):**
    In REDC, `T + m * N` is always an exact multiple of `R`. -/
theorem redc_exact_divisibility {N R N' : Nat} (T : Nat)
    (hN' : (N * N' + 1) % R = 0) :
    (T + (((T % R) * N') % R) * N) % R = 0 := by
  let m := ((T % R) * N') % R
  have h1 : (m * N) % R = (T * (N' * N)) % R := by
    calc (m * N) % R
        = ((m % R) * (N % R)) % R := Nat.mul_mod m N R
      _ = ((((T % R) * N') % R) * (N % R)) % R := by simp only [m, Nat.mod_mod]
      _ = (((T % R) * N') * N) % R := (Nat.mul_mod ((T % R) * N') N R).symm
      _ = ((T % R) * (N' * N)) % R := by rw [Nat.mul_assoc]
      _ = (((T % R) % R) * ((N' * N) % R)) % R := Nat.mul_mod (T % R) (N' * N) R
      _ = ((T % R) * ((N' * N) % R)) % R := by rw [Nat.mod_mod]
      _ = (T * (N' * N)) % R := (Nat.mul_mod T (N' * N) R).symm
  change (T + m * N) % R = 0
  calc (T + m * N) % R
      = (T % R + (m * N) % R) % R := Nat.add_mod T (m * N) R
    _ = (T % R + (T * (N' * N)) % R) % R := by rw [h1]
    _ = (T + T * (N' * N)) % R := (Nat.add_mod T (T * (N' * N)) R).symm
    _ = (T * (N * N' + 1)) % R := by
        have : T + T * (N' * N) = T * (N * N' + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm N N', Nat.add_comm]
        rw [this]
    _ = ((T % R) * ((N * N' + 1) % R)) % R := Nat.mul_mod T (N * N' + 1) R
    _ = ((T % R) * 0) % R := by rw [hN']
    _ = 0 := by simp

/-- Exact multiplication-division cancellation for `redcUnreduced`. -/
theorem redcUnreduced_mul_R_eq {N R N' : Nat} (T : Nat)
    (hN' : (N * N' + 1) % R = 0) :
    redcUnreduced N R N' T * R = T + (((T % R) * N') % R) * N := by
  unfold redcUnreduced
  exact div_mul_eq_of_mod_eq_zero (redc_exact_divisibility T hN')

/-- **Theorem 2 (Range Bound):**
    Whenever `T < N * R`, `redcUnreduced N R N' T < 2 * N`. -/
theorem redcUnreduced_lt_two_N {N R N' T : Nat}
    (hR : R > 0) (hN' : (N * N' + 1) % R = 0) (hT : T < N * R) :
    redcUnreduced N R N' T < 2 * N := by
  let m := ((T % R) * N') % R
  have hm_lt : m < R := Nat.mod_lt _ hR
  have hmul_eq : redcUnreduced N R N' T * R = T + m * N :=
    redcUnreduced_mul_R_eq T hN'
  have hmN_lt : m * N ≤ (R - 1) * N := Nat.mul_le_mul_right N (by omega)
  have hSum_lt : T + m * N < (2 * N) * R := by
    have hRN : (R - 1) * N + N = R * N := by
      have : (R - 1) + 1 = R := by omega
      calc (R - 1) * N + N = (R - 1) * N + 1 * N := by rw [Nat.one_mul]
        _ = ((R - 1) + 1) * N := (Nat.add_mul (R - 1) 1 N).symm
        _ = R * N := by rw [this]
    have hcomm : R * N = N * R := Nat.mul_comm R N
    have h2 : (2 * N) * R = N * R + N * R := by
      rw [Nat.two_mul, Nat.add_mul]
    omega
  rw [← hmul_eq] at hSum_lt
  exact Nat.lt_of_mul_lt_mul_right hSum_lt

/-- **Theorem 3 (Canonical Output Range):**
    Whenever `T < N * R`, a single conditional subtraction yields `redc N R N' T < N`. -/
theorem redc_lt_N {N R N' T : Nat}
    (hR : R > 0) (hN' : (N * N' + 1) % R = 0) (hT : T < N * R) :
    redc N R N' T < N := by
  unfold redc
  dsimp only
  have hBound := redcUnreduced_lt_two_N hR hN' hT
  split <;> omega

/-- **Theorem 4 (Fundamental REDC Congruence):**
    For any `T` (without even needing `T < N * R`), `(redcUnreduced N R N' T * R) % N = T % N`. -/
theorem redcUnreduced_mul_R_modEq {N R N' : Nat} (T : Nat)
    (hN' : (N * N' + 1) % R = 0) :
    (redcUnreduced N R N' T * R) % N = T % N := by
  rw [redcUnreduced_mul_R_eq T hN']
  exact Nat.add_mul_mod_self_right T (((T % R) * N') % R) N

/-- Full `redc` preserves the congruence `(redc N R N' T * R) % N = T % N`. -/
theorem redc_mul_R_modEq {N R N' : Nat} (T : Nat)
    (hN' : (N * N' + 1) % R = 0) :
    (redc N R N' T * R) % N = T % N := by
  unfold redc
  dsimp only
  let t := redcUnreduced N R N' T
  have hBase : (t * R) % N = T % N := redcUnreduced_mul_R_modEq T hN'
  change ((if t ≥ N then t - N else t) * R) % N = T % N
  split
  · next hge =>
      have hSub : ((t - N) * R + R * N) = t * R := by
        calc (t - N) * R + R * N
            = (t - N) * R + N * R := by rw [Nat.mul_comm R N]
          _ = ((t - N) + N) * R := (Nat.add_mul (t - N) N R).symm
          _ = t * R := by rw [Nat.sub_add_cancel hge]
      calc ((t - N) * R) % N
          = ((t - N) * R + R * N) % N := (Nat.add_mul_mod_self_right ((t - N) * R) R N).symm
        _ = (t * R) % N := by rw [hSub]
        _ = T % N := hBase
  · exact hBase

/-- **Theorem 5 (Exact Modular Equality of REDC):**
    For any `MontParams p` and `T < p.N * p.R`,
    `redc p.N p.R p.N' T = (T * p.Rinv) % p.N`. -/
theorem redc_correct (p : MontParams) {T : Nat} (hT : T < p.N * p.R) :
    redc p.N p.R p.N' T = (T * p.Rinv) % p.N := by
  have hLt : redc p.N p.R p.N' T < p.N := redc_lt_N p.hR_pos p.hN'_spec hT
  have hCong : (p.R * redc p.N p.R p.N' T) % p.N = (p.R * ((T * p.Rinv) % p.N)) % p.N := by
    rw [Nat.mul_comm p.R (redc p.N p.R p.N' T), redc_mul_R_modEq T p.hN'_spec]
    calc T % p.N
        = (T * 1) % p.N := by simp
      _ = ((T % p.N) * (1 % p.N)) % p.N := Nat.mul_mod T 1 p.N
      _ = ((T % p.N) * ((p.R * p.Rinv) % p.N)) % p.N := by rw [p.hRinv_spec]
      _ = (T * (p.R * p.Rinv)) % p.N := (Nat.mul_mod T (p.R * p.Rinv) p.N).symm
      _ = (p.R * (T * p.Rinv)) % p.N := by
          rw [← Nat.mul_assoc, Nat.mul_comm T p.R, Nat.mul_assoc]
      _ = ((p.R % p.N) * ((T * p.Rinv) % p.N)) % p.N := Nat.mul_mod p.R (T * p.Rinv) p.N
      _ = ((p.R % p.N) * (((T * p.Rinv) % p.N) % p.N)) % p.N := by rw [Nat.mod_mod]
      _ = (p.R * ((T * p.Rinv) % p.N)) % p.N := (Nat.mul_mod p.R ((T * p.Rinv) % p.N) p.N).symm
  have hModEq : (redc p.N p.R p.N' T) % p.N = ((T * p.Rinv) % p.N) % p.N :=
    modEq_cancel_left p.hRinv_spec hCong
  rw [Nat.mod_eq_of_lt hLt, Nat.mod_mod] at hModEq
  exact hModEq

/-! ## Section 4: Montgomery Domain Representation & Ring Homomorphism -/

/-- Canonical Montgomery domain encoding: `a ↦ (a * R) mod N`. -/
def toMont (p : MontParams) (a : Nat) : Nat := (a * p.R) % p.N

/-- Precomputed constant `R^2 mod N` used for division-free Montgomery conversion. -/
def montR2 (p : MontParams) : Nat := (p.R * p.R) % p.N

/-- Division-free Montgomery encoding via REDC: `REDC(a * (R^2 mod N))`. -/
def toMontViaRedc (p : MontParams) (a : Nat) : Nat :=
  redc p.N p.R p.N' (a * montR2 p)

/-- Decoding out of Montgomery domain: `REDC(aBar)`. -/
def fromMont (p : MontParams) (aBar : Nat) : Nat :=
  redc p.N p.R p.N' aBar

/-- Montgomery multiplication: `REDC(aBar * bBar)`. -/
def montMul (p : MontParams) (aBar bBar : Nat) : Nat :=
  redc p.N p.R p.N' (aBar * bBar)

/-- Montgomery identity element `1̄ = R mod N`. -/
def montOne (p : MontParams) : Nat := p.R % p.N

/-- Montgomery addition in `[0, N)`. -/
def montAdd (p : MontParams) (aBar bBar : Nat) : Nat :=
  let s := aBar + bBar
  if s ≥ p.N then s - p.N else s

/-- Montgomery subtraction in `[0, N)`. -/
def montSub (p : MontParams) (aBar bBar : Nat) : Nat :=
  if aBar ≥ bBar then aBar - bBar else aBar + p.N - bBar

theorem toMont_lt (p : MontParams) (a : Nat) : toMont p a < p.N :=
  Nat.mod_lt _ p.hN_pos

theorem montOne_lt (p : MontParams) : montOne p < p.N :=
  Nat.mod_lt _ p.hN_pos

theorem montOne_eq_toMont_one (p : MontParams) : montOne p = toMont p 1 := by
  unfold montOne toMont
  rw [Nat.one_mul]

/-- Round-trip decoding: `fromMont p (toMont p a) = a % p.N`. -/
theorem fromMont_toMont (p : MontParams) (a : Nat) :
    fromMont p (toMont p a) = a % p.N := by
  unfold fromMont toMont
  have hT : (a * p.R) % p.N < p.N * p.R := by
    have h1 : (a * p.R) % p.N < p.N := Nat.mod_lt _ p.hN_pos
    have h2 : p.N ≤ p.N * p.R := Nat.le_mul_of_pos_right p.N p.hR_pos
    omega
  rw [redc_correct p hT]
  calc (((a * p.R) % p.N) * p.Rinv) % p.N
      = ((((a * p.R) % p.N) % p.N) * (p.Rinv % p.N)) % p.N := Nat.mul_mod _ _ _
    _ = (((a * p.R) % p.N) * (p.Rinv % p.N)) % p.N := by rw [Nat.mod_mod]
    _ = ((a * p.R) * p.Rinv) % p.N := (Nat.mul_mod _ _ _).symm
    _ = (a * (p.R * p.Rinv)) % p.N := by rw [Nat.mul_assoc]
    _ = ((a % p.N) * ((p.R * p.Rinv) % p.N)) % p.N := Nat.mul_mod _ _ _
    _ = ((a % p.N) * (1 % p.N)) % p.N := by rw [p.hRinv_spec]
    _ = (a * 1) % p.N := (Nat.mul_mod _ _ _).symm
    _ = a % p.N := by simp

/-- Round-trip for canonical inputs `a < N`: `fromMont p (toMont p a) = a`. -/
theorem fromMont_toMont_of_lt (p : MontParams) {a : Nat} (ha : a < p.N) :
    fromMont p (toMont p a) = a := by
  rw [fromMont_toMont, Nat.mod_eq_of_lt ha]

/-- Reverse round-trip for canonical Montgomery values `aBar < N`:
    `toMont p (fromMont p aBar) = aBar`. -/
theorem toMont_fromMont_of_lt (p : MontParams) {aBar : Nat} (ha : aBar < p.N) :
    toMont p (fromMont p aBar) = aBar := by
  unfold toMont fromMont
  rw [redc_mul_R_modEq aBar p.hN'_spec, Nat.mod_eq_of_lt ha]

/-- Division-free conversion via `R^2 mod N` equals `toMont` whenever `a < R` (e.g. `a < N ≤ R`). -/
theorem toMontViaRedc_eq_toMont (p : MontParams) {a : Nat} (ha : a < p.R) :
    toMontViaRedc p a = toMont p a := by
  unfold toMontViaRedc montR2 toMont
  have hR2_lt : (p.R * p.R) % p.N < p.N := Nat.mod_lt _ p.hN_pos
  have hT : a * ((p.R * p.R) % p.N) < p.N * p.R := by
    calc a * ((p.R * p.R) % p.N)
        ≤ a * (p.N - 1) := Nat.mul_le_mul_left a (by omega)
      _ ≤ (p.R - 1) * (p.N - 1) := Nat.mul_le_mul_right (p.N - 1) (by omega)
      _ < p.R * p.N := by
          have h1 : (p.R - 1) * (p.N - 1) ≤ (p.R - 1) * p.N :=
            Nat.mul_le_mul_left (p.R - 1) (by omega)
          have h2 : (p.R - 1) * p.N + p.N = p.R * p.N := by
            have : (p.R - 1) + 1 = p.R := by omega
            calc (p.R - 1) * p.N + p.N = (p.R - 1) * p.N + 1 * p.N := by rw [Nat.one_mul]
              _ = ((p.R - 1) + 1) * p.N := (Nat.add_mul _ _ _).symm
              _ = p.R * p.N := by rw [this]
          omega
      _ = p.N * p.R := Nat.mul_comm p.R p.N
  rw [redc_correct p hT]
  calc (a * ((p.R * p.R) % p.N) * p.Rinv) % p.N
      = (((a * ((p.R * p.R) % p.N)) % p.N) * (p.Rinv % p.N)) % p.N := Nat.mul_mod _ _ _
    _ = ((((a % p.N) * (((p.R * p.R) % p.N) % p.N)) % p.N) * (p.Rinv % p.N)) % p.N := by
        rw [Nat.mul_mod a ((p.R * p.R) % p.N) p.N]
    _ = ((((a % p.N) * ((p.R * p.R) % p.N)) % p.N) * (p.Rinv % p.N)) % p.N := by
        rw [Nat.mod_mod]
    _ = (((a * (p.R * p.R)) % p.N) * (p.Rinv % p.N)) % p.N := by
        rw [← Nat.mul_mod a (p.R * p.R) p.N]
    _ = ((a * (p.R * p.R)) * p.Rinv) % p.N := (Nat.mul_mod _ _ _).symm
    _ = ((a * p.R) * (p.R * p.Rinv)) % p.N := by
        rw [Nat.mul_assoc a (p.R * p.R) p.Rinv, Nat.mul_assoc p.R p.R p.Rinv,
            ← Nat.mul_assoc a p.R (p.R * p.Rinv)]
    _ = (((a * p.R) % p.N) * ((p.R * p.Rinv) % p.N)) % p.N := Nat.mul_mod _ _ _
    _ = (((a * p.R) % p.N) * (1 % p.N)) % p.N := by rw [p.hRinv_spec]
    _ = ((a * p.R) * 1) % p.N := (Nat.mul_mod _ _ _).symm
    _ = (a * p.R) % p.N := by simp

/-- Bound helper: if `N ≤ R`, `a < N`, and `b < N`, then `a * b < N * R`. -/
theorem mul_lt_N_mul_R {N R a b : Nat} (hNR : N ≤ R) (ha : a < N) (hb : b < N) :
    a * b < N * R := by
  have hbR : b < R := Nat.lt_of_lt_of_le hb hNR
  have h1 : a * b ≤ (N - 1) * b := Nat.mul_le_mul_right b (by omega)
  have h2 : (N - 1) * b ≤ (N - 1) * R := Nat.mul_le_mul_left (N - 1) (Nat.le_of_lt hbR)
  have h3 : (N - 1) * R + R = N * R := by
    have hN : N > 0 := by omega
    calc (N - 1) * R + R = (N - 1) * R + 1 * R := by rw [Nat.one_mul]
      _ = ((N - 1) + 1) * R := (Nat.add_mul _ _ _).symm
      _ = N * R := by rw [Nat.sub_add_cancel hN]
  have hR : R > 0 := by omega
  omega

/-- Closure of `montMul` in `[0, N)` when `N ≤ R`. -/
theorem montMul_lt (p : MontParams) (hNR : p.N ≤ p.R)
    {aBar bBar : Nat} (ha : aBar < p.N) (hb : bBar < p.N) :
    montMul p aBar bBar < p.N :=
  redc_lt_N p.hR_pos p.hN'_spec (mul_lt_N_mul_R hNR ha hb)

/-- **Theorem 6 (Montgomery Multiplication Homomorphism):**
    For all `a b : Nat`, `montMul p (toMont p a) (toMont p b) = toMont p (a * b)`. -/
theorem montMul_toMont (p : MontParams) (hNR : p.N ≤ p.R) (a b : Nat) :
    montMul p (toMont p a) (toMont p b) = toMont p (a * b) := by
  unfold montMul toMont
  have hT : ((a * p.R) % p.N) * ((b * p.R) % p.N) < p.N * p.R :=
    mul_lt_N_mul_R hNR (Nat.mod_lt _ p.hN_pos) (Nat.mod_lt _ p.hN_pos)
  rw [redc_correct p hT]
  calc (((a * p.R) % p.N) * ((b * p.R) % p.N) * p.Rinv) % p.N
      = (((((a * p.R) % p.N) * ((b * p.R) % p.N)) % p.N) * (p.Rinv % p.N)) % p.N :=
          Nat.mul_mod _ _ _
    _ = ((((a * p.R) * (b * p.R)) % p.N) * (p.Rinv % p.N)) % p.N := by
          rw [← Nat.mul_mod (a * p.R) (b * p.R) p.N]
    _ = (((a * p.R) * (b * p.R)) * p.Rinv) % p.N := (Nat.mul_mod _ _ _).symm
    _ = (((a * b) * p.R) * (p.R * p.Rinv)) % p.N := by
          have : (a * p.R) * (b * p.R) * p.Rinv = ((a * b) * p.R) * (p.R * p.Rinv) := by
            calc (a * p.R) * (b * p.R) * p.Rinv
                = (a * p.R) * (b * (p.R * p.Rinv)) := by
                    rw [Nat.mul_assoc (a * p.R), Nat.mul_assoc b p.R p.Rinv]
              _ = a * (p.R * (b * (p.R * p.Rinv))) := Nat.mul_assoc _ _ _
              _ = a * ((p.R * b) * (p.R * p.Rinv)) := by rw [← Nat.mul_assoc p.R b]
              _ = a * ((b * p.R) * (p.R * p.Rinv)) := by rw [Nat.mul_comm p.R b]
              _ = (a * (b * p.R)) * (p.R * p.Rinv) := (Nat.mul_assoc _ _ _).symm
              _ = ((a * b) * p.R) * (p.R * p.Rinv) := by rw [Nat.mul_assoc a b p.R]
          rw [this]
    _ = ((((a * b) * p.R) % p.N) * ((p.R * p.Rinv) % p.N)) % p.N := Nat.mul_mod _ _ _
    _ = ((((a * b) * p.R) % p.N) * (1 % p.N)) % p.N := by rw [p.hRinv_spec]
    _ = (((a * b) * p.R) * 1) % p.N := (Nat.mul_mod _ _ _).symm
    _ = ((a * b) * p.R) % p.N := by simp

/-- Decoding a Montgomery product gives the exact modular product of decoded values. -/
theorem fromMont_montMul (p : MontParams) (hNR : p.N ≤ p.R)
    {aBar bBar : Nat} (ha : aBar < p.N) (hb : bBar < p.N) :
    fromMont p (montMul p aBar bBar) = (fromMont p aBar * fromMont p bBar) % p.N := by
  have ha' : aBar = toMont p (fromMont p aBar) := (toMont_fromMont_of_lt p ha).symm
  have hb' : bBar = toMont p (fromMont p bBar) := (toMont_fromMont_of_lt p hb).symm
  calc fromMont p (montMul p aBar bBar)
      = fromMont p (montMul p (toMont p (fromMont p aBar)) (toMont p (fromMont p bBar))) := by
          rw [← ha', ← hb']
    _ = fromMont p (toMont p (fromMont p aBar * fromMont p bBar)) := by
          rw [montMul_toMont p hNR]
    _ = (fromMont p aBar * fromMont p bBar) % p.N := fromMont_toMont p _

/-- Commutativity of Montgomery multiplication. -/
theorem montMul_comm (p : MontParams) (aBar bBar : Nat) :
    montMul p aBar bBar = montMul p bBar aBar := by
  unfold montMul
  rw [Nat.mul_comm aBar bBar]

/-- Associativity of Montgomery multiplication on `[0, N)`. -/
theorem montMul_assoc (p : MontParams) (hNR : p.N ≤ p.R)
    {aBar bBar cBar : Nat} (ha : aBar < p.N) (hb : bBar < p.N) (hc : cBar < p.N) :
    montMul p (montMul p aBar bBar) cBar = montMul p aBar (montMul p bBar cBar) := by
  rw [← toMont_fromMont_of_lt p ha, ← toMont_fromMont_of_lt p hb, ← toMont_fromMont_of_lt p hc]
  rw [montMul_toMont p hNR, montMul_toMont p hNR, montMul_toMont p hNR, montMul_toMont p hNR]
  rw [Nat.mul_assoc]

/-- Right multiplicative identity `montOne` on `[0, N)`. -/
theorem montMul_one_right (p : MontParams) (hNR : p.N ≤ p.R)
    {aBar : Nat} (ha : aBar < p.N) :
    montMul p aBar (montOne p) = aBar := by
  rw [← toMont_fromMont_of_lt p ha, montOne_eq_toMont_one, montMul_toMont p hNR]
  rw [Nat.mul_one, toMont_fromMont_of_lt p ha]

/-- Left multiplicative identity `montOne` on `[0, N)`. -/
theorem montMul_one_left (p : MontParams) (hNR : p.N ≤ p.R)
    {aBar : Nat} (ha : aBar < p.N) :
    montMul p (montOne p) aBar = aBar := by
  rw [montMul_comm, montMul_one_right p hNR ha]

/-- Additive homomorphism: `montAdd p (toMont p a) (toMont p b) = toMont p (a + b)`. -/
theorem montAdd_toMont (p : MontParams) (a b : Nat) :
    montAdd p (toMont p a) (toMont p b) = toMont p (a + b) := by
  unfold montAdd toMont
  dsimp only
  have ha : (a * p.R) % p.N < p.N := Nat.mod_lt _ p.hN_pos
  have hb : (b * p.R) % p.N < p.N := Nat.mod_lt _ p.hN_pos
  have hMod : ((a + b) * p.R) % p.N = ((a * p.R) % p.N + (b * p.R) % p.N) % p.N := by
    rw [Nat.add_mul, Nat.add_mod]
  rw [hMod]
  split
  · next hge =>
      have hlt : (a * p.R) % p.N + (b * p.R) % p.N - p.N < p.N := by omega
      have hsub : ((a * p.R) % p.N + (b * p.R) % p.N) % p.N =
                  ((a * p.R) % p.N + (b * p.R) % p.N - p.N) % p.N :=
        Nat.mod_eq_sub_mod hge
      rw [hsub, Nat.mod_eq_of_lt hlt]
  · next hlt =>
      exact (Nat.mod_eq_of_lt (by omega : (a * p.R) % p.N + (b * p.R) % p.N < p.N)).symm

/-- Closure of `montSub` in `[0, N)`. -/
theorem montSub_lt (p : MontParams) {aBar bBar : Nat} (ha : aBar < p.N) (hb : bBar < p.N) :
    montSub p aBar bBar < p.N := by
  unfold montSub
  split <;> omega

/-- Additive inverse soundness of `montSub`:
    `montAdd p (montSub p aBar bBar) bBar = aBar` for canonical `aBar, bBar < N`. -/
theorem montAdd_montSub_cancel (p : MontParams) {aBar bBar : Nat}
    (ha : aBar < p.N) (hb : bBar < p.N) :
    montAdd p (montSub p aBar bBar) bBar = aBar := by
  unfold montAdd montSub
  dsimp only
  split
  · next hge =>
      split <;> omega
  · next hlt =>
      split <;> omega

/-! ## Section 5: Multi-Limb Word-Wise Montgomery Reduction (`redcIter`) -/

/-- Word-wise iterated Montgomery reduction by base `B` (e.g., `B = 2^64`) using only
    the single-word constant `n0 = -N^{-1} mod B`.
    Performs `k` single-limb REDC steps, dividing out `B^k`. -/
def redcIter (N B n0 : Nat) : Nat → Nat → Nat
  | 0, T => T
  | k + 1, T => redcIter N B n0 k (redcUnreduced N B n0 T)

/-- Multi-limb REDC with final conditional subtraction. -/
def redcMultiLimb (N B n0 k T : Nat) : Nat :=
  let t := redcIter N B n0 k T
  if t ≥ N then t - N else t

/-- **Theorem 7 (Multi-Limb Congruence):**
    After `k` single-limb steps with `(N * n0 + 1) % B = 0`,
    `redcIter N B n0 k T * B^k ≡ T (mod N)`. -/
theorem redcIter_mul_pow_modEq {N B n0 : Nat} (hN0 : (N * n0 + 1) % B = 0) :
    ∀ k T : Nat, (redcIter N B n0 k T * B ^ k) % N = T % N
  | 0, T => by simp [redcIter]
  | k + 1, T => by
      unfold redcIter
      have ih := redcIter_mul_pow_modEq hN0 k (redcUnreduced N B n0 T)
      have hStep := redcUnreduced_mul_R_modEq (N := N) (R := B) (N' := n0) T hN0
      calc (redcIter N B n0 k (redcUnreduced N B n0 T) * B ^ (k + 1)) % N
          = ((redcIter N B n0 k (redcUnreduced N B n0 T) * B ^ k) * B) % N := by
              rw [Nat.pow_succ, Nat.mul_assoc]
        _ = (((redcIter N B n0 k (redcUnreduced N B n0 T) * B ^ k) % N) * (B % N)) % N :=
              Nat.mul_mod _ _ _
        _ = (((redcUnreduced N B n0 T) % N) * (B % N)) % N := by rw [ih]
        _ = (redcUnreduced N B n0 T * B) % N := (Nat.mul_mod _ _ _).symm
        _ = T % N := hStep

/-- Inductive range invariant for multi-limb REDC:
    if `S < N * (B^j + 1)`, then `redcIter N B n0 j S < 2 * N`. -/
theorem redcIter_lt_two_N_aux {N B n0 : Nat} (hB : B > 0) (hN0 : (N * n0 + 1) % B = 0) :
    ∀ j S : Nat, S < N * (B ^ j + 1) → redcIter N B n0 j S < 2 * N
  | 0, S, hS => by
      simp only [redcIter, Nat.pow_zero] at *
      omega
  | j + 1, S, hS => by
      unfold redcIter
      apply redcIter_lt_two_N_aux hB hN0 j
      let m := ((S % B) * n0) % B
      have hm_lt : m < B := Nat.mod_lt _ hB
      have hmul_eq : redcUnreduced N B n0 S * B = S + m * N :=
        redcUnreduced_mul_R_eq S hN0
      have hmN_le : m * N ≤ (B - 1) * N := Nat.mul_le_mul_right N (by omega)
      have hSum_lt : S + m * N < (N * (B ^ j + 1)) * B := by
        have h1 : (B - 1) * N + N = B * N := by
          calc (B - 1) * N + N = (B - 1) * N + 1 * N := by rw [Nat.one_mul]
            _ = ((B - 1) + 1) * N := (Nat.add_mul _ _ _).symm
            _ = B * N := by rw [Nat.sub_add_cancel hB]
        have h2 : N * (B ^ (j + 1) + 1) + (B - 1) * N = (N * (B ^ j + 1)) * B := by
          rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
          rw [Nat.add_mul, Nat.mul_assoc N (B ^ j) B]
          have hBN : B * N = N * B := Nat.mul_comm B N
          omega
        omega
      rw [← hmul_eq] at hSum_lt
      exact Nat.lt_of_mul_lt_mul_right hSum_lt

/-- **Theorem 8 (Multi-Limb Range Bound):**
    If `T < N * B^k`, then `redcIter N B n0 k T < 2 * N`.
    Crucially, even across `k` word-wise iterations, the result stays `< 2 * N`
    so a SINGLE final conditional subtraction suffices. -/
theorem redcIter_lt_two_N {N B n0 : Nat} (hB : B > 0) (hN0 : (N * n0 + 1) % B = 0)
    (k T : Nat) (hT : T < N * B ^ k) :
    redcIter N B n0 k T < 2 * N := by
  apply redcIter_lt_two_N_aux hB hN0 k T
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- **Theorem 9 (Multi-Limb Exact Equality with Full-Radix REDC):**
    When `T < N * B^k` and `(B^k * Rinv) % N = 1 % N`, `redcMultiLimb N B n0 k T`
    equals `(T * Rinv) % N` (identical to full-radix REDC with `R = B^k`). -/
theorem redcMultiLimb_correct {N B n0 k Rinv T : Nat}
    (hB : B > 0) (hN0 : (N * n0 + 1) % B = 0)
    (hRinv : (B ^ k * Rinv) % N = 1 % N)
    (hT : T < N * B ^ k) :
    redcMultiLimb N B n0 k T = (T * Rinv) % N := by
  unfold redcMultiLimb
  dsimp only
  let t := redcIter N B n0 k T
  have hBound : t < 2 * N := redcIter_lt_two_N hB hN0 k T hT
  have hLt : (if t ≥ N then t - N else t) < N := by
    split <;> omega
  have hCongBase : (t * B ^ k) % N = T % N :=
    redcIter_mul_pow_modEq hN0 k T
  have hCongOut : ((if t ≥ N then t - N else t) * B ^ k) % N = T % N := by
    split
    · next hge =>
        have hSub : (t - N) * B ^ k + B ^ k * N = t * B ^ k := by
          calc (t - N) * B ^ k + B ^ k * N
              = (t - N) * B ^ k + N * B ^ k := by rw [Nat.mul_comm (B ^ k) N]
            _ = ((t - N) + N) * B ^ k := (Nat.add_mul _ _ _).symm
            _ = t * B ^ k := by rw [Nat.sub_add_cancel hge]
        calc ((t - N) * B ^ k) % N
            = ((t - N) * B ^ k + B ^ k * N) % N :=
                (Nat.add_mul_mod_self_right ((t - N) * B ^ k) (B ^ k) N).symm
          _ = (t * B ^ k) % N := by rw [hSub]
          _ = T % N := hCongBase
    · exact hCongBase
  let out := if t ≥ N then t - N else t
  have hEq : (B ^ k * out) % N = (B ^ k * ((T * Rinv) % N)) % N := by
    rw [Nat.mul_comm (B ^ k) out, hCongOut]
    calc T % N
        = (T * 1) % N := by simp
      _ = ((T % N) * (1 % N)) % N := Nat.mul_mod T 1 N
      _ = ((T % N) * ((B ^ k * Rinv) % N)) % N := by rw [hRinv]
      _ = (T * (B ^ k * Rinv)) % N := (Nat.mul_mod T (B ^ k * Rinv) N).symm
      _ = (B ^ k * (T * Rinv)) % N := by
          rw [← Nat.mul_assoc, Nat.mul_comm T (B ^ k), Nat.mul_assoc]
      _ = ((B ^ k % N) * ((T * Rinv) % N)) % N := Nat.mul_mod (B ^ k) (T * Rinv) N
      _ = ((B ^ k % N) * (((T * Rinv) % N) % N)) % N := by rw [Nat.mod_mod]
      _ = (B ^ k * ((T * Rinv) % N)) % N := (Nat.mul_mod (B ^ k) ((T * Rinv) % N) N).symm
  have hCancel := modEq_cancel_left hRinv hEq
  rw [Nat.mod_eq_of_lt hLt, Nat.mod_mod] at hCancel
  exact hCancel

/-! ## Section 6: Binary Montgomery Modular Exponentiation (`montPow`) -/

/-- Structurally recursive binary square-and-multiply exponentiation in Montgomery domain.
    Structural recursion on `fuel` (with `fuel = exp`) ensures kernel reduction (`rfl`/`decide`). -/
def montPowFuel (p : MontParams) : Nat → Nat → Nat → Nat → Nat
  | 0, acc, _, _ => acc
  | fuel + 1, acc, baseBar, exp =>
      if exp = 0 then
        acc
      else
        let acc' := if exp % 2 = 1 then montMul p acc baseBar else acc
        let base' := montMul p baseBar baseBar
        montPowFuel p fuel acc' base' (exp / 2)

/-- Montgomery modular exponentiation: computes `baseBar^exp` in Montgomery domain. -/
def montPow (p : MontParams) (baseBar exp : Nat) : Nat :=
  montPowFuel p exp (montOne p) baseBar exp

/-- Loop invariant for `montPowFuel`:
    whenever `exp ≤ fuel`, `montPowFuel p fuel (toMont p a) (toMont p b) exp = toMont p (a * b^exp)`. -/
theorem montPowFuel_toMont (p : MontParams) (hNR : p.N ≤ p.R) :
    ∀ fuel a b exp : Nat, exp ≤ fuel →
      montPowFuel p fuel (toMont p a) (toMont p b) exp = toMont p (a * b ^ exp)
  | 0, a, b, exp, hle => by
      have h0 : exp = 0 := by omega
      subst h0
      simp [montPowFuel]
  | fuel + 1, a, b, exp, hle => by
      unfold montPowFuel
      split
      · next h0 =>
          subst h0
          simp
      · next hne =>
          have hDivLe : exp / 2 ≤ fuel := by omega
          have hSq : montMul p (toMont p b) (toMont p b) = toMont p (b * b) :=
            montMul_toMont p hNR b b
          dsimp only
          rw [hSq]
          split
          · next hOdd =>
              rw [montMul_toMont p hNR a b]
              rw [montPowFuel_toMont p hNR fuel (a * b) (b * b) (exp / 2) hDivLe]
              have hExp : 2 * (exp / 2) + 1 = exp := by omega
              have hPow : (a * b) * (b * b) ^ (exp / 2) = a * b ^ exp := by
                have hbb : (b * b) ^ (exp / 2) = b ^ (2 * (exp / 2)) := by
                  rw [← Nat.pow_two, ← Nat.pow_mul]
                rw [hbb, Nat.mul_assoc, ← Nat.pow_succ']
                have hsucc : (2 * (exp / 2)).succ = exp := hExp
                rw [hsucc]
              rw [hPow]
          · next hEven =>
              rw [montPowFuel_toMont p hNR fuel a (b * b) (exp / 2) hDivLe]
              have hExp : 2 * (exp / 2) = exp := by omega
              have hPow : a * (b * b) ^ (exp / 2) = a * b ^ exp := by
                have hbb : (b * b) ^ (exp / 2) = b ^ (2 * (exp / 2)) := by
                  rw [← Nat.pow_two, ← Nat.pow_mul]
                rw [hbb, hExp]
              rw [hPow]

/-- **Theorem 10 (Exactness of Montgomery Exponentiation):**
    `montPow p (toMont p base) exp = toMont p (base ^ exp)`. -/
theorem montPow_toMont (p : MontParams) (hNR : p.N ≤ p.R) (base exp : Nat) :
    montPow p (toMont p base) exp = toMont p (base ^ exp) := by
  unfold montPow
  rw [montOne_eq_toMont_one, montPowFuel_toMont p hNR exp 1 base exp (Nat.le_refl exp), Nat.one_mul]

/-- **Theorem 11 (End-to-End Modular Exponentiation Correctness):**
    Encoding `base`, running `montPow`, and decoding yields `(base ^ exp) % p.N`. -/
theorem fromMont_montPow_toMont (p : MontParams) (hNR : p.N ≤ p.R) (base exp : Nat) :
    fromMont p (montPow p (toMont p base) exp) = (base ^ exp) % p.N := by
  rw [montPow_toMont p hNR, fromMont_toMont]

/-! ## Section 7: Concrete Executable Witnesses (Verified via `rfl` / `decide`) -/

/-- Witness 1: `N = 13`, `R = 2^4 = 16`, constructed via Hensel lifting & Bezout. -/
def params13 : MontParams := mkPow2MontParams 13 4 (by decide)

theorem witness_params13_N' : params13.N' = 11 := rfl
theorem witness_params13_Rinv : params13.Rinv = 9 := rfl
theorem witness_params13_check : (13 * 11 + 1) % 16 = 0 ∧ (16 * 9) % 13 = 1 := by decide

/-- Witness 2: `montMul` on `7 * 10 = 70 ≡ 5 (mod 13)` via REDC. -/
theorem witness_montMul_13 :
    fromMont params13 (montMul params13 (toMont params13 7) (toMont params13 10)) = 5 := rfl

/-- Witness 3: Division-free `toMontViaRedc` matches `toMont` for `N = 13`. -/
theorem witness_toMontViaRedc_13 :
    toMontViaRedc params13 7 = toMont params13 7 := rfl

/-- Witness 4: Boundary case where `redcUnreduced ≥ N` (triggers subtraction branch `t - N`).
    For `N = 13, R = 16, N' = 11`, `aBar = 12, bBar = 11`, `T = 132 < 208 = 13 * 16`,
    `redcUnreduced = 18 ≥ 13`, and `redc = 5`. -/
theorem witness_subtraction_branch_triggered :
    redcUnreduced 13 16 11 (12 * 11) = 18 ∧
    redc 13 16 11 (12 * 11) = 5 ∧
    (5 * 16) % 13 = (12 * 11) % 13 := by decide

/-- Witness 5: Boundary case where `redcUnreduced < N` (no subtraction needed). -/
theorem witness_no_subtraction_branch :
    redcUnreduced 13 16 11 (5 * 7) = 3 ∧
    redc 13 16 11 (5 * 7) = 3 ∧
    (3 * 16) % 13 = (5 * 7) % 13 := by decide

/-- Witness 6: Larger prime `N = 97`, `R = 2^7 = 128`, modular exponentiation `5^17 mod 97 = 83`. -/
def params97 : MontParams := mkPow2MontParams 97 7 (by decide)

theorem witness_montPow_97 :
    fromMont params97 (montPow params97 (toMont params97 5) 17) = (5 ^ 17) % 97 := rfl

theorem witness_montPow_97_val :
    fromMont params97 (montPow params97 (toMont params97 5) 17) = 83 := rfl

/-- Witness 7: Composite odd modulus `N = 15`, `R = 2^4 = 16`, `7^5 mod 15 = 7`. -/
def params15 : MontParams := mkPow2MontParams 15 4 (by decide)

theorem witness_composite_odd_15 :
    fromMont params15 (montPow params15 (toMont params15 7) 5) = 7 ∧
    (7 ^ 5) % 15 = 7 := by decide

/-- Witness 8: Multi-limb word-wise REDC (`B = 16`, `k = 2` limbs, `B^2 = 256`, `N = 251`, `n0 = 13`).
    Verifies exact agreement between 2-limb word-wise `redcMultiLimb` and full-radix `redc`! -/
def params251 : MontParams := mkPow2MontParams 251 8 (by decide)

theorem witness_multi_limb_251 :
    (251 * 13 + 1) % 16 = 0 ∧
    redcMultiLimb 251 16 13 2 (123 * 217) = redc params251.N params251.R params251.N' (123 * 217) ∧
    redcMultiLimb 251 16 13 2 (123 * 217) = ((123 * 217) * params251.Rinv) % 251 := by decide

/-- Witness 9: 32-bit prime `N = 1000000007`, `R = 2^32`, 5-step Hensel-Newton inverse check. -/
theorem witness_prime_1e9p7_hensel :
    (1000000007 * montNPrimePow2 1000000007 32 + 1) % (2 ^ 32) = 0 := by decide

/-! ## Section 8: Negative Counterexample Theorems (Precondition Necessity) -/

/-- **Counterexample 1 (General Impossibility for Even Modulus):**
    No Montgomery constant `N'` exists when both `N` and `R` are even (`R > 0`). -/
theorem counterexample_even_modulus_impossible (N R N' : Nat)
    (hNeven : N % 2 = 0) (hReven : R % 2 = 0) (_hRpos : R > 0) :
    (N * N' + 1) % R ≠ 0 := by
  intro hZero
  have h2dvdR : 2 ∣ R := Nat.dvd_of_mod_eq_zero hReven
  have hMod2 : (N * N' + 1) % 2 = 0 := by
    have h1 := Nat.mod_mod_of_dvd (N * N' + 1) h2dvdR
    rw [hZero] at h1
    simpa using h1.symm
  have hProdEven : (N * N') % 2 = 0 := by
    rw [Nat.mul_mod, hNeven]
    simp
  have hOdd : (N * N' + 1) % 2 = 1 := by
    rw [Nat.add_mod, hProdEven]
  omega

/-- Concrete instance of Counterexample 1 for `N = 14, R = 16`. -/
theorem counterexample_even_14_16 (N' : Nat) : (14 * N' + 1) % 16 ≠ 0 :=
  counterexample_even_modulus_impossible 14 16 N' (by decide) (by decide) (by decide)

/-- **Counterexample 2 (Input Overflow `T ≥ N * R`):**
    When `T ≥ N * R`, `redcUnreduced` can reach `≥ 2 * N` and a single conditional
    subtraction FAILS to reduce the output below `N` (`redc N R N' T ≥ N`). -/
theorem counterexample_input_overflow_breaks_range :
    ∃ (N R N' T : Nat),
      N > 0 ∧ R > 0 ∧ (N * N' + 1) % R = 0 ∧
      T ≥ N * R ∧
      redcUnreduced N R N' T ≥ 2 * N ∧
      redc N R N' T ≥ N :=
  ⟨13, 16, 11, 2 * 13 * 16, by decide⟩

/-- **Counterexample 3 (Necessity of Final Conditional Subtraction):**
    Even when `aBar < N`, `bBar < N`, `N ≤ R`, and `T = aBar * bBar < N * R`,
    `redcUnreduced` can be `≥ N`, proving the final `if t ≥ N then t - N else t`
    step cannot be omitted. -/
theorem counterexample_subtraction_necessary :
    ∃ (N R N' aBar bBar : Nat),
      N > 0 ∧ N ≤ R ∧ (N * N' + 1) % R = 0 ∧
      aBar < N ∧ bBar < N ∧ aBar * bBar < N * R ∧
      redcUnreduced N R N' (aBar * bBar) ≥ N :=
  ⟨13, 16, 11, 12, 11, by decide⟩

/-- **Counterexample 4 (Invalid `N'` Breaks Exact Divisibility and Congruence):**
    If `(N * N' + 1) % R ≠ 0`, `T + m * N` is not divisible by `R`, and REDC
    fails the fundamental congruence `(redc N R N' T * R) % N = T % N`. -/
theorem counterexample_bad_NPrime_breaks_congruence :
    ∃ (N R N'_bad T : Nat),
      N > 0 ∧ R > 0 ∧ (N * N'_bad + 1) % R ≠ 0 ∧
      T < N * R ∧
      (T + (((T % R) * N'_bad) % R) * N) % R ≠ 0 ∧
      (redc N R N'_bad T * R) % N ≠ T % N :=
  ⟨13, 16, 1, 5, by decide⟩

/-- **Counterexample 5 (Radix Too Small `R < N` Breaks `montMul` Closure):**
    For odd `N = 15` and `R = 8 < N` (`N' = 1`, `(15 * 1 + 1) % 8 = 0`),
    there exist canonical Montgomery values `aBar = 14 < N` and `bBar = 14 < N`
    whose product `aBar * bBar = 196 ≥ 120 = N * R` overflows REDC and yields
    `redc N R N' (aBar * bBar) ≥ N`! -/
theorem counterexample_small_radix_breaks_montMul_closure :
    ∃ (N R N' aBar bBar : Nat),
      N % 2 = 1 ∧ R > 0 ∧ R < N ∧ (N * N' + 1) % R = 0 ∧
      aBar < N ∧ bBar < N ∧
      aBar * bBar ≥ N * R ∧
      redc N R N' (aBar * bBar) ≥ N :=
  ⟨15, 8, 1, 14, 14, by decide⟩

end ZedVerify.MontgomeryRedcModularExactSound
