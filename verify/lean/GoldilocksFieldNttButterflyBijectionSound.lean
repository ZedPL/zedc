/-
  Wave 90 Formal Proof (`w90_lean_17_goldilocks_ntt`):
  Goldilocks Prime Field `p = 2^64 - 2^32 + 1` Radix-2 NTT Butterfly Invertibility
  & Cyclic Convolution Theorem Soundness.

  Standalone zero-trust Lean 4.36.0 mechanization (`Init` only; zero Mathlib imports,
  zero `sorry`, zero `admit`, zero custom `axiom`, zero `unsafe`, zero `implemented_by`,
  zero `native_decide`).

  Models and proves:
    Part 1 — Goldilocks Prime Modulus `P = 2^64 - 2^32 + 1` & 128-Bit Fast Reduction
      - `P_value`, `P_pos`, `P_gt_one`, `P_odd`, `P_minus_one_two_adicity`
      - `two_pow_64_mod_P` (`2^64 ≡ 2^32 - 1 (mod P)`)
      - `two_pow_96_mod_P` (`2^96 ≡ -1 (mod P)`)
      - `goldilocksReduce128_sound` (`lo + hi_lo * ε - hi_hi ≡ x (mod P)`)
    Part 2 — Goldilocks Field Arithmetic (`Fp`) & Ring Laws
      - Canonical representation `Fp := { val : Nat // val < P }` with `add`, `sub`, `neg`,
        `mul`, `pow`, structural binary exponentiation `fpPowFuel`, and `inv2 = (P + 1) / 2`
      - Full commutative ring axioms + `two_mul_inv2` + `fpPowFuel_eq_pow`
    Part 3 — Radix-2 Cooley-Tukey (DIT) & Gentleman-Sande (DIF) Butterfly Bijectivity
      - `ctButterfly_left_inv`, `ctButterfly_right_inv`, `ctButterfly_injective`,
        `ctButterfly_surjective`
      - `gsButterfly_left_inv`, `gsButterfly_right_inv`, `gsButterfly_injective`,
        `gsButterfly_surjective`
      - `gs_after_ct_unscaled_doubles` (deferred `1/N` normalization)
      - `ctButterflyLayer_left_inv`
    Part 4 — Finite Sums, Geometric Orthogonality & Radix-2 Cooley-Tukey Decomposition
      - `sumRange_add`, `sumRange_mul_left`, `sumRange_mul_right`, `sumRange_swap`,
        `sumRange_single`, `sumRange_even_odd_split`
      - `sumRange_geometric_identity`, `root_orthogonality_zero`, `root_orthogonality_one`
      - `radix2_ct_butterfly_split` (proving `nttEval (2*m)` decomposes into `ctButterfly`
        applied to even/odd half-size `nttEval m`)
    Part 5 — General Size-`N` NTT Inversion & Cyclic Convolution Theorem
      - `cyclicConv_eq_cyclicConvShift`, `nttEval_linear`
      - `intt_ntt_inverse`, `ntt_intt_inverse`
      - `ntt_cyclicConv_sound` (`NTT(a ⋆ b)[k] = NTT(a)[k] * NTT(b)[k]`)
      - `ntt_pointwise_mul_eq_cyclicConv` (`INTT(NTT(a) ⊙ NTT(b)) = a ⋆ b`)
    Part 6 — Executable Radix-2 Butterfly NTT, Concrete `rfl`/`decide` Witnesses &
             Negative-Control Refutation Theorems (`¬ ...`)
    Part 7 — Master Soundness Theorem & `#print axioms` Audit
-/

namespace ZedVerify.GoldilocksFieldNttButterflyBijectionSound

/-! ### Part 1: Goldilocks Prime Modulus `P = 2^64 - 2^32 + 1` & Fast Reduction -/

/-- The Goldilocks prime modulus `P = 2^64 - 2^32 + 1 = 0xFFFFFFFF00000001`. -/
def P : Nat := 2 ^ 64 - 2 ^ 32 + 1

/-- The Goldilocks reduction constant `EPSILON = 2^32 - 1 = 0xFFFFFFFF`. -/
def EPSILON : Nat := 2 ^ 32 - 1

theorem P_value : P = 18446744069414584321 := by decide

theorem P_pos : 0 < P := by decide

theorem P_gt_one : 1 < P := by decide

theorem P_odd : P % 2 = 1 := by decide

theorem P_minus_one_two_adicity : P - 1 = 2 ^ 32 * (2 ^ 32 - 1) := by decide

/-- Fundamental Goldilocks congruence: `2^64 ≡ 2^32 - 1 (mod P)`. -/
theorem two_pow_64_mod_P : 2 ^ 64 % P = EPSILON := by decide

/-- Secondary Goldilocks congruence: `2^96 ≡ -1 (mod P)`. -/
theorem two_pow_96_mod_P : 2 ^ 96 % P = P - 1 := by decide

/-- Goldilocks 128-bit fast reduction: splits `x = lo + 2^64 * hi_lo + 2^96 * hi_hi`
    and folds `2^64 ↦ EPSILON` and `2^96 ↦ -1 (mod P)`. -/
def goldilocksReduce128 (x : Nat) : Nat :=
  let lo := x % (2 ^ 64)
  let hi := x / (2 ^ 64)
  let hi_lo := hi % (2 ^ 32)
  let hi_hi := hi / (2 ^ 32)
  (lo + hi_lo * EPSILON + (P - hi_hi % P)) % P

/-- Exact modular soundness of Goldilocks 128-bit reduction for all `x : Nat`. -/
theorem goldilocksReduce128_sound (x : Nat) : goldilocksReduce128 x = x % P := by
  unfold goldilocksReduce128
  dsimp only
  have hsplit1 : x = x % 2 ^ 64 + 2 ^ 64 * (x / 2 ^ 64) := by
    have h := Nat.div_add_mod x (2 ^ 64)
    omega
  have hsplit2 : x / 2 ^ 64 = (x / 2 ^ 64) % 2 ^ 32 + 2 ^ 32 * (x / 2 ^ 64 / 2 ^ 32) := by
    have h := Nat.div_add_mod (x / 2 ^ 64) (2 ^ 32)
    omega
  have hpow96 : 2 ^ 64 * 2 ^ 32 = 2 ^ 96 := by decide
  have hx : x = x % 2 ^ 64 + (x / 2 ^ 64) % 2 ^ 32 * 2 ^ 64 + (x / 2 ^ 64 / 2 ^ 32) * 2 ^ 96 := by
    calc
      x = x % 2 ^ 64 + 2 ^ 64 * ((x / 2 ^ 64) % 2 ^ 32 + 2 ^ 32 * (x / 2 ^ 64 / 2 ^ 32)) := by
            conv => lhs; rw [hsplit1, hsplit2]
      _ = x % 2 ^ 64 + 2 ^ 64 * ((x / 2 ^ 64) % 2 ^ 32) + 2 ^ 64 * (2 ^ 32 * (x / 2 ^ 64 / 2 ^ 32)) := by
            rw [Nat.mul_add, Nat.add_assoc]
      _ = x % 2 ^ 64 + (x / 2 ^ 64) % 2 ^ 32 * 2 ^ 64 + (x / 2 ^ 64 / 2 ^ 32) * 2 ^ 96 := by
            rw [Nat.mul_comm (2 ^ 64) ((x / 2 ^ 64) % 2 ^ 32)]
            rw [← Nat.mul_assoc, hpow96, Nat.mul_comm (2 ^ 96)]
  let lo := x % 2 ^ 64
  let hi_lo := (x / 2 ^ 64) % 2 ^ 32
  let hi_hi := x / 2 ^ 64 / 2 ^ 32
  have h1 : (hi_lo * 2 ^ 64) % P = (hi_lo * EPSILON) % P := by
    rw [Nat.mul_mod, two_pow_64_mod_P, Nat.mod_mul_mod]
  have h2 : (hi_hi * 2 ^ 96) % P = (P - hi_hi % P) % P := by
    have hlt : hi_hi % P < P := Nat.mod_lt hi_hi P_pos
    have hmul : (hi_hi * 2 ^ 96) % P = ((hi_hi % P) * (P - 1)) % P := by
      rw [Nat.mul_mod, two_pow_96_mod_P]
    rw [hmul]
    by_cases hz : hi_hi % P = 0
    · simp [hz]
    · have hpos : 0 < hi_hi % P := Nat.pos_of_ne_zero hz
      have hsub : (hi_hi % P) * (P - 1) + (hi_hi % P) = (hi_hi % P) * P := by
        calc
          (hi_hi % P) * (P - 1) + (hi_hi % P)
            = (hi_hi % P) * (P - 1) + (hi_hi % P) * 1 := by rw [Nat.mul_one]
          _ = (hi_hi % P) * ((P - 1) + 1) := by rw [← Nat.mul_add]
          _ = (hi_hi % P) * P := by
                have hP : P - 1 + 1 = P := Nat.sub_add_cancel (Nat.le_of_lt P_gt_one)
                rw [hP]
      have hdecomp : (hi_hi % P) * (P - 1) = (hi_hi % P - 1) * P + (P - hi_hi % P) := by
        have h1' : (hi_hi % P - 1) * P + P = (hi_hi % P) * P := by
          calc
            (hi_hi % P - 1) * P + P = (hi_hi % P - 1) * P + 1 * P := by rw [Nat.one_mul]
            _ = (hi_hi % P - 1 + 1) * P := by rw [← Nat.add_mul]
            _ = (hi_hi % P) * P := by rw [Nat.sub_add_cancel hpos]
        omega
      rw [hdecomp, Nat.mul_comm (hi_hi % P - 1) P, Nat.mul_add_mod]
  calc
    (lo + hi_lo * EPSILON + (P - hi_hi % P)) % P
      = ((lo + hi_lo * EPSILON) % P + (P - hi_hi % P) % P) % P := by
          rw [Nat.add_mod]
    _ = ((lo % P + (hi_lo * EPSILON) % P) % P + (P - hi_hi % P) % P) % P := by
          rw [Nat.add_mod lo]
    _ = ((lo % P + (hi_lo * 2 ^ 64) % P) % P + (hi_hi * 2 ^ 96) % P) % P := by
          rw [← h1, ← h2]
    _ = ((lo + hi_lo * 2 ^ 64) % P + (hi_hi * 2 ^ 96) % P) % P := by
          rw [← Nat.add_mod lo (hi_lo * 2 ^ 64) P]
    _ = (lo + hi_lo * 2 ^ 64 + hi_hi * 2 ^ 96) % P := by
          rw [← Nat.add_mod]
    _ = x % P := by rw [← hx]

/-! ### Part 2: Canonical Goldilocks Field Arithmetic (`Fp`) & Ring Laws -/

/-- Canonical element of the Goldilocks prime field `GF(P)`. -/
structure Fp where
  val : Nat
  hlt : val < P
  deriving DecidableEq, Repr

namespace Fp

theorem ext {a b : Fp} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only [mk.injEq]; exact h

def ofNat (n : Nat) : Fp := ⟨n % P, Nat.mod_lt n P_pos⟩

def zero : Fp := ⟨0, P_pos⟩
def one : Fp := ⟨1, P_gt_one⟩
def two : Fp := ofNat 2

/-- Multiplicative inverse of `2` in `GF(P)`: `(P + 1) / 2 = 9223372034707292161`. -/
def inv2 : Fp := ofNat ((P + 1) / 2)

def add (a b : Fp) : Fp := ofNat (a.val + b.val)
def neg (a : Fp) : Fp := ofNat (P - a.val)
def sub (a b : Fp) : Fp := ofNat (a.val + (P - b.val))
def mul (a b : Fp) : Fp := ofNat (a.val * b.val)

/-- Structural exponentiation in `GF(P)`. -/
def pow (a : Fp) : Nat → Fp
  | 0 => one
  | n + 1 => mul (pow a n) a

instance : Zero Fp := ⟨zero⟩
instance : One Fp := ⟨one⟩
instance : Add Fp := ⟨add⟩
instance : Sub Fp := ⟨sub⟩
instance : Neg Fp := ⟨neg⟩
instance : Mul Fp := ⟨mul⟩
instance : HPow Fp Nat Fp := ⟨pow⟩

/-- Fuel-bounded square-and-multiply exponentiation in `GF(P)` (structurally recursive
    on `fuel`, so it reduces directly in the Lean kernel under `rfl`/`decide`). -/
def fpPowFuel : Nat → Fp → Nat → Fp
  | 0, _, _ => 1
  | fuel + 1, base, exp =>
      if exp = 0 then 1
      else
        let half := fpPowFuel fuel base (exp / 2)
        let sq := half * half
        if exp % 2 = 1 then sq * base else sq

theorem ofNat_val (n : Nat) : (ofNat n).val = n % P := rfl
theorem ofNat_mod (n : Nat) : ofNat (n % P) = ofNat n := ext (Nat.mod_mod n P)
theorem ofNat_val_self (a : Fp) : ofNat a.val = a := ext (Nat.mod_eq_of_lt a.hlt)

theorem add_val (a b : Fp) : (a + b).val = (a.val + b.val) % P := rfl
theorem neg_val (a : Fp) : (-a).val = (P - a.val) % P := rfl
theorem sub_val (a b : Fp) : (a - b).val = (a.val + (P - b.val)) % P := rfl
theorem mul_val (a b : Fp) : (a * b).val = (a.val * b.val) % P := rfl

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  apply ext
  change (m + n) % P = (m % P + n % P) % P
  exact Nat.add_mod m n P

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  apply ext
  change (m * n) % P = (m % P * (n % P)) % P
  exact Nat.mul_mod m n P

theorem add_comm (a b : Fp) : a + b = b + a := by
  apply ext; change (a.val + b.val) % P = (b.val + a.val) % P
  rw [Nat.add_comm]

theorem add_assoc (a b c : Fp) : (a + b) + c = a + (b + c) := by
  apply ext
  change ((a.val + b.val) % P + c.val) % P = (a.val + (b.val + c.val) % P) % P
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem add_zero (a : Fp) : a + 0 = a := by
  apply ext
  change (a.val + 0) % P = a.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt a.hlt]

theorem zero_add (a : Fp) : 0 + a = a := by
  rw [add_comm, add_zero]

theorem add_neg (a : Fp) : a + (-a) = 0 := by
  apply ext
  change (a.val + (P - a.val) % P) % P = 0
  rw [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt a.hlt), Nat.mod_self]

theorem neg_add (a : Fp) : (-a) + a = 0 := by
  rw [add_comm, add_neg]

theorem sub_eq_add_neg (a b : Fp) : a - b = a + (-b) := by
  apply ext
  change (a.val + (P - b.val)) % P = (a.val + (P - b.val) % P) % P
  rw [Nat.add_mod_mod]

theorem sub_self (a : Fp) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg]

theorem add_sub_cancel (a b : Fp) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg, add_zero]

theorem sub_add_cancel (a b : Fp) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add, add_zero]

theorem neg_neg (a : Fp) : -(-a) = a := by
  calc
    -(-a) = -(-a) + 0 := (add_zero _).symm
    _ = -(-a) + ((-a) + a) := by rw [neg_add]
    _ = (-(-a) + (-a)) + a := (add_assoc _ _ _).symm
    _ = 0 + a := by rw [neg_add]
    _ = a := zero_add _

theorem mul_comm (a b : Fp) : a * b = b * a := by
  apply ext; change (a.val * b.val) % P = (b.val * a.val) % P
  rw [Nat.mul_comm]

theorem mul_assoc (a b c : Fp) : (a * b) * c = a * (b * c) := by
  apply ext
  change ((a.val * b.val) % P * c.val) % P = (a.val * ((b.val * c.val) % P)) % P
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem mul_one (a : Fp) : a * 1 = a := by
  apply ext
  change (a.val * 1) % P = a.val
  rw [Nat.mul_one, Nat.mod_eq_of_lt a.hlt]

theorem one_mul (a : Fp) : 1 * a = a := by
  rw [mul_comm, mul_one]

theorem mul_zero (a : Fp) : a * 0 = 0 := by
  apply ext
  change (a.val * 0) % P = 0
  simp

theorem zero_mul (a : Fp) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem left_distrib (a b c : Fp) : a * (b + c) = a * b + a * c := by
  apply ext
  change (a.val * ((b.val + c.val) % P)) % P = ((a.val * b.val) % P + (a.val * c.val) % P) % P
  rw [Nat.mul_mod_mod, Nat.mul_add, ← Nat.add_mod]

theorem right_distrib (a b c : Fp) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_neg (a b : Fp) : a * (-b) = -(a * b) := by
  calc
    a * (-b) = 0 + a * (-b) := (zero_add _).symm
    _ = (-(a * b) + a * b) + a * (-b) := by rw [neg_add]
    _ = -(a * b) + (a * b + a * (-b)) := add_assoc _ _ _
    _ = -(a * b) + a * (b + (-b)) := by rw [← left_distrib]
    _ = -(a * b) + 0 := by rw [add_neg, mul_zero]
    _ = -(a * b) := add_zero _

theorem neg_mul (a b : Fp) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (a b c : Fp) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : Fp) : (a - b) * c = a * c - b * c := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

theorem add_self_eq_two_mul (a : Fp) : a + a = two * a := by
  have h2 : two = 1 + 1 := by decide
  rw [h2, right_distrib, one_mul]

/-- `2 * inv2 = 1` in `GF(P)`. -/
theorem two_mul_inv2 : two * inv2 = 1 := by decide

theorem inv2_mul_two : inv2 * two = 1 := by decide

theorem pow_zero (a : Fp) : a ^ 0 = 1 := rfl
theorem pow_succ (a : Fp) (n : Nat) : a ^ (n + 1) = a ^ n * a := rfl
theorem pow_one (a : Fp) : a ^ 1 = a := by simp [pow_succ, pow_zero, one_mul]

theorem one_pow (n : Nat) : (1 : Fp) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, mul_one]

theorem pow_add (a : Fp) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp [pow_zero, mul_one]
  | succ n ih => rw [← Nat.add_assoc, pow_succ, pow_succ, ih, mul_assoc]

theorem pow_mul (a : Fp) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp [pow_zero]
  | succ n ih => rw [Nat.mul_succ, pow_add, pow_succ, ih]

theorem mul_pow (a b : Fp) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp [pow_zero, mul_one]
  | succ n ih =>
      rw [pow_succ, pow_succ, pow_succ, ih]
      calc
        a ^ n * b ^ n * (a * b) = a ^ n * (b ^ n * (a * b)) := by rw [mul_assoc]
        _ = a ^ n * (a * (b ^ n * b)) := by
              rw [← mul_assoc (b ^ n) a b, mul_comm (b ^ n) a, mul_assoc a (b ^ n) b]
        _ = a ^ n * a * (b ^ n * b) := by rw [← mul_assoc]

/-- Exactness of fuel-bounded binary exponentiation `fpPowFuel` whenever `exp < 2 ^ fuel`. -/
theorem fpPowFuel_eq_pow : ∀ (fuel : Nat) (base : Fp) (exp : Nat),
    exp < 2 ^ fuel → fpPowFuel fuel base exp = base ^ exp
  | 0, base, exp, hlt => by
      have h0 : exp = 0 := by omega
      subst h0
      rfl
  | fuel + 1, base, exp, hlt => by
      unfold fpPowFuel
      split
      · rename_i h0
        subst h0
        rfl
      · rename_i hne
        have hhalf_lt : exp / 2 < 2 ^ fuel := by
          have hpow : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := Nat.pow_succ 2 fuel
          omega
        dsimp only
        rw [fpPowFuel_eq_pow fuel base (exp / 2) hhalf_lt]
        have hsq : base ^ (exp / 2) * base ^ (exp / 2) = base ^ (2 * (exp / 2)) := by
          rw [← pow_add, Nat.two_mul]
        split
        · rename_i hodd
          rw [hsq, ← pow_succ]
          have hdecomp : 2 * (exp / 2) + 1 = exp := by omega
          rw [hdecomp]
        · rename_i heven
          rw [hsq]
          have hdecomp : 2 * (exp / 2) = exp := by omega
          rw [hdecomp]

end Fp

/-! ### Part 3: Radix-2 Cooley-Tukey & Gentleman-Sande Butterfly Bijectivity -/

/-- Cooley-Tukey (Decimation-in-Time) radix-2 butterfly: `(a, b) ↦ (a + w*b, a - w*b)`. -/
def ctButterfly (w a b : Fp) : Fp × Fp :=
  let t := w * b
  (a + t, a - t)

/-- Gentleman-Sande (Decimation-in-Frequency) radix-2 butterfly: `(a, b) ↦ (a + b, w*(a - b))`. -/
def gsButterfly (w a b : Fp) : Fp × Fp :=
  (a + b, w * (a - b))

/-- Scaled inverse of the Cooley-Tukey butterfly using `wInv` (where `w * wInv = 1`). -/
def invCtButterfly (wInv a b : Fp) : Fp × Fp :=
  (Fp.inv2 * (a + b), Fp.inv2 * wInv * (a - b))

/-- Scaled inverse of the Gentleman-Sande butterfly using `wInv` (where `w * wInv = 1`). -/
def invGsButterfly (wInv a b : Fp) : Fp × Fp :=
  let t := wInv * b
  (Fp.inv2 * (a + t), Fp.inv2 * (a - t))

/-- Unscaled Gentleman-Sande after Cooley-Tukey doubles both coordinates `(2a, 2b)`,
    justifying deferred single-pass `1/N` scaling at the end of an inverse NTT. -/
theorem gs_after_ct_unscaled_doubles (w wInv a b : Fp) (hw : w * wInv = 1) :
    let p := ctButterfly w a b
    gsButterfly wInv p.1 p.2 = (Fp.two * a, Fp.two * b) := by
  dsimp only [ctButterfly, gsButterfly]
  apply Prod.ext
  · calc
      (a + w * b) + (a - w * b) = (a + a) + (w * b - w * b) := by
            rw [Fp.sub_eq_add_neg, Fp.sub_eq_add_neg]
            rw [Fp.add_assoc a (w * b), ← Fp.add_assoc (w * b) a, Fp.add_comm (w * b) a]
            rw [Fp.add_assoc a (w * b), ← Fp.add_assoc a a]
      _ = Fp.two * a + 0 := by rw [Fp.add_self_eq_two_mul, Fp.sub_self]
      _ = Fp.two * a := Fp.add_zero _
  · have hsub : (a + w * b) - (a - w * b) = Fp.two * (w * b) := by
      have h1 : (a + w * b) - (a - w * b) + (a - w * b) = a + w * b := Fp.sub_add_cancel _ _
      have h2 : Fp.two * (w * b) + (a - w * b) = a + w * b := by
        rw [← Fp.add_self_eq_two_mul, Fp.sub_eq_add_neg]
        rw [Fp.add_assoc (w * b) (w * b), Fp.add_comm (w * b) (a + -(w * b))]
        rw [Fp.add_assoc a (-(w * b)), Fp.neg_add, Fp.add_zero, Fp.add_comm]
      have h3 : (a + w * b) - (a - w * b) + (a - w * b) = Fp.two * (w * b) + (a - w * b) := by
        rw [h1, h2]
      have h4 := congrArg (· - (a - w * b)) h3
      simpa [Fp.add_sub_cancel] using h4
    rw [hsub]
    calc
      wInv * (Fp.two * (w * b)) = Fp.two * ((w * wInv) * b) := by
            rw [← Fp.mul_assoc, Fp.mul_comm wInv Fp.two, Fp.mul_assoc Fp.two wInv (w * b)]
            rw [← Fp.mul_assoc wInv w b, Fp.mul_comm wInv w]
      _ = Fp.two * (1 * b) := by rw [hw]
      _ = Fp.two * b := by rw [Fp.one_mul]

/-- Left invertibility of Cooley-Tukey butterfly for any invertible twiddle `w`. -/
theorem ctButterfly_left_inv (w wInv a b : Fp) (hw : w * wInv = 1) :
    let p := ctButterfly w a b
    invCtButterfly wInv p.1 p.2 = (a, b) := by
  have hgs := gs_after_ct_unscaled_doubles w wInv a b hw
  dsimp only [ctButterfly, gsButterfly, invCtButterfly] at hgs ⊢
  have h1 : (a + w * b) + (a - w * b) = Fp.two * a := congrArg Prod.fst hgs
  have h2 : wInv * ((a + w * b) - (a - w * b)) = Fp.two * b := congrArg Prod.snd hgs
  apply Prod.ext
  · rw [h1, ← Fp.mul_assoc, Fp.inv2_mul_two, Fp.one_mul]
  · rw [Fp.mul_assoc, h2, ← Fp.mul_assoc, Fp.inv2_mul_two, Fp.one_mul]

/-- Right invertibility of Cooley-Tukey butterfly for any invertible twiddle `w`. -/
theorem ctButterfly_right_inv (w wInv u v : Fp) (hw : w * wInv = 1) :
    let p := invCtButterfly wInv u v
    ctButterfly w p.1 p.2 = (u, v) := by
  dsimp only [ctButterfly, invCtButterfly]
  have hwt : w * (Fp.inv2 * wInv * (u - v)) = Fp.inv2 * (u - v) := by
    calc
      w * (Fp.inv2 * wInv * (u - v))
        = Fp.inv2 * ((w * wInv) * (u - v)) := by
            rw [← Fp.mul_assoc w (Fp.inv2 * wInv), ← Fp.mul_assoc w Fp.inv2 wInv]
            rw [Fp.mul_comm w Fp.inv2, Fp.mul_assoc Fp.inv2 w wInv, Fp.mul_assoc]
      _ = Fp.inv2 * (u - v) := by rw [hw, Fp.one_mul]
  rw [hwt]
  apply Prod.ext
  · calc
      Fp.inv2 * (u + v) + Fp.inv2 * (u - v)
        = Fp.inv2 * ((u + v) + (u - v)) := by rw [← Fp.left_distrib]
      _ = Fp.inv2 * (Fp.two * u) := by
            congr 1
            rw [Fp.sub_eq_add_neg, Fp.add_assoc u v, ← Fp.add_assoc v u, Fp.add_comm v u]
            rw [Fp.add_assoc u v, Fp.add_neg, Fp.add_zero, Fp.add_self_eq_two_mul]
      _ = u := by rw [← Fp.mul_assoc, Fp.inv2_mul_two, Fp.one_mul]
  · calc
      Fp.inv2 * (u + v) - Fp.inv2 * (u - v)
        = Fp.inv2 * ((u + v) - (u - v)) := by rw [← Fp.mul_sub]
      _ = Fp.inv2 * (Fp.two * v) := by
            congr 1
            have h1 : (u + v) - (u - v) + (u - v) = u + v := Fp.sub_add_cancel _ _
            have h2 : Fp.two * v + (u - v) = u + v := by
              rw [← Fp.add_self_eq_two_mul, Fp.sub_eq_add_neg]
              rw [Fp.add_assoc v v, Fp.add_comm v (u + -v), Fp.add_assoc u (-v), Fp.neg_add,
                  Fp.add_zero, Fp.add_comm]
            have h3 := congrArg (· - (u - v)) (h1.trans h2.symm)
            simpa [Fp.add_sub_cancel] using h3
      _ = v := by rw [← Fp.mul_assoc, Fp.inv2_mul_two, Fp.one_mul]

/-- Cooley-Tukey butterfly is injective whenever `w` is invertible. -/
theorem ctButterfly_injective (w wInv a₁ b₁ a₂ b₂ : Fp) (hw : w * wInv = 1)
    (heq : ctButterfly w a₁ b₁ = ctButterfly w a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 := ctButterfly_left_inv w wInv a₁ b₁ hw
  have h2 := ctButterfly_left_inv w wInv a₂ b₂ hw
  have h3 : (a₁, b₁) = (a₂, b₂) := by
    calc
      (a₁, b₁) = invCtButterfly wInv (ctButterfly w a₁ b₁).1 (ctButterfly w a₁ b₁).2 := h1.symm
      _ = invCtButterfly wInv (ctButterfly w a₂ b₂).1 (ctButterfly w a₂ b₂).2 := by rw [heq]
      _ = (a₂, b₂) := h2
  exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩

/-- Cooley-Tukey butterfly is surjective whenever `w` is invertible. -/
theorem ctButterfly_surjective (w wInv u v : Fp) (hw : w * wInv = 1) :
    ∃ a b, ctButterfly w a b = (u, v) :=
  ⟨(invCtButterfly wInv u v).1, (invCtButterfly wInv u v).2, ctButterfly_right_inv w wInv u v hw⟩

/-- Left invertibility of Gentleman-Sande butterfly for any invertible twiddle `w`. -/
theorem gsButterfly_left_inv (w wInv a b : Fp) (hw : w * wInv = 1) :
    let p := gsButterfly w a b
    invGsButterfly wInv p.1 p.2 = (a, b) := by
  dsimp only [gsButterfly, invGsButterfly]
  have hwb : wInv * (w * (a - b)) = a - b := by
    rw [← Fp.mul_assoc, Fp.mul_comm wInv w, hw, Fp.one_mul]
  rw [hwb]
  apply Prod.ext
  · calc
      Fp.inv2 * ((a + b) + (a - b)) = Fp.inv2 * (Fp.two * a) := by
            congr 1
            rw [Fp.sub_eq_add_neg, Fp.add_assoc a b, ← Fp.add_assoc b a, Fp.add_comm b a]
            rw [Fp.add_assoc a b, Fp.add_neg, Fp.add_zero, Fp.add_self_eq_two_mul]
      _ = a := by rw [← Fp.mul_assoc, Fp.inv2_mul_two, Fp.one_mul]
  · calc
      Fp.inv2 * ((a + b) - (a - b)) = Fp.inv2 * (Fp.two * b) := by
            congr 1
            have h1 : (a + b) - (a - b) + (a - b) = a + b := Fp.sub_add_cancel _ _
            have h2 : Fp.two * b + (a - b) = a + b := by
              rw [← Fp.add_self_eq_two_mul, Fp.sub_eq_add_neg]
              rw [Fp.add_assoc b b, Fp.add_comm b (a + -b), Fp.add_assoc a (-b), Fp.neg_add,
                  Fp.add_zero, Fp.add_comm]
            have h3 := congrArg (· - (a - b)) (h1.trans h2.symm)
            simpa [Fp.add_sub_cancel] using h3
      _ = b := by rw [← Fp.mul_assoc, Fp.inv2_mul_two, Fp.one_mul]

/-- Right invertibility of Gentleman-Sande butterfly for any invertible twiddle `w`. -/
theorem gsButterfly_right_inv (w wInv u v : Fp) (hw : w * wInv = 1) :
    let p := invGsButterfly wInv u v
    gsButterfly w p.1 p.2 = (u, v) := by
  dsimp only [gsButterfly, invGsButterfly]
  apply Prod.ext
  · calc
      Fp.inv2 * (u + wInv * v) + Fp.inv2 * (u - wInv * v)
        = Fp.inv2 * ((u + wInv * v) + (u - wInv * v)) := by rw [← Fp.left_distrib]
      _ = Fp.inv2 * (Fp.two * u) := by
            congr 1
            rw [Fp.sub_eq_add_neg, Fp.add_assoc u (wInv * v), ← Fp.add_assoc (wInv * v) u]
            rw [Fp.add_comm (wInv * v) u, Fp.add_assoc u (wInv * v), Fp.add_neg, Fp.add_zero]
            rw [Fp.add_self_eq_two_mul]
      _ = u := by rw [← Fp.mul_assoc, Fp.inv2_mul_two, Fp.one_mul]
  · calc
      w * (Fp.inv2 * (u + wInv * v) - Fp.inv2 * (u - wInv * v))
        = w * (Fp.inv2 * ((u + wInv * v) - (u - wInv * v))) := by rw [← Fp.mul_sub]
      _ = w * (Fp.inv2 * (Fp.two * (wInv * v))) := by
            congr 2
            have h1 : (u + wInv * v) - (u - wInv * v) + (u - wInv * v) = u + wInv * v :=
              Fp.sub_add_cancel _ _
            have h2 : Fp.two * (wInv * v) + (u - wInv * v) = u + wInv * v := by
              rw [← Fp.add_self_eq_two_mul, Fp.sub_eq_add_neg]
              rw [Fp.add_assoc (wInv * v) (wInv * v), Fp.add_comm (wInv * v) (u + -(wInv * v))]
              rw [Fp.add_assoc u (-(wInv * v)), Fp.neg_add, Fp.add_zero, Fp.add_comm]
            have h3 := congrArg (· - (u - wInv * v)) (h1.trans h2.symm)
            simpa [Fp.add_sub_cancel] using h3
      _ = w * (wInv * v) := by rw [← Fp.mul_assoc Fp.inv2 Fp.two, Fp.inv2_mul_two, Fp.one_mul]
      _ = v := by rw [← Fp.mul_assoc, hw, Fp.one_mul]

/-- Gentleman-Sande butterfly is injective whenever `w` is invertible. -/
theorem gsButterfly_injective (w wInv a₁ b₁ a₂ b₂ : Fp) (hw : w * wInv = 1)
    (heq : gsButterfly w a₁ b₁ = gsButterfly w a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 := gsButterfly_left_inv w wInv a₁ b₁ hw
  have h2 := gsButterfly_left_inv w wInv a₂ b₂ hw
  have h3 : (a₁, b₁) = (a₂, b₂) := by
    calc
      (a₁, b₁) = invGsButterfly wInv (gsButterfly w a₁ b₁).1 (gsButterfly w a₁ b₁).2 := h1.symm
      _ = invGsButterfly wInv (gsButterfly w a₂ b₂).1 (gsButterfly w a₂ b₂).2 := by rw [heq]
      _ = (a₂, b₂) := h2
  exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩

/-- Gentleman-Sande butterfly is surjective whenever `w` is invertible. -/
theorem gsButterfly_surjective (w wInv u v : Fp) (hw : w * wInv = 1) :
    ∃ a b, gsButterfly w a b = (u, v) :=
  ⟨(invGsButterfly wInv u v).1, (invGsButterfly wInv u v).2, gsButterfly_right_inv w wInv u v hw⟩

/-- Apply a layer of Cooley-Tukey butterflies across a list of `(twiddle, (a, b))` pairs. -/
def ctButterflyLayer (xs : List (Fp × (Fp × Fp))) : List (Fp × Fp) :=
  xs.map fun (w, (a, b)) => ctButterfly w a b

/-- Apply a layer of inverse Cooley-Tukey butterflies across paired `(twiddleInv, (u, v))` entries. -/
def invCtButterflyLayer (wsInv : List Fp) (ys : List (Fp × Fp)) : List (Fp × Fp) :=
  (wsInv.zip ys).map fun (wInv, (u, v)) => invCtButterfly wInv u v

/-- A full radix-2 butterfly layer is left-invertible whenever each twiddle has a matching inverse. -/
theorem ctButterflyLayer_left_inv :
    ∀ (ws wsInv : List Fp) (pairs : List (Fp × Fp)),
      ws.length = wsInv.length →
      ws.length = pairs.length →
      (∀ i (h1 : i < ws.length) (h2 : i < wsInv.length), ws[i]'h1 * wsInv[i]'h2 = 1) →
      invCtButterflyLayer wsInv (ctButterflyLayer (ws.zip pairs)) = pairs
  | [], [], [], _, _, _ => rfl
  | w :: ws, wInv :: wsInv, (a, b) :: pairs, hlen1, hlen2, hinv => by
      simp only [ctButterflyLayer, invCtButterflyLayer, List.zip_cons_cons, List.map_cons]
      have hw : w * wInv = 1 := hinv 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      have hhead : invCtButterfly wInv (ctButterfly w a b).1 (ctButterfly w a b).2 = (a, b) :=
        ctButterfly_left_inv w wInv a b hw
      rw [hhead]
      congr 1
      apply ctButterflyLayer_left_inv ws wsInv pairs
      · simpa using hlen1
      · simpa using hlen2
      · intro i hi1 hi2
        exact hinv (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2)
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _ => by simp at h

/-! ### Part 4: Finite Sums, Geometric Orthogonality & Radix-2 NTT Decomposition -/

/-- Sum `∑_{i=0}^{n-1} f(i)` in `GF(P)`. -/
def sumRange (n : Nat) (f : Nat → Fp) : Fp :=
  match n with
  | 0 => 0
  | n + 1 => sumRange n f + f n

theorem sumRange_congr (n : Nat) (f g : Nat → Fp) (h : ∀ i < n, f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumRange]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumRange_zero (n : Nat) (f : Nat → Fp) (h : ∀ i < n, f i = 0) :
    sumRange n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumRange]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), Fp.add_zero]

theorem sumRange_add (n : Nat) (f g : Nat → Fp) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange, Fp.add_zero]
  | succ n ih =>
      simp only [sumRange, ih]
      rw [Fp.add_assoc (sumRange n f) (sumRange n g), ← Fp.add_assoc (sumRange n g) (f n)]
      rw [Fp.add_comm (sumRange n g) (f n), Fp.add_assoc (f n) (sumRange n g)]
      rw [← Fp.add_assoc (sumRange n f) (f n)]

theorem sumRange_mul_left (n : Nat) (c : Fp) (f : Nat → Fp) :
    c * sumRange n f = sumRange n (fun i => c * f i) := by
  induction n with
  | zero => simp [sumRange, Fp.mul_zero]
  | succ n ih => simp only [sumRange, Fp.left_distrib, ih]

theorem sumRange_mul_right (n : Nat) (f : Nat → Fp) (c : Fp) :
    sumRange n f * c = sumRange n (fun i => f i * c) := by
  induction n with
  | zero => simp [sumRange, Fp.zero_mul]
  | succ n ih => simp only [sumRange, Fp.right_distrib, ih]

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Fp) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
      sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
      simp only [sumRange]
      exact (sumRange_zero n (fun _ => 0) (fun _ _ => rfl)).symm
  | succ m ih =>
      simp only [sumRange, ih, sumRange_add]

theorem sumRange_single (n k : Nat) (f : Nat → Fp) (hk : k < n)
    (hzero : ∀ i < n, i ≠ k → f i = 0) : sumRange n f = f k := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
      simp only [sumRange]
      by_cases hkn : k = n
      · subst hkn
        have hprev : sumRange k f = 0 :=
          sumRange_zero k f (fun i hi => hzero i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))
        rw [hprev, Fp.zero_add]
      · have hlt : k < n := by omega
        have hlast : f n = 0 := hzero n (Nat.lt_succ_self n) (Ne.symm hkn)
        rw [ih hlt (fun i hi hne => hzero i (Nat.lt_succ_of_lt hi) hne), hlast, Fp.add_zero]

/-- Splitting a sum of length `2 * m` into even and odd indices. -/
theorem sumRange_even_odd_split (m : Nat) (f : Nat → Fp) :
    sumRange (2 * m) f =
      sumRange m (fun j => f (2 * j)) + sumRange m (fun j => f (2 * j + 1)) := by
  induction m with
  | zero => simp [sumRange, Fp.add_zero]
  | succ m ih =>
      have h2m : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      rw [h2m]
      simp only [sumRange, ih]
      let se := sumRange m (fun j => f (2 * j))
      let so := sumRange m (fun j => f (2 * j + 1))
      calc
        se + so + f (2 * m) + f (2 * m + 1)
          = se + (so + f (2 * m)) + f (2 * m + 1) := by rw [Fp.add_assoc se so]
        _ = se + (f (2 * m) + so) + f (2 * m + 1) := by rw [Fp.add_comm so (f (2 * m))]
        _ = (se + f (2 * m)) + so + f (2 * m + 1) := by rw [← Fp.add_assoc se (f (2 * m)) so]
        _ = (se + f (2 * m)) + (so + f (2 * m + 1)) := Fp.add_assoc _ _ _

/-- Geometric series telescoping identity in `GF(P)`: `(r - 1) * ∑_{j=0}^{n-1} r^j = r^n - 1`. -/
theorem sumRange_geometric_identity (n : Nat) (r : Fp) :
    (r - 1) * sumRange n (fun j => r ^ j) = r ^ n - 1 := by
  induction n with
  | zero => simp [sumRange, Fp.pow_zero, Fp.mul_zero, Fp.sub_self]
  | succ n ih =>
      simp only [sumRange, Fp.left_distrib, ih, Fp.sub_mul, Fp.one_mul, Fp.pow_succ]
      rw [Fp.mul_comm r (r ^ n)]
      rw [Fp.sub_eq_add_neg (r ^ n) 1, Fp.sub_eq_add_neg (r ^ n * r) (r ^ n)]
      rw [Fp.add_comm (r ^ n) (-1), Fp.add_assoc (-1) (r ^ n)]
      rw [← Fp.add_assoc (r ^ n) (r ^ n * r), Fp.add_comm (r ^ n) (r ^ n * r)]
      rw [Fp.add_assoc (r ^ n * r) (r ^ n), Fp.add_neg, Fp.add_zero]
      rw [Fp.add_comm (-1) (r ^ n * r), ← Fp.sub_eq_add_neg]

/-- Root-of-unity orthogonality (non-trivial case): if `r^n = 1` and `r - 1` is invertible,
    then `∑_{j=0}^{n-1} r^j = 0`. -/
theorem root_orthogonality_zero (n : Nat) (r inv : Fp)
    (hrn : r ^ n = 1) (hinv : (r - 1) * inv = 1) :
    sumRange n (fun j => r ^ j) = 0 := by
  have hgeom := sumRange_geometric_identity n r
  rw [hrn, Fp.sub_self] at hgeom
  calc
    sumRange n (fun j => r ^ j) = 1 * sumRange n (fun j => r ^ j) := (Fp.one_mul _).symm
    _ = (inv * (r - 1)) * sumRange n (fun j => r ^ j) := by rw [Fp.mul_comm inv (r - 1), hinv]
    _ = inv * ((r - 1) * sumRange n (fun j => r ^ j)) := Fp.mul_assoc _ _ _
    _ = inv * 0 := by rw [hgeom]
    _ = 0 := Fp.mul_zero _

/-- Root-of-unity orthogonality (trivial case): `∑_{j=0}^{n-1} 1^j = ofNat n`. -/
theorem root_orthogonality_one (n : Nat) :
    sumRange n (fun j => (1 : Fp) ^ j) = Fp.ofNat n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumRange]
      rw [ih, Fp.one_pow]
      have h1 : (1 : Fp) = Fp.ofNat 1 := rfl
      rw [h1, ← Fp.ofNat_add]

/-! ### Part 5: General Size-`N` NTT, Radix-2 Butterfly Split, Inversion & Convolution Theorem -/

/-- Forward Number Theoretic Transform evaluation at frequency index `k`. -/
def nttEval (n : Nat) (ω : Fp) (a : Nat → Fp) (k : Nat) : Fp :=
  sumRange n (fun j => a j * ω ^ (j * k))

/-- Inverse Number Theoretic Transform evaluation at time index `i`. -/
def inttEval (n : Nat) (ωInv nInv : Fp) (A : Nat → Fp) (i : Nat) : Fp :=
  nInv * sumRange n (fun k => A k * ωInv ^ (i * k))

/-- Cyclic convolution `(a ⋆ b)[m] = ∑_{j=0}^{n-1} ∑_{l=0}^{n-1} [j + l ≡ m (mod n)] a[j] * b[l]`. -/
def cyclicConv (n : Nat) (a b : Nat → Fp) (m : Nat) : Fp :=
  sumRange n (fun j =>
    sumRange n (fun l => if (j + l) % n = m % n then a j * b l else 0))

/-- Equivalent single-sum cyclic shift formula for cyclic convolution. -/
def cyclicConvShift (n : Nat) (a b : Nat → Fp) (m : Nat) : Fp :=
  sumRange n (fun j => a j * b ((m % n + n - j % n) % n))

/-- Helper: modular addition cancellation for residues strictly below `n`. -/
private theorem mod_add_cancel_left {n j l₁ l₂ : Nat} (hl₁ : l₁ < n) (hl₂ : l₂ < n)
    (h : (j + l₁) % n = (j + l₂) % n) : l₁ = l₂ := by
  have h1 := Nat.div_add_mod (j + l₁) n
  have h2 := Nat.div_add_mod (j + l₂) n
  have hq : n * ((j + l₁) / n) + l₂ = n * ((j + l₂) / n) + l₁ := by omega
  by_cases hle : (j + l₁) / n ≤ (j + l₂) / n
  · have hdiff : n * ((j + l₂) / n - (j + l₁) / n) = l₂ - l₁ := by
      rw [Nat.mul_sub]
      omega
    have hqeq : (j + l₂) / n - (j + l₁) / n = 0 := by
      cases hk : (j + l₂) / n - (j + l₁) / n with
      | zero => rfl
      | succ k =>
          rw [hk, Nat.mul_succ] at hdiff
          omega
    have hqeq' : (j + l₁) / n = (j + l₂) / n := by omega
    rw [hqeq'] at hq
    omega
  · have hdiff : n * ((j + l₁) / n - (j + l₂) / n) = l₁ - l₂ := by
      rw [Nat.mul_sub]
      omega
    have hqeq : (j + l₁) / n - (j + l₂) / n = 0 := by
      cases hk : (j + l₁) / n - (j + l₂) / n with
      | zero => rfl
      | succ k =>
          rw [hk, Nat.mul_succ] at hdiff
          omega
    have hqeq' : (j + l₁) / n = (j + l₂) / n := by omega
    rw [hqeq'] at hq
    omega

/-- Equivalence of double-sum and single-sum cyclic convolution formulas. -/
theorem cyclicConv_eq_cyclicConvShift (n : Nat) (hn : 0 < n) (a b : Nat → Fp) (m : Nat) :
    cyclicConv n a b m = cyclicConvShift n a b m := by
  unfold cyclicConv cyclicConvShift
  apply sumRange_congr
  intro j hj
  let l0 := (m % n + n - j % n) % n
  have hl0_lt : l0 < n := Nat.mod_lt _ hn
  have hmatch : (j + l0) % n = m % n := by
    have hjmod : j % n = j := Nat.mod_eq_of_lt hj
    have hm_lt : m % n < n := Nat.mod_lt m hn
    calc
      (j + l0) % n = (j % n + l0 % n) % n := Nat.add_mod j l0 n
      _ = (j + (m % n + n - j) % n) % n := by
            rw [hjmod, Nat.mod_eq_of_lt hl0_lt]
            simp only [l0, hjmod]
      _ = (j + (m % n + n - j)) % n := Nat.add_mod_mod j (m % n + n - j) n
      _ = (m % n + n) % n := by
            have hadd : j + (m % n + n - j) = m % n + n := by omega
            rw [hadd]
      _ = m % n := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hm_lt]
  have hsingle := sumRange_single n l0
    (fun l => if (j + l) % n = m % n then a j * b l else 0) hl0_lt
    (fun l hl hne => by
      split
      · rename_i hmod
        exfalso
        exact hne (mod_add_cancel_left hl hl0_lt (hmod.trans hmatch.symm))
      · rfl)
  rw [hsingle]; simp only [hmatch, ite_true]; rfl

/-- Linearity of the NTT transform. -/
theorem nttEval_linear (n : Nat) (ω c : Fp) (a b : Nat → Fp) (k : Nat) :
    nttEval n ω (fun j => c * a j + b j) k = c * nttEval n ω a k + nttEval n ω b k := by
  unfold nttEval
  dsimp only
  have h1 : sumRange n (fun j => (c * a j + b j) * ω ^ (j * k)) =
      sumRange n (fun j => c * (a j * ω ^ (j * k)) + b j * ω ^ (j * k)) := by
    apply sumRange_congr
    intro j _
    rw [Fp.right_distrib, Fp.mul_assoc]
  rw [h1, sumRange_add, ← sumRange_mul_left]

/-- Fundamental Radix-2 Cooley-Tukey Butterfly Decomposition Theorem:
    For any half-size `m` and root `ω` satisfying `ω^m = -1`, evaluating the size-`2m` NTT
    at paired frequencies `(k, k + m)` is IDENTICAL to applying `ctButterfly (ω^k)` to the
    size-`m` NTTs (with squared root `ω^2`) of the even and odd subsequences! -/
theorem radix2_ct_butterfly_split (m : Nat) (ω : Fp) (a : Nat → Fp) (k : Nat)
    (hhalf : ω ^ m = -1) :
    (nttEval (2 * m) ω a k, nttEval (2 * m) ω a (k + m)) =
      ctButterfly (ω ^ k)
        (nttEval m (ω ^ 2) (fun j => a (2 * j)) k)
        (nttEval m (ω ^ 2) (fun j => a (2 * j + 1)) k) := by
  dsimp only [nttEval, ctButterfly]
  have heven_pow : ∀ j, ω ^ (2 * j * k) = (ω ^ 2) ^ (j * k) := by
    intro j
    rw [Nat.mul_assoc, Fp.pow_mul]
  have hodd_pow : ∀ j, ω ^ ((2 * j + 1) * k) = ω ^ k * (ω ^ 2) ^ (j * k) := by
    intro j
    have hexp : (2 * j + 1) * k = k + 2 * (j * k) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_comm]
    rw [hexp, Fp.pow_add, Fp.pow_mul]
  have hfirst : sumRange (2 * m) (fun j => a j * ω ^ (j * k)) =
      sumRange m (fun j => a (2 * j) * (ω ^ 2) ^ (j * k)) +
        ω ^ k * sumRange m (fun j => a (2 * j + 1) * (ω ^ 2) ^ (j * k)) := by
    rw [sumRange_even_odd_split]
    congr 1
    · apply sumRange_congr; intro j _; rw [heven_pow]
    · rw [sumRange_mul_left]
      apply sumRange_congr
      intro j _
      rw [hodd_pow, ← Fp.mul_assoc, Fp.mul_comm (a (2 * j + 1)) (ω ^ k), Fp.mul_assoc]
  have hsq : ω ^ (2 * m) = 1 := by
    have h2m : 2 * m = m + m := Nat.two_mul m
    rw [h2m, Fp.pow_add, hhalf, Fp.neg_mul, Fp.mul_neg, Fp.one_mul, Fp.neg_neg]
  have heven_pow2 : ∀ j, ω ^ (2 * j * (k + m)) = (ω ^ 2) ^ (j * k) := by
    intro j
    have hexp : 2 * j * (k + m) = 2 * (j * k) + (2 * m) * j := by
      rw [Nat.mul_add, Nat.mul_assoc 2 j k, Nat.mul_assoc 2 j m, Nat.mul_comm j m, Nat.mul_assoc 2 m j]
    rw [hexp, Fp.pow_add, Fp.pow_mul ω 2 (j * k), Fp.pow_mul ω (2 * m) j, hsq, Fp.one_pow, Fp.mul_one]
  have hodd_pow2 : ∀ j, ω ^ ((2 * j + 1) * (k + m)) = -(ω ^ k * (ω ^ 2) ^ (j * k)) := by
    intro j
    have hexp : (2 * j + 1) * (k + m) = 2 * j * (k + m) + (k + m) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hexp, Fp.pow_add, heven_pow2, Fp.pow_add, hhalf, Fp.mul_neg, Fp.mul_one]
    rw [Fp.mul_neg, Fp.mul_comm ((ω ^ 2) ^ (j * k)) (ω ^ k)]
  have hsecond : sumRange (2 * m) (fun j => a j * ω ^ (j * (k + m))) =
      sumRange m (fun j => a (2 * j) * (ω ^ 2) ^ (j * k)) -
        ω ^ k * sumRange m (fun j => a (2 * j + 1) * (ω ^ 2) ^ (j * k)) := by
    rw [sumRange_even_odd_split]
    rw [Fp.sub_eq_add_neg]
    congr 1
    · apply sumRange_congr; intro j _; rw [heven_pow2]
    · have hneg_sum : -(ω ^ k * sumRange m (fun j => a (2 * j + 1) * (ω ^ 2) ^ (j * k))) =
          (-(ω ^ k)) * sumRange m (fun j => a (2 * j + 1) * (ω ^ 2) ^ (j * k)) := by
        rw [Fp.neg_mul]
      rw [hneg_sum, sumRange_mul_left]
      apply sumRange_congr
      intro j _
      rw [hodd_pow2, Fp.mul_neg, Fp.neg_mul, ← Fp.mul_assoc, Fp.mul_comm (a (2 * j + 1)) (ω ^ k),
          Fp.mul_assoc]
  exact Prod.ext hfirst hsecond

/-- Valid NTT context for size `n` in `GF(P)`:
    `ω` is a primitive `n`-th root of unity with inverse `ωInv`, and `nInv = n⁻¹ mod P`. -/
structure IsNttContext (n : Nat) (ω ωInv nInv : Fp) : Prop where
  n_pos : 0 < n
  mul_inv : ω * ωInv = 1
  pow_n : ω ^ n = 1
  n_mul_inv : Fp.ofNat n * nInv = 1
  primitive_diff_unit : ∀ d, 0 < d → d < n → ∃ inv, (ω ^ d - 1) * inv = 1

theorem IsNttContext.pow_mod_n {n : Nat} {ω ωInv nInv : Fp}
    (ctx : IsNttContext n ω ωInv nInv) (e : Nat) : ω ^ (e % n) = ω ^ e := by
  have hdecomp : e = n * (e / n) + e % n := (Nat.div_add_mod e n).symm
  conv => rhs; rw [hdecomp]
  rw [Fp.pow_add, Fp.pow_mul, ctx.pow_n, Fp.one_pow, Fp.one_mul]

theorem IsNttContext.inv_pow_n {n : Nat} {ω ωInv nInv : Fp}
    (ctx : IsNttContext n ω ωInv nInv) : ωInv ^ n = 1 := by
  have h : ω ^ n * ωInv ^ n = (ω * ωInv) ^ n := (Fp.mul_pow ω ωInv n).symm
  rw [ctx.pow_n, Fp.one_mul, ctx.mul_inv, Fp.one_pow] at h
  exact h

/-- Helper: `ω^j * ωInv^i` expressed as a single power `ω^(j + (n - i))` for `i < n`. -/
theorem IsNttContext.pow_mul_inv_pow {n : Nat} {ω ωInv nInv : Fp}
    (ctx : IsNttContext n ω ωInv nInv) (j i : Nat) (hi : i < n) :
    ω ^ j * ωInv ^ i = ω ^ (j + (n - i)) := by
  have h1 : ω ^ (n - i) * ω ^ i = 1 := by
    rw [← Fp.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hi), ctx.pow_n]
  have h2 : ωInv ^ i = ω ^ (n - i) := by
    calc
      ωInv ^ i = 1 * ωInv ^ i := (Fp.one_mul _).symm
      _ = (ω ^ (n - i) * ω ^ i) * ωInv ^ i := by rw [h1]
      _ = ω ^ (n - i) * (ω ^ i * ωInv ^ i) := Fp.mul_assoc _ _ _
      _ = ω ^ (n - i) * (ω * ωInv) ^ i := by rw [← Fp.mul_pow]
      _ = ω ^ (n - i) * 1 := by rw [ctx.mul_inv, Fp.one_pow]
      _ = ω ^ (n - i) := Fp.mul_one _
  rw [h2, ← Fp.pow_add]

/-- General Size-`N` NTT Left-Inversion Theorem (`INTT(NTT(a))[i] = a[i]` for all `i < n`). -/
theorem intt_ntt_inverse {n : Nat} {ω ωInv nInv : Fp}
    (ctx : IsNttContext n ω ωInv nInv) (a : Nat → Fp) (i : Nat) (hi : i < n) :
    inttEval n ωInv nInv (nttEval n ω a) i = a i := by
  unfold inttEval nttEval
  have hinner : sumRange n (fun k => sumRange n (fun j => a j * ω ^ (j * k)) * ωInv ^ (i * k)) =
      sumRange n (fun j => a j * sumRange n (fun k => (ω ^ j * ωInv ^ i) ^ k)) := by
    calc
      sumRange n (fun k => sumRange n (fun j => a j * ω ^ (j * k)) * ωInv ^ (i * k))
        = sumRange n (fun k => sumRange n (fun j => a j * ω ^ (j * k) * ωInv ^ (i * k))) := by
            apply sumRange_congr; intro k _; exact sumRange_mul_right _ _ _
      _ = sumRange n (fun j => sumRange n (fun k => a j * ω ^ (j * k) * ωInv ^ (i * k))) :=
            sumRange_swap n n _
      _ = sumRange n (fun j => a j * sumRange n (fun k => (ω ^ j * ωInv ^ i) ^ k)) := by
            apply sumRange_congr; intro j _
            rw [sumRange_mul_left]
            apply sumRange_congr; intro k _
            rw [Fp.mul_assoc, Fp.mul_pow, ← Fp.pow_mul, ← Fp.pow_mul]
  rw [hinner]
  have hsingle : sumRange n (fun j => a j * sumRange n (fun k => (ω ^ j * ωInv ^ i) ^ k)) =
      a i * Fp.ofNat n := by
    have hs := sumRange_single n i
      (fun j => a j * sumRange n (fun k => (ω ^ j * ωInv ^ i) ^ k)) hi
      (fun j hj hne => by
        rw [ctx.pow_mul_inv_pow j i hi]
        let d := (j + (n - i)) % n
        have hd_pos : 0 < d := by
          dsimp only [d]
          by_cases hji : j < i
          · have hlt : j + (n - i) < n := by omega
            rw [Nat.mod_eq_of_lt hlt]
            omega
          · have hrew : j + (n - i) = (j - i) + n := by omega
            have hlt : j - i < n := by omega
            rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
            omega
        have hd_lt : d < n := Nat.mod_lt _ ctx.n_pos
        obtain ⟨inv, hinv⟩ := ctx.primitive_diff_unit d hd_pos hd_lt
        have hr_eq : ω ^ (j + (n - i)) = ω ^ d := (ctx.pow_mod_n (j + (n - i))).symm
        rw [hr_eq]
        have hrn : (ω ^ d) ^ n = 1 := by
          rw [← Fp.pow_mul, Nat.mul_comm, Fp.pow_mul, ctx.pow_n, Fp.one_pow]
        rw [root_orthogonality_zero n (ω ^ d) inv hrn hinv, Fp.mul_zero])
    rw [hs]
    have hdiag : ω ^ i * ωInv ^ i = 1 := by rw [← Fp.mul_pow, ctx.mul_inv, Fp.one_pow]
    rw [hdiag, root_orthogonality_one]
  rw [hsingle, ← Fp.mul_assoc, Fp.mul_comm nInv (a i), Fp.mul_assoc,
      Fp.mul_comm nInv (Fp.ofNat n), ctx.n_mul_inv, Fp.mul_one]

/-- Reverse NTT Inversion Theorem (`NTT(INTT(A))[k] = A[k]` for all `k < n`). -/
theorem ntt_intt_inverse {n : Nat} {ω ωInv nInv : Fp}
    (ctx : IsNttContext n ω ωInv nInv) (A : Nat → Fp) (k : Nat) (hk : k < n) :
    nttEval n ω (inttEval n ωInv nInv A) k = A k := by
  have ctxInv : IsNttContext n ωInv ω nInv := {
    n_pos := ctx.n_pos
    mul_inv := by rw [Fp.mul_comm, ctx.mul_inv]
    pow_n := ctx.inv_pow_n
    n_mul_inv := ctx.n_mul_inv
    primitive_diff_unit := fun d hd_pos hd_lt => by
      have hnd_pos : 0 < n - d := by omega
      have hnd_lt : n - d < n := by omega
      obtain ⟨inv, hinv⟩ := ctx.primitive_diff_unit (n - d) hnd_pos hnd_lt
      refine ⟨inv, ?_⟩
      have hpow : ωInv ^ d = ω ^ (n - d) := by
        have h := ctx.pow_mul_inv_pow 0 d hd_lt
        simpa [Fp.pow_zero, Fp.one_mul, Nat.zero_add] using h
      rw [hpow]
      exact hinv
  }
  have h := intt_ntt_inverse ctxInv A k hk
  unfold nttEval inttEval at h ⊢
  calc
    sumRange n (fun j => (nInv * sumRange n (fun i => A i * ωInv ^ (j * i))) * ω ^ (j * k))
      = sumRange n (fun j => nInv * (sumRange n (fun i => A i * ωInv ^ (j * i)) * ω ^ (j * k))) := by
          apply sumRange_congr; intro j _; exact Fp.mul_assoc _ _ _
    _ = nInv * sumRange n (fun j => sumRange n (fun i => A i * ωInv ^ (j * i)) * ω ^ (j * k)) :=
          (sumRange_mul_left _ _ _).symm
    _ = nInv * sumRange n (fun j => sumRange n (fun i => A i * ωInv ^ (i * j)) * ω ^ (k * j)) := by
          congr 1
          apply sumRange_congr; intro j _
          rw [Nat.mul_comm j k]
          congr 1
          apply sumRange_congr; intro i _
          rw [Nat.mul_comm j i]
    _ = A k := h

/-- General Cyclic Convolution Theorem:
    `NTT(a ⋆ b)[k] = NTT(a)[k] * NTT(b)[k]` for any `ω` with `ω^n = 1`. -/
theorem ntt_cyclicConv_sound (n : Nat) (hn : 0 < n) (ω : Fp) (hωn : ω ^ n = 1)
    (a b : Nat → Fp) (k : Nat) :
    nttEval n ω (cyclicConv n a b) k = nttEval n ω a k * nttEval n ω b k := by
  unfold nttEval cyclicConv
  have hpow_mod : ∀ e, ω ^ (e % n) = ω ^ e := by
    intro e
    have hdecomp : e = n * (e / n) + e % n := (Nat.div_add_mod e n).symm
    conv => rhs; rw [hdecomp]
    rw [Fp.pow_add, Fp.pow_mul, hωn, Fp.one_pow, Fp.one_mul]
  calc
    sumRange n (fun m =>
        sumRange n (fun j => sumRange n (fun l => if (j + l) % n = m % n then a j * b l else 0)) *
          ω ^ (m * k))
      = sumRange n (fun m =>
          sumRange n (fun j =>
            sumRange n (fun l => (if (j + l) % n = m % n then a j * b l else 0) * ω ^ (m * k)))) := by
          apply sumRange_congr; intro m _
          rw [sumRange_mul_right]
          apply sumRange_congr; intro j _
          rw [sumRange_mul_right]
    _ = sumRange n (fun j =>
          sumRange n (fun m =>
            sumRange n (fun l => (if (j + l) % n = m % n then a j * b l else 0) * ω ^ (m * k)))) :=
          sumRange_swap n n _
    _ = sumRange n (fun j =>
          sumRange n (fun l =>
            sumRange n (fun m => (if (j + l) % n = m % n then a j * b l else 0) * ω ^ (m * k)))) := by
          apply sumRange_congr; intro j _
          exact sumRange_swap n n _
    _ = sumRange n (fun j =>
          sumRange n (fun l => (a j * b l) * ω ^ ((j + l) * k))) := by
          apply sumRange_congr; intro j _
          apply sumRange_congr; intro l _
          let m0 := (j + l) % n
          have hm0_lt : m0 < n := Nat.mod_lt _ hn
          have hsingle := sumRange_single n m0
            (fun m => (if (j + l) % n = m % n then a j * b l else 0) * ω ^ (m * k)) hm0_lt
            (fun m hm hne => by
              have hmod : m % n = m := Nat.mod_eq_of_lt hm
              have hne' : ¬ ((j + l) % n = m % n) := by omega
              simp [hne', Fp.zero_mul])
          rw [hsingle]
          have hm0_mod : m0 % n = m0 := Nat.mod_eq_of_lt hm0_lt
          have hcond : (j + l) % n = m0 % n := hm0_mod.symm
          simp only [hcond, ite_true]
          congr 1
          have hmul_mod : (m0 * k) % n = ((j + l) * k) % n := by
            rw [Nat.mul_mod m0 k n, hm0_mod, ← Nat.mul_mod (j + l) k n]
          rw [← hpow_mod (m0 * k), hmul_mod, hpow_mod]
    _ = sumRange n (fun j => a j * ω ^ (j * k)) * sumRange n (fun l => b l * ω ^ (l * k)) := by
          rw [sumRange_mul_right]
          apply sumRange_congr; intro j _
          rw [sumRange_mul_left]
          apply sumRange_congr; intro l _
          rw [Nat.add_mul, Fp.pow_add]
          calc
            a j * b l * (ω ^ (j * k) * ω ^ (l * k))
              = a j * (b l * (ω ^ (j * k) * ω ^ (l * k))) := Fp.mul_assoc _ _ _
            _ = a j * (ω ^ (j * k) * (b l * ω ^ (l * k))) := by
                  rw [← Fp.mul_assoc (b l), Fp.mul_comm (b l) (ω ^ (j * k)), Fp.mul_assoc]
            _ = a j * ω ^ (j * k) * (b l * ω ^ (l * k)) := (Fp.mul_assoc _ _ _).symm

/-- End-to-End NTT Polynomial Multiplication Soundness:
    `INTT(NTT(a) ⊙ NTT(b))[i] = (a ⋆ b)[i]` for all `i < n`. -/
theorem ntt_pointwise_mul_eq_cyclicConv {n : Nat} {ω ωInv nInv : Fp}
    (ctx : IsNttContext n ω ωInv nInv) (a b : Nat → Fp) (i : Nat) (hi : i < n) :
    inttEval n ωInv nInv (fun k => nttEval n ω a k * nttEval n ω b k) i = cyclicConv n a b i := by
  have hconv : (fun k => nttEval n ω a k * nttEval n ω b k) = nttEval n ω (cyclicConv n a b) := by
    funext k
    exact (ntt_cyclicConv_sound n ctx.n_pos ω ctx.pow_n a b k).symm
  rw [hconv]
  exact intt_ntt_inverse ctx (cyclicConv n a b) i hi

/-! ### Part 6: Executable Radix-2 Butterfly NTT, Concrete Witnesses & Negative Controls -/

/-- Canonical Goldilocks primitive `2^32`-th root of unity (`7^(2^32 - 1) mod P`). -/
def OMEGA_32 : Fp := Fp.ofNat 1753635133440165772

/-- Exact power-of-2 primitive roots in `GF(P)` derived from `2^96 ≡ -1 (mod P)`. -/
def OMEGA_4 : Fp := Fp.ofNat (2 ^ 48)
def OMEGA_4_INV : Fp := -OMEGA_4
def INV_4 : Fp := Fp.inv2 * Fp.inv2

def OMEGA_8 : Fp := Fp.ofNat (2 ^ 24)
def OMEGA_8_INV : Fp := OMEGA_8 ^ 7
def INV_8 : Fp := Fp.inv2 * Fp.inv2 * Fp.inv2

/-- Extract even-indexed elements of a list. -/
def evenElems : List Fp → List Fp
  | [] => []
  | [x] => [x]
  | x :: _ :: xs => x :: evenElems xs

/-- Extract odd-indexed elements of a list. -/
def oddElems : List Fp → List Fp
  | [] => []
  | [_] => []
  | _ :: y :: xs => y :: oddElems xs

/-- Executable recursive radix-2 Cooley-Tukey butterfly NTT on length `2^k` lists. -/
def radix2NttList (k : Nat) (ω : Fp) (xs : List Fp) : List Fp :=
  match k with
  | 0 => xs
  | k' + 1 =>
      let ev := radix2NttList k' (ω * ω) (evenElems xs)
      let od := radix2NttList k' (ω * ω) (oddElems xs)
      let rec combine (idx : Nat) (wCur : Fp) : List Fp → List Fp → List Fp × List Fp
        | e :: es, o :: os =>
            let (u, v) := ctButterfly wCur e o
            let (us, vs) := combine (idx + 1) (wCur * ω) es os
            (u :: us, v :: vs)
        | _, _ => ([], [])
      let (lo, hi) := combine 0 1 ev od
      lo ++ hi

/-- Executable inverse radix-2 NTT using `ωInv` and `nInv`. -/
def radix2InttList (k : Nat) (ωInv nInv : Fp) (xs : List Fp) : List Fp :=
  (radix2NttList k ωInv xs).map (fun x => nInv * x)

/-- Executable pointwise product of two lists in `GF(P)`. -/
def pointwiseMulList (xs ys : List Fp) : List Fp :=
  (xs.zip ys).map (fun (x, y) => x * y)

/-- Executable naive cyclic convolution of two lists of length `n` in `GF(P)`. -/
def naiveCyclicConvList (xs ys : List Fp) : List Fp :=
  let n := xs.length
  let a : Nat → Fp := fun i => xs.getD i 0
  let b : Nat → Fp := fun i => ys.getD i 0
  (List.range n).map (fun m => cyclicConvShift n a b m)

/-! #### Executable `rfl` / `decide` Witnesses (≥ 4) -/

/-- Witness 1: Goldilocks 128-bit fast reduction exactness on concrete multi-limb test vectors. -/
theorem witness_goldilocks_reduce128 :
    goldilocksReduce128 (2 ^ 64) = EPSILON ∧
    goldilocksReduce128 (2 ^ 96) = P - 1 ∧
    goldilocksReduce128 (2 ^ 120 + 123456789 * 2 ^ 64 + 987654321) =
      (2 ^ 120 + 123456789 * 2 ^ 64 + 987654321) % P := by
  decide

/-- Witness 2: Canonical Goldilocks `OMEGA_32` has exact multiplicative order `2^32`
    (`OMEGA_32^(2^31) = -1` and `OMEGA_32^(2^32) = 1`). -/
theorem witness_omega32_primitive_order :
    Fp.fpPowFuel 34 OMEGA_32 (2 ^ 31) = -1 ∧ Fp.fpPowFuel 34 OMEGA_32 (2 ^ 32) = 1 := by
  decide

/-- Witness 3: Concrete CT and GS butterfly roundtrip in `GF(P)` with `OMEGA_8 = 2^24`. -/
theorem witness_ct_gs_butterfly_roundtrip :
    let a := Fp.ofNat 12345678901234567
    let b := Fp.ofNat 98765432109876543
    let ct := ctButterfly OMEGA_8 a b
    let gs := gsButterfly OMEGA_8 a b
    invCtButterfly OMEGA_8_INV ct.1 ct.2 = (a, b) ∧
    invGsButterfly OMEGA_8_INV gs.1 gs.2 = (a, b) := by
  decide

/-- Witness 4: Size-4 executable radix-2 NTT roundtrip and cyclic convolution in `GF(P)`. -/
theorem witness_ntt4_roundtrip_and_conv :
    let a := [Fp.ofNat 3, Fp.ofNat 1, Fp.ofNat 4, Fp.ofNat 1]
    let b := [Fp.ofNat 5, Fp.ofNat 9, Fp.ofNat 2, Fp.ofNat 6]
    radix2InttList 2 OMEGA_4_INV INV_4 (radix2NttList 2 OMEGA_4 a) = a ∧
    radix2InttList 2 OMEGA_4_INV INV_4
      (pointwiseMulList (radix2NttList 2 OMEGA_4 a) (radix2NttList 2 OMEGA_4 b)) =
      naiveCyclicConvList a b := by
  decide

/-- Witness 5: Size-8 executable radix-2 NTT roundtrip and cyclic convolution in `GF(P)`. -/
theorem witness_ntt8_roundtrip_and_conv :
    let a := [Fp.ofNat 11, Fp.ofNat 22, Fp.ofNat 33, Fp.ofNat 44,
              Fp.ofNat 55, Fp.ofNat 66, Fp.ofNat 77, Fp.ofNat 88]
    let b := [Fp.ofNat 2, Fp.ofNat 3, Fp.ofNat 5, Fp.ofNat 7,
              Fp.ofNat 11, Fp.ofNat 13, Fp.ofNat 17, Fp.ofNat 19]
    radix2InttList 3 OMEGA_8_INV INV_8 (radix2NttList 3 OMEGA_8 a) = a ∧
    radix2InttList 3 OMEGA_8_INV INV_8
      (pointwiseMulList (radix2NttList 3 OMEGA_8 a) (radix2NttList 3 OMEGA_8 b)) =
      naiveCyclicConvList a b := by
  decide

/-! #### Negative-Control Refutation Theorems (`¬ ...`, ≥ 4) -/

/-- Negative Control 1: Zero twiddle factor destroys Cooley-Tukey butterfly injectivity. -/
theorem neg_zero_twiddle_not_injective :
    ¬ (∀ a₁ b₁ a₂ b₂ : Fp,
        ctButterfly 0 a₁ b₁ = ctButterfly 0 a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) := by
  intro h
  have hEq : ctButterfly 0 1 0 = ctButterfly 0 1 1 := by decide
  have hPair := h 1 0 1 1 hEq
  have h01 : (0 : Fp) ≠ 1 := by decide
  exact h01 hPair.2

/-- Negative Control 2: Omitting `inv2` normalization in the inverse butterfly breaks roundtrip. -/
theorem neg_missing_inv2_breaks_butterfly_inverse :
    ¬ (∀ a b : Fp,
        let p := ctButterfly OMEGA_4 a b
        gsButterfly OMEGA_4_INV p.1 p.2 = (a, b)) := by
  intro h
  have h1 := h 1 0
  have hneq : (let p := ctButterfly OMEGA_4 1 0; gsButterfly OMEGA_4_INV p.1 p.2) ≠ (1, 0) := by
    decide
  exact hneq h1

/-- Negative Control 3: Using a non-primitive root (`ω = 1`) breaks NTT cyclic convolution
    (degenerate Hadamard transform does NOT implement cyclic polynomial multiplication). -/
theorem neg_nonprimitive_root_breaks_ntt_conv :
    ¬ (∀ a b : List Fp, a.length = 4 → b.length = 4 →
        radix2InttList 2 1 INV_4
          (pointwiseMulList (radix2NttList 2 1 a) (radix2NttList 2 1 b)) =
          naiveCyclicConvList a b) := by
  intro h
  let a := [Fp.ofNat 0, Fp.ofNat 1, Fp.ofNat 0, Fp.ofNat 0]
  let b := [Fp.ofNat 0, Fp.ofNat 1, Fp.ofNat 0, Fp.ofNat 0]
  have h1 := h a b rfl rfl
  have hneq :
      radix2InttList 2 1 INV_4
        (pointwiseMulList (radix2NttList 2 1 a) (radix2NttList 2 1 b)) ≠
        naiveCyclicConvList a b := by
    decide
  exact hneq h1

/-- Negative Control 4: Using a non-primitive root (`ω = 1`) breaks direct `nttEval` invertibility. -/
theorem neg_nonprimitive_root_breaks_nttEval_inverse :
    ¬ (∀ a : Nat → Fp, inttEval 4 1 INV_4 (nttEval 4 1 a) 0 = a 0) := by
  intro h
  let a : Nat → Fp := fun i => if i = 1 then 1 else 0
  have h1 := h a
  have hneq : inttEval 4 1 INV_4 (nttEval 4 1 a) 0 ≠ a 0 := by decide
  exact hneq h1

/-- Negative Control 5: Buggy Goldilocks reduction using `2^32` instead of `EPSILON = 2^32 - 1`
    fails modular congruence modulo `P`. -/
theorem neg_wrong_goldilocks_epsilon_breaks_reduce :
    ¬ (∀ x : Nat, (x % 2 ^ 64 + (x / 2 ^ 64) * 2 ^ 32) % P = x % P) := by
  intro h
  have h1 := h (2 ^ 64)
  have hneq : ((2 ^ 64) % 2 ^ 64 + ((2 ^ 64) / 2 ^ 64) * 2 ^ 32) % P ≠ (2 ^ 64) % P := by
    decide
  exact hneq h1

/-- Negative Control 6: Buggy butterfly with swapped minus sign `(a + w*b, a + w*b)` is non-invertible. -/
def buggyPlusOnlyButterfly (w a b : Fp) : Fp × Fp :=
  let t := w * b
  (a + t, a + t)

theorem neg_buggy_plus_only_butterfly_not_injective :
    ¬ (∀ a₁ b₁ a₂ b₂ : Fp,
        buggyPlusOnlyButterfly OMEGA_4 a₁ b₁ = buggyPlusOnlyButterfly OMEGA_4 a₂ b₂ →
          a₁ = a₂ ∧ b₁ = b₂) := by
  intro h
  have hEq : buggyPlusOnlyButterfly OMEGA_4 0 1 = buggyPlusOnlyButterfly OMEGA_4 OMEGA_4 0 := by
    decide
  have hPair := h 0 1 OMEGA_4 0 hEq
  have hneq : (0 : Fp) ≠ OMEGA_4 := by decide
  exact hneq hPair.1

/-! ### Part 7: Master Soundness Theorem & Axiom Audit -/

/-- Master Soundness Theorem for Goldilocks Prime Field `P = 2^64 - 2^32 + 1`
    Radix-2 NTT Butterfly Bijectivity & Cyclic Convolution. -/
theorem goldilocks_ntt_butterfly_bijection_master_soundness :
    -- (1) Goldilocks prime 2-adicity & 128-bit fast reduction soundness
    (P - 1 = 2 ^ 32 * (2 ^ 32 - 1) ∧ ∀ x, goldilocksReduce128 x = x % P) ∧
    -- (2) Cooley-Tukey & Gentleman-Sande butterflies are exact mutual bijections
    (∀ w wInv a b, w * wInv = 1 →
      invCtButterfly wInv (ctButterfly w a b).1 (ctButterfly w a b).2 = (a, b) ∧
      ctButterfly w (invCtButterfly wInv a b).1 (invCtButterfly wInv a b).2 = (a, b) ∧
      invGsButterfly wInv (gsButterfly w a b).1 (gsButterfly w a b).2 = (a, b) ∧
      gsButterfly w (invGsButterfly wInv a b).1 (invGsButterfly wInv a b).2 = (a, b)) ∧
    -- (3) Radix-2 Cooley-Tukey butterfly decomposition of `nttEval (2*m)`
    (∀ m ω a k, ω ^ m = -1 →
      (nttEval (2 * m) ω a k, nttEval (2 * m) ω a (k + m)) =
        ctButterfly (ω ^ k)
          (nttEval m (ω ^ 2) (fun j => a (2 * j)) k)
          (nttEval m (ω ^ 2) (fun j => a (2 * j + 1)) k)) ∧
    -- (4) General NTT inversion & cyclic convolution theorem
    (∀ n ω ωInv nInv, IsNttContext n ω ωInv nInv →
      ∀ a b i, i < n →
        inttEval n ωInv nInv (nttEval n ω a) i = a i ∧
        nttEval n ω (inttEval n ωInv nInv a) i = a i ∧
        inttEval n ωInv nInv (fun k => nttEval n ω a k * nttEval n ω b k) i =
          cyclicConv n a b i) := by
  refine ⟨⟨P_minus_one_two_adicity, goldilocksReduce128_sound⟩, ?_, ?_, ?_⟩
  · intro w wInv a b hw
    exact ⟨ctButterfly_left_inv w wInv a b hw,
           ctButterfly_right_inv w wInv a b hw,
           gsButterfly_left_inv w wInv a b hw,
           gsButterfly_right_inv w wInv a b hw⟩
  · intro m ω a k hhalf
    exact radix2_ct_butterfly_split m ω a k hhalf
  · intro n ω ωInv nInv ctx a b i hi
    exact ⟨intt_ntt_inverse ctx a i hi,
           ntt_intt_inverse ctx a i hi,
           ntt_pointwise_mul_eq_cyclicConv ctx a b i hi⟩

#print axioms goldilocks_ntt_butterfly_bijection_master_soundness
#print axioms ctButterfly_left_inv
#print axioms gsButterfly_left_inv
#print axioms radix2_ct_butterfly_split
#print axioms intt_ntt_inverse
#print axioms ntt_cyclicConv_sound
#print axioms ntt_pointwise_mul_eq_cyclicConv
#print axioms goldilocksReduce128_sound

end ZedVerify.GoldilocksFieldNttButterflyBijectionSound
