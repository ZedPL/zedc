/-
  Wave 95 — Formal Zero-Trust Lean 4.36 Soundness Proof (`w95_lean_02_x64_const_div`)
  Repository: ZedPL/zedc
  Module: verify/lean/X64ConstDivMagicSound.lean

  x86-64 Granlund-Montgomery Constant-Divisor Magic Multiplication Strength Reduction:
  Formalizes constant-divisor magic multiplication strength reduction for the x86-64
  backend (`zed/backend/x64_full/x64_magic_divmod64.zed` and `x64_v5_fastrem_pgo_ext.zed`),
  proving exact quotient and remainder equality against Euclidean division (`Nat.div` /
  `Nat.mod` and `Int.ediv` / `Int.emod`) as well as signed truncating division
  (`Int.tdiv` / `Int.tmod`) across the full 64-bit domain:

    Section 1 — 64-Bit Architectural Domains, Hardware Primitives & Division Lemmas
    Section 2 — General Granlund-Montgomery Unsigned Theorem & Sharp Critical-Point Bound
    Section 3 — x86-64 64-Bit Unsigned Strength Reduction (Pow2, Standard `mul r64`,
                Overflowing 65-Bit Add-Shift, & Constructive Universal Existence)
    Section 4 — Signed 64-Bit Euclidean (`Int.ediv`/`Int.emod`) & Truncating
                (`Int.tdiv`/`Int.tmod`) Magic Multiplication (`imul r64` + `add`/`sub`
                + `sar` + Sign-Bit Fixup) with Non-Overflow Guarantees
    Section 5 — Mechanized x86-64 Register-Machine Semantics, End-to-End Instruction
                Sequence Soundness, & DOIT / `@cryptosafe` `idiv`-Freedom
    Section 6 — Certified Concrete Constant-Divisor Witnesses & Negative-Control
                Counterexamples
    Section 7 — Zero-Trust `#guard_msgs in #print axioms` Verification

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/X64ConstDivMagicSound.lean
-/

namespace ZedVerify.X64ConstDivMagicSound

-- ============================================================================
-- Section 1: 64-Bit Architectural Domains, Hardware Primitives & Division Lemmas
-- ============================================================================

def W64 : Nat := 64
def TWO63 : Nat := 2 ^ 63
def TWO64 : Nat := 2 ^ 64
def U64_MAX : Nat := TWO64 - 1
def I64_HALF : Int := (TWO63 : Int)
def I64_MIN : Int := -I64_HALF
def I64_MAX : Int := I64_HALF - 1
def I64_MOD : Int := (TWO64 : Int)

def isU64 (n : Nat) : Prop := n ≤ U64_MAX
def isI64 (x : Int) : Prop := I64_MIN ≤ x ∧ x ≤ I64_MAX

/-- Unsigned 64×64 -> upper 64 bits (`mul r64` -> `RDX`). -/
def mulhiU64 (n m : Nat) : Nat := (n * m) / TWO64

/-- Signed 64×64 -> upper 64 bits (`imul r64` -> `RDX`, exact floor division by `2^64`). -/
def mulhiI64 (x m : Int) : Int := (x * m) / I64_MOD

/-- Unsigned logical right shift (`shr r64, k`). -/
def shrU64 (n k : Nat) : Nat := n / (2 ^ k)

/-- Signed arithmetic right shift (`sar r64, k`, floor division by `2^k`). -/
def sarI64 (x : Int) (k : Nat) : Int := x / ((2 ^ k : Nat) : Int)

/-- Sign-bit extraction `u64_shr(h, 63)` on two's-complement `i64`: `1` iff `x < 0`. -/
def signBit (x : Int) : Int := if x < 0 then 1 else 0

/-- Branchless sign-mask reflection (`xor x, (sar x, 63)`): maps `x ≥ 0` to `x` and
    `x < 0` to `-1 - x` (two's-complement bitwise NOT). -/
def signReflect (x : Int) : Int := if x < 0 then -1 - x else x

theorem two63_pos : 0 < TWO63 := by decide
theorem two64_pos : 0 < TWO64 := by decide
theorem i64_mod_pos : (0 : Int) < I64_MOD := by decide
theorem i64_zero_bounds : I64_MIN ≤ 0 ∧ 0 ≤ I64_MAX := by decide
theorem pow2_pos_nat (k : Nat) : 0 < 2 ^ k := Nat.two_pow_pos k
theorem pow2_pos_int (k : Nat) : (0 : Int) < ((2 ^ k : Nat) : Int) :=
  Int.natCast_pos.mpr (Nat.two_pow_pos k)

theorem isU64_iff_lt (n : Nat) : isU64 n ↔ n < TWO64 := by
  unfold isU64 U64_MAX TWO64
  omega

/-- Exact Euclidean quotient characterization on `Nat`:
    `q * b ≤ a < (q + 1) * b → a / b = q`. -/
theorem nat_div_eq_of_bounds {a b q : Nat} (hb : 0 < b)
    (hlo : q * b ≤ a) (hhi : a < (q + 1) * b) : a / b = q := by
  have hdiv : b * (a / b) + a % b = a := Nat.div_add_mod a b
  have hmod : a % b < b := Nat.mod_lt a hb
  have h1 : q * b ≤ (a / b) * b + a % b := by rw [Nat.mul_comm (a / b) b]; omega
  have h2 : (a / b) * b + a % b < (q + 1) * b := by rw [Nat.mul_comm (a / b) b]; omega
  have hle : q ≤ a / b := Nat.le_of_not_lt fun hlt => by
    have hq1 : a / b + 1 ≤ q := by omega
    have hmul : (a / b + 1) * b ≤ q * b := Nat.mul_le_mul_right b hq1
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hge : a / b ≤ q := Nat.le_of_not_lt fun hlt => by
    have hq1 : q + 1 ≤ a / b := by omega
    have hmul : (q + 1) * b ≤ (a / b) * b := Nat.mul_le_mul_right b hq1
    omega
  omega

/-- Exact Euclidean quotient characterization on `Int` (for positive divisor `B`):
    `q * B ≤ x < (q + 1) * B → x / B = q`. -/
theorem int_ediv_eq_of_bounds {x q B : Int} (hB : 0 < B)
    (hlo : q * B ≤ x) (hhi : x < (q + 1) * B) : x / B = q := by
  have hx : x = B * q + (x - B * q) := by omega
  have hcomm : B * q = q * B := Int.mul_comm B q
  have hdist : (q + 1) * B = q * B + B := by rw [Int.add_mul, Int.one_mul]
  have hr0 : 0 ≤ x - B * q := by omega
  have hr1 : x - B * q < B := by omega
  rw [hx, Int.mul_add_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt hr0 hr1]
  omega

/-- Chained Euclidean floor division for positive first divisor. -/
theorem int_ediv_ediv_pos (a : Int) {b : Int} (c : Int) (hb : 0 < b) :
    (a / b) / c = a / (b * c) := by
  rw [Int.ediv_ediv]
  have hnot : ¬ (b < 0 ∧ ¬ c ∣ a / b) := by intro h; omega
  simp [hnot]

/-- Euclidean division identity for `Int`: `x - (x / d) * d = x % d`. -/
theorem int_sub_ediv_mul_eq_emod (x d : Int) :
    x - (x / d) * d = x % d := by
  have h := Int.mul_ediv_add_emod x d
  rw [Int.mul_comm d (x / d)] at h
  omega

/-- Truncating division identity for `Int`: `x - Int.tdiv x d * d = Int.tmod x d`. -/
theorem int_sub_tdiv_mul_eq_tmod (x d : Int) :
    x - Int.tdiv x d * d = Int.tmod x d := by
  have h := Int.mul_tdiv_add_tmod x d
  rw [Int.mul_comm d (Int.tdiv x d)] at h
  omega

/-- Unsigned Euclidean remainder identity: `n - (n / d) * d = n % d`. -/
theorem nat_sub_div_mul_eq_mod (n d : Nat) :
    n - (n / d) * d = n % d := by
  have h := Nat.div_add_mod n d
  rw [Nat.mul_comm d (n / d)] at h
  omega

/-- Non-positivity of `Int.tmod x d` when `x ≤ 0`. -/
theorem int_tmod_nonpos_of_nonpos {x d : Int} (hx : x ≤ 0) : Int.tmod x d ≤ 0 := by
  have h1 : Int.tmod x d = -Int.tmod (-x) d := by
    have := Int.neg_tmod x d; omega
  have h2 : Int.tmod (-x) d = (-x) % d := Int.tmod_eq_emod_of_nonneg (by omega)
  by_cases hd0 : d = 0
  · subst hd0; rw [Int.tmod_zero]; exact hx
  · have h3 : 0 ≤ (-x) % d := Int.emod_nonneg (-x) hd0
    omega

/-- Non-positivity of `Int.tdiv x d` when `x ≤ 0` and `0 ≤ d`. -/
theorem int_tdiv_nonpos_of_nonpos_of_nonneg {x d : Int} (hx : x ≤ 0) (hd : 0 ≤ d) :
    Int.tdiv x d ≤ 0 := by
  have h1 : Int.tdiv x d = -Int.tdiv (-x) d := by
    have := Int.neg_tdiv x d; omega
  have h2 : Int.tdiv (-x) d = (-x) / d := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have h3 : 0 ≤ (-x) / d := Int.ediv_nonneg (by omega) hd
  omega

/-- Reflection identity for signed Euclidean division by positive `d`:
    for every `x : Int` and `d > 0`, `x / d = -1 - (-1 - x) / d`. -/
theorem int_ediv_neg_reflect {x d : Int} (hd : 0 < d) :
    x / d = -1 - (-1 - x) / d := by
  let y := -1 - x
  let q' := y / d
  let r' := y % d
  have hdiv : d * q' + r' = y := Int.mul_ediv_add_emod y d
  have hr0 : 0 ≤ r' := Int.emod_nonneg y (by omega)
  have hr1 : r' < d := Int.emod_lt_of_pos y hd
  have hlo : (-1 - q') * d ≤ x := by
    have : (-1 - q') * d = -d - d * q' := by
      rw [Int.sub_mul, Int.neg_mul, Int.one_mul, Int.mul_comm q' d]
    omega
  have hhi : x < (-1 - q' + 1) * d := by
    have : (-1 - q' + 1) * d = -(d * q') := by
      have h0 : -1 - q' + 1 = -q' := by omega
      rw [h0, Int.neg_mul, Int.mul_comm q' d]
    omega
  exact int_ediv_eq_of_bounds hd hlo hhi

/-- Exact conversion from truncating `(Int.tdiv, Int.tmod)` to Euclidean `(Int.ediv, Int.emod)`
    for any positive divisor `d > 0`. -/
theorem int_ediv_from_tdiv_pos {x d : Int} (hd : 0 < d) :
    x / d = Int.tdiv x d - (if Int.tmod x d < 0 then 1 else 0) ∧
    x % d = Int.tmod x d + (if Int.tmod x d < 0 then d else 0) := by
  have hdiv_t : d * Int.tdiv x d + Int.tmod x d = x := Int.mul_tdiv_add_tmod x d
  by_cases hneg : Int.tmod x d < 0
  · simp only [hneg, ↓reduceIte]
    have hgt : -d < Int.tmod x d := by
      by_cases hx : 0 ≤ x
      · have h1 : Int.tmod x d = x % d := Int.tmod_eq_emod_of_nonneg hx
        have h2 : 0 ≤ x % d := Int.emod_nonneg x (by omega)
        omega
      · have h1 : Int.tmod x d = -Int.tmod (-x) d := by
          have := Int.neg_tmod x d; omega
        have h2 : Int.tmod (-x) d = (-x) % d := Int.tmod_eq_emod_of_nonneg (by omega)
        have h3 : (-x) % d < d := Int.emod_lt_of_pos (-x) hd
        omega
    have hlo : (Int.tdiv x d - 1) * d ≤ x := by
      rw [Int.sub_mul, Int.one_mul, Int.mul_comm (Int.tdiv x d) d]; omega
    have hhi : x < (Int.tdiv x d - 1 + 1) * d := by
      have h0 : Int.tdiv x d - 1 + 1 = Int.tdiv x d := by omega
      rw [h0, Int.mul_comm (Int.tdiv x d) d]; omega
    have hq : x / d = Int.tdiv x d - 1 := int_ediv_eq_of_bounds hd hlo hhi
    refine ⟨hq, ?_⟩
    rw [← int_sub_ediv_mul_eq_emod, hq, Int.sub_mul, Int.one_mul, Int.mul_comm (Int.tdiv x d) d]
    omega
  · simp only [hneg, ↓reduceIte, Int.sub_zero, Int.add_zero]
    have hlt : Int.tmod x d < d := by
      by_cases hx : 0 ≤ x
      · rw [Int.tmod_eq_emod_of_nonneg hx]
        exact Int.emod_lt_of_pos x hd
      · have := int_tmod_nonpos_of_nonpos (x := x) (d := d) (by omega)
        omega
    have hlo : Int.tdiv x d * d ≤ x := by rw [Int.mul_comm (Int.tdiv x d) d]; omega
    have hhi : x < (Int.tdiv x d + 1) * d := by
      rw [Int.add_mul, Int.one_mul, Int.mul_comm (Int.tdiv x d) d]; omega
    have hq : x / d = Int.tdiv x d := int_ediv_eq_of_bounds hd hlo hhi
    refine ⟨hq, ?_⟩
    rw [← int_sub_ediv_mul_eq_emod, hq, Int.mul_comm (Int.tdiv x d) d]
    omega

-- ============================================================================
-- Section 2: General Granlund-Montgomery Unsigned Theorem & Sharp Critical Point
-- ============================================================================

/-- Granlund-Montgomery unsigned magic-multiplier certificate for divisor `d` on `[0, nMax]`. -/
structure UMagicCert (d m s nMax : Nat) : Prop where
  d_pos : 0 < d
  lower : 2 ^ s ≤ m * d
  error_bound : (m * d - 2 ^ s) * nMax < 2 ^ s

/-- Core Granlund-Montgomery unsigned quotient theorem:
    for arbitrary shift `s` and domain bound `nMax`, `(m * n) / 2^s = n / d`. -/
theorem granlund_montgomery_unsigned_quot {d m s nMax n : Nat}
    (hc : UMagicCert d m s nMax) (hn : n ≤ nMax) :
    (m * n) / 2 ^ s = n / d := by
  have hpow : 0 < 2 ^ s := pow2_pos_nat s
  let q := n / d
  let r := n % d
  let e := m * d - 2 ^ s
  have hmd : m * d = 2 ^ s + e := by have := hc.lower; omega
  have hdiv : d * q + r = n := Nat.div_add_mod n d
  have hr : r < d := Nat.mod_lt n hc.d_pos
  have hlo : q * 2 ^ s ≤ m * n := by
    have h1 : q * 2 ^ s ≤ q * (m * d) := Nat.mul_le_mul_left q hc.lower
    have h2 : q * (m * d) = m * (d * q) := by
      rw [Nat.mul_comm q (m * d), Nat.mul_assoc, Nat.mul_comm d q]
    have h3 : m * (d * q) ≤ m * n := Nat.mul_le_mul_left m (by omega)
    omega
  have hhi : m * n < (q + 1) * 2 ^ s := by
    have hen : e * n < 2 ^ s :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left e hn) hc.error_bound
    have hexpand : d * (m * n) = 2 ^ s * n + e * n := by
      rw [← Nat.mul_assoc, Nat.mul_comm d m, hmd, Nat.add_mul]
    have hn_le : n + 1 ≤ (q + 1) * d := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q d]; omega
    have hstep1 : 2 ^ s * n + e * n < 2 ^ s * (n + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hstep2 : 2 ^ s * (n + 1) ≤ 2 ^ s * ((q + 1) * d) :=
      Nat.mul_le_mul_left (2 ^ s) hn_le
    have hstep3 : 2 ^ s * ((q + 1) * d) = d * ((q + 1) * 2 ^ s) := by
      rw [Nat.mul_comm (q + 1) d, ← Nat.mul_assoc, Nat.mul_comm (2 ^ s) d,
          Nat.mul_assoc, Nat.mul_comm (2 ^ s) (q + 1)]
    have hdm : d * (m * n) < d * ((q + 1) * 2 ^ s) := by omega
    exact Nat.lt_of_mul_lt_mul_left hdm
  exact nat_div_eq_of_bounds hpow hlo hhi

/-- Core Granlund-Montgomery unsigned remainder theorem:
    `n - ((m * n) / 2^s) * d = n % d`, with no underflow (`q * d ≤ n`). -/
theorem granlund_montgomery_unsigned_rem {d m s nMax n : Nat}
    (hc : UMagicCert d m s nMax) (hn : n ≤ nMax) :
    ((m * n) / 2 ^ s) * d ≤ n ∧ n - ((m * n) / 2 ^ s) * d = n % d := by
  rw [granlund_montgomery_unsigned_quot hc hn]
  have hdiv : d * (n / d) + n % d = n := Nat.div_add_mod n d
  rw [Nat.mul_comm (n / d) d]
  constructor <;> omega

/-- Sharp critical-point `nc = ((nMax + 1) / d) * d - 1` (Granlund-Montgomery Theorem 4.2 /
    Hacker's Delight Fig. 10-2). -/
def criticalPoint (nMax d : Nat) : Nat := ((nMax + 1) / d) * d - 1

structure UMagicCriticalCert (d m s nMax : Nat) : Prop where
  d_pos : 0 < d
  d_le : d ≤ nMax + 1
  lower : 2 ^ s ≤ m * d
  crit_bound : (m * d - 2 ^ s) * criticalPoint nMax d < 2 ^ s

/-- Exactness of Granlund-Montgomery unsigned division under the sharp critical-point bound. -/
theorem granlund_montgomery_critical_quot {d m s nMax n : Nat}
    (hc : UMagicCriticalCert d m s nMax) (hn : n ≤ nMax) :
    (m * n) / 2 ^ s = n / d := by
  have hpow : 0 < 2 ^ s := pow2_pos_nat s
  let q := n / d
  let r := n % d
  let e := m * d - 2 ^ s
  have hmd : m * d = 2 ^ s + e := by have := hc.lower; omega
  have hdiv : d * q + r = n := Nat.div_add_mod n d
  have hr : r < d := Nat.mod_lt n hc.d_pos
  have hlo : q * 2 ^ s ≤ m * n := by
    have h1 : q * 2 ^ s ≤ q * (m * d) := Nat.mul_le_mul_left q hc.lower
    have h2 : q * (m * d) = m * (d * q) := by
      rw [Nat.mul_comm q (m * d), Nat.mul_assoc, Nat.mul_comm d q]
    have h3 : m * (d * q) ≤ m * n := Nat.mul_le_mul_left m (by omega)
    omega
  have hhi : m * n < (q + 1) * 2 ^ s := by
    by_cases hle_nc : n ≤ criticalPoint nMax d
    · have hen : e * n < 2 ^ s :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left e hle_nc) hc.crit_bound
      have hexpand : d * (m * n) = 2 ^ s * n + e * n := by
        rw [← Nat.mul_assoc, Nat.mul_comm d m, hmd, Nat.add_mul]
      have hn_le : n + 1 ≤ (q + 1) * d := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q d]; omega
      have hstep1 : 2 ^ s * n + e * n < 2 ^ s * (n + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hstep2 : 2 ^ s * (n + 1) ≤ 2 ^ s * ((q + 1) * d) :=
        Nat.mul_le_mul_left (2 ^ s) hn_le
      have hstep3 : 2 ^ s * ((q + 1) * d) = d * ((q + 1) * 2 ^ s) := by
        rw [Nat.mul_comm (q + 1) d, ← Nat.mul_assoc, Nat.mul_comm (2 ^ s) d,
            Nat.mul_assoc, Nat.mul_comm (2 ^ s) (q + 1)]
      exact Nat.lt_of_mul_lt_mul_left (by omega : d * (m * n) < d * ((q + 1) * 2 ^ s))
    · have hqmax_pos : 0 < (nMax + 1) / d := Nat.div_pos hc.d_le hc.d_pos
      have hqmax_mul : 0 < ((nMax + 1) / d) * d := Nat.mul_pos hqmax_pos hc.d_pos
      have hnc_def : criticalPoint nMax d + 1 = ((nMax + 1) / d) * d := by
        unfold criticalPoint; omega
      have hqmax_div : d * ((nMax + 1) / d) + (nMax + 1) % d = nMax + 1 :=
        Nat.div_add_mod (nMax + 1) d
      have hqmax_mod : (nMax + 1) % d < d := Nat.mod_lt (nMax + 1) hc.d_pos
      have hn_ge_qmax : ((nMax + 1) / d) * d ≤ n := by omega
      have hn_lt_next : n + 1 < (((nMax + 1) / d) + 1) * d := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((nMax + 1) / d) d] at *
        omega
      have hq_eq : q = (nMax + 1) / d :=
        nat_div_eq_of_bounds hc.d_pos hn_ge_qmax (by omega)
      have hr_le : r + 2 ≤ d := by
        have hcomm : d * ((nMax + 1) / d) = ((nMax + 1) / d) * d := Nat.mul_comm _ _
        have : d * q + r = n := hdiv
        rw [hq_eq] at this
        omega
      have he_nc : e * criticalPoint nMax d < 2 ^ s := hc.crit_bound
      have hn_decomp : n = criticalPoint nMax d + (r + 1) := by
        have hcomm : d * q = ((nMax + 1) / d) * d := by rw [hq_eq, Nat.mul_comm]
        omega
      have hen_bound : e * n < 2 ^ s * (d - r) := by
        rw [hn_decomp, Nat.mul_add]
        have hr1_le_nc : r + 1 ≤ criticalPoint nMax d := by
          have h1 : d ≤ ((nMax + 1) / d) * d := by
            have := Nat.mul_le_mul_right d hqmax_pos
            rw [Nat.one_mul] at this
            exact this
          omega
        have hmul_r1 : e * (r + 1) ≤ e * criticalPoint nMax d :=
          Nat.mul_le_mul_left e hr1_le_nc
        have htwo : 2 ≤ d - r := by omega
        have h2pow : 2 ^ s + 2 ^ s ≤ 2 ^ s * (d - r) := by
          have := Nat.mul_le_mul_left (2 ^ s) htwo
          rw [Nat.mul_two] at this
          exact this
        omega
      have hexpand : d * (m * n) = 2 ^ s * n + e * n := by
        rw [← Nat.mul_assoc, Nat.mul_comm d m, hmd, Nat.add_mul]
      have hrhs : d * ((q + 1) * 2 ^ s) = 2 ^ s * n + 2 ^ s * (d - r) := by
        have hqd : (q + 1) * d = n + (d - r) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q d]; omega
        calc
          d * ((q + 1) * 2 ^ s) = 2 ^ s * ((q + 1) * d) := by
            rw [Nat.mul_comm (q + 1) (2 ^ s), ← Nat.mul_assoc, Nat.mul_comm d (2 ^ s),
                Nat.mul_assoc, Nat.mul_comm d (q + 1)]
          _ = 2 ^ s * (n + (d - r)) := by rw [hqd]
          _ = 2 ^ s * n + 2 ^ s * (d - r) := Nat.mul_add _ _ _
      exact Nat.lt_of_mul_lt_mul_left (by omega : d * (m * n) < d * ((q + 1) * 2 ^ s))
  exact nat_div_eq_of_bounds hpow hlo hhi

theorem granlund_montgomery_critical_rem {d m s nMax n : Nat}
    (hc : UMagicCriticalCert d m s nMax) (hn : n ≤ nMax) :
    ((m * n) / 2 ^ s) * d ≤ n ∧ n - ((m * n) / 2 ^ s) * d = n % d := by
  rw [granlund_montgomery_critical_quot hc hn]
  have hdiv : d * (n / d) + n % d = n := Nat.div_add_mod n d
  rw [Nat.mul_comm (n / d) d]
  constructor <;> omega

-- ============================================================================
-- Section 3: x86-64 Unsigned 64-Bit Strength Reduction Lowering & Existence
-- ============================================================================

/-- Power-of-two unsigned division (`shr r64, k`) matches Euclidean `Nat.div`. -/
theorem x64_u64_pow2_div_exact (n k : Nat) :
    shrU64 n k = n / (2 ^ k) := rfl

/-- Power-of-two unsigned remainder (`and r64, (2^k - 1)`) matches Euclidean `Nat.mod`. -/
theorem x64_u64_pow2_mod_exact (n k : Nat) :
    n - shrU64 n k * (2 ^ k) = n % (2 ^ k) :=
  nat_sub_div_mul_eq_mod n (2 ^ k)

/-- Standard 64-bit unsigned multiply-high + shift (`mul r64; shr rdx, sh`):
    exact Euclidean quotient for all `n ≤ U64_MAX`. -/
theorem x64_u64_mulhi_shr_quot_exact {d m sh n : Nat}
    (hc : UMagicCert d m (W64 + sh) U64_MAX) (hn : isU64 n) :
    shrU64 (mulhiU64 n m) sh = n / d := by
  unfold shrU64 mulhiU64 TWO64
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_comm n m]
  exact granlund_montgomery_unsigned_quot hc hn

/-- Standard 64-bit unsigned multiply-high + shift remainder (`n - q * d = n % d`),
    proven underflow-free and `isU64`. -/
theorem x64_u64_mulhi_shr_rem_exact {d m sh n : Nat}
    (hc : UMagicCert d m (W64 + sh) U64_MAX) (hn : isU64 n) :
    shrU64 (mulhiU64 n m) sh * d ≤ n ∧
    n - shrU64 (mulhiU64 n m) sh * d = n % d ∧
    isU64 (n - shrU64 (mulhiU64 n m) sh * d) := by
  rw [x64_u64_mulhi_shr_quot_exact hc hn]
  have hdiv : d * (n / d) + n % d = n := Nat.div_add_mod n d
  have hcomm : (n / d) * d = d * (n / d) := Nat.mul_comm (n / d) d
  have hsub : n - (n / d) * d = n % d := nat_sub_div_mul_eq_mod n d
  refine ⟨by omega, hsub, ?_⟩
  unfold isU64 at hn ⊢
  omega

/-- Overflowing 65-bit unsigned multiplier (`m = 2^64 + mLow`, `mLow < 2^64`, `sh ≥ 1`):
    models the exact x86-64 Hacker's Delight Fig. 10-2 branchless add-shift sequence
    emitted by `x64_emit_magic_udivmod64_full`:
      `hi = mulhiU64 n mLow`
      `t  = ((n - hi) / 2) + hi`
      `q  = shrU64 t (sh - 1)` -/
def x64AddShiftQuot (n mLow sh : Nat) : Nat :=
  let hi := mulhiU64 n mLow
  let t := (n - hi) / 2 + hi
  shrU64 t (sh - 1)

/-- Intermediate non-underflow and non-overflow invariants for the x86-64 add-shift sequence:
    `hi ≤ n` (so `sub r10, rdx` never underflows) and `((n - hi) / 2) + hi ≤ U64_MAX`
    (so `add r10, rdx` never wraps 64 bits). -/
theorem x64_u64_addshift_no_overflow {n mLow : Nat}
    (hn : isU64 n) (hm : mLow < TWO64) :
    mulhiU64 n mLow ≤ n ∧
    isU64 ((n - mulhiU64 n mLow) / 2 + mulhiU64 n mLow) := by
  have hhi_le : mulhiU64 n mLow ≤ n := by
    unfold mulhiU64
    have hmul : n * mLow ≤ n * TWO64 := Nat.mul_le_mul_left n (Nat.le_of_lt hm)
    have hdiv : (n * mLow) / TWO64 ≤ (n * TWO64) / TWO64 := Nat.div_le_div_right hmul
    rw [Nat.mul_div_cancel n two64_pos] at hdiv
    exact hdiv
  refine ⟨hhi_le, ?_⟩
  unfold isU64 at hn ⊢
  omega

/-- Algebraic identity equating the overflow-free x86-64 add-shift sequence to
    exact 65-bit multiplication `((2^64 + mLow) * n) / 2^(64 + sh)`. -/
theorem x64_u64_addshift_eq_div {n mLow sh : Nat}
    (hm : mLow < TWO64) (hsh : 1 ≤ sh) :
    x64AddShiftQuot n mLow sh = ((TWO64 + mLow) * n) / 2 ^ (W64 + sh) := by
  unfold x64AddShiftQuot shrU64 mulhiU64
  dsimp only
  have hhi_le : (n * mLow) / TWO64 ≤ n := by
    have hmul : n * mLow ≤ n * TWO64 := Nat.mul_le_mul_left n (Nat.le_of_lt hm)
    have hdiv : (n * mLow) / TWO64 ≤ (n * TWO64) / TWO64 := Nat.div_le_div_right hmul
    rw [Nat.mul_div_cancel n two64_pos] at hdiv
    exact hdiv
  have havg : (n - (n * mLow) / TWO64) / 2 + (n * mLow) / TWO64 =
      (n + (n * mLow) / TWO64) / 2 := by
    omega
  rw [havg]
  have hadd_div : n + (n * mLow) / TWO64 = ((TWO64 + mLow) * n) / TWO64 := by
    have hmul : (TWO64 + mLow) * n = n * mLow + TWO64 * n := by
      rw [Nat.add_mul, Nat.mul_comm mLow n, Nat.add_comm]
    rw [hmul, Nat.add_mul_div_left _ _ two64_pos, Nat.add_comm]
  rw [hadd_div, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  have hexp : TWO64 * (2 * 2 ^ (sh - 1)) = 2 ^ (W64 + sh) := by
    unfold TWO64 W64
    have h1 : 2 * 2 ^ (sh - 1) = 2 ^ sh := by
      have hsucc : (sh - 1) + 1 = sh := by omega
      calc 2 * 2 ^ (sh - 1) = 2 ^ (sh - 1) * 2 := Nat.mul_comm _ _
        _ = 2 ^ ((sh - 1) + 1) := (Nat.pow_succ 2 (sh - 1)).symm
        _ = 2 ^ sh := by rw [hsucc]
    rw [h1, ← Nat.pow_add]
  rw [hexp]

/-- Full 64-bit exactness of x86-64 overflowing add-shift quotient and remainder. -/
theorem x64_u64_addshift_quot_exact {d mLow sh n : Nat}
    (hc : UMagicCert d (TWO64 + mLow) (W64 + sh) U64_MAX)
    (hm : mLow < TWO64) (hsh : 1 ≤ sh) (hn : isU64 n) :
    x64AddShiftQuot n mLow sh = n / d := by
  rw [x64_u64_addshift_eq_div hm hsh]
  exact granlund_montgomery_unsigned_quot hc hn

theorem x64_u64_addshift_rem_exact {d mLow sh n : Nat}
    (hc : UMagicCert d (TWO64 + mLow) (W64 + sh) U64_MAX)
    (hm : mLow < TWO64) (hsh : 1 ≤ sh) (hn : isU64 n) :
    x64AddShiftQuot n mLow sh * d ≤ n ∧
    n - x64AddShiftQuot n mLow sh * d = n % d ∧
    isU64 (n - x64AddShiftQuot n mLow sh * d) := by
  rw [x64_u64_addshift_quot_exact hc hm hsh hn]
  have hdiv : d * (n / d) + n % d = n := Nat.div_add_mod n d
  have hcomm : (n / d) * d = d * (n / d) := Nat.mul_comm (n / d) d
  have hsub : n - (n / d) * d = n % d := nat_sub_div_mul_eq_mod n d
  refine ⟨by omega, hsub, ?_⟩
  unfold isU64 at hn ⊢
  omega

/-- Helper: integer ceiling `⌈2^s / d⌉`. -/
def ceilPow2Div (s d : Nat) : Nat := (2 ^ s + d - 1) / d

theorem ceilPow2Div_spec {s d : Nat} (hd : 0 < d) :
    2 ^ s ≤ ceilPow2Div s d * d ∧ ceilPow2Div s d * d - 2 ^ s < d := by
  unfold ceilPow2Div
  have hpow : 0 < 2 ^ s := pow2_pos_nat s
  have hdiv := Nat.div_add_mod (2 ^ s + d - 1) d
  have hmod := Nat.mod_lt (2 ^ s + d - 1) hd
  rw [Nat.mul_comm d _] at hdiv
  constructor <;> omega

/-- Universal constructive existence of a Granlund-Montgomery unsigned 64-bit certificate
    for EVERY divisor `1 ≤ d ≤ U64_MAX`. -/
theorem granlund_montgomery_u64_exists {d : Nat} (hd1 : 1 ≤ d) (hd2 : d ≤ U64_MAX) :
    ∃ (m sh : Nat), sh ≤ 64 ∧ m < 2 * TWO64 ∧
      UMagicCert d m (W64 + sh) U64_MAX := by
  have hd_pos : 0 < d := by omega
  let k := Nat.log2 d
  have hd_lt : d < 2 ^ (k + 1) := Nat.lt_log2_self
  have hd_ge : 2 ^ k ≤ d := Nat.log2_self_le (by omega)
  have hk_lt64 : k < 64 := Nat.lt_of_not_ge fun h64 => by
    have hpow : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h64
    unfold U64_MAX TWO64 at hd2
    omega
  by_cases hpow2 : d = 2 ^ k
  · refine ⟨TWO64, k, by omega, by unfold TWO64; omega, ?_⟩
    refine ⟨hd_pos, ?_, ?_⟩
    · rw [hpow2]; unfold TWO64 W64; rw [Nat.pow_add]; exact Nat.le_refl _
    · have heq : TWO64 * d = 2 ^ (W64 + k) := by
        rw [hpow2]; unfold TWO64 W64; rw [Nat.pow_add]
      rw [heq, Nat.sub_self, Nat.zero_mul]
      exact pow2_pos_nat (W64 + k)
  · have hd_gt : 2 ^ k < d := by omega
    let sh := k + 1
    let m := ceilPow2Div (W64 + sh) d
    have hm_spec := ceilPow2Div_spec (s := W64 + sh) hd_pos
    have hm_lt : m < 2 * TWO64 := by
      have hpow_eq : 2 ^ (W64 + sh) = 2 * TWO64 * 2 ^ k := by
        calc 2 ^ (W64 + sh) = 2 ^ 64 * 2 ^ (k + 1) := by unfold W64 sh; exact Nat.pow_add 2 64 (k + 1)
          _ = TWO64 * (2 ^ k * 2) := congrArg (TWO64 * ·) (Nat.pow_succ 2 k)
          _ = 2 * TWO64 * 2 ^ k := by
              rw [Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm TWO64 2]
      have h2k_le : 2 ^ k + 1 ≤ d := by omega
      have hmul1 : 2 * TWO64 * (2 ^ k + 1) ≤ 2 * TWO64 * d :=
        Nat.mul_le_mul_left (2 * TWO64) h2k_le
      have hmd_bound : m * d < 2 ^ (W64 + sh) + d := by
        have h1 : 2 ^ (W64 + sh) ≤ m * d := hm_spec.1
        have h2 : m * d - 2 ^ (W64 + sh) < d := hm_spec.2
        omega
      have hd_lt_2t : d < 2 * TWO64 := by
        unfold U64_MAX TWO64 at hd2
        unfold TWO64
        omega
      have hmd_lt : m * d < 2 * TWO64 * d := by
        rw [Nat.mul_add, Nat.mul_one] at hmul1
        omega
      exact Nat.lt_of_mul_lt_mul_right hmd_lt
    refine ⟨m, sh, by omega, hm_lt, ⟨hd_pos, hm_spec.1, ?_⟩⟩
    have he_lt : m * d - 2 ^ (W64 + sh) < d := hm_spec.2
    have hstep1 : (m * d - 2 ^ (W64 + sh)) * U64_MAX < d * TWO64 := by
      have h1 : (m * d - 2 ^ (W64 + sh)) * U64_MAX ≤ (m * d - 2 ^ (W64 + sh)) * TWO64 :=
        Nat.mul_le_mul_left _ (by unfold U64_MAX TWO64; omega)
      have h2 : (m * d - 2 ^ (W64 + sh)) * TWO64 < d * TWO64 :=
        Nat.mul_lt_mul_of_pos_right he_lt two64_pos
      omega
    have hstep2 : d * TWO64 ≤ 2 ^ (W64 + sh) := by
      have h1 : d * TWO64 ≤ 2 ^ sh * TWO64 := Nat.mul_le_mul_right TWO64 (Nat.le_of_lt hd_lt)
      have h2 : 2 ^ sh * TWO64 = 2 ^ (W64 + sh) := by
        calc 2 ^ sh * TWO64 = TWO64 * 2 ^ sh := Nat.mul_comm _ _
          _ = 2 ^ 64 * 2 ^ sh := rfl
          _ = 2 ^ (W64 + sh) := (Nat.pow_add 2 W64 sh).symm
      omega
    omega

-- ============================================================================
-- Section 4: Signed 64-Bit Euclidean & Truncating Magic Multiplication
-- ============================================================================

/-- Branchless signed Euclidean division by positive constant `d ≥ 2` via
    sign-mask reflection (`xor x, (sar x, 63)`) + unsigned Granlund-Montgomery
    multiply-high + shift on `[0, 2^63 - 1]`. -/
def x64SignedEuclidQuot (x : Int) (m sh : Nat) : Int :=
  let y : Nat := (signReflect x).toNat
  let q0 : Int := (shrU64 (mulhiU64 y m) sh : Int)
  if x < 0 then -1 - q0 else q0

/-- `signReflect x` maps EVERY `x ∈ [-2^63, 2^63 - 1]` into `[0, 2^63 - 1]` with zero overflow. -/
theorem signReflect_range {x : Int} (hx : isI64 x) :
    0 ≤ signReflect x ∧ signReflect x ≤ I64_MAX := by
  unfold isI64 I64_MIN I64_MAX at hx
  unfold signReflect I64_MAX
  split <;> omega

/-- Exact signed Euclidean quotient theorem (`x64SignedEuclidQuot x m sh = x / d`)
    for ALL `x ∈ [-2^63, 2^63 - 1]` and positive `d ≥ 2`. -/
theorem x64_s64_euclid_quot_exact {d m sh : Nat} {x : Int}
    (hc : UMagicCert d m (W64 + sh) (TWO63 - 1)) (hx : isI64 x) :
    x64SignedEuclidQuot x m sh = x / (d : Int) := by
  have hd_pos_int : (0 : Int) < (d : Int) := Int.natCast_pos.mpr hc.d_pos
  have href := signReflect_range hx
  have hy_le : (signReflect x).toNat ≤ TWO63 - 1 := by
    have h1 : ((signReflect x).toNat : Int) = signReflect x := Int.toNat_of_nonneg href.1
    unfold I64_MAX I64_HALF at href
    omega
  have hq0 : shrU64 (mulhiU64 (signReflect x).toNat m) sh = (signReflect x).toNat / d := by
    unfold shrU64 mulhiU64 TWO64
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_comm (signReflect x).toNat m]
    exact granlund_montgomery_unsigned_quot hc hy_le
  unfold x64SignedEuclidQuot
  dsimp only
  rw [hq0]
  have hcast_div : (((signReflect x).toNat / d : Nat) : Int) =
      signReflect x / (d : Int) := by
    have hto : ((signReflect x).toNat : Int) = signReflect x := Int.toNat_of_nonneg href.1
    rw [← hto]
    exact (Int.natCast_ediv (signReflect x).toNat d).symm
  rw [hcast_div]
  by_cases hneg : x < 0
  · simp only [hneg, ↓reduceIte, signReflect]
    exact (int_ediv_neg_reflect hd_pos_int).symm
  · simp only [hneg, ↓reduceIte, signReflect]

/-- Exact signed Euclidean remainder theorem:
    `x - x64SignedEuclidQuot x m sh * d = x % d`, with `0 ≤ rem < d` and `isI64 rem`. -/
theorem x64_s64_euclid_rem_exact {d m sh : Nat} {x : Int}
    (hc : UMagicCert d m (W64 + sh) (TWO63 - 1))
    (hd_le : d ≤ TWO63) (hx : isI64 x) :
    x - x64SignedEuclidQuot x m sh * (d : Int) = x % (d : Int) ∧
    0 ≤ x - x64SignedEuclidQuot x m sh * (d : Int) ∧
    x - x64SignedEuclidQuot x m sh * (d : Int) < (d : Int) ∧
    isI64 (x - x64SignedEuclidQuot x m sh * (d : Int)) := by
  rw [x64_s64_euclid_quot_exact hc hx, int_sub_ediv_mul_eq_emod]
  have hd_pos : (0 : Int) < (d : Int) := Int.natCast_pos.mpr hc.d_pos
  have h0 : 0 ≤ x % (d : Int) := Int.emod_nonneg x (by omega)
  have h1 : x % (d : Int) < (d : Int) := Int.emod_lt_of_pos x hd_pos
  refine ⟨rfl, h0, h1, ?_⟩
  unfold isI64 I64_MIN I64_MAX I64_HALF
  omega

/-- Signed 64-bit truncating Granlund-Montgomery certificate (Hacker's Delight Fig. 10-1,
    matching `x64_magic_sdiv64_plan` in `zed/backend/x64_full/x64_magic_divmod64.zed`).
    Supports BOTH positive `d ≥ 2` and negative `d ≤ -2`, with `mEff = m_s + adj * 2^64`. -/
structure SMagicTruncCert (d m_s : Int) (sh : Nat) (adj : Int) : Prop where
  d_valid : 2 ≤ d.natAbs ∧ d.natAbs ≤ TWO63 - 1
  m_s_i64 : isI64 m_s
  adj_valid : (d > 0 ∧ ((adj = 0 ∧ 0 < m_s) ∨ (adj = 1 ∧ m_s < 0))) ∨
              (d < 0 ∧ ((adj = 0 ∧ m_s < 0) ∨ (adj = -1 ∧ 0 < m_s)))
  strict_lower : ((2 ^ (W64 + sh) : Nat) : Int) < (m_s + adj * I64_MOD) * d
  error_pos : d > 0 →
    ((m_s + adj * I64_MOD) * d - ((2 ^ (W64 + sh) : Nat) : Int)) * I64_HALF ≤
      ((2 ^ (W64 + sh) : Nat) : Int)
  error_neg : d < 0 →
    ((m_s + adj * I64_MOD) * d - ((2 ^ (W64 + sh) : Nat) : Int)) * I64_HALF <
      ((2 ^ (W64 + sh) : Nat) : Int)

/-- Evaluates the exact x86-64 signed magic-multiplier sequence from `x64_eval_magic_sdiv64`:
      `h0 = mulhiI64 x m_s`
      `h1 = h0 + adj * x`
      `h2 = sarI64 h1 sh`
      `q  = h2 + signBit h2` -/
def x64SignedTruncQuot (x m_s : Int) (sh : Nat) (adj : Int) : Int :=
  let h0 := mulhiI64 x m_s
  let h1 := h0 + adj * x
  let h2 := sarI64 h1 sh
  h2 + signBit h2

/-- Key 64-bit non-overflow lemma: `h1 = mulhiI64 x m_s + adj * x` ALWAYS fits in `i64`
    (`I64_MIN ≤ h1 ≤ I64_MAX`), proving the x86-64 `add rdx, r11` / `sub rdx, r11` fixup
    never overflows signed 64-bit arithmetic! -/
theorem x64_s64_trunc_h1_no_overflow {d m_s : Int} {sh : Nat} {adj x : Int}
    (hc : SMagicTruncCert d m_s sh adj) (hx : isI64 x) :
    isI64 (mulhiI64 x m_s + adj * x) := by
  have hms := hc.m_s_i64
  have hmod_pos : (0 : Int) < I64_MOD := i64_mod_pos
  have hmod_ne : I64_MOD ≠ 0 := by omega
  have heq : mulhiI64 x m_s + adj * x = (x * (m_s + adj * I64_MOD)) / I64_MOD := by
    unfold mulhiI64
    have hmul : x * (m_s + adj * I64_MOD) = x * m_s + I64_MOD * (adj * x) := by
      rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm x adj, Int.mul_assoc]
      have h1 : adj * (x * I64_MOD) = I64_MOD * (adj * x) := by
        rw [Int.mul_comm x I64_MOD, ← Int.mul_assoc, Int.mul_comm adj I64_MOD, Int.mul_assoc]
      rw [h1]
    rw [hmul, Int.add_mul_ediv_left _ _ hmod_ne]
  rw [heq]
  have hmeff_bounds : -I64_MOD < m_s + adj * I64_MOD ∧ m_s + adj * I64_MOD < I64_MOD := by
    unfold isI64 I64_MIN I64_MAX I64_HALF TWO63 at hms
    unfold I64_MOD TWO64
    rcases hc.adj_valid with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> omega
  let mEff := m_s + adj * I64_MOD
  have hlo : I64_MIN * I64_MOD ≤ x * mEff := by
    by_cases hx0 : 0 ≤ x
    · have h1 : -I64_MOD ≤ mEff := by omega
      have h2 : x * (-I64_MOD) ≤ x * mEff := Int.mul_le_mul_of_nonneg_left h1 hx0
      have h3 : x ≤ I64_HALF := by unfold isI64 I64_MAX at hx; omega
      have h4 : I64_MIN * I64_MOD ≤ x * (-I64_MOD) := by
        unfold I64_MIN
        rw [Int.neg_mul, Int.mul_neg]
        have := Int.mul_le_mul_of_nonneg_right h3 (by omega : (0 : Int) ≤ I64_MOD)
        omega
      omega
    · have hx_neg : x ≤ 0 := by omega
      have h1 : mEff ≤ I64_MOD := by omega
      have h2 : x * I64_MOD ≤ x * mEff := Int.mul_le_mul_of_nonpos_left hx_neg h1
      have h3 : I64_MIN ≤ x := hx.1
      have h4 : I64_MIN * I64_MOD ≤ x * I64_MOD :=
        Int.mul_le_mul_of_nonneg_right h3 (by omega : (0 : Int) ≤ I64_MOD)
      omega
  have hhi : x * mEff < I64_HALF * I64_MOD := by
    by_cases hx0 : 0 ≤ x
    · have hx_le : x ≤ I64_HALF - 1 := hx.2
      have h1 : x * mEff ≤ x * I64_MOD := Int.mul_le_mul_of_nonneg_left (by omega) hx0
      have h2 : x * I64_MOD < I64_HALF * I64_MOD :=
        Int.mul_lt_mul_of_pos_right (by omega : x < I64_HALF) hmod_pos
      omega
    · have hx_neg : x < 0 := by omega
      have hx_ge : -I64_HALF ≤ x := hx.1
      have h1 : x * mEff < x * (-I64_MOD) := Int.mul_lt_mul_of_neg_left hmeff_bounds.1 hx_neg
      have h2 : x * (-I64_MOD) ≤ I64_HALF * I64_MOD := by
        rw [Int.mul_neg]
        have := Int.mul_le_mul_of_nonneg_right hx_ge (by omega : (0 : Int) ≤ I64_MOD)
        rw [Int.neg_mul] at this
        omega
      omega
  have hdiv := Int.mul_ediv_add_emod (x * mEff) I64_MOD
  have hrem0 : 0 ≤ (x * mEff) % I64_MOD := Int.emod_nonneg _ hmod_ne
  have hrem1 : (x * mEff) % I64_MOD < I64_MOD := Int.emod_lt_of_pos _ hmod_pos
  let q := (x * mEff) / I64_MOD
  have hcomm : I64_MOD * q = q * I64_MOD := Int.mul_comm I64_MOD q
  have hdiv' : q * I64_MOD + (x * mEff) % I64_MOD = x * mEff := by rw [← hcomm]; exact hdiv
  have hq_lo : I64_MIN ≤ q := by
    by_cases hle : I64_MIN ≤ q
    · exact hle
    · have h1 : q + 1 ≤ I64_MIN := by omega
      have h2 : (q + 1) * I64_MOD ≤ I64_MIN * I64_MOD :=
        Int.mul_le_mul_of_nonneg_right h1 (by omega)
      rw [Int.add_mul, Int.one_mul] at h2
      omega
  have hq_hi : q ≤ I64_MAX := by
    by_cases hle : q ≤ I64_MAX
    · exact hle
    · have h1 : I64_HALF ≤ q := by unfold I64_MAX at hle; omega
      have h2 : I64_HALF * I64_MOD ≤ q * I64_MOD :=
        Int.mul_le_mul_of_nonneg_right h1 (by omega)
      omega
  exact ⟨hq_lo, hq_hi⟩

/-- Helper lemma: `sarI64 (mulhiI64 x m_s + adj * x) sh = (x * (m_s + adj * I64_MOD)) / 2^(64+sh)`. -/
theorem x64_s64_h2_eq_ediv (x m_s adj : Int) (sh : Nat) :
    sarI64 (mulhiI64 x m_s + adj * x) sh =
      (x * (m_s + adj * I64_MOD)) / ((2 ^ (W64 + sh) : Nat) : Int) := by
  unfold sarI64 mulhiI64
  have hmod_ne : I64_MOD ≠ 0 := by have := i64_mod_pos; omega
  have h1 : (x * m_s) / I64_MOD + adj * x =
      (x * (m_s + adj * I64_MOD)) / I64_MOD := by
    have hmul : x * (m_s + adj * I64_MOD) = x * m_s + I64_MOD * (adj * x) := by
      rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm x adj, Int.mul_assoc]
      have hcomm : adj * (x * I64_MOD) = I64_MOD * (adj * x) := by
        rw [Int.mul_comm x I64_MOD, ← Int.mul_assoc, Int.mul_comm adj I64_MOD, Int.mul_assoc]
      rw [hcomm]
    rw [hmul, Int.add_mul_ediv_left _ _ hmod_ne]
  rw [h1, int_ediv_ediv_pos _ _ i64_mod_pos]
  have hpow : I64_MOD * ((2 ^ sh : Nat) : Int) = ((2 ^ (W64 + sh) : Nat) : Int) := by
    unfold I64_MOD TWO64 W64
    rw [← Int.natCast_mul, ← Nat.pow_add]
  rw [hpow]

/-- Exact signed truncating quotient theorem for POSITIVE divisor `d ≥ 2`:
    `x64SignedTruncQuot x m_s sh adj = Int.tdiv x d` for ALL `x ∈ [-2^63, 2^63 - 1]`. -/
theorem x64_s64_trunc_quot_pos_exact {d m_s : Int} {sh : Nat} {adj x : Int}
    (hc : SMagicTruncCert d m_s sh adj) (hd_pos : 0 < d) (hx : isI64 x) :
    x64SignedTruncQuot x m_s sh adj = Int.tdiv x d := by
  unfold x64SignedTruncQuot
  dsimp only
  rw [x64_s64_h2_eq_ediv]
  let B : Int := ((2 ^ (W64 + sh) : Nat) : Int)
  let mEff : Int := m_s + adj * I64_MOD
  let e : Int := mEff * d - B
  have hB_pos : 0 < B := pow2_pos_int (W64 + sh)
  have he_pos : 0 < e := by
    dsimp only [e, mEff, B]
    have := hc.strict_lower
    omega
  have hmd : mEff * d = B + e := by omega
  have herr : e * I64_HALF ≤ B := hc.error_pos hd_pos
  have hexpand : d * (x * mEff) = B * x + e * x := by
    have h1 : d * (x * mEff) = (mEff * d) * x := by
      rw [Int.mul_comm x mEff, ← Int.mul_assoc, Int.mul_comm d mEff]
    rw [h1, hmd, Int.add_mul]
  by_cases hx_nn : 0 ≤ x
  · let q := x / d
    let r := x % d
    have hdiv : d * q + r = x := Int.mul_ediv_add_emod x d
    have hr0 : 0 ≤ r := Int.emod_nonneg x (by omega)
    have hr1 : r < d := Int.emod_lt_of_pos x hd_pos
    have hq_nn : 0 ≤ q := Int.ediv_nonneg hx_nn (by omega)
    have hx_lt : x < I64_HALF := by unfold isI64 I64_MAX at hx; omega
    have hex_lt : e * x < B := by
      have h1 : e * x < e * I64_HALF := Int.mul_lt_mul_of_pos_left hx_lt he_pos
      omega
    have hlo : q * B ≤ x * mEff := by
      have h1 : d * (q * B) ≤ d * (x * mEff) := by
        have hl : d * (q * B) = B * (d * q) := by
          rw [← Int.mul_assoc, Int.mul_comm (d * q) B]
        rw [hl, hexpand]
        have hbr : 0 ≤ B * r := Int.mul_nonneg (by omega) hr0
        have hex0 : 0 ≤ e * x := Int.mul_nonneg (by omega) hx_nn
        have : B * (d * q) + B * r = B * x := by rw [← Int.mul_add, hdiv]
        omega
      exact Int.le_of_mul_le_mul_left h1 hd_pos
    have hhi : x * mEff < (q + 1) * B := by
      have h1 : d * (x * mEff) < d * ((q + 1) * B) := by
        have hrhs : d * ((q + 1) * B) = B * ((q + 1) * d) := by
          rw [Int.mul_comm (q + 1) B, ← Int.mul_assoc, Int.mul_comm d B,
              Int.mul_assoc, Int.mul_comm d (q + 1)]
        rw [hexpand, hrhs]
        have hqd : x + 1 ≤ (q + 1) * d := by
          rw [Int.add_mul, Int.one_mul, Int.mul_comm q d]; omega
        have hstep : B * (x + 1) ≤ B * ((q + 1) * d) :=
          Int.mul_le_mul_of_nonneg_left hqd (by omega)
        rw [Int.mul_add, Int.mul_one] at hstep
        omega
      exact Int.lt_of_mul_lt_mul_left h1 (by omega)
    have hh2 : (x * mEff) / B = q := int_ediv_eq_of_bounds hB_pos hlo hhi
    rw [hh2]
    unfold signBit
    have hnot : ¬ (q < 0) := by omega
    simp only [hnot, ↓reduceIte, Int.add_zero, Int.tdiv_eq_ediv_of_nonneg hx_nn]
    rfl
  · have hx_neg : x < 0 := by omega
    let qt := Int.tdiv x d
    let rt := Int.tmod x d
    have hdiv_t : d * qt + rt = x := Int.mul_tdiv_add_tmod x d
    have hqt_le0 : qt ≤ 0 := int_tdiv_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    have hrt_le0 : rt ≤ 0 := int_tmod_nonpos_of_nonpos (by omega)
    have hrt_gt : -d < rt := by
      have h1 : Int.tmod x d = -Int.tmod (-x) d := by
        have := Int.neg_tmod x d; omega
      have h2 : Int.tmod (-x) d = (-x) % d := Int.tmod_eq_emod_of_nonneg (by omega)
      have h3 : (-x) % d < d := Int.emod_lt_of_pos (-x) hd_pos
      omega
    have hex_neg : e * x < 0 := Int.mul_neg_of_pos_of_neg he_pos hx_neg
    have hex_ge : -B ≤ e * x := by
      have hx_ge : -I64_HALF ≤ x := hx.1
      have h1 : e * (-I64_HALF) ≤ e * x := Int.mul_le_mul_of_nonneg_left hx_ge (by omega)
      rw [Int.mul_neg] at h1
      omega
    have hlo : (qt - 1) * B ≤ x * mEff := by
      have h1 : d * ((qt - 1) * B) ≤ d * (x * mEff) := by
        have hl : d * ((qt - 1) * B) = B * (d * qt) - B * d := by
          rw [Int.sub_mul, Int.one_mul, Int.mul_sub, ← Int.mul_assoc,
              Int.mul_comm (d * qt) B, Int.mul_comm d B]
        have hxB : B * x = B * (d * qt) + B * rt := by rw [← Int.mul_add, hdiv_t]
        have hbrt : B * (-d + 1) ≤ B * rt := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        rw [Int.mul_add, Int.mul_neg, Int.mul_one] at hbrt
        rw [hl, hexpand, hxB]
        omega
      exact Int.le_of_mul_le_mul_left h1 hd_pos
    have hhi : x * mEff < qt * B := by
      have h1 : d * (x * mEff) < d * (qt * B) := by
        have hrhs : d * (qt * B) = B * (d * qt) := by
          rw [← Int.mul_assoc, Int.mul_comm (d * qt) B]
        have hxB : B * x = B * (d * qt) + B * rt := by rw [← Int.mul_add, hdiv_t]
        have hbrt : B * rt ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hrt_le0
        rw [hexpand, hxB, hrhs]
        omega
      exact Int.lt_of_mul_lt_mul_left h1 (by omega)
    have hh2 : (x * mEff) / B = qt - 1 := by
      have hhi' : x * mEff < (qt - 1 + 1) * B := by
        have : qt - 1 + 1 = qt := by omega
        rw [this]; exact hhi
      exact int_ediv_eq_of_bounds hB_pos hlo hhi'
    rw [hh2]
    unfold signBit
    have hlt0 : qt - 1 < 0 := by omega
    simp only [hlt0, ↓reduceIte]
    omega

/-- Exact signed truncating quotient theorem for NEGATIVE divisor `d ≤ -2`:
    `x64SignedTruncQuot x m_s sh adj = Int.tdiv x d` for ALL `x ∈ [-2^63, 2^63 - 1]`. -/
theorem x64_s64_trunc_quot_neg_exact {d m_s : Int} {sh : Nat} {adj x : Int}
    (hc : SMagicTruncCert d m_s sh adj) (hd_neg : d < 0) (hx : isI64 x) :
    x64SignedTruncQuot x m_s sh adj = Int.tdiv x d := by
  unfold x64SignedTruncQuot
  dsimp only
  rw [x64_s64_h2_eq_ediv]
  let B : Int := ((2 ^ (W64 + sh) : Nat) : Int)
  let mEff : Int := m_s + adj * I64_MOD
  let ad : Int := -d
  let mPos : Int := -mEff
  let e : Int := mEff * d - B
  have had_pos : 0 < ad := by omega
  have hB_pos : 0 < B := pow2_pos_int (W64 + sh)
  have he_pos : 0 < e := by
    dsimp only [e, mEff, B]
    have := hc.strict_lower
    omega
  have hmd : mPos * ad = B + e := by
    have : mPos * ad = mEff * d := Int.neg_mul_neg mEff d
    omega
  have herr : e * I64_HALF < B := hc.error_neg hd_neg
  have hexpand : ad * (x * mEff) = B * (-x) + e * (-x) := by
    have h1 : x * mEff = (-x) * mPos := (Int.neg_mul_neg x mEff).symm
    have h2 : ad * ((-x) * mPos) = (mPos * ad) * (-x) := by
      rw [Int.mul_comm (-x) mPos, ← Int.mul_assoc, Int.mul_comm ad mPos]
    rw [h1, h2, hmd, Int.add_mul]
  by_cases hx_le0 : x ≤ 0
  · let y := -x
    have hy_nn : 0 ≤ y := by omega
    have hy_le : y ≤ I64_HALF := by unfold isI64 I64_MIN at hx; omega
    let q := y / ad
    let r := y % ad
    have hdiv : ad * q + r = y := Int.mul_ediv_add_emod y ad
    have hr0 : 0 ≤ r := Int.emod_nonneg y (by omega)
    have hr1 : r < ad := Int.emod_lt_of_pos y had_pos
    have hq_nn : 0 ≤ q := Int.ediv_nonneg hy_nn (by omega)
    have hey_lt : e * y < B := by
      have h1 : e * y ≤ e * I64_HALF := Int.mul_le_mul_of_nonneg_left hy_le (by omega)
      omega
    have hlo : q * B ≤ x * mEff := by
      have h1 : ad * (q * B) ≤ ad * (x * mEff) := by
        have hl : ad * (q * B) = B * (ad * q) := by
          rw [← Int.mul_assoc, Int.mul_comm (ad * q) B]
        have hBy : B * y = B * (ad * q) + B * r := by rw [← Int.mul_add, hdiv]
        have hbr : 0 ≤ B * r := Int.mul_nonneg (by omega) hr0
        have hey0 : 0 ≤ e * y := Int.mul_nonneg (by omega) hy_nn
        rw [hl, hexpand]
        change B * (ad * q) ≤ B * y + e * y
        omega
      exact Int.le_of_mul_le_mul_left h1 had_pos
    have hhi : x * mEff < (q + 1) * B := by
      have h1 : ad * (x * mEff) < ad * ((q + 1) * B) := by
        have hrhs : ad * ((q + 1) * B) = B * ((q + 1) * ad) := by
          rw [Int.mul_comm (q + 1) B, ← Int.mul_assoc, Int.mul_comm ad B,
              Int.mul_assoc, Int.mul_comm ad (q + 1)]
        have hqd : y + 1 ≤ (q + 1) * ad := by
          rw [Int.add_mul, Int.one_mul, Int.mul_comm q ad]; omega
        have hstep : B * (y + 1) ≤ B * ((q + 1) * ad) :=
          Int.mul_le_mul_of_nonneg_left hqd (by omega)
        rw [Int.mul_add, Int.mul_one] at hstep
        rw [hexpand, hrhs]
        change B * y + e * y < B * ((q + 1) * ad)
        omega
      exact Int.lt_of_mul_lt_mul_left h1 (by omega)
    have hh2 : (x * mEff) / B = q := int_ediv_eq_of_bounds hB_pos hlo hhi
    rw [hh2]
    unfold signBit
    have hnot : ¬ (q < 0) := by omega
    simp only [hnot, ↓reduceIte, Int.add_zero]
    have htdiv_eq : Int.tdiv x d = q := by
      have h1 : Int.tdiv x d = Int.tdiv (-x) (-d) := by
        rw [Int.neg_tdiv, Int.tdiv_neg, Int.neg_neg]
      rw [h1]
      exact Int.tdiv_eq_ediv_of_nonneg hy_nn
    exact htdiv_eq.symm
  · have hx_pos : 0 < x := by omega
    have hx_lt : x < I64_HALF := by unfold isI64 I64_MAX at hx; omega
    let q0 := x / ad
    let r0 := x % ad
    let qt := -q0
    have hdiv : ad * q0 + r0 = x := Int.mul_ediv_add_emod x ad
    have hr0_nn : 0 ≤ r0 := Int.emod_nonneg x (by omega)
    have hr0_lt : r0 < ad := Int.emod_lt_of_pos x had_pos
    have hq0_nn : 0 ≤ q0 := Int.ediv_nonneg (by omega) (by omega)
    have hex_pos : 0 < e * x := Int.mul_pos he_pos hx_pos
    have hex_lt : e * x < B := by
      have h1 : e * x < e * I64_HALF := Int.mul_lt_mul_of_pos_left hx_lt he_pos
      omega
    have hneg_expand : ad * (x * mEff) = -(B * x) - e * x := by
      rw [hexpand, Int.mul_neg, Int.mul_neg]; omega
    have hlo : (qt - 1) * B ≤ x * mEff := by
      have h1 : ad * ((qt - 1) * B) ≤ ad * (x * mEff) := by
        have hl : ad * ((qt - 1) * B) = -(B * (ad * q0)) - B * ad := by
          calc ad * ((qt - 1) * B) = ad * (-(q0 * B) - B) :=
                congrArg (ad * ·) (by change (-q0 - 1) * B = -(q0 * B) - B; rw [Int.sub_mul, Int.neg_mul, Int.one_mul])
            _ = ad * (-(q0 * B)) - ad * B := Int.mul_sub _ _ _
            _ = -(ad * (q0 * B)) - B * ad := by rw [Int.mul_neg, Int.mul_comm ad B]
            _ = -(B * (ad * q0)) - B * ad := by rw [← Int.mul_assoc, Int.mul_comm (ad * q0) B]
        have hBx : B * x = B * (ad * q0) + B * r0 := by rw [← Int.mul_add, hdiv]
        have hbr0 : B * r0 ≤ B * (ad - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        rw [Int.mul_sub, Int.mul_one] at hbr0
        rw [hl, hneg_expand, hBx]
        omega
      exact Int.le_of_mul_le_mul_left h1 had_pos
    have hhi : x * mEff < qt * B := by
      have h1 : ad * (x * mEff) < ad * (qt * B) := by
        have hrhs : ad * (qt * B) = -(B * (ad * q0)) := by
          calc ad * (qt * B) = ad * (-(q0 * B)) := congrArg (ad * ·) (Int.neg_mul q0 B)
            _ = -(ad * (q0 * B)) := Int.mul_neg _ _
            _ = -(B * (ad * q0)) := by rw [← Int.mul_assoc, Int.mul_comm (ad * q0) B]
        have hBx : B * x = B * (ad * q0) + B * r0 := by rw [← Int.mul_add, hdiv]
        have hbr0 : 0 ≤ B * r0 := Int.mul_nonneg (by omega) hr0_nn
        rw [hneg_expand, hBx, hrhs]
        omega
      exact Int.lt_of_mul_lt_mul_left h1 (by omega)
    have hh2 : (x * mEff) / B = qt - 1 := by
      have hhi' : x * mEff < (qt - 1 + 1) * B := by
        have : qt - 1 + 1 = qt := by omega
        rw [this]; exact hhi
      exact int_ediv_eq_of_bounds hB_pos hlo hhi'
    rw [hh2]
    unfold signBit
    have hlt0 : qt - 1 < 0 := by omega
    simp only [hlt0, ↓reduceIte]
    have htdiv_eq : Int.tdiv x d = qt := by
      have h1 : Int.tdiv x d = -Int.tdiv x (-d) := by
        have := Int.tdiv_neg x (-d)
        rw [Int.neg_neg] at this
        omega
      rw [h1, Int.tdiv_eq_ediv_of_nonneg (by omega)]
    omega

/-- Unified signed 64-bit truncating quotient & remainder soundness theorem
    (covers BOTH `d ≥ 2` and `d ≤ -2`, with `isI64` non-overflow for `q * d` and `x - q * d`). -/
theorem x64_s64_trunc_divmod_exact {d m_s : Int} {sh : Nat} {adj x : Int}
    (hc : SMagicTruncCert d m_s sh adj) (hx : isI64 x) :
    x64SignedTruncQuot x m_s sh adj = Int.tdiv x d ∧
    x - x64SignedTruncQuot x m_s sh adj * d = Int.tmod x d ∧
    isI64 (x64SignedTruncQuot x m_s sh adj * d) ∧
    isI64 (x - x64SignedTruncQuot x m_s sh adj * d) := by
  have hq : x64SignedTruncQuot x m_s sh adj = Int.tdiv x d := by
    rcases hc.adj_valid with ⟨hd_pos, _⟩ | ⟨hd_neg, _⟩
    · exact x64_s64_trunc_quot_pos_exact hc hd_pos hx
    · exact x64_s64_trunc_quot_neg_exact hc hd_neg hx
  rw [hq, int_sub_tdiv_mul_eq_tmod]
  have hd_abs_pos : (0 : Int) < (d.natAbs : Int) := by
    have := hc.d_valid.1; omega
  have htmod_abs : ∀ y : Int, 0 ≤ y → 0 ≤ Int.tmod y d ∧ Int.tmod y d < (d.natAbs : Int) ∧ Int.tmod y d ≤ y := by
    intro y hy0
    have h1 : Int.tmod y d = y % (d.natAbs : Int) := by
      by_cases hd0 : 0 ≤ d
      · have habs : (d.natAbs : Int) = d := Int.natAbs_of_nonneg hd0
        rw [habs, Int.tmod_eq_emod_of_nonneg hy0]
      · have habs : (d.natAbs : Int) = -d := by omega
        rw [habs, ← Int.tmod_neg y d]
        exact Int.tmod_eq_emod_of_nonneg hy0
    rw [h1]
    have h0 : 0 ≤ y % (d.natAbs : Int) := Int.emod_nonneg y (by omega)
    have hlt : y % (d.natAbs : Int) < (d.natAbs : Int) := Int.emod_lt_of_pos y hd_abs_pos
    have hle : y % (d.natAbs : Int) ≤ y := by
      have hnat : y = (y.toNat : Int) := (Int.toNat_of_nonneg hy0).symm
      rw [hnat, ← Int.natCast_emod]
      exact Int.ofNat_le.mpr (Nat.mod_le y.toNat d.natAbs)
    exact ⟨h0, hlt, hle⟩
  have hzb := i64_zero_bounds
  refine ⟨rfl, rfl, ?_, ?_⟩
  · have hdiv := Int.mul_tdiv_add_tmod x d
    have hcomm : Int.tdiv x d * d = d * Int.tdiv x d := Int.mul_comm _ _
    unfold isI64 at hx ⊢
    by_cases hx0 : 0 ≤ x
    · have hb := htmod_abs x hx0
      omega
    · have hb := htmod_abs (-x) (by omega)
      have hneg : Int.tmod x d = -Int.tmod (-x) d := by
        have := Int.neg_tmod x d; omega
      omega
  · have hd_le : (d.natAbs : Int) ≤ I64_MAX := by
      have := hc.d_valid.2
      unfold I64_MAX I64_HALF; omega
    unfold isI64 I64_MIN I64_MAX I64_HALF at *
    by_cases hx0 : 0 ≤ x
    · have hb := htmod_abs x hx0
      omega
    · have hb := htmod_abs (-x) (by omega)
      have hneg : Int.tmod x d = -Int.tmod (-x) d := by
        have := Int.neg_tmod x d; omega
      omega

/-- Non-negative fast path (`0 ≤ x ≤ I64_MAX`, `is_nn = true` in `x64_emit_magic_sdivmod64`):
    uses unsigned `mul r64` + `shr` + optional `neg` (when `d < 0`) without `signBit` fixup. -/
theorem x64_s64_nn_fastpath_exact {ad m sh : Nat} {x : Int}
    (hc : UMagicCert ad m (W64 + sh) (TWO63 - 1)) (hx0 : 0 ≤ x) (hx1 : x ≤ I64_MAX) :
    let q : Int := (shrU64 (mulhiU64 x.toNat m) sh : Int)
    q = x / (ad : Int) ∧
    q = Int.tdiv x (ad : Int) ∧
    -q = Int.tdiv x (-(ad : Int)) ∧
    x - q * (ad : Int) = x % (ad : Int) ∧
    x - q * (ad : Int) = Int.tmod x (ad : Int) := by
  have hx_le : x.toNat ≤ TWO63 - 1 := by
    have h1 : (x.toNat : Int) = x := Int.toNat_of_nonneg hx0
    unfold I64_MAX I64_HALF at hx1
    omega
  have hq_nat : shrU64 (mulhiU64 x.toNat m) sh = x.toNat / ad := by
    unfold shrU64 mulhiU64 TWO64
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_comm x.toNat m]
    exact granlund_montgomery_unsigned_quot hc hx_le
  have hq_ediv : (shrU64 (mulhiU64 x.toNat m) sh : Int) = x / (ad : Int) := by
    rw [hq_nat]
    have hto : (x.toNat : Int) = x := Int.toNat_of_nonneg hx0
    rw [← hto]
    exact (Int.natCast_ediv x.toNat ad).symm
  have hq_tdiv : (shrU64 (mulhiU64 x.toNat m) sh : Int) = Int.tdiv x (ad : Int) := by
    rw [hq_ediv, Int.tdiv_eq_ediv_of_nonneg hx0]
  have hq_neg : -(shrU64 (mulhiU64 x.toNat m) sh : Int) = Int.tdiv x (-(ad : Int)) := by
    rw [hq_tdiv, Int.tdiv_neg]
  have hrem_e : x - (shrU64 (mulhiU64 x.toNat m) sh : Int) * (ad : Int) = x % (ad : Int) := by
    rw [hq_ediv, int_sub_ediv_mul_eq_emod]
  have hrem_t : x - (shrU64 (mulhiU64 x.toNat m) sh : Int) * (ad : Int) = Int.tmod x (ad : Int) := by
    rw [hq_tdiv, int_sub_tdiv_mul_eq_tmod]
  exact ⟨hq_ediv, hq_tdiv, hq_neg, hrem_e, hrem_t⟩

-- ============================================================================
-- Section 5: Mechanized x86-64 Register-Machine Semantics & End-to-End Soundness
-- ============================================================================

/-- Physical x86-64 registers used by `x64_magic_divmod64.zed` (`RAX`, `RDX`, `R10`, `R11`)
    plus a representative callee-saved register `RBX` for preservation verification. -/
inductive X64Reg where
  | rax | rdx | r10 | r11 | rbx
  deriving DecidableEq, Repr

/-- Register-file state. -/
structure X64State where
  rax : Int
  rdx : Int
  r10 : Int
  r11 : Int
  rbx : Int
  deriving DecidableEq, Repr

def X64State.get (st : X64State) : X64Reg → Int
  | .rax => st.rax
  | .rdx => st.rdx
  | .r10 => st.r10
  | .r11 => st.r11
  | .rbx => st.rbx

def X64State.set (st : X64State) (r : X64Reg) (v : Int) : X64State :=
  match r with
  | .rax => { st with rax := v }
  | .rdx => { st with rdx := v }
  | .r10 => { st with r10 := v }
  | .r11 => { st with r11 := v }
  | .rbx => { st with rbx := v }

/-- Abstract x86-64 instruction set for constant-divisor lowering (including `idiv` so we
    can formally prove `idiv`-freedom / Intel DOIT compliance). -/
inductive X64Op where
  | mov (dst src : X64Reg)
  | movabs (dst : X64Reg) (imm : Int)
  | mul1_u64 (src : X64Reg)
  | imul1_s64 (src : X64Reg)
  | add (dst src : X64Reg)
  | sub (dst src : X64Reg)
  | shr (dst : X64Reg) (k : Nat)
  | sar (dst : X64Reg) (k : Nat)
  | signReflectOp (dst src : X64Reg)
  | signBitAdd (dst : X64Reg)
  | imul_rr (dst src : X64Reg)
  | neg (dst : X64Reg)
  | idiv (src : X64Reg)
  deriving DecidableEq, Repr

def X64Op.isIdiv : X64Op → Bool
  | .idiv _ => true
  | _ => false

def execOp (st : X64State) : X64Op → X64State
  | .mov dst src => st.set dst (st.get src)
  | .movabs dst imm => st.set dst imm
  | .mul1_u64 src =>
      st.set .rdx ((mulhiU64 st.rax.toNat (st.get src).toNat : Nat) : Int)
  | .imul1_s64 src =>
      st.set .rdx (mulhiI64 st.rax (st.get src))
  | .add dst src => st.set dst (st.get dst + st.get src)
  | .sub dst src => st.set dst (st.get dst - st.get src)
  | .shr dst k => st.set dst ((shrU64 (st.get dst).toNat k : Nat) : Int)
  | .sar dst k => st.set dst (sarI64 (st.get dst) k)
  | .signReflectOp dst src =>
      st.set dst (if st.get src < 0 then -1 - st.get dst else st.get dst)
  | .signBitAdd dst =>
      let v := st.get dst
      (st.set .r10 (signBit v)).set dst (v + signBit v)
  | .imul_rr dst src => st.set dst (st.get dst * st.get src)
  | .neg dst => st.set dst (-st.get dst)
  | .idiv src => st.set .rax (Int.tdiv st.rax (st.get src))

def execProg (prog : List X64Op) (st : X64State) : X64State :=
  prog.foldl execOp st

/-- Emits x86-64 unsigned 64-bit magic quotient (`RAX -> RAX`, matching `x64_emit_magic_udivmod64_full`). -/
def emitU64MagicDiv (m : Nat) (sh : Nat) (addInd : Bool) : List X64Op :=
  if addInd then
    [ .mov .r11 .rax
    , .movabs .r10 (m : Int)
    , .mul1_u64 .r10
    , .mov .r10 .r11
    , .sub .r10 .rdx
    , .shr .r10 1
    , .add .r10 .rdx
    , .shr .r10 (sh - 1)
    , .mov .rax .r10 ]
  else
    [ .movabs .r10 (m : Int)
    , .mul1_u64 .r10
    , .shr .rdx sh
    , .mov .rax .rdx ]

/-- Emits x86-64 unsigned 64-bit magic remainder (`RAX -> RAX`: `n - q * d`). -/
def emitU64MagicMod (d m : Nat) (sh : Nat) (addInd : Bool) : List X64Op :=
  if addInd then
    [ .mov .r11 .rax
    , .movabs .r10 (m : Int)
    , .mul1_u64 .r10
    , .mov .r10 .r11
    , .sub .r10 .rdx
    , .shr .r10 1
    , .add .r10 .rdx
    , .shr .r10 (sh - 1)
    , .mov .rdx .r10
    , .movabs .r10 (d : Int)
    , .imul_rr .rdx .r10
    , .sub .r11 .rdx
    , .mov .rax .r11 ]
  else
    [ .mov .r11 .rax
    , .movabs .r10 (m : Int)
    , .mul1_u64 .r10
    , .shr .rdx sh
    , .movabs .r10 (d : Int)
    , .imul_rr .rdx .r10
    , .sub .r11 .rdx
    , .mov .rax .r11 ]

/-- Emits x86-64 branchless signed Euclidean division (`x / d`, `RAX -> RAX`). -/
def emitS64EuclidDiv (m sh : Nat) : List X64Op :=
  [ .mov .r11 .rax
  , .signReflectOp .rax .r11
  , .movabs .r10 (m : Int)
  , .mul1_u64 .r10
  , .shr .rdx sh
  , .signReflectOp .rdx .r11
  , .mov .rax .rdx ]

/-- Emits x86-64 branchless signed Euclidean remainder (`x % d`, `RAX -> RAX`). -/
def emitS64EuclidMod (d m sh : Nat) : List X64Op :=
  [ .mov .r11 .rax
  , .signReflectOp .rax .r11
  , .movabs .r10 (m : Int)
  , .mul1_u64 .r10
  , .shr .rdx sh
  , .signReflectOp .rdx .r11
  , .movabs .r10 (d : Int)
  , .imul_rr .rdx .r10
  , .sub .r11 .rdx
  , .mov .rax .r11 ]

/-- Emits x86-64 signed truncating magic division (`Int.tdiv x d`, matching `x64_emit_magic_sdivmod64`). -/
def emitS64TruncDiv (m_s : Int) (sh : Nat) (adj : Int) : List X64Op :=
  let adjOps : List X64Op :=
    if adj = 1 then [.add .rdx .r11]
    else if adj = -1 then [.sub .rdx .r11]
    else []
  [ .mov .r11 .rax
  , .movabs .r10 m_s
  , .imul1_s64 .r10 ] ++ adjOps ++
  [ .sar .rdx sh
  , .signBitAdd .rdx
  , .mov .rax .rdx ]

/-- Emits x86-64 signed truncating magic remainder (`Int.tmod x d`, matching `x64_emit_magic_sdivmod64`). -/
def emitS64TruncMod (d m_s : Int) (sh : Nat) (adj : Int) : List X64Op :=
  let adjOps : List X64Op :=
    if adj = 1 then [.add .rdx .r11]
    else if adj = -1 then [.sub .rdx .r11]
    else []
  [ .mov .r11 .rax
  , .movabs .r10 m_s
  , .imul1_s64 .r10 ] ++ adjOps ++
  [ .sar .rdx sh
  , .signBitAdd .rdx
  , .movabs .r10 d
  , .imul_rr .rdx .r10
  , .sub .r11 .rdx
  , .mov .rax .r11 ]

/-- End-to-end x86-64 machine soundness: standard unsigned `emitU64MagicDiv` computes `n / d`
    and preserves callee-saved `RBX`. -/
theorem x64_exec_u64_magic_div_std_sound {d m sh n : Nat} {st : X64State}
    (hc : UMagicCert d m (W64 + sh) U64_MAX) (hn : isU64 n) (hrax : st.rax = (n : Int)) :
    (execProg (emitU64MagicDiv m sh false) st).rax = ((n / d : Nat) : Int) ∧
    (execProg (emitU64MagicDiv m sh false) st).rbx = st.rbx := by
  simp only [emitU64MagicDiv, Bool.false_eq_true, ↓reduceIte, execProg, List.foldl, execOp,
             X64State.get, X64State.set, hrax, Int.toNat_natCast, and_true]
  exact congrArg Int.ofNat (x64_u64_mulhi_shr_quot_exact hc hn)

/-- End-to-end x86-64 machine soundness: overflowing 65-bit add-shift `emitU64MagicDiv`
    computes `n / d` and preserves callee-saved `RBX`. -/
theorem x64_exec_u64_magic_div_addshift_sound {d mLow sh n : Nat} {st : X64State}
    (hc : UMagicCert d (TWO64 + mLow) (W64 + sh) U64_MAX)
    (hm : mLow < TWO64) (hsh : 1 ≤ sh) (hn : isU64 n) (hrax : st.rax = (n : Int)) :
    (execProg (emitU64MagicDiv mLow sh true) st).rax = ((n / d : Nat) : Int) ∧
    (execProg (emitU64MagicDiv mLow sh true) st).rbx = st.rbx := by
  have hno := x64_u64_addshift_no_overflow hn hm
  have hsub_toNat : ((n : Int) - (mulhiU64 n mLow : Int)).toNat = n - mulhiU64 n mLow := by
    have := hno.1; omega
  simp only [emitU64MagicDiv, ↓reduceIte, execProg, List.foldl, execOp,
             X64State.get, X64State.set, hrax, Int.toNat_natCast, and_true]
  rw [hsub_toNat]
  have hnat_add : ((shrU64 (n - mulhiU64 n mLow) 1 : Nat) : Int) + (mulhiU64 n mLow : Int) =
      (((n - mulhiU64 n mLow) / 2 + mulhiU64 n mLow : Nat) : Int) := by
    unfold shrU64; simp [Nat.pow_one]
  rw [hnat_add, Int.toNat_natCast]
  exact congrArg Int.ofNat (x64_u64_addshift_quot_exact hc hm hsh hn)

/-- End-to-end x86-64 machine soundness: standard unsigned `emitU64MagicMod` computes `n % d`
    and preserves `RBX`. -/
theorem x64_exec_u64_magic_mod_std_sound {d m sh n : Nat} {st : X64State}
    (hc : UMagicCert d m (W64 + sh) U64_MAX) (hn : isU64 n) (hrax : st.rax = (n : Int)) :
    (execProg (emitU64MagicMod d m sh false) st).rax = ((n % d : Nat) : Int) ∧
    (execProg (emitU64MagicMod d m sh false) st).rbx = st.rbx := by
  simp only [emitU64MagicMod, Bool.false_eq_true, ↓reduceIte, execProg, List.foldl, execOp,
             X64State.get, X64State.set, hrax, Int.toNat_natCast, and_true]
  have hq := x64_u64_mulhi_shr_quot_exact hc hn
  rw [hq]
  have hdiv : d * (n / d) + n % d = n := Nat.div_add_mod n d
  have hcomm : (n / d) * d = d * (n / d) := Nat.mul_comm (n / d) d
  omega

/-- End-to-end x86-64 machine soundness: overflowing 65-bit `emitU64MagicMod` computes `n % d`
    and preserves `RBX`. -/
theorem x64_exec_u64_magic_mod_addshift_sound {d mLow sh n : Nat} {st : X64State}
    (hc : UMagicCert d (TWO64 + mLow) (W64 + sh) U64_MAX)
    (hm : mLow < TWO64) (hsh : 1 ≤ sh) (hn : isU64 n) (hrax : st.rax = (n : Int)) :
    (execProg (emitU64MagicMod d mLow sh true) st).rax = ((n % d : Nat) : Int) ∧
    (execProg (emitU64MagicMod d mLow sh true) st).rbx = st.rbx := by
  have hno := x64_u64_addshift_no_overflow hn hm
  have hsub_toNat : ((n : Int) - (mulhiU64 n mLow : Int)).toNat = n - mulhiU64 n mLow := by
    have := hno.1; omega
  simp only [emitU64MagicMod, ↓reduceIte, execProg, List.foldl, execOp,
             X64State.get, X64State.set, hrax, Int.toNat_natCast, and_true]
  rw [hsub_toNat]
  have hnat_add : ((shrU64 (n - mulhiU64 n mLow) 1 : Nat) : Int) + (mulhiU64 n mLow : Int) =
      (((n - mulhiU64 n mLow) / 2 + mulhiU64 n mLow : Nat) : Int) := by
    unfold shrU64; simp [Nat.pow_one]
  rw [hnat_add, Int.toNat_natCast]
  have hq : shrU64 ((n - mulhiU64 n mLow) / 2 + mulhiU64 n mLow) (sh - 1) = n / d :=
    x64_u64_addshift_quot_exact hc hm hsh hn
  rw [hq]
  have hdiv : d * (n / d) + n % d = n := Nat.div_add_mod n d
  have hcomm : (n / d) * d = d * (n / d) := Nat.mul_comm (n / d) d
  omega

/-- End-to-end x86-64 machine soundness: branchless signed Euclidean division
    `emitS64EuclidDiv` computes `x / d` and preserves `RBX`. -/
theorem x64_exec_s64_euclid_div_sound {d m sh : Nat} {x : Int} {st : X64State}
    (hc : UMagicCert d m (W64 + sh) (TWO63 - 1)) (hx : isI64 x) (hrax : st.rax = x) :
    (execProg (emitS64EuclidDiv m sh) st).rax = x / (d : Int) ∧
    (execProg (emitS64EuclidDiv m sh) st).rbx = st.rbx := by
  simp only [emitS64EuclidDiv, execProg, List.foldl, execOp, X64State.get, X64State.set,
             hrax, Int.toNat_natCast, and_true]
  have heq := x64_s64_euclid_quot_exact hc hx
  unfold x64SignedEuclidQuot signReflect at heq
  exact heq

/-- End-to-end x86-64 machine soundness: branchless signed Euclidean remainder
    `emitS64EuclidMod` computes `x % d` and preserves `RBX`. -/
theorem x64_exec_s64_euclid_mod_sound {d m sh : Nat} {x : Int} {st : X64State}
    (hc : UMagicCert d m (W64 + sh) (TWO63 - 1)) (hx : isI64 x) (hrax : st.rax = x) :
    (execProg (emitS64EuclidMod d m sh) st).rax = x % (d : Int) ∧
    (execProg (emitS64EuclidMod d m sh) st).rbx = st.rbx := by
  simp only [emitS64EuclidMod, execProg, List.foldl, execOp, X64State.get, X64State.set,
             hrax, Int.toNat_natCast, and_true]
  have heq := x64_s64_euclid_quot_exact hc hx
  unfold x64SignedEuclidQuot signReflect at heq
  rw [heq, int_sub_ediv_mul_eq_emod]

/-- End-to-end x86-64 machine soundness: signed truncating `emitS64TruncDiv`
    computes `Int.tdiv x d` and preserves `RBX`. -/
theorem x64_exec_s64_trunc_div_sound {d m_s : Int} {sh : Nat} {adj x : Int} {st : X64State}
    (hc : SMagicTruncCert d m_s sh adj) (hx : isI64 x) (hrax : st.rax = x) :
    (execProg (emitS64TruncDiv m_s sh adj) st).rax = Int.tdiv x d ∧
    (execProg (emitS64TruncDiv m_s sh adj) st).rbx = st.rbx := by
  have hmain := (x64_s64_trunc_divmod_exact hc hx).1
  unfold x64SignedTruncQuot at hmain
  dsimp only at hmain
  rcases hc.adj_valid with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
  · simp [emitS64TruncDiv, execProg, execOp, X64State.get, X64State.set, hrax]
    simp only [Int.zero_mul, Int.add_zero] at hmain
    exact hmain
  · simp [emitS64TruncDiv, execProg, execOp, X64State.get, X64State.set, hrax]
    simp only [Int.one_mul] at hmain
    exact hmain
  · simp [emitS64TruncDiv, execProg, execOp, X64State.get, X64State.set, hrax]
    simp only [Int.zero_mul, Int.add_zero] at hmain
    exact hmain
  · simp [emitS64TruncDiv, execProg, execOp, X64State.get, X64State.set, hrax]
    have hsub : mulhiI64 x m_s - x = mulhiI64 x m_s + -1 * x := by omega
    rw [hsub]
    exact hmain

/-- End-to-end x86-64 machine soundness: signed truncating `emitS64TruncMod`
    computes `Int.tmod x d` and preserves `RBX`. -/
theorem x64_exec_s64_trunc_mod_sound {d m_s : Int} {sh : Nat} {adj x : Int} {st : X64State}
    (hc : SMagicTruncCert d m_s sh adj) (hx : isI64 x) (hrax : st.rax = x) :
    (execProg (emitS64TruncMod d m_s sh adj) st).rax = Int.tmod x d ∧
    (execProg (emitS64TruncMod d m_s sh adj) st).rbx = st.rbx := by
  have hmain := (x64_s64_trunc_divmod_exact hc hx).2.1
  unfold x64SignedTruncQuot at hmain
  dsimp only at hmain
  rcases hc.adj_valid with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
  · simp [emitS64TruncMod, execProg, execOp, X64State.get, X64State.set, hrax]
    simp only [Int.zero_mul, Int.add_zero] at hmain
    exact hmain
  · simp [emitS64TruncMod, execProg, execOp, X64State.get, X64State.set, hrax]
    simp only [Int.one_mul] at hmain
    exact hmain
  · simp [emitS64TruncMod, execProg, execOp, X64State.get, X64State.set, hrax]
    simp only [Int.zero_mul, Int.add_zero] at hmain
    exact hmain
  · simp [emitS64TruncMod, execProg, execOp, X64State.get, X64State.set, hrax]
    have hsub : mulhiI64 x m_s - x = mulhiI64 x m_s + -1 * x := by omega
    rw [hsub]
    exact hmain

/-- DOIT / `@cryptosafe` constant-time guarantee: NONE of the emitted x86-64 magic
    division/modulo instruction sequences ever contain a variable-latency `idiv`. -/
theorem x64_magic_emit_idiv_free (d m : Nat) (m_s d_s adj : Int) (sh : Nat) (addInd : Bool) :
    (emitU64MagicDiv m sh addInd).all (fun op => !op.isIdiv) = true ∧
    (emitU64MagicMod d m sh addInd).all (fun op => !op.isIdiv) = true ∧
    (emitS64EuclidDiv m sh).all (fun op => !op.isIdiv) = true ∧
    (emitS64EuclidMod d m sh).all (fun op => !op.isIdiv) = true ∧
    (emitS64TruncDiv m_s sh adj).all (fun op => !op.isIdiv) = true ∧
    (emitS64TruncMod d_s m_s sh adj).all (fun op => !op.isIdiv) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases addInd <;> simp [emitU64MagicDiv, X64Op.isIdiv]
  · cases addInd <;> simp [emitU64MagicMod, X64Op.isIdiv]
  · simp [emitS64EuclidDiv, X64Op.isIdiv]
  · simp [emitS64EuclidMod, X64Op.isIdiv]
  · unfold emitS64TruncDiv
    by_cases h1 : adj = 1
    · simp [h1, X64Op.isIdiv]
    · by_cases h2 : adj = -1
      · simp [h2, X64Op.isIdiv]
      · simp [h1, h2, X64Op.isIdiv]
  · unfold emitS64TruncMod
    by_cases h1 : adj = 1
    · simp [h1, X64Op.isIdiv]
    · by_cases h2 : adj = -1
      · simp [h2, X64Op.isIdiv]
      · simp [h1, h2, X64Op.isIdiv]

-- ============================================================================
-- Section 6: Certified Concrete Constant-Divisor Witnesses & Negative Controls
-- ============================================================================

/-- Certified witness: unsigned 64-bit division by `d = 3` (`m = 0xAAAAAAAAAAAAAAAB`, `sh = 1`). -/
def U64_M3 : Nat := 12297829382473034411

theorem cert_u64_div3 : UMagicCert 3 U64_M3 (W64 + 1) U64_MAX := by
  refine ⟨by decide, by decide, by decide⟩

theorem x64_u64_div3_exact {n : Nat} (hn : isU64 n) :
    shrU64 (mulhiU64 n U64_M3) 1 = n / 3 ∧
    n - shrU64 (mulhiU64 n U64_M3) 1 * 3 = n % 3 :=
  ⟨x64_u64_mulhi_shr_quot_exact cert_u64_div3 hn,
   (x64_u64_mulhi_shr_rem_exact cert_u64_div3 hn).2.1⟩

/-- Certified witness: unsigned 64-bit overflowing 65-bit add-shift division by `d = 7`
    (`mLow = 0x2492492492492493 = 2635249153387078803`, `sh = 3`, `addInd = true`). -/
def U64_M7_LOW : Nat := 2635249153387078803

theorem cert_u64_div7 : UMagicCert 7 (TWO64 + U64_M7_LOW) (W64 + 3) U64_MAX := by
  refine ⟨by decide, by decide, by decide⟩

theorem x64_u64_div7_exact {n : Nat} (hn : isU64 n) :
    x64AddShiftQuot n U64_M7_LOW 3 = n / 7 ∧
    n - x64AddShiftQuot n U64_M7_LOW 3 * 7 = n % 7 :=
  ⟨x64_u64_addshift_quot_exact cert_u64_div7 (by decide) (by decide) hn,
   (x64_u64_addshift_rem_exact cert_u64_div7 (by decide) (by decide) hn).2.1⟩

/-- Certified witness: unsigned 64-bit division by `d = 10` (`m = 0xCCCCCCCCCCCCCCCD`, `sh = 3`). -/
def U64_M10 : Nat := 14757395258967641293

theorem cert_u64_div10 : UMagicCert 10 U64_M10 (W64 + 3) U64_MAX := by
  refine ⟨by decide, by decide, by decide⟩

theorem x64_u64_div10_exact {n : Nat} (hn : isU64 n) :
    shrU64 (mulhiU64 n U64_M10) 3 = n / 10 ∧
    n - shrU64 (mulhiU64 n U64_M10) 3 * 10 = n % 10 :=
  ⟨x64_u64_mulhi_shr_quot_exact cert_u64_div10 hn,
   (x64_u64_mulhi_shr_rem_exact cert_u64_div10 hn).2.1⟩

/-- Certified witness: signed 64-bit Euclidean division by `d = 7` via `signReflect`
    (no 65-bit overflow needed because `signReflect x ≤ 2^63 - 1`!). -/
def S64_EUCLID_M7 : Nat := 10540996613548315210

theorem cert_s64_euclid_div7 : UMagicCert 7 S64_EUCLID_M7 (W64 + 2) (TWO63 - 1) := by
  refine ⟨by decide, by decide, by decide⟩

theorem x64_s64_euclid_div7_exact {x : Int} (hx : isI64 x) :
    x64SignedEuclidQuot x S64_EUCLID_M7 2 = x / 7 ∧
    x - x64SignedEuclidQuot x S64_EUCLID_M7 2 * 7 = x % 7 :=
  ⟨x64_s64_euclid_quot_exact cert_s64_euclid_div7 hx,
   (x64_s64_euclid_rem_exact cert_s64_euclid_div7 (by decide) hx).1⟩

/-- Certified witness: signed 64-bit truncating division by `d = 3`
    (`m_s = 0x5555555555555556 = 6148914691236517206`, `sh = 0`, `adj = 0`). -/
def S64_M3 : Int := 6148914691236517206

theorem cert_s64_trunc_div3 : SMagicTruncCert 3 S64_M3 0 0 := by
  refine ⟨by decide, by unfold isI64 I64_MIN I64_MAX I64_HALF TWO63 S64_M3; decide,
          Or.inl ⟨by decide, Or.inl ⟨rfl, by decide⟩⟩,
          by decide, fun _ => by decide, fun h => by omega⟩

theorem x64_s64_trunc_div3_exact {x : Int} (hx : isI64 x) :
    x64SignedTruncQuot x S64_M3 0 0 = Int.tdiv x 3 ∧
    x - x64SignedTruncQuot x S64_M3 0 0 * 3 = Int.tmod x 3 :=
  let h := x64_s64_trunc_divmod_exact cert_s64_trunc_div3 hx
  ⟨h.1, h.2.1⟩

/-- Certified witness: signed 64-bit truncating division by `d = 7` with `adj = 1`
    (`m_s = -7905747460161236406`, `sh = 2`, `adj = 1`, `mEff = 10540996613548315210`). -/
def S64_M7 : Int := -7905747460161236406

theorem cert_s64_trunc_div7 : SMagicTruncCert 7 S64_M7 2 1 := by
  refine ⟨by decide, by unfold isI64 I64_MIN I64_MAX I64_HALF TWO63 S64_M7; decide,
          Or.inl ⟨by decide, Or.inr ⟨rfl, by decide⟩⟩,
          by decide, fun _ => by decide, fun h => by omega⟩

theorem x64_s64_trunc_div7_exact {x : Int} (hx : isI64 x) :
    x64SignedTruncQuot x S64_M7 2 1 = Int.tdiv x 7 ∧
    x - x64SignedTruncQuot x S64_M7 2 1 * 7 = Int.tmod x 7 :=
  let h := x64_s64_trunc_divmod_exact cert_s64_trunc_div7 hx
  ⟨h.1, h.2.1⟩

/-- Certified witness: signed 64-bit truncating division by NEGATIVE divisor `d = -7`
    with `adj = -1` (`m_s = 7905747460161236406`, `sh = 2`, `adj = -1`). -/
def S64_MNEG7 : Int := 7905747460161236406

theorem cert_s64_trunc_div_neg7 : SMagicTruncCert (-7) S64_MNEG7 2 (-1) := by
  refine ⟨by decide, by unfold isI64 I64_MIN I64_MAX I64_HALF TWO63 S64_MNEG7; decide,
          Or.inr ⟨by decide, Or.inr ⟨rfl, by decide⟩⟩,
          by decide, fun h => by omega, fun _ => by decide⟩

theorem x64_s64_trunc_div_neg7_exact {x : Int} (hx : isI64 x) :
    x64SignedTruncQuot x S64_MNEG7 2 (-1) = Int.tdiv x (-7) ∧
    x - x64SignedTruncQuot x S64_MNEG7 2 (-1) * (-7) = Int.tmod x (-7) :=
  let h := x64_s64_trunc_divmod_exact cert_s64_trunc_div_neg7 hx
  ⟨h.1, h.2.1⟩

-- ----------------------------------------------------------------------------
-- Negative-Control Counterexample Theorems (Necessity of Every Precondition)
-- ----------------------------------------------------------------------------

/-- Negative Control 1: Under-approximating the magic multiplier (`m * d < 2^s`)
    breaks exactness immediately at the exact multiple `n = d`. -/
theorem neg_ctrl_underapprox_magic_fails :
    shrU64 (mulhiU64 3 (U64_M3 - 1)) 1 ≠ 3 / 3 := by
  decide

/-- Negative Control 2: Violating the Granlund-Montgomery error bound
    `(m * d - 2^s) * nMax < 2^s` over-estimates the quotient by `+1` at the
    critical point `n = U64_MAX - 1` (where `n % 3 = 2`). -/
theorem neg_ctrl_error_bound_violated_fails :
    let mBad := U64_M3 + 1
    shrU64 (mulhiU64 (U64_MAX - 1) mBad) 1 ≠ (U64_MAX - 1) / 3 := by
  decide

/-- Negative Control 3: Omitting the 65-bit add-shift fixup for `d = 7`
    (using plain `mulhiU64 n U64_M7_LOW >> 3`) produces the wrong quotient. -/
theorem neg_ctrl_missing_addshift_fails_d7 :
    shrU64 (mulhiU64 7 U64_M7_LOW) 3 ≠ 7 / 7 := by
  decide

/-- Negative Control 4: Omitting the sign-bit correction (`+ signBit h2`) in signed
    truncating division fails for negative dividends (gives `-1` instead of `0` for `-1 / 3`). -/
theorem neg_ctrl_missing_sign_fix_fails_trunc :
    sarI64 (mulhiI64 (-1) S64_M3) 0 ≠ Int.tdiv (-1) 3 := by
  decide

/-- Negative Control 5: Omitting `adj = 1` when `m_s < 0` for `d = 7` fails on `x = 7`. -/
theorem neg_ctrl_missing_adj_fails_signed :
    x64SignedTruncQuot 7 S64_M7 2 0 ≠ Int.tdiv 7 7 := by
  decide

/-- Negative Control 6: For negative divisor `d = -3`, a multiplier with non-strict
    error bound `(mEff * d - 2^s) * 2^63 = 2^s` (`m_s = -S64_M3`, `sh = 0`) FAILS at
    `x = I64_MIN` — proving the strict `<` bound in `SMagicTruncCert.error_neg` is sharp! -/
theorem neg_ctrl_neg_divisor_non_strict_fails_at_i64_min :
    x64SignedTruncQuot I64_MIN (-S64_M3) 0 0 ≠ Int.tdiv I64_MIN (-3) := by
  decide

/-- Negative Control 7: `d = 0` cannot satisfy `UMagicCert` for any `(m, s, nMax)`. -/
theorem neg_ctrl_zero_divisor_rejected (m s nMax : Nat) :
    ¬ UMagicCert 0 m s nMax := by
  intro hc
  have := hc.d_pos
  omega

/-- Negative Control 8: Hardware `idiv` fails the DOIT `idiv`-freedom predicate. -/
theorem neg_ctrl_idiv_fails_doit :
    ([X64Op.idiv .r10]).all (fun op => !op.isIdiv) = false := by
  decide

-- ============================================================================
-- Section 7: Zero-Trust `#guard_msgs in #print axioms` Verification
-- ============================================================================

/-- info: 'ZedVerify.X64ConstDivMagicSound.granlund_montgomery_unsigned_quot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms granlund_montgomery_unsigned_quot

/-- info: 'ZedVerify.X64ConstDivMagicSound.granlund_montgomery_unsigned_rem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms granlund_montgomery_unsigned_rem

/-- info: 'ZedVerify.X64ConstDivMagicSound.granlund_montgomery_critical_quot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms granlund_montgomery_critical_quot

/-- info: 'ZedVerify.X64ConstDivMagicSound.x64_u64_mulhi_shr_quot_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms x64_u64_mulhi_shr_quot_exact

/-- info: 'ZedVerify.X64ConstDivMagicSound.x64_u64_addshift_quot_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x64_u64_addshift_quot_exact

/-- info: 'ZedVerify.X64ConstDivMagicSound.granlund_montgomery_u64_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms granlund_montgomery_u64_exists

/-- info: 'ZedVerify.X64ConstDivMagicSound.x64_s64_euclid_quot_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x64_s64_euclid_quot_exact

/-- info: 'ZedVerify.X64ConstDivMagicSound.x64_s64_euclid_rem_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x64_s64_euclid_rem_exact

/-- info: 'ZedVerify.X64ConstDivMagicSound.x64_s64_trunc_h1_no_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms x64_s64_trunc_h1_no_overflow

/-- info: 'ZedVerify.X64ConstDivMagicSound.x64_s64_trunc_divmod_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x64_s64_trunc_divmod_exact

/-- info: 'ZedVerify.X64ConstDivMagicSound.x64_exec_u64_magic_div_std_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms x64_exec_u64_magic_div_std_sound

/-- info: 'ZedVerify.X64ConstDivMagicSound.x64_exec_u64_magic_div_addshift_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms x64_exec_u64_magic_div_addshift_sound

/-- info: 'ZedVerify.X64ConstDivMagicSound.x64_exec_u64_magic_mod_std_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms x64_exec_u64_magic_mod_std_sound

/-- info: 'ZedVerify.X64ConstDivMagicSound.x64_exec_u64_magic_mod_addshift_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms x64_exec_u64_magic_mod_addshift_sound

/-- info: 'ZedVerify.X64ConstDivMagicSound.x64_exec_s64_euclid_div_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms x64_exec_s64_euclid_div_sound

/-- info: 'ZedVerify.X64ConstDivMagicSound.x64_exec_s64_euclid_mod_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms x64_exec_s64_euclid_mod_sound

/-- info: 'ZedVerify.X64ConstDivMagicSound.x64_exec_s64_trunc_div_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms x64_exec_s64_trunc_div_sound

/-- info: 'ZedVerify.X64ConstDivMagicSound.x64_exec_s64_trunc_mod_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms x64_exec_s64_trunc_mod_sound

/-- info: 'ZedVerify.X64ConstDivMagicSound.x64_magic_emit_idiv_free' depends on axioms: [propext] -/
#guard_msgs in
#print axioms x64_magic_emit_idiv_free

/-- info: 'ZedVerify.X64ConstDivMagicSound.neg_ctrl_neg_divisor_non_strict_fails_at_i64_min' does not depend on any axioms -/
#guard_msgs in
#print axioms neg_ctrl_neg_divisor_non_strict_fails_at_i64_min

end ZedVerify.X64ConstDivMagicSound
