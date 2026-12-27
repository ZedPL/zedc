/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Codex L2 Multi-Word Payne-Hanek `2/pi` Trigonometric Range Reduction Soundness
  (`zed/lib/ml/llama/num.zed`, `zed/lib/ml/llama/num_consts.zed`,
   `zed/selfhost/num/elem_cr/payne_hanek.zed`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CodexL2PayneHanekRangeReduceSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    1. **Exact Rational Arithmetic (`QFrac`) & Alternating Horner Trig Kernels**:
       - Constructive, axiom-free exact rational arithmetic with decidable equivalence and
         ordering (`eqv`, `le`, `lt`), exact negation, addition, subtraction, multiplication,
         and absolute value (`abs_le_iff`).
       - Exact formalization of `trig_poly_alt`, `sinKernel`, and former helper cosKernel (refactored/removed from `zed/lib/ml/llama/num.zed`):
           - `sinKernel (-r) = -sinKernel r` (oddness proved by algebraic invariance of `r^2`),
           - `cosKernel (-r) = cosKernel r` (evenness proved by algebraic invariance of `r^2`),
           - `sinKernel 0 = 0` and `cosKernel 0 = 1`.
    2. **Multi-Word Fixed-Point Limb Arithmetic (Arbitrary Base `2^w` & 24-bit `TRIG_PH`)**:
       - Big-endian fractional limb valuation `evalFracLimbs`, strict upper bound `< B^k`,
         and zero characterization.
       - Leading-limb half-word threshold equivalence: for `base = 2 * half`,
         `limbs[0] >= half ↔ 2 * evalFracLimbs base limbs >= base ^ limbs.length`
         (exact test for `f >= 1/2`).
       - Borrow-chain two's complement `complementLimbsAux` (mirroring `trig_reduce_ph`):
         canonical limb bounds `< base`, exact conservation
         `evalFracLimbs base ds + evalFracLimbs base gs = borrow * base ^ ds.length`,
         `borrow = 1` whenever `evalFracLimbs base ds > 0`, and exact half-unit bound
         `2 * evalFracLimbs base gs <= base ^ ds.length` whenever `limbs[0] >= half`.
       - Carry-propagating multi-word multiply-accumulate `mulAccumLimbs`:
         canonical limb bounds `< base` and exact weighted-sum conservation.
       - Signed Euclidean floor shift decomposition `phShiftDecomp` for arbitrary signed
         exponent `p : Int` and `wb > 0`: proves `p = wb * qs + rs` and `0 <= rs < wb`.
       - Bit-window shift extraction: proves no intra-limb overflow when combining
         `((a * 2^rs) % 2^wb) + (b / 2^(wb - rs)) < 2^wb` for canonical `a, b < 2^wb`.
    3. **Centered Payne-Hanek Reduction & Exact Residual Bound `|r| <= pi/4`**:
       - Exact centered decomposition `(k, q, u)` from `(N, fLimbs)`:
         - `0 <= q < 4` and `q = k % 4` (matching `bitAnd(q0 + 1, 3)` / `bitAnd(q0, 3)`),
         - Exact integer-grid centered bound `|2 * u| <= base ^ k`,
         - Exact reconstruction `k * (pi / 2) + r = (N + F / B^k) * (pi / 2)` for every
           positive `pi > 0`,
         - Exact residual bound `|r| <= pi / 4` (both `-pi/4 <= r` and `r <= pi/4`) across
           uncomplemented (`f < 1/2`), exact midpoint (`f = 1/2`), and complemented (`f > 1/2`)
           branches.
    4. **Quadrant Periodicity Mod 4 & Odd/Even Sign Symmetry (`sin(-x) = -sin(x)`, `cos(-x) = cos(x)`)**:
       - Exact quadrant evaluator `trigEvalQuad` proved equivalent to the bitwise formula
         `v = if (q &&& 1) == 0 then sinK r else cosK r; if q >= 2 then -v else v` on `0..3`.
       - Quadrant periodicity mod 4: `trigEvalQuad (q + 4 * m) r = trigEvalQuad q r` for all
         `m : Int`, and full `2*pi` shift invariance of Payne-Hanek reduction.
       - Half-turn negation (`q + 2`), co-function shift (`cos(q, r) = sin(q + 1, r)`), and
         signed reflection identities:
           - `trigEvalQuad (-q) (-r) = -trigEvalQuad q r`
           - `trigEvalQuad (-q + 1) (-r) = trigEvalQuad (q + 1) r`
       - Full signed `sinPH` and `cosPH` symmetry theorems:
           - `sinPH (-x) = -sinPH x` for ALL `x` (positive, zero, negative),
           - `cosPH (-x) = cosPH x` for ALL `x` (positive, zero, negative),
           - Agreement with direct signed reduction `(-k, -r)`.
    5. **Master End-to-End Composition & Executable Witness / Negative-Control Theorems**:
       - Master theorem `codex_l2_payne_hanek_range_reduce_sound` uniting all invariants.
       - Concrete kernel-checked `decide` witnesses (pure kernel reduction) on verbatim
         `TWO_OVER_PI_24` words from `zed/lib/ml/llama/num_consts.zed`.
       - Six constructive negative-control counterexamples proving what fails when each
         Payne-Hanek guard is omitted.
-/

namespace ZedVerify.CodexL2PayneHanekRangeReduceSound

/-! ============================================================================
    Part 1: Constructive Axiom-Free Exact Rational Arithmetic (`QFrac`)
    ============================================================================ -/

/-- Exact rational number `num / den` with strictly positive denominator `den > 0`. -/
structure QFrac where
  num : Int
  den : Nat
  denPos : 0 < den
  deriving DecidableEq, Repr

namespace QFrac

def ofInt (n : Int) : QFrac := ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : QFrac := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def zero : QFrac := ofInt 0
def one : QFrac := ofInt 1

def neg (a : QFrac) : QFrac := ⟨-a.num, a.den, a.denPos⟩

def abs (a : QFrac) : QFrac := ⟨(a.num.natAbs : Int), a.den, a.denPos⟩

def add (a b : QFrac) : QFrac :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.denPos b.denPos⟩

def sub (a b : QFrac) : QFrac := add a (neg b)

def mul (a b : QFrac) : QFrac :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

def half (a : QFrac) : QFrac :=
  ⟨a.num, a.den * 2, Nat.mul_pos a.denPos (by decide)⟩

def quarter (a : QFrac) : QFrac :=
  ⟨a.num, a.den * 4, Nat.mul_pos a.denPos (by decide)⟩

def eqv (a b : QFrac) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def le (a b : QFrac) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def lt (a b : QFrac) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

instance (a b : QFrac) : Decidable (eqv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

instance (a b : QFrac) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance (a b : QFrac) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

theorem eqv_refl (a : QFrac) : eqv a a := rfl

theorem eqv_symm {a b : QFrac} (h : eqv a b) : eqv b a := h.symm

theorem neg_neg (a : QFrac) : neg (neg a) = a := by
  cases a with
  | mk n d hp => simp [neg]

theorem neg_zero : neg zero = zero := rfl

theorem mul_neg_left (a b : QFrac) : mul (neg a) b = neg (mul a b) := by
  cases a; cases b; simp [mul, neg, Int.neg_mul]

theorem mul_neg_right (a b : QFrac) : mul a (neg b) = neg (mul a b) := by
  cases a; cases b; simp [mul, neg, Int.mul_neg]

theorem mul_neg_neg (a b : QFrac) : mul (neg a) (neg b) = mul a b := by
  cases a; cases b; simp [mul, neg, Int.neg_mul_neg]

theorem abs_neg (a : QFrac) : abs (neg a) = abs a := by
  cases a with
  | mk n d hp => simp [abs, neg, Int.natAbs_neg]

theorem abs_le_iff (a b : QFrac) : le (abs a) b ↔ le (neg b) a ∧ le a b := by
  cases a with
  | mk an ad ah =>
    cases b with
    | mk bn bd bh =>
      unfold le abs neg
      simp only
      have hbd : (0 : Int) ≤ (bd : Int) := Int.natCast_nonneg bd
      by_cases han : 0 ≤ an
      · have habs : (an.natAbs : Int) = an := Int.natAbs_of_nonneg han
        rw [habs]
        have h1 : 0 ≤ an * (bd : Int) := Int.mul_nonneg han hbd
        rw [Int.neg_mul]
        constructor
        · intro h
          exact ⟨by omega, h⟩
        · intro ⟨_, h2⟩; exact h2
      · have hneg : an < 0 := by omega
        have habs : (an.natAbs : Int) = -an := by omega
        rw [habs, Int.neg_mul, Int.neg_mul]
        have hpos : 0 ≤ (-an) * (bd : Int) := Int.mul_nonneg (by omega) hbd
        rw [Int.neg_mul] at hpos
        constructor
        · intro h
          exact ⟨by omega, by omega⟩
        · intro ⟨h1, _⟩
          omega

theorem eqv_mul_zero_left (a : QFrac) : eqv (mul zero a) zero := by
  cases a; simp [eqv, mul, zero, ofInt]

end QFrac

/-! ============================================================================
    Part 2: Alternating Horner Trig Kernels (`trig_poly_alt`, `sinKernel`, `cosKernel`)
    ============================================================================ -/

/-- Alternating Horner polynomial evaluation `acc' = c - x2 * acc` matching `trig_poly_alt`
    in `zed/lib/ml/llama/num.zed`. -/
def trigPolyAlt (x2 : QFrac) (cs : List QFrac) : QFrac :=
  cs.foldl (fun acc c => QFrac.sub c (QFrac.mul x2 acc)) QFrac.zero

/-- Reduced sine kernel `r * (1 - r^2 * P(r^2))` matching `trig_eval_quad` (`q &&& 1 == 0`). -/
def sinKernel (cs : List QFrac) (r : QFrac) : QFrac :=
  let x2 := QFrac.mul r r
  QFrac.mul r (QFrac.sub QFrac.one (QFrac.mul x2 (trigPolyAlt x2 cs)))

/-- Reduced cosine kernel `1 - r^2 * Q(r^2)` matching `trig_eval_quad` (`q &&& 1 == 1`). -/
def cosKernel (cs : List QFrac) (r : QFrac) : QFrac :=
  let x2 := QFrac.mul r r
  QFrac.sub QFrac.one (QFrac.mul x2 (trigPolyAlt x2 cs))

/-- The alternating Horner sine kernel is strictly odd: `sinKernel cs (-r) = -sinKernel cs r`. -/
theorem sinKernel_odd (cs : List QFrac) (r : QFrac) :
    sinKernel cs (QFrac.neg r) = QFrac.neg (sinKernel cs r) := by
  unfold sinKernel
  rw [QFrac.mul_neg_neg, QFrac.mul_neg_left]

/-- The alternating Horner cosine kernel is strictly even: `cosKernel cs (-r) = cosKernel cs r`. -/
theorem cosKernel_even (cs : List QFrac) (r : QFrac) :
    cosKernel cs (QFrac.neg r) = cosKernel cs r := by
  unfold cosKernel
  rw [QFrac.mul_neg_neg]

/-- `sinKernel cs 0` is equivalent to `0`. -/
theorem sinKernel_zero (cs : List QFrac) :
    QFrac.eqv (sinKernel cs QFrac.zero) QFrac.zero := by
  unfold sinKernel
  exact QFrac.eqv_mul_zero_left _

/-- `cosKernel cs 0` is equivalent to `1`. -/
theorem cosKernel_zero (cs : List QFrac) :
    QFrac.eqv (cosKernel cs QFrac.zero) QFrac.one := by
  unfold cosKernel
  have hz : QFrac.mul QFrac.zero QFrac.zero = QFrac.zero := rfl
  rw [hz]
  unfold QFrac.eqv QFrac.sub QFrac.add QFrac.neg QFrac.mul QFrac.zero QFrac.one QFrac.ofInt
  simp

/-! ============================================================================
    Part 3: Multi-Word Fixed-Point Limb Representation & Borrow/Carry Algebra
    ============================================================================ -/

/-- Exact `TRIG_PH` 24-bit parameters from `zed/lib/ml/llama/num_consts.zed`. -/
def phWordBits : Nat := 24
def phBase : Nat := 0x1000000
def phWordMask : Nat := 0xFFFFFF
def phHalfWord : Nat := 0x800000
def phQuadMask : Nat := 3
def phLimbCount : Nat := 10
def phFracCount : Nat := 8

/-- Verbatim leading 16 words of `TWO_OVER_PI_24` from `zed/lib/ml/llama/num_consts.zed`. -/
def twoOverPi24Prefix : List Nat :=
  [ 0xA2F983, 0x6E4E44, 0x1529FC, 0x2757D1,
    0xF534DD, 0xC0DB62, 0x95993C, 0x439041,
    0xFE5163, 0xABDEBB, 0xC561B7, 0x246E3A,
    0x424DD2, 0xE00649, 0x2EEA09, 0xD1921C ]

/-- Predicate asserting every limb in `limbs` is canonical (`< base`). -/
def LimbsWellFormed (base : Nat) (limbs : List Nat) : Prop :=
  ∀ d ∈ limbs, d < base

/-- Big-endian integer numerator of fractional limbs `d_0 * B^(k-1) + ... + d_{k-1}`.
    Represents the exact fraction `evalFracLimbs base limbs / base ^ limbs.length`. -/
def evalFracLimbs (base : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d * base ^ ds.length + evalFracLimbs base ds

/-- Every well-formed limb sequence evaluates strictly below `base ^ limbs.length`. -/
theorem evalFracLimbs_lt_pow (base : Nat) :
    ∀ limbs : List Nat, LimbsWellFormed base limbs →
      evalFracLimbs base limbs < base ^ limbs.length
  | [], _ => by simp [evalFracLimbs]
  | d :: ds, hwf => by
    have hd : d < base := hwf d (by simp)
    have hds : LimbsWellFormed base ds := fun x hx => hwf x (by simp [hx])
    have ih : evalFracLimbs base ds < base ^ ds.length := evalFracLimbs_lt_pow base ds hds
    simp only [evalFracLimbs, List.length_cons, Nat.pow_succ]
    have hstep : (d + 1) * base ^ ds.length ≤ base * base ^ ds.length :=
      Nat.mul_le_mul_right (base ^ ds.length) hd
    have hexp : d * base ^ ds.length + base ^ ds.length = (d + 1) * base ^ ds.length := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_comm (base ^ ds.length) base]
    omega

/-- Well-formed limb valuation is zero iff every limb is zero. -/
theorem evalFracLimbs_eq_zero_iff (base : Nat) (hb : 0 < base) :
    ∀ limbs : List Nat, evalFracLimbs base limbs = 0 ↔ ∀ d ∈ limbs, d = 0
  | [] => by simp [evalFracLimbs]
  | d :: ds => by
    simp only [evalFracLimbs, List.mem_cons]
    have hpow : 0 < base ^ ds.length := Nat.pow_pos hb
    constructor
    · intro h x hx
      have h1 : d * base ^ ds.length = 0 := by omega
      have h2 : evalFracLimbs base ds = 0 := by omega
      have hd0 : d = 0 := by
        rcases Nat.mul_eq_zero.mp h1 with rfl | hp
        · rfl
        · omega
      rcases hx with rfl | hmem
      · exact hd0
      · exact (evalFracLimbs_eq_zero_iff base hb ds).mp h2 x hmem
    · intro hall
      have hd0 : d = 0 := hall d (Or.inl rfl)
      have hds0 : evalFracLimbs base ds = 0 :=
        (evalFracLimbs_eq_zero_iff base hb ds).mpr (fun x hx => hall x (Or.inr hx))
      rw [hd0, hds0]
      simp

/-- **Leading-Limb Half-Word Threshold Theorem**:
    For any even base `base = 2 * half` (`half > 0`) and non-empty canonical limbs `d :: ds`,
    testing the top limb `d >= half` is **exact**: it holds if and only if the full multi-word
    fraction satisfies `2 * evalFracLimbs base (d :: ds) >= base ^ (d :: ds).length`
    (i.e. `f >= 1/2`). -/
theorem evalFracLimbs_ge_half_iff (half : Nat) (_hh : 0 < half) (d : Nat) (ds : List Nat)
    (hwf : LimbsWellFormed (2 * half) (d :: ds)) :
    d ≥ half ↔ 2 * evalFracLimbs (2 * half) (d :: ds) ≥ (2 * half) ^ (d :: ds).length := by
  have hds : LimbsWellFormed (2 * half) ds := fun x hx => hwf x (by simp [hx])
  have hlt : evalFracLimbs (2 * half) ds < (2 * half) ^ ds.length :=
    evalFracLimbs_lt_pow (2 * half) ds hds
  have hpow : (2 * half) ^ (d :: ds).length = 2 * half * (2 * half) ^ ds.length := by
    simp [Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  simp only [evalFracLimbs]
  constructor
  · intro hd
    have h1 : 2 * half * (2 * half) ^ ds.length ≤ 2 * (d * (2 * half) ^ ds.length) := by
      have : 2 * half ≤ 2 * d := by omega
      calc 2 * half * (2 * half) ^ ds.length
          ≤ (2 * d) * (2 * half) ^ ds.length := Nat.mul_le_mul_right _ this
        _ = 2 * (d * (2 * half) ^ ds.length) := by rw [Nat.mul_assoc]
    omega
  · intro hge
    rcases Nat.lt_or_ge d half with hlt_d | hge_d
    · exfalso
      have hd_le : 2 * d + 2 ≤ 2 * half := by omega
      have h1 : 2 * (d * (2 * half) ^ ds.length) + 2 * (2 * half) ^ ds.length ≤
          2 * half * (2 * half) ^ ds.length := by
        have h2 : (2 * d + 2) * (2 * half) ^ ds.length ≤ (2 * half) * (2 * half) ^ ds.length :=
          Nat.mul_le_mul_right _ hd_le
        rw [Nat.add_mul, Nat.mul_assoc] at h2
        exact h2
      omega
    · exact hge_d

/-- Right-to-left borrow-chain two's complement of fractional limbs (`1 - f`), mirroring
    the `neg` branch loop in `trig_reduce_ph` (`zed/lib/ml/llama/num.zed`).
    Returns `(complementedLimbs, borrowOut)`. -/
def complementLimbsAux (base : Nat) : List Nat → List Nat × Nat
  | [] => ([], 0)
  | d :: ds =>
    let (gs, b) := complementLimbsAux base ds
    if d + b == 0 then
      (0 :: gs, 0)
    else
      ((base - d - b) :: gs, 1)

/-- Length preservation of `complementLimbsAux`. -/
theorem complementLimbsAux_length (base : Nat) :
    ∀ ds : List Nat, (complementLimbsAux base ds).1.length = ds.length
  | [] => rfl
  | d :: ds => by
    simp only [complementLimbsAux]
    split <;> simp [complementLimbsAux_length base ds]

/-- Output borrow of `complementLimbsAux` is strictly binary (`0` or `1`). -/
theorem complementLimbsAux_borrow_le_one (base : Nat) :
    ∀ ds : List Nat, (complementLimbsAux base ds).2 ≤ 1
  | [] => by simp [complementLimbsAux]
  | d :: ds => by
    simp only [complementLimbsAux]
    split <;> omega

/-- Output limbs of `complementLimbsAux` are canonical (`< base`) whenever input limbs are. -/
theorem complementLimbsAux_wf (base : Nat) (hb : 0 < base) :
    ∀ ds : List Nat, LimbsWellFormed base ds →
      LimbsWellFormed base (complementLimbsAux base ds).1
  | [], _ => by intro x hx; simp [complementLimbsAux] at hx
  | d :: ds, hwf => by
    have hd : d < base := hwf d (by simp)
    have hds : LimbsWellFormed base ds := fun x hx => hwf x (by simp [hx])
    have ih := complementLimbsAux_wf base hb ds hds
    have hble : (complementLimbsAux base ds).2 ≤ 1 := complementLimbsAux_borrow_le_one base ds
    simp only [complementLimbsAux]
    split
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact hb
      · exact ih x hmem
    · rename_i hne
      have hpos : 0 < d + (complementLimbsAux base ds).2 := by
        cases hsum : d + (complementLimbsAux base ds).2 with
        | zero => exfalso; exact hne (by simp [hsum])
        | succ k => exact Nat.zero_lt_succ k
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · omega
      · exact ih x hmem

/-- **Exact Borrow-Chain Conservation Theorem**:
    `evalFracLimbs base ds + evalFracLimbs base gs = borrowOut * base ^ ds.length`. -/
theorem complementLimbsAux_sum (base : Nat) :
    ∀ ds : List Nat, LimbsWellFormed base ds →
      evalFracLimbs base ds + evalFracLimbs base (complementLimbsAux base ds).1 =
        (complementLimbsAux base ds).2 * base ^ ds.length
  | [], _ => by simp [complementLimbsAux, evalFracLimbs]
  | d :: ds, hwf => by
    have hd : d < base := hwf d (by simp)
    have hds : LimbsWellFormed base ds := fun x hx => hwf x (by simp [hx])
    have ih := complementLimbsAux_sum base ds hds
    have hlen := complementLimbsAux_length base ds
    have hble := complementLimbsAux_borrow_le_one base ds
    simp only [complementLimbsAux]
    split
    · rename_i hzero
      have hdb0 : d + (complementLimbsAux base ds).2 = 0 := by simpa using hzero
      have hd0 : d = 0 := by omega
      have hb0 : (complementLimbsAux base ds).2 = 0 := by omega
      simp only [evalFracLimbs, hlen, List.length_cons, Nat.zero_mul, Nat.zero_add, hd0]
      rw [hb0, Nat.zero_mul] at ih
      exact ih
    · rename_i hne
      have hdb_pos : 0 < d + (complementLimbsAux base ds).2 := by
        cases hsum : d + (complementLimbsAux base ds).2 with
        | zero => exfalso; exact hne (by simp [hsum])
        | succ k => exact Nat.zero_lt_succ k
      have hdb_le : d + (complementLimbsAux base ds).2 ≤ base := by omega
      simp only [evalFracLimbs, hlen, List.length_cons, Nat.pow_succ, Nat.one_mul]
      have hcomb : d * base ^ ds.length + (base - d - (complementLimbsAux base ds).2) * base ^ ds.length +
          (complementLimbsAux base ds).2 * base ^ ds.length = base * base ^ ds.length := by
        rw [← Nat.add_mul, ← Nat.add_mul]
        congr 1
        omega
      rw [Nat.mul_comm (base ^ ds.length) base]
      omega

/-- Whenever `evalFracLimbs base ds > 0`, the complement borrow out is strictly `1`. -/
theorem complementLimbsAux_borrow_eq_one_of_pos (base : Nat) (ds : List Nat)
    (hwf : LimbsWellFormed base ds) (hpos : 0 < evalFracLimbs base ds) :
    (complementLimbsAux base ds).2 = 1 := by
  have hsum := complementLimbsAux_sum base ds hwf
  have hble := complementLimbsAux_borrow_le_one base ds
  cases hb : (complementLimbsAux base ds).2 with
  | zero =>
    rw [hb, Nat.zero_mul] at hsum
    omega
  | succ k => omega

/-- **Complemented Half-Unit Bound**:
    If `base = 2 * half` (`half > 0`) and leading limb `d >= half`, then the borrow-chain
    complement `gs = (complementLimbsAux base (d :: ds)).1` satisfies
    `evalFracLimbs base gs = base ^ (d :: ds).length - evalFracLimbs base (d :: ds)`
    and `2 * evalFracLimbs base gs <= base ^ (d :: ds).length` (i.e. `0 < 1 - f <= 1/2`). -/
theorem complementLimbsAux_half_bound (half : Nat) (hh : 0 < half) (d : Nat) (ds : List Nat)
    (hwf : LimbsWellFormed (2 * half) (d :: ds)) (hd : d ≥ half) :
    (complementLimbsAux (2 * half) (d :: ds)).2 = 1 ∧
    evalFracLimbs (2 * half) (complementLimbsAux (2 * half) (d :: ds)).1 =
      (2 * half) ^ (d :: ds).length - evalFracLimbs (2 * half) (d :: ds) ∧
    2 * evalFracLimbs (2 * half) (complementLimbsAux (2 * half) (d :: ds)).1 ≤
      (2 * half) ^ (d :: ds).length := by
  have hge := (evalFracLimbs_ge_half_iff half hh d ds hwf).mp hd
  have hpow_pos : 0 < (2 * half) ^ (d :: ds).length := Nat.pow_pos (by omega)
  have hpos : 0 < evalFracLimbs (2 * half) (d :: ds) := by omega
  have hb1 : (complementLimbsAux (2 * half) (d :: ds)).2 = 1 :=
    complementLimbsAux_borrow_eq_one_of_pos (2 * half) (d :: ds) hwf hpos
  have hsum := complementLimbsAux_sum (2 * half) (d :: ds) hwf
  rw [hb1, Nat.one_mul] at hsum
  refine ⟨hb1, by omega, by omega⟩

/-! ============================================================================
    Part 4: Multi-Word Multiply-Accumulate & Signed Shift Decomposition Soundness
    ============================================================================ -/

/-- Exact right-to-left carry-propagating multi-word multiply-accumulate mirroring
    the `prod` loop in `trig_reduce_ph` (`zed/lib/ml/llama/num.zed`). -/
def mulAccumLimbs (base m0 m1 m2 : Nat) : List (Nat × Nat × Nat) → List Nat × Nat
  | [] => ([], 0)
  | (w0, w1, w2) :: ws =>
    let (limbs, carry) := mulAccumLimbs base m0 m1 m2 ws
    let v := m0 * w0 + m1 * w1 + m2 * w2 + carry
    (v % base :: limbs, v / base)

/-- Exact mathematical weighted sum of the 3-limb mantissa `(m0, m1, m2)` against the
    shifted `2/pi` word triples `ws`. -/
def exactWeightedSum (base m0 m1 m2 : Nat) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (w0, w1, w2) :: ws =>
    (m0 * w0 + m1 * w1 + m2 * w2) * base ^ ws.length + exactWeightedSum base m0 m1 m2 ws

/-- Length preservation of `mulAccumLimbs`. -/
theorem mulAccumLimbs_length (base m0 m1 m2 : Nat) :
    ∀ ws : List (Nat × Nat × Nat), (mulAccumLimbs base m0 m1 m2 ws).1.length = ws.length
  | [] => rfl
  | _ :: ws => by simp [mulAccumLimbs, mulAccumLimbs_length base m0 m1 m2 ws]

/-- Every limb produced by `mulAccumLimbs` is strictly `< base`. -/
theorem mulAccumLimbs_wf (base m0 m1 m2 : Nat) (hb : 0 < base) :
    ∀ ws : List (Nat × Nat × Nat), LimbsWellFormed base (mulAccumLimbs base m0 m1 m2 ws).1
  | [] => by intro x hx; simp [mulAccumLimbs] at hx
  | (w0, w1, w2) :: ws => by
    have ih := mulAccumLimbs_wf base m0 m1 m2 hb ws
    intro x hx
    simp only [mulAccumLimbs, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact Nat.mod_lt _ hb
    · exact ih x hmem

/-- **Exact Multi-Word Multiply-Accumulate Carry Conservation Theorem**:
    For every `base > 0`, mantissa split `(m0, m1, m2)`, and word list `ws`,
    `carryOut * base ^ ws.length + evalFracLimbs base limbs = exactWeightedSum base m0 m1 m2 ws`. -/
theorem mulAccumLimbs_sound (base m0 m1 m2 : Nat) (hb : 0 < base) :
    ∀ ws : List (Nat × Nat × Nat),
      (mulAccumLimbs base m0 m1 m2 ws).2 * base ^ ws.length +
        evalFracLimbs base (mulAccumLimbs base m0 m1 m2 ws).1 =
      exactWeightedSum base m0 m1 m2 ws
  | [] => by simp [mulAccumLimbs, evalFracLimbs, exactWeightedSum]
  | (w0, w1, w2) :: ws => by
    have ih := mulAccumLimbs_sound base m0 m1 m2 hb ws
    have hlen := mulAccumLimbs_length base m0 m1 m2 ws
    simp only [mulAccumLimbs, evalFracLimbs, exactWeightedSum, List.length_cons, hlen]
    let carry := (mulAccumLimbs base m0 m1 m2 ws).2
    let term := m0 * w0 + m1 * w1 + m2 * w2
    let v := term + carry
    let P := base ^ ws.length
    have hdivmod : base * (v / base) + v % base = v := Nat.div_add_mod v base
    have hpow : base ^ (ws.length + 1) = base * P := by rw [Nat.pow_succ, Nat.mul_comm]
    have hstep : (v / base) * (base * P) + (v % base) * P = v * P := by
      calc (v / base) * (base * P) + (v % base) * P
          = (base * (v / base)) * P + (v % base) * P := by
            rw [Nat.mul_comm (v / base) (base * P), Nat.mul_assoc, Nat.mul_comm P (v / base),
                Nat.mul_assoc]
        _ = (base * (v / base) + v % base) * P := by rw [Nat.add_mul]
        _ = v * P := by rw [hdivmod]
    have hsplit : v * P = term * P + carry * P := by
      change (term + carry) * P = term * P + carry * P
      rw [Nat.add_mul]
    rw [hpow]
    calc (v / base) * (base * P) + ((v % base) * P +
          evalFracLimbs base (mulAccumLimbs base m0 m1 m2 ws).1)
        = ((v / base) * (base * P) + (v % base) * P) +
          evalFracLimbs base (mulAccumLimbs base m0 m1 m2 ws).1 := by rw [Nat.add_assoc]
      _ = (term * P + carry * P) +
          evalFracLimbs base (mulAccumLimbs base m0 m1 m2 ws).1 := by rw [hstep, hsplit]
      _ = term * P + (carry * P +
          evalFracLimbs base (mulAccumLimbs base m0 m1 m2 ws).1) := by rw [Nat.add_assoc]
      _ = term * P + exactWeightedSum base m0 m1 m2 ws := by rw [ih]

/-- Signed Euclidean floor shift decomposition matching `qs` and `rs` in `trig_reduce_ph`:
    `qs = if p >= 0 then p / wb else -((wb - 1 - p) / wb)` and `rs = p - wb * qs`. -/
def phShiftDecomp (p : Int) (wb : Nat) : Int × Int :=
  let wbi : Int := (wb : Int)
  let qs : Int := if p ≥ 0 then p / wbi else -((wbi - 1 - p) / wbi)
  let rs : Int := p - wbi * qs
  (qs, rs)

/-- **Signed Euclidean Shift Decomposition Soundness**:
    For ALL signed exponents `p : Int` (positive, zero, or negative) and every `wb > 0`,
    `phShiftDecomp p wb = (qs, rs)` satisfies:
      1. `p = wb * qs + rs`,
      2. `0 <= rs < wb`. -/
theorem phShiftDecomp_sound (p : Int) (wb : Nat) (hwb : 0 < wb) :
    let (qs, rs) := phShiftDecomp p wb
    p = (wb : Int) * qs + rs ∧ 0 ≤ rs ∧ rs < (wb : Int) := by
  unfold phShiftDecomp
  dsimp only
  refine ⟨by omega, ?_⟩
  by_cases hp : p ≥ 0
  · simp only [hp, ↓reduceIte]
    have hn : p = ((p.toNat : Nat) : Int) := by omega
    rw [hn]
    have hdiv : ((p.toNat : Nat) : Int) / (wb : Int) = (((p.toNat / wb : Nat) : Int)) := rfl
    rw [hdiv]
    have hdm : wb * (p.toNat / wb) + p.toNat % wb = p.toNat := Nat.div_add_mod p.toNat wb
    have hlt : p.toNat % wb < wb := Nat.mod_lt p.toNat hwb
    have hmul : (wb : Int) * ((p.toNat / wb : Nat) : Int) = ((wb * (p.toNat / wb) : Nat) : Int) := by
      simp
    rw [hmul]
    omega
  · simp only [hp, ↓reduceIte]
    let k := (-p).toNat
    have hp_eq : p = -(k : Int) := by omega
    have hk_pos : 0 < k := by omega
    have heq : (wb : Int) - 1 - p = (((wb + k - 1 : Nat) : Int)) := by omega
    rw [heq]
    have hdiv : (((wb + k - 1 : Nat) : Int)) / (wb : Int) = ((((wb + k - 1) / wb : Nat) : Int)) := rfl
    rw [hdiv]
    have hdm : wb * ((wb + k - 1) / wb) + (wb + k - 1) % wb = wb + k - 1 :=
      Nat.div_add_mod (wb + k - 1) wb
    have hlt : (wb + k - 1) % wb < wb := Nat.mod_lt (wb + k - 1) hwb
    have hmul : (wb : Int) * -((((wb + k - 1) / wb : Nat) : Int)) =
        -((wb * ((wb + k - 1) / wb) : Nat) : Int) := by
      rw [Int.mul_neg]
      simp
    rw [hmul]
    omega

/-- **Bit-Window Shift Extraction Overflow-Freedom**:
    Combining `((a * 2^rs) % 2^wb) + (b / 2^(wb - rs))` for canonical limbs `a, b < 2^wb`
    and `0 <= rs < wb` never overflows `2^wb`. -/
theorem shiftExtractLimb_lt_base (wb rs a b : Nat) (hrs : rs < wb)
    (hb : b < 2 ^ wb) :
    (a * 2 ^ rs) % 2 ^ wb + b / 2 ^ (wb - rs) < 2 ^ wb := by
  have hpow_split : 2 ^ rs * 2 ^ (wb - rs) = 2 ^ wb := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hrs)]
  have hmod_div : (a * 2 ^ rs) % 2 ^ wb = (a % 2 ^ (wb - rs)) * 2 ^ rs := by
    rw [← hpow_split, Nat.mul_comm (2 ^ rs) (2 ^ (wb - rs)), Nat.mul_mod_mul_right]
  have h1 : a % 2 ^ (wb - rs) < 2 ^ (wb - rs) := Nat.mod_lt a (Nat.pow_pos (by decide))
  have h2 : b / 2 ^ (wb - rs) < 2 ^ rs := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
    rw [hpow_split]
    exact hb
  rw [hmod_div]
  have hle : (a % 2 ^ (wb - rs) + 1) * 2 ^ rs ≤ 2 ^ (wb - rs) * 2 ^ rs :=
    Nat.mul_le_mul_right (2 ^ rs) h1
  rw [Nat.add_mul, Nat.one_mul] at hle
  rw [Nat.mul_comm] at hpow_split
  omega

/-- Bitwise `&&& 3` equals `% 4` for all `Nat`. -/
theorem land_three_eq_mod_four (n : Nat) : n &&& 3 = n % 4 := by
  have h := Nat.and_two_pow_sub_one_eq_mod n 2
  simpa using h

/-- Bitwise `&&& 1` equals `% 2` for all `Nat`. -/
theorem land_one_eq_mod_two (n : Nat) : n &&& 1 = n % 2 := by
  have h := Nat.and_two_pow_sub_one_eq_mod n 1
  simp [h]

/-! ============================================================================
    Part 5: Centered Payne-Hanek Reduction & Exact Residual Bound `|r| <= pi/4`
    ============================================================================ -/

/-- Result of centered multi-word Payne-Hanek reduction on a non-negative fixed-point
    input `(N, fLimbs)` representing `|x| = (N + evalFracLimbs base fLimbs / base^k) * (pi/2)`. -/
structure PHReduced where
  /-- Exact centered integer quadrant count `k = N` (if `f < 1/2`) or `N + 1` (if `f >= 1/2`). -/
  kFull : Nat
  /-- Quadrant index `q = kFull % 4 ∈ {0, 1, 2, 3}`. -/
  quad : Nat
  /-- Complement flag (`true` iff `f >= 1/2`). -/
  neg : Bool
  /-- Complemented or original magnitude limbs `g` (`0 <= g/B^k <= 1/2`). -/
  magLimbs : List Nat
  /-- Signed fixed-point residual numerator `u ∈ [-B^k/2, B^k/2]`. -/
  signedNum : Int
  /-- Exact rational residual `r = (u / B^k) * (pi / 2)`. -/
  residual : QFrac
  deriving Repr

/-- Exact centered multi-word Payne-Hanek reduction step for base `2 * half` and
    positive `pi : QFrac`. Mirrors the `neg`, `q`, `g`, and `* (pi/2)` stages of
    `trig_reduce_ph` in `zed/lib/ml/llama/num.zed`. -/
def payneHanekCenter (half : Nat) (hh : 0 < half) (pi : QFrac)
    (nInt : Nat) (fLimbs : List Nat) : PHReduced :=
  let base := 2 * half
  let denom := base ^ fLimbs.length
  have hdenPos : 0 < denom := Nat.pow_pos (by omega)
  let top := fLimbs.headD 0
  let neg := decide (top ≥ half)
  let kFull := if neg then nInt + 1 else nInt
  let quad := kFull &&& 3
  let magLimbs := if neg then (complementLimbsAux base fLimbs).1 else fLimbs
  let magVal := evalFracLimbs base magLimbs
  let signedNum : Int := if neg then -(magVal : Int) else (magVal : Int)
  let fracQ : QFrac := ⟨signedNum, denom, hdenPos⟩
  let residual := QFrac.mul fracQ (QFrac.half pi)
  { kFull, quad, neg, magLimbs, signedNum, residual }

/-- Quadrant index is always canonical (`quad = kFull % 4 < 4`). -/
theorem payneHanekCenter_quad_mod4 (half : Nat) (hh : 0 < half) (pi : QFrac)
    (nInt : Nat) (fLimbs : List Nat) :
    let res := payneHanekCenter half hh pi nInt fLimbs
    res.quad = res.kFull % 4 ∧ res.quad < 4 := by
  simp only [payneHanekCenter]
  rw [land_three_eq_mod_four]
  exact ⟨rfl, Nat.mod_lt _ (by decide)⟩

/-- Output magnitude limbs of `payneHanekCenter` are always canonical (`< 2 * half`). -/
theorem payneHanekCenter_magLimbs_wf (half : Nat) (hh : 0 < half) (pi : QFrac)
    (nInt : Nat) (fLimbs : List Nat) (hwf : LimbsWellFormed (2 * half) fLimbs) :
    LimbsWellFormed (2 * half) (payneHanekCenter half hh pi nInt fLimbs).magLimbs := by
  simp only [payneHanekCenter]
  split
  · exact complementLimbsAux_wf (2 * half) (by omega) fLimbs hwf
  · exact hwf

/-- **Exact Integer-Grid Centered Bound (`|2 * u| <= base^k`)**:
    For any non-empty well-formed fractional limb list `d :: ds` in base `2 * half`,
    the centered signed numerator `u` satisfies `-base^k <= 2 * u <= base^k`, and
    the exact integer-grid conservation `kFull * base^k + u = nInt * base^k + F` holds. -/
theorem payneHanekCenter_exact_grid (half : Nat) (hh : 0 < half) (pi : QFrac)
    (nInt : Nat) (d : Nat) (ds : List Nat)
    (hwf : LimbsWellFormed (2 * half) (d :: ds)) :
    let res := payneHanekCenter half hh pi nInt (d :: ds)
    let D := (2 * half) ^ (d :: ds).length
    (res.kFull : Int) * (D : Int) + res.signedNum =
      (nInt : Int) * (D : Int) + (evalFracLimbs (2 * half) (d :: ds) : Int) ∧
    -(D : Int) ≤ 2 * res.signedNum ∧
    2 * res.signedNum ≤ (D : Int) := by
  simp only [payneHanekCenter, List.headD_cons]
  by_cases hd : d ≥ half
  · simp only [hd, decide_true, ↓reduceIte]
    have ⟨_, hval, hbound⟩ := complementLimbsAux_half_bound half hh d ds hwf hd
    have hlt := evalFracLimbs_lt_pow (2 * half) (d :: ds) hwf
    rw [hval]
    have hmul : ((nInt + 1 : Nat) : Int) * (((2 * half) ^ (d :: ds).length : Nat) : Int) =
        (nInt : Int) * (((2 * half) ^ (d :: ds).length : Nat) : Int) +
        (((2 * half) ^ (d :: ds).length : Nat) : Int) := by
      rw [Int.natCast_add, Int.add_mul]
      simp
    rw [hmul, Int.natCast_sub (Nat.le_of_lt hlt)]
    refine ⟨by omega, by omega, by omega⟩
  · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hnot := mt (evalFracLimbs_ge_half_iff half hh d ds hwf).mpr hd
    refine ⟨trivial, by omega, by omega⟩

/-- **Exact Residual Bound Theorem (`|r| <= pi / 4`)**:
    For ANY positive rational `pi` (`0 < pi`), any integer quadrant count `nInt`, and any
    non-empty well-formed multi-word fractional part `d :: ds` in base `2 * half`,
    the Payne-Hanek reduced residual `r = (payneHanekCenter ...).residual` satisfies:
      `QFrac.le (QFrac.abs r) (QFrac.quarter pi)`
    (equivalently `-pi/4 <= r` and `r <= pi/4`). -/
theorem payneHanekCenter_residual_bound (half : Nat) (hh : 0 < half) (pi : QFrac)
    (hpi : QFrac.lt QFrac.zero pi) (nInt : Nat) (d : Nat) (ds : List Nat)
    (hwf : LimbsWellFormed (2 * half) (d :: ds)) :
    QFrac.le (QFrac.abs (payneHanekCenter half hh pi nInt (d :: ds)).residual)
      (QFrac.quarter pi) := by
  have ⟨_, hlo, hhi⟩ := payneHanekCenter_exact_grid half hh pi nInt d ds hwf
  rw [QFrac.abs_le_iff]
  let res := payneHanekCenter half hh pi nInt (d :: ds)
  let D := (2 * half) ^ (d :: ds).length
  have hpi_pos : 0 < pi.num := by
    unfold QFrac.lt QFrac.zero QFrac.ofInt at hpi
    simp only [Int.zero_mul] at hpi
    omega
  have hres_def : res.residual =
      QFrac.mul ⟨res.signedNum, D, Nat.pow_pos (by omega)⟩ (QFrac.half pi) := rfl
  change QFrac.le (QFrac.neg (QFrac.quarter pi)) res.residual ∧
         QFrac.le res.residual (QFrac.quarter pi)
  rw [hres_def]
  constructor
  · unfold QFrac.le QFrac.neg QFrac.quarter QFrac.mul QFrac.half
    simp only
    have hmul : -(D : Int) * pi.num ≤ (2 * res.signedNum) * pi.num :=
      Int.mul_le_mul_of_nonneg_right hlo (Int.le_of_lt hpi_pos)
    have hscale : (-(D : Int) * pi.num) * ((pi.den * 2 : Nat) : Int) ≤
        ((2 * res.signedNum) * pi.num) * ((pi.den * 2 : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right hmul (Int.natCast_nonneg _)
    have hL : -pi.num * ((D * (pi.den * 2) : Nat) : Int) =
        (-(D : Int) * pi.num) * ((pi.den * 2 : Nat) : Int) := by
      simp only [Int.natCast_mul]
      rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]
      congr 1
      rw [← Int.mul_assoc, Int.mul_comm pi.num (D : Int)]
    have hR : res.signedNum * pi.num * ((pi.den * 4 : Nat) : Int) =
        ((2 * res.signedNum) * pi.num) * ((pi.den * 2 : Nat) : Int) := by
      have h4 : ((pi.den * 4 : Nat) : Int) = 2 * ((pi.den * 2 : Nat) : Int) := by omega
      rw [h4, ← Int.mul_assoc, Int.mul_comm (res.signedNum * pi.num) 2, ← Int.mul_assoc]
    rw [hL, hR]
    exact hscale
  · unfold QFrac.le QFrac.quarter QFrac.mul QFrac.half
    simp only
    have hmul : (2 * res.signedNum) * pi.num ≤ (D : Int) * pi.num :=
      Int.mul_le_mul_of_nonneg_right hhi (Int.le_of_lt hpi_pos)
    have hscale : ((2 * res.signedNum) * pi.num) * ((pi.den * 2 : Nat) : Int) ≤
        ((D : Int) * pi.num) * ((pi.den * 2 : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right hmul (Int.natCast_nonneg _)
    have hL : res.signedNum * pi.num * ((pi.den * 4 : Nat) : Int) =
        ((2 * res.signedNum) * pi.num) * ((pi.den * 2 : Nat) : Int) := by
      have h4 : ((pi.den * 4 : Nat) : Int) = 2 * ((pi.den * 2 : Nat) : Int) := by omega
      rw [h4, ← Int.mul_assoc, Int.mul_comm (res.signedNum * pi.num) 2, ← Int.mul_assoc]
    have hR : pi.num * ((D * (pi.den * 2) : Nat) : Int) =
        ((D : Int) * pi.num) * ((pi.den * 2 : Nat) : Int) := by
      simp only [Int.natCast_mul]
      rw [← Int.mul_assoc, Int.mul_comm pi.num (D : Int)]
    rw [hL, hR]
    exact hscale

/-- **Exact Reconstruction Theorem**:
    `kFull * (pi / 2) + residual` is rationally equivalent to `(nInt + F / B^k) * (pi / 2)`. -/
theorem payneHanekCenter_reconstruction (half : Nat) (hh : 0 < half) (pi : QFrac)
    (nInt : Nat) (d : Nat) (ds : List Nat)
    (hwf : LimbsWellFormed (2 * half) (d :: ds)) :
    let res := payneHanekCenter half hh pi nInt (d :: ds)
    let D := (2 * half) ^ (d :: ds).length
    let hD : 0 < D := Nat.pow_pos (by omega)
    let xExact := QFrac.mul ⟨((nInt * D + evalFracLimbs (2 * half) (d :: ds) : Nat) : Int), D, hD⟩
                    (QFrac.half pi)
    QFrac.eqv (QFrac.add (QFrac.mul (QFrac.ofNat res.kFull) (QFrac.half pi)) res.residual)
      xExact := by
  have ⟨hgrid, _, _⟩ := payneHanekCenter_exact_grid half hh pi nInt d ds hwf
  let res := payneHanekCenter half hh pi nInt (d :: ds)
  let D := (2 * half) ^ (d :: ds).length
  have hres_def : res.residual =
      QFrac.mul ⟨res.signedNum, D, Nat.pow_pos (by omega)⟩ (QFrac.half pi) := rfl
  dsimp only
  change QFrac.eqv (QFrac.add (QFrac.mul (QFrac.ofNat res.kFull) (QFrac.half pi)) res.residual) _
  rw [hres_def]
  unfold QFrac.eqv QFrac.add QFrac.mul QFrac.ofNat QFrac.half
  simp only [Nat.one_mul, Int.natCast_mul]
  let P2 : Int := ((pi.den * 2 : Nat) : Int)
  let DI : Int := (D : Int)
  have hL : ((res.kFull : Int) * pi.num * (DI * P2) +
             res.signedNum * pi.num * P2) * (DI * P2) =
            ((res.kFull : Int) * DI + res.signedNum) * (pi.num * P2 * (DI * P2)) := by
    calc ((res.kFull : Int) * pi.num * (DI * P2) + res.signedNum * pi.num * P2) * (DI * P2)
        = ((res.kFull : Int) * DI * (pi.num * P2) + res.signedNum * (pi.num * P2)) * (DI * P2) := by
          congr 1; congr 1
          · calc (res.kFull : Int) * pi.num * (DI * P2)
                = (res.kFull : Int) * (pi.num * (DI * P2)) := by rw [Int.mul_assoc]
              _ = (res.kFull : Int) * (DI * (pi.num * P2)) := by
                  congr 1; rw [← Int.mul_assoc, Int.mul_comm pi.num DI, Int.mul_assoc]
              _ = (res.kFull : Int) * DI * (pi.num * P2) := by rw [← Int.mul_assoc]
          · rw [Int.mul_assoc]
      _ = ((res.kFull : Int) * DI + res.signedNum) * (pi.num * P2) * (DI * P2) := by
          rw [← Int.add_mul]
      _ = ((res.kFull : Int) * DI + res.signedNum) * (pi.num * P2 * (DI * P2)) := by
          rw [Int.mul_assoc]
  have hR : ((nInt * D + evalFracLimbs (2 * half) (d :: ds) : Nat) : Int) * pi.num * (P2 * (DI * P2)) =
            ((nInt : Int) * DI + (evalFracLimbs (2 * half) (d :: ds) : Int)) *
              (pi.num * P2 * (DI * P2)) := by
    have hcast : ((nInt * D + evalFracLimbs (2 * half) (d :: ds) : Nat) : Int) =
        (nInt : Int) * DI + (evalFracLimbs (2 * half) (d :: ds) : Int) := by
      simp [DI]
    rw [hcast, Int.mul_assoc, Int.mul_assoc]
  change ((res.kFull : Int) * pi.num * (DI * P2) + res.signedNum * pi.num * P2) * (DI * P2) =
         ((nInt * D + evalFracLimbs (2 * half) (d :: ds) : Nat) : Int) * pi.num * (P2 * (DI * P2))
  rw [hL, hR]
  exact congrArg (· * (pi.num * P2 * (DI * P2))) hgrid

/-- **2*pi Periodicity of Payne-Hanek Reduction**:
    Shifting `nInt` by any multiple of `4` (`nInt + 4 * m`, i.e., shifting `|x|` by `2*pi*m`)
    leaves `quad`, `neg`, `magLimbs`, `signedNum`, and `residual` identically unchanged! -/
theorem payneHanekCenter_add_four_mul (half : Nat) (hh : 0 < half) (pi : QFrac)
    (nInt m : Nat) (fLimbs : List Nat) :
    let r1 := payneHanekCenter half hh pi (nInt + 4 * m) fLimbs
    let r0 := payneHanekCenter half hh pi nInt fLimbs
    r1.quad = r0.quad ∧ r1.neg = r0.neg ∧ r1.magLimbs = r0.magLimbs ∧
    r1.signedNum = r0.signedNum ∧ r1.residual = r0.residual := by
  dsimp only [payneHanekCenter]
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  rw [land_three_eq_mod_four, land_three_eq_mod_four]
  split <;> omega

/-! ============================================================================
    Part 6: Quadrant Periodicity Mod 4 & Odd/Even Sign Symmetry (`sin(-x)`, `cos(-x)`)
    ============================================================================ -/

/-- Exact quadrant dispatch over arbitrary signed quadrant index `q : Int` (using Euclidean
    modulo `q % 4 ∈ {0, 1, 2, 3}`), parameterized by any kernel pair `(sinK, cosK)`. -/
def trigEvalQuad (sinK cosK : QFrac → QFrac) (q : Int) (r : QFrac) : QFrac :=
  match q % 4 with
  | 0 => sinK r
  | 1 => cosK r
  | 2 => QFrac.neg (sinK r)
  | _ => QFrac.neg (cosK r)

/-- Exact bitwise implementation of `trig_eval_quad` from `zed/lib/ml/llama/num.zed`
    for `q : Nat`:
      `v = if (q &&& 1) == 0 then sinK r else cosK r`
      `if q >= 2 then -v else v` -/
def trigEvalQuadBitwise (sinK cosK : QFrac → QFrac) (q : Nat) (r : QFrac) : QFrac :=
  let v := if (q &&& 1) == 0 then sinK r else cosK r
  if q ≥ 2 then QFrac.neg v else v

/-- **Equivalence with `zed/lib/ml/llama/num.zed` Bitwise `trig_eval_quad`**:
    For every canonical quadrant `q < 4`, `trigEvalQuadBitwise` equals `trigEvalQuad`. -/
theorem trigEvalQuadBitwise_eq (sinK cosK : QFrac → QFrac) (q : Nat) (hq : q < 4) (r : QFrac) :
    trigEvalQuadBitwise sinK cosK q r = trigEvalQuad sinK cosK (q : Int) r := by
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

/-- **Quadrant Mod-4 Normalization**: `trigEvalQuad` depends only on `q % 4`. -/
theorem trigEvalQuad_emod4 (sinK cosK : QFrac → QFrac) (q : Int) (r : QFrac) :
    trigEvalQuad sinK cosK q r = trigEvalQuad sinK cosK (q % 4) r := by
  unfold trigEvalQuad
  have h : (q % 4) % 4 = q % 4 := by omega
  rw [h]

/-- **Quadrant Periodicity Mod 4 (`q + 4`)**:
    Advancing the quadrant by `4` (a full `2*pi` rotation) leaves `trigEvalQuad` invariant. -/
theorem trigEvalQuad_add_four (sinK cosK : QFrac → QFrac) (q : Int) (r : QFrac) :
    trigEvalQuad sinK cosK (q + 4) r = trigEvalQuad sinK cosK q r := by
  unfold trigEvalQuad
  have h : (q + 4) % 4 = q % 4 := by omega
  rw [h]

/-- **General Quadrant Periodicity Mod 4 (`q + 4 * m` for all `m : Int`)**. -/
theorem trigEvalQuad_add_four_mul (sinK cosK : QFrac → QFrac) (q m : Int) (r : QFrac) :
    trigEvalQuad sinK cosK (q + 4 * m) r = trigEvalQuad sinK cosK q r := by
  unfold trigEvalQuad
  have h : (q + 4 * m) % 4 = q % 4 := by omega
  rw [h]

/-- **Half-Turn Negation (`q + 2`, i.e., `+ pi`)**:
    Advancing the quadrant by `2` negates `trigEvalQuad`. -/
theorem trigEvalQuad_add_two (sinK cosK : QFrac → QFrac) (q : Int) (r : QFrac) :
    trigEvalQuad sinK cosK (q + 2) r = QFrac.neg (trigEvalQuad sinK cosK q r) := by
  unfold trigEvalQuad
  have hcases : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hcases with h | h | h | h
  · have h2 : (q + 2) % 4 = 2 := by omega
    rw [h, h2]; rfl
  · have h2 : (q + 2) % 4 = 3 := by omega
    rw [h, h2]; rfl
  · have h2 : (q + 2) % 4 = 0 := by omega
    rw [h, h2]; simp [QFrac.neg_neg]
  · have h2 : (q + 2) % 4 = 1 := by omega
    rw [h, h2]; simp [QFrac.neg_neg]

/-- **Signed Reflection Symmetry for Sine**:
    For any odd `sinK` and even `cosK`, negating BOTH quadrant and residual negates sine:
    `trigEvalQuad sinK cosK (-q) (-r) = -trigEvalQuad sinK cosK q r`. -/
theorem trigEvalQuad_neg_sin (sinK cosK : QFrac → QFrac)
    (hSinOdd : ∀ u, sinK (QFrac.neg u) = QFrac.neg (sinK u))
    (hCosEven : ∀ u, cosK (QFrac.neg u) = cosK u)
    (q : Int) (r : QFrac) :
    trigEvalQuad sinK cosK (-q) (QFrac.neg r) = QFrac.neg (trigEvalQuad sinK cosK q r) := by
  unfold trigEvalQuad
  have hcases : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hcases with h | h | h | h
  · have hn : (-q) % 4 = 0 := by omega
    rw [h, hn]; exact hSinOdd r
  · have hn : (-q) % 4 = 3 := by omega
    rw [h, hn]; simp [hCosEven r]
  · have hn : (-q) % 4 = 2 := by omega
    rw [h, hn]; simp [hSinOdd r, QFrac.neg_neg]
  · have hn : (-q) % 4 = 1 := by omega
    rw [h, hn]; simp [hCosEven r, QFrac.neg_neg]

/-- **Signed Reflection Symmetry for Cosine**:
    For any odd `sinK` and even `cosK`, negating BOTH quadrant and residual preserves cosine:
    `trigEvalQuad sinK cosK (-q + 1) (-r) = trigEvalQuad sinK cosK (q + 1) r`. -/
theorem trigEvalQuad_neg_cos (sinK cosK : QFrac → QFrac)
    (hSinOdd : ∀ u, sinK (QFrac.neg u) = QFrac.neg (sinK u))
    (hCosEven : ∀ u, cosK (QFrac.neg u) = cosK u)
    (q : Int) (r : QFrac) :
    trigEvalQuad sinK cosK (-q + 1) (QFrac.neg r) = trigEvalQuad sinK cosK (q + 1) r := by
  unfold trigEvalQuad
  have hcases : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hcases with h | h | h | h
  · have h1 : (q + 1) % 4 = 1 := by omega
    have hn : (-q + 1) % 4 = 1 := by omega
    rw [h1, hn]; exact hCosEven r
  · have h1 : (q + 1) % 4 = 2 := by omega
    have hn : (-q + 1) % 4 = 0 := by omega
    rw [h1, hn]; exact hSinOdd r
  · have h1 : (q + 1) % 4 = 3 := by omega
    have hn : (-q + 1) % 4 = 3 := by omega
    rw [h1, hn]; simp [hCosEven r]
  · have h1 : (q + 1) % 4 = 0 := by omega
    have hn : (-q + 1) % 4 = 2 := by omega
    rw [h1, hn]; simp [hSinOdd r, QFrac.neg_neg]

/-- Full signed sine & cosine evaluators mirroring `sin_f64` and `cos_f64` in
    `zed/lib/ml/llama/num.zed`:
      - `sin_f64(x)`: reduce `|x|` -> `(q, r)`, evaluate `v = trig_eval_quad(q, r)`,
        return `if x < 0 then -v else v` (and `0` at `x = 0`).
      - `cos_f64(x)`: reduce `|x|` -> `(q, r)`, return `trig_eval_quad((q + 1) &&& 3, r)`
        (and `1` at `x = 0`). -/
def sinPH (sinCs cosCs : List QFrac) (reduceMag : QFrac → Nat × QFrac) (x : QFrac) : QFrac :=
  if x.num = 0 then
    QFrac.zero
  else
    let (q, r) := reduceMag (QFrac.abs x)
    let v := trigEvalQuad (sinKernel sinCs) (cosKernel cosCs) ((q &&& 3 : Nat) : Int) r
    if x.num < 0 then QFrac.neg v else v

def cosPH (sinCs cosCs : List QFrac) (reduceMag : QFrac → Nat × QFrac) (x : QFrac) : QFrac :=
  if x.num = 0 then
    QFrac.one
  else
    let (q, r) := reduceMag (QFrac.abs x)
    trigEvalQuad (sinKernel sinCs) (cosKernel cosCs) (((q + 1) &&& 3 : Nat) : Int) r

/-- **Exact Odd Symmetry of `sin_f64`**: `sinPH (-x) = -sinPH x` for ALL `x : QFrac`
    (positive, zero, and negative). -/
theorem sinPH_odd (sinCs cosCs : List QFrac) (reduceMag : QFrac → Nat × QFrac) (x : QFrac) :
    sinPH sinCs cosCs reduceMag (QFrac.neg x) = QFrac.neg (sinPH sinCs cosCs reduceMag x) := by
  unfold sinPH
  rw [QFrac.abs_neg]
  change (if -x.num = 0 then QFrac.zero
          else
            let (q, r) := reduceMag x.abs
            let v := trigEvalQuad (sinKernel sinCs) (cosKernel cosCs) ((q &&& 3 : Nat) : Int) r
            if -x.num < 0 then QFrac.neg v else v) =
         QFrac.neg (if x.num = 0 then QFrac.zero
          else
            let (q, r) := reduceMag x.abs
            let v := trigEvalQuad (sinKernel sinCs) (cosKernel cosCs) ((q &&& 3 : Nat) : Int) r
            if x.num < 0 then QFrac.neg v else v)
  by_cases h0 : x.num = 0
  · simp only [h0, Int.neg_zero, ↓reduceIte, QFrac.neg_zero]
  · have hn0 : ¬ (-x.num = 0) := by omega
    simp only [hn0, h0, ↓reduceIte]
    by_cases hlt : x.num < 0
    · have hnlt : ¬ (-x.num < 0) := by omega
      simp only [hlt, hnlt, ↓reduceIte, QFrac.neg_neg]
    · have hnlt : -x.num < 0 := by omega
      simp only [hlt, hnlt, ↓reduceIte]

/-- **Exact Even Symmetry of `cos_f64`**: `cosPH (-x) = cosPH x` for ALL `x : QFrac`
    (positive, zero, and negative). -/
theorem cosPH_even (sinCs cosCs : List QFrac) (reduceMag : QFrac → Nat × QFrac) (x : QFrac) :
    cosPH sinCs cosCs reduceMag (QFrac.neg x) = cosPH sinCs cosCs reduceMag x := by
  unfold cosPH
  rw [QFrac.abs_neg]
  change (if -x.num = 0 then QFrac.one
          else
            let (q, r) := reduceMag x.abs
            trigEvalQuad (sinKernel sinCs) (cosKernel cosCs) (((q + 1) &&& 3 : Nat) : Int) r) =
         (if x.num = 0 then QFrac.one
          else
            let (q, r) := reduceMag x.abs
            trigEvalQuad (sinKernel sinCs) (cosKernel cosCs) (((q + 1) &&& 3 : Nat) : Int) r)
  by_cases h0 : x.num = 0
  · simp only [h0, Int.neg_zero, ↓reduceIte]
  · have hn0 : ¬ (-x.num = 0) := by omega
    simp only [hn0, h0, ↓reduceIte]

/-- **Consistency Between Magnitude-Sign Dispatch and Direct Signed Reduction**:
    For any `q : Nat`, `r : QFrac`, evaluating `sin` via `-(trigEvalQuad (q &&& 3) r)` equals
    direct signed reduction `trigEvalQuad (-q) (-r)`, and evaluating `cos` via
    `trigEvalQuad ((q + 1) &&& 3) r` equals direct signed reduction `trigEvalQuad (-q + 1) (-r)`. -/
theorem sin_cos_signed_reduction_equiv (sinCs cosCs : List QFrac) (q : Nat) (r : QFrac) :
    QFrac.neg (trigEvalQuad (sinKernel sinCs) (cosKernel cosCs) ((q &&& 3 : Nat) : Int) r) =
      trigEvalQuad (sinKernel sinCs) (cosKernel cosCs) (-(q : Int)) (QFrac.neg r) ∧
    trigEvalQuad (sinKernel sinCs) (cosKernel cosCs) (((q + 1) &&& 3 : Nat) : Int) r =
      trigEvalQuad (sinKernel sinCs) (cosKernel cosCs) (-(q : Int) + 1) (QFrac.neg r) := by
  have hq : ((q &&& 3 : Nat) : Int) = (q : Int) % 4 := by
    rw [land_three_eq_mod_four]; omega
  have hq1 : (((q + 1) &&& 3 : Nat) : Int) = ((q : Int) + 1) % 4 := by
    rw [land_three_eq_mod_four]; omega
  constructor
  · rw [hq, ← trigEvalQuad_emod4]
    exact (trigEvalQuad_neg_sin (sinKernel sinCs) (cosKernel cosCs)
      (sinKernel_odd sinCs) (cosKernel_even cosCs) (q : Int) r).symm
  · rw [hq1, ← trigEvalQuad_emod4]
    exact (trigEvalQuad_neg_cos (sinKernel sinCs) (cosKernel cosCs)
      (sinKernel_odd sinCs) (cosKernel_even cosCs) (q : Int) r).symm

/-! ============================================================================
    Part 7: Master End-to-End Composition Theorem
    ============================================================================ -/

/-- **Master Soundness Theorem (`Codex L2` Multi-Word Payne-Hanek Range Reduction)**:
    Unites every structural invariant of the `zed/lib/ml/llama/num.zed` Payne-Hanek pipeline:
      1. Signed Euclidean shift decomposition `p = wb * qs + rs` with `0 <= rs < wb`,
      2. Multi-word multiply-accumulate carry conservation and canonical limbs `< 2 * half`,
      3. Centered quadrant `quad = kFull % 4 < 4`,
      4. Exact reconstruction `kFull * (pi / 2) + r = (nInt + F / B^k) * (pi / 2)`,
      5. Exact residual bound `|r| <= pi / 4`,
      6. Quadrant periodicity mod 4 (`quad` & `r` invariant under `+ 4 * m`, and
         `trigEvalQuad (q + 4 * m) r = trigEvalQuad q r`),
      7. Exact odd/even sign symmetry `sinPH (-x) = -sinPH x` and `cosPH (-x) = cosPH x`. -/
theorem codex_l2_payne_hanek_range_reduce_sound
    (half wb : Nat) (hh : 0 < half) (hwb : 0 < wb)
    (p : Int) (m0 m1 m2 : Nat) (ws : List (Nat × Nat × Nat))
    (pi : QFrac) (hpi : QFrac.lt QFrac.zero pi)
    (nInt m : Nat) (d : Nat) (ds : List Nat)
    (hwf : LimbsWellFormed (2 * half) (d :: ds))
    (sinCs cosCs : List QFrac) (reduceMag : QFrac → Nat × QFrac) (x : QFrac) :
    let (qs, rs) := phShiftDecomp p wb
    let (prodLimbs, prodCarry) := mulAccumLimbs (2 * half) m0 m1 m2 ws
    let res := payneHanekCenter half hh pi nInt (d :: ds)
    let resShift := payneHanekCenter half hh pi (nInt + 4 * m) (d :: ds)
    let D := (2 * half) ^ (d :: ds).length
    let hD : 0 < D := Nat.pow_pos (by omega)
    let xExact := QFrac.mul ⟨((nInt * D + evalFracLimbs (2 * half) (d :: ds) : Nat) : Int), D, hD⟩
                    (QFrac.half pi)
    -- (1) Shift decomposition
    (p = (wb : Int) * qs + rs ∧ 0 ≤ rs ∧ rs < (wb : Int)) ∧
    -- (2) Multiply-accumulate carry conservation & limb well-formedness
    (LimbsWellFormed (2 * half) prodLimbs ∧
      prodCarry * (2 * half) ^ ws.length + evalFracLimbs (2 * half) prodLimbs =
        exactWeightedSum (2 * half) m0 m1 m2 ws) ∧
    -- (3) Canonical quadrant mod 4
    (res.quad = res.kFull % 4 ∧ res.quad < 4) ∧
    -- (4) Exact reconstruction
    QFrac.eqv (QFrac.add (QFrac.mul (QFrac.ofNat res.kFull) (QFrac.half pi)) res.residual) xExact ∧
    -- (5) Exact residual bound |r| <= pi/4
    QFrac.le (QFrac.abs res.residual) (QFrac.quarter pi) ∧
    -- (6) 2*pi periodicity
    (resShift.quad = res.quad ∧ resShift.residual = res.residual ∧
      trigEvalQuad (sinKernel sinCs) (cosKernel cosCs) ((res.quad : Int) + 4 * (m : Int))
        res.residual =
      trigEvalQuad (sinKernel sinCs) (cosKernel cosCs) (res.quad : Int) res.residual) ∧
    -- (7) Odd/even sign symmetry
    (sinPH sinCs cosCs reduceMag (QFrac.neg x) = QFrac.neg (sinPH sinCs cosCs reduceMag x) ∧
      cosPH sinCs cosCs reduceMag (QFrac.neg x) = cosPH sinCs cosCs reduceMag x) := by
  refine ⟨phShiftDecomp_sound p wb hwb,
    ⟨mulAccumLimbs_wf (2 * half) m0 m1 m2 (by omega) ws,
     mulAccumLimbs_sound (2 * half) m0 m1 m2 (by omega) ws⟩,
    payneHanekCenter_quad_mod4 half hh pi nInt (d :: ds),
    payneHanekCenter_reconstruction half hh pi nInt d ds hwf,
    payneHanekCenter_residual_bound half hh pi hpi nInt d ds hwf,
    ?_,
    ⟨sinPH_odd sinCs cosCs reduceMag x, cosPH_even sinCs cosCs reduceMag x⟩⟩
  have hper := payneHanekCenter_add_four_mul half hh pi nInt m (d :: ds)
  refine ⟨hper.1, hper.2.2.2.2, ?_⟩
  exact trigEvalQuad_add_four_mul (sinKernel sinCs) (cosKernel cosCs) _ (m : Int) _

/-! ============================================================================
    Part 8: Executable Concrete Positive Witnesses (`decide`, pure kernel reduction)
    ============================================================================ -/

/-- Exact rational approximation of `pi` (`355/113 > 0`) for concrete witness evaluation. -/
def piWitness : QFrac := ⟨355, 113, by decide⟩

/-- Concrete Horner coefficients for `sin` (`1/6`) and `cos` (`1/2`) witnesses. -/
def sinCsWitness : List QFrac := [⟨1, 6, by decide⟩]
def cosCsWitness : List QFrac := [⟨1, 2, by decide⟩]

/-- Witness 1: Every word in `twoOverPi24Prefix` (from `zed/lib/ml/llama/num_consts.zed`)
    is strictly `< 0x1000000` (`phBase`). -/
theorem witness_twoOverPi24_canonical :
    twoOverPi24Prefix.all (fun w => decide (w < phBase)) = true := by
  decide

/-- Witness 2: Signed Euclidean shift decomposition on negative (`p = -52`, `p = -1`),
    zero (`p = 0`), and `f64::MAX` (`p = 971 = 1023 - 52`) exponents with `wb = 24`. -/
theorem witness_phShiftDecomp_extremes :
    phShiftDecomp (-52) phWordBits = (-3, 20) ∧
    phShiftDecomp (-1) phWordBits = (-1, 23) ∧
    phShiftDecomp 0 phWordBits = (0, 0) ∧
    phShiftDecomp 971 phWordBits = (40, 11) := by
  decide

/-- Witness 3: Concrete 24-bit multi-word multiply-accumulate carry conservation on
    realistic mantissa `(m0, m1, m2)` and verbatim `TWO_OVER_PI_24` words. -/
theorem witness_mulAccum_twoOverPi24 :
    let ws : List (Nat × Nat × Nat) :=
      [ (0xA2F983, 0x6E4E44, 0x1529FC),
        (0x6E4E44, 0x1529FC, 0x2757D1),
        (0x1529FC, 0x2757D1, 0xF534DD) ]
    let res := mulAccumLimbs phBase 0x123456 0x789ABC 0x10 ws
    res.2 * phBase ^ ws.length + evalFracLimbs phBase res.1 =
      exactWeightedSum phBase 0x123456 0x789ABC 0x10 ws ∧
    res.1.all (fun l => decide (l < phBase)) = true := by
  decide

/-- Witness 4: Centered reduction across all three regimes —
    (a) uncomplemented `f < 1/2` (`[0x400000, 0]`),
    (b) exact midpoint `f = 1/2` (`[0x800000, 0]`, giving `r = -pi/4`),
    (c) complemented `f > 1/2` (`[0xC00000, 0]`, wrapping `q0 = 3` to `q = 0`) —
    all satisfy `|r| <= pi/4`. -/
theorem witness_centered_three_regimes :
    let rLo := payneHanekCenter phHalfWord (by decide) piWitness 2 [0x400000, 0]
    let rMid := payneHanekCenter phHalfWord (by decide) piWitness 1 [0x800000, 0]
    let rHi := payneHanekCenter phHalfWord (by decide) piWitness 3 [0xC00000, 0]
    (rLo.quad = 2 ∧ rLo.neg = false ∧ QFrac.le (QFrac.abs rLo.residual) (QFrac.quarter piWitness)) ∧
    (rMid.quad = 2 ∧ rMid.neg = true ∧
      QFrac.eqv rMid.residual (QFrac.neg (QFrac.quarter piWitness)) ∧
      QFrac.le (QFrac.abs rMid.residual) (QFrac.quarter piWitness)) ∧
    (rHi.quad = 0 ∧ rHi.neg = true ∧ QFrac.le (QFrac.abs rHi.residual) (QFrac.quarter piWitness)) := by
  decide

/-- Witness 5: Concrete quadrant periodicity mod 4 across negative, zero, and positive
    quadrants, plus concrete odd/even symmetry of `sinPH` and `cosPH`. -/
theorem witness_quadrant_periodicity_and_symmetry :
    let r : QFrac := ⟨1, 4, by decide⟩
    let red : QFrac → Nat × QFrac := fun x => (3, QFrac.quarter x)
    let xPos : QFrac := ⟨7, 3, by decide⟩
    let xNeg : QFrac := QFrac.neg xPos
    trigEvalQuad (sinKernel sinCsWitness) (cosKernel cosCsWitness) (-5) r =
      trigEvalQuad (sinKernel sinCsWitness) (cosKernel cosCsWitness) 3 r ∧
    trigEvalQuad (sinKernel sinCsWitness) (cosKernel cosCsWitness) 7 r =
      trigEvalQuad (sinKernel sinCsWitness) (cosKernel cosCsWitness) 3 r ∧
    sinPH sinCsWitness cosCsWitness red xNeg =
      QFrac.neg (sinPH sinCsWitness cosCsWitness red xPos) ∧
    cosPH sinCsWitness cosCsWitness red xNeg =
      cosPH sinCsWitness cosCsWitness red xPos := by
  decide

/-! ============================================================================
    Part 9: Constructive Negative-Control Counterexamples (6 Omitted-Guard Failures)
    ============================================================================ -/

/-- Buggy reducer 1: Omits the `f >= 1/2` complement (`neg`) step, keeping `r = f * (pi/2)`. -/
def buggyNoComplement (half : Nat) (hh : 0 < half) (pi : QFrac) (fLimbs : List Nat) : QFrac :=
  let base := 2 * half
  let denom := base ^ fLimbs.length
  let fracQ : QFrac := ⟨(evalFracLimbs base fLimbs : Int), denom, Nat.pow_pos (by omega)⟩
  QFrac.mul fracQ (QFrac.half pi)

/-- **Negative Control 1 (Omitting Half-Word Complement Violates `|r| <= pi/4`)**:
    For `f = 3/4` (`[0xC00000, 0]`), omitting complement produces `r = 3*pi/8 > pi/4`,
    whereas `payneHanekCenter` satisfies `|r| <= pi/4`. -/
theorem neg_ctrl_omit_complement_violates_pi_over_4 :
    ¬ QFrac.le (QFrac.abs (buggyNoComplement phHalfWord (by decide) piWitness [0xC00000, 0]))
        (QFrac.quarter piWitness) ∧
    QFrac.le (QFrac.abs (payneHanekCenter phHalfWord (by decide) piWitness 0 [0xC00000, 0]).residual)
      (QFrac.quarter piWitness) := by
  decide

/-- Buggy reducer 2: Complements `f` to `-(1 - f)` when `f >= 1/2`, but forgets to
    increment `kFull` (`nInt` instead of `nInt + 1`). -/
def buggyNoQuadIncrement (half : Nat) (hh : 0 < half) (pi : QFrac)
    (nInt : Nat) (fLimbs : List Nat) : Nat × QFrac :=
  let res := payneHanekCenter half hh pi nInt fLimbs
  (nInt, res.residual)

/-- **Negative Control 2 (Omitting Quadrant Increment Breaks Reconstruction)**:
    For `nInt = 0`, `f = 3/4` (`[0xC00000, 0]`), keeping `k = 0` yields `0*(pi/2) + (-pi/8) = -pi/8 ≠ 3*pi/8`,
    whereas `payneHanekCenter` reconstructs `1*(pi/2) + (-pi/8) = 3*pi/8` exactly. -/
theorem neg_ctrl_omit_quad_increment_breaks_reconstruction :
    let D := phBase ^ 2
    let fLimbs := [0xC00000, 0]
    let xExact := QFrac.mul ⟨(evalFracLimbs phBase fLimbs : Int), D, by decide⟩
                    (QFrac.half piWitness)
    let (kBad, rBad) := buggyNoQuadIncrement phHalfWord (by decide) piWitness 0 fLimbs
    let resGood := payneHanekCenter phHalfWord (by decide) piWitness 0 fLimbs
    ¬ QFrac.eqv (QFrac.add (QFrac.mul (QFrac.ofNat kBad) (QFrac.half piWitness)) rBad) xExact ∧
    QFrac.eqv (QFrac.add (QFrac.mul (QFrac.ofNat resGood.kFull) (QFrac.half piWitness))
      resGood.residual) xExact := by
  decide

/-- **Negative Control 3 (Omitting `&&& 3` Mod-4 Mask Mis-Dispatches `q = 4`)**:
    When `q0 = 3` and `neg = true`, unmasked `q = 4` has `q >= 2` true in
    `trigEvalQuadBitwise`, erroneously negating `+sin(r)` into `-sin(r)`! -/
theorem neg_ctrl_omit_mod4_mask_flips_sign :
    let r : QFrac := ⟨1, 4, by decide⟩
    let qUnmasked : Nat := 3 + 1
    let qMasked : Nat := (3 + 1) &&& 3
    trigEvalQuadBitwise (sinKernel sinCsWitness) (cosKernel cosCsWitness) qUnmasked r ≠
      trigEvalQuad (sinKernel sinCsWitness) (cosKernel cosCsWitness) (qUnmasked : Int) r ∧
    trigEvalQuadBitwise (sinKernel sinCsWitness) (cosKernel cosCsWitness) qMasked r =
      trigEvalQuad (sinKernel sinCsWitness) (cosKernel cosCsWitness) (qUnmasked : Int) r := by
  decide

/-- Buggy shift decomposition using truncating division `Int.tdiv p wb` for negative `p`. -/
def buggyTruncShiftDecomp (p : Int) (wb : Nat) : Int × Int :=
  let wbi : Int := (wb : Int)
  let qs := Int.tdiv p wbi
  (qs, p - wbi * qs)

/-- **Negative Control 4 (Truncating Division on Negative `p` Yields Negative Shift `rs < 0`)**:
    For `p = -1, wb = 24`, truncating division produces `rs = -1 < 0`, violating `0 <= rs < wb`,
    whereas `phShiftDecomp (-1) 24` produces `(-1, 23)` with `0 <= 23 < 24`. -/
theorem neg_ctrl_trunc_div_negative_shift :
    (buggyTruncShiftDecomp (-1) phWordBits).2 < 0 ∧
    0 ≤ (phShiftDecomp (-1) phWordBits).2 ∧
    (phShiftDecomp (-1) phWordBits).2 < (phWordBits : Int) := by
  decide

/-- Buggy sine omitting sign negation for `x < 0` and buggy cosine erroneously negating for `x < 0`. -/
def buggySinNoNeg (sinCs cosCs : List QFrac) (reduceMag : QFrac → Nat × QFrac) (x : QFrac) : QFrac :=
  if x.num = 0 then QFrac.zero
  else
    let (q, r) := reduceMag (QFrac.abs x)
    trigEvalQuad (sinKernel sinCs) (cosKernel cosCs) ((q &&& 3 : Nat) : Int) r

def buggyCosWithNeg (sinCs cosCs : List QFrac) (reduceMag : QFrac → Nat × QFrac) (x : QFrac) : QFrac :=
  if x.num = 0 then QFrac.one
  else
    let (q, r) := reduceMag (QFrac.abs x)
    let v := trigEvalQuad (sinKernel sinCs) (cosKernel cosCs) (((q + 1) &&& 3 : Nat) : Int) r
    if x.num < 0 then QFrac.neg v else v

/-- **Negative Control 5 (Omitting `sin` Negation or Adding `cos` Negation Breaks Parity)**:
    Concrete witness `x = 1/4` shows `buggySinNoNeg (-x) ≠ -buggySinNoNeg x` and
    `buggyCosWithNeg (-x) ≠ buggyCosWithNeg x`. -/
theorem neg_ctrl_sign_symmetry_violations :
    let red : QFrac → Nat × QFrac := fun x => (0, x)
    let x : QFrac := ⟨1, 4, by decide⟩
    buggySinNoNeg sinCsWitness cosCsWitness red (QFrac.neg x) ≠
      QFrac.neg (buggySinNoNeg sinCsWitness cosCsWitness red x) ∧
    buggyCosWithNeg sinCsWitness cosCsWitness red (QFrac.neg x) ≠
      buggyCosWithNeg sinCsWitness cosCsWitness red x := by
  decide

/-- **Negative Control 6 (Single-Word Truncation Loses Lower-Limb Carry Into Integer Quadrant)**:
    Concrete 2-limb witness `ws = [(0x555555, 0, 0), (0x600000, 0, 0)]`, `m0 = 3` vs truncated
    `[(0x555555, 0, 0)]` shows carry-in from limb 1 (`3 * 0x600000 = 0x1200000`) overflows
    limb 0 (`3 * 0x555555 + 1 = 0x1000000`) and changes the quadrant carry from `0` to `1`. -/
theorem neg_ctrl_single_limb_truncation_misses_carry :
    let fullCarry := (mulAccumLimbs phBase 3 0 0 [(0x555555, 0, 0), (0x600000, 0, 0)]).2
    let truncCarry := (mulAccumLimbs phBase 3 0 0 [(0x555555, 0, 0)]).2
    fullCarry = 1 ∧ truncCarry = 0 ∧ fullCarry ≠ truncCarry := by
  decide

/-! ============================================================================
    Part 10: Zero-Trust Kernel Axiom Audit (`#print axioms` on EVERY Theorem)
    ============================================================================ -/

#print axioms QFrac.neg_neg
#print axioms QFrac.mul_neg_neg
#print axioms QFrac.abs_neg
#print axioms QFrac.abs_le_iff
#print axioms sinKernel_odd
#print axioms cosKernel_even
#print axioms sinKernel_zero
#print axioms cosKernel_zero
#print axioms evalFracLimbs_lt_pow
#print axioms evalFracLimbs_eq_zero_iff
#print axioms evalFracLimbs_ge_half_iff
#print axioms complementLimbsAux_length
#print axioms complementLimbsAux_borrow_le_one
#print axioms complementLimbsAux_wf
#print axioms complementLimbsAux_sum
#print axioms complementLimbsAux_borrow_eq_one_of_pos
#print axioms complementLimbsAux_half_bound
#print axioms mulAccumLimbs_length
#print axioms mulAccumLimbs_wf
#print axioms mulAccumLimbs_sound
#print axioms phShiftDecomp_sound
#print axioms shiftExtractLimb_lt_base
#print axioms land_three_eq_mod_four
#print axioms land_one_eq_mod_two
#print axioms payneHanekCenter_quad_mod4
#print axioms payneHanekCenter_magLimbs_wf
#print axioms payneHanekCenter_exact_grid
#print axioms payneHanekCenter_residual_bound
#print axioms payneHanekCenter_reconstruction
#print axioms payneHanekCenter_add_four_mul
#print axioms trigEvalQuadBitwise_eq
#print axioms trigEvalQuad_emod4
#print axioms trigEvalQuad_add_four
#print axioms trigEvalQuad_add_four_mul
#print axioms trigEvalQuad_add_two
#print axioms trigEvalQuad_neg_sin
#print axioms trigEvalQuad_neg_cos
#print axioms sinPH_odd
#print axioms cosPH_even
#print axioms sin_cos_signed_reduction_equiv
#print axioms codex_l2_payne_hanek_range_reduce_sound
#print axioms witness_twoOverPi24_canonical
#print axioms witness_phShiftDecomp_extremes
#print axioms witness_mulAccum_twoOverPi24
#print axioms witness_centered_three_regimes
#print axioms witness_quadrant_periodicity_and_symmetry
#print axioms neg_ctrl_omit_complement_violates_pi_over_4
#print axioms neg_ctrl_omit_quad_increment_breaks_reconstruction
#print axioms neg_ctrl_omit_mod4_mask_flips_sign
#print axioms neg_ctrl_trunc_div_negative_shift
#print axioms neg_ctrl_sign_symmetry_violations
#print axioms neg_ctrl_single_limb_truncation_misses_carry

end ZedVerify.CodexL2PayneHanekRangeReduceSound
