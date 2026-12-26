/-!
# Kintex-7 Arbitrary-Width `CARRY4` Ripple-Carry Addition Equivalence

Standalone zero-trust Lean 4 formalization (`Init` only, no Mathlib, zero axioms)
proving exact bit-level equivalence between Xilinx 7-Series Kintex-7 `k`-bit
`CARRY4` ripple-carry addition over `int[0..=2^k - 1]` (including `k = 3` for
`int[0..=7]`) and modular arithmetic `(a + b) % 2^k` without widening to 64 bits.
-/

namespace ZedK7ArbWidthCarry4

/-- Convert a Boolean logic level to its `{0, 1}` natural-number value. -/
def boolNat (b : Bool) : Nat := if b then 1 else 0

/-- Extract bit `i` (0-indexed from LSB) of natural number `x`. -/
def bitAt (x i : Nat) : Bool := (x / 2 ^ i) % 2 == 1

/-- Single Kintex-7 `CARRY4` bit lane (`XORCY` sum + `MUXCY` carry-out). -/
def carry4Lane (s di cin : Bool) : Bool × Bool := (xor s cin, if s then cin else di)

/-- Pin-level outputs `O[3:0]` and `CO[3:0]` of one Kintex-7 `CARRY4` primitive. -/
structure Carry4Out where
  o0 : Bool
  o1 : Bool
  o2 : Bool
  o3 : Bool
  co0 : Bool
  co1 : Bool
  co2 : Bool
  co3 : Bool
  deriving Repr, DecidableEq

/-- Exact pin-level evaluation of one Xilinx 7-Series `CARRY4` primitive. -/
def evalCarry4
    (s0 s1 s2 s3 di0 di1 di2 di3 ci cyinit : Bool) (usesCyinit : Bool) : Carry4Out :=
  let c0 := if usesCyinit then cyinit else ci
  let (o0, co0) := carry4Lane s0 di0 c0
  let (o1, co1) := carry4Lane s1 di1 co0
  let (o2, co2) := carry4Lane s2 di2 co1
  let (o3, co3) := carry4Lane s3 di3 co2
  { o0, o1, o2, o3, co0, co1, co2, co3 }

/-- Unsigned 4-bit value reconstructed from `O[3:0]`. -/
def nibbleVal (b0 b1 b2 b3 : Bool) : Nat :=
  boolNat b0 + 2 * boolNat b1 + 4 * boolNat b2 + 8 * boolNat b3

/-- Unsigned value of the active low `r` (`r ≤ 4`) output bits of a `CARRY4` slice. -/
def topSliceSum (r : Nat) (out : Carry4Out) : Nat :=
  match r with
  | 0 => 0
  | 1 => boolNat out.o0
  | 2 => boolNat out.o0 + 2 * boolNat out.o1
  | 3 => boolNat out.o0 + 2 * boolNat out.o1 + 4 * boolNat out.o2
  | _ => nibbleVal out.o0 out.o1 out.o2 out.o3

/-- Carry-out tap `CO[r - 1]` for a top `CARRY4` slice with `r` active lanes (`r ∈ 1..4`). -/
def topSliceCout (r : Nat) (cin : Bool) (out : Carry4Out) : Bool :=
  match r with
  | 0 => cin
  | 1 => out.co0
  | 2 => out.co1
  | 3 => out.co2
  | _ => out.co3

/-- Minimal number of vertical `CARRY4` primitives needed for `k` bits: `ceil(k / 4)`. -/
def minCarry4Count (k : Nat) : Nat := (k + 3) / 4

/-- Full 4-lane `CARRY4` addition slice at bit offset `base`. -/
def carry4AddSlice (a b base : Nat) (cin usesCyinit : Bool) : Carry4Out :=
  evalCarry4
    (xor (bitAt a base) (bitAt b base)) (xor (bitAt a (base + 1)) (bitAt b (base + 1)))
    (xor (bitAt a (base + 2)) (bitAt b (base + 2))) (xor (bitAt a (base + 3)) (bitAt b (base + 3)))
    (bitAt a base) (bitAt a (base + 1)) (bitAt a (base + 2)) (bitAt a (base + 3))
    cin cin usesCyinit

/-- Partial top `CARRY4` slice with `r` active lanes (`1 ≤ r ≤ 3`) and arbitrary unused lanes. -/
def carry4TopSlice
    (a b base r : Nat) (cin usesCyinit : Bool) (unusedS unusedDI : Nat → Bool) : Carry4Out :=
  let laneS (j : Nat) : Bool :=
    if j < r then xor (bitAt a (base + j)) (bitAt b (base + j)) else unusedS (base + j)
  let laneD (j : Nat) : Bool :=
    if j < r then bitAt a (base + j) else unusedDI (base + j)
  evalCarry4 (laneS 0) (laneS 1) (laneS 2) (laneS 3)
    (laneD 0) (laneD 1) (laneD 2) (laneD 3) cin cin usesCyinit

/-- Evaluate `n` full cascaded `CARRY4` primitives covering bits `0 .. 4*n - 1`. -/
def carry4FullChain (n a b : Nat) (cin : Bool) : Nat × Bool :=
  match n with
  | 0 => (0, cin)
  | m + 1 =>
    let (sumLo, cMid) := carry4FullChain m a b cin
    let out := carry4AddSlice a b (4 * m) cMid (m == 0)
    (sumLo + 2 ^ (4 * m) * nibbleVal out.o0 out.o1 out.o2 out.o3, out.co3)

/-- Exact `k`-bit Kintex-7 `CARRY4` ripple-carry addition using `ceil(k / 4)` primitives.
Unused lanes above bit `k - 1` in the top `CARRY4` slice take arbitrary `unusedS`/`unusedDI`. -/
def carry4ArbAdd (k a b : Nat) (cin : Bool) (unusedS unusedDI : Nat → Bool) : Nat × Bool :=
  let q := k / 4
  let r := k % 4
  let (sumLo, cMid) := carry4FullChain q a b cin
  if r == 0 then (sumLo, cMid)
  else
    let out := carry4TopSlice a b (4 * q) r cMid (q == 0) unusedS unusedDI
    (sumLo + 2 ^ (4 * q) * topSliceSum r out, topSliceCout r cMid out)

/-- Low `r` bits (`r < 4`) of `x` starting at bit offset `base`. -/
def lowRBits (x base r : Nat) : Nat :=
  match r with
  | 0 => 0
  | 1 => boolNat (bitAt x base)
  | 2 => boolNat (bitAt x base) + 2 * boolNat (bitAt x (base + 1))
  | _ => boolNat (bitAt x base) + 2 * boolNat (bitAt x (base + 1)) +
           4 * boolNat (bitAt x (base + 2))

/-! ### Bit-level arithmetic lemmas -/

theorem boolNat_le_one (b : Bool) : boolNat b ≤ 1 := by cases b <;> decide

theorem bitAt_boolNat (x i : Nat) : boolNat (bitAt x i) = (x / 2 ^ i) % 2 := by
  unfold bitAt boolNat
  have h : (x / 2 ^ i) % 2 = 0 ∨ (x / 2 ^ i) % 2 = 1 := by omega
  rcases h with h0 | h1 <;> simp [*]

theorem mod_mul_two (x d : Nat) (hd : 0 < d) : x % (d * 2) = x % d + d * ((x / d) % 2) := by
  have h1 : x = d * (x / d) + x % d := (Nat.div_add_mod x d).symm
  have h2 : x / d = 2 * (x / d / 2) + (x / d) % 2 := (Nat.div_add_mod (x / d) 2).symm
  have hlt1 : x % d < d := Nat.mod_lt x hd
  have hlt2 : (x / d) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hbound : x % d + d * ((x / d) % 2) < d * 2 := by
    have : d * ((x / d) % 2) ≤ d * 1 := Nat.mul_le_mul_left d (by omega)
    omega
  have hdecomp : x = (d * 2) * (x / d / 2) + (x % d + d * ((x / d) % 2)) := by
    calc x = d * (2 * (x / d / 2) + (x / d) % 2) + x % d := by rw [← h2]; exact h1
      _ = d * (2 * (x / d / 2)) + d * ((x / d) % 2) + x % d := by rw [Nat.mul_add]
      _ = (d * 2) * (x / d / 2) + (x % d + d * ((x / d) % 2)) := by rw [← Nat.mul_assoc]; omega
  calc x % (d * 2) = ((d * 2) * (x / d / 2) + (x % d + d * ((x / d) % 2))) % (d * 2) :=
        congrArg (· % (d * 2)) hdecomp
    _ = (x % d + d * ((x / d) % 2)) % (d * 2) := Nat.mul_add_mod _ _ _
    _ = x % d + d * ((x / d) % 2) := Nat.mod_eq_of_lt hbound

theorem mod_pow_split (x base : Nat) :
    x % 2 ^ (base + 1) = x % 2 ^ base + 2 ^ base * boolNat (bitAt x base) := by
  rw [bitAt_boolNat, Nat.pow_succ]
  exact mod_mul_two x (2 ^ base) (Nat.two_pow_pos base)

theorem mod_pow_step4 (x base : Nat) :
    x % 2 ^ (base + 4) = x % 2 ^ base + 2 ^ base *
      nibbleVal (bitAt x base) (bitAt x (base + 1)) (bitAt x (base + 2)) (bitAt x (base + 3)) := by
  have h1 := mod_pow_split x base
  have h2 := mod_pow_split x (base + 1)
  have h3 := mod_pow_split x (base + 2)
  have h4 := mod_pow_split x (base + 3)
  have p1 : 2 ^ (base + 1) = 2 ^ base * 2 := Nat.pow_succ 2 base
  have p2 : 2 ^ (base + 2) = 2 ^ base * 4 := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  have p3 : 2 ^ (base + 3) = 2 ^ base * 8 := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega
  unfold nibbleVal; rw [h4, h3, h2, h1, p1, p2, p3]; simp only [Nat.mul_add, Nat.mul_assoc]; omega

theorem mod_pow_step_r (x base r : Nat) (hr : r < 4) :
    x % 2 ^ (base + r) = x % 2 ^ base + 2 ^ base * lowRBits x base r := by
  have h1 := mod_pow_split x base
  have h2 := mod_pow_split x (base + 1)
  have h3 := mod_pow_split x (base + 2)
  have p1 : 2 ^ (base + 1) = 2 ^ base * 2 := Nat.pow_succ 2 base
  have p2 : 2 ^ (base + 2) = 2 ^ base * 4 := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  match r with
  | 0 => simp [lowRBits]
  | 1 => simpa [lowRBits] using h1
  | 2 => simp only [lowRBits]; rw [h2, h1, p1]; simp only [Nat.mul_add, Nat.mul_assoc]; omega
  | 3 => simp only [lowRBits]; rw [h3, h2, h1, p1, p2]; simp only [Nat.mul_add, Nat.mul_assoc]; omega
  | n + 4 => omega

/-! ### Single-lane and single-primitive `CARRY4` soundness -/

theorem carry4Lane_add_exact (a b cin : Bool) :
    boolNat (carry4Lane (xor a b) a cin).1 + 2 * boolNat (carry4Lane (xor a b) a cin).2 =
      boolNat a + boolNat b + boolNat cin := by
  cases a <;> cases b <;> cases cin <;> decide

theorem carry4Lane_muxcy_maj (a b cin : Bool) :
    (carry4Lane (xor a b) a cin).2 = ((a && b) || (a && cin) || (b && cin)) := by
  cases a <;> cases b <;> cases cin <;> decide

theorem carry4Lane_diB_eq_diA (a b cin : Bool) :
    carry4Lane (xor a b) b cin = carry4Lane (xor a b) a cin := by
  cases a <;> cases b <;> cases cin <;> decide

theorem nibbleVal_lt_16 (b0 b1 b2 b3 : Bool) : nibbleVal b0 b1 b2 b3 < 16 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem evalCarry4_add_exact_4 (a0 a1 a2 a3 b0 b1 b2 b3 c0 u : Bool) :
    let out := evalCarry4 (xor a0 b0) (xor a1 b1) (xor a2 b2) (xor a3 b3) a0 a1 a2 a3 c0 c0 u
    nibbleVal out.o0 out.o1 out.o2 out.o3 + 16 * boolNat out.co3 =
      nibbleVal a0 a1 a2 a3 + nibbleVal b0 b1 b2 b3 + boolNat c0 := by
  have hu : (if u then c0 else c0) = c0 := by cases u <;> rfl
  simp only [evalCarry4, hu, nibbleVal]
  have h0 := carry4Lane_add_exact a0 b0 c0
  have h1 := carry4Lane_add_exact a1 b1 (carry4Lane (xor a0 b0) a0 c0).2
  have h2 := carry4Lane_add_exact a2 b2
    (carry4Lane (xor a1 b1) a1 (carry4Lane (xor a0 b0) a0 c0).2).2
  have h3 := carry4Lane_add_exact a3 b3
    (carry4Lane (xor a2 b2) a2 (carry4Lane (xor a1 b1) a1 (carry4Lane (xor a0 b0) a0 c0).2).2).2
  omega

theorem carry4TopSlice_exact
    (a b base r : Nat) (hr1 : 1 ≤ r) (hr4 : r < 4)
    (c0 u : Bool) (unusedS unusedDI : Nat → Bool) :
    let out := carry4TopSlice a b base r c0 u unusedS unusedDI
    topSliceSum r out + 2 ^ r * boolNat (topSliceCout r c0 out) =
      lowRBits a base r + lowRBits b base r + boolNat c0 := by
  have h0 := carry4Lane_add_exact (bitAt a base) (bitAt b base) c0
  have h1 := carry4Lane_add_exact (bitAt a (base + 1)) (bitAt b (base + 1))
    (carry4Lane (xor (bitAt a base) (bitAt b base)) (bitAt a base) c0).2
  have h2 := carry4Lane_add_exact (bitAt a (base + 2)) (bitAt b (base + 2))
    (carry4Lane (xor (bitAt a (base + 1)) (bitAt b (base + 1))) (bitAt a (base + 1))
      (carry4Lane (xor (bitAt a base) (bitAt b base)) (bitAt a base) c0).2).2
  match r with
  | 0 => omega
  | 1 => simp [carry4TopSlice, evalCarry4, topSliceSum, topSliceCout, lowRBits]; omega
  | 2 => simp [carry4TopSlice, evalCarry4, topSliceSum, topSliceCout, lowRBits]; omega
  | 3 => simp [carry4TopSlice, evalCarry4, topSliceSum, topSliceCout, lowRBits]; omega
  | n + 4 => omega

theorem topSliceSum_lt_pow (r : Nat) (hr : r < 4) (out : Carry4Out) :
    topSliceSum r out < 2 ^ r := by
  have h0 := boolNat_le_one out.o0
  have h1 := boolNat_le_one out.o1
  have h2 := boolNat_le_one out.o2
  match r with
  | 0 => simp [topSliceSum]
  | 1 => simp [topSliceSum]; omega
  | 2 => simp [topSliceSum]; omega
  | 3 => simp [topSliceSum]; omega
  | n + 4 => omega

/-! ### Arbitrary-width `k`-bit `CARRY4` chain equivalence -/

theorem carry4FullChain_lt (n a b : Nat) (cin : Bool) :
    (carry4FullChain n a b cin).1 < 2 ^ (4 * n) := by
  induction n with
  | zero => simp [carry4FullChain]
  | succ m ih =>
    simp only [carry4FullChain]
    let out := carry4AddSlice a b (4 * m) (carry4FullChain m a b cin).2 (m == 0)
    have hnib := nibbleVal_lt_16 out.o0 out.o1 out.o2 out.o3
    have hpow : 2 ^ (4 * (m + 1)) = 2 ^ (4 * m) * 16 := by
      have : 4 * (m + 1) = 4 * m + 4 := by omega
      rw [this, Nat.pow_add]
    rw [hpow]
    have h1 : 2 ^ (4 * m) * nibbleVal out.o0 out.o1 out.o2 out.o3 ≤ 2 ^ (4 * m) * 15 :=
      Nat.mul_le_mul_left _ (by omega)
    change (carry4FullChain m a b cin).1 +
        2 ^ (4 * m) * nibbleVal out.o0 out.o1 out.o2 out.o3 < 2 ^ (4 * m) * 16
    omega

theorem carry4FullChain_exact (n a b : Nat) (cin : Bool) :
    (carry4FullChain n a b cin).1 + 2 ^ (4 * n) * boolNat (carry4FullChain n a b cin).2 =
      a % 2 ^ (4 * n) + b % 2 ^ (4 * n) + boolNat cin := by
  induction n with
  | zero => simp [carry4FullChain, Nat.mod_one]
  | succ m ih =>
    simp only [carry4FullChain]
    let out := carry4AddSlice a b (4 * m) (carry4FullChain m a b cin).2 (m == 0)
    have h4 : nibbleVal out.o0 out.o1 out.o2 out.o3 + 16 * boolNat out.co3 =
        nibbleVal (bitAt a (4 * m)) (bitAt a (4 * m + 1))
          (bitAt a (4 * m + 2)) (bitAt a (4 * m + 3)) +
        nibbleVal (bitAt b (4 * m)) (bitAt b (4 * m + 1))
          (bitAt b (4 * m + 2)) (bitAt b (4 * m + 3)) +
        boolNat (carry4FullChain m a b cin).2 := evalCarry4_add_exact_4 _ _ _ _ _ _ _ _ _ _
    have h4m : 4 * (m + 1) = 4 * m + 4 := by omega
    have ha := mod_pow_step4 a (4 * m)
    have hb := mod_pow_step4 b (4 * m)
    have hpow : 2 ^ (4 * m + 4) = 2 ^ (4 * m) * 16 := Nat.pow_add 2 (4 * m) 4
    rw [h4m, ha, hb, hpow]
    have hscaled := congrArg (2 ^ (4 * m) * ·) h4
    simp only [Nat.mul_add] at hscaled
    change (carry4FullChain m a b cin).1 +
        2 ^ (4 * m) * nibbleVal out.o0 out.o1 out.o2 out.o3 +
        2 ^ (4 * m) * 16 * boolNat out.co3 = _
    rw [Nat.mul_assoc]; omega

theorem carry4ArbAdd_lt (k a b : Nat) (cin : Bool) (unusedS unusedDI : Nat → Bool) :
    (carry4ArbAdd k a b cin unusedS unusedDI).1 < 2 ^ k := by
  unfold carry4ArbAdd
  have hdiv : 4 * (k / 4) + k % 4 = k := Nat.div_add_mod k 4
  have hrem : k % 4 < 4 := Nat.mod_lt k (by decide)
  by_cases hr0 : k % 4 = 0
  · simp only [hr0, beq_self_eq_true, ↓reduceIte]
    have hpow : 2 ^ (4 * (k / 4)) = 2 ^ k := congrArg (2 ^ ·) (by omega)
    rw [← hpow]; exact carry4FullChain_lt (k / 4) a b cin
  · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte]
    have hlo := carry4FullChain_lt (k / 4) a b cin
    let out := carry4TopSlice a b (4 * (k / 4)) (k % 4)
      (carry4FullChain (k / 4) a b cin).2 (k / 4 == 0) unusedS unusedDI
    have htop := topSliceSum_lt_pow (k % 4) hrem out
    have hpow : 2 ^ k = 2 ^ (4 * (k / 4)) * 2 ^ (k % 4) := by
      calc 2 ^ k = 2 ^ (4 * (k / 4) + k % 4) := by rw [hdiv]
        _ = 2 ^ (4 * (k / 4)) * 2 ^ (k % 4) := Nat.pow_add 2 _ _
    rw [hpow]
    have hmul : 2 ^ (4 * (k / 4)) * (topSliceSum (k % 4) out + 1) ≤
        2 ^ (4 * (k / 4)) * 2 ^ (k % 4) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    change (carry4FullChain (k / 4) a b cin).1 + 2 ^ (4 * (k / 4)) * topSliceSum (k % 4) out < _
    omega

theorem carry4ArbAdd_full_exact
    (k a b : Nat) (cin : Bool) (unusedS unusedDI : Nat → Bool) :
    (carry4ArbAdd k a b cin unusedS unusedDI).1 +
        2 ^ k * boolNat (carry4ArbAdd k a b cin unusedS unusedDI).2 =
      a % 2 ^ k + b % 2 ^ k + boolNat cin := by
  unfold carry4ArbAdd
  have hdiv : 4 * (k / 4) + k % 4 = k := Nat.div_add_mod k 4
  have hrem : k % 4 < 4 := Nat.mod_lt k (by decide)
  by_cases hr0 : k % 4 = 0
  · simp only [hr0, beq_self_eq_true, ↓reduceIte]
    have hpow : 2 ^ (4 * (k / 4)) = 2 ^ k := congrArg (2 ^ ·) (by omega)
    rw [← hpow]; exact carry4FullChain_exact (k / 4) a b cin
  · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte]
    have hlo := carry4FullChain_exact (k / 4) a b cin
    have ha := mod_pow_step_r a (4 * (k / 4)) (k % 4) hrem
    have hb := mod_pow_step_r b (4 * (k / 4)) (k % 4) hrem
    have htop := carry4TopSlice_exact a b (4 * (k / 4)) (k % 4) (by omega) hrem
      (carry4FullChain (k / 4) a b cin).2 (k / 4 == 0) unusedS unusedDI
    have hpow : 2 ^ k = 2 ^ (4 * (k / 4)) * 2 ^ (k % 4) := by
      calc 2 ^ k = 2 ^ (4 * (k / 4) + k % 4) := by rw [hdiv]
        _ = 2 ^ (4 * (k / 4)) * 2 ^ (k % 4) := Nat.pow_add 2 _ _
    have ha' : a % 2 ^ k =
        a % 2 ^ (4 * (k / 4)) + 2 ^ (4 * (k / 4)) * lowRBits a (4 * (k / 4)) (k % 4) := by
      simpa [hdiv] using ha
    have hb' : b % 2 ^ k =
        b % 2 ^ (4 * (k / 4)) + 2 ^ (4 * (k / 4)) * lowRBits b (4 * (k / 4)) (k % 4) := by
      simpa [hdiv] using hb
    rw [ha', hb', hpow, Nat.mul_assoc]
    have hscaled := congrArg (2 ^ (4 * (k / 4)) * ·) htop
    simp only [Nat.mul_add] at hscaled; omega

/-- Main Theorem: Exact `k`-bit `CARRY4` ripple-carry sum equals `(a + b + cin) % 2^k`
for every bitwidth `k` and arbitrary unused top-lane wiring, without widening to 64 bits. -/
theorem carry4ArbAdd_mod_equiv_cin
    (k a b : Nat) (cin : Bool) (unusedS unusedDI : Nat → Bool) :
    (carry4ArbAdd k a b cin unusedS unusedDI).1 = (a + b + boolNat cin) % 2 ^ k := by
  have hex := carry4ArbAdd_full_exact k a b cin unusedS unusedDI
  have hlt := carry4ArbAdd_lt k a b cin unusedS unusedDI
  have hmod := congrArg (· % 2 ^ k) hex
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt] at hmod
  rw [hmod]; simp [Nat.add_mod]

/-- Main Theorem (`cin = false`): `k`-bit `CARRY4` addition equals `(a + b) % 2^k`. -/
theorem carry4ArbAdd_mod_equiv (k a b : Nat) (unusedS unusedDI : Nat → Bool) :
    (carry4ArbAdd k a b false unusedS unusedDI).1 = (a + b) % 2 ^ k := by
  simpa [boolNat] using carry4ArbAdd_mod_equiv_cin k a b false unusedS unusedDI

/-- Exact `k`-bit carry-out theorem: `CO` equals `((a % 2^k) + (b % 2^k) + cin) / 2^k`. -/
theorem carry4ArbAdd_cout_exact
    (k a b : Nat) (cin : Bool) (unusedS unusedDI : Nat → Bool) :
    boolNat (carry4ArbAdd k a b cin unusedS unusedDI).2 =
      (a % 2 ^ k + b % 2 ^ k + boolNat cin) / 2 ^ k := by
  have hex := carry4ArbAdd_full_exact k a b cin unusedS unusedDI
  have hlt := carry4ArbAdd_lt k a b cin unusedS unusedDI
  have hdiv := congrArg (· / 2 ^ k) hex
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlt, Nat.zero_add] at hdiv
  exact hdiv

/-- Exact equivalence for bounded Zed `int[0..=2^k - 1]` operands: sum is `(a + b) % 2^k`
and carry-out indicates wrap-around (`2^k ≤ a + b`), with no 64-bit widening. -/
theorem carry4ArbAdd_in_range_equiv
    (k a b : Nat) (ha : a < 2 ^ k) (hb : b < 2 ^ k) (unusedS unusedDI : Nat → Bool) :
    (carry4ArbAdd k a b false unusedS unusedDI).1 = (a + b) % 2 ^ k ∧
    (carry4ArbAdd k a b false unusedS unusedDI).2 = decide (2 ^ k ≤ a + b) := by
  refine ⟨carry4ArbAdd_mod_equiv k a b unusedS unusedDI, ?_⟩
  have hcout := carry4ArbAdd_cout_exact k a b false unusedS unusedDI
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hcout
  simp only [boolNat, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcout
  by_cases hge : 2 ^ k ≤ a + b
  · have hq : (a + b) / 2 ^ k = 1 := by
      have hpos := Nat.two_pow_pos k
      have hle1 : 1 ≤ (a + b) / 2 ^ k := (Nat.le_div_iff_mul_le hpos).2 (by omega)
      have hlt2 : (a + b) / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
      omega
    rw [hq] at hcout
    cases hc : (carry4ArbAdd k a b false unusedS unusedDI).2 <;> simp [hc, hge] at hcout ⊢
  · have hq : (a + b) / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
    rw [hq] at hcout
    cases hc : (carry4ArbAdd k a b false unusedS unusedDI).2 <;> simp [hc, hge] at hcout ⊢

/-- Unused top-lane don't-care invariance: arbitrary `S`/`DI` on unused lanes cannot
affect either the `k`-bit sum or the `k`-bit carry-out. -/
theorem carry4ArbAdd_unused_lane_invariant
    (k a b : Nat) (cin : Bool) (uS1 uD1 uS2 uD2 : Nat → Bool) :
    carry4ArbAdd k a b cin uS1 uD1 = carry4ArbAdd k a b cin uS2 uD2 := by
  apply Prod.ext
  · rw [carry4ArbAdd_mod_equiv_cin, carry4ArbAdd_mod_equiv_cin]
  · have h1 := carry4ArbAdd_cout_exact k a b cin uS1 uD1
    have h2 := carry4ArbAdd_cout_exact k a b cin uS2 uD2
    have hEq : boolNat (carry4ArbAdd k a b cin uS1 uD1).2 =
        boolNat (carry4ArbAdd k a b cin uS2 uD2).2 := by omega
    cases c1 : (carry4ArbAdd k a b cin uS1 uD1).2 <;>
    cases c2 : (carry4ArbAdd k a b cin uS2 uD2).2 <;> simp [boolNat, c1, c2] at hEq ⊢

/-- Minimal `CARRY4` count theorem: `ceil(k / 4)` primitives cover `k` bits tightly. -/
theorem minCarry4Count_minimal (k : Nat) (hk : 1 ≤ k) :
    k ≤ 4 * minCarry4Count k ∧ 4 * (minCarry4Count k - 1) < k := by
  unfold minCarry4Count; omega

/-- Concrete specialization for `k = 3` (`int[0..=7]`): 1 `CARRY4` primitive (vs. 16 for
64-bit widening) computes exact `(a + b) % 8` and overflow flag for all `a, b ≤ 7`. -/
theorem carry4_k3_int0_7_equiv
    (a b : Nat) (ha : a ≤ 7) (hb : b ≤ 7) (unusedS unusedDI : Nat → Bool) :
    minCarry4Count 3 = 1 ∧
    (carry4ArbAdd 3 a b false unusedS unusedDI).1 = (a + b) % 8 ∧
    (carry4ArbAdd 3 a b false unusedS unusedDI).2 = decide (8 ≤ a + b) := by
  have h := carry4ArbAdd_in_range_equiv 3 a b (by omega) (by omega) unusedS unusedDI
  exact ⟨rfl, h.1, h.2⟩

/-! ### Negative-control counterexample theorems -/

/-- Broken 5-bit adder that drops the `CO[3] → CI` carry cascade between slice 0 and slice 1. -/
def brokenDroppedCarryAdd5 (a b : Nat) : Nat :=
  let (sumLo, _) := carry4FullChain 1 a b false
  let out1 := evalCarry4 (xor (bitAt a 4) (bitAt b 4)) false false false
    (bitAt a 4) false false false false false false
  sumLo + 16 * topSliceSum 1 out1

/-- Negative control 1: Dropping `CO[3] → CI` between `CARRY4` slices fails on `k = 5`
(`15 + 1 = 16`, but the broken chain outputs `0`). -/
theorem neg_ctrl_dropped_carry_between_slices :
    brokenDroppedCarryAdd5 15 1 ≠ (15 + 1) % 2 ^ 5 := by decide

/-- Broken 3-bit `CARRY4` slice that wires `DI[j] = false` instead of `bitAt a j`. -/
def brokenConstZeroDiAdd3 (a b : Nat) : Nat :=
  let out := evalCarry4
    (xor (bitAt a 0) (bitAt b 0)) (xor (bitAt a 1) (bitAt b 1))
    (xor (bitAt a 2) (bitAt b 2)) false false false false false false false true
  topSliceSum 3 out

/-- Negative control 2: Wiring `DI[j] = false` breaks carry generation on `k = 3`
(`1 + 1 = 2`, but the broken slice outputs `0`). -/
theorem neg_ctrl_wrong_di_const0 :
    brokenConstZeroDiAdd3 1 1 ≠ (1 + 1) % 2 ^ 3 := by decide

/-- Negative control 3: Unnarrowed 64-bit `CARRY4` addition diverges from `int[0..=7]`
(`k = 3`) modular semantics on `a = 5, b = 4` (`9 ≠ 1`). -/
theorem neg_ctrl_64bit_widening_diverges_k3 :
    (carry4ArbAdd 64 5 4 false (fun _ => false) (fun _ => false)).1 ≠ (5 + 4) % 2 ^ 3 := by
  rw [carry4ArbAdd_mod_equiv]; decide

end ZedK7ArbWidthCarry4
