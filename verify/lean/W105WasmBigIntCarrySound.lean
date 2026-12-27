/-
  Zero-Trust Lean 4 Formal Verification (`w105_38_W105WasmBigIntCarrySound`)
  Repository: ZedPL/zedc (WASM32 BigInt Base-2^30 Limb Multiplication,
  Carry Propagation, Base-10 Decimal Extraction, and Arbitrary-Precision Factorials)
  Module: verify/lean/W105WasmBigIntCarrySound.lean

  Formalizes and machine-checks the arithmetic and serialization core of Zed's
  WASM32 arbitrary-precision BigInt representation:
    1. Base-2^30 (`BASE = 1073741824`) Little-Endian Limb Representation:
       Defines `evalLimbs`, `LimbsBounded`, `IsCanonical`, `trimZeros`, and `ofNat`.
       Proves append homomorphic decomposition, canonicalization soundness, and
       full bijective uniqueness of canonical base-2^30 representations.
    2. Arbitrary-Carry Propagation & Limb Addition:
       Defines `propagateCarry`, `addLimbsCarry`, and `addLimbs`. Proves exact
       value preservation, unconditional 30-bit limb bound restoration (even from
       arbitrary incoming carries), and canonical output closure.
    3. Base-2^30 Scalar & Schoolbook Multiplication + WASM32 `i64` Headroom:
       Defines `mulScalarCarry`, `mulScalar`, `mulLimbsRaw`, and `mulLimbs`.
       Proves exactness (`evalLimbs (mulLimbs xs ys) = evalLimbs xs * evalLimbs ys`),
       canonical output closure, and the WASM32 `i64` overflow-free guarantee:
       for any 30-bit limbs `a, b, acc, carry < 2^30`, the multiply-accumulate step
       satisfies `a * b + acc + carry < 2^63` and its outgoing carry stays `< 2^30`.
    4. Base-10 Decimal Extraction via Short Division (`divMod10`):
       Defines `divMod10`, `div10Limbs`, `mod10Limbs`, `extractDecDigits`, and
       `toDecimalString`. Proves exact Euclidean division by 10 on arbitrary limb
       vectors, WASM32 `i64` headroom during division, exact base-10 value recovery
       in both little-endian and big-endian digit orders, canonical base-10
       uniqueness, and injectivity on canonical BigInts.
    5. Arbitrary-Precision Factorials & Exactness on `fact(25)`:
       Proves for all `n : Nat` that both `factBigInt n` (scalar-limb) and
       `factBigIntMul n` (full BigInt multiplication) equal `mathFact n`, are
       canonical, agree identically (`factBigInt n = factBigIntMul n`), and
       extract to the exact base-10 digits of `mathFact n`. Certifies
       `fact(25) = 15511210043330985984000000` (exact 3-limb base-2^30 vector
       `[1002438656, 108970561, 13453830]` and exact 26-digit decimal string
       `"15511210043330985984000000"`).
    6. Fail-Closed Negative-Control Refutations:
       Proves that truncating to 2 limbs fails `fact(25)`, omitting trailing-zero
       normalization breaks representation uniqueness, and widening limbs to
       base-2^32 overflows signed WASM32 `i64`.

  Pure Lean 4 core + `Init` (zero imports, zero `sorry`, zero `admit`, zero `axiom`,
  zero `opaque`, zero `unsafe`, zero `partial`, zero `native_decide`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/W105WasmBigIntCarrySound.lean
    bash scripts/check_lean_proofs.sh verify/lean/W105WasmBigIntCarrySound.lean
-/

namespace ZedVerify.W105WasmBigIntCarrySound

/-! ## Section 1: Base-2^30 Limb Representation & Canonical Uniqueness -/

/-- Radix for WASM32 BigInt limbs: `2^30 = 1073741824`. -/
def BASE : Nat := 1073741824

/-- Bitmask for a single 30-bit limb: `2^30 - 1 = 1073741823`. -/
def LIMB_MASK : Nat := 1073741823

/-- Signed 64-bit upper bound (`2^63`) for WASM32 `i64` non-overflow checks. -/
def I64_SIGN_BOUND : Nat := 9223372036854775808

/-- Unsigned 64-bit modulus (`2^64`). -/
def U64_MOD : Nat := 18446744073709551616

theorem base_pos : 0 < BASE := by decide
theorem base_gt_one : 1 < BASE := by decide
theorem base_eq_pow : BASE = 2 ^ 30 := by decide
theorem limb_mask_eq : LIMB_MASK + 1 = BASE := by decide

/-- Evaluate a little-endian list of base-`2^30` limbs as a natural number. -/
def evalLimbs : List Nat → Nat
  | [] => 0
  | d :: ds => d + BASE * evalLimbs ds

/-- Every limb in `xs` is strictly less than `2^30`. -/
def LimbsBounded (xs : List Nat) : Prop :=
  ∀ d ∈ xs, d < BASE

/-- Canonical representation: all limbs are `< 2^30` and there is no trailing zero limb. -/
def IsCanonical (xs : List Nat) : Prop :=
  LimbsBounded xs ∧ xs.getLast? ≠ some 0

/-- Strip trailing zero limbs from a little-endian limb list. -/
def trimZeros : List Nat → List Nat
  | [] => []
  | d :: ds =>
    match trimZeros ds with
    | [] => if d = 0 then [] else [d]
    | t :: ts => d :: t :: ts

theorem evalLimbs_nil : evalLimbs [] = 0 := rfl

theorem evalLimbs_cons (d : Nat) (ds : List Nat) :
    evalLimbs (d :: ds) = d + BASE * evalLimbs ds := rfl

theorem evalLimbs_singleton (d : Nat) : evalLimbs [d] = d := by
  simp [evalLimbs]

/-- Little-endian limb evaluation decomposes cleanly over list concatenation. -/
theorem evalLimbs_append (xs ys : List Nat) :
    evalLimbs (xs ++ ys) = evalLimbs xs + BASE ^ xs.length * evalLimbs ys := by
  induction xs with
  | nil =>
    simp [evalLimbs]
  | cons d ds ih =>
    simp only [List.cons_append, List.length_cons, evalLimbs, ih, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm BASE (BASE ^ ds.length), Nat.add_assoc]

/-- Stripping trailing zero limbs preserves the represented natural number. -/
theorem evalLimbs_trimZeros (xs : List Nat) :
    evalLimbs (trimZeros xs) = evalLimbs xs := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    simp only [trimZeros, evalLimbs]
    cases h : trimZeros ds with
    | nil =>
      rw [h] at ih
      simp only [evalLimbs] at ih
      by_cases hd : d = 0
      · subst hd
        simp [evalLimbs, ← ih]
      · simp [hd, evalLimbs, ← ih]
    | cons t ts =>
      rw [h] at ih
      change d + BASE * evalLimbs (t :: ts) = d + BASE * evalLimbs ds
      rw [ih]

/-- Every limb retained by `trimZeros` was already in the input list. -/
theorem mem_trimZeros_imp_mem {xs : List Nat} {x : Nat} (hx : x ∈ trimZeros xs) :
    x ∈ xs := by
  induction xs with
  | nil =>
    simp [trimZeros] at hx
  | cons d ds ih =>
    simp only [trimZeros] at hx
    cases h : trimZeros ds with
    | nil =>
      rw [h] at hx
      by_cases hd : d = 0
      · simp [hd] at hx
      · simp [hd] at hx
        exact List.mem_cons.mpr (Or.inl hx)
    | cons t ts =>
      rw [h] at hx
      cases List.mem_cons.mp hx with
      | inl hxd => exact List.mem_cons.mpr (Or.inl hxd)
      | inr hxt =>
        rw [← h] at hxt
        exact List.mem_cons.mpr (Or.inr (ih hxt))

theorem trimZeros_bounded {xs : List Nat} (hb : LimbsBounded xs) :
    LimbsBounded (trimZeros xs) := by
  intro x hx
  exact hb x (mem_trimZeros_imp_mem hx)

private theorem getLast?_cons_cons {α : Type} (a b : α) (xs : List α) :
    (a :: b :: xs).getLast? = (b :: xs).getLast? := rfl

theorem trimZeros_last_ne_zero (xs : List Nat) :
    (trimZeros xs).getLast? ≠ some 0 := by
  induction xs with
  | nil =>
    simp [trimZeros]
  | cons d ds ih =>
    simp only [trimZeros]
    cases h : trimZeros ds with
    | nil =>
      by_cases hd : d = 0
      · simp [hd]
      · simp [hd]
    | cons t ts =>
      rw [h] at ih
      rw [getLast?_cons_cons]
      exact ih

/-- `trimZeros` always produces a canonical limb list when given bounded limbs. -/
theorem trimZeros_canonical {xs : List Nat} (hb : LimbsBounded xs) :
    IsCanonical (trimZeros xs) :=
  ⟨trimZeros_bounded hb, trimZeros_last_ne_zero xs⟩

theorem canonical_tail {d : Nat} {ds : List Nat} (hc : IsCanonical (d :: ds)) :
    IsCanonical ds := by
  rcases hc with ⟨hb, hlast⟩
  refine ⟨fun x hx => hb x (List.mem_cons.mpr (Or.inr hx)), ?_⟩
  cases ds with
  | nil => simp
  | cons t ts =>
    rw [getLast?_cons_cons] at hlast
    exact hlast

/-- A canonical limb list evaluates to `0` if and only if it is empty. -/
theorem evalLimbs_eq_zero_iff {xs : List Nat} (hc : IsCanonical xs) :
    evalLimbs xs = 0 ↔ xs = [] := by
  constructor
  · intro hev
    cases xs with
    | nil => rfl
    | cons d ds =>
      simp only [evalLimbs] at hev
      have hd0 : d = 0 := by omega
      have hds0 : evalLimbs ds = 0 := by
        have hbp : 0 < BASE := base_pos
        have hmul : BASE * evalLimbs ds = 0 := by omega
        exact (Nat.mul_eq_zero.mp hmul).resolve_left (Nat.ne_of_gt hbp)
      have hds_nil : ds = [] := (evalLimbs_eq_zero_iff (canonical_tail hc)).mp hds0
      subst hd0
      subst hds_nil
      exact absurd rfl hc.2
  · intro hnil
    subst hnil
    rfl

/-- Uniqueness of canonical base-`2^30` limb representations:
    two canonical limb vectors representing the same natural number are identical. -/
theorem canonical_unique {xs ys : List Nat}
    (hcx : IsCanonical xs) (hcy : IsCanonical ys)
    (heq : evalLimbs xs = evalLimbs ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    simp only [evalLimbs] at heq
    have hynil : ys = [] := (evalLimbs_eq_zero_iff hcy).mp heq.symm
    exact hynil.symm
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [evalLimbs] at heq
      have hxnil : x :: xs = [] := (evalLimbs_eq_zero_iff hcx).mp heq
      exact hxnil
    | cons y ys =>
      have hxlt : x < BASE := hcx.1 x (List.mem_cons.mpr (Or.inl rfl))
      have hylt : y < BASE := hcy.1 y (List.mem_cons.mpr (Or.inl rfl))
      simp only [evalLimbs] at heq
      have hxy : x = y := by
        have hmod : (x + BASE * evalLimbs xs) % BASE = (y + BASE * evalLimbs ys) % BASE :=
          congrArg (· % BASE) heq
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at hmod
        exact hmod
      subst hxy
      have htail : evalLimbs xs = evalLimbs ys := by
        have hbp : 0 < BASE := base_pos
        have hmul : BASE * evalLimbs xs = BASE * evalLimbs ys := by omega
        exact Nat.eq_of_mul_eq_mul_left hbp hmul
      exact congrArg (x :: ·) (ih (canonical_tail hcx) (canonical_tail hcy) htail)

/-- Convert any natural number `n` into its canonical base-`2^30` limb vector. -/
def ofNat (n : Nat) : List Nat :=
  if _h : n = 0 then
    []
  else
    (n % BASE) :: ofNat (n / BASE)
termination_by n
decreasing_by
  have hpos : 0 < n := Nat.pos_of_ne_zero _h
  exact Nat.div_lt_self hpos base_gt_one

theorem ofNat_zero : ofNat 0 = [] := by
  unfold ofNat
  simp

theorem ofNat_pos {n : Nat} (h : n ≠ 0) :
    ofNat n = (n % BASE) :: ofNat (n / BASE) := by
  conv => lhs; unfold ofNat
  simp [h]

/-- `evalLimbs` is a left inverse of `ofNat`. -/
theorem evalLimbs_ofNat (n : Nat) : evalLimbs (ofNat n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      simp [ofNat_zero, evalLimbs]
    · rw [ofNat_pos h0, evalLimbs]
      have hlt : n / BASE < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) base_gt_one
      rw [ih (n / BASE) hlt]
      have hdm := Nat.div_add_mod n BASE
      omega

theorem ofNat_bounded (n : Nat) : LimbsBounded (ofNat n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      intro x hx
      simp [ofNat_zero] at hx
    · rw [ofNat_pos h0]
      intro x hx
      cases List.mem_cons.mp hx with
      | inl hxeq =>
        subst hxeq
        exact Nat.mod_lt n base_pos
      | inr hxmem =>
        have hlt : n / BASE < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) base_gt_one
        exact ih (n / BASE) hlt x hxmem

theorem ofNat_last_ne_zero (n : Nat) : (ofNat n).getLast? ≠ some 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      simp [ofNat_zero]
    · rw [ofNat_pos h0]
      by_cases hq : n / BASE = 0
      · rw [hq, ofNat_zero]
        have hmod_ne : n % BASE ≠ 0 := by
          have hdm := Nat.div_add_mod n BASE
          rw [hq, Nat.mul_zero, Nat.zero_add] at hdm
          omega
        simp [hmod_ne]
      · have hlt : n / BASE < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) base_gt_one
        have hne : ofNat (n / BASE) ≠ [] := by
          intro heq
          have hv := evalLimbs_ofNat (n / BASE)
          rw [heq, evalLimbs] at hv
          exact hq hv.symm
        cases htail : ofNat (n / BASE) with
        | nil => exact absurd htail hne
        | cons t ts =>
          rw [getLast?_cons_cons, ← htail]
          exact ih (n / BASE) hlt

/-- `ofNat n` is always canonical. -/
theorem ofNat_canonical (n : Nat) : IsCanonical (ofNat n) :=
  ⟨ofNat_bounded n, ofNat_last_ne_zero n⟩

/-- `ofNat` and `evalLimbs` form an exact bijection on canonical limb vectors. -/
theorem ofNat_evalLimbs {xs : List Nat} (hc : IsCanonical xs) :
    ofNat (evalLimbs xs) = xs :=
  canonical_unique (ofNat_canonical (evalLimbs xs)) hc (evalLimbs_ofNat (evalLimbs xs))

/-! ## Section 2: Carry Propagation & Base-2^30 Limb Addition -/

/-- Propagate an arbitrary carry through a little-endian limb list,
    normalizing every output limb into `[0, 2^30)`. -/
def propagateCarry (carry : Nat) : List Nat → List Nat
  | [] => ofNat carry
  | d :: ds =>
    let s := d + carry
    (s % BASE) :: propagateCarry (s / BASE) ds

/-- Carry propagation preserves the exact mathematical value `carry + evalLimbs xs`. -/
theorem evalLimbs_propagateCarry (carry : Nat) (xs : List Nat) :
    evalLimbs (propagateCarry carry xs) = carry + evalLimbs xs := by
  induction xs generalizing carry with
  | nil =>
    simp [propagateCarry, evalLimbs_ofNat, evalLimbs]
  | cons d ds ih =>
    simp only [propagateCarry, evalLimbs]
    rw [ih ((d + carry) / BASE)]
    have hdm := Nat.div_add_mod (d + carry) BASE
    rw [Nat.mul_add]
    omega

/-- Carry propagation unconditionally produces 30-bit bounded limbs. -/
theorem propagateCarry_bounded (carry : Nat) (xs : List Nat) :
    LimbsBounded (propagateCarry carry xs) := by
  induction xs generalizing carry with
  | nil =>
    exact ofNat_bounded carry
  | cons d ds ih =>
    intro x hx
    simp only [propagateCarry] at hx
    cases List.mem_cons.mp hx with
    | inl hxeq =>
      subst hxeq
      exact Nat.mod_lt (d + carry) base_pos
    | inr hxmem =>
      exact ih ((d + carry) / BASE) x hxmem

/-- Add two little-endian limb lists with an incoming carry. -/
def addLimbsCarry (carry : Nat) : List Nat → List Nat → List Nat
  | [], ys => propagateCarry carry ys
  | xs, [] => propagateCarry carry xs
  | x :: xs, y :: ys =>
    let s := x + y + carry
    (s % BASE) :: addLimbsCarry (s / BASE) xs ys

/-- Canonical addition of two base-`2^30` BigInts. -/
def addLimbs (xs ys : List Nat) : List Nat :=
  trimZeros (addLimbsCarry 0 xs ys)

theorem evalLimbs_addLimbsCarry (carry : Nat) (xs ys : List Nat) :
    evalLimbs (addLimbsCarry carry xs ys) = carry + evalLimbs xs + evalLimbs ys := by
  induction xs generalizing ys carry with
  | nil =>
    simp [addLimbsCarry, evalLimbs_propagateCarry, evalLimbs]
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [addLimbsCarry, evalLimbs_propagateCarry, evalLimbs, Nat.add_zero]
    | cons y ys =>
      simp only [addLimbsCarry, evalLimbs]
      rw [ih ((x + y + carry) / BASE) ys]
      have hdm := Nat.div_add_mod (x + y + carry) BASE
      rw [Nat.mul_add, Nat.mul_add]
      omega

theorem addLimbsCarry_bounded (carry : Nat) (xs ys : List Nat) :
    LimbsBounded (addLimbsCarry carry xs ys) := by
  induction xs generalizing ys carry with
  | nil =>
    exact propagateCarry_bounded carry ys
  | cons x xs ih =>
    cases ys with
    | nil =>
      exact propagateCarry_bounded carry (x :: xs)
    | cons y ys =>
      intro z hz
      simp only [addLimbsCarry] at hz
      cases List.mem_cons.mp hz with
      | inl hzeq =>
        subst hzeq
        exact Nat.mod_lt (x + y + carry) base_pos
      | inr hzmem =>
        exact ih ((x + y + carry) / BASE) ys z hzmem

/-- Exactness of canonical base-`2^30` addition. -/
theorem evalLimbs_addLimbs (xs ys : List Nat) :
    evalLimbs (addLimbs xs ys) = evalLimbs xs + evalLimbs ys := by
  simp [addLimbs, evalLimbs_trimZeros, evalLimbs_addLimbsCarry]

/-- Canonical closure of base-`2^30` addition. -/
theorem addLimbs_canonical (xs ys : List Nat) :
    IsCanonical (addLimbs xs ys) :=
  trimZeros_canonical (addLimbsCarry_bounded 0 xs ys)

/-! ## Section 3: Base-2^30 Multiplication & WASM32 `i64` Overflow-Free Guarantee -/

/-- Fundamental WASM32 `i64` headroom theorem for base-`2^30` BigInt multiplication:
    when `a, b, acc, carry < 2^30`, the multiply-accumulate value
    `a * b + acc + carry` stays strictly below `2^63` (zero signed or unsigned
    64-bit overflow in WASM32 `i64`), AND the outgoing carry `(a * b + acc + carry) / 2^30`
    stays strictly below `2^30` (preserving the 30-bit limb invariant). -/
theorem wasm32_i64_mul_add_no_overflow {a b acc carry : Nat}
    (ha : a < BASE) (hb : b < BASE) (hacc : acc < BASE) (hc : carry < BASE) :
    a * b + acc + carry < I64_SIGN_BOUND ∧
    a * b + acc + carry < U64_MOD ∧
    (a * b + acc + carry) / BASE < BASE := by
  have ha' : a ≤ LIMB_MASK := by unfold BASE LIMB_MASK at *; omega
  have hb' : b ≤ LIMB_MASK := by unfold BASE LIMB_MASK at *; omega
  have hmul : a * b ≤ LIMB_MASK * LIMB_MASK := Nat.mul_le_mul ha' hb'
  have hmax : LIMB_MASK * LIMB_MASK + LIMB_MASK + LIMB_MASK < BASE * BASE := by decide
  have hbb : BASE * BASE < I64_SIGN_BOUND := by decide
  have hsign : I64_SIGN_BOUND < U64_MOD := by decide
  have hsum_lt_bb : a * b + acc + carry < BASE * BASE := by
    unfold BASE LIMB_MASK at *
    omega
  refine ⟨Nat.lt_trans hsum_lt_bb hbb,
          Nat.lt_trans (Nat.lt_trans hsum_lt_bb hbb) hsign, ?_⟩
  exact Nat.div_lt_of_lt_mul hsum_lt_bb

/-- Multiply a little-endian limb list by a scalar `k` with incoming carry `carry`. -/
def mulScalarCarry (k carry : Nat) : List Nat → List Nat
  | [] => ofNat carry
  | d :: ds =>
    let prod := d * k + carry
    (prod % BASE) :: mulScalarCarry k (prod / BASE) ds

/-- Canonical scalar multiplication of a base-`2^30` BigInt by a natural number `k`. -/
def mulScalar (xs : List Nat) (k : Nat) : List Nat :=
  trimZeros (mulScalarCarry k 0 xs)

theorem evalLimbs_mulScalarCarry (k carry : Nat) (xs : List Nat) :
    evalLimbs (mulScalarCarry k carry xs) = carry + k * evalLimbs xs := by
  induction xs generalizing carry with
  | nil =>
    simp [mulScalarCarry, evalLimbs_ofNat, evalLimbs]
  | cons d ds ih =>
    simp only [mulScalarCarry, evalLimbs]
    rw [ih ((d * k + carry) / BASE)]
    have hdm := Nat.div_add_mod (d * k + carry) BASE
    have hcomm : d * k = k * d := Nat.mul_comm d k
    have hmul : BASE * (k * evalLimbs ds) = k * (BASE * evalLimbs ds) := by
      rw [← Nat.mul_assoc, Nat.mul_comm BASE k, Nat.mul_assoc]
    rw [Nat.mul_add, Nat.mul_add, hmul]
    omega

theorem mulScalarCarry_bounded (k carry : Nat) (xs : List Nat) :
    LimbsBounded (mulScalarCarry k carry xs) := by
  induction xs generalizing carry with
  | nil =>
    exact ofNat_bounded carry
  | cons d ds ih =>
    intro x hx
    simp only [mulScalarCarry] at hx
    cases List.mem_cons.mp hx with
    | inl hxeq =>
      subst hxeq
      exact Nat.mod_lt (d * k + carry) base_pos
    | inr hxmem =>
      exact ih ((d * k + carry) / BASE) x hxmem

/-- Exactness of scalar-limb multiplication. -/
theorem evalLimbs_mulScalar (xs : List Nat) (k : Nat) :
    evalLimbs (mulScalar xs k) = evalLimbs xs * k := by
  simp [mulScalar, evalLimbs_trimZeros, evalLimbs_mulScalarCarry, Nat.mul_comm]

/-- Canonical closure of scalar-limb multiplication. -/
theorem mulScalar_canonical (xs : List Nat) (k : Nat) :
    IsCanonical (mulScalar xs k) :=
  trimZeros_canonical (mulScalarCarry_bounded k 0 xs)

/-- Raw schoolbook base-`2^30` limb-by-limb multiplication. -/
def mulLimbsRaw : List Nat → List Nat → List Nat
  | [], _ => []
  | x :: xs, ys =>
    addLimbsCarry 0 (mulScalarCarry x 0 ys) (0 :: mulLimbsRaw xs ys)

/-- Canonical schoolbook multiplication of two base-`2^30` BigInts. -/
def mulLimbs (xs ys : List Nat) : List Nat :=
  trimZeros (mulLimbsRaw xs ys)

theorem evalLimbs_mulLimbsRaw (xs ys : List Nat) :
    evalLimbs (mulLimbsRaw xs ys) = evalLimbs xs * evalLimbs ys := by
  induction xs with
  | nil =>
    simp [mulLimbsRaw, evalLimbs]
  | cons x xs ih =>
    simp only [mulLimbsRaw, evalLimbs_addLimbsCarry, evalLimbs_mulScalarCarry, evalLimbs, ih]
    rw [Nat.add_mul, Nat.mul_assoc]
    omega

theorem mulLimbsRaw_bounded (xs ys : List Nat) :
    LimbsBounded (mulLimbsRaw xs ys) := by
  cases xs with
  | nil =>
    intro z hz
    simp [mulLimbsRaw] at hz
  | cons x xs =>
    exact addLimbsCarry_bounded 0 (mulScalarCarry x 0 ys) (0 :: mulLimbsRaw xs ys)

/-- Exactness of full base-`2^30` BigInt multiplication. -/
theorem evalLimbs_mulLimbs (xs ys : List Nat) :
    evalLimbs (mulLimbs xs ys) = evalLimbs xs * evalLimbs ys := by
  simp [mulLimbs, evalLimbs_trimZeros, evalLimbs_mulLimbsRaw]

/-- Canonical closure of full base-`2^30` BigInt multiplication. -/
theorem mulLimbs_canonical (xs ys : List Nat) :
    IsCanonical (mulLimbs xs ys) :=
  trimZeros_canonical (mulLimbsRaw_bounded xs ys)

/-! ## Section 4: Base-10 Decimal Extraction via Short Division (`divMod10`) -/

/-- Short division of a little-endian base-`2^30` limb vector by `10`,
    returning `(quotientLimbs, remainder)`. Processes from most-significant limb
    to least-significant limb via structural recursion. -/
def divMod10 : List Nat → List Nat × Nat
  | [] => ([], 0)
  | d :: ds =>
    let (qTail, rHigh) := divMod10 ds
    let cur := rHigh * BASE + d
    ((cur / 10) :: qTail, cur % 10)

/-- Canonical quotient of a base-`2^30` BigInt divided by `10`. -/
def div10Limbs (xs : List Nat) : List Nat :=
  trimZeros (divMod10 xs).1

/-- Remainder of a base-`2^30` BigInt modulo `10`. -/
def mod10Limbs (xs : List Nat) : Nat :=
  (divMod10 xs).2

/-- WASM32 `i64` headroom during base-10 short division:
    for remainder `r < 10` and limb `d < 2^30`, `r * BASE + d < 2^63`. -/
theorem divMod10_wasm32_i64_no_overflow {r d : Nat} (hr : r < 10) (hd : d < BASE) :
    r * BASE + d < I64_SIGN_BOUND := by
  unfold BASE I64_SIGN_BOUND at *
  omega

/-- Exact Euclidean division specification for `divMod10` on any limb list. -/
theorem divMod10_spec (xs : List Nat) :
    evalLimbs xs = 10 * evalLimbs (divMod10 xs).1 + (divMod10 xs).2 ∧
    (divMod10 xs).2 < 10 := by
  induction xs with
  | nil =>
    simp [divMod10, evalLimbs]
  | cons d ds ih =>
    rcases ih with ⟨hev, hrem⟩
    simp only [divMod10, evalLimbs]
    constructor
    · have hcur := Nat.div_add_mod ((divMod10 ds).2 * BASE + d) 10
      have hmul : BASE * (10 * evalLimbs (divMod10 ds).1) =
                  10 * (BASE * evalLimbs (divMod10 ds).1) := by
        rw [← Nat.mul_assoc, Nat.mul_comm BASE 10, Nat.mul_assoc]
      rw [hev, Nat.mul_add, Nat.mul_add, hmul]
      have hcomm : BASE * (divMod10 ds).2 = (divMod10 ds).2 * BASE := Nat.mul_comm _ _
      omega
    · exact Nat.mod_lt _ (by decide : 0 < 10)

/-- `divMod10` preserves 30-bit limb bounds. -/
theorem divMod10_bounded {xs : List Nat} (hb : LimbsBounded xs) :
    LimbsBounded (divMod10 xs).1 := by
  induction xs with
  | nil =>
    intro z hz
    simp [divMod10] at hz
  | cons d ds ih =>
    have hd : d < BASE := hb d (List.mem_cons.mpr (Or.inl rfl))
    have hds : LimbsBounded ds := fun x hx => hb x (List.mem_cons.mpr (Or.inr hx))
    have hr : (divMod10 ds).2 < 10 := (divMod10_spec ds).2
    intro z hz
    simp only [divMod10] at hz
    cases List.mem_cons.mp hz with
    | inl hzeq =>
      subst hzeq
      have hlt : (divMod10 ds).2 * BASE + d < 10 * BASE := by
        unfold BASE at *
        omega
      exact Nat.div_lt_of_lt_mul (by omega)
    | inr hzmem =>
      exact ih hds z hzmem

/-- `div10Limbs` computes exact integer division by `10`. -/
theorem div10Limbs_eval (xs : List Nat) :
    evalLimbs (div10Limbs xs) = evalLimbs xs / 10 := by
  rcases divMod10_spec xs with ⟨hev, hrem⟩
  simp only [div10Limbs, evalLimbs_trimZeros]
  omega

/-- `mod10Limbs` computes exact integer remainder modulo `10`. -/
theorem mod10Limbs_eval (xs : List Nat) :
    mod10Limbs xs = evalLimbs xs % 10 := by
  rcases divMod10_spec xs with ⟨hev, hrem⟩
  simp only [mod10Limbs]
  omega

/-- `div10Limbs` preserves canonical form. -/
theorem div10Limbs_canonical {xs : List Nat} (hb : LimbsBounded xs) :
    IsCanonical (div10Limbs xs) :=
  trimZeros_canonical (divMod10_bounded hb)

/-- Extract base-10 decimal digits in little-endian order (least-significant digit first)
    by repeated `divMod10` until the BigInt reaches zero. -/
def extractDecDigits (xs : List Nat) : List Nat :=
  if _h : evalLimbs xs = 0 then
    []
  else
    let q := div10Limbs xs
    let r := mod10Limbs xs
    r :: extractDecDigits q
termination_by evalLimbs xs
decreasing_by
  rw [div10Limbs_eval]
  exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide : 1 < 10)

theorem extractDecDigits_zero {xs : List Nat} (h : evalLimbs xs = 0) :
    extractDecDigits xs = [] := by
  unfold extractDecDigits
  simp [h]

theorem extractDecDigits_pos {xs : List Nat} (h : evalLimbs xs ≠ 0) :
    extractDecDigits xs = mod10Limbs xs :: extractDecDigits (div10Limbs xs) := by
  conv => lhs; unfold extractDecDigits
  simp [h]

/-- Evaluate a little-endian list of base-10 digits. -/
def evalDecLE : List Nat → Nat
  | [] => 0
  | d :: ds => d + 10 * evalDecLE ds

/-- Canonical little-endian base-10 digit list: every digit is `< 10` and no trailing `0`. -/
def IsCanonicalDec (ds : List Nat) : Prop :=
  (∀ d ∈ ds, d < 10) ∧ ds.getLast? ≠ some 0

theorem canonicalDec_tail {d : Nat} {ds : List Nat} (hc : IsCanonicalDec (d :: ds)) :
    IsCanonicalDec ds := by
  rcases hc with ⟨hb, hlast⟩
  refine ⟨fun x hx => hb x (List.mem_cons.mpr (Or.inr hx)), ?_⟩
  cases ds with
  | nil => simp
  | cons t ts =>
    rw [getLast?_cons_cons] at hlast
    exact hlast

theorem evalDecLE_eq_zero_iff {ds : List Nat} (hc : IsCanonicalDec ds) :
    evalDecLE ds = 0 ↔ ds = [] := by
  constructor
  · intro hev
    cases ds with
    | nil => rfl
    | cons d ds =>
      simp only [evalDecLE] at hev
      have hd0 : d = 0 := by omega
      have hds0 : evalDecLE ds = 0 := by omega
      have hds_nil : ds = [] := (evalDecLE_eq_zero_iff (canonicalDec_tail hc)).mp hds0
      subst hd0
      subst hds_nil
      exact absurd rfl hc.2
  · intro hnil
    subst hnil
    rfl

/-- Evaluate a big-endian (printed-order) list of base-10 digits using an accumulator. -/
def evalDecBEAux (acc : Nat) : List Nat → Nat
  | [] => acc
  | d :: ds => evalDecBEAux (acc * 10 + d) ds

/-- Evaluate a big-endian list of base-10 digits. -/
def evalDecBE (ds : List Nat) : Nat :=
  evalDecBEAux 0 ds

theorem evalDecBEAux_append (acc : Nat) (xs ys : List Nat) :
    evalDecBEAux acc (xs ++ ys) = evalDecBEAux (evalDecBEAux acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.cons_append, evalDecBEAux, ih]

theorem evalDecBEAux_shift (acc : Nat) (ds : List Nat) :
    evalDecBEAux acc ds = acc * 10 ^ ds.length + evalDecBEAux 0 ds := by
  induction ds generalizing acc with
  | nil =>
    simp [evalDecBEAux]
  | cons d ds ih =>
    simp only [evalDecBEAux, List.length_cons, Nat.zero_mul, Nat.zero_add]
    rw [ih (acc * 10 + d), ih d]
    rw [Nat.add_mul, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (10 ^ ds.length) 10]
    omega

/-- Reversing a little-endian digit list and evaluating big-endian yields the identical value. -/
theorem evalDecBE_reverse (ds : List Nat) :
    evalDecBE ds.reverse = evalDecLE ds := by
  induction ds with
  | nil =>
    simp [evalDecBE, evalDecBEAux, evalDecLE]
  | cons d ds ih =>
    simp only [List.reverse_cons, evalDecBE, evalDecBEAux_append, evalDecBEAux, evalDecLE]
    have hih : evalDecBEAux 0 ds.reverse = evalDecLE ds := ih
    rw [hih]
    omega

/-- Every extracted decimal digit lies in `[0, 9]`. -/
theorem extractDecDigits_all_lt_10 (xs : List Nat) :
    ∀ d ∈ extractDecDigits xs, d < 10 := by
  induction hval : evalLimbs xs using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    unfold extractDecDigits
    by_cases h0 : evalLimbs xs = 0
    · simp [h0]
    · simp only [h0, dite_false]
      intro d hd
      cases List.mem_cons.mp hd with
      | inl hdeq =>
        subst hdeq
        exact (divMod10_spec xs).2
      | inr hdmem =>
        have hlt : evalLimbs (div10Limbs xs) < n := by
          rw [div10Limbs_eval, hval]
          exact Nat.div_lt_self (Nat.pos_of_ne_zero (hval ▸ h0)) (by decide : 1 < 10)
        exact ih (evalLimbs (div10Limbs xs)) hlt (div10Limbs xs) rfl d hdmem

/-- Exactness of little-endian base-10 extraction from base-`2^30` limbs. -/
theorem evalDecLE_extractDecDigits (xs : List Nat) :
    evalDecLE (extractDecDigits xs) = evalLimbs xs := by
  induction hval : evalLimbs xs using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    unfold extractDecDigits
    by_cases h0 : evalLimbs xs = 0
    · simp only [h0, dite_true, evalDecLE]
      omega
    · simp only [h0, dite_false, evalDecLE]
      have hlt : evalLimbs (div10Limbs xs) < n := by
        rw [div10Limbs_eval, hval]
        exact Nat.div_lt_self (Nat.pos_of_ne_zero (hval ▸ h0)) (by decide : 1 < 10)
      rw [ih (evalLimbs (div10Limbs xs)) hlt (div10Limbs xs) rfl]
      rw [div10Limbs_eval, mod10Limbs_eval]
      have hdm := Nat.div_add_mod (evalLimbs xs) 10
      omega

/-- Exactness of big-endian (printed-order) base-10 extraction from base-`2^30` limbs. -/
theorem evalDecBE_extractDecDigits_reverse (xs : List Nat) :
    evalDecBE (extractDecDigits xs).reverse = evalLimbs xs := by
  rw [evalDecBE_reverse, evalDecLE_extractDecDigits]

/-- Canonical characterization of `extractDecDigits`: for ANY limb vector `xs`
    whose value equals `evalDecLE ds` for a canonical base-10 digit list `ds`,
    `extractDecDigits xs` produces `ds` identically. -/
theorem extractDecDigits_eq_of_canonical_dec {ds : List Nat} (hc : IsCanonicalDec ds) :
    ∀ xs : List Nat, evalLimbs xs = evalDecLE ds → extractDecDigits xs = ds := by
  induction ds with
  | nil =>
    intro xs hev
    simp only [evalDecLE] at hev
    exact extractDecDigits_zero hev
  | cons d ds ih =>
    intro xs hev
    have hne : evalLimbs xs ≠ 0 := by
      intro h0
      rw [h0] at hev
      have hnil := (evalDecLE_eq_zero_iff hc).mp hev.symm
      cases hnil
    rw [extractDecDigits_pos hne]
    have hdlt : d < 10 := hc.1 d (List.mem_cons.mpr (Or.inl rfl))
    have hmod : mod10Limbs xs = d := by
      rw [mod10Limbs_eval, hev, evalDecLE]
      omega
    have hdiv : evalLimbs (div10Limbs xs) = evalDecLE ds := by
      rw [div10Limbs_eval, hev, evalDecLE]
      omega
    rw [hmod, ih (canonicalDec_tail hc) (div10Limbs xs) hdiv]

/-- Base-10 extraction is strictly injective on canonical base-`2^30` BigInts. -/
theorem extractDecDigits_injective_canonical {xs ys : List Nat}
    (hcx : IsCanonical xs) (hcy : IsCanonical ys)
    (heq : extractDecDigits xs = extractDecDigits ys) : xs = ys := by
  have hval : evalLimbs xs = evalLimbs ys := by
    rw [← evalDecLE_extractDecDigits xs, ← evalDecLE_extractDecDigits ys, heq]
  exact canonical_unique hcx hcy hval

/-- Convert a single decimal digit `0..9` to its ASCII character. -/
def digitToChar (d : Nat) : Char :=
  Char.ofNat (48 + d)

/-- Format a base-`2^30` BigInt as a canonical base-10 ASCII decimal string. -/
def toDecimalString (xs : List Nat) : String :=
  match extractDecDigits xs with
  | [] => "0"
  | ds => String.ofList (ds.reverse.map digitToChar)

/-! ## Section 5: Arbitrary-Precision Factorials & Exactness of `fact(25)` -/

/-- Mathematical factorial on `Nat`. -/
def mathFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * mathFact n

/-- WASM32 BigInt factorial computed via base-`2^30` scalar-limb multiplication. -/
def factBigInt : Nat → List Nat
  | 0 => [1]
  | n + 1 => mulScalar (factBigInt n) (n + 1)

/-- WASM32 BigInt factorial computed via full base-`2^30` schoolbook multiplication. -/
def factBigIntMul : Nat → List Nat
  | 0 => [1]
  | n + 1 => mulLimbs (factBigIntMul n) (ofNat (n + 1))

theorem one_limb_canonical : IsCanonical [1] := by
  refine ⟨?_, ?_⟩
  · intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    decide
  · decide

/-- Exactness of `factBigInt` for EVERY natural number `n`. -/
theorem factBigInt_exact (n : Nat) :
    evalLimbs (factBigInt n) = mathFact n := by
  induction n with
  | zero =>
    simp [factBigInt, mathFact, evalLimbs]
  | succ n ih =>
    simp only [factBigInt, mathFact, evalLimbs_mulScalar, ih, Nat.mul_comm]

/-- Canonical form invariant of `factBigInt` for EVERY natural number `n`. -/
theorem factBigInt_canonical (n : Nat) :
    IsCanonical (factBigInt n) := by
  cases n with
  | zero => exact one_limb_canonical
  | succ n => exact mulScalar_canonical (factBigInt n) (n + 1)

/-- Exactness of full schoolbook `factBigIntMul` for EVERY natural number `n`. -/
theorem factBigIntMul_exact (n : Nat) :
    evalLimbs (factBigIntMul n) = mathFact n := by
  induction n with
  | zero =>
    simp [factBigIntMul, mathFact, evalLimbs]
  | succ n ih =>
    simp only [factBigIntMul, mathFact, evalLimbs_mulLimbs, evalLimbs_ofNat, ih, Nat.mul_comm]

/-- Canonical form invariant of `factBigIntMul` for EVERY natural number `n`. -/
theorem factBigIntMul_canonical (n : Nat) :
    IsCanonical (factBigIntMul n) := by
  cases n with
  | zero => exact one_limb_canonical
  | succ n => exact mulLimbs_canonical (factBigIntMul n) (ofNat (n + 1))

/-- Scalar-limb factorial and full schoolbook BigInt factorial produce the
    exact same canonical limb vector for EVERY `n : Nat`. -/
theorem factBigInt_eq_factBigIntMul (n : Nat) :
    factBigInt n = factBigIntMul n :=
  canonical_unique (factBigInt_canonical n) (factBigIntMul_canonical n)
    (by rw [factBigInt_exact, factBigIntMul_exact])

/-- End-to-end decimal extraction exactness for arbitrary-precision factorials:
    for EVERY `n : Nat`, extracting base-10 digits from `factBigInt n` recovers `mathFact n`. -/
theorem factBigInt_decimal_exact (n : Nat) :
    evalDecBE (extractDecDigits (factBigInt n)).reverse = mathFact n := by
  rw [evalDecBE_extractDecDigits_reverse, factBigInt_exact]

/-- Concrete certification: `mathFact 25 = 15511210043330985984000000`. -/
theorem mathFact_25 : mathFact 25 = 15511210043330985984000000 := rfl

/-- Concrete certification: `factBigInt 25` evaluates to `15511210043330985984000000`. -/
theorem fact25_exact_value :
    evalLimbs (factBigInt 25) = 15511210043330985984000000 := by
  rw [factBigInt_exact, mathFact_25]

/-- Exact 3-limb base-`2^30` representation of `fact(25)`:
    `factBigInt 25 = [1002438656, 108970561, 13453830]`. -/
theorem fact25_limbs_exact :
    factBigInt 25 = [1002438656, 108970561, 13453830] := by
  have hcan : IsCanonical [1002438656, 108970561, 13453830] := by
    refine ⟨?_, by decide⟩
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide
  have hev : evalLimbs [1002438656, 108970561, 13453830] = 15511210043330985984000000 := rfl
  exact canonical_unique (factBigInt_canonical 25) hcan (by rw [fact25_exact_value, hev])

/-- Concrete certification: `factBigInt 25` occupies exactly 3 base-`2^30` limbs
    and exceeds unsigned 64-bit integer range (`2^64 - 1`). -/
theorem fact25_three_limbs_and_exceeds_u64 :
    (factBigInt 25).length = 3 ∧
    U64_MOD ≤ evalLimbs (factBigInt 25) := by
  constructor
  · rw [fact25_limbs_exact]
    rfl
  · rw [fact25_exact_value]
    decide

/-- Exact little-endian base-10 digit list extracted from `factBigInt 25`. -/
def FACT25_DEC_LE : List Nat :=
  [0, 0, 0, 0, 0, 0, 4, 8, 9, 5, 8, 9, 0, 3, 3, 3, 4, 0, 0, 1, 2, 1, 1, 5, 5, 1]

theorem fact25_dec_digits_exact :
    extractDecDigits (factBigInt 25) = FACT25_DEC_LE := by
  have hcan : IsCanonicalDec FACT25_DEC_LE := by
    refine ⟨?_, by decide⟩
    intro d hd
    have hmem : ∀ x ∈ FACT25_DEC_LE, x < 10 := by decide
    exact hmem d hd
  have hev : evalDecLE FACT25_DEC_LE = 15511210043330985984000000 := rfl
  exact extractDecDigits_eq_of_canonical_dec hcan (factBigInt 25)
    (by rw [fact25_exact_value, hev])

/-- End-to-end decimal string certification for `fact(25)`:
    `toDecimalString (factBigInt 25) = "15511210043330985984000000"`. -/
theorem fact25_exact_decimal_string :
    toDecimalString (factBigInt 25) = "15511210043330985984000000" := by
  simp only [toDecimalString, fact25_dec_digits_exact]
  decide

/-- End-to-end decimal string certification for `factBigIntMul 25`:
    full schoolbook multiplication yields the identical 26-digit decimal string. -/
theorem fact25_mul_exact_decimal_string :
    toDecimalString (factBigIntMul 25) = "15511210043330985984000000" := by
  rw [← factBigInt_eq_factBigIntMul 25]
  exact fact25_exact_decimal_string

/-! ## Section 6: Fail-Closed Negative-Control Refutations -/

/-- Negative control 1: Truncating the third carry limb of `factBigInt 25`
    (keeping only 2 base-`2^30` limbs) strictly corrupts the result. -/
theorem neg_truncated_carry_fails_fact25 :
    evalLimbs ((factBigInt 25).take 2) ≠ mathFact 25 := by
  rw [fact25_limbs_exact, mathFact_25]
  decide

/-- Negative control 2: Dropping trailing-zero normalization breaks uniqueness —
    `[1, 0]` and `[1]` evaluate to the same natural number yet are distinct lists. -/
theorem neg_noncanonical_breaks_uniqueness :
    evalLimbs [1, 0] = evalLimbs [1] ∧ ([1, 0] : List Nat) ≠ [1] := by
  constructor <;> decide

/-- Negative control 3: Widening limbs from base-`2^30` to base-`2^32` breaks
    signed WASM32 `i64` headroom: `(2^32 - 1) * (2^32 - 1) ≥ 2^63`. -/
theorem neg_base32_limb_overflows_i64_signed :
    let max32 : Nat := 2 ^ 32 - 1
    I64_SIGN_BOUND ≤ max32 * max32 := by
  decide

end ZedVerify.W105WasmBigIntCarrySound
