/-!
# WASM32 BigInt Base-2^32 Limb Multiplication & Unsigned `i64` Carry Soundness
Standalone zero-trust Lean 4 formalization (`w105_38_W105WasmBigIntCarrySound`)
modeling `zed/selfhost/stage1_driver/wasm_rt_embed_bigint.zed` (lines 4 and 424–447):
1. Base-`2^32` (`BASE = 4294967296`, `u32` limbs) little-endian representation,
   canonicalization (`trimZeros`), `ofNat`, and bijective uniqueness (`canonical_unique`).
2. Tight unsigned WASM32 `i64` multiply-accumulate headroom (`wasm32_u64_mul_add_no_overflow`):
   for `a, b, acc, carry < 2^32`, `a * b + acc + carry ≤ 2^64 - 1` (tight at `2^32 - 1`),
   with unsigned wrap (`i32.wrap_i64` = `cur % 2^32`) and unsigned shift (`i64.shr_u 32` = `cur / 2^32`)
   keeping both stored limb and outgoing carry `< 2^32`.
3. Carry propagation, limb addition, scalar & schoolbook multiplication (`mulLimbs`)
   preserving exact `Nat` semantics and canonical output invariants.
4. Base-10 short division (`divMod10`) with unsigned `i64` headroom and exact `fact(25)` witness.
5. Negative controls: signed `i64` is insufficient for base-`2^32` (justifying unsigned ops
   `i64.extend_i32_u` / `i64.shr_u` in `wasm_rt_embed_bigint.zed`), base-`2^33` overflows
   even unsigned `u64`, and omitting `trimZeros` breaks representation uniqueness.
-/

namespace ZedVerify.W105WasmBigIntCarrySound

/-! ## Section 1: Base-2^32 Limb Representation & Canonical Uniqueness -/

def BASE : Nat := 4294967296
def LIMB_MASK : Nat := 4294967295
def U64_MAX : Nat := 18446744073709551615
def U64_MOD : Nat := 18446744073709551616
def I64_SIGN_BOUND : Nat := 9223372036854775808

theorem base_pos : 0 < BASE := by decide
theorem base_eq_pow : BASE = 2 ^ 32 := by decide
theorem limb_mask_eq : LIMB_MASK + 1 = BASE := by decide
theorem u64_max_eq : U64_MAX + 1 = U64_MOD := by decide
theorem u64_mod_eq_pow : U64_MOD = 2 ^ 64 := by decide

def evalLimbs : List Nat → Nat
  | [] => 0
  | d :: ds => d + BASE * evalLimbs ds

def LimbsBounded (xs : List Nat) : Prop := ∀ d ∈ xs, d < BASE
def IsCanonical (xs : List Nat) : Prop := LimbsBounded xs ∧ xs.getLast? ≠ some 0

def trimZeros : List Nat → List Nat
  | [] => []
  | d :: ds =>
    match trimZeros ds with
    | [] => if d = 0 then [] else [d]
    | t :: ts => d :: t :: ts

theorem evalLimbs_append (xs ys : List Nat) :
    evalLimbs (xs ++ ys) = evalLimbs xs + BASE ^ xs.length * evalLimbs ys := by
  induction xs with
  | nil => simp [evalLimbs]
  | cons d ds ih =>
    simp only [List.cons_append, List.length_cons, evalLimbs, ih, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm BASE (BASE ^ ds.length), Nat.add_assoc]

theorem evalLimbs_trimZeros (xs : List Nat) : evalLimbs (trimZeros xs) = evalLimbs xs := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    simp only [trimZeros, evalLimbs]
    cases h : trimZeros ds with
    | nil =>
      rw [h] at ih; simp only [evalLimbs] at ih; rw [← ih, Nat.mul_zero, Nat.add_zero]
      by_cases hd : d = 0 <;> simp [hd, evalLimbs]
    | cons t ts => rw [h] at ih; exact congrArg (fun x => d + BASE * x) ih

theorem limbsBounded_trimZeros {xs : List Nat} (hb : LimbsBounded xs) :
    LimbsBounded (trimZeros xs) := by
  induction xs with
  | nil => intro d hd; cases hd
  | cons d ds ih =>
    have hd_lt : d < BASE := hb d (List.mem_cons_self ..)
    have hds : LimbsBounded ds := fun x hx => hb x (List.mem_cons_of_mem d hx)
    have iht := ih hds
    simp only [trimZeros]
    cases h : trimZeros ds with
    | nil =>
      by_cases hz : d = 0
      · simp only [hz, ↓reduceIte]; intro x hx; cases hx
      · simp only [hz, ↓reduceIte]; intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hd_lt
    | cons t ts =>
      rw [h] at iht; intro x hx
      cases List.mem_cons.mp hx with
      | inl hxd => subst hxd; exact hd_lt
      | inr hxt => exact iht x hxt

theorem trimZeros_getLast_ne_zero (xs : List Nat) : (trimZeros xs).getLast? ≠ some 0 := by
  induction xs with
  | nil => simp [trimZeros]
  | cons d ds ih =>
    simp only [trimZeros]
    cases h : trimZeros ds with
    | nil =>
      by_cases hz : d = 0
      · simp [hz]
      · simp [hz]
    | cons t ts =>
      rw [h] at ih; simp only [List.getLast?_cons_cons]; exact ih

theorem isCanonical_trimZeros {xs : List Nat} (hb : LimbsBounded xs) :
    IsCanonical (trimZeros xs) := ⟨limbsBounded_trimZeros hb, trimZeros_getLast_ne_zero xs⟩

private theorem getLast?_cons_tail {d : Nat} {ds : List Nat} (h : (d :: ds).getLast? ≠ some 0) :
    ds.getLast? ≠ some 0 := by
  cases ds with
  | nil => simp
  | cons t ts => simpa [List.getLast?_cons_cons] using h

theorem evalLimbs_eq_zero_of_canonical {xs : List Nat} (hc : IsCanonical xs)
    (heq : evalLimbs xs = 0) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons d ds =>
    simp only [evalLimbs] at heq
    have hd0 : d = 0 := by omega
    have hds0 : evalLimbs ds = 0 := by
      have : BASE * evalLimbs ds = 0 := by omega
      rcases Nat.mul_eq_zero.mp this with hbase | hz
      · exact absurd hbase (by decide)
      · exact hz
    have hcds : IsCanonical ds :=
      ⟨fun x hx => hc.1 x (List.mem_cons_of_mem d hx), getLast?_cons_tail hc.2⟩
    have hnil : ds = [] := evalLimbs_eq_zero_of_canonical hcds hds0
    subst hnil; subst hd0; exact absurd rfl hc.2

theorem canonical_unique {xs ys : List Nat} (hcx : IsCanonical xs) (hcy : IsCanonical ys)
    (heq : evalLimbs xs = evalLimbs ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (evalLimbs_eq_zero_of_canonical hcy heq.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => exact evalLimbs_eq_zero_of_canonical hcx heq
    | cons y ys =>
      simp only [evalLimbs] at heq
      have hx : x < BASE := hcx.1 x (List.mem_cons_self ..)
      have hy : y < BASE := hcy.1 y (List.mem_cons_self ..)
      have hxy : x = y := by
        have h1 := congrArg (· % BASE) heq
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
        exact h1
      have htail : evalLimbs xs = evalLimbs ys := by
        have h1 := congrArg (· / BASE) heq
        rw [Nat.add_mul_div_left _ _ base_pos, Nat.add_mul_div_left _ _ base_pos,
            Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, Nat.zero_add, Nat.zero_add] at h1
        exact h1
      have hxs : IsCanonical xs := ⟨fun a ha => hcx.1 a (List.mem_cons_of_mem x ha), getLast?_cons_tail hcx.2⟩
      have hys : IsCanonical ys := ⟨fun a ha => hcy.1 a (List.mem_cons_of_mem y ha), getLast?_cons_tail hcy.2⟩
      rw [hxy, ih hxs hys htail]

/-! ## Section 2: Tight Unsigned WASM32 `i64` Multiply-Accumulate Soundness -/

/-- Exact tight bound achieved at maximum 32-bit limbs: `(2^32 - 1)^2 + 2*(2^32 - 1) = 2^64 - 1`. -/
theorem wasm32_u64_mul_add_tight :
    LIMB_MASK * LIMB_MASK + LIMB_MASK + LIMB_MASK = U64_MAX := by decide

/-- Core WASM32 `emit_bi_mul` invariant (`wasm_rt_embed_bigint.zed:437-443`):
    for `a, b, acc, carry < 2^32`, `a * b + acc + carry ≤ 2^64 - 1` (zero unsigned `u64` overflow),
    low 32-bit wrap `cur % 2^32 < 2^32`, and unsigned shift `cur / 2^32 < 2^32`. -/
theorem wasm32_u64_mul_add_no_overflow {a b acc carry : Nat}
    (ha : a < BASE) (hb : b < BASE) (hacc : acc < BASE) (hcarry : carry < BASE) :
    let cur := a * b + acc + carry
    cur ≤ U64_MAX ∧ cur < U64_MOD ∧ cur % BASE < BASE ∧ cur / BASE < BASE ∧
      (cur / BASE) * BASE + cur % BASE = cur := by
  have ha' : a ≤ LIMB_MASK := Nat.le_of_lt_succ ha
  have hb' : b ≤ LIMB_MASK := Nat.le_of_lt_succ hb
  have hacc' : acc ≤ LIMB_MASK := Nat.le_of_lt_succ hacc
  have hcarry' : carry ≤ LIMB_MASK := Nat.le_of_lt_succ hcarry
  have hmul : a * b ≤ LIMB_MASK * LIMB_MASK := Nat.mul_le_mul ha' hb'
  have hcur_le : a * b + acc + carry ≤ U64_MAX := by
    have ht := wasm32_u64_mul_add_tight; omega
  have hcur_lt : a * b + acc + carry < U64_MOD := by
    have hu := u64_max_eq; omega
  have hmod : (a * b + acc + carry) % BASE < BASE := Nat.mod_lt _ base_pos
  have hdiv : (a * b + acc + carry) / BASE < BASE := by
    apply Nat.div_lt_of_lt_mul
    have hbb : BASE * BASE = U64_MOD := by decide
    rw [hbb]; exact hcur_lt
  have hdecomp : (a * b + acc + carry) / BASE * BASE + (a * b + acc + carry) % BASE =
      a * b + acc + carry := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  exact ⟨hcur_le, hcur_lt, hmod, hdiv, hdecomp⟩

/-- Unsigned WASM shift (`i64.shr_u 32`) equals Euclidean division by `BASE = 2^32`. -/
theorem shr_u32_eq_div_base (cur : Nat) : cur >>> 32 = cur / BASE := by
  rw [Nat.shiftRight_eq_div_pow, base_eq_pow]

/-- Unsigned WASM mask (`cur &&& 0xFFFFFFFF`) equals Euclidean remainder mod `BASE = 2^32`. -/
theorem mask_u32_eq_mod_base (cur : Nat) : cur &&& LIMB_MASK = cur % BASE := by
  have hm : LIMB_MASK = 2 ^ 32 - 1 := by decide
  rw [hm, Nat.and_two_pow_sub_one_eq_mod, base_eq_pow]

/-! ## Section 3: Carry Propagation, Addition & Schoolbook Multiplication -/

def propagateCarry (c : Nat) : List Nat :=
  if c = 0 then []
  else (c % BASE) :: propagateCarry (c / BASE)
termination_by c
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹c ≠ 0›) (by decide)

theorem evalLimbs_propagateCarry (c : Nat) : evalLimbs (propagateCarry c) = c := by
  unfold propagateCarry
  split
  · next h => subst h; rfl
  · next h =>
    have hlt : c / BASE < c := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    have ih := evalLimbs_propagateCarry (c / BASE)
    simp only [evalLimbs, ih]
    rw [Nat.add_comm]; exact Nat.div_add_mod c BASE
termination_by c

theorem limbsBounded_propagateCarry (c : Nat) : LimbsBounded (propagateCarry c) := by
  unfold propagateCarry
  split
  · intro d hd; cases hd
  · next h =>
    have hlt : c / BASE < c := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    have ih := limbsBounded_propagateCarry (c / BASE)
    intro d hd
    cases List.mem_cons.mp hd with
    | inl heq => subst heq; exact Nat.mod_lt c base_pos
    | inr hmem => exact ih d hmem
termination_by c

def addLimbsCarry : List Nat → List Nat → Nat → List Nat
  | [], ys, c =>
    match ys with
    | [] => propagateCarry c
    | y :: yt => ((y + c) % BASE) :: addLimbsCarry [] yt ((y + c) / BASE)
  | x :: xt, [], c => ((x + c) % BASE) :: addLimbsCarry xt [] ((x + c) / BASE)
  | x :: xt, y :: yt, c => ((x + y + c) % BASE) :: addLimbsCarry xt yt ((x + y + c) / BASE)

theorem evalLimbs_addLimbsCarry (xs ys : List Nat) (c : Nat) :
    evalLimbs (addLimbsCarry xs ys c) = evalLimbs xs + evalLimbs ys + c := by
  induction xs generalizing ys c with
  | nil =>
    induction ys generalizing c with
    | nil => simp [addLimbsCarry, evalLimbs, evalLimbs_propagateCarry]
    | cons y yt ihy =>
      simp only [addLimbsCarry, evalLimbs, ihy, Nat.zero_add, Nat.mul_add]
      have hdm := Nat.div_add_mod (y + c) BASE; omega
  | cons x xt ihx =>
    cases ys with
    | nil =>
      simp only [addLimbsCarry, evalLimbs, ihx, Nat.add_zero, Nat.mul_add]
      have hdm := Nat.div_add_mod (x + c) BASE; omega
    | cons y yt =>
      simp only [addLimbsCarry, evalLimbs, ihx, Nat.mul_add]
      have hdm := Nat.div_add_mod (x + y + c) BASE; omega

theorem limbsBounded_addLimbsCarry (xs ys : List Nat) (c : Nat) :
    LimbsBounded (addLimbsCarry xs ys c) := by
  induction xs generalizing ys c with
  | nil =>
    induction ys generalizing c with
    | nil => simp only [addLimbsCarry]; exact limbsBounded_propagateCarry c
    | cons y yt ihy =>
      intro d hd; simp only [addLimbsCarry] at hd
      cases List.mem_cons.mp hd with
      | inl h => subst h; exact Nat.mod_lt _ base_pos
      | inr h => exact ihy _ d h
  | cons x xt ihx =>
    cases ys with
    | nil =>
      intro d hd; simp only [addLimbsCarry] at hd
      cases List.mem_cons.mp hd with
      | inl h => subst h; exact Nat.mod_lt _ base_pos
      | inr h => exact ihx [] _ d h
    | cons y yt =>
      intro d hd; simp only [addLimbsCarry] at hd
      cases List.mem_cons.mp hd with
      | inl h => subst h; exact Nat.mod_lt _ base_pos
      | inr h => exact ihx yt _ d h

def addLimbs (xs ys : List Nat) : List Nat := trimZeros (addLimbsCarry xs ys 0)

theorem evalLimbs_addLimbs (xs ys : List Nat) :
    evalLimbs (addLimbs xs ys) = evalLimbs xs + evalLimbs ys := by
  simp [addLimbs, evalLimbs_trimZeros, evalLimbs_addLimbsCarry]

theorem isCanonical_addLimbs (xs ys : List Nat) : IsCanonical (addLimbs xs ys) :=
  isCanonical_trimZeros (limbsBounded_addLimbsCarry xs ys 0)

def mulScalarCarry (k : Nat) : List Nat → Nat → List Nat
  | [], c => propagateCarry c
  | x :: xt, c => ((x * k + c) % BASE) :: mulScalarCarry k xt ((x * k + c) / BASE)

theorem evalLimbs_mulScalarCarry (k : Nat) (xs : List Nat) (c : Nat) :
    evalLimbs (mulScalarCarry k xs c) = evalLimbs xs * k + c := by
  induction xs generalizing c with
  | nil => simp [mulScalarCarry, evalLimbs, evalLimbs_propagateCarry]
  | cons x xt ih =>
    simp only [mulScalarCarry, evalLimbs, ih]; rw [Nat.mul_add]
    have hdm := Nat.div_add_mod (x * k + c) BASE
    have hmul : (x + BASE * evalLimbs xt) * k = x * k + BASE * (evalLimbs xt * k) := by
      rw [Nat.add_mul, Nat.mul_assoc]
    omega

theorem limbsBounded_mulScalarCarry (k : Nat) (xs : List Nat) (c : Nat) :
    LimbsBounded (mulScalarCarry k xs c) := by
  induction xs generalizing c with
  | nil => simp only [mulScalarCarry]; exact limbsBounded_propagateCarry c
  | cons x xt ih =>
    intro d hd; simp only [mulScalarCarry] at hd
    cases List.mem_cons.mp hd with
    | inl h => subst h; exact Nat.mod_lt _ base_pos
    | inr h => exact ih _ d h

def mulLimbsRaw : List Nat → List Nat → List Nat
  | [], _ => []
  | x :: xt, ys => addLimbsCarry (mulScalarCarry x ys 0) (0 :: mulLimbsRaw xt ys) 0

theorem evalLimbs_mulLimbsRaw (xs ys : List Nat) :
    evalLimbs (mulLimbsRaw xs ys) = evalLimbs xs * evalLimbs ys := by
  induction xs with
  | nil => simp [mulLimbsRaw, evalLimbs]
  | cons x xt ih =>
    simp only [mulLimbsRaw, evalLimbs_addLimbsCarry, evalLimbs_mulScalarCarry, evalLimbs, ih,
      Nat.add_zero, Nat.zero_add]
    rw [Nat.add_mul, Nat.mul_comm x (evalLimbs ys), Nat.mul_assoc]

theorem limbsBounded_mulLimbsRaw (xs ys : List Nat) : LimbsBounded (mulLimbsRaw xs ys) := by
  cases xs with
  | nil => intro d hd; cases hd
  | cons _ _ => exact limbsBounded_addLimbsCarry _ _ 0

def mulLimbs (xs ys : List Nat) : List Nat := trimZeros (mulLimbsRaw xs ys)

theorem evalLimbs_mulLimbs (xs ys : List Nat) :
    evalLimbs (mulLimbs xs ys) = evalLimbs xs * evalLimbs ys := by
  simp [mulLimbs, evalLimbs_trimZeros, evalLimbs_mulLimbsRaw]

theorem isCanonical_mulLimbs (xs ys : List Nat) : IsCanonical (mulLimbs xs ys) :=
  isCanonical_trimZeros (limbsBounded_mulLimbsRaw xs ys)

/-! ## Section 4: Base-10 Short Division, `fact(25)` Witness & Negative Controls -/

def divMod10 : List Nat → List Nat × Nat
  | [] => ([], 0)
  | d :: ds =>
    let (qs, r) := divMod10 ds
    let cur := r * BASE + d
    ((cur / 10) :: qs, cur % 10)

theorem divMod10_u64_headroom {r d : Nat} (hr : r < 10) (hd : d < BASE) :
    r * BASE + d < U64_MOD ∧ r * BASE + d ≤ U64_MAX := by
  unfold BASE at hd ⊢; unfold U64_MOD U64_MAX; omega

theorem divMod10_spec (xs : List Nat) :
    let (qs, r) := divMod10 xs
    evalLimbs qs * 10 + r = evalLimbs xs ∧ r < 10 := by
  induction xs with
  | nil => simp [divMod10, evalLimbs]
  | cons d ds ih =>
    simp only [divMod10]
    rcases ih with ⟨heq, hr⟩
    have hdm := Nat.div_add_mod ((divMod10 ds).2 * BASE + d) 10
    have hmul : (((divMod10 ds).2 * BASE + d) / 10 + BASE * evalLimbs (divMod10 ds).1) * 10 =
        ((divMod10 ds).2 * BASE + d) / 10 * 10 + BASE * (evalLimbs (divMod10 ds).1 * 10) := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have hmul2 : BASE * evalLimbs ds =
        BASE * (evalLimbs (divMod10 ds).1 * 10) + BASE * (divMod10 ds).2 := by
      rw [← heq, Nat.mul_add]
    have hcomm : (divMod10 ds).2 * BASE = BASE * (divMod10 ds).2 := Nat.mul_comm ..
    refine ⟨?_, Nat.mod_lt _ (by decide)⟩
    simp only [evalLimbs]; omega

def mathFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * mathFact n

def factBigInt : Nat → List Nat
  | 0 => [1]
  | n + 1 => trimZeros (mulScalarCarry (n + 1) (factBigInt n) 0)

theorem evalLimbs_factBigInt (n : Nat) : evalLimbs (factBigInt n) = mathFact n := by
  induction n with
  | zero => simp [factBigInt, mathFact, evalLimbs]
  | succ k ih =>
    simp only [factBigInt, mathFact, evalLimbs_trimZeros, evalLimbs_mulScalarCarry, ih, Nat.add_zero,
      Nat.mul_comm]

theorem isCanonical_factBigInt (n : Nat) : IsCanonical (factBigInt n) := by
  cases n with
  | zero =>
    refine ⟨fun d hd => ?_, by decide⟩
    simp only [factBigInt, List.mem_singleton] at hd; subst hd; decide
  | succ k => exact isCanonical_trimZeros (limbsBounded_mulScalarCarry _ _ _)

theorem fact25_exact_base32_witness :
    factBigInt 25 = [2076180480, 1637855376, 840864] ∧
    evalLimbs (factBigInt 25) = 15511210043330985984000000 := by
  have hev : evalLimbs (factBigInt 25) = 15511210043330985984000000 := by
    rw [evalLimbs_factBigInt]; decide
  have hw : evalLimbs [2076180480, 1637855376, 840864] = 15511210043330985984000000 := by decide
  have hcw : IsCanonical [2076180480, 1637855376, 840864] := by
    refine ⟨fun d hd => ?_, by decide⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide
  exact ⟨canonical_unique (isCanonical_factBigInt 25) hcw (by rw [hev, hw]), hev⟩

/-- Negative control 1: signed `i64` (`< 2^63`) overflows at max base-`2^32` limbs,
    proving why `wasm_rt_embed_bigint.zed` MUST use unsigned `i64.extend_i32_u` + `i64.shr_u`. -/
theorem neg_base32_exceeds_i64_signed_requires_unsigned :
    LIMB_MASK * LIMB_MASK + LIMB_MASK + LIMB_MASK ≥ I64_SIGN_BOUND ∧
    LIMB_MASK * LIMB_MASK + LIMB_MASK + LIMB_MASK ≤ U64_MAX := by decide

/-- Negative control 2: widening limbs to base-`2^33` overflows even unsigned 64-bit `u64`. -/
theorem neg_base33_overflows_u64 :
    let m33 := 2 ^ 33 - 1
    m33 * m33 + m33 + m33 ≥ U64_MOD := by decide

/-- Negative control 3: omitting `trimZeros` breaks representation uniqueness. -/
theorem neg_untrimmed_breaks_uniqueness :
    evalLimbs [1, 0] = evalLimbs [1] ∧ ([1, 0] : List Nat) ≠ [1] := by decide

/-- info: 'ZedVerify.W105WasmBigIntCarrySound.wasm32_u64_mul_add_no_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms wasm32_u64_mul_add_no_overflow
/-- info: 'ZedVerify.W105WasmBigIntCarrySound.evalLimbs_mulLimbs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms evalLimbs_mulLimbs
/-- info: 'ZedVerify.W105WasmBigIntCarrySound.canonical_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms canonical_unique


/-! ## Section 5: Base-10 Decimal Text Extraction (`s1_bi_to_dec`, L81) -/

def div10Limbs (xs : List Nat) : List Nat × Nat :=
  let (qs, r) := divMod10 xs
  (trimZeros qs, r)

theorem divMod10_limbsBounded {xs : List Nat} (hb : LimbsBounded xs) :
    LimbsBounded (divMod10 xs).1 := by
  induction xs with
  | nil => intro d hd; simp [divMod10] at hd
  | cons d ds ih =>
    intro x hx
    simp only [divMod10, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · have hds := divMod10_spec ds
      have hr : (divMod10 ds).2 < 10 := hds.2
      have hd' : d < BASE := hb d (List.mem_cons_self ..)
      unfold BASE at hd' ⊢; omega
    · exact ih (fun y hy => hb y (List.mem_cons_of_mem d hy)) x hmem

theorem div10Limbs_canonical {xs : List Nat} (hb : LimbsBounded xs) :
    IsCanonical (div10Limbs xs).1 :=
  isCanonical_trimZeros (divMod10_limbsBounded hb)

theorem div10Limbs_spec (xs : List Nat) :
    evalLimbs (div10Limbs xs).1 * 10 + (div10Limbs xs).2 = evalLimbs xs ∧
    (div10Limbs xs).2 < 10 := by
  unfold div10Limbs
  simpa only [evalLimbs_trimZeros] using divMod10_spec xs

theorem div10Limbs_lt {xs : List Nat} (hpos : 0 < evalLimbs xs) :
    evalLimbs (div10Limbs xs).1 < evalLimbs xs := by
  have ⟨heq, _⟩ := div10Limbs_spec xs
  omega

def evalDecLE : List Nat → Nat
  | [] => 0
  | d :: ds => d + 10 * evalDecLE ds

def evalDecBE (ds : List Nat) : Nat := evalDecLE ds.reverse

theorem evalDecLE_append (xs ys : List Nat) :
    evalDecLE (xs ++ ys) = evalDecLE xs + 10 ^ xs.length * evalDecLE ys := by
  induction xs with
  | nil => simp [evalDecLE]
  | cons d ds ih =>
    simp only [List.cons_append, List.length_cons, evalDecLE, ih, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 10 (10 ^ ds.length), Nat.add_assoc]

theorem evalDecBE_reverse (ds : List Nat) : evalDecBE ds.reverse = evalDecLE ds := by
  simp [evalDecBE]

theorem evalDecBE_append (xs ys : List Nat) :
    evalDecBE (xs ++ ys) = evalDecBE xs * 10 ^ ys.length + evalDecBE ys := by
  unfold evalDecBE
  rw [List.reverse_append, evalDecLE_append, List.length_reverse, Nat.add_comm, Nat.mul_comm]

def extractDecDigitsFuel : Nat → List Nat → List Nat
  | 0, _ => []
  | fuel + 1, xs =>
    let (q, r) := div10Limbs xs
    match q with
    | [] => [r]
    | _ :: _ => r :: extractDecDigitsFuel fuel q

def extractDecDigits (xs : List Nat) : List Nat :=
  (extractDecDigitsFuel (evalLimbs xs + 1) xs).reverse

private theorem evalLimbs_pos_of_getLast_ne_zero :
    ∀ (xs : List Nat), xs ≠ [] → xs.getLast? ≠ some 0 → 0 < evalLimbs xs
  | [], hne, _ => absurd rfl hne
  | [a], _, hlast => by
    simp only [List.getLast?_singleton, ne_eq, Option.some.injEq] at hlast
    simp only [evalLimbs]; omega
  | a :: b :: bs, _, hlast => by
    have hlast' : (b :: bs).getLast? ≠ some 0 := by simpa [List.getLast?_cons_cons] using hlast
    have ih := evalLimbs_pos_of_getLast_ne_zero (b :: bs) (by simp) hlast'
    have hbp : 0 < BASE := base_pos
    change 0 < a + BASE * evalLimbs (b :: bs)
    have hmul : 0 < BASE * evalLimbs (b :: bs) := Nat.mul_pos hbp ih
    omega

theorem extractDecDigitsFuel_spec :
    ∀ (fuel : Nat) (xs : List Nat),
      evalLimbs xs < fuel → evalDecLE (extractDecDigitsFuel fuel xs) = evalLimbs xs
  | 0, _, h => by omega
  | fuel + 1, xs, h => by
    simp only [extractDecDigitsFuel]
    have ⟨heq, _⟩ := div10Limbs_spec xs
    cases hq : (div10Limbs xs).1 with
    | nil =>
      simp only [evalDecLE, Nat.mul_zero, Nat.add_zero]
      rw [hq, evalLimbs, Nat.zero_mul, Nat.zero_add] at heq
      exact heq
    | cons q0 qs =>
      simp only [evalDecLE]
      have hlt : evalLimbs (q0 :: qs) < fuel := by
        rw [hq] at heq
        have hlast : (q0 :: qs).getLast? ≠ some 0 := by
          have h0 : (div10Limbs xs).1.getLast? ≠ some 0 := by
            unfold div10Limbs
            exact trimZeros_getLast_ne_zero _
          rwa [hq] at h0
        have hqpos : 0 < evalLimbs (q0 :: qs) := evalLimbs_pos_of_getLast_ne_zero (q0 :: qs) (by simp) hlast
        omega
      rw [extractDecDigitsFuel_spec fuel (q0 :: qs) hlt]
      rw [hq] at heq
      omega

theorem extractDecDigitsFuel_digits_lt_10 :
    ∀ (fuel : Nat) (xs : List Nat) (d : Nat),
      d ∈ extractDecDigitsFuel fuel xs → d < 10
  | 0, _, _, hd => by simp [extractDecDigitsFuel] at hd
  | fuel + 1, xs, d, hd => by
    simp only [extractDecDigitsFuel] at hd
    have hr : (div10Limbs xs).2 < 10 := (div10Limbs_spec xs).2
    cases hq : (div10Limbs xs).1 with
    | nil =>
      rw [hq] at hd
      simp only [List.mem_singleton] at hd
      subst hd; exact hr
    | cons q0 qs =>
      rw [hq] at hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hmem
      · exact hr
      · exact extractDecDigitsFuel_digits_lt_10 fuel (q0 :: qs) d hmem

theorem extractDecDigits_evalDecBE (xs : List Nat) :
    evalDecBE (extractDecDigits xs) = evalLimbs xs := by
  unfold extractDecDigits
  rw [evalDecBE_reverse]
  exact extractDecDigitsFuel_spec (evalLimbs xs + 1) xs (Nat.lt_succ_self _)

theorem extractDecDigits_digits_lt_10 (xs : List Nat) (d : Nat)
    (hd : d ∈ extractDecDigits xs) : d < 10 := by
  unfold extractDecDigits at hd
  rw [List.mem_reverse] at hd
  exact extractDecDigitsFuel_digits_lt_10 (evalLimbs xs + 1) xs d hd

theorem factBigInt_decimal_exact (n : Nat) :
    evalDecBE (extractDecDigits (factBigInt n)) = mathFact n := by
  rw [extractDecDigits_evalDecBE, evalLimbs_factBigInt]

theorem fact25_decimal_be_witness :
    evalDecBE [1, 5, 5, 1, 1, 2, 1, 0, 0, 4, 3, 3, 3, 0, 9, 8, 5, 9, 8, 4, 0, 0, 0, 0, 0, 0] =
      evalLimbs (factBigInt 25) := by
  rw [fact25_exact_base32_witness.2]; decide

/-- info: 'ZedVerify.W105WasmBigIntCarrySound.extractDecDigits_evalDecBE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms extractDecDigits_evalDecBE
/-- info: 'ZedVerify.W105WasmBigIntCarrySound.factBigInt_decimal_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms factBigInt_decimal_exact

end ZedVerify.W105WasmBigIntCarrySound
