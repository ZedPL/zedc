/-
  Arbitrary-Precision Signed BigInt Base-2^64 Limb Addition, Subtraction &
  Karatsuba Multiplication Exactness
  Zero-trust Lean 4.36 formal proof for ZedPL/zedc (w86_lean_34_bigint_limb_mul).

  Scope:
  - Base-2^64 little-endian limb representation and canonical sign-magnitude BigInt state
  - Normalization, trailing-zero stripping, canonicality, and injectivity (no `-0`)
  - Unsigned limb addition with carry propagation and carry-bound preservation
  - Unsigned limb comparison and borrowing subtraction exactness
  - Signed BigInt addition and subtraction exactness and canonicality
  - Limb shifting, splitting, schoolbook multiplication, and recursive Karatsuba
    multiplication exactness + structural equivalence to schoolbook multiplication
  - BigInt IR operation soundness and master soundness theorem
  - 5 negative-control counterexample/refutation theorems
-/

namespace ZedVerify.BigIntKaratsubaLimbCarrySound

/-! ## 1. Base-2^64 Constants, State & IR Definitions -/

/-- Base `2^64` for 64-bit unsigned machine limbs. -/
def BASE : Nat := 18446744073709551616

theorem base_eq_pow : BASE = 2 ^ 64 := by decide

theorem base_pos : 0 < BASE := by decide

theorem base_ge_two : 2 ≤ BASE := by decide

/-- Sign-magnitude arbitrary-precision integer with little-endian base-`2^64` limbs. -/
structure BigInt where
  neg   : Bool
  limbs : List Nat
deriving DecidableEq, Repr

/-- Canonical zero value (`+0` with empty limb list). -/
def BigInt.zero : BigInt := ⟨false, []⟩

/-- Every limb strictly below `BASE = 2^64`. -/
def ValidLimbs : List Nat → Prop
  | [] => True
  | x :: xs => x < BASE ∧ ValidLimbs xs

/-- Little-endian base-`2^64` evaluation of a limb list into `Nat`. -/
def evalLimbs : List Nat → Nat
  | [] => 0
  | x :: xs => x + BASE * evalLimbs xs

/-- No trailing zero limbs (so the most-significant limb, if any, is nonzero). -/
def isCanonicalLimbs : List Nat → Prop
  | [] => True
  | [x] => x ≠ 0
  | _ :: y :: rest => isCanonicalLimbs (y :: rest)

/-- Strip all trailing zero limbs from a little-endian limb list. -/
def stripZeros : List Nat → List Nat
  | [] => []
  | x :: xs =>
    match stripZeros xs with
    | [] => if x = 0 then [] else [x]
    | r => x :: r

/-- Full canonical invariant for a signed `BigInt`: valid limbs, no trailing zeros, no `-0`. -/
def isCanonical (b : BigInt) : Prop :=
  ValidLimbs b.limbs ∧ isCanonicalLimbs b.limbs ∧ (b.limbs = [] → b.neg = false)

/-- Normalize a signed `BigInt` into canonical form. -/
def normalize (b : BigInt) : BigInt :=
  match stripZeros b.limbs with
  | [] => BigInt.zero
  | nl => ⟨b.neg, nl⟩

/-- Mathematical integer denotation of a signed `BigInt`. -/
def evalSigned (b : BigInt) : Int :=
  if b.neg then -(evalLimbs b.limbs : Int) else (evalLimbs b.limbs : Int)

/-- Negate a signed `BigInt`, preserving canonical zero. -/
def negateSigned (b : BigInt) : BigInt :=
  match stripZeros b.limbs with
  | [] => BigInt.zero
  | nl => ⟨!b.neg, nl⟩

/-! ## 2. Representation, Normalization & Injectivity Lemmas -/

theorem validLimbs_append (xs ys : List Nat) :
    ValidLimbs (xs ++ ys) ↔ ValidLimbs xs ∧ ValidLimbs ys := by
  induction xs with
  | nil => simp [ValidLimbs]
  | cons x xs ih =>
    simp [ValidLimbs, ih, and_assoc]

theorem evalLimbs_append (xs ys : List Nat) :
    evalLimbs (xs ++ ys) = evalLimbs xs + BASE ^ xs.length * evalLimbs ys := by
  induction xs with
  | nil => simp [evalLimbs]
  | cons x xs ih =>
    simp only [List.cons_append, evalLimbs, ih, List.length_cons, Nat.pow_succ]
    have hmul : BASE * (evalLimbs xs + BASE ^ xs.length * evalLimbs ys) =
        BASE * evalLimbs xs + BASE ^ xs.length * BASE * evalLimbs ys := by
      rw [Nat.mul_add]
      congr 1
      rw [← Nat.mul_assoc, Nat.mul_comm BASE (BASE ^ xs.length)]
    omega

theorem evalLimbs_lt_pow (xs : List Nat) (h : ValidLimbs xs) :
    evalLimbs xs < BASE ^ xs.length := by
  induction xs with
  | nil => simp [evalLimbs]
  | cons x xs ih =>
    rcases h with ⟨hx, hxs⟩
    have hrec := ih hxs
    simp only [evalLimbs, List.length_cons, Nat.pow_succ]
    have hstep : BASE * (evalLimbs xs + 1) ≤ BASE * BASE ^ xs.length :=
      Nat.mul_le_mul_left BASE hrec
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm BASE (BASE ^ xs.length)] at hstep
    omega

theorem stripZeros_eval (xs : List Nat) : evalLimbs (stripZeros xs) = evalLimbs xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [stripZeros]
    cases h : stripZeros xs with
    | nil =>
      rw [h] at ih
      simp only [evalLimbs] at ih
      by_cases hx : x = 0
      · subst hx; simp [evalLimbs, ← ih]
      · simp [hx, evalLimbs, ← ih]
    | cons r rs =>
      rw [h] at ih
      change x + BASE * evalLimbs (r :: rs) = x + BASE * evalLimbs xs
      rw [ih]

theorem stripZeros_valid (xs : List Nat) (h : ValidLimbs xs) :
    ValidLimbs (stripZeros xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rcases h with ⟨hx, hxs⟩
    have hrec := ih hxs
    simp only [stripZeros]
    cases hst : stripZeros xs with
    | nil =>
      by_cases hx0 : x = 0
      · simp [hx0, ValidLimbs]
      · simp [hx0, ValidLimbs, hx]
    | cons r rs =>
      rw [hst] at hrec
      exact ⟨hx, hrec⟩

theorem stripZeros_canonical (xs : List Nat) : isCanonicalLimbs (stripZeros xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    simp only [stripZeros]
    cases hst : stripZeros xs with
    | nil =>
      by_cases hx0 : x = 0
      · simp [hx0, isCanonicalLimbs]
      · simp [hx0, isCanonicalLimbs]
    | cons r rs =>
      rw [hst] at ih
      exact ih

theorem canonicalLimbs_eval_pos (xs : List Nat) (hc : isCanonicalLimbs xs) (hne : xs ≠ []) :
    0 < evalLimbs xs := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [isCanonicalLimbs] at hc
      simp only [evalLimbs]
      omega
    | cons y ys =>
      have hpos := ih hc (List.cons_ne_nil y ys)
      have hb := base_pos
      have hmul : 0 < BASE * evalLimbs (y :: ys) := Nat.mul_pos hb hpos
      change 0 < x + BASE * evalLimbs (y :: ys)
      omega

theorem stripZeros_nil_iff (xs : List Nat) : stripZeros xs = [] ↔ evalLimbs xs = 0 := by
  constructor
  · intro h
    rw [← stripZeros_eval xs, h]
    rfl
  · intro h
    cases hst : stripZeros xs with
    | nil => rfl
    | cons r rs =>
      have hpos := canonicalLimbs_eval_pos (r :: rs)
        (by rw [← hst]; exact stripZeros_canonical xs) (List.cons_ne_nil r rs)
      rw [← hst, stripZeros_eval] at hpos
      omega

theorem normalize_eval (b : BigInt) : evalSigned (normalize b) = evalSigned b := by
  simp only [normalize]
  cases hst : stripZeros b.limbs with
  | nil =>
    have hz : evalLimbs b.limbs = 0 := (stripZeros_nil_iff b.limbs).mp hst
    cases hneg : b.neg <;> simp [BigInt.zero, evalSigned, evalLimbs, hz, hneg]
  | cons r rs =>
    have hev : evalLimbs (r :: rs) = evalLimbs b.limbs := by
      rw [← hst, stripZeros_eval]
    cases hneg : b.neg <;> simp [evalSigned, hev, hneg]

theorem normalize_canonical (b : BigInt) (h : ValidLimbs b.limbs) :
    isCanonical (normalize b) := by
  simp only [normalize]
  cases hst : stripZeros b.limbs with
  | nil =>
    refine ⟨trivial, trivial, fun _ => rfl⟩
  | cons r rs =>
    have hv := stripZeros_valid b.limbs h
    have hc := stripZeros_canonical b.limbs
    rw [hst] at hv hc
    exact ⟨hv, hc, fun hnil => absurd hnil (List.cons_ne_nil r rs)⟩

theorem negateSigned_eval (b : BigInt) : evalSigned (negateSigned b) = -evalSigned b := by
  simp only [negateSigned]
  cases hst : stripZeros b.limbs with
  | nil =>
    have hz : evalLimbs b.limbs = 0 := (stripZeros_nil_iff b.limbs).mp hst
    cases hneg : b.neg <;> simp [BigInt.zero, evalSigned, evalLimbs, hz, hneg]
  | cons r rs =>
    have hev : evalLimbs (r :: rs) = evalLimbs b.limbs := by
      rw [← hst, stripZeros_eval]
    cases hneg : b.neg <;> simp [evalSigned, hev, hneg]

theorem negateSigned_canonical (b : BigInt) (h : ValidLimbs b.limbs) :
    isCanonical (negateSigned b) := by
  simp only [negateSigned]
  cases hst : stripZeros b.limbs with
  | nil =>
    refine ⟨trivial, trivial, fun _ => rfl⟩
  | cons r rs =>
    have hv := stripZeros_valid b.limbs h
    have hc := stripZeros_canonical b.limbs
    rw [hst] at hv hc
    exact ⟨hv, hc, fun hnil => absurd hnil (List.cons_ne_nil r rs)⟩

theorem canonical_zero_unique (b : BigInt) (hc : isCanonical b) (hz : evalSigned b = 0) :
    b = BigInt.zero := by
  rcases hc with ⟨_, hcl, hneg0⟩
  cases hl : b.limbs with
  | nil =>
    have hnf : b.neg = false := hneg0 hl
    cases b
    simp only at hl hnf
    subst hl; subst hnf; rfl
  | cons x xs =>
    rw [hl] at hcl
    have hpos := canonicalLimbs_eval_pos (x :: xs) hcl (List.cons_ne_nil x xs)
    cases hneg : b.neg
    · simp only [evalSigned, hl, hneg, Bool.false_eq_true, ↓reduceIte] at hz
      omega
    · simp only [evalSigned, hl, hneg, ↓reduceIte] at hz
      omega

theorem evalLimbs_injective_on_canonical (a b : List Nat)
    (hva : ValidLimbs a) (hvb : ValidLimbs b)
    (hca : isCanonicalLimbs a) (hcb : isCanonicalLimbs b)
    (heq : evalLimbs a = evalLimbs b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys =>
      have hpos := canonicalLimbs_eval_pos (y :: ys) hcb (List.cons_ne_nil y ys)
      change 0 = evalLimbs (y :: ys) at heq
      omega
  | cons x xs ih =>
    cases b with
    | nil =>
      have hpos := canonicalLimbs_eval_pos (x :: xs) hca (List.cons_ne_nil x xs)
      change evalLimbs (x :: xs) = 0 at heq
      omega
    | cons y ys =>
      rcases hva with ⟨hx, hvxs⟩
      rcases hvb with ⟨hy, hvys⟩
      simp only [evalLimbs] at heq
      have hxy : x = y := by
        have h1 : (x + BASE * evalLimbs xs) % BASE = x := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
        have h2 : (y + BASE * evalLimbs ys) % BASE = y := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
        rw [← h1, heq, h2]
      subst hxy
      have htail : evalLimbs xs = evalLimbs ys := by
        have hb := base_pos
        have hmul : BASE * evalLimbs xs = BASE * evalLimbs ys := by omega
        exact Nat.eq_of_mul_eq_mul_left hb hmul
      have hcxs : isCanonicalLimbs xs := by
        cases xs with
        | nil => trivial
        | cons _ _ => exact hca
      have hcys : isCanonicalLimbs ys := by
        cases ys with
        | nil => trivial
        | cons _ _ => exact hcb
      rw [ih ys hvxs hvys hcxs hcys htail]

theorem canonical_eval_injective (a b : BigInt)
    (ha : isCanonical a) (hb : isCanonical b)
    (heq : evalSigned a = evalSigned b) : a = b := by
  rcases ha with ⟨hva, hca, hna⟩
  rcases hb with ⟨hvb, hcb, hnb⟩
  cases hna_val : a.neg <;> cases hnb_val : b.neg
  · simp only [evalSigned, hna_val, hnb_val, Bool.false_eq_true, ↓reduceIte] at heq
    have hnat : evalLimbs a.limbs = evalLimbs b.limbs := by omega
    have hlimbs := evalLimbs_injective_on_canonical a.limbs b.limbs hva hvb hca hcb hnat
    cases a; cases b; simp only at hna_val hnb_val hlimbs
    subst hna_val; subst hnb_val; subst hlimbs; rfl
  · simp only [evalSigned, hna_val, hnb_val, Bool.false_eq_true, ↓reduceIte] at heq
    have hzb : evalLimbs b.limbs = 0 := by omega
    have hlb : b.limbs = [] := by
      cases hl : b.limbs with
      | nil => rfl
      | cons y ys =>
        rw [hl] at hcb hzb
        have hpos := canonicalLimbs_eval_pos (y :: ys) hcb (List.cons_ne_nil y ys)
        omega
    have hbf := hnb hlb
    rw [hnb_val] at hbf
    exact absurd hbf (by decide)
  · simp only [evalSigned, hna_val, hnb_val, Bool.false_eq_true, ↓reduceIte] at heq
    have hza : evalLimbs a.limbs = 0 := by omega
    have hla : a.limbs = [] := by
      cases hl : a.limbs with
      | nil => rfl
      | cons x xs =>
        rw [hl] at hca hza
        have hpos := canonicalLimbs_eval_pos (x :: xs) hca (List.cons_ne_nil x xs)
        omega
    have haf := hna hla
    rw [hna_val] at haf
    exact absurd haf (by decide)
  · simp only [evalSigned, hna_val, hnb_val, ↓reduceIte] at heq
    have hnat : evalLimbs a.limbs = evalLimbs b.limbs := by omega
    have hlimbs := evalLimbs_injective_on_canonical a.limbs b.limbs hva hvb hca hcb hnat
    cases a; cases b; simp only at hna_val hnb_val hlimbs
    subst hna_val; subst hnb_val; subst hlimbs; rfl

/-! ## 3. Base-2^64 Unsigned Limb Addition & Carry Propagation -/

/-- Little-endian base-`2^64` limb addition with incoming carry `c`. -/
def addLimbsCarry : List Nat → List Nat → Nat → List Nat
  | [], [], c => if c = 0 then [] else [c]
  | x :: xs, [], c =>
    let s := x + c
    (s % BASE) :: addLimbsCarry xs [] (s / BASE)
  | [], y :: ys, c =>
    let s := y + c
    (s % BASE) :: addLimbsCarry [] ys (s / BASE)
  | x :: xs, y :: ys, c =>
    let s := x + y + c
    (s % BASE) :: addLimbsCarry xs ys (s / BASE)

/-- Unsigned limb addition (`c = 0`). -/
def addLimbs (a b : List Nat) : List Nat := addLimbsCarry a b 0

theorem addLimbsCarry_eval (a b : List Nat) (c : Nat) :
    evalLimbs (addLimbsCarry a b c) = evalLimbs a + evalLimbs b + c := by
  induction a generalizing b c with
  | nil =>
    induction b generalizing c with
    | nil =>
      by_cases hc : c = 0
      · subst hc; simp [addLimbsCarry, evalLimbs]
      · simp [addLimbsCarry, hc, evalLimbs]
    | cons y ys ihb =>
      simp only [addLimbsCarry, evalLimbs]
      rw [ihb ((y + c) / BASE)]
      simp only [evalLimbs]
      have hdm : (y + c) % BASE + BASE * ((y + c) / BASE) = y + c := Nat.mod_add_div (y + c) BASE
      have hmul : BASE * (0 + evalLimbs ys + (y + c) / BASE) =
          BASE * evalLimbs ys + BASE * ((y + c) / BASE) := by
        rw [Nat.zero_add, Nat.mul_add]
      omega
  | cons x xs iha =>
    cases b with
    | nil =>
      simp only [addLimbsCarry, evalLimbs]
      rw [iha [] ((x + c) / BASE)]
      simp only [evalLimbs]
      have hdm : (x + c) % BASE + BASE * ((x + c) / BASE) = x + c := Nat.mod_add_div (x + c) BASE
      have hmul : BASE * (evalLimbs xs + 0 + (x + c) / BASE) =
          BASE * evalLimbs xs + BASE * ((x + c) / BASE) := by
        rw [Nat.add_zero, Nat.mul_add]
      omega
    | cons y ys =>
      simp only [addLimbsCarry, evalLimbs]
      rw [iha ys ((x + y + c) / BASE)]
      have hdm : (x + y + c) % BASE + BASE * ((x + y + c) / BASE) = x + y + c :=
        Nat.mod_add_div (x + y + c) BASE
      have hmul : BASE * (evalLimbs xs + evalLimbs ys + (x + y + c) / BASE) =
          BASE * evalLimbs xs + BASE * evalLimbs ys + BASE * ((x + y + c) / BASE) := by
        rw [Nat.mul_add, Nat.mul_add]
      omega

theorem addLimbsCarry_valid (a b : List Nat) (c : Nat)
    (ha : ValidLimbs a) (hb : ValidLimbs b) (hc : c < BASE) :
    ValidLimbs (addLimbsCarry a b c) := by
  induction a generalizing b c with
  | nil =>
    induction b generalizing c with
    | nil =>
      by_cases hc0 : c = 0
      · simp [addLimbsCarry, hc0, ValidLimbs]
      · simp [addLimbsCarry, hc0, ValidLimbs, hc]
    | cons y ys ihb =>
      rcases hb with ⟨hy, hys⟩
      simp only [addLimbsCarry, ValidLimbs]
      refine ⟨Nat.mod_lt _ base_pos, ihb _ hys ?_⟩
      have hb2 := base_ge_two
      have hdiv : (y + c) / BASE < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
  | cons x xs iha =>
    rcases ha with ⟨hx, hxs⟩
    cases b with
    | nil =>
      simp only [addLimbsCarry, ValidLimbs]
      refine ⟨Nat.mod_lt _ base_pos, iha [] _ hxs trivial ?_⟩
      have hb2 := base_ge_two
      have hdiv : (x + c) / BASE < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
    | cons y ys =>
      rcases hb with ⟨hy, hys⟩
      simp only [addLimbsCarry, ValidLimbs]
      refine ⟨Nat.mod_lt _ base_pos, iha ys _ hxs hys ?_⟩
      have hdiv : (x + y + c) / BASE < 3 := Nat.div_lt_of_lt_mul (by omega)
      have hgt : 3 ≤ BASE := by decide
      omega

theorem addLimbsCarry_length_le (a b : List Nat) (c : Nat) :
    (addLimbsCarry a b c).length ≤ max a.length b.length + 1 := by
  induction a generalizing b c with
  | nil =>
    induction b generalizing c with
    | nil =>
      by_cases hc0 : c = 0 <;> simp [addLimbsCarry, hc0]
    | cons y ys ihb =>
      simp only [addLimbsCarry, List.length_cons, List.length_nil]
      have hrec := ihb ((y + c) / BASE)
      simp only [List.length_nil] at hrec
      omega
  | cons x xs iha =>
    cases b with
    | nil =>
      simp only [addLimbsCarry, List.length_cons, List.length_nil]
      have hrec := iha [] ((x + c) / BASE)
      simp only [List.length_nil] at hrec
      omega
    | cons y ys =>
      simp only [addLimbsCarry, List.length_cons]
      have hrec := iha ys ((x + y + c) / BASE)
      omega

theorem addLimbs_eval (a b : List Nat) :
    evalLimbs (addLimbs a b) = evalLimbs a + evalLimbs b := by
  simp [addLimbs, addLimbsCarry_eval]

theorem addLimbs_valid (a b : List Nat) (ha : ValidLimbs a) (hb : ValidLimbs b) :
    ValidLimbs (addLimbs a b) :=
  addLimbsCarry_valid a b 0 ha hb base_pos

theorem addLimbs_length_le (a b : List Nat) :
    (addLimbs a b).length ≤ max a.length b.length + 1 :=
  addLimbsCarry_length_le a b 0

/-! ## 4. Unsigned Limb Comparison & Borrowing Subtraction -/

/-- Decidable check that every limb in a list is `0`. -/
def isZeroLimbs : List Nat → Bool
  | [] => true
  | x :: xs => decide (x = 0) && isZeroLimbs xs

theorem isZeroLimbs_iff (xs : List Nat) : isZeroLimbs xs = true ↔ evalLimbs xs = 0 := by
  induction xs with
  | nil => simp [isZeroLimbs, evalLimbs]
  | cons x xs ih =>
    simp only [isZeroLimbs, Bool.and_eq_true, decide_eq_true_eq, ih, evalLimbs]
    have hb := base_pos
    constructor
    · rintro ⟨hx, hxs⟩; simp [hx, hxs]
    · intro h
      have hx : x = 0 := by omega
      have hmul : BASE * evalLimbs xs = 0 := by omega
      have hxs : evalLimbs xs = 0 := by
        rcases Nat.mul_eq_zero.mp hmul with h0 | h0
        · omega
        · exact h0
      exact ⟨hx, hxs⟩

/-- Limb-by-limb magnitude comparison on little-endian base-`2^64` limb lists. -/
def cmpLimbs : List Nat → List Nat → Ordering
  | [], [] => .eq
  | x :: xs, [] => if x = 0 && isZeroLimbs xs then .eq else .gt
  | [], y :: ys => if y = 0 && isZeroLimbs ys then .eq else .lt
  | x :: xs, y :: ys =>
    match cmpLimbs xs ys with
    | .eq => compare x y
    | ord => ord

theorem cmpLimbs_spec (a b : List Nat) (ha : ValidLimbs a) (hb : ValidLimbs b) :
    match cmpLimbs a b with
    | .lt => evalLimbs a < evalLimbs b
    | .eq => evalLimbs a = evalLimbs b
    | .gt => evalLimbs b < evalLimbs a := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [cmpLimbs, evalLimbs]
    | cons y ys =>
      simp only [cmpLimbs, evalLimbs]
      by_cases hcond : y = 0 ∧ isZeroLimbs ys = true
      · rcases hcond with ⟨hy0, hys0⟩
        have hys := (isZeroLimbs_iff ys).mp hys0
        simp [hy0, hys0, hys]
      · simp only [Bool.and_eq_true, decide_eq_true_eq, hcond, ↓reduceIte]
        have hbpos := base_pos
        by_cases hy0 : y = 0
        · have hys0 : isZeroLimbs ys ≠ true := fun ht => hcond ⟨hy0, ht⟩
          have hys_nz : evalLimbs ys ≠ 0 := fun hz => hys0 ((isZeroLimbs_iff ys).mpr hz)
          have hmul : 0 < BASE * evalLimbs ys := Nat.mul_pos hbpos (Nat.pos_of_ne_zero hys_nz)
          omega
        · omega
  | cons x xs ih =>
    rcases ha with ⟨hx, hvxs⟩
    cases b with
    | nil =>
      simp only [cmpLimbs, evalLimbs]
      by_cases hcond : x = 0 ∧ isZeroLimbs xs = true
      · rcases hcond with ⟨hx0, hxs0⟩
        have hxs := (isZeroLimbs_iff xs).mp hxs0
        simp [hx0, hxs0, hxs]
      · simp only [Bool.and_eq_true, decide_eq_true_eq, hcond, ↓reduceIte]
        have hbpos := base_pos
        by_cases hx0 : x = 0
        · have hxs0 : isZeroLimbs xs ≠ true := fun ht => hcond ⟨hx0, ht⟩
          have hxs_nz : evalLimbs xs ≠ 0 := fun hz => hxs0 ((isZeroLimbs_iff xs).mpr hz)
          have hmul : 0 < BASE * evalLimbs xs := Nat.mul_pos hbpos (Nat.pos_of_ne_zero hxs_nz)
          omega
        · omega
    | cons y ys =>
      rcases hb with ⟨hy, hvys⟩
      have hrec := ih ys hvxs hvys
      simp only [cmpLimbs]
      cases hcmp : cmpLimbs xs ys with
      | lt =>
        rw [hcmp] at hrec
        simp only [evalLimbs]
        have hstep : BASE * (evalLimbs xs + 1) ≤ BASE * evalLimbs ys :=
          Nat.mul_le_mul_left BASE hrec
        rw [Nat.mul_add, Nat.mul_one] at hstep
        omega
      | gt =>
        rw [hcmp] at hrec
        simp only [evalLimbs]
        have hstep : BASE * (evalLimbs ys + 1) ≤ BASE * evalLimbs xs :=
          Nat.mul_le_mul_left BASE hrec
        rw [Nat.mul_add, Nat.mul_one] at hstep
        omega
      | eq =>
        rw [hcmp] at hrec
        simp only [evalLimbs, hrec]
        by_cases hlt : x < y
        · have hc : compare x y = .lt := by
            show compareOfLessAndEq x y = .lt
            simp [compareOfLessAndEq, hlt]
          rw [hc]; omega
        · by_cases heq : x = y
          · subst heq
            have hc : compare x x = .eq := by
              show compareOfLessAndEq x x = .eq
              simp [compareOfLessAndEq]
            rw [hc]
          · have hgt : y < x := by omega
            have hc : compare x y = .gt := by
              show compareOfLessAndEq x y = .gt
              simp [compareOfLessAndEq, hlt, heq]
            rw [hc]; omega

/-- Little-endian base-`2^64` limb subtraction with incoming borrow `bor ∈ {0, 1}`. -/
def subLimbsBorrow : List Nat → List Nat → Nat → List Nat
  | [], _, _ => []
  | x :: xs, [], bor =>
    if x ≥ bor then (x - bor) :: xs
    else (x + BASE - bor) :: subLimbsBorrow xs [] 1
  | x :: xs, y :: ys, bor =>
    if x ≥ y + bor then (x - (y + bor)) :: subLimbsBorrow xs ys 0
    else (x + BASE - (y + bor)) :: subLimbsBorrow xs ys 1

/-- Unsigned limb subtraction (`bor = 0`), valid whenever `evalLimbs a ≥ evalLimbs b`. -/
def subLimbs (a b : List Nat) : List Nat := subLimbsBorrow a b 0

theorem subLimbsBorrow_valid (a b : List Nat) (bor : Nat)
    (ha : ValidLimbs a) (hb : ValidLimbs b) (hbor : bor ≤ 1) :
    ValidLimbs (subLimbsBorrow a b bor) := by
  induction a generalizing b bor with
  | nil => trivial
  | cons x xs ih =>
    rcases ha with ⟨hx, hxs⟩
    cases b with
    | nil =>
      simp only [subLimbsBorrow]
      split
      · exact ⟨by omega, hxs⟩
      · exact ⟨by omega, ih [] 1 hxs trivial (Nat.le_refl 1)⟩
    | cons y ys =>
      rcases hb with ⟨hy, hys⟩
      simp only [subLimbsBorrow]
      split
      · exact ⟨by omega, ih ys 0 hxs hys (Nat.zero_le 1)⟩
      · exact ⟨by omega, ih ys 1 hxs hys (Nat.le_refl 1)⟩

theorem subLimbsBorrow_eval (a b : List Nat) (bor : Nat)
    (ha : ValidLimbs a) (hb : ValidLimbs b) (hbor : bor ≤ 1)
    (hge : evalLimbs b + bor ≤ evalLimbs a) :
    evalLimbs (subLimbsBorrow a b bor) + evalLimbs b + bor = evalLimbs a := by
  induction a generalizing b bor with
  | nil =>
    simp only [subLimbsBorrow, evalLimbs] at hge ⊢
    omega
  | cons x xs ih =>
    rcases ha with ⟨hx, hxs⟩
    cases b with
    | nil =>
      simp only [subLimbsBorrow]
      split
      · simp only [evalLimbs]; omega
      · rename_i hlt
        simp only [evalLimbs] at hge ⊢
        have hxs_ge : 1 ≤ evalLimbs xs := by
          rcases Nat.eq_zero_or_pos (evalLimbs xs) with h0 | hpos
          · rw [h0] at hge; omega
          · exact hpos
        have hrec := ih [] 1 hxs trivial (Nat.le_refl 1) (by simp only [evalLimbs]; omega)
        simp only [evalLimbs] at hrec
        have hmul : BASE * (evalLimbs (subLimbsBorrow xs [] 1) + 1) = BASE * evalLimbs xs := by
          rw [hrec]
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
    | cons y ys =>
      rcases hb with ⟨hy, hys⟩
      simp only [subLimbsBorrow]
      split
      · rename_i hge_xy
        simp only [evalLimbs] at hge ⊢
        have htail_ge : evalLimbs ys ≤ evalLimbs xs := by
          by_cases hle : evalLimbs ys ≤ evalLimbs xs
          · exact hle
          · have hstep : BASE * (evalLimbs xs + 1) ≤ BASE * evalLimbs ys :=
              Nat.mul_le_mul_left BASE (by omega)
            rw [Nat.mul_add, Nat.mul_one] at hstep
            omega
        have hrec := ih ys 0 hxs hys (Nat.zero_le 1) (by omega)
        have hmul : BASE * (evalLimbs (subLimbsBorrow xs ys 0) + evalLimbs ys) =
            BASE * evalLimbs xs := by
          rw [Nat.add_zero] at hrec; rw [hrec]
        rw [Nat.mul_add] at hmul
        omega
      · rename_i hlt_xy
        simp only [evalLimbs] at hge ⊢
        have htail_ge : evalLimbs ys + 1 ≤ evalLimbs xs := by
          by_cases hle : evalLimbs ys + 1 ≤ evalLimbs xs
          · exact hle
          · have hle_tail : evalLimbs xs ≤ evalLimbs ys := by omega
            have hstep : BASE * evalLimbs xs ≤ BASE * evalLimbs ys :=
              Nat.mul_le_mul_left BASE hle_tail
            omega
        have hrec := ih ys 1 hxs hys (Nat.le_refl 1) htail_ge
        have hmul : BASE * (evalLimbs (subLimbsBorrow xs ys 1) + evalLimbs ys + 1) =
            BASE * evalLimbs xs := by
          rw [hrec]
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hmul
        omega

theorem subLimbs_valid (a b : List Nat) (ha : ValidLimbs a) (hb : ValidLimbs b) :
    ValidLimbs (subLimbs a b) :=
  subLimbsBorrow_valid a b 0 ha hb (Nat.zero_le 1)

theorem subLimbs_eval (a b : List Nat) (ha : ValidLimbs a) (hb : ValidLimbs b)
    (hge : evalLimbs b ≤ evalLimbs a) :
    evalLimbs (subLimbs a b) + evalLimbs b = evalLimbs a := by
  have h := subLimbsBorrow_eval a b 0 ha hb (Nat.zero_le 1) (by omega)
  simp only [subLimbs, Nat.add_zero] at h ⊢
  exact h

/-! ## 5. Signed BigInt Addition & Subtraction Exactness -/

/-- Exact arbitrary-precision signed BigInt addition. -/
def addSigned (a b : BigInt) : BigInt :=
  if a.neg = b.neg then
    normalize ⟨a.neg, addLimbs a.limbs b.limbs⟩
  else
    match cmpLimbs a.limbs b.limbs with
    | .eq => BigInt.zero
    | .gt => normalize ⟨a.neg, subLimbs a.limbs b.limbs⟩
    | .lt => normalize ⟨b.neg, subLimbs b.limbs a.limbs⟩

/-- Exact arbitrary-precision signed BigInt subtraction. -/
def subSigned (a b : BigInt) : BigInt :=
  addSigned a (negateSigned b)

theorem addSigned_canonical (a b : BigInt) (ha : ValidLimbs a.limbs) (hb : ValidLimbs b.limbs) :
    isCanonical (addSigned a b) := by
  simp only [addSigned]
  split
  · exact normalize_canonical _ (addLimbs_valid a.limbs b.limbs ha hb)
  · cases cmpLimbs a.limbs b.limbs
    · exact normalize_canonical _ (subLimbs_valid b.limbs a.limbs hb ha)
    · exact ⟨trivial, trivial, fun _ => rfl⟩
    · exact normalize_canonical _ (subLimbs_valid a.limbs b.limbs ha hb)

theorem addSigned_eval (a b : BigInt) (ha : ValidLimbs a.limbs) (hb : ValidLimbs b.limbs) :
    evalSigned (addSigned a b) = evalSigned a + evalSigned b := by
  simp only [addSigned]
  split
  · rename_i hsame
    rw [normalize_eval]
    cases hna : a.neg <;> cases hnb : b.neg
    · simp only [evalSigned, hna, hnb, addLimbs_eval, Bool.false_eq_true, ↓reduceIte]; omega
    · rw [hna, hnb] at hsame; cases hsame
    · rw [hna, hnb] at hsame; cases hsame
    · simp only [evalSigned, hna, hnb, addLimbs_eval, ↓reduceIte]; omega
  · rename_i hdiff
    have hcmp := cmpLimbs_spec a.limbs b.limbs ha hb
    cases hc : cmpLimbs a.limbs b.limbs
    · rw [hc] at hcmp
      rw [normalize_eval]
      have hsub := subLimbs_eval b.limbs a.limbs hb ha (Nat.le_of_lt hcmp)
      cases hna : a.neg <;> cases hnb : b.neg
      · rw [hna, hnb] at hdiff; exact absurd rfl hdiff
      · simp only [evalSigned, hna, hnb, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [evalSigned, hna, hnb, Bool.false_eq_true, ↓reduceIte]; omega
      · rw [hna, hnb] at hdiff; exact absurd rfl hdiff
    · rw [hc] at hcmp
      cases hna : a.neg <;> cases hnb : b.neg
      · rw [hna, hnb] at hdiff; exact absurd rfl hdiff
      · simp only [BigInt.zero, evalSigned, evalLimbs, hna, hnb, hcmp,
                   Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [BigInt.zero, evalSigned, evalLimbs, hna, hnb, hcmp,
                   Bool.false_eq_true, ↓reduceIte]; omega
      · rw [hna, hnb] at hdiff; exact absurd rfl hdiff
    · rw [hc] at hcmp
      rw [normalize_eval]
      have hsub := subLimbs_eval a.limbs b.limbs ha hb (Nat.le_of_lt hcmp)
      cases hna : a.neg <;> cases hnb : b.neg
      · rw [hna, hnb] at hdiff; exact absurd rfl hdiff
      · simp only [evalSigned, hna, hnb, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [evalSigned, hna, hnb, Bool.false_eq_true, ↓reduceIte]; omega
      · rw [hna, hnb] at hdiff; exact absurd rfl hdiff

theorem subSigned_canonical (a b : BigInt) (ha : ValidLimbs a.limbs) (hb : ValidLimbs b.limbs) :
    isCanonical (subSigned a b) :=
  addSigned_canonical a (negateSigned b) ha (negateSigned_canonical b hb).1

theorem subSigned_eval (a b : BigInt) (ha : ValidLimbs a.limbs) (hb : ValidLimbs b.limbs) :
    evalSigned (subSigned a b) = evalSigned a - evalSigned b := by
  simp only [subSigned]
  rw [addSigned_eval a (negateSigned b) ha (negateSigned_canonical b hb).1, negateSigned_eval]
  omega

/-! ## 6. Limb Shifting, Splitting & Schoolbook Multiplication -/

/-- Multiply a limb list by `BASE ^ k` by prepending `k` zero limbs. -/
def shiftLimbs (k : Nat) (xs : List Nat) : List Nat :=
  List.replicate k 0 ++ xs

theorem validLimbs_replicate_zero (k : Nat) : ValidLimbs (List.replicate k 0) := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨base_pos, ih⟩

theorem shiftLimbs_valid (k : Nat) (xs : List Nat) (h : ValidLimbs xs) :
    ValidLimbs (shiftLimbs k xs) :=
  (validLimbs_append (List.replicate k 0) xs).mpr ⟨validLimbs_replicate_zero k, h⟩

theorem evalLimbs_replicate_zero (k : Nat) : evalLimbs (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate, evalLimbs, ih]

theorem shiftLimbs_eval (k : Nat) (xs : List Nat) :
    evalLimbs (shiftLimbs k xs) = BASE ^ k * evalLimbs xs := by
  simp [shiftLimbs, evalLimbs_append, evalLimbs_replicate_zero]

theorem validLimbs_take (m : Nat) (xs : List Nat) (h : ValidLimbs xs) :
    ValidLimbs (xs.take m) := by
  have happ : xs.take m ++ xs.drop m = xs := List.take_append_drop m xs
  rw [← happ] at h
  exact ((validLimbs_append _ _).mp h).1

theorem validLimbs_drop (m : Nat) (xs : List Nat) (h : ValidLimbs xs) :
    ValidLimbs (xs.drop m) := by
  have happ : xs.take m ++ xs.drop m = xs := List.take_append_drop m xs
  rw [← happ] at h
  exact ((validLimbs_append _ _).mp h).2

theorem evalLimbs_split (m : Nat) (xs : List Nat) :
    evalLimbs xs = evalLimbs (xs.take m) + BASE ^ m * evalLimbs (xs.drop m) := by
  by_cases hle : m ≤ xs.length
  · have h1 := evalLimbs_append (xs.take m) (xs.drop m)
    rw [List.take_append_drop, List.length_take, Nat.min_eq_left hle] at h1
    exact h1
  · have hdrop : xs.drop m = [] := List.drop_eq_nil_of_le (by omega)
    have htake : xs.take m = xs := List.take_of_length_le (by omega)
    simp [hdrop, htake, evalLimbs]

/-- Multiply a limb list by a single 64-bit limb `d` with incoming carry `c`. -/
def mulLimbCarry : List Nat → Nat → Nat → List Nat
  | [], _, c => if c = 0 then [] else [c]
  | x :: xs, d, c =>
    let p := x * d + c
    (p % BASE) :: mulLimbCarry xs d (p / BASE)

theorem mulLimbCarry_valid (a : List Nat) (d c : Nat)
    (ha : ValidLimbs a) (hd : d < BASE) (hc : c < BASE) :
    ValidLimbs (mulLimbCarry a d c) := by
  induction a generalizing c with
  | nil =>
    by_cases hc0 : c = 0
    · simp [mulLimbCarry, hc0, ValidLimbs]
    · simp [mulLimbCarry, hc0, ValidLimbs, hc]
  | cons x xs ih =>
    rcases ha with ⟨hx, hxs⟩
    simp only [mulLimbCarry, ValidLimbs]
    refine ⟨Nat.mod_lt _ base_pos, ih _ hxs ?_⟩
    have hxd : x * d ≤ (BASE - 1) * (BASE - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hbd : (BASE - 1) * (BASE - 1) + (BASE - 1) = (BASE - 1) * BASE := by
      have h1 : (BASE - 1) * (BASE - 1) + (BASE - 1) = (BASE - 1) * ((BASE - 1) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      have hb := base_pos
      have h2 : BASE - 1 + 1 = BASE := by omega
      rw [h1, h2]
    have hsum : x * d + c < BASE * BASE := by
      have h3 : (BASE - 1) * BASE < BASE * BASE := by
        have hb := base_pos
        exact Nat.mul_lt_mul_of_pos_right (by omega) hb
      omega
    exact Nat.div_lt_of_lt_mul hsum

theorem mulLimbCarry_eval (a : List Nat) (d c : Nat) :
    evalLimbs (mulLimbCarry a d c) = evalLimbs a * d + c := by
  induction a generalizing c with
  | nil =>
    by_cases hc0 : c = 0
    · subst hc0; simp [mulLimbCarry, evalLimbs]
    · simp [mulLimbCarry, hc0, evalLimbs]
  | cons x xs ih =>
    simp only [mulLimbCarry, evalLimbs]
    rw [ih ((x * d + c) / BASE)]
    have hdm : (x * d + c) % BASE + BASE * ((x * d + c) / BASE) = x * d + c :=
      Nat.mod_add_div (x * d + c) BASE
    have h1 : BASE * (evalLimbs xs * d + (x * d + c) / BASE) =
        BASE * evalLimbs xs * d + BASE * ((x * d + c) / BASE) := by
      rw [Nat.mul_add, Nat.mul_assoc]
    have h2 : (x + BASE * evalLimbs xs) * d = x * d + BASE * evalLimbs xs * d :=
      Nat.add_mul x (BASE * evalLimbs xs) d
    omega

/-- Schoolbook `O(n*m)` base-`2^64` unsigned limb multiplication. -/
def mulSchoolbook : List Nat → List Nat → List Nat
  | [], _ => []
  | x :: xs, b =>
    let low := mulLimbCarry b x 0
    let high := mulSchoolbook xs b
    addLimbs low (0 :: high)

theorem mulSchoolbook_valid (a b : List Nat) (ha : ValidLimbs a) (hb : ValidLimbs b) :
    ValidLimbs (mulSchoolbook a b) := by
  induction a with
  | nil => trivial
  | cons x xs ih =>
    rcases ha with ⟨hx, hxs⟩
    simp only [mulSchoolbook]
    exact addLimbs_valid _ _ (mulLimbCarry_valid b x 0 hb hx base_pos) ⟨base_pos, ih hxs⟩

theorem mulSchoolbook_eval (a b : List Nat) :
    evalLimbs (mulSchoolbook a b) = evalLimbs a * evalLimbs b := by
  induction a with
  | nil => simp [mulSchoolbook, evalLimbs]
  | cons x xs ih =>
    simp only [mulSchoolbook, addLimbs_eval, mulLimbCarry_eval, evalLimbs, ih]
    have h1 : (x + BASE * evalLimbs xs) * evalLimbs b =
        x * evalLimbs b + BASE * (evalLimbs xs * evalLimbs b) := by
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [Nat.mul_comm (evalLimbs b) x]
    omega

/-! ## 7. Recursive Karatsuba Multiplication Exactness (Unsigned & Signed) -/

/--
  Unsigned base-`2^64` Karatsuba multiplication with configurable threshold `cutoff`.
  Falls back to schoolbook multiplication whenever `max a.length b.length < max cutoff 4`,
  guaranteeing strict structural decrease on `max a.length b.length` even with a carry-out
  limb in `a0 + a1` and `b0 + b1`.
-/
def mulKaratsuba (cutoff : Nat) (a b : List Nat) : List Nat :=
  if h : max a.length b.length < max cutoff 4 then
    mulSchoolbook a b
  else
    let m := max a.length b.length / 2
    let z0 := mulKaratsuba cutoff (a.take m) (b.take m)
    let z2 := mulKaratsuba cutoff (a.drop m) (b.drop m)
    let zProd := mulKaratsuba cutoff
      (addLimbs (a.take m) (a.drop m))
      (addLimbs (b.take m) (b.drop m))
    let z1 := subLimbs zProd (addLimbs z0 z2)
    addLimbs (addLimbs z0 (shiftLimbs m z1)) (shiftLimbs (2 * m) z2)
termination_by max a.length b.length
decreasing_by
  · simp only [List.length_take]
    omega
  · simp only [List.length_drop]
    omega
  · have hA := addLimbs_length_le (a.take (max a.length b.length / 2))
      (a.drop (max a.length b.length / 2))
    have hB := addLimbs_length_le (b.take (max a.length b.length / 2))
      (b.drop (max a.length b.length / 2))
    simp only [List.length_take, List.length_drop] at hA hB
    omega

/-- Algebraic Karatsuba identity over `Nat` (avoiding negative intermediate values). -/
theorem karatsuba_nat_identity (B a0 a1 b0 b1 z1 : Nat)
    (hz1 : z1 + (a0 * b0 + a1 * b1) = (a0 + a1) * (b0 + b1)) :
    a0 * b0 + B * z1 + B * B * (a1 * b1) = (a0 + B * a1) * (b0 + B * b1) := by
  have hexp : (a0 + a1) * (b0 + b1) = a0 * b0 + a0 * b1 + a1 * b0 + a1 * b1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have hz1_eq : z1 = a0 * b1 + a1 * b0 := by omega
  rw [hz1_eq]
  have hrhs : (a0 + B * a1) * (b0 + B * b1) =
      a0 * b0 + B * (a0 * b1 + a1 * b0) + B * B * (a1 * b1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have h1 : a0 * (B * b1) = B * (a0 * b1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm a0 B, Nat.mul_assoc]
    have h2 : B * a1 * b0 = B * (a1 * b0) := Nat.mul_assoc B a1 b0
    have h3 : B * a1 * (B * b1) = B * B * (a1 * b1) := by
      rw [Nat.mul_assoc B a1 (B * b1), ← Nat.mul_assoc a1 B b1,
          Nat.mul_comm a1 B, Nat.mul_assoc B a1 b1, ← Nat.mul_assoc B B (a1 * b1)]
    rw [h1, h2, h3]
    omega
  exact hrhs.symm

/-- Joint validity and exactness of unsigned Karatsuba multiplication. -/
theorem mulKaratsuba_valid_and_eval (cutoff : Nat) (a b : List Nat)
    (ha : ValidLimbs a) (hb : ValidLimbs b) :
    ValidLimbs (mulKaratsuba cutoff a b) ∧
    evalLimbs (mulKaratsuba cutoff a b) = evalLimbs a * evalLimbs b := by
  by_cases hlt : max a.length b.length < max cutoff 4
  · rw [mulKaratsuba]
    simp only [hlt, ↓reduceDIte]
    exact ⟨mulSchoolbook_valid a b ha hb, mulSchoolbook_eval a b⟩
  · rw [mulKaratsuba]
    simp only [hlt, ↓reduceDIte]
    let m := max a.length b.length / 2
    have hva0 : ValidLimbs (a.take m) := validLimbs_take m a ha
    have hva1 : ValidLimbs (a.drop m) := validLimbs_drop m a ha
    have hvb0 : ValidLimbs (b.take m) := validLimbs_take m b hb
    have hvb1 : ValidLimbs (b.drop m) := validLimbs_drop m b hb
    have hvsA : ValidLimbs (addLimbs (a.take m) (a.drop m)) := addLimbs_valid _ _ hva0 hva1
    have hvsB : ValidLimbs (addLimbs (b.take m) (b.drop m)) := addLimbs_valid _ _ hvb0 hvb1
    have hz0 := mulKaratsuba_valid_and_eval cutoff (a.take m) (b.take m) hva0 hvb0
    have hz2 := mulKaratsuba_valid_and_eval cutoff (a.drop m) (b.drop m) hva1 hvb1
    have hzProd := mulKaratsuba_valid_and_eval cutoff
      (addLimbs (a.take m) (a.drop m)) (addLimbs (b.take m) (b.drop m)) hvsA hvsB
    let z0 := mulKaratsuba cutoff (a.take m) (b.take m)
    let z2 := mulKaratsuba cutoff (a.drop m) (b.drop m)
    let zProd := mulKaratsuba cutoff
      (addLimbs (a.take m) (a.drop m)) (addLimbs (b.take m) (b.drop m))
    let zSum := addLimbs z0 z2
    let z1 := subLimbs zProd zSum
    have hvzSum : ValidLimbs zSum := addLimbs_valid z0 z2 hz0.1 hz2.1
    have hvz1 : ValidLimbs z1 := subLimbs_valid zProd zSum hzProd.1 hvzSum
    have hvRes : ValidLimbs (addLimbs (addLimbs z0 (shiftLimbs m z1)) (shiftLimbs (2 * m) z2)) :=
      addLimbs_valid _ _ (addLimbs_valid _ _ hz0.1 (shiftLimbs_valid m z1 hvz1))
        (shiftLimbs_valid (2 * m) z2 hz2.1)
    have hzProd_ge : evalLimbs zSum ≤ evalLimbs zProd := by
      dsimp only [zSum, zProd, z0, z2]
      rw [addLimbs_eval, hzProd.2, addLimbs_eval, addLimbs_eval, hz0.2, hz2.2]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    have hz1_eval : evalLimbs z1 +
        (evalLimbs (a.take m) * evalLimbs (b.take m) + evalLimbs (a.drop m) * evalLimbs (b.drop m)) =
        (evalLimbs (a.take m) + evalLimbs (a.drop m)) * (evalLimbs (b.take m) + evalLimbs (b.drop m)) := by
      have hsub := subLimbs_eval zProd zSum hzProd.1 hvzSum hzProd_ge
      dsimp only [z1, zSum, zProd, z0, z2] at hsub ⊢
      rw [addLimbs_eval, hzProd.2, addLimbs_eval, addLimbs_eval, hz0.2, hz2.2] at hsub
      exact hsub
    have hpow2 : BASE ^ (2 * m) = BASE ^ m * BASE ^ m := by
      rw [Nat.two_mul, Nat.pow_add]
    have hEval : evalLimbs (addLimbs (addLimbs z0 (shiftLimbs m z1)) (shiftLimbs (2 * m) z2)) =
        evalLimbs a * evalLimbs b := by
      rw [addLimbs_eval, addLimbs_eval, shiftLimbs_eval, shiftLimbs_eval, hz0.2, hz2.2, hpow2]
      rw [karatsuba_nat_identity (BASE ^ m) (evalLimbs (a.take m)) (evalLimbs (a.drop m))
            (evalLimbs (b.take m)) (evalLimbs (b.drop m)) (evalLimbs z1) hz1_eval]
      rw [← evalLimbs_split m a, ← evalLimbs_split m b]
    exact ⟨hvRes, hEval⟩
termination_by max a.length b.length
decreasing_by
  · simp only [List.length_take]
    omega
  · simp only [List.length_drop]
    omega
  · have hA := addLimbs_length_le (a.take (max a.length b.length / 2))
      (a.drop (max a.length b.length / 2))
    have hB := addLimbs_length_le (b.take (max a.length b.length / 2))
      (b.drop (max a.length b.length / 2))
    simp only [List.length_take, List.length_drop] at hA hB
    omega

theorem mulKaratsuba_valid (cutoff : Nat) (a b : List Nat)
    (ha : ValidLimbs a) (hb : ValidLimbs b) :
    ValidLimbs (mulKaratsuba cutoff a b) :=
  (mulKaratsuba_valid_and_eval cutoff a b ha hb).1

theorem mulKaratsuba_eval (cutoff : Nat) (a b : List Nat)
    (ha : ValidLimbs a) (hb : ValidLimbs b) :
    evalLimbs (mulKaratsuba cutoff a b) = evalLimbs a * evalLimbs b :=
  (mulKaratsuba_valid_and_eval cutoff a b ha hb).2

theorem mulKaratsuba_eq_schoolbook_eval (cutoff : Nat) (a b : List Nat)
    (ha : ValidLimbs a) (hb : ValidLimbs b) :
    evalLimbs (mulKaratsuba cutoff a b) = evalLimbs (mulSchoolbook a b) := by
  rw [mulKaratsuba_eval cutoff a b ha hb, mulSchoolbook_eval]

/-- Signed BigInt schoolbook multiplication. -/
def mulSchoolbookSigned (a b : BigInt) : BigInt :=
  normalize ⟨a.neg != b.neg, mulSchoolbook a.limbs b.limbs⟩

/-- Signed BigInt Karatsuba multiplication. -/
def mulKaratsubaSigned (cutoff : Nat) (a b : BigInt) : BigInt :=
  normalize ⟨a.neg != b.neg, mulKaratsuba cutoff a.limbs b.limbs⟩

theorem mulSchoolbookSigned_canonical (a b : BigInt)
    (ha : ValidLimbs a.limbs) (hb : ValidLimbs b.limbs) :
    isCanonical (mulSchoolbookSigned a b) :=
  normalize_canonical _ (mulSchoolbook_valid a.limbs b.limbs ha hb)

theorem mulSchoolbookSigned_eval (a b : BigInt) :
    evalSigned (mulSchoolbookSigned a b) = evalSigned a * evalSigned b := by
  simp only [mulSchoolbookSigned, normalize_eval]
  cases hna : a.neg <;> cases hnb : b.neg <;>
    simp [evalSigned, mulSchoolbook_eval, hna, hnb, Int.mul_neg, Int.neg_mul, Int.neg_neg]

theorem mulKaratsubaSigned_canonical (cutoff : Nat) (a b : BigInt)
    (ha : ValidLimbs a.limbs) (hb : ValidLimbs b.limbs) :
    isCanonical (mulKaratsubaSigned cutoff a b) :=
  normalize_canonical _ (mulKaratsuba_valid cutoff a.limbs b.limbs ha hb)

theorem mulKaratsubaSigned_eval (cutoff : Nat) (a b : BigInt)
    (ha : ValidLimbs a.limbs) (hb : ValidLimbs b.limbs) :
    evalSigned (mulKaratsubaSigned cutoff a b) = evalSigned a * evalSigned b := by
  simp only [mulKaratsubaSigned, normalize_eval]
  cases hna : a.neg <;> cases hnb : b.neg <;>
    simp [evalSigned, mulKaratsuba_eval cutoff a.limbs b.limbs ha hb, hna, hnb, Int.mul_neg, Int.neg_mul, Int.neg_neg]

/-- Karatsuba and schoolbook signed BigInt multiplication are structurally identical! -/
theorem mulKaratsubaSigned_eq_schoolbook (cutoff : Nat) (a b : BigInt)
    (ha : ValidLimbs a.limbs) (hb : ValidLimbs b.limbs) :
    mulKaratsubaSigned cutoff a b = mulSchoolbookSigned a b := by
  apply canonical_eval_injective
  · exact mulKaratsubaSigned_canonical cutoff a b ha hb
  · exact mulSchoolbookSigned_canonical a b ha hb
  · rw [mulKaratsubaSigned_eval cutoff a b ha hb, mulSchoolbookSigned_eval]

/-! ## 8. BigInt IR Operations & Master Soundness Theorem -/

/-- BigInt arithmetic IR operations. -/
inductive BigIntOp where
  | add (a b : BigInt)
  | sub (a b : BigInt)
  | mulSchoolbook (a b : BigInt)
  | mulKaratsuba (cutoff : Nat) (a b : BigInt)
deriving DecidableEq, Repr

/-- Input validity invariant for a `BigIntOp`. -/
def ValidOp : BigIntOp → Prop
  | .add a b => ValidLimbs a.limbs ∧ ValidLimbs b.limbs
  | .sub a b => ValidLimbs a.limbs ∧ ValidLimbs b.limbs
  | .mulSchoolbook a b => ValidLimbs a.limbs ∧ ValidLimbs b.limbs
  | .mulKaratsuba _ a b => ValidLimbs a.limbs ∧ ValidLimbs b.limbs

/-- Concrete base-`2^64` limb evaluator for `BigIntOp`. -/
def evalOp : BigIntOp → BigInt
  | .add a b => addSigned a b
  | .sub a b => subSigned a b
  | .mulSchoolbook a b => mulSchoolbookSigned a b
  | .mulKaratsuba cutoff a b => mulKaratsubaSigned cutoff a b

/-- Mathematical `Int` specification for `BigIntOp`. -/
def specOp : BigIntOp → Int
  | .add a b => evalSigned a + evalSigned b
  | .sub a b => evalSigned a - evalSigned b
  | .mulSchoolbook a b => evalSigned a * evalSigned b
  | .mulKaratsuba _ a b => evalSigned a * evalSigned b

theorem evalOp_sound (op : BigIntOp) (h : ValidOp op) :
    evalSigned (evalOp op) = specOp op ∧ isCanonical (evalOp op) := by
  cases op with
  | add a b =>
    exact ⟨addSigned_eval a b h.1 h.2, addSigned_canonical a b h.1 h.2⟩
  | sub a b =>
    exact ⟨subSigned_eval a b h.1 h.2, subSigned_canonical a b h.1 h.2⟩
  | mulSchoolbook a b =>
    exact ⟨mulSchoolbookSigned_eval a b, mulSchoolbookSigned_canonical a b h.1 h.2⟩
  | mulKaratsuba cutoff a b =>
    exact ⟨mulKaratsubaSigned_eval cutoff a b h.1 h.2,
           mulKaratsubaSigned_canonical cutoff a b h.1 h.2⟩

/-- Master soundness theorem for arbitrary-precision signed BigInt base-`2^64` arithmetic. -/
theorem bigint_karatsuba_limb_carry_master_sound :
    (∀ b, ValidLimbs b.limbs →
      evalSigned (normalize b) = evalSigned b ∧ isCanonical (normalize b)) ∧
    (∀ b, isCanonical b → evalSigned b = 0 → b = BigInt.zero) ∧
    (∀ a b, ValidLimbs a.limbs → ValidLimbs b.limbs →
      evalSigned (addSigned a b) = evalSigned a + evalSigned b ∧
      isCanonical (addSigned a b)) ∧
    (∀ a b, ValidLimbs a.limbs → ValidLimbs b.limbs →
      evalSigned (subSigned a b) = evalSigned a - evalSigned b ∧
      isCanonical (subSigned a b)) ∧
    (∀ cutoff a b, ValidLimbs a.limbs → ValidLimbs b.limbs →
      evalSigned (mulKaratsubaSigned cutoff a b) = evalSigned a * evalSigned b ∧
      isCanonical (mulKaratsubaSigned cutoff a b) ∧
      mulKaratsubaSigned cutoff a b = mulSchoolbookSigned a b) ∧
    (∀ op, ValidOp op →
      evalSigned (evalOp op) = specOp op ∧ isCanonical (evalOp op)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb; exact ⟨normalize_eval b, normalize_canonical b hb⟩
  · intro b hc hz; exact canonical_zero_unique b hc hz
  · intro a b ha hb; exact ⟨addSigned_eval a b ha hb, addSigned_canonical a b ha hb⟩
  · intro a b ha hb; exact ⟨subSigned_eval a b ha hb, subSigned_canonical a b ha hb⟩
  · intro cutoff a b ha hb
    exact ⟨mulKaratsubaSigned_eval cutoff a b ha hb,
           mulKaratsubaSigned_canonical cutoff a b ha hb,
           mulKaratsubaSigned_eq_schoolbook cutoff a b ha hb⟩
  · intro op hop; exact evalOp_sound op hop

/-! ## 9. Negative-Control Counterexample / Refutation Theorems -/

/-- Buggy adder that drops the final carry-out limb. -/
def buggyAddDropCarry : List Nat → List Nat → Nat → List Nat
  | [], [], _ => []
  | x :: xs, [], c =>
    let s := x + c
    (s % BASE) :: buggyAddDropCarry xs [] (s / BASE)
  | [], y :: ys, c =>
    let s := y + c
    (s % BASE) :: buggyAddDropCarry [] ys (s / BASE)
  | x :: xs, y :: ys, c =>
    let s := x + y + c
    (s % BASE) :: buggyAddDropCarry xs ys (s / BASE)

/-- Negative Control 1: Dropping the final carry-out breaks addition exactness. -/
theorem neg_drop_carry_out_unsound :
    ∃ a b, ValidLimbs a ∧ ValidLimbs b ∧
      evalLimbs (buggyAddDropCarry a b 0) ≠ evalLimbs a + evalLimbs b := by
  refine ⟨[BASE - 1], [1], ?_, ?_, ?_⟩
  · simp [ValidLimbs, BASE]
  · simp [ValidLimbs, BASE]
  · simp [buggyAddDropCarry, evalLimbs, BASE]

/-- Negative Control 2: Unsigned subtraction without `evalLimbs b ≤ evalLimbs a` fails exactness. -/
theorem neg_sub_underflow_unsound :
    ∃ a b, ValidLimbs a ∧ ValidLimbs b ∧
      evalLimbs (subLimbs a b) + evalLimbs b ≠ evalLimbs a := by
  refine ⟨[0], [1], ?_, ?_, ?_⟩
  · simp [ValidLimbs, BASE]
  · simp [ValidLimbs, BASE]
  · simp [subLimbs, subLimbsBorrow, evalLimbs, BASE]

/-- Buggy Karatsuba step that shifts `z2` by `m` instead of `2 * m`. -/
def buggyKaratsubaWrongShift (a b : List Nat) : List Nat :=
  let m := max a.length b.length / 2
  let a0 := a.take m
  let a1 := a.drop m
  let b0 := b.take m
  let b1 := b.drop m
  let z0 := mulSchoolbook a0 b0
  let z2 := mulSchoolbook a1 b1
  let zProd := mulSchoolbook (addLimbs a0 a1) (addLimbs b0 b1)
  let z1 := subLimbs zProd (addLimbs z0 z2)
  addLimbs (addLimbs z0 (shiftLimbs m z1)) (shiftLimbs m z2)

/-- Negative Control 3: Shifting `z2` by `m` instead of `2 * m` breaks Karatsuba exactness. -/
theorem neg_karatsuba_wrong_shift_unsound :
    ∃ a b, ValidLimbs a ∧ ValidLimbs b ∧
      evalLimbs (buggyKaratsubaWrongShift a b) ≠ evalLimbs a * evalLimbs b := by
  refine ⟨[0, 0, 1, 0], [0, 0, 1, 0], ?_, ?_, ?_⟩
  · simp [ValidLimbs, BASE]
  · simp [ValidLimbs, BASE]
  · simp [buggyKaratsubaWrongShift, mulSchoolbook, mulLimbCarry, addLimbs, addLimbsCarry,
          subLimbs, subLimbsBorrow, shiftLimbs, evalLimbs, BASE]

/-- Negative Control 4: Negative zero `⟨true, []⟩` evaluates to `0` yet violates `isCanonical`. -/
theorem neg_negative_zero_non_canonical :
    ∃ b : BigInt, evalSigned b = 0 ∧ ¬ isCanonical b := by
  refine ⟨⟨true, []⟩, ?_, ?_⟩
  · rfl
  · intro hc
    have hnf := hc.2.2 rfl
    cases hnf

/-- Negative Control 5: Violating `ValidLimbs` (`x < 2^64`) breaks `cmpLimbs` soundness. -/
theorem neg_unbounded_limb_breaks_cmp :
    ∃ a b, evalLimbs a = evalLimbs b ∧ cmpLimbs a b ≠ .eq := by
  refine ⟨[BASE], [0, 1], ?_, ?_⟩
  · simp [evalLimbs, BASE]
  · simp [cmpLimbs, isZeroLimbs]

/-! ## 10. Zero-Trust Axiom Audit -/

#print axioms bigint_karatsuba_limb_carry_master_sound

end ZedVerify.BigIntKaratsubaLimbCarrySound
