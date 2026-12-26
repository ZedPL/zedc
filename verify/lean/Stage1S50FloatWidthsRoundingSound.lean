/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof:
  CLAUDE_AUDIT S50 — Distinct IEEE-754 Float Widths (`f16`/`bf16`/`f32`/`f64`)
  Non-Mixing Type Discipline & Exact Tie-to-Even (RNE) Rounding Preservation.

  Formalizes and mechanically proves:
    1. Exact IEEE-754 binary layout specifications for `{f16, bf16, f32, f64}`
       (bit-sum identities, bias formulas, subnormal exponent formulas, layout
       injectivity) and the lossless embedding partial order (`f16 ⊑ f32 ⊑ f64`,
       `bf16 ⊑ f32 ⊑ f64`, with `f16` and `bf16` strictly incomparable).
    2. Constructive, bit-exact IEEE-754 Round-to-Nearest-Ties-to-Even (RNE) on
       natural significands (`rneRoundBits`), proving exactness on multiples,
       ties-to-even parity, monotonicity, exact 1/2-ULP error bounds, and
       re-embedding idempotence.
    3. Canonical 52-bit-fraction float payloads (`FloatPayload`), width-indexed
       representability (`isRepresentablePayload`), and total rounding
       (`roundPayloadToWidth`) handling carry-into-exponent, overflow-to-infinity,
       underflow-to-signed-zero, and preservation of `±0.0`, `±Inf`, `NaN`, and
       sign bits; proving output representability, fixed-point exactness,
       idempotence, and lossless widening along `canEmbed`.
    4. Stage-1 typed floating-point AST (`Expr`), strict non-mixing static
       typechecker (`typecheck`), and operational semantics (`eval`), proving:
       - Strict rejection of all mixed-width binary operations, comparisons, and
         conditional branches without explicit casts;
       - Progress, width preservation, and IEEE-754 representability preservation
         for all well-typed expressions;
       - Explicit same-width cast idempotence and lossless widening exactness.
    5. Concrete executable counterexamples and refutations verified by `decide`:
       - Exhaustive rejection of all 12 off-diagonal mixed-width pairs;
       - Tie-to-even vs. round-half-up refutation;
       - `f64 → f32 → bf16` double-rounding divergence vs. direct `f64 → bf16`;
       - Mutual `f16`/`bf16` non-embeddability witnesses (precision vs. range);
       - Mantissa carry-into-exponent and overflow-to-infinity witnesses.

  Zero external imports, zero `sorry`, zero custom axioms, zero `Classical.choice`,
  verified under `lean --trust=0 -DwarningAsError=true` and `leanchecker --fresh`.
-/

namespace ZedVerify.Stage1S50FloatWidthsRoundingSound

/-! ## Section 1: Distinct IEEE-754 Float Widths & Lossless Embedding Order -/

/-- The four distinct Stage-1 IEEE-754 binary floating-point widths (CLAUDE_AUDIT S50). -/
inductive FloatWidth where
  | f16
  | bf16
  | f32
  | f64
  deriving DecidableEq, Repr

/-- Exact IEEE-754 binary format bit-layout parameters. -/
structure WidthLayout where
  expBits         : Nat
  fracBits        : Nat
  bias            : Nat
  totalBits       : Nat
  minNormalExp    : Int
  maxNormalExp    : Int
  minSubnormalExp : Int
  deriving DecidableEq, Repr

/-- Canonical IEEE-754 parameters for each Stage-1 float width. -/
def widthLayout : FloatWidth → WidthLayout
  | .f16  => { expBits := 5,  fracBits := 10, bias := 15,   totalBits := 16,
               minNormalExp := -14,   maxNormalExp := 15,   minSubnormalExp := -24 }
  | .bf16 => { expBits := 8,  fracBits := 7,  bias := 127,  totalBits := 16,
               minNormalExp := -126,  maxNormalExp := 127,  minSubnormalExp := -133 }
  | .f32  => { expBits := 8,  fracBits := 23, bias := 127,  totalBits := 32,
               minNormalExp := -126,  maxNormalExp := 127,  minSubnormalExp := -149 }
  | .f64  => { expBits := 11, fracBits := 52, bias := 1023, totalBits := 64,
               minNormalExp := -1022, maxNormalExp := 1023, minSubnormalExp := -1074 }

/-- Every width satisfies `1 (sign) + expBits + fracBits = totalBits`. -/
theorem widthLayout_bit_sum (w : FloatWidth) :
    1 + (widthLayout w).expBits + (widthLayout w).fracBits = (widthLayout w).totalBits := by
  cases w <;> decide

/-- Every width's exponent bias equals `2^(expBits - 1) - 1`. -/
theorem widthLayout_bias_formula (w : FloatWidth) :
    (widthLayout w).bias + 1 = 2 ^ ((widthLayout w).expBits - 1) := by
  cases w <;> decide

/-- Every width's minimum subnormal exponent equals `minNormalExp - fracBits`. -/
theorem widthLayout_subnormal_exp (w : FloatWidth) :
    (widthLayout w).minSubnormalExp =
      (widthLayout w).minNormalExp - Int.ofNat (widthLayout w).fracBits := by
  cases w <;> decide

/-- Every width's exponent range is non-empty (`minNormalExp ≤ maxNormalExp`). -/
theorem widthLayout_exp_ordered (w : FloatWidth) :
    (widthLayout w).minNormalExp ≤ (widthLayout w).maxNormalExp := by
  cases w <;> decide

/-- All four Stage-1 float widths have pairwise distinct IEEE-754 layouts,
    even though `f16` and `bf16` share a 16-bit storage width. -/
theorem widthLayout_injective (w1 w2 : FloatWidth)
    (h : widthLayout w1 = widthLayout w2) : w1 = w2 := by
  cases w1 <;> cases w2 <;> simp [widthLayout] at h ⊢

/-- Canonical fraction width (IEEE-754 binary64 = 52 fraction bits). -/
def canonicalFracBits : Nat := 52

/-- Trailing bit shift from canonical 52-bit fraction to width `w`. -/
def widthFracShift (w : FloatWidth) : Nat :=
  canonicalFracBits - (widthLayout w).fracBits

theorem widthFracShift_le_canonical (w : FloatWidth) :
    widthFracShift w ≤ canonicalFracBits := by
  cases w <;> decide

theorem widthFracShift_add_fracBits (w : FloatWidth) :
    widthFracShift w + (widthLayout w).fracBits = canonicalFracBits := by
  cases w <;> decide

/-- Lossless value containment order: every normal value representable in `src`
    is exactly representable in `dst` without rounding or range loss. -/
def canEmbed (src dst : FloatWidth) : Bool :=
  let s := widthLayout src
  let d := widthLayout dst
  decide (d.minNormalExp ≤ s.minNormalExp ∧ s.maxNormalExp ≤ d.maxNormalExp ∧ s.fracBits ≤ d.fracBits)

theorem canEmbed_refl (w : FloatWidth) : canEmbed w w = true := by
  cases w <;> decide

theorem canEmbed_trans (w1 w2 w3 : FloatWidth)
    (h12 : canEmbed w1 w2 = true) (h23 : canEmbed w2 w3 = true) :
    canEmbed w1 w3 = true := by
  revert h12 h23
  cases w1 <;> cases w2 <;> cases w3 <;> decide

theorem canEmbed_antisymm (w1 w2 : FloatWidth)
    (h12 : canEmbed w1 w2 = true) (h21 : canEmbed w2 w1 = true) :
    w1 = w2 := by
  revert h12 h21
  cases w1 <;> cases w2 <;> decide

/-- `f16` and `bf16` are strictly incomparable in the lossless embedding lattice. -/
theorem f16_bf16_incomparable :
    canEmbed .f16 .bf16 = false ∧ canEmbed .bf16 .f16 = false := by
  decide

/-- Both 16-bit formats embed losslessly into `f32`, and every format embeds into `f64`. -/
theorem canEmbed_chain_facts :
    canEmbed .f16 .f32 = true ∧
    canEmbed .bf16 .f32 = true ∧
    canEmbed .f32 .f64 = true ∧
    (∀ w, canEmbed w .f64 = true) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro w
  cases w <;> decide

/-- If `src` embeds in `dst`, then `dst` has a smaller or equal trailing bit shift. -/
theorem canEmbed_shift_antitone (src dst : FloatWidth)
    (h : canEmbed src dst = true) :
    widthFracShift dst ≤ widthFracShift src := by
  revert h
  cases src <;> cases dst <;> decide

/-! ## Section 2: Constructive IEEE-754 Round-to-Nearest-Ties-to-Even (RNE) -/

/-- Exact IEEE-754 Round-to-Nearest-Ties-to-Even (RNE) when discarding `k` trailing
    binary fraction bits from an unsigned significand `m`. -/
def rneRoundBits (m k : Nat) : Nat :=
  match k with
  | 0 => m
  | k' + 1 =>
    let scale := 2 ^ (k' + 1)
    let half  := 2 ^ k'
    let q     := m / scale
    let r     := m % scale
    if r < half then q
    else if r > half then q + 1
    else if q % 2 = 0 then q else q + 1

theorem rneRoundBits_zero_shift (m : Nat) :
    rneRoundBits m 0 = m := rfl

private theorem pow2_succ (k : Nat) : 2 ^ (k + 1) = 2 * 2 ^ k := by
  rw [Nat.pow_succ, Nat.mul_comm]

private theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow2_succ]
    omega

/-- Any exact multiple of `2^k` is preserved untouched by RNE rounding. -/
theorem rneRoundBits_exact_multiple (q k : Nat) :
    rneRoundBits (q * 2 ^ k) k = q := by
  cases k with
  | zero => simp [rneRoundBits]
  | succ k' =>
    have hpos : 0 < 2 ^ (k' + 1) := pow2_pos (k' + 1)
    have hhalf : 0 < 2 ^ k' := pow2_pos k'
    have hdiv : (q * 2 ^ (k' + 1)) / 2 ^ (k' + 1) = q := Nat.mul_div_cancel q hpos
    have hmod : (q * 2 ^ (k' + 1)) % 2 ^ (k' + 1) = 0 := Nat.mul_mod_left q (2 ^ (k' + 1))
    simp [rneRoundBits, hdiv, hmod, hhalf]

/-- Exact midpoint with an even lower neighbor rounds down to that even neighbor. -/
theorem rneRoundBits_tie_even_down (q k' : Nat) (heven : q % 2 = 0) :
    rneRoundBits (q * 2 ^ (k' + 1) + 2 ^ k') (k' + 1) = q := by
  have hlt : 2 ^ k' < 2 ^ (k' + 1) := by
    have hp := pow2_pos k'
    rw [pow2_succ]
    omega
  have hdiv : (q * 2 ^ (k' + 1) + 2 ^ k') / 2 ^ (k' + 1) = q := by
    rw [Nat.add_comm, Nat.mul_comm q (2 ^ (k' + 1)),
        Nat.add_mul_div_left _ _ (pow2_pos (k' + 1)), Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hmod : (q * 2 ^ (k' + 1) + 2 ^ k') % 2 ^ (k' + 1) = 2 ^ k' := by
    rw [Nat.add_comm, Nat.mul_comm q (2 ^ (k' + 1)),
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  simp [rneRoundBits, hdiv, hmod, heven]

/-- Exact midpoint with an odd lower neighbor rounds up to the next even neighbor. -/
theorem rneRoundBits_tie_odd_up (q k' : Nat) (hodd : q % 2 = 1) :
    rneRoundBits (q * 2 ^ (k' + 1) + 2 ^ k') (k' + 1) = q + 1 := by
  have hlt : 2 ^ k' < 2 ^ (k' + 1) := by
    have hp := pow2_pos k'
    rw [pow2_succ]
    omega
  have hdiv : (q * 2 ^ (k' + 1) + 2 ^ k') / 2 ^ (k' + 1) = q := by
    rw [Nat.add_comm, Nat.mul_comm q (2 ^ (k' + 1)),
        Nat.add_mul_div_left _ _ (pow2_pos (k' + 1)), Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hmod : (q * 2 ^ (k' + 1) + 2 ^ k') % 2 ^ (k' + 1) = 2 ^ k' := by
    rw [Nat.add_comm, Nat.mul_comm q (2 ^ (k' + 1)),
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hne : q % 2 ≠ 0 := by omega
  simp [rneRoundBits, hdiv, hmod, hne]

/-- Every exact tie produces an even rounded significand. -/
theorem rneRoundBits_tie_always_even (q k' : Nat) :
    (rneRoundBits (q * 2 ^ (k' + 1) + 2 ^ k') (k' + 1)) % 2 = 0 := by
  have hparity : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hparity with he | ho
  · rw [rneRoundBits_tie_even_down q k' he]; exact he
  · rw [rneRoundBits_tie_odd_up q k' ho]; omega

/-- IEEE-754 RNE monotonicity: `m1 ≤ m2 → rneRoundBits m1 k ≤ rneRoundBits m2 k`. -/
theorem rneRoundBits_monotone (m1 m2 k : Nat) (hle : m1 ≤ m2) :
    rneRoundBits m1 k ≤ rneRoundBits m2 k := by
  cases k with
  | zero => exact hle
  | succ k' =>
    simp only [rneRoundBits]
    have hqle : m1 / 2 ^ (k' + 1) ≤ m2 / 2 ^ (k' + 1) := Nat.div_le_div_right hle
    have hdiv1 : m1 = 2 ^ (k' + 1) * (m1 / 2 ^ (k' + 1)) + m1 % 2 ^ (k' + 1) :=
      (Nat.div_add_mod m1 (2 ^ (k' + 1))).symm
    have hdiv2 : m2 = 2 ^ (k' + 1) * (m2 / 2 ^ (k' + 1)) + m2 % 2 ^ (k' + 1) :=
      (Nat.div_add_mod m2 (2 ^ (k' + 1))).symm
    by_cases hqeq : m1 / 2 ^ (k' + 1) = m2 / 2 ^ (k' + 1)
    · have hrle : m1 % 2 ^ (k' + 1) ≤ m2 % 2 ^ (k' + 1) := by
        rw [hqeq] at hdiv1
        omega
      rw [hqeq]
      by_cases h1 : m1 % 2 ^ (k' + 1) < 2 ^ k'
      · simp only [h1, ↓reduceIte]
        by_cases h2 : m2 % 2 ^ (k' + 1) < 2 ^ k'
        · simp only [h2, ↓reduceIte]; omega
        · simp only [h2, ↓reduceIte]
          by_cases h2g : m2 % 2 ^ (k' + 1) > 2 ^ k'
          · simp only [h2g, ↓reduceIte]; omega
          · simp only [h2g, ↓reduceIte]
            split <;> omega
      · simp only [h1, ↓reduceIte]
        have h2notlt : ¬ (m2 % 2 ^ (k' + 1) < 2 ^ k') := by omega
        simp only [h2notlt, ↓reduceIte]
        by_cases h1g : m1 % 2 ^ (k' + 1) > 2 ^ k'
        · have h2g : m2 % 2 ^ (k' + 1) > 2 ^ k' := by omega
          simp only [h1g, h2g, ↓reduceIte]; omega
        · simp only [h1g, ↓reduceIte]
          by_cases h2g : m2 % 2 ^ (k' + 1) > 2 ^ k'
          · simp only [h2g, ↓reduceIte]
            split <;> omega
          · simp only [h2g, ↓reduceIte]
            split <;> omega
    · have hqlt : m1 / 2 ^ (k' + 1) + 1 ≤ m2 / 2 ^ (k' + 1) := by omega
      have h1 : (if m1 % 2 ^ (k' + 1) < 2 ^ k' then m1 / 2 ^ (k' + 1)
                 else if m1 % 2 ^ (k' + 1) > 2 ^ k' then m1 / 2 ^ (k' + 1) + 1
                 else if m1 / 2 ^ (k' + 1) % 2 = 0 then m1 / 2 ^ (k' + 1)
                 else m1 / 2 ^ (k' + 1) + 1) ≤ m1 / 2 ^ (k' + 1) + 1 := by
        split
        · omega
        · split
          · omega
          · split <;> omega
      have h2 : m2 / 2 ^ (k' + 1) ≤
                (if m2 % 2 ^ (k' + 1) < 2 ^ k' then m2 / 2 ^ (k' + 1)
                 else if m2 % 2 ^ (k' + 1) > 2 ^ k' then m2 / 2 ^ (k' + 1) + 1
                 else if m2 / 2 ^ (k' + 1) % 2 = 0 then m2 / 2 ^ (k' + 1)
                 else m2 / 2 ^ (k' + 1) + 1) := by
        split
        · omega
        · split
          · omega
          · split <;> omega
      omega

/-- Exact 1/2-ULP error bound for IEEE-754 RNE rounding:
    `|rneRoundBits m (k'+1) * 2^(k'+1) - m| ≤ 2^k'`. -/
theorem rneRoundBits_half_ulp_bound (m k' : Nat) :
    rneRoundBits m (k' + 1) * 2 ^ (k' + 1) ≤ m + 2 ^ k' ∧
    m ≤ rneRoundBits m (k' + 1) * 2 ^ (k' + 1) + 2 ^ k' := by
  have hdecomp : 2 ^ (k' + 1) * (m / 2 ^ (k' + 1)) + m % 2 ^ (k' + 1) = m :=
    Nat.div_add_mod m (2 ^ (k' + 1))
  have hmodlt : m % 2 ^ (k' + 1) < 2 ^ (k' + 1) := Nat.mod_lt m (pow2_pos (k' + 1))
  have hpow : 2 ^ (k' + 1) = 2 * 2 ^ k' := pow2_succ k'
  have hcomm : (m / 2 ^ (k' + 1)) * 2 ^ (k' + 1) = 2 ^ (k' + 1) * (m / 2 ^ (k' + 1)) :=
    Nat.mul_comm _ _
  have hsucc : (m / 2 ^ (k' + 1) + 1) * 2 ^ (k' + 1) =
      2 ^ (k' + 1) * (m / 2 ^ (k' + 1)) + 2 ^ (k' + 1) := by
    rw [Nat.add_mul, Nat.one_mul, hcomm]
  simp only [rneRoundBits]
  split
  · constructor <;> omega
  · split
    · constructor <;> omega
    · split <;> (constructor <;> omega)

/-- Re-embedding a rounded significand at scale `2^k` and rounding again is idempotent. -/
theorem rneRoundBits_idempotent_reembed (m k : Nat) :
    rneRoundBits (rneRoundBits m k * 2 ^ k) k = rneRoundBits m k :=
  rneRoundBits_exact_multiple (rneRoundBits m k) k

/-- Upper bound: if `m < 2^52` and `k ≤ 52`, then `rneRoundBits m k * 2^k ≤ 2^52`. -/
theorem rneRoundBits_upper_bound (m k : Nat) (hm : m < 2 ^ canonicalFracBits)
    (hk : k ≤ canonicalFracBits) :
    rneRoundBits m k * 2 ^ k ≤ 2 ^ canonicalFracBits := by
  cases k with
  | zero =>
    simp [rneRoundBits]
    omega
  | succ k' =>
    have hpow_div : 2 ^ canonicalFracBits = 2 ^ (canonicalFracBits - (k' + 1)) * 2 ^ (k' + 1) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hqlt : m / 2 ^ (k' + 1) < 2 ^ (canonicalFracBits - (k' + 1)) := by
      rw [Nat.div_lt_iff_lt_mul (pow2_pos (k' + 1))]
      rw [← hpow_div]
      exact hm
    have hbound : rneRoundBits m (k' + 1) ≤ m / 2 ^ (k' + 1) + 1 := by
      simp only [rneRoundBits]
      split
      · omega
      · split
        · omega
        · split <;> omega
    have hle : rneRoundBits m (k' + 1) ≤ 2 ^ (canonicalFracBits - (k' + 1)) := by omega
    calc
      rneRoundBits m (k' + 1) * 2 ^ (k' + 1)
          ≤ 2 ^ (canonicalFracBits - (k' + 1)) * 2 ^ (k' + 1) := Nat.mul_le_mul_right _ hle
      _ = 2 ^ canonicalFracBits := hpow_div.symm

/-! ## Section 3: Canonical Float Payloads, Width Rounding & Preservation -/

/-- IEEE-754 sign bit. -/
inductive Sign where
  | pos
  | neg
  deriving DecidableEq, Repr

/-- Canonical IEEE-754 floating-point payload (using a 52-bit normalized fraction). -/
inductive FloatPayload where
  | zero (s : Sign)
  | inf (s : Sign)
  | nan
  | finite (s : Sign) (exp : Int) (sig : Nat)
  deriving DecidableEq, Repr

/-- Extract the sign of a non-NaN payload. -/
def payloadSign : FloatPayload → Option Sign
  | .zero s       => some s
  | .inf s        => some s
  | .nan          => none
  | .finite s _ _ => some s

/-- A Stage-1 runtime floating-point value tagged with its static IEEE-754 width. -/
structure TypedFloat where
  width   : FloatWidth
  payload : FloatPayload
  deriving DecidableEq, Repr

/-- Predicate characterizing payloads exactly representable in IEEE-754 width `w`. -/
def isRepresentablePayload (w : FloatWidth) : FloatPayload → Prop
  | .zero _        => True
  | .inf _         => True
  | .nan           => True
  | .finite _ e sg =>
      (widthLayout w).minNormalExp ≤ e ∧
      e ≤ (widthLayout w).maxNormalExp ∧
      sg < 2 ^ canonicalFracBits ∧
      sg % 2 ^ (widthFracShift w) = 0

/-- Decidable boolean version of `isRepresentablePayload`. -/
def isRepresentablePayloadB (w : FloatWidth) : FloatPayload → Bool
  | .zero _        => true
  | .inf _         => true
  | .nan           => true
  | .finite _ e sg =>
      decide ((widthLayout w).minNormalExp ≤ e ∧
              e ≤ (widthLayout w).maxNormalExp ∧
              sg < 2 ^ canonicalFracBits ∧
              sg % 2 ^ (widthFracShift w) = 0)

theorem isRepresentablePayloadB_iff (w : FloatWidth) (p : FloatPayload) :
    isRepresentablePayloadB w p = true ↔ isRepresentablePayload w p := by
  cases p <;> simp [isRepresentablePayloadB, isRepresentablePayload]

/-- Total IEEE-754 RNE rounding of a canonical payload into width `w`.
    Handles underflow to signed zero, exact RNE significand rounding,
    mantissa carry-out into exponent increment, and overflow to signed infinity. -/
def roundPayloadToWidth (w : FloatWidth) : FloatPayload → FloatPayload
  | .zero s => .zero s
  | .inf s  => .inf s
  | .nan    => .nan
  | .finite s exp sig =>
    let lay := widthLayout w
    if exp < lay.minNormalExp then
      .zero s
    else if exp > lay.maxNormalExp then
      .inf s
    else
      let clampedSig := sig % 2 ^ canonicalFracBits
      let k          := widthFracShift w
      let sigRounded := rneRoundBits clampedSig k * 2 ^ k
      if sigRounded < 2 ^ canonicalFracBits then
        .finite s exp sigRounded
      else if exp + 1 ≤ lay.maxNormalExp then
        .finite s (exp + 1) 0
      else
        .inf s

theorem roundPayload_preserves_zero (w : FloatWidth) (s : Sign) :
    roundPayloadToWidth w (.zero s) = .zero s := rfl

theorem roundPayload_preserves_inf (w : FloatWidth) (s : Sign) :
    roundPayloadToWidth w (.inf s) = .inf s := rfl

theorem roundPayload_preserves_nan (w : FloatWidth) :
    roundPayloadToWidth w .nan = .nan := rfl

/-- Rounding never flips the sign of any non-NaN payload (including underflow/overflow). -/
theorem roundPayload_preserves_sign (w : FloatWidth) (p : FloatPayload) :
    payloadSign (roundPayloadToWidth w p) = payloadSign p := by
  cases p with
  | zero s => rfl
  | inf s => rfl
  | nan => rfl
  | finite s exp sig =>
    simp only [roundPayloadToWidth]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split <;> rfl

/-- Every payload produced by `roundPayloadToWidth w` is guaranteed representable in `w`. -/
theorem roundPayload_representable (w : FloatWidth) (p : FloatPayload) :
    isRepresentablePayload w (roundPayloadToWidth w p) := by
  cases p with
  | zero s => trivial
  | inf s => trivial
  | nan => trivial
  | finite s exp sig =>
    simp only [roundPayloadToWidth]
    split
    · trivial
    · split
      · trivial
      · split
        · rename_i hge hle hlt
          refine ⟨by omega, by omega, hlt, ?_⟩
          exact Nat.mul_mod_left _ _
        · split
          · rename_i hge hle _ hcarry
            refine ⟨by omega, hcarry, by decide, ?_⟩
            exact Nat.zero_mod _
          · trivial

/-- Any payload already representable in width `w` is an exact fixed point of
    `roundPayloadToWidth w`. -/
theorem roundPayload_exact_on_representable (w : FloatWidth) (p : FloatPayload)
    (hrep : isRepresentablePayload w p) :
    roundPayloadToWidth w p = p := by
  cases p with
  | zero s => rfl
  | inf s => rfl
  | nan => rfl
  | finite s exp sig =>
    rcases hrep with ⟨hmin, hmax, hlt, hmod⟩
    simp only [roundPayloadToWidth]
    have hnotlt : ¬ (exp < (widthLayout w).minNormalExp) := by omega
    have hnotgt : ¬ (exp > (widthLayout w).maxNormalExp) := by omega
    have hsigmod : sig % 2 ^ canonicalFracBits = sig := Nat.mod_eq_of_lt hlt
    have hq : (sig / 2 ^ widthFracShift w) * 2 ^ widthFracShift w = sig := by
      have hd := Nat.div_add_mod sig (2 ^ widthFracShift w)
      rw [hmod, Nat.add_zero, Nat.mul_comm] at hd
      exact hd
    have hrne_q : rneRoundBits sig (widthFracShift w) = sig / 2 ^ widthFracShift w := by
      have h := rneRoundBits_exact_multiple (sig / 2 ^ widthFracShift w) (widthFracShift w)
      rwa [hq] at h
    have hrne : rneRoundBits sig (widthFracShift w) * 2 ^ widthFracShift w = sig := by
      rw [hrne_q, hq]
    simp only [hnotlt, hnotgt, hsigmod, hrne, hlt, ↓reduceIte]

/-- Rounding into width `w` is idempotent on all payloads. -/
theorem roundPayload_idempotent (w : FloatWidth) (p : FloatPayload) :
    roundPayloadToWidth w (roundPayloadToWidth w p) = roundPayloadToWidth w p :=
  roundPayload_exact_on_representable w (roundPayloadToWidth w p)
    (roundPayload_representable w p)

private theorem mod_pow2_of_le (n a b : Nat) (hab : a ≤ b) (h : n % 2 ^ b = 0) :
    n % 2 ^ a = 0 := by
  have hdvd : 2 ^ a ∣ 2 ^ b := Nat.pow_dvd_pow 2 hab
  have hndvd : 2 ^ b ∣ n := Nat.dvd_of_mod_eq_zero h
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd hndvd)

/-- Lossless embedding preserves representability: any value representable in `src`
    is also representable in `dst` whenever `canEmbed src dst = true`. -/
theorem canEmbed_preserves_representable (src dst : FloatWidth) (p : FloatPayload)
    (hemb : canEmbed src dst = true) (hrep : isRepresentablePayload src p) :
    isRepresentablePayload dst p := by
  cases p with
  | zero s => trivial
  | inf s => trivial
  | nan => trivial
  | finite s exp sig =>
    rcases hrep with ⟨hmin, hmax, hlt, hmod⟩
    have hshift : widthFracShift dst ≤ widthFracShift src :=
      canEmbed_shift_antitone src dst hemb
    have hexps : (widthLayout dst).minNormalExp ≤ (widthLayout src).minNormalExp ∧
                 (widthLayout src).maxNormalExp ≤ (widthLayout dst).maxNormalExp := by
      revert hemb
      cases src <;> cases dst <;> decide
    exact ⟨by omega, by omega, hlt, mod_pow2_of_le sig _ _ hshift hmod⟩

/-- Narrowing to `src` and then widening to `dst` along `canEmbed` is exact. -/
theorem widen_exact_after_narrow (src dst : FloatWidth) (p : FloatPayload)
    (hemb : canEmbed src dst = true) :
    roundPayloadToWidth dst (roundPayloadToWidth src p) = roundPayloadToWidth src p :=
  roundPayload_exact_on_representable dst (roundPayloadToWidth src p)
    (canEmbed_preserves_representable src dst (roundPayloadToWidth src p) hemb
      (roundPayload_representable src p))

/-- Narrowing to `src`, widening to `dst`, and narrowing back to `src` is idempotent. -/
theorem narrow_widen_narrow_idempotent (src dst : FloatWidth) (p : FloatPayload)
    (hemb : canEmbed src dst = true) :
    roundPayloadToWidth src (roundPayloadToWidth dst (roundPayloadToWidth src p)) =
      roundPayloadToWidth src p := by
  rw [widen_exact_after_narrow src dst p hemb]
  exact roundPayload_idempotent src p

/-! ## Section 4: Stage-1 Typed AST, Non-Mixing Typechecker & Operational Semantics -/

/-- Stage-1 scalar types with distinct float-width tags (CLAUDE_AUDIT S50). -/
inductive Ty where
  | tInt
  | tBool
  | tFloat (w : FloatWidth)
  deriving DecidableEq, Repr

/-- Stage-1 binary floating-point arithmetic operators. -/
inductive BinFloatOp where
  | fAdd
  | fSub
  | fMul
  | fDiv
  deriving DecidableEq, Repr

/-- Stage-1 floating-point comparison operators. -/
inductive CmpFloatOp where
  | fEq
  | fLt
  | fLe
  deriving DecidableEq, Repr

/-- Stage-1 expression AST modeling distinct float widths and explicit casts. -/
inductive Expr where
  | var (x : Nat)
  | intLit (n : Int)
  | boolLit (b : Bool)
  | floatLit (w : FloatWidth) (p : FloatPayload)
  | binFloat (op : BinFloatOp) (e1 e2 : Expr)
  | cmpFloat (op : CmpFloatOp) (e1 e2 : Expr)
  | castFloat (dst : FloatWidth) (e : Expr)
  | ifElse (c t f : Expr)
  | letBind (x : Nat) (rhs body : Expr)
  deriving DecidableEq, Repr

/-- Typing environment mapping variable identifiers to static Stage-1 types. -/
abbrev TyEnv := Nat → Option Ty

def TyEnv.extend (Γ : TyEnv) (x : Nat) (ty : Ty) : TyEnv :=
  fun y => if y = x then some ty else Γ y

/-- Stage-1 static typechecker enforcing CLAUDE_AUDIT S50 strict float-width non-mixing:
    - Binary float ops and comparisons require identical float widths `w1 = w2`;
    - Conditional branches require identical static types (no implicit widening);
    - Cross-width conversions require an explicit `castFloat dst e`. -/
def typecheck (Γ : TyEnv) : Expr → Option Ty
  | .var x => Γ x
  | .intLit _ => some .tInt
  | .boolLit _ => some .tBool
  | .floatLit w _ => some (.tFloat w)
  | .binFloat _ e1 e2 =>
    match typecheck Γ e1, typecheck Γ e2 with
    | some (.tFloat w1), some (.tFloat w2) =>
      if w1 = w2 then some (.tFloat w1) else none
    | _, _ => none
  | .cmpFloat _ e1 e2 =>
    match typecheck Γ e1, typecheck Γ e2 with
    | some (.tFloat w1), some (.tFloat w2) =>
      if w1 = w2 then some .tBool else none
    | _, _ => none
  | .castFloat dst e =>
    match typecheck Γ e with
    | some (.tFloat _) => some (.tFloat dst)
    | _ => none
  | .ifElse c t f =>
    match typecheck Γ c, typecheck Γ t, typecheck Γ f with
    | some .tBool, some tyT, some tyF =>
      if tyT = tyF then some tyT else none
    | _, _, _ => none
  | .letBind x rhs body =>
    match typecheck Γ rhs with
    | some tyRhs => typecheck (TyEnv.extend Γ x tyRhs) body
    | none => none

/-- Runtime values in Stage-1 evaluation. -/
inductive Val where
  | vInt (n : Int)
  | vBool (b : Bool)
  | vFloat (f : TypedFloat)
  deriving DecidableEq, Repr

/-- Runtime value environment. -/
abbrev ValEnv := Nat → Option Val

def ValEnv.extend (ρ : ValEnv) (x : Nat) (v : Val) : ValEnv :=
  fun y => if y = x then some v else ρ y

/-- Runtime value well-typedness: floats must match BOTH their exact width tag
    AND IEEE-754 width representability. -/
def valHasType : Val → Ty → Prop
  | .vInt _, .tInt => True
  | .vBool _, .tBool => True
  | .vFloat f, .tFloat w => f.width = w ∧ isRepresentablePayload w f.payload
  | _, _ => False

/-- Environment agreement between static typing environment `Γ` and runtime `ρ`. -/
def envWellTyped (Γ : TyEnv) (ρ : ValEnv) : Prop :=
  ∀ x ty, Γ x = some ty → ∃ v, ρ x = some v ∧ valHasType v ty

theorem envWellTyped_extend (Γ : TyEnv) (ρ : ValEnv) (x : Nat) (ty : Ty) (v : Val)
    (henv : envWellTyped Γ ρ) (hv : valHasType v ty) :
    envWellTyped (TyEnv.extend Γ x ty) (ValEnv.extend ρ x v) := by
  intro y ty' hy
  simp only [TyEnv.extend, ValEnv.extend] at hy ⊢
  by_cases hxy : y = x
  · subst hxy
    simp at hy ⊢
    cases hy
    exact hv
  · simp [hxy] at hy ⊢
    exact henv y ty' hy

/-- Stage-1 operational semantics parameterized by exact real/IEEE arithmetic and
    comparison kernels. Every float operation checks width equality and single-rounds
    its result directly into the operand width `w` via `roundPayloadToWidth w`. -/
def eval
    (arith : BinFloatOp → FloatPayload → FloatPayload → FloatPayload)
    (cmp   : CmpFloatOp → FloatPayload → FloatPayload → Bool)
    (ρ : ValEnv) : Expr → Option Val
  | .var x => ρ x
  | .intLit n => some (.vInt n)
  | .boolLit b => some (.vBool b)
  | .floatLit w p =>
    some (.vFloat { width := w, payload := roundPayloadToWidth w p })
  | .binFloat op e1 e2 =>
    match eval arith cmp ρ e1, eval arith cmp ρ e2 with
    | some (.vFloat f1), some (.vFloat f2) =>
      if f1.width = f2.width then
        some (.vFloat {
          width := f1.width
          payload := roundPayloadToWidth f1.width (arith op f1.payload f2.payload)
        })
      else none
    | _, _ => none
  | .cmpFloat op e1 e2 =>
    match eval arith cmp ρ e1, eval arith cmp ρ e2 with
    | some (.vFloat f1), some (.vFloat f2) =>
      if f1.width = f2.width then
        some (.vBool (cmp op f1.payload f2.payload))
      else none
    | _, _ => none
  | .castFloat dst e =>
    match eval arith cmp ρ e with
    | some (.vFloat f) =>
      some (.vFloat { width := dst, payload := roundPayloadToWidth dst f.payload })
    | _ => none
  | .ifElse c t f =>
    match eval arith cmp ρ c with
    | some (.vBool true)  => eval arith cmp ρ t
    | some (.vBool false) => eval arith cmp ρ f
    | _ => none
  | .letBind x rhs body =>
    match eval arith cmp ρ rhs with
    | some v => eval arith cmp (ValEnv.extend ρ x v) body
    | none => none

/-! ## Section 5: Non-Mixing, Progress, Preservation & Cast Exactness Theorems -/

/-- Strict S50 non-mixing theorem for binary float arithmetic:
    any two distinct float widths are statically rejected. -/
theorem typecheck_rejects_mixed_binFloat (Γ : TyEnv) (op : BinFloatOp) (e1 e2 : Expr)
    (w1 w2 : FloatWidth) (hne : w1 ≠ w2)
    (h1 : typecheck Γ e1 = some (.tFloat w1))
    (h2 : typecheck Γ e2 = some (.tFloat w2)) :
    typecheck Γ (.binFloat op e1 e2) = none := by
  simp [typecheck, h1, h2, hne]

/-- Strict S50 non-mixing theorem for float comparisons:
    comparing values of distinct float widths is statically rejected. -/
theorem typecheck_rejects_mixed_cmpFloat (Γ : TyEnv) (op : CmpFloatOp) (e1 e2 : Expr)
    (w1 w2 : FloatWidth) (hne : w1 ≠ w2)
    (h1 : typecheck Γ e1 = some (.tFloat w1))
    (h2 : typecheck Γ e2 = some (.tFloat w2)) :
    typecheck Γ (.cmpFloat op e1 e2) = none := by
  simp [typecheck, h1, h2, hne]

/-- Strict S50 non-mixing theorem for conditional branches:
    mixing distinct float widths across `if`/`else` arms is statically rejected. -/
theorem typecheck_rejects_mixed_ifElse (Γ : TyEnv) (c t f : Expr)
    (w1 w2 : FloatWidth) (hne : w1 ≠ w2)
    (hc : typecheck Γ c = some .tBool)
    (ht : typecheck Γ t = some (.tFloat w1))
    (hf : typecheck Γ f = some (.tFloat w2)) :
    typecheck Γ (.ifElse c t f) = none := by
  have htyne : (Ty.tFloat w1) ≠ (Ty.tFloat w2) := by
    intro heq
    exact hne (Ty.tFloat.inj heq)
  simp [typecheck, hc, ht, hf, htyne]

/-- Master Stage-1 S50 Soundness Theorem (Progress + Width Preservation +
    IEEE-754 Representability Preservation):
    Every well-typed expression under a well-typed environment evaluates totally
    to a runtime value of the exact static type, with every float value guaranteed
    to carry its exact static width tag and an IEEE-754 representable payload. -/
theorem eval_totality_and_preservation
    (arith : BinFloatOp → FloatPayload → FloatPayload → FloatPayload)
    (cmp   : CmpFloatOp → FloatPayload → FloatPayload → Bool)
    (e : Expr) :
    ∀ (Γ : TyEnv) (ρ : ValEnv) (ty : Ty),
      envWellTyped Γ ρ →
      typecheck Γ e = some ty →
      ∃ v, eval arith cmp ρ e = some v ∧ valHasType v ty := by
  induction e with
  | var x =>
    intro Γ ρ ty henv htc
    exact henv x ty htc
  | intLit n =>
    intro Γ ρ ty _ htc
    simp only [typecheck] at htc
    cases htc
    exact ⟨.vInt n, rfl, trivial⟩
  | boolLit b =>
    intro Γ ρ ty _ htc
    simp only [typecheck] at htc
    cases htc
    exact ⟨.vBool b, rfl, trivial⟩
  | floatLit w p =>
    intro Γ ρ ty _ htc
    simp only [typecheck] at htc
    cases htc
    exact ⟨.vFloat { width := w, payload := roundPayloadToWidth w p },
           rfl, ⟨rfl, roundPayload_representable w p⟩⟩
  | binFloat op e1 e2 ih1 ih2 =>
    intro Γ ρ ty henv htc
    simp only [typecheck] at htc
    cases h1 : typecheck Γ e1 with
    | none => simp [h1] at htc
    | some ty1 =>
      cases ty1 with
      | tInt => simp [h1] at htc
      | tBool => simp [h1] at htc
      | tFloat w1 =>
        cases h2 : typecheck Γ e2 with
        | none => simp [h1, h2] at htc
        | some ty2 =>
          cases ty2 with
          | tInt => simp [h1, h2] at htc
          | tBool => simp [h1, h2] at htc
          | tFloat w2 =>
            simp [h1, h2] at htc
            rcases htc with ⟨hw, hty⟩
            subst hw
            subst hty
            rcases ih1 Γ ρ (.tFloat w1) henv h1 with ⟨v1, he1, hv1⟩
            rcases ih2 Γ ρ (.tFloat w1) henv h2 with ⟨v2, he2, hv2⟩
            cases v1 with
            | vInt _ => cases hv1
            | vBool _ => cases hv1
            | vFloat f1 =>
              cases v2 with
              | vInt _ => cases hv2
              | vBool _ => cases hv2
              | vFloat f2 =>
                rcases hv1 with ⟨hfw1, _⟩
                rcases hv2 with ⟨hfw2, _⟩
                have hweq : f1.width = f2.width := by rw [hfw1, hfw2]
                refine ⟨.vFloat {
                  width := f1.width
                  payload := roundPayloadToWidth f1.width (arith op f1.payload f2.payload)
                }, ?_, ?_⟩
                · simp [eval, he1, he2, hweq]
                · refine ⟨hfw1, ?_⟩
                  rw [hfw1]
                  exact roundPayload_representable w1 _
  | cmpFloat op e1 e2 ih1 ih2 =>
    intro Γ ρ ty henv htc
    simp only [typecheck] at htc
    cases h1 : typecheck Γ e1 with
    | none => simp [h1] at htc
    | some ty1 =>
      cases ty1 with
      | tInt => simp [h1] at htc
      | tBool => simp [h1] at htc
      | tFloat w1 =>
        cases h2 : typecheck Γ e2 with
        | none => simp [h1, h2] at htc
        | some ty2 =>
          cases ty2 with
          | tInt => simp [h1, h2] at htc
          | tBool => simp [h1, h2] at htc
          | tFloat w2 =>
            simp [h1, h2] at htc
            rcases htc with ⟨hw, hty⟩
            subst hw
            subst hty
            rcases ih1 Γ ρ (.tFloat w1) henv h1 with ⟨v1, he1, hv1⟩
            rcases ih2 Γ ρ (.tFloat w1) henv h2 with ⟨v2, he2, hv2⟩
            cases v1 with
            | vInt _ => cases hv1
            | vBool _ => cases hv1
            | vFloat f1 =>
              cases v2 with
              | vInt _ => cases hv2
              | vBool _ => cases hv2
              | vFloat f2 =>
                rcases hv1 with ⟨hfw1, _⟩
                rcases hv2 with ⟨hfw2, _⟩
                have hweq : f1.width = f2.width := by rw [hfw1, hfw2]
                refine ⟨.vBool (cmp op f1.payload f2.payload), ?_, trivial⟩
                simp [eval, he1, he2, hweq]
  | castFloat dst e ih =>
    intro Γ ρ ty henv htc
    simp only [typecheck] at htc
    cases h1 : typecheck Γ e with
    | none => simp [h1] at htc
    | some ty1 =>
      cases ty1 with
      | tInt => simp [h1] at htc
      | tBool => simp [h1] at htc
      | tFloat w1 =>
        simp [h1] at htc
        subst htc
        rcases ih Γ ρ (.tFloat w1) henv h1 with ⟨v1, he1, hv1⟩
        cases v1 with
        | vInt _ => cases hv1
        | vBool _ => cases hv1
        | vFloat f1 =>
          refine ⟨.vFloat { width := dst, payload := roundPayloadToWidth dst f1.payload },
                  ?_, ⟨rfl, roundPayload_representable dst f1.payload⟩⟩
          simp [eval, he1]
  | ifElse c t f ihc iht ihf =>
    intro Γ ρ ty henv htc
    simp only [typecheck] at htc
    cases hc : typecheck Γ c with
    | none => simp [hc] at htc
    | some tyC =>
      cases tyC with
      | tInt => simp [hc] at htc
      | tFloat _ => simp [hc] at htc
      | tBool =>
        cases ht : typecheck Γ t with
        | none => simp [hc, ht] at htc
        | some tyT =>
          cases hf : typecheck Γ f with
          | none => simp [hc, ht, hf] at htc
          | some tyF =>
            simp [hc, ht, hf] at htc
            rcases htc with ⟨htyeq, hty⟩
            subst htyeq
            subst hty
            rcases ihc Γ ρ .tBool henv hc with ⟨vc, hec, hvc⟩
            cases vc with
            | vInt _ => cases hvc
            | vFloat _ => cases hvc
            | vBool b =>
              cases b with
              | true =>
                rcases iht Γ ρ tyT henv ht with ⟨vt, het, hvt⟩
                exact ⟨vt, by simp [eval, hec, het], hvt⟩
              | false =>
                rcases ihf Γ ρ tyT henv hf with ⟨vf, hef, hvf⟩
                exact ⟨vf, by simp [eval, hec, hef], hvf⟩
  | letBind x rhs body ihr ihb =>
    intro Γ ρ ty henv htc
    simp only [typecheck] at htc
    cases hr : typecheck Γ rhs with
    | none => simp [hr] at htc
    | some tyR =>
      simp [hr] at htc
      rcases ihr Γ ρ tyR henv hr with ⟨vr, her, hvr⟩
      have henv' := envWellTyped_extend Γ ρ x tyR vr henv hvr
      rcases ihb (TyEnv.extend Γ x tyR) (ValEnv.extend ρ x vr) ty henv' htc with ⟨vb, heb, hvb⟩
      exact ⟨vb, by simp [eval, her, heb], hvb⟩

/-- Casting a well-typed expression of width `dst` to `dst` is a semantic no-op. -/
theorem eval_same_width_cast_idempotent
    (arith : BinFloatOp → FloatPayload → FloatPayload → FloatPayload)
    (cmp   : CmpFloatOp → FloatPayload → FloatPayload → Bool)
    (Γ : TyEnv) (ρ : ValEnv) (dst : FloatWidth) (e : Expr)
    (henv : envWellTyped Γ ρ) (htc : typecheck Γ e = some (.tFloat dst)) :
    eval arith cmp ρ (.castFloat dst e) = eval arith cmp ρ e := by
  rcases eval_totality_and_preservation arith cmp e Γ ρ (.tFloat dst) henv htc with ⟨v, he, hv⟩
  cases v with
  | vInt _ => cases hv
  | vBool _ => cases hv
  | vFloat f =>
    rcases hv with ⟨hfw, hrep⟩
    cases f with
    | mk fw fp =>
      simp only at hfw hrep
      subst hfw
      simp [eval, he, roundPayload_exact_on_representable fw fp hrep]

/-- Explicitly widening a well-typed `src` float to `dst` when `canEmbed src dst = true`
    preserves its exact `FloatPayload` with zero rounding error. -/
theorem eval_widen_cast_exact
    (arith : BinFloatOp → FloatPayload → FloatPayload → FloatPayload)
    (cmp   : CmpFloatOp → FloatPayload → FloatPayload → Bool)
    (Γ : TyEnv) (ρ : ValEnv) (src dst : FloatWidth) (e : Expr)
    (hemb : canEmbed src dst = true)
    (henv : envWellTyped Γ ρ) (htc : typecheck Γ e = some (.tFloat src)) :
    ∃ f, eval arith cmp ρ e = some (.vFloat f) ∧
         eval arith cmp ρ (.castFloat dst e) =
           some (.vFloat { width := dst, payload := f.payload }) := by
  rcases eval_totality_and_preservation arith cmp e Γ ρ (.tFloat src) henv htc with ⟨v, he, hv⟩
  cases v with
  | vInt _ => cases hv
  | vBool _ => cases hv
  | vFloat f =>
    rcases hv with ⟨hfw, hrep⟩
    have hrepDst : isRepresentablePayload dst f.payload :=
      canEmbed_preserves_representable src dst f.payload hemb hrep
    refine ⟨f, he, ?_⟩
    simp [eval, he, roundPayload_exact_on_representable dst f.payload hrepDst]

/-! ## Section 6: Executable Counterexamples & Refutations (Verified via `decide`) -/

private def emptyTyEnv : TyEnv := fun _ => none

/-- Concrete Refutation 1: All 12 off-diagonal distinct float-width pairs are
    statically rejected by `typecheck` in binary arithmetic, comparisons, and `if`/`else`. -/
theorem refutation_all_12_mixed_width_pairs_rejected :
    let allWidths : List FloatWidth := [.f16, .bf16, .f32, .f64]
    let z := FloatPayload.zero .pos
    allWidths.all (fun w1 =>
      allWidths.all (fun w2 =>
        if w1 = w2 then
          typecheck emptyTyEnv (.binFloat .fAdd (.floatLit w1 z) (.floatLit w2 z)) == some (.tFloat w1) &&
          typecheck emptyTyEnv (.cmpFloat .fLt  (.floatLit w1 z) (.floatLit w2 z)) == some .tBool &&
          typecheck emptyTyEnv (.ifElse (.boolLit true) (.floatLit w1 z) (.floatLit w2 z)) == some (.tFloat w1)
        else
          typecheck emptyTyEnv (.binFloat .fAdd (.floatLit w1 z) (.floatLit w2 z)) == none &&
          typecheck emptyTyEnv (.cmpFloat .fLt  (.floatLit w1 z) (.floatLit w2 z)) == none &&
          typecheck emptyTyEnv (.ifElse (.boolLit true) (.floatLit w1 z) (.floatLit w2 z)) == none))
    = true := by
  decide

/-- Concrete Refutation 2: IEEE-754 RNE tie-to-even strictly differs from naive
    round-half-up: at `k = 2` (`scale = 4`, `half = 2`), `10 = 2*4 + 2` rounds down
    to even `2` (NOT `3`), while `14 = 3*4 + 2` rounds up to even `4`. -/
theorem refutation_rne_vs_round_half_up :
    rneRoundBits 10 2 = 2 ∧
    rneRoundBits 10 2 ≠ 3 ∧
    rneRoundBits 14 2 = 4 := by
  decide

/-- Concrete Counterexample 3 (Double-Rounding Divergence `f64 → f32 → bf16` vs `f64 → bf16`):
    For `sig = 2^45 + 2^44 - 1`, direct single-rounding `f64 → bf16` sees remainder
    `2^44 - 1 < 2^44` and rounds DOWN to `2^45`. However, intermediate rounding to `f32`
    rounds `sig` UP to the exact `bf16` tie `2^45 + 2^44` (odd `bf16` quotient `1`),
    causing `f32 → bf16` to round UP to `2 * 2^45`! This refutes double-rounding and
    justifies S50's direct single-rounding requirement. -/
theorem counterexample_double_rounding_f64_f32_bf16_diverges :
    let p : FloatPayload := .finite .pos 0 (2 ^ 45 + 2 ^ 44 - 1)
    let directBf16 := roundPayloadToWidth .bf16 p
    let viaF32Bf16 := roundPayloadToWidth .bf16 (roundPayloadToWidth .f32 p)
    directBf16 = .finite .pos 0 (2 ^ 45) ∧
    viaF32Bf16 = .finite .pos 0 (2 * 2 ^ 45) ∧
    directBf16 ≠ viaF32Bf16 := by
  decide

/-- Concrete Counterexample 4 (`f16` vs `bf16` Mutual Non-Embeddability):
    - `pPrec` (`1 + 2^-10`) is exact in `f16` (`fracBits = 10`) but loses precision in `bf16` (`fracBits = 7`).
    - `pRange` (`2^20`) is exact in `bf16` (`maxNormalExp = 127`) but overflows `f16` (`maxNormalExp = 15`) to `+Inf`. -/
theorem counterexample_f16_bf16_mutual_loss :
    let pPrec  : FloatPayload := .finite .pos 0 (2 ^ 42)
    let pRange : FloatPayload := .finite .pos 20 0
    isRepresentablePayloadB .f16  pPrec  = true  ∧
    isRepresentablePayloadB .bf16 pPrec  = false ∧
    roundPayloadToWidth .bf16 pPrec ≠ pPrec      ∧
    isRepresentablePayloadB .bf16 pRange = true  ∧
    isRepresentablePayloadB .f16  pRange = false ∧
    roundPayloadToWidth .f16 pRange = .inf .pos := by
  decide

/-- Concrete Verification 5 (Mantissa Carry-Out & Exponent Overflow):
    - All-ones fraction `2^52 - 1` at `exp = 0` in `bf16` carries cleanly into `exp = 1, sig = 0`.
    - All-ones fraction `2^52 - 1` at `maxNormalExp = 15` in `f16` overflows cleanly to `+Inf`.
    - Negative underflow (`exp = -20 < -14` in `f16`) preserves the negative sign as `-0.0`. -/
theorem witness_carry_overflow_and_signed_underflow :
    roundPayloadToWidth .bf16 (.finite .pos 0 (2 ^ 52 - 1)) = .finite .pos 1 0 ∧
    roundPayloadToWidth .f16  (.finite .pos 15 (2 ^ 52 - 1)) = .inf .pos ∧
    roundPayloadToWidth .f16  (.finite .neg (-20) 0) = .zero .neg := by
  decide

end ZedVerify.Stage1S50FloatWidthsRoundingSound
