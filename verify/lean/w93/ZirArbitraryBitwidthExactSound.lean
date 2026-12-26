/-
  Zero-Trust Lean 4 Formal Soundness Proofs:
  Arbitrary Bit-Exact Integer Width & Offset-Encoding Lowering
  (Bijective Minimal-Bitwidth Encoding `int[lo..=hi] <-> BitVec (ceilLog2 (hi - lo + 1))`,
   Zero-Truncation Invariance, Order Preservation, Exact Intermediate Width Propagation
   for `+`, `-`, `*`, Compositional Expression Lowering Soundness, Concrete Witnesses,
   and Negative Counterexamples)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/w93/ZirArbitraryBitwidthExactSound.lean
  Task: w93_lean_01_arb_bitwidth

  Standalone (zero external imports beyond Lean 4 core `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/w93/ZirArbitraryBitwidthExactSound.lean
-/

namespace ZedVerify.W93.ZirArbitraryBitwidthExactSound

/-! ============================================================================
    Part 1: Exact `bitLen` and `ceilLog2` (Minimal Bitwidth Specification)
    ============================================================================ -/

/-- Structurally recursive fuel-bounded binary length helper, enabling kernel
    reduction in `rfl`/`decide` with zero well-founded recursion overhead. -/
def bitLenFuel : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | fuel + 1, n + 1 => 1 + bitLenFuel fuel ((n + 1) / 2)

/-- Exact binary length of a natural number:
    `bitLen 0 = 0`, and for `m ≥ 1`, `bitLen m = floor(log2(m)) + 1`. -/
def bitLen (m : Nat) : Nat :=
  bitLenFuel m m

/-- Exact ceiling base-2 logarithm:
    `ceilLog2 n` is the minimal bitwidth `w` such that `n ≤ 2 ^ w` (for `n ≥ 1`).
    In particular `ceilLog2 1 = 0`, `ceilLog2 2 = 1`, `ceilLog2 3 = 2`, `ceilLog2 4 = 2`,
    `ceilLog2 5 = 3`, etc. -/
def ceilLog2 (n : Nat) : Nat :=
  bitLen (n - 1)

theorem bitLen_zero : bitLen 0 = 0 := rfl

/-- Clean fuel-irrelevance: any two fuels `f1, f2 ≥ m` yield the same `bitLenFuel`. -/
private theorem bitLenFuel_irrel : ∀ f1 f2 m : Nat, m ≤ f1 → m ≤ f2 →
    bitLenFuel f1 m = bitLenFuel f2 m := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 m h1 _
    have hm0 : m = 0 := Nat.le_zero.mp h1
    subst hm0
    cases f2 <;> rfl
  | succ f1' ih =>
    intro f2 m h1 h2
    cases m with
    | zero =>
      cases f2 <;> rfl
    | succ k =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        simp only [bitLenFuel]
        have hdiv1 : (k + 1) / 2 ≤ f1' := by omega
        have hdiv2 : (k + 1) / 2 ≤ f2' := by omega
        rw [ih f2' ((k + 1) / 2) hdiv1 hdiv2]

theorem bitLen_succ (n : Nat) : bitLen (n + 1) = 1 + bitLen ((n + 1) / 2) := by
  unfold bitLen
  simp only [bitLenFuel]
  rw [bitLenFuel_irrel n ((n + 1) / 2) ((n + 1) / 2) (by omega) (Nat.le_refl _)]

/-- Helper: `2 ^ (1 + k) = 2 * 2 ^ k`. -/
private theorem pow2_succ_left (k : Nat) : 2 ^ (1 + k) = 2 * 2 ^ k := by
  rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]

/-- Sufficiency of `bitLen`: every `m : Nat` satisfies `m < 2 ^ bitLen m`. -/
theorem lt_pow2_bitLen : ∀ m : Nat, m < 2 ^ bitLen m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero =>
      simp [bitLen_zero]
    | succ k =>
      rw [bitLen_succ, pow2_succ_left]
      have hdiv : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      have hih : (k + 1) / 2 < 2 ^ bitLen ((k + 1) / 2) := ih _ hdiv
      omega

/-- Tightness of `bitLen`: every `m ≥ 1` satisfies `2 ^ (bitLen m - 1) ≤ m`. -/
theorem pow2_pred_bitLen_le : ∀ m : Nat, 1 ≤ m → 2 ^ (bitLen m - 1) ≤ m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    cases m with
    | zero => omega
    | succ k =>
      rw [bitLen_succ]
      simp only [Nat.add_sub_cancel_left]
      by_cases hq : (k + 1) / 2 = 0
      · rw [hq, bitLen_zero]
        omega
      · have hq_pos : 1 ≤ (k + 1) / 2 := Nat.pos_of_ne_zero hq
        have hdiv : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
        have hih := ih ((k + 1) / 2) hdiv hq_pos
        have hbl_pos : 1 ≤ bitLen ((k + 1) / 2) := by
          cases h : (k + 1) / 2 with
          | zero => omega
          | succ q => rw [bitLen_succ]; omega
        have hpow : 2 ^ bitLen ((k + 1) / 2) = 2 * 2 ^ (bitLen ((k + 1) / 2) - 1) := by
          have : bitLen ((k + 1) / 2) = 1 + (bitLen ((k + 1) / 2) - 1) := by omega
          conv => lhs; rw [this]
          exact pow2_succ_left _
        rw [hpow]
        omega

/-- Optimality of `bitLen`: if `m < 2 ^ w`, then `bitLen m ≤ w`. -/
theorem bitLen_le_of_lt_pow2 {m w : Nat} (h : m < 2 ^ w) : bitLen m ≤ w := by
  by_cases hm : m = 0
  · subst hm; simp [bitLen_zero]
  · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm
    have hlow : 2 ^ (bitLen m - 1) ≤ m := pow2_pred_bitLen_le m hm_pos
    have hlt : 2 ^ (bitLen m - 1) < 2 ^ w := Nat.lt_of_le_of_lt hlow h
    have hexp : bitLen m - 1 < w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    have hbl_pos : 1 ≤ bitLen m := by
      cases m with
      | zero => omega
      | succ k => rw [bitLen_succ]; omega
    omega

/-- Monotonicity of `bitLen`. -/
theorem bitLen_mono {a b : Nat} (h : a ≤ b) : bitLen a ≤ bitLen b :=
  bitLen_le_of_lt_pow2 (Nat.lt_of_le_of_lt h (lt_pow2_bitLen b))

/-- `ceilLog2 1 = 0`: a 1-element set requires 0 bits. -/
theorem ceilLog2_one : ceilLog2 1 = 0 := rfl

/-- Sufficiency of `ceilLog2`: for every `n ≥ 1`, `n ≤ 2 ^ ceilLog2 n`. -/
theorem le_pow2_ceilLog2 {n : Nat} (hn : 1 ≤ n) : n ≤ 2 ^ ceilLog2 n := by
  have h := lt_pow2_bitLen (n - 1)
  unfold ceilLog2
  omega

/-- Strict minimality of `ceilLog2`: for every `n ≥ 2`, `2 ^ (ceilLog2 n - 1) < n`. -/
theorem pow2_pred_ceilLog2_lt {n : Nat} (hn : 2 ≤ n) : 2 ^ (ceilLog2 n - 1) < n := by
  have h := pow2_pred_bitLen_le (n - 1) (by omega)
  unfold ceilLog2
  omega

/-- Universality / Optimality of `ceilLog2`: any bitwidth `w` fitting `n` satisfies `ceilLog2 n ≤ w`. -/
theorem ceilLog2_le_of_le_pow2 {n w : Nat} (hn : 1 ≤ n) (hw : n ≤ 2 ^ w) : ceilLog2 n ≤ w := by
  unfold ceilLog2
  exact bitLen_le_of_lt_pow2 (by omega)

/-- Exact characterization of `ceilLog2` for `n ≥ 1`:
    `ceilLog2 n ≤ w ↔ n ≤ 2 ^ w`. -/
theorem ceilLog2_le_iff {n w : Nat} (hn : 1 ≤ n) : ceilLog2 n ≤ w ↔ n ≤ 2 ^ w := by
  constructor
  · intro h
    have h1 := le_pow2_ceilLog2 hn
    have h2 : 2 ^ ceilLog2 n ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) h
    exact Nat.le_trans h1 h2
  · exact ceilLog2_le_of_le_pow2 hn

/-- Monotonicity of `ceilLog2`. -/
theorem ceilLog2_mono {a b : Nat} (h : a ≤ b) : ceilLog2 a ≤ ceilLog2 b :=
  bitLen_mono (Nat.sub_le_sub_right h 1)

/-- Exact value at powers of two: `ceilLog2 (2 ^ k) = k`. -/
theorem ceilLog2_pow2 (k : Nat) : ceilLog2 (2 ^ k) = k := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hle : ceilLog2 (2 ^ k) ≤ k := ceilLog2_le_of_le_pow2 hpos (Nat.le_refl _)
  have hge : k ≤ ceilLog2 (2 ^ k) := by
    cases k with
    | zero => exact Nat.zero_le _
    | succ k' =>
      have hle1 := le_pow2_ceilLog2 hpos
      have hlt2 : 2 ^ k' < 2 ^ (k' + 1) :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k')
      have hlt3 : 2 ^ k' < 2 ^ ceilLog2 (2 ^ (k' + 1)) := Nat.lt_of_lt_of_le hlt2 hle1
      have hstrict : k' < ceilLog2 (2 ^ (k' + 1)) :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt3
      omega
  exact Nat.le_antisymm hle hge

/-- Exact value just above a power of two: `ceilLog2 (2 ^ k + 1) = k + 1`. -/
theorem ceilLog2_pow2_succ (k : Nat) : ceilLog2 (2 ^ k + 1) = k + 1 := by
  have hpos : 1 ≤ 2 ^ k + 1 := Nat.le_add_left 1 (2 ^ k)
  have hle : ceilLog2 (2 ^ k + 1) ≤ k + 1 := by
    apply ceilLog2_le_of_le_pow2 hpos
    rw [Nat.pow_succ]
    have := Nat.one_le_pow k 2 (by decide)
    omega
  have hge : k + 1 ≤ ceilLog2 (2 ^ k + 1) := by
    have h1 := le_pow2_ceilLog2 hpos
    have hlt : 2 ^ k < 2 ^ ceilLog2 (2 ^ k + 1) := by omega
    have hexp : k < ceilLog2 (2 ^ k + 1) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    omega
  exact Nat.le_antisymm hle hge


/-! ============================================================================
    Part 2: Integer Interval Domain `int[lo..=hi]`
    ============================================================================ -/

/-- Closed integer interval `int[lo..=hi]`. -/
structure IntRange where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Validity invariant: the interval is non-empty (`lo ≤ hi`). -/
def IntRange.valid (r : IntRange) : Prop :=
  r.lo ≤ r.hi

instance (r : IntRange) : Decidable r.valid :=
  inferInstanceAs (Decidable (r.lo ≤ r.hi))

/-- Membership predicate: `x ∈ int[lo..=hi]`. -/
def IntRange.contains (r : IntRange) (x : Int) : Prop :=
  r.lo ≤ x ∧ x ≤ r.hi

instance (r : IntRange) (x : Int) : Decidable (r.contains x) :=
  inferInstanceAs (Decidable (r.lo ≤ x ∧ x ≤ r.hi))

/-- Span `hi - lo` as a natural number. -/
def IntRange.span (r : IntRange) : Nat :=
  (r.hi - r.lo).toNat

/-- Cardinality `hi - lo + 1` as a natural number. -/
def IntRange.card (r : IntRange) : Nat :=
  (r.hi - r.lo + 1).toNat

/-- Exact minimal bitwidth `ceil(log2(hi - lo + 1))` required to represent `int[lo..=hi]`. -/
def IntRange.minBits (r : IntRange) : Nat :=
  ceilLog2 r.card

theorem IntRange.contains_implies_valid {r : IntRange} {x : Int} (h : r.contains x) : r.valid :=
  Int.le_trans h.1 h.2

theorem IntRange.card_eq_span_succ {r : IntRange} (hv : r.valid) : r.card = r.span + 1 := by
  unfold card span valid at *
  omega

theorem IntRange.card_pos {r : IntRange} (hv : r.valid) : 1 ≤ r.card := by
  rw [card_eq_span_succ hv]
  omega

theorem IntRange.card_cast {r : IntRange} (hv : r.valid) : (r.card : Int) = r.hi - r.lo + 1 := by
  unfold card valid at *
  omega

theorem IntRange.span_cast {r : IntRange} (hv : r.valid) : (r.span : Int) = r.hi - r.lo := by
  unfold span valid at *
  omega

theorem IntRange.minBits_eq_bitLen_span {r : IntRange} (hv : r.valid) :
    r.minBits = bitLen r.span := by
  unfold minBits ceilLog2
  rw [card_eq_span_succ hv]
  simp

theorem IntRange.card_le_pow2_minBits {r : IntRange} (hv : r.valid) :
    r.card ≤ 2 ^ r.minBits :=
  le_pow2_ceilLog2 (card_pos hv)

theorem IntRange.span_lt_pow2_minBits {r : IntRange} (hv : r.valid) :
    r.span < 2 ^ r.minBits := by
  have h1 := card_le_pow2_minBits hv
  rw [card_eq_span_succ hv] at h1
  omega

theorem IntRange.minBits_minimal {r : IntRange} (hstrict : r.lo < r.hi) :
    2 ^ (r.minBits - 1) < r.card := by
  have hcard2 : 2 ≤ r.card := by
    unfold card at *
    omega
  exact pow2_pred_ceilLog2_lt hcard2

theorem IntRange.minBits_singleton (c : Int) : (IntRange.mk c c).minBits = 0 := by
  unfold minBits card ceilLog2
  simp [bitLen_zero]


/-! ============================================================================
    Part 3: Offset-Encoding Lowering, Bijection, Zero-Truncation & Monotonicity
    ============================================================================ -/

/-- Natural-number offset of `x` from `r.lo`: `u = (x - r.lo).toNat`. -/
def encodeOffsetNat (r : IntRange) (x : Int) : Nat :=
  (x - r.lo).toNat

/-- Reconstruct mathematical integer from an unsigned offset `u`: `r.lo + u`. -/
def decodeOffsetNat (r : IntRange) (u : Nat) : Int :=
  r.lo + (u : Int)

/-- Hardware `w`-bit unsigned truncation (`u mod 2^w`). -/
def truncU (w : Nat) (u : Nat) : Nat :=
  u % (2 ^ w)

/-- Bit-vector offset encoding into a fixed `w`-bit register `BitVec w`. -/
def encodeOffsetBits (r : IntRange) (w : Nat) (x : Int) : BitVec w :=
  BitVec.ofNat w (encodeOffsetNat r x)

/-- Bit-vector offset decoding back to mathematical `Int`. -/
def decodeOffsetBits (r : IntRange) {w : Nat} (bv : BitVec w) : Int :=
  decodeOffsetNat r bv.toNat

/-- Every in-range value `x ∈ int[lo..=hi]` has offset strictly below `r.card`. -/
theorem encodeOffsetNat_lt_card {r : IntRange} {x : Int} (hx : r.contains x) :
    encodeOffsetNat r x < r.card := by
  unfold encodeOffsetNat IntRange.card IntRange.contains at *
  omega

/-- Every in-range value `x ∈ int[lo..=hi]` has offset at most `r.span`. -/
theorem encodeOffsetNat_le_span {r : IntRange} {x : Int} (hx : r.contains x) :
    encodeOffsetNat r x ≤ r.span := by
  unfold encodeOffsetNat IntRange.span IntRange.contains at *
  omega

/-- Cast identity for in-range offset encoding. -/
theorem encodeOffsetNat_cast {r : IntRange} {x : Int} (hx : r.contains x) :
    (encodeOffsetNat r x : Int) = x - r.lo := by
  unfold encodeOffsetNat IntRange.contains at *
  omega

/-- **Zero-Truncation Theorem (Natural-Number Hardware Mask)**:
    For any bitwidth `w ≥ r.minBits` and `x ∈ r`, `encodeOffsetNat r x < 2 ^ w`
    and `truncU w (encodeOffsetNat r x) = encodeOffsetNat r x`. -/
theorem encodeOffsetNat_lt_pow2 {r : IntRange} {w : Nat} {x : Int}
    (hx : r.contains x) (hw : r.minBits ≤ w) :
    encodeOffsetNat r x < 2 ^ w := by
  have hv := r.contains_implies_valid hx
  have hlt := encodeOffsetNat_lt_card hx
  have hle := r.card_le_pow2_minBits hv
  have hpow : 2 ^ r.minBits ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  exact Nat.lt_of_lt_of_le hlt (Nat.le_trans hle hpow)

theorem encodeOffset_zero_truncation {r : IntRange} {w : Nat} {x : Int}
    (hx : r.contains x) (hw : r.minBits ≤ w) :
    truncU w (encodeOffsetNat r x) = encodeOffsetNat r x := by
  unfold truncU
  exact Nat.mod_eq_of_lt (encodeOffsetNat_lt_pow2 hx hw)

/-- **Zero-Truncation Theorem (`BitVec w`)**:
    Converting to `BitVec w` preserves the exact unsigned offset with zero truncation. -/
theorem encodeOffsetBits_toNat {r : IntRange} {w : Nat} {x : Int}
    (hx : r.contains x) (hw : r.minBits ≤ w) :
    (encodeOffsetBits r w x).toNat = encodeOffsetNat r x := by
  unfold encodeOffsetBits
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (encodeOffsetNat_lt_pow2 hx hw)

/-- **Left-Inverse (Exact Round-Trip Soundness)**:
    For any `w ≥ r.minBits` and `x ∈ int[lo..=hi]`,
    `decodeOffsetBits r (encodeOffsetBits r w x) = x`. -/
theorem decode_encode_exact {r : IntRange} {w : Nat} {x : Int}
    (hx : r.contains x) (hw : r.minBits ≤ w) :
    decodeOffsetBits r (encodeOffsetBits r w x) = x := by
  unfold decodeOffsetBits decodeOffsetNat
  rw [encodeOffsetBits_toNat hx hw, encodeOffsetNat_cast hx]
  omega

/-- Decoding any valid code (`bv.toNat < r.card`) lands inside `int[lo..=hi]`. -/
theorem decodeOffsetBits_contains {r : IntRange} {w : Nat} (hv : r.valid)
    (bv : BitVec w) (hcode : bv.toNat < r.card) :
    r.contains (decodeOffsetBits r bv) := by
  unfold decodeOffsetBits decodeOffsetNat IntRange.contains
  have hcard := r.card_cast hv
  omega

/-- **Right-Inverse**:
    For any `bv : BitVec w`, `encodeOffsetBits r w (decodeOffsetBits r bv) = bv`. -/
theorem encode_decode_exact {r : IntRange} {w : Nat} (bv : BitVec w) :
    encodeOffsetBits r w (decodeOffsetBits r bv) = bv := by
  apply BitVec.eq_of_toNat_eq
  unfold encodeOffsetBits decodeOffsetBits decodeOffsetNat encodeOffsetNat
  rw [BitVec.toNat_ofNat]
  have hsub : (r.lo + (bv.toNat : Int) - r.lo).toNat = bv.toNat := by omega
  rw [hsub]
  exact Nat.mod_eq_of_lt bv.isLt

/-- **Full Bijection Witness** between `{ x : Int // r.contains x }`
    and `{ bv : BitVec r.minBits // bv.toNat < r.card }`. -/
def encodeSubtype (r : IntRange) (x : { x : Int // r.contains x }) :
    { bv : BitVec r.minBits // bv.toNat < r.card } :=
  ⟨encodeOffsetBits r r.minBits x.val, by
    rw [encodeOffsetBits_toNat x.property (Nat.le_refl _)]
    exact encodeOffsetNat_lt_card x.property⟩

def decodeSubtype (r : IntRange) (hv : r.valid)
    (bv : { bv : BitVec r.minBits // bv.toNat < r.card }) :
    { x : Int // r.contains x } :=
  ⟨decodeOffsetBits r bv.val, decodeOffsetBits_contains hv bv.val bv.property⟩

theorem offset_bijection_left_inv (r : IntRange) (hv : r.valid)
    (x : { x : Int // r.contains x }) :
    decodeSubtype r hv (encodeSubtype r x) = x := by
  apply Subtype.ext
  exact decode_encode_exact x.property (Nat.le_refl _)

theorem offset_bijection_right_inv (r : IntRange) (hv : r.valid)
    (bv : { bv : BitVec r.minBits // bv.toNat < r.card }) :
    encodeSubtype r (decodeSubtype r hv bv) = bv := by
  apply Subtype.ext
  exact encode_decode_exact bv.val

/-- **Injectivity** of offset encoding on `int[lo..=hi]`. -/
theorem encodeOffsetBits_injective {r : IntRange} {w : Nat} {x y : Int}
    (hx : r.contains x) (hy : r.contains y) (hw : r.minBits ≤ w)
    (heq : encodeOffsetBits r w x = encodeOffsetBits r w y) : x = y := by
  have h1 := decode_encode_exact hx hw
  have h2 := decode_encode_exact hy hw
  rw [heq] at h1
  exact Eq.trans h1.symm h2

/-- **Full-Width Bijection (Power-of-Two Span)**:
    When `r.card = 2 ^ w`, EVERY `BitVec w` decodes into `r` and round-trips bijectively. -/
theorem full_pow2_surjective {r : IntRange} {w : Nat}
    (hv : r.valid) (hpow : r.card = 2 ^ w) (bv : BitVec w) :
    r.contains (decodeOffsetBits r bv) ∧
      encodeOffsetBits r w (decodeOffsetBits r bv) = bv := by
  have hcode : bv.toNat < r.card := by rw [hpow]; exact bv.isLt
  exact ⟨decodeOffsetBits_contains hv bv hcode, encode_decode_exact bv⟩

/-- **Order Preservation (Signed-to-Unsigned Comparison Lowering)**:
    `x ≤ y ↔ (encodeOffsetBits r w x).toNat ≤ (encodeOffsetBits r w y).toNat`. -/
theorem encodeOffsetBits_le_iff {r : IntRange} {w : Nat} {x y : Int}
    (hx : r.contains x) (hy : r.contains y) (hw : r.minBits ≤ w) :
    x ≤ y ↔ (encodeOffsetBits r w x).toNat ≤ (encodeOffsetBits r w y).toNat := by
  rw [encodeOffsetBits_toNat hx hw, encodeOffsetBits_toNat hy hw]
  unfold encodeOffsetNat IntRange.contains at *
  omega

theorem encodeOffsetBits_lt_iff {r : IntRange} {w : Nat} {x y : Int}
    (hx : r.contains x) (hy : r.contains y) (hw : r.minBits ≤ w) :
    x < y ↔ (encodeOffsetBits r w x).toNat < (encodeOffsetBits r w y).toNat := by
  rw [encodeOffsetBits_toNat hx hw, encodeOffsetBits_toNat hy hw]
  unfold encodeOffsetNat IntRange.contains at *
  omega

/-- **Zero-Bit Singleton Lowering**:
    For `int[c..=c]`, `minBits = 0`, and `decodeOffsetBits ⟨c, c⟩ (0#0) = c`. -/
theorem singleton_zero_bits_sound (c : Int) :
    (IntRange.mk c c).minBits = 0 ∧
      encodeOffsetBits ⟨c, c⟩ 0 c = 0#0 ∧
      decodeOffsetBits ⟨c, c⟩ (0#0) = c := by
  refine ⟨IntRange.minBits_singleton c, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp [encodeOffsetBits, encodeOffsetNat]
  · simp [decodeOffsetBits, decodeOffsetNat]


/-! ============================================================================
    Part 4: Exact Interval Arithmetic & Intermediate Width Propagation (`+`, `-`, `*`)
    ============================================================================ -/

/-- Exact interval addition: `int[lo1..=hi1] + int[lo2..=hi2] = int[lo1+lo2..=hi1+hi2]`. -/
def IntRange.add (a b : IntRange) : IntRange :=
  ⟨a.lo + b.lo, a.hi + b.hi⟩

/-- Exact interval subtraction: `int[lo1..=hi1] - int[lo2..=hi2] = int[lo1-hi2..=hi1-lo2]`. -/
def IntRange.sub (a b : IntRange) : IntRange :=
  ⟨a.lo - b.hi, a.hi - b.lo⟩

/-- Exact interval multiplication over all 4 corner products. -/
def IntRange.mul (a b : IntRange) : IntRange :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)⟩

/-! --- Addition Soundness, Tightness & Width Propagation --- -/

theorem IntRange.add_valid {a b : IntRange} (ha : a.valid) (hb : b.valid) :
    (a.add b).valid := by
  unfold add valid at *; dsimp only; omega

theorem IntRange.add_contains {a b : IntRange} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) :
    (a.add b).contains (x + y) := by
  unfold add contains at *; dsimp only; omega

theorem IntRange.add_tight {a b : IntRange} (ha : a.valid) (hb : b.valid) :
    (∃ x y, a.contains x ∧ b.contains y ∧ x + y = (a.add b).lo) ∧
    (∃ x y, a.contains x ∧ b.contains y ∧ x + y = (a.add b).hi) := by
  constructor
  · exact ⟨a.lo, b.lo, ⟨Int.le_refl _, ha⟩, ⟨Int.le_refl _, hb⟩, rfl⟩
  · exact ⟨a.hi, b.hi, ⟨ha, Int.le_refl _⟩, ⟨hb, Int.le_refl _⟩, rfl⟩

theorem IntRange.add_span {a b : IntRange} (ha : a.valid) (hb : b.valid) :
    (a.add b).span = a.span + b.span := by
  unfold add span valid at *; dsimp only; omega

theorem IntRange.add_card {a b : IntRange} (ha : a.valid) (hb : b.valid) :
    (a.add b).card = a.card + b.card - 1 := by
  unfold add card valid at *; dsimp only; omega

/-- Intermediate width propagation upper bound for `+`:
    `(a.add b).minBits ≤ max a.minBits b.minBits + 1`. -/
theorem IntRange.add_minBits_le {a b : IntRange} (ha : a.valid) (hb : b.valid) :
    (a.add b).minBits ≤ max a.minBits b.minBits + 1 := by
  have hv := add_valid ha hb
  apply ceilLog2_le_of_le_pow2 (card_pos hv)
  have hca := a.card_le_pow2_minBits ha
  have hcb := b.card_le_pow2_minBits hb
  have hpa : 2 ^ a.minBits ≤ 2 ^ max a.minBits b.minBits :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left _ _)
  have hpb : 2 ^ b.minBits ≤ 2 ^ max a.minBits b.minBits :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right _ _)
  rw [add_card ha hb, Nat.pow_succ]
  omega

/-! --- Subtraction Soundness, Tightness & Width Propagation --- -/

theorem IntRange.sub_valid {a b : IntRange} (ha : a.valid) (hb : b.valid) :
    (a.sub b).valid := by
  unfold sub valid at *; dsimp only; omega

theorem IntRange.sub_contains {a b : IntRange} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) :
    (a.sub b).contains (x - y) := by
  unfold sub contains at *; dsimp only; omega

theorem IntRange.sub_tight {a b : IntRange} (ha : a.valid) (hb : b.valid) :
    (∃ x y, a.contains x ∧ b.contains y ∧ x - y = (a.sub b).lo) ∧
    (∃ x y, a.contains x ∧ b.contains y ∧ x - y = (a.sub b).hi) := by
  constructor
  · exact ⟨a.lo, b.hi, ⟨Int.le_refl _, ha⟩, ⟨hb, Int.le_refl _⟩, rfl⟩
  · exact ⟨a.hi, b.lo, ⟨ha, Int.le_refl _⟩, ⟨Int.le_refl _, hb⟩, rfl⟩

theorem IntRange.sub_span {a b : IntRange} (ha : a.valid) (hb : b.valid) :
    (a.sub b).span = a.span + b.span := by
  unfold sub span valid at *; dsimp only; omega

theorem IntRange.sub_card {a b : IntRange} (ha : a.valid) (hb : b.valid) :
    (a.sub b).card = a.card + b.card - 1 := by
  unfold sub card valid at *; dsimp only; omega

/-- Intermediate width propagation upper bound for `-`:
    `(a.sub b).minBits ≤ max a.minBits b.minBits + 1`. -/
theorem IntRange.sub_minBits_le {a b : IntRange} (ha : a.valid) (hb : b.valid) :
    (a.sub b).minBits ≤ max a.minBits b.minBits + 1 := by
  have hv := sub_valid ha hb
  apply ceilLog2_le_of_le_pow2 (card_pos hv)
  have hca := a.card_le_pow2_minBits ha
  have hcb := b.card_le_pow2_minBits hb
  have hpa : 2 ^ a.minBits ≤ 2 ^ max a.minBits b.minBits :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left _ _)
  have hpb : 2 ^ b.minBits ≤ 2 ^ max a.minBits b.minBits :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right _ _)
  rw [sub_card ha hb, Nat.pow_succ]
  omega

/-! --- Multiplication Soundness, Tightness & Width Propagation --- -/

private theorem int_min_choice (x y : Int) : min x y = x ∨ min x y = y := by
  by_cases h : x ≤ y
  · exact Or.inl (Int.min_eq_left h)
  · exact Or.inr (Int.min_eq_right (Int.le_of_lt (Int.lt_of_not_ge h)))

private theorem int_max_choice (x y : Int) : max x y = x ∨ max x y = y := by
  by_cases h : x ≤ y
  · exact Or.inr (Int.max_eq_right h)
  · exact Or.inl (Int.max_eq_left (Int.le_of_lt (Int.lt_of_not_ge h)))

/-- Helper: bilinear monotonicity on a closed interval `[lo, hi]` for fixed factor `c`. -/
private theorem mul_between_endpoints_right {lo hi x : Int} (c : Int)
    (hlo : lo ≤ x) (hhi : x ≤ hi) :
    min (lo * c) (hi * c) ≤ x * c ∧ x * c ≤ max (lo * c) (hi * c) := by
  by_cases hc : 0 ≤ c
  · have h1 : lo * c ≤ x * c := Int.mul_le_mul_of_nonneg_right hlo hc
    have h2 : x * c ≤ hi * c := Int.mul_le_mul_of_nonneg_right hhi hc
    exact ⟨Int.le_trans (Int.min_le_left _ _) h1, Int.le_trans h2 (Int.le_max_right _ _)⟩
  · have hc' : c ≤ 0 := Int.le_of_lt (Int.lt_of_not_ge hc)
    have h1 : hi * c ≤ x * c := Int.mul_le_mul_of_nonpos_right hhi hc'
    have h2 : x * c ≤ lo * c := Int.mul_le_mul_of_nonpos_right hlo hc'
    exact ⟨Int.le_trans (Int.min_le_right _ _) h1, Int.le_trans h2 (Int.le_max_left _ _)⟩

private theorem mul_between_endpoints_left {lo hi y : Int} (c : Int)
    (hlo : lo ≤ y) (hhi : y ≤ hi) :
    min (c * lo) (c * hi) ≤ c * y ∧ c * y ≤ max (c * lo) (c * hi) := by
  have h := mul_between_endpoints_right c hlo hhi
  simpa [Int.mul_comm] using h

theorem IntRange.mul_valid {a b : IntRange} (_ha : a.valid) (_hb : b.valid) :
    (a.mul b).valid := by
  unfold mul valid
  dsimp only
  have h1 : min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) ≤ a.lo * b.lo :=
    Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _)
  have h2 : a.lo * b.lo ≤ max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) :=
    Int.le_trans (Int.le_max_left _ _) (Int.le_max_left _ _)
  exact Int.le_trans h1 h2

/-- **Multiplication Interval Containment**:
    For all `x ∈ a` and `y ∈ b`, `x * y ∈ a.mul b`. -/
theorem IntRange.mul_contains {a b : IntRange} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) :
    (a.mul b).contains (x * y) := by
  have hxy := mul_between_endpoints_right y hx.1 hx.2
  have halo := mul_between_endpoints_left a.lo hy.1 hy.2
  have hahi := mul_between_endpoints_left a.hi hy.1 hy.2
  unfold mul contains
  dsimp only
  constructor
  · have hmin : min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) ≤
        min (a.lo * y) (a.hi * y) := by
      apply Int.le_min.mpr
      exact ⟨Int.le_trans (Int.min_le_left _ _) halo.1,
             Int.le_trans (Int.min_le_right _ _) hahi.1⟩
    exact Int.le_trans hmin hxy.1
  · have hmax : max (a.lo * y) (a.hi * y) ≤
        max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) := by
      apply Int.max_le.mpr
      exact ⟨Int.le_trans halo.2 (Int.le_max_left _ _),
             Int.le_trans hahi.2 (Int.le_max_right _ _)⟩
    exact Int.le_trans hxy.2 hmax

/-- **Multiplication Interval Tightness**:
    Both endpoints of `a.mul b` are attained by corner pairs `(x, y) ∈ a × b`. -/
theorem IntRange.mul_tight {a b : IntRange} (ha : a.valid) (hb : b.valid) :
    (∃ x y, a.contains x ∧ b.contains y ∧ x * y = (a.mul b).lo) ∧
    (∃ x y, a.contains x ∧ b.contains y ∧ x * y = (a.mul b).hi) := by
  have halo : a.contains a.lo := ⟨Int.le_refl _, ha⟩
  have hahi : a.contains a.hi := ⟨ha, Int.le_refl _⟩
  have hblo : b.contains b.lo := ⟨Int.le_refl _, hb⟩
  have hbhi : b.contains b.hi := ⟨hb, Int.le_refl _⟩
  unfold mul
  dsimp only
  constructor
  · rcases int_min_choice (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) with h1 | h1
    · rcases int_min_choice (a.lo * b.lo) (a.lo * b.hi) with h2 | h2
      · exact ⟨a.lo, b.lo, halo, hblo, by rw [h1, h2]⟩
      · exact ⟨a.lo, b.hi, halo, hbhi, by rw [h1, h2]⟩
    · rcases int_min_choice (a.hi * b.lo) (a.hi * b.hi) with h2 | h2
      · exact ⟨a.hi, b.lo, hahi, hblo, by rw [h1, h2]⟩
      · exact ⟨a.hi, b.hi, hahi, hbhi, by rw [h1, h2]⟩
  · rcases int_max_choice (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) with h1 | h1
    · rcases int_max_choice (a.lo * b.lo) (a.lo * b.hi) with h2 | h2
      · exact ⟨a.lo, b.lo, halo, hblo, by rw [h1, h2]⟩
      · exact ⟨a.lo, b.hi, halo, hbhi, by rw [h1, h2]⟩
    · rcases int_max_choice (a.hi * b.lo) (a.hi * b.hi) with h2 | h2
      · exact ⟨a.hi, b.lo, hahi, hblo, by rw [h1, h2]⟩
      · exact ⟨a.hi, b.hi, hahi, hbhi, by rw [h1, h2]⟩

/-- Zero-based unsigned multiplication width propagation:
    If `a = int[0..=hi_a]` and `b = int[0..=hi_b]`, then
    `(a.mul b).minBits ≤ a.minBits + b.minBits`. -/
theorem IntRange.mul_nonneg_zero_lo_minBits_le {a b : IntRange}
    (ha : a.valid) (hb : b.valid) (halo : a.lo = 0) (hblo : b.lo = 0) :
    (a.mul b).minBits ≤ a.minBits + b.minBits := by
  have hv := mul_valid ha hb
  apply ceilLog2_le_of_le_pow2 (card_pos hv)
  have ha0 : 0 ≤ a.hi := by unfold valid at ha; omega
  have hb0 : 0 ≤ b.hi := by unfold valid at hb; omega
  have hab0 : 0 ≤ a.hi * b.hi := Int.mul_nonneg ha0 hb0
  have hmul_lo : (a.mul b).lo = 0 := by
    unfold mul
    simp [halo, hblo, Int.min_eq_left hab0]
  have hmul_hi : (a.mul b).hi = a.hi * b.hi := by
    unfold mul
    simp [halo, hblo, Int.max_eq_right hab0]
  have hcard_mul : (a.mul b).card = a.hi.toNat * b.hi.toNat + 1 := by
    unfold card
    rw [hmul_lo, hmul_hi]
    have hmul_toNat : (a.hi * b.hi).toNat = a.hi.toNat * b.hi.toNat := by
      have ha_eq : a.hi = (a.hi.toNat : Int) := by omega
      have hb_eq : b.hi = (b.hi.toNat : Int) := by omega
      conv => lhs; rw [ha_eq, hb_eq]
      exact Int.toNat_natCast (a.hi.toNat * b.hi.toNat)
    omega
  have hca : a.hi.toNat + 1 ≤ 2 ^ a.minBits := by
    have h := a.card_le_pow2_minBits ha
    unfold card at h
    omega
  have hcb : b.hi.toNat + 1 ≤ 2 ^ b.minBits := by
    have h := b.card_le_pow2_minBits hb
    unfold card at h
    omega
  rw [hcard_mul, Nat.pow_add]
  have hprod : (a.hi.toNat + 1) * (b.hi.toNat + 1) ≤ 2 ^ a.minBits * 2 ^ b.minBits :=
    Nat.mul_le_mul hca hcb
  have hge : a.hi.toNat * b.hi.toNat + 1 ≤ (a.hi.toNat + 1) * (b.hi.toNat + 1) := by
    have hexp : (a.hi.toNat + 1) * (b.hi.toNat + 1) =
        a.hi.toNat * b.hi.toNat + a.hi.toNat + b.hi.toNat + 1 := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega
    omega
  exact Nat.le_trans hge hprod


/-! ============================================================================
    Part 5: Lowered Offset-Encoded BitVec Operations (`+`, `-`, `*`)
    ============================================================================ -/

/-- Helper: `BitVec.ofInt w` agrees with `BitVec.ofNat w z.toNat` for non-negative `z : Int`. -/
private theorem bitVec_ofInt_eq_ofNat {w : Nat} {z : Int} (hz : 0 ≤ z) :
    BitVec.ofInt w z = BitVec.ofNat w z.toNat := by
  have h : z = (z.toNat : Int) := by omega
  conv => lhs; rw [h]
  exact BitVec.ofInt_natCast w z.toNat

/-- Helper: `BitVec.ofInt w` is a subtraction homomorphism. -/
private theorem bitVec_ofInt_sub (w : Nat) (x y : Int) :
    BitVec.ofInt w (x - y) = BitVec.ofInt w x - BitVec.ofInt w y := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

/-- Helper: `zeroExtend` of a `BitVec w1` into `BitVec w2` equals `BitVec.ofInt w2 (bv.toNat : Int)`. -/
private theorem bitVec_zeroExtend_eq_ofInt {w1 w2 : Nat} (bv : BitVec w1) :
    bv.zeroExtend w2 = BitVec.ofInt w2 (bv.toNat : Int) := by
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp

/-- **Lowered Offset-Encoded Addition**:
    Zero-extend both operands to `(a.add b).minBits` and add directly.
    The offsets `lo_a` and `lo_b` cancel identically! -/
def lowerAddBits (a b : IntRange)
    (ua : BitVec a.minBits) (ub : BitVec b.minBits) : BitVec (a.add b).minBits :=
  ua.zeroExtend (a.add b).minBits + ub.zeroExtend (a.add b).minBits

/-- **Lowered Offset-Encoded Subtraction**:
    Zero-extend both operands to `(a.sub b).minBits` and apply the exact span bias `b.span`:
    `ua + b.span - ub`. -/
def lowerSubBits (a b : IntRange)
    (ua : BitVec a.minBits) (ub : BitVec b.minBits) : BitVec (a.sub b).minBits :=
  (ua.zeroExtend (a.sub b).minBits + BitVec.ofNat (a.sub b).minBits b.span) -
    ub.zeroExtend (a.sub b).minBits

/-- **Lowered Offset-Encoded Multiplication**:
    Evaluate `(lo_a + ua) * (lo_b + ub) - (a.mul b).lo` directly in modular `BitVec (a.mul b).minBits`
    arithmetic. By the ring homomorphism `Int → BitVec w_out` and range containment
    `0 ≤ x * y - (a.mul b).lo < 2 ^ w_out`, this produces the exact offset-encoded product! -/
def lowerMulBits (a b : IntRange)
    (ua : BitVec a.minBits) (ub : BitVec b.minBits) : BitVec (a.mul b).minBits :=
  let w := (a.mul b).minBits
  (BitVec.ofInt w a.lo + ua.zeroExtend w) * (BitVec.ofInt w b.lo + ub.zeroExtend w) -
    BitVec.ofInt w (a.mul b).lo

/-- **Soundness of Lowered Addition**:
    Commutes with offset encoding and preserves exact mathematical integer addition. -/
theorem lowerAddBits_encode {a b : IntRange} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) :
    lowerAddBits a b (encodeOffsetBits a a.minBits x) (encodeOffsetBits b b.minBits y) =
      encodeOffsetBits (a.add b) (a.add b).minBits (x + y) := by
  have hxy := IntRange.add_contains hx hy
  unfold lowerAddBits
  rw [bitVec_zeroExtend_eq_ofInt, bitVec_zeroExtend_eq_ofInt]
  rw [encodeOffsetBits_toNat hx (Nat.le_refl _), encodeOffsetBits_toNat hy (Nat.le_refl _)]
  rw [encodeOffsetNat_cast hx, encodeOffsetNat_cast hy]
  rw [← BitVec.ofInt_add]
  have hsum : (x - a.lo) + (y - b.lo) = (x + y) - (a.add b).lo := by
    unfold IntRange.add; dsimp only; omega
  rw [hsum]
  have hnn : 0 ≤ (x + y) - (a.add b).lo := by
    unfold IntRange.contains at hxy; omega
  rw [bitVec_ofInt_eq_ofNat hnn]
  rfl

theorem lowerAddBits_exact {a b : IntRange} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) :
    decodeOffsetBits (a.add b)
      (lowerAddBits a b (encodeOffsetBits a a.minBits x) (encodeOffsetBits b b.minBits y)) =
      x + y := by
  rw [lowerAddBits_encode hx hy]
  exact decode_encode_exact (IntRange.add_contains hx hy) (Nat.le_refl _)

/-- **Soundness of Lowered Subtraction**:
    Commutes with offset encoding and preserves exact mathematical integer subtraction. -/
theorem lowerSubBits_encode {a b : IntRange} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) :
    lowerSubBits a b (encodeOffsetBits a a.minBits x) (encodeOffsetBits b b.minBits y) =
      encodeOffsetBits (a.sub b) (a.sub b).minBits (x - y) := by
  have hb := b.contains_implies_valid hy
  have hxy := IntRange.sub_contains hx hy
  unfold lowerSubBits
  rw [bitVec_zeroExtend_eq_ofInt, bitVec_zeroExtend_eq_ofInt]
  rw [encodeOffsetBits_toNat hx (Nat.le_refl _), encodeOffsetBits_toNat hy (Nat.le_refl _)]
  rw [encodeOffsetNat_cast hx, encodeOffsetNat_cast hy]
  rw [← BitVec.ofInt_natCast (a.sub b).minBits b.span, b.span_cast hb]
  rw [← BitVec.ofInt_add, ← bitVec_ofInt_sub]
  have hdiff : (x - a.lo) + (b.hi - b.lo) - (y - b.lo) = (x - y) - (a.sub b).lo := by
    unfold IntRange.sub; dsimp only; omega
  rw [hdiff]
  have hnn : 0 ≤ (x - y) - (a.sub b).lo := by
    unfold IntRange.contains at hxy; omega
  rw [bitVec_ofInt_eq_ofNat hnn]
  rfl

theorem lowerSubBits_exact {a b : IntRange} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) :
    decodeOffsetBits (a.sub b)
      (lowerSubBits a b (encodeOffsetBits a a.minBits x) (encodeOffsetBits b b.minBits y)) =
      x - y := by
  rw [lowerSubBits_encode hx hy]
  exact decode_encode_exact (IntRange.sub_contains hx hy) (Nat.le_refl _)

/-- **Soundness of Lowered Multiplication**:
    Commutes with offset encoding and preserves exact mathematical integer multiplication
    even across arbitrary negative/positive/high-offset ranges! -/
theorem lowerMulBits_encode {a b : IntRange} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) :
    lowerMulBits a b (encodeOffsetBits a a.minBits x) (encodeOffsetBits b b.minBits y) =
      encodeOffsetBits (a.mul b) (a.mul b).minBits (x * y) := by
  have hxy := IntRange.mul_contains hx hy
  unfold lowerMulBits
  dsimp only
  rw [bitVec_zeroExtend_eq_ofInt, bitVec_zeroExtend_eq_ofInt]
  rw [encodeOffsetBits_toNat hx (Nat.le_refl _), encodeOffsetBits_toNat hy (Nat.le_refl _)]
  rw [encodeOffsetNat_cast hx, encodeOffsetNat_cast hy]
  rw [← BitVec.ofInt_add, ← BitVec.ofInt_add]
  have hxa : a.lo + (x - a.lo) = x := by omega
  have hyb : b.lo + (y - b.lo) = y := by omega
  rw [hxa, hyb, ← BitVec.ofInt_mul, ← bitVec_ofInt_sub]
  have hnn : 0 ≤ x * y - (a.mul b).lo := by
    unfold IntRange.contains at hxy; omega
  rw [bitVec_ofInt_eq_ofNat hnn]
  rfl

theorem lowerMulBits_exact {a b : IntRange} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) :
    decodeOffsetBits (a.mul b)
      (lowerMulBits a b (encodeOffsetBits a a.minBits x) (encodeOffsetBits b b.minBits y)) =
      x * y := by
  rw [lowerMulBits_encode hx hy]
  exact decode_encode_exact (IntRange.mul_contains hx hy) (Nat.le_refl _)


/-! ============================================================================
    Part 6: Compositional Expression AST & End-to-End Lowering Soundness
    ============================================================================ -/

/-- Pure arithmetic expressions over `n` range-typed integer variables and exact literals. -/
inductive ArbExpr (n : Nat) where
  | var (i : Fin n)
  | lit (c : Int)
  | add (e1 e2 : ArbExpr n)
  | sub (e1 e2 : ArbExpr n)
  | mul (e1 e2 : ArbExpr n)
  deriving DecidableEq, Repr

/-- Exact mathematical integer semantics over unbounded `Int`. -/
def evalMath {n : Nat} (env : Fin n → Int) : ArbExpr n → Int
  | .var i => env i
  | .lit c => c
  | .add e1 e2 => evalMath env e1 + evalMath env e2
  | .sub e1 e2 => evalMath env e1 - evalMath env e2
  | .mul e1 e2 => evalMath env e1 * evalMath env e2

/-- Static interval & bitwidth propagation pass. -/
def inferRange {n : Nat} (rEnv : Fin n → IntRange) : ArbExpr n → IntRange
  | .var i => rEnv i
  | .lit c => ⟨c, c⟩
  | .add e1 e2 => (inferRange rEnv e1).add (inferRange rEnv e2)
  | .sub e1 e2 => (inferRange rEnv e1).sub (inferRange rEnv e2)
  | .mul e1 e2 => (inferRange rEnv e1).mul (inferRange rEnv e2)

/-- Lowered arbitrary-bitwidth `BitVec` evaluator executing strictly at minimal inferred widths. -/
def evalLowered {n : Nat} (rEnv : Fin n → IntRange)
    (bEnv : (i : Fin n) → BitVec (rEnv i).minBits) :
    (e : ArbExpr n) → BitVec (inferRange rEnv e).minBits
  | .var i => bEnv i
  | .lit c => encodeOffsetBits ⟨c, c⟩ (IntRange.mk c c).minBits c
  | .add e1 e2 =>
    lowerAddBits (inferRange rEnv e1) (inferRange rEnv e2)
      (evalLowered rEnv bEnv e1) (evalLowered rEnv bEnv e2)
  | .sub e1 e2 =>
    lowerSubBits (inferRange rEnv e1) (inferRange rEnv e2)
      (evalLowered rEnv bEnv e1) (evalLowered rEnv bEnv e2)
  | .mul e1 e2 =>
    lowerMulBits (inferRange rEnv e1) (inferRange rEnv e2)
      (evalLowered rEnv bEnv e1) (evalLowered rEnv bEnv e2)

/-- Static range validity preservation for arbitrary expressions. -/
theorem inferRange_valid {n : Nat} (rEnv : Fin n → IntRange)
    (hv : ∀ i, (rEnv i).valid) (e : ArbExpr n) :
    (inferRange rEnv e).valid := by
  induction e with
  | var i => exact hv i
  | lit c => exact Int.le_refl c
  | add e1 e2 ih1 ih2 => exact IntRange.add_valid ih1 ih2
  | sub e1 e2 ih1 ih2 => exact IntRange.sub_valid ih1 ih2
  | mul e1 e2 ih1 ih2 => exact IntRange.mul_valid ih1 ih2

/-- Static interval containment soundness for arbitrary expressions. -/
theorem inferRange_sound {n : Nat} (rEnv : Fin n → IntRange) (env : Fin n → Int)
    (henv : ∀ i, (rEnv i).contains (env i)) (e : ArbExpr n) :
    (inferRange rEnv e).contains (evalMath env e) := by
  induction e with
  | var i => exact henv i
  | lit c => exact ⟨Int.le_refl c, Int.le_refl c⟩
  | add e1 e2 ih1 ih2 => exact IntRange.add_contains ih1 ih2
  | sub e1 e2 ih1 ih2 => exact IntRange.sub_contains ih1 ih2
  | mul e1 e2 ih1 ih2 => exact IntRange.mul_contains ih1 ih2

/-- **Compositional Lowering Simulation Theorem**:
    Evaluating any expression `e` in minimal-width offset-encoded `BitVec`s commutes
    exactingly with `encodeOffsetBits` of the unbounded mathematical result. -/
theorem evalLowered_commutes {n : Nat} (rEnv : Fin n → IntRange) (env : Fin n → Int)
    (henv : ∀ i, (rEnv i).contains (env i)) (e : ArbExpr n) :
    evalLowered rEnv (fun i => encodeOffsetBits (rEnv i) (rEnv i).minBits (env i)) e =
      encodeOffsetBits (inferRange rEnv e) (inferRange rEnv e).minBits (evalMath env e) := by
  induction e with
  | var i => rfl
  | lit c => rfl
  | add e1 e2 ih1 ih2 =>
    simp only [evalLowered, inferRange, evalMath]
    rw [ih1, ih2]
    exact lowerAddBits_encode (inferRange_sound rEnv env henv e1) (inferRange_sound rEnv env henv e2)
  | sub e1 e2 ih1 ih2 =>
    simp only [evalLowered, inferRange, evalMath]
    rw [ih1, ih2]
    exact lowerSubBits_encode (inferRange_sound rEnv env henv e1) (inferRange_sound rEnv env henv e2)
  | mul e1 e2 ih1 ih2 =>
    simp only [evalLowered, inferRange, evalMath]
    rw [ih1, ih2]
    exact lowerMulBits_encode (inferRange_sound rEnv env henv e1) (inferRange_sound rEnv env henv e2)

/-- **End-to-End Arbitrary-Bitwidth Exact Mathematical Equality Theorem**:
    For every expression tree `e` built from `+`, `-`, `*`, variables, and literals,
    decoding the minimal-bitwidth offset-encoded evaluation equals `evalMath env e`
    with zero truncation and zero overflow. -/
theorem evalLowered_preserves_math_eq {n : Nat} (rEnv : Fin n → IntRange) (env : Fin n → Int)
    (henv : ∀ i, (rEnv i).contains (env i)) (e : ArbExpr n) :
    decodeOffsetBits (inferRange rEnv e)
      (evalLowered rEnv (fun i => encodeOffsetBits (rEnv i) (rEnv i).minBits (env i)) e) =
      evalMath env e := by
  rw [evalLowered_commutes rEnv env henv e]
  exact decode_encode_exact (inferRange_sound rEnv env henv e) (Nat.le_refl _)


/-! ============================================================================
    Part 7: Concrete Executable Witnesses (`decide` / `rfl`)
    ============================================================================ -/

theorem witness_ceilLog2_table :
    ceilLog2 1 = 0 ∧
    ceilLog2 2 = 1 ∧
    ceilLog2 3 = 2 ∧
    ceilLog2 4 = 2 ∧
    ceilLog2 5 = 3 ∧
    ceilLog2 8 = 3 ∧
    ceilLog2 9 = 4 ∧
    ceilLog2 256 = 8 ∧
    ceilLog2 257 = 9 ∧
    ceilLog2 1000 = 10 ∧
    ceilLog2 1024 = 10 ∧
    ceilLog2 1025 = 11 := by
  decide

theorem witness_offset_roundtrip_high_offset :
    let r : IntRange := ⟨1000000, 1000007⟩
    r.minBits = 3 ∧
    decodeOffsetBits r (encodeOffsetBits r r.minBits 1000000) = 1000000 ∧
    decodeOffsetBits r (encodeOffsetBits r r.minBits 1000005) = 1000005 ∧
    decodeOffsetBits r (encodeOffsetBits r r.minBits 1000007) = 1000007 := by
  decide

theorem witness_offset_roundtrip_negative_range :
    let r : IntRange := ⟨-100, -93⟩
    r.minBits = 3 ∧
    decodeOffsetBits r (encodeOffsetBits r r.minBits (-100)) = -100 ∧
    decodeOffsetBits r (encodeOffsetBits r r.minBits (-96)) = -96 ∧
    decodeOffsetBits r (encodeOffsetBits r r.minBits (-93)) = -93 := by
  decide

theorem witness_offset_roundtrip_non_pow2 :
    let r : IntRange := ⟨10, 14⟩
    r.minBits = 3 ∧
    r.card = 5 ∧
    decodeOffsetBits r (encodeOffsetBits r r.minBits 10) = 10 ∧
    decodeOffsetBits r (encodeOffsetBits r r.minBits 12) = 12 ∧
    decodeOffsetBits r (encodeOffsetBits r r.minBits 14) = 14 := by
  decide

theorem witness_singleton_zero_bits :
    let r : IntRange := ⟨42, 42⟩
    r.minBits = 0 ∧
    decodeOffsetBits r (encodeOffsetBits r r.minBits 42) = 42 := by
  decide

/-- Concrete end-to-end executable witness for `(x0 + x1) * (x0 - x2) + 7`
    with mixed-sign and high-offset input intervals. -/
private def witnessREnv : Fin 3 → IntRange
  | ⟨0, _⟩ => ⟨100, 107⟩    -- 8 values -> 3 bits
  | ⟨1, _⟩ => ⟨-5, 2⟩       -- 8 values -> 3 bits
  | ⟨2, _⟩ => ⟨90, 94⟩      -- 5 values -> 3 bits

private def witnessEnv : Fin 3 → Int
  | ⟨0, _⟩ => 105
  | ⟨1, _⟩ => -3
  | ⟨2, _⟩ => 92

private def witnessExpr : ArbExpr 3 :=
  .add (.mul (.add (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩))
             (.sub (.var ⟨0, by decide⟩) (.var ⟨2, by decide⟩)))
       (.lit 7)

theorem witness_expr_inferred_range_and_exact_eval :
    inferRange witnessREnv witnessExpr = ⟨577, 1860⟩ ∧
    (inferRange witnessREnv witnessExpr).minBits = 11 ∧
    evalMath witnessEnv witnessExpr = 1333 ∧
    decodeOffsetBits (inferRange witnessREnv witnessExpr)
      (evalLowered witnessREnv
        (fun i => encodeOffsetBits (witnessREnv i) (witnessREnv i).minBits (witnessEnv i))
        witnessExpr) = 1333 := by
  decide


/-! ============================================================================
    Part 8: Negative Counterexample Theorems (Necessity of Every Side Condition)
    ============================================================================ -/

/-- **Negative Control 1 (Under-Width Truncation Collision)**:
    `int[0..=4]` has cardinality 5 and `minBits = 3`. Lowering it into `w = 2` bits
    causes distinct values `0` and `4` to collide to the same 2-bit code `0#2`,
    breaking injectivity and round-trip decoding. -/
theorem neg_01_underwidth_truncation_collision :
    let r : IntRange := ⟨0, 4⟩
    r.contains 0 ∧ r.contains 4 ∧
    r.minBits = 3 ∧
    encodeOffsetBits r 2 0 = encodeOffsetBits r 2 4 ∧
    decodeOffsetBits r (encodeOffsetBits r 2 4) ≠ 4 := by
  decide

/-- **Negative Control 2 (Out-of-Range Value Breaks Round-Trip)**:
    Encoding an out-of-range value `x = 18` for `int[10..=17]` (`minBits = 3`)
    truncates modulo 8 and decodes to `10 ≠ 18`. -/
theorem neg_02_out_of_range_breaks_roundtrip :
    let r : IntRange := ⟨10, 17⟩
    ¬ r.contains 18 ∧
    r.minBits = 3 ∧
    decodeOffsetBits r (encodeOffsetBits r r.minBits 18) = 10 ∧
    decodeOffsetBits r (encodeOffsetBits r r.minBits 18) ≠ 18 := by
  decide

/-- **Negative Control 3 (No Width Propagation on `+` Overflows)**:
    Adding two 2-bit ranges `int[0..=3] + int[0..=3]` without propagating to 3 bits
    wraps `3 + 3 = 6` to `2` in 2-bit arithmetic. -/
theorem neg_03_naive_same_width_add_overflows :
    let a : IntRange := ⟨0, 3⟩
    let b : IntRange := ⟨0, 3⟩
    a.minBits = 2 ∧ b.minBits = 2 ∧ (a.add b).minBits = 3 ∧
    let naiveSum : BitVec 2 := encodeOffsetBits a 2 3 + encodeOffsetBits b 2 3
    decodeOffsetBits (a.add b) naiveSum ≠ 3 + 3 := by
  decide

/-- **Negative Control 4 (Missing Span Bias on `-` Underflows)**:
    Computing `ua - ub` directly without adding `b.span` for `int[0..=3] - int[0..=3]`
    (3-bit output range `int[-3..=3]`) at `x = 0, y = 3` gives `5` instead of `0`,
    decoding to `2 ≠ -3`. -/
theorem neg_04_naive_sub_without_span_bias_underflows :
    let a : IntRange := ⟨0, 3⟩
    let b : IntRange := ⟨0, 3⟩
    let ua : BitVec 3 := (encodeOffsetBits a a.minBits 0).zeroExtend 3
    let ub : BitVec 3 := (encodeOffsetBits b b.minBits 3).zeroExtend 3
    (a.sub b).minBits = 3 ∧
    decodeOffsetBits (a.sub b) (ua - ub) ≠ 0 - 3 := by
  decide

/-- **Negative Control 5 (No Width Propagation on `*` Truncates)**:
    Multiplying `int[0..=3] * int[0..=3]` without widening from 2 bits to 4 bits
    wraps `3 * 3 = 9` to `1`. -/
theorem neg_05_naive_mul_same_width_truncates :
    let a : IntRange := ⟨0, 3⟩
    let b : IntRange := ⟨0, 3⟩
    a.minBits = 2 ∧ (a.mul b).minBits = 4 ∧
    let naiveProd : BitVec 2 := encodeOffsetBits a 2 3 * encodeOffsetBits b 2 3
    decodeOffsetBits (a.mul b) naiveProd ≠ 3 * 3 := by
  decide

/-- **Negative Control 6 (Two-Corner Multiplication Approximation Is Unsound)**:
    Using only `[a.lo * b.lo ..= a.hi * b.hi]` instead of all 4 corners fails on
    signed ranges: for `a = int[-3..=-1]` and `b = int[-2..=4]`, the naive interval
    `[6..=-4]` is inverted/empty and misses the valid product `(-3) * 4 = -12`. -/
theorem neg_06_mul_two_corner_approx_unsound :
    let a : IntRange := ⟨-3, -1⟩
    let b : IntRange := ⟨-2, 4⟩
    let naiveMul : IntRange := ⟨a.lo * b.lo, a.hi * b.hi⟩
    a.contains (-3) ∧ b.contains 4 ∧
    ¬ naiveMul.valid ∧
    ¬ naiveMul.contains ((-3) * 4) ∧
    (a.mul b).contains ((-3) * 4) := by
  decide

/-- **Negative Control 7 (Invalid Inverted Range Is Empty)**:
    If `r.lo > r.hi`, no integer belongs to `r`. -/
theorem neg_07_invalid_range_empty {r : IntRange} (hinv : r.hi < r.lo) :
    ¬ ∃ x : Int, r.contains x := by
  intro ⟨x, hx⟩
  unfold IntRange.contains at hx
  omega


/-! ============================================================================
    Part 9: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.W93.ZirArbitraryBitwidthExactSound.le_pow2_ceilLog2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms le_pow2_ceilLog2

/-- info: 'ZedVerify.W93.ZirArbitraryBitwidthExactSound.pow2_pred_ceilLog2_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pow2_pred_ceilLog2_lt

/-- info: 'ZedVerify.W93.ZirArbitraryBitwidthExactSound.ceilLog2_le_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ceilLog2_le_iff

/-- info: 'ZedVerify.W93.ZirArbitraryBitwidthExactSound.encodeOffset_zero_truncation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms encodeOffset_zero_truncation

/-- info: 'ZedVerify.W93.ZirArbitraryBitwidthExactSound.decode_encode_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms decode_encode_exact

/-- info: 'ZedVerify.W93.ZirArbitraryBitwidthExactSound.encode_decode_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms encode_decode_exact

/-- info: 'ZedVerify.W93.ZirArbitraryBitwidthExactSound.offset_bijection_left_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms offset_bijection_left_inv

/-- info: 'ZedVerify.W93.ZirArbitraryBitwidthExactSound.offset_bijection_right_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms offset_bijection_right_inv

/-- info: 'ZedVerify.W93.ZirArbitraryBitwidthExactSound.encodeOffsetBits_le_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms encodeOffsetBits_le_iff

/-- info: 'ZedVerify.W93.ZirArbitraryBitwidthExactSound.IntRange.mul_contains' depends on axioms: [propext] -/
#guard_msgs in
#print axioms IntRange.mul_contains

/-- info: 'ZedVerify.W93.ZirArbitraryBitwidthExactSound.IntRange.mul_tight' depends on axioms: [propext] -/
#guard_msgs in
#print axioms IntRange.mul_tight

/-- info: 'ZedVerify.W93.ZirArbitraryBitwidthExactSound.lowerAddBits_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lowerAddBits_exact

/-- info: 'ZedVerify.W93.ZirArbitraryBitwidthExactSound.lowerSubBits_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lowerSubBits_exact

/-- info: 'ZedVerify.W93.ZirArbitraryBitwidthExactSound.lowerMulBits_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms lowerMulBits_exact

/-- info: 'ZedVerify.W93.ZirArbitraryBitwidthExactSound.evalLowered_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms evalLowered_commutes

/-- info: 'ZedVerify.W93.ZirArbitraryBitwidthExactSound.evalLowered_preserves_math_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms evalLowered_preserves_math_eq

/-- info: 'ZedVerify.W93.ZirArbitraryBitwidthExactSound.witness_expr_inferred_range_and_exact_eval' depends on axioms: [propext] -/
#guard_msgs in
#print axioms witness_expr_inferred_range_and_exact_eval

/-- info: 'ZedVerify.W93.ZirArbitraryBitwidthExactSound.neg_01_underwidth_truncation_collision' does not depend on any axioms -/
#guard_msgs in
#print axioms neg_01_underwidth_truncation_collision

/-- info: 'ZedVerify.W93.ZirArbitraryBitwidthExactSound.neg_02_out_of_range_breaks_roundtrip' does not depend on any axioms -/
#guard_msgs in
#print axioms neg_02_out_of_range_breaks_roundtrip

/-- info: 'ZedVerify.W93.ZirArbitraryBitwidthExactSound.neg_03_naive_same_width_add_overflows' does not depend on any axioms -/
#guard_msgs in
#print axioms neg_03_naive_same_width_add_overflows

/-- info: 'ZedVerify.W93.ZirArbitraryBitwidthExactSound.neg_04_naive_sub_without_span_bias_underflows' does not depend on any axioms -/
#guard_msgs in
#print axioms neg_04_naive_sub_without_span_bias_underflows

/-- info: 'ZedVerify.W93.ZirArbitraryBitwidthExactSound.neg_05_naive_mul_same_width_truncates' does not depend on any axioms -/
#guard_msgs in
#print axioms neg_05_naive_mul_same_width_truncates

/-- info: 'ZedVerify.W93.ZirArbitraryBitwidthExactSound.neg_06_mul_two_corner_approx_unsound' does not depend on any axioms -/
#guard_msgs in
#print axioms neg_06_mul_two_corner_approx_unsound

/-- info: 'ZedVerify.W93.ZirArbitraryBitwidthExactSound.neg_07_invalid_range_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms neg_07_invalid_range_empty

end ZedVerify.W93.ZirArbitraryBitwidthExactSound
