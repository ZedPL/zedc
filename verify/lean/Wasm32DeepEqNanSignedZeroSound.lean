/-!
# Wasm32 Deep Structural Equality & IEEE-754 NaN / Signed-Zero Semantics Soundness (CLAUDE_AUDIT C61)

Formally verifies Zed's Wasm32 runtime deep structural equality (`__rt_val_eq`, `s1_arr_eq`,
`s1_arr_eq_f64`, `s1_arr_eq_typed`, `s1_str_eq`) and IEEE-754 binary64 `f64.eq` semantics
(`NaN != NaN` for every quiet/signaling/signed NaN payload, `+0.0 == -0.0` and `-0.0 == +0.0`,
and exact PER (symmetric + transitive) laws across arbitrary nesting depth):

- **Section 1 — IEEE-754 Binary64 Bit-Level Model & Wasm32 `f64.eq`**:
  Exact 64-bit bit-field extraction (`f64Sign`, `f64Exp`, `f64Mant`, `f64AbsBits`),
  bit-level `wasmF64Eq` matching `f64.reinterpret_i64` + `f64.eq`, algebraic decoder
  `decodeF64 : Nat → IeeeF64`, exact equivalence `wasmF64Eq a b = ieeeF64Eq (decodeF64 a) (decodeF64 b)`,
  irreflexivity on all NaNs, signed-zero equivalence, symmetry, transitivity, and PER characterization.
- **Section 2 — Wasm32 Linear-Memory Heap & RC Metadata Invariant**:
  Canonical runtime constants matching `wasm_rt_embed_asm.zed` (`STATIC_BASE = 64`,
  `EMPTY_STR = 80`, `EMPTY_ARR = 112`, `RODATA_BASE = 512`, `META_KIND_STR = 0`,
  `META_KIND_ARR_FLAT = 16385`, `META_KIND_ARR_FLAT_RC = 16393`, `META_KIND_BOX = 5`,
  `META_KIND_PAIR = 6`), aligned heap pointer bounds check, and well-founded rank-acyclic
  `WasmHeap.Inv`.
- **Section 3 — `s1_arr_eq_f64` Operational Loop & No-Pointer-Short-Circuit Soundness**:
  Models `emit_arr_eq_f64_rt` (`wasm_rt_embed_arr.zed`), proves exact iff loop specification,
  nullable-pointer equivalence (`0` ≡ `EMPTY_ARR`), self-aliased NaN rejection (`x == x` is
  `false` whenever `x` contains any NaN), signed-zero array equivalence, and PER laws.
- **Section 4 — Deep Structural Equality (`__rt_val_eq`, `s1_arr_eq`, `s1_arr_eq_typed`) & `ValTree` Refinement**:
  Models `emit_rt_val_eq_body`, `emit_arr_eq_rt`, and `s1_arr_eq_typed` (`S1_EQ_MODE_*`),
  proves cross-`arrFlat`/`arrFlatRc` interoperability, `ValTree` PER laws
  (`valTreeEq v v = true ↔ noNaN v = true`), signed-zero normalization invariance at arbitrary
  nesting depth, and operational refinement.
- **Section 5 — Negative-Control Counterexample & Refutation Theorems**:
  Five concrete refutations proving (1) raw `i64.eq`/`memcmp` fails on `[NaN] == [NaN]`,
  (2) raw `i64.eq`/`memcmp` fails on `[+0.0] == [-0.0]`, (3) pointer-identity fast-path
  `aPtr == bPtr → true` is unsound on self-aliased NaN arrays, (4) shallow `i64.eq` without
  `__rt_val_eq` fails on distinct-pointer equal strings and nested arrays, and (5) dropping
  typed `s1_arr_eq_typed` mode dispatch on `[[f64]]` violates both `NaN != NaN` and `+0.0 == -0.0`.
- **Section 6 — Master Soundness Theorem & Zero-Trust Axiom Audit**:
  Single master theorem with `#print axioms` verified under `lean --trust=0 -DwarningAsError=true`.

Pure Lean 4 core (`Init` only); zero trust-bypassing escapes. Kernel-verified with `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.Wasm32DeepEqNanSignedZeroSound

-- ============================================================================
-- Section 1: IEEE-754 Binary64 Bit-Level Model & Wasm32 `f64.eq` Semantics
-- ============================================================================

/-- Total 64-bit unsigned domain ceiling `2^64`. -/
def U64_LIMIT : Nat := 18446744073709551616

/-- IEEE-754 binary64 sign bit mask (`2^63 = 0x8000_0000_0000_0000`). -/
def F64_SIGN_BIT : Nat := 9223372036854775808

/-- IEEE-754 binary64 significand / mantissa bit-width (`2^52`). -/
def F64_MANT_SHIFT : Nat := 4503599627370496

/-- IEEE-754 binary64 biased exponent modulus (`2^11 = 2048`). -/
def F64_EXP_MOD : Nat := 2048

/-- IEEE-754 binary64 special exponent value (`0x7FF = 2047`, Inf or NaN). -/
def F64_EXP_ALL_ONES : Nat := 2047

/-- Canonical positive zero `+0.0` (`0x0000_0000_0000_0000`). -/
def F64_POS_ZERO : Nat := 0

/-- Canonical negative zero `-0.0` (`0x8000_0000_0000_0000`). -/
def F64_NEG_ZERO : Nat := 9223372036854775808

/-- Canonical quiet NaN (`0x7FF8_0000_0000_0000`). -/
def F64_QNAN : Nat := 9221120237041090560

/-- Negative quiet NaN (`0xFFF8_0000_0000_0000`). -/
def F64_NEG_QNAN : Nat := 18444492273895866368

/-- Signaling NaN (`0x7FF0_0000_0000_0001`). -/
def F64_SNAN : Nat := 9218868437227405313

/-- Positive infinity `+∞` (`0x7FF0_0000_0000_0000`). -/
def F64_POS_INF : Nat := 9218868437227405312

/-- Negative infinity `-∞` (`0xFFF0_0000_0000_0000`). -/
def F64_NEG_INF : Nat := 18442240474082181120

/-- Canonical `1.0` (`0x3FF0_0000_0000_0000`). -/
def F64_ONE : Nat := 4607182418800017408

/-- Canonical `-1.0` (`0xBFF0_0000_0000_0000`). -/
def F64_NEG_ONE : Nat := 13830554455654793216

/-- Sign bit of a 64-bit IEEE-754 word (`0` for `+`, `1` for `-`). -/
def f64Sign (w : Nat) : Nat := (w / F64_SIGN_BIT) % 2

/-- Absolute magnitude bits (lower 63 bits: `w mod 2^63`). -/
def f64AbsBits (w : Nat) : Nat := w % F64_SIGN_BIT

/-- 11-bit biased exponent field `(w / 2^52) mod 2048`. -/
def f64Exp (w : Nat) : Nat := (w / F64_MANT_SHIFT) % F64_EXP_MOD

/-- 52-bit significand / mantissa field `w mod 2^52`. -/
def f64Mant (w : Nat) : Nat := w % F64_MANT_SHIFT

/-- Predicate: 64-bit word `w` is an IEEE-754 binary64 NaN (exponent all 1s, mantissa non-zero). -/
def isNaN (w : Nat) : Bool :=
  (f64Exp w == F64_EXP_ALL_ONES) && (f64Mant w != 0)

/-- Predicate: 64-bit word `w` is an IEEE-754 binary64 signed zero (`+0.0` or `-0.0`). -/
def isZero (w : Nat) : Bool :=
  f64AbsBits w == 0

/-- Predicate: 64-bit word `w` is an IEEE-754 binary64 infinity (`+∞` or `-∞`). -/
def isInf (w : Nat) : Bool :=
  (f64Exp w == F64_EXP_ALL_ONES) && (f64Mant w == 0)

/-- Predicate: 64-bit word `w` is a finite IEEE-754 binary64 number (subnormal, zero, or normal). -/
def isFinite (w : Nat) : Bool :=
  f64Exp w < F64_EXP_ALL_ONES

/--
  Exact Wasm32 `f64.eq(f64.reinterpret_i64(a), f64.reinterpret_i64(b))` semantics
  on 64-bit bit patterns `a, b < 2^64`:
  - Any NaN compares `false` against everything (including itself).
  - `+0.0` and `-0.0` compare `true` against each other.
  - All other non-NaN non-zero binary64 bit patterns are equal iff bitwise identical.
-/
def wasmF64Eq (a b : Nat) : Bool :=
  if isNaN a || isNaN b then false
  else if isZero a && isZero b then true
  else a == b

/-- Sign tag for algebraic IEEE-754 binary64 values. -/
inductive F64Sign where
  | pos
  | neg
  deriving DecidableEq

/-- Constructive algebraic IEEE-754 binary64 value domain. -/
inductive IeeeF64 where
  | zero (s : F64Sign)
  | finite (s : F64Sign) (absBits : Nat)
  | inf (s : F64Sign)
  | nan (s : F64Sign) (payload : Nat)
  deriving DecidableEq

/-- Decodes a 64-bit word's sign bit into `F64Sign`. -/
def decodeSign (w : Nat) : F64Sign :=
  if f64Sign w == 0 then .pos else .neg

/-- Decodes a 64-bit word into its algebraic `IeeeF64` classification. -/
def decodeF64 (w : Nat) : IeeeF64 :=
  let s := decodeSign w
  if isNaN w then .nan s (f64Mant w)
  else if isInf w then .inf s
  else if isZero w then .zero s
  else .finite s (f64AbsBits w)

/-- Algebraic IEEE-754 binary64 equality. -/
def ieeeF64Eq : IeeeF64 → IeeeF64 → Bool
  | .nan _ _, _ => false
  | _, .nan _ _ => false
  | .zero _, .zero _ => true
  | .inf s1, .inf s2 => s1 == s2
  | .finite s1 m1, .finite s2 m2 => (s1 == s2) && (m1 == m2)
  | _, _ => false

/-- Helper: `ieeeF64Eq x (.nan s p) = false` for all `x`. -/
theorem ieeeF64Eq_nan_right (x : IeeeF64) (s : F64Sign) (p : Nat) :
    ieeeF64Eq x (.nan s p) = false := by
  cases x <;> rfl

/-- Helper: `Nat` boolean equality is symmetric. -/
theorem nat_beq_comm (a b : Nat) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := Ne.symm h
    rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']

/-- Helper: `List Nat` boolean equality is symmetric. -/
theorem list_nat_beq_comm (xs ys : List Nat) : (xs == ys) = (ys == xs) := by
  by_cases h : xs = ys
  · subst h; simp
  · have h' : ys ≠ xs := Ne.symm h
    rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']

/-- Helper: `decodeSign a = decodeSign b ↔ f64Sign a = f64Sign b`. -/
theorem decodeSign_eq_iff (a b : Nat) :
    decodeSign a = decodeSign b ↔ f64Sign a = f64Sign b := by
  unfold decodeSign f64Sign
  have ha : (a / F64_SIGN_BIT) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb : (b / F64_SIGN_BIT) % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h1 : (a / F64_SIGN_BIT) % 2 = 0 <;> by_cases h2 : (b / F64_SIGN_BIT) % 2 = 0
  · simp [h1, h2]
  · simp [h1, h2]; omega
  · simp [h1, h2]
  · simp [h1, h2]; omega

/-- Bit-level decomposition lemma: any `w < 2^64` is uniquely determined by `(f64Sign w, f64AbsBits w)`. -/
theorem u64_eq_of_sign_abs {a b : Nat} (ha : a < U64_LIMIT) (hb : b < U64_LIMIT)
    (hs : f64Sign a = f64Sign b) (hm : f64AbsBits a = f64AbsBits b) : a = b := by
  unfold f64Sign f64AbsBits F64_SIGN_BIT U64_LIMIT at *
  omega

/-- Helper: `isNaN` and `isZero` are mutually exclusive. -/
theorem isNaN_and_isZero_false (w : Nat) : ¬(isNaN w = true ∧ isZero w = true) := by
  unfold isNaN isZero f64Exp f64Mant f64AbsBits F64_EXP_ALL_ONES F64_MANT_SHIFT F64_EXP_MOD F64_SIGN_BIT
  intro ⟨h1, h2⟩
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1 h2
  omega

/-- Helper: `isInf` and `isZero` are mutually exclusive. -/
theorem isInf_and_isZero_false (w : Nat) : ¬(isInf w = true ∧ isZero w = true) := by
  unfold isInf isZero f64Exp f64Mant f64AbsBits F64_EXP_ALL_ONES F64_MANT_SHIFT F64_EXP_MOD F64_SIGN_BIT
  intro ⟨h1, h2⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
  omega

/-- Helper: `isNaN` and `isInf` are mutually exclusive. -/
theorem isNaN_and_isInf_false (w : Nat) : ¬(isNaN w = true ∧ isInf w = true) := by
  unfold isNaN isInf
  intro ⟨h1, h2⟩
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1 h2
  exact h1.2 h2.2

/-- Helper: for two infinities `a, b < 2^64`, `a = b ↔ f64Sign a = f64Sign b`. -/
theorem inf_eq_iff_sign_eq {a b : Nat} (ha : a < U64_LIMIT) (hb : b < U64_LIMIT)
    (hia : isInf a = true) (hib : isInf b = true) :
    a = b ↔ f64Sign a = f64Sign b := by
  constructor
  · intro h; subst h; rfl
  · intro hs
    unfold isInf f64Exp f64Mant f64Sign F64_EXP_ALL_ONES F64_MANT_SHIFT F64_EXP_MOD F64_SIGN_BIT U64_LIMIT at *
    simp only [Bool.and_eq_true, beq_iff_eq] at hia hib
    omega

/-- Theorem 1: Exact correspondence between Wasm32 bit-level `wasmF64Eq` and algebraic `ieeeF64Eq ∘ decodeF64`. -/
theorem wasmF64Eq_eq_ieeeF64Eq_decode {a b : Nat} (ha : a < U64_LIMIT) (hb : b < U64_LIMIT) :
    wasmF64Eq a b = ieeeF64Eq (decodeF64 a) (decodeF64 b) := by
  unfold wasmF64Eq
  by_cases hna : isNaN a = true
  · simp [hna, decodeF64, ieeeF64Eq]
  · by_cases hnb : isNaN b = true
    · simp only [hna, hnb, Bool.or_true, ite_true]
      have hdb : decodeF64 b = .nan (decodeSign b) (f64Mant b) := by
        unfold decodeF64; simp [hnb]
      rw [hdb, ieeeF64Eq_nan_right]
    · simp only [hna, hnb, Bool.false_or, Bool.false_eq_true, ite_false]
      unfold decodeF64
      simp only [hna, hnb]
      by_cases hia : isInf a = true
      · have hza : isZero a = false := by
          cases hz : isZero a
          · rfl
          · exfalso; exact isInf_and_isZero_false a ⟨hia, hz⟩
        by_cases hib : isInf b = true
        · simp only [hia, hib, hza, Bool.false_and, Bool.false_eq_true, ite_false, ite_true, ieeeF64Eq]
          have hiff := inf_eq_iff_sign_eq ha hb hia hib
          by_cases hab : a = b
          · subst hab; simp
          · have hsne : decodeSign a ≠ decodeSign b :=
              fun hs => hab (hiff.mpr ((decodeSign_eq_iff a b).mp hs))
            rw [beq_eq_false_iff_ne.mpr hab, beq_eq_false_iff_ne.mpr hsne]
        · by_cases hzb : isZero b = true
          · simp only [hia, hib, hza, hzb, Bool.false_and, Bool.false_eq_true, ite_false, ite_true, ieeeF64Eq]
            have hne : a ≠ b := fun h => by subst h; exact isInf_and_isZero_false a ⟨hia, hzb⟩
            rw [beq_eq_false_iff_ne.mpr hne]
          · simp only [hia, hib, hza, hzb, Bool.false_and, Bool.false_eq_true, ite_false, ite_true, ieeeF64Eq]
            have hne : a ≠ b := fun h => by subst h; exact hib hia
            rw [beq_eq_false_iff_ne.mpr hne]
      · by_cases hib : isInf b = true
        · have hzb : isZero b = false := by
            cases hz : isZero b
            · rfl
            · exfalso; exact isInf_and_isZero_false b ⟨hib, hz⟩
          by_cases hza : isZero a = true
          · simp only [hia, hib, hza, hzb, Bool.and_false, Bool.false_eq_true, ite_false, ite_true, ieeeF64Eq]
            have hne : a ≠ b := fun h => by subst h; exact isInf_and_isZero_false a ⟨hib, hza⟩
            rw [beq_eq_false_iff_ne.mpr hne]
          · simp only [hia, hib, hza, hzb, Bool.and_false, Bool.false_eq_true, ite_false, ite_true, ieeeF64Eq]
            have hne : a ≠ b := fun h => by subst h; exact hia hib
            rw [beq_eq_false_iff_ne.mpr hne]
        · by_cases hza : isZero a = true
          · by_cases hzb : isZero b = true
            · simp [hia, hib, hza, hzb, ieeeF64Eq]
            · simp only [hia, hib, hza, hzb, Bool.true_and, ite_true, ieeeF64Eq]
              have hne : a ≠ b := fun h => by subst h; exact hzb hza
              simp [hne]
          · by_cases hzb : isZero b = true
            · simp only [hia, hib, hza, hzb, Bool.false_and, Bool.false_eq_true, ite_false, ite_true, ieeeF64Eq]
              have hne : a ≠ b := fun h => by subst h; exact hza hzb
              rw [beq_eq_false_iff_ne.mpr hne]
            · simp only [hia, hib, hza, hzb, Bool.false_and, Bool.false_eq_true, ite_false, ieeeF64Eq]
              by_cases hab : a = b
              · subst hab; simp
              · by_cases hm : f64AbsBits a = f64AbsBits b
                · have hsne : decodeSign a ≠ decodeSign b :=
                    fun hs => hab (u64_eq_of_sign_abs ha hb ((decodeSign_eq_iff a b).mp hs) hm)
                  rw [beq_eq_false_iff_ne.mpr hab, beq_eq_false_iff_ne.mpr hsne]
                  rfl
                · rw [beq_eq_false_iff_ne.mpr hab, beq_eq_false_iff_ne.mpr hm]
                  simp

/-- Theorem 2: `wasmF64Eq` returns `false` whenever the left operand is any NaN. -/
theorem wasmF64Eq_nan_left {a : Nat} (h : isNaN a = true) (b : Nat) :
    wasmF64Eq a b = false := by
  unfold wasmF64Eq
  simp [h]

/-- Theorem 3: `wasmF64Eq` returns `false` whenever the right operand is any NaN. -/
theorem wasmF64Eq_nan_right (a : Nat) {b : Nat} (h : isNaN b = true) :
    wasmF64Eq a b = false := by
  unfold wasmF64Eq
  simp [h]

/-- Theorem 4: IEEE-754 `NaN != NaN` irreflexivity for every NaN bit pattern. -/
theorem wasmF64Eq_nan_irrefl {a : Nat} (h : isNaN a = true) :
    wasmF64Eq a a = false :=
  wasmF64Eq_nan_left h a

/-- Theorem 5: Canonical quiet, negative-quiet, and signaling NaNs are all classified as NaN. -/
theorem canonical_nans_are_nan :
    isNaN F64_QNAN = true ∧ isNaN F64_NEG_QNAN = true ∧ isNaN F64_SNAN = true := by
  decide

/-- Theorem 6: IEEE-754 signed-zero equivalence (`+0.0 == -0.0` and `-0.0 == +0.0`), despite distinct bits. -/
theorem wasmF64Eq_signed_zero :
    wasmF64Eq F64_POS_ZERO F64_NEG_ZERO = true ∧
    wasmF64Eq F64_NEG_ZERO F64_POS_ZERO = true ∧
    F64_POS_ZERO ≠ F64_NEG_ZERO := by
  decide

/-- Theorem 7: `wasmF64Eq` is reflexive if and only if the operand is not NaN. -/
theorem wasmF64Eq_refl_iff (a : Nat) :
    wasmF64Eq a a = true ↔ isNaN a = false := by
  unfold wasmF64Eq
  cases h : isNaN a <;> simp

/-- Theorem 8: `wasmF64Eq` is symmetric for all 64-bit words. -/
theorem wasmF64Eq_symm (a b : Nat) :
    wasmF64Eq a b = wasmF64Eq b a := by
  unfold wasmF64Eq
  cases hna : isNaN a <;> cases hnb : isNaN b <;>
    cases hza : isZero a <;> cases hzb : isZero b <;>
    simp [nat_beq_comm]

/-- Theorem 9: `wasmF64Eq` is transitive for all 64-bit words (making it a Partial Equivalence Relation). -/
theorem wasmF64Eq_trans {a b c : Nat}
    (hab : wasmF64Eq a b = true) (hbc : wasmF64Eq b c = true) :
    wasmF64Eq a c = true := by
  unfold wasmF64Eq at *
  cases hna : isNaN a
  · cases hnb : isNaN b
    · cases hnc : isNaN c
      · simp only [hna, hnb, hnc, Bool.false_or, Bool.false_eq_true, ite_false] at hab hbc ⊢
        cases hza : isZero a <;> cases hzb : isZero b <;> cases hzc : isZero c
        all_goals simp only [hza, hzb, hzc, Bool.and_true, Bool.and_false,
          Bool.false_eq_true, ite_true, ite_false, beq_iff_eq] at hab hbc ⊢
        all_goals try subst hab
        all_goals try subst hbc
        all_goals try rfl
        all_goals try (rw [hza] at hzb; exact Bool.noConfusion hzb)
        all_goals try (rw [hzb] at hzc; exact Bool.noConfusion hzc)
      · simp [hnc] at hbc
    · simp [hnb] at hab
  · simp [hna] at hab

/-- Theorem 10: Infinities satisfy `+∞ == +∞`, `-∞ == -∞`, and `+∞ != -∞`. -/
theorem wasmF64Eq_infinities :
    wasmF64Eq F64_POS_INF F64_POS_INF = true ∧
    wasmF64Eq F64_NEG_INF F64_NEG_INF = true ∧
    wasmF64Eq F64_POS_INF F64_NEG_INF = false := by
  decide

/-- Canonical signed-zero normalization (`-0.0 ↦ +0.0`, all other bit patterns unchanged). -/
def normSignedZero (w : Nat) : Nat :=
  if isZero w then F64_POS_ZERO else w

/-- Theorem 11: Signed-zero normalization preserves `wasmF64Eq` for all operands. -/
theorem wasmF64Eq_normSignedZero_left (a b : Nat) :
    wasmF64Eq (normSignedZero a) b = wasmF64Eq a b := by
  unfold normSignedZero
  cases hza : isZero a
  · simp
  · have hna : isNaN a = false := by
      cases hn : isNaN a
      · rfl
      · exfalso; exact isNaN_and_isZero_false a ⟨hn, hza⟩
    have hn0 : isNaN F64_POS_ZERO = false := by decide
    have hz0 : isZero F64_POS_ZERO = true := by decide
    unfold wasmF64Eq
    simp only [ite_true, hna, hn0, hza, hz0, Bool.false_or, Bool.true_and]
    cases hnb : isNaN b
    · simp only [Bool.false_eq_true, ite_false]
      cases hzb : isZero b
      · simp only [Bool.false_eq_true, ite_false]
        have hne1 : F64_POS_ZERO ≠ b := fun h => by subst h; rw [hz0] at hzb; exact Bool.noConfusion hzb
        have hne2 : a ≠ b := fun h => by subst h; rw [hza] at hzb; exact Bool.noConfusion hzb
        rw [beq_eq_false_iff_ne.mpr hne1, beq_eq_false_iff_ne.mpr hne2]
      · simp
    · simp

/-- Theorem 12: Signed-zero normalization preserves `wasmF64Eq` on the right operand as well. -/
theorem wasmF64Eq_normSignedZero_right (a b : Nat) :
    wasmF64Eq a (normSignedZero b) = wasmF64Eq a b := by
  rw [wasmF64Eq_symm, wasmF64Eq_normSignedZero_left, wasmF64Eq_symm]

-- ============================================================================
-- Section 2: Wasm32 Linear-Memory Heap & RC Metadata Header Model
-- ============================================================================

/-- Wasm32 runtime static memory base (`RT_MEM[#staticBase] = 64`). -/
def STATIC_BASE : Nat := 64

/-- Wasm32 canonical empty string sentinel (`RT_MEM[#emptyStr] = 80`). -/
def EMPTY_STR : Nat := 80

/-- Wasm32 canonical empty array sentinel (`RT_MEM[#emptyArr] = 112`). -/
def EMPTY_ARR : Nat := 112

/-- Wasm32 rodata segment base (`RT_MEM[#rodataBase] = 512`). -/
def RODATA_BASE : Nat := 512

/-- Canonical `S1RcHdr.meta` tags matching `wasm_rt_embed_asm.zed` (`RT_META`). -/
def META_KIND_STR : Nat := 0
def META_KIND_ARR_FLAT : Nat := 16385
def META_KIND_ARR_FLAT_RC : Nat := 16393
def META_KIND_BOX : Nat := 5
def META_KIND_PAIR : Nat := 6

/-- Aligned heap/static pointer check matching `emit_rt_val_eq_body` (`wasm_rt_embed_arr.zed`). -/
def isAlignedHeapPtr (heapPtr p : Nat) : Bool :=
  (STATIC_BASE ≤ p) && (p < heapPtr) && (p % 8 == 0)

/-- Heap-allocated Wasm32 runtime object variants. -/
inductive WasmObj where
  | str (bytes : List Nat)
  | arrFlat (elems : List Nat)
  | arrFlatRc (elems : List Nat)
  | boxObj (fields : List Nat)
  | pairObj (fst snd : Nat)
  deriving DecidableEq

/-- Extracts the `S1RcHdr.meta` kind tag stored at `[ptr - 8]`. -/
def WasmObj.metaTag : WasmObj → Nat
  | .str _ => META_KIND_STR
  | .arrFlat _ => META_KIND_ARR_FLAT
  | .arrFlatRc _ => META_KIND_ARR_FLAT_RC
  | .boxObj _ => META_KIND_BOX
  | .pairObj _ _ => META_KIND_PAIR

/-- Returns `true` iff `metaTag` denotes a flat array (`kindArrFlat` or `kindArrFlatRc`). -/
def isArrMeta (m : Nat) : Bool :=
  (m == META_KIND_ARR_FLAT) || (m == META_KIND_ARR_FLAT_RC)

/-- Extracts element list for array objects. -/
def WasmObj.arrElems? : WasmObj → Option (List Nat)
  | .arrFlat xs => some xs
  | .arrFlatRc xs => some xs
  | _ => none

/-- Child word list referenced by a heap object (for DAG acyclicity). -/
def WasmObj.childWords : WasmObj → List Nat
  | .str _ => []
  | .arrFlat xs => xs
  | .arrFlatRc xs => xs
  | .boxObj fs => fs
  | .pairObj a b => [a, b]

/-- Wasm32 linear-memory runtime heap state with rank function witnessing acyclicity. -/
structure WasmHeap where
  heapPtr : Nat
  objs : Nat → Option WasmObj
  rank : Nat → Nat

/-- Well-formed acyclic Wasm32 heap invariant. -/
def WasmHeap.Inv (h : WasmHeap) : Prop :=
  RODATA_BASE ≤ h.heapPtr ∧
  h.objs EMPTY_STR = some (.str []) ∧
  h.objs EMPTY_ARR = some (.arrFlat []) ∧
  (∀ p obj, h.objs p = some obj → isAlignedHeapPtr h.heapPtr p = true) ∧
  (∀ p obj c, h.objs p = some obj → c ∈ obj.childWords →
    isAlignedHeapPtr h.heapPtr c = true → h.rank c < h.rank p)

/-- Nullable array element lookup matching `wa_arr_len_i64`: `0` decodes to empty `[]`. -/
def resolveArrElems (h : WasmHeap) (p : Nat) : List Nat :=
  if p == 0 then []
  else match h.objs p with
    | some (.arrFlat xs) => xs
    | some (.arrFlatRc xs) => xs
    | _ => []

/-- Theorem 13: Canonical `EMPTY_ARR` and null `0` both resolve to the empty element list `[]`. -/
theorem resolveArrElems_empty_eq_null {h : WasmHeap} (hinv : h.Inv) :
    resolveArrElems h EMPTY_ARR = [] ∧ resolveArrElems h 0 = [] := by
  rcases hinv with ⟨_, _, hempty, _, _⟩
  unfold resolveArrElems EMPTY_ARR at *
  simp [hempty]

-- ============================================================================
-- Section 3: `s1_arr_eq_f64` Operational Loop & No-Pointer-Short-Circuit Soundness
-- ============================================================================

/-- Generic element-wise list comparison with a binary element predicate. -/
def listAll2 (eq : Nat → Nat → Bool) : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xr, y :: yr => if eq x y then listAll2 eq xr yr else false
  | _, _ => false

/--
  Element-wise `f64.eq` comparison loop matching `emit_arr_eq_f64_rt`
  (`wasm_rt_embed_arr.zed` lines 399–405).
-/
def arrEqF64Loop (xs ys : List Nat) : Bool :=
  listAll2 wasmF64Eq xs ys

/--
  Operational model of Wasm32 `s1_arr_eq_f64(a_ptr, b_ptr) -> i64`
  (`emit_arr_eq_f64_rt`, `wasm_rt_embed_arr.zed` lines 391–407).
  Crucially omits the `a_ptr == b_ptr → 1` short-circuit so self-aliased NaN arrays
  still evaluate `f64.eq(NaN, NaN) = false`.
-/
def s1ArrEqF64 (h : WasmHeap) (aPtr bPtr : Nat) : Bool :=
  let xs := resolveArrElems h aPtr
  let ys := resolveArrElems h bPtr
  if xs.length != ys.length then false
  else if xs.length == 0 then true
  else arrEqF64Loop xs ys

/-- Helper: symmetry of `listAll2` whenever the element predicate is symmetric. -/
theorem listAll2_symm {eq : Nat → Nat → Bool} (hsym : ∀ a b, eq a b = eq b a)
    (xs ys : List Nat) : listAll2 eq xs ys = listAll2 eq ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xr ih =>
    cases ys with
    | nil => rfl
    | cons y yr =>
      simp only [listAll2, hsym x y]
      cases eq y x <;> simp [ih yr]

/-- Theorem 14: Exact iff specification of `arrEqF64Loop`. -/
theorem arrEqF64Loop_iff (xs ys : List Nat) :
    arrEqF64Loop xs ys = true ↔
      xs.length = ys.length ∧
      ∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length),
        wasmF64Eq xs[i] ys[i] = true := by
  unfold arrEqF64Loop
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [listAll2]
    | cons y yr => simp [listAll2]
  | cons x xr ih =>
    cases ys with
    | nil => simp [listAll2]
    | cons y yr =>
      unfold listAll2
      constructor
      · intro h
        cases hxy : wasmF64Eq x y
        · rw [hxy] at h; exact Bool.noConfusion h
        · rw [hxy] at h; simp only [ite_true] at h
          have ⟨hlen, hall⟩ := (ih yr).mp h
          refine ⟨by simp [hlen], ?_⟩
          intro i h1 h2
          cases i with
          | zero => exact hxy
          | succ k =>
            exact hall k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
      · intro ⟨hlen, hall⟩
        have h0 : wasmF64Eq x y = true := hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        simp only [h0, ite_true]
        apply (ih yr).mpr
        refine ⟨Nat.succ.inj hlen, ?_⟩
        intro k hk1 hk2
        exact hall (k + 1) (Nat.succ_lt_succ hk1) (Nat.succ_lt_succ hk2)

/-- Theorem 15: Exact iff soundness of `s1ArrEqF64`. -/
theorem s1ArrEqF64_iff (h : WasmHeap) (aPtr bPtr : Nat) :
    s1ArrEqF64 h aPtr bPtr = true ↔
      let xs := resolveArrElems h aPtr
      let ys := resolveArrElems h bPtr
      xs.length = ys.length ∧
      ∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length),
        wasmF64Eq xs[i] ys[i] = true := by
  unfold s1ArrEqF64
  dsimp only
  generalize resolveArrElems h aPtr = xs
  generalize resolveArrElems h bPtr = ys
  by_cases hlen : xs.length = ys.length
  · have hne : (xs.length != ys.length) = false := by simp [hlen]
    rw [hne]
    simp only [Bool.false_eq_true, ite_false]
    by_cases hzero : xs.length = 0
    · simp only [hzero, beq_self_eq_true, ite_true, true_iff]
      refine ⟨by omega, ?_⟩
      intro i h1 _; omega
    · simp only [beq_iff_eq, hzero, ite_false]
      exact arrEqF64Loop_iff xs ys
  · have hne : (xs.length != ys.length) = true := by simp [hlen]
    rw [hne]
    simp [hlen]

/-- Theorem 16: `s1ArrEqF64` returns `false` even on a self-aliased pointer `p == p` if any element is NaN. -/
theorem s1ArrEqF64_self_aliased_nan_false (h : WasmHeap) (p : Nat)
    (i : Nat) (hi : i < (resolveArrElems h p).length)
    (hnan : isNaN (resolveArrElems h p)[i] = true) :
    s1ArrEqF64 h p p = false := by
  cases heq : s1ArrEqF64 h p p
  · rfl
  · exfalso
    have ⟨_, hall⟩ := (s1ArrEqF64_iff h p p).mp heq
    have h1 := hall i hi hi
    rw [wasmF64Eq_nan_irrefl hnan] at h1
    exact Bool.noConfusion h1

/-- Theorem 17: `s1ArrEqF64` is reflexive iff no element in the array is NaN. -/
theorem s1ArrEqF64_refl_iff (h : WasmHeap) (p : Nat) :
    s1ArrEqF64 h p p = true ↔
      ∀ (i : Nat) (hi : i < (resolveArrElems h p).length),
        isNaN (resolveArrElems h p)[i] = false := by
  rw [s1ArrEqF64_iff]
  constructor
  · intro ⟨_, hall⟩ i hi
    exact (wasmF64Eq_refl_iff _).mp (hall i hi hi)
  · intro hno
    refine ⟨rfl, ?_⟩
    intro i hi _
    exact (wasmF64Eq_refl_iff _).mpr (hno i hi)

/-- Theorem 18: `s1ArrEqF64` is symmetric. -/
theorem s1ArrEqF64_symm (h : WasmHeap) (aPtr bPtr : Nat) :
    s1ArrEqF64 h aPtr bPtr = s1ArrEqF64 h bPtr aPtr := by
  cases h1 : s1ArrEqF64 h aPtr bPtr
  · cases h2 : s1ArrEqF64 h bPtr aPtr
    · rfl
    · exfalso
      have ⟨hlen, hall⟩ := (s1ArrEqF64_iff h bPtr aPtr).mp h2
      have h1' : s1ArrEqF64 h aPtr bPtr = true := (s1ArrEqF64_iff h aPtr bPtr).mpr
        ⟨hlen.symm, fun i hi1 hi2 => by rw [wasmF64Eq_symm]; exact hall i hi2 hi1⟩
      rw [h1] at h1'; exact Bool.noConfusion h1'
  · symm
    have ⟨hlen, hall⟩ := (s1ArrEqF64_iff h aPtr bPtr).mp h1
    exact (s1ArrEqF64_iff h bPtr aPtr).mpr
      ⟨hlen.symm, fun i hi1 hi2 => by rw [wasmF64Eq_symm]; exact hall i hi2 hi1⟩

/-- Theorem 19: `s1ArrEqF64` is transitive (Partial Equivalence Relation). -/
theorem s1ArrEqF64_trans (h : WasmHeap) {a b c : Nat}
    (hab : s1ArrEqF64 h a b = true) (hbc : s1ArrEqF64 h b c = true) :
    s1ArrEqF64 h a c = true := by
  have ⟨hl1, ha1⟩ := (s1ArrEqF64_iff h a b).mp hab
  have ⟨hl2, ha2⟩ := (s1ArrEqF64_iff h b c).mp hbc
  apply (s1ArrEqF64_iff h a c).mpr
  refine ⟨hl1.trans hl2, ?_⟩
  intro i hi1 hi3
  have hi2 : i < (resolveArrElems h b).length := by omega
  exact wasmF64Eq_trans (ha1 i hi1 hi2) (ha2 i hi2 hi3)

/-- Theorem 20: Signed-zero arrays (`[+0.0]` vs `[-0.0]`) compare `true` under `s1ArrEqF64`. -/
theorem s1ArrEqF64_signed_zero_arrays (h : WasmHeap) (pa pb : Nat)
    (hpa : resolveArrElems h pa = [F64_POS_ZERO, F64_NEG_ZERO])
    (hpb : resolveArrElems h pb = [F64_NEG_ZERO, F64_POS_ZERO]) :
    s1ArrEqF64 h pa pb = true := by
  unfold s1ArrEqF64
  rw [hpa, hpb]
  decide

/-- Theorem 21: Null `0` and canonical `EMPTY_ARR` compare `true` under `s1ArrEqF64`. -/
theorem s1ArrEqF64_null_empty_equiv {h : WasmHeap} (hinv : h.Inv) :
    s1ArrEqF64 h 0 EMPTY_ARR = true ∧ s1ArrEqF64 h EMPTY_ARR 0 = true := by
  have ⟨he, hn⟩ := resolveArrElems_empty_eq_null hinv
  unfold s1ArrEqF64
  rw [he, hn]
  simp

-- ============================================================================
-- Section 4: Deep Structural Equality (`__rt_val_eq`, `s1_arr_eq`, `s1_arr_eq_typed`)
--            & Semantic `ValTree` Refinement
-- ============================================================================

/-- Byte-wise string equality matching `s1_str_eq`. -/
def s1StrEqBytes (xs ys : List Nat) : Bool :=
  xs == ys

/--
  Recursive structural value equality `__rt_val_eq(a, b)` matching
  `emit_rt_val_eq_body` (`wasm_rt_embed_arr.zed` lines 326–388) and
  `emit_arr_eq_rt` (lines 410–429), structurally recursive on `fuel`.
-/
def wasmValEq (h : WasmHeap) : Nat → Nat → Nat → Bool
  | 0, a, b => a == b
  | fuel + 1, a, b =>
    if a == b then true
    else if !(isAlignedHeapPtr h.heapPtr a && isAlignedHeapPtr h.heapPtr b) then false
    else
      match h.objs a, h.objs b with
      | some oa, some ob =>
        let ma := oa.metaTag
        let mb := ob.metaTag
        if ma == META_KIND_STR && mb == META_KIND_STR then
          match oa, ob with
          | .str ba, .str bb => s1StrEqBytes ba bb
          | _, _ => false
        else if isArrMeta ma && isArrMeta mb then
          match oa.arrElems?, ob.arrElems? with
          | some ea, some eb => listAll2 (wasmValEq h fuel) ea eb
          | _, _ => false
        else false
      | _, _ => false

/-- Operational model of `s1_arr_eq(aPtr, bPtr)` delegating element equality to `__rt_val_eq`. -/
def s1ArrEq (h : WasmHeap) (fuel aPtr bPtr : Nat) : Bool :=
  if aPtr == bPtr then true
  else
    let xs := resolveArrElems h aPtr
    let ys := resolveArrElems h bPtr
    if xs.length != ys.length then false
    else if xs.length == 0 then true
    else listAll2 (wasmValEq h fuel) xs ys

/-- Theorem 22: `wasmValEq` is reflexive for all `fuel` and words `a`. -/
theorem wasmValEq_refl (h : WasmHeap) (fuel a : Nat) :
    wasmValEq h fuel a a = true := by
  cases fuel <;> simp [wasmValEq]

/-- Theorem 23: `wasmValEq` is symmetric for all `fuel` and words `a, b`. -/
theorem wasmValEq_symm (h : WasmHeap) (fuel : Nat) :
    ∀ a b, wasmValEq h fuel a b = wasmValEq h fuel b a := by
  induction fuel with
  | zero =>
    intro a b
    exact nat_beq_comm a b
  | succ f ih =>
    intro a b
    unfold wasmValEq
    by_cases hab : a = b
    · subst hab; simp
    · have hba : b ≠ a := Ne.symm hab
      simp only [beq_iff_eq, hab, hba, ite_false]
      cases ha : isAlignedHeapPtr h.heapPtr a <;> cases hb : isAlignedHeapPtr h.heapPtr b
      all_goals simp only [Bool.true_and, Bool.false_and, Bool.and_false,
        Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
      cases hoa : h.objs a <;> cases hob : h.objs b
      all_goals try rfl
      rename_i oa ob
      cases oa <;> cases ob
      all_goals simp [WasmObj.metaTag, META_KIND_STR, isArrMeta, META_KIND_ARR_FLAT,
        META_KIND_ARR_FLAT_RC, META_KIND_BOX, META_KIND_PAIR, WasmObj.arrElems?,
        s1StrEqBytes, list_nat_beq_comm, listAll2_symm ih]

/-- Theorem 24: `wasmValEq` is fail-closed (`false`) whenever `a ≠ b` and either pointer is unaligned/out-of-bounds. -/
theorem wasmValEq_non_heap_false (h : WasmHeap) (fuel a b : Nat)
    (hne : a ≠ b)
    (hbad : isAlignedHeapPtr h.heapPtr a = false ∨ isAlignedHeapPtr h.heapPtr b = false) :
    wasmValEq h (fuel + 1) a b = false := by
  unfold wasmValEq
  rcases hbad with ha | hb
  · simp [hne, ha]
  · simp [hne, hb]

/-- Theorem 25: `wasmValEq` treats `arrFlat` and `arrFlatRc` as structurally interoperable. -/
theorem wasmValEq_arrFlat_vs_arrFlatRc (h : WasmHeap) (fuel pa pb : Nat)
    (xs ys : List Nat)
    (ha : isAlignedHeapPtr h.heapPtr pa = true)
    (hb : isAlignedHeapPtr h.heapPtr pb = true)
    (hoa : h.objs pa = some (.arrFlat xs))
    (hob : h.objs pb = some (.arrFlatRc ys))
    (hne : pa ≠ pb) :
    wasmValEq h (fuel + 1) pa pb = listAll2 (wasmValEq h fuel) xs ys := by
  unfold wasmValEq
  simp [hne, ha, hb, hoa, hob, WasmObj.metaTag, META_KIND_STR, isArrMeta,
    META_KIND_ARR_FLAT, META_KIND_ARR_FLAT_RC, WasmObj.arrElems?]

/--
  Typed equality mode matching `rt_shim.c` (`S1_EQ_MODE_*`) and
  `lower_surface_sort_eq.zed` (`emit_arr_eq_typed` / `emit_composite_eq_typed`).
-/
inductive EqMode where
  | scalar                              -- S1_EQ_MODE_SCALAR = 0
  | str                                 -- S1_EQ_MODE_STR = 1
  | f64                                 -- S1_EQ_MODE_F64 = 2
  | val                                 -- S1_EQ_MODE_VAL = 3
  | arrF64                              -- S1_EQ_MODE_ARR_F64 = 4
  | boxFmask (floatMask : List Bool)    -- S1_EQ_MODE_BOX_FMASK = 5
  | pairFmask (fstF64 sndF64 : Bool)    -- pair float bitmask
  | nestedArr (elemMode : EqMode)       -- S1_EQ_MODE_DESC_TAG = 6
  deriving DecidableEq

/-- Returns `true` iff `EqMode` can reach an IEEE-754 `f64` leaf. -/
def EqMode.hasFloat : EqMode → Bool
  | .scalar => false
  | .str => false
  | .f64 => true
  | .val => false
  | .arrF64 => true
  | .boxFmask mask => mask.any id
  | .pairFmask f0 f1 => f0 || f1
  | .nestedArr em => em.hasFloat

/-- Semantic value tree for typed Zed values (integers, IEEE-754 floats, strings, arrays, boxes, pairs). -/
inductive ValTree where
  | vInt (n : Nat)
  | vF64 (bits : Nat)
  | vStr (bytes : List Nat)
  | vArr (elems : List ValTree)
  | vBox (fields : List ValTree)
  | vPair (fst snd : ValTree)

-- Predicate: `ValTree` contains NO NaN leaves anywhere in the tree.
mutual
  /-- Returns `true` iff `ValTree` contains no NaN leaf. -/
  def noNaN : ValTree → Bool
    | .vInt _ => true
    | .vF64 b => !isNaN b
    | .vStr _ => true
    | .vArr xs => noNaNList xs
    | .vBox fs => noNaNList fs
    | .vPair a b => noNaN a && noNaN b

  /-- Returns `true` iff every element in the list contains no NaN leaf. -/
  def noNaNList : List ValTree → Bool
    | [] => true
    | x :: xs => noNaN x && noNaNList xs
end

-- Reference deep structural equality on `ValTree` with IEEE-754 `f64.eq` at every `.vF64` leaf.
mutual
  /-- Deep structural equality on `ValTree` with IEEE-754 `f64.eq` at every float leaf. -/
  def valTreeEq : ValTree → ValTree → Bool
    | .vInt a, .vInt b => a == b
    | .vF64 a, .vF64 b => wasmF64Eq a b
    | .vStr a, .vStr b => a == b
    | .vArr xs, .vArr ys => valTreeEqList xs ys
    | .vBox xs, .vBox ys => valTreeEqList xs ys
    | .vPair a1 a2, .vPair b1 b2 => valTreeEq a1 b1 && valTreeEq a2 b2
    | _, _ => false

  /-- Element-wise `valTreeEq` on lists of `ValTree`. -/
  def valTreeEqList : List ValTree → List ValTree → Bool
    | [], [] => true
    | x :: xs, y :: ys => valTreeEq x y && valTreeEqList xs ys
    | _, _ => false
end

-- Replaces every `-0.0` leaf with `+0.0` throughout a `ValTree`.
mutual
  /-- Normalizes every `-0.0` leaf to `+0.0` throughout a `ValTree`. -/
  def normSignedZeroTree : ValTree → ValTree
    | .vInt n => .vInt n
    | .vF64 b => .vF64 (normSignedZero b)
    | .vStr bs => .vStr bs
    | .vArr xs => .vArr (normSignedZeroList xs)
    | .vBox fs => .vBox (normSignedZeroList fs)
    | .vPair a b => .vPair (normSignedZeroTree a) (normSignedZeroTree b)

  /-- Normalizes every `-0.0` leaf across a list of `ValTree`. -/
  def normSignedZeroList : List ValTree → List ValTree
    | [] => []
    | x :: xs => normSignedZeroTree x :: normSignedZeroList xs
end

-- Size measure for structural induction on `ValTree` and `List ValTree`.
mutual
  /-- Structural size of a `ValTree`. -/
  def valTreeSize : ValTree → Nat
    | .vInt _ => 1
    | .vF64 _ => 1
    | .vStr _ => 1
    | .vArr xs => 1 + valTreeListSize xs
    | .vBox fs => 1 + valTreeListSize fs
    | .vPair a b => 1 + valTreeSize a + valTreeSize b

  /-- Structural size of a `List ValTree`. -/
  def valTreeListSize : List ValTree → Nat
    | [] => 0
    | x :: xs => 1 + valTreeSize x + valTreeListSize xs
end

/-- Theorem 26: `valTreeEq` is reflexive if and only if the tree contains no NaN leaf (`noNaN v = true`). -/
theorem valTreeEq_refl_iff_aux (n : Nat) :
    (∀ v : ValTree, valTreeSize v ≤ n → (valTreeEq v v = true ↔ noNaN v = true)) ∧
    (∀ xs : List ValTree, valTreeListSize xs ≤ n → (valTreeEqList xs xs = true ↔ noNaNList xs = true)) := by
  induction n with
  | zero =>
    constructor
    · intro v hv; cases v <;> simp [valTreeSize] at hv
    · intro xs hxs; cases xs with
      | nil => simp [valTreeEqList, noNaNList]
      | cons _ _ => simp [valTreeListSize] at hxs
  | succ k ih =>
    have ⟨ihV, ihL⟩ := ih
    constructor
    · intro v hv
      cases v with
      | vInt _ => simp [valTreeEq, noNaN]
      | vF64 b =>
        simp only [valTreeEq, noNaN, Bool.not_eq_true']
        exact wasmF64Eq_refl_iff b
      | vStr _ => simp [valTreeEq, noNaN]
      | vArr xs =>
        simp only [valTreeSize] at hv
        exact ihL xs (by omega)
      | vBox fs =>
        simp only [valTreeSize] at hv
        exact ihL fs (by omega)
      | vPair a b =>
        simp only [valTreeSize] at hv
        simp only [valTreeEq, noNaN, Bool.and_eq_true]
        rw [ihV a (by omega), ihV b (by omega)]
    · intro xs hxs
      cases xs with
      | nil => simp [valTreeEqList, noNaNList]
      | cons x xr =>
        simp only [valTreeListSize] at hxs
        simp only [valTreeEqList, noNaNList, Bool.and_eq_true]
        rw [ihV x (by omega), ihL xr (by omega)]

theorem valTreeEq_refl_iff (v : ValTree) :
    valTreeEq v v = true ↔ noNaN v = true :=
  (valTreeEq_refl_iff_aux (valTreeSize v)).1 v (Nat.le_refl _)

/-- Theorem 27: `valTreeEq` is symmetric at arbitrary nesting depth. -/
theorem valTreeEq_symm_aux (n : Nat) :
    (∀ v1 v2 : ValTree, valTreeSize v1 ≤ n → valTreeEq v1 v2 = valTreeEq v2 v1) ∧
    (∀ xs ys : List ValTree, valTreeListSize xs ≤ n → valTreeEqList xs ys = valTreeEqList ys xs) := by
  induction n with
  | zero =>
    constructor
    · intro v1 _ hv; cases v1 <;> simp [valTreeSize] at hv
    · intro xs ys hxs
      cases xs with
      | nil => cases ys <;> rfl
      | cons _ _ => simp [valTreeListSize] at hxs
  | succ k ih =>
    have ⟨ihV, ihL⟩ := ih
    constructor
    · intro v1 v2 hv
      cases v1 with
      | vInt a =>
        cases v2 with
        | vInt b => exact nat_beq_comm a b
        | _ => rfl
      | vF64 a =>
        cases v2 with
        | vF64 b => exact wasmF64Eq_symm a b
        | _ => rfl
      | vStr a =>
        cases v2 with
        | vStr b => exact list_nat_beq_comm a b
        | _ => rfl
      | vArr xs =>
        cases v2 with
        | vArr ys =>
          simp only [valTreeSize] at hv
          exact ihL xs ys (by omega)
        | _ => rfl
      | vBox fs =>
        cases v2 with
        | vBox gs =>
          simp only [valTreeSize] at hv
          exact ihL fs gs (by omega)
        | _ => rfl
      | vPair a1 a2 =>
        cases v2 with
        | vPair b1 b2 =>
          simp only [valTreeSize] at hv
          simp only [valTreeEq]
          rw [ihV a1 b1 (by omega), ihV a2 b2 (by omega)]
        | _ => rfl
    · intro xs ys hxs
      cases xs with
      | nil => cases ys <;> rfl
      | cons x xr =>
        cases ys with
        | nil => rfl
        | cons y yr =>
          simp only [valTreeListSize] at hxs
          simp only [valTreeEqList]
          rw [ihV x y (by omega), ihL xr yr (by omega)]

theorem valTreeEq_symm (v1 v2 : ValTree) :
    valTreeEq v1 v2 = valTreeEq v2 v1 :=
  (valTreeEq_symm_aux (valTreeSize v1)).1 v1 v2 (Nat.le_refl _)

/-- Theorem 28: `valTreeEq` is transitive at arbitrary nesting depth (PER soundness). -/
theorem valTreeEq_trans_aux (n : Nat) :
    (∀ v1 v2 v3 : ValTree, valTreeSize v1 ≤ n →
      valTreeEq v1 v2 = true → valTreeEq v2 v3 = true → valTreeEq v1 v3 = true) ∧
    (∀ xs ys zs : List ValTree, valTreeListSize xs ≤ n →
      valTreeEqList xs ys = true → valTreeEqList ys zs = true → valTreeEqList xs zs = true) := by
  induction n with
  | zero =>
    constructor
    · intro v1 _ _ hv; cases v1 <;> simp [valTreeSize] at hv
    · intro xs ys zs hxs h1 h2
      cases xs with
      | nil =>
        cases ys with
        | nil => exact h2
        | cons _ _ => exact Bool.noConfusion h1
      | cons _ _ => simp [valTreeListSize] at hxs
  | succ k ih =>
    have ⟨ihV, ihL⟩ := ih
    constructor
    · intro v1 v2 v3 hv h1 h2
      cases v1 <;> cases v2 <;> cases v3
      all_goals try exact Bool.noConfusion h1
      all_goals try exact Bool.noConfusion h2
      · simp only [valTreeEq, beq_iff_eq] at h1 h2 ⊢; exact h1.trans h2
      · exact wasmF64Eq_trans h1 h2
      · simp only [valTreeEq, beq_iff_eq] at h1 h2 ⊢; exact h1.trans h2
      · simp only [valTreeSize] at hv; exact ihL _ _ _ (by omega) h1 h2
      · simp only [valTreeSize] at hv; exact ihL _ _ _ (by omega) h1 h2
      · simp only [valTreeSize] at hv
        simp only [valTreeEq, Bool.and_eq_true] at h1 h2 ⊢
        exact ⟨ihV _ _ _ (by omega) h1.1 h2.1, ihV _ _ _ (by omega) h1.2 h2.2⟩
    · intro xs ys zs hxs h1 h2
      cases xs with
      | nil =>
        cases ys with
        | nil => exact h2
        | cons _ _ => exact Bool.noConfusion h1
      | cons x xr =>
        cases ys with
        | nil => exact Bool.noConfusion h1
        | cons y yr =>
          cases zs with
          | nil => exact Bool.noConfusion h2
          | cons z zr =>
            simp only [valTreeListSize] at hxs
            simp only [valTreeEqList, Bool.and_eq_true] at h1 h2 ⊢
            exact ⟨ihV x y z (by omega) h1.1 h2.1, ihL xr yr zr (by omega) h1.2 h2.2⟩

theorem valTreeEq_trans {v1 v2 v3 : ValTree}
    (h1 : valTreeEq v1 v2 = true) (h2 : valTreeEq v2 v3 = true) :
    valTreeEq v1 v3 = true :=
  (valTreeEq_trans_aux (valTreeSize v1)).1 v1 v2 v3 (Nat.le_refl _) h1 h2

/-- Theorem 29: Signed-zero normalization (`-0.0 ↦ +0.0`) preserves `valTreeEq` at arbitrary depth. -/
theorem valTreeEq_normSignedZero_aux (n : Nat) :
    (∀ v1 v2 : ValTree, valTreeSize v1 ≤ n →
      valTreeEq (normSignedZeroTree v1) v2 = valTreeEq v1 v2) ∧
    (∀ xs ys : List ValTree, valTreeListSize xs ≤ n →
      valTreeEqList (normSignedZeroList xs) ys = valTreeEqList xs ys) := by
  induction n with
  | zero =>
    constructor
    · intro v1 _ hv; cases v1 <;> simp [valTreeSize] at hv
    · intro xs ys hxs
      cases xs with
      | nil => rfl
      | cons _ _ => simp [valTreeListSize] at hxs
  | succ k ih =>
    have ⟨ihV, ihL⟩ := ih
    constructor
    · intro v1 v2 hv
      cases v1 <;> cases v2
      all_goals try rfl
      · exact wasmF64Eq_normSignedZero_left _ _
      · simp only [valTreeSize] at hv; exact ihL _ _ (by omega)
      · simp only [valTreeSize] at hv; exact ihL _ _ (by omega)
      · simp only [valTreeSize] at hv
        simp only [normSignedZeroTree, valTreeEq]
        rw [ihV _ _ (by omega), ihV _ _ (by omega)]
    · intro xs ys hxs
      cases xs with
      | nil => rfl
      | cons x xr =>
        cases ys with
        | nil => rfl
        | cons y yr =>
          simp only [valTreeListSize] at hxs
          simp only [normSignedZeroList, valTreeEqList]
          rw [ihV x y (by omega), ihL xr yr (by omega)]

theorem valTreeEq_normSignedZero (v1 v2 : ValTree) :
    valTreeEq (normSignedZeroTree v1) (normSignedZeroTree v2) = valTreeEq v1 v2 := by
  rw [(valTreeEq_normSignedZero_aux (valTreeSize v1)).1 v1 _ (Nat.le_refl _)]
  rw [valTreeEq_symm, (valTreeEq_normSignedZero_aux (valTreeSize v2)).1 v2 v1 (Nat.le_refl _),
    valTreeEq_symm]

/-- Box field-by-field comparison helper matching `s1_box_eq_fmask`. -/
def wasmBoxEqFmaskGo (h : WasmHeap) (f : Nat) : List Nat → List Nat → List Bool → Bool
  | [], [], _ => true
  | x :: xr, y :: yr, m =>
    let isF := match m with | b :: _ => b | [] => false
    let mr := match m with | _ :: r => r | [] => []
    let eq := if isF then wasmF64Eq x y else wasmValEq h f x y
    if eq then wasmBoxEqFmaskGo h f xr yr mr else false
  | _, _, _ => false

/--
  Typed Wasm32 deep equality `wasmDeepEqTyped` matching `s1_elem_eq_typed` / `s1_arr_eq_typed`
  (`rt_shim.c` lines 6576–6675 and `wasm_rt_embed_arr.zed`), structurally recursive on `fuel`.
  Never uses pointer-identity short-circuiting when `mode.hasFloat = true`.
-/
def wasmDeepEqTyped (h : WasmHeap) : Nat → EqMode → Nat → Nat → Bool
  | 0, _, _, _ => false
  | f + 1, mode, a, b =>
    match mode with
    | .scalar => a == b
    | .str =>
      if a == b then true
      else match h.objs a, h.objs b with
        | some (.str ba), some (.str bb) => s1StrEqBytes ba bb
        | _, _ => false
    | .f64 => wasmF64Eq a b
    | .val => wasmValEq h (f + 1) a b
    | .arrF64 => s1ArrEqF64 h a b
    | .boxFmask mask =>
      match h.objs a, h.objs b with
      | some (.boxObj fa), some (.boxObj fb) =>
        if fa.length != fb.length then false
        else wasmBoxEqFmaskGo h f fa fb mask
      | _, _ => false
    | .pairFmask f0 f1 =>
      match h.objs a, h.objs b with
      | some (.pairObj a0 a1), some (.pairObj b0 b1) =>
        let eq0 := if f0 then wasmF64Eq a0 b0 else wasmValEq h f a0 b0
        let eq1 := if f1 then wasmF64Eq a1 b1 else wasmValEq h f a1 b1
        eq0 && eq1
      | _, _ => false
    | .nestedArr em =>
      let xs := resolveArrElems h a
      let ys := resolveArrElems h b
      if xs.length != ys.length then false
      else listAll2 (wasmDeepEqTyped h f em) xs ys

/-- Option-lifting map over a list (for structural `decodeTyped`). -/
def mapOption (fn : Nat → Option ValTree) : List Nat → Option (List ValTree)
  | [] => some []
  | x :: xr =>
    match fn x, mapOption fn xr with
    | some vx, some vr => some (vx :: vr)
    | _, _ => none

/-- Typed heap decoder mapping a Wasm32 runtime word + `EqMode` to its semantic `ValTree`. -/
def decodeTyped (h : WasmHeap) : Nat → EqMode → Nat → Option ValTree
  | 0, _, _ => none
  | f + 1, mode, w =>
    match mode with
    | .scalar => some (.vInt w)
    | .str =>
      match h.objs w with
      | some (.str bs) => some (.vStr bs)
      | _ => none
    | .f64 => some (.vF64 w)
    | .val => none
    | .arrF64 =>
      some (.vArr ((resolveArrElems h w).map .vF64))
    | .boxFmask _ => none
    | .pairFmask _ _ => none
    | .nestedArr em =>
      match mapOption (decodeTyped h f em) (resolveArrElems h w) with
      | some vs => some (.vArr vs)
      | none => none

/-- Helper: `arrEqF64Loop` matches `valTreeEqList` on `.vF64`-mapped lists. -/
theorem arrEqF64Loop_eq_valTreeEqList (xs ys : List Nat) :
    arrEqF64Loop xs ys = valTreeEqList (xs.map .vF64) (ys.map .vF64) := by
  unfold arrEqF64Loop
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xr ih =>
    cases ys with
    | nil => rfl
    | cons y yr =>
      simp only [listAll2, List.map_cons, valTreeEqList, valTreeEq]
      cases wasmF64Eq x y <;> simp [ih yr]

/-- Helper: `s1ArrEqF64` matches `valTreeEq` on decoded `.vArr (map .vF64)`. -/
theorem s1ArrEqF64_eq_valTreeEq (h : WasmHeap) (a b : Nat) :
    s1ArrEqF64 h a b =
      valTreeEq (.vArr ((resolveArrElems h a).map .vF64))
                (.vArr ((resolveArrElems h b).map .vF64)) := by
  unfold s1ArrEqF64
  generalize resolveArrElems h a = xs
  generalize resolveArrElems h b = ys
  simp only [valTreeEq]
  by_cases hlen : xs.length = ys.length
  · have hne : (xs.length != ys.length) = false := by simp [hlen]
    rw [hne]
    simp only [Bool.false_eq_true, ite_false]
    by_cases h0 : xs.length = 0
    · cases xs with
      | nil =>
        cases ys with
        | nil => simp [valTreeEqList]
        | cons _ _ => simp at hlen
      | cons _ _ => simp at h0
    · simp only [beq_iff_eq, h0, ite_false]
      exact arrEqF64Loop_eq_valTreeEqList xs ys
  · have hne : (xs.length != ys.length) = true := by simp [hlen]
    rw [hne]
    simp only [ite_true]
    symm
    cases heq : valTreeEqList (xs.map .vF64) (ys.map .vF64)
    · rfl
    · exfalso
      rw [← arrEqF64Loop_eq_valTreeEqList] at heq
      exact hlen ((arrEqF64Loop_iff xs ys).mp heq).1

/-- Helper: `listAll2` refines `valTreeEqList` when every element decodes cleanly via `mapOption`. -/
theorem listAll2_refines_valTreeEqList
    (eq : Nat → Nat → Bool) (dec : Nat → Option ValTree)
    (ih : ∀ x y vx vy, dec x = some vx → dec y = some vy → eq x y = valTreeEq vx vy)
    (xs ys : List Nat) (vxs vys : List ValTree)
    (hx : mapOption dec xs = some vxs)
    (hy : mapOption dec ys = some vys) :
    listAll2 eq xs ys = valTreeEqList vxs vys := by
  induction xs generalizing ys vxs vys with
  | nil =>
    simp only [mapOption, Option.some.injEq] at hx
    subst hx
    cases ys with
    | nil =>
      simp only [mapOption, Option.some.injEq] at hy
      subst hy
      rfl
    | cons y yr =>
      simp only [mapOption] at hy
      cases hdy : dec y <;> cases hgy : mapOption dec yr <;>
        simp [hdy, hgy] at hy
      subst hy
      rfl
  | cons x xr ihL =>
    simp only [mapOption] at hx
    cases hdx : dec x <;> cases hgx : mapOption dec xr <;>
      simp [hdx, hgx] at hx
    subst hx
    cases ys with
    | nil =>
      simp only [mapOption, Option.some.injEq] at hy
      subst hy
      rfl
    | cons y yr =>
      simp only [mapOption] at hy
      cases hdy : dec y <;> cases hgy : mapOption dec yr <;>
        simp [hdy, hgy] at hy
      subst hy
      simp only [listAll2, valTreeEqList, ih x y _ _ hdx hdy]
      cases valTreeEq _ _ <;> simp [ihL yr _ _ hgx hgy]

/-- Helper: `mapOption` preserves list length. -/
theorem mapOption_length (dec : Nat → Option ValTree)
    (xs : List Nat) (vxs : List ValTree)
    (hx : mapOption dec xs = some vxs) :
    xs.length = vxs.length := by
  induction xs generalizing vxs with
  | nil =>
    simp only [mapOption, Option.some.injEq] at hx
    subst hx; rfl
  | cons x xr ih =>
    simp only [mapOption] at hx
    cases hdx : dec x <;> cases hgx : mapOption dec xr <;>
      simp [hdx, hgx] at hx
    subst hx
    simp [ih _ hgx]

/-- Helper: `valTreeEqList` implies equal lengths. -/
theorem valTreeEqList_length_eq {xs ys : List ValTree} (h : valTreeEqList xs ys = true) :
    xs.length = ys.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => exact Bool.noConfusion h
  | cons x xr ih =>
    cases ys with
    | nil => exact Bool.noConfusion h
    | cons y yr =>
      simp only [valTreeEqList, Bool.and_eq_true] at h
      simp [ih h.2]

/--
  Theorem 30 (Typed Deep Structural Equality Operational Refinement):
  For all `EqMode`s decoded by `decodeTyped` (`.scalar`, `.str`, `.f64`, `.arrF64`,
  and arbitrarily nested `.nestedArr`), Wasm32's `wasmDeepEqTyped` agrees EXACTLY
  with reference `valTreeEq` on the decoded semantic `ValTree`s.
-/
theorem wasmDeepEqTyped_refines_valTreeEq (h : WasmHeap) (fuel : Nat) :
    ∀ (mode : EqMode) (a b : Nat) (va vb : ValTree),
      decodeTyped h fuel mode a = some va →
      decodeTyped h fuel mode b = some vb →
      wasmDeepEqTyped h fuel mode a b = valTreeEq va vb := by
  induction fuel with
  | zero =>
    intro mode a b va vb ha _
    simp [decodeTyped] at ha
  | succ f ih =>
    intro mode a b va vb ha hb
    cases mode with
    | scalar =>
      simp only [decodeTyped, Option.some.injEq] at ha hb
      subst ha; subst hb
      rfl
    | str =>
      simp only [decodeTyped] at ha hb
      cases hoa : h.objs a <;> simp [hoa] at ha
      rename_i oa; cases oa <;> simp at ha
      cases hob : h.objs b <;> simp [hob] at hb
      rename_i ob; cases ob <;> simp at hb
      subst ha; subst hb
      unfold wasmDeepEqTyped
      by_cases hab : a = b
      · subst hab
        rw [hoa] at hob
        injection hob with hobj
        injection hobj with hbytes
        subst hbytes
        simp [valTreeEq]
      · simp [hab, hoa, hob, s1StrEqBytes, valTreeEq]
    | f64 =>
      simp only [decodeTyped, Option.some.injEq] at ha hb
      subst ha; subst hb
      rfl
    | val =>
      simp [decodeTyped] at ha
    | arrF64 =>
      simp only [decodeTyped, Option.some.injEq] at ha hb
      subst ha; subst hb
      exact s1ArrEqF64_eq_valTreeEq h a b
    | boxFmask _ =>
      simp [decodeTyped] at ha
    | pairFmask _ _ =>
      simp [decodeTyped] at ha
    | nestedArr em =>
      simp only [decodeTyped] at ha hb
      cases hga : mapOption (decodeTyped h f em) (resolveArrElems h a) <;> simp [hga] at ha
      cases hgb : mapOption (decodeTyped h f em) (resolveArrElems h b) <;> simp [hgb] at hb
      rename_i vxs vys
      subst ha; subst hb
      unfold wasmDeepEqTyped
      dsimp only
      have hla := mapOption_length (decodeTyped h f em) (resolveArrElems h a) vxs hga
      have hlb := mapOption_length (decodeTyped h f em) (resolveArrElems h b) vys hgb
      by_cases hlen : (resolveArrElems h a).length = (resolveArrElems h b).length
      · have hne : ((resolveArrElems h a).length != (resolveArrElems h b).length) = false := by
          simp [hlen]
        rw [hne]
        simp only [Bool.false_eq_true, ite_false, valTreeEq]
        exact listAll2_refines_valTreeEqList
          (wasmDeepEqTyped h f em) (decodeTyped h f em) (ih em)
          (resolveArrElems h a) (resolveArrElems h b) vxs vys hga hgb
      · have hne : ((resolveArrElems h a).length != (resolveArrElems h b).length) = true := by
          simp [hlen]
        rw [hne]
        simp only [ite_true, valTreeEq]
        symm
        cases heq : valTreeEqList vxs vys
        · rfl
        · exfalso
          have hvl := valTreeEqList_length_eq heq
          omega

-- ============================================================================
-- Section 5: Concrete Negative-Control Counterexamples & Refutation Theorems
-- ============================================================================

/-- Buggy baseline 1: raw bitwise `i64.eq` / `memcmp` array equality (pre-C61 bug). -/
def buggyArrEqBitwise (xs ys : List Nat) : Bool :=
  xs == ys

/-- Buggy baseline 2: `s1_arr_eq_f64` with an unsound `a_ptr == b_ptr → true` fast path. -/
def buggyArrEqF64WithPtrFastPath (h : WasmHeap) (aPtr bPtr : Nat) : Bool :=
  if aPtr == bPtr then true else s1ArrEqF64 h aPtr bPtr

/-- Buggy baseline 3: shallow word equality without `__rt_val_eq` recursive dispatch. -/
def buggyShallowEq (a b : Nat) : Bool :=
  a == b

/-- Concrete well-formed test heap with strings, `[NaN]`, `[+0.0]`, `[-0.0]`, and nested `[[+0.0]]`/`[[-0.0]]`/`[[NaN]]`. -/
def PTR_STR_A : Nat := 512
def PTR_STR_B : Nat := 520
def PTR_ARR_NAN : Nat := 528
def PTR_ARR_POS0 : Nat := 536
def PTR_ARR_NEG0 : Nat := 544
def PTR_NESTED_POS0 : Nat := 552
def PTR_NESTED_NEG0 : Nat := 560
def PTR_NESTED_NAN : Nat := 568

def testHeap : WasmHeap where
  heapPtr := 1024
  objs := fun p =>
    if p == EMPTY_STR then some (.str [])
    else if p == EMPTY_ARR then some (.arrFlat [])
    else if p == PTR_STR_A then some (.str [104, 105])
    else if p == PTR_STR_B then some (.str [104, 105])
    else if p == PTR_ARR_NAN then some (.arrFlat [F64_QNAN])
    else if p == PTR_ARR_POS0 then some (.arrFlat [F64_POS_ZERO])
    else if p == PTR_ARR_NEG0 then some (.arrFlat [F64_NEG_ZERO])
    else if p == PTR_NESTED_POS0 then some (.arrFlatRc [PTR_ARR_POS0])
    else if p == PTR_NESTED_NEG0 then some (.arrFlatRc [PTR_ARR_NEG0])
    else if p == PTR_NESTED_NAN then some (.arrFlatRc [PTR_ARR_NAN])
    else none
  rank := fun p =>
    if p == PTR_NESTED_POS0 || p == PTR_NESTED_NEG0 || p == PTR_NESTED_NAN then 2
    else 1

/-- Theorem 31 (Negative Control 1): Raw bitwise `i64.eq`/`memcmp` violates IEEE-754 `[NaN] != [NaN]`. -/
theorem neg_ctrl_1_bitwise_fails_on_nan :
    buggyArrEqBitwise [F64_QNAN] [F64_QNAN] = true ∧
    arrEqF64Loop [F64_QNAN] [F64_QNAN] = false ∧
    buggyArrEqBitwise [F64_SNAN] [F64_SNAN] = true ∧
    arrEqF64Loop [F64_SNAN] [F64_SNAN] = false := by
  decide

/-- Theorem 32 (Negative Control 2): Raw bitwise `i64.eq`/`memcmp` violates IEEE-754 `[+0.0] == [-0.0]`. -/
theorem neg_ctrl_2_bitwise_fails_on_signed_zero :
    buggyArrEqBitwise [F64_POS_ZERO] [F64_NEG_ZERO] = false ∧
    arrEqF64Loop [F64_POS_ZERO] [F64_NEG_ZERO] = true := by
  decide

/-- Theorem 33 (Negative Control 3): Pointer-identity fast-path `aPtr == bPtr → true` is unsound on self-aliased `[NaN]`. -/
theorem neg_ctrl_3_ptr_fastpath_unsound_on_aliased_nan :
    buggyArrEqF64WithPtrFastPath testHeap PTR_ARR_NAN PTR_ARR_NAN = true ∧
    s1ArrEqF64 testHeap PTR_ARR_NAN PTR_ARR_NAN = false := by
  decide

/-- Theorem 34 (Negative Control 4): Shallow `i64.eq` without `__rt_val_eq` fails on distinct-pointer equal strings. -/
theorem neg_ctrl_4_shallow_eq_fails_on_distinct_equal_strings :
    PTR_STR_A ≠ PTR_STR_B ∧
    buggyShallowEq PTR_STR_A PTR_STR_B = false ∧
    wasmValEq testHeap 2 PTR_STR_A PTR_STR_B = true := by
  decide

/-- Theorem 35 (Negative Control 5): Dropping typed `s1_arr_eq_typed` mode dispatch on `[[f64]]` fails BOTH `[[+0.0]] == [[-0.0]]` and `[[NaN]] == [[NaN]]`. -/
theorem neg_ctrl_5_untyped_arr_eq_fails_on_nested_f64 :
    -- Untyped `s1_arr_eq` wrongly returns `false` on `[[+0.0]] == [[-0.0]]`
    s1ArrEq testHeap 3 PTR_NESTED_POS0 PTR_NESTED_NEG0 = false ∧
    wasmDeepEqTyped testHeap 3 (.nestedArr .arrF64) PTR_NESTED_POS0 PTR_NESTED_NEG0 = true ∧
    -- Untyped `s1_arr_eq` wrongly returns `true` on `[[NaN]] == [[NaN]]`
    s1ArrEq testHeap 3 PTR_NESTED_NAN PTR_NESTED_NAN = true ∧
    wasmDeepEqTyped testHeap 3 (.nestedArr .arrF64) PTR_NESTED_NAN PTR_NESTED_NAN = false := by
  decide

-- ============================================================================
-- Section 6: Master Soundness Theorem & Zero-Trust Axiom Audit
-- ============================================================================

/--
  Master Soundness Theorem for CLAUDE_AUDIT C61:
  Wasm32 deep structural equality (`__rt_val_eq`, `s1_arr_eq`, `s1_arr_eq_f64`,
  `s1_arr_eq_typed`) and IEEE-754 `NaN != NaN` / `+0.0 == -0.0` semantics soundness.
-/
theorem wasm32_deep_eq_nan_signed_zero_master_sound :
    -- (1) IEEE-754 bit-level `wasmF64Eq` matches algebraic `ieeeF64Eq ∘ decodeF64` and is a PER
    (∀ a b, a < U64_LIMIT → b < U64_LIMIT → wasmF64Eq a b = ieeeF64Eq (decodeF64 a) (decodeF64 b)) ∧
    (∀ a, isNaN a = true → wasmF64Eq a a = false) ∧
    (wasmF64Eq F64_POS_ZERO F64_NEG_ZERO = true ∧ wasmF64Eq F64_NEG_ZERO F64_POS_ZERO = true) ∧
    (∀ a b, wasmF64Eq a b = wasmF64Eq b a) ∧
    (∀ a b c, wasmF64Eq a b = true → wasmF64Eq b c = true → wasmF64Eq a c = true) ∧
    -- (2) `s1_arr_eq_f64` exact iff soundness, self-aliased NaN rejection, and PER laws
    (∀ h p i (hi : i < (resolveArrElems h p).length),
      isNaN (resolveArrElems h p)[i] = true → s1ArrEqF64 h p p = false) ∧
    (∀ h a b, s1ArrEqF64 h a b = s1ArrEqF64 h b a) ∧
    (∀ h a b c, s1ArrEqF64 h a b = true → s1ArrEqF64 h b c = true → s1ArrEqF64 h a c = true) ∧
    -- (3) Recursive `__rt_val_eq` symmetry
    (∀ h fuel a b, wasmValEq h fuel a b = wasmValEq h fuel b a) ∧
    -- (4) Arbitrary-depth `ValTree` PER soundness, signed-zero normalization invariance, and typed refinement
    (∀ v, valTreeEq v v = true ↔ noNaN v = true) ∧
    (∀ v1 v2, valTreeEq (normSignedZeroTree v1) (normSignedZeroTree v2) = valTreeEq v1 v2) ∧
    (∀ h fuel mode a b va vb,
      decodeTyped h fuel mode a = some va →
      decodeTyped h fuel mode b = some vb →
      wasmDeepEqTyped h fuel mode a b = valTreeEq va vb) ∧
    -- (5) All 5 negative-control counterexamples confirming necessity of C61 fixes
    ((buggyArrEqBitwise [F64_QNAN] [F64_QNAN] = true ∧ arrEqF64Loop [F64_QNAN] [F64_QNAN] = false) ∧
     (buggyArrEqBitwise [F64_POS_ZERO] [F64_NEG_ZERO] = false ∧ arrEqF64Loop [F64_POS_ZERO] [F64_NEG_ZERO] = true) ∧
     (buggyArrEqF64WithPtrFastPath testHeap PTR_ARR_NAN PTR_ARR_NAN = true ∧
      s1ArrEqF64 testHeap PTR_ARR_NAN PTR_ARR_NAN = false) ∧
     (buggyShallowEq PTR_STR_A PTR_STR_B = false ∧ wasmValEq testHeap 2 PTR_STR_A PTR_STR_B = true) ∧
     (s1ArrEq testHeap 3 PTR_NESTED_POS0 PTR_NESTED_NEG0 = false ∧
      wasmDeepEqTyped testHeap 3 (.nestedArr .arrF64) PTR_NESTED_POS0 PTR_NESTED_NEG0 = true ∧
      s1ArrEq testHeap 3 PTR_NESTED_NAN PTR_NESTED_NAN = true ∧
      wasmDeepEqTyped testHeap 3 (.nestedArr .arrF64) PTR_NESTED_NAN PTR_NESTED_NAN = false)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact wasmF64Eq_eq_ieeeF64Eq_decode ha hb
  · intro a hnan; exact wasmF64Eq_nan_irrefl hnan
  · exact ⟨wasmF64Eq_signed_zero.1, wasmF64Eq_signed_zero.2.1⟩
  · exact wasmF64Eq_symm
  · intro a b c hab hbc; exact wasmF64Eq_trans hab hbc
  · intro h p i hi hnan; exact s1ArrEqF64_self_aliased_nan_false h p i hi hnan
  · exact s1ArrEqF64_symm
  · intro h a b c hab hbc; exact s1ArrEqF64_trans h hab hbc
  · intro h fuel a b; exact wasmValEq_symm h fuel a b
  · exact valTreeEq_refl_iff
  · exact valTreeEq_normSignedZero
  · intro h fuel mode a b va vb ha hb; exact wasmDeepEqTyped_refines_valTreeEq h fuel mode a b va vb ha hb
  · exact ⟨⟨neg_ctrl_1_bitwise_fails_on_nan.1, neg_ctrl_1_bitwise_fails_on_nan.2.1⟩,
      neg_ctrl_2_bitwise_fails_on_signed_zero,
      neg_ctrl_3_ptr_fastpath_unsound_on_aliased_nan,
      ⟨neg_ctrl_4_shallow_eq_fails_on_distinct_equal_strings.2.1,
       neg_ctrl_4_shallow_eq_fails_on_distinct_equal_strings.2.2⟩,
      neg_ctrl_5_untyped_arr_eq_fails_on_nested_f64⟩

#print axioms ZedVerify.Wasm32DeepEqNanSignedZeroSound.wasm32_deep_eq_nan_signed_zero_master_sound

end ZedVerify.Wasm32DeepEqNanSignedZeroSound
