/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof:
  Stage 1 C1 — 40-Bit BigInt Handle Prefix Disjointness & Literal/Constant-Fold Sanitization

  Mirrors:
    - `zed/selfhost/stage1_driver/rt_shim.c`
      (`S1_BI_TAG_MASK = 0xFFFFFFFFFF000000ULL`, `S1_BI_TAG_VAL = 0x5A45444249000000ULL`,
       `S1_BI_SLOT_MAX = 0x00FFFFFFu`, `S1_BI_MAGIC = 0x5A424901u`,
       `s1_bi_pack_handle`, `s1_val_has_bi_tag`, `s1_bi_lookup`, `s1_bi_box_i64`,
       `s1_bi_sanitize_i64`, `s1_bi_view`, `s1_int_dup`, `s1_int_drop`)
    - `zed/selfhost/stage1_driver/ir_build.zed`
      (`IR_UNSET[#biMask]`, `IR_UNSET[#biTag]`, `IR_UNSET[#safeMax]`,
       `irb_non_bi`, `irb_small`, `irb_fold_consts`)
    - `zed/selfhost/stage1_driver/tests/audit_rt_shim_c1_c11_c12_c13_c33_c37_rtg_tests.zed`
      (`test_c1_bigint_slots_and_reserved_range`)
    - `CLAUDE_AUDIT.md` C1 (40-bit BigInt handle tag sanitization via `s1_bi_from_i64`)

  Scope:
    1. Formalizes the exact 64-bit word encoding and 40-bit BigInt handle prefix
       (`0x5A45444249______`, ASCII `"ZEDBI"`), proving exact equivalence between
       bitmask matching (`(w &&& S1_BI_TAG_MASK) == S1_BI_TAG_VAL`) and the reserved
       24-bit slot interval `[0x5A45444249000000, 0x5A45444249FFFFFF]`.
    2. Proves handle packing/unpacking injectivity, strict 40-bit prefix disjointness
       between unboxed plain `i64` words and live BigInt handles, negative `i64`
       disjointness, and small-range arithmetic disjointness (`|z| <= 2^61`).
    3. Formalizes the Perceus-RC BigInt slot table (`RtState`), live/freed slot states,
       `ZED_RT_STRICT=1` dangling-handle UAF detection, `s1_bi_from_i64` boxing,
       `s1_bi_sanitize_i64`, `s1_int_dup`, `s1_int_drop`, and `liveCount` accounting.
    4. Formalizes Stage 1 constant folding (`irb_fold_consts` with `irb_small` and
       `irb_non_bi` guards) and literal/folded-constant lowering, proving that sanitizing
       every integer literal and constant-folded value matching `S1_BI_TAG_MASK` via
       `s1_bi_from_i64` makes plain-int vs. live-BigInt slot forgery and accidental
       RC-drop use-after-free (UAF) mathematically impossible.
    5. Provides constructive negative-control counterexamples proving that omitting
       sanitization on `0x5A45444249000001` (`6504680288289816577`) or on unchecked
       bitwise constant folding causes immediate slot-1 forgery, value corruption,
       accidental RC-drop UAF on a live BigInt, and strict-mode UAF traps.

  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/Stage1C1BigIntLiteralTagSanitizeSound.lean
-/

namespace ZedVerify.Stage1C1BigIntLiteralTagSanitizeSound

/-! ## Part 1: 40-Bit BigInt Prefix Layout, Bitmask Equivalence & Disjointness -/

/-- Exact 40-bit BigInt prefix mask (`0xFFFFFFFFFF000000`, `rt_shim.c:592`). -/
def S1_BI_TAG_MASK : UInt64 := 0xFFFFFFFFFF000000

/-- Exact 40-bit BigInt prefix value (`0x5A45444249000000` = ASCII `"ZEDBI"`, `rt_shim.c:593`). -/
def S1_BI_TAG_VAL : UInt64 := 0x5A45444249000000

/-- Exact 24-bit BigInt slot mask / max slot index (`0x00FFFFFF = 16777215`, `rt_shim.c:594`). -/
def S1_BI_SLOT_MAX : UInt64 := 0x00FFFFFF

/-- Exact live BigInt magic (`0x5A424901` = `"ZBI\1"`, `rt_shim.c:595`). -/
def S1_BI_MAGIC : UInt32 := 0x5A424901

/-- Exact `irb_small` bound (`IR_UNSET[#safeMax] = 1073741823 = 2^30 - 1`, `ir_build.zed:39`). -/
def SAFE_SMALL_MAX : Int := 1073741823

/-- Number of 24-bit slot bit patterns (`2^24 = 16777216`). -/
def SLOT_SPACE : Nat := 16777216

/-- Upper 40-bit tag prefix shifted right by 24 bits (`0x5A45444249 = 387709248073`). -/
def TAG_PREFIX_40 : Nat := 0x5A45444249

/-- 2^63 boundary for signed 64-bit two's-complement integers. -/
def I64_SIGN_BIT : Nat := 9223372036854775808

/-- 2^64 modulus for 64-bit machine words. -/
def U64_MOD : Nat := 18446744073709551616

/-- Checks whether a 64-bit word carries the 40-bit BigInt handle prefix (`s1_val_has_bi_tag`). -/
def hasBiTag (w : UInt64) : Bool :=
  (w &&& S1_BI_TAG_MASK) == S1_BI_TAG_VAL

/-- Extracts the 24-bit slot index from a tagged handle word (`u & S1_BI_SLOT_MAX`). -/
def extractSlot (w : UInt64) : Nat :=
  (w &&& S1_BI_SLOT_MAX).toNat

/-- Packs a 24-bit slot index into a 64-bit BigInt handle (`s1_bi_pack_handle`). -/
def packHandle (sl : Nat) : UInt64 :=
  S1_BI_TAG_VAL ||| (UInt64.ofNat sl &&& S1_BI_SLOT_MAX)

/-- Valid live slot index predicate (`1 <= sl <= S1_BI_SLOT_MAX`). -/
def isValidSlot (sl : Nat) : Prop :=
  1 ≤ sl ∧ sl ≤ S1_BI_SLOT_MAX.toNat

/-- Closed interval predicate for the 2^24 reserved 40-bit prefix words. -/
def inReservedRange (w : UInt64) : Prop :=
  S1_BI_TAG_VAL.toNat ≤ w.toNat ∧ w.toNat ≤ S1_BI_TAG_VAL.toNat + S1_BI_SLOT_MAX.toNat

/-- Signed 64-bit integer range predicate (`-2^63 <= z < 2^63`). -/
def isI64 (z : Int) : Prop :=
  -(I64_SIGN_BIT : Int) ≤ z ∧ z < (I64_SIGN_BIT : Int)

/-- Two's-complement decoding of a 64-bit machine word as a mathematical `Int`. -/
def u64ToI64 (w : UInt64) : Int :=
  if w.toNat < I64_SIGN_BIT then
    (w.toNat : Int)
  else
    (w.toNat : Int) - (U64_MOD : Int)

/-- Two's-complement encoding of a mathematical `Int` into a 64-bit machine word. -/
def i64ToU64 (z : Int) : UInt64 :=
  UInt64.ofNat (Int.toNat (z % (U64_MOD : Int)))

/-- Helper: `UInt64` equality from `.toNat` equality. -/
theorem u64_eq_of_toNat_eq {a b : UInt64} (h : a.toNat = b.toNat) : a = b := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  simpa using h

/-- Helper: `(UInt64.ofNat n).toNat = n % 2^64`. -/
theorem u64_ofNat_toNat (n : Nat) : (UInt64.ofNat n).toNat = n % 2^64 := by
  simp [UInt64.ofNat, UInt64.toNat]

/-- Exact bitmask helper: masking with `0xFFFFFFFFFF000000` clears the low 24 bits. -/
theorem u64_and_tag_mask_toNat (w : UInt64) :
    (w &&& S1_BI_TAG_MASK).toNat = (w.toNat / SLOT_SPACE) * SLOT_SPACE := by
  have h2 : (w &&& S1_BI_TAG_MASK).toNat = (w.toBitVec &&& S1_BI_TAG_MASK.toBitVec).toNat := by
    rw [← UInt64.toNat_toBitVec]; rfl
  rw [h2]
  have hMask : S1_BI_TAG_MASK.toBitVec = ~~~(BitVec.ofNat 64 (SLOT_SPACE - 1)) := by decide
  rw [hMask]
  have hAnd : ∀ (x : BitVec 64),
      (x &&& ~~~(BitVec.ofNat 64 (SLOT_SPACE - 1))).toNat = (x.toNat / SLOT_SPACE) * SLOT_SPACE := by
    intro x
    have hEq : x &&& ~~~(BitVec.ofNat 64 (SLOT_SPACE - 1)) = (x >>> 24) <<< 24 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi64
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight, hi64, decide_true, Bool.true_and]
      by_cases hi : i < 24
      · have hFalse : ¬ (24 ≤ i) := by omega
        have hMaskBit : (BitVec.ofNat 64 (SLOT_SPACE - 1)).getLsbD i = true := by
          simp only [BitVec.getLsbD_ofNat, SLOT_SPACE]
          have hPow : (16777216 - 1 : Nat) = 2^24 - 1 := by decide
          rw [hPow, Nat.testBit_two_pow_sub_one]
          simp [hi, hi64]
        simp [hFalse, hMaskBit]
      · have hGe : 24 ≤ i := by omega
        have hMaskBit : (BitVec.ofNat 64 (SLOT_SPACE - 1)).getLsbD i = false := by
          simp only [BitVec.getLsbD_ofNat, SLOT_SPACE]
          have hPow : (16777216 - 1 : Nat) = 2^24 - 1 := by decide
          rw [hPow, Nat.testBit_two_pow_sub_one]
          simp [hi]
        have hSubAdd : 24 + (i - 24) = i := by omega
        simp [hGe, hMaskBit, hSubAdd]
    rw [hEq]
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
    have hLt : x.toNat < 2^64 := x.isLt
    have hMulLt : (x.toNat / 2^24) * 2^24 < 2^64 := by omega
    have hShift : (x.toNat >>> 24) <<< 24 = (x.toNat / 2^24) * 2^24 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    rw [hShift, Nat.mod_eq_of_lt hMulLt]
    rfl
  exact hAnd w.toBitVec

/-- Exact bitmask helper: masking with `0x00FFFFFF` extracts `w.toNat % 2^24`. -/
theorem u64_and_slot_max_toNat (w : UInt64) :
    (w &&& S1_BI_SLOT_MAX).toNat = w.toNat % SLOT_SPACE := by
  have h2 : (w &&& S1_BI_SLOT_MAX).toNat = (w.toBitVec &&& S1_BI_SLOT_MAX.toBitVec).toNat := by
    rw [← UInt64.toNat_toBitVec]; rfl
  rw [h2]
  have hMask : S1_BI_SLOT_MAX.toBitVec = BitVec.ofNat 64 (2^24 - 1) := by decide
  rw [hMask]
  have hMod : ∀ (x : BitVec 64), (x &&& BitVec.ofNat 64 (2^24 - 1)).toNat = x.toNat % 2^24 := by
    intro x
    have hEq : x &&& BitVec.ofNat 64 (2^24 - 1) = BitVec.ofNat 64 (x.toNat % 2^24) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi64
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
        Nat.testBit_mod_two_pow, hi64, decide_true, Bool.true_and]
      by_cases hi : i < 24
      · simp [hi, BitVec.getLsbD]
      · simp [hi]
    rw [hEq, BitVec.toNat_ofNat]
    have hLt : x.toNat % 2^24 < 2^64 := by omega
    exact Nat.mod_eq_of_lt hLt
  exact hMod w.toBitVec

/-- Exact bitwise-OR helper for disjoint upper 40-bit prefix and lower 24-bit slot. -/
theorem packHandle_toNat (sl : Nat) :
    (packHandle sl).toNat = S1_BI_TAG_VAL.toNat + sl % SLOT_SPACE := by
  unfold packHandle
  have hLow : (UInt64.ofNat sl &&& S1_BI_SLOT_MAX).toNat = sl % SLOT_SPACE := by
    rw [u64_and_slot_max_toNat, u64_ofNat_toNat]
    unfold SLOT_SPACE
    have hDiv : (2^64 : Nat) = 16777216 * 1099511627776 := by decide
    rw [hDiv, Nat.mod_mul_right_mod]
  have hOr : ∀ (lo : UInt64), lo.toNat < SLOT_SPACE →
      (S1_BI_TAG_VAL ||| lo).toNat = S1_BI_TAG_VAL.toNat + lo.toNat := by
    intro lo hLo
    have hDisj : S1_BI_TAG_VAL.toBitVec &&& lo.toBitVec = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hi : i < 24
      · have hTagZero : S1_BI_TAG_VAL.toBitVec.getLsbD i = false := by
          have hDiv : S1_BI_TAG_VAL.toNat % 2^24 = 0 := by decide
          have h1 : (S1_BI_TAG_VAL.toNat % 2^24).testBit i =
              (decide (i < 24) && S1_BI_TAG_VAL.toNat.testBit i) :=
            Nat.testBit_mod_two_pow S1_BI_TAG_VAL.toNat 24 i
          rw [hDiv] at h1
          simp [hi] at h1
          simp only [BitVec.getLsbD, UInt64.toNat_toBitVec]
          exact h1
        simp [hTagZero]
      · have hLoZero : lo.toBitVec.getLsbD i = false := by
          simp only [BitVec.getLsbD, UInt64.toNat_toBitVec]
          apply Nat.testBit_lt_two_pow
          have hPow : SLOT_SPACE ≤ 2^i := by
            unfold SLOT_SPACE
            have h24 : (16777216 : Nat) = 2^24 := by decide
            rw [h24]
            exact Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hLoZero]
    have hAdd : S1_BI_TAG_VAL.toBitVec ||| lo.toBitVec = S1_BI_TAG_VAL.toBitVec + lo.toBitVec := by
      rw [BitVec.add_eq_or_of_and_eq_zero _ _ hDisj]
    have hToNat : (S1_BI_TAG_VAL ||| lo).toNat = (S1_BI_TAG_VAL.toBitVec ||| lo.toBitVec).toNat := by
      rw [← UInt64.toNat_toBitVec]; rfl
    rw [hToNat, hAdd, BitVec.toNat_add]
    have hSumLt : S1_BI_TAG_VAL.toNat + lo.toNat < 2^64 := by
      have hTag : S1_BI_TAG_VAL.toNat = 6504680288289816576 := by decide
      unfold SLOT_SPACE at hLo
      omega
    exact Nat.mod_eq_of_lt hSumLt
  have hLowLt : (UInt64.ofNat sl &&& S1_BI_SLOT_MAX).toNat < SLOT_SPACE := by
    rw [hLow]
    exact Nat.mod_lt sl (by decide)
  rw [hOr _ hLowLt, hLow]

/-- Theorem 1: Bitmask predicate `hasBiTag w` is equivalent to membership in the reserved 2^24 interval. -/
theorem hasBiTag_iff_inReservedRange (w : UInt64) :
    hasBiTag w = true ↔ inReservedRange w := by
  unfold hasBiTag inReservedRange
  rw [beq_iff_eq]
  constructor
  · intro h
    have hNat : (w &&& S1_BI_TAG_MASK).toNat = S1_BI_TAG_VAL.toNat := congrArg UInt64.toNat h
    rw [u64_and_tag_mask_toNat] at hNat
    have hTag : S1_BI_TAG_VAL.toNat = 6504680288289816576 := by decide
    have hMax : S1_BI_SLOT_MAX.toNat = 16777215 := by decide
    unfold SLOT_SPACE at hNat
    omega
  · intro ⟨hLo, hHi⟩
    apply u64_eq_of_toNat_eq
    rw [u64_and_tag_mask_toNat]
    have hTag : S1_BI_TAG_VAL.toNat = 6504680288289816576 := by decide
    have hMax : S1_BI_SLOT_MAX.toNat = 16777215 := by decide
    unfold SLOT_SPACE
    omega

/-- Theorem 2: Every packed BigInt handle satisfies `hasBiTag = true`. -/
theorem packHandle_hasBiTag (sl : Nat) :
    hasBiTag (packHandle sl) = true := by
  rw [hasBiTag_iff_inReservedRange]
  unfold inReservedRange
  rw [packHandle_toNat]
  have hMax : S1_BI_SLOT_MAX.toNat = 16777215 := by decide
  have hMod : sl % SLOT_SPACE < 16777216 := Nat.mod_lt sl (by decide)
  omega

/-- Theorem 3: `extractSlot` is a left inverse of `packHandle` on 24-bit slot indices. -/
theorem extractSlot_packHandle (sl : Nat) (hSl : sl ≤ S1_BI_SLOT_MAX.toNat) :
    extractSlot (packHandle sl) = sl := by
  unfold extractSlot
  rw [u64_and_slot_max_toNat, packHandle_toNat]
  have hTag : S1_BI_TAG_VAL.toNat = TAG_PREFIX_40 * SLOT_SPACE := by decide
  have hMax : S1_BI_SLOT_MAX.toNat = 16777215 := by decide
  have hSlLt : sl < SLOT_SPACE := by unfold SLOT_SPACE; omega
  rw [hTag, Nat.mul_add_mod_self_right, Nat.mod_mod, Nat.mod_eq_of_lt hSlLt]

/-- Theorem 4: `packHandle` is injective on 24-bit slot indices `[0 .. S1_BI_SLOT_MAX]`. -/
theorem packHandle_injective {s1 s2 : Nat}
    (h1 : s1 ≤ S1_BI_SLOT_MAX.toNat) (h2 : s2 ≤ S1_BI_SLOT_MAX.toNat)
    (hEq : packHandle s1 = packHandle s2) : s1 = s2 := by
  have hEx := congrArg extractSlot hEq
  rw [extractSlot_packHandle s1 h1, extractSlot_packHandle s2 h2] at hEx
  exact hEx

/-- Theorem 5 (40-Bit Prefix Disjointness): No plain word (`hasBiTag w = false`) can ever
    equal any packed BigInt handle (`packHandle sl`). -/
theorem plain_word_disjoint_from_handle (w : UInt64) (sl : Nat)
    (hPlain : hasBiTag w = false) :
    w ≠ packHandle sl := by
  intro hEq
  subst hEq
  have hTag := packHandle_hasBiTag sl
  rw [hTag] at hPlain
  cases hPlain

/-- Theorem 6: Valid live slots (`1 <= sl <= S1_BI_SLOT_MAX`) never decode to slot 0. -/
theorem packHandle_valid_slot_ne_zero {sl : Nat} (hValid : isValidSlot sl) :
    extractSlot (packHandle sl) ≠ 0 := by
  rw [extractSlot_packHandle sl hValid.2]
  exact Nat.ne_of_gt hValid.1

/-- Theorem 7: Slot 0 encodes to the impossible sentinel handle `S1_BI_TAG_VAL`. -/
theorem slot0_packHandle_eq_tagVal :
    packHandle 0 = S1_BI_TAG_VAL := by
  decide

/-- Helper: `(i64ToU64 z).toNat = (z % 2^64).toNat`. -/
theorem i64ToU64_toNat (z : Int) :
    (i64ToU64 z).toNat = Int.toNat (z % (U64_MOD : Int)) := by
  unfold i64ToU64
  rw [u64_ofNat_toNat]
  have hLt : z % (U64_MOD : Int) < (U64_MOD : Int) := Int.emod_lt_of_pos z (by decide)
  have hMod : (U64_MOD : Int) = (2^64 : Nat) := by decide
  apply Nat.mod_eq_of_lt
  unfold U64_MOD at hLt ⊢
  omega

/-- Theorem 8: Signed 64-bit round-trip `u64ToI64 (i64ToU64 z) = z` for all `isI64 z`. -/
theorem u64ToI64_i64ToU64 {z : Int} (hI64 : isI64 z) :
    u64ToI64 (i64ToU64 z) = z := by
  unfold u64ToI64
  rw [i64ToU64_toNat]
  unfold isI64 I64_SIGN_BIT U64_MOD at *
  by_cases hNonneg : 0 ≤ z
  · have hEmod : z % ((18446744073709551616 : Nat) : Int) = z :=
      Int.emod_eq_of_lt hNonneg (by omega)
    rw [hEmod]
    have hLt : Int.toNat z < 9223372036854775808 := by omega
    simp only [hLt, ↓reduceIte]
    omega
  · have hEmod : z % ((18446744073709551616 : Nat) : Int) = z + 18446744073709551616 := by
      have hAdd := Int.add_emod_right z (18446744073709551616 : Int)
      have h1 : 0 ≤ z + 18446744073709551616 := by omega
      have h2 : z + 18446744073709551616 < 18446744073709551616 := by omega
      have hEq := Int.emod_eq_of_lt h1 h2
      omega
    rw [hEmod]
    have hGe : ¬ (Int.toNat (z + 18446744073709551616) < 9223372036854775808) := by omega
    simp only [hGe, ↓reduceIte]
    omega

/-- Theorem 9: Word round-trip `i64ToU64 (u64ToI64 w) = w` for all 64-bit words. -/
theorem i64ToU64_u64ToI64 (w : UInt64) :
    i64ToU64 (u64ToI64 w) = w := by
  apply u64_eq_of_toNat_eq
  rw [i64ToU64_toNat]
  unfold u64ToI64 I64_SIGN_BIT U64_MOD
  have hWLt : w.toNat < 18446744073709551616 := w.toBitVec.isLt
  by_cases hLt : w.toNat < 9223372036854775808
  · simp only [hLt, ↓reduceIte]
    have hEmod : ((w.toNat : Int) % ((18446744073709551616 : Nat) : Int)) = (w.toNat : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hEmod, Int.toNat_natCast]
  · simp only [hLt, ↓reduceIte]
    have hEmod : (((w.toNat : Int) - ((18446744073709551616 : Nat) : Int)) %
        ((18446744073709551616 : Nat) : Int)) = (w.toNat : Int) := by
      have hAdd := Int.add_emod_right ((w.toNat : Int) - 18446744073709551616) 18446744073709551616
      have hSub : ((w.toNat : Int) - 18446744073709551616) + 18446744073709551616 =
          (w.toNat : Int) := by omega
      have hEq := Int.emod_eq_of_lt (a := (w.toNat : Int)) (b := 18446744073709551616)
        (by omega) (by omega)
      omega
    rw [hEmod, Int.toNat_natCast]

/-- Theorem 10: Every negative signed `i64` has bit 63 set (`>= 2^63 > 0x5A45444249FFFFFF`),
    so it never matches the 40-bit BigInt prefix. -/
theorem neg_i64_no_bi_tag {z : Int} (hLo : -(I64_SIGN_BIT : Int) ≤ z) (hNeg : z < 0) :
    hasBiTag (i64ToU64 z) = false := by
  cases h : hasBiTag (i64ToU64 z)
  · rfl
  · exfalso
    rw [hasBiTag_iff_inReservedRange] at h
    unfold inReservedRange at h
    rw [i64ToU64_toNat] at h
    unfold I64_SIGN_BIT U64_MOD at *
    have hTag : S1_BI_TAG_VAL.toNat = 6504680288289816576 := by decide
    have hMax : S1_BI_SLOT_MAX.toNat = 16777215 := by decide
    have hAdd := Int.add_emod_right z 18446744073709551616
    have hEq := Int.emod_eq_of_lt (a := z + 18446744073709551616) (b := 18446744073709551616)
      (by omega) (by omega)
    have hEmod : z % ((18446744073709551616 : Nat) : Int) = z + 18446744073709551616 := by omega
    rw [hEmod] at h
    omega

/-- Theorem 11: Every signed integer with `|z| <= 2^61` is strictly disjoint from the
    40-bit BigInt prefix (`0x5A45444249000000 > 2^62 > 2^61`). -/
theorem bounded_61_no_bi_tag {z : Int}
    (hLo : -(2305843009213693952 : Int) ≤ z)
    (hHi : z ≤ (2305843009213693952 : Int)) :
    hasBiTag (i64ToU64 z) = false := by
  by_cases hNeg : z < 0
  · exact neg_i64_no_bi_tag (by unfold I64_SIGN_BIT; omega) hNeg
  · cases h : hasBiTag (i64ToU64 z)
    · rfl
    · exfalso
      rw [hasBiTag_iff_inReservedRange] at h
      unfold inReservedRange at h
      rw [i64ToU64_toNat] at h
      unfold U64_MOD at h
      have hTag : S1_BI_TAG_VAL.toNat = 6504680288289816576 := by decide
      have hEmod : z % ((18446744073709551616 : Nat) : Int) = z :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hEmod] at h
      omega

/-- Theorem 12: Every `irb_small` integer (`|z| <= 2^30 - 1`) is disjoint from the BigInt prefix. -/
theorem small_int_no_bi_tag {z : Int}
    (hLo : -SAFE_SMALL_MAX ≤ z) (hHi : z ≤ SAFE_SMALL_MAX) :
    hasBiTag (i64ToU64 z) = false := by
  unfold SAFE_SMALL_MAX at hLo hHi
  exact bounded_61_no_bi_tag (by omega) (by omega)

/-! ## Part 2: Perceus-RC BigInt Slot Table Runtime Semantics (`rt_shim.c`) -/

/-- Heap-allocated BigInt object mirroring `S1BigInt` + `S1RcHdr` in `rt_shim.c:584-590`. -/
structure BigIntObj where
  val   : Int
  rc    : Nat
  slot  : Nat
  magic : UInt32
  deriving DecidableEq, Repr

/-- Lifecycle state of a single 24-bit BigInt slot in `g_bi_slot1` / `g_bi_slots[]`. -/
inductive SlotEntry where
  | empty : SlotEntry
  | live  : BigIntObj → SlotEntry
  | freed : SlotEntry
  deriving DecidableEq, Repr

/-- Explicit runtime memory-safety faults under `ZED_RT_STRICT=1` (`rt_shim.c:8161-8186`). -/
inductive RtFault where
  | uafLookup          : Nat → RtFault
  | uafDup             : Nat → RtFault
  | uafDrop            : Nat → RtFault
  | slotTableExhausted : RtFault
  deriving DecidableEq, Repr

/-- Runtime state of the BigInt slot table and strict UAF audit detector. -/
structure RtState where
  slots      : Nat → SlotEntry
  nextSlot   : Nat
  strictMode : Bool
  fault      : Option RtFault

/-- Updates one slot entry in the slot table. -/
def RtState.setSlot (s : RtState) (sl : Nat) (entry : SlotEntry) : RtState :=
  { s with slots := fun k => if k == sl then entry else s.slots k }

/-- Initial empty runtime state (`nextSlot = 1`, slot 0 permanently empty). -/
def RtState.empty (strict : Bool) : RtState :=
  { slots := fun _ => .empty, nextSlot := 1, strictMode := strict, fault := none }

/-- Runtime well-formedness invariant matching `rt_shim.c` slot-table invariants. -/
structure WellFormedRt (s : RtState) : Prop where
  nextSlot_pos   : 1 ≤ s.nextSlot
  slot0_empty    : s.slots 0 = .empty
  fresh_empty    : ∀ sl, s.nextSlot ≤ sl → s.slots sl = .empty
  live_valid     : ∀ sl obj, s.slots sl = .live obj →
    isValidSlot sl ∧ sl < s.nextSlot ∧ obj.slot = sl ∧ obj.magic = S1_BI_MAGIC ∧ 1 ≤ obj.rc
  freed_bound    : ∀ sl, s.slots sl = .freed → isValidSlot sl ∧ sl < s.nextSlot

/-- Counts live BigInt objects in `[0 .. n-1]`. -/
def countLiveUpTo (slots : Nat → SlotEntry) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    countLiveUpTo slots n +
      match slots n with
      | .live _ => 1
      | _ => 0

/-- Total live BigInt objects in the runtime (`g_s1_bigint_active`). -/
def liveCount (s : RtState) : Nat :=
  countLiveUpTo s.slots s.nextSlot

/-- Read-only BigInt slot lookup mirroring `s1_bi_lookup` (non-strict path). -/
def biLookup (s : RtState) (w : UInt64) : Option BigIntObj :=
  if !hasBiTag w then
    none
  else
    let sl := extractSlot w
    if sl == 0 then
      none
    else
      match s.slots sl with
      | .live obj =>
        if obj.slot == sl && obj.magic == S1_BI_MAGIC then some obj else none
      | _ => none

/-- Strict BigInt slot lookup mirroring `s1_bi_lookup` with `ZED_RT_STRICT=1` UAF trap. -/
def biLookupStrict (s : RtState) (w : UInt64) : RtState × Option BigIntObj :=
  if s.fault.isSome then
    (s, none)
  else if !hasBiTag w then
    (s, none)
  else
    let sl := extractSlot w
    if sl == 0 then
      (s, none)
    else
      match s.slots sl with
      | .live obj =>
        if obj.slot == sl && obj.magic == S1_BI_MAGIC then
          (s, some obj)
        else
          (s, none)
      | .freed =>
        if s.strictMode then
          ({ s with fault := some (.uafLookup sl) }, none)
        else
          (s, none)
      | .empty => (s, none)

/-- Mathematical denotation of a 64-bit runtime word (`s1_bi_view`). -/
def biDenote (s : RtState) (w : UInt64) : Int :=
  match biLookup s w with
  | some obj => obj.val
  | none     => u64ToI64 w

/-- Allocates a fresh BigInt slot holding `z` with `rc = 1` (`s1_bi_from_i64` / `s1_bi_box_i64`). -/
def biFromI64 (s : RtState) (z : Int) : RtState × UInt64 :=
  if s.fault.isSome then
    (s, 0)
  else if s.nextSlot > S1_BI_SLOT_MAX.toNat then
    ({ s with fault := some .slotTableExhausted }, 0)
  else
    let sl := s.nextSlot
    let obj : BigIntObj := { val := z, rc := 1, slot := sl, magic := S1_BI_MAGIC }
    let s' : RtState := {
      slots := fun k => if k == sl then .live obj else s.slots k
      nextSlot := sl + 1
      strictMode := s.strictMode
      fault := none
    }
    (s', packHandle sl)

/-- Sanitizes any 64-bit integer `z`: boxes via `biFromI64` if its bit pattern matches
    `S1_BI_TAG_MASK`, otherwise emits the raw unboxed 64-bit word (`s1_bi_sanitize_i64`). -/
def biSanitizeI64 (s : RtState) (z : Int) : RtState × UInt64 :=
  let w := i64ToU64 z
  if hasBiTag w then
    biFromI64 s z
  else
    (s, w)

/-- Perceus RC retain mirroring `s1_int_dup` (`rt_shim.c:8222-8242`). -/
def intDup (s : RtState) (w : UInt64) : RtState :=
  if s.fault.isSome then
    s
  else if !hasBiTag w then
    s
  else
    let sl := extractSlot w
    if sl == 0 then
      s
    else
      match s.slots sl with
      | .live obj =>
        if obj.slot == sl && obj.magic == S1_BI_MAGIC then
          s.setSlot sl (.live { obj with rc := obj.rc + 1 })
        else
          s
      | .freed =>
        if s.strictMode then { s with fault := some (.uafDup sl) } else s
      | .empty => s

/-- Perceus RC release mirroring `s1_int_drop` (`rt_shim.c:8244-8295`). -/
def intDrop (s : RtState) (w : UInt64) : RtState :=
  if s.fault.isSome then
    s
  else if !hasBiTag w then
    s
  else
    let sl := extractSlot w
    if sl == 0 then
      s
    else
      match s.slots sl with
      | .live obj =>
        if obj.slot == sl && obj.magic == S1_BI_MAGIC then
          if obj.rc ≤ 1 then
            s.setSlot sl .freed
          else
            s.setSlot sl (.live { obj with rc := obj.rc - 1 })
        else
          s
      | .freed =>
        if s.strictMode then { s with fault := some (.uafDrop sl) } else s
      | .empty => s

/-! ## Part 3: Runtime Soundness, Disjointness & Anti-UAF Preservation Theorems -/

/-- Helper: `countLiveUpTo` agrees when two slot tables agree below `n`. -/
theorem countLiveUpTo_congr (f g : Nat → SlotEntry) (n : Nat)
    (hAgree : ∀ k, k < n → f k = g k) :
    countLiveUpTo f n = countLiveUpTo g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [countLiveUpTo]
    rw [ih (fun j hj => hAgree j (Nat.lt_succ_of_lt hj)), hAgree k (Nat.lt_succ_self k)]

/-- Helper: `countLiveUpTo` when slot `sl < n` changes from `.live` to `.freed`. -/
theorem countLiveUpTo_free_slot (slots : Nat → SlotEntry) (n sl : Nat) (obj : BigIntObj)
    (hLt : sl < n) (hLive : slots sl = .live obj) :
    countLiveUpTo (fun k => if k == sl then .freed else slots k) n + 1 =
      countLiveUpTo slots n := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [countLiveUpTo]
    by_cases hEq : m = sl
    · subst hEq
      have hAgree : ∀ k, k < m → (if k == m then SlotEntry.freed else slots k) = slots k := by
        intro k hk
        have hNe : (k == m) = false := beq_false_of_ne (Nat.ne_of_lt hk)
        simp [hNe]
      rw [countLiveUpTo_congr _ _ m hAgree, hLive]
      simp
    · have hLtM : sl < m := by omega
      have hNe : (m == sl) = false := beq_false_of_ne hEq
      simp only [hNe, Bool.false_eq_true, ↓reduceIte]
      have hIh := ih hLtM
      omega

/-- Theorem 13: `biLookup` always returns `none` on any plain word (`hasBiTag w = false`). -/
theorem biLookup_plain_none (s : RtState) (w : UInt64) (hPlain : hasBiTag w = false) :
    biLookup s w = none := by
  unfold biLookup
  simp [hPlain]

/-- Theorem 14: `biDenote` on a plain `i64` word recovers the exact mathematical integer `z`. -/
theorem biDenote_plain_exact (s : RtState) {z : Int}
    (hI64 : isI64 z) (hPlain : hasBiTag (i64ToU64 z) = false) :
    biDenote s (i64ToU64 z) = z := by
  unfold biDenote
  rw [biLookup_plain_none s (i64ToU64 z) hPlain]
  exact u64ToI64_i64ToU64 hI64

/-- Theorem 15: `intDup` is a strict no-op on any plain word (`hasBiTag w = false`). -/
theorem intDup_plain_noop (s : RtState) (w : UInt64) (hPlain : hasBiTag w = false) :
    intDup s w = s := by
  unfold intDup
  cases s.fault <;> simp [hPlain]

/-- Theorem 16: `intDrop` is a strict no-op on any plain word (`hasBiTag w = false`). -/
theorem intDrop_plain_noop (s : RtState) (w : UInt64) (hPlain : hasBiTag w = false) :
    intDrop s w = s := by
  unfold intDrop
  cases s.fault <;> simp [hPlain]

/-- Theorem 17: `biFromI64` preserves runtime well-formedness and incurs no fault when capacity remains. -/
theorem biFromI64_preserves_wf {s : RtState} (z : Int)
    (hWf : WellFormedRt s) (hNoFault : s.fault = none)
    (hCap : s.nextSlot ≤ S1_BI_SLOT_MAX.toNat) :
    WellFormedRt (biFromI64 s z).1 ∧ (biFromI64 s z).1.fault = none := by
  have hNotGt : ¬ (s.nextSlot > S1_BI_SLOT_MAX.toNat) := by omega
  unfold biFromI64
  simp only [hNoFault, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hNotGt]
  refine ⟨?_, trivial⟩
  constructor
  · exact Nat.le_succ_of_le hWf.nextSlot_pos
  · have hNe : (0 == s.nextSlot) = false := beq_false_of_ne (by have := hWf.nextSlot_pos; omega)
    simp [hNe, hWf.slot0_empty]
  · intro sl hGe
    dsimp only at hGe ⊢
    have hNe : (sl == s.nextSlot) = false := beq_false_of_ne (by omega)
    simp [hNe, hWf.fresh_empty sl (by omega)]
  · intro sl obj hLive
    dsimp only at hLive ⊢
    by_cases hEq : sl = s.nextSlot
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte, SlotEntry.live.injEq] at hLive
      subst hLive
      exact ⟨⟨hWf.nextSlot_pos, hCap⟩, Nat.lt_succ_self s.nextSlot, rfl, rfl, Nat.le_refl 1⟩
    · have hNe : (sl == s.nextSlot) = false := beq_false_of_ne hEq
      simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hLive
      have ⟨hV, hLt, hS, hM, hR⟩ := hWf.live_valid sl obj hLive
      exact ⟨hV, Nat.lt_succ_of_lt hLt, hS, hM, hR⟩
  · intro sl hFreed
    dsimp only at hFreed ⊢
    by_cases hEq : sl = s.nextSlot
    · subst hEq
      simp at hFreed
    · have hNe : (sl == s.nextSlot) = false := beq_false_of_ne hEq
      simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hFreed
      have ⟨hV, hLt⟩ := hWf.freed_bound sl hFreed
      exact ⟨hV, Nat.lt_succ_of_lt hLt⟩

/-- Theorem 18: `biFromI64` returns a fresh handle strictly disjoint from every pre-existing live slot. -/
theorem biFromI64_fresh_disjoint {s : RtState} (z : Int)
    (hWf : WellFormedRt s) (hNoFault : s.fault = none)
    (hCap : s.nextSlot ≤ S1_BI_SLOT_MAX.toNat)
    {sl : Nat} {obj : BigIntObj} (hLive : s.slots sl = .live obj) :
    (biFromI64 s z).2 ≠ packHandle sl := by
  have hNotGt : ¬ (s.nextSlot > S1_BI_SLOT_MAX.toNat) := by omega
  unfold biFromI64
  simp only [hNoFault, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hNotGt]
  intro hEq
  have ⟨hV, hLt, _, _, _⟩ := hWf.live_valid sl obj hLive
  have hSlEq := packHandle_injective hCap hV.2 hEq
  omega

/-- Theorem 19: `biFromI64` leaves every pre-existing slot (`sl < s.nextSlot`) untouched. -/
theorem biFromI64_preserves_existing_slots {s : RtState} (z : Int)
    (hNoFault : s.fault = none) (hCap : s.nextSlot ≤ S1_BI_SLOT_MAX.toNat)
    {sl : Nat} (hLt : sl < s.nextSlot) :
    (biFromI64 s z).1.slots sl = s.slots sl := by
  have hNotGt : ¬ (s.nextSlot > S1_BI_SLOT_MAX.toNat) := by omega
  unfold biFromI64
  simp only [hNoFault, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hNotGt]
  have hNe : (sl == s.nextSlot) = false := beq_false_of_ne (Nat.ne_of_lt hLt)
  simp [hNe]

/-- Theorem 20: `biFromI64` denotes the exact mathematical integer `z` immediately after boxing. -/
theorem biFromI64_denote_exact {s : RtState} (z : Int)
    (hWf : WellFormedRt s) (hNoFault : s.fault = none)
    (hCap : s.nextSlot ≤ S1_BI_SLOT_MAX.toNat) :
    biDenote (biFromI64 s z).1 (biFromI64 s z).2 = z := by
  have hNotGt : ¬ (s.nextSlot > S1_BI_SLOT_MAX.toNat) := by omega
  unfold biFromI64
  simp only [hNoFault, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hNotGt]
  unfold biDenote biLookup
  rw [packHandle_hasBiTag s.nextSlot, extractSlot_packHandle s.nextSlot hCap]
  have hNe0 : (s.nextSlot == 0) = false := beq_false_of_ne (by have := hWf.nextSlot_pos; omega)
  simp [hNe0]

/-- Theorem 21: `biSanitizeI64` preserves runtime well-formedness and incurs no fault. -/
theorem biSanitizeI64_preserves_wf {s : RtState} (z : Int)
    (hWf : WellFormedRt s) (hNoFault : s.fault = none)
    (hCap : s.nextSlot ≤ S1_BI_SLOT_MAX.toNat) :
    WellFormedRt (biSanitizeI64 s z).1 ∧ (biSanitizeI64 s z).1.fault = none := by
  unfold biSanitizeI64
  cases hTag : hasBiTag (i64ToU64 z)
  · simp only [hTag, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hWf, hNoFault⟩
  · simp only [hTag, ↓reduceIte]
    exact biFromI64_preserves_wf z hWf hNoFault hCap

/-- Theorem 22: `biSanitizeI64` preserves exact mathematical value for every 64-bit integer `z`. -/
theorem biSanitizeI64_denote_exact {s : RtState} {z : Int}
    (hWf : WellFormedRt s) (hNoFault : s.fault = none)
    (hCap : s.nextSlot ≤ S1_BI_SLOT_MAX.toNat) (hI64 : isI64 z) :
    biDenote (biSanitizeI64 s z).1 (biSanitizeI64 s z).2 = z := by
  unfold biSanitizeI64
  cases hTag : hasBiTag (i64ToU64 z)
  · simp only [hTag, Bool.false_eq_true, ↓reduceIte]
    exact biDenote_plain_exact s hI64 hTag
  · simp only [hTag, ↓reduceIte]
    exact biFromI64_denote_exact z hWf hNoFault hCap

/-- Theorem 23 (Anti-Forgery): `biSanitizeI64` NEVER produces a word aliasing any pre-existing
    live BigInt handle, even when `z` numerically equals that handle's 64-bit bit pattern! -/
theorem biSanitizeI64_no_slot_forgery {s : RtState} (z : Int)
    (hWf : WellFormedRt s) (hNoFault : s.fault = none)
    (hCap : s.nextSlot ≤ S1_BI_SLOT_MAX.toNat)
    {sl : Nat} {obj : BigIntObj} (hLive : s.slots sl = .live obj) :
    (biSanitizeI64 s z).2 ≠ packHandle sl := by
  unfold biSanitizeI64
  cases hTag : hasBiTag (i64ToU64 z)
  · simp only [hTag, Bool.false_eq_true, ↓reduceIte]
    exact plain_word_disjoint_from_handle (i64ToU64 z) sl hTag
  · simp only [hTag, ↓reduceIte]
    exact biFromI64_fresh_disjoint z hWf hNoFault hCap hLive

/-- Theorem 24 (Anti-RC-Drop UAF & Zero-Leak Accounting): Sanitizing any integer `z` and
    subsequently dropping the sanitized word via `intDrop` causes zero faults (even in strict
    mode), leaves EVERY pre-existing slot (`sl < s.nextSlot`) byte-for-byte identical, and
    restores `liveCount` to `liveCount s`. -/
theorem biSanitizeI64_drop_preserves_existing {s : RtState} (z : Int)
    (hWf : WellFormedRt s) (hNoFault : s.fault = none)
    (hCap : s.nextSlot ≤ S1_BI_SLOT_MAX.toNat) :
    let res := biSanitizeI64 s z
    let sAfter := intDrop res.1 res.2
    sAfter.fault = none ∧
    WellFormedRt sAfter ∧
    (∀ sl, sl < s.nextSlot → sAfter.slots sl = s.slots sl) ∧
    liveCount sAfter = liveCount s := by
  dsimp only
  unfold biSanitizeI64
  cases hTag : hasBiTag (i64ToU64 z)
  · simp only [hTag, Bool.false_eq_true, ↓reduceIte]
    rw [intDrop_plain_noop s (i64ToU64 z) hTag]
    exact ⟨hNoFault, hWf, fun _ _ => rfl, rfl⟩
  · simp only [hTag, ↓reduceIte]
    have hNotGt : ¬ (s.nextSlot > S1_BI_SLOT_MAX.toNat) := by omega
    unfold biFromI64
    simp only [hNoFault, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hNotGt]
    unfold intDrop RtState.setSlot
    rw [packHandle_hasBiTag s.nextSlot, extractSlot_packHandle s.nextSlot hCap]
    have hNe0 : (s.nextSlot == 0) = false := beq_false_of_ne (by have := hWf.nextSlot_pos; omega)
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.not_true, hNe0,
      beq_self_eq_true, Bool.and_self, Nat.le_refl]
    refine ⟨trivial, ?_, ?_, ?_⟩
    · constructor
      · exact Nat.le_succ_of_le hWf.nextSlot_pos
      · have hNe : (0 == s.nextSlot) = false := beq_false_of_ne (by have := hWf.nextSlot_pos; omega)
        simp [hNe, hWf.slot0_empty]
      · intro sl hGe
        dsimp only at hGe ⊢
        have hNe : (sl == s.nextSlot) = false := beq_false_of_ne (by omega)
        simp [hNe, hWf.fresh_empty sl (by omega)]
      · intro sl obj hLive
        dsimp only at hLive ⊢
        by_cases hEq : sl = s.nextSlot
        · subst hEq; simp at hLive
        · have hNe : (sl == s.nextSlot) = false := beq_false_of_ne hEq
          simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hLive
          have ⟨hV, hLt, hS, hM, hR⟩ := hWf.live_valid sl obj hLive
          exact ⟨hV, Nat.lt_succ_of_lt hLt, hS, hM, hR⟩
      · intro sl hFreed
        dsimp only at hFreed ⊢
        by_cases hEq : sl = s.nextSlot
        · subst hEq
          exact ⟨⟨hWf.nextSlot_pos, hCap⟩, Nat.lt_succ_self s.nextSlot⟩
        · have hNe : (sl == s.nextSlot) = false := beq_false_of_ne hEq
          simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hFreed
          have ⟨hV, hLt⟩ := hWf.freed_bound sl hFreed
          exact ⟨hV, Nat.lt_succ_of_lt hLt⟩
    · intro sl hLt
      have hNe : (sl == s.nextSlot) = false := beq_false_of_ne (Nat.ne_of_lt hLt)
      simp [hNe]
    · unfold liveCount
      simp only [countLiveUpTo, beq_self_eq_true, ↓reduceIte, Nat.add_zero]
      apply countLiveUpTo_congr
      intro k hk
      have hNe : (k == s.nextSlot) = false := beq_false_of_ne (Nat.ne_of_lt hk)
      simp [hNe]

/-- Theorem 25: `intDup` followed by `intDrop` on any sanitized value leaves the runtime state
    observationally identical (exact slots, exact `rc`, exact `liveCount`, zero fault). -/
theorem biSanitizeI64_dup_drop_roundtrip {s : RtState} (z : Int)
    (hWf : WellFormedRt s) (hNoFault : s.fault = none)
    (hCap : s.nextSlot ≤ S1_BI_SLOT_MAX.toNat) :
    let res := biSanitizeI64 s z
    let s2 := intDrop (intDup res.1 res.2) res.2
    s2.fault = none ∧
    (∀ sl, s2.slots sl = res.1.slots sl) ∧
    liveCount s2 = liveCount res.1 := by
  dsimp only
  unfold biSanitizeI64
  cases hTag : hasBiTag (i64ToU64 z)
  · simp only [hTag, Bool.false_eq_true, ↓reduceIte]
    rw [intDup_plain_noop s (i64ToU64 z) hTag, intDrop_plain_noop s (i64ToU64 z) hTag]
    exact ⟨hNoFault, fun _ => rfl, rfl⟩
  · simp only [hTag, ↓reduceIte]
    have hNotGt : ¬ (s.nextSlot > S1_BI_SLOT_MAX.toNat) := by omega
    unfold biFromI64
    simp only [hNoFault, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hNotGt]
    unfold intDup intDrop RtState.setSlot
    rw [packHandle_hasBiTag s.nextSlot, extractSlot_packHandle s.nextSlot hCap]
    have hNe0 : (s.nextSlot == 0) = false := beq_false_of_ne (by have := hWf.nextSlot_pos; omega)
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.not_true, hNe0,
      beq_self_eq_true, Bool.and_self]
    have hNotLe : ¬ (1 + 1 ≤ 1) := by omega
    simp only [hNotLe, ↓reduceIte]
    refine ⟨trivial, ?_, ?_⟩
    · intro sl
      by_cases hEq : sl = s.nextSlot
      · subst hEq; simp
      · have hNe : (sl == s.nextSlot) = false := beq_false_of_ne hEq
        simp [hNe]
    · unfold liveCount
      apply countLiveUpTo_congr
      intro k _
      by_cases hEq : k = s.nextSlot
      · subst hEq; simp
      · have hNe : (k == s.nextSlot) = false := beq_false_of_ne hEq
        simp [hNe]

/-! ## Part 4: Stage 1 Constant Folder (`irb_fold_consts`) & Sanitized Lowering Soundness -/

/-- Binary constant-folding opcodes mirrored from `irb_fold_consts` (`ir_build.zed:164-196`). -/
inductive ConstBinOp where
  | add  : ConstBinOp
  | sub  : ConstBinOp
  | mul  : ConstBinOp
  | div  : ConstBinOp
  | mod  : ConstBinOp
  | band : ConstBinOp
  | bor  : ConstBinOp
  | bxor : ConstBinOp
  | shl  : ConstBinOp
  | sar  : ConstBinOp
  deriving DecidableEq, Repr

/-- Exact mirror of `irb_small` (`ir_build.zed:155`). -/
def irbSmall (c : Int) : Bool :=
  decide (-SAFE_SMALL_MAX ≤ c ∧ c ≤ SAFE_SMALL_MAX)

/-- Exact mirror of `irb_non_bi` (`ir_build.zed:153`). -/
def irbNonBi (c : Int) : Bool :=
  !hasBiTag (i64ToU64 c)

/-- Bitwise operations on signed 64-bit integers via `UInt64` bit patterns. -/
def i64BitAnd (a b : Int) : Int := u64ToI64 (i64ToU64 a &&& i64ToU64 b)
def i64BitOr  (a b : Int) : Int := u64ToI64 (i64ToU64 a ||| i64ToU64 b)
def i64BitXor (a b : Int) : Int := u64ToI64 (i64ToU64 a ^^^ i64ToU64 b)
def i64Shl    (a : Int) (k : Nat) : Int := u64ToI64 (i64ToU64 a <<< UInt64.ofNat k)
def i64Sar    (a : Int) (k : Nat) : Int := a / (2 ^ k : Int)

/-- Exact formal model of `irb_fold_consts` (`ir_build.zed:164-196`). -/
def irbFoldBinOp (op : ConstBinOp) (c0 c1 : Int) : Option Int :=
  let sm := irbSmall c0 && irbSmall c1
  let nb := irbNonBi c0 && irbNonBi c1
  match op with
  | .add => if sm then some (c0 + c1) else none
  | .sub => if sm then some (c0 - c1) else none
  | .mul => if sm then some (c0 * c1) else none
  | .div => if sm && decide (0 ≤ c0 ∧ 0 < c1) then some (c0 / c1) else none
  | .mod => if sm && decide (0 ≤ c0 ∧ 0 < c1) then some (c0 % c1) else none
  | .band =>
    if nb then
      let r := i64BitAnd c0 c1
      if irbNonBi r then some r else none
    else none
  | .bor =>
    if nb then
      let r := i64BitOr c0 c1
      if irbNonBi r then some r else none
    else none
  | .bxor =>
    if nb then
      let r := i64BitXor c0 c1
      if irbNonBi r then some r else none
    else none
  | .shl =>
    if irbSmall c0 && decide (0 ≤ c1 ∧ c1 ≤ 30) then
      let r := i64Shl c0 (Int.toNat c1)
      if irbNonBi r then some r else none
    else none
  | .sar =>
    if irbNonBi c0 && decide (0 ≤ c1 ∧ c1 < 63) then
      let r := i64Sar c0 (Int.toNat c1)
      if irbNonBi r then some r else none
    else none

/-- Lowered Stage 1 IR constant-materialization instruction. -/
inductive LoweredConst where
  | rawConstI64 : UInt64 → LoweredConst
  | callBiFromI64 : Int → LoweredConst
  deriving DecidableEq, Repr

/-- C1-sanitized constant lowering: boxes via `s1_bi_from_i64` whenever `hasBiTag` holds. -/
def lowerConstSanitized (z : Int) : LoweredConst :=
  let w := i64ToU64 z
  if hasBiTag w then .callBiFromI64 z else .rawConstI64 w

/-- Pre-C1 buggy unsanitized constant lowering: emits raw `IR_CONST_I64` unconditionally. -/
def lowerConstUnsanitized (z : Int) : LoweredConst :=
  .rawConstI64 (i64ToU64 z)

/-- Executes a lowered constant-materialization instruction against `RtState`. -/
def execLoweredConst (s : RtState) : LoweredConst → RtState × UInt64
  | .rawConstI64 w   => (s, w)
  | .callBiFromI64 z => biFromI64 s z

/-- Theorem 26: `irb_small` arithmetic (`add`, `sub`, `mul`) stays within `[-2^61, 2^61]` and
    therefore NEVER enters the 40-bit BigInt handle prefix. -/
theorem irbFoldBinOp_small_mul_non_bi {c0 c1 : Int}
    (h0 : irbSmall c0 = true) (h1 : irbSmall c1 = true) :
    hasBiTag (i64ToU64 (c0 * c1)) = false := by
  unfold irbSmall SAFE_SMALL_MAX at h0 h1
  rw [decide_eq_true_eq] at h0 h1
  have hAbs0 : c0.natAbs ≤ 1073741823 := by omega
  have hAbs1 : c1.natAbs ≤ 1073741823 := by omega
  have hProd : (c0 * c1).natAbs ≤ 1073741823 * 1073741823 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hAbs0 hAbs1
  exact bounded_61_no_bi_tag (by omega) (by omega)

/-- Theorem 27 (Constant-Folder Prefix Disjointness): Every value `r` returned by
    `irbFoldBinOp` across all 10 folded opcodes satisfies `hasBiTag (i64ToU64 r) = false`. -/
theorem irbFoldBinOp_result_non_bi (op : ConstBinOp) (c0 c1 r : Int)
    (hFold : irbFoldBinOp op c0 c1 = some r) :
    hasBiTag (i64ToU64 r) = false := by
  cases op with
  | add =>
    unfold irbFoldBinOp at hFold
    dsimp only at hFold
    split at hFold
    · rename_i hSm
      simp only [Option.some.injEq] at hFold
      subst hFold
      simp only [Bool.and_eq_true] at hSm
      have h0 := hSm.1; have h1 := hSm.2
      unfold irbSmall SAFE_SMALL_MAX at h0 h1
      rw [decide_eq_true_eq] at h0 h1
      exact bounded_61_no_bi_tag (by omega) (by omega)
    · cases hFold
  | sub =>
    unfold irbFoldBinOp at hFold
    dsimp only at hFold
    split at hFold
    · rename_i hSm
      simp only [Option.some.injEq] at hFold
      subst hFold
      simp only [Bool.and_eq_true] at hSm
      have h0 := hSm.1; have h1 := hSm.2
      unfold irbSmall SAFE_SMALL_MAX at h0 h1
      rw [decide_eq_true_eq] at h0 h1
      exact bounded_61_no_bi_tag (by omega) (by omega)
    · cases hFold
  | mul =>
    unfold irbFoldBinOp at hFold
    dsimp only at hFold
    split at hFold
    · rename_i hSm
      simp only [Option.some.injEq] at hFold
      subst hFold
      simp only [Bool.and_eq_true] at hSm
      exact irbFoldBinOp_small_mul_non_bi hSm.1 hSm.2
    · cases hFold
  | div =>
    unfold irbFoldBinOp at hFold
    dsimp only at hFold
    split at hFold
    · rename_i hCond
      simp only [Option.some.injEq] at hFold
      subst hFold
      simp only [Bool.and_eq_true] at hCond
      have h0 := hCond.1.1; have h1 := hCond.1.2; have h2 := hCond.2
      unfold irbSmall SAFE_SMALL_MAX at h0 h1
      rw [decide_eq_true_eq] at h0 h1 h2
      have hDivNonneg : 0 ≤ c0 / c1 := Int.ediv_nonneg h2.1 (by omega)
      have hDivLe : c0 / c1 ≤ c0 := Int.ediv_le_self c1 h2.1
      exact bounded_61_no_bi_tag (by omega) (by omega)
    · cases hFold
  | mod =>
    unfold irbFoldBinOp at hFold
    dsimp only at hFold
    split at hFold
    · rename_i hCond
      simp only [Option.some.injEq] at hFold
      subst hFold
      simp only [Bool.and_eq_true] at hCond
      have h0 := hCond.1.1; have h1 := hCond.1.2; have h2 := hCond.2
      unfold irbSmall SAFE_SMALL_MAX at h0 h1
      rw [decide_eq_true_eq] at h0 h1 h2
      have hModNonneg : 0 ≤ c0 % c1 := Int.emod_nonneg c0 (by omega)
      have hModLt : c0 % c1 < c1 := Int.emod_lt_of_pos c0 h2.2
      exact bounded_61_no_bi_tag (by omega) (by omega)
    · cases hFold
  | band =>
    unfold irbFoldBinOp at hFold
    dsimp only at hFold
    split at hFold
    · split at hFold
      · rename_i _ hNb
        simp only [Option.some.injEq] at hFold
        subst hFold
        unfold irbNonBi at hNb
        simpa using hNb
      · cases hFold
    · cases hFold
  | bor =>
    unfold irbFoldBinOp at hFold
    dsimp only at hFold
    split at hFold
    · split at hFold
      · rename_i _ hNb
        simp only [Option.some.injEq] at hFold
        subst hFold
        unfold irbNonBi at hNb
        simpa using hNb
      · cases hFold
    · cases hFold
  | bxor =>
    unfold irbFoldBinOp at hFold
    dsimp only at hFold
    split at hFold
    · split at hFold
      · rename_i _ hNb
        simp only [Option.some.injEq] at hFold
        subst hFold
        unfold irbNonBi at hNb
        simpa using hNb
      · cases hFold
    · cases hFold
  | shl =>
    unfold irbFoldBinOp at hFold
    dsimp only at hFold
    split at hFold
    · split at hFold
      · rename_i _ hNb
        simp only [Option.some.injEq] at hFold
        subst hFold
        unfold irbNonBi at hNb
        simpa using hNb
      · cases hFold
    · cases hFold
  | sar =>
    unfold irbFoldBinOp at hFold
    dsimp only at hFold
    split at hFold
    · split at hFold
      · rename_i _ hNb
        simp only [Option.some.injEq] at hFold
        subst hFold
        unfold irbNonBi at hNb
        simpa using hNb
      · cases hFold
    · cases hFold

/-- Theorem 28: `lowerConstSanitized` never emits a `rawConstI64` whose bit pattern matches
    the 40-bit BigInt prefix. -/
theorem lowerConstSanitized_raw_disjoint (z : Int) (w : UInt64)
    (hRaw : lowerConstSanitized z = .rawConstI64 w) :
    hasBiTag w = false := by
  unfold lowerConstSanitized at hRaw
  cases hTag : hasBiTag (i64ToU64 z)
  · simp only [hTag, Bool.false_eq_true, ↓reduceIte, LoweredConst.rawConstI64.injEq] at hRaw
    subst hRaw
    exact hTag
  · simp [hTag] at hRaw

/-- Theorem 29: Executing `lowerConstSanitized z` coincides identically with `biSanitizeI64 s z`. -/
theorem execLoweredConst_sanitized_eq (s : RtState) (z : Int) :
    execLoweredConst s (lowerConstSanitized z) = biSanitizeI64 s z := by
  unfold lowerConstSanitized biSanitizeI64
  cases hTag : hasBiTag (i64ToU64 z) <;> simp [hTag, execLoweredConst]

/-- Theorem 30 (End-to-End Lowering Soundness): For any 64-bit literal or constant-folded
    value `z`, executing `lowerConstSanitized z` and then dropping the result preserves
    exact value, prevents slot forgery against every live BigInt `big`, prevents accidental
    RC-drop UAF even under `strictMode = true`, and preserves `liveCount`. -/
theorem lowerConstSanitized_end_to_end_safe {s : RtState} {z : Int}
    (hWf : WellFormedRt s) (hNoFault : s.fault = none)
    (hCap : s.nextSlot ≤ S1_BI_SLOT_MAX.toNat) (hI64 : isI64 z)
    {sl : Nat} {big : BigIntObj} (hLive : s.slots sl = .live big) :
    let res := execLoweredConst s (lowerConstSanitized z)
    let sAfter := intDrop res.1 res.2
    biDenote res.1 res.2 = z ∧
    res.2 ≠ packHandle sl ∧
    sAfter.fault = none ∧
    sAfter.slots sl = .live big ∧
    biDenote sAfter (packHandle sl) = big.val ∧
    liveCount sAfter = liveCount s := by
  dsimp only
  rw [execLoweredConst_sanitized_eq]
  have hDen := biSanitizeI64_denote_exact hWf hNoFault hCap hI64
  have hNoForge := biSanitizeI64_no_slot_forgery z hWf hNoFault hCap hLive
  have ⟨hFlt, _, hPres, hCnt⟩ := biSanitizeI64_drop_preserves_existing z hWf hNoFault hCap
  have ⟨hV, hLt, hS, hM, _⟩ := hWf.live_valid sl big hLive
  have hSlotStill : (intDrop (biSanitizeI64 s z).1 (biSanitizeI64 s z).2).slots sl = .live big := by
    rw [hPres sl hLt, hLive]
  have hBigDen : biDenote (intDrop (biSanitizeI64 s z).1 (biSanitizeI64 s z).2) (packHandle sl) =
      big.val := by
    unfold biDenote biLookup
    rw [packHandle_hasBiTag sl, extractSlot_packHandle sl hV.2]
    have hNe0 : (sl == 0) = false := beq_false_of_ne (Nat.ne_of_gt hV.1)
    simp [hNe0, hSlotStill, hS, hM]
  exact ⟨hDen, hNoForge, hFlt, hSlotStill, hBigDen, hCnt⟩

/-! ## Part 5: Constructive Negative-Control Counterexamples (Pre-C1 Forgery & UAF) -/

/-- Live BigInt value `INT64_MAX + 10 = 9223372036854775817` (from `audit_rt_shim_c1` test). -/
def C1_LIVE_BIG_VAL : Int := 9223372036854775817

/-- Adversarial integer literal `0x5A45444249000001 = 6504680288289816577` colliding with slot 1. -/
def C1_FORGED_LIT : Int := 6504680288289816577

/-- Strict-mode runtime state with `C1_LIVE_BIG_VAL` allocated in slot 1 (`rc = 1`). -/
def c1InitState : RtState :=
  (biFromI64 (RtState.empty true) C1_LIVE_BIG_VAL).1

/-- Handle of the live BigInt in slot 1 (`0x5A45444249000001`). -/
def c1BigHandle : UInt64 :=
  (biFromI64 (RtState.empty true) C1_LIVE_BIG_VAL).2

/-- Theorem 31 (Negative Control 1 — Plain-Int vs. Live-BigInt Slot Forgery):
    Without C1 sanitization, emitting literal `6504680288289816577` (`0x5A45444249000001`)
    produces the exact bit pattern of live slot-1 handle `c1BigHandle`, so `biDenote`
    corrupts the literal's value into `9223372036854775817`! -/
theorem neg_control_unsanitized_literal_slot_forgery :
    let res := execLoweredConst c1InitState (lowerConstUnsanitized C1_FORGED_LIT)
    res.2 = c1BigHandle ∧
    biDenote res.1 res.2 = C1_LIVE_BIG_VAL ∧
    biDenote res.1 res.2 ≠ C1_FORGED_LIT := by
  decide

/-- Theorem 32 (Negative Control 2 — Accidental RC-Drop UAF on Live BigInt):
    Without C1 sanitization, dropping the unsanitized literal `6504680288289816577` frees
    live slot 1 (`slots 1 = .freed`, `liveCount = 0`), causing a strict-mode UAF trap
    (`some (.uafLookup 1)`) when the live BigInt `big` is subsequently accessed! -/
theorem neg_control_unsanitized_literal_rc_drop_uaf :
    let res := execLoweredConst c1InitState (lowerConstUnsanitized C1_FORGED_LIT)
    let sAfterDrop := intDrop res.1 res.2
    let lookupAfter := biLookupStrict sAfterDrop c1BigHandle
    sAfterDrop.slots 1 = .freed ∧
    liveCount sAfterDrop = 0 ∧
    lookupAfter.1.fault = some (.uafLookup 1) ∧
    lookupAfter.2 = none := by
  decide

/-- Theorem 33 (Negative Control 3 — Unchecked Bitwise Constant Folding Forges Slot 1,
    While `irbFoldBinOp` Rejects It):
    Unchecked folding of `0x5A45444249000000 ||| 1` produces `0x5A45444249000001` with
    `hasBiTag = true`, whereas `irbFoldBinOp .bor` safely returns `none`. -/
theorem neg_control_unchecked_bor_fold_forges_slot1 :
    let rawFold := i64BitOr 6504680288289816576 1
    rawFold = C1_FORGED_LIT ∧
    hasBiTag (i64ToU64 rawFold) = true ∧
    irbFoldBinOp .bor 6504680288289816576 1 = none := by
  decide

/-- Theorem 34 (Negative Control 4 — Dangling Freed-Slot Strict Trap on Unsanitized Drop):
    Even after slot 1 has been legitimately freed, dropping an unsanitized literal
    `6504680288289816577` triggers a spurious strict-mode UAF drop trap (`some (.uafDrop 1)`). -/
theorem neg_control_unsanitized_freed_slot_strict_trap :
    let sFreed := intDrop c1InitState c1BigHandle
    let res := execLoweredConst sFreed (lowerConstUnsanitized C1_FORGED_LIT)
    let sAfter := intDrop res.1 res.2
    sFreed.fault = none ∧
    sAfter.fault = some (.uafDrop 1) := by
  decide

/-- Theorem 35 (Positive Witness on Exact Same State):
    On the exact same `c1InitState` (`big = INT64_MAX + 10` live in slot 1, `strictMode = true`),
    `lowerConstSanitized C1_FORGED_LIT` boxes into fresh slot 2 (`0x5A45444249000002 ≠ c1BigHandle`),
    denotes `6504680288289816577` exactly, and after `intDrop` of slot 2, `c1BigHandle` remains
    live with `rc = 1`, `val = 9223372036854775817`, `liveCount = 1`, and zero UAF! -/
theorem pos_witness_sanitized_literal_safe_same_state :
    let res := execLoweredConst c1InitState (lowerConstSanitized C1_FORGED_LIT)
    let sAfterDrop := intDrop res.1 res.2
    let lookupBig := biLookupStrict sAfterDrop c1BigHandle
    res.2 = packHandle 2 ∧
    res.2 ≠ c1BigHandle ∧
    biDenote res.1 res.2 = C1_FORGED_LIT ∧
    sAfterDrop.fault = none ∧
    liveCount sAfterDrop = 1 ∧
    lookupBig.1.fault = none ∧
    (lookupBig.2.map BigIntObj.val) = some C1_LIVE_BIG_VAL ∧
    (lookupBig.2.map BigIntObj.rc) = some 1 := by
  decide

/-! ## Part 6: Master Soundness Theorem -/

/-- Theorem 36 (Stage 1 C1 Master Soundness Theorem):
    Synthesizes 40-bit BigInt handle prefix disjointness, constant-folding tag safety,
    `s1_bi_from_i64` sanitization value/anti-forgery/anti-UAF preservation, and the
    constructive negative-control & positive-witness proofs. -/
theorem stage1_c1_bigint_literal_tag_sanitize_master_sound :
    (∀ (w : UInt64) (sl : Nat), hasBiTag w = false → w ≠ packHandle sl) ∧
    (∀ (op : ConstBinOp) (c0 c1 r : Int),
      irbFoldBinOp op c0 c1 = some r → hasBiTag (i64ToU64 r) = false) ∧
    (∀ (s : RtState) (z : Int) (sl : Nat) (big : BigIntObj),
      WellFormedRt s →
      s.fault = none →
      s.nextSlot ≤ S1_BI_SLOT_MAX.toNat →
      isI64 z →
      s.slots sl = .live big →
      let res := execLoweredConst s (lowerConstSanitized z)
      let sAfter := intDrop res.1 res.2
      biDenote res.1 res.2 = z ∧
      res.2 ≠ packHandle sl ∧
      sAfter.fault = none ∧
      sAfter.slots sl = .live big ∧
      biDenote sAfter (packHandle sl) = big.val ∧
      liveCount sAfter = liveCount s) ∧
    (let res := execLoweredConst c1InitState (lowerConstUnsanitized C1_FORGED_LIT)
     res.2 = c1BigHandle ∧
     biDenote res.1 res.2 ≠ C1_FORGED_LIT ∧
     (biLookupStrict (intDrop res.1 res.2) c1BigHandle).1.fault = some (.uafLookup 1)) ∧
    (let res := execLoweredConst c1InitState (lowerConstSanitized C1_FORGED_LIT)
     let sAfter := intDrop res.1 res.2
     res.2 ≠ c1BigHandle ∧
     biDenote res.1 res.2 = C1_FORGED_LIT ∧
     sAfter.fault = none ∧
     (biLookupStrict sAfter c1BigHandle).1.fault = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w sl hPlain
    exact plain_word_disjoint_from_handle w sl hPlain
  · intro op c0 c1 r hFold
    exact irbFoldBinOp_result_non_bi op c0 c1 r hFold
  · intro s z sl big hWf hNoFlt hCap hI64 hLive
    exact lowerConstSanitized_end_to_end_safe hWf hNoFlt hCap hI64 hLive
  · have h1 := neg_control_unsanitized_literal_slot_forgery
    have h2 := neg_control_unsanitized_literal_rc_drop_uaf
    exact ⟨h1.1, h1.2.2, h2.2.2.1⟩
  · have h3 := pos_witness_sanitized_literal_safe_same_state
    exact ⟨h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.2.1⟩

end ZedVerify.Stage1C1BigIntLiteralTagSanitizeSound

#print axioms ZedVerify.Stage1C1BigIntLiteralTagSanitizeSound.hasBiTag_iff_inReservedRange
#print axioms ZedVerify.Stage1C1BigIntLiteralTagSanitizeSound.packHandle_hasBiTag
#print axioms ZedVerify.Stage1C1BigIntLiteralTagSanitizeSound.extractSlot_packHandle
#print axioms ZedVerify.Stage1C1BigIntLiteralTagSanitizeSound.packHandle_injective
#print axioms ZedVerify.Stage1C1BigIntLiteralTagSanitizeSound.plain_word_disjoint_from_handle
#print axioms ZedVerify.Stage1C1BigIntLiteralTagSanitizeSound.u64ToI64_i64ToU64
#print axioms ZedVerify.Stage1C1BigIntLiteralTagSanitizeSound.neg_i64_no_bi_tag
#print axioms ZedVerify.Stage1C1BigIntLiteralTagSanitizeSound.bounded_61_no_bi_tag
#print axioms ZedVerify.Stage1C1BigIntLiteralTagSanitizeSound.biFromI64_preserves_wf
#print axioms ZedVerify.Stage1C1BigIntLiteralTagSanitizeSound.biFromI64_fresh_disjoint
#print axioms ZedVerify.Stage1C1BigIntLiteralTagSanitizeSound.biSanitizeI64_denote_exact
#print axioms ZedVerify.Stage1C1BigIntLiteralTagSanitizeSound.biSanitizeI64_no_slot_forgery
#print axioms ZedVerify.Stage1C1BigIntLiteralTagSanitizeSound.biSanitizeI64_drop_preserves_existing
#print axioms ZedVerify.Stage1C1BigIntLiteralTagSanitizeSound.biSanitizeI64_dup_drop_roundtrip
#print axioms ZedVerify.Stage1C1BigIntLiteralTagSanitizeSound.irbFoldBinOp_result_non_bi
#print axioms ZedVerify.Stage1C1BigIntLiteralTagSanitizeSound.lowerConstSanitized_end_to_end_safe
#print axioms ZedVerify.Stage1C1BigIntLiteralTagSanitizeSound.neg_control_unsanitized_literal_slot_forgery
#print axioms ZedVerify.Stage1C1BigIntLiteralTagSanitizeSound.neg_control_unsanitized_literal_rc_drop_uaf
#print axioms ZedVerify.Stage1C1BigIntLiteralTagSanitizeSound.neg_control_unchecked_bor_fold_forges_slot1
#print axioms ZedVerify.Stage1C1BigIntLiteralTagSanitizeSound.neg_control_unsanitized_freed_slot_strict_trap
#print axioms ZedVerify.Stage1C1BigIntLiteralTagSanitizeSound.pos_witness_sanitized_literal_safe_same_state
#print axioms ZedVerify.Stage1C1BigIntLiteralTagSanitizeSound.stage1_c1_bigint_literal_tag_sanitize_master_sound
