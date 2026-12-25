/-
  Runtime Shim Soundness: C1 Disjoint BigInt Handle Space, C2 Exact RC Bitmask
  Slot Classification, C7 ASCII-Only O(1) String Indexing/Slicing Equivalence,
  and T12 Overflow-Safe Window Boundary Arithmetic.

  Standalone zero-trust Lean 4 proofs mirroring `zed/selfhost/stage1_driver/rt_shim.c`
  audit fixes C1, C2, C7, and T12.
-/

namespace ZedVerify.RtShimBigIntTagAndAsciiStrSound

/-!
================================================================================
SECTION 1: C1 Disjoint BigInt Handle Space
Mirrors `S1_BI_TAG_MASK`, `S1_BI_TAG_VAL`, `S1_BI_GEN_SHIFT`, `S1_BI_GEN_MASK`,
`S1_BI_SLOT_MAX`, `s1_bi_pack_handle`, `s1_val_has_bi_tag`, `s1_bi_next_gen`,
`s1_bi_sanitize_i64`, and `s1_bi_lookup` in `rt_shim.c`.
================================================================================
-/

def BI_TAG_MASK  : UInt64 := 0xFFFFFFFFFF000000
def BI_TAG_VAL   : UInt64 := 0x5A45444249000000
def BI_GEN_SHIFT : UInt64 := 18
def BI_GEN_MASK  : UInt64 := 0x3F
def BI_SLOT_MAX  : UInt64 := 0x0003FFFF

/-- High 40-bit tag check matching `s1_val_has_bi_tag`. -/
def hasBiTag (w : UInt64) : Bool :=
  (w &&& BI_TAG_MASK) == BI_TAG_VAL

/-- Pack 6-bit generation and 18-bit slot index into a 64-bit BigInt handle,
    matching `s1_bi_pack_handle`. -/
def packHandle (gen sl : UInt64) : UInt64 :=
  BI_TAG_VAL ||| ((gen &&& BI_GEN_MASK) <<< BI_GEN_SHIFT) ||| (sl &&& BI_SLOT_MAX)

/-- Extract the 6-bit generation field from a 64-bit word. -/
def extractGen (w : UInt64) : UInt64 :=
  (w >>> BI_GEN_SHIFT) &&& BI_GEN_MASK

/-- Extract the 18-bit slot index field from a 64-bit word. -/
def extractSlot (w : UInt64) : UInt64 :=
  w &&& BI_SLOT_MAX

/-- Valid non-zero generation and slot bounds: `gen ∈ [1..63]`, `sl ∈ [1..262143]`. -/
def ValidHandleParts (gen sl : UInt64) : Prop :=
  1 ≤ gen ∧ gen ≤ BI_GEN_MASK ∧ 1 ≤ sl ∧ sl ≤ BI_SLOT_MAX

/-- Decoded runtime discrimination between an inline small integer and a heap
    BigInt handle. -/
inductive DecodedIntWord where
  | smallInt (raw : UInt64)
  | bigHandle (gen sl : UInt64)
  deriving DecidableEq, Repr

/-- Runtime tag decoder matching the fast-path discrimination in `s1_bi_lookup`. -/
def decodeWord (w : UInt64) : DecodedIntWord :=
  if hasBiTag w && (extractGen w != 0) && (extractSlot w != 0) then
    .bigHandle (extractGen w) (extractSlot w)
  else
    .smallInt w

/-- Generation advancement matching `s1_bi_next_gen`. -/
def nextGen (prev : UInt64) : UInt64 :=
  if prev == 0 then 0x2A
  else if prev ≥ BI_GEN_MASK then 1
  else prev + 1

private theorem bi_tag_mask_bit :
    ∀ i : Fin 64, (BI_TAG_MASK.toBitVec)[i.val] = decide (24 ≤ i.val) := by
  decide

private theorem bi_tag_val_lo_zero :
    ∀ i : Fin 64, i.val < 24 → (BI_TAG_VAL.toBitVec)[i.val] = false := by
  decide

private theorem bi_gen_mask_bit :
    ∀ i : Fin 64, (BI_GEN_MASK.toBitVec)[i.val] = decide (i.val < 6) := by
  decide

private theorem bi_slot_max_bit :
    ∀ i : Fin 64, (BI_SLOT_MAX.toBitVec)[i.val] = decide (i.val < 18) := by
  decide

private theorem bitvec_getElem_false_of_lt_pow {x : UInt64} {k i : Nat}
    (hi : i < 64) (hk : k ≤ i) (hx : x.toNat < 2 ^ k) :
    (x.toBitVec)[i] = false := by
  rw [BitVec.getElem_eq_testBit_toNat]
  apply Nat.testBit_lt_two_pow
  have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hk
  exact Nat.lt_of_lt_of_le hx hpow

/-- C1 Theorem 1: Every packed BigInt handle satisfies `hasBiTag = true`. -/
theorem packHandle_hasBiTag (gen sl : UInt64) :
    hasBiTag (packHandle gen sl) = true := by
  unfold hasBiTag packHandle
  apply beq_iff_eq.mpr
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    BitVec.getElem_and, BitVec.getElem_or]
  have hsh : ((gen.toBitVec &&& BI_GEN_MASK.toBitVec) <<< (BI_GEN_SHIFT.toBitVec % 64))[i] =
      ((gen.toBitVec &&& BI_GEN_MASK.toBitVec) <<< (18 : Nat))[i] := rfl
  rw [hsh, BitVec.getElem_shiftLeft]
  have hmask := bi_tag_mask_bit ⟨i, hi⟩
  have hslot := bi_slot_max_bit ⟨i, hi⟩
  dsimp only at hmask hslot
  rw [hmask, hslot]
  by_cases h24 : 24 ≤ i
  · have hnot18 : ¬ (i < 18) := by omega
    have hgen_sub : i - 18 < 64 := by omega
    have hgmask := bi_gen_mask_bit ⟨i - 18, hgen_sub⟩
    dsimp only at hgmask
    have hnot6 : ¬ (i - 18 < 6) := by omega
    simp [h24, hnot18, hgmask, hnot6]
  · have hlt24 : i < 24 := by omega
    have hlo := bi_tag_val_lo_zero ⟨i, hi⟩ hlt24
    simp [h24, hlo]

/-- C1 Theorem 2: `extractGen` recovers `gen` for any `gen ≤ BI_GEN_MASK`. -/
theorem packHandle_extractGen (gen sl : UInt64) (hgen : gen ≤ BI_GEN_MASK) :
    extractGen (packHandle gen sl) = gen := by
  unfold extractGen packHandle
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, BitVec.getElem_and]
  have hshr : ((BI_TAG_VAL.toBitVec ||| (gen.toBitVec &&& BI_GEN_MASK.toBitVec) <<< (BI_GEN_SHIFT.toBitVec % 64) |||
      sl.toBitVec &&& BI_SLOT_MAX.toBitVec) >>> (BI_GEN_SHIFT.toBitVec % 64))[i] =
      ((BI_TAG_VAL.toBitVec ||| (gen.toBitVec &&& BI_GEN_MASK.toBitVec) <<< (18 : Nat) |||
      sl.toBitVec &&& BI_SLOT_MAX.toBitVec) >>> (18 : Nat))[i] := rfl
  rw [hshr, BitVec.getElem_ushiftRight]
  have hgmask := bi_gen_mask_bit ⟨i, hi⟩
  dsimp only at hgmask
  rw [hgmask]
  by_cases h6 : i < 6
  · have h18i : 18 + i < 64 := by omega
    rw [BitVec.getLsbD_eq_getElem h18i]
    simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft]
    have htag := bi_tag_val_lo_zero ⟨18 + i, h18i⟩ (by dsimp; omega)
    have hslot := bi_slot_max_bit ⟨18 + i, h18i⟩
    dsimp only at htag hslot
    have hnot18 : ¬ (18 + i < 18) := by omega
    have hsub : 18 + i - 18 = i := by omega
    simp [h6, htag, hslot, hnot18, hsub, hgmask]
  · have hlt : gen.toNat < 2 ^ 6 := by
      have hle : gen.toNat ≤ BI_GEN_MASK.toNat := hgen
      have hval : BI_GEN_MASK.toNat = 63 := by decide
      omega
    have hzero := bitvec_getElem_false_of_lt_pow hi (by omega) hlt
    simp [h6, hzero]

/-- C1 Theorem 3: `extractSlot` recovers `sl` for any `sl ≤ BI_SLOT_MAX`. -/
theorem packHandle_extractSlot (gen sl : UInt64) (hsl : sl ≤ BI_SLOT_MAX) :
    extractSlot (packHandle gen sl) = sl := by
  unfold extractSlot packHandle
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    BitVec.getElem_and, BitVec.getElem_or]
  have hsh : ((gen.toBitVec &&& BI_GEN_MASK.toBitVec) <<< (BI_GEN_SHIFT.toBitVec % 64))[i] =
      ((gen.toBitVec &&& BI_GEN_MASK.toBitVec) <<< (18 : Nat))[i] := rfl
  rw [hsh, BitVec.getElem_shiftLeft]
  have hslot := bi_slot_max_bit ⟨i, hi⟩
  dsimp only at hslot
  rw [hslot]
  by_cases h18 : i < 18
  · have htag := bi_tag_val_lo_zero ⟨i, hi⟩ (by dsimp; omega)
    simp [h18, htag]
  · have hlt : sl.toNat < 2 ^ 18 := by
      have hle : sl.toNat ≤ BI_SLOT_MAX.toNat := hsl
      have hval : BI_SLOT_MAX.toNat = 262143 := by decide
      omega
    have hzero := bitvec_getElem_false_of_lt_pow hi (by omega) hlt
    simp [h18, hzero]

/-- C1 Theorem 4: `packHandle` is injective on valid `(gen, sl)` pairs. -/
theorem packHandle_injective (g1 s1 g2 s2 : UInt64)
    (h1 : ValidHandleParts g1 s1) (h2 : ValidHandleParts g2 s2)
    (heq : packHandle g1 s1 = packHandle g2 s2) :
    g1 = g2 ∧ s1 = s2 := by
  have hg : g1 = g2 := by
    have h1g := packHandle_extractGen g1 s1 h1.2.1
    have h2g := packHandle_extractGen g2 s2 h2.2.1
    rw [← h1g, ← h2g, heq]
  have hs : s1 = s2 := by
    have h1s := packHandle_extractSlot g1 s1 h1.2.2.2
    have h2s := packHandle_extractSlot g2 s2 h2.2.2.2
    rw [← h1s, ← h2s, heq]
  exact ⟨hg, hs⟩

/-- C1 Theorem 5: Decoding any valid packed BigInt handle yields `.bigHandle gen sl`. -/
theorem decodeWord_packHandle (gen sl : UInt64) (hv : ValidHandleParts gen sl) :
    decodeWord (packHandle gen sl) = .bigHandle gen sl := by
  unfold decodeWord
  have htag := packHandle_hasBiTag gen sl
  have hgen := packHandle_extractGen gen sl hv.2.1
  have hsl  := packHandle_extractSlot gen sl hv.2.2.2
  have hgne : gen ≠ 0 := by
    intro h0
    have h1 := hv.1
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hsne : sl ≠ 0 := by
    intro h0
    have h1 := hv.2.2.1
    rw [h0] at h1
    exact absurd h1 (by decide)
  simp [htag, hgen, hsl, hgne, hsne]

/-- C1 Theorem 6: Decoding any untagged small-int word yields `.smallInt n`. -/
theorem decodeWord_small (n : UInt64) (hno : hasBiTag n = false) :
    decodeWord n = .smallInt n := by
  unfold decodeWord
  simp [hno]

/-- C1 Theorem 7 (Main Disjointness): No valid heap BigInt handle can ever
    collide with an inline small-int value (`decodeWord n ≠ decodeWord (packHandle gen sl)`
    and raw words are distinct). -/
theorem c1_disjoint_small_and_bigint_handle (n gen sl : UInt64)
    (hsmall : hasBiTag n = false) (hbig : ValidHandleParts gen sl) :
    decodeWord n ≠ decodeWord (packHandle gen sl) ∧ n ≠ packHandle gen sl := by
  have hds := decodeWord_small n hsmall
  have hdb := decodeWord_packHandle gen sl hbig
  constructor
  · rw [hds, hdb]
    intro h
    cases h
  · intro heq
    rw [heq] at hsmall
    rw [packHandle_hasBiTag] at hsmall
    cases hsmall

/-- C1 Theorem 8 (Sanitization Soundness): Mirroring `s1_bi_sanitize_i64`,
    encoding any 64-bit integer `n` either leaves it inline when `hasBiTag n = false`
    or boxes it into a fresh valid handle `(genBox, slBox)` disjoint from any
    existing handle `(genLive, slLive)` with `(genBox, slBox) ≠ (genLive, slLive)`. -/
def sanitizeEncode (n genBox slBox : UInt64) : UInt64 :=
  if hasBiTag n then packHandle genBox slBox else n

theorem c1_sanitized_i64_disjoint_from_live_handle
    (n genBox slBox genLive slLive : UInt64)
    (hbox : ValidHandleParts genBox slBox)
    (hlive : ValidHandleParts genLive slLive)
    (hfresh : genBox ≠ genLive ∨ slBox ≠ slLive) :
    decodeWord (sanitizeEncode n genBox slBox) ≠ decodeWord (packHandle genLive slLive) := by
  unfold sanitizeEncode
  cases htag : hasBiTag n with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (c1_disjoint_small_and_bigint_handle n genLive slLive htag hlive).1
  | true =>
    simp only [↓reduceIte]
    rw [decodeWord_packHandle genBox slBox hbox, decodeWord_packHandle genLive slLive hlive]
    intro h
    injection h with hg hs
    cases hfresh with
    | inl hne => exact hne hg
    | inr hne => exact hne hs

/-- C1 Theorem 9 (Generation Cycling): `nextGen` always stays in `[1..63]` and
    never repeats the previous valid generation (preventing immediate ABA reuse). -/
theorem c1_nextGen_valid_and_distinct (prev : UInt64) :
    1 ≤ nextGen prev ∧ nextGen prev ≤ BI_GEN_MASK ∧
    (1 ≤ prev ∧ prev ≤ BI_GEN_MASK → nextGen prev ≠ prev) := by
  unfold nextGen BI_GEN_MASK
  by_cases h0 : prev == 0
  · simp only [h0, ↓reduceIte]
    refine ⟨by decide, by decide, ?_⟩
    intro ⟨hp1, _⟩
    have hp0 : prev = 0 := beq_iff_eq.mp h0
    rw [hp0] at hp1
    exact absurd hp1 (by decide)
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases hge : prev ≥ 0x3F
    · simp only [hge, ↓reduceIte]
      refine ⟨by decide, by decide, ?_⟩
      intro ⟨_, _⟩ heq
      have hge_nat : (0x3F : UInt64).toNat ≤ prev.toNat := hge
      have heq_nat : (1 : UInt64).toNat = prev.toNat := congrArg UInt64.toNat heq
      have h1v : (1 : UInt64).toNat = 1 := by decide
      have h63v : (0x3F : UInt64).toNat = 63 := by decide
      omega
    · simp only [hge, ↓reduceIte]
      have hlt_nat : prev.toNat < 63 := by
        have hnot : ¬ ((0x3F : UInt64).toNat ≤ prev.toNat) := hge
        have h63v : (0x3F : UInt64).toNat = 63 := by decide
        omega
      have hadd_nat : (prev + 1).toNat = prev.toNat + 1 := by
        rw [UInt64.toNat_add]
        have h1v : (1 : UInt64).toNat = 1 := by decide
        rw [h1v]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨?_, ?_, ?_⟩
      · change (1 : UInt64).toNat ≤ (prev + 1).toNat
        have h1v : (1 : UInt64).toNat = 1 := by decide
        omega
      · change (prev + 1).toNat ≤ (0x3F : UInt64).toNat
        have h63v : (0x3F : UInt64).toNat = 63 := by decide
        omega
      · intro _ heq
        have heq_nat : (prev + 1).toNat = prev.toNat := congrArg UInt64.toNat heq
        omega

/-- C1 Negative Control: Without `s1_bi_sanitize_i64`, a raw 64-bit integer whose
    top 40 bits equal `BI_TAG_VAL` collides directly with a valid BigInt handle. -/
theorem neg_unsanitized_magic_int_collides :
    let magicInt : UInt64 := 0x5A45444249040001
    decodeWord magicInt = decodeWord (packHandle 1 1) := by
  decide

/-!
================================================================================
SECTION 1b: C2 Exact RC Bitmask Slot Classification
Mirrors `s1_box_slot_is_rc` in `rt_shim.c` (eliminating `serializeText`
pointer-sniffing by consulting exact header/trailer RC bitmasks).
================================================================================
-/

inductive BoxLayout where
  | boxSmall (rcMask : UInt64)
  | boxBig (numWords : Nat) (bitmaskWords : List UInt64)
  deriving DecidableEq, Repr

/-- Exact RC slot classification matching `s1_box_slot_is_rc` in `rt_shim.c`. -/
def boxSlotIsRc (layout : BoxLayout) (fpos : Nat) : Bool :=
  match layout with
  | .boxSmall rcMask =>
    if fpos < 48 then
      ((rcMask >>> UInt64.ofNat fpos) &&& 1) != 0
    else
      false
  | .boxBig numWords bitmaskWords =>
    if fpos < numWords then
      let w := bitmaskWords.getD (fpos / 64) 0
      ((w >>> UInt64.ofNat (fpos % 64)) &&& 1) != 0
    else
      false

/-- C2 Theorem 10: `boxSlotIsRc` is a pure function of box metadata and field
    index — arbitrary integer payloads never alter RC classification, and
    out-of-bounds indices always return `false`. -/
theorem c2_boxSlotIsRc_oob_false (layout : BoxLayout) (fpos : Nat) :
    (match layout with
     | .boxSmall _ => 48 ≤ fpos
     | .boxBig nw _ => nw ≤ fpos) →
    boxSlotIsRc layout fpos = false := by
  cases layout with
  | boxSmall rcMask =>
    intro h
    unfold boxSlotIsRc
    have hnot : ¬ (fpos < 48) := by omega
    simp [hnot]
  | boxBig nw bm =>
    intro h
    unfold boxSlotIsRc
    have hnot : ¬ (fpos < nw) := by omega
    simp [hnot]

/-- C2 Theorem 11: Small-box RC classification agrees with exact bit test. -/
theorem c2_boxSmall_slot_is_rc_iff (rcMask : UInt64) (fpos : Nat) (hf : fpos < 48) :
    boxSlotIsRc (.boxSmall rcMask) fpos = (((rcMask >>> UInt64.ofNat fpos) &&& 1) != 0) := by
  unfold boxSlotIsRc
  simp [hf]

/-!
================================================================================
SECTION 2: C7 ASCII-Only O(1) String Indexing & Slicing Equivalence
Mirrors `s1_bytes_is_ascii`, `s1_str_is_ascii`, `s1_str_char_len`,
`s1_str_char_at`, `s1_str_slice`, and `s1_str_concat` in `rt_shim.c`.
================================================================================
-/

/-- Predicate: every byte in `bs` is a 7-bit ASCII scalar (`b < 128`). -/
def AllAscii (bs : List UInt8) : Prop :=
  ∀ b ∈ bs, b.toNat < 128

/-- Runtime ASCII scan matching `s1_bytes_is_ascii`. -/
def bytesIsAscii (bs : List UInt8) : Bool :=
  bs.all (fun b => b < 128)

/-- UTF-8 leading-byte codepoint width matching `s1_utf8_char_width`. -/
def utf8CharWidth (b : UInt8) : Nat :=
  if b < 0x80 then 1
  else if b < 0xE0 then 2
  else if b < 0xF0 then 3
  else 4

theorem utf8CharWidth_pos (b : UInt8) : 0 < utf8CharWidth b := by
  unfold utf8CharWidth
  split
  · omega
  · split
    · omega
    · split
      · omega
      · omega

theorem utf8CharWidth_of_ascii (b : UInt8) (hb : b.toNat < 128) :
    utf8CharWidth b = 1 := by
  unfold utf8CharWidth
  have hlt : b < 0x80 := hb
  simp [hlt]

/-- Full O(n) UTF-8 codepoint segmentation into byte-slices per Unicode scalar,
    matching the slow-path scan in `s1_str_char_len`, `s1_str_char_at`, and
    `s1_str_slice`. -/
def decodeUtf8Units : List UInt8 → List (List UInt8)
  | [] => []
  | b :: rest =>
    let cw := utf8CharWidth b
    ((b :: rest).take cw) :: decodeUtf8Units ((b :: rest).drop cw)
termination_by bs => bs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  have hpos := utf8CharWidth_pos b
  omega

/-- Full O(n) UTF-8 character count. -/
def utf8CharLen (bs : List UInt8) : Nat :=
  (decodeUtf8Units bs).length

/-- Full O(n) UTF-8 character lookup at codepoint index `i`. -/
def utf8CharAt (bs : List UInt8) (i : Nat) : Option (List UInt8) :=
  (decodeUtf8Units bs)[i]?

/-- Fast O(1) ASCII character lookup: direct byte indexing `bs[i]`. -/
def fastAsciiCharAt (bs : List UInt8) (i : Nat) : Option (List UInt8) :=
  (bs[i]?).map (fun b => [b])

/-- Full O(n) UTF-8 codepoint slice `[lo, hi)`. -/
def utf8Slice (bs : List UInt8) (lo hi : Nat) : List UInt8 :=
  (((decodeUtf8Units bs).drop lo).take (hi - lo)).flatten

/-- Fast O(1) ASCII byte slice `[lo, hi)`. -/
def fastAsciiSlice (bs : List UInt8) (lo hi : Nat) : List UInt8 :=
  (bs.drop lo).take (hi - lo)

/-- Full O(n) UTF-8 Unicode scalar decoding for single-byte and multi-byte units. -/
def decodeUtf8Scalar (unit : List UInt8) : Nat :=
  match unit with
  | [b0] => b0.toNat
  | [b0, b1] => ((b0.toNat &&& 0x1F) <<< 6) ||| (b1.toNat &&& 0x3F)
  | [b0, b1, b2] =>
    ((b0.toNat &&& 0x0F) <<< 12) ||| ((b1.toNat &&& 0x3F) <<< 6) ||| (b2.toNat &&& 0x3F)
  | [b0, b1, b2, b3] =>
    ((b0.toNat &&& 0x07) <<< 18) ||| ((b1.toNat &&& 0x3F) <<< 12) |||
    ((b2.toNat &&& 0x3F) <<< 6) ||| (b3.toNat &&& 0x3F)
  | _ => 0xFFFD

/-- Full O(n) scalar lookup at codepoint index `i`. -/
def utf8ScalarAt (bs : List UInt8) (i : Nat) : Option Nat :=
  (utf8CharAt bs i).map decodeUtf8Scalar

/-- Fast O(1) ASCII scalar lookup: direct byte value `bs[i].toNat`. -/
def fastAsciiScalarAt (bs : List UInt8) (i : Nat) : Option Nat :=
  (bs[i]?).map UInt8.toNat

/-- C7 Theorem 1: Runtime `bytesIsAscii` flag is exact for `AllAscii`. -/
theorem c7_bytesIsAscii_iff_allAscii (bs : List UInt8) :
    bytesIsAscii bs = true ↔ AllAscii bs := by
  unfold bytesIsAscii AllAscii
  rw [List.all_eq_true]
  constructor
  · intro h b hb
    have hlt := h b hb
    exact decide_eq_true_eq.mp hlt
  · intro h b hb
    exact decide_eq_true (h b hb)

/-- C7 Theorem 2 (Core Decomposition): Whenever `AllAscii bs`, full UTF-8
    codepoint segmentation produces exactly one singleton `[b]` per byte. -/
theorem c7_decodeUtf8Units_of_allAscii (bs : List UInt8) (hasc : AllAscii bs) :
    decodeUtf8Units bs = bs.map (fun b => [b]) := by
  induction bs with
  | nil =>
    simp [decodeUtf8Units]
  | cons b rest ih =>
    have hb : b.toNat < 128 := hasc b (by simp)
    have hrest : AllAscii rest := fun x hx => hasc x (by simp [hx])
    rw [decodeUtf8Units]
    rw [utf8CharWidth_of_ascii b hb]
    simp [ih hrest]

/-- C7 Theorem 3: For ASCII strings, O(1) byte length equals full O(n) UTF-8
    character length (`s1_str_char_len` fast path). -/
theorem c7_ascii_charLen_eq_byteLen (bs : List UInt8) (hasc : bytesIsAscii bs = true) :
    utf8CharLen bs = bs.length := by
  have hall := (c7_bytesIsAscii_iff_allAscii bs).mp hasc
  unfold utf8CharLen
  rw [c7_decodeUtf8Units_of_allAscii bs hall]
  simp

/-- C7 Theorem 4 (Main Indexing Equivalence): For ASCII strings, direct O(1)
    byte lookup `bs[i]` produces the exact same UTF-8 character slice as full
    O(n) UTF-8 codepoint indexing (`s1_str_char_at` fast path). -/
theorem c7_ascii_charAt_eq_utf8CharAt (bs : List UInt8) (i : Nat)
    (hasc : bytesIsAscii bs = true) :
    fastAsciiCharAt bs i = utf8CharAt bs i := by
  have hall := (c7_bytesIsAscii_iff_allAscii bs).mp hasc
  unfold fastAsciiCharAt utf8CharAt
  rw [c7_decodeUtf8Units_of_allAscii bs hall]
  simp

/-- C7 Theorem 5 (Main Scalar Equivalence): For ASCII strings, direct O(1)
    byte lookup produces the exact same Unicode scalar value as full O(n) UTF-8
    decoding. -/
theorem c7_ascii_scalarAt_eq_utf8ScalarAt (bs : List UInt8) (i : Nat)
    (hasc : bytesIsAscii bs = true) :
    fastAsciiScalarAt bs i = utf8ScalarAt bs i := by
  unfold fastAsciiScalarAt utf8ScalarAt
  rw [← c7_ascii_charAt_eq_utf8CharAt bs i hasc]
  unfold fastAsciiCharAt
  cases bs[i]? with
  | none => rfl
  | some b => rfl

private theorem flatten_map_singleton (xs : List UInt8) :
    (xs.map (fun b => [b])).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [ih]

/-- C7 Theorem 6 (Main Slicing Equivalence): For ASCII strings, direct O(1)
    byte slicing `bytes[lo..hi]` produces the exact same substring as full O(n)
    UTF-8 codepoint slicing (`s1_str_slice` fast path). -/
theorem c7_ascii_slice_eq_utf8Slice (bs : List UInt8) (lo hi : Nat)
    (hasc : bytesIsAscii bs = true) :
    fastAsciiSlice bs lo hi = utf8Slice bs lo hi := by
  have hall := (c7_bytesIsAscii_iff_allAscii bs).mp hasc
  unfold fastAsciiSlice utf8Slice
  rw [c7_decodeUtf8Units_of_allAscii bs hall]
  rw [← List.map_drop, ← List.map_take, flatten_map_singleton]

/-- C7 Theorem 7 (Flag Propagation): Concatenation and slicing preserve the
    `isAscii` invariant (matching `S1_STR_META_ASCII` propagation in
    `s1_str_concat` and `s1_str_slice`). -/
theorem c7_ascii_preserved_by_concat_and_slice (a b : List UInt8) (lo hi : Nat)
    (ha : bytesIsAscii a = true) (hb : bytesIsAscii b = true) :
    bytesIsAscii (a ++ b) = true ∧ bytesIsAscii (fastAsciiSlice a lo hi) = true := by
  have hA := (c7_bytesIsAscii_iff_allAscii a).mp ha
  have hB := (c7_bytesIsAscii_iff_allAscii b).mp hb
  constructor
  · apply (c7_bytesIsAscii_iff_allAscii (a ++ b)).mpr
    intro x hx
    rw [List.mem_append] at hx
    cases hx with
    | inl hxa => exact hA x hxa
    | inr hxb => exact hB x hxb
  · apply (c7_bytesIsAscii_iff_allAscii (fastAsciiSlice a lo hi)).mpr
    intro x hx
    unfold fastAsciiSlice at hx
    exact hA x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

/-- C7 Negative Control: On non-ASCII UTF-8 bytes ("éa" = `[0xC3, 0xA9, 0x61]`),
    direct O(1) byte indexing at `i = 1` diverges from true UTF-8 indexing. -/
theorem neg_non_ascii_o1_index_diverges :
    let utf8_ea : List UInt8 := [0xC3, 0xA9, 0x61]
    bytesIsAscii utf8_ea = false ∧
    fastAsciiCharAt utf8_ea 1 ≠ utf8CharAt utf8_ea 1 := by
  constructor
  · decide
  · have hfast : fastAsciiCharAt [0xC3, 0xA9, 0x61] 1 = some [0xA9] := rfl
    have hutf8 : utf8CharAt [0xC3, 0xA9, 0x61] 1 = some [0x61] := by
      unfold utf8CharAt
      rw [decodeUtf8Units]
      have hw1 : utf8CharWidth 0xC3 = 2 := by decide
      rw [hw1]
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
      rw [decodeUtf8Units]
      have hw2 : utf8CharWidth 0x61 = 1 := by decide
      rw [hw2]
      simp [decodeUtf8Units]
    rw [hfast, hutf8]
    decide

/-!
================================================================================
SECTION 3: T12 Overflow-Safe Window Boundary Arithmetic
Mirrors `s1_win_floor_rem_u64`, `s1_win_bounds_clipped`, and watermark
clamping in `s1_arr_window_late` in `rt_shim.c`.
================================================================================
-/

def INT64_MIN : Int := -9223372036854775808
def INT64_MAX : Int :=  9223372036854775807

def INT64_MIN_U64 : UInt64 := 0x8000000000000000
def INT64_MAX_U64 : UInt64 := 0x7FFFFFFFFFFFFFFF

/-- Mathematical signed 64-bit representability predicate `[INT64_MIN, INT64_MAX]`. -/
def InI64 (x : Int) : Prop :=
  INT64_MIN ≤ x ∧ x ≤ INT64_MAX

/-- Exact mathematical clamping to `[INT64_MIN, INT64_MAX]`. -/
def clampI64 (x : Int) : Int :=
  if x < INT64_MIN then INT64_MIN
  else if x > INT64_MAX then INT64_MAX
  else x

/-- Unsigned distance from `ts` down to `INT64_MIN`, matching
    `(uint64_t)ts - (uint64_t)INT64_MIN`. -/
def distToMin (ts : Int) : Nat :=
  (ts - INT64_MIN).toNat

/-- Unsigned distance from `ts` up to `INT64_MAX`, matching
    `(uint64_t)INT64_MAX - (uint64_t)ts`. -/
def distToMax (ts : Int) : Nat :=
  (INT64_MAX - ts).toNat

/-- Overflow-free clipped window start bound matching `s1_win_bounds_clipped`:
    `(d >= dist_min) ? INT64_MIN : ts - d`. -/
def winStartClipped (ts : Int) (d : Nat) : Int :=
  if d ≥ distToMin ts then INT64_MIN else ts - (d : Int)

/-- Overflow-free clipped window end bound matching `s1_win_bounds_clipped`:
    `(rem_up >= dist_max) ? INT64_MAX : ts + rem_up` where `rem_up = wsize - d`. -/
def winEndClipped (ts : Int) (wsize d : Nat) : Int :=
  if (wsize - d) ≥ distToMax ts then INT64_MAX else ts + ((wsize - d : Nat) : Int)

/-- Bit-level 64-bit unsigned-arithmetic window start matching the exact C code:
    `uint64_t dist_min = (uint64_t)ts - (uint64_t)INT64_MIN;`
    `(d >= dist_min) ? INT64_MIN : (int64_t)((uint64_t)ts - d)`. -/
def winStartClippedBit (ts : Int64) (d : UInt64) : Int64 :=
  if d ≥ (ts.toUInt64 - INT64_MIN_U64) then Int64.ofUInt64 INT64_MIN_U64
  else Int64.ofUInt64 (ts.toUInt64 - d)

/-- Bit-level 64-bit unsigned-arithmetic window end matching the exact C code:
    `uint64_t dist_max = (uint64_t)INT64_MAX - (uint64_t)ts;`
    `(rem_up >= dist_max) ? INT64_MAX : (int64_t)((uint64_t)ts + rem_up)`. -/
def winEndClippedBit (ts : Int64) (remUp : UInt64) : Int64 :=
  if remUp ≥ (INT64_MAX_U64 - ts.toUInt64) then Int64.ofUInt64 INT64_MAX_U64
  else Int64.ofUInt64 (ts.toUInt64 + remUp)

/-- Overflow-free floor-modulo remainder matching `s1_win_floor_rem_u64`. -/
def winFloorRem (ts step : Int) : Int :=
  if ts.tmod step ≥ 0 then ts.tmod step else step + ts.tmod step

/-- T12 Theorem 1: `winStartClipped` equals exact mathematical `clampI64 (ts - d)`. -/
theorem t12_winStartClipped_eq_clamp (ts : Int) (d : Nat) (hts : InI64 ts) :
    winStartClipped ts d = clampI64 (ts - (d : Int)) := by
  unfold winStartClipped clampI64 distToMin InI64 INT64_MIN INT64_MAX at *
  split
  · split
    · rfl
    · split <;> omega
  · split
    · omega
    · split <;> omega

/-- T12 Theorem 2: `winEndClipped` equals exact mathematical
    `clampI64 (ts + (wsize - d))`. -/
theorem t12_winEndClipped_eq_clamp (ts : Int) (wsize d : Nat) (hts : InI64 ts) :
    winEndClipped ts wsize d = clampI64 (ts + ((wsize - d : Nat) : Int)) := by
  unfold winEndClipped clampI64 distToMax InI64 INT64_MIN INT64_MAX at *
  split
  · split
    · omega
    · split <;> omega
  · split
    · omega
    · split <;> omega

/-- T12 Theorem 3 (Bounds & Bracketing): Clipped window bounds always stay inside
    `[INT64_MIN, INT64_MAX]` and bracket `ts` (`start ≤ ts ≤ end`). -/
theorem t12_winBounds_in_i64_and_bracket (ts : Int) (wsize d : Nat) (hts : InI64 ts) :
    InI64 (winStartClipped ts d) ∧
    InI64 (winEndClipped ts wsize d) ∧
    winStartClipped ts d ≤ ts ∧
    ts ≤ winEndClipped ts wsize d := by
  unfold winStartClipped winEndClipped distToMin distToMax InI64 INT64_MIN INT64_MAX at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · split <;> omega
  · split <;> omega
  · split <;> omega
  · split <;> omega

/-- T12 Theorem 4 (Monotonicity of `clampI64`): `x ≤ y → clampI64 x ≤ clampI64 y`. -/
theorem t12_clampI64_mono (x y : Int) (hxy : x ≤ y) :
    clampI64 x ≤ clampI64 y := by
  unfold clampI64 INT64_MIN INT64_MAX
  split
  · split
    · omega
    · split <;> omega
  · split
    · split
      · omega
      · split <;> omega
    · split
      · omega
      · split <;> omega

/-- T12 Theorem 5 (Monotonicity of Window Bounds):
    - `winStartClipped` is monotone in `ts` and antitone in `d`.
    - `winEndClipped` is monotone in `ts` and monotone in `wsize`. -/
theorem t12_winBounds_monotone (ts1 ts2 : Int) (w1 w2 d1 d2 : Nat)
    (h1 : InI64 ts1) (h2 : InI64 ts2)
    (hts : ts1 ≤ ts2) (hd : d1 ≤ d2) (hw : w1 ≤ w2) :
    winStartClipped ts1 d1 ≤ winStartClipped ts2 d1 ∧
    winStartClipped ts1 d2 ≤ winStartClipped ts1 d1 ∧
    winEndClipped ts1 w1 d1 ≤ winEndClipped ts2 w1 d1 ∧
    winEndClipped ts1 w1 d1 ≤ winEndClipped ts1 w2 d1 := by
  rw [t12_winStartClipped_eq_clamp ts1 d1 h1,
      t12_winStartClipped_eq_clamp ts2 d1 h2,
      t12_winStartClipped_eq_clamp ts1 d2 h1,
      t12_winEndClipped_eq_clamp ts1 w1 d1 h1,
      t12_winEndClipped_eq_clamp ts2 w1 d1 h2,
      t12_winEndClipped_eq_clamp ts1 w2 d1 h1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact t12_clampI64_mono _ _ (by omega)
  · exact t12_clampI64_mono _ _ (by omega)
  · exact t12_clampI64_mono _ _ (by omega)
  · exact t12_clampI64_mono _ _ (by omega)

private theorem int64_toInt_eq_cond (x : Int64) :
    x.toInt =
      if 2 * x.toUInt64.toNat < 18446744073709551616 then
        (x.toUInt64.toNat : Int)
      else
        (x.toUInt64.toNat : Int) - 18446744073709551616 := by
  change x.toBitVec.toInt = _
  rw [BitVec.toInt_eq_toNat_cond]
  rfl

private theorem int64_toUInt64_toNat_lt (x : Int64) :
    x.toUInt64.toNat < 18446744073709551616 :=
  x.toUInt64.toBitVec.isLt

/-- T12 Theorem 6 (Bit-Level Two's-Complement Exactness for `winStartClippedBit`):
    The exact 64-bit unsigned subtraction in `s1_win_bounds_clipped` matches
    mathematical `clampI64 (ts.toInt - d.toNat)` across all 2^64 inputs `ts` and `d`. -/
theorem t12_winStartClippedBit_sound (ts : Int64) (d : UInt64) :
    (winStartClippedBit ts d).toInt = clampI64 (ts.toInt - (d.toNat : Int)) := by
  unfold winStartClippedBit clampI64 INT64_MIN INT64_MAX INT64_MIN_U64
  have hts_eq := int64_toInt_eq_cond ts
  have hts_lt := int64_toUInt64_toNat_lt ts
  have hd_lt : d.toNat < 18446744073709551616 := d.toBitVec.isLt
  have hmin_u : (0x8000000000000000 : UInt64).toNat = 9223372036854775808 := by decide
  have hdist : (ts.toUInt64 - (0x8000000000000000 : UInt64)).toNat =
      (ts.toInt + 9223372036854775808).toNat := by
    rw [UInt64.toNat_sub, hmin_u]
    split at hts_eq <;> omega
  by_cases hge : d ≥ (ts.toUInt64 - (0x8000000000000000 : UInt64))
  · simp only [hge, ↓reduceIte]
    have hge' : (ts.toUInt64 - (0x8000000000000000 : UInt64)).toNat ≤ d.toNat := hge
    rw [hdist] at hge'
    have hmin_int : (Int64.ofUInt64 0x8000000000000000).toInt = -9223372036854775808 := by decide
    rw [hmin_int]
    split
    · rfl
    · split <;> (split at hts_eq <;> omega)
  · simp only [hge, ↓reduceIte]
    have hlt' : d.toNat < (ts.toUInt64 - (0x8000000000000000 : UInt64)).toNat := by
      have : ¬ ((ts.toUInt64 - (0x8000000000000000 : UInt64)).toNat ≤ d.toNat) := hge
      omega
    rw [hdist] at hlt'
    have hres_eq := int64_toInt_eq_cond (Int64.ofUInt64 (ts.toUInt64 - d))
    have hsub_u : (ts.toUInt64 - d).toNat =
        (18446744073709551616 - d.toNat + ts.toUInt64.toNat) % 18446744073709551616 :=
      UInt64.toNat_sub ts.toUInt64 d
    have hsub_int : (Int64.ofUInt64 (ts.toUInt64 - d)).toInt = ts.toInt - (d.toNat : Int) := by
      rw [hres_eq]
      change (if 2 * (ts.toUInt64 - d).toNat < 18446744073709551616 then _ else _) = _
      rw [hsub_u]
      split <;> (split at hts_eq <;> omega)
    rw [hsub_int]
    split <;> try split
    all_goals (split at hts_eq <;> omega)

/-- T12 Theorem 7 (Bit-Level Two's-Complement Exactness for `winEndClippedBit`):
    The exact 64-bit unsigned addition in `s1_win_bounds_clipped` matches
    mathematical `clampI64 (ts.toInt + remUp.toNat)` across all 2^64 inputs. -/
theorem t12_winEndClippedBit_sound (ts : Int64) (remUp : UInt64) :
    (winEndClippedBit ts remUp).toInt = clampI64 (ts.toInt + (remUp.toNat : Int)) := by
  unfold winEndClippedBit clampI64 INT64_MIN INT64_MAX INT64_MAX_U64
  have hts_eq := int64_toInt_eq_cond ts
  have hts_lt := int64_toUInt64_toNat_lt ts
  have hr_lt : remUp.toNat < 18446744073709551616 := remUp.toBitVec.isLt
  have hmax_u : (0x7FFFFFFFFFFFFFFF : UInt64).toNat = 9223372036854775807 := by decide
  have hdist : ((0x7FFFFFFFFFFFFFFF : UInt64) - ts.toUInt64).toNat =
      (9223372036854775807 - ts.toInt).toNat := by
    rw [UInt64.toNat_sub, hmax_u]
    split at hts_eq <;> omega
  by_cases hge : remUp ≥ ((0x7FFFFFFFFFFFFFFF : UInt64) - ts.toUInt64)
  · simp only [hge, ↓reduceIte]
    have hge' : ((0x7FFFFFFFFFFFFFFF : UInt64) - ts.toUInt64).toNat ≤ remUp.toNat := hge
    rw [hdist] at hge'
    have hmax_int : (Int64.ofUInt64 0x7FFFFFFFFFFFFFFF).toInt = 9223372036854775807 := by decide
    rw [hmax_int]
    split
    · split at hts_eq <;> omega
    · split <;> (split at hts_eq <;> omega)
  · simp only [hge, ↓reduceIte]
    have hlt' : remUp.toNat < ((0x7FFFFFFFFFFFFFFF : UInt64) - ts.toUInt64).toNat := by
      have : ¬ (((0x7FFFFFFFFFFFFFFF : UInt64) - ts.toUInt64).toNat ≤ remUp.toNat) := hge
      omega
    rw [hdist] at hlt'
    have hres_eq := int64_toInt_eq_cond (Int64.ofUInt64 (ts.toUInt64 + remUp))
    have hadd_u : (ts.toUInt64 + remUp).toNat =
        (ts.toUInt64.toNat + remUp.toNat) % 18446744073709551616 :=
      UInt64.toNat_add ts.toUInt64 remUp
    have hadd_int : (Int64.ofUInt64 (ts.toUInt64 + remUp)).toInt = ts.toInt + (remUp.toNat : Int) := by
      rw [hres_eq]
      change (if 2 * (ts.toUInt64 + remUp).toNat < 18446744073709551616 then _ else _) = _
      rw [hadd_u]
      split <;> (split at hts_eq <;> omega)
    rw [hadd_int]
    split <;> try split
    all_goals (split at hts_eq <;> omega)

/-- T12 Theorem 8 (Floor Remainder Soundness): For any `step > 0`, `winFloorRem ts step`
    lies strictly in `[0, step)` and `ts - winFloorRem ts step` is a multiple of `step`. -/
theorem t12_winFloorRem_sound (ts step : Int) (hstep : 0 < step) :
    0 ≤ winFloorRem ts step ∧
    winFloorRem ts step < step ∧
    ∃ k : Int, ts - winFloorRem ts step = step * k := by
  unfold winFloorRem
  have hdiv : step * (ts.tdiv step) + ts.tmod step = ts := Int.mul_tdiv_add_tmod ts step
  have hlt : ts.tmod step < step := Int.tmod_lt_of_pos ts hstep
  have hgt : -step < ts.tmod step := Int.lt_tmod_of_pos ts hstep
  by_cases hr : ts.tmod step ≥ 0
  · simp only [hr, ↓reduceIte]
    exact ⟨trivial, hlt, ts.tdiv step, by omega⟩
  · simp only [hr, ↓reduceIte]
    refine ⟨by omega, by omega, ts.tdiv step - 1, ?_⟩
    have hsub : step * (ts.tdiv step - 1) = step * (ts.tdiv step) - step := by
      rw [Int.mul_sub, Int.mul_one]
    omega

/-- T12 Negative Control: Unclamped 64-bit two's-complement wrap-around at
    `INT64_MIN - 1` and `INT64_MAX + 1` inverts ordering (violating monotonicity
    and bracketing). -/
theorem neg_unclamped_i64_boundaries_wrap :
    let iMin : Int64 := Int64.ofUInt64 INT64_MIN_U64
    let iMax : Int64 := Int64.ofUInt64 INT64_MAX_U64
    (iMin - 1) > iMin ∧ (iMax + 1) < iMax := by
  decide

/-!
================================================================================
SECTION 4: Zero-Trust Axiom Audit (`#print axioms` on every main theorem)
================================================================================
-/

#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.packHandle_hasBiTag
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.packHandle_extractGen
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.packHandle_extractSlot
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.packHandle_injective
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.decodeWord_packHandle
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.decodeWord_small
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.c1_disjoint_small_and_bigint_handle
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.c1_sanitized_i64_disjoint_from_live_handle
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.c1_nextGen_valid_and_distinct
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.neg_unsanitized_magic_int_collides
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.c2_boxSlotIsRc_oob_false
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.c2_boxSmall_slot_is_rc_iff
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.c7_bytesIsAscii_iff_allAscii
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.c7_decodeUtf8Units_of_allAscii
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.c7_ascii_charLen_eq_byteLen
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.c7_ascii_charAt_eq_utf8CharAt
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.c7_ascii_scalarAt_eq_utf8ScalarAt
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.c7_ascii_slice_eq_utf8Slice
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.c7_ascii_preserved_by_concat_and_slice
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.neg_non_ascii_o1_index_diverges
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.t12_winStartClipped_eq_clamp
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.t12_winEndClipped_eq_clamp
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.t12_winBounds_in_i64_and_bracket
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.t12_clampI64_mono
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.t12_winBounds_monotone
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.t12_winStartClippedBit_sound
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.t12_winEndClippedBit_sound
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.t12_winFloorRem_sound
#print axioms ZedVerify.RtShimBigIntTagAndAsciiStrSound.neg_unclamped_i64_boundaries_wrap

end ZedVerify.RtShimBigIntTagAndAsciiStrSound
