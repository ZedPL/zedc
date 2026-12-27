/-
  Wave 123 — Zero-Trust Lean 4 Formal Proof (`w123_02_dense_word_abi_lean_proof`)
  Repository: ZedPL/zedc — Module: verify/lean/W123DenseWordAccessSound.lean
  Mirrors:
    - `zed/backend/abi/dense_word_lower.zed` (`dense_arch_layout`,
      `lower_dense_read_unsigned`, `lower_dense_read_signed`,
      `lower_dense_write_unique`, `exec_dense_plan`)
    - `zed/prelude/rt_core/rt_packed_dense.zed` (`dense_backing_words`,
      `dense_alloc_bytes`, `dense_width_mask`)
    - `zed/prelude/rt_core/abi_layout.zed` (`PackedElemKind`)

  Formally proves the memory-safety, masked-write, and cross-architecture
  invariants of word-granularity `@dense` bit-packed arrays
  (`W ∈ 1..=64`, `word_bits ∈ {8, 32, 64}`):
  1. `allocWords` exact chapter cases (`0` for `len = 0`; `dataWords` when
     `W ∣ word_bits ∨ word_bits ∣ W`; `dataWords + 1` otherwise) and
     `pow2_no_straddle` for `W ∈ {1, 2, 4, 8}`, `word_bits ∈ {8, 32, 64}`.
  2. `aligned_single_word_in_bounds`, `aligned_two_word_in_bounds` (when a
     guard word is allocated), and `multi_word_covers_elem` showing that every
     bit of element `idx` lies within `maxSpanWords W wordBits = ceil((W-1)/wordBits) + 1`
     words (covering `W ∈ 1..=64` on 64-bit, 32-bit, and AVR8 8-bit targets).
  3. `unaligned_u64_in_bounds`: for `W ≤ 57` and `idx < len`,
     `byteOff + 8 ≤ (dataWords + 1) * 8` and `byteBitOff + W ≤ 64`.
  4. Masked write model (`writeDenseMasked` / `readBits`) plus proofs of:
     - `writeDenseMasked_read_after_write` (reading back `idx` yields `val % 2^W`),
     - `writeDenseMasked_preserves_neighbor` (distinct element `j ≠ idx` unchanged),
     - `writeDenseMasked_preserves_tail_zero` (unused tail bits `b ≥ len * W`
       in the final data word and guard word remain `0`),
     - `write_preserves_guard_zero` / `writeDenseWords_preserves_guard_zero`.
  5. `le_word_byte_bit_equiv`: little-endian `u64`, `u32`, `u8`, and unaligned
     `u64` bit extraction yield the exact same bit value for every bit index `k`.

  Pure Lean 4 core + `Init` (zero external imports, zero `sorry`/`admit`/`axiom`/
  `unsafe`/`native_decide`).
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/W123DenseWordAccessSound.lean
-/

namespace ZedVerify.W123DenseWordAccessSound

/-! ## Section 1: Word-Granularity `@dense` Bit-Packed Array Geometry -/

/-- Number of data words of width `wordBits` required to store `len` elements of `W` bits. -/
def dataWords (len W wordBits : Nat) : Nat :=
  (len * W + (wordBits - 1)) / wordBits

/-- Whether the chapter ABI allocates 1 trailing zero-initialized guard word:
    omitted when `W ∣ wordBits` or `wordBits ∣ W` (no straddle possible), allocated otherwise. -/
def needsGuardWord (W wordBits : Nat) : Bool :=
  !(wordBits % W == 0 || W % wordBits == 0)

/-- Total allocated words matching the chapter ABI:
    - `0` when `len = 0`
    - `dataWords len W wordBits` when `len > 0` and `(W ∣ wordBits ∨ wordBits ∣ W)`
    - `dataWords len W wordBits + 1` otherwise. -/
def allocWords (len W wordBits : Nat) : Nat :=
  if len = 0 then 0
  else if needsGuardWord W wordBits then dataWords len W wordBits + 1
  else dataWords len W wordBits

/-- Maximum number of `wordBits`-wide words spanned by a single `W`-bit element:
    `ceil((W - 1) / wordBits) + 1`. -/
def maxSpanWords (W wordBits : Nat) : Nat :=
  (W - 1 + (wordBits - 1)) / wordBits + 1

/-- Starting bit offset of element `idx` in a `W`-bit `@dense` array. -/
def bitPos (idx W : Nat) : Nat :=
  idx * W

/-- Word index containing the LSB of element `idx`. -/
def wordIdx (idx W wordBits : Nat) : Nat :=
  bitPos idx W / wordBits

/-- Bit offset within `wordIdx` of the LSB of element `idx`. -/
def bitOff (idx W wordBits : Nat) : Nat :=
  bitPos idx W % wordBits

/-- Byte index containing the LSB of element `idx`. -/
def byteOff (idx W : Nat) : Nat :=
  bitPos idx W / 8

/-- Sub-byte bit offset (`0..7`) of the LSB of element `idx`. -/
def byteBitOff (idx W : Nat) : Nat :=
  bitPos idx W % 8

/-- Whether element `idx` straddles two `wordBits`-wide words. -/
def spansTwoWords (idx W wordBits : Nat) : Bool :=
  bitOff idx W wordBits + W > wordBits

/-- Empty arrays allocate zero words. -/
theorem allocWords_zero (W wordBits : Nat) :
    allocWords 0 W wordBits = 0 := by
  simp [allocWords]

/-- Non-empty arrays always allocate at least `dataWords`. -/
theorem dataWords_le_allocWords (len W wordBits : Nat) (hlen : 0 < len) :
    dataWords len W wordBits ≤ allocWords len W wordBits := by
  unfold allocWords
  have hne : len ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  cases needsGuardWord W wordBits <;> simp <;> omega

/-- When `W ∣ wordBits` and `len > 0`, no guard word is allocated (`allocWords = dataWords`). -/
theorem allocWords_no_guard_of_dvd (len W wordBits : Nat)
    (hlen : 0 < len) (hdvd : W ∣ wordBits) :
    allocWords len W wordBits = dataWords len W wordBits := by
  unfold allocWords needsGuardWord
  have hne : len ≠ 0 := by omega
  have hmod : wordBits % W = 0 := Nat.mod_eq_zero_of_dvd hdvd
  simp [hne, hmod]

/-- When `needsGuardWord W wordBits = true` and `len > 0`, `allocWords = dataWords + 1`. -/
theorem allocWords_with_guard (len W wordBits : Nat)
    (hlen : 0 < len) (hg : needsGuardWord W wordBits = true) :
    allocWords len W wordBits = dataWords len W wordBits + 1 := by
  unfold allocWords
  have hne : len ≠ 0 := by omega
  simp [hne, hg]

/-- Ceiling-division capacity bound: `len * W ≤ dataWords len W wordBits * wordBits`. -/
theorem total_bits_le_dataWords_mul (len W wordBits : Nat) (hwb : 0 < wordBits) :
    len * W ≤ dataWords len W wordBits * wordBits := by
  unfold dataWords
  have hdiv := Nat.div_add_mod (len * W + (wordBits - 1)) wordBits
  have hmod := Nat.mod_lt (len * W + (wordBits - 1)) hwb
  rw [Nat.mul_comm] at hdiv
  omega

/-- Strict upper bound on `wordIdx`: every valid element starts strictly inside `dataWords`. -/
theorem wordIdx_lt_dataWords (len W wordBits idx : Nat)
    (hW : 1 ≤ W) (hwb : 0 < wordBits) (hidx : idx < len) :
    wordIdx idx W wordBits < dataWords len W wordBits := by
  unfold wordIdx bitPos
  have hmul : idx * W < len * W := by
    have h1 : (idx + 1) * W ≤ len * W := Nat.mul_le_mul_right W hidx
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hcap := total_bits_le_dataWords_mul len W wordBits hwb
  have hlt : idx * W < dataWords len W wordBits * wordBits := Nat.lt_of_lt_of_le hmul hcap
  exact (Nat.div_lt_iff_lt_mul hwb).2 hlt

/-- Every valid single-word load stays strictly inside `allocWords`, including when no guard word
    is allocated. -/
theorem aligned_single_word_in_bounds (len W wordBits idx : Nat)
    (hW : 1 ≤ W) (hwb : 0 < wordBits) (hidx : idx < len) :
    wordIdx idx W wordBits < allocWords len W wordBits := by
  have hlt := wordIdx_lt_dataWords len W wordBits idx hW hwb hidx
  have hle := dataWords_le_allocWords len W wordBits (by omega)
  omega

/-- Every element of width `W` at `idx < len` ends at or before `dataWords * wordBits`. -/
theorem elem_end_le_dataBits (len W wordBits idx : Nat)
    (hwb : 0 < wordBits) (hidx : idx < len) :
    (idx + 1) * W ≤ dataWords len W wordBits * wordBits := by
  have hle : (idx + 1) * W ≤ len * W := Nat.mul_le_mul_right W hidx
  exact Nat.le_trans hle (total_bits_le_dataWords_mul len W wordBits hwb)

/-! ## Section 2: Invariant (1) — Power-of-Two Widths Never Straddle (`pow2_no_straddle`) -/

/-- General divisibility lemma: if `W ∣ wordBits` and `W ≥ 1`, element `idx` never straddles
    and its single load stays inside `allocWords = dataWords`. -/
theorem dvd_no_straddle (len W wordBits idx : Nat)
    (hW : 1 ≤ W) (hwb : 0 < wordBits) (hdvd : W ∣ wordBits) (hidx : idx < len) :
    wordIdx idx W wordBits < allocWords len W wordBits ∧
    bitOff idx W wordBits + W ≤ wordBits := by
  refine ⟨aligned_single_word_in_bounds len W wordBits idx hW hwb hidx, ?_⟩
  rcases hdvd with ⟨k, hk⟩
  unfold bitOff bitPos
  have hmod_lt : idx * W % wordBits < wordBits := Nat.mod_lt _ hwb
  have hdiv_eq : idx * W = wordBits * (idx * W / wordBits) + idx * W % wordBits :=
    (Nat.div_add_mod (idx * W) wordBits).symm
  have hdvd_mod : W ∣ idx * W % wordBits := by
    have h1 : W ∣ idx * W := ⟨idx, Nat.mul_comm idx W⟩
    have h2 : W ∣ wordBits * (idx * W / wordBits) := by
      rw [hk, Nat.mul_assoc]
      exact ⟨k * (idx * W / (W * k)), rfl⟩
    exact (Nat.dvd_add_right h2).1 (hdiv_eq ▸ h1)
  rcases hdvd_mod with ⟨q, hq⟩
  rw [hq, hk] at hmod_lt ⊢
  have hq_lt_k : q < k := Nat.lt_of_mul_lt_mul_left hmod_lt
  have hq1_le : q + 1 ≤ k := hq_lt_k
  calc
    W * q + W = W * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ W * k := Nat.mul_le_mul_left W hq1_le

/-- Invariant (1): for `W ∈ {1, 2, 4, 8}`, `word_bits ∈ {8, 32, 64}`, and `idx < len`,
    `wordIdx < allocWords` (with `allocWords = dataWords`, zero guard word) AND
    `bitOff + W ≤ word_bits` (never straddles). -/
theorem pow2_no_straddle (len W wordBits idx : Nat)
    (hW : W = 1 ∨ W = 2 ∨ W = 4 ∨ W = 8)
    (hwb : wordBits = 8 ∨ wordBits = 32 ∨ wordBits = 64)
    (hidx : idx < len) :
    wordIdx idx W wordBits < allocWords len W wordBits ∧
    bitOff idx W wordBits + W ≤ wordBits := by
  have hWpos : 1 ≤ W := by rcases hW with rfl | rfl | rfl | rfl <;> omega
  have hwbpos : 0 < wordBits := by rcases hwb with rfl | rfl | rfl <;> omega
  have hdvd : W ∣ wordBits := by
    rcases hW with rfl | rfl | rfl | rfl <;> rcases hwb with rfl | rfl | rfl
    · exact ⟨8, by decide⟩
    · exact ⟨32, by decide⟩
    · exact ⟨64, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨16, by decide⟩
    · exact ⟨32, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨8, by decide⟩
    · exact ⟨16, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨8, by decide⟩
  exact dvd_no_straddle len W wordBits idx hWpos hwbpos hdvd hidx

/-- Corollary: `spansTwoWords` is unconditionally `false` for `W ∈ {1, 2, 4, 8}` and
    `8/32/64`-bit words. -/
theorem pow2_spansTwoWords_false (len W wordBits idx : Nat)
    (hW : W = 1 ∨ W = 2 ∨ W = 4 ∨ W = 8)
    (hwb : wordBits = 8 ∨ wordBits = 32 ∨ wordBits = 64)
    (hidx : idx < len) :
    spansTwoWords idx W wordBits = false := by
  have h := (pow2_no_straddle len W wordBits idx hW hwb hidx).2
  unfold spansTwoWords
  exact decide_eq_false (by omega)

/-! ## Section 3: Invariant (2) — Aligned Multi-Word Load Bounds & Coverage -/

/-- General aligned two-word safety when a guard word is allocated (`needsGuardWord = true`). -/
theorem aligned_two_word_in_bounds_gen (len W wordBits idx : Nat)
    (hW : 1 ≤ W) (hwb : 0 < wordBits) (hg : needsGuardWord W wordBits = true)
    (hidx : idx < len) :
    wordIdx idx W wordBits < allocWords len W wordBits ∧
    wordIdx idx W wordBits + 1 < allocWords len W wordBits := by
  have hlt := wordIdx_lt_dataWords len W wordBits idx hW hwb hidx
  have halloc := allocWords_with_guard len W wordBits (by omega) hg
  omega

/-- Invariant (2): for ANY `W ∈ 1..=64` on `wordBits ∈ {8, 32, 64}` requiring a guard word
    and `idx < len`, both `wordIdx` and `wordIdx + 1` are strictly inside `allocWords`. -/
theorem aligned_two_word_in_bounds (len W wordBits idx : Nat)
    (hWlo : 1 ≤ W) (_hWhi : W ≤ 64)
    (hwb : wordBits = 8 ∨ wordBits = 32 ∨ wordBits = 64)
    (hg : needsGuardWord W wordBits = true)
    (hidx : idx < len) :
    wordIdx idx W wordBits < allocWords len W wordBits ∧
    wordIdx idx W wordBits + 1 < allocWords len W wordBits := by
  have hwbpos : 0 < wordBits := by rcases hwb with rfl | rfl | rfl <;> omega
  exact aligned_two_word_in_bounds_gen len W wordBits idx hWlo hwbpos hg hidx

/-- General multi-word coverage for ANY `W ≥ 1` and `wordBits > 0` (covering `W ∈ 1..=64`
    on 64-bit, 32-bit `W = 33..64`, and AVR8 `wordBits = 8`): every bit of element `idx`
    lies within the `maxSpanWords W wordBits = ceil((W - 1) / wordBits) + 1` words starting
    at `wordIdx idx W wordBits`. -/
theorem multi_word_covers_elem (W wordBits idx b : Nat)
    (hW : 1 ≤ W) (hwb : 0 < wordBits)
    (hlo : idx * W ≤ b) (hhi : b < (idx + 1) * W) :
    wordIdx idx W wordBits ≤ b / wordBits ∧
    b / wordBits < wordIdx idx W wordBits + maxSpanWords W wordBits := by
  unfold wordIdx bitPos maxSpanWords
  have hge : idx * W / wordBits ≤ b / wordBits := Nat.div_le_div_right hlo
  have hdiv_i := Nat.div_add_mod (idx * W) wordBits
  have hmod_i := Nat.mod_lt (idx * W) hwb
  have hdiv_s := Nat.div_add_mod (W - 1 + (wordBits - 1)) wordBits
  have hmod_s := Nat.mod_lt (W - 1 + (wordBits - 1)) hwb
  have hblt : b < (idx * W / wordBits + ((W - 1 + (wordBits - 1)) / wordBits + 1)) * wordBits := by
    rw [Nat.add_mul, Nat.one_mul] at hhi
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_comm] at hdiv_i hdiv_s
    omega
  exact ⟨hge, (Nat.div_lt_iff_lt_mul hwb).2 hblt⟩

/-- Specialization of `multi_word_covers_elem` for `W ≤ wordBits`: every bit of element `idx`
    lies in `wordIdx` or `wordIdx + 1`. -/
theorem aligned_two_word_covers_elem (W wordBits idx b : Nat)
    (hWlo : 1 ≤ W) (hWle : W ≤ wordBits) (hwb : 0 < wordBits)
    (hlo : idx * W ≤ b) (hhi : b < (idx + 1) * W) :
    b / wordBits = wordIdx idx W wordBits ∨
    b / wordBits = wordIdx idx W wordBits + 1 := by
  have hcov := multi_word_covers_elem W wordBits idx b hWlo hwb hlo hhi
  have hspan : maxSpanWords W wordBits ≤ 2 := by
    unfold maxSpanWords
    have hlt : W - 1 + (wordBits - 1) < 2 * wordBits := by omega
    have hdiv : (W - 1 + (wordBits - 1)) / wordBits < 2 :=
      (Nat.div_lt_iff_lt_mul hwb).2 hlt
    omega
  omega

/-! ## Section 4: Invariant (3) — Unaligned `u64` Load Bounds (`unaligned_u64_in_bounds`) -/

/-- Invariant (3): for `W ≤ 57` and `idx < len`, an unaligned 8-byte (`u64`) load at
    `byteOff idx W` stays strictly inside `(dataWords len W 64 + 1) * 8` owned bytes,
    and all `W` bits of element `idx` fit within that single 64-bit load (`byteBitOff + W ≤ 64`). -/
theorem unaligned_u64_in_bounds (len W idx : Nat)
    (hW : W ≤ 57) (hidx : idx < len) :
    byteOff idx W + 8 ≤ (dataWords len W 64 + 1) * 8 ∧
    byteBitOff idx W + W ≤ 64 := by
  constructor
  · unfold byteOff bitPos
    by_cases hW0 : W = 0
    · subst hW0
      simp [dataWords]
    · have hWpos : 1 ≤ W := by omega
      have hmul : idx * W < len * W := by
        have h1 : (idx + 1) * W ≤ len * W := Nat.mul_le_mul_right W hidx
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      have hcap := total_bits_le_dataWords_mul len W 64 (by decide)
      have hlt : idx * W < (dataWords len W 64 * 8) * 8 := by omega
      have hbyte_lt : idx * W / 8 < dataWords len W 64 * 8 :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).2 hlt
      omega
  · unfold byteBitOff bitPos
    have hmod : idx * W % 8 < 8 := Nat.mod_lt _ (by decide)
    omega

/-! ## Section 5: Invariant (4) — Guard Word Zero Preservation & Masked Write Semantics -/

/-- Extract bit `pos` (`0` or `1`) from natural number `v`. -/
def bitAt (v pos : Nat) : Nat :=
  (v / 2 ^ pos) % 2

/-- Invariant (4a) (Bit & Word Address Bound): for ANY `W ≥ 1`, `wordBits > 0`, and `idx < len`,
    every written bit `b ∈ [idx * W, (idx + 1) * W)` satisfies `b < dataWords * wordBits`
    and its containing word `b / wordBits` is strictly below `dataWords`. -/
theorem write_preserves_guard_zero (len W wordBits idx b : Nat)
    (_hW : 1 ≤ W) (hwb : 0 < wordBits) (hidx : idx < len)
    (_hlo : idx * W ≤ b) (hhi : b < (idx + 1) * W) :
    b < dataWords len W wordBits * wordBits ∧
    b / wordBits < dataWords len W wordBits := by
  have hend := elem_end_le_dataBits len W wordBits idx hwb hidx
  have hblt : b < dataWords len W wordBits * wordBits := Nat.lt_of_lt_of_le hhi hend
  exact ⟨hblt, (Nat.div_lt_iff_lt_mul hwb).2 hblt⟩

/-- Corollary: if element `idx < len` starts in the last data word (`wordIdx + 1 = dataWords`),
    it NEVER straddles into the guard word `words[dataWords]`. -/
theorem last_data_word_never_straddles_into_guard (len W wordBits idx : Nat)
    (hwb : 0 < wordBits) (hidx : idx < len)
    (hlast : wordIdx idx W wordBits + 1 = dataWords len W wordBits) :
    bitOff idx W wordBits + W ≤ wordBits := by
  have hend := elem_end_le_dataBits len W wordBits idx hwb hidx
  unfold wordIdx bitPos at hlast
  unfold bitOff bitPos
  have hdiv := Nat.div_add_mod (idx * W) wordBits
  rw [Nat.add_mul, Nat.one_mul] at hend
  rw [← hlast, Nat.add_mul, Nat.one_mul] at hend
  rw [Nat.mul_comm] at hdiv
  omega

/-- Operational word-memory write model: updating element `idx` writes `newLo` to `wordIdx`,
    and writes `newHi` to `wordIdx + 1` ONLY when `spansTwoWords idx W wordBits = true`. -/
def writeDenseWords (mem : Nat → Nat) (idx W wordBits newLo newHi : Nat) : Nat → Nat :=
  fun w =>
    if w = wordIdx idx W wordBits then newLo
    else if spansTwoWords idx W wordBits && w = wordIdx idx W wordBits + 1 then newHi
    else mem w

/-- Invariant (4b) (Operational Guard Preservation): writing any valid element `idx < len`
    with `writeDenseWords` preserves `mem (dataWords len W wordBits) = 0`. -/
theorem writeDenseWords_preserves_guard_zero (mem : Nat → Nat)
    (len W wordBits idx newLo newHi : Nat)
    (hW : 1 ≤ W) (hwb : 0 < wordBits) (hidx : idx < len)
    (hguard : mem (dataWords len W wordBits) = 0) :
    writeDenseWords mem idx W wordBits newLo newHi (dataWords len W wordBits) = 0 := by
  unfold writeDenseWords
  have hlt := wordIdx_lt_dataWords len W wordBits idx hW hwb hidx
  have hne1 : dataWords len W wordBits ≠ wordIdx idx W wordBits := by omega
  simp only [hne1, ↓reduceIte]
  by_cases hlast : wordIdx idx W wordBits + 1 = dataWords len W wordBits
  · have hno := last_data_word_never_straddles_into_guard len W wordBits idx hwb hidx hlast
    have hsp : spansTwoWords idx W wordBits = false := by
      unfold spansTwoWords
      exact decide_eq_false (by omega)
    simp [hsp, hguard]
  · have hne2 : dataWords len W wordBits ≠ wordIdx idx W wordBits + 1 := by omega
    simp [hne2, hguard]

/-- Reconstruct a `k`-bit unsigned integer from a bit-addressed backing array starting at `base`. -/
def readBits (bits : Nat → Nat) (base : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (bits base % 2) + 2 * readBits bits (base + 1) k

/-- Masked bit-exact write of a `W`-bit element `val` at index `idx`:
    writes `bitAt val (b - idx * W)` for every bit `b ∈ [idx * W, (idx + 1) * W)` and
    preserves every other bit unchanged. -/
def writeDenseMasked (bits : Nat → Nat) (idx W val : Nat) : Nat → Nat :=
  fun b =>
    if idx * W ≤ b ∧ b < (idx + 1) * W then bitAt val (b - idx * W)
    else bits b

/-- Congruence helper for `readBits`. -/
theorem readBits_congr (f g : Nat → Nat) :
    ∀ (base k : Nat), (∀ b, base ≤ b → b < base + k → f b = g b) →
      readBits f base k = readBits g base k
  | _, 0, _ => rfl
  | base, k + 1, h => by
    unfold readBits
    have h0 : f base = g base := h base (Nat.le_refl base) (by omega)
    have htail : readBits f (base + 1) k = readBits g (base + 1) k :=
      readBits_congr f g (base + 1) k (fun b h1 h2 => h b (by omega) (by omega))
    rw [h0, htail]

/-- Arithmetic helper: `x % 2 + 2 * ((x / 2) % m) = x % (2 * m)` for `m > 0`. -/
theorem mod_two_add_two_mul_div_mod (x m : Nat) (hm : 0 < m) :
    x % 2 + 2 * ((x / 2) % m) = x % (2 * m) := by
  have h1 := Nat.div_add_mod x 2
  have h2 := Nat.div_add_mod (x / 2) m
  have hr1 : x % 2 < 2 := Nat.mod_lt x (by decide)
  have hr2 : (x / 2) % m < m := Nat.mod_lt (x / 2) hm
  have hdecomp : x = (2 * m) * ((x / 2) / m) + (x % 2 + 2 * ((x / 2) % m)) := by
    have : 2 * (x / 2) = (2 * m) * ((x / 2) / m) + 2 * ((x / 2) % m) := by
      calc
        2 * (x / 2) = 2 * (m * ((x / 2) / m) + (x / 2) % m) := by rw [h2]
        _ = 2 * (m * ((x / 2) / m)) + 2 * ((x / 2) % m) := Nat.mul_add 2 _ _
        _ = (2 * m) * ((x / 2) / m) + 2 * ((x / 2) % m) := by rw [Nat.mul_assoc]
    omega
  have hlt : x % 2 + 2 * ((x / 2) % m) < 2 * m := by omega
  conv => rhs; rw [hdecomp]
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Inductive core for read-after-write on `writeDenseMasked`. -/
theorem readBits_writeDenseMasked_aux (bits : Nat → Nat) (idx W val : Nat) :
    ∀ (k d : Nat), d + k = W →
      readBits (writeDenseMasked bits idx W val) (idx * W + d) k = (val / 2 ^ d) % 2 ^ k
  | 0, d, _ => by simp [readBits, Nat.mod_one]
  | k + 1, d, hsum => by
    unfold readBits
    have hlo : idx * W ≤ idx * W + d := by omega
    have hhi : idx * W + d < (idx + 1) * W := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hbit : writeDenseMasked bits idx W val (idx * W + d) = bitAt val d := by
      unfold writeDenseMasked
      rw [ite_eq_left ⟨hlo, hhi⟩]
      have hsub : idx * W + d - idx * W = d := by omega
      rw [hsub]
    rw [hbit]
    have hstep : idx * W + d + 1 = idx * W + (d + 1) := by omega
    rw [hstep, readBits_writeDenseMasked_aux bits idx W val k (d + 1) (by omega)]
    unfold bitAt
    have hmod2 : (val / 2 ^ d) % 2 % 2 = (val / 2 ^ d) % 2 := Nat.mod_mod _ 2
    rw [hmod2]
    have hdiv2 : val / 2 ^ (d + 1) = (val / 2 ^ d) / 2 := by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    rw [hdiv2]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    exact mod_two_add_two_mul_div_mod (val / 2 ^ d) (2 ^ k) (Nat.pow_pos (by decide))

/-- Invariant (4c) (Masked Write Read-After-Write): reading back element `idx` after
    `writeDenseMasked bits idx W val` recovers `val % 2 ^ W`. -/
theorem writeDenseMasked_read_after_write (bits : Nat → Nat) (idx W val : Nat) :
    readBits (writeDenseMasked bits idx W val) (idx * W) W = val % 2 ^ W := by
  have h := readBits_writeDenseMasked_aux bits idx W val W 0 (by omega)
  simpa using h

/-- Invariant (4d) (Neighbor Preservation): writing element `idx` with `writeDenseMasked`
    leaves every distinct element `j ≠ idx` completely unchanged. -/
theorem writeDenseMasked_preserves_neighbor (bits : Nat → Nat) (idx j W val : Nat)
    (hne : j ≠ idx) :
    readBits (writeDenseMasked bits idx W val) (j * W) W = readBits bits (j * W) W := by
  apply readBits_congr
  intro b hb1 hb2
  unfold writeDenseMasked
  have hout : ¬ (idx * W ≤ b ∧ b < (idx + 1) * W) := by
    by_cases hlt : j < idx
    · have h1 : (j + 1) * W ≤ idx * W := Nat.mul_le_mul_right W hlt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    · have hgt : idx < j := by omega
      have h1 : (idx + 1) * W ≤ j * W := Nat.mul_le_mul_right W hgt
      omega
  exact ite_eq_right hout

/-- Invariant (4e) (Canonical Tail-Zero Preservation): if all unused bits `b ≥ len * W`
    (in the final data word and trailing guard word) are `0`, writing any valid element
    `idx < len` with `writeDenseMasked` preserves `0` for all `b ≥ len * W`. -/
theorem writeDenseMasked_preserves_tail_zero (bits : Nat → Nat) (len idx W val b : Nat)
    (hidx : idx < len) (htail : ∀ k, len * W ≤ k → bits k = 0) (hb : len * W ≤ b) :
    writeDenseMasked bits idx W val b = 0 := by
  unfold writeDenseMasked
  have hend : (idx + 1) * W ≤ len * W := Nat.mul_le_mul_right W hidx
  have hout : ¬ (idx * W ≤ b ∧ b < (idx + 1) * W) := by omega
  rw [ite_eq_right hout]
  exact htail b hb

/-! ## Section 6: Invariant (5) — Little-Endian `u64`/`u32`/`u8` Bit Equivalence -/

/-- Generic `n`-byte little-endian load starting at byte offset `base`. -/
def loadLE (bytes : Nat → UInt8) (base : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (bytes base).toNat + loadLE bytes (base + 1) n * 256

/-- Little-endian `u8` load from byte buffer `bytes` at `byteIdx`. -/
def loadU8 (bytes : Nat → UInt8) (byteIdx : Nat) : Nat :=
  loadLE bytes byteIdx 1

/-- Aligned little-endian `u32` load from byte buffer `bytes` at `word32Idx`. -/
def loadU32LE (bytes : Nat → UInt8) (word32Idx : Nat) : Nat :=
  loadLE bytes (word32Idx * 4) 4

/-- Unaligned little-endian `u64` load from byte buffer `bytes` at arbitrary byte offset `base`. -/
def loadU64UnalignedLE (bytes : Nat → UInt8) (base : Nat) : Nat :=
  loadLE bytes base 8

/-- Aligned little-endian `u64` load from byte buffer `bytes` at `word64Idx`. -/
def loadU64LE (bytes : Nat → UInt8) (word64Idx : Nat) : Nat :=
  loadLE bytes (word64Idx * 8) 8

/-- Bit `k` extracted via `u8` byte load. -/
def bitFromU8 (bytes : Nat → UInt8) (k : Nat) : Nat :=
  bitAt (loadU8 bytes (k / 8)) (k % 8)

/-- Bit `k` extracted via aligned little-endian `u32` load. -/
def bitFromU32LE (bytes : Nat → UInt8) (k : Nat) : Nat :=
  bitAt (loadU32LE bytes (k / 32)) (k % 32)

/-- Bit `k` extracted via aligned little-endian `u64` load. -/
def bitFromU64LE (bytes : Nat → UInt8) (k : Nat) : Nat :=
  bitAt (loadU64LE bytes (k / 64)) (k % 64)

/-- Closed-form verification that `loadU8` equals `(bytes byteIdx).toNat`. -/
theorem loadU8_eq (bytes : Nat → UInt8) (byteIdx : Nat) :
    loadU8 bytes byteIdx = (bytes byteIdx).toNat := by
  simp [loadU8, loadLE]

/-- Closed-form verification that `loadU32LE` equals the standard 4-byte little-endian sum. -/
theorem loadU32LE_eq (bytes : Nat → UInt8) (w : Nat) :
    loadU32LE bytes w =
      (bytes (w * 4)).toNat +
      (bytes (w * 4 + 1)).toNat * 256 +
      (bytes (w * 4 + 2)).toNat * 65536 +
      (bytes (w * 4 + 3)).toNat * 16777216 := by
  simp [loadU32LE, loadLE, Nat.add_assoc]
  omega

/-- Closed-form verification that `loadU64UnalignedLE` equals the standard 8-byte little-endian sum. -/
theorem loadU64UnalignedLE_eq (bytes : Nat → UInt8) (b : Nat) :
    loadU64UnalignedLE bytes b =
      (bytes b).toNat +
      (bytes (b + 1)).toNat * 256 +
      (bytes (b + 2)).toNat * 65536 +
      (bytes (b + 3)).toNat * 16777216 +
      (bytes (b + 4)).toNat * 4294967296 +
      (bytes (b + 5)).toNat * 1099511627776 +
      (bytes (b + 6)).toNat * 281474976710656 +
      (bytes (b + 7)).toNat * 72057594037927936 := by
  simp [loadU64UnalignedLE, loadLE, Nat.add_assoc]
  omega

/-- Key induction: extracting bit `j < 8 * n` from an `n`-byte little-endian load at `base`
    equals extracting bit `base * 8 + j` from `u8` byte loads. -/
theorem bitAt_loadLE (bytes : Nat → UInt8) :
    ∀ (n base j : Nat), j < 8 * n →
      bitAt (loadLE bytes base n) j = bitFromU8 bytes (base * 8 + j)
  | 0, _, _, hj => by omega
  | n + 1, base, j, hj => by
    unfold loadLE
    have hb0 : (bytes base).toNat < 256 := (bytes base).toBitVec.isLt
    by_cases hlt : j < 8
    · unfold bitAt bitFromU8
      rw [loadU8_eq]
      have hdiv : (base * 8 + j) / 8 = base := by omega
      have hmod : (base * 8 + j) % 8 = j := by omega
      rw [hdiv, hmod]
      have hj_pos : 0 < 2 ^ j := Nat.pow_pos (by decide)
      have h256 : 256 = 2 ^ (8 - j) * 2 ^ j := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
      rw [h256, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ hj_pos]
      have hge1 : 8 - j = (7 - j) + 1 := by omega
      rw [hge1, Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
      rfl
    · have hj8 : 8 ≤ j := by omega
      have hsub : j - 8 < 8 * n := by omega
      have hpow : 2 ^ j = 256 * 2 ^ (j - 8) := by
        calc
          2 ^ j = 2 ^ (8 + (j - 8)) := by rw [Nat.add_sub_of_le hj8]
          _ = 2 ^ 8 * 2 ^ (j - 8) := Nat.pow_add 2 8 (j - 8)
          _ = 256 * 2 ^ (j - 8) := rfl
      have hstep :
          bitAt ((bytes base).toNat + loadLE bytes (base + 1) n * 256) j =
          bitAt (loadLE bytes (base + 1) n) (j - 8) := by
        unfold bitAt
        rw [hpow, ← Nat.div_div_eq_div_mul]
        rw [Nat.add_mul_div_right _ _ (by decide : 0 < 256)]
        rw [Nat.div_eq_of_lt hb0, Nat.zero_add]
      rw [hstep, bitAt_loadLE bytes n (base + 1) (j - 8) hsub]
      have hidx : (base + 1) * 8 + (j - 8) = base * 8 + j := by omega
      rw [hidx]

/-- Unaligned little-endian `u64` bit extraction matches `u8` byte bit extraction for all `j < 64`. -/
theorem le_unaligned_u64_bit_equiv (bytes : Nat → UInt8) (base j : Nat) (hj : j < 64) :
    bitAt (loadU64UnalignedLE bytes base) j = bitFromU8 bytes (base * 8 + j) :=
  bitAt_loadLE bytes 8 base j hj

/-- Invariant (5): little-endian `u64`, `u32`, and `u8` bit extraction yield the exact same
    bit value for every bit index `k`. -/
theorem le_word_byte_bit_equiv (bytes : Nat → UInt8) (k : Nat) :
    bitFromU64LE bytes k = bitFromU8 bytes k ∧
    bitFromU32LE bytes k = bitFromU8 bytes k ∧
    bitFromU64LE bytes k = bitFromU32LE bytes k := by
  have h64 : bitFromU64LE bytes k = bitFromU8 bytes k := by
    unfold bitFromU64LE loadU64LE
    have h := bitAt_loadLE bytes 8 ((k / 64) * 8) (k % 64) (Nat.mod_lt k (by decide))
    have hk : (k / 64) * 8 * 8 + k % 64 = k := by omega
    rwa [hk] at h
  have h32 : bitFromU32LE bytes k = bitFromU8 bytes k := by
    unfold bitFromU32LE loadU32LE
    have h := bitAt_loadLE bytes 4 ((k / 32) * 4) (k % 32) (Nat.mod_lt k (by decide))
    have hk : (k / 32) * 4 * 8 + k % 32 = k := by omega
    rwa [hk] at h
  exact ⟨h64, h32, h64.trans h32.symm⟩

/-! ## Section 7: Negative-Control Counterexample Theorems -/

/-- Negative control 1: non-power-of-two width `W = 3` straddles a 64-bit word boundary
    at `idx = 21` (`bitOff = 63`, `63 + 3 = 66 > 64`). -/
theorem neg_ctrl_non_pow2_can_straddle :
    spansTwoWords 21 3 64 = true ∧ ¬ (bitOff 21 3 64 + 3 ≤ 64) := by
  decide

/-- Negative control 2: omitting the trailing guard word (`alloc = dataWords`) causes
    `wordIdx + 1 < dataWords` to fail on a 1-element `W = 3` array (`wordIdx = 0`, `dataWords = 1`). -/
theorem neg_ctrl_no_guard_word_oob :
    ¬ (wordIdx 0 3 64 + 1 < dataWords 1 3 64) := by
  decide

/-- Negative control 3: `W = 59` exceeds the `W ≤ 57` unaligned `u64` single-load bound
    at `idx = 5` (`byteBitOff = 7`, `7 + 59 = 66 > 64`). -/
theorem neg_ctrl_unaligned_u64_w59_overflow :
    ¬ (byteBitOff 5 59 + 59 ≤ 64) := by
  decide

/-- Negative control 4: big-endian `u32` word load violates `le_word_byte_bit_equiv` at `k = 0`. -/
theorem neg_ctrl_big_endian_breaks_bit_equiv :
    let bytes : Nat → UInt8 := fun i => if i = 0 then 1 else 0
    let loadU32BE := (bytes 0).toNat * 16777216 + (bytes 1).toNat * 65536 +
                     (bytes 2).toNat * 256 + (bytes 3).toNat
    bitAt loadU32BE 0 ≠ bitFromU8 bytes 0 := by
  decide

/-! ## Section 8: Master Soundness Composition Theorem -/

/-- Combined soundness theorem packaging all word-granularity `@dense` ABI invariants. -/
theorem w123_dense_word_abi_sound :
    (∀ len W wb idx, (W = 1 ∨ W = 2 ∨ W = 4 ∨ W = 8) → (wb = 8 ∨ wb = 32 ∨ wb = 64) → idx < len →
      wordIdx idx W wb < allocWords len W wb ∧ bitOff idx W wb + W ≤ wb) ∧
    (∀ len W wb idx, 1 ≤ W → W ≤ 64 → (wb = 8 ∨ wb = 32 ∨ wb = 64) →
      needsGuardWord W wb = true → idx < len →
      wordIdx idx W wb < allocWords len W wb ∧ wordIdx idx W wb + 1 < allocWords len W wb) ∧
    (∀ W wb idx b, 1 ≤ W → 0 < wb → idx * W ≤ b → b < (idx + 1) * W →
      wordIdx idx W wb ≤ b / wb ∧ b / wb < wordIdx idx W wb + maxSpanWords W wb) ∧
    (∀ len W idx, W ≤ 57 → idx < len →
      byteOff idx W + 8 ≤ (dataWords len W 64 + 1) * 8 ∧ byteBitOff idx W + W ≤ 64) ∧
    (∀ bits idx W val,
      readBits (writeDenseMasked bits idx W val) (idx * W) W = val % 2 ^ W) ∧
    (∀ bits idx j W val, j ≠ idx →
      readBits (writeDenseMasked bits idx W val) (j * W) W = readBits bits (j * W) W) ∧
    (∀ bits len idx W val b, idx < len → (∀ k, len * W ≤ k → bits k = 0) → len * W ≤ b →
      writeDenseMasked bits idx W val b = 0) ∧
    (∀ bytes k,
      bitFromU64LE bytes k = bitFromU8 bytes k ∧
      bitFromU32LE bytes k = bitFromU8 bytes k ∧
      bitFromU64LE bytes k = bitFromU32LE bytes k) :=
  ⟨pow2_no_straddle,
   aligned_two_word_in_bounds,
   multi_word_covers_elem,
   unaligned_u64_in_bounds,
   writeDenseMasked_read_after_write,
   writeDenseMasked_preserves_neighbor,
   writeDenseMasked_preserves_tail_zero,
   le_word_byte_bit_equiv⟩

end ZedVerify.W123DenseWordAccessSound
