/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  LZ4 Block Decompressor Match-Offset/Length Bounds Checking &
  Overlapping RLE Copy Exactness

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler & stdlib)
  Module: verify/lean/Lz4OverlapMatchCopyBoundsSound.lean
  Mirrors:
    - `zed/lib/compress/lz4_stream.zed`
        (`LZ4_C`, `Lz4Err`, `LenRes`, `DecSt`, `read_extra_len`,
         `copy_match`, `dec_block_step`, `lz4_decompress_block`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only) covering:

    Part 1 — LZ4 Block Constants, Token/Offset Decoding, Error & Decoder State Model
    Part 2 — Extra-Length Varint Decoder (`readExtraLen`), Literal/Match Length Decoders
             (`decodeLitLen`, `decodeMatchLen`), and Bounds Preservation
    Part 3 — Overlapping RLE Match Copy (`copyMatch`): Checked In-Bounds Equivalence,
             Recurrence, Exact Periodic Closed Form (`periodicCopySpec`), RLE-1 &
             Non-Overlapping Corollaries, and Naive Snapshot-Copy Refutation Setup
    Part 4 — LZ4 Block Step (`decBlockStep`) & Multi-Step Decompressor (`lz4DecompressBlock`):
             Invariant Preservation, Strict Input Progress, Prefix Monotonicity,
             and Full Termination / Output-Cap Safety
    Part 5 — Structured Sequence IR (`Lz4ShortSeq`) & Valid Overlapping Match Execution Exactness
    Part 6 — Concrete Negative-Control Counterexample / Refutation Theorems (5 controls)
    Part 7 — Master Soundness Theorem & `#print axioms` Verification
-/

namespace ZedVerify.Lz4OverlapMatchCopyBoundsSound

/-! ## Part 1: LZ4 Block Constants, Token/Offset Decoding, Error & Decoder State Model -/

/-- Minimum LZ4 match length (`LZ4_C[#minMatch] = 4`). -/
def minMatch : Nat := 4

/-- 4-bit nibble mask (`LZ4_C[#nibble] = 15`). -/
def nibbleMask : Nat := 15

/-- 8-bit byte mask (`LZ4_C[#u8Mask] = 255`). -/
def u8Mask : Nat := 255

/-- Maximum 16-bit LZ4 match back-reference distance (`LZ4_C[#maxDist] = 65535`). -/
def maxDist : Nat := 65535

/-- Fail-closed error union mirroring `Lz4Err` in `zed/lib/compress/lz4_stream.zed`. -/
inductive Lz4Err where
  | corruptHeader
  | badChecksum
  | truncated
  | outputOverflow
  deriving DecidableEq, Repr

/-- Decoder status mirroring `Lz4Err | #ok`. -/
inductive DecStatus where
  | ok
  | err (e : Lz4Err)
  deriving DecidableEq, Repr

/-- Result of decoding an LZ4 varint extra-length sequence (`LenRes`). -/
structure LenRes where
  val    : Nat
  pos    : Nat
  more   : Bool
  status : DecStatus
  deriving DecidableEq, Repr

/-- State of the LZ4 block decompressor (`DecSt`). -/
structure DecSt where
  ip     : Nat
  out    : List UInt8
  done   : Bool
  status : DecStatus
  deriving DecidableEq, Repr

/-- Initial decoder state (`DecSt()`). -/
def DecSt.init : DecSt :=
  { ip := 0, out := [], done := false, status := .ok }

/-- High 4-bit nibble of an LZ4 token byte (base literal length). -/
def tokenLitNibble (tok : UInt8) : Nat :=
  tok.toNat / 16

/-- Low 4-bit nibble of an LZ4 token byte (base match length minus `minMatch`). -/
def tokenMatchNibble (tok : UInt8) : Nat :=
  tok.toNat % 16

/-- 16-bit little-endian match distance decoded from two bytes. -/
def readU16LE (b0 b1 : UInt8) : Nat :=
  b0.toNat + b1.toNat * 256

/-- Total byte lookup with 0 sentinel (mirrors `b_at` / `a_at`). -/
def byteAt (xs : List UInt8) (i : Nat) : UInt8 :=
  xs.getD i 0

/-- Slice append `out ++ src[pos .. pos + len)` (mirrors `push_slice`). -/
def pushSlice (out src : List UInt8) (pos len : Nat) : List UInt8 :=
  out ++ (src.drop pos).take len

theorem tokenLitNibble_le (tok : UInt8) : tokenLitNibble tok ≤ nibbleMask := by
  unfold tokenLitNibble nibbleMask
  have h : tok.toNat < 256 := tok.toNat_lt
  omega

theorem tokenMatchNibble_le (tok : UInt8) : tokenMatchNibble tok ≤ nibbleMask := by
  unfold tokenMatchNibble nibbleMask
  have h : tok.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  omega

theorem readU16LE_le_maxDist (b0 b1 : UInt8) : readU16LE b0 b1 ≤ maxDist := by
  unfold readU16LE maxDist
  have h0 : b0.toNat < 256 := b0.toNat_lt
  have h1 : b1.toNat < 256 := b1.toNat_lt
  omega

theorem pushSlice_length (out src : List UInt8) (pos len : Nat)
    (h : pos + len ≤ src.length) :
    (pushSlice out src pos len).length = out.length + len := by
  unfold pushSlice
  simp [List.length_append, List.length_take, List.length_drop]
  omega

theorem pushSlice_prefix (out src : List UInt8) (pos len i : Nat) (hi : i < out.length) :
    (pushSlice out src pos len)[i]? = out[i]? := by
  unfold pushSlice
  rw [List.getElem?_append_left hi]

theorem pushSlice_getElem?_copied (out src : List UInt8) (pos len j : Nat)
    (hj : j < len) :
    (pushSlice out src pos len)[out.length + j]? = src[pos + j]? := by
  unfold pushSlice
  have hge : out.length ≤ out.length + j := Nat.le_add_right _ _
  rw [List.getElem?_append_right hge]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem?_take_of_lt hj, List.getElem?_drop]

/-! ## Part 2: Extra-Length Varint Decoder (`readExtraLen`) & Length Decoders -/

/-- Fuel-bounded total model of `read_extra_len` in `zed/lib/compress/lz4_stream.zed`. -/
def readExtraLenLoop (src : List UInt8) : Nat → Nat → Nat → Nat → LenRes
  | 0, pos, val, _cap =>
      { val := val, pos := pos, more := false, status := .err .truncated }
  | fuel + 1, pos, val, cap =>
      if h : pos < src.length then
        let b := (src[pos]'h).toNat
        let nv := val + b
        if nv > cap then
          { val := val, pos := pos, more := false, status := .err .outputOverflow }
        else if b == u8Mask then
          readExtraLenLoop src fuel (pos + 1) nv cap
        else
          { val := nv, pos := pos + 1, more := false, status := .ok }
      else
        { val := val, pos := pos, more := false, status := .err .truncated }

/-- Extra-length decoder with sufficient fuel `src.length - pos0 + 1` to reach EOF. -/
def readExtraLen (src : List UInt8) (pos0 base cap : Nat) : LenRes :=
  readExtraLenLoop src (src.length - pos0 + 1) pos0 base cap

/-- Decode literal length from token high nibble `ln0` and remaining output capacity `remCap`. -/
def decodeLitLen (src : List UInt8) (ip ln0 remCap : Nat) : LenRes :=
  if ln0 == nibbleMask then
    readExtraLen src (ip + 1) ln0 remCap
  else if ln0 > remCap then
    { val := 0, pos := ip + 1, more := false, status := .err .outputOverflow }
  else
    { val := ln0, pos := ip + 1, more := false, status := .ok }

/-- Decode match length from token low nibble `mn0` and remaining output capacity `mcap`. -/
def decodeMatchLen (src : List UInt8) (p1 mn0 mcap : Nat) : LenRes :=
  let bm := mn0 + minMatch
  if mn0 == nibbleMask then
    readExtraLen src (p1 + 2) bm mcap
  else if bm > mcap then
    { val := 0, pos := p1 + 2, more := false, status := .err .outputOverflow }
  else
    { val := bm, pos := p1 + 2, more := false, status := .ok }

theorem readExtraLenLoop_ok_invariants (src : List UInt8) :
    ∀ (fuel pos val cap : Nat),
      let r := readExtraLenLoop src fuel pos val cap
      r.status = .ok →
      val ≤ r.val ∧ r.val ≤ cap ∧ pos < r.pos ∧ r.pos ≤ src.length ∧ r.more = false := by
  intro fuel
  induction fuel with
  | zero =>
      intro pos val cap
      dsimp only
      intro h
      simp [readExtraLenLoop] at h
  | succ f ih =>
      intro pos val cap
      dsimp only
      intro h
      simp only [readExtraLenLoop] at h ⊢
      by_cases hpos : pos < src.length
      · simp only [hpos, ↓reduceDIte] at h ⊢
        by_cases hov : val + (src[pos]'hpos).toNat > cap
        · simp only [hov, ↓reduceIte] at h
          cases h
        · simp only [hov, ↓reduceIte] at h ⊢
          cases hcont : ((src[pos]'hpos).toNat == u8Mask) with
          | true =>
              simp only [hcont, ↓reduceIte] at h
              simp only [↓reduceIte]
              have hrec := ih (pos + 1) (val + (src[pos]'hpos).toNat) cap h
              refine ⟨by omega, hrec.2.1, by omega, hrec.2.2.2.1, hrec.2.2.2.2⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨by omega, by omega, by omega, by omega, trivial⟩
      · simp only [hpos, ↓reduceDIte] at h
        cases h

theorem readExtraLen_ok_invariants (src : List UInt8) (pos0 base cap : Nat)
    (hok : (readExtraLen src pos0 base cap).status = .ok) :
    let r := readExtraLen src pos0 base cap
    base ≤ r.val ∧ r.val ≤ cap ∧ pos0 < r.pos ∧ r.pos ≤ src.length ∧ r.more = false :=
  readExtraLenLoop_ok_invariants src (src.length - pos0 + 1) pos0 base cap hok

theorem readExtraLen_truncated_at_eof (src : List UInt8) (pos0 base cap : Nat)
    (heof : src.length ≤ pos0) :
    (readExtraLen src pos0 base cap).status = .err .truncated := by
  unfold readExtraLen
  have hsub : src.length - pos0 = 0 := Nat.sub_eq_zero_of_le heof
  rw [hsub]
  simp [readExtraLenLoop, Nat.not_lt.mpr heof]

theorem readExtraLen_overflow_if_base_exceeds_cap (src : List UInt8) (pos0 base cap : Nat)
    (hpos : pos0 < src.length) (hov : cap < base) :
    (readExtraLen src pos0 base cap).status = .err .outputOverflow := by
  unfold readExtraLen
  simp only [readExtraLenLoop, hpos, ↓reduceDIte]
  have hgt : base + (src[pos0]'hpos).toNat > cap := by omega
  simp [hgt]

theorem decodeLitLen_ok_bounds (src : List UInt8) (ip ln0 remCap : Nat)
    (hip : ip < src.length)
    (hok : (decodeLitLen src ip ln0 remCap).status = .ok) :
    (decodeLitLen src ip ln0 remCap).val ≤ remCap ∧
    ip < (decodeLitLen src ip ln0 remCap).pos ∧
    (decodeLitLen src ip ln0 remCap).pos ≤ src.length := by
  unfold decodeLitLen at hok ⊢
  cases h1 : (ln0 == nibbleMask) with
  | true =>
      simp only [h1, ↓reduceIte] at hok ⊢
      have h := readExtraLen_ok_invariants src (ip + 1) ln0 remCap hok
      exact ⟨h.2.1, by omega, h.2.2.2.1⟩
  | false =>
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      by_cases h2 : ln0 > remCap
      · simp only [h2, ↓reduceIte] at hok
        cases hok
      · simp only [h2, ↓reduceIte]
        exact ⟨by omega, by omega, by omega⟩

theorem decodeMatchLen_ok_bounds (src : List UInt8) (p1 mn0 mcap : Nat)
    (hp2 : p1 + 2 ≤ src.length)
    (hok : (decodeMatchLen src p1 mn0 mcap).status = .ok) :
    minMatch ≤ (decodeMatchLen src p1 mn0 mcap).val ∧
    (decodeMatchLen src p1 mn0 mcap).val ≤ mcap ∧
    p1 + 2 ≤ (decodeMatchLen src p1 mn0 mcap).pos ∧
    (decodeMatchLen src p1 mn0 mcap).pos ≤ src.length := by
  unfold decodeMatchLen at hok ⊢
  dsimp only at hok ⊢
  cases h1 : (mn0 == nibbleMask) with
  | true =>
      simp only [h1, ↓reduceIte] at hok ⊢
      have h := readExtraLen_ok_invariants src (p1 + 2) (mn0 + minMatch) mcap hok
      exact ⟨by omega, h.2.1, by omega, h.2.2.2.1⟩
  | false =>
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      by_cases h2 : mn0 + minMatch > mcap
      · simp only [h2, ↓reduceIte] at hok
        cases hok
      · simp only [h2, ↓reduceIte]
        exact ⟨by omega, by omega, by omega, by omega⟩

/-! ## Part 3: Overlapping RLE Match Copy (`copyMatch`) Exactness & Bounds Safety -/

/-- Single byte-by-byte match copy step (mirrors `acc.push(a_at(acc, acc.len - dist))`). -/
def copyMatchStep (acc : List UInt8) (dist : Nat) : List UInt8 :=
  acc ++ [byteAt acc (acc.length - dist)]

/-- Operational byte-by-byte LZ4 match copy (`copy_match` in `lz4_stream.zed`). -/
def copyMatch (out : List UInt8) (dist : Nat) : Nat → List UInt8
  | 0 => out
  | mlen + 1 => copyMatchStep (copyMatch out dist mlen) dist

/-- Proof-carrying bounds-checked match copy with zero sentinel fallback. -/
def copyMatchChecked (out : List UInt8) (dist : Nat)
    (hdist_pos : 1 ≤ dist) (hdist_le : dist ≤ out.length) :
    (mlen : Nat) → { res : List UInt8 // res.length = out.length + mlen }
  | 0 => ⟨out, by simp⟩
  | mlen + 1 =>
      let prev := copyMatchChecked out dist hdist_pos hdist_le mlen
      have hidx : prev.val.length - dist < prev.val.length := by
        have hlen := prev.property
        omega
      let b := prev.val[prev.val.length - dist]'hidx
      ⟨prev.val ++ [b], by simp [prev.property, Nat.add_assoc]⟩

/-- Direct closed-form periodic specification of overlapping LZ4 match copy. -/
def periodicCopySpec (out : List UInt8) (dist mlen : Nat) : List UInt8 :=
  out ++ (List.range mlen).map (fun j => byteAt out (out.length - dist + j % dist))

/-- Naive non-overlapping snapshot copy (unsound when `dist < mlen`). -/
def naiveSnapshotCopy (out : List UInt8) (dist mlen : Nat) : List UInt8 :=
  out ++ (out.drop (out.length - dist)).take mlen

theorem byteAt_eq_getElem (xs : List UInt8) (i : Nat) (h : i < xs.length) :
    byteAt xs i = xs[i]'h := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem copyMatch_length (out : List UInt8) (dist mlen : Nat) :
    (copyMatch out dist mlen).length = out.length + mlen := by
  induction mlen with
  | zero => simp [copyMatch]
  | succ k ih =>
      simp [copyMatch, copyMatchStep, ih, Nat.add_assoc]

/-- Bounds-checked proof-carrying match copy is bit-for-bit identical to `copyMatch`. -/
theorem copyMatchChecked_eq_copyMatch (out : List UInt8) (dist : Nat)
    (hdist_pos : 1 ≤ dist) (hdist_le : dist ≤ out.length) (mlen : Nat) :
    (copyMatchChecked out dist hdist_pos hdist_le mlen).val = copyMatch out dist mlen := by
  induction mlen with
  | zero => rfl
  | succ k ih =>
      simp only [copyMatchChecked, copyMatch, copyMatchStep]
      have hlen : (copyMatchChecked out dist hdist_pos hdist_le k).val.length = out.length + k :=
        (copyMatchChecked out dist hdist_pos hdist_le k).property
      have hidx : (copyMatchChecked out dist hdist_pos hdist_le k).val.length - dist <
          (copyMatchChecked out dist hdist_pos hdist_le k).val.length := by omega
      rw [← byteAt_eq_getElem _ _ hidx, ih]

/-- `copyMatch` strictly preserves all previously emitted prefix bytes `i < out.length`. -/
theorem copyMatch_prefix (out : List UInt8) (dist mlen i : Nat) (hi : i < out.length) :
    (copyMatch out dist mlen)[i]? = out[i]? := by
  induction mlen with
  | zero => rfl
  | succ k ih =>
      simp only [copyMatch, copyMatchStep]
      have hlt : i < (copyMatch out dist k).length := by
        rw [copyMatch_length]; omega
      rw [List.getElem?_append_left hlt, ih]

/-- Extension monotonicity: earlier copied bytes are never overwritten by later copy steps. -/
theorem copyMatch_extend_prefix (out : List UInt8) (dist k n i : Nat)
    (hkn : k ≤ n) (hi : i < out.length + k) :
    (copyMatch out dist n)[i]? = (copyMatch out dist k)[i]? := by
  induction n with
  | zero =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkn
      subst hk0; rfl
  | succ m ih =>
      by_cases hkm : k ≤ m
      · simp only [copyMatch, copyMatchStep]
        have hlt : i < (copyMatch out dist m).length := by
          rw [copyMatch_length]; omega
        rw [List.getElem?_append_left hlt, ih hkm]
      · have hkeq : k = m + 1 := by omega
        subst hkeq; rfl

/-- Exact LZ4 match recurrence: every copied byte at `out.length + j` equals the byte at `out.length + j - dist`. -/
theorem copyMatch_recurrence (out : List UInt8) (dist mlen j : Nat)
    (hdist_pos : 1 ≤ dist) (hdist_le : dist ≤ out.length) (hj : j < mlen) :
    (copyMatch out dist mlen)[out.length + j]? =
      (copyMatch out dist mlen)[out.length + j - dist]? := by
  have h1 : (copyMatch out dist mlen)[out.length + j]? =
      (copyMatch out dist (j + 1))[out.length + j]? :=
    copyMatch_extend_prefix out dist (j + 1) mlen (out.length + j) (by omega) (by omega)
  have h2 : (copyMatch out dist mlen)[out.length + j - dist]? =
      (copyMatch out dist j)[out.length + j - dist]? :=
    copyMatch_extend_prefix out dist j mlen (out.length + j - dist) (by omega) (by omega)
  rw [h1, h2]
  simp only [copyMatch, copyMatchStep]
  have hlen : (copyMatch out dist j).length = out.length + j := copyMatch_length out dist j
  have hge : (copyMatch out dist j).length ≤ out.length + j := by omega
  rw [List.getElem?_append_right hge]
  have hsub : out.length + j - (copyMatch out dist j).length = 0 := by omega
  rw [hsub]
  simp only [List.getElem?_cons_zero]
  have hidx : (copyMatch out dist j).length - dist < (copyMatch out dist j).length := by omega
  rw [byteAt_eq_getElem _ _ hidx]
  have hidx2 : out.length + j - dist < (copyMatch out dist j).length := by omega
  rw [List.getElem?_eq_getElem hidx2]
  congr 1
  simp only [hlen]

/-- Strong-induction helper for the exact periodic closed form of `copyMatch`. -/
private theorem copyMatch_periodic_aux (out : List UInt8) (dist mlen : Nat)
    (hdist_pos : 1 ≤ dist) (hdist_le : dist ≤ out.length) :
    ∀ j, j < mlen →
      (copyMatch out dist mlen)[out.length + j]? =
        out[out.length - dist + j % dist]? := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
      intro hj
      rw [copyMatch_recurrence out dist mlen j hdist_pos hdist_le hj]
      by_cases hjd : j < dist
      · have hlt : out.length + j - dist < out.length := by omega
        rw [copyMatch_prefix out dist mlen _ hlt]
        have hmod : j % dist = j := Nat.mod_eq_of_lt hjd
        have heq : out.length + j - dist = out.length - dist + j := by omega
        rw [hmod, heq]
      · have hge : dist ≤ j := Nat.le_of_not_lt hjd
        have hlt_j : j - dist < j := by omega
        have hlt_m : j - dist < mlen := by omega
        have heq : out.length + j - dist = out.length + (j - dist) := by omega
        rw [heq, ih (j - dist) hlt_j hlt_m]
        have h1 : (j - dist) + dist = j := by omega
        have hmod : (j - dist) % dist = j % dist :=
          calc (j - dist) % dist = ((j - dist) + dist) % dist := (Nat.add_mod_right _ _).symm
          _ = j % dist := by rw [h1]
        rw [hmod]

/-- Exact periodic closed form for every byte copied by `copyMatch` (overlapping or non-overlapping). -/
theorem copyMatch_periodic_exact (out : List UInt8) (dist mlen j : Nat)
    (hdist_pos : 1 ≤ dist) (hdist_le : dist ≤ out.length) (hj : j < mlen) :
    (copyMatch out dist mlen)[out.length + j]? =
      out[out.length - dist + j % dist]? :=
  copyMatch_periodic_aux out dist mlen hdist_pos hdist_le j hj

/-- Specialized RLE-1 exactness: when `dist = 1`, every copied byte equals the last byte of `out`. -/
theorem copyMatch_rle1_exact (out : List UInt8) (mlen j : Nat)
    (hne : 1 ≤ out.length) (hj : j < mlen) :
    (copyMatch out 1 mlen)[out.length + j]? = out[out.length - 1]? := by
  have h := copyMatch_periodic_exact out 1 mlen j (by omega) hne hj
  simp only [Nat.mod_one, Nat.add_zero] at h
  exact h

/-- Specialized non-overlapping exactness: when `mlen ≤ dist ≤ out.length`, `copyMatch` copies a contiguous slice. -/
theorem copyMatch_nonoverlap_exact (out : List UInt8) (dist mlen j : Nat)
    (hdist_pos : 1 ≤ dist) (hdist_le : dist ≤ out.length) (hno : mlen ≤ dist) (hj : j < mlen) :
    (copyMatch out dist mlen)[out.length + j]? = out[out.length - dist + j]? := by
  have h := copyMatch_periodic_exact out dist mlen j hdist_pos hdist_le hj
  have hmod : j % dist = j := Nat.mod_eq_of_lt (by omega)
  rw [hmod] at h
  exact h

/-- Full list equality: `copyMatch` equals the closed-form periodic specification `periodicCopySpec`. -/
theorem copyMatch_eq_periodicCopySpec (out : List UInt8) (dist mlen : Nat)
    (hdist_pos : 1 ≤ dist) (hdist_le : dist ≤ out.length) :
    copyMatch out dist mlen = periodicCopySpec out dist mlen := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < out.length
  · rw [copyMatch_prefix out dist mlen i hi]
    unfold periodicCopySpec
    rw [List.getElem?_append_left hi]
  · by_cases hi2 : i < out.length + mlen
    · let j := i - out.length
      have hj : j < mlen := by omega
      have hi_eq : i = out.length + j := by omega
      rw [hi_eq]
      rw [copyMatch_periodic_exact out dist mlen j hdist_pos hdist_le hj]
      unfold periodicCopySpec
      rw [List.getElem?_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hj, Option.map_some]
      have hmod_lt : j % dist < dist := Nat.mod_lt j (by omega)
      have hidx : out.length - dist + j % dist < out.length := by omega
      rw [byteAt_eq_getElem out _ hidx, List.getElem?_eq_getElem hidx]
    · have hlen1 : (copyMatch out dist mlen).length ≤ i := by
        rw [copyMatch_length]; omega
      have hlen2 : (periodicCopySpec out dist mlen).length ≤ i := by
        unfold periodicCopySpec
        simp [List.length_append, List.length_map, List.length_range]
        omega
      rw [List.getElem?_eq_none hlen1, List.getElem?_eq_none hlen2]

/-- When `mlen ≤ dist ≤ out.length` (non-overlapping), `copyMatch` agrees with `naiveSnapshotCopy`. -/
theorem copyMatch_eq_naiveSnapshotCopy_when_nonoverlap (out : List UInt8) (dist mlen : Nat)
    (hdist_pos : 1 ≤ dist) (hdist_le : dist ≤ out.length) (hno : mlen ≤ dist) :
    copyMatch out dist mlen = naiveSnapshotCopy out dist mlen := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < out.length
  · rw [copyMatch_prefix out dist mlen i hi]
    unfold naiveSnapshotCopy
    rw [List.getElem?_append_left hi]
  · by_cases hi2 : i < out.length + mlen
    · let j := i - out.length
      have hj : j < mlen := by omega
      have hi_eq : i = out.length + j := by omega
      rw [hi_eq]
      rw [copyMatch_nonoverlap_exact out dist mlen j hdist_pos hdist_le hno hj]
      unfold naiveSnapshotCopy
      rw [List.getElem?_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
      rw [List.getElem?_take_of_lt hj, List.getElem?_drop]
    · have hlen1 : (copyMatch out dist mlen).length ≤ i := by
        rw [copyMatch_length]; omega
      have hlen2 : (naiveSnapshotCopy out dist mlen).length ≤ i := by
        unfold naiveSnapshotCopy
        simp [List.length_append, List.length_take, List.length_drop]
        omega
      rw [List.getElem?_eq_none hlen1, List.getElem?_eq_none hlen2]

/-! ## Part 4: LZ4 Block Step (`decBlockStep`) & Multi-Step Decompressor (`lz4DecompressBlock`) -/

/-- Match phase of a block step after literals have been copied into `o1` ending at `p1`. -/
def decMatchPhase (src : List UInt8) (st : DecSt) (maxOut mn0 p1 : Nat) (o1 : List UInt8) : DecSt :=
  if p1 == src.length then
    if mn0 != 0 then
      { st with status := .err .truncated }
    else
      { ip := p1, out := o1, done := true, status := .ok }
  else if hp2 : p1 + 2 ≤ src.length then
    let b0 := src[p1]'(by omega)
    let b1 := src[p1 + 1]'(by omega)
    let dist := readU16LE b0 b1
    if dist == 0 || dist > o1.length then
      { st with status := .err .corruptHeader }
    else
      let mcap := maxOut - o1.length
      let mr := decodeMatchLen src p1 mn0 mcap
      match mr.status with
      | .err e => { st with status := .err e }
      | .ok =>
          { ip := mr.pos
            out := copyMatch o1 dist mr.val
            done := (mr.pos == src.length)
            status := .ok }
  else
    { st with status := .err .truncated }

/-- Single sequence step mirroring `dec_block_step` in `zed/lib/compress/lz4_stream.zed`. -/
def decBlockStep (src : List UInt8) (st : DecSt) (maxOut : Nat) : DecSt :=
  if htok : st.ip < src.length then
    let tok := src[st.ip]'htok
    let ln0 := tokenLitNibble tok
    let mn0 := tokenMatchNibble tok
    let remCap := maxOut - st.out.length
    let lr := decodeLitLen src st.ip ln0 remCap
    match lr.status with
    | .err e => { st with status := .err e }
    | .ok =>
        if lr.pos + lr.val > src.length then
          { st with status := .err .truncated }
        else
          let o1 := pushSlice st.out src lr.pos lr.val
          let p1 := lr.pos + lr.val
          decMatchPhase src st maxOut mn0 p1 o1
  else
    { st with status := .err .truncated }

/-- Fuel-bounded multi-step block decompression loop. -/
def lz4DecompressLoop (src : List UInt8) (maxOut : Nat) : Nat → DecSt → DecSt
  | 0, st => st
  | fuel + 1, st =>
      if !st.done && st.status == .ok && st.ip < src.length then
        lz4DecompressLoop src maxOut fuel (decBlockStep src st maxOut)
      else
        st

/-- Full LZ4 block decompressor mirroring `lz4_decompress_block` in `zed/lib/compress/lz4_stream.zed`. -/
def lz4DecompressBlock (src : List UInt8) (maxOut : Nat) : DecSt :=
  if src.length == 0 then
    { ip := 0, out := [], done := true, status := .ok }
  else
    lz4DecompressLoop src maxOut src.length DecSt.init

/-- Well-formedness invariant maintained across every step of `lz4DecompressBlock`. -/
structure DecStInv (src : List UInt8) (maxOut : Nat) (st : DecSt) : Prop where
  ip_le       : st.ip ≤ src.length
  out_le      : st.out.length ≤ maxOut
  done_at_eof : st.done = true → st.status = .ok → st.ip = src.length

theorem decStInv_init (src : List UInt8) (maxOut : Nat) :
    DecStInv src maxOut DecSt.init := by
  exact ⟨Nat.zero_le _, Nat.zero_le _, by simp [DecSt.init]⟩

/-- Invariant preservation, strict progress, and prefix monotonicity for `decMatchPhase`. -/
theorem decMatchPhase_sound (src : List UInt8) (st : DecSt) (maxOut mn0 p1 : Nat) (o1 : List UInt8)
    (hinv : DecStInv src maxOut st)
    (hp1_gt : st.ip < p1) (hp1_le : p1 ≤ src.length)
    (ho1_le : o1.length ≤ maxOut) (ho1_ge : st.out.length ≤ o1.length)
    (ho1_pref : ∀ i, i < st.out.length → o1[i]? = st.out[i]?) :
    let st' := decMatchPhase src st maxOut mn0 p1 o1
    DecStInv src maxOut st' ∧
    (st'.status = .ok →
      st.ip < st'.ip ∧
      (∀ i, i < st.out.length → st'.out[i]? = st.out[i]?)) := by
  unfold decMatchPhase
  cases heof : (p1 == src.length) with
  | true =>
      simp only [↓reduceIte]
      have hp1_eq : p1 = src.length := beq_iff_eq.mp heof
      cases hmn : (mn0 != 0) with
      | true =>
          simp only [↓reduceIte]
          refine ⟨⟨hinv.ip_le, hinv.out_le, ?_⟩, ?_⟩
          · intro _ hcontra; cases hcontra
          · intro hcontra; cases hcontra
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨⟨hp1_le, ho1_le, ?_⟩, ?_⟩
          · intro _ _; exact hp1_eq
          · intro _; exact ⟨hp1_gt, ho1_pref⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hp2 : p1 + 2 ≤ src.length
      · simp only [hp2, ↓reduceDIte]
        cases hbad : (readU16LE (src[p1]'(by omega)) (src[p1 + 1]'(by omega)) == 0 ||
            decide (readU16LE (src[p1]'(by omega)) (src[p1 + 1]'(by omega)) > o1.length)) with
        | true =>
            simp only [↓reduceIte]
            refine ⟨⟨hinv.ip_le, hinv.out_le, ?_⟩, ?_⟩
            · intro _ hcontra; cases hcontra
            · intro hcontra; cases hcontra
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hmr : (decodeMatchLen src p1 mn0 (maxOut - o1.length)).status with
            | err e =>
                refine ⟨⟨hinv.ip_le, hinv.out_le, ?_⟩, ?_⟩
                · intro _ hcontra; cases hcontra
                · intro hcontra; cases hcontra
            | ok =>
                dsimp only
                have hmr_b := decodeMatchLen_ok_bounds src p1 mn0 (maxOut - o1.length) hp2 hmr
                have hout_len : (copyMatch o1 (readU16LE (src[p1]'(by omega)) (src[p1 + 1]'(by omega)))
                    (decodeMatchLen src p1 mn0 (maxOut - o1.length)).val).length =
                    o1.length + (decodeMatchLen src p1 mn0 (maxOut - o1.length)).val :=
                  copyMatch_length _ _ _
                refine ⟨⟨hmr_b.2.2.2, by simp only; omega, ?_⟩, ?_⟩
                · intro hdone _
                  exact beq_iff_eq.mp hdone
                · intro _
                  refine ⟨by omega, ?_⟩
                  intro i hi
                  have hi1 : i < o1.length := by omega
                  rw [copyMatch_prefix _ _ _ i hi1]
                  exact ho1_pref i hi
      · simp only [hp2, ↓reduceDIte]
        refine ⟨⟨hinv.ip_le, hinv.out_le, ?_⟩, ?_⟩
        · intro _ hcontra; cases hcontra
        · intro hcontra; cases hcontra

/-- Core preservation + strict progress + prefix monotonicity theorem for `decBlockStep`. -/
theorem decBlockStep_sound (src : List UInt8) (st : DecSt) (maxOut : Nat)
    (hinv : DecStInv src maxOut st)
    (hip : st.ip < src.length) :
    let st' := decBlockStep src st maxOut
    DecStInv src maxOut st' ∧
    (st'.status = .ok →
      st.ip < st'.ip ∧
      (∀ i, i < st.out.length → st'.out[i]? = st.out[i]?)) := by
  unfold decBlockStep
  simp only [hip, ↓reduceDIte]
  cases hlr : (decodeLitLen src st.ip (tokenLitNibble (src[st.ip]'hip)) (maxOut - st.out.length)).status with
  | err e =>
      refine ⟨⟨hinv.ip_le, hinv.out_le, ?_⟩, ?_⟩
      · intro _ hcontra; cases hcontra
      · intro hcontra; cases hcontra
  | ok =>
      have hlr_b := decodeLitLen_ok_bounds src st.ip
        (tokenLitNibble (src[st.ip]'hip)) (maxOut - st.out.length) hip hlr
      by_cases htrunc_lit :
          (decodeLitLen src st.ip (tokenLitNibble (src[st.ip]'hip)) (maxOut - st.out.length)).pos +
          (decodeLitLen src st.ip (tokenLitNibble (src[st.ip]'hip)) (maxOut - st.out.length)).val >
          src.length
      · simp only [htrunc_lit, ↓reduceIte]
        refine ⟨⟨hinv.ip_le, hinv.out_le, ?_⟩, ?_⟩
        · intro _ hcontra; cases hcontra
        · intro hcontra; cases hcontra
      · simp only [htrunc_lit, ↓reduceIte]
        have ho1_len : (pushSlice st.out src
            (decodeLitLen src st.ip (tokenLitNibble (src[st.ip]'hip)) (maxOut - st.out.length)).pos
            (decodeLitLen src st.ip (tokenLitNibble (src[st.ip]'hip)) (maxOut - st.out.length)).val).length =
            st.out.length +
            (decodeLitLen src st.ip (tokenLitNibble (src[st.ip]'hip)) (maxOut - st.out.length)).val :=
          pushSlice_length st.out src _ _ (by omega)
        have hout_le := hinv.out_le
        exact decMatchPhase_sound src st maxOut (tokenMatchNibble (src[st.ip]'hip)) _ _
          hinv (by omega) (by omega) (by omega) (by omega)
          (fun i hi => pushSlice_prefix st.out src _ _ i hi)

/-- Multi-step loop invariant preservation and full termination at EOF when `.ok`. -/
theorem lz4DecompressLoop_sound (src : List UInt8) (maxOut : Nat) :
    ∀ (fuel : Nat) (st : DecSt),
      DecStInv src maxOut st →
      src.length - st.ip ≤ fuel →
      let fin := lz4DecompressLoop src maxOut fuel st
      DecStInv src maxOut fin ∧
      (fin.status = .ok → fin.ip = src.length) := by
  intro fuel
  induction fuel with
  | zero =>
      intro st hinv hfuel
      simp only [lz4DecompressLoop]
      refine ⟨hinv, ?_⟩
      intro _
      have := hinv.ip_le
      omega
  | succ f ih =>
      intro st hinv hfuel
      simp only [lz4DecompressLoop]
      cases hcond : (!st.done && st.status == .ok && decide (st.ip < src.length)) with
      | true =>
          simp only [↓reduceIte]
          have hip : st.ip < src.length := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            exact hcond.2
          have hstep := decBlockStep_sound src st maxOut hinv hip
          cases hst' : (decBlockStep src st maxOut).status with
          | ok =>
              have hprog := (hstep.2 hst').1
              exact ih (decBlockStep src st maxOut) hstep.1 (by omega)
          | err e =>
              have hstop : lz4DecompressLoop src maxOut f (decBlockStep src st maxOut) =
                  decBlockStep src st maxOut := by
                cases f with
                | zero => rfl
                | succ f' => simp [lz4DecompressLoop, hst']
              rw [hstop]
              refine ⟨hstep.1, ?_⟩
              intro hcontra; rw [hst'] at hcontra; cases hcontra
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨hinv, ?_⟩
          intro hok
          cases hdone : st.done with
          | true => exact hinv.done_at_eof hdone hok
          | false =>
              have hnotlt : ¬ (st.ip < src.length) := by
                intro hlt
                simp [hdone, hok, hlt] at hcond
              have := hinv.ip_le
              omega

/-- End-to-end safety and termination theorem for `lz4DecompressBlock`. -/
theorem lz4DecompressBlock_sound (src : List UInt8) (maxOut : Nat) :
    let fin := lz4DecompressBlock src maxOut
    DecStInv src maxOut fin ∧
    fin.out.length ≤ maxOut ∧
    (fin.status = .ok → fin.ip = src.length) := by
  unfold lz4DecompressBlock
  cases hempty : (src.length == 0) with
  | true =>
      simp only [↓reduceIte]
      have h0 : src.length = 0 := beq_iff_eq.mp hempty
      refine ⟨⟨by simp, Nat.zero_le _, by intro _ _; simp [h0]⟩, Nat.zero_le _, ?_⟩
      intro _; simp [h0]
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hloop := lz4DecompressLoop_sound src maxOut src.length DecSt.init
        (decStInv_init src maxOut) (by simp [DecSt.init])
      exact ⟨hloop.1, hloop.1.out_le, hloop.2⟩

/-! ## Part 5: Structured Sequence IR (`Lz4ShortSeq`) & Valid Overlapping Match Execution Exactness -/

/-- Structured LZ4 block sequence (short-form literals `< 15` and optional short-form match `4..18`). -/
structure Lz4ShortSeq where
  literals  : List UInt8
  matchSpec : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- Encode a valid short-form LZ4 sequence into raw block bytes. -/
def encodeShortSeq (seq : Lz4ShortSeq) : List UInt8 :=
  let ln := seq.literals.length
  match seq.matchSpec with
  | none =>
      [UInt8.ofNat (ln * 16)] ++ seq.literals
  | some (dist, mlen) =>
      let mn := mlen - minMatch
      let tok := UInt8.ofNat (ln * 16 + mn)
      let d0 := UInt8.ofNat (dist % 256)
      let d1 := UInt8.ofNat (dist / 256)
      ([tok] ++ seq.literals) ++ [d0, d1]

/-- Direct reference semantics of an LZ4 sequence using `periodicCopySpec`. -/
def evalShortSeq (out : List UInt8) (seq : Lz4ShortSeq) : List UInt8 :=
  let o1 := out ++ seq.literals
  match seq.matchSpec with
  | none => o1
  | some (dist, mlen) => periodicCopySpec o1 dist mlen

private theorem toNat_ofNat_lt (n : Nat) (h : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

private theorem getElem_shortSeq_d0 (tok d0 d1 : UInt8) (lits : List UInt8)
    (h : 1 + lits.length < (([tok] ++ lits) ++ [d0, d1]).length) :
    (([tok] ++ lits) ++ [d0, d1])[1 + lits.length]'h = d0 := by
  have hlen : ([tok] ++ lits).length = 1 + lits.length := by simp; omega
  rw [List.getElem_append_right (by omega)]
  have hsub : 1 + lits.length - (lits.length + 1) = 0 := by omega
  simp [hsub]

private theorem getElem_shortSeq_d1 (tok d0 d1 : UInt8) (lits : List UInt8)
    (h : 1 + lits.length + 1 < (([tok] ++ lits) ++ [d0, d1]).length) :
    (([tok] ++ lits) ++ [d0, d1])[1 + lits.length + 1]'h = d1 := by
  have hlen : ([tok] ++ lits).length = 1 + lits.length := by simp; omega
  rw [List.getElem_append_right (by omega)]
  have hsub : 1 + lits.length + 1 - (lits.length + 1) = 1 := by omega
  simp [hsub]

/-- Round-trip exactness: decoding an encoded short-form LZ4 match sequence succeeds and equals `periodicCopySpec`. -/
theorem decBlockStep_encodeShortSeq_match_exact
    (out lits : List UInt8) (dist mlen maxOut : Nat)
    (hln : lits.length < nibbleMask)
    (hml_lo : minMatch ≤ mlen) (hml_hi : mlen < minMatch + nibbleMask)
    (hdist_pos : 1 ≤ dist) (hdist_le : dist ≤ out.length + lits.length) (hdist_max : dist ≤ maxDist)
    (hcap : out.length + lits.length + mlen ≤ maxOut) :
    let seq : Lz4ShortSeq := { literals := lits, matchSpec := some (dist, mlen) }
    let src := encodeShortSeq seq
    let st0 : DecSt := { ip := 0, out := out, done := false, status := .ok }
    decBlockStep src st0 maxOut =
      { ip := src.length
        out := evalShortSeq out seq
        done := true
        status := .ok } := by
  intro seq src st0
  have hsrc_len : src.length = 1 + lits.length + 2 := by
    simp [src, seq, encodeShortSeq]; omega
  have h0lt : 0 < src.length := by omega
  have htok_lt : lits.length * 16 + (mlen - minMatch) < 256 := by
    unfold nibbleMask minMatch at *; omega
  have htok_val : (src[0]'h0lt).toNat = lits.length * 16 + (mlen - minMatch) := by
    simp only [src, seq, encodeShortSeq]
    exact toNat_ofNat_lt _ htok_lt
  have hln_dec : tokenLitNibble (src[0]'h0lt) = lits.length := by
    unfold tokenLitNibble
    rw [htok_val]
    unfold nibbleMask minMatch at *; omega
  have hmn_dec : tokenMatchNibble (src[0]'h0lt) = mlen - minMatch := by
    unfold tokenMatchNibble
    rw [htok_val]
    unfold nibbleMask minMatch at *; omega
  have hln_ne : (lits.length == nibbleMask) = false := by
    simp [Nat.ne_of_lt hln]
  have hln_le_rem : ¬ (lits.length > maxOut - out.length) := by omega
  have hlr_eq : decodeLitLen src 0 lits.length (maxOut - out.length) =
      { val := lits.length, pos := 1, more := false, status := .ok } := by
    unfold decodeLitLen
    simp [hln_ne, hln_le_rem]
  have hlit_in_src : ¬ (1 + lits.length > src.length) := by omega
  have hp1_ne_eof : (1 + lits.length == src.length) = false := by
    simp; omega
  have hp2_le : 1 + lits.length + 2 ≤ src.length := by omega
  have hd0_val : (src[1 + lits.length]'(by omega)).toNat = dist % 256 := by
    have hidx : src[1 + lits.length]'(by omega) = UInt8.ofNat (dist % 256) :=
      getElem_shortSeq_d0 _ _ _ lits (by simp [src, seq, encodeShortSeq] at hsrc_len ⊢; omega)
    rw [hidx]
    exact toNat_ofNat_lt _ (Nat.mod_lt _ (by decide))
  have hd1_val : (src[1 + lits.length + 1]'(by omega)).toNat = dist / 256 := by
    have hidx : src[1 + lits.length + 1]'(by omega) = UInt8.ofNat (dist / 256) :=
      getElem_shortSeq_d1 _ _ _ lits (by simp [src, seq, encodeShortSeq] at hsrc_len ⊢; omega)
    rw [hidx]
    have hdiv_lt : dist / 256 < 256 := by unfold maxDist at hdist_max; omega
    exact toNat_ofNat_lt _ hdiv_lt
  have hdist_dec : readU16LE (src[1 + lits.length]'(by omega)) (src[1 + lits.length + 1]'(by omega)) = dist := by
    unfold readU16LE
    rw [hd0_val, hd1_val]
    omega
  have ho1_eq : pushSlice out src 1 lits.length = out ++ lits := by
    unfold pushSlice
    congr 1
    simp only [src, seq, encodeShortSeq]
    rw [List.append_assoc]
    simp [List.drop_succ_cons]
  have hmn_ne : (mlen - minMatch == nibbleMask) = false := by
    simp; omega
  have hbm_eq : mlen - minMatch + minMatch = mlen := by omega
  have hmr_eq : decodeMatchLen src (1 + lits.length) (mlen - minMatch) (maxOut - (out ++ lits).length) =
      { val := mlen, pos := 1 + lits.length + 2, more := false, status := .ok } := by
    unfold decodeMatchLen
    simp [hmn_ne, hbm_eq]
    omega
  have hdist_ok : (dist == 0 || decide (dist > (out ++ lits).length)) = false := by
    simp [List.length_append]; omega
  unfold decBlockStep decMatchPhase
  simp only [st0, h0lt, ↓reduceDIte, hln_dec, hmn_dec, hlr_eq, hlit_in_src, ↓reduceIte,
    hp1_ne_eof, Bool.false_eq_true, hp2_le, ho1_eq, hdist_dec, hdist_ok, hmr_eq]
  have hdone : (1 + lits.length + 2 == src.length) = true := by
    simp [hsrc_len]
  rw [hdone]
  simp only [evalShortSeq, seq]
  congr 1
  · omega
  · exact copyMatch_eq_periodicCopySpec (out ++ lits) dist mlen hdist_pos
      (by simp [List.length_append]; exact hdist_le)

/-! ## Part 6: Concrete Negative-Control Counterexample / Refutation Theorems -/

/-- Negative Control 1: Zero match offset (`dist = 0`, offset bytes `[0x00, 0x00]`) is rejected with `#corruptHeader`. -/
theorem neg_ctrl_1_zero_offset_rejected :
    let src : List UInt8 := [0x10, 0x41, 0x00, 0x00]
    (lz4DecompressBlock src 64).status = .err .corruptHeader := by
  decide

/-- Negative Control 2: Match offset exceeding current output length (`dist = 3 > o1.length = 2`) is rejected with `#corruptHeader`. -/
theorem neg_ctrl_2_offset_exceeds_output_rejected :
    let src : List UInt8 := [0x20, 0x41, 0x42, 0x03, 0x00]
    (lz4DecompressBlock src 64).status = .err .corruptHeader := by
  decide

/-- Negative Control 3: Match length exceeding remaining output capacity (`2 + 4 = 6 > maxOut = 5`) is rejected with `#outputOverflow`. -/
theorem neg_ctrl_3_match_output_overflow_rejected :
    let src : List UInt8 := [0x20, 0x41, 0x42, 0x01, 0x00]
    (lz4DecompressBlock src 5).status = .err .outputOverflow := by
  decide

/-- Negative Control 4: Truncated stream ending with non-zero match nibble or only 1 offset byte is rejected with `#truncated`. -/
theorem neg_ctrl_4_truncated_stream_rejected :
    let src_nonzero_match_at_eof : List UInt8 := [0x11, 0x41]
    let src_one_offset_byte : List UInt8 := [0x10, 0x41, 0x01]
    (lz4DecompressBlock src_nonzero_match_at_eof 64).status = .err .truncated ∧
    (lz4DecompressBlock src_one_offset_byte 64).status = .err .truncated := by
  decide

/-- Negative Control 5: Refutation of naive non-overlapping snapshot copy (`memcpy`) on overlapping RLE match (`dist = 2 < mlen = 5`). -/
theorem neg_ctrl_5_naive_snapshot_copy_unsound_on_overlap :
    let out : List UInt8 := [0x41, 0x42]
    copyMatch out 2 5 = [0x41, 0x42, 0x41, 0x42, 0x41, 0x42, 0x41] ∧
    copyMatch out 2 5 = periodicCopySpec out 2 5 ∧
    naiveSnapshotCopy out 2 5 ≠ copyMatch out 2 5 := by
  decide

/-- Concrete positive witness: full block decompression of an overlapping RLE-2 match produces exact periodic output. -/
theorem positive_witness_overlap_rle2_block :
    let src : List UInt8 := [0x21, 0x41, 0x42, 0x02, 0x00]
    lz4DecompressBlock src 16 =
      { ip := 5
        out := [0x41, 0x42, 0x41, 0x42, 0x41, 0x42, 0x41]
        done := true
        status := .ok } := by
  decide

/-! ## Part 7: Master Soundness Theorem & Axiom Verification -/

/-- Master Soundness Theorem for LZ4 Block Decompressor Match-Offset/Length Bounds & Overlapping RLE Copy Exactness. -/
theorem lz4_overlap_match_copy_bounds_master_sound :
    -- (1) Extra-length varint decoder bounds
    (∀ src pos0 base cap,
      (readExtraLen src pos0 base cap).status = .ok →
      base ≤ (readExtraLen src pos0 base cap).val ∧
      (readExtraLen src pos0 base cap).val ≤ cap ∧
      pos0 < (readExtraLen src pos0 base cap).pos ∧
      (readExtraLen src pos0 base cap).pos ≤ src.length) ∧
    -- (2) Checked match copy equals operational `copyMatch` and exact periodic closed form `periodicCopySpec`
    (∀ out dist mlen (hpos : 1 ≤ dist) (hle : dist ≤ out.length),
      (copyMatchChecked out dist hpos hle mlen).val = copyMatch out dist mlen ∧
      copyMatch out dist mlen = periodicCopySpec out dist mlen ∧
      (copyMatch out dist mlen).length = out.length + mlen) ∧
    -- (3) Per-byte periodic exactness (subsuming overlapping RLE and non-overlapping matches)
    (∀ out dist mlen j, 1 ≤ dist → dist ≤ out.length → j < mlen →
      (copyMatch out dist mlen)[out.length + j]? = out[out.length - dist + j % dist]?) ∧
    -- (4) Full block decompressor invariant, output-capacity safety, and EOF termination on `.ok`
    (∀ src maxOut,
      DecStInv src maxOut (lz4DecompressBlock src maxOut) ∧
      (lz4DecompressBlock src maxOut).out.length ≤ maxOut ∧
      ((lz4DecompressBlock src maxOut).status = .ok →
        (lz4DecompressBlock src maxOut).ip = src.length)) ∧
    -- (5) Negative-control refutations hold
    ((lz4DecompressBlock [0x10, 0x41, 0x00, 0x00] 64).status = .err .corruptHeader ∧
     (lz4DecompressBlock [0x20, 0x41, 0x42, 0x03, 0x00] 64).status = .err .corruptHeader ∧
     (lz4DecompressBlock [0x20, 0x41, 0x42, 0x01, 0x00] 5).status = .err .outputOverflow ∧
     naiveSnapshotCopy [0x41, 0x42] 2 5 ≠ copyMatch [0x41, 0x42] 2 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro src pos0 base cap hok
    have h := readExtraLen_ok_invariants src pos0 base cap hok
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · intro out dist mlen hpos hle
    exact ⟨copyMatchChecked_eq_copyMatch out dist hpos hle mlen,
           copyMatch_eq_periodicCopySpec out dist mlen hpos hle,
           copyMatch_length out dist mlen⟩
  · intro out dist mlen j hpos hle hj
    exact copyMatch_periodic_exact out dist mlen j hpos hle hj
  · intro src maxOut
    exact lz4DecompressBlock_sound src maxOut
  · exact ⟨neg_ctrl_1_zero_offset_rejected,
           neg_ctrl_2_offset_exceeds_output_rejected,
           neg_ctrl_3_match_output_overflow_rejected,
           neg_ctrl_5_naive_snapshot_copy_unsound_on_overlap.2.2⟩

#print axioms ZedVerify.Lz4OverlapMatchCopyBoundsSound.lz4_overlap_match_copy_bounds_master_sound

end ZedVerify.Lz4OverlapMatchCopyBoundsSound
