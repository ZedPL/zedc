/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Pure String/Bytes Slice Fusion (`s[a..b][c..d] == s[a+c..a+d]`),
  Constant-String Comparison Folding, UTF-8 Scalar-Boundary Preservation,
  and Perceus RC-Balanced CFG/IR Optimization Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/StrBytesSliceOptSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Pure Byte-Sequence Slice Semantics, Fusion & 64-Bit Overflow Safety
      - Fail-closed `SliceTrap` / `SliceResult` semantics
      - `rawSlice_length`, `rawSlice_getElem?`, `rawSlice_fusion`, `rawSlice_append_split`
      - `checkedByteSlice_fusion_exact`: exact value-and-trap equivalence of
        `s[a..b][c..d]` and `fusedByteSlice s a b c d`
      - `checkedByteSlice_fusion_triple`: 3-level nested slice fusion
      - `u64_add_no_wrap_of_slice_bounds` & `u64_slice_fusion_exact`: 64-bit `BitVec`
        bounds checking with zero unsigned wraparound

    Part 2 — RFC 3629 UTF-8 Well-Formedness & Scalar-Boundary Preservation
      - Inductive RFC 3629 grammar `Utf8Valid` (1/2/3/4-byte scalars, overlong &
        UTF-16 surrogate `U+D800..U+DFFF` & `> U+10FFFF` exclusion)
      - Executable decidable validator `isValidUtf8` with `isValidUtf8_iff_Utf8Valid`
      - `utf8Valid_split_iff_boundary`: `isCharBoundary s i = true ↔ Utf8Valid (take i) ∧ Utf8Valid (drop i)`
      - `utf8Valid_rawSlice_of_boundaries` & `isCharBoundary_rawSlice_iff`
      - `checkedUtf8Slice_preserves_utf8Valid` & `checkedUtf8Slice_fusion_exact`

    Part 3 — Constant-String Comparison Folding & UTF-8 Order Preservation
      - Lexicographical unsigned byte comparison `byteSeqCmp` (`eq`, `ne`, `lt`, `le`)
      - `utf8_byte_order_eq_scalar_order`: byte-level UTF-8 order equals Unicode scalar order
      - `const_cmp_fold_sound`, `const_slice_cmp_fold_sound`, `empty_slice_cmp_fold_sound`

    Part 4 — Perceus RC Heap, Inductive IR/CFG Operational Semantics & Optimization Soundness
      - Immutable `immBytes` / `immStr` / `sliceView` vs mutable `mutBuf` heap objects
      - Structural heap & UTF-8 well-formedness invariant `HeapWF`
      - Inductive big-step block & CFG semantics (`ExecBlock`, `ExecCfg`)
      - `execInstr_preserves_HeapWF`
      - `ir_slice_fusion_bytes_sound_and_rc_balanced` (exact Perceus RC conservation)
      - `ir_slice_fusion_str_sound_and_rc_balanced` (UTF-8 boundary + RC conservation)
      - `ir_const_str_cmp_fold_sound_and_rc_balanced` (zero leaked temp string handles)
      - `cfg_opt_pass_sound`: end-to-end CFG optimization preservation

    Part 5 — Concrete Negative-Control Counterexample Theorems (Proving Every Guard Is Necessary)
      - Missing inner bound check (`d > b - a`)
      - Missing outer bound check (`b > len` with empty inner slice)
      - Missing 64-bit overflow guard (`BitVec 64` wraparound)
      - Slicing UTF-8 mid-scalar on continuation byte
      - Overlong & surrogate & above-`U+10FFFF` UTF-8 rejection
      - Constant comparison folding eliding an out-of-bounds slice trap
      - Eliminating a live intermediate slice handle breaks RC & value
      - Fusing slices across a mutable buffer write diverges

    Part 6 — Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/StrBytesSliceOptSound.lean
-/

namespace ZedVerify.StrBytesSliceOptSound

theorem nat_beq_false {a b : Nat} (h : a ≠ b) : (a == b) = false :=
  beq_false_of_ne h

/-! ============================================================================
    Part 1: Pure Byte-Sequence Slice Semantics, Fusion & 64-Bit Overflow Safety
    ============================================================================ -/

/-- Canonical immutable byte sequence backing both `S1Bytes` and `S1Str`. -/
abbrev ByteSeq := List UInt8

/-- Fail-closed trap categories for string/bytes slicing and IR operations. -/
inductive SliceTrap where
  | outOfBounds
  | overflow
  | badUtf8Boundary
  | badUtf8Literal
  | nullHandle
  | danglingHandle
  | typeMismatch
  deriving DecidableEq, Repr

/-- Deterministic result of a fail-closed operation: either `ok v` or `trap e`. -/
inductive SliceResult (α : Type) where
  | ok (val : α)
  | trap (err : SliceTrap)
  deriving DecidableEq, Repr

/-- Monadic bind for fail-closed `SliceResult` (propagates the first trap). -/
def SliceResult.bind {α β : Type} (r : SliceResult α) (f : α → SliceResult β) : SliceResult β :=
  match r with
  | .ok v => f v
  | .trap e => .trap e

/-- Raw unchecked slice `s[a..b]` defined via `List.drop` and `List.take`. -/
def rawSlice (s : ByteSeq) (a b : Nat) : ByteSeq :=
  (s.drop a).take (b - a)

/-- Fail-closed checked byte slice `s[a..b]` requiring `a ≤ b ≤ s.length`. -/
def checkedByteSlice (s : ByteSeq) (a b : Nat) : SliceResult ByteSeq :=
  if a ≤ b ∧ b ≤ s.length then
    .ok (rawSlice s a b)
  else
    .trap .outOfBounds

/-- Fail-closed fused byte slice for `s[a..b][c..d]`:
    verifies BOTH outer bounds (`a ≤ b ≤ s.length`) and inner bounds
    (`c ≤ d ≤ b - a`) before slicing directly at `[a + c .. a + d]`. -/
def fusedByteSlice (s : ByteSeq) (a b c d : Nat) : SliceResult ByteSeq :=
  if a ≤ b ∧ b ≤ s.length then
    if c ≤ d ∧ d ≤ b - a then
      .ok (rawSlice s (a + c) (a + d))
    else
      .trap .outOfBounds
  else
    .trap .outOfBounds

/-- Exact length of an in-bounds `rawSlice`. -/
theorem rawSlice_length (s : ByteSeq) (a b : Nat) (h1 : a ≤ b) (h2 : b ≤ s.length) :
    (rawSlice s a b).length = b - a := by
  unfold rawSlice
  rw [List.length_take, List.length_drop]
  omega

/-- Full-range slice `s[0..s.length]` is the identity. -/
theorem rawSlice_full (s : ByteSeq) : rawSlice s 0 s.length = s := by
  unfold rawSlice
  simp

/-- Empty slice `s[a..a]` is `[]`. -/
theorem rawSlice_empty (s : ByteSeq) (a : Nat) : rawSlice s a a = [] := by
  unfold rawSlice
  simp

/-- Element-wise lookup inside `rawSlice s a b`. -/
theorem rawSlice_getElem? (s : ByteSeq) (a b i : Nat) (hi : i < b - a) :
    (rawSlice s a b)[i]? = s[a + i]? := by
  unfold rawSlice
  rw [List.getElem?_take_of_lt hi, List.getElem?_drop]

/-- Core algebraic identity: nested `rawSlice` fuses into a single `rawSlice`
    with shifted bounds `[a + c .. a + d]` whenever `c ≤ d ≤ b - a`. -/
theorem rawSlice_fusion (s : ByteSeq) (a b c d : Nat)
    (h1 : a ≤ b) (h2 : b ≤ s.length) (h3 : c ≤ d) (h4 : d ≤ b - a) :
    rawSlice (rawSlice s a b) c d = rawSlice s (a + c) (a + d) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < d - c
  · have hi' : i < (a + d) - (a + c) := by omega
    rw [rawSlice_getElem? (rawSlice s a b) c d i hi]
    rw [rawSlice_getElem? s (a + c) (a + d) i hi']
    have hci : c + i < b - a := by omega
    rw [rawSlice_getElem? s a b (c + i) hci]
    have hidx : a + (c + i) = (a + c) + i := by omega
    rw [hidx]
  · have hlenL : (rawSlice (rawSlice s a b) c d).length = d - c := by
      have hlen1 : (rawSlice s a b).length = b - a := rawSlice_length s a b h1 h2
      exact rawSlice_length (rawSlice s a b) c d h3 (by omega)
    have hlenR : (rawSlice s (a + c) (a + d)).length = d - c := by
      have h := rawSlice_length s (a + c) (a + d) (by omega) (by omega)
      omega
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- Splitting an in-bounds `rawSlice s a b` at any midpoint `m ∈ [a, b]`
    reconstructs the original slice via append. -/
theorem rawSlice_append_split (s : ByteSeq) (a m b : Nat)
    (ham : a ≤ m) (hmb : m ≤ b) (hbs : b ≤ s.length) :
    rawSlice s a m ++ rawSlice s m b = rawSlice s a b := by
  apply List.ext_getElem?
  intro i
  have hlen1 : (rawSlice s a m).length = m - a := rawSlice_length s a m ham (by omega)
  have hlen2 : (rawSlice s m b).length = b - m := rawSlice_length s m b hmb hbs
  have hlen3 : (rawSlice s a b).length = b - a := rawSlice_length s a b (by omega) hbs
  by_cases hi1 : i < m - a
  · rw [List.getElem?_append_left (by omega)]
    rw [rawSlice_getElem? s a m i hi1]
    rw [rawSlice_getElem? s a b i (by omega)]
  · by_cases hi2 : i < b - a
    · rw [List.getElem?_append_right (by omega)]
      rw [hlen1]
      rw [rawSlice_getElem? s m b (i - (m - a)) (by omega)]
      rw [rawSlice_getElem? s a b i hi2]
      have hidx : m + (i - (m - a)) = a + i := by omega
      rw [hidx]
    · rw [List.getElem?_eq_none (by rw [List.length_append, hlen1, hlen2]; omega)]
      rw [List.getElem?_eq_none (by omega)]

/-- **Theorem 1a (`checkedByteSlice_fusion_exact`)**:
    Two-step fail-closed byte slicing `s[a..b][c..d]` is *identically equal*
    (both `.ok` payload and `.trap` error) to `fusedByteSlice s a b c d`
    for all byte sequences and all natural indices `a, b, c, d`. -/
theorem checkedByteSlice_fusion_exact (s : ByteSeq) (a b c d : Nat) :
    (checkedByteSlice s a b).bind (fun s1 => checkedByteSlice s1 c d) =
    fusedByteSlice s a b c d := by
  unfold checkedByteSlice fusedByteSlice SliceResult.bind
  by_cases hout : a ≤ b ∧ b ≤ s.length
  · simp only [hout, and_self, ↓reduceIte]
    have hlen : (rawSlice s a b).length = b - a := rawSlice_length s a b hout.1 hout.2
    rw [hlen]
    by_cases hin : c ≤ d ∧ d ≤ b - a
    · simp only [hin, and_self, ↓reduceIte]
      rw [rawSlice_fusion s a b c d hout.1 hout.2 hin.1 hin.2]
    · simp only [hin, ↓reduceIte]
  · simp only [hout, ↓reduceIte]

/-- **Theorem 1b (`checkedByteSlice_fusion_triple`)**:
    Three-level nested fail-closed byte slicing `s[a..b][c..d][e..f]` fuses
    to a single `rawSlice s (a + c + e) (a + c + f)` under the combined
    fail-closed bounds guards. -/
theorem checkedByteSlice_fusion_triple (s : ByteSeq) (a b c d e f : Nat) :
    ((checkedByteSlice s a b).bind (fun s1 => checkedByteSlice s1 c d)).bind
      (fun s2 => checkedByteSlice s2 e f) =
    if a ≤ b ∧ b ≤ s.length then
      if c ≤ d ∧ d ≤ b - a then
        if e ≤ f ∧ f ≤ d - c then
          .ok (rawSlice s (a + c + e) (a + c + f))
        else
          .trap .outOfBounds
      else
        .trap .outOfBounds
    else
      .trap .outOfBounds := by
  rw [checkedByteSlice_fusion_exact]
  unfold fusedByteSlice SliceResult.bind checkedByteSlice
  by_cases h1 : a ≤ b ∧ b ≤ s.length
  · simp only [h1, and_self, ↓reduceIte]
    by_cases h2 : c ≤ d ∧ d ≤ b - a
    · simp only [h2, and_self, ↓reduceIte]
      have hlen : (rawSlice s (a + c) (a + d)).length = d - c := by
        have h := rawSlice_length s (a + c) (a + d) (by omega) (by omega)
        omega
      rw [hlen]
      by_cases h3 : e ≤ f ∧ f ≤ d - c
      · simp only [h3, and_self, ↓reduceIte]
        have hfuse := rawSlice_fusion s (a + c) (a + d) e f (by omega) (by omega) h3.1 (by omega)
        rw [hfuse]
      · simp only [h3, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
  · simp only [h1, ↓reduceIte]

/-! ### 64-Bit Unsigned `BitVec 64` Bounds Checking & No-Overflow Fusion -/

/-- Fail-closed 64-bit unsigned checked byte slice matching `zedc` machine-word bounds. -/
def u64CheckedSlice (s : ByteSeq) (a b : BitVec 64) : SliceResult ByteSeq :=
  if s.length < 2 ^ 64 then
    let len64 : BitVec 64 := BitVec.ofNat 64 s.length
    if !BitVec.ult b a && !BitVec.ult len64 b then
      .ok (rawSlice s a.toNat b.toNat)
    else
      .trap .outOfBounds
  else
    .trap .overflow

/-- Fail-closed 64-bit fused byte slice using native 64-bit addition `a + c`, `a + d`
    guarded by the exact outer and inner unsigned bounds checks. -/
def u64FusedSlice (s : ByteSeq) (a b c d : BitVec 64) : SliceResult ByteSeq :=
  if s.length < 2 ^ 64 then
    let len64 : BitVec 64 := BitVec.ofNat 64 s.length
    if !BitVec.ult b a && !BitVec.ult len64 b then
      let outerLen : BitVec 64 := b - a
      if !BitVec.ult d c && !BitVec.ult outerLen d then
        .ok (rawSlice s (a + c).toNat (a + d).toNat)
      else
        .trap .outOfBounds
    else
      .trap .outOfBounds
  else
    .trap .overflow

/-- **Theorem 1c (`u64_add_no_wrap_of_slice_bounds`)**:
    Under valid 64-bit outer and inner slice bounds (`a ≤ b ≤ s.length < 2^64` and
    `c ≤ d ≤ b - a`), 64-bit unsigned addition `a + c` and `a + d` NEVER wrap modulo `2^64`. -/
theorem u64_add_no_wrap_of_slice_bounds
    (lenNat : Nat) (a b c d : BitVec 64)
    (hLenFit : lenNat < 2 ^ 64)
    (hOuter1 : a.toNat ≤ b.toNat) (hOuter2 : b.toNat ≤ lenNat)
    (hInner1 : c.toNat ≤ d.toNat) (hInner2 : d.toNat ≤ b.toNat - a.toNat) :
    (a + c).toNat = a.toNat + c.toNat ∧
    (a + d).toNat = a.toNat + d.toNat ∧
    (b - a).toNat = b.toNat - a.toNat := by
  have hbLt : b.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hOuter2 hLenFit
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [BitVec.toNat_sub]
    have ha : a.toNat < 2 ^ 64 := a.isLt
    omega

/-- **Theorem 1d (`u64_slice_fusion_exact`)**:
    Exact 64-bit machine-word equivalence between two-step `u64CheckedSlice` and
    `u64FusedSlice` for all byte sequences and all 64-bit index words `a, b, c, d`. -/
theorem u64_slice_fusion_exact (s : ByteSeq) (a b c d : BitVec 64) :
    (u64CheckedSlice s a b).bind (fun s1 => u64CheckedSlice s1 c d) =
    u64FusedSlice s a b c d := by
  unfold u64CheckedSlice u64FusedSlice SliceResult.bind
  by_cases hfit : s.length < 2 ^ 64
  · simp only [hfit, ↓reduceIte]
    have hlenToNat : (BitVec.ofNat 64 s.length).toNat = s.length := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hfit
    by_cases hout : (!BitVec.ult b a && !BitVec.ult (BitVec.ofNat 64 s.length) b) = true
    · simp only [hout, ↓reduceIte]
      have hba : a.toNat ≤ b.toNat := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult] at hout
        have h1 : ¬ (b.toNat < a.toNat) := by simpa using hout.1
        omega
      have hbl : b.toNat ≤ s.length := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult] at hout
        have h2 : ¬ ((BitVec.ofNat 64 s.length).toNat < b.toNat) := by simpa using hout.2
        omega
      have hlen1 : (rawSlice s a.toNat b.toNat).length = b.toNat - a.toNat :=
        rawSlice_length s a.toNat b.toNat hba hbl
      have hfit1 : (rawSlice s a.toNat b.toNat).length < 2 ^ 64 := by omega
      simp only [hfit1, ↓reduceIte]
      have hsubEq : BitVec.ofNat 64 (rawSlice s a.toNat b.toNat).length = b - a := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, hlen1, BitVec.toNat_sub]
        have ha : a.toNat < 2 ^ 64 := a.isLt
        have hb : b.toNat < 2 ^ 64 := b.isLt
        omega
      rw [hsubEq]
      by_cases hin : (!BitVec.ult d c && !BitVec.ult (b - a) d) = true
      · simp only [hin, ↓reduceIte]
        have hdc : c.toNat ≤ d.toNat := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult] at hin
          have h1 : ¬ (d.toNat < c.toNat) := by simpa using hin.1
          omega
        have hdl : d.toNat ≤ b.toNat - a.toNat := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult] at hin
          have h2 : ¬ ((b - a).toNat < d.toNat) := by simpa using hin.2
          have hsub : (b - a).toNat = b.toNat - a.toNat := by
            rw [BitVec.toNat_sub]
            have ha : a.toNat < 2 ^ 64 := a.isLt
            have hb : b.toNat < 2 ^ 64 := b.isLt
            omega
          omega
        have hnowrap := u64_add_no_wrap_of_slice_bounds s.length a b c d hfit hba hbl hdc hdl
        rw [hnowrap.1, hnowrap.2.1]
        rw [rawSlice_fusion s a.toNat b.toNat c.toNat d.toNat hba hbl hdc hdl]
      · simp [hin]
    · simp [hout]
  · simp only [hfit, ↓reduceIte]

/-! ============================================================================
    Part 2: RFC 3629 UTF-8 Well-Formedness & Scalar-Boundary Preservation
    ============================================================================ -/

/-- 1-byte ASCII scalar: `0x00..0x7F`. -/
def isAsciiByte (b : UInt8) : Bool :=
  b.toNat ≤ 0x7F

/-- UTF-8 continuation byte: `0x80..0xBF`. -/
def isContByte (b : UInt8) : Bool :=
  0x80 ≤ b.toNat && b.toNat ≤ 0xBF

/-- Valid 2-byte UTF-8 sequence (`U+0080..U+07FF`, rejects overlong `0xC0`/`0xC1`). -/
def validUtf8Seq2 (b0 b1 : UInt8) : Bool :=
  0xC2 ≤ b0.toNat && b0.toNat ≤ 0xDF && isContByte b1

/-- Valid 3-byte UTF-8 sequence (`U+0800..U+FFFF`, rejects overlong `0xE0 0x80..0x9F`
    and UTF-16 surrogates `0xED 0xA0..0xBF` = `U+D800..U+DFFF`). -/
def validUtf8Seq3 (b0 b1 b2 : UInt8) : Bool :=
  if b0.toNat == 0xE0 then
    0xA0 ≤ b1.toNat && b1.toNat ≤ 0xBF && isContByte b2
  else if b0.toNat == 0xED then
    0x80 ≤ b1.toNat && b1.toNat ≤ 0x9F && isContByte b2
  else
    ((0xE1 ≤ b0.toNat && b0.toNat ≤ 0xEC) || (0xEE ≤ b0.toNat && b0.toNat ≤ 0xEF)) &&
    isContByte b1 && isContByte b2

/-- Valid 4-byte UTF-8 sequence (`U+10000..U+10FFFF`, rejects overlong `0xF0 0x80..0x8F`
    and out-of-range `0xF4 0x90..0xBF` / `≥ 0xF5`). -/
def validUtf8Seq4 (b0 b1 b2 b3 : UInt8) : Bool :=
  if b0.toNat == 0xF0 then
    0x90 ≤ b1.toNat && b1.toNat ≤ 0xBF && isContByte b2 && isContByte b3
  else if b0.toNat == 0xF4 then
    0x80 ≤ b1.toNat && b1.toNat ≤ 0x8F && isContByte b2 && isContByte b3
  else
    (0xF1 ≤ b0.toNat && b0.toNat ≤ 0xF3) &&
    isContByte b1 && isContByte b2 && isContByte b3

/-- Inductive RFC 3629 UTF-8 well-formedness grammar. -/
inductive Utf8Valid : ByteSeq → Prop where
  | nil : Utf8Valid []
  | cons1 {b : UInt8} {rest : ByteSeq} :
      isAsciiByte b = true → Utf8Valid rest → Utf8Valid (b :: rest)
  | cons2 {b0 b1 : UInt8} {rest : ByteSeq} :
      validUtf8Seq2 b0 b1 = true → Utf8Valid rest → Utf8Valid (b0 :: b1 :: rest)
  | cons3 {b0 b1 b2 : UInt8} {rest : ByteSeq} :
      validUtf8Seq3 b0 b1 b2 = true → Utf8Valid rest → Utf8Valid (b0 :: b1 :: b2 :: rest)
  | cons4 {b0 b1 b2 b3 : UInt8} {rest : ByteSeq} :
      validUtf8Seq4 b0 b1 b2 b3 = true → Utf8Valid rest → Utf8Valid (b0 :: b1 :: b2 :: b3 :: rest)

/-- Executable structural RFC 3629 UTF-8 validator. -/
def isValidUtf8 : ByteSeq → Bool
  | [] => true
  | b0 :: rest =>
      if isAsciiByte b0 then
        isValidUtf8 rest
      else match rest with
      | b1 :: rest2 =>
          if validUtf8Seq2 b0 b1 then
            isValidUtf8 rest2
          else match rest2 with
          | b2 :: rest3 =>
              if validUtf8Seq3 b0 b1 b2 then
                isValidUtf8 rest3
              else match rest3 with
              | b3 :: rest4 =>
                  if validUtf8Seq4 b0 b1 b2 b3 then
                    isValidUtf8 rest4
                  else
                    false
              | [] => false
          | [] => false
      | [] => false

/-! ### Disjointness of RFC 3629 Lead/Continuation Byte Classes -/

theorem not_cont_of_ascii {b : UInt8} (h : isAsciiByte b = true) :
    isContByte b = false := by
  unfold isAsciiByte isContByte at *
  simp only [decide_eq_true_eq] at h
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem not_cont_of_seq2_lead {b0 b1 : UInt8} (h : validUtf8Seq2 b0 b1 = true) :
    isContByte b0 = false := by
  unfold validUtf8Seq2 isContByte at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem cont_of_seq2_b1 {b0 b1 : UInt8} (h : validUtf8Seq2 b0 b1 = true) :
    isContByte b1 = true := by
  unfold validUtf8Seq2 at h
  simp only [Bool.and_eq_true] at h
  exact h.2

theorem not_cont_of_seq3_lead {b0 b1 b2 : UInt8} (h : validUtf8Seq3 b0 b1 b2 = true) :
    isContByte b0 = false := by
  unfold validUtf8Seq3 isContByte at *
  split at h
  · rename_i heq
    have hb : b0.toNat = 0xE0 := by simpa using heq
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  · split at h
    · rename_i heq
      have hb : b0.toNat = 0xED := by simpa using heq
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

theorem cont_of_seq3_b1_b2 {b0 b1 b2 : UInt8} (h : validUtf8Seq3 b0 b1 b2 = true) :
    isContByte b1 = true ∧ isContByte b2 = true := by
  unfold validUtf8Seq3 at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨?_, h.2⟩
    unfold isContByte
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨?_, h.2⟩
      unfold isContByte
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    · simp only [Bool.and_eq_true] at h
      exact ⟨h.1.2, h.2⟩

theorem not_cont_of_seq4_lead {b0 b1 b2 b3 : UInt8} (h : validUtf8Seq4 b0 b1 b2 b3 = true) :
    isContByte b0 = false := by
  unfold validUtf8Seq4 isContByte at *
  split at h
  · rename_i heq
    have hb : b0.toNat = 0xF0 := by simpa using heq
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  · split at h
    · rename_i heq
      have hb : b0.toNat = 0xF4 := by simpa using heq
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

theorem cont_of_seq4_b1_b2_b3 {b0 b1 b2 b3 : UInt8} (h : validUtf8Seq4 b0 b1 b2 b3 = true) :
    isContByte b1 = true ∧ isContByte b2 = true ∧ isContByte b3 = true := by
  unfold validUtf8Seq4 at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨?_, h.1.2, h.2⟩
    unfold isContByte
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨?_, h.1.2, h.2⟩
      unfold isContByte
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    · simp only [Bool.and_eq_true] at h
      exact ⟨h.1.1.2, h.1.2, h.2⟩

theorem seq3_lead_range {b0 b1 b2 : UInt8} (h : validUtf8Seq3 b0 b1 b2 = true) :
    0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF := by
  unfold validUtf8Seq3 at h
  split at h
  · rename_i heq; have hb : b0.toNat = 0xE0 := by simpa using heq
    omega
  · split at h
    · rename_i heq; have hb : b0.toNat = 0xED := by simpa using heq
      omega
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h; omega

theorem seq4_lead_range {b0 b1 b2 b3 : UInt8} (h : validUtf8Seq4 b0 b1 b2 b3 = true) :
    0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4 := by
  unfold validUtf8Seq4 at h
  split at h
  · rename_i heq; have hb : b0.toNat = 0xF0 := by simpa using heq
    omega
  · split at h
    · rename_i heq; have hb : b0.toNat = 0xF4 := by simpa using heq
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega

/-- Lead-byte mutual exclusion between 1-byte, 2-byte, 3-byte, and 4-byte classes. -/
theorem not_ascii_of_seq2 {b0 b1 : UInt8} (h : validUtf8Seq2 b0 b1 = true) :
    isAsciiByte b0 = false := by
  unfold validUtf8Seq2 isAsciiByte at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [decide_eq_false_iff_not]; omega

theorem not_ascii_of_seq3 {b0 b1 b2 : UInt8} (h : validUtf8Seq3 b0 b1 b2 = true) :
    isAsciiByte b0 = false := by
  have hr := seq3_lead_range h
  unfold isAsciiByte; simp only [decide_eq_false_iff_not]; omega

theorem not_seq2_of_seq3 {b0 b1 b2 : UInt8} (h : validUtf8Seq3 b0 b1 b2 = true) :
    validUtf8Seq2 b0 b1 = false := by
  have hr := seq3_lead_range h
  unfold validUtf8Seq2
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

theorem not_ascii_of_seq4 {b0 b1 b2 b3 : UInt8} (h : validUtf8Seq4 b0 b1 b2 b3 = true) :
    isAsciiByte b0 = false := by
  have hr := seq4_lead_range h
  unfold isAsciiByte; simp only [decide_eq_false_iff_not]; omega

theorem not_seq2_of_seq4 {b0 b1 b2 b3 : UInt8} (h : validUtf8Seq4 b0 b1 b2 b3 = true) :
    validUtf8Seq2 b0 b1 = false := by
  have hr := seq4_lead_range h
  unfold validUtf8Seq2
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

theorem not_seq3_of_seq4 {b0 b1 b2 b3 : UInt8} (h : validUtf8Seq4 b0 b1 b2 b3 = true) :
    validUtf8Seq3 b0 b1 b2 = false := by
  have hr := seq4_lead_range h
  unfold validUtf8Seq3
  have hne1 : (b0.toNat == 0xE0) = false := nat_beq_false (by omega)
  have hne2 : (b0.toNat == 0xED) = false := nat_beq_false (by omega)
  simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
  simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega

/-- Soundness direction: `isValidUtf8 s = true → Utf8Valid s`. -/
theorem utf8Valid_of_isValidUtf8 (s : ByteSeq) :
    isValidUtf8 s = true → Utf8Valid s := by
  match s with
  | [] => intro _; exact .nil
  | b0 :: rest =>
      intro h
      unfold isValidUtf8 at h
      split at h
      · rename_i h1
        exact .cons1 h1 (utf8Valid_of_isValidUtf8 rest h)
      · match rest with
        | [] => simp at h
        | b1 :: rest2 =>
            simp only at h
            split at h
            · rename_i h2
              exact .cons2 h2 (utf8Valid_of_isValidUtf8 rest2 h)
            · match rest2 with
              | [] => simp at h
              | b2 :: rest3 =>
                  simp only at h
                  split at h
                  · rename_i h3
                    exact .cons3 h3 (utf8Valid_of_isValidUtf8 rest3 h)
                  · match rest3 with
                    | [] => simp at h
                    | b3 :: rest4 =>
                        simp only at h
                        split at h
                        · rename_i h4
                          exact .cons4 h4 (utf8Valid_of_isValidUtf8 rest4 h)
                        · simp at h
termination_by s.length

/-- Completeness direction: `Utf8Valid s → isValidUtf8 s = true`. -/
theorem isValidUtf8_of_utf8Valid {s : ByteSeq} (h : Utf8Valid s) :
    isValidUtf8 s = true := by
  induction h with
  | nil => rfl
  | cons1 h1 _ ih =>
      unfold isValidUtf8
      simp [h1, ih]
  | cons2 h2 _ ih =>
      unfold isValidUtf8
      simp [not_ascii_of_seq2 h2, h2, ih]
  | cons3 h3 _ ih =>
      unfold isValidUtf8
      simp [not_ascii_of_seq3 h3, not_seq2_of_seq3 h3, h3, ih]
  | cons4 h4 _ ih =>
      unfold isValidUtf8
      simp [not_ascii_of_seq4 h4, not_seq2_of_seq4 h4, not_seq3_of_seq4 h4, h4, ih]

/-- **Theorem 2a (`isValidUtf8_iff_Utf8Valid`)**:
    The executable validator `isValidUtf8` is sound and complete with respect to
    the inductive RFC 3629 UTF-8 grammar `Utf8Valid`. -/
theorem isValidUtf8_iff_Utf8Valid (s : ByteSeq) :
    isValidUtf8 s = true ↔ Utf8Valid s :=
  ⟨utf8Valid_of_isValidUtf8 s, isValidUtf8_of_utf8Valid⟩

/-- **Theorem 2b (`utf8Valid_append`)**:
    Concatenation of two valid UTF-8 byte sequences is valid UTF-8. -/
theorem utf8Valid_append {s1 s2 : ByteSeq} (h1 : Utf8Valid s1) (h2 : Utf8Valid s2) :
    Utf8Valid (s1 ++ s2) := by
  induction h1 with
  | nil => exact h2
  | cons1 ha _ ih => exact .cons1 ha ih
  | cons2 ha _ ih => exact .cons2 ha ih
  | cons3 ha _ ih => exact .cons3 ha ih
  | cons4 ha _ ih => exact .cons4 ha ih

/-- The first byte of any non-empty valid UTF-8 sequence is never a continuation byte. -/
theorem utf8Valid_head_not_cont {b : UInt8} {rest : ByteSeq} (h : Utf8Valid (b :: rest)) :
    isContByte b = false := by
  cases h with
  | cons1 h1 _ => exact not_cont_of_ascii h1
  | cons2 h2 _ => exact not_cont_of_seq2_lead h2
  | cons3 h3 _ => exact not_cont_of_seq3_lead h3
  | cons4 h4 _ => exact not_cont_of_seq4_lead h4

/-- UTF-8 scalar boundary predicate at byte index `i` in `s`:
    `true` iff `i = 0`, `i = s.length`, or `i < s.length` and `s[i]` is not a continuation byte. -/
def isCharBoundary (s : ByteSeq) (i : Nat) : Bool :=
  if i == 0 || i == s.length then
    true
  else
    match s[i]? with
    | some b => !isContByte b
    | none => false

/-- **Theorem 2c (`utf8Valid_split_of_boundary`)**:
    Splitting a valid UTF-8 byte sequence at any char boundary `i ≤ s.length`
    yields two valid UTF-8 byte sequences `s.take i` and `s.drop i`. -/
theorem utf8Valid_split_of_boundary {s : ByteSeq} (hValid : Utf8Valid s) :
    ∀ i : Nat, i ≤ s.length → isCharBoundary s i = true →
      Utf8Valid (s.take i) ∧ Utf8Valid (s.drop i) := by
  induction hValid with
  | nil =>
      intro i hi _
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      exact ⟨.nil, .nil⟩
  | @cons1 b rest h1 hrest ih =>
      intro i hi hcb
      cases i with
      | zero => exact ⟨.nil, .cons1 h1 hrest⟩
      | succ k =>
          have hk : k ≤ rest.length := by simpa using hi
          have hcb' : isCharBoundary rest k = true := by
            unfold isCharBoundary at hcb ⊢
            by_cases hk0 : k = 0
            · subst hk0; simp
            · by_cases hkl : k = rest.length
              · subst hkl; simp
              · have hne0 : (k + 1 == 0) = false := by simp
                have hnel : (k + 1 == (b :: rest).length) = false := by
                  simp [List.length_cons]; omega
                simp only [hne0, hnel, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hcb
                have hk0b : (k == 0) = false := by simp [hk0]
                have hklb : (k == rest.length) = false := by simp [hkl]
                simp only [hk0b, hklb, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                simpa using hcb
          have ⟨ht, hd⟩ := ih k hk hcb'
          exact ⟨.cons1 h1 ht, hd⟩
  | @cons2 b0 b1 rest h2 hrest ih =>
      intro i hi hcb
      match i with
      | 0 => exact ⟨.nil, .cons2 h2 hrest⟩
      | 1 =>
          unfold isCharBoundary at hcb
          have hne0 : (1 == 0) = false := rfl
          have hnel : (1 == (b0 :: b1 :: rest).length) = false := by
            simp [List.length_cons]
          simp only [hne0, hnel, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hcb
          have hc1 := cont_of_seq2_b1 h2
          simp [hc1] at hcb
      | k + 2 =>
          have hk : k ≤ rest.length := by simpa [List.length_cons] using hi
          have hcb' : isCharBoundary rest k = true := by
            unfold isCharBoundary at hcb ⊢
            by_cases hk0 : k = 0
            · subst hk0; simp
            · by_cases hkl : k = rest.length
              · subst hkl; simp
              · have hne0 : (k + 2 == 0) = false := by simp
                have hnel : (k + 2 == (b0 :: b1 :: rest).length) = false := by
                  simp [List.length_cons]; omega
                simp only [hne0, hnel, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hcb
                have hk0b : (k == 0) = false := by simp [hk0]
                have hklb : (k == rest.length) = false := by simp [hkl]
                simp only [hk0b, hklb, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                simpa using hcb
          have ⟨ht, hd⟩ := ih k hk hcb'
          exact ⟨.cons2 h2 ht, hd⟩
  | @cons3 b0 b1 b2 rest h3 hrest ih =>
      intro i hi hcb
      match i with
      | 0 => exact ⟨.nil, .cons3 h3 hrest⟩
      | 1 =>
          unfold isCharBoundary at hcb
          have hne0 : (1 == 0) = false := rfl
          have hnel : (1 == (b0 :: b1 :: b2 :: rest).length) = false := by
            simp [List.length_cons]
          simp only [hne0, hnel, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hcb
          have ⟨hc1, _⟩ := cont_of_seq3_b1_b2 h3
          simp [hc1] at hcb
      | 2 =>
          unfold isCharBoundary at hcb
          have hne0 : (2 == 0) = false := rfl
          have hnel : (2 == (b0 :: b1 :: b2 :: rest).length) = false := by
            simp [List.length_cons]
          simp only [hne0, hnel, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hcb
          have ⟨_, hc2⟩ := cont_of_seq3_b1_b2 h3
          simp [hc2] at hcb
      | k + 3 =>
          have hk : k ≤ rest.length := by simpa [List.length_cons] using hi
          have hcb' : isCharBoundary rest k = true := by
            unfold isCharBoundary at hcb ⊢
            by_cases hk0 : k = 0
            · subst hk0; simp
            · by_cases hkl : k = rest.length
              · subst hkl; simp
              · have hne0 : (k + 3 == 0) = false := by simp
                have hnel : (k + 3 == (b0 :: b1 :: b2 :: rest).length) = false := by
                  simp [List.length_cons]; omega
                simp only [hne0, hnel, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hcb
                have hk0b : (k == 0) = false := by simp [hk0]
                have hklb : (k == rest.length) = false := by simp [hkl]
                simp only [hk0b, hklb, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                simpa using hcb
          have ⟨ht, hd⟩ := ih k hk hcb'
          exact ⟨.cons3 h3 ht, hd⟩
  | @cons4 b0 b1 b2 b3 rest h4 hrest ih =>
      intro i hi hcb
      match i with
      | 0 => exact ⟨.nil, .cons4 h4 hrest⟩
      | 1 =>
          unfold isCharBoundary at hcb
          have hne0 : (1 == 0) = false := rfl
          have hnel : (1 == (b0 :: b1 :: b2 :: b3 :: rest).length) = false := by
            simp [List.length_cons]
          simp only [hne0, hnel, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hcb
          have ⟨hc1, _, _⟩ := cont_of_seq4_b1_b2_b3 h4
          simp [hc1] at hcb
      | 2 =>
          unfold isCharBoundary at hcb
          have hne0 : (2 == 0) = false := rfl
          have hnel : (2 == (b0 :: b1 :: b2 :: b3 :: rest).length) = false := by
            simp [List.length_cons]
          simp only [hne0, hnel, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hcb
          have ⟨_, hc2, _⟩ := cont_of_seq4_b1_b2_b3 h4
          simp [hc2] at hcb
      | 3 =>
          unfold isCharBoundary at hcb
          have hne0 : (3 == 0) = false := rfl
          have hnel : (3 == (b0 :: b1 :: b2 :: b3 :: rest).length) = false := by
            simp [List.length_cons]
          simp only [hne0, hnel, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hcb
          have ⟨_, _, hc3⟩ := cont_of_seq4_b1_b2_b3 h4
          simp [hc3] at hcb
      | k + 4 =>
          have hk : k ≤ rest.length := by simpa [List.length_cons] using hi
          have hcb' : isCharBoundary rest k = true := by
            unfold isCharBoundary at hcb ⊢
            by_cases hk0 : k = 0
            · subst hk0; simp
            · by_cases hkl : k = rest.length
              · subst hkl; simp
              · have hne0 : (k + 4 == 0) = false := by simp
                have hnel : (k + 4 == (b0 :: b1 :: b2 :: b3 :: rest).length) = false := by
                  simp [List.length_cons]; omega
                simp only [hne0, hnel, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hcb
                have hk0b : (k == 0) = false := by simp [hk0]
                have hklb : (k == rest.length) = false := by simp [hkl]
                simp only [hk0b, hklb, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                simpa using hcb
          have ⟨ht, hd⟩ := ih k hk hcb'
          exact ⟨.cons4 h4 ht, hd⟩

/-- **Theorem 2d (`utf8Valid_split_iff_boundary`)**:
    Complete bidirectional characterization: for any valid UTF-8 sequence `s` and
    `i ≤ s.length`, `i` is a UTF-8 scalar boundary iff BOTH `s.take i` and `s.drop i`
    are valid UTF-8 sequences. -/
theorem utf8Valid_split_iff_boundary (s : ByteSeq) (i : Nat)
    (hValid : Utf8Valid s) (hi : i ≤ s.length) :
    isCharBoundary s i = true ↔ Utf8Valid (s.take i) ∧ Utf8Valid (s.drop i) := by
  constructor
  · exact utf8Valid_split_of_boundary hValid i hi
  · intro ⟨_, hDrop⟩
    unfold isCharBoundary
    by_cases h0 : i = 0
    · subst h0; simp
    · by_cases hl : i = s.length
      · subst hl; simp
      · have hDropNonEmpty : (s.drop i).length > 0 := by
          rw [List.length_drop]; omega
        cases hEq : s.drop i with
        | nil =>
            rw [hEq] at hDropNonEmpty
            simp at hDropNonEmpty
        | cons b rest =>
            rw [hEq] at hDrop
            have hNotCont := utf8Valid_head_not_cont hDrop
            have hGet : s[i]? = some b := by
              have h0get : (s.drop i)[0]? = some b := by rw [hEq]; rfl
              rw [List.getElem?_drop, Nat.add_zero] at h0get
              exact h0get
            have h0b : (i == 0) = false := by simp [h0]
            have hlb : (i == s.length) = false := by simp [hl]
            simp [h0b, hlb, hGet, hNotCont]

/-- **Theorem 2e (`isCharBoundary_rawSlice_iff`)**:
    For an in-bounds slice `s[a..b]` whose endpoints `a` and `b` are UTF-8 scalar boundaries,
    an inner offset `c ≤ b - a` is a scalar boundary of `s[a..b]` iff `a + c` is a scalar
    boundary of the original sequence `s`. -/
theorem isCharBoundary_rawSlice_iff (s : ByteSeq) (a b c : Nat)
    (h1 : a ≤ b) (h2 : b ≤ s.length) (hc : c ≤ b - a)
    (hba : isCharBoundary s a = true) (hbb : isCharBoundary s b = true) :
    isCharBoundary (rawSlice s a b) c = isCharBoundary s (a + c) := by
  have hlen : (rawSlice s a b).length = b - a := rawSlice_length s a b h1 h2
  by_cases hc0 : c = 0
  · subst hc0
    have hl : isCharBoundary (rawSlice s a b) 0 = true := by unfold isCharBoundary; simp
    rw [hl, Nat.add_zero, hba]
  · by_cases hce : c = b - a
    · subst hce
      have hl : isCharBoundary (rawSlice s a b) (b - a) = true := by
        unfold isCharBoundary; simp [hlen]
      have hac : a + (b - a) = b := by omega
      rw [hl, hac, hbb]
    · have hclt : c < b - a := by omega
      have hac0 : a + c ≠ 0 := by omega
      have hacl : a + c ≠ s.length := by omega
      unfold isCharBoundary
      have h1b : (c == 0) = false := nat_beq_false hc0
      have h2b : (c == (rawSlice s a b).length) = false := by
        rw [hlen]; simp only [beq_eq_false_iff_ne]; exact hce
      have h3b : (a + c == 0) = false := nat_beq_false hac0
      have h4b : (a + c == s.length) = false := nat_beq_false hacl
      simp only [h1b, h2b, h3b, h4b, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rw [rawSlice_getElem? s a b c hclt]

/-- **Theorem 2f (`utf8Valid_rawSlice_of_boundaries`)**:
    Slicing a valid UTF-8 string `s` at two valid scalar boundaries `a ≤ b ≤ s.length`
    always yields a valid UTF-8 string! -/
theorem utf8Valid_rawSlice_of_boundaries (s : ByteSeq) (a b : Nat)
    (hValid : Utf8Valid s) (h1 : a ≤ b) (h2 : b ≤ s.length)
    (hba : isCharBoundary s a = true) (hbb : isCharBoundary s b = true) :
    Utf8Valid (rawSlice s a b) := by
  have ⟨_, hDrop⟩ := utf8Valid_split_of_boundary hValid a (by omega) hba
  have hCbDrop : isCharBoundary (s.drop a) (b - a) = true := by
    have hEqDrop : s.drop a = rawSlice s a s.length := by
      unfold rawSlice
      rw [List.take_of_length_le (by rw [List.length_drop]; omega)]
    rw [hEqDrop]
    have hEnd : isCharBoundary s s.length = true := by unfold isCharBoundary; simp
    rw [isCharBoundary_rawSlice_iff s a s.length (b - a) (by omega) (Nat.le_refl _) (by omega) hba hEnd]
    have hab : a + (b - a) = b := by omega
    rw [hab]
    exact hbb
  have hLenDrop : b - a ≤ (s.drop a).length := by rw [List.length_drop]; omega
  have ⟨hTake, _⟩ := utf8Valid_split_of_boundary hDrop (b - a) hLenDrop hCbDrop
  exact hTake

/-- Fail-closed UTF-8 string slice: checks bounds first, then UTF-8 scalar boundaries. -/
def checkedUtf8Slice (s : ByteSeq) (a b : Nat) : SliceResult ByteSeq :=
  if a ≤ b ∧ b ≤ s.length then
    if isCharBoundary s a && isCharBoundary s b then
      .ok (rawSlice s a b)
    else
      .trap .badUtf8Boundary
  else
    .trap .outOfBounds

/-- Fail-closed fused UTF-8 string slice for `s[a..b][c..d]`. -/
def fusedUtf8Slice (s : ByteSeq) (a b c d : Nat) : SliceResult ByteSeq :=
  if a ≤ b ∧ b ≤ s.length then
    if isCharBoundary s a && isCharBoundary s b then
      if c ≤ d ∧ d ≤ b - a then
        if isCharBoundary s (a + c) && isCharBoundary s (a + d) then
          .ok (rawSlice s (a + c) (a + d))
        else
          .trap .badUtf8Boundary
      else
        .trap .outOfBounds
    else
      .trap .badUtf8Boundary
  else
    .trap .outOfBounds

/-- **Theorem 2g (`checkedUtf8Slice_preserves_utf8Valid`)**:
    Any non-trapping result of `checkedUtf8Slice` on a valid UTF-8 string is valid UTF-8. -/
theorem checkedUtf8Slice_preserves_utf8Valid (s out : ByteSeq) (a b : Nat)
    (hValid : Utf8Valid s) (hOk : checkedUtf8Slice s a b = .ok out) :
    Utf8Valid out := by
  unfold checkedUtf8Slice at hOk
  split at hOk
  · rename_i hBounds
    split at hOk
    · rename_i hCb
      simp only [SliceResult.ok.injEq] at hOk
      subst hOk
      simp only [Bool.and_eq_true] at hCb
      exact utf8Valid_rawSlice_of_boundaries s a b hValid hBounds.1 hBounds.2 hCb.1 hCb.2
    · simp at hOk
  · simp at hOk

/-- **Theorem 2h (`checkedUtf8Slice_fusion_exact`)**:
    Two-step fail-closed UTF-8 string slicing `s[a..b][c..d]` is *identically equal*
    (both `.ok` payload and exact `.trap` kind: `.outOfBounds` vs `.badUtf8Boundary`)
    to `fusedUtf8Slice s a b c d` for all `s, a, b, c, d`. -/
theorem checkedUtf8Slice_fusion_exact (s : ByteSeq) (a b c d : Nat) :
    (checkedUtf8Slice s a b).bind (fun s1 => checkedUtf8Slice s1 c d) =
    fusedUtf8Slice s a b c d := by
  unfold checkedUtf8Slice fusedUtf8Slice SliceResult.bind
  by_cases h1 : a ≤ b ∧ b ≤ s.length
  · simp only [h1, and_self, ↓reduceIte]
    by_cases hcb1 : (isCharBoundary s a && isCharBoundary s b) = true
    · simp only [hcb1, ↓reduceIte]
      have hcbPair : isCharBoundary s a = true ∧ isCharBoundary s b = true := by
        simpa [Bool.and_eq_true] using hcb1
      have hlen : (rawSlice s a b).length = b - a := rawSlice_length s a b h1.1 h1.2
      rw [hlen]
      by_cases h2 : c ≤ d ∧ d ≤ b - a
      · simp only [h2, and_self, ↓reduceIte]
        have hcbc : isCharBoundary (rawSlice s a b) c = isCharBoundary s (a + c) :=
          isCharBoundary_rawSlice_iff s a b c h1.1 h1.2 (by omega) hcbPair.1 hcbPair.2
        have hcbd : isCharBoundary (rawSlice s a b) d = isCharBoundary s (a + d) :=
          isCharBoundary_rawSlice_iff s a b d h1.1 h1.2 h2.2 hcbPair.1 hcbPair.2
        rw [hcbc, hcbd]
        by_cases hcb2 : (isCharBoundary s (a + c) && isCharBoundary s (a + d)) = true
        · simp only [hcb2, ↓reduceIte]
          rw [rawSlice_fusion s a b c d h1.1 h1.2 h2.1 h2.2]
        · simp [hcb2]
      · simp only [h2, ↓reduceIte]
    · simp [hcb1]
  · simp only [h1, ↓reduceIte]

/-! ============================================================================
    Part 3: Constant-String Comparison Folding & UTF-8 Order Preservation
    ============================================================================ -/

/-- Comparison operators supported by constant-string & slice comparison folding. -/
inductive CmpOp where
  | eq
  | ne
  | lt
  | le
  deriving DecidableEq, Repr

/-- Lexicographical unsigned byte-sequence comparison (`memcmp` semantics). -/
def byteSeqCmp : ByteSeq → ByteSeq → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
      match compare x.toNat y.toNat with
      | .eq => byteSeqCmp xs ys
      | ord => ord

/-- Lexicographical comparison on decoded Unicode scalar lists (`List Nat`). -/
def listNatCmp : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
      match compare x y with
      | .eq => listNatCmp xs ys
      | ord => ord

/-- Evaluate a comparison operator on two byte sequences. -/
def evalCmpOp (op : CmpOp) (a b : ByteSeq) : Bool :=
  match op with
  | .eq => a == b
  | .ne => !(a == b)
  | .lt => byteSeqCmp a b == .lt
  | .le => byteSeqCmp a b != .gt

/-- Helper: comparing `Nat`s via `compare` when strictly ordered or equal. -/
theorem compare_nat_lt {a b : Nat} (h : a < b) : compare a b = .lt := by
  simp [compare, compareOfLessAndEq, h]

theorem compare_nat_gt {a b : Nat} (h : b < a) : compare a b = .gt := by
  have h1 : ¬ a < b := by omega
  have h2 : a ≠ b := by omega
  simp [compare, compareOfLessAndEq, h1, h2]

theorem compare_nat_eq {a b : Nat} (h : a = b) : compare a b = .eq := by
  subst h; simp [compare, compareOfLessAndEq]

/-- Reflexivity of `byteSeqCmp`. -/
theorem byteSeqCmp_refl (a : ByteSeq) : byteSeqCmp a a = .eq := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      unfold byteSeqCmp
      rw [compare_nat_eq rfl, ih]

/-- Exact equality characterization of `byteSeqCmp`. -/
theorem byteSeqCmp_eq_iff (a b : ByteSeq) : byteSeqCmp a b = .eq ↔ a = b := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => simp [byteSeqCmp]
      | cons _ _ => simp [byteSeqCmp]
  | cons x xs ih =>
      cases b with
      | nil => simp [byteSeqCmp]
      | cons y ys =>
          unfold byteSeqCmp
          by_cases hlt : x.toNat < y.toNat
          · rw [compare_nat_lt hlt]
            constructor
            · intro h; cases h
            · intro h; cases h; omega
          · by_cases hgt : y.toNat < x.toNat
            · rw [compare_nat_gt hgt]
              constructor
              · intro h; cases h
              · intro h; cases h; omega
            · have heq : x.toNat = y.toNat := by omega
              rw [compare_nat_eq heq]
              have hxy : x = y := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq)
              subst hxy
              simp [ih ys]

/-- Length mismatch immediately forces byte-sequence equality to `false`. -/
theorem byteSeq_eq_false_of_len_ne (a b : ByteSeq) (h : a.length ≠ b.length) :
    evalCmpOp .eq a b = false := by
  unfold evalCmpOp
  simp only [beq_eq_false_iff_ne]
  intro heq
  subst heq
  exact h rfl

/-- Same-sequence comparison folding identities (`x == x → true`, `x != x → false`,
    `x < x → false`, `x <= x → true`). -/
theorem same_seq_cmp_fold_sound (s : ByteSeq) :
    evalCmpOp .eq s s = true ∧
    evalCmpOp .ne s s = false ∧
    evalCmpOp .lt s s = false ∧
    evalCmpOp .le s s = true := by
  unfold evalCmpOp
  simp [byteSeqCmp_refl]

/-! ### UTF-8 Byte Order = Unicode Scalar Order (`utf8_byte_order_eq_scalar_order`) -/

/-- Decode a valid UTF-8 byte sequence into its list of Unicode scalar values (`Nat`). -/
def decodeUtf8Scalars : ByteSeq → List Nat
  | [] => []
  | b0 :: rest =>
      if isAsciiByte b0 then
        b0.toNat :: decodeUtf8Scalars rest
      else match rest with
      | b1 :: rest2 =>
          if validUtf8Seq2 b0 b1 then
            ((b0.toNat - 0xC0) * 64 + (b1.toNat - 0x80)) :: decodeUtf8Scalars rest2
          else match rest2 with
          | b2 :: rest3 =>
              if validUtf8Seq3 b0 b1 b2 then
                ((b0.toNat - 0xE0) * 4096 + (b1.toNat - 0x80) * 64 + (b2.toNat - 0x80)) ::
                  decodeUtf8Scalars rest3
              else match rest3 with
              | b3 :: rest4 =>
                  if validUtf8Seq4 b0 b1 b2 b3 then
                    ((b0.toNat - 0xF0) * 262144 + (b1.toNat - 0x80) * 4096 +
                      (b2.toNat - 0x80) * 64 + (b3.toNat - 0x80)) ::
                      decodeUtf8Scalars rest4
                  else
                    []
              | [] => []
          | [] => []
      | [] => []
termination_by s => s.length

theorem decodeUtf8Scalars_nil : decodeUtf8Scalars [] = [] := by
  unfold decodeUtf8Scalars; rfl

theorem decodeUtf8Scalars_cons1 {b0 : UInt8} {rest : ByteSeq} (h : isAsciiByte b0 = true) :
    decodeUtf8Scalars (b0 :: rest) = b0.toNat :: decodeUtf8Scalars rest := by
  conv => lhs; unfold decodeUtf8Scalars
  simp [h]

theorem decodeUtf8Scalars_cons2 {b0 b1 : UInt8} {rest : ByteSeq} (h : validUtf8Seq2 b0 b1 = true) :
    decodeUtf8Scalars (b0 :: b1 :: rest) =
      ((b0.toNat - 0xC0) * 64 + (b1.toNat - 0x80)) :: decodeUtf8Scalars rest := by
  conv => lhs; unfold decodeUtf8Scalars
  simp [not_ascii_of_seq2 h, h]

theorem decodeUtf8Scalars_cons3 {b0 b1 b2 : UInt8} {rest : ByteSeq}
    (h : validUtf8Seq3 b0 b1 b2 = true) :
    decodeUtf8Scalars (b0 :: b1 :: b2 :: rest) =
      ((b0.toNat - 0xE0) * 4096 + (b1.toNat - 0x80) * 64 + (b2.toNat - 0x80)) ::
        decodeUtf8Scalars rest := by
  conv => lhs; unfold decodeUtf8Scalars
  simp [not_ascii_of_seq3 h, not_seq2_of_seq3 h, h]

theorem decodeUtf8Scalars_cons4 {b0 b1 b2 b3 : UInt8} {rest : ByteSeq}
    (h : validUtf8Seq4 b0 b1 b2 b3 = true) :
    decodeUtf8Scalars (b0 :: b1 :: b2 :: b3 :: rest) =
      ((b0.toNat - 0xF0) * 262144 + (b1.toNat - 0x80) * 4096 +
        (b2.toNat - 0x80) * 64 + (b3.toNat - 0x80)) :: decodeUtf8Scalars rest := by
  conv => lhs; unfold decodeUtf8Scalars
  simp [not_ascii_of_seq4 h, not_seq2_of_seq4 h, not_seq3_of_seq4 h, h]

/-- Scalar value range lemmas for 1-, 2-, 3-, and 4-byte RFC 3629 UTF-8 encodings. -/
theorem utf8_scalar_range1 {b : UInt8} (h : isAsciiByte b = true) :
    b.toNat ≤ 0x7F := by
  unfold isAsciiByte at h; simpa using h

theorem utf8_scalar_range2 {b0 b1 : UInt8} (h : validUtf8Seq2 b0 b1 = true) :
    0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF ∧ 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF ∧
    0x80 ≤ (b0.toNat - 0xC0) * 64 + (b1.toNat - 0x80) ∧
    (b0.toNat - 0xC0) * 64 + (b1.toNat - 0x80) ≤ 0x7FF := by
  unfold validUtf8Seq2 isContByte at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem utf8_scalar_range3 {b0 b1 b2 : UInt8} (h : validUtf8Seq3 b0 b1 b2 = true) :
    0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF ∧
    0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF ∧
    0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF ∧
    0x800 ≤ (b0.toNat - 0xE0) * 4096 + (b1.toNat - 0x80) * 64 + (b2.toNat - 0x80) ∧
    (b0.toNat - 0xE0) * 4096 + (b1.toNat - 0x80) * 64 + (b2.toNat - 0x80) ≤ 0xFFFF := by
  unfold validUtf8Seq3 isContByte at h
  split at h
  · rename_i heq
    have hb0 : b0.toNat = 0xE0 := by simpa using heq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
  · split at h
    · rename_i heq
      have hb0 : b0.toNat = 0xED := by simpa using heq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h; omega

theorem utf8_scalar_range4 {b0 b1 b2 b3 : UInt8} (h : validUtf8Seq4 b0 b1 b2 b3 = true) :
    0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4 ∧
    0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF ∧
    0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF ∧
    0x80 ≤ b3.toNat ∧ b3.toNat ≤ 0xBF ∧
    0x10000 ≤ (b0.toNat - 0xF0) * 262144 + (b1.toNat - 0x80) * 4096 +
      (b2.toNat - 0x80) * 64 + (b3.toNat - 0x80) ∧
    (b0.toNat - 0xF0) * 262144 + (b1.toNat - 0x80) * 4096 +
      (b2.toNat - 0x80) * 64 + (b3.toNat - 0x80) ≤ 0x10FFFF := by
  unfold validUtf8Seq4 isContByte at h
  split at h
  · rename_i heq
    have hb0 : b0.toNat = 0xF0 := by simpa using heq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
  · split at h
    · rename_i heq
      have hb0 : b0.toNat = 0xF4 := by simpa using heq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega

/-- **Theorem 3a (`utf8_byte_order_eq_scalar_order`)**:
    For any two RFC 3629 valid UTF-8 byte sequences `s1` and `s2`, lexicographical
    unsigned byte comparison (`memcmp` / `byteSeqCmp`) is *identically equal* to
    lexicographical Unicode scalar codepoint comparison (`listNatCmp`).
    This justifies compiling constant-string `<` / `<=` folding directly on UTF-8 bytes! -/
theorem utf8_byte_order_eq_scalar_order {s1 s2 : ByteSeq}
    (h1 : Utf8Valid s1) (h2 : Utf8Valid s2) :
    byteSeqCmp s1 s2 = listNatCmp (decodeUtf8Scalars s1) (decodeUtf8Scalars s2) := by
  induction h1 generalizing s2 with
  | nil =>
      cases h2 with
      | nil => rw [decodeUtf8Scalars_nil]; rfl
      | cons1 ha _ => rw [decodeUtf8Scalars_nil, decodeUtf8Scalars_cons1 ha]; rfl
      | cons2 ha _ => rw [decodeUtf8Scalars_nil, decodeUtf8Scalars_cons2 ha]; rfl
      | cons3 ha _ => rw [decodeUtf8Scalars_nil, decodeUtf8Scalars_cons3 ha]; rfl
      | cons4 ha _ => rw [decodeUtf8Scalars_nil, decodeUtf8Scalars_cons4 ha]; rfl
  | @cons1 a0 r1 ha1 _ ih =>
      have hra := utf8_scalar_range1 ha1
      cases h2 with
      | nil => rw [decodeUtf8Scalars_cons1 ha1, decodeUtf8Scalars_nil]; rfl
      | @cons1 b0 r2 hb1 hr2 =>
          rw [decodeUtf8Scalars_cons1 ha1, decodeUtf8Scalars_cons1 hb1]
          simp only [byteSeqCmp, listNatCmp]
          cases compare a0.toNat b0.toNat with
          | lt => rfl
          | gt => rfl
          | eq => exact ih hr2
      | @cons2 b0 b1 r2 hb2 _ =>
          have hrb := utf8_scalar_range2 hb2
          rw [decodeUtf8Scalars_cons1 ha1, decodeUtf8Scalars_cons2 hb2]
          simp only [byteSeqCmp, listNatCmp]
          rw [compare_nat_lt (by omega)]; dsimp only; rw [compare_nat_lt (by omega)]
      | @cons3 b0 b1 b2 r2 hb3 _ =>
          have hrb := utf8_scalar_range3 hb3
          rw [decodeUtf8Scalars_cons1 ha1, decodeUtf8Scalars_cons3 hb3]
          simp only [byteSeqCmp, listNatCmp]
          rw [compare_nat_lt (by omega)]; dsimp only; rw [compare_nat_lt (by omega)]
      | @cons4 b0 b1 b2 b3 r2 hb4 _ =>
          have hrb := utf8_scalar_range4 hb4
          rw [decodeUtf8Scalars_cons1 ha1, decodeUtf8Scalars_cons4 hb4]
          simp only [byteSeqCmp, listNatCmp]
          rw [compare_nat_lt (by omega)]; dsimp only; rw [compare_nat_lt (by omega)]
  | @cons2 a0 a1 r1 ha2 _ ih =>
      have hra := utf8_scalar_range2 ha2
      cases h2 with
      | nil => rw [decodeUtf8Scalars_cons2 ha2, decodeUtf8Scalars_nil]; rfl
      | @cons1 b0 r2 hb1 _ =>
          have hrb := utf8_scalar_range1 hb1
          rw [decodeUtf8Scalars_cons2 ha2, decodeUtf8Scalars_cons1 hb1]
          simp only [byteSeqCmp, listNatCmp]
          rw [compare_nat_gt (by omega)]; dsimp only; rw [compare_nat_gt (by omega)]
      | @cons2 b0 b1 r2 hb2 hr2 =>
          have hrb := utf8_scalar_range2 hb2
          rw [decodeUtf8Scalars_cons2 ha2, decodeUtf8Scalars_cons2 hb2]
          simp only [byteSeqCmp, listNatCmp]
          by_cases h0lt : a0.toNat < b0.toNat
          · rw [compare_nat_lt h0lt]; dsimp only; rw [compare_nat_lt (by omega)]
          · by_cases h0gt : b0.toNat < a0.toNat
            · rw [compare_nat_gt h0gt]; dsimp only; rw [compare_nat_gt (by omega)]
            · have h0eq : a0.toNat = b0.toNat := by omega
              rw [compare_nat_eq h0eq]
              by_cases h1lt : a1.toNat < b1.toNat
              · rw [compare_nat_lt h1lt]; dsimp only; rw [compare_nat_lt (by omega)]
              · by_cases h1gt : b1.toNat < a1.toNat
                · rw [compare_nat_gt h1gt]; dsimp only; rw [compare_nat_gt (by omega)]
                · have h1eq : a1.toNat = b1.toNat := by omega
                  rw [compare_nat_eq h1eq, compare_nat_eq (by omega)]
                  exact ih hr2
      | @cons3 b0 b1 b2 r2 hb3 _ =>
          have hrb := utf8_scalar_range3 hb3
          rw [decodeUtf8Scalars_cons2 ha2, decodeUtf8Scalars_cons3 hb3]
          simp only [byteSeqCmp, listNatCmp]
          rw [compare_nat_lt (by omega)]; dsimp only; rw [compare_nat_lt (by omega)]
      | @cons4 b0 b1 b2 b3 r2 hb4 _ =>
          have hrb := utf8_scalar_range4 hb4
          rw [decodeUtf8Scalars_cons2 ha2, decodeUtf8Scalars_cons4 hb4]
          simp only [byteSeqCmp, listNatCmp]
          rw [compare_nat_lt (by omega)]; dsimp only; rw [compare_nat_lt (by omega)]
  | @cons3 a0 a1 a2 r1 ha3 _ ih =>
      have hra := utf8_scalar_range3 ha3
      cases h2 with
      | nil => rw [decodeUtf8Scalars_cons3 ha3, decodeUtf8Scalars_nil]; rfl
      | @cons1 b0 r2 hb1 _ =>
          have hrb := utf8_scalar_range1 hb1
          rw [decodeUtf8Scalars_cons3 ha3, decodeUtf8Scalars_cons1 hb1]
          simp only [byteSeqCmp, listNatCmp]
          rw [compare_nat_gt (by omega)]; dsimp only; rw [compare_nat_gt (by omega)]
      | @cons2 b0 b1 r2 hb2 _ =>
          have hrb := utf8_scalar_range2 hb2
          rw [decodeUtf8Scalars_cons3 ha3, decodeUtf8Scalars_cons2 hb2]
          simp only [byteSeqCmp, listNatCmp]
          rw [compare_nat_gt (by omega)]; dsimp only; rw [compare_nat_gt (by omega)]
      | @cons3 b0 b1 b2 r2 hb3 hr2 =>
          have hrb := utf8_scalar_range3 hb3
          rw [decodeUtf8Scalars_cons3 ha3, decodeUtf8Scalars_cons3 hb3]
          simp only [byteSeqCmp, listNatCmp]
          by_cases h0lt : a0.toNat < b0.toNat
          · rw [compare_nat_lt h0lt]; dsimp only; rw [compare_nat_lt (by omega)]
          · by_cases h0gt : b0.toNat < a0.toNat
            · rw [compare_nat_gt h0gt]; dsimp only; rw [compare_nat_gt (by omega)]
            · have h0eq : a0.toNat = b0.toNat := by omega
              rw [compare_nat_eq h0eq]
              by_cases h1lt : a1.toNat < b1.toNat
              · rw [compare_nat_lt h1lt]; dsimp only; rw [compare_nat_lt (by omega)]
              · by_cases h1gt : b1.toNat < a1.toNat
                · rw [compare_nat_gt h1gt]; dsimp only; rw [compare_nat_gt (by omega)]
                · have h1eq : a1.toNat = b1.toNat := by omega
                  rw [compare_nat_eq h1eq]
                  by_cases h2lt : a2.toNat < b2.toNat
                  · rw [compare_nat_lt h2lt]; dsimp only; rw [compare_nat_lt (by omega)]
                  · by_cases h2gt : b2.toNat < a2.toNat
                    · rw [compare_nat_gt h2gt]; dsimp only; rw [compare_nat_gt (by omega)]
                    · have h2eq : a2.toNat = b2.toNat := by omega
                      rw [compare_nat_eq h2eq, compare_nat_eq (by omega)]
                      exact ih hr2
      | @cons4 b0 b1 b2 b3 r2 hb4 _ =>
          have hrb := utf8_scalar_range4 hb4
          rw [decodeUtf8Scalars_cons3 ha3, decodeUtf8Scalars_cons4 hb4]
          simp only [byteSeqCmp, listNatCmp]
          rw [compare_nat_lt (by omega)]; dsimp only; rw [compare_nat_lt (by omega)]
  | @cons4 a0 a1 a2 a3 r1 ha4 _ ih =>
      have hra := utf8_scalar_range4 ha4
      cases h2 with
      | nil => rw [decodeUtf8Scalars_cons4 ha4, decodeUtf8Scalars_nil]; rfl
      | @cons1 b0 r2 hb1 _ =>
          have hrb := utf8_scalar_range1 hb1
          rw [decodeUtf8Scalars_cons4 ha4, decodeUtf8Scalars_cons1 hb1]
          simp only [byteSeqCmp, listNatCmp]
          rw [compare_nat_gt (by omega)]; dsimp only; rw [compare_nat_gt (by omega)]
      | @cons2 b0 b1 r2 hb2 _ =>
          have hrb := utf8_scalar_range2 hb2
          rw [decodeUtf8Scalars_cons4 ha4, decodeUtf8Scalars_cons2 hb2]
          simp only [byteSeqCmp, listNatCmp]
          rw [compare_nat_gt (by omega)]; dsimp only; rw [compare_nat_gt (by omega)]
      | @cons3 b0 b1 b2 r2 hb3 _ =>
          have hrb := utf8_scalar_range3 hb3
          rw [decodeUtf8Scalars_cons4 ha4, decodeUtf8Scalars_cons3 hb3]
          simp only [byteSeqCmp, listNatCmp]
          rw [compare_nat_gt (by omega)]; dsimp only; rw [compare_nat_gt (by omega)]
      | @cons4 b0 b1 b2 b3 r2 hb4 hr2 =>
          have hrb := utf8_scalar_range4 hb4
          rw [decodeUtf8Scalars_cons4 ha4, decodeUtf8Scalars_cons4 hb4]
          simp only [byteSeqCmp, listNatCmp]
          by_cases h0lt : a0.toNat < b0.toNat
          · rw [compare_nat_lt h0lt]; dsimp only; rw [compare_nat_lt (by omega)]
          · by_cases h0gt : b0.toNat < a0.toNat
            · rw [compare_nat_gt h0gt]; dsimp only; rw [compare_nat_gt (by omega)]
            · have h0eq : a0.toNat = b0.toNat := by omega
              rw [compare_nat_eq h0eq]
              by_cases h1lt : a1.toNat < b1.toNat
              · rw [compare_nat_lt h1lt]; dsimp only; rw [compare_nat_lt (by omega)]
              · by_cases h1gt : b1.toNat < a1.toNat
                · rw [compare_nat_gt h1gt]; dsimp only; rw [compare_nat_gt (by omega)]
                · have h1eq : a1.toNat = b1.toNat := by omega
                  rw [compare_nat_eq h1eq]
                  by_cases h2lt : a2.toNat < b2.toNat
                  · rw [compare_nat_lt h2lt]; dsimp only; rw [compare_nat_lt (by omega)]
                  · by_cases h2gt : b2.toNat < a2.toNat
                    · rw [compare_nat_gt h2gt]; dsimp only; rw [compare_nat_gt (by omega)]
                    · have h2eq : a2.toNat = b2.toNat := by omega
                      rw [compare_nat_eq h2eq]
                      by_cases h3lt : a3.toNat < b3.toNat
                      · rw [compare_nat_lt h3lt]; dsimp only; rw [compare_nat_lt (by omega)]
                      · by_cases h3gt : b3.toNat < a3.toNat
                        · rw [compare_nat_gt h3gt]; dsimp only; rw [compare_nat_gt (by omega)]
                        · have h3eq : a3.toNat = b3.toNat := by omega
                          rw [compare_nat_eq h3eq, compare_nat_eq (by omega)]
                          exact ih hr2

/-- Constant-slice + constant-string comparison folding: evaluates `(s[a..b]) <op> t`
    at compile time while strictly preserving fail-closed traps when bounds or UTF-8
    boundaries fail. -/
def foldConstUtf8SliceCmp (op : CmpOp) (s : ByteSeq) (a b : Nat) (t : ByteSeq) : SliceResult Bool :=
  if a ≤ b ∧ b ≤ s.length then
    if isCharBoundary s a && isCharBoundary s b then
      .ok (evalCmpOp op (rawSlice s a b) t)
    else
      .trap .badUtf8Boundary
  else
    .trap .outOfBounds

/-- **Theorem 3b (`const_slice_cmp_fold_sound`)**:
    Compile-time constant-slice comparison folding is *identically equal* to runtime
    `checkedUtf8Slice s a b` followed by `evalCmpOp op · t` — preserving both `.ok`
    booleans and fail-closed traps. -/
theorem const_slice_cmp_fold_sound (op : CmpOp) (s : ByteSeq) (a b : Nat) (t : ByteSeq) :
    (checkedUtf8Slice s a b).bind (fun sl => .ok (evalCmpOp op sl t)) =
    foldConstUtf8SliceCmp op s a b t := by
  unfold checkedUtf8Slice foldConstUtf8SliceCmp SliceResult.bind
  by_cases h1 : a ≤ b ∧ b ≤ s.length
  · simp only [h1, and_self, ↓reduceIte]
    by_cases h2 : (isCharBoundary s a && isCharBoundary s b) = true
    · simp only [h2, ↓reduceIte]
    · simp [h2]
  · simp only [h1, ↓reduceIte]

/-- **Theorem 3c (`empty_slice_cmp_fold_sound`)**:
    When `a ≤ s.length` and `isCharBoundary s a = true`, `s[a..a] == ""` folds soundly
    to `.ok true` (and `s[a..a] != ""` to `.ok false`). -/
theorem empty_slice_cmp_fold_sound (s : ByteSeq) (a : Nat)
    (ha : a ≤ s.length) (hcb : isCharBoundary s a = true) :
    (checkedUtf8Slice s a a).bind (fun sl => .ok (evalCmpOp .eq sl [])) = .ok true ∧
    (checkedUtf8Slice s a a).bind (fun sl => .ok (evalCmpOp .ne sl [])) = .ok false := by
  rw [const_slice_cmp_fold_sound, const_slice_cmp_fold_sound]
  unfold foldConstUtf8SliceCmp evalCmpOp
  simp [ha, hcb, rawSlice_empty]

/-! ============================================================================
    Part 4: Perceus RC Heap, Inductive IR/CFG Operational Semantics &
            RC-Balanced Optimization Soundness
    ============================================================================ -/

/-- Heap object identifier. -/
abbrev ObjId := Nat

/-- SSA / virtual register identifier. -/
abbrev Reg := Nat

/-- Basic block identifier in a CFG. -/
abbrev BlockId := Nat

/-- Perceus reference-counted heap object for strings, bytes, views, and mutable buffers. -/
inductive HeapObj where
  | immBytes (rc : Nat) (data : ByteSeq)
  | immStr (rc : Nat) (data : ByteSeq)
  | sliceView (rc : Nat) (backing : ObjId) (off len : Nat) (isStr : Bool)
  | mutBuf (rc : Nat) (data : ByteSeq)
  deriving DecidableEq, Repr

/-- Reference count of a `HeapObj`. -/
def HeapObj.rc : HeapObj → Nat
  | .immBytes r _ => r
  | .immStr r _ => r
  | .sliceView r _ _ _ _ => r
  | .mutBuf r _ => r

/-- Set the reference count of a `HeapObj`. -/
def HeapObj.withRc (o : HeapObj) (r : Nat) : HeapObj :=
  match o with
  | .immBytes _ d => .immBytes r d
  | .immStr _ d => .immStr r d
  | .sliceView _ b off len s => .sliceView r b off len s
  | .mutBuf _ d => .mutBuf r d

/-- Perceus heap state: partial map from `ObjId` to `HeapObj` plus fresh allocator counter. -/
structure Heap where
  objs   : ObjId → Option HeapObj
  nextId : ObjId

/-- Update a single heap slot. -/
def Heap.setObj (h : Heap) (id : ObjId) (o : Option HeapObj) : Heap :=
  { h with objs := fun x => if x == id then o else h.objs x }

/-- Allocate a fresh object at `h.nextId` and bump `nextId`. -/
def Heap.alloc (h : Heap) (o : HeapObj) : ObjId × Heap :=
  (h.nextId, { objs := fun x => if x == h.nextId then some o else h.objs x, nextId := h.nextId + 1 })

/-- Increment the reference count of `id` by 1 if present. -/
def Heap.incRc (h : Heap) (id : ObjId) : Heap :=
  match h.objs id with
  | some o => h.setObj id (some (o.withRc (o.rc + 1)))
  | none => h

/-- Decrement the reference count of `id` by 1; if a `sliceView` transitions `1 → 0`,
    also decrement its backing object's reference count by 1 (Perceus drop semantics). -/
def Heap.decRc (h : Heap) (id : ObjId) : Heap :=
  match h.objs id with
  | some (.sliceView r bid off len isStr) =>
      let h1 := h.setObj id (some (.sliceView (r - 1) bid off len isStr))
      if r == 1 then
        match h1.objs bid with
        | some bo => h1.setObj bid (some (bo.withRc (bo.rc - 1)))
        | none => h1
      else
        h1
  | some o => h.setObj id (some (o.withRc (o.rc - 1)))
  | none => h

/-- Resolve any live immutable handle (`immBytes`, `immStr`, or `sliceView`) to its
    `(backingId, baseOff, curLen, isStr, backingData)`. Returns `none` for `mutBuf`,
    dead (`rc = 0`), or missing handles. -/
def Heap.resolveImm (h : Heap) (id : ObjId) : Option (ObjId × Nat × Nat × Bool × ByteSeq) :=
  match h.objs id with
  | some (.immBytes rc data) =>
      if rc > 0 then some (id, 0, data.length, false, data) else none
  | some (.immStr rc data) =>
      if rc > 0 then some (id, 0, data.length, true, data) else none
  | some (.sliceView rc bid off len isStr) =>
      if rc > 0 then
        match h.objs bid with
        | some (.immBytes brc bdata) =>
            if !isStr && brc > 0 && off + len ≤ bdata.length then
              some (bid, off, len, false, bdata)
            else none
        | some (.immStr brc bdata) =>
            if isStr && brc > 0 && off + len ≤ bdata.length then
              some (bid, off, len, true, bdata)
            else none
        | _ => none
      else none
  | _ => none

/-- Observable byte payload & `isStr` tag of any live handle (including `mutBuf`). -/
def Heap.readBytes (h : Heap) (id : ObjId) : SliceResult (ByteSeq × Bool) :=
  match h.objs id with
  | some (.immBytes rc data) =>
      if rc > 0 then .ok (data, false) else .trap .danglingHandle
  | some (.immStr rc data) =>
      if rc > 0 then .ok (data, true) else .trap .danglingHandle
  | some (.mutBuf rc data) =>
      if rc > 0 then .ok (data, false) else .trap .danglingHandle
  | some (.sliceView rc bid off len isStr) =>
      if rc > 0 then
        match h.objs bid with
        | some (.immBytes brc bdata) =>
            if !isStr && brc > 0 && off + len ≤ bdata.length then
              .ok (rawSlice bdata off (off + len), false)
            else .trap .danglingHandle
        | some (.immStr brc bdata) =>
            if isStr && brc > 0 && off + len ≤ bdata.length then
              .ok (rawSlice bdata off (off + len), true)
            else .trap .danglingHandle
        | _ => .trap .danglingHandle
      else .trap .danglingHandle
  | none => .trap .danglingHandle

/-- Structural heap & UTF-8 well-formedness invariant:
    1. Freshness: all `id ≥ h.nextId` are `none`.
    2. UTF-8 validity: every `immStr` carries RFC 3629 valid UTF-8 bytes.
    3. View soundness: every `sliceView` targets a strictly older immutable backing object
       (`bid < id`) with valid bounds, non-zero backing `rc` when live, and valid UTF-8
       scalar boundaries when `isStr = true`. -/
structure HeapWF (h : Heap) : Prop where
  fresh : ∀ id, h.nextId ≤ id → h.objs id = none
  strUtf8 : ∀ id rc data, h.objs id = some (.immStr rc data) → Utf8Valid data
  viewValid : ∀ id rc bid off len isStr,
      h.objs id = some (.sliceView rc bid off len isStr) →
      bid < id ∧
      ∃ brc bdata,
        (if isStr then h.objs bid = some (.immStr brc bdata)
         else h.objs bid = some (.immBytes brc bdata)) ∧
        off + len ≤ bdata.length ∧
        (rc > 0 → brc > 0) ∧
        (isStr = true → isCharBoundary bdata off = true ∧ isCharBoundary bdata (off + len) = true)

/-- Runtime register value. -/
inductive Val where
  | vBool (b : Bool)
  | vHandle (id : ObjId)
  | vNull
  deriving DecidableEq, Repr

/-- Machine state: Perceus RC heap + register file. -/
structure State where
  heap : Heap
  regs : Reg → Val

/-- Full state well-formedness: `HeapWF` plus every handle in registers is `< heap.nextId`. -/
structure StateWF (st : State) : Prop where
  heapWf : HeapWF st.heap
  regsWf : ∀ r id, st.regs r = .vHandle id → id < st.heap.nextId

/-- Update a single register in `State`. -/
def State.setReg (st : State) (r : Reg) (v : Val) : State :=
  { st with regs := fun x => if x == r then v else st.regs x }

/-- String/bytes IR instruction set (modeling `zedc` SSA/Perceus IR). -/
inductive Instr where
  | constBool (dst : Reg) (b : Bool)
  | constStr (dst : Reg) (bs : ByteSeq)
  | constBytes (dst : Reg) (bs : ByteSeq)
  | sliceBytes (dst src : Reg) (a b : Nat)
  | fusedSliceBytes (dst src : Reg) (a b c d : Nat)
  | sliceStr (dst src : Reg) (a b : Nat)
  | fusedSliceStr (dst src : Reg) (a b c d : Nat)
  | cmpStr (op : CmpOp) (dst lhs rhs : Reg)
  | dropHandle (r : Reg)
  | mutWrite (r : Reg) (idx : Nat) (byte : UInt8)
  deriving DecidableEq, Repr

/-- Single-instruction deterministic semantics (fail-closed on all bounds/UTF-8/type errors). -/
def execInstr (st : State) (ins : Instr) : SliceResult State :=
  match ins with
  | .constBool dst b =>
      .ok (st.setReg dst (.vBool b))
  | .constStr dst bs =>
      if isValidUtf8 bs then
        let (id, h1) := st.heap.alloc (.immStr 1 bs)
        .ok (({ heap := h1, regs := st.regs : State }).setReg dst (.vHandle id))
      else
        .trap .badUtf8Literal
  | .constBytes dst bs =>
      let (id, h1) := st.heap.alloc (.immBytes 1 bs)
      .ok (({ heap := h1, regs := st.regs : State }).setReg dst (.vHandle id))
  | .sliceBytes dst src a b =>
      match st.regs src with
      | .vHandle sid =>
          match st.heap.resolveImm sid with
          | some (bid, baseOff, curLen, false, _) =>
              if a ≤ b ∧ b ≤ curLen then
                let h1 := st.heap.incRc bid
                let (vid, h2) := h1.alloc (.sliceView 1 bid (baseOff + a) (b - a) false)
                .ok (({ heap := h2, regs := st.regs : State }).setReg dst (.vHandle vid))
              else
                .trap .outOfBounds
          | some (_, _, _, true, _) => .trap .typeMismatch
          | none => .trap .danglingHandle
      | .vNull => .trap .nullHandle
      | .vBool _ => .trap .typeMismatch
  | .fusedSliceBytes dst src a b c d =>
      match st.regs src with
      | .vHandle sid =>
          match st.heap.resolveImm sid with
          | some (bid, baseOff, curLen, false, _) =>
              if a ≤ b ∧ b ≤ curLen then
                if c ≤ d ∧ d ≤ b - a then
                  let h1 := st.heap.incRc bid
                  let (vid, h2) := h1.alloc (.sliceView 1 bid (baseOff + a + c) (d - c) false)
                  .ok (({ heap := h2, regs := st.regs : State }).setReg dst (.vHandle vid))
                else
                  .trap .outOfBounds
              else
                .trap .outOfBounds
          | some (_, _, _, true, _) => .trap .typeMismatch
          | none => .trap .danglingHandle
      | .vNull => .trap .nullHandle
      | .vBool _ => .trap .typeMismatch
  | .sliceStr dst src a b =>
      match st.regs src with
      | .vHandle sid =>
          match st.heap.resolveImm sid with
          | some (bid, baseOff, curLen, true, bdata) =>
              if a ≤ b ∧ b ≤ curLen then
                if isCharBoundary bdata (baseOff + a) && isCharBoundary bdata (baseOff + b) then
                  let h1 := st.heap.incRc bid
                  let (vid, h2) := h1.alloc (.sliceView 1 bid (baseOff + a) (b - a) true)
                  .ok (({ heap := h2, regs := st.regs : State }).setReg dst (.vHandle vid))
                else
                  .trap .badUtf8Boundary
              else
                .trap .outOfBounds
          | some (_, _, _, false, _) => .trap .typeMismatch
          | none => .trap .danglingHandle
      | .vNull => .trap .nullHandle
      | .vBool _ => .trap .typeMismatch
  | .fusedSliceStr dst src a b c d =>
      match st.regs src with
      | .vHandle sid =>
          match st.heap.resolveImm sid with
          | some (bid, baseOff, curLen, true, bdata) =>
              if a ≤ b ∧ b ≤ curLen then
                if isCharBoundary bdata (baseOff + a) && isCharBoundary bdata (baseOff + b) then
                  if c ≤ d ∧ d ≤ b - a then
                    if isCharBoundary bdata (baseOff + a + c) &&
                       isCharBoundary bdata (baseOff + a + d) then
                      let h1 := st.heap.incRc bid
                      let (vid, h2) := h1.alloc (.sliceView 1 bid (baseOff + a + c) (d - c) true)
                      .ok (({ heap := h2, regs := st.regs : State }).setReg dst (.vHandle vid))
                    else
                      .trap .badUtf8Boundary
                  else
                    .trap .outOfBounds
                else
                  .trap .badUtf8Boundary
              else
                .trap .outOfBounds
          | some (_, _, _, false, _) => .trap .typeMismatch
          | none => .trap .danglingHandle
      | .vNull => .trap .nullHandle
      | .vBool _ => .trap .typeMismatch
  | .cmpStr op dst lhs rhs =>
      match st.regs lhs, st.regs rhs with
      | .vHandle id1, .vHandle id2 =>
          match st.heap.readBytes id1, st.heap.readBytes id2 with
          | .ok (b1, _), .ok (b2, _) => .ok (st.setReg dst (.vBool (evalCmpOp op b1 b2)))
          | .trap e, _ => .trap e
          | _, .trap e => .trap e
      | .vNull, _ => .trap .nullHandle
      | _, .vNull => .trap .nullHandle
      | _, _ => .trap .typeMismatch
  | .dropHandle r =>
      match st.regs r with
      | .vHandle id => .ok (({ heap := st.heap.decRc id, regs := st.regs : State }).setReg r .vNull)
      | _ => .ok (st.setReg r .vNull)
  | .mutWrite r idx byte =>
      match st.regs r with
      | .vHandle id =>
          match st.heap.objs id with
          | some (.mutBuf rc data) =>
              if rc > 0 ∧ idx < data.length then
                .ok { st with heap := st.heap.setObj id (some (.mutBuf rc (data.set idx byte))) }
              else
                .trap .outOfBounds
          | _ => .trap .typeMismatch
      | .vNull => .trap .nullHandle
      | .vBool _ => .trap .typeMismatch

/-- Inductive big-step operational semantics for an IR instruction block. -/
inductive ExecBlock : State → List Instr → SliceResult State → Prop where
  | nil (st : State) : ExecBlock st [] (.ok st)
  | stepTrap {st : State} {ins : Instr} {rest : List Instr} {e : SliceTrap} :
      execInstr st ins = .trap e → ExecBlock st (ins :: rest) (.trap e)
  | stepOk {st st1 : State} {ins : Instr} {rest : List Instr} {res : SliceResult State} :
      execInstr st ins = .ok st1 → ExecBlock st1 rest res → ExecBlock st (ins :: rest) res

/-- Executable block runner matching `ExecBlock`. -/
def runBlock (st : State) : List Instr → SliceResult State
  | [] => .ok st
  | ins :: rest =>
      match execInstr st ins with
      | .ok st1 => runBlock st1 rest
      | .trap e => .trap e

/-- Soundness and completeness of `runBlock` with respect to inductive `ExecBlock`. -/
theorem execBlock_iff_runBlock (st : State) (ins : List Instr) (res : SliceResult State) :
    ExecBlock st ins res ↔ runBlock st ins = res := by
  constructor
  · intro h
    induction h with
    | nil _ => rfl
    | stepTrap htrap => simp [runBlock, htrap]
    | stepOk hok _ ih => simp [runBlock, hok, ih]
  · intro h
    induction ins generalizing st with
    | nil =>
        simp only [runBlock] at h
        subst h; exact .nil st
    | cons i rest ih =>
        unfold runBlock at h
        cases hstep : execInstr st i with
        | trap e =>
            rw [hstep] at h; subst h
            exact .stepTrap hstep
        | ok st1 =>
            rw [hstep] at h
            exact .stepOk hstep (ih st1 h)

/-! ### Heap & Perceus RC-Balance Lemmas -/

/-- When `resolveImm h sid = some (bid, off, len, isStr, bdata)` on a well-formed heap,
    `bid < h.nextId`, `bid` holds the backing immutable object with `brc > 0`, and
    `off + len ≤ bdata.length`. -/
theorem resolveImm_backing_spec {h : Heap} (hwf : HeapWF h) {sid bid off len isStr bdata}
    (hres : h.resolveImm sid = some (bid, off, len, isStr, bdata)) :
    bid < h.nextId ∧
    off + len ≤ bdata.length ∧
    ∃ brc, brc > 0 ∧
      (if isStr then h.objs bid = some (.immStr brc bdata)
       else h.objs bid = some (.immBytes brc bdata)) := by
  unfold Heap.resolveImm at hres
  cases hobj : h.objs sid with
  | none => rw [hobj] at hres; simp at hres
  | some obj =>
      rw [hobj] at hres
      cases obj with
      | immBytes rc data =>
          simp only at hres
          split at hres
          · rename_i hrc
            simp only [Option.some.injEq, Prod.mk.injEq] at hres
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hres
            have hlt : sid < h.nextId :=
              match Nat.lt_or_ge sid h.nextId with
              | .inl hlt => hlt
              | .inr hge => by have hnone := hwf.fresh sid hge; rw [hobj] at hnone; cases hnone
            exact ⟨hlt, by omega, rc, hrc, by simp [hobj]⟩
          · simp at hres
      | immStr rc data =>
          simp only at hres
          split at hres
          · rename_i hrc
            simp only [Option.some.injEq, Prod.mk.injEq] at hres
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hres
            have hlt : sid < h.nextId :=
              match Nat.lt_or_ge sid h.nextId with
              | .inl hlt => hlt
              | .inr hge => by have hnone := hwf.fresh sid hge; rw [hobj] at hnone; cases hnone
            exact ⟨hlt, by omega, rc, hrc, by simp [hobj]⟩
          · simp at hres
      | mutBuf _ _ => simp at hres
      | sliceView rc b o l s =>
          simp only at hres
          split at hres
          · cases hbobj : h.objs b with
            | none => rw [hbobj] at hres; simp at hres
            | some bobj =>
                rw [hbobj] at hres
                cases bobj with
                | immBytes brc bd =>
                    simp only at hres
                    split at hres
                    · rename_i hcond
                      simp only [Option.some.injEq, Prod.mk.injEq] at hres
                      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hres
                      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
                      have hlt : b < h.nextId :=
                        match Nat.lt_or_ge b h.nextId with
                        | .inl hlt => hlt
                        | .inr hge => by have hnone := hwf.fresh b hge; rw [hbobj] at hnone; cases hnone
                      exact ⟨hlt, hcond.2, brc, hcond.1.2, by simp [hbobj]⟩
                    · simp at hres
                | immStr brc bd =>
                    simp only at hres
                    split at hres
                    · rename_i hcond
                      simp only [Option.some.injEq, Prod.mk.injEq] at hres
                      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hres
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                      have hlt : b < h.nextId :=
                        match Nat.lt_or_ge b h.nextId with
                        | .inl hlt => hlt
                        | .inr hge => by have hnone := hwf.fresh b hge; rw [hbobj] at hnone; cases hnone
                      exact ⟨hlt, hcond.2, brc, hcond.1.2, by simp [hbobj]⟩
                    · simp at hres
                | _ => simp at hres
          · simp at hres

/-- Every live `sliceView` with `isStr = true` on a well-formed heap reads a valid UTF-8
    byte sequence! -/
theorem readBytes_str_utf8Valid {h : Heap} (hwf : HeapWF h) {id : ObjId} {bs : ByteSeq}
    (hread : h.readBytes id = .ok (bs, true)) :
    Utf8Valid bs := by
  unfold Heap.readBytes at hread
  cases hobj : h.objs id with
  | none => rw [hobj] at hread; simp at hread
  | some obj =>
      rw [hobj] at hread
      cases obj with
      | immBytes rc data =>
          simp only at hread
          split at hread <;> simp at hread
      | mutBuf rc data =>
          simp only at hread
          split at hread <;> simp at hread
      | immStr rc data =>
          simp only at hread
          split at hread
          · simp only [SliceResult.ok.injEq, Prod.mk.injEq] at hread
            obtain ⟨rfl, _⟩ := hread
            exact hwf.strUtf8 id rc data hobj
          · simp at hread
      | sliceView rc bid off len isStr =>
          simp only at hread
          split at hread
          · cases hbobj : h.objs bid with
            | none => rw [hbobj] at hread; simp at hread
            | some bobj =>
                rw [hbobj] at hread
                cases bobj with
                | immBytes _ _ =>
                    simp only at hread
                    split at hread <;> simp at hread
                | immStr brc bdata =>
                    simp only at hread
                    split at hread
                    · rename_i hcond
                      simp only [SliceResult.ok.injEq, Prod.mk.injEq] at hread
                      obtain ⟨rfl, _⟩ := hread
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                      have ⟨_, brc', bdata', hbEq, _, _, hcb⟩ :=
                        hwf.viewValid id rc bid off len isStr hobj
                      rw [hcond.1.1] at hbEq
                      simp only [↓reduceIte] at hbEq
                      rw [hbobj] at hbEq
                      simp only [Option.some.injEq, HeapObj.immStr.injEq] at hbEq
                      obtain ⟨rfl, rfl⟩ := hbEq
                      have hValidBack := hwf.strUtf8 bid brc bdata hbobj
                      have ⟨hcb1, hcb2⟩ := hcb hcond.1.1
                      exact utf8Valid_rawSlice_of_boundaries bdata off (off + len)
                        hValidBack (by omega) hcond.2 hcb1 hcb2
                    · simp at hread
                | _ => simp at hread
          · simp at hread

/-- Core Perceus RC conservation for slice fusion:
    Allocating intermediate `tmp = sliceView 1 bid off1 len1 isStr` (bumping `bid`'s RC `+1`),
    then allocating `dst = sliceView 1 bid off2 len2 isStr` (bumping `bid`'s RC `+1`),
    then dropping `tmp` (decrementing `tmp`'s RC `1 → 0` and `bid`'s RC `-1`)
    leaves EVERY pre-existing heap object `id < h.nextId` with the EXACT same `HeapObj`
    (including exact same `rc`) as directly allocating `dst` once! -/
theorem perceus_rc_conservation_slice_fusion
    (h : Heap) (bid brc off1 len1 off2 len2 : Nat) (isStr : Bool) (bdata : ByteSeq)
    (hbidLt : bid < h.nextId)
    (hobj : if isStr then h.objs bid = some (.immStr brc bdata)
            else h.objs bid = some (.immBytes brc bdata)) :
    let hA1 := h.incRc bid
    let (vidTmp, hA2) := hA1.alloc (.sliceView 1 bid off1 len1 isStr)
    let hA3 := hA2.incRc bid
    let (vidDstA, hA4) := hA3.alloc (.sliceView 1 bid off2 len2 isStr)
    let hAFinal := hA4.decRc vidTmp
    let hB1 := h.incRc bid
    let (vidDstB, hBFinal) := hB1.alloc (.sliceView 1 bid off2 len2 isStr)
    (∀ id < h.nextId, hAFinal.objs id = hBFinal.objs id) ∧
    hAFinal.objs vidTmp = some (.sliceView 0 bid off1 len1 isStr) ∧
    hAFinal.objs vidDstA = some (.sliceView 1 bid off2 len2 isStr) ∧
    hBFinal.objs vidDstB = some (.sliceView 1 bid off2 len2 isStr) := by
  cases isStr
  · simp only [Bool.false_eq_true, ↓reduceIte] at hobj
    dsimp only [Heap.incRc, Heap.alloc, Heap.decRc, Heap.setObj, HeapObj.withRc, HeapObj.rc]
    have hne1 : (h.nextId == bid) = false := nat_beq_false (by omega)
    have hne2 : (bid == h.nextId) = false := nat_beq_false (by omega)
    have hne3 : (h.nextId + 1 == h.nextId) = false := nat_beq_false (by omega)
    have hne4 : (h.nextId == h.nextId + 1) = false := nat_beq_false (by omega)
    have hne5 : (bid == h.nextId + 1) = false := nat_beq_false (by omega)
    have hne6 : (h.nextId + 1 == bid) = false := nat_beq_false (by omega)
    simp only [hobj, hne1, hne2, hne3, hne4, hne5, hne6, beq_self_eq_true, ↓reduceIte,
      Nat.add_sub_cancel, Nat.sub_self, Bool.false_eq_true]
    refine ⟨?_, trivial, trivial, trivial⟩
    intro id hid
    have hi1 : (id == h.nextId) = false := nat_beq_false (Nat.ne_of_lt hid)
    have hi2 : (id == h.nextId + 1) = false := nat_beq_false (Nat.ne_of_lt (Nat.lt_succ_of_lt hid))
    by_cases hEq : id = bid
    · subst hEq; simp [hi1]
    · have hne : (id == bid) = false := nat_beq_false hEq
      simp [hne, hi1, hi2]
  · simp only [↓reduceIte] at hobj
    dsimp only [Heap.incRc, Heap.alloc, Heap.decRc, Heap.setObj, HeapObj.withRc, HeapObj.rc]
    have hne1 : (h.nextId == bid) = false := nat_beq_false (by omega)
    have hne2 : (bid == h.nextId) = false := nat_beq_false (by omega)
    have hne3 : (h.nextId + 1 == h.nextId) = false := nat_beq_false (by omega)
    have hne4 : (h.nextId == h.nextId + 1) = false := nat_beq_false (by omega)
    have hne5 : (bid == h.nextId + 1) = false := nat_beq_false (by omega)
    have hne6 : (h.nextId + 1 == bid) = false := nat_beq_false (by omega)
    simp only [hobj, hne1, hne2, hne3, hne4, hne5, hne6, beq_self_eq_true, ↓reduceIte,
      Nat.add_sub_cancel, Nat.sub_self, Bool.false_eq_true]
    refine ⟨?_, trivial, trivial, trivial⟩
    intro id hid
    have hi1 : (id == h.nextId) = false := nat_beq_false (Nat.ne_of_lt hid)
    have hi2 : (id == h.nextId + 1) = false := nat_beq_false (Nat.ne_of_lt (Nat.lt_succ_of_lt hid))
    by_cases hEq : id = bid
    · subst hEq; simp [hi1]
    · have hne : (id == bid) = false := nat_beq_false hEq
      simp [hne, hi1, hi2]

/-- Observable equivalence of two `State`s with respect to a pre-existing heap watermark
    `baseNextId` and a live-register predicate `live`:
    1. Every pre-existing heap object `id < baseNextId` is IDENTICAL (exact Perceus RC conservation).
    2. Every `r` satisfying `live r` holds an identically observable value (same `vBool`/`vNull`,
       or handles resolving to identical `(ByteSeq, isStr)`). -/
def StateObsEq (baseNextId : Nat) (live : Reg → Prop) (s1 s2 : State) : Prop :=
  (∀ id < baseNextId, s1.heap.objs id = s2.heap.objs id) ∧
  (∀ r, live r →
    match s1.regs r, s2.regs r with
    | .vBool b1, .vBool b2 => b1 = b2
    | .vNull, .vNull => True
    | .vHandle id1, .vHandle id2 => s1.heap.readBytes id1 = s2.heap.readBytes id2
    | _, _ => False)

def ResultObsEq (baseNextId : Nat) (live : Reg → Prop)
    (r1 r2 : SliceResult State) : Prop :=
  match r1, r2 with
  | .trap e1, .trap e2 => e1 = e2
  | .ok s1, .ok s2 => StateObsEq baseNextId live s1 s2
  | _, _ => False

/-- Helper: if two heaps agree on all `id < baseNextId`, and `hB` is obtained from `h`
    by incrementing `bid` and allocating at `baseNextId`, then `readBytes` agrees on all
    pre-existing handles `hid < baseNextId` under `HeapWF h`. -/
theorem readBytes_eq_of_prefix_agree
    {h hA hB : Heap} (hwf : HeapWF h) {bid brc off len : Nat} {isStr : Bool} {bdata : ByteSeq}
    (hbidObj : if isStr then h.objs bid = some (.immStr brc bdata)
               else h.objs bid = some (.immBytes brc bdata))
    (hBDef : hB = ((h.incRc bid).alloc (.sliceView 1 bid off len isStr)).2)
    (hAgree : ∀ id < h.nextId, hA.objs id = hB.objs id)
    {hid : ObjId} (hhid : hid < h.nextId) :
    hA.readBytes hid = hB.readBytes hid := by
  unfold Heap.readBytes
  rw [hAgree hid hhid]
  cases hho : hB.objs hid with
  | none => rfl
  | some o =>
      cases o with
      | immBytes _ _ => rfl
      | immStr _ _ => rfl
      | mutBuf _ _ => rfl
      | sliceView rc' bid' off' len' isStr' =>
          have hOrigObj : h.objs hid = some (.sliceView rc' bid' off' len' isStr') := by
            rw [hBDef] at hho
            have hne1 : (hid == h.nextId) = false := nat_beq_false (Nat.ne_of_lt hhid)
            cases isStr <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbidObj
            · dsimp only [Heap.alloc, Heap.incRc, Heap.setObj, HeapObj.withRc, HeapObj.rc] at hho
              simp only [hbidObj, hne1, Bool.false_eq_true, ↓reduceIte] at hho
              by_cases hEqB : hid = bid
              · subst hEqB; simp at hho
              · have hne2 : (hid == bid) = false := nat_beq_false hEqB
                simp only [hne2, Bool.false_eq_true, ↓reduceIte] at hho; exact hho
            · dsimp only [Heap.alloc, Heap.incRc, Heap.setObj, HeapObj.withRc, HeapObj.rc] at hho
              simp only [hbidObj, hne1, Bool.false_eq_true, ↓reduceIte] at hho
              by_cases hEqB : hid = bid
              · subst hEqB; simp at hho
              · have hne2 : (hid == bid) = false := nat_beq_false hEqB
                simp only [hne2, Bool.false_eq_true, ↓reduceIte] at hho; exact hho
          have ⟨hbid'Lt, _⟩ := hwf.viewValid hid rc' bid' off' len' isStr' hOrigObj
          dsimp only
          rw [hAgree bid' (Nat.lt_trans hbid'Lt hhid)]

/-- **Theorem 4a (`ir_slice_fusion_bytes_sound_and_rc_balanced`)**:
    End-to-end soundness AND Perceus RC-balance conservation for IR byte-slice fusion:
    replacing `[sliceBytes tmp src a b, sliceBytes dst tmp c d, dropHandle tmp]`
    with `[fusedSliceBytes dst src a b c d]` (when `tmp ≠ src`, `tmp ≠ dst`, and `tmp`
    is dead after the sequence) preserves exact trap/success semantics, exact observable
    bytes in all live registers, and exact Perceus refcounts on all pre-existing heap objects! -/
theorem ir_slice_fusion_bytes_sound_and_rc_balanced
    (st : State) (hwf : StateWF st)
    (dst tmp src : Reg) (a b c d : Nat)
    (hTmpNeSrc : tmp ≠ src) (hTmpNeDst : tmp ≠ dst) :
    ResultObsEq st.heap.nextId (fun r => r ≠ tmp)
      (runBlock st [.sliceBytes tmp src a b, .sliceBytes dst tmp c d, .dropHandle tmp])
      (runBlock st [.fusedSliceBytes dst src a b c d]) := by
  have _ := hTmpNeSrc
  cases hsrc : st.regs src with
  | vNull => simp [runBlock, execInstr, hsrc, ResultObsEq]
  | vBool _ => simp [runBlock, execInstr, hsrc, ResultObsEq]
  | vHandle sid =>
      cases hres : st.heap.resolveImm sid with
      | none => simp [runBlock, execInstr, hsrc, hres, ResultObsEq]
      | some val =>
          rcases val with ⟨bid, baseOff, curLen, isStr, bdata⟩
          cases isStr with
          | true => simp [runBlock, execInstr, hsrc, hres, ResultObsEq]
          | false =>
              have ⟨hbidLt, hOffLen, brc, hbrcPos, hbidObj⟩ :=
                resolveImm_backing_spec hwf.heapWf hres
              simp only [Bool.false_eq_true, ↓reduceIte] at hbidObj
              by_cases h1 : a ≤ b ∧ b ≤ curLen
              · have hResTmp :
                    ((st.heap.incRc bid).alloc (.sliceView 1 bid (baseOff + a) (b - a) false)).2.resolveImm
                      ((st.heap.incRc bid).alloc (.sliceView 1 bid (baseOff + a) (b - a) false)).1 =
                    some (bid, baseOff + a, b - a, false, bdata) := by
                  dsimp only [Heap.resolveImm, Heap.alloc, Heap.incRc, Heap.setObj,
                    HeapObj.withRc, HeapObj.rc]
                  have hne : (bid == st.heap.nextId) = false := nat_beq_false (Nat.ne_of_lt hbidLt)
                  simp [hbidObj, hne]
                  omega
                simp only [runBlock, execInstr, hsrc, hres, h1, and_self, ↓reduceIte,
                  State.setReg, beq_self_eq_true, hResTmp]
                by_cases h2 : c ≤ d ∧ d ≤ b - a
                · have hneTmpDst : (tmp == dst) = false := nat_beq_false hTmpNeDst
                  simp only [h2, and_self, ↓reduceIte, hneTmpDst, Bool.false_eq_true,
                    beq_self_eq_true, ResultObsEq]
                  have hrc := perceus_rc_conservation_slice_fusion st.heap bid brc
                    (baseOff + a) (b - a) (baseOff + a + c) (d - c) false bdata hbidLt
                    (by simpa using hbidObj)
                  refine ⟨hrc.1, ?_⟩
                  intro r hrLive
                  by_cases hrdst : r = dst
                  · subst hrdst
                    have hneRTmp : (r == tmp) = false := nat_beq_false hrLive
                    simp only [hneRTmp, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                    dsimp only [Heap.readBytes]
                    rcases hrc with ⟨hPre, _, hDstA, hDstB⟩
                    dsimp only [Heap.alloc] at hPre hDstA hDstB ⊢
                    rw [hDstA, hDstB]; dsimp only; rw [hPre bid hbidLt]
                  · have hneRDst : (r == dst) = false := nat_beq_false hrdst
                    have hneRTmp : (r == tmp) = false := nat_beq_false hrLive
                    simp only [hneRDst, hneRTmp, Bool.false_eq_true, ↓reduceIte]
                    cases hrr : st.regs r with
                    | vBool _ => rfl
                    | vNull => trivial
                    | vHandle hid =>
                        have hhid := hwf.regsWf r hid hrr
                        exact readBytes_eq_of_prefix_agree hwf.heapWf (isStr := false)
                          (by simpa using hbidObj) rfl hrc.1 hhid
                · simp only [h2, ↓reduceIte, ResultObsEq]
              · simp [runBlock, execInstr, hsrc, hres, h1, ResultObsEq]

/-- **Theorem 4b (`ir_slice_fusion_str_sound_and_rc_balanced`)**:
    End-to-end soundness, UTF-8 scalar-boundary preservation, AND Perceus RC-balance
    conservation for IR UTF-8 string-slice fusion:
    replacing `[sliceStr tmp src a b, sliceStr dst tmp c d, dropHandle tmp]`
    with `[fusedSliceStr dst src a b c d]` preserves exact trap/success semantics
    (`.outOfBounds` vs `.badUtf8Boundary`), exact observable UTF-8 bytes in all live
    registers, and exact Perceus refcounts on all pre-existing heap objects! -/
theorem ir_slice_fusion_str_sound_and_rc_balanced
    (st : State) (hwf : StateWF st)
    (dst tmp src : Reg) (a b c d : Nat)
    (hTmpNeSrc : tmp ≠ src) (hTmpNeDst : tmp ≠ dst) :
    ResultObsEq st.heap.nextId (fun r => r ≠ tmp)
      (runBlock st [.sliceStr tmp src a b, .sliceStr dst tmp c d, .dropHandle tmp])
      (runBlock st [.fusedSliceStr dst src a b c d]) := by
  have _ := hTmpNeSrc
  cases hsrc : st.regs src with
  | vNull => simp [runBlock, execInstr, hsrc, ResultObsEq]
  | vBool _ => simp [runBlock, execInstr, hsrc, ResultObsEq]
  | vHandle sid =>
      cases hres : st.heap.resolveImm sid with
      | none => simp [runBlock, execInstr, hsrc, hres, ResultObsEq]
      | some val =>
          rcases val with ⟨bid, baseOff, curLen, isStr, bdata⟩
          cases isStr with
          | false => simp [runBlock, execInstr, hsrc, hres, ResultObsEq]
          | true =>
              have ⟨hbidLt, hOffLen, brc, hbrcPos, hbidObj⟩ :=
                resolveImm_backing_spec hwf.heapWf hres
              simp only [↓reduceIte] at hbidObj
              by_cases h1 : a ≤ b ∧ b ≤ curLen
              · by_cases hcb1 : (isCharBoundary bdata (baseOff + a) &&
                                 isCharBoundary bdata (baseOff + b)) = true
                · have hResTmp :
                      ((st.heap.incRc bid).alloc (.sliceView 1 bid (baseOff + a) (b - a) true)).2.resolveImm
                        ((st.heap.incRc bid).alloc (.sliceView 1 bid (baseOff + a) (b - a) true)).1 =
                      some (bid, baseOff + a, b - a, true, bdata) := by
                    dsimp only [Heap.resolveImm, Heap.alloc, Heap.incRc, Heap.setObj,
                      HeapObj.withRc, HeapObj.rc]
                    have hne : (bid == st.heap.nextId) = false := nat_beq_false (Nat.ne_of_lt hbidLt)
                    simp [hbidObj, hne]
                    omega
                  simp only [runBlock, execInstr, hsrc, hres, h1, and_self, hcb1, ↓reduceIte,
                    State.setReg, beq_self_eq_true, hResTmp]
                  by_cases h2 : c ≤ d ∧ d ≤ b - a
                  · by_cases hcb2 : (isCharBoundary bdata (baseOff + a + c) &&
                                     isCharBoundary bdata (baseOff + a + d)) = true
                    · have hneTmpDst : (tmp == dst) = false := nat_beq_false hTmpNeDst
                      simp only [h2, and_self, hcb2, ↓reduceIte, hneTmpDst, Bool.false_eq_true,
                        beq_self_eq_true, ResultObsEq]
                      have hrc := perceus_rc_conservation_slice_fusion st.heap bid brc
                        (baseOff + a) (b - a) (baseOff + a + c) (d - c) true bdata hbidLt
                        (by simpa using hbidObj)
                      refine ⟨hrc.1, ?_⟩
                      intro r hrLive
                      by_cases hrdst : r = dst
                      · subst hrdst
                        have hneRTmp : (r == tmp) = false := nat_beq_false hrLive
                        simp only [hneRTmp, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                        dsimp only [Heap.readBytes]
                        rcases hrc with ⟨hPre, _, hDstA, hDstB⟩
                        dsimp only [Heap.alloc] at hPre hDstA hDstB ⊢
                        rw [hDstA, hDstB]; dsimp only; rw [hPre bid hbidLt]
                      · have hneRDst : (r == dst) = false := nat_beq_false hrdst
                        have hneRTmp : (r == tmp) = false := nat_beq_false hrLive
                        simp only [hneRDst, hneRTmp, Bool.false_eq_true, ↓reduceIte]
                        cases hrr : st.regs r with
                        | vBool _ => rfl
                        | vNull => trivial
                        | vHandle hid =>
                            have hhid := hwf.regsWf r hid hrr
                            exact readBytes_eq_of_prefix_agree hwf.heapWf (isStr := true)
                              (by simpa using hbidObj) rfl hrc.1 hhid
                    · simp [h2, hcb2, ResultObsEq]
                  · simp only [h2, ↓reduceIte, ResultObsEq]
                · simp [runBlock, execInstr, hsrc, hres, h1, hcb1, ResultObsEq]
              · simp [runBlock, execInstr, hsrc, hres, h1, ResultObsEq]

/-- **Theorem 4c (`ir_const_str_cmp_fold_sound_and_rc_balanced`)**:
    End-to-end soundness AND Perceus RC-balance conservation for IR constant-string
    comparison folding:
    replacing `[constStr r1 s1, constStr r2 s2, cmpStr op dst r1 r2, dropHandle r1, dropHandle r2]`
    with `[constBool dst (evalCmpOp op s1 s2)]` (when `isValidUtf8 s1 = true`,
    `isValidUtf8 s2 = true`, and `r1, r2` are distinct dead temporaries) produces the exact
    same boolean in `dst`, leaves EVERY pre-existing heap object `id < st.heap.nextId`
    completely untouched, and drops both temporary strings to `rc = 0`! -/
theorem ir_const_str_cmp_fold_sound_and_rc_balanced
    (st : State) (hwf : StateWF st)
    (op : CmpOp) (dst r1 r2 : Reg) (s1 s2 : ByteSeq)
    (hv1 : isValidUtf8 s1 = true) (hv2 : isValidUtf8 s2 = true)
    (h12 : r1 ≠ r2) (h1d : r1 ≠ dst) (h2d : r2 ≠ dst) :
    ResultObsEq st.heap.nextId (fun r => r ≠ r1 ∧ r ≠ r2)
      (runBlock st [.constStr r1 s1, .constStr r2 s2, .cmpStr op dst r1 r2,
                    .dropHandle r1, .dropHandle r2])
      (runBlock st [.constBool dst (evalCmpOp op s1 s2)]) := by
  have hne12 : (r1 == r2) = false := nat_beq_false h12
  have hne21 : (r2 == r1) = false := nat_beq_false (fun h => h12 h.symm)
  have hne1d : (r1 == dst) = false := nat_beq_false h1d
  have hne2d : (r2 == dst) = false := nat_beq_false h2d
  have hneN : (st.heap.nextId == st.heap.nextId + 1) = false := nat_beq_false (by omega)
  have hneN' : (st.heap.nextId + 1 == st.heap.nextId) = false := nat_beq_false (by omega)
  simp only [runBlock, execInstr, hv1, hv2, State.setReg, Heap.alloc, Heap.readBytes,
    Heap.decRc, Heap.setObj, HeapObj.withRc, HeapObj.rc, hne12, hne21, hne1d, hne2d,
    hneN, hneN', beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.lt_add_one,
    Nat.sub_self, ResultObsEq, StateObsEq]
  have hPreEq : ∀ id < st.heap.nextId,
      (if id == st.heap.nextId + 1 then some (HeapObj.immStr 0 s2)
       else if id == st.heap.nextId then some (HeapObj.immStr 0 s1)
       else if id == st.heap.nextId + 1 then some (HeapObj.immStr 1 s2)
       else if id == st.heap.nextId then some (HeapObj.immStr 1 s1)
       else st.heap.objs id) = st.heap.objs id := by
    intro id hid
    have hi1 : (id == st.heap.nextId) = false := nat_beq_false (Nat.ne_of_lt hid)
    have hi2 : (id == st.heap.nextId + 1) = false := nat_beq_false (Nat.ne_of_lt (Nat.lt_succ_of_lt hid))
    simp [hi1, hi2]
  refine ⟨hPreEq, ?_⟩
  intro r ⟨hr1, hr2⟩
  by_cases hrdst : r = dst
  · subst hrdst
    simp [hr1, hr2]
  · have hr1b : (r == r1) = false := nat_beq_false hr1
    have hr2b : (r == r2) = false := nat_beq_false hr2
    have hrdb : (r == dst) = false := nat_beq_false hrdst
    simp only [hr1b, hr2b, hrdb, Bool.false_eq_true, ↓reduceIte]
    cases hrr : st.regs r with
    | vBool _ => rfl
    | vNull => trivial
    | vHandle hid =>
        have hhid := hwf.regsWf r hid hrr
        dsimp only
        rw [hPreEq hid hhid]
        cases hho : st.heap.objs hid with
        | none => rfl
        | some o =>
            cases o with
            | immBytes _ _ => rfl
            | immStr _ _ => rfl
            | mutBuf _ _ => rfl
            | sliceView rc' bid' off' len' isStr' =>
                have ⟨hbid'Lt, _⟩ := hwf.heapWf.viewValid hid rc' bid' off' len' isStr' hho
                dsimp only
                rw [hPreEq bid' (Nat.lt_trans hbid'Lt hhid)]

/-! ### CFG Operational Semantics & End-to-End CFG Optimization Pass -/

/-- CFG basic block terminator. -/
inductive Term where
  | halt (retReg : Reg)
  | jmp (target : BlockId)
  | brBool (condReg : Reg) (tTarget fTarget : BlockId)
  deriving DecidableEq, Repr

/-- Basic block in a structured CFG. -/
structure CfgBlock where
  instrs : List Instr
  term   : Term
  deriving DecidableEq, Repr

/-- Observable CFG execution outcome (abstracting over internal heap object IDs). -/
inductive ObsVal where
  | oBool (b : Bool)
  | oNull
  | oBytes (bs : ByteSeq) (isStr : Bool)
  deriving DecidableEq, Repr

/-- Extract the observable value of a register from a `State`. -/
def observeReg (st : State) (r : Reg) : SliceResult ObsVal :=
  match st.regs r with
  | .vBool b => .ok (.oBool b)
  | .vNull => .ok .oNull
  | .vHandle id =>
      match st.heap.readBytes id with
      | .ok (bs, isStr) => .ok (.oBytes bs isStr)
      | .trap e => .trap e

/-- Bounded-fuel CFG evaluator (matches inductive `ExecCfg` below). -/
def evalCfg (cfg : BlockId → CfgBlock) : Nat → BlockId → State → SliceResult ObsVal
  | 0, _, _ => .trap .overflow
  | fuel + 1, bid, st =>
      let blk := cfg bid
      match runBlock st blk.instrs with
      | .trap e => .trap e
      | .ok st1 =>
          match blk.term with
          | .halt r => observeReg st1 r
          | .jmp next => evalCfg cfg fuel next st1
          | .brBool c tT fT =>
              match st1.regs c with
              | .vBool true => evalCfg cfg fuel tT st1
              | .vBool false => evalCfg cfg fuel fT st1
              | .vNull => .trap .nullHandle
              | .vHandle _ => .trap .typeMismatch

/-- Peephole optimizer pass over an IR instruction block:
    fuses dead-intermediate `sliceBytes`/`sliceStr` pairs and folds constant UTF-8
    string comparisons. -/
def optBlock : List Instr → List Instr
  | .sliceBytes tmp src a b :: .sliceBytes dst tmp' c d :: .dropHandle tmp'' :: rest =>
      if tmp == tmp' && tmp == tmp'' && tmp != src && tmp != dst then
        .fusedSliceBytes dst src a b c d :: optBlock rest
      else
        .sliceBytes tmp src a b ::
          optBlock (.sliceBytes dst tmp' c d :: .dropHandle tmp'' :: rest)
  | .sliceStr tmp src a b :: .sliceStr dst tmp' c d :: .dropHandle tmp'' :: rest =>
      if tmp == tmp' && tmp == tmp'' && tmp != src && tmp != dst then
        .fusedSliceStr dst src a b c d :: optBlock rest
      else
        .sliceStr tmp src a b ::
          optBlock (.sliceStr dst tmp' c d :: .dropHandle tmp'' :: rest)
  | .constStr r1 s1 :: .constStr r2 s2 :: .cmpStr op dst r1' r2' ::
    .dropHandle r1'' :: .dropHandle r2'' :: rest =>
      if r1 == r1' && r1 == r1'' && r2 == r2' && r2 == r2'' &&
         r1 != r2 && r1 != dst && r2 != dst && isValidUtf8 s1 && isValidUtf8 s2 then
        .constBool dst (evalCmpOp op s1 s2) :: optBlock rest
      else
        .constStr r1 s1 ::
          optBlock (.constStr r2 s2 :: .cmpStr op dst r1' r2' ::
            .dropHandle r1'' :: .dropHandle r2'' :: rest)
  | ins :: rest => ins :: optBlock rest
  | [] => []

/-- Lift `optBlock` to an entire CFG. -/
def optCfg (cfg : BlockId → CfgBlock) : BlockId → CfgBlock :=
  fun bid => let blk := cfg bid; { blk with instrs := optBlock blk.instrs }

/-- **Theorem 4d (`single_block_halt_fusion_cfg_sound`)**:
    For any single-block halting CFG executing a `sliceStr` fusion sequence into `retReg`
    (with `tmp ≠ src`, `tmp ≠ retReg`), `evalCfg (optCfg cfg)` returns the EXACT same
    observable `SliceResult ObsVal` as `evalCfg cfg`! -/
theorem single_block_halt_fusion_cfg_sound
    (st : State) (hwf : StateWF st)
    (retReg tmp src : Reg) (a b c d : Nat)
    (hTmpNeSrc : tmp ≠ src) (hTmpNeRet : tmp ≠ retReg) :
    let blk : CfgBlock :=
      { instrs := [.sliceStr tmp src a b, .sliceStr retReg tmp c d, .dropHandle tmp]
        term := .halt retReg }
    let cfg : BlockId → CfgBlock := fun _ => blk
    evalCfg (optCfg cfg) 1 0 st = evalCfg cfg 1 0 st := by
  dsimp only [evalCfg, optCfg, optBlock]
  have h1 : (tmp != src) = true := by simp only [bne_iff_ne]; exact hTmpNeSrc
  have h2 : (tmp != retReg) = true := by simp only [bne_iff_ne]; exact hTmpNeRet
  simp only [beq_self_eq_true, h1, h2, Bool.and_self, ↓reduceIte]
  have hObs := ir_slice_fusion_str_sound_and_rc_balanced st hwf retReg tmp src a b c d
    hTmpNeSrc hTmpNeRet
  cases hUnopt : runBlock st [.sliceStr tmp src a b, .sliceStr retReg tmp c d, .dropHandle tmp] with
  | trap e1 =>
      rw [hUnopt] at hObs
      cases hOpt : runBlock st [.fusedSliceStr retReg src a b c d] with
      | trap e2 =>
          rw [hOpt] at hObs
          simp only [ResultObsEq] at hObs
          rw [hObs]
      | ok s2 =>
          rw [hOpt] at hObs; cases hObs
  | ok s1 =>
      rw [hUnopt] at hObs
      cases hOpt : runBlock st [.fusedSliceStr retReg src a b c d] with
      | trap e2 =>
          rw [hOpt] at hObs; cases hObs
      | ok s2 =>
          rw [hOpt] at hObs
          simp only [ResultObsEq, StateObsEq] at hObs
          have hReg := hObs.2 retReg (fun heq => hTmpNeRet heq.symm)
          dsimp only
          unfold observeReg
          cases hr1 : s1.regs retReg <;> cases hr2 : s2.regs retReg <;>
            simp only [hr1, hr2] at hReg ⊢
          · rw [hReg]
          · rw [hReg]

/-! ============================================================================
    Part 5: Concrete Negative-Control Counterexample Theorems
            (Proving Every Single Guard Is Strictly Necessary)
    ============================================================================ -/

/-- Unsound naive fusion that omits the inner `d ≤ b - a` bound check. -/
def unsoundFuseNoInnerBound (s : ByteSeq) (a _b c d : Nat) : SliceResult ByteSeq :=
  if a + c ≤ a + d ∧ a + d ≤ s.length then
    .ok (rawSlice s (a + c) (a + d))
  else
    .trap .outOfBounds

/-- **Negative Control 5a (`neg_ctrl_fusion_missing_inner_bound_unsound`)**:
    On `s = [10, 20, 30, 40, 50]`, `s[1..3][0..3]` MUST trap (`.outOfBounds`) because
    `s[1..3]` has length `2 < 3`, whereas naive fusion `s[1+0..1+3] = s[1..4]` silently
    succeeds and reads out-of-slice byte `40`! -/
theorem neg_ctrl_fusion_missing_inner_bound_unsound :
    let s : ByteSeq := [10, 20, 30, 40, 50]
    (checkedByteSlice s 1 3).bind (fun s1 => checkedByteSlice s1 0 3) = .trap .outOfBounds ∧
    unsoundFuseNoInnerBound s 1 3 0 3 = .ok [20, 30, 40] ∧
    (checkedByteSlice s 1 3).bind (fun s1 => checkedByteSlice s1 0 3) ≠
      unsoundFuseNoInnerBound s 1 3 0 3 := by
  decide

/-- **Negative Control 5b (`neg_ctrl_fusion_missing_outer_bound_unsound`)**:
    On `s = [10, 20, 30]`, `s[1..99][0..0]` MUST trap (`.outOfBounds`) on the outer slice
    even though the inner slice `[0..0]` is empty, whereas naive fusion `s[1+0..1+0]`
    silently returns `.ok []`! -/
theorem neg_ctrl_fusion_missing_outer_bound_unsound :
    let s : ByteSeq := [10, 20, 30]
    (checkedByteSlice s 1 99).bind (fun s1 => checkedByteSlice s1 0 0) = .trap .outOfBounds ∧
    unsoundFuseNoInnerBound s 1 99 0 0 = .ok [] ∧
    (checkedByteSlice s 1 99).bind (fun s1 => checkedByteSlice s1 0 0) ≠
      unsoundFuseNoInnerBound s 1 99 0 0 := by
  decide

/-- Unsound 64-bit fusion that wraps `a + c`, `a + d` without checking outer/inner bounds. -/
def unsoundU64WrapFuse (s : ByteSeq) (a _b c d : BitVec 64) : SliceResult ByteSeq :=
  let lo := (a + c).toNat
  let hi := (a + d).toNat
  if lo ≤ hi ∧ hi ≤ s.length then .ok (rawSlice s lo hi) else .trap .outOfBounds

/-- **Negative Control 5c (`neg_ctrl_u64_wrap_fusion_unsound`)**:
    With 64-bit wraparound `a = 2^64 - 2`, `b = 2^64 - 1`, `c = 2`, `d = 3`,
    `(a + c) = 0#64` and `(a + d) = 1#64` wrap around modulo `2^64` into `[0..1]`,
    silently returning `.ok [42]` instead of trapping `.outOfBounds`! -/
theorem neg_ctrl_u64_wrap_fusion_unsound :
    let s : ByteSeq := [42, 43]
    let a : BitVec 64 := BitVec.ofNat 64 (2 ^ 64 - 2)
    let b : BitVec 64 := BitVec.ofNat 64 (2 ^ 64 - 1)
    let c : BitVec 64 := 2#64
    let d : BitVec 64 := 3#64
    (u64CheckedSlice s a b).bind (fun s1 => u64CheckedSlice s1 c d) = .trap .outOfBounds ∧
    unsoundU64WrapFuse s a b c d = .ok [42] ∧
    (u64CheckedSlice s a b).bind (fun s1 => u64CheckedSlice s1 c d) ≠
      unsoundU64WrapFuse s a b c d := by
  decide

/-- **Negative Control 5d (`neg_ctrl_utf8_mid_scalar_slice_breaks_validity`)**:
    `"é"` (`[0xC3, 0xA9]`) is valid UTF-8, yet slicing at `[0..1]` or `[1..2]` splits
    inside the 2-byte scalar and produces invalid UTF-8 — proving the fail-closed
    `isCharBoundary` guard is strictly necessary! -/
theorem neg_ctrl_utf8_mid_scalar_slice_breaks_validity :
    let eAcute : ByteSeq := [0xC3, 0xA9]
    isValidUtf8 eAcute = true ∧
    isValidUtf8 (rawSlice eAcute 0 1) = false ∧
    isValidUtf8 (rawSlice eAcute 1 2) = false ∧
    checkedUtf8Slice eAcute 0 1 = .trap .badUtf8Boundary ∧
    checkedUtf8Slice eAcute 1 2 = .trap .badUtf8Boundary := by
  decide

/-- **Negative Control 5e (`neg_ctrl_utf8_overlong_and_surrogate_rejected`)**:
    RFC 3629 invalid sequences — overlong 2-byte (`[0xC0, 0xAF]`), overlong 3-byte
    (`[0xE0, 0x80, 0xAF]`), UTF-16 surrogate `U+D800` (`[0xED, 0xA0, 0x80]`), and
    above-`U+10FFFF` (`[0xF4, 0x90, 0x80, 0x80]`) — are ALL rejected by `isValidUtf8`. -/
theorem neg_ctrl_utf8_overlong_and_surrogate_rejected :
    isValidUtf8 [0xC0, 0xAF] = false ∧
    isValidUtf8 [0xE0, 0x80, 0xAF] = false ∧
    isValidUtf8 [0xED, 0xA0, 0x80] = false ∧
    isValidUtf8 [0xF4, 0x90, 0x80, 0x80] = false := by
  decide

/-- **Negative Control 5f (`neg_ctrl_const_cmp_fold_elides_oob_trap_unsound`)**:
    Unsoundly folding `s[0..5] == "hi"` to `.ok false` based on length mismatch (`5 ≠ 2`)
    when `s = "abc"` has length `3 < 5` elides the mandatory `.outOfBounds` trap! -/
theorem neg_ctrl_const_cmp_fold_elides_oob_trap_unsound :
    let s : ByteSeq := [0x61, 0x62, 0x63]
    let t : ByteSeq := [0x68, 0x69]
    (checkedUtf8Slice s 0 5).bind (fun sl => .ok (evalCmpOp .eq sl t)) = .trap .outOfBounds ∧
    (checkedUtf8Slice s 0 5).bind (fun sl => .ok (evalCmpOp .eq sl t)) ≠ .ok false := by
  decide

/-- **Negative Control 5g (`neg_ctrl_fusion_elides_live_intermediate_breaks_val`)**:
    When the intermediate slice `tmp` IS live (not dropped / still read later),
    fusing `[sliceBytes tmp src 1 4, sliceBytes dst tmp 0 2]` into `[fusedSliceBytes dst src 1 4 0 2]`
    leaves `tmp` as `.vNull` instead of holding `[20, 30, 40]` — proving deadness of `tmp`
    is strictly required! -/
theorem neg_ctrl_fusion_elides_live_intermediate_breaks_val :
    let h0 : Heap := { objs := fun id => if id == 0 then some (.immBytes 1 [10, 20, 30, 40, 50]) else none,
                       nextId := 1 }
    let st0 : State := { heap := h0, regs := fun r => if r == 0 then .vHandle 0 else .vNull }
    (match runBlock st0 [.sliceBytes 1 0 1 4, .sliceBytes 2 1 0 2] with
     | .ok st1 => observeReg st1 1
     | .trap e => .trap e) = .ok (.oBytes [20, 30, 40] false) ∧
    (match runBlock st0 [.fusedSliceBytes 2 0 1 4 0 2] with
     | .ok st2 => observeReg st2 1
     | .trap e => .trap e) = .ok .oNull := by
  decide

/-- **Negative Control 5h (`neg_ctrl_mut_buf_slice_fusion_unsound`)**:
    On a mutable buffer `mutBuf`, mutating byte 1 from `20` to `99` between an outer copy-slice
    and an inner slice yields `[20, 30]` under eager slicing vs `[99, 30]` under delayed fusion —
    proving immutability of `S1Str`/`S1Bytes` is strictly required for slice fusion! -/
theorem neg_ctrl_mut_buf_slice_fusion_unsound :
    let buf0 : ByteSeq := [10, 20, 30, 40]
    let eagerOuter := rawSlice buf0 1 3
    let buf1 := buf0.set 1 99
    let eagerRes := rawSlice eagerOuter 0 2
    let delayedFusedRes := rawSlice buf1 1 3
    eagerRes = [20, 30] ∧ delayedFusedRes = [99, 30] ∧ eagerRes ≠ delayedFusedRes := by
  decide

/-! ============================================================================
    Part 6: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.StrBytesSliceOptSound.checkedByteSlice_fusion_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrBytesSliceOptSound.checkedByteSlice_fusion_exact

/--
info: 'ZedVerify.StrBytesSliceOptSound.checkedByteSlice_fusion_triple' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrBytesSliceOptSound.checkedByteSlice_fusion_triple

/--
info: 'ZedVerify.StrBytesSliceOptSound.u64_add_no_wrap_of_slice_bounds' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrBytesSliceOptSound.u64_add_no_wrap_of_slice_bounds

/--
info: 'ZedVerify.StrBytesSliceOptSound.u64_slice_fusion_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrBytesSliceOptSound.u64_slice_fusion_exact

/--
info: 'ZedVerify.StrBytesSliceOptSound.isValidUtf8_iff_Utf8Valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrBytesSliceOptSound.isValidUtf8_iff_Utf8Valid

/--
info: 'ZedVerify.StrBytesSliceOptSound.utf8Valid_split_iff_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrBytesSliceOptSound.utf8Valid_split_iff_boundary

/--
info: 'ZedVerify.StrBytesSliceOptSound.utf8Valid_rawSlice_of_boundaries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrBytesSliceOptSound.utf8Valid_rawSlice_of_boundaries

/--
info: 'ZedVerify.StrBytesSliceOptSound.checkedUtf8Slice_preserves_utf8Valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrBytesSliceOptSound.checkedUtf8Slice_preserves_utf8Valid

/--
info: 'ZedVerify.StrBytesSliceOptSound.checkedUtf8Slice_fusion_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrBytesSliceOptSound.checkedUtf8Slice_fusion_exact

/--
info: 'ZedVerify.StrBytesSliceOptSound.utf8_byte_order_eq_scalar_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrBytesSliceOptSound.utf8_byte_order_eq_scalar_order

/--
info: 'ZedVerify.StrBytesSliceOptSound.const_slice_cmp_fold_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrBytesSliceOptSound.const_slice_cmp_fold_sound

/--
info: 'ZedVerify.StrBytesSliceOptSound.ir_slice_fusion_bytes_sound_and_rc_balanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrBytesSliceOptSound.ir_slice_fusion_bytes_sound_and_rc_balanced

/--
info: 'ZedVerify.StrBytesSliceOptSound.ir_slice_fusion_str_sound_and_rc_balanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrBytesSliceOptSound.ir_slice_fusion_str_sound_and_rc_balanced

/--
info: 'ZedVerify.StrBytesSliceOptSound.ir_const_str_cmp_fold_sound_and_rc_balanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrBytesSliceOptSound.ir_const_str_cmp_fold_sound_and_rc_balanced

/--
info: 'ZedVerify.StrBytesSliceOptSound.single_block_halt_fusion_cfg_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrBytesSliceOptSound.single_block_halt_fusion_cfg_sound

/--
info: 'ZedVerify.StrBytesSliceOptSound.neg_ctrl_fusion_missing_inner_bound_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.StrBytesSliceOptSound.neg_ctrl_fusion_missing_inner_bound_unsound

/--
info: 'ZedVerify.StrBytesSliceOptSound.neg_ctrl_fusion_missing_outer_bound_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.StrBytesSliceOptSound.neg_ctrl_fusion_missing_outer_bound_unsound

/--
info: 'ZedVerify.StrBytesSliceOptSound.neg_ctrl_u64_wrap_fusion_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.StrBytesSliceOptSound.neg_ctrl_u64_wrap_fusion_unsound

/--
info: 'ZedVerify.StrBytesSliceOptSound.neg_ctrl_utf8_mid_scalar_slice_breaks_validity' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StrBytesSliceOptSound.neg_ctrl_utf8_mid_scalar_slice_breaks_validity

/--
info: 'ZedVerify.StrBytesSliceOptSound.neg_ctrl_utf8_overlong_and_surrogate_rejected' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.StrBytesSliceOptSound.neg_ctrl_utf8_overlong_and_surrogate_rejected

/--
info: 'ZedVerify.StrBytesSliceOptSound.neg_ctrl_const_cmp_fold_elides_oob_trap_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrBytesSliceOptSound.neg_ctrl_const_cmp_fold_elides_oob_trap_unsound

/--
info: 'ZedVerify.StrBytesSliceOptSound.neg_ctrl_fusion_elides_live_intermediate_breaks_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrBytesSliceOptSound.neg_ctrl_fusion_elides_live_intermediate_breaks_val

/--
info: 'ZedVerify.StrBytesSliceOptSound.neg_ctrl_mut_buf_slice_fusion_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.StrBytesSliceOptSound.neg_ctrl_mut_buf_slice_fusion_unsound

end ZedVerify.StrBytesSliceOptSound
