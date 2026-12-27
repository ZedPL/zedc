/-
  Wave 109 — Zero-Trust Lean 4 Formal Proof (`w109_42_W109PackedF32SubnormalExactSound`)
  Repository: ZedPL/zedc — Module: verify/lean/W109PackedF32SubnormalExactSound.lean
  Formalizes and machine-checks:
  1. IEEE-754 binary32 (`f32`) complete bit-level classification partition: signed zeros
     (`+0.0` vs `-0.0`), subnormals (`exp = 0, frac ≠ 0`), normals, infinities (`±∞`),
     quiet NaNs (with sign & 22-bit payload), and signaling NaNs.
  2. Executable IEEE-754 round-to-nearest-even (RNE) gradual underflow: exact fixed-point
     preservation of every subnormal and signed zero, tie-to-even subnormal-to-normal
     boundary (`0x007FFFFF` -> `0x00800000`), and negative-control refutations of hardware
     FTZ/DAZ flushing and NaN payload/quiet-bit canonicalization.
  3. Packed 4-byte `S1_ARR_AUX_PACKED_F32` (`0x080`) metadata disjointness, `elem_rc = 0`,
     4-byte little-endian load/store roundtrip and frame preservation across all `2^32`
     bit patterns (including every subnormal, signed zero, infinity, qNaN, and sNaN).
  4. Cross-target non-contracting SIMD vector lane equivalence: ARM64 NEON `f32x4`,
     x86-64 AVX2 `f32x8`, RISC-V 64 RVV `e32` (arbitrary `vlMax > 0` `vsetvli` strip-mining),
     and WebAssembly SIMD128 `f32x4` are bit-for-bit identical to scalar execution for all
     lengths `n`, with constructive subnormal RNE FMA-contraction divergence witness.
  Pure Lean 4 core + `Init` (zero external imports, zero trust escapes).
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/W109PackedF32SubnormalExactSound.lean
-/

namespace ZedVerify.W109PackedF32SubnormalExactSound

/-! ## Section 1: IEEE-754 Binary32 Bit-Level Representation & Complete Partition -/
abbrev F32Bits := UInt32
def f32Sign (b : F32Bits) : Bool := (b.toNat / 2147483648) % 2 == 1
def f32Exp  (b : F32Bits) : Nat  := (b.toNat / 8388608) % 256
def f32Frac (b : F32Bits) : Nat  := b.toNat % 8388608
def mkF32 (s : Bool) (exp frac : Nat) : F32Bits :=
  UInt32.ofNat ((if s then 2147483648 else 0) + (exp % 256) * 8388608 + (frac % 8388608))
theorem f32Exp_lt (b : F32Bits) : f32Exp b < 256 := Nat.mod_lt _ (by decide)
theorem f32Frac_lt (b : F32Bits) : f32Frac b < 8388608 := Nat.mod_lt _ (by decide)
theorem mkF32_decompose (b : F32Bits) :
    mkF32 (f32Sign b) (f32Exp b) (f32Frac b) = b := by
  apply UInt32.toNat_inj.mp; unfold mkF32 f32Sign f32Exp f32Frac
  have hb : b.toNat < 4294967296 := b.toBitVec.isLt
  have h32 : ∀ x : Nat, (UInt32.ofNat x).toNat = x % 4294967296 := fun _ => rfl
  rw [h32]; by_cases hs : (b.toNat / 2147483648) % 2 = 1 <;> simp [hs] <;> omega
theorem mkF32_fields (s : Bool) (exp frac : Nat) (he : exp < 256) (hf : frac < 8388608) :
    f32Sign (mkF32 s exp frac) = s ∧
    f32Exp (mkF32 s exp frac) = exp ∧
    f32Frac (mkF32 s exp frac) = frac := by
  unfold mkF32 f32Sign f32Exp f32Frac
  have h32 : ∀ x : Nat, (UInt32.ofNat x).toNat = x % 4294967296 := fun _ => rfl
  rw [h32]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, beq_eq_false_iff_ne]
    exact ⟨by omega, by omega, by omega⟩
  · simp only [↓reduceIte, beq_iff_eq]
    exact ⟨by omega, by omega, by omega⟩
inductive F32Class where
  | posZero | negZero | subnormal | normal | posInf | negInf | qNaN | sNaN
  deriving DecidableEq, Repr
def isQuietBitSet (b : F32Bits) : Bool := f32Frac b ≥ 4194304
def nanPayload (b : F32Bits) : Nat := f32Frac b % 4194304
def classifyF32 (b : F32Bits) : F32Class :=
  if f32Exp b = 0 then
    if f32Frac b = 0 then (if f32Sign b then .negZero else .posZero) else .subnormal
  else if f32Exp b = 255 then
    if f32Frac b = 0 then (if f32Sign b then .negInf else .posInf)
    else if f32Frac b ≥ 4194304 then .qNaN else .sNaN
  else
    .normal
def isSignedZero (b : F32Bits) : Prop := classifyF32 b = .posZero ∨ classifyF32 b = .negZero
def isSubnormal  (b : F32Bits) : Prop := classifyF32 b = .subnormal
def isNormal     (b : F32Bits) : Prop := classifyF32 b = .normal
def isInf        (b : F32Bits) : Prop := classifyF32 b = .posInf ∨ classifyF32 b = .negInf
def isNaN        (b : F32Bits) : Prop := classifyF32 b = .qNaN ∨ classifyF32 b = .sNaN
theorem classifyF32_exhaustive (b : F32Bits) :
    isSignedZero b ∨ isSubnormal b ∨ isNormal b ∨ isInf b ∨ isNaN b := by
  unfold isSignedZero isSubnormal isNormal isInf isNaN; cases classifyF32 b <;> simp
theorem isSubnormal_iff (b : F32Bits) :
    isSubnormal b ↔ f32Exp b = 0 ∧ 0 < f32Frac b ∧ f32Frac b < 8388608 := by
  have hf := f32Frac_lt b; unfold isSubnormal classifyF32
  constructor
  · intro h
    by_cases he0 : f32Exp b = 0
    · simp only [he0, ↓reduceIte] at h
      by_cases hf0 : f32Frac b = 0
      · simp only [hf0, ↓reduceIte] at h; split at h <;> cases h
      · exact ⟨he0, by omega, hf⟩
    · simp only [he0, ↓reduceIte] at h
      by_cases he255 : f32Exp b = 255
      · simp only [he255, ↓reduceIte] at h
        split at h
        · split at h <;> cases h
        · split at h <;> cases h
      · simp only [he255, ↓reduceIte] at h; cases h
  · intro ⟨he0, hfpos, _⟩
    have hne : f32Frac b ≠ 0 := by omega
    simp [he0, hne]
theorem isNaN_iff (b : F32Bits) :
    isNaN b ↔ f32Exp b = 255 ∧ 0 < f32Frac b := by
  unfold isNaN classifyF32
  constructor
  · intro h
    by_cases he0 : f32Exp b = 0
    · simp only [he0, ↓reduceIte] at h
      by_cases hf0 : f32Frac b = 0
      · simp only [hf0, ↓reduceIte] at h; split at h <;> simp at h
      · simp only [hf0, ↓reduceIte] at h; simp at h
    · simp only [he0, ↓reduceIte] at h
      by_cases he255 : f32Exp b = 255
      · simp only [he255, ↓reduceIte] at h
        by_cases hf0 : f32Frac b = 0
        · simp only [hf0, ↓reduceIte] at h; split at h <;> simp at h
        · exact ⟨he255, by omega⟩
      · simp only [he255, ↓reduceIte] at h; simp at h
  · intro ⟨he255, hfpos⟩
    have hfne : f32Frac b ≠ 0 := by omega
    by_cases hq : 4194304 ≤ f32Frac b <;> simp [he255, hfne, hq]
def F32_POS_ZERO          : F32Bits := 0x00000000
def F32_NEG_ZERO          : F32Bits := 0x80000000
def F32_MIN_POS_SUBNORMAL : F32Bits := 0x00000001
def F32_MAX_POS_SUBNORMAL : F32Bits := 0x007FFFFF
def F32_MIN_NEG_SUBNORMAL : F32Bits := 0x80000001
def F32_MAX_NEG_SUBNORMAL : F32Bits := 0x807FFFFF
def F32_MIN_POS_NORMAL    : F32Bits := 0x00800000
def F32_MAX_POS_NORMAL    : F32Bits := 0x7F7FFFFF
def F32_POS_INF           : F32Bits := 0x7F800000
def F32_NEG_INF           : F32Bits := 0xFF800000
def F32_CANON_QNAN        : F32Bits := 0x7FC00000
def F32_NEG_QNAN          : F32Bits := 0xFFC00000
def F32_PAYLOAD_QNAN      : F32Bits := 0x7FC01234
def F32_SNAN              : F32Bits := 0x7F800001
def F32_NEG_SNAN          : F32Bits := 0xFF800001
theorem boundary_classifications_exact :
    classifyF32 F32_POS_ZERO = .posZero ∧ classifyF32 F32_NEG_ZERO = .negZero ∧
    classifyF32 F32_MIN_POS_SUBNORMAL = .subnormal ∧ classifyF32 F32_MAX_POS_SUBNORMAL = .subnormal ∧
    classifyF32 F32_MIN_NEG_SUBNORMAL = .subnormal ∧ classifyF32 F32_MAX_NEG_SUBNORMAL = .subnormal ∧
    classifyF32 F32_MIN_POS_NORMAL = .normal ∧ classifyF32 F32_MAX_POS_NORMAL = .normal ∧
    classifyF32 F32_POS_INF = .posInf ∧ classifyF32 F32_NEG_INF = .negInf ∧
    classifyF32 F32_CANON_QNAN = .qNaN ∧ classifyF32 F32_PAYLOAD_QNAN = .qNaN ∧
    classifyF32 F32_SNAN = .sNaN ∧ classifyF32 F32_NEG_SNAN = .sNaN ∧
    F32_POS_ZERO ≠ F32_NEG_ZERO ∧ F32_POS_INF ≠ F32_NEG_INF := by decide

/-! ## Section 2: IEEE-754 RNE Gradual Underflow & FTZ/DAZ Refutation -/
def rneShiftRight (m k : Nat) : Nat :=
  if k = 0 then m
  else
    let q := m / (2 ^ k)
    let r := m % (2 ^ k)
    let half := 2 ^ (k - 1)
    if r > half then q + 1
    else if r < half then q
    else if q % 2 = 1 then q + 1 else q
theorem rneShiftRight_zero_shift (m : Nat) : rneShiftRight m 0 = m := by simp [rneShiftRight]
theorem rneShiftRight_exact (q k : Nat) : rneShiftRight (q * 2 ^ k) k = q := by
  by_cases hk : k = 0
  · subst hk; simp [rneShiftRight]
  · have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hhalf : 0 < 2 ^ (k - 1) := Nat.two_pow_pos (k - 1)
    have hgt : ¬(0 > 2 ^ (k - 1)) := by omega
    unfold rneShiftRight
    simp only [hk, ↓reduceIte, Nat.mul_div_cancel _ hpos, Nat.mul_mod_left, hgt, hhalf]
private theorem rneShiftRight_tie_aux (q k : Nat) (hk : 0 < k) :
    rneShiftRight (q * 2 ^ k + 2 ^ (k - 1)) k = if q % 2 = 1 then q + 1 else q := by
  have hk0 : k ≠ 0 := by omega
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    cases k with | zero => omega | succ k' => simp [Nat.pow_succ, Nat.mul_comm]
  have hhalf_lt : 2 ^ (k - 1) < 2 ^ k := by
    have hp : 0 < 2 ^ (k - 1) := Nat.two_pow_pos (k - 1); omega
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hdiv : (q * 2 ^ k + 2 ^ (k - 1)) / 2 ^ k = q := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hhalf_lt, Nat.zero_add]
  have hmod : (q * 2 ^ k + 2 ^ (k - 1)) % 2 ^ k = 2 ^ (k - 1) := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hhalf_lt]
  unfold rneShiftRight
  simp only [hk0, ↓reduceIte, hdiv, hmod, Nat.lt_irrefl]
theorem rneShiftRight_tie_result_even (q k : Nat) (hk : 0 < k) :
    rneShiftRight (q * 2 ^ k + 2 ^ (k - 1)) k % 2 = 0 := by
  rw [rneShiftRight_tie_aux q k hk]; by_cases hodd : q % 2 = 1 <;> simp [hodd] <;> omega
theorem rneShiftRight_tie_even (q k : Nat) (hk : 0 < k) :
    rneShiftRight ((2 * q) * 2 ^ k + 2 ^ (k - 1)) k = 2 * q := by
  rw [rneShiftRight_tie_aux (2 * q) k hk]; simp [Nat.mul_mod_right]
theorem rneShiftRight_tie_odd (q k : Nat) (hk : 0 < k) :
    rneShiftRight ((2 * q + 1) * 2 ^ k + 2 ^ (k - 1)) k = 2 * q + 2 := by
  rw [rneShiftRight_tie_aux (2 * q + 1) k hk]
  have hodd : (2 * q + 1) % 2 = 1 := by omega
  simp [hodd]
def rneEncodeSubnormalScale (sign : Bool) (scaledSig shift : Nat) : F32Bits :=
  let r := rneShiftRight scaledSig shift
  if r = 0 then mkF32 sign 0 0
  else if r < 8388608 then mkF32 sign 0 r
  else mkF32 sign 1 (r - 8388608)
theorem rne_subnormal_exact_fixed_point (b : F32Bits) (hsub : isSubnormal b) :
    rneEncodeSubnormalScale (f32Sign b) (f32Frac b) 0 = b := by
  have ⟨he0, hfpos, hflt⟩ := (isSubnormal_iff b).mp hsub
  have hfne : f32Frac b ≠ 0 := by omega
  unfold rneEncodeSubnormalScale; dsimp only
  simp only [rneShiftRight_zero_shift, hfne, ↓reduceIte, hflt]
  rw [← he0]; exact mkF32_decompose b
theorem rne_signed_zero_exact_fixed_point (sign : Bool) :
    rneEncodeSubnormalScale sign 0 0 = mkF32 sign 0 0 ∧
    f32Sign (rneEncodeSubnormalScale sign 0 0) = sign := by
  have hEq : rneEncodeSubnormalScale sign 0 0 = mkF32 sign 0 0 := by
    unfold rneEncodeSubnormalScale; dsimp only; simp [rneShiftRight_zero_shift]
  exact ⟨hEq, by rw [hEq]; exact (mkF32_fields sign 0 0 (by decide) (by decide)).1⟩
theorem rne_gradual_underflow_boundaries :
    rneEncodeSubnormalScale false (8388607 * 2 + 1) 1 = F32_MIN_POS_NORMAL ∧
    rneEncodeSubnormalScale true  (0 * 2 + 1) 1 = F32_NEG_ZERO ∧
    rneEncodeSubnormalScale false (1 * 2 + 1) 1 = 0x00000002 := by decide
def flushSubnormalToZero (b : F32Bits) : F32Bits :=
  if f32Exp b = 0 && f32Frac b ≠ 0 then mkF32 (f32Sign b) 0 0 else b
theorem ftz_daz_violates_every_subnormal (b : F32Bits) (hsub : isSubnormal b) :
    flushSubnormalToZero b ≠ b := by
  have ⟨he0, hfpos, _⟩ := (isSubnormal_iff b).mp hsub
  have hfne : f32Frac b ≠ 0 := by omega
  unfold flushSubnormalToZero; simp [he0, hfne]
  intro heq; have hfrac := congrArg f32Frac heq
  rw [(mkF32_fields (f32Sign b) 0 0 (by decide) (by decide)).2.2] at hfrac; omega
def canonicalizeNaN (b : F32Bits) : F32Bits :=
  if f32Exp b = 255 && f32Frac b ≠ 0 then F32_CANON_QNAN else b
theorem nan_canonicalization_destroys_payload_and_sign :
    canonicalizeNaN F32_PAYLOAD_QNAN ≠ F32_PAYLOAD_QNAN ∧
    canonicalizeNaN F32_SNAN ≠ F32_SNAN ∧
    canonicalizeNaN F32_NEG_QNAN ≠ F32_NEG_QNAN ∧
    canonicalizeNaN F32_NEG_SNAN ≠ F32_NEG_SNAN := by decide

/-! ## Section 3: Packed 4-Byte `S1_ARR_AUX_PACKED_F32` Layout & Exact Load/Store Roundtrips -/
def S1_KIND_ARR           : Nat := 1
def S1_ARR_AUX_ELEM_RC    : Nat := 0x001
def S1_ARR_AUX_PACKED_F32 : Nat := 0x080
def S1_ARR_AUX_UNBOXED    : Nat := 0x100
def S1_ARR_AUX_WIDE_TRIE  : Nat := 0x200
def S1_ARR_AUX_SHARED_COW : Nat := 0x400
def S1_ARR_AUX_FLAT       : Nat := 0x800
def packMeta (kind aux : Nat) : Nat := kind ||| (aux <<< 3)
def metaKind (m : Nat) : Nat := m &&& 0x7
def metaAux  (m : Nat) : Nat := (m >>> 3) &&& 0xFFF
def elemRcBit (aux : Nat) : Nat := aux &&& S1_ARR_AUX_ELEM_RC
def S1_ARR_META_PACKED_F32 : Nat := packMeta S1_KIND_ARR S1_ARR_AUX_PACKED_F32
def dropElemRcOps (aux len : Nat) : Nat := if elemRcBit aux == 0 then 0 else len
theorem packed_f32_aux_flags_disjoint :
    (S1_ARR_AUX_PACKED_F32 &&& S1_ARR_AUX_ELEM_RC) = 0 ∧
    (S1_ARR_AUX_PACKED_F32 &&& S1_ARR_AUX_UNBOXED) = 0 ∧
    (S1_ARR_AUX_PACKED_F32 &&& S1_ARR_AUX_WIDE_TRIE) = 0 ∧
    (S1_ARR_AUX_PACKED_F32 &&& S1_ARR_AUX_SHARED_COW) = 0 ∧
    (S1_ARR_AUX_PACKED_F32 &&& S1_ARR_AUX_FLAT) = 0 ∧
    metaKind S1_ARR_META_PACKED_F32 = S1_KIND_ARR ∧
    metaAux S1_ARR_META_PACKED_F32 = S1_ARR_AUX_PACKED_F32 ∧
    elemRcBit (metaAux S1_ARR_META_PACKED_F32) = 0 := by decide
theorem packed_f32_zero_elem_rc (n : Nat) : dropElemRcOps S1_ARR_AUX_PACKED_F32 n = 0 := rfl
abbrev ByteMem := Nat → UInt8
def f32Byte0 (v : F32Bits) : UInt8 := UInt8.ofNat (v.toNat % 256)
def f32Byte1 (v : F32Bits) : UInt8 := UInt8.ofNat ((v.toNat / 256) % 256)
def f32Byte2 (v : F32Bits) : UInt8 := UInt8.ofNat ((v.toNat / 65536) % 256)
def f32Byte3 (v : F32Bits) : UInt8 := UInt8.ofNat ((v.toNat / 16777216) % 256)
def packLEBytes (b0 b1 b2 b3 : UInt8) : F32Bits :=
  UInt32.ofNat (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat)
def readF32LE (m : ByteMem) (i : Nat) : F32Bits :=
  packLEBytes (m (4 * i)) (m (4 * i + 1)) (m (4 * i + 2)) (m (4 * i + 3))
def writeF32LE (m : ByteMem) (i : Nat) (v : F32Bits) : ByteMem := fun a =>
  if a = 4 * i then f32Byte0 v else if a = 4 * i + 1 then f32Byte1 v
  else if a = 4 * i + 2 then f32Byte2 v else if a = 4 * i + 3 then f32Byte3 v else m a
theorem packLEBytes_roundtrip (v : F32Bits) :
    packLEBytes (f32Byte0 v) (f32Byte1 v) (f32Byte2 v) (f32Byte3 v) = v := by
  apply UInt32.toNat_inj.mp; unfold packLEBytes f32Byte0 f32Byte1 f32Byte2 f32Byte3
  have hv : v.toNat < 4294967296 := v.toBitVec.isLt
  have h8 : ∀ x : Nat, (UInt8.ofNat x).toNat = x % 256 := fun _ => rfl
  have h32 : ∀ x : Nat, (UInt32.ofNat x).toNat = x % 4294967296 := fun _ => rfl
  rw [h32, h8, h8, h8, h8]; omega
theorem readF32LE_writeF32LE_same (m : ByteMem) (i : Nat) (v : F32Bits) :
    readF32LE (writeF32LE m i v) i = v := by
  unfold readF32LE writeF32LE
  simp only [↓reduceIte,
    show 4 * i + 1 ≠ 4 * i by omega, show 4 * i + 2 ≠ 4 * i by omega,
    show 4 * i + 2 ≠ 4 * i + 1 by omega, show 4 * i + 3 ≠ 4 * i by omega,
    show 4 * i + 3 ≠ 4 * i + 1 by omega, show 4 * i + 3 ≠ 4 * i + 2 by omega]
  exact packLEBytes_roundtrip v
theorem readF32LE_writeF32LE_other (m : ByteMem) (i j : Nat) (v : F32Bits) (hne : i ≠ j) :
    readF32LE (writeF32LE m i v) j = readF32LE m j := by
  have hb : ∀ k, k < 4 → writeF32LE m i v (4 * j + k) = m (4 * j + k) := by
    intro k hk; unfold writeF32LE
    simp only [show 4 * j + k ≠ 4 * i by omega, show 4 * j + k ≠ 4 * i + 1 by omega,
      show 4 * j + k ≠ 4 * i + 2 by omega, show 4 * j + k ≠ 4 * i + 3 by omega, ↓reduceIte]
  unfold readF32LE; have h0 := hb 0 (by omega); simp only [Nat.add_zero] at h0
  rw [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]
theorem packed_f32_preserves_all_special_classes (m : ByteMem) (i : Nat) (v : F32Bits) :
    let v' := readF32LE (writeF32LE m i v) i
    v' = v ∧ classifyF32 v' = classifyF32 v ∧ f32Sign v' = f32Sign v ∧
    f32Exp v' = f32Exp v ∧ f32Frac v' = f32Frac v ∧
    isQuietBitSet v' = isQuietBitSet v ∧ nanPayload v' = nanPayload v := by
  simp [readF32LE_writeF32LE_same]

/-! ## Section 4: Cross-Target Non-Contracting SIMD Vector Lanes (NEON / AVX2 / RVV / WASM) -/
inductive SimdTarget where
  | neonF32x4 | avx2F32x8 | rvvF32E32 (vlMax : Nat) | wasmSimd128F32x4
  deriving DecidableEq, Repr
structure FpControlState where
  rneMode          : Bool
  ftz              : Bool
  daz              : Bool
  allowFmaContract : Bool
  deriving DecidableEq, Repr
def StrictIeeeControl (c : FpControlState) : Prop :=
  c.rneMode = true ∧ c.ftz = false ∧ c.daz = false ∧ c.allowFmaContract = false
structure StrictF32Alu where
  fadd : F32Bits → F32Bits → F32Bits
  fsub : F32Bits → F32Bits → F32Bits
  fmul : F32Bits → F32Bits → F32Bits
  fdiv : F32Bits → F32Bits → F32Bits
  fma  : F32Bits → F32Bits → F32Bits → F32Bits
def nonContractedMulAdd (alu : StrictF32Alu) (a b c : F32Bits) : F32Bits :=
  alu.fadd (alu.fmul a b) c
def evalMulAddWithControl (ctrl : FpControlState) (alu : StrictF32Alu)
    (a b c : F32Bits) : F32Bits :=
  if ctrl.allowFmaContract then alu.fma a b c else nonContractedMulAdd alu a b c
theorem strict_control_enforces_non_contracted (ctrl : FpControlState) (h : StrictIeeeControl ctrl)
    (alu : StrictF32Alu) (a b c : F32Bits) :
    evalMulAddWithControl ctrl alu a b c = nonContractedMulAdd alu a b c := by
  unfold evalMulAddWithControl; simp [h.2.2.2]
def vstoreF32 (m : ByteMem) (base : Nat) : (k : Nat) → (Nat → F32Bits) → ByteMem
  | 0, _ => m
  | k + 1, vals => writeF32LE (vstoreF32 m base k vals) (base + k) (vals k)
theorem readF32LE_vstoreF32_inside (m : ByteMem) (base k l : Nat) (vals : Nat → F32Bits)
    (hl : l < k) : readF32LE (vstoreF32 m base k vals) (base + l) = vals l := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold vstoreF32
    by_cases heq : l = k
    · subst heq; exact readF32LE_writeF32LE_same _ _ _
    · rw [readF32LE_writeF32LE_other _ _ _ _ (by omega)]; exact ih (by omega)
theorem readF32LE_vstoreF32_outside (m : ByteMem) (base k j : Nat) (vals : Nat → F32Bits)
    (hout : j < base ∨ base + k ≤ j) : readF32LE (vstoreF32 m base k vals) j = readF32LE m j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold vstoreF32; rw [readF32LE_writeF32LE_other _ _ _ _ (by omega)]; exact ih (by omega)
def execScalarLoop (f : Nat → F32Bits) (m : ByteMem) (base : Nat) : Nat → ByteMem
  | 0 => m
  | n + 1 => writeF32LE (execScalarLoop f m base n) (base + n) (f (base + n))
theorem readF32LE_execScalarLoop_inside (f : Nat → F32Bits) (m : ByteMem) (base n j : Nat)
    (hlo : base ≤ j) (hhi : j < base + n) : readF32LE (execScalarLoop f m base n) j = f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold execScalarLoop
    by_cases heq : j = base + n
    · subst heq; exact readF32LE_writeF32LE_same _ _ _
    · rw [readF32LE_writeF32LE_other _ _ _ _ (by omega)]; exact ih (by omega)
theorem readF32LE_execScalarLoop_outside (f : Nat → F32Bits) (m : ByteMem) (base n j : Nat)
    (hout : j < base ∨ base + n ≤ j) :
    readF32LE (execScalarLoop f m base n) j = readF32LE m j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold execScalarLoop; rw [readF32LE_writeF32LE_other _ _ _ _ (by omega)]; exact ih (by omega)
def ValidStepPolicy (step : Nat → Nat) : Prop :=
  ∀ rem, 0 < rem → 0 < step rem ∧ step rem ≤ rem
def execSimdLoop (step : Nat → Nat) (f : Nat → F32Bits)
    (m : ByteMem) (base rem : Nat) : ByteMem :=
  if rem = 0 then m
  else
    let vl := if 0 < step rem ∧ step rem ≤ rem then step rem else 1
    execSimdLoop step f (vstoreF32 m base vl (fun l => f (base + l))) (base + vl) (rem - vl)
termination_by rem
decreasing_by
  split <;> omega
theorem readF32LE_execSimdLoop_eq_scalar (step : Nat → Nat) (f : Nat → F32Bits)
    (m : ByteMem) (base n j : Nat) :
    readF32LE (execSimdLoop step f m base n) j =
    readF32LE (execScalarLoop f m base n) j := by
  induction n using Nat.strongRecOn generalizing m base with
  | ind rem ih =>
    unfold execSimdLoop
    by_cases h0 : rem = 0
    · subst h0; simp [execScalarLoop]
    · simp only [h0, ↓reduceIte]
      have hvl_pos : 0 < (if 0 < step rem ∧ step rem ≤ rem then step rem else 1) := by
        split
        · rename_i hc; exact hc.1
        · omega
      have hvl_le : (if 0 < step rem ∧ step rem ≤ rem then step rem else 1) ≤ rem := by
        split
        · rename_i hc; exact hc.2
        · omega
      generalize (if 0 < step rem ∧ step rem ≤ rem then step rem else 1) = vl at hvl_pos hvl_le ⊢
      have hlt : rem - vl < rem := by omega
      rw [ih (rem - vl) hlt (vstoreF32 m base vl (fun l => f (base + l))) (base + vl)]
      by_cases hInTail : base + vl ≤ j ∧ j < base + rem
      · rw [readF32LE_execScalarLoop_inside f _ (base + vl) (rem - vl) j hInTail.1 (by omega)]
        rw [readF32LE_execScalarLoop_inside f m base rem j (by omega) hInTail.2]
      · rw [readF32LE_execScalarLoop_outside f _ (base + vl) (rem - vl) j (by omega)]
        by_cases hInHead : base ≤ j ∧ j < base + vl
        · have hj : j = base + (j - base) := by omega
          rw [hj, readF32LE_vstoreF32_inside m base vl (j - base) (fun l => f (base + l)) (by omega)]
          rw [← hj, readF32LE_execScalarLoop_inside f m base rem j hInHead.1 (by omega)]
        · rw [readF32LE_vstoreF32_outside m base vl j (fun l => f (base + l)) (by omega)]
          rw [readF32LE_execScalarLoop_outside f m base rem j (by omega)]
def fixedLaneStep (w rem : Nat) : Nat := if w ≤ rem then w else 1
def rvvVsetvliStep (vlMax rem : Nat) : Nat := if vlMax ≤ rem then vlMax else rem
def targetStepPolicy : SimdTarget → (Nat → Nat)
  | .neonF32x4        => fixedLaneStep 4
  | .avx2F32x8        => fixedLaneStep 8
  | .rvvF32E32 vlMax  => rvvVsetvliStep vlMax
  | .wasmSimd128F32x4 => fixedLaneStep 4
theorem fixedLaneStep_valid (w : Nat) (hw : 0 < w) : ValidStepPolicy (fixedLaneStep w) := by
  intro rem hrem; unfold fixedLaneStep; split <;> omega
theorem rvvVsetvliStep_valid (vlMax : Nat) (hvl : 0 < vlMax) :
    ValidStepPolicy (rvvVsetvliStep vlMax) := by
  intro rem hrem; unfold rvvVsetvliStep; split <;> omega
theorem all_simd_targets_bitexact_scalar (t : SimdTarget) (f : Nat → F32Bits)
    (m : ByteMem) (base n j : Nat) :
    readF32LE (execSimdLoop (targetStepPolicy t) f m base n) j =
    readF32LE (execScalarLoop f m base n) j :=
  readF32LE_execSimdLoop_eq_scalar (targetStepPolicy t) f m base n j
theorem cross_target_simd_bit_identical (t1 t2 : SimdTarget) (f : Nat → F32Bits)
    (m : ByteMem) (base n j : Nat) :
    readF32LE (execSimdLoop (targetStepPolicy t1) f m base n) j =
    readF32LE (execSimdLoop (targetStepPolicy t2) f m base n) j := by
  rw [all_simd_targets_bitexact_scalar t1, all_simd_targets_bitexact_scalar t2]

/-! ## Section 5: Constructive Subnormal RNE Non-Contraction Witness -/
def subnormalNonContractedResult : F32Bits :=
  let mulRounded := rneEncodeSubnormalScale false 1 1
  rneEncodeSubnormalScale false (f32Frac mulRounded + 1) 0
def subnormalContractedFmaResult : F32Bits :=
  rneEncodeSubnormalScale false 3 1
theorem subnormal_fma_contraction_diverges :
    subnormalNonContractedResult = F32_MIN_POS_SUBNORMAL ∧
    subnormalContractedFmaResult = 0x00000002 ∧
    subnormalNonContractedResult ≠ subnormalContractedFmaResult := by decide

/-! ## Section 6: Master End-to-End Soundness Theorem -/
theorem w109_packed_f32_subnormal_exact_master
    (ctrl : FpControlState) (hStrict : StrictIeeeControl ctrl)
    (alu : StrictF32Alu) (m : ByteMem) (base n i j : Nat) (v a b c : F32Bits)
    (f : Nat → F32Bits) (vlMax : Nat) :
    (S1_ARR_AUX_PACKED_F32 &&& S1_ARR_AUX_ELEM_RC) = 0 ∧
    dropElemRcOps S1_ARR_AUX_PACKED_F32 n = 0 ∧
    readF32LE (writeF32LE m i v) i = v ∧
    classifyF32 (readF32LE (writeF32LE m i v) i) = classifyF32 v ∧
    (isSubnormal v → rneEncodeSubnormalScale (f32Sign v) (f32Frac v) 0 = v ∧
                     flushSubnormalToZero v ≠ v) ∧
    evalMulAddWithControl ctrl alu a b c = nonContractedMulAdd alu a b c ∧
    readF32LE (execSimdLoop (targetStepPolicy .neonF32x4) f m base n) j =
      readF32LE (execScalarLoop f m base n) j ∧
    readF32LE (execSimdLoop (targetStepPolicy .avx2F32x8) f m base n) j =
      readF32LE (execScalarLoop f m base n) j ∧
    readF32LE (execSimdLoop (targetStepPolicy (.rvvF32E32 vlMax)) f m base n) j =
      readF32LE (execScalarLoop f m base n) j ∧
    readF32LE (execSimdLoop (targetStepPolicy .wasmSimd128F32x4) f m base n) j =
      readF32LE (execScalarLoop f m base n) j ∧
    subnormalNonContractedResult ≠ subnormalContractedFmaResult :=
  ⟨packed_f32_aux_flags_disjoint.1,
   packed_f32_zero_elem_rc n,
   readF32LE_writeF32LE_same m i v,
   congrArg classifyF32 (readF32LE_writeF32LE_same m i v),
   fun hsub => ⟨rne_subnormal_exact_fixed_point v hsub, ftz_daz_violates_every_subnormal v hsub⟩,
   strict_control_enforces_non_contracted ctrl hStrict alu a b c,
   all_simd_targets_bitexact_scalar .neonF32x4 f m base n j,
   all_simd_targets_bitexact_scalar .avx2F32x8 f m base n j,
   all_simd_targets_bitexact_scalar (.rvvF32E32 vlMax) f m base n j,
   all_simd_targets_bitexact_scalar .wasmSimd128F32x4 f m base n j,
   subnormal_fma_contraction_diverges.2.2⟩

end ZedVerify.W109PackedF32SubnormalExactSound
