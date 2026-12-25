/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  RISC-V RV64 `lui + addiw` 32-Bit Signed Constant Materialization &
  Long Branch Relaxation (`b!cc +8; j target` ≡ `bcc target`)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Rv64AddiwAndLongBranchSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and standard-kernel proofs
  only; zero proof holes, zero custom axioms, zero `native_decide`, zero `unsafe`):

    Part 0 — Signed Bit-Width Domains (`inI12`, `inI32`, `inWrapWindow`), `signExt32`,
             `sext12`, `sext32`, and Core `Int.bmod` Lemmas
    Part 1 — RV64 `lui + addiw` 32-Bit Constant Materialization (`Int` Arithmetic)
               * Exact identity `signExt32 (sext32 (hi c * 4096) + sext12 (lo c)) = c`
                 for ALL `c ∈ [-2^31, 2^31 - 1]`
               * Exact wrap-around characterization on `[0x7FFFF800, 0x7FFFFFFF]`
                 where `hi = (c + 0x800) >> 12 = 0x80000` wraps bit 31
               * Exact 64-bit `addi` divergence theorem: `sext32 (hi * 4096) + sext12 lo = c - 2^32`
                 on `[0x7FFFF800, 0x7FFFFFFF]` (and specifically `c = 0x7FFFFFFF`)
    Part 2 — RV64 `lui + addiw` Hardware `BitVec 64` Soundness & `addi` Failure
    Part 3 — RV64 U-Type (`LUI`) & I-Type (`ADDIW`) 32-Bit Encoding/Decoding
             Roundtrip and Machine-State Execution Soundness
    Part 4 — RV64 B-Type Conditions, Inversion Semantics, and B-Type / J-Type
             32-Bit Instruction Encoding/Decoding Roundtrip
    Part 5 — RV64 Long Branch Relaxation (`b!cc +8; j target` ≡ `bcc target`)
             Semantic Equivalence for All Signed 21-Bit Offsets `[-1048576, 1048574]`
             (including `|offset| > 4094`) at Architectural and Machine-Word Levels
    Part 6 — Explicit Fail-Closed Negative-Control Counterexamples
    Part 7 — Kernel-Checked Boundary Witnesses (`decide`) &
             Zero-Trust Axiom Verification Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Rv64AddiwAndLongBranchSound.lean
-/

namespace ZedVerify.Rv64AddiwAndLongBranchSound

/-! ============================================================================
    Part 0: Signed Bit-Width Domains, Sign-Extension, and Core Lemmas
    ============================================================================ -/

/-- Minimum signed 12-bit integer ($-2^{11} = -2048$). -/
def I12_MIN : Int := -2048

/-- Maximum signed 12-bit integer ($2^{11} - 1 = 2047$). -/
def I12_MAX : Int := 2047

/-- 12-bit modulus ($2^{12} = 4096$). -/
def I12_MOD : Int := 4096

/-- Half of 12-bit modulus ($2^{11} = 2048 = \text{0x800}$). -/
def I12_HALF : Int := 2048

/-- Minimum signed 32-bit integer ($-2^{31} = -2147483648$). -/
def I32_MIN : Int := -2147483648

/-- Maximum signed 32-bit integer ($2^{31} - 1 = 2147483647 = \text{0x7FFFFFFF}$). -/
def I32_MAX : Int := 2147483647

/-- Half of 32-bit modulus ($2^{31} = 2147483648 = \text{0x80000000}$). -/
def I32_HALF : Int := 2147483648

/-- Two's-complement 32-bit modulus ($2^{32} = 4294967296$). -/
def I32_MOD : Int := 4294967296

/-- Lower bound of the RV64 `lui` bit-31 wrap-around window (`0x7FFFF800`). -/
def WRAP_LO : Int := 2147481600

/-- Upper bound of the RV64 `lui` bit-31 wrap-around window (`0x7FFFFFFF`). -/
def WRAP_HI : Int := 2147483647

/-- Minimum signed 13-bit B-type branch offset ($-2^{12} = -4096$). -/
def B_OFF_MIN : Int := -4096

/-- Maximum signed 13-bit B-type branch offset ($2^{12} - 2 = 4094$). -/
def B_OFF_MAX : Int := 4094

/-- Minimum signed 21-bit J-type jump offset ($-2^{20} = -1048576$). -/
def J_OFF_MIN : Int := -1048576

/-- Maximum signed 21-bit J-type jump offset ($2^{20} - 2 = 1048574$). -/
def J_OFF_MAX : Int := 1048574

/-- Signed 12-bit representability predicate (`-2048 ≤ z ≤ 2047`). -/
def inI12 (z : Int) : Prop :=
  I12_MIN ≤ z ∧ z ≤ I12_MAX

/-- Signed 32-bit representability predicate (`-2^31 ≤ z ≤ 2^31 - 1`). -/
def inI32 (z : Int) : Prop :=
  I32_MIN ≤ z ∧ z ≤ I32_MAX

/-- The RV64 `lui + addiw` bit-31 wrap-around window `[0x7FFFF800, 0x7FFFFFFF]`. -/
def inWrapWindow (c : Int) : Prop :=
  WRAP_LO ≤ c ∧ c ≤ WRAP_HI

/-- Helper exposing `Int.bmod` as an explicit `if`-expression for `omega`. -/
theorem bmod_eq_ite (x : Int) (m : Nat) :
    Int.bmod x m = if x % (m : Int) < ((m : Int) + 1) / 2 then x % (m : Int) else x % (m : Int) - (m : Int) :=
  rfl

/-- Sign-extension of the low 12 bits of an integer to `Int` (`[-2048, 2047]`). -/
def sext12 (x : Int) : Int :=
  Int.bmod x 4096

/-- Sign-extension of the low 32 bits of an integer to `Int` (`[-2^31, 2^31 - 1]`). -/
def signExt32 (x : Int) : Int :=
  Int.bmod x 4294967296

/-- Alias `sext32` for `signExt32` matching RISC-V pseudocode notation. -/
abbrev sext32 (x : Int) : Int :=
  signExt32 x

theorem sext12_bounds (x : Int) : inI12 (sext12 x) := by
  unfold inI12 I12_MIN I12_MAX sext12
  rw [bmod_eq_ite]
  split <;> omega

theorem signExt32_bounds (x : Int) : inI32 (signExt32 x) := by
  unfold inI32 I32_MIN I32_MAX signExt32
  rw [bmod_eq_ite]
  split <;> omega

theorem signExt32_id_of_inI32 (c : Int) (hc : inI32 c) : signExt32 c = c := by
  unfold inI32 I32_MIN I32_MAX at hc
  unfold signExt32
  rw [bmod_eq_ite]
  split <;> omega

theorem signExt32_sub_mod (x : Int) : signExt32 (x - I32_MOD) = signExt32 x := by
  unfold signExt32 I32_MOD
  rw [bmod_eq_ite, bmod_eq_ite]
  split <;> split <;> omega

theorem signExt32_add_mod (x : Int) : signExt32 (x + I32_MOD) = signExt32 x := by
  unfold signExt32 I32_MOD
  rw [bmod_eq_ite, bmod_eq_ite]
  split <;> split <;> omega

/-! ============================================================================
    Part 1: RV64 `lui + addiw` 32-Bit Signed Constant Materialization (`Int`)
    ============================================================================ -/

/-- Standard RV64 upper-20 split with signed-12 carry: `hi(c) = (c + 0x800) >> 12`.
    Uses Euclidean floor division `Int.ediv (c + 2048) 4096`, which matches arithmetic
    right shift by 12 on signed integers. -/
def rv64HiInt (c : Int) : Int :=
  (c + I12_HALF) / I12_MOD

/-- Standard RV64 lower-12 split (unsigned low 12 bits `c mod 4096`). -/
def rv64LoInt (c : Int) : Int :=
  c % I12_MOD

/-- Fundamental exact decomposition: for EVERY integer `c`,
    `rv64HiInt c * 4096 + sext12 (rv64LoInt c) = c`. -/
theorem rv64_split_exact_int (c : Int) :
    rv64HiInt c * 4096 + sext12 (rv64LoInt c) = c := by
  unfold rv64HiInt rv64LoInt I12_HALF I12_MOD sext12
  rw [bmod_eq_ite]
  split <;> omega

/-- Below the wrap-around window (`-2^31 ≤ c ≤ 0x7FFFF7FF`), `hi * 4096` already
    lies in signed 32-bit range `[-2^31, 2^31 - 4096]`, so `sext32 (hi * 4096) = hi * 4096`. -/
theorem rv64_hi_no_wrap (c : Int) (hlo : I32_MIN ≤ c) (hhi : c < WRAP_LO) :
    sext32 (rv64HiInt c * 4096) = rv64HiInt c * 4096 := by
  apply signExt32_id_of_inI32
  unfold inI32 I32_MIN I32_MAX rv64HiInt I12_HALF I12_MOD WRAP_LO at *
  omega

/-- Inside the wrap-around window (`0x7FFFF800 ≤ c ≤ 0x7FFFFFFF`), `hi(c)` equals
    `0x80000 = 524288`, so `hi * 4096 = 0x80000000 = 2^31` wraps bit 31 and
    `sext32 (hi * 4096) = -2^31 = -2147483648`. -/
theorem rv64_hi_wrap_value (c : Int) (hw : inWrapWindow c) :
    rv64HiInt c = 524288 ∧ sext32 (rv64HiInt c * 4096) = I32_MIN := by
  unfold inWrapWindow WRAP_LO WRAP_HI at hw
  have hhi : rv64HiInt c = 524288 := by
    unfold rv64HiInt I12_HALF I12_MOD
    omega
  refine ⟨hhi, ?_⟩
  rw [hhi]
  decide

/-- Inside the wrap-around window (`0x7FFFF800 ≤ c ≤ 0x7FFFFFFF`), `sext32 (hi * 4096)`
    equals `hi * 4096 - 2^32`. -/
theorem rv64_hi_wrap_sub_mod (c : Int) (hw : inWrapWindow c) :
    sext32 (rv64HiInt c * 4096) = rv64HiInt c * 4096 - I32_MOD := by
  have ⟨hhi, hsext⟩ := rv64_hi_wrap_value c hw
  rw [hsext, hhi]
  decide

/-- **Exact 64-Bit `ADDI` Wrap-Around Bug Theorem (Full Window)**:
    For EVERY `c ∈ [0x7FFFF800, 0x7FFFFFFF]`, 64-bit `lui + addi` computes
    `sext32 (hi * 4096) + sext12 lo = c - 2^32` (strictly negative, wrong by `-2^32`!). -/
theorem rv64_lui_addi_wrap_bug_int (c : Int) (hw : inWrapWindow c) :
    sext32 (rv64HiInt c * 4096) + sext12 (rv64LoInt c) = c - I32_MOD := by
  have hwrap := rv64_hi_wrap_sub_mod c hw
  have hsplit := rv64_split_exact_int c
  omega

/-- **Specific `c = 0x7FFFFFFF` 64-Bit `ADDI` Failure Corollary**:
    For `c = 0x7FFFFFFF = 2147483647`, 64-bit `addi` produces `c - 2^32 = -2147483649 ≠ c`. -/
theorem rv64_lui_addi_max_i32_produces_c_minus_2pow32 :
    sext32 (rv64HiInt I32_MAX * 4096) + sext12 (rv64LoInt I32_MAX) = I32_MAX - I32_MOD ∧
    sext32 (rv64HiInt I32_MAX * 4096) + sext12 (rv64LoInt I32_MAX) ≠ I32_MAX := by
  have hw : inWrapWindow I32_MAX := by unfold inWrapWindow WRAP_LO WRAP_HI I32_MAX; omega
  have h := rv64_lui_addi_wrap_bug_int I32_MAX hw
  refine ⟨h, ?_⟩
  unfold I32_MAX I32_MOD at *
  omega

/-- Below the wrap-around window (`-2^31 ≤ c < 0x7FFFF800`), 64-bit `lui + addi`
    happens to agree with `c` (explaining why the bug is silent outside `[0x7FFFF800, 0x7FFFFFFF]`). -/
theorem rv64_lui_addi_exact_below_wrap (c : Int) (hlo : I32_MIN ≤ c) (hhi : c < WRAP_LO) :
    sext32 (rv64HiInt c * 4096) + sext12 (rv64LoInt c) = c := by
  rw [rv64_hi_no_wrap c hlo hhi]
  exact rv64_split_exact_int c

/-- **Master Theorem 1 (`Int` Formulation): RV64 `lui + addiw` Soundness**:
    For EVERY 32-bit signed constant `c ∈ [-2^31, 2^31 - 1]` (specifically including
    the bit-31 wrap-around range `[0x7FFFF800, 0x7FFFFFFF]`),
    `signExt32 (sext32 (hi * 4096) + sext12 lo) = c`. -/
theorem rv64_lui_addiw_sound_int (c : Int) (hc : inI32 c) :
    signExt32 (sext32 (rv64HiInt c * 4096) + sext12 (rv64LoInt c)) = c := by
  by_cases hw : c < WRAP_LO
  · rw [rv64_lui_addi_exact_below_wrap c hc.1 hw]
    exact signExt32_id_of_inI32 c hc
  · have hwin : inWrapWindow c := by
      unfold inWrapWindow WRAP_LO WRAP_HI inI32 I32_MAX at *
      omega
    rw [rv64_lui_addi_wrap_bug_int c hwin]
    rw [signExt32_sub_mod]
    exact signExt32_id_of_inI32 c hc

/-! ============================================================================
    Part 2: RV64 `lui + addiw` Hardware `BitVec 64` Soundness & `addi` Failure
    ============================================================================ -/

/-- RV64 `LUI rd, imm20` semantics: places `imm20` in bits `[31:12]`, zeroes `[11:0]`,
    and sign-extends bit 31 to 64 bits. -/
def rv64Lui (imm20 : BitVec 20) : BitVec 64 :=
  BitVec.signExtend 64 (imm20 ++ 0#12)

/-- RV64 `ADDIW rd, rs1, imm12` semantics: adds sign-extended 12-bit immediate to `rs1`,
    truncates to 32 bits, and sign-extends bit 31 to 64 bits. -/
def rv64Addiw (rs1 : BitVec 64) (imm12 : BitVec 12) : BitVec 64 :=
  BitVec.signExtend 64 (BitVec.truncate 32 (rs1 + BitVec.signExtend 64 imm12))

/-- RV64 `ADDI rd, rs1, imm12` semantics: full 64-bit addition with sign-extended 12-bit imm. -/
def rv64Addi (rs1 : BitVec 64) (imm12 : BitVec 12) : BitVec 64 :=
  rs1 + BitVec.signExtend 64 imm12

/-- Hardware upper-20 immediate extraction: `((c + 0x800) >> 12) & 0xFFFFF`. -/
def rv64SplitHi20 (c : BitVec 32) : BitVec 20 :=
  BitVec.extractLsb' 12 20 (c + 0x800#32)

/-- Hardware lower-12 immediate extraction: `c & 0xFFF`. -/
def rv64SplitLo12 (c : BitVec 32) : BitVec 12 :=
  BitVec.extractLsb' 0 12 c

/-- Truncating a 64-bit sign-extended 32-bit value back to 32 bits is the identity. -/
theorem truncate32_signExtend64 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.signExtend 64 x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  have h64 : i < 64 := by omega
  simp [hi, h64]

/-- Truncating `BitVec.signExtend 64 imm12` to 32 bits equals `BitVec.signExtend 32 imm12`. -/
theorem truncate32_signExtend64_12 (imm12 : BitVec 12) :
    BitVec.truncate 32 (BitVec.signExtend 64 imm12) = BitVec.signExtend 32 imm12 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  have h64 : i < 64 := by omega
  simp [hi, h64]

/-- 32-bit hardware split identity: `(hi20 ++ 0#12) + signExtend 32 lo12 = c` for all `c : BitVec 32`. -/
theorem rv64_split_32_exact (c : BitVec 32) :
    (rv64SplitHi20 c ++ 0#12) + BitVec.signExtend 32 (rv64SplitLo12 c) = c := by
  apply BitVec.eq_of_toNat_eq
  unfold rv64SplitHi20 rv64SplitLo12
  simp only [BitVec.toNat_add, BitVec.toNat_append, BitVec.toNat_ofNat,
    BitVec.extractLsb'_toNat, BitVec.toNat_signExtend, BitVec.toNat_setWidth,
    BitVec.msb_eq_decide, Nat.shiftLeft_eq, Nat.or_zero, Nat.zero_mod,
    Nat.shiftRight_eq_div_pow]
  have hc : c.toNat < 4294967296 := c.isLt
  have h0  : (2 ^ 0 : Nat) = 1 := by decide
  have h12 : (2 ^ 12 : Nat) = 4096 := by decide
  have h20 : (2 ^ 20 : Nat) = 1048576 := by decide
  have h32 : (2 ^ 32 : Nat) = 4294967296 := by decide
  have h11 : (2 ^ (12 - 1) : Nat) = 2048 := by decide
  rw [h0, Nat.div_one, h12, h20, h32, h11]
  simp only [decide_eq_true_eq]
  split <;> omega

/-- **Master Theorem 2 (`BitVec 64` Hardware Soundness)**:
    For EVERY 32-bit constant `c : BitVec 32` (covering all signed 32-bit values
    `[-2^31, 2^31 - 1]` including `[0x7FFFF800, 0x7FFFFFFF]`),
    `rv64Addiw (rv64Lui (rv64SplitHi20 c)) (rv64SplitLo12 c) = BitVec.signExtend 64 c`. -/
theorem rv64_lui_addiw_eq_signExtend64 (c : BitVec 32) :
    rv64Addiw (rv64Lui (rv64SplitHi20 c)) (rv64SplitLo12 c) = BitVec.signExtend 64 c := by
  unfold rv64Addiw rv64Lui
  have htrunc_add : ∀ a b : BitVec 64,
      BitVec.truncate 32 (a + b) = BitVec.truncate 32 a + BitVec.truncate 32 b := by
    intro a b
    exact BitVec.setWidth_add a b (by omega)
  rw [htrunc_add, truncate32_signExtend64, truncate32_signExtend64_12, rv64_split_32_exact]

/-- Corollary: `toInt` of `rv64Addiw (rv64Lui hi20) lo12` equals `c.toInt` for all `c : BitVec 32`. -/
theorem rv64_lui_addiw_toInt (c : BitVec 32) :
    (rv64Addiw (rv64Lui (rv64SplitHi20 c)) (rv64SplitLo12 c)).toInt = c.toInt := by
  rw [rv64_lui_addiw_eq_signExtend64]
  exact BitVec.toInt_signExtend_of_le (by omega)

/-- **Hardware 64-Bit `ADDI` Failure at `c = 0x7FFFFFFF`**:
    `rv64Addi (rv64Lui (rv64SplitHi20 0x7FFFFFFF#32)) (rv64SplitLo12 0x7FFFFFFF#32)`
    evaluates to `0xFFFFFFFF7FFFFFFF#64`, whose signed integer value is `c.toInt - 2^32 = -2147483649`. -/
theorem rv64_lui_addi_fails_at_7fffffff :
    rv64Addi (rv64Lui (rv64SplitHi20 0x7FFFFFFF#32)) (rv64SplitLo12 0x7FFFFFFF#32) =
      0xFFFFFFFF7FFFFFFF#64 ∧
    (rv64Addi (rv64Lui (rv64SplitHi20 0x7FFFFFFF#32)) (rv64SplitLo12 0x7FFFFFFF#32)).toInt =
      (0x7FFFFFFF#32).toInt - I32_MOD ∧
    rv64Addiw (rv64Lui (rv64SplitHi20 0x7FFFFFFF#32)) (rv64SplitLo12 0x7FFFFFFF#32) =
      0x000000007FFFFFFF#64 := by
  decide

/-! ============================================================================
    Part 3: RV64 U-Type (`LUI`) & I-Type (`ADDIW`) Encoding/Decoding & CPU State
    ============================================================================ -/

/-- RV64I base opcodes used by `LUI`, `ADDIW`, `BRANCH`, and `JAL`. -/
def OP_LUI    : BitVec 7 := 0x37#7
def OP_ADDIW  : BitVec 7 := 0x1B#7
def OP_BRANCH : BitVec 7 := 0x63#7
def OP_JAL    : BitVec 7 := 0x6F#7

/-- Encode RV64 U-type `LUI rd, imm20`: `imm20[19:0] || rd[4:0] || 0x37`. -/
def encodeLui (rd : BitVec 5) (imm20 : BitVec 20) : BitVec 32 :=
  imm20 ++ rd ++ OP_LUI

/-- Decode `imm20` from a 32-bit U-type instruction word. -/
def decodeUTypeImm (w : BitVec 32) : BitVec 20 :=
  BitVec.extractLsb' 12 20 w

/-- Decode `rd` (bits `[11:7]`) from a 32-bit RISC-V instruction word. -/
def decodeRd (w : BitVec 32) : BitVec 5 :=
  BitVec.extractLsb' 7 5 w

/-- Decode `opcode` (bits `[6:0]`) from a 32-bit RISC-V instruction word. -/
def decodeOpcode (w : BitVec 32) : BitVec 7 :=
  BitVec.extractLsb' 0 7 w

/-- Decode `funct3` (bits `[14:12]`) from a 32-bit RISC-V instruction word. -/
def decodeFunct3 (w : BitVec 32) : BitVec 3 :=
  BitVec.extractLsb' 12 3 w

/-- Decode `rs1` (bits `[19:15]`) from a 32-bit RISC-V instruction word. -/
def decodeRs1 (w : BitVec 32) : BitVec 5 :=
  BitVec.extractLsb' 15 5 w

/-- Decode `rs2` (bits `[24:20]`) from a 32-bit RISC-V instruction word. -/
def decodeRs2 (w : BitVec 32) : BitVec 5 :=
  BitVec.extractLsb' 20 5 w

/-- Encode RV64 I-type `ADDIW rd, rs1, imm12`:
    `imm12[11:0] || rs1[4:0] || 000 || rd[4:0] || 0x1B`. -/
def encodeAddiw (rd rs1 : BitVec 5) (imm12 : BitVec 12) : BitVec 32 :=
  imm12 ++ rs1 ++ 0#3 ++ rd ++ OP_ADDIW

/-- Decode `imm12` (bits `[31:20]`) from a 32-bit I-type instruction word. -/
def decodeITypeImm (w : BitVec 32) : BitVec 12 :=
  BitVec.extractLsb' 20 12 w

theorem decode_encodeLui (rd : BitVec 5) (imm20 : BitVec 20) :
    decodeOpcode (encodeLui rd imm20) = OP_LUI ∧
    decodeRd (encodeLui rd imm20) = rd ∧
    decodeUTypeImm (encodeLui rd imm20) = imm20 := by
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [decodeOpcode, encodeLui, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [decodeRd, encodeLui, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have h1 : ¬(7 + i < 7) := by omega
    have h3 : 7 + i - 7 = i := by omega
    simp [hi, h1, h3]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [decodeUTypeImm, encodeLui, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have h1 : ¬(12 + i < 7) := by omega
    have h2 : ¬(12 + i - 7 < 5) := by omega
    have h3 : 12 + i - 7 - 5 = i := by omega
    simp [hi, h1, h2, h3]

theorem decode_encodeAddiw (rd rs1 : BitVec 5) (imm12 : BitVec 12) :
    decodeOpcode (encodeAddiw rd rs1 imm12) = OP_ADDIW ∧
    decodeRd (encodeAddiw rd rs1 imm12) = rd ∧
    decodeFunct3 (encodeAddiw rd rs1 imm12) = 0#3 ∧
    decodeRs1 (encodeAddiw rd rs1 imm12) = rs1 ∧
    decodeITypeImm (encodeAddiw rd rs1 imm12) = imm12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [decodeOpcode, encodeAddiw, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [decodeRd, encodeAddiw, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have h1 : ¬(7 + i < 7) := by omega
    have h3 : 7 + i - 7 = i := by omega
    simp [hi, h1, h3]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [decodeFunct3, encodeAddiw, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have h1 : ¬(12 + i < 7) := by omega
    have h2 : ¬(12 + i - 7 < 5) := by omega
    have h3 : 12 + i - 7 - 5 < 3 := by omega
    simp [hi, h1, h2, h3]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [decodeRs1, encodeAddiw, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have h1 : ¬(15 + i < 7) := by omega
    have h2 : ¬(15 + i - 7 < 5) := by omega
    have h3 : ¬(15 + i - 7 - 5 < 3) := by omega
    have h5 : 15 + i - 7 - 5 - 3 = i := by omega
    simp [hi, h1, h2, h3, h5]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [decodeITypeImm, encodeAddiw, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have h1 : ¬(20 + i < 7) := by omega
    have h2 : ¬(20 + i - 7 < 5) := by omega
    have h3 : ¬(20 + i - 7 - 5 < 3) := by omega
    have h4 : ¬(20 + i - 7 - 5 - 3 < 5) := by omega
    have h5 : 20 + i - 7 - 5 - 3 - 5 = i := by omega
    simp [hi, h1, h2, h3, h4, h5]

/-- Minimal RV64 architectural state: 32 GPRs (`x0` hardwired to 0), program counter,
    and opaque memory state (unchanged by `LUI`, `ADDIW`, `Bcc`, and `JAL`). -/
structure Rv64State where
  regs : BitVec 5 → BitVec 64
  pc   : BitVec 64
  mem  : Nat → BitVec 8

/-- Architectural GPR read: `x0` always reads as `0#64`. -/
def Rv64State.readReg (s : Rv64State) (r : BitVec 5) : BitVec 64 :=
  if r = 0#5 then 0#64 else s.regs r

/-- Architectural GPR write: writes to `x0` are silently discarded (no-op). -/
def Rv64State.writeReg (s : Rv64State) (r : BitVec 5) (v : BitVec 64) : Rv64State :=
  if r = 0#5 then s
  else { s with regs := fun r' => if r' = r then v else s.regs r' }

theorem Rv64State.writeReg_x0 (s : Rv64State) (v : BitVec 64) :
    s.writeReg 0#5 v = s := by
  simp [Rv64State.writeReg]

theorem Rv64State.readReg_writeReg_self (s : Rv64State) (r : BitVec 5) (hr : r ≠ 0#5)
    (v : BitVec 64) :
    (s.writeReg r v).readReg r = v := by
  simp [Rv64State.writeReg, Rv64State.readReg, hr]

theorem Rv64State.readReg_writeReg_other (s : Rv64State) (r r' : BitVec 5) (hne : r' ≠ r)
    (v : BitVec 64) :
    (s.writeReg r v).readReg r' = s.readReg r' := by
  by_cases hr0 : r = 0#5
  · simp [Rv64State.writeReg, hr0]
  · simp [Rv64State.writeReg, Rv64State.readReg, hr0, hne]

/-- Execute a single decoded `LUI` instruction word. -/
def stepLui (s : Rv64State) (w : BitVec 32) : Rv64State :=
  let s' := s.writeReg (decodeRd w) (rv64Lui (decodeUTypeImm w))
  { s' with pc := s.pc + 4#64 }

/-- Execute a single decoded `ADDIW` instruction word. -/
def stepAddiw (s : Rv64State) (w : BitVec 32) : Rv64State :=
  let v := rv64Addiw (s.readReg (decodeRs1 w)) (decodeITypeImm w)
  let s' := s.writeReg (decodeRd w) v
  { s' with pc := s.pc + 4#64 }

/-- **Machine-Level `LUI + ADDIW` Execution Soundness**:
    Executing `[encodeLui rd (rv64SplitHi20 c), encodeAddiw rd rd (rv64SplitLo12 c)]`
    for any destination register `rd ≠ x0` and any 32-bit signed constant `c : BitVec 32`:
    1. Writes `BitVec.signExtend 64 c` to `rd`
    2. Preserves every other register `r ≠ rd`
    3. Preserves memory identically
    4. Advances `pc` by `8` bytes. -/
theorem rv64_exec_lui_addiw_sound (s : Rv64State) (rd : BitVec 5) (hrd : rd ≠ 0#5)
    (c : BitVec 32) :
    let w1 := encodeLui rd (rv64SplitHi20 c)
    let w2 := encodeAddiw rd rd (rv64SplitLo12 c)
    let s2 := stepAddiw (stepLui s w1) w2
    s2.readReg rd = BitVec.signExtend 64 c ∧
    (∀ r, r ≠ rd → s2.readReg r = s.readReg r) ∧
    s2.mem = s.mem ∧
    s2.pc = s.pc + 8#64 := by
  dsimp only
  have ⟨_, hrd1, himm1⟩ := decode_encodeLui rd (rv64SplitHi20 c)
  have ⟨_, hrd2, _, hrs1_2, himm2⟩ := decode_encodeAddiw rd rd (rv64SplitLo12 c)
  have hpc : s.pc + 4#64 + 4#64 = s.pc + 8#64 := by bv_omega
  unfold stepAddiw stepLui
  rw [hrd1, himm1, hrd2, hrs1_2, himm2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Rv64State.readReg, Rv64State.writeReg, hrd, ↓reduceIte]
    exact rv64_lui_addiw_eq_signExtend64 c
  · intro r hne
    simp only [Rv64State.readReg, Rv64State.writeReg, hrd, hne, ↓reduceIte]
  · simp only [Rv64State.writeReg, hrd, ↓reduceIte]
  · simp only [hpc]

/-! ============================================================================
    Part 4: RV64 B-Type Conditions, Inversion, and B-Type / J-Type Codec
    ============================================================================ -/

/-- All six RISC-V RV64I conditional branch opcodes (`funct3` values). -/
inductive RvBcc where
  | beq  -- funct3 = 0b000
  | bne  -- funct3 = 0b001
  | blt  -- funct3 = 0b100
  | bge  -- funct3 = 0b101
  | bltu -- funct3 = 0b110
  | bgeu -- funct3 = 0b111
  deriving DecidableEq, Repr

/-- Exact RISC-V `funct3` 3-bit encoding for each branch condition. -/
def RvBcc.funct3 : RvBcc → BitVec 3
  | .beq  => 0#3
  | .bne  => 1#3
  | .blt  => 4#3
  | .bge  => 5#3
  | .bltu => 6#3
  | .bgeu => 7#3

/-- Exact branch-condition inversion (`b!cc`), flipping LSB of `funct3` (`funct3 ^^^ 1`). -/
def RvBcc.invert : RvBcc → RvBcc
  | .beq  => .bne
  | .bne  => .beq
  | .blt  => .bge
  | .bge  => .blt
  | .bltu => .bgeu
  | .bgeu => .bltu

/-- Architectural evaluation of a RISC-V RV64I branch condition on two 64-bit registers. -/
def RvBcc.eval (cc : RvBcc) (v1 v2 : BitVec 64) : Bool :=
  match cc with
  | .beq  => v1 == v2
  | .bne  => !(v1 == v2)
  | .blt  => BitVec.slt v1 v2
  | .bge  => !(BitVec.slt v1 v2)
  | .bltu => BitVec.ult v1 v2
  | .bgeu => !(BitVec.ult v1 v2)

/-- `invert` is an involution on `RvBcc`. -/
theorem RvBcc.invert_invert (cc : RvBcc) : cc.invert.invert = cc := by
  cases cc <;> rfl

/-- `invert` corresponds exactly to toggling bit 0 of `funct3` (`funct3 ^^^ 1#3`). -/
theorem RvBcc.invert_funct3 (cc : RvBcc) : cc.invert.funct3 = cc.funct3 ^^^ 1#3 := by
  cases cc <;> decide

/-- **Exact Branch Condition Negation Theorem**:
    For ALL six RV64I branch conditions and ALL 64-bit register pairs `(v1, v2)`,
    `cc.invert.eval v1 v2 = !(cc.eval v1 v2)`. -/
theorem RvBcc.eval_invert (cc : RvBcc) (v1 v2 : BitVec 64) :
    cc.invert.eval v1 v2 = !(cc.eval v1 v2) := by
  cases cc <;> simp [RvBcc.invert, RvBcc.eval]

/-- Decode `funct3` back to `Option RvBcc`. -/
def decodeBccFunct3 (f3 : BitVec 3) : Option RvBcc :=
  if f3 = 0#3 then some .beq
  else if f3 = 1#3 then some .bne
  else if f3 = 4#3 then some .blt
  else if f3 = 5#3 then some .bge
  else if f3 = 6#3 then some .bltu
  else if f3 = 7#3 then some .bgeu
  else none

theorem decodeBccFunct3_roundtrip (cc : RvBcc) :
    decodeBccFunct3 cc.funct3 = some cc := by
  cases cc <;> decide

/-- Valid RV64 B-type signed 13-bit even byte offset: `[-4096, 4094]` and even. -/
def inBTypeOffset (off : Int) : Prop :=
  B_OFF_MIN ≤ off ∧ off ≤ B_OFF_MAX ∧ off % 2 = 0

/-- Valid RV64 J-type signed 21-bit even byte offset: `[-1048576, 1048574]` and even. -/
def inJTypeOffset (off : Int) : Prop :=
  J_OFF_MIN ≤ off ∧ off ≤ J_OFF_MAX ∧ off % 2 = 0

/-- Offset `+8` (used by `b!cc +8`) is a valid B-type offset. -/
theorem b_off_eight_valid : inBTypeOffset 8 := by
  unfold inBTypeOffset B_OFF_MIN B_OFF_MAX
  omega

/-- Encode RV64 B-type branch instruction `Bcc rs1, rs2, imm13` (where bit 0 of `imm13` is 0):
    `imm[12] || imm[10:5] || rs2[4:0] || rs1[4:0] || funct3[2:0] || imm[4:1] || imm[11] || 0x63`. -/
def encodeBType (cc : RvBcc) (rs1 rs2 : BitVec 5) (imm13 : BitVec 13) : BitVec 32 :=
  let b12   : BitVec 1 := BitVec.extractLsb' 12 1 imm13
  let b10_5 : BitVec 6 := BitVec.extractLsb' 5 6 imm13
  let b4_1  : BitVec 4 := BitVec.extractLsb' 1 4 imm13
  let b11   : BitVec 1 := BitVec.extractLsb' 11 1 imm13
  b12 ++ b10_5 ++ rs2 ++ rs1 ++ cc.funct3 ++ b4_1 ++ b11 ++ OP_BRANCH

/-- Decode the 13-bit signed B-type branch immediate from a 32-bit instruction word. -/
def decodeBTypeImm (w : BitVec 32) : BitVec 13 :=
  let b12   : BitVec 1 := BitVec.extractLsb' 31 1 w
  let b11   : BitVec 1 := BitVec.extractLsb' 7 1 w
  let b10_5 : BitVec 6 := BitVec.extractLsb' 25 6 w
  let b4_1  : BitVec 4 := BitVec.extractLsb' 8 4 w
  b12 ++ b11 ++ b10_5 ++ b4_1 ++ 0#1

/-- Exact B-type immediate bit-scrambling roundtrip for EVERY even 13-bit immediate! -/
theorem decodeBTypeImm_encodeBType (cc : RvBcc) (rs1 rs2 : BitVec 5) (imm13 : BitVec 13)
    (heven : imm13.getLsbD 0 = false) :
    decodeBTypeImm (encodeBType cc rs1 rs2 imm13) = imm13 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [decodeBTypeImm, encodeBType, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_zero]
  have hi_cases : i = 0 ∨ (1 ≤ i ∧ i ≤ 4) ∨ (5 ≤ i ∧ i ≤ 10) ∨ i = 11 ∨ i = 12 := by omega
  rcases hi_cases with rfl | ⟨h1, h4⟩ | ⟨h5, h10⟩ | rfl | rfl
  · rw [heven]; rfl
  · have ha : ¬(i < 1) := by omega
    have hb : i - 1 < 4 := by omega
    have hc : ¬(8 + (i - 1) < 7) := by omega
    have hd : ¬(8 + (i - 1) - 7 < 1) := by omega
    have he : 8 + (i - 1) - 7 - 1 < 4 := by omega
    have hf : 1 + (8 + (i - 1) - 7 - 1) = i := by omega
    simp [ha, hb, hc, hd, he, hf]
  · have ha : ¬(i < 1) := by omega
    have hb : ¬(i - 1 < 4) := by omega
    have hc : i - 1 - 4 < 6 := by omega
    have hd : ¬(25 + (i - 1 - 4) < 7) := by omega
    have he : ¬(25 + (i - 1 - 4) - 7 < 1) := by omega
    have hf : ¬(25 + (i - 1 - 4) - 7 - 1 < 4) := by omega
    have hg : ¬(25 + (i - 1 - 4) - 7 - 1 - 4 < 3) := by omega
    have hh : ¬(25 + (i - 1 - 4) - 7 - 1 - 4 - 3 < 5) := by omega
    have hj : ¬(25 + (i - 1 - 4) - 7 - 1 - 4 - 3 - 5 < 5) := by omega
    have hk : 25 + (i - 1 - 4) - 7 - 1 - 4 - 3 - 5 - 5 < 6 := by omega
    have hl : 5 + (25 + (i - 1 - 4) - 7 - 1 - 4 - 3 - 5 - 5) = i := by omega
    simp [ha, hb, hc, hd, he, hf, hg, hh, hj, hk, hl]
  · simp
  · simp

/-- Exact B-type field decode roundtrip (`opcode`, `funct3`, `rs1`, `rs2`). -/
theorem decode_encodeBType_fields (cc : RvBcc) (rs1 rs2 : BitVec 5) (imm13 : BitVec 13) :
    decodeOpcode (encodeBType cc rs1 rs2 imm13) = OP_BRANCH ∧
    decodeFunct3 (encodeBType cc rs1 rs2 imm13) = cc.funct3 ∧
    decodeRs1 (encodeBType cc rs1 rs2 imm13) = rs1 ∧
    decodeRs2 (encodeBType cc rs1 rs2 imm13) = rs2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [decodeOpcode, encodeBType, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [decodeFunct3, encodeBType, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have h1 : ¬(12 + i < 7) := by omega
    have h2 : ¬(12 + i - 7 < 1) := by omega
    have h3 : ¬(12 + i - 7 - 1 < 4) := by omega
    have h5 : 12 + i - 7 - 1 - 4 = i := by omega
    simp [hi, h1, h2, h3, h5]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [decodeRs1, encodeBType, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have h1 : ¬(15 + i < 7) := by omega
    have h2 : ¬(15 + i - 7 < 1) := by omega
    have h3 : ¬(15 + i - 7 - 1 < 4) := by omega
    have h4 : ¬(15 + i - 7 - 1 - 4 < 3) := by omega
    have h6 : 15 + i - 7 - 1 - 4 - 3 = i := by omega
    simp [hi, h1, h2, h3, h4, h6]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [decodeRs2, encodeBType, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have h1 : ¬(20 + i < 7) := by omega
    have h2 : ¬(20 + i - 7 < 1) := by omega
    have h3 : ¬(20 + i - 7 - 1 < 4) := by omega
    have h4 : ¬(20 + i - 7 - 1 - 4 < 3) := by omega
    have h5 : ¬(20 + i - 7 - 1 - 4 - 3 < 5) := by omega
    have h7 : 20 + i - 7 - 1 - 4 - 3 - 5 = i := by omega
    simp [hi, h1, h2, h3, h4, h5, h7]

/-- Encode RV64 J-type instruction `JAL rd, imm21` (where bit 0 of `imm21` is 0):
    `imm[20] || imm[10:1] || imm[11] || imm[19:12] || rd[4:0] || 0x6F`. -/
def encodeJType (rd : BitVec 5) (imm21 : BitVec 21) : BitVec 32 :=
  let b20    : BitVec 1  := BitVec.extractLsb' 20 1 imm21
  let b10_1  : BitVec 10 := BitVec.extractLsb' 1 10 imm21
  let b11    : BitVec 1  := BitVec.extractLsb' 11 1 imm21
  let b19_12 : BitVec 8  := BitVec.extractLsb' 12 8 imm21
  b20 ++ b10_1 ++ b11 ++ b19_12 ++ rd ++ OP_JAL

/-- Decode the 21-bit signed J-type jump immediate from a 32-bit instruction word. -/
def decodeJTypeImm (w : BitVec 32) : BitVec 21 :=
  let b20    : BitVec 1  := BitVec.extractLsb' 31 1 w
  let b19_12 : BitVec 8  := BitVec.extractLsb' 12 8 w
  let b11    : BitVec 1  := BitVec.extractLsb' 20 1 w
  let b10_1  : BitVec 10 := BitVec.extractLsb' 21 10 w
  b20 ++ b19_12 ++ b11 ++ b10_1 ++ 0#1

/-- Exact J-type immediate bit-scrambling roundtrip for EVERY even 21-bit immediate! -/
theorem decodeJTypeImm_encodeJType (rd : BitVec 5) (imm21 : BitVec 21)
    (heven : imm21.getLsbD 0 = false) :
    decodeJTypeImm (encodeJType rd imm21) = imm21 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [decodeJTypeImm, encodeJType, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_zero]
  have hi_cases : i = 0 ∨ (1 ≤ i ∧ i ≤ 10) ∨ i = 11 ∨ (12 ≤ i ∧ i ≤ 19) ∨ i = 20 := by omega
  rcases hi_cases with rfl | ⟨h1, h10⟩ | rfl | ⟨h12, h19⟩ | rfl
  · rw [heven]; rfl
  · have ha : ¬(i < 1) := by omega
    have hb : i - 1 < 10 := by omega
    have hc : ¬(21 + (i - 1) < 7) := by omega
    have hd : ¬(21 + (i - 1) - 7 < 5) := by omega
    have he : ¬(21 + (i - 1) - 7 - 5 < 8) := by omega
    have hf : ¬(21 + (i - 1) - 7 - 5 - 8 < 1) := by omega
    have hg : 21 + (i - 1) - 7 - 5 - 8 - 1 < 10 := by omega
    have hh : 1 + (21 + (i - 1) - 7 - 5 - 8 - 1) = i := by omega
    simp [ha, hb, hc, hd, he, hf, hg, hh]
  · simp
  · have ha : ¬(i < 1) := by omega
    have hb : ¬(i - 1 < 10) := by omega
    have hc : ¬(i - 1 - 10 < 1) := by omega
    have hd : i - 1 - 10 - 1 < 8 := by omega
    have he : ¬(12 + (i - 1 - 10 - 1) < 7) := by omega
    have hf : ¬(12 + (i - 1 - 10 - 1) - 7 < 5) := by omega
    have hg : 12 + (i - 1 - 10 - 1) - 7 - 5 < 8 := by omega
    have hh : 12 + (12 + (i - 1 - 10 - 1) - 7 - 5) = i := by omega
    simp [ha, hb, hc, hd, he, hf, hg, hh]
  · simp

/-- Exact J-type `opcode` and `rd` decode roundtrip. -/
theorem decode_encodeJType_fields (rd : BitVec 5) (imm21 : BitVec 21) :
    decodeOpcode (encodeJType rd imm21) = OP_JAL ∧
    decodeRd (encodeJType rd imm21) = rd := by
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [decodeOpcode, encodeJType, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [decodeRd, encodeJType, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have h1 : ¬(7 + i < 7) := by omega
    have h3 : 7 + i - 7 = i := by omega
    simp [hi, h1, h3]

/-- Every even integer `off ∈ [-1048576, 1048574]` converts to a 21-bit `BitVec`
    whose bit 0 is `false` and whose signed integer value (`toInt`) is `off`. -/
theorem ofInt21_of_inJTypeOffset (off : Int) (hoff : inJTypeOffset off) :
    (BitVec.ofInt 21 off).getLsbD 0 = false ∧
    (BitVec.ofInt 21 off).toInt = off := by
  unfold inJTypeOffset J_OFF_MIN J_OFF_MAX at hoff
  refine ⟨?_, ?_⟩
  · rw [BitVec.getLsbD_eq_getElem (by omega)]
    simp only [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, BitVec.toNat_ofInt]
    have hpow : (2 ^ 21 : Nat) = 2097152 := by decide
    rw [hpow]
    have heven : (off % (2097152 : Int)).toNat % 2 = 0 := by omega
    simp [heven]
  · rw [BitVec.toInt_ofInt, bmod_eq_ite]
    have hpow : (2 ^ 21 : Nat) = 2097152 := by decide
    rw [hpow]
    split <;> omega

/-- Sign-extending `BitVec.ofInt 21 off` to 64 bits equals `BitVec.ofInt 64 off`
    for every `off ∈ [-1048576, 1048574]`. -/
theorem signExtend64_ofInt21 (off : Int) (hoff : inJTypeOffset off) :
    BitVec.signExtend 64 (BitVec.ofInt 21 off) = BitVec.ofInt 64 off := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega)]
  have ⟨_, h21⟩ := ofInt21_of_inJTypeOffset off hoff
  rw [h21]
  unfold inJTypeOffset J_OFF_MIN J_OFF_MAX at hoff
  rw [BitVec.toInt_ofInt, bmod_eq_ite]
  have hpow : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [hpow]
  split <;> omega

/-! ============================================================================
    Part 5: RV64 Long Branch Relaxation (`b!cc +8; j target` ≡ `bcc target`)
    ============================================================================ -/

/-- Architectural semantics of an idealized (arbitrary-range) conditional branch
    `bcc rs1, rs2, target` with explicit `fallthrough` address:
    sets `pc := if cc.eval (s.readReg rs1) (s.readReg rs2) then target else fallthrough`,
    leaving all 32 GPRs and memory untouched. -/
def execIdealBcc (s : Rv64State) (cc : RvBcc) (rs1 rs2 : BitVec 5)
    (target fallthrough : BitVec 64) : Rv64State :=
  { s with pc := if cc.eval (s.readReg rs1) (s.readReg rs2) then target else fallthrough }

/-- Execute one decoded RV64 B-type branch word `w` at `s.pc`. -/
def stepBType (s : Rv64State) (w : BitVec 32) : Rv64State :=
  let v1 := s.readReg (decodeRs1 w)
  let v2 := s.readReg (decodeRs2 w)
  let disp := BitVec.signExtend 64 (decodeBTypeImm w)
  match decodeBccFunct3 (decodeFunct3 w) with
  | some cc =>
    { s with pc := if cc.eval v1 v2 then s.pc + disp else s.pc + 4#64 }
  | none => s

/-- Execute one decoded RV64 J-type `JAL` word `w` at `s.pc`:
    writes `s.pc + 4` to `rd` (no-op when `rd = x0`) and sets `pc := s.pc + sext(imm21)`. -/
def stepJType (s : Rv64State) (w : BitVec 32) : Rv64State :=
  let disp := BitVec.signExtend 64 (decodeJTypeImm w)
  let s' := s.writeReg (decodeRd w) (s.pc + 4#64)
  { s' with pc := s.pc + disp }

/-- Execute the 2-instruction relaxed long-branch sequence `[w_bcc_inv, w_jal]` starting at `s.pc`:
    - First executes `w_bcc_inv` (`b!cc rs1, rs2, +8`) at `s.pc`.
    - If `b!cc` was NOT taken (`pc` advanced to `s.pc + 4`), executes `w_jal` (`jal x0, j_off`)
      at `s.pc + 4`.
    - If `b!cc` WAS taken (`pc` jumped directly to `s.pc + 8`), stops at the fallthrough `s.pc + 8`. -/
def execRelaxedLongBranch (s : Rv64State) (w_bcc_inv w_jal : BitVec 32) : Rv64State :=
  let s1 := stepBType s w_bcc_inv
  if s1.pc = s.pc + 4#64 then
    stepJType s1 w_jal
  else
    s1

/-- **Master Theorem 3 (J-Offset Formulation): `b!cc +8; j target` ≡ `bcc target`**:
    For EVERY RV64 state `s`, ALL six branch conditions `cc : RvBcc`, ALL register pairs
    `rs1 rs2 : BitVec 5`, and ALL signed 21-bit even jump offsets `j_off ∈ [-1048576, 1048574]`
    (specifically including every long branch `|j_off| > 4094` unreachable by B-type),
    executing the encoded 2-instruction machine sequence
      `b!cc rs1, rs2, +8`   (at `s.pc`)
      `jal  x0, j_off`      (at `s.pc + 4`)
    produces the **exact** same architectural state `(regs, pc, mem)` as the idealized
    conditional branch `bcc rs1, rs2, target` with `target = (s.pc + 4) + j_off` and
    `fallthrough = s.pc + 8`. -/
theorem rv64_long_branch_relax_sound (s : Rv64State) (cc : RvBcc) (rs1 rs2 : BitVec 5)
    (j_off : Int) (hj : inJTypeOffset j_off) :
    let w_bcc_inv := encodeBType cc.invert rs1 rs2 8#13
    let w_jal     := encodeJType 0#5 (BitVec.ofInt 21 j_off)
    let target    := (s.pc + 4#64) + BitVec.ofInt 64 j_off
    let fallthru  := s.pc + 8#64
    execRelaxedLongBranch s w_bcc_inv w_jal = execIdealBcc s cc rs1 rs2 target fallthru := by
  dsimp only
  have ⟨_, hf3, hrs1, hrs2⟩ := decode_encodeBType_fields cc.invert rs1 rs2 8#13
  have hb_imm : decodeBTypeImm (encodeBType cc.invert rs1 rs2 8#13) = 8#13 :=
    decodeBTypeImm_encodeBType cc.invert rs1 rs2 8#13 (by decide)
  have ⟨heven21, _⟩ := ofInt21_of_inJTypeOffset j_off hj
  have ⟨_, hrd_j⟩ := decode_encodeJType_fields 0#5 (BitVec.ofInt 21 j_off)
  have hj_imm : decodeJTypeImm (encodeJType 0#5 (BitVec.ofInt 21 j_off)) = BitVec.ofInt 21 j_off :=
    decodeJTypeImm_encodeJType 0#5 (BitVec.ofInt 21 j_off) heven21
  have hsext8 : BitVec.signExtend 64 8#13 = 8#64 := by decide
  have hsext_j : BitVec.signExtend 64 (BitVec.ofInt 21 j_off) = BitVec.ofInt 64 j_off :=
    signExtend64_ofInt21 j_off hj
  have hne48 : s.pc + 8#64 ≠ s.pc + 4#64 := by bv_omega
  unfold execRelaxedLongBranch execIdealBcc stepBType stepJType
  rw [hf3, hrs1, hrs2, hb_imm, decodeBccFunct3_roundtrip, hsext8]
  dsimp only
  rw [RvBcc.eval_invert]
  cases hcond : cc.eval (s.readReg rs1) (s.readReg rs2)
  · -- Branch NOT taken (`cc.eval = false`): `b!cc +8` IS taken -> jumps directly to `s.pc + 8`
    simp [hne48]
  · -- Branch TAKEN (`cc.eval = true`): `b!cc +8` falls through to `s.pc + 4`, then `jal x0, j_off` jumps to `target`
    simp [hrd_j, hj_imm, hsext_j, Rv64State.writeReg_x0]

/-- **PC0-Relative Offset Formulation**:
    When a branch at `pc0 = s.pc` targets `pc0 + off` where `off` is even and
    `off - 4 ∈ [-1048576, 1048574]` (i.e. `off ∈ [-1048572, 1048578]`, covering every
    long branch with `|off| > 4094` up to the 21-bit `jal` reach from `pc0 + 4`),
    setting `j_off = off - 4` hits `s.pc + BitVec.ofInt 64 off` bit-for-bit! -/
theorem rv64_long_branch_relax_pc0_relative (s : Rv64State) (cc : RvBcc) (rs1 rs2 : BitVec 5)
    (off : Int) (hoff : inJTypeOffset (off - 4)) :
    let w_bcc_inv := encodeBType cc.invert rs1 rs2 8#13
    let w_jal     := encodeJType 0#5 (BitVec.ofInt 21 (off - 4))
    let target    := s.pc + BitVec.ofInt 64 off
    let fallthru  := s.pc + 8#64
    execRelaxedLongBranch s w_bcc_inv w_jal = execIdealBcc s cc rs1 rs2 target fallthru := by
  dsimp only
  have hmain := rv64_long_branch_relax_sound s cc rs1 rs2 (off - 4) hoff
  dsimp only at hmain
  have htarget : (s.pc + 4#64) + BitVec.ofInt 64 (off - 4) = s.pc + BitVec.ofInt 64 off := by
    have h4 : (4#64 : BitVec 64) + BitVec.ofInt 64 (off - 4) = BitVec.ofInt 64 off := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
      have hpow : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
      rw [hpow]
      omega
    rw [BitVec.add_assoc, h4]
  rw [htarget] at hmain
  exact hmain

/-- Specifically for EVERY long branch offset `j_off ∈ [-1048576, 1048574]` with
    `|j_off| > 4094` (even), `b!cc +8; j target` IS valid and semantically exact. -/
theorem rv64_long_branch_covers_beyond_btype (s : Rv64State) (cc : RvBcc) (rs1 rs2 : BitVec 5)
    (j_off : Int) (hmin : J_OFF_MIN ≤ j_off) (hmax : j_off ≤ J_OFF_MAX)
    (heven : j_off % 2 = 0) (_hlong : j_off < -4094 ∨ j_off > 4094) :
    let w_bcc_inv := encodeBType cc.invert rs1 rs2 8#13
    let w_jal     := encodeJType 0#5 (BitVec.ofInt 21 j_off)
    let target    := (s.pc + 4#64) + BitVec.ofInt 64 j_off
    let fallthru  := s.pc + 8#64
    execRelaxedLongBranch s w_bcc_inv w_jal = execIdealBcc s cc rs1 rs2 target fallthru := by
  exact rv64_long_branch_relax_sound s cc rs1 rs2 j_off ⟨hmin, hmax, heven⟩

/-- Corollary: `b!cc +8; j target` preserves all 32 GPRs (including `ra`/`x1`) and memory. -/
theorem rv64_long_branch_preserves_regs_mem (s : Rv64State) (cc : RvBcc) (rs1 rs2 : BitVec 5)
    (j_off : Int) (hj : inJTypeOffset j_off) :
    let s' := execRelaxedLongBranch s
                (encodeBType cc.invert rs1 rs2 8#13)
                (encodeJType 0#5 (BitVec.ofInt 21 j_off))
    s'.regs = s.regs ∧ s'.mem = s.mem := by
  dsimp only
  have h := rv64_long_branch_relax_sound s cc rs1 rs2 j_off hj
  dsimp only at h
  rw [h]
  exact ⟨rfl, rfl⟩

/-! ============================================================================
    Part 6: Explicit Fail-Closed Negative-Control Counterexamples
    ============================================================================ -/

/-- Negative Control 1: 64-bit `addi` fails at the lower wrap-around boundary `0x7FFFF800`
    (`sext32 (hi << 12) + sext12 lo = 0x7FFFF800 - 2^32 = -2147485696 ≠ 2147481600`). -/
theorem neg_lui_addi_fails_at_7ffff800 :
    rv64Addi (rv64Lui (rv64SplitHi20 0x7FFFF800#32)) (rv64SplitLo12 0x7FFFF800#32) ≠
      BitVec.signExtend 64 0x7FFFF800#32 := by
  decide

/-- Negative Control 2: Omitting the `+ 0x800` carry (`hi = c >> 12`) fails at `c = 0x800`
    because `sext12(0x800) = -2048` instead of `+2048`. -/
theorem neg_missing_0x800_carry_fails :
    let c : BitVec 32 := 0x00000800#32
    let bad_hi : BitVec 20 := BitVec.extractLsb' 12 20 c
    let lo : BitVec 12 := rv64SplitLo12 c
    rv64Addiw (rv64Lui bad_hi) lo ≠ BitVec.signExtend 64 c := by
  decide

/-- Negative Control 3: Encoding an out-of-range branch offset `+4096` (`|off| > 4094`)
    directly into 13-bit B-type wraps silently to `-4096` (wrong direction!). -/
theorem neg_btype_4096_wraps_negative :
    (decodeBTypeImm (encodeBType .beq 1#5 2#5 (BitVec.ofInt 13 4096))).toInt = -4096 ∧
    ¬inBTypeOffset 4096 := by
  refine ⟨by decide, ?_⟩
  unfold inBTypeOffset B_OFF_MAX
  omega

/-- Negative Control 4: Using `b!cc +4; j target` instead of `b!cc +8; j target`
    is UNSOUND: when `bcc` is NOT taken, `b!cc +4` lands on `j target`, jumping to `target`
    instead of falling through to `pc + 8`! -/
theorem neg_branch_plus4_unsound :
    let s : Rv64State := { regs := fun _ => 0#64, pc := 0x1000#64, mem := fun _ => 0#8 }
    let w_bad := encodeBType RvBcc.bne.invert 1#5 2#5 4#13  -- `beq x1, x2, +4` (wrong!)
    let w_jal := encodeJType 0#5 (BitVec.ofInt 21 8192)
    let s_bad := execRelaxedLongBranch s w_bad w_jal
    let s_ref := execIdealBcc s .bne 1#5 2#5 (0x1004#64 + 8192#64) 0x1008#64
    s_bad.pc ≠ s_ref.pc := by
  decide

/-- Negative Control 5: Using `jal x1, target` (`rd = ra`) instead of `jal x0, target`
    clobbers the return address register `x1` when the branch is taken! -/
theorem neg_jal_ra_clobbers_x1 :
    let s : Rv64State := { regs := fun _ => 0xDEAD#64, pc := 0x1000#64, mem := fun _ => 0#8 }
    let w_bcc := encodeBType RvBcc.beq.invert 1#5 2#5 8#13  -- `bne x1, x2, +8`
    let w_jal_bad := encodeJType 1#5 (BitVec.ofInt 21 8192) -- `jal x1, 8192` (clobbers ra!)
    let s_bad := execRelaxedLongBranch s w_bcc w_jal_bad
    s_bad.readReg 1#5 ≠ s.readReg 1#5 := by
  decide

/-- Negative Control 6: A `pc0`-relative offset of `-1048576` requires `j_off = -1048580`,
    which is strictly below the J-type minimum `-1048576`. -/
theorem neg_pc0_min_underflows_jtype :
    ¬inJTypeOffset (-1048576 - 4) := by
  unfold inJTypeOffset J_OFF_MIN
  omega

/-! ============================================================================
    Part 7: Kernel-Checked Boundary Witnesses & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- Boundary witnesses for `lui + addiw` across all critical 32-bit values:
    `0`, `0x7FF`, `0x800`, `-1`, `-0x800`, `-0x801`, `0x7FFFF7FF`, `0x7FFFF800`,
    `0x7FFFFFFF`, `-2^31` (`0x80000000`). -/
theorem lui_addiw_boundary_witnesses :
    let check (c : BitVec 32) : Bool :=
      rv64Addiw (rv64Lui (rv64SplitHi20 c)) (rv64SplitLo12 c) == BitVec.signExtend 64 c
    check 0x00000000#32 = true ∧
    check 0x000007FF#32 = true ∧
    check 0x00000800#32 = true ∧
    check 0xFFFFFFFF#32 = true ∧
    check 0xFFFFF800#32 = true ∧
    check 0xFFFFF7FF#32 = true ∧
    check 0x7FFFF7FF#32 = true ∧
    check 0x7FFFF800#32 = true ∧
    check 0x7FFFFFFF#32 = true ∧
    check 0x80000000#32 = true := by
  decide

/-- Boundary witnesses for J-type encoding/decoding at `-1048576`, `-4096`, `4096`, `1048574`. -/
theorem jtype_boundary_witnesses :
    (decodeJTypeImm (encodeJType 0#5 (BitVec.ofInt 21 (-1048576)))).toInt = -1048576 ∧
    (decodeJTypeImm (encodeJType 0#5 (BitVec.ofInt 21 (-4096)))).toInt = -4096 ∧
    (decodeJTypeImm (encodeJType 0#5 (BitVec.ofInt 21 4096))).toInt = 4096 ∧
    (decodeJTypeImm (encodeJType 0#5 (BitVec.ofInt 21 1048574))).toInt = 1048574 := by
  decide

/--
info: 'ZedVerify.Rv64AddiwAndLongBranchSound.rv64_lui_addiw_sound_int' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64AddiwAndLongBranchSound.rv64_lui_addiw_sound_int

/--
info: 'ZedVerify.Rv64AddiwAndLongBranchSound.rv64_lui_addi_wrap_bug_int' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64AddiwAndLongBranchSound.rv64_lui_addi_wrap_bug_int

/--
info: 'ZedVerify.Rv64AddiwAndLongBranchSound.rv64_lui_addi_max_i32_produces_c_minus_2pow32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64AddiwAndLongBranchSound.rv64_lui_addi_max_i32_produces_c_minus_2pow32

/--
info: 'ZedVerify.Rv64AddiwAndLongBranchSound.rv64_lui_addiw_eq_signExtend64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64AddiwAndLongBranchSound.rv64_lui_addiw_eq_signExtend64

/--
info: 'ZedVerify.Rv64AddiwAndLongBranchSound.rv64_lui_addi_fails_at_7fffffff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64AddiwAndLongBranchSound.rv64_lui_addi_fails_at_7fffffff

/--
info: 'ZedVerify.Rv64AddiwAndLongBranchSound.rv64_exec_lui_addiw_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64AddiwAndLongBranchSound.rv64_exec_lui_addiw_sound

/--
info: 'ZedVerify.Rv64AddiwAndLongBranchSound.rv64_long_branch_relax_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64AddiwAndLongBranchSound.rv64_long_branch_relax_sound

/--
info: 'ZedVerify.Rv64AddiwAndLongBranchSound.rv64_long_branch_relax_pc0_relative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64AddiwAndLongBranchSound.rv64_long_branch_relax_pc0_relative

/--
info: 'ZedVerify.Rv64AddiwAndLongBranchSound.rv64_long_branch_covers_beyond_btype' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64AddiwAndLongBranchSound.rv64_long_branch_covers_beyond_btype

end ZedVerify.Rv64AddiwAndLongBranchSound
