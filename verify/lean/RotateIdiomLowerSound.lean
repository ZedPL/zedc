/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  32-Bit & 64-Bit Rotate Idiom Lowering to Native x86-64 `rol` / `ror`
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/RotateIdiomLowerSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `Lean.ofReduceBool`, zero `unsafe`, zero `implemented_by`,
  zero `extern`, zero `opaque`, zero `partial`) covering:

    Section 0 — Bit-Level Idiom Semantics & Architectural x86-64 `rol` / `ror` Semantics
      - General-width `W` rotate idioms (`OR`, commuted `OR`, `XOR`, `ADD`) with `& mask`
      - UB-free masked-count rotate idioms (`k % W`, `(W - k % W) % W`)
      - Misused arithmetic right shift (`sshiftRight` / `sar`) rotate idioms
      - Exact Intel SDM Vol. 2B x86-64 `rol r32/r64` & `ror r32/r64` semantics
        (including count masking mod 32/64 and 32-bit destination zero-extension to 64 bits)
      - Hardware x86-64 masked-shift `shl`/`shr` semantics (`k % 32` and `k % 64`)

    Part 1 — General-Width `W` Exact Bit-Level Equivalence (`0 < k < W`) & Algebraic Laws
      - `shift_disjoint_rol`, `shift_disjoint_ror` (disjoint bit supports)
      - `xor_eq_or_of_and_eq_zero` (XOR = OR on disjoint bit vectors)
      - `rolIdiomOr_eq_rotateLeft`, `rolIdiomOrComm_eq_rotateLeft`,
        `rolIdiomXor_eq_rotateLeft`, `rolIdiomAdd_eq_rotateLeft`
      - `rorIdiomOr_eq_rotateRight`, `rorIdiomOrComm_eq_rotateRight`,
        `rorIdiomXor_eq_rotateRight`, `rorIdiomAdd_eq_rotateRight`
      - `rolIdiomMasked_eq_rotateLeft`, `rorIdiomMasked_eq_rotateRight` (all `k : Nat`)
      - `arithRolIdiom_eq_of_msb_false`, `arithRorIdiom_eq_of_msb_false`
      - `rotateLeft_eq_rotateRight_sub`, `rotateRight_eq_rotateLeft_sub`,
        `rotateRight_rotateLeft_cancel`, `rotateLeft_rotateRight_cancel`,
        `rotateLeft_rotateLeft`, `rotateRight_rotateRight`

    Part 2 — Specialized 32-Bit & 64-Bit Soundness Theorems (Native x86-64 `rol` / `ror`)
      - `rol32_idiom_or_sound`, `rol32_idiom_or_comm_sound`, `rol32_idiom_xor_sound`,
        `rol32_idiom_add_sound`, `ror32_idiom_or_sound`, `ror32_idiom_or_comm_sound`,
        `ror32_idiom_xor_sound`, `ror32_idiom_add_sound`
      - `rol32_in_64_sound`, `ror32_in_64_sound` (32-bit idiom in 64-bit GPRs with `& 0xFFFFFFFF`
        equals 64-bit zero-extended x86-64 `rol r32` / `ror r32`)
      - `rol64_idiom_or_sound`, `rol64_idiom_or_comm_sound`, `rol64_idiom_xor_sound`,
        `rol64_idiom_add_sound`, `ror64_idiom_or_sound`, `ror64_idiom_or_comm_sound`,
        `ror64_idiom_xor_sound`, `ror64_idiom_add_sound`
      - `rol32_x86_shift_or_sound`, `rol64_x86_shift_or_sound`

    Part 3 — x86-64 Machine Model, RFLAGS Operational Semantics & Lowering Pass Soundness
      - 16-GPR `CpuState`, 5-flag `RFlags` (`cf`, `of`, `zf`, `sf`, `pf`), `FlagMask`, `StateEq`
      - Fail-closed `lowerRotateIdiom` pass with `0 < k < W` guard
      - `lowerRotateIdiom_regs_exact` (exact 16-GPR register file equality)
      - `lowerRotateIdiom_sound_when_flags_dead` (full observational equivalence)

    Part 4 — Explicit Fail-Closed Negative-Control Counterexamples (`¬ ...`)
      - Shift count `k >= W`: `k = 33`, `k = 65` (for `OR`), and `k = 32`, `k = 64`
        (for x86-64 masked-shift `ADD` and `XOR` idioms)
      - Arithmetic right shift (`sshiftRight` / `sar`) misused for 32-bit & 64-bit `rol`/`ror`
      - Unmasked 64-bit input leaking bit 32 into 32-bit rotate idiom
      - Missing `& 0xFFFFFFFF` output mask breaking 32-bit zero-extension in 64-bit GPR
      - Live `CF` / `ZF` flag clobber counterexamples
      - Fail-closed `lowerRotateIdiom` rejection for `k = 0` and `k >= W`

    Part 5 — Executable Kernel-Checked Witnesses (`decide`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/RotateIdiomLowerSound.lean
-/

namespace ZedVerify.RotateIdiomLowerSound

/-! ============================================================================
    Section 0: Bit-Level Idiom & Architectural x86-64 Operational Semantics
    ============================================================================ -/

/-- Full-width bitmask `(2^W - 1)` for a `W`-bit word. -/
def allOnesMask (W : Nat) : BitVec W :=
  BitVec.allOnes W

/-- 32-bit mask `0x00000000FFFFFFFF` in a 64-bit register. -/
def mask32 : BitVec 64 := 0x00000000FFFFFFFF#64

/-- 64-bit mask `0xFFFFFFFFFFFFFFFF` in a 64-bit register. -/
def mask64 : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64

/-- Canonical left-rotate idiom `((x << k) | (x >>> (W - k))) & mask`. -/
def rolIdiomOr {W : Nat} (x : BitVec W) (k : Nat) : BitVec W :=
  ((x <<< k) ||| (x >>> (W - k))) &&& allOnesMask W

/-- Commuted-OR left-rotate idiom `((x >>> (W - k)) | (x << k)) & mask`. -/
def rolIdiomOrComm {W : Nat} (x : BitVec W) (k : Nat) : BitVec W :=
  ((x >>> (W - k)) ||| (x <<< k)) &&& allOnesMask W

/-- XOR left-rotate idiom `((x << k) ^ (x >>> (W - k))) & mask`. -/
def rolIdiomXor {W : Nat} (x : BitVec W) (k : Nat) : BitVec W :=
  ((x <<< k) ^^^ (x >>> (W - k))) &&& allOnesMask W

/-- Additive left-rotate idiom `((x << k) + (x >>> (W - k))) & mask`. -/
def rolIdiomAdd {W : Nat} (x : BitVec W) (k : Nat) : BitVec W :=
  ((x <<< k) + (x >>> (W - k))) &&& allOnesMask W

/-- Canonical right-rotate idiom `((x >>> k) | (x << (W - k))) & mask`. -/
def rorIdiomOr {W : Nat} (x : BitVec W) (k : Nat) : BitVec W :=
  ((x >>> k) ||| (x <<< (W - k))) &&& allOnesMask W

/-- Commuted-OR right-rotate idiom `((x << (W - k)) | (x >>> k)) & mask`. -/
def rorIdiomOrComm {W : Nat} (x : BitVec W) (k : Nat) : BitVec W :=
  ((x <<< (W - k)) ||| (x >>> k)) &&& allOnesMask W

/-- XOR right-rotate idiom `((x >>> k) ^ (x << (W - k))) & mask`. -/
def rorIdiomXor {W : Nat} (x : BitVec W) (k : Nat) : BitVec W :=
  ((x >>> k) ^^^ (x <<< (W - k))) &&& allOnesMask W

/-- Additive right-rotate idiom `((x >>> k) + (x << (W - k))) & mask`. -/
def rorIdiomAdd {W : Nat} (x : BitVec W) (k : Nat) : BitVec W :=
  ((x >>> k) + (x <<< (W - k))) &&& allOnesMask W

/-- UB-free masked-count left-rotate idiom valid for all `k : Nat`. -/
def rolIdiomMasked {W : Nat} (x : BitVec W) (k : Nat) : BitVec W :=
  ((x <<< (k % W)) ||| (x >>> ((W - k % W) % W))) &&& allOnesMask W

/-- UB-free masked-count right-rotate idiom valid for all `k : Nat`. -/
def rorIdiomMasked {W : Nat} (x : BitVec W) (k : Nat) : BitVec W :=
  ((x >>> (k % W)) ||| (x <<< ((W - k % W) % W))) &&& allOnesMask W

/-- Misused arithmetic right-shift (`sar` / `sshiftRight`) left-rotate idiom. -/
def arithRolIdiom {W : Nat} (x : BitVec W) (k : Nat) : BitVec W :=
  ((x <<< k) ||| (x.sshiftRight (W - k))) &&& allOnesMask W

/-- Misused arithmetic right-shift (`sar` / `sshiftRight`) right-rotate idiom. -/
def arithRorIdiom {W : Nat} (x : BitVec W) (k : Nat) : BitVec W :=
  ((x.sshiftRight k) ||| (x <<< (W - k))) &&& allOnesMask W

/-- Native x86-64 32-bit `rol r32, imm8/cl` (count masked mod 32 per Intel SDM Vol. 2B). -/
def x86Rol32 (x : BitVec 32) (count : Nat) : BitVec 32 :=
  BitVec.rotateLeft x (count % 32)

/-- Native x86-64 32-bit `ror r32, imm8/cl` (count masked mod 32 per Intel SDM Vol. 2B). -/
def x86Ror32 (x : BitVec 32) (count : Nat) : BitVec 32 :=
  BitVec.rotateRight x (count % 32)

/-- Native x86-64 64-bit `rol r64, imm8/cl` (count masked mod 64 per Intel SDM Vol. 2B). -/
def x86Rol64 (x : BitVec 64) (count : Nat) : BitVec 64 :=
  BitVec.rotateLeft x (count % 64)

/-- Native x86-64 64-bit `ror r64, imm8/cl` (count masked mod 64 per Intel SDM Vol. 2B). -/
def x86Ror64 (x : BitVec 64) (count : Nat) : BitVec 64 :=
  BitVec.rotateRight x (count % 64)

/-- Architectural x86-64 32-bit `rol r32` writing to a 64-bit GPR (implicit zero-extension). -/
def x86Rol32Zext64 (x : BitVec 64) (count : Nat) : BitVec 64 :=
  (x86Rol32 (x.setWidth 32) count).zeroExtend 64

/-- Architectural x86-64 32-bit `ror r32` writing to a 64-bit GPR (implicit zero-extension). -/
def x86Ror32Zext64 (x : BitVec 64) (count : Nat) : BitVec 64 :=
  (x86Ror32 (x.setWidth 32) count).zeroExtend 64

/-- 32-bit left-rotate idiom evaluated inside a 64-bit register with input & output `& 0xFFFFFFFF`. -/
def rolIdiom32In64 (x : BitVec 64) (k : Nat) : BitVec 64 :=
  let x32 := x &&& mask32
  ((x32 <<< k) ||| (x32 >>> (32 - k))) &&& mask32

/-- 32-bit right-rotate idiom evaluated inside a 64-bit register with input & output `& 0xFFFFFFFF`. -/
def rorIdiom32In64 (x : BitVec 64) (k : Nat) : BitVec 64 :=
  let x32 := x &&& mask32
  ((x32 >>> k) ||| (x32 <<< (32 - k))) &&& mask32

/-- x86-64 hardware 32-bit `shl` (masks shift count mod 32). -/
def x86Shl32 (x : BitVec 32) (k : Nat) : BitVec 32 := x <<< (k % 32)

/-- x86-64 hardware 32-bit `shr` (masks shift count mod 32). -/
def x86Shr32 (x : BitVec 32) (k : Nat) : BitVec 32 := x >>> (k % 32)

/-- x86-64 hardware 64-bit `shl` (masks shift count mod 64). -/
def x86Shl64 (x : BitVec 64) (k : Nat) : BitVec 64 := x <<< (k % 64)

/-- x86-64 hardware 64-bit `shr` (masks shift count mod 64). -/
def x86Shr64 (x : BitVec 64) (k : Nat) : BitVec 64 := x >>> (k % 64)

/-- 32-bit `shl | shr` idiom using x86-64 masked-count shifts. -/
def x86ShiftOrRol32 (x : BitVec 32) (k : Nat) : BitVec 32 :=
  x86Shl32 x k ||| x86Shr32 x (32 - k)

/-- 32-bit `shl + shr` idiom using x86-64 masked-count shifts. -/
def x86ShiftAddRol32 (x : BitVec 32) (k : Nat) : BitVec 32 :=
  x86Shl32 x k + x86Shr32 x (32 - k)

/-- 32-bit `shl ^ shr` idiom using x86-64 masked-count shifts. -/
def x86ShiftXorRol32 (x : BitVec 32) (k : Nat) : BitVec 32 :=
  x86Shl32 x k ^^^ x86Shr32 x (32 - k)

/-- 64-bit `shl | shr` idiom using x86-64 masked-count shifts. -/
def x86ShiftOrRol64 (x : BitVec 64) (k : Nat) : BitVec 64 :=
  x86Shl64 x k ||| x86Shr64 x (64 - k)

/-- 64-bit `shl + shr` idiom using x86-64 masked-count shifts. -/
def x86ShiftAddRol64 (x : BitVec 64) (k : Nat) : BitVec 64 :=
  x86Shl64 x k + x86Shr64 x (64 - k)

/-- 64-bit `shl ^ shr` idiom using x86-64 masked-count shifts. -/
def x86ShiftXorRol64 (x : BitVec 64) (k : Nat) : BitVec 64 :=
  x86Shl64 x k ^^^ x86Shr64 x (64 - k)

/-! ============================================================================
    Part 1: General-Width `W` Exact Bit-Level Equivalence & Algebraic Laws
    ============================================================================ -/

/-- Masking a `W`-bit vector with `allOnesMask W` is the identity. -/
theorem and_allOnesMask {W : Nat} (x : BitVec W) :
    x &&& allOnesMask W = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [allOnesMask, hi]

/-- Bitwise XOR equals bitwise OR whenever the operands have disjoint bit supports. -/
theorem xor_eq_or_of_and_eq_zero {W : Nat} (x y : BitVec W) (h : x &&& y = 0#W) :
    x ^^^ y = x ||| y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbit : (x &&& y).getLsbD i = (0#W).getLsbD i := congrArg (fun v => v.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, Bool.and_eq_false_iff] at hbit
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or]
  rcases hbit with hx | hy
  · simp [hx]
  · simp [hy]

/-- For `0 < k < W`, `(x <<< k)` and `(x >>> (W - k))` have disjoint bit supports. -/
theorem shift_disjoint_rol {W : Nat} (x : BitVec W) (k : Nat) (_hk0 : 0 < k) (hkW : k < W) :
    (x <<< k) &&& (x >>> (W - k)) = 0#W := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_zero]
  by_cases hik : i < k
  · simp [hik]
  · have hge : W ≤ W - k + i := by omega
    have hfalse : x.getLsbD (W - k + i) = false := BitVec.getLsbD_of_ge x (W - k + i) hge
    simp [hfalse]

/-- For `0 < k < W`, `(x >>> k)` and `(x <<< (W - k))` have disjoint bit supports. -/
theorem shift_disjoint_ror {W : Nat} (x : BitVec W) (k : Nat) (_hk0 : 0 < k) (hkW : k < W) :
    (x >>> k) &&& (x <<< (W - k)) = 0#W := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_zero]
  by_cases hik : i < W - k
  · simp [hik]
  · have hge : W ≤ k + i := by omega
    have hfalse : x.getLsbD (k + i) = false := BitVec.getLsbD_of_ge x (k + i) hge
    simp [hfalse]

/-- Core general-width left-rotate equivalence: for `0 < k < W`,
    `((x <<< k) ||| (x >>> (W - k))) &&& mask = x.rotateLeft k`. -/
theorem rolIdiomOr_eq_rotateLeft {W : Nat} (x : BitVec W) (k : Nat)
    (_hk0 : 0 < k) (hkW : k < W) :
    rolIdiomOr x k = BitVec.rotateLeft x k := by
  rw [rolIdiomOr, and_allOnesMask]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmod : k % W = k := Nat.mod_eq_of_lt hkW
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_rotateLeft, hmod, hi, decide_true, Bool.true_and]
  by_cases hik : i < k
  · simp [hik]
  · have hge : W ≤ W - k + i := by omega
    have hfalse : x.getLsbD (W - k + i) = false := BitVec.getLsbD_of_ge x (W - k + i) hge
    simp [hik, hfalse]

/-- Commuted-OR general-width left-rotate equivalence. -/
theorem rolIdiomOrComm_eq_rotateLeft {W : Nat} (x : BitVec W) (k : Nat)
    (hk0 : 0 < k) (hkW : k < W) :
    rolIdiomOrComm x k = BitVec.rotateLeft x k := by
  have hcomm : rolIdiomOrComm x k = rolIdiomOr x k := by
    simp [rolIdiomOrComm, rolIdiomOr, BitVec.or_comm]
  rw [hcomm]
  exact rolIdiomOr_eq_rotateLeft x k hk0 hkW

/-- XOR general-width left-rotate equivalence (`0 < k < W`). -/
theorem rolIdiomXor_eq_rotateLeft {W : Nat} (x : BitVec W) (k : Nat)
    (hk0 : 0 < k) (hkW : k < W) :
    rolIdiomXor x k = BitVec.rotateLeft x k := by
  rw [rolIdiomXor, and_allOnesMask]
  rw [xor_eq_or_of_and_eq_zero _ _ (shift_disjoint_rol x k hk0 hkW)]
  rw [← and_allOnesMask ((x <<< k) ||| (x >>> (W - k)))]
  exact rolIdiomOr_eq_rotateLeft x k hk0 hkW

/-- Additive general-width left-rotate equivalence (`0 < k < W`). -/
theorem rolIdiomAdd_eq_rotateLeft {W : Nat} (x : BitVec W) (k : Nat)
    (hk0 : 0 < k) (hkW : k < W) :
    rolIdiomAdd x k = BitVec.rotateLeft x k := by
  rw [rolIdiomAdd, and_allOnesMask]
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ (shift_disjoint_rol x k hk0 hkW)]
  rw [← and_allOnesMask ((x <<< k) ||| (x >>> (W - k)))]
  exact rolIdiomOr_eq_rotateLeft x k hk0 hkW

/-- Core general-width right-rotate equivalence: for `0 < k < W`,
    `((x >>> k) ||| (x <<< (W - k))) &&& mask = x.rotateRight k`. -/
theorem rorIdiomOr_eq_rotateRight {W : Nat} (x : BitVec W) (k : Nat)
    (_hk0 : 0 < k) (hkW : k < W) :
    rorIdiomOr x k = BitVec.rotateRight x k := by
  rw [rorIdiomOr, and_allOnesMask]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmod : k % W = k := Nat.mod_eq_of_lt hkW
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_rotateRight, hmod, hi, decide_true, Bool.true_and]
  by_cases hik : i < W - k
  · simp [hik]
  · have hge : W ≤ k + i := by omega
    have hfalse : x.getLsbD (k + i) = false := BitVec.getLsbD_of_ge x (k + i) hge
    simp [hik, hfalse]

/-- Commuted-OR general-width right-rotate equivalence. -/
theorem rorIdiomOrComm_eq_rotateRight {W : Nat} (x : BitVec W) (k : Nat)
    (hk0 : 0 < k) (hkW : k < W) :
    rorIdiomOrComm x k = BitVec.rotateRight x k := by
  have hcomm : rorIdiomOrComm x k = rorIdiomOr x k := by
    simp [rorIdiomOrComm, rorIdiomOr, BitVec.or_comm]
  rw [hcomm]
  exact rorIdiomOr_eq_rotateRight x k hk0 hkW

/-- XOR general-width right-rotate equivalence (`0 < k < W`). -/
theorem rorIdiomXor_eq_rotateRight {W : Nat} (x : BitVec W) (k : Nat)
    (hk0 : 0 < k) (hkW : k < W) :
    rorIdiomXor x k = BitVec.rotateRight x k := by
  rw [rorIdiomXor, and_allOnesMask]
  rw [xor_eq_or_of_and_eq_zero _ _ (shift_disjoint_ror x k hk0 hkW)]
  rw [← and_allOnesMask ((x >>> k) ||| (x <<< (W - k)))]
  exact rorIdiomOr_eq_rotateRight x k hk0 hkW

/-- Additive general-width right-rotate equivalence (`0 < k < W`). -/
theorem rorIdiomAdd_eq_rotateRight {W : Nat} (x : BitVec W) (k : Nat)
    (hk0 : 0 < k) (hkW : k < W) :
    rorIdiomAdd x k = BitVec.rotateRight x k := by
  rw [rorIdiomAdd, and_allOnesMask]
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ (shift_disjoint_ror x k hk0 hkW)]
  rw [← and_allOnesMask ((x >>> k) ||| (x <<< (W - k)))]
  exact rorIdiomOr_eq_rotateRight x k hk0 hkW

/-- `rotateLeft` depends only on `k % W`. -/
theorem rotateLeft_mod {W : Nat} (x : BitVec W) (k : Nat) :
    BitVec.rotateLeft x (k % W) = BitVec.rotateLeft x k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  simp [BitVec.getLsbD_rotateLeft]

/-- `rotateRight` depends only on `k % W`. -/
theorem rotateRight_mod {W : Nat} (x : BitVec W) (k : Nat) :
    BitVec.rotateRight x (k % W) = BitVec.rotateRight x k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  simp [BitVec.getLsbD_rotateRight]

/-- Rotating left by `0` is the identity. -/
theorem rotateLeft_zero {W : Nat} (x : BitVec W) :
    BitVec.rotateLeft x 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

/-- Rotating right by `0` is the identity. -/
theorem rotateRight_zero {W : Nat} (x : BitVec W) :
    BitVec.rotateRight x 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hW : W = 0
  · omega
  · simp [hi]

/-- UB-free masked-count left-rotate idiom equals `rotateLeft x k` for ALL `k : Nat` (`W > 0`). -/
theorem rolIdiomMasked_eq_rotateLeft {W : Nat} (hW : 0 < W) (x : BitVec W) (k : Nat) :
    rolIdiomMasked x k = BitVec.rotateLeft x k := by
  rw [rolIdiomMasked, and_allOnesMask]
  by_cases h0 : k % W = 0
  · rw [h0]
    have hsub : (W - 0) % W = 0 := by simp
    rw [hsub, ← rotateLeft_mod, h0, rotateLeft_zero]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  · have hpos : 0 < k % W := Nat.pos_of_ne_zero h0
    have hlt : k % W < W := Nat.mod_lt k hW
    have hsublt : W - k % W < W := by omega
    rw [Nat.mod_eq_of_lt hsublt]
    rw [← and_allOnesMask ((x <<< (k % W)) ||| (x >>> (W - k % W)))]
    rw [← rotateLeft_mod]
    exact rolIdiomOr_eq_rotateLeft x (k % W) hpos hlt

/-- UB-free masked-count right-rotate idiom equals `rotateRight x k` for ALL `k : Nat` (`W > 0`). -/
theorem rorIdiomMasked_eq_rotateRight {W : Nat} (hW : 0 < W) (x : BitVec W) (k : Nat) :
    rorIdiomMasked x k = BitVec.rotateRight x k := by
  rw [rorIdiomMasked, and_allOnesMask]
  by_cases h0 : k % W = 0
  · rw [h0]
    have hsub : (W - 0) % W = 0 := by simp
    rw [hsub, ← rotateRight_mod, h0, rotateRight_zero]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  · have hpos : 0 < k % W := Nat.pos_of_ne_zero h0
    have hlt : k % W < W := Nat.mod_lt k hW
    have hsublt : W - k % W < W := by omega
    rw [Nat.mod_eq_of_lt hsublt]
    rw [← and_allOnesMask ((x >>> (k % W)) ||| (x <<< (W - k % W)))]
    rw [← rotateRight_mod]
    exact rorIdiomOr_eq_rotateRight x (k % W) hpos hlt

/-- Duality: left rotation by `k` equals right rotation by `W - k` for `0 < k < W`. -/
theorem rotateLeft_eq_rotateRight_sub {W : Nat} (x : BitVec W) (k : Nat)
    (hk0 : 0 < k) (hkW : k < W) :
    BitVec.rotateLeft x k = BitVec.rotateRight x (W - k) := by
  have hsub0 : 0 < W - k := by omega
  have hsubW : W - k < W := by omega
  rw [← rolIdiomOr_eq_rotateLeft x k hk0 hkW]
  rw [← rorIdiomOrComm_eq_rotateRight x (W - k) hsub0 hsubW]
  have hinv : W - (W - k) = k := by omega
  simp [rolIdiomOr, rorIdiomOrComm, hinv]

/-- Duality: right rotation by `k` equals left rotation by `W - k` for `0 < k < W`. -/
theorem rotateRight_eq_rotateLeft_sub {W : Nat} (x : BitVec W) (k : Nat)
    (hk0 : 0 < k) (hkW : k < W) :
    BitVec.rotateRight x k = BitVec.rotateLeft x (W - k) := by
  have hsub0 : 0 < W - k := by omega
  have hsubW : W - k < W := by omega
  have hinv : W - (W - k) = k := by omega
  rw [rotateLeft_eq_rotateRight_sub x (W - k) hsub0 hsubW, hinv]

/-- Round-trip inverse: `ror (rol x k) k = x` for all `k : Nat`. -/
theorem rotateRight_rotateLeft_cancel {W : Nat} (x : BitVec W) (k : Nat) :
    BitVec.rotateRight (BitVec.rotateLeft x k) k = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hW : 0 < W := by omega
  have hkm : k % W < W := Nat.mod_lt k hW
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft, hi, decide_true, Bool.true_and]
  by_cases h1 : i < W - k % W
  · have h2 : ¬ (k % W + i < k % W) := by omega
    have h3 : k % W + i < W := by omega
    have h4 : k % W + i - k % W = i := by omega
    simp [h1, h2, h3, h4]
  · have h2 : i - (W - k % W) < k % W := by omega
    have h3 : W - k % W + (i - (W - k % W)) = i := by omega
    simp [h1, h2, h3]

/-- Round-trip inverse: `rol (ror x k) k = x` for all `k : Nat`. -/
theorem rotateLeft_rotateRight_cancel {W : Nat} (x : BitVec W) (k : Nat) :
    BitVec.rotateLeft (BitVec.rotateRight x k) k = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hW : 0 < W := by omega
  have hkm : k % W < W := Nat.mod_lt k hW
  simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  by_cases h1 : i < k % W
  · have h2 : ¬ (W - k % W + i < W - k % W) := by omega
    have h3 : W - k % W + i < W := by omega
    have h4 : W - k % W + i - (W - k % W) = i := by omega
    simp [h1, h2, h3, h4]
  · have h2 : i - k % W < W - k % W := by omega
    have h3 : k % W + (i - k % W) = i := by omega
    simp [h1, h2, h3]

/-- Composition homomorphism for left rotations: `rol (rol x a) b = rol x ((a + b) % W)`. -/
theorem rotateLeft_rotateLeft {W : Nat} (x : BitVec W) (a b : Nat) :
    BitVec.rotateLeft (BitVec.rotateLeft x a) b = BitVec.rotateLeft x ((a + b) % W) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hW : 0 < W := by omega
  have ham : a % W < W := Nat.mod_lt a hW
  have hbm : b % W < W := Nat.mod_lt b hW
  have habm : (a + b) % W = (a % W + b % W) % W := Nat.add_mod a b W
  simp only [BitVec.getLsbD_rotateLeft, Nat.mod_mod, hi, decide_true, Bool.true_and]
  by_cases hsum : a % W + b % W < W
  · have hab : (a + b) % W = a % W + b % W := by
      rw [habm, Nat.mod_eq_of_lt hsum]
    rw [hab]
    by_cases h1 : i < b % W
    · have h2 : ¬ (W - b % W + i < a % W) := by omega
      have h3 : W - b % W + i < W := by omega
      have h4 : i < a % W + b % W := by omega
      have h5 : W - b % W + i - a % W = W - (a % W + b % W) + i := by omega
      simp [h1, h2, h3, h4, h5]
    · by_cases h2 : i - b % W < a % W
      · have h3 : i < a % W + b % W := by omega
        have h4 : W - a % W + (i - b % W) = W - (a % W + b % W) + i := by omega
        simp [h1, h2, h3, h4]
      · have h3 : ¬ (i < a % W + b % W) := by omega
        have h4 : i - b % W < W := by omega
        have h5 : i - b % W - a % W = i - (a % W + b % W) := by omega
        simp [h1, h2, h3, h4, h5]
  · have hge : W ≤ a % W + b % W := by omega
    have hlt2 : a % W + b % W - W < W := by omega
    have hab : (a + b) % W = a % W + b % W - W := by
      rw [habm]
      conv => lhs; rw [show a % W + b % W = W + (a % W + b % W - W) by omega]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
    rw [hab]
    by_cases h1 : i < b % W
    · by_cases h2 : W - b % W + i < a % W
      · have h3 : i < a % W + b % W - W := by omega
        have h4 : W - a % W + (W - b % W + i) = W - (a % W + b % W - W) + i := by omega
        simp [h1, h2, h3, h4]
      · have h3 : ¬ (i < a % W + b % W - W) := by omega
        have h4 : W - b % W + i < W := by omega
        have h5 : W - b % W + i - a % W = i - (a % W + b % W - W) := by omega
        simp [h1, h2, h3, h4, h5]
    · have h2 : i - b % W < a % W := by omega
      have h3 : ¬ (i < a % W + b % W - W) := by omega
      have h4 : W - a % W + (i - b % W) = i - (a % W + b % W - W) := by omega
      simp [h1, h2, h3, h4]

/-- Composition homomorphism for right rotations: `ror (ror x a) b = ror x ((a + b) % W)`. -/
theorem rotateRight_rotateRight {W : Nat} (x : BitVec W) (a b : Nat) :
    BitVec.rotateRight (BitVec.rotateRight x a) b = BitVec.rotateRight x ((a + b) % W) := by
  have h1 : BitVec.rotateLeft (BitVec.rotateRight (BitVec.rotateRight x a) b) ((a + b) % W) = x := by
    have hcomm : (a + b) % W = (b + a) % W := by rw [Nat.add_comm]
    rw [hcomm, ← rotateLeft_rotateLeft]
    rw [rotateLeft_rotateRight_cancel, rotateLeft_rotateRight_cancel]
  calc
    BitVec.rotateRight (BitVec.rotateRight x a) b
        = BitVec.rotateRight (BitVec.rotateLeft (BitVec.rotateRight (BitVec.rotateRight x a) b)
            ((a + b) % W)) ((a + b) % W) := by
              rw [rotateRight_rotateLeft_cancel]
    _ = BitVec.rotateRight x ((a + b) % W) := by
              rw [h1]

/-- Sufficient condition: arithmetic right shift agrees with logical left-rotate when `x.msb = false`. -/
theorem arithRolIdiom_eq_of_msb_false {W : Nat} (x : BitVec W) (k : Nat)
    (hk0 : 0 < k) (hkW : k < W) (hmsb : x.msb = false) :
    arithRolIdiom x k = BitVec.rotateLeft x k := by
  have hs : x.sshiftRight (W - k) = x >>> (W - k) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hnotge : ¬ (W ≤ i) := by omega
    simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ushiftRight, hnotge,
      decide_false, Bool.not_false, Bool.true_and, hmsb]
    by_cases hlt : W - k + i < W
    · simp [hlt]
    · have hge : W ≤ W - k + i := by omega
      simp [hlt, BitVec.getLsbD_of_ge x (W - k + i) hge]
  simp only [arithRolIdiom, hs]
  exact rolIdiomOr_eq_rotateLeft x k hk0 hkW

/-- Sufficient condition: arithmetic right shift agrees with logical right-rotate when `x.msb = false`. -/
theorem arithRorIdiom_eq_of_msb_false {W : Nat} (x : BitVec W) (k : Nat)
    (hk0 : 0 < k) (hkW : k < W) (hmsb : x.msb = false) :
    arithRorIdiom x k = BitVec.rotateRight x k := by
  have hs : x.sshiftRight k = x >>> k := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hnotge : ¬ (W ≤ i) := by omega
    simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ushiftRight, hnotge,
      decide_false, Bool.not_false, Bool.true_and, hmsb]
    by_cases hlt : k + i < W
    · simp [hlt]
    · have hge : W ≤ k + i := by omega
      simp [hlt, BitVec.getLsbD_of_ge x (k + i) hge]
  simp only [arithRorIdiom, hs]
  exact rorIdiomOr_eq_rotateRight x k hk0 hkW

/-! ============================================================================
    Part 2: Specialized 32-Bit & 64-Bit Soundness Theorems (x86-64 `rol`/`ror`)
    ============================================================================ -/

/-- 32-bit OR left-rotate idiom equals native x86-64 `rol r32, k` for `0 < k < 32`. -/
theorem rol32_idiom_or_sound (x : BitVec 32) (k : Nat) (hk0 : 0 < k) (hk32 : k < 32) :
    rolIdiomOr x k = x86Rol32 x k := by
  rw [x86Rol32, Nat.mod_eq_of_lt hk32]
  exact rolIdiomOr_eq_rotateLeft x k hk0 hk32

/-- 32-bit commuted-OR left-rotate idiom equals native x86-64 `rol r32, k` for `0 < k < 32`. -/
theorem rol32_idiom_or_comm_sound (x : BitVec 32) (k : Nat) (hk0 : 0 < k) (hk32 : k < 32) :
    rolIdiomOrComm x k = x86Rol32 x k := by
  rw [x86Rol32, Nat.mod_eq_of_lt hk32]
  exact rolIdiomOrComm_eq_rotateLeft x k hk0 hk32

/-- 32-bit XOR left-rotate idiom equals native x86-64 `rol r32, k` for `0 < k < 32`. -/
theorem rol32_idiom_xor_sound (x : BitVec 32) (k : Nat) (hk0 : 0 < k) (hk32 : k < 32) :
    rolIdiomXor x k = x86Rol32 x k := by
  rw [x86Rol32, Nat.mod_eq_of_lt hk32]
  exact rolIdiomXor_eq_rotateLeft x k hk0 hk32

/-- 32-bit ADD left-rotate idiom equals native x86-64 `rol r32, k` for `0 < k < 32`. -/
theorem rol32_idiom_add_sound (x : BitVec 32) (k : Nat) (hk0 : 0 < k) (hk32 : k < 32) :
    rolIdiomAdd x k = x86Rol32 x k := by
  rw [x86Rol32, Nat.mod_eq_of_lt hk32]
  exact rolIdiomAdd_eq_rotateLeft x k hk0 hk32

/-- 32-bit OR right-rotate idiom equals native x86-64 `ror r32, k` for `0 < k < 32`. -/
theorem ror32_idiom_or_sound (x : BitVec 32) (k : Nat) (hk0 : 0 < k) (hk32 : k < 32) :
    rorIdiomOr x k = x86Ror32 x k := by
  rw [x86Ror32, Nat.mod_eq_of_lt hk32]
  exact rorIdiomOr_eq_rotateRight x k hk0 hk32

/-- 32-bit commuted-OR right-rotate idiom equals native x86-64 `ror r32, k` for `0 < k < 32`. -/
theorem ror32_idiom_or_comm_sound (x : BitVec 32) (k : Nat) (hk0 : 0 < k) (hk32 : k < 32) :
    rorIdiomOrComm x k = x86Ror32 x k := by
  rw [x86Ror32, Nat.mod_eq_of_lt hk32]
  exact rorIdiomOrComm_eq_rotateRight x k hk0 hk32

/-- 32-bit XOR right-rotate idiom equals native x86-64 `ror r32, k` for `0 < k < 32`. -/
theorem ror32_idiom_xor_sound (x : BitVec 32) (k : Nat) (hk0 : 0 < k) (hk32 : k < 32) :
    rorIdiomXor x k = x86Ror32 x k := by
  rw [x86Ror32, Nat.mod_eq_of_lt hk32]
  exact rorIdiomXor_eq_rotateRight x k hk0 hk32

/-- 32-bit ADD right-rotate idiom equals native x86-64 `ror r32, k` for `0 < k < 32`. -/
theorem ror32_idiom_add_sound (x : BitVec 32) (k : Nat) (hk0 : 0 < k) (hk32 : k < 32) :
    rorIdiomAdd x k = x86Ror32 x k := by
  rw [x86Ror32, Nat.mod_eq_of_lt hk32]
  exact rorIdiomAdd_eq_rotateRight x k hk0 hk32

/-- 32-bit x86-64 masked-shift `shl | shr` idiom equals `x86Rol32` for `0 < k < 32`. -/
theorem rol32_x86_shift_or_sound (x : BitVec 32) (k : Nat) (hk0 : 0 < k) (hk32 : k < 32) :
    x86ShiftOrRol32 x k = x86Rol32 x k := by
  have h1 : k % 32 = k := Nat.mod_eq_of_lt hk32
  have h2 : (32 - k) % 32 = 32 - k := Nat.mod_eq_of_lt (by omega)
  simp only [x86ShiftOrRol32, x86Shl32, x86Shr32, h1, h2]
  rw [← and_allOnesMask ((x <<< k) ||| (x >>> (32 - k)))]
  exact rol32_idiom_or_sound x k hk0 hk32

/-- 32-bit masked-count left-rotate idiom equals `x86Rol32` for ALL `k : Nat`. -/
theorem rol32_idiom_masked_all_k (x : BitVec 32) (k : Nat) :
    rolIdiomMasked x k = x86Rol32 x k := by
  rw [rolIdiomMasked_eq_rotateLeft (by decide) x k, x86Rol32, rotateLeft_mod]

/-- 32-bit masked-count right-rotate idiom equals `x86Ror32` for ALL `k : Nat`. -/
theorem ror32_idiom_masked_all_k (x : BitVec 32) (k : Nat) :
    rorIdiomMasked x k = x86Ror32 x k := by
  rw [rorIdiomMasked_eq_rotateRight (by decide) x k, x86Ror32, rotateRight_mod]

/-- Helper: bit `i` of `mask32` is `decide (i < 32)`. -/
theorem getLsbD_mask32 (i : Nat) : mask32.getLsbD i = decide (i < 32) := by
  by_cases hi : i < 64
  · revert i
    decide
  · have hge : 64 ≤ i := by omega
    have hnot32 : ¬ (i < 32) := by omega
    rw [BitVec.getLsbD_of_ge mask32 i hge]
    simp [hnot32]

/-- 32-bit left-rotate idiom evaluated in 64-bit GPRs with `& 0xFFFFFFFF` input/output masks
    equals native x86-64 `rol r32, k` (with implicit 64-bit zero-extension) for `0 < k < 32`. -/
theorem rol32_in_64_sound (x : BitVec 64) (k : Nat) (hk0 : 0 < k) (hk32 : k < 32) :
    rolIdiom32In64 x k = x86Rol32Zext64 x k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmod : k % 32 = k := Nat.mod_eq_of_lt hk32
  simp only [rolIdiom32In64, x86Rol32Zext64, x86Rol32, BitVec.zeroExtend, hmod,
    BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_rotateLeft,
    BitVec.getLsbD_setWidth, getLsbD_mask32, hi, decide_true, Bool.true_and]
  by_cases hi32 : i < 32
  · by_cases hik : i < k
    · have hlt32 : 32 - k + i < 32 := by omega
      simp [hi32, hik, hlt32]
    · have hnot32 : ¬ (32 - k + i < 32) := by omega
      have hsub32 : i - k < 32 := by omega
      simp [hi32, hik, hnot32, hsub32]
  · have hnotk : ¬ (i < k) := by omega
    simp [hi32, hnotk]

/-- 32-bit right-rotate idiom evaluated in 64-bit GPRs with `& 0xFFFFFFFF` input/output masks
    equals native x86-64 `ror r32, k` (with implicit 64-bit zero-extension) for `0 < k < 32`. -/
theorem ror32_in_64_sound (x : BitVec 64) (k : Nat) (hk0 : 0 < k) (hk32 : k < 32) :
    rorIdiom32In64 x k = x86Ror32Zext64 x k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmod : k % 32 = k := Nat.mod_eq_of_lt hk32
  simp only [rorIdiom32In64, x86Ror32Zext64, x86Ror32, BitVec.zeroExtend, hmod,
    BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_rotateRight,
    BitVec.getLsbD_setWidth, getLsbD_mask32, hi, decide_true, Bool.true_and]
  by_cases hi32 : i < 32
  · by_cases hik : i < 32 - k
    · have hlt32 : k + i < 32 := by omega
      simp [hi32, hik, hlt32]
    · have hnot32 : ¬ (k + i < 32) := by omega
      have hsub32 : i - (32 - k) < 32 := by omega
      simp [hi32, hik, hnot32, hsub32]
  · have hnotk : ¬ (i < 32 - k) := by omega
    simp [hi32, hnotk]

/-- Upper 32 bits of `x86Rol32Zext64` are always zero. -/
theorem rol32_zext64_upper_zero (x : BitVec 64) (k : Nat) :
    (x86Rol32Zext64 x k) >>> 32 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  simp [x86Rol32Zext64, BitVec.zeroExtend, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]

/-- 64-bit OR left-rotate idiom equals native x86-64 `rol r64, k` for `0 < k < 64`. -/
theorem rol64_idiom_or_sound (x : BitVec 64) (k : Nat) (hk0 : 0 < k) (hk64 : k < 64) :
    rolIdiomOr x k = x86Rol64 x k := by
  rw [x86Rol64, Nat.mod_eq_of_lt hk64]
  exact rolIdiomOr_eq_rotateLeft x k hk0 hk64

/-- 64-bit commuted-OR left-rotate idiom equals native x86-64 `rol r64, k` for `0 < k < 64`. -/
theorem rol64_idiom_or_comm_sound (x : BitVec 64) (k : Nat) (hk0 : 0 < k) (hk64 : k < 64) :
    rolIdiomOrComm x k = x86Rol64 x k := by
  rw [x86Rol64, Nat.mod_eq_of_lt hk64]
  exact rolIdiomOrComm_eq_rotateLeft x k hk0 hk64

/-- 64-bit XOR left-rotate idiom equals native x86-64 `rol r64, k` for `0 < k < 64`. -/
theorem rol64_idiom_xor_sound (x : BitVec 64) (k : Nat) (hk0 : 0 < k) (hk64 : k < 64) :
    rolIdiomXor x k = x86Rol64 x k := by
  rw [x86Rol64, Nat.mod_eq_of_lt hk64]
  exact rolIdiomXor_eq_rotateLeft x k hk0 hk64

/-- 64-bit ADD left-rotate idiom equals native x86-64 `rol r64, k` for `0 < k < 64`. -/
theorem rol64_idiom_add_sound (x : BitVec 64) (k : Nat) (hk0 : 0 < k) (hk64 : k < 64) :
    rolIdiomAdd x k = x86Rol64 x k := by
  rw [x86Rol64, Nat.mod_eq_of_lt hk64]
  exact rolIdiomAdd_eq_rotateLeft x k hk0 hk64

/-- 64-bit OR right-rotate idiom equals native x86-64 `ror r64, k` for `0 < k < 64`. -/
theorem ror64_idiom_or_sound (x : BitVec 64) (k : Nat) (hk0 : 0 < k) (hk64 : k < 64) :
    rorIdiomOr x k = x86Ror64 x k := by
  rw [x86Ror64, Nat.mod_eq_of_lt hk64]
  exact rorIdiomOr_eq_rotateRight x k hk0 hk64

/-- 64-bit commuted-OR right-rotate idiom equals native x86-64 `ror r64, k` for `0 < k < 64`. -/
theorem ror64_idiom_or_comm_sound (x : BitVec 64) (k : Nat) (hk0 : 0 < k) (hk64 : k < 64) :
    rorIdiomOrComm x k = x86Ror64 x k := by
  rw [x86Ror64, Nat.mod_eq_of_lt hk64]
  exact rorIdiomOrComm_eq_rotateRight x k hk0 hk64

/-- 64-bit XOR right-rotate idiom equals native x86-64 `ror r64, k` for `0 < k < 64`. -/
theorem ror64_idiom_xor_sound (x : BitVec 64) (k : Nat) (hk0 : 0 < k) (hk64 : k < 64) :
    rorIdiomXor x k = x86Ror64 x k := by
  rw [x86Ror64, Nat.mod_eq_of_lt hk64]
  exact rorIdiomXor_eq_rotateRight x k hk0 hk64

/-- 64-bit ADD right-rotate idiom equals native x86-64 `ror r64, k` for `0 < k < 64`. -/
theorem ror64_idiom_add_sound (x : BitVec 64) (k : Nat) (hk0 : 0 < k) (hk64 : k < 64) :
    rorIdiomAdd x k = x86Ror64 x k := by
  rw [x86Ror64, Nat.mod_eq_of_lt hk64]
  exact rorIdiomAdd_eq_rotateRight x k hk0 hk64

/-- 64-bit x86-64 masked-shift `shl | shr` idiom equals `x86Rol64` for `0 < k < 64`. -/
theorem rol64_x86_shift_or_sound (x : BitVec 64) (k : Nat) (hk0 : 0 < k) (hk64 : k < 64) :
    x86ShiftOrRol64 x k = x86Rol64 x k := by
  have h1 : k % 64 = k := Nat.mod_eq_of_lt hk64
  have h2 : (64 - k) % 64 = 64 - k := Nat.mod_eq_of_lt (by omega)
  simp only [x86ShiftOrRol64, x86Shl64, x86Shr64, h1, h2]
  rw [← and_allOnesMask ((x <<< k) ||| (x >>> (64 - k)))]
  exact rol64_idiom_or_sound x k hk0 hk64

/-- 64-bit masked-count left-rotate idiom equals `x86Rol64` for ALL `k : Nat`. -/
theorem rol64_idiom_masked_all_k (x : BitVec 64) (k : Nat) :
    rolIdiomMasked x k = x86Rol64 x k := by
  rw [rolIdiomMasked_eq_rotateLeft (by decide) x k, x86Rol64, rotateLeft_mod]

/-- 64-bit masked-count right-rotate idiom equals `x86Ror64` for ALL `k : Nat`. -/
theorem ror64_idiom_masked_all_k (x : BitVec 64) (k : Nat) :
    rorIdiomMasked x k = x86Ror64 x k := by
  rw [rorIdiomMasked_eq_rotateRight (by decide) x k, x86Ror64, rotateRight_mod]

/-! ============================================================================
    Part 3: x86-64 Machine Model, RFLAGS Operational Semantics & Lowering Pass
    ============================================================================ -/

/-- Architectural x86-64 16 general-purpose registers (`RAX=0 .. R15=15`). -/
abbrev Reg := Fin 16

/-- 5-flag x86-64 RFLAGS subset relevant to shift/logic/rotate instructions. -/
structure RFlags where
  zf : Bool
  sf : Bool
  pf : Bool
  cf : Bool
  of : Bool
  deriving DecidableEq, Repr

/-- Per-flag liveness mask. -/
structure FlagMask where
  zf : Bool
  sf : Bool
  pf : Bool
  cf : Bool
  of : Bool
  deriving DecidableEq, Repr

def FlagMask.none : FlagMask :=
  { zf := false, sf := false, pf := false, cf := false, of := false }

def FlagMask.onlyCF : FlagMask :=
  { zf := false, sf := false, pf := false, cf := true, of := false }

def FlagMask.onlyZF : FlagMask :=
  { zf := true, sf := false, pf := false, cf := false, of := false }

/-- Architectural CPU state (16 64-bit GPRs + 5 RFLAGS bits). -/
structure CpuState where
  regs  : Reg → BitVec 64
  flags : RFlags

/-- Functional update of a single 64-bit GPR. -/
def CpuState.setReg (st : CpuState) (r : Reg) (v : BitVec 64) : CpuState :=
  { st with regs := fun r' => if r' = r then v else st.regs r' }

/-- Observational equivalence modulo dead flags. -/
def StateEq (fm : FlagMask) (s1 s2 : CpuState) : Prop :=
  (∀ r : Reg, s1.regs r = s2.regs r) ∧
  (fm.zf = true → s1.flags.zf = s2.flags.zf) ∧
  (fm.sf = true → s1.flags.sf = s2.flags.sf) ∧
  (fm.pf = true → s1.flags.pf = s2.flags.pf) ∧
  (fm.cf = true → s1.flags.cf = s2.flags.cf) ∧
  (fm.of = true → s1.flags.of = s2.flags.of)

/-- Low-byte even parity per Intel SDM Vol. 1 §3.4.3.1. -/
def parity8 (b : BitVec 8) : Bool :=
  !(b.getLsbD 0 ^^ b.getLsbD 1 ^^ b.getLsbD 2 ^^ b.getLsbD 3 ^^
    b.getLsbD 4 ^^ b.getLsbD 5 ^^ b.getLsbD 6 ^^ b.getLsbD 7)

/-- RFLAGS produced by a 64-bit bitwise `OR`/`XOR`/`AND` instruction. -/
def logicFlags64 (res : BitVec 64) : RFlags :=
  { zf := res == 0#64
    sf := res.msb
    pf := parity8 (res.setWidth 8)
    cf := false
    of := false }

/-- RFLAGS produced by a 32-bit bitwise `OR`/`XOR`/`AND` instruction. -/
def logicFlags32 (res : BitVec 32) : RFlags :=
  { zf := res == 0#32
    sf := res.msb
    pf := parity8 (res.setWidth 8)
    cf := false
    of := false }

/-- RFLAGS produced by native x86-64 `rol r64, imm` (Intel SDM Vol. 2B). -/
def rolFlags64 (old : RFlags) (res : BitVec 64) (count : Nat) : RFlags :=
  let c := count % 64
  if c == 0 then old
  else
    let newCf := res.getLsbD 0
    let newOf := if c == 1 then (res.msb ^^ newCf) else old.of
    { old with cf := newCf, of := newOf }

/-- RFLAGS produced by native x86-64 `ror r64, imm` (Intel SDM Vol. 2B). -/
def rorFlags64 (old : RFlags) (res : BitVec 64) (count : Nat) : RFlags :=
  let c := count % 64
  if c == 0 then old
  else
    let newCf := res.msb
    let newOf := if c == 1 then (res.msb ^^ res.getLsbD 62) else old.of
    { old with cf := newCf, of := newOf }

/-- RFLAGS produced by native x86-64 `rol r32, imm` (Intel SDM Vol. 2B). -/
def rolFlags32 (old : RFlags) (res : BitVec 32) (count : Nat) : RFlags :=
  let c := count % 32
  if c == 0 then old
  else
    let newCf := res.getLsbD 0
    let newOf := if c == 1 then (res.msb ^^ newCf) else old.of
    { old with cf := newCf, of := newOf }

/-- RFLAGS produced by native x86-64 `ror r32, imm` (Intel SDM Vol. 2B). -/
def rorFlags32 (old : RFlags) (res : BitVec 32) (count : Nat) : RFlags :=
  let c := count % 32
  if c == 0 then old
  else
    let newCf := res.msb
    let newOf := if c == 1 then (res.msb ^^ res.getLsbD 30) else old.of
    { old with cf := newCf, of := newOf }

/-- Rotation direction. -/
inductive RotDir where
  | left
  | right
  deriving DecidableEq, Repr

/-- Operand bit width (`32` or `64`). -/
inductive RotWidth where
  | w32
  | w64
  deriving DecidableEq, Repr

def RotWidth.bits : RotWidth → Nat
  | .w32 => 32
  | .w64 => 64

/-- Combining operator in the matched IR rotate idiom. -/
inductive CombineOp where
  | bOr
  | bOrComm
  | bXor
  | bAdd
  deriving DecidableEq, Repr

/-- Recognized IR rotate idiom node before x86-64 instruction selection. -/
structure RotateIdiomIR where
  dst   : Reg
  src   : Reg
  dir   : RotDir
  width : RotWidth
  op    : CombineOp
  k     : Nat
  deriving DecidableEq, Repr

/-- Lowered native x86-64 rotate instruction (with optional `mov dst, src` when `dst ≠ src`). -/
structure X64RotInst where
  dst   : Reg
  src   : Reg
  dir   : RotDir
  width : RotWidth
  imm   : Nat
  deriving DecidableEq, Repr

/-- Operational semantics of evaluating a `RotateIdiomIR` node on `CpuState`. -/
def evalRotateIdiomIR (st : CpuState) (ir : RotateIdiomIR) : CpuState :=
  let raw := st.regs ir.src
  match ir.width with
  | .w32 =>
      let x32 := raw.setWidth 32
      let res32 :=
        match ir.dir, ir.op with
        | .left,  .bOr     => rolIdiomOr x32 ir.k
        | .left,  .bOrComm => rolIdiomOrComm x32 ir.k
        | .left,  .bXor    => rolIdiomXor x32 ir.k
        | .left,  .bAdd    => rolIdiomAdd x32 ir.k
        | .right, .bOr     => rorIdiomOr x32 ir.k
        | .right, .bOrComm => rorIdiomOrComm x32 ir.k
        | .right, .bXor    => rorIdiomXor x32 ir.k
        | .right, .bAdd    => rorIdiomAdd x32 ir.k
      { (st.setReg ir.dst (res32.zeroExtend 64)) with flags := logicFlags32 res32 }
  | .w64 =>
      let res64 :=
        match ir.dir, ir.op with
        | .left,  .bOr     => rolIdiomOr raw ir.k
        | .left,  .bOrComm => rolIdiomOrComm raw ir.k
        | .left,  .bXor    => rolIdiomXor raw ir.k
        | .left,  .bAdd    => rolIdiomAdd raw ir.k
        | .right, .bOr     => rorIdiomOr raw ir.k
        | .right, .bOrComm => rorIdiomOrComm raw ir.k
        | .right, .bXor    => rorIdiomXor raw ir.k
        | .right, .bAdd    => rorIdiomAdd raw ir.k
      { (st.setReg ir.dst res64) with flags := logicFlags64 res64 }

/-- Operational semantics of executing a lowered native x86-64 `rol` / `ror` instruction. -/
def execX64Rot (st : CpuState) (inst : X64RotInst) : CpuState :=
  let raw := st.regs inst.src
  match inst.width with
  | .w32 =>
      let x32 := raw.setWidth 32
      let res32 :=
        match inst.dir with
        | .left  => x86Rol32 x32 inst.imm
        | .right => x86Ror32 x32 inst.imm
      let fl :=
        match inst.dir with
        | .left  => rolFlags32 st.flags res32 inst.imm
        | .right => rorFlags32 st.flags res32 inst.imm
      { (st.setReg inst.dst (res32.zeroExtend 64)) with flags := fl }
  | .w64 =>
      let res64 :=
        match inst.dir with
        | .left  => x86Rol64 raw inst.imm
        | .right => x86Ror64 raw inst.imm
      let fl :=
        match inst.dir with
        | .left  => rolFlags64 st.flags res64 inst.imm
        | .right => rorFlags64 st.flags res64 inst.imm
      { (st.setReg inst.dst res64) with flags := fl }

/-- Fail-closed compiler lowering pass: lowers `RotateIdiomIR` to native x86-64 `rol`/`ror`
    ONLY when `0 < k < W`. Out-of-range shift counts are rejected (`none`). -/
def lowerRotateIdiom (ir : RotateIdiomIR) : Option X64RotInst :=
  if 0 < ir.k && ir.k < ir.width.bits then
    some { dst := ir.dst, src := ir.src, dir := ir.dir, width := ir.width, imm := ir.k }
  else
    none

/-- Exact 16-GPR register file preservation for every lowered 32-bit or 64-bit rotate idiom. -/
theorem lowerRotateIdiom_regs_exact (st : CpuState) (ir : RotateIdiomIR) (inst : X64RotInst)
    (hlower : lowerRotateIdiom ir = some inst) :
    ∀ r : Reg, (evalRotateIdiomIR st ir).regs r = (execX64Rot st inst).regs r := by
  unfold lowerRotateIdiom at hlower
  split at hlower
  · rename_i hguard
    have hk0 : 0 < ir.k := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
      exact hguard.1
    have hkW : ir.k < ir.width.bits := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
      exact hguard.2
    injection hlower with hinst
    subst hinst
    intro r
    cases hw : ir.width <;> cases hd : ir.dir <;> cases ho : ir.op <;>
      simp only [evalRotateIdiomIR, execX64Rot, CpuState.setReg, hw, hd, ho] <;>
      simp only [RotWidth.bits, hw] at hkW
    · rw [rol32_idiom_or_sound _ _ hk0 hkW]
    · rw [rol32_idiom_or_comm_sound _ _ hk0 hkW]
    · rw [rol32_idiom_xor_sound _ _ hk0 hkW]
    · rw [rol32_idiom_add_sound _ _ hk0 hkW]
    · rw [ror32_idiom_or_sound _ _ hk0 hkW]
    · rw [ror32_idiom_or_comm_sound _ _ hk0 hkW]
    · rw [ror32_idiom_xor_sound _ _ hk0 hkW]
    · rw [ror32_idiom_add_sound _ _ hk0 hkW]
    · rw [rol64_idiom_or_sound _ _ hk0 hkW]
    · rw [rol64_idiom_or_comm_sound _ _ hk0 hkW]
    · rw [rol64_idiom_xor_sound _ _ hk0 hkW]
    · rw [rol64_idiom_add_sound _ _ hk0 hkW]
    · rw [ror64_idiom_or_sound _ _ hk0 hkW]
    · rw [ror64_idiom_or_comm_sound _ _ hk0 hkW]
    · rw [ror64_idiom_xor_sound _ _ hk0 hkW]
    · rw [ror64_idiom_add_sound _ _ hk0 hkW]
  · contradiction

/-- End-to-end lowering soundness theorem: when flags are dead (`FlagMask.none`),
    lowering `ir` via `lowerRotateIdiom` preserves full observable `CpuState`. -/
theorem lowerRotateIdiom_sound_when_flags_dead (st : CpuState) (ir : RotateIdiomIR)
    (inst : X64RotInst) (hlower : lowerRotateIdiom ir = some inst) :
    StateEq FlagMask.none (evalRotateIdiomIR st ir) (execX64Rot st inst) := by
  refine ⟨lowerRotateIdiom_regs_exact st ir inst hlower, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; simp [FlagMask.none] at h)

/-! ============================================================================
    Part 4: Explicit Fail-Closed Negative-Control Counterexamples (`¬ ...`)
    ============================================================================ -/

/-- Negative Control 1: For 32-bit left-rotate, dropping the `k < 32` guard fails at `k = 33`
    (`k >= 32`): `rolIdiomOr 1#32 33 = 1#32`, whereas `x86Rol32 1#32 33 = 2#32`. -/
theorem neg_ctrl_k_ge_32_rol32_fails :
    ¬ (∀ (x : BitVec 32) (k : Nat), 0 < k → rolIdiomOr x k = x86Rol32 x k) := by
  intro h
  have hbad := h 1#32 33 (by decide)
  have hne : rolIdiomOr 1#32 33 ≠ x86Rol32 1#32 33 := by decide
  exact hne hbad

/-- Negative Control 2: For 32-bit right-rotate, dropping `k < 32` fails at `k = 33`
    (`rorIdiomOr 2#32 33 = 2#32 ≠ 1#32 = x86Ror32 2#32 33`). -/
theorem neg_ctrl_k_ge_32_ror32_fails :
    ¬ (∀ (x : BitVec 32) (k : Nat), 0 < k → rorIdiomOr x k = x86Ror32 x k) := by
  intro h
  have hbad := h 2#32 33 (by decide)
  have hne : rorIdiomOr 2#32 33 ≠ x86Ror32 2#32 33 := by decide
  exact hne hbad

/-- Negative Control 3: For 64-bit left-rotate, dropping `k < 64` fails at `k = 65`
    (`rolIdiomOr 1#64 65 = 1#64 ≠ 2#64 = x86Rol64 1#64 65`). -/
theorem neg_ctrl_k_ge_64_rol64_fails :
    ¬ (∀ (x : BitVec 64) (k : Nat), 0 < k → rolIdiomOr x k = x86Rol64 x k) := by
  intro h
  have hbad := h 1#64 65 (by decide)
  have hne : rolIdiomOr 1#64 65 ≠ x86Rol64 1#64 65 := by decide
  exact hne hbad

/-- Negative Control 4: For 64-bit right-rotate, dropping `k < 64` fails at `k = 65`
    (`rorIdiomOr 2#64 65 = 2#64 ≠ 1#64 = x86Ror64 2#64 65`). -/
theorem neg_ctrl_k_ge_64_ror64_fails :
    ¬ (∀ (x : BitVec 64) (k : Nat), 0 < k → rorIdiomOr x k = x86Ror64 x k) := by
  intro h
  have hbad := h 2#64 65 (by decide)
  have hne : rorIdiomOr 2#64 65 ≠ x86Ror64 2#64 65 := by decide
  exact hne hbad

/-- Negative Control 5: At exact boundary `k = 32` (`k = W`), x86-64 masked-shift `shl + shr`
    computes `x + x = 2#32` instead of `x86Rol32 1#32 32 = 1#32`. -/
theorem neg_ctrl_k_eq_32_add_masked_shift_fails :
    ¬ (∀ (x : BitVec 32) (k : Nat), 0 < k → x86ShiftAddRol32 x k = x86Rol32 x k) := by
  intro h
  have hbad := h 1#32 32 (by decide)
  have hne : x86ShiftAddRol32 1#32 32 ≠ x86Rol32 1#32 32 := by decide
  exact hne hbad

/-- Negative Control 6: At exact boundary `k = 32` (`k = W`), x86-64 masked-shift `shl ^ shr`
    computes `x ^ x = 0#32` instead of `x86Rol32 1#32 32 = 1#32`. -/
theorem neg_ctrl_k_eq_32_xor_masked_shift_fails :
    ¬ (∀ (x : BitVec 32) (k : Nat), 0 < k → x86ShiftXorRol32 x k = x86Rol32 x k) := by
  intro h
  have hbad := h 1#32 32 (by decide)
  have hne : x86ShiftXorRol32 1#32 32 ≠ x86Rol32 1#32 32 := by decide
  exact hne hbad

/-- Negative Control 7: At exact boundary `k = 64` (`k = W`), x86-64 masked-shift `shl + shr`
    computes `2#64` instead of `x86Rol64 1#64 64 = 1#64`. -/
theorem neg_ctrl_k_eq_64_add_masked_shift_fails :
    ¬ (∀ (x : BitVec 64) (k : Nat), 0 < k → x86ShiftAddRol64 x k = x86Rol64 x k) := by
  intro h
  have hbad := h 1#64 64 (by decide)
  have hne : x86ShiftAddRol64 1#64 64 ≠ x86Rol64 1#64 64 := by decide
  exact hne hbad

/-- Negative Control 8: At exact boundary `k = 64` (`k = W`), x86-64 masked-shift `shl ^ shr`
    computes `0#64` instead of `x86Rol64 1#64 64 = 1#64`. -/
theorem neg_ctrl_k_eq_64_xor_masked_shift_fails :
    ¬ (∀ (x : BitVec 64) (k : Nat), 0 < k → x86ShiftXorRol64 x k = x86Rol64 x k) := by
  intro h
  have hbad := h 1#64 64 (by decide)
  have hne : x86ShiftXorRol64 1#64 64 ≠ x86Rol64 1#64 64 := by decide
  exact hne hbad

/-- Negative Control 9: Misusing arithmetic right shift (`sshiftRight` / `sar`) in 32-bit
    left-rotate fails for negative inputs (`0x80000000#32`, `k = 1` gives `0xFFFFFFFF#32 ≠ 1#32`). -/
theorem neg_ctrl_arith_shift_rol32_fails :
    ¬ (∀ (x : BitVec 32) (k : Nat), 0 < k → k < 32 → arithRolIdiom x k = x86Rol32 x k) := by
  intro h
  have hbad := h 0x80000000#32 1 (by decide) (by decide)
  have hne : arithRolIdiom 0x80000000#32 1 ≠ x86Rol32 0x80000000#32 1 := by decide
  exact hne hbad

/-- Negative Control 10: Misusing arithmetic right shift (`sshiftRight` / `sar`) in 32-bit
    right-rotate fails for negative inputs (`0x80000000#32`, `k = 1` gives `0xC0000000#32 ≠ 0x40000000#32`). -/
theorem neg_ctrl_arith_shift_ror32_fails :
    ¬ (∀ (x : BitVec 32) (k : Nat), 0 < k → k < 32 → arithRorIdiom x k = x86Ror32 x k) := by
  intro h
  have hbad := h 0x80000000#32 1 (by decide) (by decide)
  have hne : arithRorIdiom 0x80000000#32 1 ≠ x86Ror32 0x80000000#32 1 := by decide
  exact hne hbad

/-- Negative Control 11: Misusing arithmetic right shift (`sshiftRight` / `sar`) in 64-bit
    left-rotate fails for negative inputs (`0x8000000000000000#64`, `k = 1` gives `0xFFFFFFFFFFFFFFFF#64 ≠ 1#64`). -/
theorem neg_ctrl_arith_shift_rol64_fails :
    ¬ (∀ (x : BitVec 64) (k : Nat), 0 < k → k < 64 → arithRolIdiom x k = x86Rol64 x k) := by
  intro h
  have hbad := h 0x8000000000000000#64 1 (by decide) (by decide)
  have hne : arithRolIdiom 0x8000000000000000#64 1 ≠ x86Rol64 0x8000000000000000#64 1 := by decide
  exact hne hbad

/-- Negative Control 12: Misusing arithmetic right shift (`sshiftRight` / `sar`) in 64-bit
    right-rotate fails for negative inputs (`0x8000000000000000#64`, `k = 1` gives `0xC000000000000000#64 ≠ 0x4000000000000000#64`). -/
theorem neg_ctrl_arith_shift_ror64_fails :
    ¬ (∀ (x : BitVec 64) (k : Nat), 0 < k → k < 64 → arithRorIdiom x k = x86Ror64 x k) := by
  intro h
  have hbad := h 0x8000000000000000#64 1 (by decide) (by decide)
  have hne : arithRorIdiom 0x8000000000000000#64 1 ≠ x86Ror64 0x8000000000000000#64 1 := by decide
  exact hne hbad

/-- Negative Control 13: Omitting the input `& 0xFFFFFFFF` mask in a 64-bit register leaks
    bit 32 into the 32-bit left-rotate result (`x = 0x100000000#64`, `k = 1` gives `2#64 ≠ 0#64`). -/
theorem neg_ctrl_unmasked_64bit_input_for_rol32_fails :
    ¬ (∀ (x : BitVec 64) (k : Nat), 0 < k → k < 32 →
        (((x <<< k) ||| (x >>> (32 - k))) &&& mask32) = x86Rol32Zext64 x k) := by
  intro h
  have hbad := h 0x0000000100000000#64 1 (by decide) (by decide)
  have hne : (((0x0000000100000000#64 <<< 1) ||| (0x0000000100000000#64 >>> 31)) &&& mask32)
      ≠ x86Rol32Zext64 0x0000000100000000#64 1 := by decide
  exact hne hbad

/-- Negative Control 14: Omitting the output `& 0xFFFFFFFF` mask in a 64-bit register leaks
    shifted-out bit 31 into bit 32, violating 32-bit `rol r32` zero-extension. -/
theorem neg_ctrl_missing_output_mask32_fails :
    ¬ (∀ (x : BitVec 64) (k : Nat), 0 < k → k < 32 →
        (((x &&& mask32) <<< k) ||| ((x &&& mask32) >>> (32 - k))) = x86Rol32Zext64 x k) := by
  intro h
  have hbad := h 0x0000000080000000#64 1 (by decide) (by decide)
  have hne : (((0x0000000080000000#64 &&& mask32) <<< 1) |||
      ((0x0000000080000000#64 &&& mask32) >>> 31))
      ≠ x86Rol32Zext64 0x0000000080000000#64 1 := by decide
  exact hne hbad

/-- Negative Control 15: Lowering is unsound when `CF` is live: `OR` clears `CF := false`,
    whereas `rol r64, 1` on `0x8000000000000000#64` sets `CF := true`. -/
theorem neg_ctrl_lowering_unsound_when_cf_live :
    ¬ (∀ (st : CpuState) (ir : RotateIdiomIR) (inst : X64RotInst),
        lowerRotateIdiom ir = some inst →
        StateEq FlagMask.onlyCF (evalRotateIdiomIR st ir) (execX64Rot st inst)) := by
  intro h
  let st : CpuState := {
    regs  := fun _ => 0x8000000000000000#64
    flags := { zf := false, sf := false, pf := false, cf := false, of := false }
  }
  let ir : RotateIdiomIR := {
    dst := ⟨0, by decide⟩, src := ⟨0, by decide⟩,
    dir := .left, width := .w64, op := .bOr, k := 1
  }
  let inst : X64RotInst := {
    dst := ⟨0, by decide⟩, src := ⟨0, by decide⟩,
    dir := .left, width := .w64, imm := 1
  }
  have hlow : lowerRotateIdiom ir = some inst := rfl
  have heq := h st ir inst hlow
  have hcf := heq.2.2.2.2.1 rfl
  simp [evalRotateIdiomIR, execX64Rot, logicFlags64, rolFlags64, x86Rol64, st, ir, inst] at hcf

/-- Negative Control 16: Lowering is unsound when `ZF` is live: `OR` sets `ZF := false`
    on nonzero output, whereas `rol` preserves a pre-existing `ZF := true`. -/
theorem neg_ctrl_lowering_unsound_when_zf_live :
    ¬ (∀ (st : CpuState) (ir : RotateIdiomIR) (inst : X64RotInst),
        lowerRotateIdiom ir = some inst →
        StateEq FlagMask.onlyZF (evalRotateIdiomIR st ir) (execX64Rot st inst)) := by
  intro h
  let st : CpuState := {
    regs  := fun _ => 1#64
    flags := { zf := true, sf := false, pf := false, cf := false, of := false }
  }
  let ir : RotateIdiomIR := {
    dst := ⟨0, by decide⟩, src := ⟨0, by decide⟩,
    dir := .left, width := .w64, op := .bOr, k := 1
  }
  let inst : X64RotInst := {
    dst := ⟨0, by decide⟩, src := ⟨0, by decide⟩,
    dir := .left, width := .w64, imm := 1
  }
  have hlow : lowerRotateIdiom ir = some inst := rfl
  have heq := h st ir inst hlow
  have hzf := heq.2.1 rfl
  simp [evalRotateIdiomIR, execX64Rot, logicFlags64, rolFlags64, x86Rol64,
    rolIdiomOr, allOnesMask, st, ir, inst] at hzf

/-- Negative Control 17: Fail-closed `lowerRotateIdiom` rejects `k = 0` and all `k >= W`. -/
theorem neg_ctrl_lower_rejects_out_of_bounds_k (dst src : Reg) (dir : RotDir) (op : CombineOp) :
    lowerRotateIdiom { dst := dst, src := src, dir := dir, width := .w32, op := op, k := 0 } = none ∧
    lowerRotateIdiom { dst := dst, src := src, dir := dir, width := .w32, op := op, k := 32 } = none ∧
    lowerRotateIdiom { dst := dst, src := src, dir := dir, width := .w32, op := op, k := 33 } = none ∧
    lowerRotateIdiom { dst := dst, src := src, dir := dir, width := .w64, op := op, k := 0 } = none ∧
    lowerRotateIdiom { dst := dst, src := src, dir := dir, width := .w64, op := op, k := 64 } = none ∧
    lowerRotateIdiom { dst := dst, src := src, dir := dir, width := .w64, op := op, k := 65 } = none := by
  simp [lowerRotateIdiom, RotWidth.bits]

/-! ============================================================================
    Part 5: Executable Kernel-Checked Witnesses (`decide`)
    ============================================================================ -/

theorem witness_rol_ror_32_boundaries :
    rolIdiomOr 0x6a09e667#32 7  = x86Rol32 0x6a09e667#32 7  ∧
    rolIdiomXor 0x6a09e667#32 16 = x86Rol32 0x6a09e667#32 16 ∧
    rolIdiomAdd 0x6a09e667#32 31 = x86Rol32 0x6a09e667#32 31 ∧
    rorIdiomOr 0x80000001#32 1   = x86Ror32 0x80000001#32 1  ∧
    rorIdiomXor 0x80000001#32 13 = x86Ror32 0x80000001#32 13 ∧
    rorIdiomAdd 0x80000001#32 31 = x86Ror32 0x80000001#32 31 ∧
    rolIdiom32In64 0xDEADBEEF6a09e667#64 11 = x86Rol32Zext64 0xDEADBEEF6a09e667#64 11 ∧
    rorIdiom32In64 0xDEADBEEF80000001#64 19 = x86Ror32Zext64 0xDEADBEEF80000001#64 19 := by
  decide

theorem witness_rol_ror_64_boundaries :
    rolIdiomOr 0x736f6d6570736575#64 13 = x86Rol64 0x736f6d6570736575#64 13 ∧
    rolIdiomXor 0x736f6d6570736575#64 32 = x86Rol64 0x736f6d6570736575#64 32 ∧
    rolIdiomAdd 0x736f6d6570736575#64 63 = x86Rol64 0x736f6d6570736575#64 63 ∧
    rorIdiomOr 0x8000000000000001#64 1  = x86Ror64 0x8000000000000001#64 1  ∧
    rorIdiomXor 0x8000000000000001#64 17 = x86Ror64 0x8000000000000001#64 17 ∧
    rorIdiomAdd 0x8000000000000001#64 63 = x86Ror64 0x8000000000000001#64 63 ∧
    rolIdiomMasked 0x736f6d6570736575#64 0  = x86Rol64 0x736f6d6570736575#64 0 ∧
    rolIdiomMasked 0x736f6d6570736575#64 77 = x86Rol64 0x736f6d6570736575#64 77 := by
  decide

theorem witness_negative_controls_concrete :
    rolIdiomOr 1#32 33 = 1#32 ∧ x86Rol32 1#32 33 = 2#32 ∧
    rolIdiomOr 1#64 65 = 1#64 ∧ x86Rol64 1#64 65 = 2#64 ∧
    x86ShiftAddRol32 1#32 32 = 2#32 ∧ x86ShiftXorRol32 1#32 32 = 0#32 ∧
    arithRolIdiom 0x80000000#32 1 = 0xFFFFFFFF#32 ∧ x86Rol32 0x80000000#32 1 = 1#32 ∧
    arithRorIdiom 0x80000000#32 1 = 0xC0000000#32 ∧ x86Ror32 0x80000000#32 1 = 0x40000000#32 ∧
    arithRolIdiom 0x8000000000000000#64 1 = 0xFFFFFFFFFFFFFFFF#64 ∧
    x86Rol64 0x8000000000000000#64 1 = 1#64 ∧
    arithRorIdiom 0x8000000000000000#64 1 = 0xC000000000000000#64 ∧
    x86Ror64 0x8000000000000000#64 1 = 0x4000000000000000#64 := by
  decide

end ZedVerify.RotateIdiomLowerSound
