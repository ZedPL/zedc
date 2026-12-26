/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  RISC-V 64 `Zba` `sh1add`/`sh2add`/`sh3add` Address Scaling, `Zbb` Bitmanip Clamping,
  and RVV 1.0 Strip-Mined `vsetvli` Loop Equivalence for Arbitrary VL
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Rv64RvvZbaZbbVecSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`).

  Formally proves five pillars plus explicit fail-closed negative controls:

    Section 1 — RV64 Architectural Machine Model & `Zba` `sh1add`/`sh2add`/`sh3add`
      - 64-bit register file (`x0` hardwired to 0) and element-addressed memory model
      - Exact 64-bit modular equivalence:
          `sh1add idx base = base + idx * 2#64`
          `sh2add idx base = base + idx * 4#64`
          `sh3add idx base = base + idx * 8#64`
      - Exact `toNat` modular and no-wrap natural-number addressing identities
      - Additive pointer-advancement recurrence for strip-mined loops:
          `shNadd k (idx + vl) base = shNadd k vl (shNadd k idx base)`
      - Machine-level peephole fusion soundness:
          `[slli tmp, idx, k; add rd, base, tmp]` <=> `[sh{1,2,3}add rd, idx, base]`
          preserving all architectural registers outside dead temporary `tmp`
      - R-type 32-bit encoding/decoding roundtrip for `sh1add`/`sh2add`/`sh3add`

    Section 2 — `Zbb` Bitmanip Primitives (`minu`/`maxu`/`min`/`max`, `andn`/`orn`/`xnor`)
      - Exact `toNat` and `toInt` semantics for `minu`/`maxu`/`min`/`max`
      - `minu(avl, vlmax)` clamping bounds and positivity (hardware `vsetvli` saturation)
      - De Morgan identities for `andn`, `orn`, and `xnor`

    Section 3 — RVV 1.0 `vsetvli` Architectural Contract & Strip-Mining Partitioning
      - Arbitrary `VsetvliPolicy` (`vl 0 = 0`, `0 < avl → 1 ≤ vl avl ≤ avl`),
        covering both standard `min(avl, vlmax)` and dynamic microarchitectural VL
      - Well-founded `stripMineChunks` partition:
          `(stripMineChunks pol xs).flatten = xs`
          `((stripMineChunks pol xs).map List.length).sum = xs.length`
          every chunk is non-empty (`1 ≤ c.length`) and iteration count `≤ xs.length`

    Section 4 — RVV Strip-Mined `vsetvli` Loop Equivalence for Arbitrary VL
      - Elementwise unary map (`vle` + `vop.v` + `vse`): exact equivalence to `List.map`
      - Elementwise binary zip (`vle` + `vle` + `vop.vv` + `vse`) & AXPY: exact equivalence
        to `List.zipWith`
      - Strict-IEEE ordered reduction (`vfredosum.vs`) over ANY non-associative binary op
        `fadd`: exact equivalence to left-to-right `List.foldl` for arbitrary `VsetvliPolicy`
      - Dot-product (`vfmul.vv` + `vfredosum.vs`) equivalence to scalar fused-order fold
      - End-to-end pointer-advancing memory loop combining `vsetvli` strip-mining with
        `Zba` `sh{1,2,3}add` pointer advancement: exact final memory, frame preservation
        outside `[dstBase, dstBase + n * 2^k)`, and exact final `srcPtr`/`dstPtr`

    Section 5 — Explicit Fail-Closed Negative Controls (`¬ ...`)
      - `sh2add` vs `base + idx * 8` scale mismatch
      - `slli x0, idx, 3; add rd, base, x0` vs `sh3add` mismatch when `tmp = x0`
      - Signed `min` vs unsigned `minu` divergence on negative 64-bit values
      - Unordered tree reduction (`vfredusum.vs`) divergence on non-associative `fadd`
      - Overlapping `dst = src + 8` aliasing divergence between `VL = 2` and scalar `VL = 1`
      - Zero-VL policy progress violation

    Section 6 — Master Soundness Theorem

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Rv64RvvZbaZbbVecSound.lean
-/

namespace ZedVerify.Rv64RvvZbaZbbVecSound

/-! ============================================================================
    Section 1: RV64 Architectural Machine Model & Zba Address Scaling
    ============================================================================ -/

/-- Architectural RV64 general-purpose integer register (`x0`..`x31`). -/
abbrev Reg := Fin 32

/-- Zero register `x0`, hardwired to `0#64` in RV64I. -/
def x0 : Reg := ⟨0, by decide⟩

/-- Architectural RV64 integer register file. -/
abbrev RegFile := Reg → BitVec 64

/-- Read an architectural register (`x0` always reads `0#64`). -/
def readReg (rf : RegFile) (r : Reg) : BitVec 64 :=
  if r = x0 then 0#64 else rf r

/-- Write an architectural register (writes to `x0` are silently discarded). -/
def writeReg (rf : RegFile) (r : Reg) (v : BitVec 64) : RegFile :=
  if r = x0 then rf else fun r' => if r' = r then v else rf r'

theorem readReg_x0 (rf : RegFile) : readReg rf x0 = 0#64 := by
  simp [readReg]

theorem readReg_writeReg_same (rf : RegFile) (r : Reg) (v : BitVec 64) (hr : r ≠ x0) :
    readReg (writeReg rf r v) r = v := by
  simp [readReg, writeReg, hr]

theorem readReg_writeReg_other (rf : RegFile) (r r' : Reg) (v : BitVec 64) (hne : r' ≠ r) :
    readReg (writeReg rf r v) r' = readReg rf r' := by
  by_cases hr : r = x0
  · subst hr; simp [writeReg]
  · by_cases hr' : r' = x0
    · subst hr'; simp [readReg]
    · simp [readReg, writeReg, hr, hr', hne]

theorem writeReg_x0 (rf : RegFile) (v : BitVec 64) : writeReg rf x0 v = rf := by
  simp [writeReg]

/-- Parameterized RV64 `Zba` shift-and-add (`(rs1 <<< k) + rs2`, mod `2^64`). -/
def shNadd (k : Nat) (rs1 rs2 : BitVec 64) : BitVec 64 :=
  (rs1 <<< k) + rs2

/-- RV64 `Zba` `sh1add rd, rs1, rs2`: `(rs1 << 1) + rs2` (2-byte / 16-bit element scaling). -/
def sh1add (rs1 rs2 : BitVec 64) : BitVec 64 := shNadd 1 rs1 rs2

/-- RV64 `Zba` `sh2add rd, rs1, rs2`: `(rs1 << 2) + rs2` (4-byte / 32-bit element scaling). -/
def sh2add (rs1 rs2 : BitVec 64) : BitVec 64 := shNadd 2 rs1 rs2

/-- RV64 `Zba` `sh3add rd, rs1, rs2`: `(rs1 << 3) + rs2` (8-byte / 64-bit element scaling). -/
def sh3add (rs1 rs2 : BitVec 64) : BitVec 64 := shNadd 3 rs1 rs2

/-- Valid `Zba` shift amounts (`1`, `2`, `3`). -/
inductive ZbaScale where
  | sh1  -- 2-byte elements (i16 / u16 / f16)
  | sh2  -- 4-byte elements (i32 / u32 / f32)
  | sh3  -- 8-byte elements (i64 / u64 / f64 / ptr)
  deriving DecidableEq, Repr

/-- Shift amount `k ∈ {1, 2, 3}` for a `ZbaScale`. -/
def ZbaScale.shiftNat : ZbaScale → Nat
  | .sh1 => 1
  | .sh2 => 2
  | .sh3 => 3

/-- Element stride in bytes `2^k ∈ {2, 4, 8}` for a `ZbaScale`. -/
def ZbaScale.strideBytes (s : ZbaScale) : Nat :=
  2 ^ s.shiftNat

/-- Evaluate `sh{1,2,3}add` for a `ZbaScale`. -/
def ZbaScale.eval (s : ZbaScale) (idx base : BitVec 64) : BitVec 64 :=
  shNadd s.shiftNat idx base

/-- Left shift by `k` on 64-bit bitvectors equals multiplication by `2^k` mod `2^64`. -/
theorem bv64_shiftLeft_eq_mul_pow2 (x : BitVec 64) (k : Nat) :
    x <<< k = x * BitVec.ofNat 64 (2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.shiftLeft_eq, Nat.mul_mod_mod]

/-- General `shNadd` equals `base + idx * 2^k` in 64-bit modular arithmetic. -/
theorem shNadd_eq_add_mul_pow2 (k : Nat) (idx base : BitVec 64) :
    shNadd k idx base = base + idx * BitVec.ofNat 64 (2 ^ k) := by
  unfold shNadd
  rw [bv64_shiftLeft_eq_mul_pow2, BitVec.add_comm]

/-- `sh1add idx base = base + idx * 2#64` (2-byte addressing). -/
theorem sh1add_eq_add_mul2 (idx base : BitVec 64) :
    sh1add idx base = base + idx * 2#64 := by
  simpa [sh1add] using shNadd_eq_add_mul_pow2 1 idx base

/-- `sh2add idx base = base + idx * 4#64` (4-byte addressing). -/
theorem sh2add_eq_add_mul4 (idx base : BitVec 64) :
    sh2add idx base = base + idx * 4#64 := by
  simpa [sh2add] using shNadd_eq_add_mul_pow2 2 idx base

/-- `sh3add idx base = base + idx * 8#64` (8-byte addressing). -/
theorem sh3add_eq_add_mul8 (idx base : BitVec 64) :
    sh3add idx base = base + idx * 8#64 := by
  simpa [sh3add] using shNadd_eq_add_mul_pow2 3 idx base

/-- Unified `ZbaScale` equivalence to `base + idx * strideBytes`. -/
theorem zbaScale_eval_eq_add_mul (s : ZbaScale) (idx base : BitVec 64) :
    s.eval idx base = base + idx * BitVec.ofNat 64 s.strideBytes := by
  cases s <;> simp [ZbaScale.eval, ZbaScale.shiftNat, ZbaScale.strideBytes,
    shNadd_eq_add_mul_pow2]

/-- Exact `toNat` modular arithmetic form of `shNadd`. -/
theorem shNadd_toNat (k : Nat) (idx base : BitVec 64) :
    (shNadd k idx base).toNat = (base.toNat + idx.toNat * 2 ^ k) % 2 ^ 64 := by
  rw [shNadd_eq_add_mul_pow2]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mul_mod_mod, Nat.add_mod_mod]

theorem sh1add_toNat (idx base : BitVec 64) :
    (sh1add idx base).toNat = (base.toNat + idx.toNat * 2) % 2 ^ 64 := by
  simpa [sh1add] using shNadd_toNat 1 idx base

theorem sh2add_toNat (idx base : BitVec 64) :
    (sh2add idx base).toNat = (base.toNat + idx.toNat * 4) % 2 ^ 64 := by
  simpa [sh2add] using shNadd_toNat 2 idx base

theorem sh3add_toNat (idx base : BitVec 64) :
    (sh3add idx base).toNat = (base.toNat + idx.toNat * 8) % 2 ^ 64 := by
  simpa [sh3add] using shNadd_toNat 3 idx base

/-- Exact no-wrap natural-number addressing when `base + idx * 2^k < 2^64`. -/
theorem shNadd_toNat_no_wrap (k : Nat) (idx base : BitVec 64)
    (hbound : base.toNat + idx.toNat * 2 ^ k < 2 ^ 64) :
    (shNadd k idx base).toNat = base.toNat + idx.toNat * 2 ^ k := by
  rw [shNadd_toNat, Nat.mod_eq_of_lt hbound]

/-- Zero-index identity: `shNadd k 0 base = base`. -/
theorem shNadd_zero (k : Nat) (base : BitVec 64) :
    shNadd k 0#64 base = base := by
  rw [shNadd_eq_add_mul_pow2]
  simp

/-- Additive pointer-advancement recurrence (core lemma for RVV strip-mined pointer updates):
    advancing `base` by `idx` elements and then by `vl` elements equals advancing by `idx + vl`. -/
theorem shNadd_step (k : Nat) (idx vl base : BitVec 64) :
    shNadd k (idx + vl) base = shNadd k vl (shNadd k idx base) := by
  rw [shNadd_eq_add_mul_pow2, shNadd_eq_add_mul_pow2, shNadd_eq_add_mul_pow2]
  rw [BitVec.add_mul, BitVec.add_assoc]

theorem sh1add_step (idx vl base : BitVec 64) :
    sh1add (idx + vl) base = sh1add vl (sh1add idx base) :=
  shNadd_step 1 idx vl base

theorem sh2add_step (idx vl base : BitVec 64) :
    sh2add (idx + vl) base = sh2add vl (sh2add idx base) :=
  shNadd_step 2 idx vl base

theorem sh3add_step (idx vl base : BitVec 64) :
    sh3add (idx + vl) base = sh3add vl (sh3add idx base) :=
  shNadd_step 3 idx vl base

/-- Natural-number index composition for strip-mined pointer advancement. -/
theorem shNadd_ofNat_add (k a b : Nat) (base : BitVec 64) :
    shNadd k (BitVec.ofNat 64 (a + b)) base =
      shNadd k (BitVec.ofNat 64 b) (shNadd k (BitVec.ofNat 64 a) base) := by
  have hof : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 a + BitVec.ofNat 64 b := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [hof, shNadd_step]

/-- Alignment preservation: if `base` is `2^k`-aligned, `shNadd k idx base` stays `2^k`-aligned
    for `k ≤ 64`. -/
theorem shNadd_preserves_alignment (k : Nat) (hk : k ≤ 64) (idx base : BitVec 64)
    (halign : base.toNat % 2 ^ k = 0) :
    (shNadd k idx base).toNat % 2 ^ k = 0 := by
  rw [shNadd_toNat]
  have hdvd : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hk
  rw [Nat.mod_mod_of_dvd _ hdvd]
  rw [Nat.add_mod, halign, Nat.mul_mod_left]
  simp

/-! ### Machine-Level Zba Peephole Fusion (`slli tmp, idx, k; add rd, base, tmp` → `sh{1,2,3}add`) -/

/-- Minimal RV64I + Zba instruction subset for address-scaling fusion verification. -/
inductive RvAddrInst where
  | slli   (rd rs1 : Reg) (shamt : Nat)
  | add    (rd rs1 rs2 : Reg)
  | shNadd (s : ZbaScale) (rd rs1 rs2 : Reg)
  deriving DecidableEq, Repr

/-- Single-step register-file semantics of `RvAddrInst`. -/
def execAddrInst (rf : RegFile) : RvAddrInst → RegFile
  | .slli rd rs1 shamt =>
      writeReg rf rd (readReg rf rs1 <<< (shamt % 64))
  | .add rd rs1 rs2 =>
      writeReg rf rd (readReg rf rs1 + readReg rf rs2)
  | .shNadd s rd rs1 rs2 =>
      writeReg rf rd (s.eval (readReg rf rs1) (readReg rf rs2))

/-- Execute a list of instructions sequentially. -/
def execAddrProg (rf : RegFile) : List RvAddrInst → RegFile
  | [] => rf
  | i :: is => execAddrProg (execAddrInst rf i) is

/-- Register-file equivalence outside a dead temporary register `tmp`. -/
def eqOutside (tmp : Reg) (rf1 rf2 : RegFile) : Prop :=
  ∀ r : Reg, r ≠ tmp → readReg rf1 r = readReg rf2 r

/-- Peephole fusion soundness: `[slli tmp, idx, s.shiftNat; add rd, base, tmp]` is
    observationally equivalent outside dead `tmp` to `[sh{1,2,3}add rd, idx, base]`,
    provided `tmp ≠ x0` and `tmp ≠ base` (so `slli` does not clobber `base` before `add`).
    Handles both operand orders of `add` as well as `rd = tmp`, `rd = base`, `rd = idx`, `rd = x0`. -/
theorem zba_slli_add_fusion_sound (rf : RegFile) (s : ZbaScale) (tmp rd idx base : Reg)
    (htmp_nz : tmp ≠ x0) (htmp_ne_base : tmp ≠ base) :
    eqOutside tmp
      (execAddrProg rf [.slli tmp idx s.shiftNat, .add rd base tmp])
      (execAddrProg rf [.shNadd s rd idx base]) := by
  intro r hr_ne_tmp
  have hsh : s.shiftNat % 64 = s.shiftNat := by cases s <;> decide
  have hbase_after :
      readReg (writeReg rf tmp (readReg rf idx <<< s.shiftNat)) base = readReg rf base :=
    readReg_writeReg_other rf tmp base _ (Ne.symm htmp_ne_base)
  have htmp_after :
      readReg (writeReg rf tmp (readReg rf idx <<< s.shiftNat)) tmp =
        readReg rf idx <<< s.shiftNat :=
    readReg_writeReg_same rf tmp _ htmp_nz
  simp only [execAddrProg, execAddrInst, hsh, hbase_after, htmp_after]
  by_cases hrd : r = rd
  · subst hrd
    by_cases hrx0 : r = x0
    · subst hrx0; simp [readReg]
    · simp only [readReg_writeReg_same _ r _ hrx0, ZbaScale.eval, shNadd]
      rw [BitVec.add_comm]
  · rw [readReg_writeReg_other _ rd r _ hrd]
    rw [readReg_writeReg_other _ rd r _ hrd]
    exact readReg_writeReg_other rf tmp r _ hr_ne_tmp

/-- Commuted operand order (`add rd, tmp, base`) fusion soundness. -/
theorem zba_slli_add_comm_fusion_sound (rf : RegFile) (s : ZbaScale) (tmp rd idx base : Reg)
    (htmp_nz : tmp ≠ x0) (htmp_ne_base : tmp ≠ base) :
    eqOutside tmp
      (execAddrProg rf [.slli tmp idx s.shiftNat, .add rd tmp base])
      (execAddrProg rf [.shNadd s rd idx base]) := by
  intro r hr_ne_tmp
  have hsh : s.shiftNat % 64 = s.shiftNat := by cases s <;> decide
  have hbase_after :
      readReg (writeReg rf tmp (readReg rf idx <<< s.shiftNat)) base = readReg rf base :=
    readReg_writeReg_other rf tmp base _ (Ne.symm htmp_ne_base)
  have htmp_after :
      readReg (writeReg rf tmp (readReg rf idx <<< s.shiftNat)) tmp =
        readReg rf idx <<< s.shiftNat :=
    readReg_writeReg_same rf tmp _ htmp_nz
  simp only [execAddrProg, execAddrInst, hsh, hbase_after, htmp_after]
  by_cases hrd : r = rd
  · subst hrd
    by_cases hrx0 : r = x0
    · subst hrx0; simp [readReg]
    · simp only [readReg_writeReg_same _ r _ hrx0, ZbaScale.eval, shNadd]
  · rw [readReg_writeReg_other _ rd r _ hrd]
    rw [readReg_writeReg_other _ rd r _ hrd]
    exact readReg_writeReg_other rf tmp r _ hr_ne_tmp

/-- When `rd = tmp` (the temporary is overwritten by the destination), the two programs
    are equal on EVERY architectural register, including `tmp` itself! -/
theorem zba_slli_add_fusion_exact_when_rd_eq_tmp (rf : RegFile) (s : ZbaScale)
    (rd idx base : Reg) (hrd_nz : rd ≠ x0) (hrd_ne_base : rd ≠ base) :
    ∀ r : Reg,
      readReg (execAddrProg rf [.slli rd idx s.shiftNat, .add rd base rd]) r =
      readReg (execAddrProg rf [.shNadd s rd idx base]) r := by
  intro r
  by_cases hr : r = rd
  · subst hr
    have hsh : s.shiftNat % 64 = s.shiftNat := by cases s <;> decide
    have hbase_after :
        readReg (writeReg rf r (readReg rf idx <<< s.shiftNat)) base = readReg rf base :=
      readReg_writeReg_other rf r base _ (Ne.symm hrd_ne_base)
    have hrd_after :
        readReg (writeReg rf r (readReg rf idx <<< s.shiftNat)) r =
          readReg rf idx <<< s.shiftNat :=
      readReg_writeReg_same rf r _ hrd_nz
    simp only [execAddrProg, execAddrInst, hsh, hbase_after, hrd_after,
      readReg_writeReg_same _ r _ hrd_nz, ZbaScale.eval, shNadd]
    rw [BitVec.add_comm]
  · exact zba_slli_add_fusion_sound rf s rd rd idx base hrd_nz hrd_ne_base r hr

/-! ### RV64 Zba R-Type 32-Bit Instruction Encoding Roundtrip -/

/-- `funct3` field of `sh1add` (`2`), `sh2add` (`4`), `sh3add` (`6`). -/
def ZbaScale.funct3 : ZbaScale → Nat
  | .sh1 => 2
  | .sh2 => 4
  | .sh3 => 6

/-- Encode RV64 Zba `sh{1,2,3}add rd, rs1, rs2` into a 32-bit R-type instruction word.
    Bit layout (non-overlapping fields):
      `[6:0]   = 0x33` (OP)
      `[11:7]  = rd`   (5 bits)
      `[14:12] = funct3 ∈ {2, 4, 6}` (3 bits)
      `[19:15] = rs1`  (5 bits)
      `[24:20] = rs2`  (5 bits)
      `[31:25] = 0x10` (funct7 = Zba) -/
def encodeZbaRType (s : ZbaScale) (rd rs1 rs2 : Reg) : BitVec 32 :=
  BitVec.ofNat 32 (
    51 +
    rd.val * 128 +
    s.funct3 * 4096 +
    rs1.val * 32768 +
    rs2.val * 1048576 +
    16 * 33554432)

/-- Decode an RV64 Zba `sh{1,2,3}add` 32-bit word back to `(scale, rd, rs1, rs2)` using
    exact bitfield slicing. -/
def decodeZbaRType (w : BitVec 32) : Option (ZbaScale × Reg × Reg × Reg) :=
  let v   := w.toNat
  let opc := v % 128
  let rd  := (v / 128) % 32
  let f3  := (v / 4096) % 8
  let rs1 := (v / 32768) % 32
  let rs2 := (v / 1048576) % 32
  let f7  := (v / 33554432) % 128
  if opc == 51 && f7 == 16 then
    let scale? : Option ZbaScale :=
      match f3 with
      | 2 => some .sh1
      | 4 => some .sh2
      | 6 => some .sh3
      | _ => none
    match scale? with
    | some s =>
        some (s, ⟨rd, Nat.mod_lt _ (by decide)⟩,
                 ⟨rs1, Nat.mod_lt _ (by decide)⟩,
                 ⟨rs2, Nat.mod_lt _ (by decide)⟩)
    | none => none
  else
    none

/-- Exact `decodeZbaRType (encodeZbaRType s rd rs1 rs2) = some (s, rd, rs1, rs2)` roundtrip
    for all scales and all 32 × 32 × 32 register combinations. -/
theorem decode_encode_zba_roundtrip (s : ZbaScale) (rd rs1 rs2 : Reg) :
    decodeZbaRType (encodeZbaRType s rd rs1 rs2) = some (s, rd, rs1, rs2) := by
  rcases rd with ⟨d, hd⟩
  rcases rs1 with ⟨a, ha⟩
  rcases rs2 with ⟨b, hb⟩
  have hfn : ∀ (f3 : Nat), f3 < 8 →
      let v := 51 + d * 128 + f3 * 4096 + a * 32768 + b * 1048576 + 16 * 33554432
      v < 2 ^ 32 ∧
      v % 128 = 51 ∧
      v / 128 % 32 = d ∧
      v / 4096 % 8 = f3 ∧
      v / 32768 % 32 = a ∧
      v / 1048576 % 32 = b ∧
      v / 33554432 % 128 = 16 := by
    intro f3 hf3
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  cases s
  · rcases hfn 2 (by omega) with ⟨hlt, h0, h1, h2, h3, h4, h5⟩
    have hv : (encodeZbaRType .sh1 ⟨d, hd⟩ ⟨a, ha⟩ ⟨b, hb⟩).toNat =
        51 + d * 128 + 2 * 4096 + a * 32768 + b * 1048576 + 16 * 33554432 := by
      simp only [encodeZbaRType, ZbaScale.funct3, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hlt
    unfold decodeZbaRType
    simp only [hv, h0, h1, h2, h3, h4, h5]
    rfl
  · rcases hfn 4 (by omega) with ⟨hlt, h0, h1, h2, h3, h4, h5⟩
    have hv : (encodeZbaRType .sh2 ⟨d, hd⟩ ⟨a, ha⟩ ⟨b, hb⟩).toNat =
        51 + d * 128 + 4 * 4096 + a * 32768 + b * 1048576 + 16 * 33554432 := by
      simp only [encodeZbaRType, ZbaScale.funct3, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hlt
    unfold decodeZbaRType
    simp only [hv, h0, h1, h2, h3, h4, h5]
    rfl
  · rcases hfn 6 (by omega) with ⟨hlt, h0, h1, h2, h3, h4, h5⟩
    have hv : (encodeZbaRType .sh3 ⟨d, hd⟩ ⟨a, ha⟩ ⟨b, hb⟩).toNat =
        51 + d * 128 + 6 * 4096 + a * 32768 + b * 1048576 + 16 * 33554432 := by
      simp only [encodeZbaRType, ZbaScale.funct3, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hlt
    unfold decodeZbaRType
    simp only [hv, h0, h1, h2, h3, h4, h5]
    rfl

/-! ============================================================================
    Section 2: Zbb Bitmanip Primitives (`minu`/`maxu`/`min`/`max`, `andn`/`orn`/`xnor`)
    ============================================================================ -/

/-- RV64 `Zbb` unsigned minimum `minu rs1, rs2`. -/
def zbbMinu (a b : BitVec 64) : BitVec 64 :=
  if a.toNat ≤ b.toNat then a else b

/-- RV64 `Zbb` unsigned maximum `maxu rs1, rs2`. -/
def zbbMaxu (a b : BitVec 64) : BitVec 64 :=
  if a.toNat ≤ b.toNat then b else a

/-- RV64 `Zbb` signed minimum `min rs1, rs2`. -/
def zbbMin (a b : BitVec 64) : BitVec 64 :=
  if a.toInt ≤ b.toInt then a else b

/-- RV64 `Zbb` signed maximum `max rs1, rs2`. -/
def zbbMax (a b : BitVec 64) : BitVec 64 :=
  if a.toInt ≤ b.toInt then b else a

/-- RV64 `Zbb` `andn rd, rs1, rs2`: `rs1 & ~rs2`. -/
def zbbAndn (a b : BitVec 64) : BitVec 64 := a &&& ~~~b

/-- RV64 `Zbb` `orn rd, rs1, rs2`: `rs1 | ~rs2`. -/
def zbbOrn (a b : BitVec 64) : BitVec 64 := a ||| ~~~b

/-- RV64 `Zbb` `xnor rd, rs1, rs2`: `~(rs1 ^ rs2)`. -/
def zbbXnor (a b : BitVec 64) : BitVec 64 := ~~~(a ^^^ b)

theorem zbbMinu_toNat (a b : BitVec 64) :
    (zbbMinu a b).toNat = Nat.min a.toNat b.toNat := by
  unfold zbbMinu
  simp only [Nat.min_def]
  split <;> rfl

theorem zbbMaxu_toNat (a b : BitVec 64) :
    (zbbMaxu a b).toNat = Nat.max a.toNat b.toNat := by
  unfold zbbMaxu
  simp only [Nat.max_def]
  split <;> rfl

theorem zbbMin_toInt (a b : BitVec 64) :
    (zbbMin a b).toInt = min a.toInt b.toInt := by
  unfold zbbMin
  split <;> omega

theorem zbbMax_toInt (a b : BitVec 64) :
    (zbbMax a b).toInt = max a.toInt b.toInt := by
  unfold zbbMax
  split <;> omega

/-- `zbbMinu` saturating clamp bounds: models `vl = minu(avl, vlmax)` in RVV strip-mining. -/
theorem zbbMinu_clamp_bounds (avl vlmax : BitVec 64) :
    (zbbMinu avl vlmax).toNat ≤ avl.toNat ∧ (zbbMinu avl vlmax).toNat ≤ vlmax.toNat := by
  rw [zbbMinu_toNat]
  exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

/-- `zbbMinu` progress: if `avl > 0` and `vlmax > 0`, then `minu(avl, vlmax) > 0`. -/
theorem zbbMinu_pos (avl vlmax : BitVec 64)
    (havl : 0 < avl.toNat) (hvlmax : 0 < vlmax.toNat) :
    0 < (zbbMinu avl vlmax).toNat := by
  rw [zbbMinu_toNat]
  unfold Nat.min
  omega

/-- Zbb De Morgan laws for `andn`, `orn`, and `xnor`. -/
theorem zbb_not_andn_eq_orn (a b : BitVec 64) :
    ~~~(zbbAndn a b) = zbbOrn b a := by
  unfold zbbAndn zbbOrn
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_not, BitVec.getElem_and, BitVec.getElem_or]
  cases a[i] <;> cases b[i] <;> rfl

theorem zbb_not_orn_eq_andn (a b : BitVec 64) :
    ~~~(zbbOrn a b) = zbbAndn b a := by
  unfold zbbAndn zbbOrn
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_not, BitVec.getElem_and, BitVec.getElem_or]
  cases a[i] <;> cases b[i] <;> rfl

theorem zbb_xnor_comm (a b : BitVec 64) :
    zbbXnor a b = zbbXnor b a := by
  unfold zbbXnor
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_not, BitVec.getElem_xor]
  cases a[i] <;> cases b[i] <;> rfl

theorem zbb_xnor_self (a : BitVec 64) :
    zbbXnor a a = BitVec.allOnes 64 := by
  unfold zbbXnor
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_not, BitVec.getElem_xor, BitVec.getElem_allOnes]
  cases a[i] <;> rfl

/-! ============================================================================
    Section 3: RVV 1.0 `vsetvli` Architectural Contract & Strip-Mining Partitioning
    ============================================================================ -/

/-- Architectural RVV 1.0 `vsetvli` vector-length selection contract (RISC-V V 1.0 §6.2).
    Any compliant hardware `vsetvli` implementation — whether fixed `min(AVL, VLMAX)` or
    dynamic microarchitectural VL selection (e.g. `ceil(AVL/2)` when `VLMAX < AVL < 2*VLMAX`)
    — satisfies:
      1. `vl 0 = 0`
      2. For any `avl > 0`, `1 ≤ vl avl` (strict forward progress, no livelock)
      3. For any `avl > 0`, `vl avl ≤ avl` (never exceeds remaining application vector length) -/
structure VsetvliPolicy where
  vl      : Nat → Nat
  vl_zero : vl 0 = 0
  vl_pos  : ∀ avl, 0 < avl → 0 < vl avl
  vl_le   : ∀ avl, vl avl ≤ avl

/-- Standard saturating `vsetvli` policy `vl(avl) = min(avl, vlmax)` for any `vlmax > 0`. -/
def vlMaxPolicy (vlmax : Nat) (hpos : 0 < vlmax) : VsetvliPolicy where
  vl      := fun avl => Nat.min avl vlmax
  vl_zero := by simp
  vl_pos  := fun avl havl => by simp only [Nat.min_def]; split <;> omega
  vl_le   := fun avl => Nat.min_le_left avl vlmax

/-- Scalar fallback policy (`vlmax = 1`, processing 1 element per iteration). -/
def scalarPolicy : VsetvliPolicy := vlMaxPolicy 1 (by omega)

/-- Hardware `Zbb` `minu`-backed `vsetvli` policy for any 64-bit `vlmax > 0`. -/
def zbbMinuVlPolicy (vlmax : BitVec 64) (hpos : 0 < vlmax.toNat) : VsetvliPolicy where
  vl := fun avl =>
    if avl < 2 ^ 64 then (zbbMinu (BitVec.ofNat 64 avl) vlmax).toNat
    else vlmax.toNat
  vl_zero := by
    have h0 : (0 : Nat) < 2 ^ 64 := by decide
    simp [h0, zbbMinu_toNat]
  vl_pos := fun avl havl => by
    split
    · case isTrue hlt =>
        rw [zbbMinu_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        unfold Nat.min
        omega
    · case isFalse => exact hpos
  vl_le := fun avl => by
    split
    · case isTrue hlt =>
        rw [zbbMinu_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        exact Nat.min_le_left _ _
    · case isFalse hge =>
        have hlt : vlmax.toNat < 2 ^ 64 := vlmax.isLt
        omega

/-- RVV 1.0 balanced tail-split policy (allowed by RISC-V V 1.0 §6.2 when `VLMAX < AVL < 2*VLMAX`):
    picks `ceil(AVL / 2)` in that window, and `min(AVL, VLMAX)` otherwise. -/
def balancedRvvPolicy (vlmax : Nat) (hpos : 0 < vlmax) : VsetvliPolicy where
  vl := fun avl =>
    if avl ≤ vlmax then avl
    else if avl < 2 * vlmax then (avl + 1) / 2
    else vlmax
  vl_zero := by simp
  vl_pos  := fun avl havl => by
    split
    · omega
    · split <;> omega
  vl_le   := fun avl => by
    split
    · omega
    · split <;> omega

/-- Strip-mine a list `xs` into variable-length RVV vector chunks governed by `pol`. -/
def stripMineChunks {α : Type} (pol : VsetvliPolicy) (xs : List α) : List (List α) :=
  match xs with
  | [] => []
  | a :: as =>
      let k := pol.vl (a :: as).length
      (a :: as).take k :: stripMineChunks pol ((a :: as).drop k)
termination_by xs.length
decreasing_by
  have hpos : 0 < (a :: as).length := by simp
  have hkpos : 0 < pol.vl (a :: as).length := pol.vl_pos _ hpos
  simp only [List.length_drop, List.length_cons] at hkpos ⊢
  omega

/-- Lossless partition theorem: flattening the RVV strip-mined chunks recovers the exact
    original sequence for EVERY `VsetvliPolicy` and EVERY input list `xs`. -/
theorem stripMineChunks_flatten {α : Type} (pol : VsetvliPolicy) (xs : List α) :
    (stripMineChunks pol xs).flatten = xs := by
  induction hlen : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
      cases xs with
      | nil =>
          rw [stripMineChunks]
          rfl
      | cons a as =>
          have hpos : 0 < (a :: as).length := by simp
          have hkpos : 0 < pol.vl (a :: as).length := pol.vl_pos _ hpos
          have hdrop_lt : ((a :: as).drop (pol.vl (a :: as).length)).length < n := by
            rw [← hlen, List.length_drop]
            omega
          rw [stripMineChunks]
          simp only [List.flatten_cons]
          rw [ih _ hdrop_lt _ rfl]
          exact List.take_append_drop (pol.vl (a :: as).length) (a :: as)

/-- Sum of chunk lengths equals the original input length. -/
theorem stripMineChunks_sum_lengths {α : Type} (pol : VsetvliPolicy) (xs : List α) :
    ((stripMineChunks pol xs).map List.length).sum = xs.length := by
  rw [← List.length_flatten, stripMineChunks_flatten]

/-- Every strip-mined chunk is strictly non-empty (zero-VL livelock freedom). -/
theorem stripMineChunks_all_nonempty {α : Type} (pol : VsetvliPolicy) (xs : List α) :
    ∀ c ∈ stripMineChunks pol xs, 0 < c.length := by
  induction hlen : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
      cases xs with
      | nil =>
          rw [stripMineChunks]
          intro c hc
          cases hc
      | cons a as =>
          have hpos : 0 < (a :: as).length := by simp
          have hkpos : 0 < pol.vl (a :: as).length := pol.vl_pos _ hpos
          have hkle  : pol.vl (a :: as).length ≤ (a :: as).length := pol.vl_le _
          have hdrop_lt : ((a :: as).drop (pol.vl (a :: as).length)).length < n := by
            rw [← hlen, List.length_drop]
            omega
          intro c hc
          rw [stripMineChunks] at hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | htail
          · simp only [List.length_take, Nat.min_def]
            split <;> omega
          · exact ih _ hdrop_lt _ rfl c htail

/-- Under `vlMaxPolicy vlmax`, every emitted vector chunk has length `≤ vlmax`. -/
theorem stripMineChunks_vlMax_le {α : Type} (vlmax : Nat) (hpos : 0 < vlmax) (xs : List α) :
    ∀ c ∈ stripMineChunks (vlMaxPolicy vlmax hpos) xs, c.length ≤ vlmax := by
  induction hlen : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
      cases xs with
      | nil =>
          rw [stripMineChunks]
          intro c hc
          cases hc
      | cons a as =>
          have hlen_pos : 0 < (a :: as).length := by simp
          have hkpos : 0 < (vlMaxPolicy vlmax hpos).vl (a :: as).length :=
            (vlMaxPolicy vlmax hpos).vl_pos _ hlen_pos
          have hdrop_lt :
              ((a :: as).drop ((vlMaxPolicy vlmax hpos).vl (a :: as).length)).length < n := by
            rw [← hlen, List.length_drop]
            omega
          intro c hc
          rw [stripMineChunks] at hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | htail
          · simp only [List.length_take, vlMaxPolicy, Nat.min_def]
            split <;> (split <;> omega)
          · exact ih _ hdrop_lt _ rfl c htail

/-- Strip-mining iteration count is bounded above by `xs.length`. -/
theorem stripMineChunks_length_le {α : Type} (pol : VsetvliPolicy) (xs : List α) :
    (stripMineChunks pol xs).length ≤ xs.length := by
  induction hlen : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
      cases xs with
      | nil =>
          rw [stripMineChunks]
          simp
      | cons a as =>
          have hpos : 0 < (a :: as).length := by simp
          have hkpos : 0 < pol.vl (a :: as).length := pol.vl_pos _ hpos
          have hdrop_lt : ((a :: as).drop (pol.vl (a :: as).length)).length < n := by
            rw [← hlen, List.length_drop]
            omega
          have hrec := ih _ hdrop_lt _ rfl
          rw [List.length_drop] at hrec
          rw [stripMineChunks]
          simp only [List.length_cons] at hlen hrec hkpos ⊢
          omega

/-! ============================================================================
    Section 4: RVV Strip-Mined `vsetvli` Loop Equivalence for Arbitrary VL
    ============================================================================ -/

/-! ### 4A. Elementwise Unary Map (`vle → vop.v → vse`) -/

/-- RVV strip-mined unary vector map: splits into `vsetvli` chunks, maps each vector
    register chunk lane-by-lane, and concatenates the stored output chunks. -/
def rvvStripMineMap {α β : Type} (pol : VsetvliPolicy) (f : α → β) (xs : List α) : List β :=
  ((stripMineChunks pol xs).map (List.map f)).flatten

/-- Helper: mapping `List.map f` over chunks and flattening equals mapping `f` over the flatten. -/
theorem flatten_map_listMap {α β : Type} (f : α → β) (chunks : List (List α)) :
    (chunks.map (List.map f)).flatten = chunks.flatten.map f := by
  induction chunks with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append]
      rw [ih]

/-- **RVV Strip-Mined Unary Map Equivalence**: for ANY `VsetvliPolicy` and ANY input list,
    the strip-mined RVV map loop is bit-for-bit identical to the scalar `List.map` loop. -/
theorem rvvStripMineMap_eq_scalar {α β : Type} (pol : VsetvliPolicy) (f : α → β) (xs : List α) :
    rvvStripMineMap pol f xs = xs.map f := by
  unfold rvvStripMineMap
  rw [flatten_map_listMap, stripMineChunks_flatten]

/-- Any two valid `VsetvliPolicy` implementations (e.g., VLEN=128 vs VLEN=256 vs VLEN=512
    vs dynamic balanced tail-split) produce identical unary map outputs. -/
theorem rvvStripMineMap_vl_invariant {α β : Type} (pol1 pol2 : VsetvliPolicy)
    (f : α → β) (xs : List α) :
    rvvStripMineMap pol1 f xs = rvvStripMineMap pol2 f xs := by
  rw [rvvStripMineMap_eq_scalar, rvvStripMineMap_eq_scalar]

/-! ### 4B. Elementwise Binary Zip (`vadd.vv` / `vmul.vv` / `vfadd.vv` / `axpy`) -/

/-- RVV strip-mined binary vector loop (`vsetvli` driven by `min(xs.length, ys.length)`). -/
def rvvStripMineZipWith {α β γ : Type} (pol : VsetvliPolicy)
    (op : α → β → γ) (xs : List α) (ys : List β) : List γ :=
  match xs, ys with
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs =>
      let avl := Nat.min (a :: as).length (b :: bs).length
      let vl  := pol.vl avl
      List.zipWith op ((a :: as).take vl) ((b :: bs).take vl) ++
        rvvStripMineZipWith pol op ((a :: as).drop vl) ((b :: bs).drop vl)
termination_by xs.length
decreasing_by
  have hpos : 0 < Nat.min (a :: as).length (b :: bs).length := by
    unfold Nat.min
    simp only [List.length_cons]
    omega
  have hvlpos : 0 < pol.vl (Nat.min (a :: as).length (b :: bs).length) := pol.vl_pos _ hpos
  simp only [List.length_drop, List.length_cons] at hvlpos ⊢
  omega

/-- Helper: `List.zipWith` distributes across `take k` and `drop k`. -/
theorem zipWith_take_append_drop {α β γ : Type} (op : α → β → γ)
    (k : Nat) (xs : List α) (ys : List β) :
    List.zipWith op (xs.take k) (ys.take k) ++ List.zipWith op (xs.drop k) (ys.drop k) =
      List.zipWith op xs ys := by
  induction k generalizing xs ys with
  | zero => simp
  | succ k ih =>
      cases xs with
      | nil => simp
      | cons x xs' =>
          cases ys with
          | nil => simp
          | cons y ys' =>
              simp only [List.take_succ_cons, List.drop_succ_cons, List.zipWith_cons_cons,
                List.cons_append]
              rw [ih xs' ys']

/-- **RVV Strip-Mined Binary Zip Equivalence**: for ANY `VsetvliPolicy` and ANY lists `xs, ys`,
    the strip-mined RVV binary vector loop equals scalar `List.zipWith op xs ys`. -/
theorem rvvStripMineZipWith_eq_scalar {α β γ : Type} (pol : VsetvliPolicy)
    (op : α → β → γ) (xs : List α) (ys : List β) :
    rvvStripMineZipWith pol op xs ys = List.zipWith op xs ys := by
  induction hlen : xs.length using Nat.strongRecOn generalizing xs ys with
  | ind n ih =>
      cases xs with
      | nil =>
          rw [rvvStripMineZipWith]
          rfl
      | cons a as =>
          cases ys with
          | nil =>
              rw [rvvStripMineZipWith]
              · rfl
              · intro h; cases h
          | cons b bs =>
              have hpos : 0 < Nat.min (a :: as).length (b :: bs).length := by
                unfold Nat.min
                simp only [List.length_cons]
                omega
              have hvlpos : 0 < pol.vl (Nat.min (a :: as).length (b :: bs).length) :=
                pol.vl_pos _ hpos
              have hdrop_lt :
                  ((a :: as).drop (pol.vl (Nat.min (a :: as).length (b :: bs).length))).length < n := by
                rw [← hlen, List.length_drop]
                simp only [List.length_cons] at hvlpos ⊢
                omega
              rw [rvvStripMineZipWith]
              rw [ih _ hdrop_lt _ _ rfl]
              exact zipWith_take_append_drop op _ (a :: as) (b :: bs)

/-- Concrete RVV 64-bit integer `vadd.vv` strip-mine equivalence. -/
theorem rvv_vadd_vv_i64_equiv (pol : VsetvliPolicy) (xs ys : List (BitVec 64)) :
    rvvStripMineZipWith pol (· + ·) xs ys = List.zipWith (· + ·) xs ys :=
  rvvStripMineZipWith_eq_scalar pol (· + ·) xs ys

/-- Concrete RVV 64-bit integer `vmul.vv` strip-mine equivalence. -/
theorem rvv_vmul_vv_i64_equiv (pol : VsetvliPolicy) (xs ys : List (BitVec 64)) :
    rvvStripMineZipWith pol (· * ·) xs ys = List.zipWith (· * ·) xs ys :=
  rvvStripMineZipWith_eq_scalar pol (· * ·) xs ys

/-- Concrete RVV 64-bit AXPY (`y[i] = a * x[i] + y[i]`) strip-mine equivalence. -/
theorem rvv_axpy_i64_equiv (pol : VsetvliPolicy) (a : BitVec 64) (xs ys : List (BitVec 64)) :
    rvvStripMineZipWith pol (fun x y => a * x + y) xs ys =
      List.zipWith (fun x y => a * x + y) xs ys :=
  rvvStripMineZipWith_eq_scalar pol (fun x y => a * x + y) xs ys

/-! ### 4C. Strict-IEEE Ordered Reduction (`vfredosum.vs`) for Non-Associative Ops -/

/-- RVV `vfredosum.vs` strip-mined ordered reduction: folds each chunk strictly left-to-right
    into the running scalar accumulator `acc` across all `vsetvli` chunks.
    Crucially, `fadd` requires ZERO associativity or commutativity hypotheses! -/
def rvvStripMineOrderedReduce {α β : Type} (pol : VsetvliPolicy)
    (fadd : β → α → β) (init : β) (xs : List α) : β :=
  (stripMineChunks pol xs).foldl (fun acc chunk => chunk.foldl fadd acc) init

/-- Helper: folding left over chunks equals folding left over the flattened list,
    even for completely non-associative `fadd`. -/
theorem foldl_chunks_eq_foldl_flatten {α β : Type}
    (fadd : β → α → β) (init : β) (chunks : List (List α)) :
    chunks.foldl (fun acc chunk => chunk.foldl fadd acc) init =
      chunks.flatten.foldl fadd init := by
  induction chunks generalizing init with
  | nil => simp
  | cons c cs ih =>
      simp only [List.foldl_cons, List.flatten_cons, List.foldl_append]
      exact ih (c.foldl fadd init)

/-- **Strict-IEEE RVV `vfredosum.vs` Equivalence**: for ANY non-associative `fadd` (such as
    IEEE-754 `f64` addition) and ANY `VsetvliPolicy`, strip-mined ordered reduction is
    bit-for-bit identical to the scalar left-to-right fold `xs.foldl fadd init`. -/
theorem rvvStripMineOrderedReduce_eq_scalar {α β : Type} (pol : VsetvliPolicy)
    (fadd : β → α → β) (init : β) (xs : List α) :
    rvvStripMineOrderedReduce pol fadd init xs = xs.foldl fadd init := by
  unfold rvvStripMineOrderedReduce
  rw [foldl_chunks_eq_foldl_flatten, stripMineChunks_flatten]

/-- VL-invariance of `vfredosum.vs` across any two RVV hardware vector lengths. -/
theorem rvvStripMineOrderedReduce_vl_invariant {α β : Type} (pol1 pol2 : VsetvliPolicy)
    (fadd : β → α → β) (init : β) (xs : List α) :
    rvvStripMineOrderedReduce pol1 fadd init xs =
      rvvStripMineOrderedReduce pol2 fadd init xs := by
  rw [rvvStripMineOrderedReduce_eq_scalar, rvvStripMineOrderedReduce_eq_scalar]

/-- Strip-mined strict-IEEE dot product (`vfmul.vv` + `vfredosum.vs`):
    multiplies chunks elementwise and reduces strictly left-to-right. -/
def rvvStripMineDot {α β : Type} (pol : VsetvliPolicy)
    (fmul : α → α → α) (fadd : β → α → β) (init : β) (xs ys : List α) : β :=
  rvvStripMineOrderedReduce pol fadd init (rvvStripMineZipWith pol fmul xs ys)

/-- **Strict-IEEE RVV Dot-Product Equivalence** for arbitrary `VsetvliPolicy` and
    non-associative `fadd`. -/
theorem rvvStripMineDot_eq_scalar {α β : Type} (pol : VsetvliPolicy)
    (fmul : α → α → α) (fadd : β → α → β) (init : β) (xs ys : List α) :
    rvvStripMineDot pol fmul fadd init xs ys =
      (List.zipWith fmul xs ys).foldl fadd init := by
  unfold rvvStripMineDot
  rw [rvvStripMineOrderedReduce_eq_scalar, rvvStripMineZipWith_eq_scalar]

/-! ### 4D. End-to-End Memory Loop Combining `Zba` `sh{1,2,3}add` + RVV `vsetvli` Strip-Mining -/

/-- Element-addressed memory parameterized by element type `Val` and 64-bit byte address.
    In Zed's flat-array representation, each element `i` of a `2^k`-byte array sits at
    byte address `shNadd k (BitVec.ofNat 64 i) base = base + i * 2^k`. -/
abbrev ElemMem (Val : Type) := BitVec 64 → Val

/-- Write one element at 64-bit byte address `addr`. -/
def writeElem {Val : Type} (mem : ElemMem Val) (addr : BitVec 64) (v : Val) : ElemMem Val :=
  fun a => if a = addr then v else mem a

/-- Load `vl` consecutive elements starting at `srcPtr` with stride `2^s.shiftNat` (`vle{16,32,64}.v`). -/
def rvvLoadChunk {Val : Type} (s : ZbaScale) (mem : ElemMem Val)
    (srcPtr : BitVec 64) (vl : Nat) : List Val :=
  (List.range vl).map (fun j => mem (s.eval (BitVec.ofNat 64 j) srcPtr))

/-- Store a list of elements starting at `dstPtr` with stride `2^s.shiftNat` (`vse{16,32,64}.v`),
    writing index `0, 1, ..., vals.length - 1`. -/
def rvvStoreChunk {Val : Type} (s : ZbaScale) (mem : ElemMem Val)
    (dstPtr : BitVec 64) : List Val → ElemMem Val
  | [] => mem
  | v :: vs =>
      rvvStoreChunk s (writeElem mem dstPtr v) (s.eval 1#64 dstPtr) vs

/-- Loop state for the combined RV64 `Zba` (`sh{1,2,3}add`) + RVV (`vsetvli`) strip-mined loop. -/
structure ZbaRvvLoopState (Val : Type) where
  mem    : ElemMem Val
  srcPtr : BitVec 64
  dstPtr : BitVec 64

/-- Execute the RV64 `vsetvli` + `vle` + `vop` + `vse` + `sh{1,2,3}add` strip-mined loop
    for `avl` elements under arbitrary `pol : VsetvliPolicy`.
    Each iteration advances both `srcPtr` and `dstPtr` using `Zba` `sh{1,2,3}add`:
      `srcPtr' = s.eval (BitVec.ofNat 64 vl) srcPtr`
      `dstPtr' = s.eval (BitVec.ofNat 64 vl) dstPtr` -/
def execZbaRvvLoop {Val : Type} (pol : VsetvliPolicy) (s : ZbaScale) (f : Val → Val)
    (st : ZbaRvvLoopState Val) (avl : Nat) : ZbaRvvLoopState Val :=
  match avl with
  | 0 => st
  | m + 1 =>
      let vl := pol.vl (m + 1)
      let chunk := rvvLoadChunk s st.mem st.srcPtr vl
      let mapped := chunk.map f
      let mem' := rvvStoreChunk s st.mem st.dstPtr mapped
      let srcPtr' := s.eval (BitVec.ofNat 64 vl) st.srcPtr
      let dstPtr' := s.eval (BitVec.ofNat 64 vl) st.dstPtr
      execZbaRvvLoop pol s f ⟨mem', srcPtr', dstPtr'⟩ ((m + 1) - vl)
termination_by avl
decreasing_by
  have hvlpos : 0 < pol.vl (m + 1) := pol.vl_pos (m + 1) (by omega)
  omega

/-- Reference scalar loop: processes 1 element at a time using `sh{1,2,3}add` address indexing. -/
def execScalarLoop {Val : Type} (s : ZbaScale) (f : Val → Val)
    (mem : ElemMem Val) (srcBase dstBase : BitVec 64) (n : Nat) : ElemMem Val :=
  match n with
  | 0 => mem
  | k + 1 =>
      let mem' := execScalarLoop s f mem srcBase dstBase k
      let srcAddr := s.eval (BitVec.ofNat 64 k) srcBase
      let dstAddr := s.eval (BitVec.ofNat 64 k) dstBase
      writeElem mem' dstAddr (f (mem' srcAddr))

/-- Address-range predicate: `a` is element `i` (`i < n`) of the array at `base` with scale `s`. -/
def inArrayRange (s : ZbaScale) (base : BitVec 64) (n : Nat) (a : BitVec 64) : Prop :=
  ∃ i, i < n ∧ a = s.eval (BitVec.ofNat 64 i) base

/-- No-wrap + injectivity condition for an array of `n` elements of stride `2^s.shiftNat`:
    `base.toNat + n * s.strideBytes < 2^64`. -/
def noWrap (s : ZbaScale) (base : BitVec 64) (n : Nat) : Prop :=
  base.toNat + n * s.strideBytes < 2 ^ 64

/-- Disjointness of source and destination slices (guaranteed in Zed by `rc == 1` value semantics). -/
def disjointRanges (s : ZbaScale) (srcBase dstBase : BitVec 64) (n : Nat) : Prop :=
  ∀ a, inArrayRange s srcBase n a → ¬ inArrayRange s dstBase n a

/-- Under `noWrap`, element addresses `i < n` and `j < n` are injective (`addr i = addr j → i = j`). -/
theorem zba_addr_injective (s : ZbaScale) (base : BitVec 64) (n i j : Nat)
    (hwrap : noWrap s base n) (hi : i < n) (hj : j < n)
    (heq : s.eval (BitVec.ofNat 64 i) base = s.eval (BitVec.ofNat 64 j) base) :
    i = j := by
  have hstride_pos : 0 < s.strideBytes := by cases s <;> decide
  have hi_lt64 : i < 2 ^ 64 := by
    have h1 : i * s.strideBytes < n * s.strideBytes := Nat.mul_lt_mul_of_pos_right hi hstride_pos
    have h2 : i ≤ i * s.strideBytes := Nat.le_mul_of_pos_right i hstride_pos
    unfold noWrap at hwrap
    omega
  have hj_lt64 : j < 2 ^ 64 := by
    have h1 : j * s.strideBytes < n * s.strideBytes := Nat.mul_lt_mul_of_pos_right hj hstride_pos
    have h2 : j ≤ j * s.strideBytes := Nat.le_mul_of_pos_right j hstride_pos
    unfold noWrap at hwrap
    omega
  have htoNat := congrArg BitVec.toNat heq
  have hbi : base.toNat + (BitVec.ofNat 64 i).toNat * 2 ^ s.shiftNat < 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi_lt64]
    have h1 : i * s.strideBytes < n * s.strideBytes := Nat.mul_lt_mul_of_pos_right hi hstride_pos
    unfold noWrap ZbaScale.strideBytes at hwrap h1
    omega
  have hbj : base.toNat + (BitVec.ofNat 64 j).toNat * 2 ^ s.shiftNat < 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj_lt64]
    have h1 : j * s.strideBytes < n * s.strideBytes := Nat.mul_lt_mul_of_pos_right hj hstride_pos
    unfold noWrap ZbaScale.strideBytes at hwrap h1
    omega
  simp only [ZbaScale.eval] at htoNat
  rw [shNadd_toNat_no_wrap _ _ _ hbi, shNadd_toNat_no_wrap _ _ _ hbj] at htoNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi_lt64,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj_lt64] at htoNat
  have hmul : i * 2 ^ s.shiftNat = j * 2 ^ s.shiftNat := by omega
  have hpow_pos : 0 < 2 ^ s.shiftNat := by cases s <;> decide
  exact Nat.eq_of_mul_eq_mul_right hpow_pos hmul

/-- Advancing a `ZbaScale` pointer by `a` then `b` equals advancing by `a + b`. -/
theorem zbaScale_eval_add (s : ZbaScale) (a b : Nat) (base : BitVec 64) :
    s.eval (BitVec.ofNat 64 (a + b)) base =
      s.eval (BitVec.ofNat 64 b) (s.eval (BitVec.ofNat 64 a) base) :=
  shNadd_ofNat_add s.shiftNat a b base

/-- `noWrap` transfers to the suffix slice starting at `s.eval (BitVec.ofNat 64 vl) base`
    of length `n - vl`. -/
theorem noWrap_suffix (s : ZbaScale) (base : BitVec 64) (n vl : Nat)
    (hwrap : noWrap s base n) (hvl : vl ≤ n) :
    noWrap s (s.eval (BitVec.ofNat 64 vl) base) (n - vl) := by
  unfold noWrap ZbaScale.strideBytes at hwrap ⊢
  have hpow_pos : 0 < 2 ^ s.shiftNat := by cases s <;> decide
  have hvl_mul : vl * 2 ^ s.shiftNat ≤ n * 2 ^ s.shiftNat := Nat.mul_le_mul_right _ hvl
  have hvl_lt64 : vl < 2 ^ 64 := by
    have h2 : vl ≤ vl * 2 ^ s.shiftNat := Nat.le_mul_of_pos_right vl hpow_pos
    omega
  have hbound : base.toNat + (BitVec.ofNat 64 vl).toNat * 2 ^ s.shiftNat < 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvl_lt64]
    omega
  simp only [ZbaScale.eval]
  rw [shNadd_toNat_no_wrap _ _ _ hbound, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvl_lt64]
  have hmul_add : vl * 2 ^ s.shiftNat + (n - vl) * 2 ^ s.shiftNat = n * 2 ^ s.shiftNat := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hvl]
  omega

/-- `rvvStoreChunk` preserves every address outside `[dstPtr, dstPtr + vs.length * stride)`. -/
theorem rvvStoreChunk_outside {Val : Type} (s : ZbaScale) (mem : ElemMem Val)
    (dstPtr : BitVec 64) (vs : List Val) (a : BitVec 64)
    (hout : ¬ inArrayRange s dstPtr vs.length a) :
    rvvStoreChunk s mem dstPtr vs a = mem a := by
  induction vs generalizing mem dstPtr with
  | nil => rfl
  | cons v vs ih =>
      unfold rvvStoreChunk
      have hne0 : a ≠ dstPtr := by
        intro heq
        apply hout
        refine ⟨0, by simp, ?_⟩
        rw [heq]
        simp [ZbaScale.eval, shNadd_zero]
      have hout_tail : ¬ inArrayRange s (s.eval 1#64 dstPtr) vs.length a := by
        rintro ⟨i, hi, ha⟩
        apply hout
        refine ⟨i + 1, by simp; omega, ?_⟩
        rw [ha]
        have h1 : (1 : Nat) + i = i + 1 := Nat.add_comm 1 i
        rw [← h1, zbaScale_eval_add]
      rw [ih (writeElem mem dstPtr v) (s.eval 1#64 dstPtr) hout_tail]
      simp [writeElem, hne0]

/-- `rvvStoreChunk` writes `vs[i]` at `s.eval (BitVec.ofNat 64 i) dstPtr` for every `i < vs.length`
    assuming `noWrap s dstPtr vs.length`. -/
theorem rvvStoreChunk_inside {Val : Type} (s : ZbaScale) (mem : ElemMem Val)
    (dstPtr : BitVec 64) (vs : List Val)
    (hwrap : noWrap s dstPtr vs.length)
    (i : Nat) (hi : i < vs.length) :
    rvvStoreChunk s mem dstPtr vs (s.eval (BitVec.ofNat 64 i) dstPtr) = vs[i] := by
  induction vs generalizing mem dstPtr i with
  | nil => simp at hi
  | cons v vs ih =>
      unfold rvvStoreChunk
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero]
          have h0 : s.eval (BitVec.ofNat 64 0) dstPtr = dstPtr := by
            simp [ZbaScale.eval, shNadd_zero]
          rw [h0]
          have hout : ¬ inArrayRange s (s.eval 1#64 dstPtr) vs.length dstPtr := by
            rintro ⟨j, hj, hEq⟩
            have hEq' : s.eval (BitVec.ofNat 64 0) dstPtr = s.eval (BitVec.ofNat 64 (1 + j)) dstPtr := by
              rw [h0, zbaScale_eval_add]
              exact hEq
            have hinj := zba_addr_injective s dstPtr (vs.length + 1) 0 (1 + j)
              (by simpa using hwrap) (by omega) (by omega) hEq'
            omega
          rw [rvvStoreChunk_outside s (writeElem mem dstPtr v) (s.eval 1#64 dstPtr) vs dstPtr hout]
          simp [writeElem]
      | succ i' =>
          simp only [List.getElem_cons_succ]
          have h1 : i' + 1 = 1 + i' := Nat.add_comm i' 1
          rw [h1, zbaScale_eval_add]
          have hwrap_tail : noWrap s (s.eval 1#64 dstPtr) vs.length := by
            have h := noWrap_suffix s dstPtr (vs.length + 1) 1 (by simpa using hwrap) (by omega)
            simpa using h
          exact ih (writeElem mem dstPtr v) (s.eval 1#64 dstPtr) hwrap_tail i' (by simp at hi; omega)

/-- Exact closed-form semantics of `execZbaRvvLoop` for ANY `VsetvliPolicy`:
    1. `srcPtr` advances by `sh{1,2,3}add n srcBase`
    2. `dstPtr` advances by `sh{1,2,3}add n dstBase`
    3. Every address `dstBase + i * 2^k` (`i < n`) receives `f (mem0 (srcBase + i * 2^k))`
    4. Every address outside `[dstBase, dstBase + n * 2^k)` is completely preserved! -/
theorem execZbaRvvLoop_spec {Val : Type} (pol : VsetvliPolicy) (s : ZbaScale) (f : Val → Val)
    (mem0 : ElemMem Val) (srcBase dstBase : BitVec 64) (n : Nat)
    (hwrap_dst : noWrap s dstBase n)
    (hdisj : disjointRanges s srcBase dstBase n) :
    let res := execZbaRvvLoop pol s f ⟨mem0, srcBase, dstBase⟩ n
    res.srcPtr = s.eval (BitVec.ofNat 64 n) srcBase ∧
    res.dstPtr = s.eval (BitVec.ofNat 64 n) dstBase ∧
    (∀ i, i < n →
      res.mem (s.eval (BitVec.ofNat 64 i) dstBase) =
        f (mem0 (s.eval (BitVec.ofNat 64 i) srcBase))) ∧
    (∀ a, ¬ inArrayRange s dstBase n a → res.mem a = mem0 a) := by
  induction n using Nat.strongRecOn generalizing mem0 srcBase dstBase with
  | ind n ih =>
      cases n with
      | zero =>
          simp only
          rw [execZbaRvvLoop]
          simp [ZbaScale.eval, shNadd_zero]
      | succ m =>
          let vl := pol.vl (m + 1)
          have hvl_pos : 0 < vl := pol.vl_pos (m + 1) (by omega)
          have hvl_le  : vl ≤ m + 1 := pol.vl_le (m + 1)
          have hrem_lt : (m + 1) - vl < m + 1 := by omega
          let chunk  := rvvLoadChunk s mem0 srcBase vl
          let mapped := chunk.map f
          let mem1   := rvvStoreChunk s mem0 dstBase mapped
          let src1   := s.eval (BitVec.ofNat 64 vl) srcBase
          let dst1   := s.eval (BitVec.ofNat 64 vl) dstBase
          have hmapped_len : mapped.length = vl := by
            simp [mapped, chunk, rvvLoadChunk]
          have hwrap_prefix : noWrap s dstBase mapped.length := by
            rw [hmapped_len]
            unfold noWrap at hwrap_dst ⊢
            have hmul : vl * s.strideBytes ≤ (m + 1) * s.strideBytes :=
              Nat.mul_le_mul_right _ hvl_le
            omega
          have hwrap_suffix : noWrap s dst1 ((m + 1) - vl) :=
            noWrap_suffix s dstBase (m + 1) vl hwrap_dst hvl_le
          have hdisj_suffix : disjointRanges s src1 dst1 ((m + 1) - vl) := by
            intro a hsrc hdst
            rcases hsrc with ⟨i, hi, ha_src⟩
            rcases hdst with ⟨j, hj, ha_dst⟩
            apply hdisj a
            · refine ⟨vl + i, by omega, ?_⟩
              rw [zbaScale_eval_add]; exact ha_src
            · refine ⟨vl + j, by omega, ?_⟩
              rw [zbaScale_eval_add]; exact ha_dst
          have hrec := ih ((m + 1) - vl) hrem_lt mem1 src1 dst1 hwrap_suffix hdisj_suffix
          rcases hrec with ⟨hsrc_rec, hdst_rec, hins_rec, hout_rec⟩
          have hstep : execZbaRvvLoop pol s f ⟨mem0, srcBase, dstBase⟩ (m + 1) =
              execZbaRvvLoop pol s f ⟨mem1, src1, dst1⟩ ((m + 1) - vl) := by
            rw [execZbaRvvLoop]
          simp only
          rw [hstep]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hsrc_rec, ← zbaScale_eval_add, Nat.add_sub_of_le hvl_le]
          · rw [hdst_rec, ← zbaScale_eval_add, Nat.add_sub_of_le hvl_le]
          · intro i hi
            by_cases hlt : i < vl
            · have hout_suf : ¬ inArrayRange s dst1 ((m + 1) - vl) (s.eval (BitVec.ofNat 64 i) dstBase) := by
                rintro ⟨j, hj, hEq⟩
                have hEq' : s.eval (BitVec.ofNat 64 i) dstBase =
                    s.eval (BitVec.ofNat 64 (vl + j)) dstBase := by
                  rw [zbaScale_eval_add]; exact hEq
                have hinj := zba_addr_injective s dstBase (m + 1) i (vl + j)
                  hwrap_dst hi (by omega) hEq'
                omega
              rw [hout_rec _ hout_suf]
              have hval := rvvStoreChunk_inside s mem0 dstBase mapped hwrap_prefix i
                (by rw [hmapped_len]; exact hlt)
              dsimp only [mem1]
              rw [hval]
              simp [mapped, chunk, rvvLoadChunk]
            · have hge : vl ≤ i := by omega
              have hj : i - vl < (m + 1) - vl := by omega
              have haddr_dst : s.eval (BitVec.ofNat 64 i) dstBase =
                  s.eval (BitVec.ofNat 64 (i - vl)) dst1 := by
                rw [← zbaScale_eval_add, Nat.add_sub_of_le hge]
              have haddr_src : s.eval (BitVec.ofNat 64 i) srcBase =
                  s.eval (BitVec.ofNat 64 (i - vl)) src1 := by
                rw [← zbaScale_eval_add, Nat.add_sub_of_le hge]
              rw [haddr_dst, hins_rec (i - vl) hj]
              have hout_pref : ¬ inArrayRange s dstBase mapped.length (s.eval (BitVec.ofNat 64 (i - vl)) src1) := by
                rintro ⟨j, hj', hEq⟩
                apply hdisj (s.eval (BitVec.ofNat 64 (i - vl)) src1)
                · refine ⟨i, hi, ?_⟩; exact haddr_src.symm
                · refine ⟨j, by rw [hmapped_len] at hj'; omega, hEq⟩
              dsimp only [mem1]
              rw [rvvStoreChunk_outside s mem0 dstBase mapped _ hout_pref, ← haddr_src]
          · intro a hout
            have hout_suf : ¬ inArrayRange s dst1 ((m + 1) - vl) a := by
              rintro ⟨j, hj, ha⟩
              apply hout
              refine ⟨vl + j, by omega, ?_⟩
              rw [zbaScale_eval_add]; exact ha
            have hout_pref : ¬ inArrayRange s dstBase mapped.length a := by
              rintro ⟨j, hj, ha⟩
              apply hout
              refine ⟨j, by rw [hmapped_len] at hj; omega, ha⟩
            rw [hout_rec a hout_suf]
            dsimp only [mem1]
            exact rvvStoreChunk_outside s mem0 dstBase mapped a hout_pref

/-- Exact closed-form semantics of the reference scalar loop under the same preconditions. -/
theorem execScalarLoop_spec {Val : Type} (s : ZbaScale) (f : Val → Val)
    (mem0 : ElemMem Val) (srcBase dstBase : BitVec 64) (n : Nat)
    (hwrap_dst : noWrap s dstBase n)
    (hdisj : disjointRanges s srcBase dstBase n) :
    (∀ i, i < n →
      execScalarLoop s f mem0 srcBase dstBase n (s.eval (BitVec.ofNat 64 i) dstBase) =
        f (mem0 (s.eval (BitVec.ofNat 64 i) srcBase))) ∧
    (∀ a, ¬ inArrayRange s dstBase n a →
      execScalarLoop s f mem0 srcBase dstBase n a = mem0 a) := by
  induction n with
  | zero =>
      simp [execScalarLoop]
  | succ k ih =>
      have hwrap_k : noWrap s dstBase k := by
        unfold noWrap at hwrap_dst ⊢
        have hle : k * s.strideBytes ≤ (k + 1) * s.strideBytes :=
          Nat.mul_le_mul_right _ (Nat.le_succ k)
        omega
      have hdisj_k : disjointRanges s srcBase dstBase k := by
        intro a ⟨i, hi, ha_s⟩ ⟨j, hj, ha_d⟩
        exact hdisj a ⟨i, by omega, ha_s⟩ ⟨j, by omega, ha_d⟩
      rcases ih hwrap_k hdisj_k with ⟨hins_k, hout_k⟩
      have hsrc_k_out : ¬ inArrayRange s dstBase k (s.eval (BitVec.ofNat 64 k) srcBase) := by
        rintro ⟨j, hj, hEq⟩
        exact hdisj _ ⟨k, by omega, rfl⟩ ⟨j, by omega, hEq⟩
      refine ⟨?_, ?_⟩
      · intro i hi
        unfold execScalarLoop
        by_cases hik : i = k
        · subst hik
          simp only [writeElem, ↓reduceIte]
          rw [hout_k _ hsrc_k_out]
        · have hlt : i < k := by omega
          have hne : s.eval (BitVec.ofNat 64 i) dstBase ≠ s.eval (BitVec.ofNat 64 k) dstBase := by
            intro hEq
            exact hik (zba_addr_injective s dstBase (k + 1) i k hwrap_dst hi (by omega) hEq)
          simp only [writeElem, hne, ↓reduceIte]
          exact hins_k i hlt
      · intro a hout
        unfold execScalarLoop
        have hne : a ≠ s.eval (BitVec.ofNat 64 k) dstBase := by
          intro hEq
          exact hout ⟨k, by omega, hEq⟩
        have hout_k' : ¬ inArrayRange s dstBase k a := by
          rintro ⟨j, hj, ha⟩
          exact hout ⟨j, by omega, ha⟩
        simp only [writeElem, hne, ↓reduceIte]
        exact hout_k a hout_k'

/-- **End-to-End Zba + RVV Strip-Mined Memory Loop Equivalence**:
    For ANY `VsetvliPolicy` (arbitrary hardware VLEN/LMUL/dynamic VL) and ANY `ZbaScale`
    (`sh1add`, `sh2add`, `sh3add`), the strip-mined RVV loop with Zba pointer scaling
    produces the exact same final memory state at EVERY 64-bit address as the scalar loop. -/
theorem zbaRvvLoop_eq_scalar {Val : Type} (pol : VsetvliPolicy) (s : ZbaScale) (f : Val → Val)
    (mem0 : ElemMem Val) (srcBase dstBase : BitVec 64) (n : Nat)
    (hwrap_dst : noWrap s dstBase n)
    (hdisj : disjointRanges s srcBase dstBase n) :
    ∀ a : BitVec 64,
      (execZbaRvvLoop pol s f ⟨mem0, srcBase, dstBase⟩ n).mem a =
        execScalarLoop s f mem0 srcBase dstBase n a := by
  rcases execZbaRvvLoop_spec pol s f mem0 srcBase dstBase n hwrap_dst hdisj with
    ⟨_, _, hrvv_in, hrvv_out⟩
  rcases execScalarLoop_spec s f mem0 srcBase dstBase n hwrap_dst hdisj with
    ⟨hscal_in, hscal_out⟩
  intro a
  by_cases hin : inArrayRange s dstBase n a
  · rcases hin with ⟨i, hi, rfl⟩
    rw [hrvv_in i hi, hscal_in i hi]
  · rw [hrvv_out a hin, hscal_out a hin]

/-! ============================================================================
    Section 5: Explicit Fail-Closed Negative Controls (`¬ ...`)
    ============================================================================ -/

/-- Negative Control 1: `sh2add` (stride 4) does NOT match 8-byte `base + idx * 8` scaling. -/
theorem neg_sh2add_ne_stride8 :
    ¬ (∀ idx base : BitVec 64, sh2add idx base = base + idx * 8#64) := by
  intro h
  have h1 := h 1#64 0x1000#64
  revert h1
  decide

/-- Negative Control 2: Fusing `slli x0, idx, 3; add rd, base, x0` into `sh3add rd, idx, base`
    is UNSOUND when `tmp = x0` because writes to `x0` are discarded! -/
theorem neg_slli_add_fusion_unsound_when_tmp_x0 :
    ∃ (rf : RegFile) (rd idx base : Reg),
      rd ≠ x0 ∧
      readReg (execAddrProg rf [.slli x0 idx 3, .add rd base x0]) rd ≠
      readReg (execAddrProg rf [.shNadd .sh3 rd idx base]) rd := by
  refine ⟨fun r => if r = ⟨1, by decide⟩ then 5#64 else 0#64,
    ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, by decide, ?_⟩
  decide

/-- Negative Control 3: Signed `zbbMin` and unsigned `zbbMinu` diverge on negative 64-bit values
    (e.g. `0xFFFF_FFFF_FFFF_FFFF` vs `1#64`). -/
theorem neg_zbb_min_ne_minu :
    zbbMin (BitVec.allOnes 64) 1#64 ≠ zbbMinu (BitVec.allOnes 64) 1#64 := by
  decide

/-- Negative Control 4: Unordered tree reduction (`vfredusum.vs`) is NOT equivalent to
    strict left-to-right `vfredosum.vs` for non-associative operations (like IEEE-754 `fadd`).
    Witnessed with integer subtraction `(a - b)` on `[10, 3, 2, 1]`:
    left-to-right `(((0 - 10) - 3) - 2) - 1 = -16`, whereas pairwise tree `0 - ((10 - 3) - (2 - 1)) = -6`. -/
theorem neg_unordered_tree_reduce_diverges :
    let fadd : Int → Int → Int := fun a b => a - b
    let xs : List Int := [10, 3, 2, 1]
    let ordered := rvvStripMineOrderedReduce (vlMaxPolicy 2 (by omega)) fadd 0 xs
    let tree    := fadd 0 (fadd (fadd 10 3) (fadd 2 1))
    ordered ≠ tree := by
  simp only
  rw [rvvStripMineOrderedReduce_eq_scalar]
  decide

/-- Negative Control 5: Without disjointness (`dstBase = srcBase + 8`, overlapping by 1 element),
    strip-mined `VL = 2` diverges from scalar `VL = 1` on `f(x) = x + 1`!
    - Scalar (`VL = 1`): reads `mem[0]=10`, writes `mem[1]=11`; then reads `mem[1]=11`, writes `mem[2]=12`.
    - Vector (`VL = 2`): loads `[mem[0]=10, mem[1]=20]` simultaneously, writes `mem[1]=11, mem[2]=21`!
    This proves why Zed's `rc == 1` no-alias guarantee is mathematically required. -/
theorem neg_overlap_breaks_strip_mine_equiv :
    let mem0 : ElemMem Nat := fun a =>
      if a = 0#64 then 10 else if a = 8#64 then 20 else 0
    let f : Nat → Nat := fun x => x + 1
    let rvvMem   := (execZbaRvvLoop (vlMaxPolicy 2 (by omega)) .sh3 f ⟨mem0, 0#64, 8#64⟩ 2).mem
    let scalMem  := execScalarLoop .sh3 f mem0 0#64 8#64 2
    rvvMem 16#64 ≠ scalMem 16#64 := by
  simp only
  rw [execZbaRvvLoop]
  have hvl : (vlMaxPolicy 2 (by omega)).vl 2 = 2 := by decide
  simp only [hvl, Nat.sub_self]
  rw [execZbaRvvLoop]
  decide

/-- Negative Control 6: A broken `vsetvli` policy returning `vl = 0` for `avl > 0` violates
    the RVV 1.0 forward-progress contract (cannot instantiate `VsetvliPolicy`). -/
theorem neg_zero_vl_violates_progress :
    ¬ (∃ p : VsetvliPolicy, p.vl 4 = 0) := by
  rintro ⟨p, hp⟩
  have hpos := p.vl_pos 4 (by omega)
  omega

/-! ============================================================================
    Section 6: Master Soundness Theorem
    ============================================================================ -/

/-- Master soundness theorem packaging all RV64 `Zba` `sh{1,2,3}add`, `Zbb` `minu` clamping,
    and arbitrary-VL RVV 1.0 `vsetvli` strip-mined loop equivalence guarantees. -/
theorem rv64_rvv_zba_zbb_vec_sound_master :
    -- (1) Exact Zba sh1add / sh2add / sh3add 64-bit modular addressing
    (∀ idx base : BitVec 64,
      sh1add idx base = base + idx * 2#64 ∧
      sh2add idx base = base + idx * 4#64 ∧
      sh3add idx base = base + idx * 8#64) ∧
    -- (2) Additive pointer-advancement recurrence for strip-mined loops
    (∀ (k : Nat) (idx vl base : BitVec 64),
      shNadd k (idx + vl) base = shNadd k vl (shNadd k idx base)) ∧
    -- (3) Machine-level `slli + add` -> `sh{1,2,3}add` fusion soundness
    (∀ (rf : RegFile) (s : ZbaScale) (tmp rd idx base : Reg),
      tmp ≠ x0 → tmp ≠ base →
      eqOutside tmp
        (execAddrProg rf [.slli tmp idx s.shiftNat, .add rd base tmp])
        (execAddrProg rf [.shNadd s rd idx base])) ∧
    -- (4) Zba R-type encode/decode bijection
    (∀ (s : ZbaScale) (rd rs1 rs2 : Reg),
      decodeZbaRType (encodeZbaRType s rd rs1 rs2) = some (s, rd, rs1, rs2)) ∧
    -- (5) Zbb `minu` saturating VL clamp semantics
    (∀ avl vlmax : BitVec 64,
      (zbbMinu avl vlmax).toNat = Nat.min avl.toNat vlmax.toNat) ∧
    -- (6) Arbitrary-VL RVV strip-mined unary map equivalence
    (∀ (pol : VsetvliPolicy) (f : BitVec 64 → BitVec 64) (xs : List (BitVec 64)),
      rvvStripMineMap pol f xs = xs.map f) ∧
    -- (7) Arbitrary-VL RVV strip-mined binary zip equivalence
    (∀ (pol : VsetvliPolicy) (op : BitVec 64 → BitVec 64 → BitVec 64) (xs ys : List (BitVec 64)),
      rvvStripMineZipWith pol op xs ys = List.zipWith op xs ys) ∧
    -- (8) Arbitrary-VL strict-IEEE `vfredosum.vs` ordered reduction equivalence (non-associative)
    (∀ (pol : VsetvliPolicy) (fadd : BitVec 64 → BitVec 64 → BitVec 64)
       (init : BitVec 64) (xs : List (BitVec 64)),
      rvvStripMineOrderedReduce pol fadd init xs = xs.foldl fadd init) ∧
    -- (9) End-to-end Zba pointer-scaling + RVV strip-mined memory loop equivalence
    (∀ (pol : VsetvliPolicy) (s : ZbaScale) (f : BitVec 64 → BitVec 64)
       (mem0 : ElemMem (BitVec 64)) (srcBase dstBase : BitVec 64) (n : Nat),
      noWrap s dstBase n →
      disjointRanges s srcBase dstBase n →
      ∀ a : BitVec 64,
        (execZbaRvvLoop pol s f ⟨mem0, srcBase, dstBase⟩ n).mem a =
          execScalarLoop s f mem0 srcBase dstBase n a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx base
    exact ⟨sh1add_eq_add_mul2 idx base, sh2add_eq_add_mul4 idx base, sh3add_eq_add_mul8 idx base⟩
  · exact shNadd_step
  · exact zba_slli_add_fusion_sound
  · exact decode_encode_zba_roundtrip
  · exact zbbMinu_toNat
  · exact rvvStripMineMap_eq_scalar
  · exact rvvStripMineZipWith_eq_scalar
  · exact rvvStripMineOrderedReduce_eq_scalar
  · exact zbaRvvLoop_eq_scalar

end ZedVerify.Rv64RvvZbaZbbVecSound
