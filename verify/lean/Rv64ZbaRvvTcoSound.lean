/-
  Wave 83 (`w83_lean_02_rv64_zba_rvv_tco`) — Zero-Trust Lean 4.36.0 Formal Soundness Proof
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Rv64ZbaRvvTcoSound.lean

  RISC-V 64 `Zba` (`sh1add`/`sh2add`/`sh3add`), Non-Contracting RVV 1.0 `f64` Vector Loop Split
  (`n = q * vl + r`), and Sibling Tail-Call Stack Conservation with Perceus Drop-Before-`jal`
  Soundness:

  Formalizes and verifies the three core invariants implemented in
  `zed/backend/riscv64_full/rv64_zba_rvv_tco_opt.zed`:
    1. **RV64 `Zba` `sh1add`/`sh2add`/`sh3add` Address Identity & Folding Soundness**:
       For all 64-bit `BitVec 64` operands `idx, base` and scales `s ∈ {sh1, sh2, sh3}`:
         - `(idx <<< s.shift) + base = base + idx * (2^s.shift)` in exact 64-bit modular
           arithmetic (`BitVec 64`), and exact natural arithmetic whenever no 64-bit wrap occurs.
         - Folding the 2-instruction sequence `slli tmp, idx, k; add rd, base, tmp` into the
           1-instruction `Zba` word `sh{1,2,3}add rd, idx, base` produces bit-identical `rd` and
           preserves every non-`tmp` register (and the entire register file when `tmp = rd`),
           provided `tmp ≠ x0`, `tmp ≠ base`, and `rd ≠ x0`.
         - The RV64 R-type encoding (`opcode = 0x33`, `funct3 = 2 * shift`, `funct7 = 0x10`)
           decodes losslessly back to `(scale, rd, idx, base)`.
         - The RVV `f64` pointer-advance idiom `sh3add ptr, vl, ptr` equals `ptr + vl * 8`.
    2. **RVV 1.0 Non-Contracting `f64` Vector Loop Split (`n = q * vl + r`)**:
       For all element counts `n : Nat` and positive vector lengths `vl > 0`:
         - Euclidean loop split `n = (n / vl) * vl + (n % vl)` with `n % vl < vl` is exact and
           unique.
         - VLA `vsetvli` strip-mining (`step = min rem vl`) emits exactly `q = n / vl` full
           vector chunks of width `vl` plus at most one tail chunk of width `r = n % vl`, with
           chunk sum equal to `n` and total byte pointer advance equal to `n * 8`.
         - Evaluating `a[i] * b[i] + c[i]` via separate non-contracting `vfmul.vv` + `vfadd.vv`
           over the VLA chunks is bit-for-bit identical to scalar IEEE-754 evaluation for ANY
           underlying `(fmul, fadd)` operations (without assuming associativity, commutativity,
           or FMA contraction).
         - Strict `allow_approx = false` rejects silent `vfmacc.vv` / `fmadd.d` fail-closed.
    3. **Tail-Call Stack Conservation with Perceus Drop-Before-`jal`**:
       - Executing all `pendingRcDrops` Perceus drops strictly before epilogue + `jal x0, target`
         guarantees zero leaked heap RC objects (`pendingRcDrops = 0`, `liveHeapRc` reduced by
         exact drop count).
       - Prologue (`sp - frame`) + body + epilogue (`sp + frame`) + `jal x0, target` conserves
         the exact 64-bit stack pointer `sp` and preserves LP64D 16-byte alignment (`sp % 16 = 0`)
         and caller return address `ra` (`x1`).
       - By induction on any chain of `N` consecutive tail calls, stack depth stays constant
         `O(1)` (`depth = depth0`) and RC leaks stay `0`, whereas non-TCO calls grow stack depth
         to `depth0 + N`.
       - Rewriting `[jal ra, orig_imm; <epi_len words>; ret]` to `[<epi_len words>; jal x0,
         orig_imm - epi_len * 4]` lands at the exact same target PC.
    4. **`@cryptosafe` Verbatim Preservation & Fail-Closed Negative Controls**:
       Four constructive counterexamples prove necessity of `tmp ≠ base`, non-contracting FMA
       rejection, Perceus drop-before-`jal`, and 16-byte stack frame alignment.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/Rv64ZbaRvvTcoSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/Rv64ZbaRvvTcoSound.lean
-/

namespace ZedVerify.Rv64ZbaRvvTcoSound

/-! ## Section 1: RV64 `Zba` Scale Model & 64-Bit Address Identity -/

/-- Valid RV64 `Zba` scaled-addition shifts (`sh1add` = 1, `sh2add` = 2, `sh3add` = 3). -/
inductive ZbaScale where
  | sh1
  | sh2
  | sh3
  deriving DecidableEq, Repr

/-- Shift amount `k ∈ {1, 2, 3}` for `sh{1,2,3}add`. -/
def ZbaScale.shiftNat : ZbaScale → Nat
  | .sh1 => 1
  | .sh2 => 2
  | .sh3 => 3

/-- Element byte stride `2^k ∈ {2, 4, 8}` for `sh{1,2,3}add`. -/
def ZbaScale.strideNat : ZbaScale → Nat
  | .sh1 => 2
  | .sh2 => 4
  | .sh3 => 8

/-- 64-bit bitvector stride constant `2#64`, `4#64`, `8#64`. -/
def ZbaScale.stride64 : ZbaScale → BitVec 64
  | .sh1 => 2#64
  | .sh2 => 4#64
  | .sh3 => 8#64

/-- RV64 `Zba` R-type `funct3` field (`scale_shift * 2 ∈ {2, 4, 6}`). -/
def ZbaScale.funct3 : ZbaScale → Nat
  | .sh1 => 2
  | .sh2 => 4
  | .sh3 => 6

/-- Architectural semantics of RV64 `sh1add rd, idx, base`: `rd := (idx <<< 1) + base`. -/
def evalSh1Add (idx base : BitVec 64) : BitVec 64 :=
  (idx <<< 1) + base

/-- Architectural semantics of RV64 `sh2add rd, idx, base`: `rd := (idx <<< 2) + base`. -/
def evalSh2Add (idx base : BitVec 64) : BitVec 64 :=
  (idx <<< 2) + base

/-- Architectural semantics of RV64 `sh3add rd, idx, base`: `rd := (idx <<< 3) + base`. -/
def evalSh3Add (idx base : BitVec 64) : BitVec 64 :=
  (idx <<< 3) + base

/-- Unified architectural semantics of RV64 `sh{1,2,3}add rd, idx, base`. -/
def evalShAdd (s : ZbaScale) (idx base : BitVec 64) : BitVec 64 :=
  (idx <<< s.shiftNat) + base

theorem shiftLeft_one_eq_mul_two (x : BitVec 64) :
    x <<< 1 = x * 2#64 := by
  bv_omega

theorem shiftLeft_two_eq_mul_four (x : BitVec 64) :
    x <<< 2 = x * 4#64 := by
  bv_omega

theorem shiftLeft_three_eq_mul_eight (x : BitVec 64) :
    x <<< 3 = x * 8#64 := by
  bv_omega

theorem shiftLeft_scale_eq_mul_stride (s : ZbaScale) (x : BitVec 64) :
    x <<< s.shiftNat = x * s.stride64 := by
  cases s with
  | sh1 => exact shiftLeft_one_eq_mul_two x
  | sh2 => exact shiftLeft_two_eq_mul_four x
  | sh3 => exact shiftLeft_three_eq_mul_eight x

/-- Exact 64-bit address identity for RV64 `sh1add`: `(idx <<< 1) + base = base + idx * 2`. -/
theorem sh1add_addr_identity (idx base : BitVec 64) :
    evalSh1Add idx base = base + idx * 2#64 := by
  unfold evalSh1Add
  rw [shiftLeft_one_eq_mul_two, BitVec.add_comm]

/-- Exact 64-bit address identity for RV64 `sh2add`: `(idx <<< 2) + base = base + idx * 4`. -/
theorem sh2add_addr_identity (idx base : BitVec 64) :
    evalSh2Add idx base = base + idx * 4#64 := by
  unfold evalSh2Add
  rw [shiftLeft_two_eq_mul_four, BitVec.add_comm]

/-- Exact 64-bit address identity for RV64 `sh3add`: `(idx <<< 3) + base = base + idx * 8`. -/
theorem sh3add_addr_identity (idx base : BitVec 64) :
    evalSh3Add idx base = base + idx * 8#64 := by
  unfold evalSh3Add
  rw [shiftLeft_three_eq_mul_eight, BitVec.add_comm]

/-- Unified RV64 `Zba` `sh1add`/`sh2add`/`sh3add` 64-bit address identity. -/
theorem shadd_addr_identity (s : ZbaScale) (idx base : BitVec 64) :
    evalShAdd s idx base = base + idx * s.stride64 := by
  unfold evalShAdd
  rw [shiftLeft_scale_eq_mul_stride, BitVec.add_comm]

/-- Exact modular `Nat` value of `sh{1,2,3}add`. -/
theorem shadd_toNat_mod (s : ZbaScale) (idx base : BitVec 64) :
    (evalShAdd s idx base).toNat = (base.toNat + idx.toNat * s.strideNat) % 2 ^ 64 := by
  rw [shadd_addr_identity]
  cases s <;> simp [ZbaScale.stride64, ZbaScale.strideNat, BitVec.toNat_add, BitVec.toNat_mul,
    Nat.add_mod_mod]

/-- When `base + idx * 2^k < 2^64`, `sh{1,2,3}add` computes the exact unwrapped natural address. -/
theorem shadd_toNat_no_overflow (s : ZbaScale) (idx base : BitVec 64)
    (hNoWrap : base.toNat + idx.toNat * s.strideNat < 2 ^ 64) :
    (evalShAdd s idx base).toNat = base.toNat + idx.toNat * s.strideNat := by
  rw [shadd_toNat_mod, Nat.mod_eq_of_lt hNoWrap]

/-- RVV `f64` pointer-advance identity: `sh3add ptr, vl, ptr` advances `ptr` by `vl * 8` bytes. -/
theorem sh3add_f64_ptr_advance (ptr vl : BitVec 64) :
    evalSh3Add vl ptr = ptr + vl * 8#64 :=
  sh3add_addr_identity vl ptr

/-- Repeated `sh3add` pointer advances across chunks accumulate to exact `total_elems * 8` bytes. -/
theorem sh3add_ptr_advance_chunks (ptr : BitVec 64) (chunks : List Nat) :
    chunks.foldl (fun p c => evalSh3Add (BitVec.ofNat 64 c) p) ptr =
      ptr + BitVec.ofNat 64 (chunks.sum * 8) := by
  induction chunks generalizing ptr with
  | nil =>
      simp
  | cons c cs ih =>
      simp only [List.foldl_cons, List.sum_cons]
      rw [sh3add_f64_ptr_advance, ih]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      have hMod : (c % 2 ^ 64 * (8 % 2 ^ 64)) % 2 ^ 64 = (c * 8) % 2 ^ 64 := by
        exact (Nat.mul_mod c 8 (2 ^ 64)).symm
      rw [hMod, Nat.add_mul]
      omega

/-! ## Section 2: RV64 Register File & `slli + add` → `sh{1,2,3}add` Folding Soundness -/

/-- RV64 32-register integer file (`x0`..`x31`). -/
abbrev RegFile := Fin 32 → BitVec 64

/-- Architectural read from RV64 GPR (`x0` is hardwired to `0#64`). -/
def readReg (rf : RegFile) (r : Fin 32) : BitVec 64 :=
  if r.val = 0 then 0#64 else rf r

/-- Architectural write to RV64 GPR (writes to `x0` are discarded). -/
def writeReg (rf : RegFile) (r : Fin 32) (v : BitVec 64) : RegFile :=
  if r.val = 0 then rf else fun i => if i = r then v else rf i

theorem readReg_writeReg_same (rf : RegFile) (r : Fin 32) (v : BitVec 64) (hr : r.val ≠ 0) :
    readReg (writeReg rf r v) r = v := by
  simp [readReg, writeReg, hr]

theorem readReg_writeReg_other (rf : RegFile) (r i : Fin 32) (v : BitVec 64) (hne : i ≠ r) :
    readReg (writeReg rf r v) i = readReg rf i := by
  by_cases hr : r.val = 0
  · simp [writeReg, hr]
  · by_cases hi : i.val = 0
    · simp [readReg, hi]
    · simp [readReg, writeReg, hr, hi, hne]

/-- Execute the unoptimized 2-instruction sequence `slli tmp, idx, k; add rd, base, tmp`. -/
def execSlliAdd (rf : RegFile) (s : ZbaScale) (rd base idx tmp : Fin 32) : RegFile :=
  let vShift := readReg rf idx <<< s.shiftNat
  let rf1 := writeReg rf tmp vShift
  let vSum := readReg rf1 base + readReg rf1 tmp
  writeReg rf1 rd vSum

/-- Execute the folded 1-instruction RV64 `Zba` instruction `sh{1,2,3}add rd, idx, base`. -/
def execShAddInst (rf : RegFile) (s : ZbaScale) (rd base idx : Fin 32) : RegFile :=
  let vRes := evalShAdd s (readReg rf idx) (readReg rf base)
  writeReg rf rd vRes

/-- Folding `slli tmp, idx, k; add rd, base, tmp` into `sh{1,2,3}add rd, idx, base` produces
    the exact same result in `rd` whenever `tmp ≠ x0`, `tmp ≠ base`, and `rd ≠ x0`. -/
theorem zba_fold_rd_exact (rf : RegFile) (s : ZbaScale) (rd base idx tmp : Fin 32)
    (hRd : rd.val ≠ 0) (hTmp : tmp.val ≠ 0) (hNoClobber : base ≠ tmp) :
    readReg (execSlliAdd rf s rd base idx tmp) rd =
      readReg (execShAddInst rf s rd base idx) rd := by
  unfold execSlliAdd execShAddInst evalShAdd
  rw [readReg_writeReg_same _ rd _ hRd]
  rw [readReg_writeReg_same _ rd _ hRd]
  rw [readReg_writeReg_other rf tmp base _ hNoClobber]
  rw [readReg_writeReg_same rf tmp _ hTmp]
  rw [BitVec.add_comm]

/-- Folding `slli tmp, idx, k; add rd, base, tmp` into `sh{1,2,3}add rd, idx, base` agrees on
    every register `r ≠ tmp` (so when `tmp` is dead or `tmp = rd`, the entire state matches). -/
theorem zba_fold_non_tmp_exact (rf : RegFile) (s : ZbaScale) (rd base idx tmp r : Fin 32)
    (hRd : rd.val ≠ 0) (hTmp : tmp.val ≠ 0) (hNoClobber : base ≠ tmp)
    (hLive : r ≠ tmp ∨ r = rd) :
    readReg (execSlliAdd rf s rd base idx tmp) r =
      readReg (execShAddInst rf s rd base idx) r := by
  by_cases hEq : r = rd
  · subst hEq
    exact zba_fold_rd_exact rf s r base idx tmp hRd hTmp hNoClobber
  · have hNeTmp : r ≠ tmp := by
      rcases hLive with h | h
      · exact h
      · exact absurd h hEq
    unfold execSlliAdd execShAddInst
    rw [readReg_writeReg_other _ rd r _ hEq]
    rw [readReg_writeReg_other _ rd r _ hEq]
    rw [readReg_writeReg_other rf tmp r _ hNeTmp]

/-- When `tmp = rd` (typical in-place destination reuse), the folded `sh{1,2,3}add` produces
    an observationally identical register file across all 32 registers. -/
theorem zba_fold_inplace_full_regfile_eq (rf : RegFile) (s : ZbaScale) (rd base idx : Fin 32)
    (hRd : rd.val ≠ 0) (hNoClobber : base ≠ rd) :
    ∀ r : Fin 32,
      readReg (execSlliAdd rf s rd base idx rd) r =
        readReg (execShAddInst rf s rd base idx) r := by
  intro r
  apply zba_fold_non_tmp_exact rf s rd base idx rd r hRd hRd hNoClobber
  by_cases h : r = rd
  · exact Or.inr h
  · exact Or.inl h

/-! ## Section 3: RV64 `Zba` 32-Bit R-Type Encoding Round-Trip -/

/-- Exact RV64 R-type 32-bit instruction word encoder for `sh{1,2,3}add`
    (`opcode = 0x33`, `funct3 = 2 * shift`, `funct7 = 0x10`, matching `rv64_zba_encode_shadd`). -/
def encodeZbaShAddWord (s : ZbaScale) (rd idx base : Fin 32) : BitVec 32 :=
  (BitVec.ofNat 32 0x10 <<< 25) |||
  (BitVec.ofNat 32 base.val <<< 20) |||
  (BitVec.ofNat 32 idx.val <<< 15) |||
  (BitVec.ofNat 32 s.funct3 <<< 12) |||
  (BitVec.ofNat 32 rd.val <<< 7) |||
  BitVec.ofNat 32 0x33

/-- Decoded RV64 `Zba` `sh{1,2,3}add` instruction fields. -/
structure DecodedZba where
  scale : ZbaScale
  rd : Fin 32
  idx : Fin 32
  base : Fin 32
  deriving DecidableEq, Repr

/-- Exact 32-bit RV64 `Zba` `sh{1,2,3}add` decoder. -/
def decodeZbaShAddWord (w : BitVec 32) : Option DecodedZba :=
  let opcode := (w &&& 0x7F#32).toNat
  let rd := ((w >>> 7) &&& 0x1F#32).toNat
  let funct3 := ((w >>> 12) &&& 0x7#32).toNat
  let idx := ((w >>> 15) &&& 0x1F#32).toNat
  let base := ((w >>> 20) &&& 0x1F#32).toNat
  let funct7 := ((w >>> 25) &&& 0x7F#32).toNat
  if opcode = 0x33 ∧ funct7 = 0x10 then
    if hRd : rd < 32 then
      if hIdx : idx < 32 then
        if hBase : base < 32 then
          match funct3 with
          | 2 => some ⟨.sh1, ⟨rd, hRd⟩, ⟨idx, hIdx⟩, ⟨base, hBase⟩⟩
          | 4 => some ⟨.sh2, ⟨rd, hRd⟩, ⟨idx, hIdx⟩, ⟨base, hBase⟩⟩
          | 6 => some ⟨.sh3, ⟨rd, hRd⟩, ⟨idx, hIdx⟩, ⟨base, hBase⟩⟩
          | _ => none
        else none
      else none
    else none
  else none

/-- Every encoded RV64 `Zba` `sh1add`/`sh2add`/`sh3add` word decodes losslessly back to its
    exact `(scale, rd, idx, base)` fields. -/
theorem nat_shift_or_eq_add (a b k : Nat) (ha : a < 2 ^ k) :
    (b <<< k) ||| a = b * 2 ^ k + a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.mul_comm b (2 ^ k),
      Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul]
  by_cases hi : i < k
  · simp [hi]; intro hGe; omega
  · have hGe : k ≤ i := Nat.le_of_not_lt hi
    have hZero : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hGe))
    simp [hi, hGe, hZero]

theorem bv32_toNat_and_mask (w : BitVec 32) (m : Nat) (hm : m ≤ 32) :
    (w &&& BitVec.ofNat 32 (2 ^ m - 1)).toNat = w.toNat % 2 ^ m := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  have hLt : 2 ^ m - 1 < 2 ^ 32 := by
    have hPow : 2 ^ m ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hm
    omega
  rw [Nat.mod_eq_of_lt hLt, Nat.and_two_pow_sub_one_eq_mod]

theorem encodeZbaShAddWord_toNat (s : ZbaScale) (rd idx base : Fin 32) :
    (encodeZbaShAddWord s rd idx base).toNat =
      0x10 * 2 ^ 25 + base.val * 2 ^ 20 + idx.val * 2 ^ 15 +
      s.funct3 * 2 ^ 12 + rd.val * 2 ^ 7 + 0x33 := by
  have hRdLt : rd.val < 32 := rd.isLt
  have hIdxLt : idx.val < 32 := idx.isLt
  have hBaseLt : base.val < 32 := base.isLt
  have hF3Lt : s.funct3 < 8 := by cases s <;> decide
  unfold encodeZbaShAddWord
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have h1 : 0x10 % 2 ^ 32 = 0x10 := by decide
  have h2 : base.val % 2 ^ 32 = base.val := Nat.mod_eq_of_lt (by omega)
  have h3 : idx.val % 2 ^ 32 = idx.val := Nat.mod_eq_of_lt (by omega)
  have h4 : s.funct3 % 2 ^ 32 = s.funct3 := Nat.mod_eq_of_lt (by omega)
  have h5 : rd.val % 2 ^ 32 = rd.val := Nat.mod_eq_of_lt (by omega)
  have h6 : 0x33 % 2 ^ 32 = 0x33 := by decide
  rw [h1, h2, h3, h4, h5, h6]
  have hm1 : (0x10 <<< 25) % 2 ^ 32 = 0x10 <<< 25 := by decide
  have hm2 : (base.val <<< 20) % 2 ^ 32 = base.val <<< 20 := by
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have hm3 : (idx.val <<< 15) % 2 ^ 32 = idx.val <<< 15 := by
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have hm4 : (s.funct3 <<< 12) % 2 ^ 32 = s.funct3 <<< 12 := by
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have hm5 : (rd.val <<< 7) % 2 ^ 32 = rd.val <<< 7 := by
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [hm1, hm2, hm3, hm4, hm5]
  have step1 : (0x10 <<< 25) ||| (base.val <<< 20) = (0x10 * 2 ^ 5 + base.val) <<< 20 := by
    have : 0x10 <<< 25 = (0x10 <<< 5) <<< 20 := by decide
    rw [this, ← Nat.shiftLeft_or_distrib, nat_shift_or_eq_add base.val 0x10 5 (by omega)]
  have step2 : ((0x10 * 2 ^ 5 + base.val) <<< 20) ||| (idx.val <<< 15) =
      ((0x10 * 2 ^ 5 + base.val) * 2 ^ 5 + idx.val) <<< 15 := by
    have hSh : (0x10 * 2 ^ 5 + base.val) <<< 20 = ((0x10 * 2 ^ 5 + base.val) <<< 5) <<< 15 := by
      simp [Nat.shiftLeft_eq]; omega
    rw [hSh, ← Nat.shiftLeft_or_distrib, nat_shift_or_eq_add idx.val _ 5 (by omega)]
  have step3 : (((0x10 * 2 ^ 5 + base.val) * 2 ^ 5 + idx.val) <<< 15) ||| (s.funct3 <<< 12) =
      (((0x10 * 2 ^ 5 + base.val) * 2 ^ 5 + idx.val) * 2 ^ 3 + s.funct3) <<< 12 := by
    have hSh : ((0x10 * 2 ^ 5 + base.val) * 2 ^ 5 + idx.val) <<< 15 =
        (((0x10 * 2 ^ 5 + base.val) * 2 ^ 5 + idx.val) <<< 3) <<< 12 := by
      simp [Nat.shiftLeft_eq]; omega
    rw [hSh, ← Nat.shiftLeft_or_distrib, nat_shift_or_eq_add s.funct3 _ 3 (by omega)]
  have step4 : ((((0x10 * 2 ^ 5 + base.val) * 2 ^ 5 + idx.val) * 2 ^ 3 + s.funct3) <<< 12) |||
      (rd.val <<< 7) =
      ((((0x10 * 2 ^ 5 + base.val) * 2 ^ 5 + idx.val) * 2 ^ 3 + s.funct3) * 2 ^ 5 + rd.val) <<< 7 := by
    have hSh : (((0x10 * 2 ^ 5 + base.val) * 2 ^ 5 + idx.val) * 2 ^ 3 + s.funct3) <<< 12 =
        ((((0x10 * 2 ^ 5 + base.val) * 2 ^ 5 + idx.val) * 2 ^ 3 + s.funct3) <<< 5) <<< 7 := by
      simp [Nat.shiftLeft_eq]; omega
    rw [hSh, ← Nat.shiftLeft_or_distrib, nat_shift_or_eq_add rd.val _ 5 (by omega)]
  rw [step1, step2, step3, step4, nat_shift_or_eq_add 0x33 _ 7 (by decide)]
  omega

theorem zba_encode_decode_roundtrip (s : ZbaScale) (rd idx base : Fin 32) :
    decodeZbaShAddWord (encodeZbaShAddWord s rd idx base) = some ⟨s, rd, idx, base⟩ := by
  have hRdLt : rd.val < 32 := rd.isLt
  have hIdxLt : idx.val < 32 := idx.isLt
  have hBaseLt : base.val < 32 := base.isLt
  have hF3Lt : s.funct3 < 8 := by cases s <;> decide
  have hW := encodeZbaShAddWord_toNat s rd idx base
  have hOp : (encodeZbaShAddWord s rd idx base &&& 0x7F#32).toNat = 0x33 := by
    have := bv32_toNat_and_mask (encodeZbaShAddWord s rd idx base) 7 (by decide)
    change (encodeZbaShAddWord s rd idx base &&& BitVec.ofNat 32 (2 ^ 7 - 1)).toNat = 0x33
    rw [this, hW]; omega
  have hF7 : ((encodeZbaShAddWord s rd idx base >>> 25) &&& 0x7F#32).toNat = 0x10 := by
    have := bv32_toNat_and_mask (encodeZbaShAddWord s rd idx base >>> 25) 7 (by decide)
    change ((encodeZbaShAddWord s rd idx base >>> 25) &&& BitVec.ofNat 32 (2 ^ 7 - 1)).toNat = 0x10
    rw [this, BitVec.toNat_ushiftRight, hW]; omega
  have hRdEx : ((encodeZbaShAddWord s rd idx base >>> 7) &&& 0x1F#32).toNat = rd.val := by
    have := bv32_toNat_and_mask (encodeZbaShAddWord s rd idx base >>> 7) 5 (by decide)
    change ((encodeZbaShAddWord s rd idx base >>> 7) &&& BitVec.ofNat 32 (2 ^ 5 - 1)).toNat = rd.val
    rw [this, BitVec.toNat_ushiftRight, hW]; omega
  have hIdxEx : ((encodeZbaShAddWord s rd idx base >>> 15) &&& 0x1F#32).toNat = idx.val := by
    have := bv32_toNat_and_mask (encodeZbaShAddWord s rd idx base >>> 15) 5 (by decide)
    change ((encodeZbaShAddWord s rd idx base >>> 15) &&& BitVec.ofNat 32 (2 ^ 5 - 1)).toNat = idx.val
    rw [this, BitVec.toNat_ushiftRight, hW]; omega
  have hBaseEx : ((encodeZbaShAddWord s rd idx base >>> 20) &&& 0x1F#32).toNat = base.val := by
    have := bv32_toNat_and_mask (encodeZbaShAddWord s rd idx base >>> 20) 5 (by decide)
    change ((encodeZbaShAddWord s rd idx base >>> 20) &&& BitVec.ofNat 32 (2 ^ 5 - 1)).toNat = base.val
    rw [this, BitVec.toNat_ushiftRight, hW]; omega
  have hF3 : ((encodeZbaShAddWord s rd idx base >>> 12) &&& 0x7#32).toNat = s.funct3 := by
    have := bv32_toNat_and_mask (encodeZbaShAddWord s rd idx base >>> 12) 3 (by decide)
    change ((encodeZbaShAddWord s rd idx base >>> 12) &&& BitVec.ofNat 32 (2 ^ 3 - 1)).toNat = s.funct3
    rw [this, BitVec.toNat_ushiftRight, hW]; omega
  unfold decodeZbaShAddWord
  simp only [hOp, hF7, hRdEx, hIdxEx, hBaseEx, hF3, hRdLt, hIdxLt, hBaseLt, and_self, ↓reduceIte,
    ↓reduceDIte]
  cases s <;> rfl

/-! ## Section 4: RVV 1.0 Non-Contracting `f64` Vector Loop Split (`n = q * vl + r`) -/

/-- Canonical RVV 1.0 `vtypei` immediate for `e64, m1, ta, ma` (`0x0D8 = 216`). -/
def RVV_VTYPE_E64_M1_TAMA : Nat := 0x0D8

/-- Architectural `vsetvli` VL selection rule for `vlmax > 0`: `vl = min avl vlmax`. -/
def vsetvliStep (avl vlmax : Nat) : Nat :=
  min avl vlmax

/-- Euclidean vector loop split identity: for any `n` and `vl > 0`,
    `n = (n / vl) * vl + (n % vl)` and `n % vl < vl`. -/
theorem rvv_loop_split_identity (n vl : Nat) (hVl : vl > 0) :
    n = (n / vl) * vl + (n % vl) ∧ n % vl < vl := by
  constructor
  · have h := Nat.div_add_mod n vl
    rw [Nat.mul_comm] at h
    exact h.symm
  · exact Nat.mod_lt n hVl

/-- Uniqueness of the RVV vector loop split `(q, r)` with `r < vl`. -/
theorem rvv_loop_split_unique (n vl q r : Nat) (hEq : n = q * vl + r) (hRem : r < vl) :
    q = n / vl ∧ r = n % vl := by
  have hVl : vl > 0 := Nat.lt_of_le_of_lt (Nat.zero_le r) hRem
  have h1 : n / vl = q := by
    rw [hEq, Nat.mul_comm q vl, Nat.mul_add_div hVl, Nat.div_eq_of_lt hRem, Nat.add_zero]
  have h2 : n % vl = r := by
    rw [hEq, Nat.mul_comm q vl, Nat.mul_add_mod, Nat.mod_eq_of_lt hRem]
  exact ⟨h1.symm, h2.symm⟩

/-- Exact sequence of active vector lengths (`vl`) produced by the RVV VLA `vsetvli` loop
    `while a4 != 0 { t0 = vsetvli(a4, vlmax); ...; a4 -= t0 }`. -/
def vlaChunks (n vlmax : Nat) (hVl : vlmax > 0) : List Nat :=
  if hZero : n = 0 then
    []
  else
    let step := vsetvliStep n vlmax
    have hPos : step > 0 := by
      unfold step vsetvliStep
      omega
    have hDec : n - step < n := by omega
    step :: vlaChunks (n - step) vlmax hVl
termination_by n

/-- Every VLA `vsetvli` chunk executes a strictly positive lane count bounded by `vlmax`. -/
theorem vlaChunks_bounded (n vlmax : Nat) (hVl : vlmax > 0) :
    ∀ c ∈ vlaChunks n vlmax hVl, 0 < c ∧ c ≤ vlmax := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold vlaChunks
    by_cases hZero : n = 0
    · simp [hZero]
    · simp only [hZero, ↓reduceDIte, List.mem_cons]
      intro c hc
      rcases hc with rfl | hTail
      · unfold vsetvliStep
        omega
      · have hStepPos : vsetvliStep n vlmax > 0 := by
          unfold vsetvliStep
          omega
        have hLt : n - vsetvliStep n vlmax < n := by omega
        exact ih (n - vsetvliStep n vlmax) hLt c hTail

/-- Exact decomposition theorem: RVV VLA `vsetvli` strip-mining produces exactly
    `q = n / vlmax` full-width `vlmax` vector iterations followed by an optional tail chunk
    of size `r = n % vlmax` (omitted iff `r = 0`). -/
theorem vlaChunks_eq_split (n vlmax : Nat) (hVl : vlmax > 0) :
    vlaChunks n vlmax hVl =
      List.replicate (n / vlmax) vlmax ++ (if n % vlmax = 0 then [] else [n % vlmax]) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold vlaChunks
    by_cases hZero : n = 0
    · subst hZero
      simp
    · simp only [hZero, ↓reduceDIte]
      by_cases hGe : vlmax ≤ n
      · have hStep : vsetvliStep n vlmax = vlmax := by
          unfold vsetvliStep
          omega
        rw [hStep]
        have hLt : n - vlmax < n := by omega
        rw [ih (n - vlmax) hLt]
        have hDiv : n / vlmax = (n - vlmax) / vlmax + 1 :=
          Nat.div_eq_sub_div hVl hGe
        have hMod : n % vlmax = (n - vlmax) % vlmax := by
          rw [Nat.mod_eq_sub_mod hGe]
        rw [hDiv, hMod, List.replicate_succ, List.cons_append]
      · have hLtVl : n < vlmax := by omega
        have hStep : vsetvliStep n vlmax = n := by
          unfold vsetvliStep
          omega
        rw [hStep, Nat.sub_self]
        unfold vlaChunks
        simp only [↓reduceDIte]
        have hDiv : n / vlmax = 0 := Nat.div_eq_of_lt hLtVl
        have hMod : n % vlmax = n := Nat.mod_eq_of_lt hLtVl
        simp [hDiv, hMod, hZero]

theorem list_sum_replicate_nat (k x : Nat) :
    (List.replicate k x).sum = k * x := by
  induction k with
  | zero => simp
  | succ m ih =>
      simp only [List.replicate_succ, List.sum_cons, ih]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- The sum of all RVV `vsetvli` chunks equals `n` exactly (every lane in `0..<n` covered once). -/
theorem vlaChunks_sum_eq (n vlmax : Nat) (hVl : vlmax > 0) :
    (vlaChunks n vlmax hVl).sum = n := by
  rw [vlaChunks_eq_split n vlmax hVl, List.sum_append, list_sum_replicate_nat]
  by_cases hMod : n % vlmax = 0
  · simp only [hMod, ↓reduceIte, List.sum_nil, Nat.add_zero]
    have hSplit := (rvv_loop_split_identity n vlmax hVl).1
    omega
  · simp only [hMod, ↓reduceIte, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hSplit := (rvv_loop_split_identity n vlmax hVl).1
    omega

/-- Total number of `vsetvli` iterations is `q` when `r = 0` and `q + 1` when `r > 0`. -/
theorem vlaChunks_length_eq (n vlmax : Nat) (hVl : vlmax > 0) :
    (vlaChunks n vlmax hVl).length = n / vlmax + (if n % vlmax = 0 then 0 else 1) := by
  rw [vlaChunks_eq_split n vlmax hVl, List.length_append, List.length_replicate]
  by_cases hMod : n % vlmax = 0 <;> simp [hMod]

/-- Abstract IEEE-754 `f64` algebra separating two-rounding `fmul`/`fadd` from single-rounding
    contracted `fma` (`vfmacc.vv`). No associativity or contraction law is assumed! -/
structure F64Ops (F : Type) where
  fmul : F → F → F
  fadd : F → F → F
  fma : F → F → F → F

/-- Reference scalar IEEE-754 `a[i] * b[i] + c[i]` (strict two-rounding, non-contracting). -/
def evalScalarF64Range {F : Type} (ops : F64Ops F) (a b c : Nat → F) (start len : Nat) : List F :=
  (List.range len).map fun j => ops.fadd (ops.fmul (a (start + j)) (b (start + j))) (c (start + j))

/-- One RVV 1.0 non-contracting `vfmul.vv` + `vfadd.vv` chunk of width `vl` starting at `start`. -/
def evalRvvNonContractChunk {F : Type} (ops : F64Ops F) (a b c : Nat → F) (start vl : Nat) :
    List F :=
  let vmul := (List.range vl).map fun j => ops.fmul (a (start + j)) (b (start + j))
  let vc := (List.range vl).map fun j => c (start + j)
  List.zipWith ops.fadd vmul vc

theorem evalRvvNonContractChunk_eq_scalar {F : Type} (ops : F64Ops F) (a b c : Nat → F)
    (start vl : Nat) :
    evalRvvNonContractChunk ops a b c start vl = evalScalarF64Range ops a b c start vl := by
  unfold evalRvvNonContractChunk evalScalarF64Range
  induction vl with
  | zero => simp
  | succ k ih =>
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil]
      rw [List.zipWith_append (by simp)]
      simp [ih]

/-- Execute the full RVV VLA strip-mined non-contracting loop across a chunk schedule. -/
def evalRvvChunks {F : Type} (ops : F64Ops F) (a b c : Nat → F) :
    Nat → List Nat → List F
  | _, [] => []
  | start, vl :: rest =>
      evalRvvNonContractChunk ops a b c start vl ++ evalRvvChunks ops a b c (start + vl) rest

theorem evalScalarF64Range_add {F : Type} (ops : F64Ops F) (a b c : Nat → F)
    (start m k : Nat) :
    evalScalarF64Range ops a b c start (m + k) =
      evalScalarF64Range ops a b c start m ++ evalScalarF64Range ops a b c (start + m) k := by
  unfold evalScalarF64Range
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [Nat.add_assoc]

theorem evalRvvChunks_eq_scalar {F : Type} (ops : F64Ops F) (a b c : Nat → F)
    (start : Nat) (chunks : List Nat) :
    evalRvvChunks ops a b c start chunks =
      evalScalarF64Range ops a b c start chunks.sum := by
  induction chunks generalizing start with
  | nil =>
      simp [evalRvvChunks, evalScalarF64Range]
  | cons vl rest ih =>
      simp only [evalRvvChunks, List.sum_cons]
      rw [evalRvvNonContractChunk_eq_scalar, ih (start + vl), ← evalScalarF64Range_add]

/-- Master RVV 1.0 Non-Contracting `f64` Equivalence Theorem:
    For ALL `n`, ALL hardware vector lengths `vlmax > 0`, and ALL `f64` inputs `a, b, c`,
    VLA `vsetvli` strip-mining with separate `vfmul.vv` + `vfadd.vv` produces the exact
    bit-for-bit identical output as scalar IEEE-754 evaluation `0..<n`. -/
theorem rvv_noncontract_f64_exact_equivalence {F : Type} (ops : F64Ops F) (a b c : Nat → F)
    (n vlmax : Nat) (hVl : vlmax > 0) :
    evalRvvChunks ops a b c 0 (vlaChunks n vlmax hVl) =
      evalScalarF64Range ops a b c 0 n := by
  rw [evalRvvChunks_eq_scalar, vlaChunks_sum_eq n vlmax hVl]

/-- Abstract RVV instruction stream opcode tag for contraction auditing. -/
inductive RvvStreamOp where
  | vsetvli
  | vle64_v
  | vse64_v
  | vfmul_vv
  | vfadd_vv
  | vfmacc_vv
  | fmadd_d
  | sh3add
  | slli
  | add
  | sub
  | bne
  | bge
  | jalr
  deriving DecidableEq, Repr

/-- Returns `true` iff an instruction is a contracting FMA (`vfmacc.vv` or scalar `fmadd.d`). -/
def isContractingFma : RvvStreamOp → Bool
  | .vfmacc_vv => true
  | .fmadd_d => true
  | _ => false

/-- Stream-level contraction predicate (matching `rv64_stream_has_contracting_fma`). -/
def streamHasContractingFma (stream : List RvvStreamOp) : Bool :=
  stream.any isContractingFma

/-- Strict non-contracting verifier (matching `rv64_stream_verify_noncontracting`):
    when `allowApprox = false`, any contracting FMA instruction is rejected fail-closed. -/
def verifyNonContracting (stream : List RvvStreamOp) (allowApprox : Bool) : Bool :=
  allowApprox || !streamHasContractingFma stream

/-- The canonical emitted non-contracting RVV 1.0 `f64` `a*b+c` kernel stream
    (matching `rv64_rvv_lower_f64_muladd_checked` with `request_fma = false`). -/
def canonicalRvvNonContractStream (useZba : Bool) : List RvvStreamOp :=
  let ptrAdv :=
    if useZba then
      [.sh3add, .sh3add, .sh3add, .sh3add]
    else
      [.slli, .add, .add, .add, .add]
  [.bge, .vsetvli, .vle64_v, .vle64_v, .vle64_v, .vfmul_vv, .vfadd_vv, .vse64_v] ++
    ptrAdv ++ [.sub, .bne, .jalr]

/-- Both Zba and non-Zba variants of the canonical RVV `f64` kernel pass strict non-contracting
    verification (`allowApprox = false`) with zero contracting FMA instructions. -/
theorem canonical_rvv_stream_strict_noncontracting (useZba : Bool) :
    streamHasContractingFma (canonicalRvvNonContractStream useZba) = false ∧
    verifyNonContracting (canonicalRvvNonContractStream useZba) false = true := by
  cases useZba <;> decide

/-- Fail-closed non-contraction gate: whenever `allowApprox = false` and a stream contains
    `vfmacc.vv` or `fmadd.d`, `verifyNonContracting` rejects it. -/
theorem strict_noncontracting_rejects_vfmacc (stream : List RvvStreamOp)
    (hMem : .vfmacc_vv ∈ stream) :
    verifyNonContracting stream false = false := by
  unfold verifyNonContracting streamHasContractingFma
  have hAny : stream.any isContractingFma = true := by
    rw [List.any_eq_true]
    exact ⟨.vfmacc_vv, hMem, rfl⟩
  simp [hAny]

/-! ## Section 5: Tail-Call Stack Conservation with Perceus Drop-Before-`jal` -/

/-- LP64D ABI mandatory stack alignment in bytes (`sp % 16 = 0`). -/
def RV64_STACK_ALIGN : Nat := 16

/-- Maximum positive signed 12-bit immediate for `addi sp, sp, frame_size`. -/
def RV64_ADDI_IMM_MAX : Nat := 2047

/-- RV64 J-type signed PC-relative byte offset range `[-2^20, 2^20 - 2]`. -/
def RV64_JAL_MIN : Int := -1048576
def RV64_JAL_MAX : Int := 1048574

/-- Fail-closed rejection reasons (matching `Rv64OptReject` in `rv64_zba_rvv_tco_opt.zed`). -/
inductive Rv64OptReject where
  | none
  | cryptosafePreserved
  | missingZba
  | missingRvv
  | invalidReg
  | invalidShift
  | silentVfmaccRejected
  | unalignedStackFrame
  | unalignedTargetOffset
  | targetOutOfRange
  | pendingRcDropRejected
  | stackArgsUnsupported
  deriving DecidableEq, Repr

/-- Sibling tail-call lowering specification (matching `Rv64TcoSpec`). -/
structure TcoSpec where
  targetOff : Int
  frameSize : Nat
  pendingRcDrops : Nat
  outStkSlots : Nat
  cryptosafe : Bool
  deriving DecidableEq, Repr

/-- Machine state tracking RV64 stack pointer, return address, call stack depth, and
    Perceus reference-counted heap balance. -/
structure TcoMachineState where
  sp : BitVec 64
  ra : BitVec 64
  stackDepth : Nat
  pendingRcDrops : Nat
  liveHeapRc : Nat
  pc : Int
  deriving DecidableEq, Repr

/-- LP64D 16-byte stack alignment invariant. -/
def spAligned16 (sp : BitVec 64) : Prop :=
  sp.toNat % RV64_STACK_ALIGN = 0

/-- Legal sibling tail-call gate (exact mirror of `rv64_tco_lower_sibling_epilogue`). -/
def checkTcoSpec (spec : TcoSpec) : Rv64OptReject :=
  if spec.cryptosafe then .cryptosafePreserved
  else if spec.pendingRcDrops ≠ 0 then .pendingRcDropRejected
  else if spec.outStkSlots ≠ 0 then .stackArgsUnsupported
  else if spec.frameSize % RV64_STACK_ALIGN ≠ 0 then .unalignedStackFrame
  else if spec.frameSize > RV64_ADDI_IMM_MAX then .unalignedStackFrame
  else if spec.targetOff % 4 ≠ 0 then .unalignedTargetOffset
  else if spec.targetOff < RV64_JAL_MIN ∨ spec.targetOff > RV64_JAL_MAX then .targetOutOfRange
  else .none

/-- Function prologue: allocate `frameSize` bytes on stack (`sp := sp - frame`),
    save caller `ra`, increment `stackDepth`, and record `rcCount` frame-owned Perceus objects. -/
def execPrologue (st : TcoMachineState) (frameSize rcCount : Nat) : TcoMachineState :=
  { st with
    sp := st.sp - BitVec.ofNat 64 frameSize
    stackDepth := st.stackDepth + 1
    pendingRcDrops := st.pendingRcDrops + rcCount
    liveHeapRc := st.liveHeapRc + rcCount }

/-- Perceus drop-before-`jal` phase: drop `k` frame-owned RC objects before epilogue/jump. -/
def execPerceusDrops (st : TcoMachineState) (k : Nat) : TcoMachineState :=
  { st with
    pendingRcDrops := st.pendingRcDrops - k
    liveHeapRc := st.liveHeapRc - k }

/-- TCO epilogue: restore caller `ra`, deallocate stack frame (`sp := sp + frame`),
    and release the current frame from `stackDepth`. -/
def execTcoEpilogue (st : TcoMachineState) (frameSize : Nat) (savedRa : BitVec 64) :
    TcoMachineState :=
  { st with
    sp := st.sp + BitVec.ofNat 64 frameSize
    ra := savedRa
    stackDepth := st.stackDepth - 1 }

/-- Sibling tail jump `jal x0, targetOff`: updates `pc` by `targetOff` WITHOUT modifying `ra`
    (`rd = x0` discards link address) and WITHOUT pushing a new stack frame. -/
def execTailJalX0 (st : TcoMachineState) (targetOff : Int) : TcoMachineState :=
  { st with pc := st.pc + targetOff }

/-- Full TCO step for one frame: prologue → Perceus drops → epilogue → `jal x0, targetOff`. -/
def execFullTcoFrame (st : TcoMachineState) (frameSize rcCount : Nat) (targetOff : Int) :
    TcoMachineState :=
  let savedRa := st.ra
  let s1 := execPrologue st frameSize rcCount
  let s2 := execPerceusDrops s1 rcCount
  let s3 := execTcoEpilogue s2 frameSize savedRa
  execTailJalX0 s3 targetOff

/-- Helper: adding and subtracting a 16-byte aligned frame preserves `sp % 16 = 0` in `BitVec 64`. -/
theorem sp_sub_aligned16 (sp : BitVec 64) (frameSize : Nat)
    (hSp : spAligned16 sp) (hFr : frameSize % RV64_STACK_ALIGN = 0) :
    spAligned16 (sp - BitVec.ofNat 64 frameSize) := by
  unfold spAligned16 RV64_STACK_ALIGN at *
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hPow : (2 ^ 64) % 16 = 0 := by decide
  have hMod : (frameSize % 2 ^ 64) % 16 = 0 := by omega
  omega

theorem sp_add_aligned16 (sp : BitVec 64) (frameSize : Nat)
    (hSp : spAligned16 sp) (hFr : frameSize % RV64_STACK_ALIGN = 0) :
    spAligned16 (sp + BitVec.ofNat 64 frameSize) := by
  unfold spAligned16 RV64_STACK_ALIGN at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hPow : (2 ^ 64) % 16 = 0 := by decide
  have hMod : (frameSize % 2 ^ 64) % 16 = 0 := by omega
  omega

/-- Exact 64-bit stack-pointer round-trip: `(sp - frame) + frame = sp` in `BitVec 64`. -/
theorem sp_sub_add_cancel (sp : BitVec 64) (frameSize : Nat) :
    (sp - BitVec.ofNat 64 frameSize) + BitVec.ofNat 64 frameSize = sp := by
  bv_omega

/-- Single-Frame TCO + Perceus Drop-Before-`jal` Conservation Theorem:
    Executing prologue → Perceus drop-before-`jal` → epilogue → `jal x0, targetOff`
    conserves exact `sp`, preserves LP64D 16-byte alignment (including inside the body),
    preserves caller `ra`, preserves `stackDepth`, and leaves zero leaked Perceus RC objects. -/
theorem tco_single_frame_conservation (st : TcoMachineState) (frameSize rcCount : Nat)
    (targetOff : Int)
    (hSpAlign : spAligned16 st.sp)
    (hFrAlign : frameSize % RV64_STACK_ALIGN = 0) :
    let sBody := execPrologue st frameSize rcCount
    let sAfterDrop := execPerceusDrops sBody rcCount
    let sEnd := execFullTcoFrame st frameSize rcCount targetOff
    spAligned16 sBody.sp ∧
    sAfterDrop.pendingRcDrops = st.pendingRcDrops ∧
    sEnd.sp = st.sp ∧
    spAligned16 sEnd.sp ∧
    sEnd.ra = st.ra ∧
    sEnd.stackDepth = st.stackDepth ∧
    sEnd.pendingRcDrops = st.pendingRcDrops ∧
    sEnd.liveHeapRc = st.liveHeapRc ∧
    sEnd.pc = st.pc + targetOff := by
  simp only [execFullTcoFrame, execPrologue, execPerceusDrops, execTcoEpilogue, execTailJalX0]
  refine ⟨sp_sub_aligned16 st.sp frameSize hSpAlign hFrAlign, ?_, ?_, ?_, trivial, ?_, ?_, ?_, trivial⟩
  · omega
  · exact sp_sub_add_cancel st.sp frameSize
  · rw [sp_sub_add_cancel]
    exact hSpAlign
  · omega
  · omega
  · omega

/-- Chain of `N` consecutive tail calls (each with its own aligned `frameSize` and `rcCount`). -/
def execTcoChain (st : TcoMachineState) : List (Nat × Nat × Int) → TcoMachineState
  | [] => st
  | (fr, rc, off) :: rest =>
      execTcoChain (execFullTcoFrame st fr rc off) rest

/-- Non-TCO recursive call chain of length `N` (accumulating stack frames without reuse). -/
def execNonTcoDepth (depth0 n : Nat) : Nat :=
  depth0 + n

/-- O(1) Bounded Stack Depth & Zero-Leak Induction Theorem:
    For ANY finite chain of `N` sibling tail calls with 16-byte aligned frames and
    Perceus drops executed before `jal x0`, final `sp`, `ra`, `stackDepth`, `pendingRcDrops`,
    and `liveHeapRc` are ALL invariant (strictly `O(1)` stack space, zero RC leaks). -/
theorem tco_chain_o1_stack_and_zero_leak (st : TcoMachineState) (calls : List (Nat × Nat × Int))
    (hSpAlign : spAligned16 st.sp)
    (hAllAligned : ∀ c ∈ calls, c.1 % RV64_STACK_ALIGN = 0) :
    let sEnd := execTcoChain st calls
    sEnd.sp = st.sp ∧
    spAligned16 sEnd.sp ∧
    sEnd.ra = st.ra ∧
    sEnd.stackDepth = st.stackDepth ∧
    sEnd.pendingRcDrops = st.pendingRcDrops ∧
    sEnd.liveHeapRc = st.liveHeapRc := by
  induction calls generalizing st with
  | nil =>
      exact ⟨rfl, hSpAlign, rfl, rfl, rfl, rfl⟩
  | cons hd tl ih =>
      rcases hd with ⟨fr, rc, off⟩
      have hFr : fr % RV64_STACK_ALIGN = 0 := hAllAligned (fr, rc, off) (by simp)
      have hTl : ∀ c ∈ tl, c.1 % RV64_STACK_ALIGN = 0 :=
        fun c hc => hAllAligned c (by simp [hc])
      have hStep := tco_single_frame_conservation st fr rc off hSpAlign hFr
      rcases hStep with ⟨_, _, hSp, hSpA, hRa, hDepth, hPend, hLive, _⟩
      have hRec := ih (execFullTcoFrame st fr rc off) hSpA hTl
      rcases hRec with ⟨hSp2, hSpA2, hRa2, hDepth2, hPend2, hLive2⟩
      simp only [execTcoChain]
      exact ⟨hSp2.trans hSp, hSpA2, hRa2.trans hRa, hDepth2.trans hDepth,
             hPend2.trans hPend, hLive2.trans hLive⟩

/-- Peephole PC-Target Conservation Theorem (matching `rv64_tco_rewrite_call_ret_stream`):
    Rewriting `[jal ra, origImm; <epiLen words>; ret]` at `callPc` into
    `[<epiLen words>; jal x0, origImm - epiLen * 4]` (so `jal x0` sits at `callPc + epiLen * 4`)
    branches to the exact same target PC as the original `jal ra, origImm`. -/
theorem tco_rewrite_pc_target_exact (callPc origImm : Int) (epiLen : Nat) :
    let newJalPc : Int := callPc + (epiLen : Int) * 4
    let adjImm : Int := origImm - (epiLen : Int) * 4
    newJalPc + adjImm = callPc + origImm := by
  omega

/-- If `origImm` is 4-byte aligned, then the rewritten `jal x0` offset `origImm - epiLen * 4`
    remains 4-byte aligned. -/
theorem tco_rewrite_offset_aligned4 (origImm : Int) (epiLen : Nat) (hAlign : origImm % 4 = 0) :
    (origImm - (epiLen : Int) * 4) % 4 = 0 := by
  omega

/-! ## Section 6: Combined Pipeline & `@cryptosafe` Verbatim Preservation -/

/-- Unified pass result modeling `rv64_zba_rvv_tco_opt_stream`. -/
structure CombinedPassResult where
  outWords : List Nat
  skippedCryptosafe : Bool
  reject : Rv64OptReject
  deriving DecidableEq, Repr

/-- Top-level fail-closed gate for `rv64_zba_rvv_tco_opt_stream`. -/
def runCombinedGate (inWords : List Nat) (stream : List RvvStreamOp) (tco : TcoSpec)
    (allowApprox : Bool) (cryptosafe : Bool) : CombinedPassResult :=
  if cryptosafe then
    ⟨inWords, true, .cryptosafePreserved⟩
  else if !allowApprox && streamHasContractingFma stream then
    ⟨inWords, false, .silentVfmaccRejected⟩
  else
    let tcoRej := checkTcoSpec { tco with cryptosafe := false }
    if tcoRej ≠ .none then
      ⟨inWords, false, tcoRej⟩
    else
      ⟨inWords, false, .none⟩

/-- `@cryptosafe` Verbatim Preservation: whenever `cryptosafe = true`, the combined pass
    returns the input word stream completely unchanged with `reject = .cryptosafePreserved`. -/
theorem cryptosafe_verbatim_preservation (inWords : List Nat) (stream : List RvvStreamOp)
    (tco : TcoSpec) (allowApprox : Bool) :
    let r := runCombinedGate inWords stream tco allowApprox true
    r.outWords = inWords ∧ r.skippedCryptosafe = true ∧ r.reject = .cryptosafePreserved := by
  simp [runCombinedGate]

/-! ## Section 7: Constructive Negative-Control Counterexamples -/

/-- Negative Control 1 (Zba `tmp = base` Aliasing Clobber):
    When `tmp = base`, `slli tmp, idx, 3; add rd, base, tmp` clobbers `base` before reading it,
    computing `(idx <<< 3) + (idx <<< 3) = 16 * idx` instead of `base + 8 * idx`.
    This proves why `rv64_zba_lower_stride_addr` MUST reject `tmp == base`. -/
def negRf1 : RegFile := fun r =>
  if r.val = 10 then 100#64      -- base = x10 = 100
  else if r.val = 11 then 3#64   -- idx  = x11 = 3
  else 0#64

theorem neg_control_1_zba_tmp_eq_base_clobbers :
    let rd : Fin 32 := ⟨12, by decide⟩
    let base : Fin 32 := ⟨10, by decide⟩
    let idx : Fin 32 := ⟨11, by decide⟩
    readReg (execSlliAdd negRf1 .sh3 rd base idx base) rd = 48#64 ∧
    readReg (execShAddInst negRf1 .sh3 rd base idx) rd = 124#64 ∧
    readReg (execSlliAdd negRf1 .sh3 rd base idx base) rd ≠
      readReg (execShAddInst negRf1 .sh3 rd base idx) rd := by
  decide

/-- Negative Control 2 (Silent `vfmacc.vv` Contraction Diverges from Strict Two-Rounding):
    Using fixed-scale decimal-truncation rounding (`round10(x) = x / 10` on scaled integers)
    as a concrete finite rounding model: for `a = 15, b = 15, c = 5`, two-rounding computes
    `round10(round10(15*15)*10 + 5) = (22*10 + 5)/10 = 22`, whereas single-rounding fused
    `fma(15, 15, 5) = (15*15 + 5)/10 = 23 ≠ 22`. And `verifyNonContracting` rejects `vfmacc_vv`
    when `allowApprox = false`. -/
def truncTwoRound (a b c : Nat) : Nat := ((a * b) / 10 * 10 + c) / 10
def truncFmaSingleRound (a b c : Nat) : Nat := (a * b + c) / 10

theorem neg_control_2_silent_vfmacc_diverges_and_rejected :
    truncTwoRound 15 15 5 = 22 ∧
    truncFmaSingleRound 15 15 5 = 23 ∧
    truncTwoRound 15 15 5 ≠ truncFmaSingleRound 15 15 5 ∧
    verifyNonContracting [.vsetvli, .vfmacc_vv, .vse64_v] false = false := by
  decide

/-- Negative Control 3 (TCO Without Perceus Drop-Before-`jal` Leaks Live Heap RC):
    Jumping via `jal x0` while `pendingRcDrops = 1` leaves 1 permanently leaked live heap
    object (`liveHeapRc = 1 ≠ 0`), whereas executing Perceus drop-before-`jal` frees it
    (`liveHeapRc = 0`). And `checkTcoSpec` rejects `pendingRcDrops ≠ 0` fail-closed. -/
theorem neg_control_3_missing_perceus_drop_leaks_and_rejected :
    let st0 : TcoMachineState := ⟨0x10000#64, 0x4000#64, 1, 0, 0, 0⟩
    let sPro := execPrologue st0 32 1
    let sLeaky := execTailJalX0 (execTcoEpilogue sPro 32 st0.ra) 64
    let sClean := execFullTcoFrame st0 32 1 64
    sLeaky.liveHeapRc = 1 ∧
    sClean.liveHeapRc = 0 ∧
    sLeaky.liveHeapRc ≠ sClean.liveHeapRc ∧
    checkTcoSpec ⟨64, 32, 1, 0, false⟩ = .pendingRcDropRejected := by
  decide

/-- Negative Control 4 (Unaligned Stack Frame Violates LP64D 16-Byte SP Invariant):
    An 8-byte stack frame (`8 % 16 = 8 ≠ 0`) produces an unaligned `sp` (`sp % 16 = 8`),
    and `checkTcoSpec` rejects `frameSize = 8` fail-closed with `.unalignedStackFrame`. -/
theorem neg_control_4_unaligned_frame_violates_lp64d :
    let sp0 : BitVec 64 := 0x10000#64
    (sp0 - 8#64).toNat % RV64_STACK_ALIGN = 8 ∧
    checkTcoSpec ⟨64, 8, 0, 0, false⟩ = .unalignedStackFrame := by
  decide

/-! ## Section 8: Master Soundness Theorem & Zero-Trust Axiom Audit -/

/-- Master Soundness Theorem (`w83_lean_02_rv64_zba_rvv_tco`):
    Jointly certifies all four pillars of Zed's RV64 Zba + RVV non-contracting `f64` + sibling TCO
    backend optimization pass:
      (1) RV64 `Zba` `sh1add`/`sh2add`/`sh3add` exact 64-bit address identity, `slli+add` folding
          soundness, and lossless 32-bit R-type encoding round-trip;
      (2) RVV 1.0 VLA `vsetvli` loop split `n = q * vl + r` (`r < vl`), exact chunk schedule,
          bit-exact non-contracting `vfmul.vv` + `vfadd.vv` equivalence to scalar IEEE-754, and
          strict fail-closed rejection of silent `vfmacc.vv`;
      (3) Sibling TCO stack-pointer conservation, LP64D 16-byte alignment, `ra` preservation,
          `O(1)` bounded stack depth across arbitrary `N`-call chains, zero-leak Perceus
          drop-before-`jal`, and exact PC-target conservation under epilogue rewriting;
      (4) `@cryptosafe` verbatim preservation and all four fail-closed negative controls. -/
theorem rv64_zba_rvv_tco_master_sound :
    -- (1) RV64 Zba sh1add/sh2add/sh3add address identity, folding, and encoding round-trip
    (∀ (s : ZbaScale) (idx base : BitVec 64),
      evalShAdd s idx base = base + idx * s.stride64) ∧
    (∀ (rf : RegFile) (s : ZbaScale) (rd base idx tmp : Fin 32),
      rd.val ≠ 0 → tmp.val ≠ 0 → base ≠ tmp →
      readReg (execSlliAdd rf s rd base idx tmp) rd =
        readReg (execShAddInst rf s rd base idx) rd) ∧
    (∀ (s : ZbaScale) (rd idx base : Fin 32),
      decodeZbaShAddWord (encodeZbaShAddWord s rd idx base) = some ⟨s, rd, idx, base⟩) ∧
    -- (2) RVV 1.0 loop split n = q * vl + r, VLA chunk sum, and strict non-contracting f64
    (∀ (n vl : Nat) (hVl : vl > 0),
      n = (n / vl) * vl + (n % vl) ∧ n % vl < vl ∧ (vlaChunks n vl hVl).sum = n) ∧
    (∀ {F : Type} (ops : F64Ops F) (a b c : Nat → F) (n vlmax : Nat) (hVl : vlmax > 0),
      evalRvvChunks ops a b c 0 (vlaChunks n vlmax hVl) =
        evalScalarF64Range ops a b c 0 n) ∧
    (∀ (useZba : Bool),
      verifyNonContracting (canonicalRvvNonContractStream useZba) false = true) ∧
    -- (3) TCO O(1) stack conservation, Perceus drop-before-jal zero leak, and PC target preservation
    (∀ (st : TcoMachineState) (calls : List (Nat × Nat × Int)),
      spAligned16 st.sp →
      (∀ c ∈ calls, c.1 % RV64_STACK_ALIGN = 0) →
      let sEnd := execTcoChain st calls
      sEnd.sp = st.sp ∧ spAligned16 sEnd.sp ∧ sEnd.ra = st.ra ∧
      sEnd.stackDepth = st.stackDepth ∧ sEnd.pendingRcDrops = st.pendingRcDrops ∧
      sEnd.liveHeapRc = st.liveHeapRc) ∧
    (∀ (callPc origImm : Int) (epiLen : Nat),
      (callPc + (epiLen : Int) * 4) + (origImm - (epiLen : Int) * 4) = callPc + origImm) ∧
    -- (4) @cryptosafe verbatim preservation
    (∀ (inWords : List Nat) (stream : List RvvStreamOp) (tco : TcoSpec) (allowApprox : Bool),
      let r := runCombinedGate inWords stream tco allowApprox true
      r.outWords = inWords ∧ r.skippedCryptosafe = true ∧ r.reject = .cryptosafePreserved) := by
  refine ⟨shadd_addr_identity, ?_, zba_encode_decode_roundtrip, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rf s rd base idx tmp hRd hTmp hNoClobber
    exact zba_fold_rd_exact rf s rd base idx tmp hRd hTmp hNoClobber
  · intro n vl hVl
    have hSplit := rvv_loop_split_identity n vl hVl
    exact ⟨hSplit.1, hSplit.2, vlaChunks_sum_eq n vl hVl⟩
  · intro F ops a b c n vlmax hVl
    exact rvv_noncontract_f64_exact_equivalence ops a b c n vlmax hVl
  · intro useZba
    exact (canonical_rvv_stream_strict_noncontracting useZba).2
  · intro st calls hSp hAll
    exact tco_chain_o1_stack_and_zero_leak st calls hSp hAll
  · intro callPc origImm epiLen
    exact tco_rewrite_pc_target_exact callPc origImm epiLen
  · intro inWords stream tco allowApprox
    exact cryptosafe_verbatim_preservation inWords stream tco allowApprox

end ZedVerify.Rv64ZbaRvvTcoSound

#print axioms ZedVerify.Rv64ZbaRvvTcoSound.rv64_zba_rvv_tco_master_sound
