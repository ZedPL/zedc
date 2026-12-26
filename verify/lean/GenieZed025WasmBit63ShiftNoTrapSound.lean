/-
  Wave 66 — Zero-Trust Soundness of ZED-025 Wasm32 Wrapping 64-Bit Shifts vs Native x64/ARM64:
  Trap-Freedom and Bit-Exact Equivalence on Bit-63 Masks (`shl(0xffffffff, 32)`)
  (`verify/lean/GenieZed025WasmBit63ShiftNoTrapSound.lean`).

  Proves:
  (1) Exact mod-64 shift-count masking equivalence across Wasm32 (`i64.shl`/`i64.shr_u`/`i64.shr_s`
      opcodes `0x86`/`0x88`/`0x87`), x64 (`SHL`/`SHR`/`SAR r64, cl` 6-bit mask `0x3F`), and ARM64
      (`LSLV`/`LSRV`/`ASRV Xd, Xn, Xm` slice `Xm[5:0]`).
  (2) Unconditional trap-freedom and bit-exact cross-ISA equivalence for all 64-bit words and counts,
      including bit-63 sign-bit masks such as `shl(0xffffffff, 32) = 0xffffffff00000000`.
  (3) Algebraic bit-63 MSB characterization, lossless `shr_u(shl(x, s), s) = x` round-trip under
      `x < 2^(64 - s)`, and `shr_u` vs `shr_s` bit-63 preservation/clearing contrast.
  (4) Inductive straight-line ZIR shift-block trap-freedom and 3-way target equivalence.
  (5) Executable counterexample refutations (`CE1`–`CE7`, `decide`/`rfl`) and `#guard_msgs` audit.

  Aligned with `zed/backend/wasm_full/{consts,lower_ir,lower_validate}.zed`,
  `zed/backend/x64_full/`, and `zed/backend/arm64_full/`.
  Pure Lean 4 `Init`; zero `sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/`partial`/`native_decide`.
-/

namespace Z025

/-! ## 1. 64-Bit Machine Word, Shift Operations, Target ISAs & Masking Semantics -/

abbrev Word64 := BitVec 64
abbrev Reg := Nat

def MASK_LO32 : Word64 := 0x00000000FFFFFFFF#64
def MASK_HI32 : Word64 := 0xFFFFFFFF00000000#64
def BIT63_MASK : Word64 := 0x8000000000000000#64

inductive ShiftOp where
  | shl
  | shrU
  | shrS
  deriving DecidableEq, Repr

inductive TargetIsa where
  | wasm32
  | x64
  | arm64
  deriving DecidableEq, Repr

inductive ExecResult (α : Type) where
  | ok (v : α)
  | trap (code : Nat)
  deriving DecidableEq, Repr

def ExecResult.isOk {α : Type} : ExecResult α → Bool
  | .ok _ => true
  | .trap _ => false

/-- Wasm Core 2.0 `i64.shl`/`i64.shr_u`/`i64.shr_s` shift count: `k mod 64`. -/
def wasmMask64 (k : Word64) : Nat := k.toNat % 64

/-- x86-64 `SHL`/`SHR`/`SAR r64, cl` shift count: low 6 bits `k & 0x3F`. -/
def x64Mask64 (k : Word64) : Nat := (k &&& 63#64).toNat

/-- AArch64 `LSLV`/`LSRV`/`ASRV Xd, Xn, Xm` shift count: `Xm[5:0]`. -/
def arm64Mask64 (k : Word64) : Nat := (k.extractLsb' 0 6).toNat

theorem mask64_lt_64 (k : Word64) : wasmMask64 k < 64 :=
  Nat.mod_lt k.toNat (by decide)

theorem mask64_id_of_lt (k : Word64) (hk : k.toNat < 64) : wasmMask64 k = k.toNat :=
  Nat.mod_eq_of_lt hk

/-- Theorem 1 (x64 6-bit mask `k & 0x3F` equals Wasm `k mod 64`). -/
theorem x64Mask64_eq_wasmMask64 (k : Word64) : x64Mask64 k = wasmMask64 k := by
  unfold x64Mask64 wasmMask64
  have hmask : (63#64 : Word64).toNat = 2 ^ 6 - 1 := rfl
  rw [BitVec.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod]

/-- Theorem 2 (ARM64 `Xm[5:0]` slice equals Wasm `k mod 64`). -/
theorem arm64Mask64_eq_wasmMask64 (k : Word64) : arm64Mask64 k = wasmMask64 k := by
  unfold arm64Mask64 wasmMask64
  simp [BitVec.extractLsb']

/-- Pure 64-bit wrapping shift core given a pre-masked shift count `s`. -/
def evalShiftCore (op : ShiftOp) (x : Word64) (s : Nat) : Word64 :=
  match op with
  | .shl => x <<< s
  | .shrU => x >>> s
  | .shrS => BitVec.sshiftRight x s

/-- Target-parameterized total shift semantics across Wasm32, x64, and ARM64. -/
def evalShiftIsa (isa : TargetIsa) (op : ShiftOp) (x k : Word64) : ExecResult Word64 :=
  match isa with
  | .wasm32 => .ok (evalShiftCore op x (wasmMask64 k))
  | .x64 => .ok (evalShiftCore op x (x64Mask64 k))
  | .arm64 => .ok (evalShiftCore op x (arm64Mask64 k))

/-- Negative-control model A: checked signed shift that traps on `k ≥ 64` or signed `shl` overflow
    (including any bit-63 sign-bit flip such as `shl(0xffffffff, 32)`). -/
def evalShiftCheckedSigned (op : ShiftOp) (x k : Word64) : ExecResult Word64 :=
  if k.toNat ≥ 64 then .trap 1
  else
    let res := evalShiftCore op x k.toNat
    match op with
    | .shl => if BitVec.sshiftRight res k.toNat != x then .trap 1 else .ok res
    | .shrU | .shrS => .ok res

/-- Negative-control model B: unmasked shift using raw `k.toNat` (diverges when `k ≥ 64`). -/
def evalShiftUnmasked (op : ShiftOp) (x k : Word64) : ExecResult Word64 :=
  .ok (evalShiftCore op x k.toNat)

/-- Negative-control model C: erroneous Wasm32 32-bit mod-32 shift mask (`k mod 32`). -/
def evalShiftI32Mask (op : ShiftOp) (x k : Word64) : ExecResult Word64 :=
  .ok (evalShiftCore op x (k.toNat % 32))

/-! ## 2. Trap-Freedom, Cross-ISA Bit-Exactness & Bit-63 Mask Algebraic Theorems -/

/-- Theorem 3 (Unconditional Trap-Freedom across Wasm32, x64, and ARM64). -/
theorem evalShiftIsa_no_trap (isa : TargetIsa) (op : ShiftOp) (x k : Word64) :
    (evalShiftIsa isa op x k).isOk = true := by
  cases isa <;> rfl

/-- Theorem 4 (Bit-Exact Equivalence: Wasm32 `i64` shifts == x64 `SHL/SHR/SAR`). -/
theorem wasm32_eq_x64_shift (op : ShiftOp) (x k : Word64) :
    evalShiftIsa .wasm32 op x k = evalShiftIsa .x64 op x k := by
  simp only [evalShiftIsa, x64Mask64_eq_wasmMask64]

/-- Theorem 5 (Bit-Exact Equivalence: Wasm32 `i64` shifts == ARM64 `LSLV/LSRV/ASRV`). -/
theorem wasm32_eq_arm64_shift (op : ShiftOp) (x k : Word64) :
    evalShiftIsa .wasm32 op x k = evalShiftIsa .arm64 op x k := by
  simp only [evalShiftIsa, arm64Mask64_eq_wasmMask64]

/-- Theorem 6 (Universal 3-Way Cross-ISA Bit-Exact Equivalence). -/
theorem all_targets_shift_bit_exact (isa1 isa2 : TargetIsa) (op : ShiftOp) (x k : Word64) :
    evalShiftIsa isa1 op x k = evalShiftIsa isa2 op x k := by
  cases isa1 <;> cases isa2 <;>
    simp only [evalShiftIsa, x64Mask64_eq_wasmMask64, arm64Mask64_eq_wasmMask64]

/-- Theorem 7 (ZED-025 Canonical Mask `shl(0xffffffff, 32) = 0xffffffff00000000` across all ISAs). -/
theorem shl_lo32_by_32_eq_hi32 (isa : TargetIsa) :
    evalShiftIsa isa .shl MASK_LO32 32#64 = .ok MASK_HI32 := by
  cases isa <;> decide

/-- Theorem 8 (`shl(0xffffffff, 32)` sets bit 63 and has negative signed `i64` interpretation). -/
theorem shl_lo32_by_32_sets_bit63 :
    (evalShiftCore .shl MASK_LO32 32).msb = true ∧
    (evalShiftCore .shl MASK_LO32 32).toInt = -4294967296 := by
  decide

private theorem pow2_pos (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by decide)

private theorem toNat_shl_no_wrap {x : Word64} {s : Nat} (hs : s < 64)
    (hhi : x.toNat < 2 ^ (64 - s)) : (x <<< s).toNat = x.toNat * 2 ^ s := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hlt : x.toNat * 2 ^ s < 2 ^ 64 := by
    have hmul := Nat.mul_lt_mul_of_pos_right hhi (pow2_pos s)
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hs)] at hmul
    exact hmul
  exact Nat.mod_eq_of_lt hlt

/-- Theorem 9 (Lossless `shr_u(shl(x, s), s) = x` Round-Trip under High-Bits-Zero Invariant,
    even when `shl(x, s)` sets bit 63 such as `x = 0xffffffff, s = 32` or `x = 1, s = 63`). -/
theorem shl_shrU_roundtrip_mask (x : Word64) (s : Nat) (hs : s < 64)
    (hhi : x.toNat < 2 ^ (64 - s)) :
    evalShiftCore .shrU (evalShiftCore .shl x s) s = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [evalShiftCore, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [toNat_shl_no_wrap hs hhi, Nat.mul_div_cancel _ (pow2_pos s)]

/-- Theorem 10 (Cross-ISA Trap-Free `shl` -> `shr_u` Round-Trip on Bit-63 Masks). -/
theorem bit63_mask_shl_shrU_exact_all_isas (isa1 isa2 : TargetIsa) (x k : Word64)
    (hk : k.toNat < 64) (hhi : x.toNat < 2 ^ (64 - k.toNat)) :
    (match evalShiftIsa isa1 .shl x k with
     | .ok y => evalShiftIsa isa2 .shrU y k
     | .trap c => .trap c) = .ok x := by
  rw [all_targets_shift_bit_exact isa1 .wasm32]
  simp only [evalShiftIsa, x64Mask64_eq_wasmMask64, arm64Mask64_eq_wasmMask64, mask64_id_of_lt k hk]
  cases isa2 <;> exact congrArg ExecResult.ok (shl_shrU_roundtrip_mask x k.toNat hk hhi)

/-- Theorem 11 (Exact Bit-63 Characterization of Wrapping Left Shift):
    `msb(x <<< s) = x.getLsbD (63 - s)` for every `0 ≤ s < 64`. -/
theorem bit63_msb_shl_characterization (x : Word64) (s : Nat) (hs : s < 64) :
    (evalShiftCore .shl x s).msb = x.getLsbD (63 - s) := by
  simp only [evalShiftCore, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
  have h1 : (64 - 1 : Nat) < 64 := by decide
  have h2 : ¬ ((64 - 1 : Nat) < s) := by omega
  simp [h1, h2]

/-- Theorem 12 (Logical Right Shift `shr_u` Always Clears Bit 63 for `0 < s < 64`). -/
theorem shrU_clears_bit63_of_pos (x : Word64) (s : Nat) (hs : 0 < s) (hs64 : s < 64) :
    (evalShiftCore .shrU x s).msb = false := by
  simp only [evalShiftCore, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ushiftRight]
  have hge : 64 ≤ s + (64 - 1) := by omega
  exact BitVec.getLsbD_of_ge x (s + (64 - 1)) hge

/-- Theorem 13 (Arithmetic Right Shift `shr_s` Preserves Bit 63 Sign-Bit for All `s`). -/
theorem shrS_preserves_bit63 (x : Word64) (s : Nat) :
    (evalShiftCore .shrS x s).msb = x.msb := by
  simp only [evalShiftCore, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_sshiftRight]
  split
  · next h =>
    have hs0 : s = 0 := by omega
    subst hs0; simp
  · rfl

/-- Theorem 14 (Bit-63 Divergence Between `shr_u` and `shr_s`):
    Whenever `shl(x, s)` sets bit 63 (`msb = true`) and `0 < s < 64`, `shr_u` and `shr_s`
    necessarily produce distinct 64-bit words (logical zero-fill vs arithmetic sign-extension). -/
theorem shrU_ne_shrS_when_bit63_set (x : Word64) (s : Nat) (hs : 0 < s) (hs64 : s < 64)
    (hmsb : (evalShiftCore .shl x s).msb = true) :
    evalShiftCore .shrU (evalShiftCore .shl x s) s ≠
    evalShiftCore .shrS (evalShiftCore .shl x s) s := by
  intro heq
  have hmsb_eq := congrArg BitVec.msb heq
  rw [shrU_clears_bit63_of_pos _ s hs hs64, shrS_preserves_bit63, hmsb] at hmsb_eq
  exact Bool.false_ne_true hmsb_eq

/-! ## 3. Inductive Straight-Line ZIR Block Semantics & 3-Way Target Equivalence -/

inductive ShiftInstr where
  | const64 (dst : Reg) (imm : Word64)
  | shift (dst src cnt : Reg) (op : ShiftOp)
  | bitAnd (dst a b : Reg)
  | bitOr (dst a b : Reg)
  | bitXor (dst a b : Reg)
  deriving DecidableEq, Repr

abbrev RegFile := Reg → Word64

def updateReg (rf : RegFile) (r : Reg) (v : Word64) : RegFile :=
  fun r' => if r' = r then v else rf r'

def evalShiftInstr (isa : TargetIsa) (ins : ShiftInstr) (rf : RegFile) : ExecResult RegFile :=
  match ins with
  | .const64 dst imm => .ok (updateReg rf dst imm)
  | .shift dst src cnt op =>
    match evalShiftIsa isa op (rf src) (rf cnt) with
    | .ok v => .ok (updateReg rf dst v)
    | .trap c => .trap c
  | .bitAnd dst a b => .ok (updateReg rf dst (rf a &&& rf b))
  | .bitOr dst a b => .ok (updateReg rf dst (rf a ||| rf b))
  | .bitXor dst a b => .ok (updateReg rf dst (rf a ^^^ rf b))

def evalShiftBlock (isa : TargetIsa) : List ShiftInstr → RegFile → ExecResult RegFile
  | [], rf => .ok rf
  | ins :: rest, rf =>
    match evalShiftInstr isa ins rf with
    | .ok rf' => evalShiftBlock isa rest rf'
    | .trap c => .trap c

theorem evalShiftInstr_no_trap (isa : TargetIsa) (ins : ShiftInstr) (rf : RegFile) :
    ∃ rf', evalShiftInstr isa ins rf = .ok rf' := by
  cases ins with
  | const64 dst imm => exact ⟨updateReg rf dst imm, rfl⟩
  | shift dst src cnt op =>
    cases isa <;> exact ⟨_, rfl⟩
  | bitAnd dst a b => exact ⟨updateReg rf dst (rf a &&& rf b), rfl⟩
  | bitOr dst a b => exact ⟨updateReg rf dst (rf a ||| rf b), rfl⟩
  | bitXor dst a b => exact ⟨updateReg rf dst (rf a ^^^ rf b), rfl⟩

/-- Theorem 15 (Inductive Block Trap-Freedom across Wasm32, x64, and ARM64). -/
theorem evalShiftBlock_no_trap (isa : TargetIsa) (blk : List ShiftInstr) (rf : RegFile) :
    ∃ rf', evalShiftBlock isa blk rf = .ok rf' := by
  induction blk generalizing rf with
  | nil => exact ⟨rf, rfl⟩
  | cons ins rest ih =>
    rcases evalShiftInstr_no_trap isa ins rf with ⟨rf', hstep⟩
    simp only [evalShiftBlock, hstep]
    exact ih rf'

theorem evalShiftInstr_target_equiv (isa1 isa2 : TargetIsa) (ins : ShiftInstr) (rf : RegFile) :
    evalShiftInstr isa1 ins rf = evalShiftInstr isa2 ins rf := by
  cases ins with
  | const64 _ _ | bitAnd _ _ _ | bitOr _ _ _ | bitXor _ _ _ => rfl
  | shift dst src cnt op =>
    simp only [evalShiftInstr, all_targets_shift_bit_exact isa1 isa2 op (rf src) (rf cnt)]

/-- Theorem 16 (Inductive Block Bit-Exact Equivalence for All Target Pairs). -/
theorem evalShiftBlock_target_equiv (isa1 isa2 : TargetIsa) (blk : List ShiftInstr) (rf : RegFile) :
    evalShiftBlock isa1 blk rf = evalShiftBlock isa2 blk rf := by
  induction blk generalizing rf with
  | nil => rfl
  | cons ins rest ih =>
    simp only [evalShiftBlock, evalShiftInstr_target_equiv isa1 isa2 ins rf]
    cases evalShiftInstr isa2 ins rf with
    | ok rf' => exact ih rf'
    | trap _ => rfl

/-- Theorem 17 (Master ZED-025 Block Equivalence: Wasm32 == x64 == ARM64). -/
theorem evalShiftBlock_wasm32_equiv_native (blk : List ShiftInstr) (rf : RegFile) :
    evalShiftBlock .wasm32 blk rf = evalShiftBlock .x64 blk rf ∧
    evalShiftBlock .wasm32 blk rf = evalShiftBlock .arm64 blk rf :=
  ⟨evalShiftBlock_target_equiv .wasm32 .x64 blk rf,
   evalShiftBlock_target_equiv .wasm32 .arm64 blk rf⟩

/-! ## 4. Executable Counterexample Refutations (`CE1`–`CE7`) & Positive Witness -/

/-- CE1 (ZED-025 Reproducer): Checked signed `shl(0xffffffff, 32)` traps due to bit-63 flip,
    whereas Wasm32, x64, and ARM64 all succeed trap-free with `0xffffffff00000000`. -/
theorem ce1_checked_shl_traps_lo32_mask :
    evalShiftCheckedSigned .shl MASK_LO32 32#64 = .trap 1 ∧
    evalShiftIsa .wasm32 .shl MASK_LO32 32#64 = .ok MASK_HI32 ∧
    evalShiftIsa .x64 .shl MASK_LO32 32#64 = .ok MASK_HI32 ∧
    evalShiftIsa .arm64 .shl MASK_LO32 32#64 = .ok MASK_HI32 := by
  decide

/-- CE2: Checked signed `shl(1, 63)` traps on constructing `BIT63_MASK = 0x8000000000000000`,
    while wrapping Wasm32/x64/ARM64 shifts all produce `.ok BIT63_MASK`. -/
theorem ce2_checked_signed_shl_traps_on_bit63_one :
    evalShiftCheckedSigned .shl 1#64 63#64 = .trap 1 ∧
    evalShiftIsa .wasm32 .shl 1#64 63#64 = .ok BIT63_MASK ∧
    evalShiftIsa .x64 .shl 1#64 63#64 = .ok BIT63_MASK ∧
    evalShiftIsa .arm64 .shl 1#64 63#64 = .ok BIT63_MASK := by
  decide

/-- CE3: Unmasked shift diverges from Wasm32/x64/ARM64 at `k = 64` (`0` vs `0xffffffff`). -/
theorem ce3_unmasked_shift_diverges_at_64 :
    evalShiftUnmasked .shl MASK_LO32 64#64 = .ok 0#64 ∧
    evalShiftIsa .wasm32 .shl MASK_LO32 64#64 = .ok MASK_LO32 ∧
    evalShiftUnmasked .shl MASK_LO32 64#64 ≠ evalShiftIsa .wasm32 .shl MASK_LO32 64#64 := by
  decide

/-- CE4: Erroneous 32-bit shift-count masking (`k mod 32`) breaks `shl(0xffffffff, 32)`. -/
theorem ce4_i32_mask_bug_diverges_at_32 :
    evalShiftI32Mask .shl MASK_LO32 32#64 = .ok MASK_LO32 ∧
    evalShiftIsa .wasm32 .shl MASK_LO32 32#64 = .ok MASK_HI32 ∧
    evalShiftI32Mask .shl MASK_LO32 32#64 ≠ evalShiftIsa .wasm32 .shl MASK_LO32 32#64 := by
  decide

/-- CE5: Arithmetic `shr_s` sign-extends `MASK_HI32` to `0xffffffffffffffff`, failing to recover
    `0xffffffff`, whereas logical `shr_u` recovers `0xffffffff` bit-exactly. -/
theorem ce5_shrS_vs_shrU_diverges_on_bit63_mask :
    evalShiftIsa .wasm32 .shrU MASK_HI32 32#64 = .ok MASK_LO32 ∧
    evalShiftIsa .wasm32 .shrS MASK_HI32 32#64 = .ok 0xFFFFFFFFFFFFFFFF#64 ∧
    evalShiftIsa .wasm32 .shrS MASK_HI32 32#64 ≠ .ok MASK_LO32 := by
  decide

/-- CE6: Without the `x < 2^(64 - s)` invariant, `shr_u(shl(x, 32), 32)` drops high bits. -/
theorem ce6_shl_shrU_roundtrip_fails_without_hi_zero_inv :
    let x : Word64 := 0x00000001FFFFFFFF#64
    evalShiftCore .shrU (evalShiftCore .shl x 32) 32 = MASK_LO32 ∧
    evalShiftCore .shrU (evalShiftCore .shl x 32) 32 ≠ x := by
  decide

/-- CE7: Checked signed shift traps at `k = 64` even on `shr_u`, whereas wrapping ISAs succeed. -/
theorem ce7_checked_signed_traps_on_wrapped_count_64 :
    evalShiftCheckedSigned .shrU MASK_HI32 64#64 = .trap 1 ∧
    evalShiftIsa .wasm32 .shrU MASK_HI32 64#64 = .ok MASK_HI32 ∧
    evalShiftIsa .x64 .shrU MASK_HI32 64#64 = .ok MASK_HI32 ∧
    evalShiftIsa .arm64 .shrU MASK_HI32 64#64 = .ok MASK_HI32 := by
  decide

/-- Positive witness: ZED-025 bit-63 mask construction + round-trip block executes identically
    across Wasm32, x64, and ARM64. -/
def zed025MaskBlock : List ShiftInstr :=
  [ .const64 0 MASK_LO32
  , .const64 1 32#64
  , .shift 2 0 1 .shl
  , .shift 3 2 1 .shrU
  , .shift 4 2 1 .shrS ]

def evalBlockReg (isa : TargetIsa) (blk : List ShiftInstr) (r : Reg) : ExecResult Word64 :=
  match evalShiftBlock isa blk (fun _ => 0#64) with
  | .ok rf => .ok (rf r)
  | .trap c => .trap c

theorem witness_zed025_mask_pipeline :
    evalBlockReg .wasm32 zed025MaskBlock 2 = .ok MASK_HI32 ∧
    evalBlockReg .x64 zed025MaskBlock 2 = .ok MASK_HI32 ∧
    evalBlockReg .arm64 zed025MaskBlock 2 = .ok MASK_HI32 ∧
    evalBlockReg .wasm32 zed025MaskBlock 3 = .ok MASK_LO32 ∧
    evalBlockReg .wasm32 zed025MaskBlock 4 = .ok 0xFFFFFFFFFFFFFFFF#64 := by
  decide

/-! ## 5. Zero-Trust Kernel Axiom Audit (`#guard_msgs in #print axioms`) -/

/--
info: 'Z025.x64Mask64_eq_wasmMask64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms x64Mask64_eq_wasmMask64

/--
info: 'Z025.arm64Mask64_eq_wasmMask64' depends on axioms: [propext]
-/
#guard_msgs in #print axioms arm64Mask64_eq_wasmMask64

/--
info: 'Z025.all_targets_shift_bit_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms all_targets_shift_bit_exact

/--
info: 'Z025.shl_shrU_roundtrip_mask' depends on axioms: [propext]
-/
#guard_msgs in #print axioms shl_shrU_roundtrip_mask

/--
info: 'Z025.bit63_msb_shl_characterization' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms bit63_msb_shl_characterization

/--
info: 'Z025.shrU_ne_shrS_when_bit63_set' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms shrU_ne_shrS_when_bit63_set

/--
info: 'Z025.evalShiftBlock_no_trap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms evalShiftBlock_no_trap

/--
info: 'Z025.evalShiftBlock_wasm32_equiv_native' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms evalShiftBlock_wasm32_equiv_native

/--
info: 'Z025.ce1_checked_shl_traps_lo32_mask' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ce1_checked_shl_traps_lo32_mask

end Z025
