/-
  Wave 92 Formal Proof (`w92_lean_13_wasm_simd_lanes`):
  Soundness of Wasm32 SIMD128 Lane Extraction/Replacement Bounds and Canonical NaN Handling.

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/w92/WasmSimd128LaneBoundsExtractSound.lean
  Mirrors:
    - `zed/backend/wasm_full/simd128_opt.zed` (`SIMD128_OPT_OP`, `decode_simd_inst`,
      `#invalidLaneIndex` guard `0 <= lane < 2` for `i64x2`/`f64x2` extract/replace)
    - `zed/backend/wasm_full/simd128.zed` (`emit_i8x16_shuffle`, `emit_v128_const`,
      lane immediate bounds `0..=31` and `0..=15`)
    - `zed/backend/wasm_full/lower_ops.zed` (`#f64x2Extract`, `#f64x2Replace`,
      `#i64x2Extract`, `#i64x2Replace`)
    - WebAssembly 2.0 Core Specification §4.3.3 (Floating-Point NaN Propagation:
      canonical NaN vs. arithmetic NaN) and §4.4.4 (Vector Instructions:
      `extract_lane`, `replace_lane`, `splat`, `i8x16.shuffle`)

  Standalone zero-trust Lean 4 mechanization (`Init` only; zero Mathlib/Std imports,
  zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`, zero `implemented_by`,
  zero `partial`, zero `native_decide`).

  Verified with:
    lean --trust=0 -DwarningAsError=true verify/lean/w92/WasmSimd128LaneBoundsExtractSound.lean

  Contents:
    Part 1 — Wasm 2.0 `v128` Lane Shapes, Sub-Opcodes, and Static Bounds Validation
    Part 2 — Exact Little-Endian Bit-Level Lane Extraction, Replacement, Splat & Shuffle
    Part 3 — Universal Algebraic Laws: Bounds, Read-After-Write, Non-Interference,
             Commutativity, Shadowing, Idempotence, Sign/Zero Extension, Splat & Shuffle
    Part 4 — IEEE-754 Binary32/Binary64 NaN Classification & Wasm 2.0 Canonical NaN Refinement
    Part 5 — Fail-Closed `0xFD` Bytecode Codec Round-Trip Soundness
    Part 6 — Concrete Executable Witnesses (`decide` / `rfl`)
    Part 7 — Negative-Control Counterexample Theorems
    Part 8 — Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
-/

namespace ZedVerify.W92.WasmSimd128LaneBoundsExtractSound

/-! ============================================================================
    Part 1: Wasm 2.0 `v128` Lane Shapes, Sub-Opcodes & Static Bounds Validation
    ============================================================================ -/

/-- Exact 128-bit WebAssembly `v128` vector register (little-endian lane packing). -/
abbrev V128 := BitVec 128

/-- 32-bit IEEE-754 binary32 bit pattern (`f32`). -/
abbrev F32Bits := BitVec 32

/-- 64-bit IEEE-754 binary64 bit pattern (`f64`). -/
abbrev F64Bits := BitVec 64

/-- All six WebAssembly 2.0 SIMD128 lane shapes partitioning 128 bits. -/
inductive LaneShape where
  | i8x16
  | i16x8
  | i32x4
  | i64x2
  | f32x4
  | f64x2
  deriving DecidableEq, Repr

/-- Number of lanes in a `v128` vector for a given `LaneShape`. -/
def LaneShape.laneCount : LaneShape → Nat
  | .i8x16 => 16
  | .i16x8 => 8
  | .i32x4 => 4
  | .i64x2 => 2
  | .f32x4 => 4
  | .f64x2 => 2

/-- Bit width of each lane for a given `LaneShape`. -/
def LaneShape.bitWidth : LaneShape → Nat
  | .i8x16 => 8
  | .i16x8 => 16
  | .i32x4 => 32
  | .i64x2 => 64
  | .f32x4 => 32
  | .f64x2 => 64

/-- Byte width of each lane for a given `LaneShape`. -/
def LaneShape.byteWidth (s : LaneShape) : Nat :=
  s.bitWidth / 8

/-- Every Wasm 2.0 SIMD128 lane shape partitions 128 bits exactly. -/
theorem laneShape_total_bits (s : LaneShape) :
    s.laneCount * s.bitWidth = 128 := by
  cases s <;> rfl

/-- Every Wasm 2.0 SIMD128 lane shape partitions 16 bytes exactly. -/
theorem laneShape_total_bytes (s : LaneShape) :
    s.laneCount * s.byteWidth = 16 := by
  cases s <;> rfl

/-- Every lane shape has positive bit width. -/
theorem laneShape_bitWidth_pos (s : LaneShape) : 0 < s.bitWidth := by
  cases s <;> decide

/-- Static lane-index validation predicate (`0 <= idx < laneCount s`). -/
def validLaneIdx (s : LaneShape) (idx : Nat) : Bool :=
  decide (idx < s.laneCount)

/-- If `idx < laneCount s`, the lane's bit range `[idx * w, idx * w + w)` lies strictly within `128`. -/
theorem validLaneIdx_bit_upper_bound (s : LaneShape) (idx : Nat) (h : idx < s.laneCount) :
    idx * s.bitWidth + s.bitWidth ≤ 128 := by
  have hle : idx + 1 ≤ s.laneCount := h
  have hmul : (idx + 1) * s.bitWidth ≤ s.laneCount * s.bitWidth :=
    Nat.mul_le_mul_right s.bitWidth hle
  rw [Nat.add_mul, Nat.one_mul, laneShape_total_bits] at hmul
  exact hmul

/-- Disjoint valid lane indices have disjoint bit intervals `[i*w, (i+1)*w)` and `[j*w, (j+1)*w)`. -/
theorem disjoint_lanes_bit_intervals (s : LaneShape) (i j : Nat) (hne : i ≠ j) :
    (i + 1) * s.bitWidth ≤ j * s.bitWidth ∨ (j + 1) * s.bitWidth ≤ i * s.bitWidth := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl (Nat.mul_le_mul_right s.bitWidth hlt)
  · exact Or.inr (Nat.mul_le_mul_right s.bitWidth hgt)

/-- Canonical WebAssembly 2.0 `0xFD`-prefixed lane extraction and replacement instructions. -/
inductive SimdLaneOp where
  | i8x16ExtractS
  | i8x16ExtractU
  | i8x16Replace
  | i16x8ExtractS
  | i16x8ExtractU
  | i16x8Replace
  | i32x4Extract
  | i32x4Replace
  | i64x2Extract
  | i64x2Replace
  | f32x4Extract
  | f32x4Replace
  | f64x2Extract
  | f64x2Replace
  deriving DecidableEq, Repr

/-- Lane shape associated with each `SimdLaneOp`. -/
def SimdLaneOp.shape : SimdLaneOp → LaneShape
  | .i8x16ExtractS | .i8x16ExtractU | .i8x16Replace => .i8x16
  | .i16x8ExtractS | .i16x8ExtractU | .i16x8Replace => .i16x8
  | .i32x4Extract  | .i32x4Replace                  => .i32x4
  | .i64x2Extract  | .i64x2Replace                  => .i64x2
  | .f32x4Extract  | .f32x4Replace                  => .f32x4
  | .f64x2Extract  | .f64x2Replace                  => .f64x2

/-- Canonical WebAssembly 2.0 SIMD128 prefix byte (`0xFD`). -/
def WASM_SIMD_PREFIX : UInt8 := 0xFD

/-- Canonical WebAssembly 2.0 sub-opcode byte for each lane extract/replace instruction. -/
def SimdLaneOp.subOpcode : SimdLaneOp → UInt8
  | .i8x16ExtractS => 0x15
  | .i8x16ExtractU => 0x16
  | .i8x16Replace  => 0x17
  | .i16x8ExtractS => 0x18
  | .i16x8ExtractU => 0x19
  | .i16x8Replace  => 0x1A
  | .i32x4Extract  => 0x1B
  | .i32x4Replace  => 0x1C
  | .i64x2Extract  => 0x1D
  | .i64x2Replace  => 0x1E
  | .f32x4Extract  => 0x1F
  | .f32x4Replace  => 0x20
  | .f64x2Extract  => 0x21
  | .f64x2Replace  => 0x22

/-- Inverse lookup from WebAssembly 2.0 sub-opcode byte to `SimdLaneOp`. -/
def SimdLaneOp.fromSubOpcode : UInt8 → Option SimdLaneOp
  | 0x15 => some .i8x16ExtractS
  | 0x16 => some .i8x16ExtractU
  | 0x17 => some .i8x16Replace
  | 0x18 => some .i16x8ExtractS
  | 0x19 => some .i16x8ExtractU
  | 0x1A => some .i16x8Replace
  | 0x1B => some .i32x4Extract
  | 0x1C => some .i32x4Replace
  | 0x1D => some .i64x2Extract
  | 0x1E => some .i64x2Replace
  | 0x1F => some .f32x4Extract
  | 0x20 => some .f32x4Replace
  | 0x21 => some .f64x2Extract
  | 0x22 => some .f64x2Replace
  | _    => none

/-- Sub-opcode encoding is injective and exactly inverted by `fromSubOpcode`. -/
theorem subOpcode_roundtrip (op : SimdLaneOp) :
    SimdLaneOp.fromSubOpcode op.subOpcode = some op := by
  cases op <;> rfl

/-- Fail-closed validation and codec error atoms mirroring `simd128_opt.zed` and `simd128.zed`. -/
inductive LaneDecodeErr where
  | invalidPrefix
  | unknownSubOpcode
  | truncatedImmediate
  | invalidLaneIndex
  | invalidShuffleLane
  deriving DecidableEq, Repr

/-! ============================================================================
    Part 2: Exact Little-Endian Bit-Level Lane Extraction, Replacement & Splat
    ============================================================================ -/

/-- Exact bit-slice extraction of lane `idx` of width `w` from a 128-bit vector `v`. -/
def extractLaneBits (v : V128) (w : Nat) (idx : Nat) : BitVec w :=
  BitVec.extractLsb' (idx * w) w v

/-- Bitmask covering lane `idx` of width `w` inside `BitVec 128`. -/
def laneMask (w : Nat) (idx : Nat) : V128 :=
  BitVec.setWidth 128 (BitVec.allOnes w) <<< (idx * w)

/-- Exact bit-level replacement of lane `idx` of width `w` in `v` with `val`. -/
def replaceLaneBits (v : V128) (w : Nat) (idx : Nat) (val : BitVec w) : V128 :=
  (v &&& ~~~(laneMask w idx)) ||| (BitVec.setWidth 128 val <<< (idx * w))

/-- Checked lane extraction returning `Except LaneDecodeErr (BitVec s.bitWidth)`. -/
def checkedExtractLane (s : LaneShape) (v : V128) (idx : Nat) :
    Except LaneDecodeErr (BitVec s.bitWidth) :=
  if idx < s.laneCount then
    .ok (extractLaneBits v s.bitWidth idx)
  else
    .error .invalidLaneIndex

/-- Checked lane replacement returning `Except LaneDecodeErr V128`. -/
def checkedReplaceLane (s : LaneShape) (v : V128) (idx : Nat) (val : BitVec s.bitWidth) :
    Except LaneDecodeErr V128 :=
  if idx < s.laneCount then
    .ok (replaceLaneBits v s.bitWidth idx val)
  else
    .error .invalidLaneIndex

-- Typed per-shape extraction and replacement operations

/-- `i8x16` raw 8-bit lane extraction. -/
def extractI8x16 (v : V128) (idx : Nat) : BitVec 8 := extractLaneBits v 8 idx
/-- `i8x16.extract_lane_s`: sign-extends extracted 8-bit lane to `i32`. -/
def extractI8x16S (v : V128) (idx : Nat) : BitVec 32 := BitVec.signExtend 32 (extractI8x16 v idx)
/-- `i8x16.extract_lane_u`: zero-extends extracted 8-bit lane to `i32`. -/
def extractI8x16U (v : V128) (idx : Nat) : BitVec 32 := BitVec.setWidth 32 (extractI8x16 v idx)
/-- `i8x16.replace_lane`: replaces lane `idx` with the low 8 bits of `val`. -/
def replaceI8x16 (v : V128) (idx : Nat) (val : BitVec 8) : V128 := replaceLaneBits v 8 idx val

/-- `i16x8` raw 16-bit lane extraction. -/
def extractI16x8 (v : V128) (idx : Nat) : BitVec 16 := extractLaneBits v 16 idx
/-- `i16x8.extract_lane_s`: sign-extends extracted 16-bit lane to `i32`. -/
def extractI16x8S (v : V128) (idx : Nat) : BitVec 32 := BitVec.signExtend 32 (extractI16x8 v idx)
/-- `i16x8.extract_lane_u`: zero-extends extracted 16-bit lane to `i32`. -/
def extractI16x8U (v : V128) (idx : Nat) : BitVec 32 := BitVec.setWidth 32 (extractI16x8 v idx)
/-- `i16x8.replace_lane`: replaces lane `idx` with `val`. -/
def replaceI16x8 (v : V128) (idx : Nat) (val : BitVec 16) : V128 := replaceLaneBits v 16 idx val

/-- `i32x4.extract_lane` / `f32x4.extract_lane` (bit-preserving). -/
def extractLane32 (v : V128) (idx : Nat) : BitVec 32 := extractLaneBits v 32 idx
/-- `i32x4.replace_lane` / `f32x4.replace_lane` (bit-preserving). -/
def replaceLane32 (v : V128) (idx : Nat) (val : BitVec 32) : V128 := replaceLaneBits v 32 idx val

/-- `i64x2.extract_lane` / `f64x2.extract_lane` (bit-preserving). -/
def extractLane64 (v : V128) (idx : Nat) : BitVec 64 := extractLaneBits v 64 idx
/-- `i64x2.replace_lane` / `f64x2.replace_lane` (bit-preserving). -/
def replaceLane64 (v : V128) (idx : Nat) (val : BitVec 64) : V128 := replaceLaneBits v 64 idx val

/-- Generic splat: replicates a `w`-bit scalar across `n` contiguous lanes in `V128`. -/
def splatLoop (w : Nat) (val : BitVec w) : Nat → V128
  | 0     => 0#128
  | k + 1 => replaceLaneBits (splatLoop w val k) w k val

/-- Shape-indexed splat (`i8x16.splat`, `i16x8.splat`, `i32x4.splat`, `i64x2.splat`,
    `f32x4.splat`, `f64x2.splat`). -/
def splatLane (s : LaneShape) (val : BitVec s.bitWidth) : V128 :=
  splatLoop s.bitWidth val s.laneCount

/-- `i8x16.shuffle` byte selector from two `v128` operands `v1, v2` (`0..15` -> `v1`, `16..31` -> `v2`). -/
def shuffleSelectByte (v1 v2 : V128) (sel : Nat) : BitVec 8 :=
  if sel < 16 then extractI8x16 v1 sel else extractI8x16 v2 (sel - 16)

/-- Builds the 16-byte result of `i8x16.shuffle` given a selector function `sel : Nat → Nat`. -/
def shuffleLoop (v1 v2 : V128) (sel : Nat → Nat) : Nat → V128
  | 0     => 0#128
  | k + 1 => replaceI8x16 (shuffleLoop v1 v2 sel k) k (shuffleSelectByte v1 v2 (sel k))

/-- Checked `i8x16.shuffle`: fails closed with `.invalidShuffleLane` if any of the 16 lane selectors
    is `>= 32` (mirroring `emit_i8x16_shuffle` in `zed/backend/wasm_full/simd128.zed`). -/
def checkedShuffleI8x16 (v1 v2 : V128) (lanes : List Nat) : Except LaneDecodeErr V128 :=
  if lanes.length != 16 then
    .error .truncatedImmediate
  else if lanes.any (fun l => l >= 32) then
    .error .invalidShuffleLane
  else
    .ok (shuffleLoop v1 v2 (fun k => lanes.getD k 0) 16)

/-! ============================================================================
    Part 3: Universal Bit-Level Soundness & Algebraic Preservation Theorems
    ============================================================================ -/

/-- Exact bit-membership characterization of `laneMask w idx`. -/
theorem getLsbD_laneMask (w idx k : Nat) (hk : k < 128) :
    (laneMask w idx).getLsbD k = decide (idx * w ≤ k ∧ k < idx * w + w) := by
  unfold laneMask
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hk,
    decide_true, Bool.true_and]
  by_cases hge : idx * w ≤ k
  · have hlt_sub : k - idx * w < 128 := by omega
    simp only [Nat.not_lt.mpr hge, decide_false, Bool.not_false, Bool.true_and, hlt_sub,
      decide_true]
    by_cases hlt : k < idx * w + w
    · have : k - idx * w < w := by omega
      simp [hge, hlt, this]
    · have : ¬(k - idx * w < w) := by omega
      simp [hge, hlt, this]
  · have hlt : k < idx * w := Nat.lt_of_not_ge hge
    simp [hge, hlt]

/-- Exact bit-level characterization of `replaceLaneBits`:
    bits inside `[idx*w, idx*w + w)` come from `val`, while all other bits come from `v`. -/
theorem getLsbD_replaceLaneBits (v : V128) (w idx : Nat) (val : BitVec w) (k : Nat) (hk : k < 128) :
    (replaceLaneBits v w idx val).getLsbD k =
      if idx * w ≤ k ∧ k < idx * w + w then
        val.getLsbD (k - idx * w)
      else
        v.getLsbD k := by
  unfold replaceLaneBits
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hk, decide_true,
    Bool.true_and, getLsbD_laneMask w idx k hk, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h : idx * w ≤ k ∧ k < idx * w + w
  · rcases h with ⟨hge, hlt⟩
    have hlt128 : k - idx * w < 128 := by omega
    have hltw : k - idx * w < w := by omega
    simp [hge, hlt, Nat.not_lt.mpr hge, hlt128, hltw]
  · simp only [h, decide_false, Bool.not_false, Bool.and_true, ite_false]
    by_cases hge : idx * w ≤ k
    · have hge_w : w ≤ k - idx * w := by omega
      have hfalse : val.getLsbD (k - idx * w) = false := by
        cases hbit : val.getLsbD (k - idx * w)
        · rfl
        · have := BitVec.lt_of_getLsbD hbit; omega
      have hlt128 : k - idx * w < 128 := by omega
      simp [Nat.not_lt.mpr hge, hlt128, hfalse]
    · have hlt : k < idx * w := Nat.lt_of_not_ge hge
      simp [hlt]

/-- **Theorem 1 (Read-After-Write / Same-Lane Round-Trip):**
    For any `LaneShape`, any `v : V128`, any valid lane `idx < s.laneCount`, and any scalar `val`,
    extracting lane `idx` immediately after replacing lane `idx` returns `val` bit-for-bit. -/
theorem extractLaneBits_replaceLaneBits_same (s : LaneShape) (v : V128) (idx : Nat)
    (hidx : idx < s.laneCount) (val : BitVec s.bitWidth) :
    extractLaneBits (replaceLaneBits v s.bitWidth idx val) s.bitWidth idx = val := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  unfold extractLaneBits
  rw [BitVec.getLsbD_extractLsb']
  have hbound : idx * s.bitWidth + s.bitWidth ≤ 128 :=
    validLaneIdx_bit_upper_bound s idx hidx
  have hk128 : idx * s.bitWidth + k < 128 := by omega
  rw [getLsbD_replaceLaneBits v s.bitWidth idx val (idx * s.bitWidth + k) hk128]
  have hcond : idx * s.bitWidth ≤ idx * s.bitWidth + k ∧
      idx * s.bitWidth + k < idx * s.bitWidth + s.bitWidth := by omega
  simp [hk, hcond, Nat.add_sub_cancel_left]

/-- **Theorem 2 (Cross-Lane Non-Interference / Frame Preservation):**
    Replacing lane `i` leaves every disjoint lane `j ≠ i` completely unchanged bit-for-bit. -/
theorem extractLaneBits_replaceLaneBits_other (s : LaneShape) (v : V128) (i j : Nat)
    (hj : j < s.laneCount) (hne : i ≠ j) (val : BitVec s.bitWidth) :
    extractLaneBits (replaceLaneBits v s.bitWidth i val) s.bitWidth j =
      extractLaneBits v s.bitWidth j := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  unfold extractLaneBits
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  have hboundJ : j * s.bitWidth + s.bitWidth ≤ 128 :=
    validLaneIdx_bit_upper_bound s j hj
  have hk128 : j * s.bitWidth + k < 128 := by omega
  rw [getLsbD_replaceLaneBits v s.bitWidth i val (j * s.bitWidth + k) hk128]
  have hdisj := disjoint_lanes_bit_intervals s i j hne
  have hnot : ¬(i * s.bitWidth ≤ j * s.bitWidth + k ∧
      j * s.bitWidth + k < i * s.bitWidth + s.bitWidth) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul] at hdisj
    omega
  simp [hk, hnot]

/-- **Theorem 3 (Same-Lane Overwrite / Shadowing):**
    Two consecutive replacements on the same lane `i` collapse to the second replacement. -/
theorem replaceLaneBits_replaceLaneBits_same (s : LaneShape) (v : V128) (i : Nat)
    (x y : BitVec s.bitWidth) :
    replaceLaneBits (replaceLaneBits v s.bitWidth i x) s.bitWidth i y =
      replaceLaneBits v s.bitWidth i y := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_replaceLaneBits _ _ _ _ k hk,
      getLsbD_replaceLaneBits _ _ _ _ k hk,
      getLsbD_replaceLaneBits _ _ _ _ k hk]
  split <;> rfl

/-- **Theorem 4 (Disjoint-Lane Commutativity):**
    Replacements on distinct lanes `i ≠ j` commute. -/
theorem replaceLaneBits_comm (s : LaneShape) (v : V128) (i j : Nat) (hne : i ≠ j)
    (x y : BitVec s.bitWidth) :
    replaceLaneBits (replaceLaneBits v s.bitWidth i x) s.bitWidth j y =
      replaceLaneBits (replaceLaneBits v s.bitWidth j y) s.bitWidth i x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_replaceLaneBits _ _ _ _ k hk,
      getLsbD_replaceLaneBits _ _ _ _ k hk,
      getLsbD_replaceLaneBits _ _ _ _ k hk,
      getLsbD_replaceLaneBits _ _ _ _ k hk]
  have hdisj := disjoint_lanes_bit_intervals s i j hne
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul] at hdisj
  by_cases hi : i * s.bitWidth ≤ k ∧ k < i * s.bitWidth + s.bitWidth
  · have hj : ¬(j * s.bitWidth ≤ k ∧ k < j * s.bitWidth + s.bitWidth) := by omega
    simp [hi, hj]
  · by_cases hj : j * s.bitWidth ≤ k ∧ k < j * s.bitWidth + s.bitWidth
    · simp [hi, hj]
    · simp [hi, hj]

/-- **Theorem 5 (Write-Back Idempotence):**
    Extracting lane `i` and immediately writing it back into lane `i` is the exact identity on `v`. -/
theorem replaceLaneBits_extractLaneBits_id (s : LaneShape) (v : V128) (i : Nat) :
    replaceLaneBits v s.bitWidth i (extractLaneBits v s.bitWidth i) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_replaceLaneBits v s.bitWidth i (extractLaneBits v s.bitWidth i) k hk]
  split
  · rename_i h
    unfold extractLaneBits
    rw [BitVec.getLsbD_extractLsb']
    have hlt : k - i * s.bitWidth < s.bitWidth := by omega
    have hadd : i * s.bitWidth + (k - i * s.bitWidth) = k := by omega
    simp [hlt, hadd]
  · rfl

/-- Specialized typed helper lemmas for `i8x16`, `f32x4`, and `f64x2`. -/
theorem extractI8x16_replaceI8x16_same (v : V128) (i : Nat) (hi : i < 16) (x : BitVec 8) :
    extractI8x16 (replaceI8x16 v i x) i = x :=
  extractLaneBits_replaceLaneBits_same .i8x16 v i hi x

theorem extractI8x16_replaceI8x16_other (v : V128) (i j : Nat) (hj : j < 16) (hne : i ≠ j)
    (x : BitVec 8) :
    extractI8x16 (replaceI8x16 v i x) j = extractI8x16 v j :=
  extractLaneBits_replaceLaneBits_other .i8x16 v i j hj hne x

theorem extractLane32_replaceLane32_same (v : V128) (i : Nat) (hi : i < 4) (x : BitVec 32) :
    extractLane32 (replaceLane32 v i x) i = x :=
  extractLaneBits_replaceLaneBits_same .f32x4 v i hi x

theorem extractLane32_replaceLane32_other (v : V128) (i j : Nat) (hj : j < 4) (hne : i ≠ j)
    (x : BitVec 32) :
    extractLane32 (replaceLane32 v i x) j = extractLane32 v j :=
  extractLaneBits_replaceLaneBits_other .f32x4 v i j hj hne x

theorem extractLane64_replaceLane64_same (v : V128) (i : Nat) (hi : i < 2) (x : BitVec 64) :
    extractLane64 (replaceLane64 v i x) i = x :=
  extractLaneBits_replaceLaneBits_same .f64x2 v i hi x

theorem extractLane64_replaceLane64_other (v : V128) (i j : Nat) (hj : j < 2) (hne : i ≠ j)
    (x : BitVec 64) :
    extractLane64 (replaceLane64 v i x) j = extractLane64 v j :=
  extractLaneBits_replaceLaneBits_other .f64x2 v i j hj hne x

/-- Checked extract-after-replace returns `.ok val` for every valid lane index. -/
theorem checkedExtract_after_checkedReplace_same (s : LaneShape) (v : V128) (idx : Nat)
    (hidx : idx < s.laneCount) (val : BitVec s.bitWidth) :
    (checkedReplaceLane s v idx val >>= fun v' => checkedExtractLane s v' idx) = .ok val := by
  unfold checkedReplaceLane checkedExtractLane
  simp only [hidx, ite_true, Bind.bind, Except.bind]
  exact congrArg Except.ok (extractLaneBits_replaceLaneBits_same s v idx hidx val)

/-- Checked extract on a disjoint lane `j ≠ i` after `checkedReplaceLane` preserves lane `j`. -/
theorem checkedExtract_after_checkedReplace_other (s : LaneShape) (v : V128) (i j : Nat)
    (hi : i < s.laneCount) (hj : j < s.laneCount) (hne : i ≠ j) (val : BitVec s.bitWidth) :
    (checkedReplaceLane s v i val >>= fun v' => checkedExtractLane s v' j) =
      checkedExtractLane s v j := by
  unfold checkedReplaceLane checkedExtractLane
  simp only [hi, hj, ite_true, Bind.bind, Except.bind]
  exact congrArg Except.ok (extractLaneBits_replaceLaneBits_other s v i j hj hne val)

/-- **Theorem 6 (Unsigned `i8x16.extract_lane_u` Range Bound):**
    Every unsigned byte extraction fits strictly below `256` (upper 24 bits are zero). -/
theorem extractI8x16U_lt_256 (v : V128) (idx : Nat) :
    (extractI8x16U v idx).toNat < 256 := by
  unfold extractI8x16U
  rw [BitVec.toNat_setWidth]
  have h : (extractI8x16 v idx).toNat < 2 ^ 8 := (extractI8x16 v idx).isLt
  have hmod : (extractI8x16 v idx).toNat % 2 ^ 32 = (extractI8x16 v idx).toNat :=
    Nat.mod_eq_of_lt (by omega)
  omega

/-- **Theorem 7 (Unsigned `i16x8.extract_lane_u` Range Bound):**
    Every unsigned 16-bit lane extraction fits strictly below `65536` (upper 16 bits are zero). -/
theorem extractI16x8U_lt_65536 (v : V128) (idx : Nat) :
    (extractI16x8U v idx).toNat < 65536 := by
  unfold extractI16x8U
  rw [BitVec.toNat_setWidth]
  have h : (extractI16x8 v idx).toNat < 2 ^ 16 := (extractI16x8 v idx).isLt
  have hmod : (extractI16x8 v idx).toNat % 2 ^ 32 = (extractI16x8 v idx).toNat :=
    Nat.mod_eq_of_lt (by omega)
  omega

/-- **Theorem 8 (Signed & Unsigned Narrow-Lane Truncation Recovery):**
    Truncating either `i8x16.extract_lane_s` or `i8x16.extract_lane_u` back to 8 bits recovers the
    exact raw byte in lane `idx`. -/
theorem extractI8x16S_trunc_eq (v : V128) (idx : Nat) :
    BitVec.setWidth 8 (extractI8x16S v idx) = extractI8x16 v idx := by
  unfold extractI8x16S
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  have hk32 : k < 32 := by omega
  simp [hk, hk32]

theorem extractI8x16U_trunc_eq (v : V128) (idx : Nat) :
    BitVec.setWidth 8 (extractI8x16U v idx) = extractI8x16 v idx := by
  unfold extractI8x16U
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  have hk32 : k < 32 := by omega
  simp [hk, hk32]

/-- Signed & unsigned `i16x8` truncation recovery. -/
theorem extractI16x8S_trunc_eq (v : V128) (idx : Nat) :
    BitVec.setWidth 16 (extractI16x8S v idx) = extractI16x8 v idx := by
  unfold extractI16x8S
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  have hk32 : k < 32 := by omega
  simp [hk, hk32]

theorem extractI16x8U_trunc_eq (v : V128) (idx : Nat) :
    BitVec.setWidth 16 (extractI16x8U v idx) = extractI16x8 v idx := by
  unfold extractI16x8U
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  have hk32 : k < 32 := by omega
  simp [hk, hk32]

/-- Inductive helper for `splatLoop`: every filled lane `i < n` holds `val`. -/
private theorem extractLaneBits_splatLoop (s : LaneShape) (val : BitVec s.bitWidth) :
    ∀ (n : Nat), n ≤ s.laneCount → ∀ (i : Nat), i < n →
      extractLaneBits (splatLoop s.bitWidth val n) s.bitWidth i = val
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, hn, i, hi => by
    unfold splatLoop
    by_cases heq : i = n
    · subst heq
      exact extractLaneBits_replaceLaneBits_same s (splatLoop s.bitWidth val i) i (by omega) val
    · have hlt : i < n := by omega
      rw [extractLaneBits_replaceLaneBits_other s (splatLoop s.bitWidth val n) n i
          (by omega) (Ne.symm heq) val]
      exact extractLaneBits_splatLoop s val n (by omega) i hlt

/-- **Theorem 9 (Splat-Then-Extract Soundness):**
    For every `LaneShape`, splatting `val` and extracting any valid lane `i < s.laneCount`
    always returns `val` bit-for-bit. -/
theorem extractLaneBits_splatLane (s : LaneShape) (val : BitVec s.bitWidth)
    (i : Nat) (hi : i < s.laneCount) :
    extractLaneBits (splatLane s val) s.bitWidth i = val :=
  extractLaneBits_splatLoop s val s.laneCount (Nat.le_refl _) i hi

/-- Inductive helper for `shuffleLoop`: every byte `i < n` equals `shuffleSelectByte v1 v2 (sel i)`. -/
private theorem extractI8x16_shuffleLoop (v1 v2 : V128) (sel : Nat → Nat) :
    ∀ (n : Nat), n ≤ 16 → ∀ (i : Nat), i < n →
      extractI8x16 (shuffleLoop v1 v2 sel n) i = shuffleSelectByte v1 v2 (sel i)
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, hn, i, hi => by
    unfold shuffleLoop
    by_cases heq : i = n
    · subst heq
      exact extractI8x16_replaceI8x16_same (shuffleLoop v1 v2 sel i) i (by omega) _
    · have hlt : i < n := by omega
      rw [extractI8x16_replaceI8x16_other (shuffleLoop v1 v2 sel n) n i (by omega) (Ne.symm heq) _]
      exact extractI8x16_shuffleLoop v1 v2 sel n (by omega) i hlt

/-- **Theorem 10 (`i8x16.shuffle` Exact Byte-Routing Soundness):**
    When `checkedShuffleI8x16 v1 v2 lanes = .ok out`, every output byte `k < 16` equals
    lane `lanes.getD k 0` of `v1` (if `< 16`) or lane `lanes.getD k 0 - 16` of `v2` (if `16..31`). -/
theorem checkedShuffleI8x16_byte_sound (v1 v2 out : V128) (lanes : List Nat)
    (hok : checkedShuffleI8x16 v1 v2 lanes = .ok out) (k : Nat) (hk : k < 16) :
    extractI8x16 out k = shuffleSelectByte v1 v2 (lanes.getD k 0) := by
  unfold checkedShuffleI8x16 at hok
  split at hok
  · contradiction
  · split at hok
    · contradiction
    · injection hok with hEq
      subst hEq
      exact extractI8x16_shuffleLoop v1 v2 (fun j => lanes.getD j 0) 16 (Nat.le_refl _) k hk

/-! ============================================================================
    Part 4: IEEE-754 Binary32/Binary64 NaN Classification & Canonical NaN Rules
    ============================================================================ -/

-- IEEE-754 Binary32 (`f32`) bit layout: [31: sign | 30..23: exp (8b) | 22..0: frac (23b)]

/-- Extracts the 8-bit biased exponent of an `f32` bit pattern. -/
def exp32 (b : F32Bits) : BitVec 8 := BitVec.extractLsb' 23 8 b

/-- Extracts the 23-bit significand (mantissa) of an `f32` bit pattern. -/
def frac32 (b : F32Bits) : BitVec 23 := BitVec.extractLsb' 0 23 b

/-- Quiet-NaN bit mask within the 23-bit `f32` significand (bit 22 = `0x400000`). -/
def F32_QNAN_FRAC : BitVec 23 := 0x400000#23

/-- Positive canonical `f32` NaN (`0x7FC00000`). -/
def CANON_NAN_F32 : F32Bits := 0x7FC00000#32

/-- Negative canonical `f32` NaN (`0xFFC00000`). -/
def NEG_CANON_NAN_F32 : F32Bits := 0xFFC00000#32

/-- `b` is an IEEE-754 `f32` NaN (`exp == 0xFF` and `frac != 0`). -/
def isNaN32 (b : F32Bits) : Bool :=
  exp32 b == 0xFF#8 && frac32 b != 0#23

/-- `b` is an IEEE-754 `f32` quiet NaN (Wasm 2.0 arithmetic NaN: `exp == 0xFF` and quiet bit set). -/
def isQuietNaN32 (b : F32Bits) : Bool :=
  isNaN32 b && ((frac32 b &&& F32_QNAN_FRAC) != 0#23)

/-- `b` is an IEEE-754 `f32` signaling NaN (`exp == 0xFF`, `frac != 0`, quiet bit clear). -/
def isSignalingNaN32 (b : F32Bits) : Bool :=
  isNaN32 b && ((frac32 b &&& F32_QNAN_FRAC) == 0#23)

/-- `b` is a Wasm 2.0 canonical `f32` NaN (`±0x7FC00000`: `exp == 0xFF` and `frac == 0x400000`). -/
def isCanonicalNaN32 (b : F32Bits) : Bool :=
  exp32 b == 0xFF#8 && frac32 b == F32_QNAN_FRAC

/-- Deterministic Wasm `f32` NaN canonicalization (maps any NaN to `+0x7FC00000`, preserves non-NaNs). -/
def canonicalizeNaN32 (b : F32Bits) : F32Bits :=
  if isNaN32 b then CANON_NAN_F32 else b

-- IEEE-754 Binary64 (`f64`) bit layout: [63: sign | 62..52: exp (11b) | 51..0: frac (52b)]

/-- Extracts the 11-bit biased exponent of an `f64` bit pattern. -/
def exp64 (b : F64Bits) : BitVec 11 := BitVec.extractLsb' 52 11 b

/-- Extracts the 52-bit significand (mantissa) of an `f64` bit pattern. -/
def frac64 (b : F64Bits) : BitVec 52 := BitVec.extractLsb' 0 52 b

/-- Quiet-NaN bit mask within the 52-bit `f64` significand (bit 51 = `0x8000000000000`). -/
def F64_QNAN_FRAC : BitVec 52 := 0x8000000000000#52

/-- Positive canonical `f64` NaN (`0x7FF8000000000000`). -/
def CANON_NAN_F64 : F64Bits := 0x7FF8000000000000#64

/-- Negative canonical `f64` NaN (`0xFFF8000000000000`). -/
def NEG_CANON_NAN_F64 : F64Bits := 0xFFF8000000000000#64

/-- `b` is an IEEE-754 `f64` NaN (`exp == 0x7FF` and `frac != 0`). -/
def isNaN64 (b : F64Bits) : Bool :=
  exp64 b == 0x7FF#11 && frac64 b != 0#52

/-- `b` is an IEEE-754 `f64` quiet NaN (Wasm 2.0 arithmetic NaN: `exp == 0x7FF` and quiet bit set). -/
def isQuietNaN64 (b : F64Bits) : Bool :=
  isNaN64 b && ((frac64 b &&& F64_QNAN_FRAC) != 0#52)

/-- `b` is an IEEE-754 `f64` signaling NaN (`exp == 0x7FF`, `frac != 0`, quiet bit clear). -/
def isSignalingNaN64 (b : F64Bits) : Bool :=
  isNaN64 b && ((frac64 b &&& F64_QNAN_FRAC) == 0#52)

/-- `b` is a Wasm 2.0 canonical `f64` NaN (`±0x7FF8000000000000`: `exp == 0x7FF` and `frac == 2^51`). -/
def isCanonicalNaN64 (b : F64Bits) : Bool :=
  exp64 b == 0x7FF#11 && frac64 b == F64_QNAN_FRAC

/-- Deterministic Wasm `f64` NaN canonicalization (maps any NaN to `+0x7FF8000000000000`, preserves non-NaNs). -/
def canonicalizeNaN64 (b : F64Bits) : F64Bits :=
  if isNaN64 b then CANON_NAN_F64 else b

-- Core IEEE-754 NaN classification theorems (`f32`)

/-- Every canonical `f32` NaN is a NaN. -/
theorem isCanonicalNaN32_implies_isNaN32 (b : F32Bits) (h : isCanonicalNaN32 b = true) :
    isNaN32 b = true := by
  unfold isCanonicalNaN32 at h
  unfold isNaN32
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h ⊢
  refine ⟨h.1, ?_⟩
  rw [h.2]
  decide

/-- Every canonical `f32` NaN is an arithmetic (quiet) NaN. -/
theorem isCanonicalNaN32_implies_isQuietNaN32 (b : F32Bits) (h : isCanonicalNaN32 b = true) :
    isQuietNaN32 b = true := by
  have hnan := isCanonicalNaN32_implies_isNaN32 b h
  unfold isCanonicalNaN32 at h
  unfold isQuietNaN32
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h ⊢
  refine ⟨hnan, ?_⟩
  rw [h.2]
  decide

/-- Quiet and signaling NaNs are mutually exclusive (`f32`). -/
theorem not_quiet_and_signaling_f32 (b : F32Bits) :
    ¬(isQuietNaN32 b = true ∧ isSignalingNaN32 b = true) := by
  unfold isQuietNaN32 isSignalingNaN32
  intro ⟨hq, hs⟩
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hq hs
  exact hq.2 hs.2

/-- Every `f32` NaN is either quiet or signaling. -/
theorem isNaN32_iff_quiet_or_signaling (b : F32Bits) :
    isNaN32 b = true ↔ (isQuietNaN32 b = true ∨ isSignalingNaN32 b = true) := by
  unfold isQuietNaN32 isSignalingNaN32
  constructor
  · intro h
    by_cases hq : (frac32 b &&& F32_QNAN_FRAC) = 0#23
    · exact Or.inr (by simp [h, hq])
    · exact Or.inl (by simp [h, hq])
  · intro h
    rcases h with hq | hs
    · simp only [Bool.and_eq_true] at hq
      exact hq.1
    · simp only [Bool.and_eq_true] at hs
      exact hs.1

/-- `CANON_NAN_F32` is canonical, quiet, and not signaling. -/
theorem canon_nan_f32_props :
    isCanonicalNaN32 CANON_NAN_F32 = true ∧
    isQuietNaN32 CANON_NAN_F32 = true ∧
    isSignalingNaN32 CANON_NAN_F32 = false := by
  decide

/-- `canonicalizeNaN32` maps every NaN to a canonical NaN. -/
theorem canonicalizeNaN32_of_nan (b : F32Bits) (h : isNaN32 b = true) :
    isCanonicalNaN32 (canonicalizeNaN32 b) = true := by
  unfold canonicalizeNaN32
  simp [h]
  decide

/-- `canonicalizeNaN32` is the bit-exact identity on all non-NaNs (`±0.0`, `±∞`, finite numbers). -/
theorem canonicalizeNaN32_of_non_nan (b : F32Bits) (h : isNaN32 b = false) :
    canonicalizeNaN32 b = b := by
  unfold canonicalizeNaN32
  simp [h]

/-- `canonicalizeNaN32` is idempotent on all 32-bit patterns. -/
theorem canonicalizeNaN32_idempotent (b : F32Bits) :
    canonicalizeNaN32 (canonicalizeNaN32 b) = canonicalizeNaN32 b := by
  by_cases h : isNaN32 b = true
  · unfold canonicalizeNaN32
    have hcanon : isNaN32 CANON_NAN_F32 = true := by decide
    simp [h, hcanon]
  · have hf : isNaN32 b = false := Bool.eq_false_iff.mpr h
    unfold canonicalizeNaN32
    simp [hf]

/-- `canonicalizeNaN32` eliminates all signaling NaNs. -/
theorem canonicalizeNaN32_no_snan (b : F32Bits) :
    isSignalingNaN32 (canonicalizeNaN32 b) = false := by
  by_cases h : isNaN32 b = true
  · unfold canonicalizeNaN32
    simp [h]
    decide
  · have hf : isNaN32 b = false := Bool.eq_false_iff.mpr h
    unfold canonicalizeNaN32 isSignalingNaN32
    simp [hf]

-- Core IEEE-754 NaN classification theorems (`f64`)

/-- Every canonical `f64` NaN is a NaN. -/
theorem isCanonicalNaN64_implies_isNaN64 (b : F64Bits) (h : isCanonicalNaN64 b = true) :
    isNaN64 b = true := by
  unfold isCanonicalNaN64 at h
  unfold isNaN64
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h ⊢
  refine ⟨h.1, ?_⟩
  rw [h.2]
  decide

/-- Every canonical `f64` NaN is an arithmetic (quiet) NaN. -/
theorem isCanonicalNaN64_implies_isQuietNaN64 (b : F64Bits) (h : isCanonicalNaN64 b = true) :
    isQuietNaN64 b = true := by
  have hnan := isCanonicalNaN64_implies_isNaN64 b h
  unfold isCanonicalNaN64 at h
  unfold isQuietNaN64
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h ⊢
  refine ⟨hnan, ?_⟩
  rw [h.2]
  decide

/-- Quiet and signaling NaNs are mutually exclusive (`f64`). -/
theorem not_quiet_and_signaling_f64 (b : F64Bits) :
    ¬(isQuietNaN64 b = true ∧ isSignalingNaN64 b = true) := by
  unfold isQuietNaN64 isSignalingNaN64
  intro ⟨hq, hs⟩
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hq hs
  exact hq.2 hs.2

/-- Every `f64` NaN is either quiet or signaling. -/
theorem isNaN64_iff_quiet_or_signaling (b : F64Bits) :
    isNaN64 b = true ↔ (isQuietNaN64 b = true ∨ isSignalingNaN64 b = true) := by
  unfold isQuietNaN64 isSignalingNaN64
  constructor
  · intro h
    by_cases hq : (frac64 b &&& F64_QNAN_FRAC) = 0#52
    · exact Or.inr (by simp [h, hq])
    · exact Or.inl (by simp [h, hq])
  · intro h
    rcases h with hq | hs
    · simp only [Bool.and_eq_true] at hq
      exact hq.1
    · simp only [Bool.and_eq_true] at hs
      exact hs.1

/-- `CANON_NAN_F64` is canonical, quiet, and not signaling. -/
theorem canon_nan_f64_props :
    isCanonicalNaN64 CANON_NAN_F64 = true ∧
    isQuietNaN64 CANON_NAN_F64 = true ∧
    isSignalingNaN64 CANON_NAN_F64 = false := by
  decide

/-- `canonicalizeNaN64` maps every NaN to a canonical NaN. -/
theorem canonicalizeNaN64_of_nan (b : F64Bits) (h : isNaN64 b = true) :
    isCanonicalNaN64 (canonicalizeNaN64 b) = true := by
  unfold canonicalizeNaN64
  simp [h]
  decide

/-- `canonicalizeNaN64` is the bit-exact identity on all non-NaNs (`±0.0`, `±∞`, finite numbers). -/
theorem canonicalizeNaN64_of_non_nan (b : F64Bits) (h : isNaN64 b = false) :
    canonicalizeNaN64 b = b := by
  unfold canonicalizeNaN64
  simp [h]

/-- `canonicalizeNaN64` is idempotent on all 64-bit patterns. -/
theorem canonicalizeNaN64_idempotent (b : F64Bits) :
    canonicalizeNaN64 (canonicalizeNaN64 b) = canonicalizeNaN64 b := by
  by_cases h : isNaN64 b = true
  · unfold canonicalizeNaN64
    have hcanon : isNaN64 CANON_NAN_F64 = true := by decide
    simp [h, hcanon]
  · have hf : isNaN64 b = false := Bool.eq_false_iff.mpr h
    unfold canonicalizeNaN64
    simp [hf]

/-- `canonicalizeNaN64` eliminates all signaling NaNs. -/
theorem canonicalizeNaN64_no_snan (b : F64Bits) :
    isSignalingNaN64 (canonicalizeNaN64 b) = false := by
  by_cases h : isNaN64 b = true
  · unfold canonicalizeNaN64
    simp [h]
    decide
  · have hf : isNaN64 b = false := Bool.eq_false_iff.mpr h
    unfold canonicalizeNaN64 isSignalingNaN64
    simp [hf]

-- WebAssembly 2.0 §4.3.3 NaN Propagation Specification & Deterministic Refinement

/-- WebAssembly 2.0 §4.3.3 `nan(inputs)` admissibility predicate for `f32` arithmetic results:
    - If every input NaN is canonical (including when no input is NaN, e.g., `0/0`),
      the resulting NaN MUST be a canonical NaN.
    - If any input is a non-canonical NaN, the resulting NaN may be any arithmetic (quiet) NaN. -/
def wasmNaNResultAllowed32 (inputs : List F32Bits) (res : F32Bits) : Prop :=
  if inputs.all (fun x => !isNaN32 x || isCanonicalNaN32 x) then
    isCanonicalNaN32 res = true
  else
    isQuietNaN32 res = true

/-- WebAssembly 2.0 §4.3.3 `nan(inputs)` admissibility predicate for `f64` arithmetic results. -/
def wasmNaNResultAllowed64 (inputs : List F64Bits) (res : F64Bits) : Prop :=
  if inputs.all (fun x => !isNaN64 x || isCanonicalNaN64 x) then
    isCanonicalNaN64 res = true
  else
    isQuietNaN64 res = true

/-- **Theorem 11 (Deterministic Canonicalization Refines Wasm 2.0 §4.3.3 for `f32`):**
    Returning `canonicalizeNaN32 raw` for any NaN result `raw` ALWAYS satisfies the Wasm 2.0
    `nan(inputs)` specification, regardless of whether inputs contained canonical or non-canonical NaNs. -/
theorem canonicalizeNaN32_refines_wasm_spec (inputs : List F32Bits) (raw : F32Bits)
    (hnan : isNaN32 raw = true) :
    wasmNaNResultAllowed32 inputs (canonicalizeNaN32 raw) := by
  unfold wasmNaNResultAllowed32
  have hcanon : isCanonicalNaN32 (canonicalizeNaN32 raw) = true :=
    canonicalizeNaN32_of_nan raw hnan
  split
  · exact hcanon
  · exact isCanonicalNaN32_implies_isQuietNaN32 _ hcanon

/-- **Theorem 12 (Deterministic Canonicalization Refines Wasm 2.0 §4.3.3 for `f64`):**
    Returning `canonicalizeNaN64 raw` for any NaN result `raw` ALWAYS satisfies the Wasm 2.0
    `nan(inputs)` specification. -/
theorem canonicalizeNaN64_refines_wasm_spec (inputs : List F64Bits) (raw : F64Bits)
    (hnan : isNaN64 raw = true) :
    wasmNaNResultAllowed64 inputs (canonicalizeNaN64 raw) := by
  unfold wasmNaNResultAllowed64
  have hcanon : isCanonicalNaN64 (canonicalizeNaN64 raw) = true :=
    canonicalizeNaN64_of_nan raw hnan
  split
  · exact hcanon
  · exact isCanonicalNaN64_implies_isQuietNaN64 _ hcanon

-- Lane-wise `f32x4` and `f64x2` NaN Canonicalization & Cross-Lane Isolation

/-- Applies `canonicalizeNaN32` independently to each of the 4 `f32x4` lanes. -/
def canonicalizeF32x4 (v : V128) : V128 :=
  replaceLane32
    (replaceLane32
      (replaceLane32
        (replaceLane32 v 0 (canonicalizeNaN32 (extractLane32 v 0)))
        1 (canonicalizeNaN32 (extractLane32 v 1)))
      2 (canonicalizeNaN32 (extractLane32 v 2)))
    3 (canonicalizeNaN32 (extractLane32 v 3))

/-- Applies `canonicalizeNaN64` independently to each of the 2 `f64x2` lanes. -/
def canonicalizeF64x2 (v : V128) : V128 :=
  replaceLane64
    (replaceLane64 v 0 (canonicalizeNaN64 (extractLane64 v 0)))
    1 (canonicalizeNaN64 (extractLane64 v 1))

/-- **Theorem 13 (Exact Per-Lane Semantics of `canonicalizeF32x4`):**
    For every lane `i < 4`, extracting lane `i` from `canonicalizeF32x4 v` equals
    `canonicalizeNaN32 (extractLane32 v i)`. -/
theorem extractLane32_canonicalizeF32x4 (v : V128) (i : Nat) (hi : i < 4) :
    extractLane32 (canonicalizeF32x4 v) i = canonicalizeNaN32 (extractLane32 v i) := by
  unfold canonicalizeF32x4
  match i with
  | 0 =>
    rw [extractLane32_replaceLane32_other _ 3 0 (by decide) (by decide)]
    rw [extractLane32_replaceLane32_other _ 2 0 (by decide) (by decide)]
    rw [extractLane32_replaceLane32_other _ 1 0 (by decide) (by decide)]
    exact extractLane32_replaceLane32_same _ 0 (by decide) _
  | 1 =>
    rw [extractLane32_replaceLane32_other _ 3 1 (by decide) (by decide)]
    rw [extractLane32_replaceLane32_other _ 2 1 (by decide) (by decide)]
    exact extractLane32_replaceLane32_same _ 1 (by decide) _
  | 2 =>
    rw [extractLane32_replaceLane32_other _ 3 2 (by decide) (by decide)]
    exact extractLane32_replaceLane32_same _ 2 (by decide) _
  | 3 =>
    exact extractLane32_replaceLane32_same _ 3 (by decide) _
  | n + 4 => omega

/-- **Theorem 14 (Exact Per-Lane Semantics of `canonicalizeF64x2`):**
    For every lane `i < 2`, extracting lane `i` from `canonicalizeF64x2 v` equals
    `canonicalizeNaN64 (extractLane64 v i)`. -/
theorem extractLane64_canonicalizeF64x2 (v : V128) (i : Nat) (hi : i < 2) :
    extractLane64 (canonicalizeF64x2 v) i = canonicalizeNaN64 (extractLane64 v i) := by
  unfold canonicalizeF64x2
  match i with
  | 0 =>
    rw [extractLane64_replaceLane64_other _ 1 0 (by decide) (by decide)]
    exact extractLane64_replaceLane64_same _ 0 (by decide) _
  | 1 =>
    exact extractLane64_replaceLane64_same _ 1 (by decide) _
  | n + 2 => omega

/-- **Theorem 15 (`canonicalizeF32x4` Eliminates All Signaling NaNs and Preserves Non-NaN Lanes):** -/
theorem canonicalizeF32x4_sound (v : V128) (i : Nat) (hi : i < 4) :
    isSignalingNaN32 (extractLane32 (canonicalizeF32x4 v) i) = false ∧
    (isNaN32 (extractLane32 v i) = true →
      isCanonicalNaN32 (extractLane32 (canonicalizeF32x4 v) i) = true) ∧
    (isNaN32 (extractLane32 v i) = false →
      extractLane32 (canonicalizeF32x4 v) i = extractLane32 v i) := by
  rw [extractLane32_canonicalizeF32x4 v i hi]
  exact ⟨canonicalizeNaN32_no_snan _,
         canonicalizeNaN32_of_nan _,
         canonicalizeNaN32_of_non_nan _⟩

/-- **Theorem 16 (`canonicalizeF64x2` Eliminates All Signaling NaNs and Preserves Non-NaN Lanes):** -/
theorem canonicalizeF64x2_sound (v : V128) (i : Nat) (hi : i < 2) :
    isSignalingNaN64 (extractLane64 (canonicalizeF64x2 v) i) = false ∧
    (isNaN64 (extractLane64 v i) = true →
      isCanonicalNaN64 (extractLane64 (canonicalizeF64x2 v) i) = true) ∧
    (isNaN64 (extractLane64 v i) = false →
      extractLane64 (canonicalizeF64x2 v) i = extractLane64 v i) := by
  rw [extractLane64_canonicalizeF64x2 v i hi]
  exact ⟨canonicalizeNaN64_no_snan _,
         canonicalizeNaN64_of_nan _,
         canonicalizeNaN64_of_non_nan _⟩

/-- **Theorem 17 (Bit-Exactness of `f32x4.replace_lane` / `f32x4.extract_lane` on Arbitrary NaNs):**
    Per Wasm 2.0 §4.4.4, `f32x4.extract_lane` and `f32x4.replace_lane` preserve exact NaN bit
    patterns (sign bit, quiet bit, and 22-bit payload) without quieting or canonicalization,
    and do not perturb any other lane. -/
theorem f32x4_lane_ops_bit_exact_on_nan (v : V128) (i j : Nat)
    (hi : i < 4) (hj : j < 4) (hne : i ≠ j) (nanBits : F32Bits) :
    extractLane32 (replaceLane32 v i nanBits) i = nanBits ∧
    extractLane32 (replaceLane32 v i nanBits) j = extractLane32 v j :=
  ⟨extractLane32_replaceLane32_same v i hi nanBits,
   extractLane32_replaceLane32_other v i j hj hne nanBits⟩

/-- **Theorem 18 (Bit-Exactness of `f64x2.replace_lane` / `f64x2.extract_lane` on Arbitrary NaNs):** -/
theorem f64x2_lane_ops_bit_exact_on_nan (v : V128) (i j : Nat)
    (hi : i < 2) (hj : j < 2) (hne : i ≠ j) (nanBits : F64Bits) :
    extractLane64 (replaceLane64 v i nanBits) i = nanBits ∧
    extractLane64 (replaceLane64 v i nanBits) j = extractLane64 v j :=
  ⟨extractLane64_replaceLane64_same v i hi nanBits,
   extractLane64_replaceLane64_other v i j hj hne nanBits⟩

/-! ============================================================================
    Part 5: Fail-Closed `0xFD` Bytecode Codec & Lane-Bounds Gate
    ============================================================================ -/

/-- Decoded WebAssembly 2.0 SIMD128 lane instruction `(op, laneIdx)`. -/
structure DecodedLaneInst where
  op      : SimdLaneOp
  laneIdx : Nat
  deriving DecidableEq, Repr

/-- Encodes a Wasm 2.0 SIMD128 lane instruction `[0xFD, subOp, laneIdx]`, failing closed with
    `.invalidLaneIndex` if `laneIdx >= op.shape.laneCount`. -/
def encodeLaneInst (op : SimdLaneOp) (laneIdx : Nat) : Except LaneDecodeErr (List UInt8) :=
  if laneIdx < op.shape.laneCount then
    .ok [WASM_SIMD_PREFIX, op.subOpcode, UInt8.ofNat laneIdx]
  else
    .error .invalidLaneIndex

/-- Decodes a 3-byte Wasm 2.0 SIMD128 lane instruction `[0xFD, subOp, laneIdx]`, failing closed
    on bad prefix, unknown sub-opcode, truncated immediate, or out-of-bounds lane index. -/
def decodeLaneInst (bytes : List UInt8) : Except LaneDecodeErr DecodedLaneInst :=
  match bytes with
  | prefixByte :: subByte :: laneByte :: _ =>
    if prefixByte != WASM_SIMD_PREFIX then
      .error .invalidPrefix
    else
      match SimdLaneOp.fromSubOpcode subByte with
      | none => .error .unknownSubOpcode
      | some op =>
        let lane := laneByte.toNat
        if lane < op.shape.laneCount then
          .ok { op := op, laneIdx := lane }
        else
          .error .invalidLaneIndex
  | _ => .error .truncatedImmediate

/-- Every valid lane index is `< 16`, hence fits losslessly in a single `UInt8`. -/
theorem validLaneIdx_lt_256 (s : LaneShape) (idx : Nat) (h : idx < s.laneCount) :
    idx < 256 := by
  cases s <;> simp [LaneShape.laneCount] at h <;> omega

/-- **Theorem 19 (Codec Encode/Decode Round-Trip Soundness):**
    For every `SimdLaneOp` and valid `laneIdx < op.shape.laneCount`, encoding and then decoding
    succeeds and recovers `{ op, laneIdx }` exactly. -/
theorem decodeLaneInst_encodeLaneInst_roundtrip (op : SimdLaneOp) (laneIdx : Nat)
    (h : laneIdx < op.shape.laneCount) :
    (encodeLaneInst op laneIdx >>= decodeLaneInst) = .ok { op := op, laneIdx := laneIdx } := by
  unfold encodeLaneInst
  simp only [h, ite_true, Bind.bind, Except.bind]
  unfold decodeLaneInst
  have hlt256 : laneIdx < 256 := validLaneIdx_lt_256 op.shape laneIdx h
  have htoNat : (UInt8.ofNat laneIdx).toNat = laneIdx := by
    change (BitVec.ofNat 8 laneIdx).toNat = laneIdx
    simp [Nat.mod_eq_of_lt hlt256]
  simp [subOpcode_roundtrip, htoNat, h]

/-- **Theorem 20 (Decoder Bounds Guarantee):**
    Any instruction accepted by `decodeLaneInst` is guaranteed to satisfy
    `inst.laneIdx < inst.op.shape.laneCount`, so its subsequent `checkedExtractLane` and
    `checkedReplaceLane` calls can NEVER fail with `.invalidLaneIndex`. -/
theorem decodeLaneInst_implies_valid_bounds (bytes : List UInt8) (inst : DecodedLaneInst)
    (hok : decodeLaneInst bytes = .ok inst) :
    inst.laneIdx < inst.op.shape.laneCount := by
  unfold decodeLaneInst at hok
  cases bytes with
  | nil => contradiction
  | cons b0 rest0 =>
    cases rest0 with
    | nil => contradiction
    | cons b1 rest1 =>
      cases rest1 with
      | nil => contradiction
      | cons b2 rest2 =>
        dsimp only at hok
        split at hok
        · contradiction
        · cases hsub : SimdLaneOp.fromSubOpcode b1 with
          | none => simp [hsub] at hok
          | some op =>
            simp only [hsub] at hok
            split at hok
            · rename_i hlt
              injection hok with hEq
              subst hEq
              exact hlt
            · contradiction

/-! ============================================================================
    Part 6: Concrete Executable Witnesses (`decide` / `rfl`)
    ============================================================================ -/

/-- Witness 1: `i8x16` signed vs. unsigned extraction of `0x80` (`-128` vs. `128`) at lane 15. -/
theorem witness_i8x16_lane15_signed_unsigned :
    let v := replaceI8x16 0#128 15 0x80#8
    extractI8x16S v 15 = 0xFFFFFF80#32 ∧
    extractI8x16U v 15 = 0x00000080#32 ∧
    extractI8x16 v 0 = 0x00#8 := by
  decide

/-- Witness 2: `f64x2` bit-exact preservation of a signaling NaN (`0x7FF0000000000001`) in lane 1
    and `-0.0` (`0x8000000000000000`) in lane 0. -/
theorem witness_f64x2_snan_and_neg_zero_preserved :
    let negZero : F64Bits := 0x8000000000000000#64
    let sNaN    : F64Bits := 0x7FF0000000000001#64
    let v := replaceLane64 (replaceLane64 0#128 0 negZero) 1 sNaN
    extractLane64 v 0 = negZero ∧
    extractLane64 v 1 = sNaN ∧
    isSignalingNaN64 (extractLane64 v 1) = true ∧
    isNaN64 (extractLane64 v 0) = false := by
  decide

/-- Witness 3: `canonicalizeF64x2` canonicalizes the sNaN in lane 1 while preserving `-0.0` in lane 0. -/
theorem witness_canonicalizeF64x2_mixed :
    let negZero : F64Bits := 0x8000000000000000#64
    let sNaN    : F64Bits := 0x7FF0000000000001#64
    let v  := replaceLane64 (replaceLane64 0#128 0 negZero) 1 sNaN
    let vc := canonicalizeF64x2 v
    extractLane64 vc 0 = negZero ∧
    extractLane64 vc 1 = CANON_NAN_F64 ∧
    isCanonicalNaN64 (extractLane64 vc 1) = true := by
  decide

/-- Witness 4: `canonicalizeF32x4` on a 4-lane vector with `+1.0`, `-0.0`, sNaN, and negative custom qNaN. -/
theorem witness_canonicalizeF32x4_mixed :
    let oneF32    : F32Bits := 0x3F800000#32
    let negZero32 : F32Bits := 0x80000000#32
    let sNaN32    : F32Bits := 0x7F800001#32
    let negQNaN32 : F32Bits := 0xFFC01234#32
    let v := replaceLane32
               (replaceLane32
                 (replaceLane32
                   (replaceLane32 0#128 0 oneF32) 1 negZero32) 2 sNaN32) 3 negQNaN32
    let vc := canonicalizeF32x4 v
    extractLane32 vc 0 = oneF32 ∧
    extractLane32 vc 1 = negZero32 ∧
    extractLane32 vc 2 = CANON_NAN_F32 ∧
    extractLane32 vc 3 = CANON_NAN_F32 := by
  decide

/-- Witness 5: Concrete `0xFD` bytecode round-trip for `f64x2.extract_lane 1` (`0xFD 0x21 0x01`)
    and `i8x16.replace_lane 15` (`0xFD 0x17 0x0F`). -/
theorem witness_bytecode_codec_f64x2_and_i8x16 :
    encodeLaneInst .f64x2Extract 1 = .ok [0xFD, 0x21, 0x01] ∧
    decodeLaneInst [0xFD, 0x21, 0x01] = .ok { op := .f64x2Extract, laneIdx := 1 } ∧
    encodeLaneInst .i8x16Replace 15 = .ok [0xFD, 0x17, 0x0F] ∧
    decodeLaneInst [0xFD, 0x17, 0x0F] = .ok { op := .i8x16Replace, laneIdx := 15 } :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Witness 6: Concrete `i8x16.shuffle` interleaving bytes from `v1` and `v2`. -/
theorem witness_i8x16_shuffle_interleave :
    let v1 := replaceI8x16 (replaceI8x16 0#128 0 0xAA#8) 1 0xBB#8
    let v2 := replaceI8x16 (replaceI8x16 0#128 0 0xCC#8) 1 0xDD#8
    let lanes := [0, 16, 1, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    (checkedShuffleI8x16 v1 v2 lanes >>= fun out =>
      .ok (extractI8x16 out 0, extractI8x16 out 1, extractI8x16 out 2, extractI8x16 out 3)) =
      .ok (0xAA#8, 0xCC#8, 0xBB#8, 0xDD#8) :=
  rfl

/-! ============================================================================
    Part 7: Negative-Control Counterexample Theorems
    ============================================================================ -/

/-- Counterexample 1: Out-of-bounds lane index `2` on `f64x2` is rejected fail-closed by both
    `checkedExtractLane` and `decodeLaneInst`. -/
theorem neg_oob_lane_f64x2_rejected :
    checkedExtractLane .f64x2 0#128 2 = .error .invalidLaneIndex ∧
    decodeLaneInst [0xFD, 0x21, 0x02] = .error .invalidLaneIndex :=
  ⟨rfl, rfl⟩

/-- Counterexample 2: Out-of-bounds lane index `4` on `f32x4` and `16` on `i8x16` are rejected. -/
theorem neg_oob_lane_f32x4_and_i8x16_rejected :
    checkedReplaceLane .f32x4 0#128 4 0x3F800000#32 = .error .invalidLaneIndex ∧
    encodeLaneInst .i8x16ExtractS 16 = .error .invalidLaneIndex :=
  ⟨rfl, rfl⟩

/-- Counterexample 3: `i8x16.shuffle` with lane selector `32` (mirroring the negative test in
    `zed/backend/wasm_full/facade.zed`) is rejected fail-closed with `.invalidShuffleLane`. -/
theorem neg_oob_shuffle_lane_32_rejected :
    checkedShuffleI8x16 0#128 0#128 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 32] =
      .error .invalidShuffleLane :=
  rfl

/-- Counterexample 4: Without the `idx < laneCount` bounds guard, unchecked bit-level replacement
    and extraction at `idx = 2` on `f64x2` (`shift = 128`) silently loses the written value and
    breaks read-after-write soundness. -/
theorem neg_unchecked_oob_f64x2_breaks_roundtrip :
    ∃ (v : V128) (x : F64Bits),
      extractLane64 (replaceLane64 v 2 x) 2 ≠ x := by
  refine ⟨0#128, 0x3FF0000000000000#64, ?_⟩
  decide

/-- Counterexample 5: A signaling NaN (`0x7F800001#32` or `0x7FF0000000000001#64`) is NOT a quiet
    (arithmetic) NaN and NOT a canonical NaN, so returning it from a Wasm arithmetic op violates
    Wasm 2.0 §4.3.3. -/
theorem neg_snan_violates_wasm_arith_nan_spec :
    let s32 : F32Bits := 0x7F800001#32
    let s64 : F64Bits := 0x7FF0000000000001#64
    isNaN32 s32 = true ∧ ¬wasmNaNResultAllowed32 [s32] s32 ∧
    isNaN64 s64 = true ∧ ¬wasmNaNResultAllowed64 [s64] s64 := by
  unfold wasmNaNResultAllowed32 wasmNaNResultAllowed64
  decide

/-- Counterexample 6: A non-canonical quiet NaN (`0x7FC00001#32` or `0x7FF8000000000001#64`) is
    NOT allowed when all NaN inputs are canonical (Wasm 2.0 §4.3.3 canonical-NaN rule). -/
theorem neg_custom_qnan_violates_canonical_input_rule :
    let q32 : F32Bits := 0x7FC00001#32
    let q64 : F64Bits := 0x7FF8000000000001#64
    isQuietNaN32 q32 = true ∧ ¬wasmNaNResultAllowed32 [CANON_NAN_F32] q32 ∧
    isQuietNaN64 q64 = true ∧ ¬wasmNaNResultAllowed64 [CANON_NAN_F64] q64 := by
  unfold wasmNaNResultAllowed32 wasmNaNResultAllowed64
  decide

/-- Counterexample 7: Canonicalizing during `f64x2.extract_lane` alters a custom-payload NaN,
    proving why `extract_lane` MUST be bit-preserving rather than canonicalizing. -/
theorem neg_canonicalize_breaks_bit_exact_f64x2_extract :
    ∃ (v : V128),
      canonicalizeNaN64 (extractLane64 v 0) ≠ extractLane64 v 0 := by
  refine ⟨replaceLane64 0#128 0 0xFFF8000000000001#64, ?_⟩
  decide

/-- Counterexample 8: `i8x16.extract_lane_s` and `i8x16.extract_lane_u` diverge on bytes `>= 0x80`,
    proving signed and unsigned narrow-lane extraction are semantically distinct. -/
theorem neg_signed_vs_unsigned_i8x16_diverge :
    ∃ (v : V128), extractI8x16S v 0 ≠ extractI8x16U v 0 := by
  refine ⟨replaceI8x16 0#128 0 0x80#8, ?_⟩
  decide

/-- Counterexample 9: Truncated 2-byte sequence or non-`0xFD` prefix is rejected fail-closed. -/
theorem neg_truncated_or_bad_prefix_rejected :
    decodeLaneInst [0xFD, 0x21] = .error .truncatedImmediate ∧
    decodeLaneInst [0xFC, 0x21, 0x00] = .error .invalidPrefix ∧
    decodeLaneInst [0xFD, 0xFF, 0x00] = .error .unknownSubOpcode :=
  ⟨rfl, rfl, rfl⟩

/-! ============================================================================
    Part 8: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.W92.WasmSimd128LaneBoundsExtractSound.extractLaneBits_replaceLaneBits_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms extractLaneBits_replaceLaneBits_same

/-- info: 'ZedVerify.W92.WasmSimd128LaneBoundsExtractSound.extractLaneBits_replaceLaneBits_other' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms extractLaneBits_replaceLaneBits_other

/-- info: 'ZedVerify.W92.WasmSimd128LaneBoundsExtractSound.replaceLaneBits_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms replaceLaneBits_comm

/-- info: 'ZedVerify.W92.WasmSimd128LaneBoundsExtractSound.replaceLaneBits_extractLaneBits_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms replaceLaneBits_extractLaneBits_id

/-- info: 'ZedVerify.W92.WasmSimd128LaneBoundsExtractSound.extractLaneBits_splatLane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms extractLaneBits_splatLane

/-- info: 'ZedVerify.W92.WasmSimd128LaneBoundsExtractSound.checkedShuffleI8x16_byte_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms checkedShuffleI8x16_byte_sound

/-- info: 'ZedVerify.W92.WasmSimd128LaneBoundsExtractSound.canonicalizeNaN32_refines_wasm_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms canonicalizeNaN32_refines_wasm_spec

/-- info: 'ZedVerify.W92.WasmSimd128LaneBoundsExtractSound.canonicalizeNaN64_refines_wasm_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms canonicalizeNaN64_refines_wasm_spec

/-- info: 'ZedVerify.W92.WasmSimd128LaneBoundsExtractSound.canonicalizeF32x4_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms canonicalizeF32x4_sound

/-- info: 'ZedVerify.W92.WasmSimd128LaneBoundsExtractSound.canonicalizeF64x2_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms canonicalizeF64x2_sound

/-- info: 'ZedVerify.W92.WasmSimd128LaneBoundsExtractSound.decodeLaneInst_encodeLaneInst_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms decodeLaneInst_encodeLaneInst_roundtrip

/-- info: 'ZedVerify.W92.WasmSimd128LaneBoundsExtractSound.decodeLaneInst_implies_valid_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms decodeLaneInst_implies_valid_bounds

/-- info: 'ZedVerify.W92.WasmSimd128LaneBoundsExtractSound.neg_unchecked_oob_f64x2_breaks_roundtrip' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms neg_unchecked_oob_f64x2_breaks_roundtrip

/-- info: 'ZedVerify.W92.WasmSimd128LaneBoundsExtractSound.neg_snan_violates_wasm_arith_nan_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms neg_snan_violates_wasm_arith_nan_spec

end ZedVerify.W92.WasmSimd128LaneBoundsExtractSound
