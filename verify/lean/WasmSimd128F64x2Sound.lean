/-
  Wave 95 — Formal Verification (`w95_lean_06_wasm_simd128`):
  Wasm32 SIMD128 2-Lane `v128` Load/Op/Store Vectorization with Scalar Tail Epilogue
  (`verify/lean/WasmSimd128F64x2Sound.lean`).

  Standalone, zero-trust Lean 4.36.0 proof (pure `Init` only; zero external imports;
  zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`, zero `implemented_by`,
  zero `partial`, zero `native_decide`).

  Formalizes the 2-wide WebAssembly 2.0 SIMD128 (`0xFD`) loop vectorizer with scalar
  tail epilogue (mirroring `zed/backend/wasm_full/wasm_opt_simd128_vec.zed` and
  `zed/backend/wasm_full/wasm_opt_simd128_vec_helpers.zed`), proving bit-exact lane
  and linear-memory equivalence:

  1. **Byte-Addressed Wasm32 Linear Memory & Little-Endian `f64`/`v128` Encoding**:
     - Exact 8-byte little-endian `load64`/`store64` round-trip, disjoint-window
       framing, and disjoint-store commutativity over `BitVec 64` words.
     - Exact 128-bit `v128` isomorphism (`packV128`/`unpackV128`) between two 64-bit
       lanes (`V128Pair`) and `BitVec 128`, plus 16-byte `v128.load`/`v128.store`
       equivalence to paired 8-byte lane accesses.
     - Exact `splat`, `extract_lane 0/1`, and `replace_lane 0/1` lane semantics.

  2. **Strict IEEE-754 `f64x2` / `i64x2` Bit-Exact Lane Equivalence**:
     - Parametric strict IEEE-754 binary64 oracle (`F64Oracle`) operating directly on
       `BitVec 64` bit patterns (preserving `-0.0`, subnormals, NaN payloads, and
       non-contracting semantics without FMA), alongside wrapping `i64x2.add` with
       zero inter-lane carry across bit 63 -> bit 64.
     - Canonical `0xFD` sub-opcode injectivity and alignment/lane-index validation.

  3. **Bounded Linear Memory & Trap Equivalence**:
     - Exact equivalence between 16-byte `v128.load`/`v128.store` bounds checks
       (`ea + 16 ≤ memLen`) and paired 8-byte scalar lane bounds checks
       (`ea + 8 ≤ memLen ∧ (ea + 8) + 8 ≤ memLen`), preserving both values and OOB traps.

  4. **Non-Aliasing (`PairSafe`), Single-Step Equivalence & Zero-Local Runtime Guard**:
     - `vecStep_eq_two_scalarSteps`: under `PairSafe d a ∧ PairSafe d b`, one 2-lane
       `v128.load` / `v128.op` / `v128.store` step produces byte-for-byte identical
       linear memory to two consecutive scalar iterations `k` and `k + 1`.
     - Exact bitvector soundness of the zero-local runtime overlap guard
       `((d - s + 15) <u 31) && (d != s)` and static same-base overlap guard.
     - Explicit counterexample proving shifted overlap (`d = a + 8`) violates 2-lane
       vectorization and is caught by the runtime guard.

  5. **Overflow-Free Loop Bounds, Full Vector Loop + Scalar Tail Epilogue & Framing**:
     - Overflow-free Wasm32 unsigned and signed vector loop guards (`idx < n ∧ n - idx ≥ 2`).
     - `execVecWithTail_eq_execScalarLoop`: full end-to-end bit-exact linear-memory
       equivalence for arbitrary trip counts (even -> 0 scalar tail iterations;
       odd -> 1 scalar tail iteration), including in-place aliasing (`d = a`, `d = a = b`).
     - `execGuardedVecWithTail_eq_execScalarLoop`: unconditional equivalence with the
       runtime overlap guard for all non-wrapping 32-bit base addresses.
     - Byte-level framing outside `[d + 8 * idx, d + 8 * n)`, disjoint elementwise
       closed form, `@cryptosafe` identity bypass, and concrete bit-exact witnesses.
-/

namespace WasmSimd128F64x2Sound

/-! ## Section 1: Byte-Addressed Wasm32 Linear Memory & 64-Bit Little-Endian Encoding -/

abbrev Byte := BitVec 8
abbrev Word64 := BitVec 64
abbrev V128Bits := BitVec 128
abbrev Mem := Nat → Byte

/-- Extract byte `i` (`0 ≤ i < 8`) of a 64-bit word in little-endian order. -/
def byteOf64 (w : Word64) (i : Nat) : Byte :=
  (w >>> (8 * i)).truncate 8

/-- Reconstruct a 64-bit word from 8 little-endian bytes. -/
def packBytes8 (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) : Word64 :=
  b0.zeroExtend 64 |||
  (b1.zeroExtend 64 <<< 8) |||
  (b2.zeroExtend 64 <<< 16) |||
  (b3.zeroExtend 64 <<< 24) |||
  (b4.zeroExtend 64 <<< 32) |||
  (b5.zeroExtend 64 <<< 40) |||
  (b6.zeroExtend 64 <<< 48) |||
  (b7.zeroExtend 64 <<< 56)

/-- Load a 64-bit word (`f64` or `i64` bit pattern) in little-endian order from `ea`. -/
def load64 (m : Mem) (ea : Nat) : Word64 :=
  packBytes8
    (m ea) (m (ea + 1)) (m (ea + 2)) (m (ea + 3))
    (m (ea + 4)) (m (ea + 5)) (m (ea + 6)) (m (ea + 7))

/-- Update a single byte in linear memory. -/
def storeByte (m : Mem) (addr : Nat) (b : Byte) : Mem :=
  fun x => if x = addr then b else m x

/-- Store a 64-bit word in little-endian order at `ea .. ea + 7`. -/
def store64 (m : Mem) (ea : Nat) (w : Word64) : Mem :=
  fun x =>
    if ea ≤ x ∧ x < ea + 8 then
      byteOf64 w (x - ea)
    else
      m x

/-- Bit-level characterization of a zero-extended byte inside a `w`-bit word (`8 ≤ w`). -/
private theorem getLsbD_byte_zext {w : Nat} (b : Byte) (i : Nat) (hi : i < w) :
    (b.zeroExtend w).getLsbD i = (if i < 8 then b.getLsbD i else false) := by
  by_cases h8 : i < 8
  · simp [hi, h8]
  · simp [hi, h8, BitVec.getLsbD_of_ge b i (by omega)]

/-- Bit-level characterization of a shifted zero-extended byte inside a `w`-bit word. -/
private theorem getLsbD_byte_shift {w : Nat} (b : Byte) (s i : Nat) (hi : i < w) :
    ((b.zeroExtend w <<< s).getLsbD i) =
      (if s ≤ i ∧ i < s + 8 then b.getLsbD (i - s) else false) := by
  by_cases h : s ≤ i ∧ i < s + 8
  · have h1 : ¬ (i < s) := by omega
    simp [hi, h, h1]
  · by_cases hlt : i < s
    · simp [hi, h, hlt]
    · have hge8 : 8 ≤ i - s := by omega
      simp [hi, h, hlt, BitVec.getLsbD_of_ge b (i - s) hge8]

/-- Bit-level characterization of `byteOf64`. -/
private theorem getLsbD_byteOf64 (w : Word64) (k j : Nat) (hj : j < 8) :
    (byteOf64 w k).getLsbD j = w.getLsbD (8 * k + j) := by
  unfold byteOf64
  simp [hj, Nat.add_comm]

/-- Bit-level characterization of `packBytes8` at any bit `i < 64`. -/
private theorem getLsbD_packBytes8 (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) (i : Nat) (hi : i < 64) :
    (packBytes8 b0 b1 b2 b3 b4 b5 b6 b7).getLsbD i =
      if i < 8 then b0.getLsbD i
      else if i < 16 then b1.getLsbD (i - 8)
      else if i < 24 then b2.getLsbD (i - 16)
      else if i < 32 then b3.getLsbD (i - 24)
      else if i < 40 then b4.getLsbD (i - 32)
      else if i < 48 then b5.getLsbD (i - 40)
      else if i < 56 then b6.getLsbD (i - 48)
      else b7.getLsbD (i - 56) := by
  unfold packBytes8
  simp only [BitVec.getLsbD_or]
  rw [getLsbD_byte_zext b0 i hi, getLsbD_byte_shift b1 8 i hi, getLsbD_byte_shift b2 16 i hi,
      getLsbD_byte_shift b3 24 i hi, getLsbD_byte_shift b4 32 i hi,
      getLsbD_byte_shift b5 40 i hi, getLsbD_byte_shift b6 48 i hi,
      getLsbD_byte_shift b7 56 i hi]
  by_cases h0 : i < 8
  · simp [h0, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega,
      show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega,
      show ¬ (56 ≤ i) by omega]
  · by_cases h1 : i < 16
    · simp [h0, h1, show 8 ≤ i by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega,
        show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega,
        show ¬ (56 ≤ i) by omega]
    · by_cases h2 : i < 24
      · simp [h0, h1, h2, show 16 ≤ i by omega, show ¬ (24 ≤ i) by omega,
          show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega,
          show ¬ (56 ≤ i) by omega]
      · by_cases h3 : i < 32
        · simp [h0, h1, h2, h3, show 24 ≤ i by omega, show ¬ (32 ≤ i) by omega,
            show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
        · by_cases h4 : i < 40
          · simp [h0, h1, h2, h3, h4, show 32 ≤ i by omega, show ¬ (40 ≤ i) by omega,
              show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
          · by_cases h5 : i < 48
            · simp [h0, h1, h2, h3, h4, h5, show 40 ≤ i by omega, show ¬ (48 ≤ i) by omega,
                show ¬ (56 ≤ i) by omega]
            · by_cases h6 : i < 56
              · simp [h0, h1, h2, h3, h4, h5, h6, show 48 ≤ i by omega, show ¬ (56 ≤ i) by omega]
              · simp [h0, h1, h2, h3, h4, h5, h6, show 56 ≤ i by omega, hi]

/-- Bit-exact 8-byte little-endian round-trip for every `Word64`. -/
theorem packBytes8_byteOf64 (w : Word64) :
    packBytes8
      (byteOf64 w 0) (byteOf64 w 1) (byteOf64 w 2) (byteOf64 w 3)
      (byteOf64 w 4) (byteOf64 w 5) (byteOf64 w 6) (byteOf64 w 7) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_packBytes8 _ _ _ _ _ _ _ _ i hi]
  by_cases h0 : i < 8
  · simp only [h0, ↓reduceIte]; rw [getLsbD_byteOf64 w 0 i h0]; simp
  · by_cases h1 : i < 16
    · have hj : i - 8 < 8 := by omega
      simp [h0, h1, getLsbD_byteOf64 w 1 (i - 8) hj, show 8 + (i - 8) = i by omega]
    · by_cases h2 : i < 24
      · have hj : i - 16 < 8 := by omega
        simp [h0, h1, h2, getLsbD_byteOf64 w 2 (i - 16) hj, show 16 + (i - 16) = i by omega]
      · by_cases h3 : i < 32
        · have hj : i - 24 < 8 := by omega
          simp [h0, h1, h2, h3, getLsbD_byteOf64 w 3 (i - 24) hj, show 24 + (i - 24) = i by omega]
        · by_cases h4 : i < 40
          · have hj : i - 32 < 8 := by omega
            simp [h0, h1, h2, h3, h4, getLsbD_byteOf64 w 4 (i - 32) hj,
              show 32 + (i - 32) = i by omega]
          · by_cases h5 : i < 48
            · have hj : i - 40 < 8 := by omega
              simp [h0, h1, h2, h3, h4, h5, getLsbD_byteOf64 w 5 (i - 40) hj,
                show 40 + (i - 40) = i by omega]
            · by_cases h6 : i < 56
              · have hj : i - 48 < 8 := by omega
                simp [h0, h1, h2, h3, h4, h5, h6, getLsbD_byteOf64 w 6 (i - 48) hj,
                  show 48 + (i - 48) = i by omega]
              · have hj : i - 56 < 8 := by omega
                simp [h0, h1, h2, h3, h4, h5, h6, getLsbD_byteOf64 w 7 (i - 56) hj,
                  show 56 + (i - 56) = i by omega]

/-- Extracting byte `k` (`k < 8`) from `packBytes8` recovers the exact `k`-th byte. -/
theorem byteOf64_packBytes8_0 (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) :
    byteOf64 (packBytes8 b0 b1 b2 b3 b4 b5 b6 b7) 0 = b0 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [getLsbD_byteOf64 _ 0 j hj, getLsbD_packBytes8 _ _ _ _ _ _ _ _ (8 * 0 + j) (by omega)]
  simp [hj]

theorem byteOf64_packBytes8_1 (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) :
    byteOf64 (packBytes8 b0 b1 b2 b3 b4 b5 b6 b7) 1 = b1 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [getLsbD_byteOf64 _ 1 j hj, getLsbD_packBytes8 _ _ _ _ _ _ _ _ (8 * 1 + j) (by omega)]
  simp [show ¬ (8 + j < 8) by omega, show 8 + j < 16 by omega]

theorem byteOf64_packBytes8_7 (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) :
    byteOf64 (packBytes8 b0 b1 b2 b3 b4 b5 b6 b7) 7 = b7 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [getLsbD_byteOf64 _ 7 j hj, getLsbD_packBytes8 _ _ _ _ _ _ _ _ (8 * 7 + j) (by omega)]
  simp [show ¬ (56 + j < 8) by omega, show ¬ (56 + j < 16) by omega,
        show ¬ (56 + j < 24) by omega, show ¬ (56 + j < 32) by omega,
        show ¬ (56 + j < 40) by omega, show ¬ (56 + j < 48) by omega,
        show ¬ (56 + j < 56) by omega]

/-- Reading back a stored 64-bit word at the same address is bit-exact. -/
theorem load64_store64_same (m : Mem) (ea : Nat) (w : Word64) :
    load64 (store64 m ea w) ea = w := by
  unfold load64 store64
  have h0 : ea ≤ ea ∧ ea < ea + 8 := by omega
  have h1 : ea ≤ ea + 1 ∧ ea + 1 < ea + 8 := by omega
  have h2 : ea ≤ ea + 2 ∧ ea + 2 < ea + 8 := by omega
  have h3 : ea ≤ ea + 3 ∧ ea + 3 < ea + 8 := by omega
  have h4 : ea ≤ ea + 4 ∧ ea + 4 < ea + 8 := by omega
  have h5 : ea ≤ ea + 5 ∧ ea + 5 < ea + 8 := by omega
  have h6 : ea ≤ ea + 6 ∧ ea + 6 < ea + 8 := by omega
  have h7 : ea ≤ ea + 7 ∧ ea + 7 < ea + 8 := by omega
  simp [h0, h1, h2, h3, h4, h5, h6, h7, Nat.add_sub_cancel_left]
  exact packBytes8_byteOf64 w

/-- `store64` leaves all bytes outside `[ea, ea + 8)` completely untouched. -/
theorem store64_get_outside (m : Mem) (ea addr : Nat) (w : Word64)
    (h : addr < ea ∨ ea + 8 ≤ addr) :
    store64 m ea w addr = m addr := by
  unfold store64
  have hnot : ¬ (ea ≤ addr ∧ addr < ea + 8) := by omega
  simp [hnot]

/-- A 64-bit load at `ea2` is unaffected by a disjoint 64-bit store at `ea1`. -/
theorem load64_store64_disjoint (m : Mem) (ea1 ea2 : Nat) (w : Word64)
    (h : ea1 + 8 ≤ ea2 ∨ ea2 + 8 ≤ ea1) :
    load64 (store64 m ea1 w) ea2 = load64 m ea2 := by
  unfold load64
  have g0 : store64 m ea1 w ea2 = m ea2 := store64_get_outside m ea1 ea2 w (by omega)
  have g1 : store64 m ea1 w (ea2 + 1) = m (ea2 + 1) := store64_get_outside m ea1 (ea2 + 1) w (by omega)
  have g2 : store64 m ea1 w (ea2 + 2) = m (ea2 + 2) := store64_get_outside m ea1 (ea2 + 2) w (by omega)
  have g3 : store64 m ea1 w (ea2 + 3) = m (ea2 + 3) := store64_get_outside m ea1 (ea2 + 3) w (by omega)
  have g4 : store64 m ea1 w (ea2 + 4) = m (ea2 + 4) := store64_get_outside m ea1 (ea2 + 4) w (by omega)
  have g5 : store64 m ea1 w (ea2 + 5) = m (ea2 + 5) := store64_get_outside m ea1 (ea2 + 5) w (by omega)
  have g6 : store64 m ea1 w (ea2 + 6) = m (ea2 + 6) := store64_get_outside m ea1 (ea2 + 6) w (by omega)
  have g7 : store64 m ea1 w (ea2 + 7) = m (ea2 + 7) := store64_get_outside m ea1 (ea2 + 7) w (by omega)
  rw [g0, g1, g2, g3, g4, g5, g6, g7]

/-- Disjoint 64-bit stores commute byte-for-byte. -/
theorem store64_comm_disjoint (m : Mem) (ea1 ea2 : Nat) (w1 w2 : Word64)
    (h : ea1 + 8 ≤ ea2 ∨ ea2 + 8 ≤ ea1) :
    store64 (store64 m ea1 w1) ea2 w2 = store64 (store64 m ea2 w2) ea1 w1 := by
  funext x
  unfold store64
  by_cases h1 : ea1 ≤ x ∧ x < ea1 + 8
  · have h2 : ¬ (ea2 ≤ x ∧ x < ea2 + 8) := by omega
    simp [h1, h2]
  · by_cases h2 : ea2 ≤ x ∧ x < ea2 + 8
    · simp [h1, h2]
    · simp [h1, h2]

/-- Overwriting the same 64-bit address keeps only the second word. -/
theorem store64_overwrite_same (m : Mem) (ea : Nat) (w1 w2 : Word64) :
    store64 (store64 m ea w1) ea w2 = store64 m ea w2 := by
  funext x
  unfold store64
  by_cases h : ea ≤ x ∧ x < ea + 8
  · simp [h]
  · simp [h]

/-! ## Section 2: 128-Bit `v128` 2-Lane Representation & 16-Byte Memory Ops -/

/-- A 2-lane 64-bit Wasm32 SIMD128 value (`f64x2` or `i64x2`): lane 0 (`lo`) and lane 1 (`hi`). -/
structure V128Pair where
  lo : Word64
  hi : Word64
  deriving DecidableEq, Repr

/-- Pack two 64-bit lanes into a single 128-bit `v128` bitvector. -/
def packV128 (v : V128Pair) : V128Bits :=
  v.lo.zeroExtend 128 ||| (v.hi.zeroExtend 128 <<< 64)

/-- Unpack a 128-bit `v128` bitvector into lane 0 (`lo`) and lane 1 (`hi`). -/
def unpackV128 (x : V128Bits) : V128Pair :=
  ⟨x.truncate 64, (x >>> 64).truncate 64⟩

/-- Bit-level characterization of `packV128` at any bit `i < 128`. -/
private theorem getLsbD_packV128 (lo hi : Word64) (i : Nat) (h128 : i < 128) :
    (packV128 ⟨lo, hi⟩).getLsbD i =
      if i < 64 then lo.getLsbD i else hi.getLsbD (i - 64) := by
  unfold packV128
  by_cases h64 : i < 64
  · simp [h128, h64]
  · have hsub : i - 64 < 64 := by omega
    have hlo_f : lo.getLsbD i = false := BitVec.getLsbD_of_ge lo i (by omega)
    simp [h128, h64, hsub, hlo_f]

/-- `unpackV128 ∘ packV128 = id` (exact bit-for-bit lane recovery). -/
theorem unpackV128_packV128 (v : V128Pair) : unpackV128 (packV128 v) = v := by
  cases v with
  | mk lo hi =>
    unfold unpackV128
    simp only [V128Pair.mk.injEq]
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i h64
      have h128 : i < 128 := by omega
      simp only [BitVec.truncate, BitVec.getLsbD_setWidth, h64, decide_true, Bool.true_and]
      rw [getLsbD_packV128 lo hi i h128]
      simp [h64]
    · apply BitVec.eq_of_getLsbD_eq; intro i h64
      have h128 : 64 + i < 128 := by omega
      have hge : ¬ (64 + i < 64) := by omega
      simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
        h64, decide_true, Bool.true_and]
      rw [getLsbD_packV128 lo hi (64 + i) h128]
      simp [hge]

/-- `packV128 ∘ unpackV128 = id` (exact bit-for-bit `v128` reconstruction). -/
theorem packV128_unpackV128 (x : V128Bits) : packV128 (unpackV128 x) = x := by
  unfold unpackV128
  apply BitVec.eq_of_getLsbD_eq
  intro i h128
  rw [getLsbD_packV128 _ _ i h128]
  by_cases h64 : i < 64
  · simp [h64]
  · have hsub : i - 64 < 64 := by omega
    simp [h64, hsub, show 64 + (i - 64) = i by omega]

/-- Direct 16-byte little-endian `v128.load` into `V128Bits`. -/
def loadV128Bits (m : Mem) (ea : Nat) : V128Bits :=
  (m ea).zeroExtend 128 |||
  ((m (ea + 1)).zeroExtend 128 <<< 8) |||
  ((m (ea + 2)).zeroExtend 128 <<< 16) |||
  ((m (ea + 3)).zeroExtend 128 <<< 24) |||
  ((m (ea + 4)).zeroExtend 128 <<< 32) |||
  ((m (ea + 5)).zeroExtend 128 <<< 40) |||
  ((m (ea + 6)).zeroExtend 128 <<< 48) |||
  ((m (ea + 7)).zeroExtend 128 <<< 56) |||
  ((m (ea + 8)).zeroExtend 128 <<< 64) |||
  ((m (ea + 9)).zeroExtend 128 <<< 72) |||
  ((m (ea + 10)).zeroExtend 128 <<< 80) |||
  ((m (ea + 11)).zeroExtend 128 <<< 88) |||
  ((m (ea + 12)).zeroExtend 128 <<< 96) |||
  ((m (ea + 13)).zeroExtend 128 <<< 104) |||
  ((m (ea + 14)).zeroExtend 128 <<< 112) |||
  ((m (ea + 15)).zeroExtend 128 <<< 120)

/-- 2-lane `v128.load` returning lane 0 (`ea .. ea+7`) and lane 1 (`ea+8 .. ea+15`). -/
def loadV128 (m : Mem) (ea : Nat) : V128Pair :=
  ⟨load64 m ea, load64 m (ea + 8)⟩

/-- Helper: 16-byte little-endian bit-packing equals packing two 8-byte words. -/
private theorem packBytes16_eq_packV128
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Byte) :
    (b0.zeroExtend 128 |||
     (b1.zeroExtend 128 <<< 8) |||
     (b2.zeroExtend 128 <<< 16) |||
     (b3.zeroExtend 128 <<< 24) |||
     (b4.zeroExtend 128 <<< 32) |||
     (b5.zeroExtend 128 <<< 40) |||
     (b6.zeroExtend 128 <<< 48) |||
     (b7.zeroExtend 128 <<< 56) |||
     (b8.zeroExtend 128 <<< 64) |||
     (b9.zeroExtend 128 <<< 72) |||
     (b10.zeroExtend 128 <<< 80) |||
     (b11.zeroExtend 128 <<< 88) |||
     (b12.zeroExtend 128 <<< 96) |||
     (b13.zeroExtend 128 <<< 104) |||
     (b14.zeroExtend 128 <<< 112) |||
     (b15.zeroExtend 128 <<< 120)) =
    packV128 ⟨packBytes8 b0 b1 b2 b3 b4 b5 b6 b7, packBytes8 b8 b9 b10 b11 b12 b13 b14 b15⟩ := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_packV128 _ _ i hi]
  simp only [BitVec.getLsbD_or]
  rw [getLsbD_byte_zext b0 i hi, getLsbD_byte_shift b1 8 i hi, getLsbD_byte_shift b2 16 i hi,
      getLsbD_byte_shift b3 24 i hi, getLsbD_byte_shift b4 32 i hi,
      getLsbD_byte_shift b5 40 i hi, getLsbD_byte_shift b6 48 i hi,
      getLsbD_byte_shift b7 56 i hi, getLsbD_byte_shift b8 64 i hi,
      getLsbD_byte_shift b9 72 i hi, getLsbD_byte_shift b10 80 i hi,
      getLsbD_byte_shift b11 88 i hi, getLsbD_byte_shift b12 96 i hi,
      getLsbD_byte_shift b13 104 i hi, getLsbD_byte_shift b14 112 i hi,
      getLsbD_byte_shift b15 120 i hi]
  by_cases h64 : i < 64
  · simp only [h64, ↓reduceIte]; rw [getLsbD_packBytes8 _ _ _ _ _ _ _ _ i h64]
    have hhi_false :
        ¬ (64 ≤ i) ∧ ¬ (72 ≤ i) ∧ ¬ (80 ≤ i) ∧ ¬ (88 ≤ i) ∧
        ¬ (96 ≤ i) ∧ ¬ (104 ≤ i) ∧ ¬ (112 ≤ i) ∧ ¬ (120 ≤ i) := by omega
    simp only [hhi_false.1, hhi_false.2.1, hhi_false.2.2.1, hhi_false.2.2.2.1,
      hhi_false.2.2.2.2.1, hhi_false.2.2.2.2.2.1, hhi_false.2.2.2.2.2.2.1,
      hhi_false.2.2.2.2.2.2.2, false_and, ↓reduceIte, Bool.or_false]
    by_cases h0 : i < 8
    · simp [h0, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega,
        show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega,
        show ¬ (56 ≤ i) by omega]
    · by_cases h1 : i < 16
      · simp [h0, h1, show 8 ≤ i by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega,
          show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega,
          show ¬ (56 ≤ i) by omega]
      · by_cases h2 : i < 24
        · simp [h0, h1, h2, show 16 ≤ i by omega, show ¬ (24 ≤ i) by omega,
            show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega,
            show ¬ (56 ≤ i) by omega]
        · by_cases h3 : i < 32
          · simp [h0, h1, h2, h3, show 24 ≤ i by omega, show ¬ (32 ≤ i) by omega,
              show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
          · by_cases h4 : i < 40
            · simp [h0, h1, h2, h3, h4, show 32 ≤ i by omega, show ¬ (40 ≤ i) by omega,
                show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
            · by_cases h5 : i < 48
              · simp [h0, h1, h2, h3, h4, h5, show 40 ≤ i by omega, show ¬ (48 ≤ i) by omega,
                  show ¬ (56 ≤ i) by omega]
              · by_cases h6 : i < 56
                · simp [h0, h1, h2, h3, h4, h5, h6, show 48 ≤ i by omega, show ¬ (56 ≤ i) by omega]
                · simp [h0, h1, h2, h3, h4, h5, h6, show 56 ≤ i by omega]
  · simp only [h64, ↓reduceIte]; rw [getLsbD_packBytes8 _ _ _ _ _ _ _ _ (i - 64) (by omega)]
    have hlo_false :
        ¬ (i < 8) ∧ ¬ (i < 16) ∧ ¬ (i < 24) ∧ ¬ (i < 32) ∧
        ¬ (i < 40) ∧ ¬ (i < 48) ∧ ¬ (i < 56) := by omega
    simp only [hlo_false.1, hlo_false.2.1, hlo_false.2.2.1, hlo_false.2.2.2.1,
      hlo_false.2.2.2.2.1, hlo_false.2.2.2.2.2.1, hlo_false.2.2.2.2.2.2,
      and_false, ↓reduceIte, Bool.false_or]
    by_cases h8 : i < 72
    · simp [show 64 ≤ i by omega, h8, show i - 64 < 8 by omega,
        show ¬ (72 ≤ i) by omega, show ¬ (80 ≤ i) by omega, show ¬ (88 ≤ i) by omega,
        show ¬ (96 ≤ i) by omega, show ¬ (104 ≤ i) by omega, show ¬ (112 ≤ i) by omega,
        show ¬ (120 ≤ i) by omega]
    · by_cases h9 : i < 80
      · simp [h8, h9, show 72 ≤ i by omega, show ¬ (i - 64 < 8) by omega,
          show i - 64 < 16 by omega, show i - 64 - 8 = i - 72 by omega,
          show ¬ (80 ≤ i) by omega, show ¬ (88 ≤ i) by omega, show ¬ (96 ≤ i) by omega,
          show ¬ (104 ≤ i) by omega, show ¬ (112 ≤ i) by omega, show ¬ (120 ≤ i) by omega]
      · by_cases h10 : i < 88
        · simp [h8, h9, h10, show 80 ≤ i by omega, show ¬ (i - 64 < 8) by omega,
            show ¬ (i - 64 < 16) by omega, show i - 64 < 24 by omega,
            show i - 64 - 16 = i - 80 by omega, show ¬ (88 ≤ i) by omega,
            show ¬ (96 ≤ i) by omega, show ¬ (104 ≤ i) by omega,
            show ¬ (112 ≤ i) by omega, show ¬ (120 ≤ i) by omega]
        · by_cases h11 : i < 96
          · simp [h8, h9, h10, h11, show 88 ≤ i by omega, show ¬ (i - 64 < 8) by omega,
              show ¬ (i - 64 < 16) by omega, show ¬ (i - 64 < 24) by omega,
              show i - 64 < 32 by omega, show i - 64 - 24 = i - 88 by omega,
              show ¬ (96 ≤ i) by omega, show ¬ (104 ≤ i) by omega,
              show ¬ (112 ≤ i) by omega, show ¬ (120 ≤ i) by omega]
          · by_cases h12 : i < 104
            · simp [h8, h9, h10, h11, h12, show 96 ≤ i by omega, show ¬ (i - 64 < 8) by omega,
                show ¬ (i - 64 < 16) by omega, show ¬ (i - 64 < 24) by omega,
                show ¬ (i - 64 < 32) by omega, show i - 64 < 40 by omega,
                show i - 64 - 32 = i - 96 by omega, show ¬ (104 ≤ i) by omega,
                show ¬ (112 ≤ i) by omega, show ¬ (120 ≤ i) by omega]
            · by_cases h13 : i < 112
              · simp [h8, h9, h10, h11, h12, h13, show 104 ≤ i by omega,
                  show ¬ (i - 64 < 8) by omega, show ¬ (i - 64 < 16) by omega,
                  show ¬ (i - 64 < 24) by omega, show ¬ (i - 64 < 32) by omega,
                  show ¬ (i - 64 < 40) by omega, show i - 64 < 48 by omega,
                  show i - 64 - 40 = i - 104 by omega,
                  show ¬ (112 ≤ i) by omega, show ¬ (120 ≤ i) by omega]
              · by_cases h14 : i < 120
                · simp [h8, h9, h10, h11, h12, h13, h14, show 112 ≤ i by omega,
                    show ¬ (i - 64 < 8) by omega, show ¬ (i - 64 < 16) by omega,
                    show ¬ (i - 64 < 24) by omega, show ¬ (i - 64 < 32) by omega,
                    show ¬ (i - 64 < 40) by omega, show ¬ (i - 64 < 48) by omega,
                    show i - 64 < 56 by omega, show i - 64 - 48 = i - 112 by omega,
                    show ¬ (120 ≤ i) by omega]
                · simp [h8, h9, h10, h11, h12, h13, h14, show 120 ≤ i by omega, hi,
                    show ¬ (i - 64 < 8) by omega, show ¬ (i - 64 < 16) by omega,
                    show ¬ (i - 64 < 24) by omega, show ¬ (i - 64 < 32) by omega,
                    show ¬ (i - 64 < 40) by omega, show ¬ (i - 64 < 48) by omega,
                    show ¬ (i - 64 < 56) by omega, show i - 64 - 56 = i - 120 by omega]

/-- Bit-exact equivalence between 16-byte `v128.load` and paired 8-byte `load64` lanes. -/
theorem loadV128Bits_eq_packV128 (m : Mem) (ea : Nat) :
    loadV128Bits m ea = packV128 (loadV128 m ea) := by
  unfold loadV128Bits loadV128 load64
  have h9  : ea + 8 + 1 = ea + 9  := by omega
  have h10 : ea + 8 + 2 = ea + 10 := by omega
  have h11 : ea + 8 + 3 = ea + 11 := by omega
  have h12 : ea + 8 + 4 = ea + 12 := by omega
  have h13 : ea + 8 + 5 = ea + 13 := by omega
  have h14 : ea + 8 + 6 = ea + 14 := by omega
  have h15 : ea + 8 + 7 = ea + 15 := by omega
  rw [h9, h10, h11, h12, h13, h14, h15]
  exact packBytes16_eq_packV128
    (m ea) (m (ea + 1)) (m (ea + 2)) (m (ea + 3))
    (m (ea + 4)) (m (ea + 5)) (m (ea + 6)) (m (ea + 7))
    (m (ea + 8)) (m (ea + 9)) (m (ea + 10)) (m (ea + 11))
    (m (ea + 12)) (m (ea + 13)) (m (ea + 14)) (m (ea + 15))

/-- Extract byte `i` (`0 ≤ i < 16`) of a 128-bit `v128` word in little-endian order. -/
def byteOf128 (x : V128Bits) (i : Nat) : Byte :=
  (x >>> (8 * i)).truncate 8

/-- Direct 16-byte little-endian `v128.store` from `V128Bits`. -/
def storeV128Bits (m : Mem) (ea : Nat) (x : V128Bits) : Mem :=
  fun addr =>
    if ea ≤ addr ∧ addr < ea + 16 then
      byteOf128 x (addr - ea)
    else
      m addr

/-- 2-lane `v128.store` writing lane 0 at `ea` and lane 1 at `ea + 8`. -/
def storeV128 (m : Mem) (ea : Nat) (v : V128Pair) : Mem :=
  store64 (store64 m ea v.lo) (ea + 8) v.hi

/-- Byte-level lemma: low 8 bytes of `packV128` match `byteOf64 v.lo`. -/
private theorem byteOf128_packV128_lo (lo hi : Word64) (i : Nat) (hi8 : i < 8) :
    byteOf128 (packV128 ⟨lo, hi⟩) i = byteOf64 lo i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold byteOf128 byteOf64
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    hj, decide_true, Bool.true_and]
  rw [getLsbD_packV128 lo hi (8 * i + j) (by omega)]
  simp [show 8 * i + j < 64 by omega]

/-- Byte-level lemma: high 8 bytes of `packV128` match `byteOf64 v.hi`. -/
private theorem byteOf128_packV128_hi (lo hi : Word64) (i : Nat) (hlo : 8 ≤ i) (hhi : i < 16) :
    byteOf128 (packV128 ⟨lo, hi⟩) i = byteOf64 hi (i - 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold byteOf128 byteOf64
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    hj, decide_true, Bool.true_and]
  rw [getLsbD_packV128 lo hi (8 * i + j) (by omega)]
  have hge64 : ¬ (8 * i + j < 64) := by omega
  have heq : 8 * i + j - 64 = 8 * (i - 8) + j := by omega
  simp [hge64, heq]

/-- Bit-exact equivalence between 16-byte `v128.store` and paired 8-byte `store64` writes. -/
theorem storeV128Bits_packV128_eq_storeV128 (m : Mem) (ea : Nat) (v : V128Pair) :
    storeV128Bits m ea (packV128 v) = storeV128 m ea v := by
  cases v with
  | mk lo hi =>
    funext addr
    unfold storeV128Bits storeV128 store64
    by_cases hhi : ea + 8 ≤ addr ∧ addr < ea + 8 + 8
    · have h16 : ea ≤ addr ∧ addr < ea + 16 := by omega
      have hge8 : 8 ≤ addr - ea := by omega
      have hlt16 : addr - ea < 16 := by omega
      have hsub : addr - ea - 8 = addr - (ea + 8) := by omega
      simp [h16, hhi]
      rw [byteOf128_packV128_hi lo hi (addr - ea) hge8 hlt16, hsub]
    · by_cases hlo : ea ≤ addr ∧ addr < ea + 8
      · have h16 : ea ≤ addr ∧ addr < ea + 16 := by omega
        have hlt8 : addr - ea < 8 := by omega
        have hnotge : ¬ (ea + 8 ≤ addr) := by omega
        simp [h16, hlo, hnotge]
        exact byteOf128_packV128_lo lo hi (addr - ea) hlt8
      · have hnot16 : ¬ (ea ≤ addr ∧ addr < ea + 16) := by omega
        simp [hnot16, hhi, hlo]

/-- Reading back a stored `v128` at the same address recovers both lanes bit-for-bit. -/
theorem loadV128_storeV128_same (m : Mem) (ea : Nat) (v : V128Pair) :
    loadV128 (storeV128 m ea v) ea = v := by
  cases v with
  | mk lo hi =>
    unfold loadV128 storeV128
    simp only [V128Pair.mk.injEq]
    constructor
    · rw [load64_store64_disjoint (store64 m ea lo) (ea + 8) ea hi (by omega)]
      exact load64_store64_same m ea lo
    · exact load64_store64_same (store64 m ea lo) (ea + 8) hi

/-- `storeV128` leaves all bytes outside `[ea, ea + 16)` completely untouched. -/
theorem storeV128_get_outside (m : Mem) (ea addr : Nat) (v : V128Pair)
    (h : addr < ea ∨ ea + 16 ≤ addr) :
    storeV128 m ea v addr = m addr := by
  unfold storeV128
  rw [store64_get_outside (store64 m ea v.lo) (ea + 8) addr v.hi (by omega)]
  exact store64_get_outside m ea addr v.lo (by omega)

/-- Lane-0 and lane-1 writes inside `storeV128` commute. -/
theorem storeV128_comm_lanes (m : Mem) (ea : Nat) (v : V128Pair) :
    storeV128 m ea v = store64 (store64 m (ea + 8) v.hi) ea v.lo := by
  unfold storeV128
  exact store64_comm_disjoint m ea (ea + 8) v.lo v.hi (by omega)

/-- `f64x2.splat` / `i64x2.splat`: duplicate a 64-bit scalar into both lanes. -/
def splat64x2 (w : Word64) : V128Pair := ⟨w, w⟩

/-- `f64x2.extract_lane` / `i64x2.extract_lane` for lane index `0` or `1`. -/
def extractLane64x2 (v : V128Pair) (lane : Fin 2) : Word64 :=
  match lane with
  | ⟨0, _⟩ => v.lo
  | ⟨1, _⟩ => v.hi

/-- `f64x2.replace_lane` / `i64x2.replace_lane` for lane index `0` or `1`. -/
def replaceLane64x2 (v : V128Pair) (lane : Fin 2) (w : Word64) : V128Pair :=
  match lane with
  | ⟨0, _⟩ => ⟨w, v.hi⟩
  | ⟨1, _⟩ => ⟨v.lo, w⟩

theorem extractLane64x2_splat (w : Word64) (lane : Fin 2) :
    extractLane64x2 (splat64x2 w) lane = w := by
  rcases lane with ⟨i, hi⟩
  have hcases : i = 0 ∨ i = 1 := by omega
  rcases hcases with rfl | rfl <;> rfl

theorem extractLane64x2_replace_same (v : V128Pair) (lane : Fin 2) (w : Word64) :
    extractLane64x2 (replaceLane64x2 v lane w) lane = w := by
  rcases lane with ⟨i, hi⟩
  have hcases : i = 0 ∨ i = 1 := by omega
  rcases hcases with rfl | rfl <;> rfl

theorem extractLane64x2_replace_other (v : V128Pair) (l1 l2 : Fin 2) (w : Word64)
    (hne : l1 ≠ l2) :
    extractLane64x2 (replaceLane64x2 v l1 w) l2 = extractLane64x2 v l2 := by
  rcases l1 with ⟨i, hi⟩
  rcases l2 with ⟨j, hj⟩
  have hi2 : i = 0 ∨ i = 1 := by omega
  have hj2 : j = 0 ∨ j = 1 := by omega
  rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · rfl
  · exact absurd rfl hne

/-! ## Section 3: Strict IEEE-754 `f64x2` / `i64x2` Operations & Opcode Encoding -/

/--
  Parametric strict IEEE-754 binary64 arithmetic oracle over raw `BitVec 64` bit patterns.
  Preserves signed zeros (`±0.0`), subnormals, quiet/signaling NaN payloads, and strict
  non-contracting per-operation rounding (no silent FMA fusion).
-/
structure F64Oracle where
  fadd  : Word64 → Word64 → Word64
  fsub  : Word64 → Word64 → Word64
  fmul  : Word64 → Word64 → Word64
  fdiv  : Word64 → Word64 → Word64
  fsqrt : Word64 → Word64

/-- Supported 2-lane SIMD128 binary elementwise loop operations (`SIMD128_VEC_OP`). -/
inductive VecBinOp where
  | f64Add
  | f64Sub
  | f64Mul
  | f64Div
  | i64Add
  deriving DecidableEq, Repr

/-- Scalar 64-bit semantics for each supported binary operation. -/
def evalScalarBinOp (o : F64Oracle) (op : VecBinOp) (a b : Word64) : Word64 :=
  match op with
  | .f64Add => o.fadd a b
  | .f64Sub => o.fsub a b
  | .f64Mul => o.fmul a b
  | .f64Div => o.fdiv a b
  | .i64Add => a + b

/-- 2-lane SIMD128 semantics over `V128Pair`. -/
def evalVecBinOp (o : F64Oracle) (op : VecBinOp) (va vb : V128Pair) : V128Pair :=
  ⟨evalScalarBinOp o op va.lo vb.lo, evalScalarBinOp o op va.hi vb.hi⟩

/-- 2-lane SIMD128 semantics directly over `BitVec 128`. -/
def evalVecBinOpBits (o : F64Oracle) (op : VecBinOp) (xa xb : V128Bits) : V128Bits :=
  packV128 (evalVecBinOp o op (unpackV128 xa) (unpackV128 xb))

/-- Unary `f64x2.sqrt` over `V128Pair`. -/
def evalVecSqrt (o : F64Oracle) (va : V128Pair) : V128Pair :=
  ⟨o.fsqrt va.lo, o.fsqrt va.hi⟩

/-- Bit-exact lane equivalence for every binary 2-lane SIMD128 operation. -/
theorem evalVecBinOp_extractLane (o : F64Oracle) (op : VecBinOp)
    (va vb : V128Pair) (lane : Fin 2) :
    extractLane64x2 (evalVecBinOp o op va vb) lane =
      evalScalarBinOp o op (extractLane64x2 va lane) (extractLane64x2 vb lane) := by
  rcases lane with ⟨i, hi⟩
  have hcases : i = 0 ∨ i = 1 := by omega
  rcases hcases with rfl | rfl <;> rfl

/-- Bit-exact `BitVec 128` equivalence for `evalVecBinOpBits`. -/
theorem evalVecBinOpBits_pack (o : F64Oracle) (op : VecBinOp) (va vb : V128Pair) :
    evalVecBinOpBits o op (packV128 va) (packV128 vb) =
      packV128 (evalVecBinOp o op va vb) := by
  unfold evalVecBinOpBits
  rw [unpackV128_packV128, unpackV128_packV128]

/-- Non-contracting AXPY (`f64x2.add (f64x2.mul a x) y`) preserves separate mul+add rounding. -/
theorem evalVecAxpy_noncontracting (o : F64Oracle) (va vx vy : V128Pair) (lane : Fin 2) :
    extractLane64x2 (evalVecBinOp o .f64Add (evalVecBinOp o .f64Mul va vx) vy) lane =
      o.fadd (o.fmul (extractLane64x2 va lane) (extractLane64x2 vx lane))
             (extractLane64x2 vy lane) := by
  rcases lane with ⟨i, hi⟩
  have hcases : i = 0 ∨ i = 1 := by omega
  rcases hcases with rfl | rfl <;> rfl

/-- Bit-exact lane equivalence for unary `f64x2.sqrt`. -/
theorem evalVecSqrt_extractLane (o : F64Oracle) (va : V128Pair) (lane : Fin 2) :
    extractLane64x2 (evalVecSqrt o va) lane = o.fsqrt (extractLane64x2 va lane) := by
  rcases lane with ⟨i, hi⟩
  have hcases : i = 0 ∨ i = 1 := by omega
  rcases hcases with rfl | rfl <;> rfl

/-- `i64x2.add` has zero carry propagation from bit 63 of lane 0 into bit 0 of lane 1. -/
theorem i64x2_add_no_cross_lane_carry (o : F64Oracle) (a0 a1 b0 b1 : Word64) :
    unpackV128 (evalVecBinOpBits o .i64Add (packV128 ⟨a0, a1⟩) (packV128 ⟨b0, b1⟩)) =
      ⟨a0 + b0, a1 + b1⟩ := by
  rw [evalVecBinOpBits_pack, unpackV128_packV128]
  rfl

/-- Canonical WebAssembly 2.0 `0xFD` sub-opcodes
    (`zed/backend/wasm_full/wasm_opt_simd128_vec_helpers.zed`). -/
def simdSubOpcode : VecBinOp → Nat
  | .i64Add => 0xce
  | .f64Add => 0xf0
  | .f64Sub => 0xf1
  | .f64Mul => 0xf2
  | .f64Div => 0xf3

def WASM_SIMD_PREFIX : Nat := 0xfd
def WASM_V128_LOAD_SUB : Nat := 0x00
def WASM_V128_STORE_SUB : Nat := 0x0b
def WASM_F64X2_SPLAT_SUB : Nat := 0x14
def WASM_F64X2_EXTRACT_SUB : Nat := 0x21
def WASM_F64X2_REPLACE_SUB : Nat := 0x22

/-- All supported 2-lane SIMD128 binary sub-opcodes are pairwise distinct. -/
theorem simdSubOpcode_injective (op1 op2 : VecBinOp)
    (h : simdSubOpcode op1 = simdSubOpcode op2) : op1 = op2 := by
  cases op1 <;> cases op2 <;> simp [simdSubOpcode] at h <;> rfl

/-- Wasm32 `v128` alignment log2 hint is valid (`2^al ≤ 16`, i.e., `al ≤ 4`). -/
def validV128Align (al : Nat) : Prop := al ≤ 4

/-- Any valid scalar 64-bit alignment hint (`al ≤ 3`, i.e., `2^al ≤ 8`) is valid for `v128`. -/
theorem scalar_align_valid_for_v128 (al : Nat) (h : al ≤ 3) : validV128Align al := by
  unfold validV128Align; omega

/-! ## Section 4: Bounded Linear Memory & Out-of-Bounds Trap Equivalence -/

/-- Bounded Wasm32 linear memory with explicit byte capacity `byteLen`. -/
structure BoundedMem where
  mem     : Mem
  byteLen : Nat

/-- Checked 8-byte scalar load (`none` models a Wasm32 out-of-bounds memory trap). -/
def checkedLoad64 (bm : BoundedMem) (ea : Nat) : Option Word64 :=
  if ea + 8 ≤ bm.byteLen then some (load64 bm.mem ea) else none

/-- Checked 8-byte scalar store (`none` models a Wasm32 out-of-bounds memory trap). -/
def checkedStore64 (bm : BoundedMem) (ea : Nat) (w : Word64) : Option BoundedMem :=
  if ea + 8 ≤ bm.byteLen then some ⟨store64 bm.mem ea w, bm.byteLen⟩ else none

/-- Checked 16-byte `v128.load` (`none` models a Wasm32 out-of-bounds memory trap). -/
def checkedLoadV128 (bm : BoundedMem) (ea : Nat) : Option V128Pair :=
  if ea + 16 ≤ bm.byteLen then some (loadV128 bm.mem ea) else none

/-- Checked 16-byte `v128.store` (`none` models a Wasm32 out-of-bounds memory trap). -/
def checkedStoreV128 (bm : BoundedMem) (ea : Nat) (v : V128Pair) : Option BoundedMem :=
  if ea + 16 ≤ bm.byteLen then some ⟨storeV128 bm.mem ea v, bm.byteLen⟩ else none

/-- Exact bounds equivalence: 16-byte access is in-bounds iff both 8-byte lanes are in-bounds. -/
theorem bounds16_iff_pair8 (ea len : Nat) :
    ea + 16 ≤ len ↔ ea + 8 ≤ len ∧ (ea + 8) + 8 ≤ len := by
  omega

/-- `v128.load` succeeds with `v` iff both scalar lane loads succeed with `v.lo` and `v.hi`. -/
theorem checkedLoadV128_eq_pair (bm : BoundedMem) (ea : Nat) (v : V128Pair) :
    checkedLoadV128 bm ea = some v ↔
      checkedLoad64 bm ea = some v.lo ∧ checkedLoad64 bm (ea + 8) = some v.hi := by
  cases v with
  | mk lo hi =>
    unfold checkedLoadV128 checkedLoad64 loadV128
    by_cases h16 : ea + 16 ≤ bm.byteLen
    · have h0 : ea + 8 ≤ bm.byteLen := by omega
      simp [h16, h0]
    · simp [h16]

/-- `v128.load` traps iff at least one of the two scalar lane loads traps. -/
theorem checkedLoadV128_trap_iff (bm : BoundedMem) (ea : Nat) :
    checkedLoadV128 bm ea = none ↔
      checkedLoad64 bm ea = none ∨ checkedLoad64 bm (ea + 8) = none := by
  unfold checkedLoadV128 checkedLoad64
  by_cases h16 : ea + 16 ≤ bm.byteLen
  · have h0 : ea + 8 ≤ bm.byteLen := by omega
    simp [h16, h0]
  · simp [h16]

/-- `v128.store` succeeds with `bm'` iff consecutive lane-0 and lane-1 stores succeed with `bm'`. -/
theorem checkedStoreV128_eq_pair (bm bm' : BoundedMem) (ea : Nat) (v : V128Pair) :
    checkedStoreV128 bm ea v = some bm' ↔
      ∃ bm1, checkedStore64 bm ea v.lo = some bm1 ∧ checkedStore64 bm1 (ea + 8) v.hi = some bm' := by
  unfold checkedStoreV128 checkedStore64 storeV128
  by_cases h16 : ea + 16 ≤ bm.byteLen
  · have h0 : ea + 8 ≤ bm.byteLen := by omega
    simp [h16, h0]
  · have h1 : ¬ ((ea + 8) + 8 ≤ bm.byteLen) := by omega
    constructor
    · intro hc; simp [h16] at hc
    · rintro ⟨bm1, hst0, hst1⟩
      by_cases h0 : ea + 8 ≤ bm.byteLen
      · simp [h0] at hst0
        subst hst0
        simp [h1] at hst1
      · simp [h0] at hst0

/-! ## Section 5: Non-Aliasing (`PairSafe`), Single-Step Soundness & Runtime Alias Guard -/

/--
  Pair-safety predicate between destination base `d` and source base `s`:
  either exact in-place aliasing (`d = s`, where lane 0 reads `d` before writing `d` and
  lane 1 reads `d + 8` before writing `d + 8`) or at least 16 bytes of separation
  (`d + 16 ≤ s ∨ s + 16 ≤ d`), ruling out all intra-pair RAW/WAR overlaps.
-/
def PairSafe (d s : Nat) : Prop :=
  d = s ∨ d + 16 ≤ s ∨ s + 16 ≤ d

/-- Under `PairSafe d s`, scalar write `k` at `[d + 8k, d + 8k + 8)` is disjoint from
    scalar read `k + 1` at `[s + 8(k+1), s + 8(k+1) + 8)`. -/
theorem pairSafe_shift_disjoint (d s k : Nat) (h : PairSafe d s) :
    (d + 8 * k) + 8 ≤ s + 8 * (k + 1) ∨ (s + 8 * (k + 1)) + 8 ≤ d + 8 * k := by
  rcases h with rfl | hle | hge
  · left; omega
  · left; omega
  · right; omega

/-- One scalar loop iteration at element index `k` (byte offset `8 * k`). -/
def scalarStep (o : F64Oracle) (op : VecBinOp) (m : Mem) (d a b k : Nat) : Mem :=
  store64 m (d + 8 * k)
    (evalScalarBinOp o op (load64 m (a + 8 * k)) (load64 m (b + 8 * k)))

/-- One 2-lane SIMD128 `v128.load` / `v128.op` / `v128.store` iteration at index `k`. -/
def vecStep (o : F64Oracle) (op : VecBinOp) (m : Mem) (d a b k : Nat) : Mem :=
  storeV128 m (d + 8 * k)
    (evalVecBinOp o op (loadV128 m (a + 8 * k)) (loadV128 m (b + 8 * k)))

/--
  **Core 2-Lane Step Equivalence Theorem**:
  Under `PairSafe d a` and `PairSafe d b`, one 2-lane SIMD128 `v128.load`/`op`/`v128.store`
  step at element index `k` produces byte-for-byte identical linear memory to two
  consecutive scalar iterations `k` and `k + 1`.
-/
theorem vecStep_eq_two_scalarSteps (o : F64Oracle) (op : VecBinOp)
    (m : Mem) (d a b k : Nat)
    (ha : PairSafe d a) (hb : PairSafe d b) :
    vecStep o op m d a b k =
      scalarStep o op (scalarStep o op m d a b k) d a b (k + 1) := by
  unfold vecStep scalarStep storeV128 loadV128 evalVecBinOp
  dsimp only
  have hda := pairSafe_shift_disjoint d a k ha
  have hdb := pairSafe_shift_disjoint d b k hb
  have hka : a + 8 * (k + 1) = a + 8 * k + 8 := by omega
  have hkb : b + 8 * (k + 1) = b + 8 * k + 8 := by omega
  have hkd : d + 8 * (k + 1) = d + 8 * k + 8 := by omega
  let v0 := evalScalarBinOp o op (load64 m (a + 8 * k)) (load64 m (b + 8 * k))
  have hreadA : load64 (store64 m (d + 8 * k) v0) (a + 8 * (k + 1)) =
      load64 m (a + 8 * (k + 1)) :=
    load64_store64_disjoint m (d + 8 * k) (a + 8 * (k + 1)) v0 hda
  have hreadB : load64 (store64 m (d + 8 * k) v0) (b + 8 * (k + 1)) =
      load64 m (b + 8 * (k + 1)) :=
    load64_store64_disjoint m (d + 8 * k) (b + 8 * (k + 1)) v0 hdb
  rw [hreadA, hreadB, hka, hkb, hkd]

/--
  Zero-local Wasm32 runtime overlap guard emitted by `emit_pair_alias_guard` in
  `zed/backend/wasm_full/wasm_opt_simd128_vec.zed`:
    `((d - s + 15) <u 31) && (d != s)`
  Returns `true` iff `d` and `s` have a non-zero shifted overlap within `[-15, +15]` bytes
  (branching via `br_if 0` directly to the scalar tail).
-/
def aliasGuardU32 (d s : BitVec 32) : Bool :=
  (BitVec.ult (d - s + 15#32) 31#32) && (d != s)

/-- Exact bitvector characterization of `aliasGuardU32` under non-wrapping 32-bit addresses. -/
theorem aliasGuardU32_true_iff (d s : BitVec 32)
    (hd : d.toNat + 16 < 2 ^ 32) (hs : s.toNat + 16 < 2 ^ 32) :
    aliasGuardU32 d s = true ↔
      d.toNat ≠ s.toNat ∧ d.toNat < s.toNat + 16 ∧ s.toNat < d.toNat + 16 := by
  unfold aliasGuardU32
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, BitVec.ult_eq_decide, decide_eq_true_eq]
  have hne_iff : (¬ d = s) ↔ (¬ d.toNat = s.toNat) := by
    constructor
    · intro h heq; exact h (BitVec.eq_of_toNat_eq heq)
    · intro h heq; exact h (congrArg BitVec.toNat heq)
  rw [hne_iff]
  have hval : (d - s + 15#32).toNat = (d.toNat + (2 ^ 32 - s.toNat) + 15) % 2 ^ 32 := by
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [hval]
  have h31 : (31#32 : BitVec 32).toNat = 31 := rfl
  rw [h31]
  constructor
  · rintro ⟨hlt, hne⟩
    refine ⟨hne, ?_, ?_⟩ <;> omega
  · rintro ⟨hne, h1, h2⟩
    refine ⟨?_, hne⟩
    omega

/-- Soundness of the runtime overlap guard: when `aliasGuardU32 d s = false`, `PairSafe` holds. -/
theorem aliasGuardU32_false_implies_pairSafe (d s : BitVec 32)
    (hd : d.toNat + 16 < 2 ^ 32) (hs : s.toNat + 16 < 2 ^ 32)
    (hfalse : aliasGuardU32 d s = false) :
    PairSafe d.toNat s.toNat := by
  have hnot : ¬ (aliasGuardU32 d s = true) := by simp [hfalse]
  rw [aliasGuardU32_true_iff d s hd hs] at hnot
  unfold PairSafe
  omega

/-- Static overlap check mirroring `no_static_overlap` in `wasm_opt_simd128_vec.zed`. -/
def noStaticOverlap (dst dOff src sOff : Nat) : Bool :=
  let diff := if dOff ≥ sOff then dOff - sOff else sOff - dOff
  (dst != src) || (dOff == sOff) || (16 ≤ diff)

/-- When two accesses share a base local (`dst = src`) and pass `noStaticOverlap`,
    their effective addresses satisfy `PairSafe` for every base value. -/
theorem noStaticOverlap_same_base_implies_pairSafe (base loc dOff sOff : Nat)
    (h : noStaticOverlap loc dOff loc sOff = true) :
    PairSafe (base + dOff) (base + sOff) := by
  unfold noStaticOverlap at h
  simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  unfold PairSafe
  rcases h with rfl | hdiff
  · left; rfl
  · by_cases hge : dOff ≥ sOff
    · simp [hge] at hdiff
      right; right; omega
    · simp [hge] at hdiff
      right; left; omega

/-! ## Section 6: Overflow-Free Loop Bounds, Vector Loop + Scalar Tail Epilogue & Framing -/

/--
  Overflow-free unsigned Wasm32 vector loop continue predicate
  (`!(idx >=u n) && !((n - idx) <u 2)`), mirroring `emit_vectorized_loop`.
-/
def vecGuardU32 (idx n : BitVec 32) : Bool :=
  (!BitVec.ule n idx) && (!BitVec.ult (n - idx) 2#32)

/-- Exact equivalence: `vecGuardU32 idx n = true` iff `idx + 2 ≤ n` in `Nat` (never wraps `u32`). -/
theorem vecGuardU32_iff (idx n : BitVec 32) :
    vecGuardU32 idx n = true ↔ idx.toNat + 2 ≤ n.toNat := by
  unfold vecGuardU32
  simp only [Bool.and_eq_true, Bool.not_eq_true',
    BitVec.ule_eq_decide, BitVec.ult_eq_decide, decide_eq_false_iff_not]
  have h2 : (2#32 : BitVec 32).toNat = 2 := rfl
  rw [h2]
  have hsub : idx.toNat < n.toNat → (n - idx).toNat = n.toNat - idx.toNat := by
    intro hlt
    simp only [BitVec.toNat_sub]
    have hn : n.toNat < 2 ^ 32 := n.isLt
    omega
  constructor
  · rintro ⟨h1, h2'⟩
    have hlt : idx.toNat < n.toNat := by omega
    rw [hsub hlt] at h2'
    omega
  · intro hle
    have hlt : idx.toNat < n.toNat := by omega
    refine ⟨by omega, ?_⟩
    rw [hsub hlt]
    omega

/-- Overflow-free signed Wasm32 (`i32`) vector loop continue predicate. -/
def vecGuardS32 (idx n : BitVec 32) : Bool :=
  (!BitVec.sle n idx) && (!BitVec.slt (n - idx) 2#32)

/-- Helper: `toInt = toNat` for any non-negative 32-bit two's-complement word (`< 2^31`). -/
private theorem toInt_eq_toNat_of_lt (x : BitVec 32) (hx : x.toNat < 2 ^ 31) :
    x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have h2 : 2 * x.toNat < 2 ^ 32 := by omega
  simp [h2]

/-- Exact equivalence for non-negative `i32` bounds (`0 ≤ idx, n < 2^31`): never overflows `i32`. -/
theorem vecGuardS32_iff_nonneg (idx n : BitVec 32)
    (hidx : idx.toNat < 2 ^ 31) (hn : n.toNat < 2 ^ 31) :
    vecGuardS32 idx n = true ↔ idx.toNat + 2 ≤ n.toNat := by
  unfold vecGuardS32
  simp only [Bool.and_eq_true, Bool.not_eq_true',
    BitVec.sle_eq_decide, BitVec.slt_eq_decide, decide_eq_false_iff_not]
  rw [toInt_eq_toNat_of_lt idx hidx, toInt_eq_toNat_of_lt n hn]
  have h2_i : (2#32 : BitVec 32).toInt = 2 := by decide
  rw [h2_i]
  constructor
  · rintro ⟨h1, h2'⟩
    have hlt : idx.toNat < n.toNat := by omega
    have hsub_nat : (n - idx).toNat = n.toNat - idx.toNat := by
      simp only [BitVec.toNat_sub]; omega
    have hsub_i : (n - idx).toInt = ((n.toNat - idx.toNat : Nat) : Int) := by
      rw [toInt_eq_toNat_of_lt (n - idx) (by omega), hsub_nat]
    rw [hsub_i] at h2'
    omega
  · intro hle
    have hsub_nat : (n - idx).toNat = n.toNat - idx.toNat := by
      simp only [BitVec.toNat_sub]; omega
    have hsub_i : (n - idx).toInt = ((n.toNat - idx.toNat : Nat) : Int) := by
      rw [toInt_eq_toNat_of_lt (n - idx) (by omega), hsub_nat]
    rw [hsub_i]
    omega

/-- Execute `count` consecutive scalar iterations starting at `idx`. -/
def execScalarCount (o : F64Oracle) (op : VecBinOp)
    (m : Mem) (d a b idx : Nat) : Nat → Mem
  | 0 => m
  | count + 1 =>
      execScalarCount o op (scalarStep o op m d a b idx) d a b (idx + 1) count

/-- Execute the canonical scalar counted loop for `k ∈ [idx, n)`. -/
def execScalarLoop (o : F64Oracle) (op : VecBinOp)
    (m : Mem) (d a b idx n : Nat) : Mem :=
  execScalarCount o op m d a b idx (n - idx)

/-- Execute `q` consecutive 2-lane SIMD128 vector iterations starting at `idx`,
    returning `(finalMem, idx + 2 * q)`. -/
def execVecMainCount (o : F64Oracle) (op : VecBinOp)
    (m : Mem) (d a b idx : Nat) : Nat → Mem × Nat
  | 0 => (m, idx)
  | q + 1 =>
      execVecMainCount o op (vecStep o op m d a b idx) d a b (idx + 2) q

/-- Execute the 2-lane SIMD128 vector loop (`(n - idx) / 2` iterations) followed by
    the 0-or-1-element scalar tail epilogue (`(n - idx) % 2` iterations). -/
def execVecWithTail (o : F64Oracle) (op : VecBinOp)
    (m : Mem) (d a b idx n : Nat) : Mem :=
  let rem := n - idx
  let (mVec, idxAfterVec) := execVecMainCount o op m d a b idx (rem / 2)
  execScalarCount o op mVec d a b idxAfterVec (n - idxAfterVec)

/-- Index advancement invariant for `execVecMainCount`. -/
theorem execVecMainCount_snd (o : F64Oracle) (op : VecBinOp)
    (m : Mem) (d a b idx q : Nat) :
    (execVecMainCount o op m d a b idx q).2 = idx + 2 * q := by
  induction q generalizing m idx with
  | zero => simp [execVecMainCount]
  | succ q ih =>
      simp only [execVecMainCount]
      rw [ih]
      omega

/-- The scalar tail epilogue executes `(n - idx) % 2` iterations (strictly `< 2`). -/
theorem tail_trip_count (idx n : Nat) :
    n - (idx + 2 * ((n - idx) / 2)) = (n - idx) % 2 ∧
    n - (idx + 2 * ((n - idx) / 2)) < 2 := by
  omega

/-- Composition law for `execScalarCount`: splitting `c1 + c2` iterations. -/
theorem execScalarCount_add (o : F64Oracle) (op : VecBinOp)
    (m : Mem) (d a b idx c1 c2 : Nat) :
    execScalarCount o op m d a b idx (c1 + c2) =
      execScalarCount o op (execScalarCount o op m d a b idx c1) d a b (idx + c1) c2 := by
  induction c1 generalizing m idx with
  | zero => simp [execScalarCount]
  | succ c1 ih =>
      have hsucc : c1 + 1 + c2 = (c1 + c2) + 1 := by omega
      rw [hsucc]
      simp only [execScalarCount]
      rw [ih]
      have hidx : idx + 1 + c1 = idx + (c1 + 1) := by omega
      rw [hidx]

/-- Inductive equivalence: `q` 2-lane vector iterations equal `2 * q` scalar iterations. -/
theorem execVecMainCount_fst_eq_scalar (o : F64Oracle) (op : VecBinOp)
    (m : Mem) (d a b idx q : Nat)
    (ha : PairSafe d a) (hb : PairSafe d b) :
    (execVecMainCount o op m d a b idx q).1 =
      execScalarCount o op m d a b idx (2 * q) := by
  induction q generalizing m idx with
  | zero => simp [execVecMainCount, execScalarCount]
  | succ q ih =>
      have h2q : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
      rw [h2q]
      simp only [execVecMainCount, execScalarCount]
      rw [ih (vecStep o op m d a b idx) (idx + 2)]
      rw [vecStep_eq_two_scalarSteps o op m d a b idx ha hb]

/--
  **Main Theorem: End-to-End Bit-Exact Equivalence of 2-Lane SIMD128 Vector Loop + Scalar Tail**:
  For arbitrary starting index `idx`, trip bound `n` (even or odd, including `0`, `1`, or `idx ≥ n`),
  arbitrary initial linear memory `m`, and any `PairSafe` base addresses `(d, a, b)`, the
  vectorized loop with 0-or-1-element scalar tail produces byte-for-byte identical memory
  to the original scalar loop.
-/
theorem execVecWithTail_eq_execScalarLoop (o : F64Oracle) (op : VecBinOp)
    (m : Mem) (d a b idx n : Nat)
    (ha : PairSafe d a) (hb : PairSafe d b) :
    execVecWithTail o op m d a b idx n = execScalarLoop o op m d a b idx n := by
  unfold execVecWithTail execScalarLoop
  dsimp only
  have hfst := execVecMainCount_fst_eq_scalar o op m d a b idx ((n - idx) / 2) ha hb
  have hsnd := execVecMainCount_snd o op m d a b idx ((n - idx) / 2)
  rw [hfst, hsnd]
  rw [← execScalarCount_add o op m d a b idx (2 * ((n - idx) / 2))
        (n - (idx + 2 * ((n - idx) / 2)))]
  have hsum : 2 * ((n - idx) / 2) + (n - (idx + 2 * ((n - idx) / 2))) = n - idx := by omega
  rw [hsum]

/--
  Full emitted loop semantics with runtime zero-local alias guards (`emit_vectorized_loop`):
  if either `aliasGuardU32 d a` or `aliasGuardU32 d b` fires, `br_if 0` skips the vector
  loop and executes the exact original scalar loop; otherwise runs the vector loop + scalar tail.
-/
def execGuardedVecWithTail (o : F64Oracle) (op : VecBinOp)
    (m : Mem) (d a b : BitVec 32) (idx n : Nat) : Mem :=
  if aliasGuardU32 d a || aliasGuardU32 d b then
    execScalarLoop o op m d.toNat a.toNat b.toNat idx n
  else
    execVecWithTail o op m d.toNat a.toNat b.toNat idx n

/--
  **Unconditional Guarded Soundness Theorem**:
  For ALL non-wrapping 32-bit base addresses `d, a, b` (aliasing or disjoint!), the guarded
  2-lane SIMD128 vector loop + scalar tail is 100% bit-exact equivalent to the scalar loop.
-/
theorem execGuardedVecWithTail_eq_execScalarLoop (o : F64Oracle) (op : VecBinOp)
    (m : Mem) (d a b : BitVec 32) (idx n : Nat)
    (hd : d.toNat + 16 < 2 ^ 32)
    (ha : a.toNat + 16 < 2 ^ 32)
    (hb : b.toNat + 16 < 2 ^ 32) :
    execGuardedVecWithTail o op m d a b idx n =
      execScalarLoop o op m d.toNat a.toNat b.toNat idx n := by
  unfold execGuardedVecWithTail
  cases hga : aliasGuardU32 d a <;> cases hgb : aliasGuardU32 d b <;> simp
  exact execVecWithTail_eq_execScalarLoop o op m d.toNat a.toNat b.toNat idx n
    (aliasGuardU32_false_implies_pairSafe d a hd ha hga)
    (aliasGuardU32_false_implies_pairSafe d b hd hb hgb)

/-- Corollary: exact in-place vectorization (`a[i] := a[i] op b[i]`) is bit-exact. -/
theorem execVecWithTail_inplace_a (o : F64Oracle) (op : VecBinOp)
    (m : Mem) (a b idx n : Nat) (hb : PairSafe a b) :
    execVecWithTail o op m a a b idx n = execScalarLoop o op m a a b idx n :=
  execVecWithTail_eq_execScalarLoop o op m a a b idx n (Or.inl rfl) hb

/-- Corollary: self-aliasing vectorization (`a[i] := a[i] op a[i]`) is bit-exact. -/
theorem execVecWithTail_inplace_self (o : F64Oracle) (op : VecBinOp)
    (m : Mem) (a idx n : Nat) :
    execVecWithTail o op m a a a idx n = execScalarLoop o op m a a a idx n :=
  execVecWithTail_eq_execScalarLoop o op m a a a idx n (Or.inl rfl) (Or.inl rfl)

/-- Memory framing for `execScalarCount`: bytes outside `[d + 8*idx, d + 8*(idx + count))`
    are completely untouched. -/
theorem execScalarCount_frame (o : F64Oracle) (op : VecBinOp)
    (m : Mem) (d a b idx count addr : Nat)
    (hout : addr < d + 8 * idx ∨ d + 8 * (idx + count) ≤ addr) :
    execScalarCount o op m d a b idx count addr = m addr := by
  induction count generalizing m idx with
  | zero => rfl
  | succ count ih =>
      simp only [execScalarCount]
      have hout_tail : addr < d + 8 * (idx + 1) ∨ d + 8 * (idx + 1 + count) ≤ addr := by omega
      rw [ih (scalarStep o op m d a b idx) (idx + 1) hout_tail]
      unfold scalarStep
      exact store64_get_outside m (d + 8 * idx) addr _ (by omega)

/-- Memory framing for `execVecWithTail`: bytes outside `[d + 8*idx, d + 8*n)` are untouched. -/
theorem execVecWithTail_frame (o : F64Oracle) (op : VecBinOp)
    (m : Mem) (d a b idx n addr : Nat)
    (ha : PairSafe d a) (hb : PairSafe d b)
    (hout : addr < d + 8 * idx ∨ d + 8 * n ≤ addr) :
    execVecWithTail o op m d a b idx n addr = m addr := by
  rw [execVecWithTail_eq_execScalarLoop o op m d a b idx n ha hb]
  unfold execScalarLoop
  exact execScalarCount_frame o op m d a b idx (n - idx) addr (by omega)

/-- Helper: reading a 64-bit word outside the destination slice is unchanged by `execScalarCount`. -/
theorem load64_execScalarCount_outside (o : F64Oracle) (op : VecBinOp)
    (m : Mem) (d a b idx count ea : Nat)
    (hout : ea + 8 ≤ d + 8 * idx ∨ d + 8 * (idx + count) ≤ ea) :
    load64 (execScalarCount o op m d a b idx count) ea = load64 m ea := by
  unfold load64
  have g0 := execScalarCount_frame o op m d a b idx count ea (by omega)
  have g1 := execScalarCount_frame o op m d a b idx count (ea + 1) (by omega)
  have g2 := execScalarCount_frame o op m d a b idx count (ea + 2) (by omega)
  have g3 := execScalarCount_frame o op m d a b idx count (ea + 3) (by omega)
  have g4 := execScalarCount_frame o op m d a b idx count (ea + 4) (by omega)
  have g5 := execScalarCount_frame o op m d a b idx count (ea + 5) (by omega)
  have g6 := execScalarCount_frame o op m d a b idx count (ea + 6) (by omega)
  have g7 := execScalarCount_frame o op m d a b idx count (ea + 7) (by omega)
  rw [g0, g1, g2, g3, g4, g5, g6, g7]

/-- Disjoint elementwise closed form for `execScalarCount`. -/
theorem load64_execScalarCount_disjoint_elem (o : F64Oracle) (op : VecBinOp)
    (m : Mem) (d a b idx count k : Nat)
    (hk_lo : idx ≤ k) (hk_hi : k < idx + count)
    (hda : d + 8 * (idx + count) ≤ a + 8 * idx ∨ a + 8 * (idx + count) ≤ d + 8 * idx)
    (hdb : d + 8 * (idx + count) ≤ b + 8 * idx ∨ b + 8 * (idx + count) ≤ d + 8 * idx) :
    load64 (execScalarCount o op m d a b idx count) (d + 8 * k) =
      evalScalarBinOp o op (load64 m (a + 8 * k)) (load64 m (b + 8 * k)) := by
  induction count generalizing m idx with
  | zero => omega
  | succ count ih =>
      simp only [execScalarCount]
      by_cases heq : k = idx
      · subst heq
        rw [load64_execScalarCount_outside o op (scalarStep o op m d a b k) d a b (k + 1) count
              (d + 8 * k) (by omega)]
        unfold scalarStep
        exact load64_store64_same m (d + 8 * k) _
      · have hk_lo' : idx + 1 ≤ k := by omega
        have hk_hi' : k < (idx + 1) + count := by omega
        have hda' : d + 8 * ((idx + 1) + count) ≤ a + 8 * (idx + 1) ∨
            a + 8 * ((idx + 1) + count) ≤ d + 8 * (idx + 1) := by omega
        have hdb' : d + 8 * ((idx + 1) + count) ≤ b + 8 * (idx + 1) ∨
            b + 8 * ((idx + 1) + count) ≤ d + 8 * (idx + 1) := by omega
        rw [ih (scalarStep o op m d a b idx) (idx + 1) hk_lo' hk_hi' hda' hdb']
        unfold scalarStep
        let w0 := evalScalarBinOp o op (load64 m (a + 8 * idx)) (load64 m (b + 8 * idx))
        have hra : load64 (store64 m (d + 8 * idx) w0) (a + 8 * k) = load64 m (a + 8 * k) :=
          load64_store64_disjoint m (d + 8 * idx) (a + 8 * k) w0 (by omega)
        have hrb : load64 (store64 m (d + 8 * idx) w0) (b + 8 * k) = load64 m (b + 8 * k) :=
          load64_store64_disjoint m (d + 8 * idx) (b + 8 * k) w0 (by omega)
        rw [hra, hrb]

/-- Disjoint elementwise closed form for `execVecWithTail` (both vector lanes and scalar tail). -/
theorem load64_execVecWithTail_disjoint_elem (o : F64Oracle) (op : VecBinOp)
    (m : Mem) (d a b idx n k : Nat)
    (hk_lo : idx ≤ k) (hk_hi : k < n)
    (ha : PairSafe d a) (hb : PairSafe d b)
    (hda : d + 8 * n ≤ a + 8 * idx ∨ a + 8 * n ≤ d + 8 * idx)
    (hdb : d + 8 * n ≤ b + 8 * idx ∨ b + 8 * n ≤ d + 8 * idx) :
    load64 (execVecWithTail o op m d a b idx n) (d + 8 * k) =
      evalScalarBinOp o op (load64 m (a + 8 * k)) (load64 m (b + 8 * k)) := by
  rw [execVecWithTail_eq_execScalarLoop o op m d a b idx n ha hb]
  unfold execScalarLoop
  have hsum : idx + (n - idx) = n := by omega
  exact load64_execScalarCount_disjoint_elem o op m d a b idx (n - idx) k
    hk_lo (by omega) (by rw [hsum]; exact hda) (by rw [hsum]; exact hdb)

/-! ## Section 7: `@cryptosafe` Bypass, Overlap Counterexample & Concrete Witnesses -/

/-- Policy wrapper mirroring `vectorize_wasm_simd128_loops` (`@cryptosafe` functions untouched). -/
def vectorizePolicy {α : Type} (rewrite : α → α) (simdEnabled cryptosafe : Bool) (code : α) : α :=
  if cryptosafe || !simdEnabled then code else rewrite code

/-- `@cryptosafe` functions are preserved verbatim without vectorization. -/
theorem vectorizePolicy_cryptosafe_identity {α : Type} (rewrite : α → α)
    (simdEnabled : Bool) (code : α) :
    vectorizePolicy rewrite simdEnabled true code = code := by
  rfl

/-- Disabled SIMD128 target flag preserves scalar code verbatim. -/
theorem vectorizePolicy_disabled_identity {α : Type} (rewrite : α → α)
    (cryptosafe : Bool) (code : α) :
    vectorizePolicy rewrite false cryptosafe code = code := by
  cases cryptosafe <;> rfl

/--
  **Counterexample (Shifted Overlap `d = a + 8` Breaks Unchecked 2-Lane Vectorization)**:
  When `d = 8`, `a = 0`, `b = 64`, `op = .i64Add`, with `m[0..7] = 1`, `m[8..15] = 0`,
  `m[64..71] = 10`, `m[72..79] = 20`:
  - Scalar iteration 0 writes `m[8..15] := 1 + 10 = 11`.
  - Scalar iteration 1 reads `a[1] = m[8..15] = 11` and writes `m[16..23] := 11 + 20 = 31`.
  - Unchecked `vecStep` loads `a[1] = 0` before writing `m[8..15]`,
    so it writes `m[16..23] := 0 + 20 = 20 ≠ 31`.
  - Meanwhile, `aliasGuardU32 8#32 0#32 = true`, confirming the runtime guard catches it!
-/
def dummyOracle : F64Oracle where
  fadd  a b := a ^^^ b
  fsub  a b := a - b
  fmul  a b := a * b
  fdiv  a _ := a
  fsqrt a   := a

def counterexampleMem : Mem :=
  store64 (store64 (store64 (fun _ => 0#8) 0 1#64) 64 10#64) 72 20#64

theorem shifted_overlap_unsound_counterexample :
    load64 (vecStep dummyOracle .i64Add counterexampleMem 8 0 64 0) 16 ≠
      load64 (execScalarLoop dummyOracle .i64Add counterexampleMem 8 0 64 0 2) 16 := by
  decide

theorem shifted_overlap_caught_by_aliasGuard :
    aliasGuardU32 8#32 0#32 = true := by
  decide

/-- Concrete witness: `-0.0` (`0x8000000000000000`) and quiet NaN payload (`0x7FF8000000001234`)
    round-trip bit-exact through `v128.store` and `v128.load`. -/
def NEG_ZERO_F64 : Word64 := 0x8000000000000000#64
def QNAN_PAYLOAD_F64 : Word64 := 0x7FF8000000001234#64

theorem negZero_qnan_v128_roundtrip :
    loadV128 (storeV128 (fun _ => 0#8) 32 ⟨NEG_ZERO_F64, QNAN_PAYLOAD_F64⟩) 32 =
      ⟨NEG_ZERO_F64, QNAN_PAYLOAD_F64⟩ :=
  loadV128_storeV128_same (fun _ => 0#8) 32 ⟨NEG_ZERO_F64, QNAN_PAYLOAD_F64⟩

/-- Concrete witness: `i64x2.add` wraparound in lane 0 (`0xFFFFFFFFFFFFFFFF + 1 = 0`) does NOT
    bleed a carry bit into lane 1 (`42 + 0 = 42`). -/
theorem i64x2_add_wraparound_witness :
    unpackV128 (evalVecBinOpBits dummyOracle .i64Add
      (packV128 ⟨0xFFFFFFFFFFFFFFFF#64, 42#64⟩)
      (packV128 ⟨1#64, 0#64⟩)) = ⟨0#64, 42#64⟩ := by
  decide

/-- Concrete witness: odd trip count (`n = 3`: 1 vector iteration + 1 scalar tail) matches scalar. -/
def sampleMem3 : Mem :=
  let m0 : Mem := fun _ => 0#8
  let m1 := store64 (store64 (store64 m0 0 10#64) 8 20#64) 16 30#64
  store64 (store64 (store64 m1 64 1#64) 72 2#64) 80 3#64

theorem odd_trip_count_n3_witness :
    load64 (execVecWithTail dummyOracle .i64Add sampleMem3 128 0 64 0 3) 128 = 11#64 ∧
    load64 (execVecWithTail dummyOracle .i64Add sampleMem3 128 0 64 0 3) 136 = 22#64 ∧
    load64 (execVecWithTail dummyOracle .i64Add sampleMem3 128 0 64 0 3) 144 = 33#64 := by
  decide

/-- Concrete witness: `vecGuardU32` does not wrap at `n = 0xFFFFFFFF`, `idx = 0xFFFFFFFE`. -/
theorem vecGuardU32_max_u32_no_overflow :
    vecGuardU32 0xFFFFFFFE#32 0xFFFFFFFF#32 = false ∧
    vecGuardU32 0xFFFFFFFD#32 0xFFFFFFFF#32 = true := by
  decide

end WasmSimd128F64x2Sound
