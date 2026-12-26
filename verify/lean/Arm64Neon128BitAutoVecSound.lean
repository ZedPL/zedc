/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  ARM64 NEON 128-Bit Lane-Wise Arithmetic/Load/Store Auto-Vectorization
  with Scalar Remainder Tail Soundness

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Arm64Neon128BitAutoVecSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formalization covering:

    Part 1 — ARM64 NEON 128-Bit Lane Geometries (`16B`, `8H`, `4S`, `2D`)
    Part 2 — Little-Endian Byte-Addressable Memory, 128-Bit `LD1`/`ST1` (`loadQ`/`storeQ`),
             Lane Load/Store, Packing/Unpacking, and Disjointness Algebra
    Part 3 — 128-Bit Lane-Wise Arithmetic (`ADD`, `SUB`, `MUL`, `AND`, `ORR`, `EOR`,
             `BIC`, `UMAX`, `UMIN`, `NEG`, `NOT`, `MLA`, `MLS`) & Splat (`DUP`)
    Part 4 — Auto-Vectorized 128-Bit NEON Loop + Scalar Remainder Tail Soundness
             (Exact Bit-for-Bit Memory Equality with Scalar Reference Loop Across
              Arbitrary Array Lengths `N`, for Disjoint & In-Place Buffers,
              Binary, Unary, Broadcast/Splat, and Ternary `MLA`/`MLS` Loops)
    Part 5 — Executable Auto-Vectorization Legality Gate (`canAutoVecNeon128`)
             and End-to-End Gate Soundness Theorem
    Part 6 — Concrete Negative-Control Refutation Theorems (6)
    Part 7 — Kernel-Checked Executable Positive Witnesses (`rfl`/`decide`, 6)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Arm64Neon128BitAutoVecSound.lean
-/

namespace ZedVerify.Arm64Neon128BitAutoVecSound

/-! ============================================================================
    Part 1: ARM64 NEON 128-Bit Lane Geometries (`16B`, `8H`, `4S`, `2D`)
    ============================================================================ -/

/-- The four standard 128-bit ARM64 NEON Q-register lane arrangements:
    - `b16`: 16 x 8-bit lanes (`V.16B`)
    - `h8` :  8 x 16-bit lanes (`V.8H`)
    - `s4` :  4 x 32-bit lanes (`V.4S`)
    - `d2` :  2 x 64-bit lanes (`V.2D`) -/
inductive NeonShape where
  | b16
  | h8
  | s4
  | d2
  deriving DecidableEq, Repr

namespace NeonShape

/-- Byte width of a single lane (`1`, `2`, `4`, or `8`). -/
def byteWidth : NeonShape → Nat
  | .b16 => 1
  | .h8  => 2
  | .s4  => 4
  | .d2  => 8

/-- Number of lanes packed into one 128-bit (16-byte) NEON Q-register. -/
def laneCount : NeonShape → Nat
  | .b16 => 16
  | .h8  => 8
  | .s4  => 4
  | .d2  => 2

/-- Bit width of a single lane (`8 * byteWidth`). -/
abbrev bitWidth (s : NeonShape) : Nat := 8 * s.byteWidth

theorem laneCount_pos (s : NeonShape) : 0 < s.laneCount := by
  cases s <;> decide

theorem byteWidth_pos (s : NeonShape) : 0 < s.byteWidth := by
  cases s <;> decide

theorem bitWidth_pos (s : NeonShape) : 0 < s.bitWidth := by
  cases s <;> decide

theorem laneCount_mul_byteWidth (s : NeonShape) : s.laneCount * s.byteWidth = 16 := by
  cases s <;> rfl

theorem laneCount_mul_bitWidth (s : NeonShape) : s.laneCount * s.bitWidth = 128 := by
  cases s <;> rfl

end NeonShape

/-! ============================================================================
    Part 2: Little-Endian Byte-Addressable Memory, 128-Bit `LD1`/`ST1`,
            Lane Accessors, Packing, and Disjointness Algebra
    ============================================================================ -/

/-- Single architectural memory byte. -/
abbrev Byte := BitVec 8

/-- Flat byte-addressable linear memory. -/
abbrev Mem := Nat → Byte

/-- 128-bit ARM64 NEON Q-register value. -/
abbrev Vec128 := BitVec 128

/-- Helper: any bit index at or above the bitvector width reads `false`. -/
theorem bv_getLsbD_ge {w : Nat} (x : BitVec w) (b : Nat) (h : w ≤ b) :
    x.getLsbD b = false := by
  have hlt : x.toNat < 2 ^ b :=
    Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h)
  exact Nat.testBit_lt_two_pow hlt

/-- Non-overlapping half-open byte intervals `[a1, a1 + len1)` and `[a2, a2 + len2)`. -/
def Disjoint (a1 len1 a2 len2 : Nat) : Prop :=
  a1 + len1 ≤ a2 ∨ a2 + len2 ≤ a1

/-- Decidable check for non-overlapping byte intervals. -/
def disjointB (a1 len1 a2 len2 : Nat) : Bool :=
  decide (a1 + len1 ≤ a2) || decide (a2 + len2 ≤ a1)

theorem disjoint_of_disjointB {a1 len1 a2 len2 : Nat}
    (h : disjointB a1 len1 a2 len2 = true) : Disjoint a1 len1 a2 len2 := by
  unfold disjointB at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  exact h

theorem disjoint_symm {a1 len1 a2 len2 : Nat}
    (h : Disjoint a1 len1 a2 len2) : Disjoint a2 len2 a1 len1 := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem disjoint_subinterval {a1 len1 a2 len2 b1 blen1 b2 blen2 : Nat}
    (h : Disjoint a1 len1 a2 len2)
    (h1 : a1 ≤ b1 ∧ b1 + blen1 ≤ a1 + len1)
    (h2 : a2 ≤ b2 ∧ b2 + blen2 ≤ a2 + len2) :
    Disjoint b1 blen1 b2 blen2 := by
  rcases h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- Load `k` consecutive little-endian bytes starting at `addr` into a `BitVec (8 * k)`. -/
def loadBytes (m : Mem) (addr : Nat) : (k : Nat) → BitVec (8 * k)
  | 0 => 0#0
  | k + 1 =>
    let lo : BitVec (8 * k) := loadBytes m addr k
    let hi : Byte := m (addr + k)
    (BitVec.setWidth (8 * (k + 1)) lo) ||| ((BitVec.setWidth (8 * (k + 1)) hi) <<< (8 * k))

/-- Store `k` consecutive little-endian bytes of `x : BitVec (8 * k)` starting at `addr`. -/
def storeBytes (m : Mem) (addr : Nat) (k : Nat) (x : BitVec (8 * k)) : Mem :=
  fun p =>
    if addr ≤ p ∧ p < addr + k then
      x.extractLsb' (8 * (p - addr)) 8
    else
      m p

/-- 128-bit NEON vector load (`LD1` / `LDR Q`) of 16 consecutive little-endian bytes. -/
def loadQ (m : Mem) (addr : Nat) : Vec128 :=
  loadBytes m addr 16

/-- 128-bit NEON vector store (`ST1` / `STR Q`) of 16 consecutive little-endian bytes. -/
def storeQ (m : Mem) (addr : Nat) (v : Vec128) : Mem :=
  storeBytes m addr 16 v

/-- Scalar lane load for a given NEON lane shape (`LDRB`/`LDRH`/`LDR W`/`LDR X`). -/
def loadLane (s : NeonShape) (m : Mem) (addr : Nat) : BitVec s.bitWidth :=
  loadBytes m addr s.byteWidth

/-- Scalar lane store for a given NEON lane shape (`STRB`/`STRH`/`STR W`/`STR X`). -/
def storeLane (s : NeonShape) (m : Mem) (addr : Nat) (x : BitVec s.bitWidth) : Mem :=
  storeBytes m addr s.byteWidth x

/-- Extract lane `i` from a 128-bit NEON vector `v`. -/
def getLane (s : NeonShape) (v : Vec128) (i : Nat) : BitVec s.bitWidth :=
  v.extractLsb' (i * s.bitWidth) s.bitWidth

/-- Pack the first `k` lanes produced by `f` into the low `k * s.bitWidth` bits of a
    128-bit NEON register `Vec128` (transparent to kernel reduction, zero casts). -/
def packLanesAux (s : NeonShape) (f : Nat → BitVec s.bitWidth) : Nat → Vec128
  | 0 => 0#128
  | k + 1 =>
    packLanesAux s f k ||| ((BitVec.setWidth 128 (f k)) <<< (k * s.bitWidth))

/-- Pack all `s.laneCount` lanes produced by `f` into a 128-bit NEON register `Vec128`. -/
def packLanes (s : NeonShape) (f : Nat → BitVec s.bitWidth) : Vec128 :=
  packLanesAux s f s.laneCount

/-- Bit-level characterization of little-endian `loadBytes`. -/
theorem getLsbD_loadBytes (m : Mem) (addr k b : Nat) (hb : b < 8 * k) :
    (loadBytes m addr k).getLsbD b = (m (addr + b / 8)).getLsbD (b % 8) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [loadBytes, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
    by_cases hlt : b < 8 * k
    · have h1 : decide (b < 8 * (k + 1)) = true := by simp; omega
      have h2 : decide (b < 8 * k) = true := by simp; omega
      simp [h1, h2, ih hlt]
    · have h1 : decide (b < 8 * (k + 1)) = true := by simp; omega
      have h2 : decide (b < 8 * k) = false := by simp; omega
      have hlo : (loadBytes m addr k).getLsbD b = false :=
        bv_getLsbD_ge (loadBytes m addr k) b (by omega)
      have hdiv : b / 8 = k := by omega
      have hsub : b - 8 * k = b % 8 := by omega
      have hmodlt : b % 8 < 8 * (k + 1) := by omega
      simp [h1, h2, hlo, hdiv, hsub, hmodlt]

theorem storeBytes_in_range (m : Mem) (addr k p : Nat) (x : BitVec (8 * k))
    (hlo : addr ≤ p) (hhi : p < addr + k) :
    storeBytes m addr k x p = x.extractLsb' (8 * (p - addr)) 8 := by
  unfold storeBytes
  simp [hlo, hhi]

theorem storeBytes_out_of_range (m : Mem) (addr k p : Nat) (x : BitVec (8 * k))
    (hout : p < addr ∨ addr + k ≤ p) :
    storeBytes m addr k x p = m p := by
  unfold storeBytes
  have hnot : ¬ (addr ≤ p ∧ p < addr + k) := by omega
  simp [hnot]

/-- Exact round-trip: `loadBytes` immediately after `storeBytes` at the same address
    recovers the exact stored `BitVec (8 * k)`. -/
theorem loadBytes_storeBytes_self (m : Mem) (addr k : Nat) (x : BitVec (8 * k)) :
    loadBytes (storeBytes m addr k x) addr k = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [getLsbD_loadBytes _ addr k b hb]
  rw [storeBytes_in_range m addr k (addr + b / 8) x (by omega) (by omega)]
  rw [BitVec.getLsbD_extractLsb']
  have hmod : b % 8 < 8 := Nat.mod_lt b (by omega)
  have hsub : addr + b / 8 - addr = b / 8 := by omega
  have hrec : 8 * (b / 8) + b % 8 = b := by omega
  simp [hmod, hsub, hrec]

/-- Disjointness: `loadBytes` is unaffected by a `storeBytes` to a disjoint interval. -/
theorem loadBytes_storeBytes_disjoint (m : Mem) (a1 k1 a2 k2 : Nat) (x : BitVec (8 * k1))
    (hdisj : Disjoint a1 k1 a2 k2) :
    loadBytes (storeBytes m a1 k1 x) a2 k2 = loadBytes m a2 k2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [getLsbD_loadBytes _ a2 k2 b hb, getLsbD_loadBytes _ a2 k2 b hb]
  have hout : a2 + b / 8 < a1 ∨ a1 + k1 ≤ a2 + b / 8 := by
    rcases hdisj with h | h <;> omega
  rw [storeBytes_out_of_range m a1 k1 (a2 + b / 8) x hout]

/-- Congruence: `loadBytes` depends only on memory bytes in `[addr, addr + k)`. -/
theorem loadBytes_congr {m1 m2 : Mem} (addr k : Nat)
    (heq : ∀ p, addr ≤ p → p < addr + k → m1 p = m2 p) :
    loadBytes m1 addr k = loadBytes m2 addr k := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [getLsbD_loadBytes m1 addr k b hb, getLsbD_loadBytes m2 addr k b hb]
  rw [heq (addr + b / 8) (by omega) (by omega)]

/-- 128-bit `loadQ` after `storeQ` at the same address is exact identity. -/
theorem loadQ_storeQ_self (m : Mem) (addr : Nat) (v : Vec128) :
    loadQ (storeQ m addr v) addr = v :=
  loadBytes_storeBytes_self m addr 16 v

/-- 128-bit `loadQ` is unaffected by a disjoint `storeQ`. -/
theorem loadQ_storeQ_disjoint (m : Mem) (a1 a2 : Nat) (v : Vec128)
    (hdisj : Disjoint a1 16 a2 16) :
    loadQ (storeQ m a1 v) a2 = loadQ m a2 :=
  loadBytes_storeBytes_disjoint m a1 16 a2 16 v hdisj

/-- Scalar lane `loadLane` after `storeLane` at the same address is exact identity. -/
theorem loadLane_storeLane_self (s : NeonShape) (m : Mem) (addr : Nat) (x : BitVec s.bitWidth) :
    loadLane s (storeLane s m addr x) addr = x :=
  loadBytes_storeBytes_self m addr s.byteWidth x

/-- Scalar lane `loadLane` is unaffected by a disjoint `storeLane`. -/
theorem loadLane_storeLane_disjoint (s : NeonShape) (m : Mem) (a1 a2 : Nat)
    (x : BitVec s.bitWidth) (hdisj : Disjoint a1 s.byteWidth a2 s.byteWidth) :
    loadLane s (storeLane s m a1 x) a2 = loadLane s m a2 :=
  loadBytes_storeBytes_disjoint m a1 s.byteWidth a2 s.byteWidth x hdisj

/-- Fundamental 128-bit NEON Load Lane-Decomposition Theorem:
    Extracting lane `i` from a 128-bit `loadQ` at `addr` is bit-for-bit identical to
    a scalar `loadLane` at `addr + i * s.byteWidth`. -/
theorem getLane_loadQ (s : NeonShape) (m : Mem) (addr i : Nat) (hi : i < s.laneCount) :
    getLane s (loadQ m addr) i = loadLane s m (addr + i * s.byteWidth) := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  unfold getLane loadQ loadLane
  rw [BitVec.getLsbD_extractLsb']
  have h128 : i * s.bitWidth + b < 8 * 16 := by
    cases s <;> simp [NeonShape.laneCount, NeonShape.bitWidth, NeonShape.byteWidth] at hi hb ⊢ <;> omega
  rw [getLsbD_loadBytes m addr 16 (i * s.bitWidth + b) h128]
  rw [getLsbD_loadBytes m (addr + i * s.byteWidth) s.byteWidth b hb]
  have hlt : decide (b < s.bitWidth) = true := by simp [hb]
  have hdiv : (i * s.bitWidth + b) / 8 = i * s.byteWidth + b / 8 := by
    cases s <;> simp [NeonShape.bitWidth, NeonShape.byteWidth] at hb ⊢ <;> omega
  have hmod : (i * s.bitWidth + b) % 8 = b % 8 := by
    cases s <;> simp [NeonShape.bitWidth, NeonShape.byteWidth] at hb ⊢ <;> omega
  simp [hlt, hdiv, hmod, Nat.add_assoc]

/-- Bits at or above `k * s.bitWidth` in `packLanesAux s f k` are always `false`. -/
theorem getLsbD_packLanesAux_ge (s : NeonShape) (f : Nat → BitVec s.bitWidth) (k b : Nat)
    (hge : k * s.bitWidth ≤ b) :
    (packLanesAux s f k).getLsbD b = false := by
  induction k with
  | zero => simp [packLanesAux]
  | succ k ih =>
    simp only [packLanesAux, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    have hge_prev : k * s.bitWidth ≤ b := by
      have hstep : (k + 1) * s.bitWidth = k * s.bitWidth + s.bitWidth := Nat.succ_mul k s.bitWidth
      omega
    have hlo : (packLanesAux s f k).getLsbD b = false := ih hge_prev
    have hhi : (f k).getLsbD (b - k * s.bitWidth) = false := by
      apply bv_getLsbD_ge
      have hstep : (k + 1) * s.bitWidth = k * s.bitWidth + s.bitWidth := Nat.succ_mul k s.bitWidth
      omega
    simp [hlo, hhi]

/-- Bit-level characterization of `packLanesAux` for in-range bits `b < k * s.bitWidth`. -/
theorem getLsbD_packLanesAux (s : NeonShape) (f : Nat → BitVec s.bitWidth) (k b : Nat)
    (hb : b < k * s.bitWidth) (h128 : b < 128) :
    (packLanesAux s f k).getLsbD b = (f (b / s.bitWidth)).getLsbD (b % s.bitWidth) := by
  induction k with
  | zero => simp at hb
  | succ k ih =>
    simp only [packLanesAux, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases hlt : b < k * s.bitWidth
    · have h2 : decide (b < k * s.bitWidth) = true := by simp [hlt]
      simp [h2, ih hlt]
    · have hbw : 0 < s.bitWidth := s.bitWidth_pos
      have h2 : decide (b < k * s.bitWidth) = false := by simp [hlt]
      have hge : k * s.bitWidth ≤ b := Nat.le_of_not_lt hlt
      have hlo : (packLanesAux s f k).getLsbD b = false :=
        getLsbD_packLanesAux_ge s f k b hge
      have hdiv : b / s.bitWidth = k := by
        have h1' : k ≤ b / s.bitWidth := (Nat.le_div_iff_mul_le hbw).2 hge
        have h2' : b / s.bitWidth < k + 1 :=
          (Nat.div_lt_iff_lt_mul hbw).2 (by simpa [Nat.succ_mul] using hb)
        omega
      have hsub : b - k * s.bitWidth = b % s.bitWidth := by
        have hdm := Nat.div_add_mod b s.bitWidth
        rw [hdiv] at hdm
        have hcomm : s.bitWidth * k = k * s.bitWidth := Nat.mul_comm _ _
        omega
      have hmod128 : b % s.bitWidth < 128 := by
        have hml : b % s.bitWidth < s.bitWidth := Nat.mod_lt b hbw
        cases s <;> simp [NeonShape.bitWidth, NeonShape.byteWidth] at hml ⊢ <;> omega
      rw [hlo]; simp [h128, h2, hdiv, hsub, hmod128]

/-- Bit-level characterization of `packLanes`. -/
theorem getLsbD_packLanes (s : NeonShape) (f : Nat → BitVec s.bitWidth) (b : Nat) (hb : b < 128) :
    (packLanes s f).getLsbD b = (f (b / s.bitWidth)).getLsbD (b % s.bitWidth) := by
  unfold packLanes
  have hb' : b < s.laneCount * s.bitWidth := by
    rw [s.laneCount_mul_bitWidth]; exact hb
  exact getLsbD_packLanesAux s f s.laneCount b hb' hb

/-- Extracting lane `i` from `packLanes s f` yields `f i`. -/
theorem getLane_packLanes (s : NeonShape) (f : Nat → BitVec s.bitWidth) (i : Nat)
    (hi : i < s.laneCount) :
    getLane s (packLanes s f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  unfold getLane
  rw [BitVec.getLsbD_extractLsb']
  have h128 : i * s.bitWidth + b < 128 := by
    cases s <;> simp [NeonShape.laneCount, NeonShape.bitWidth, NeonShape.byteWidth] at hi hb ⊢ <;> omega
  rw [getLsbD_packLanes s f (i * s.bitWidth + b) h128]
  have hlt : decide (b < s.bitWidth) = true := by simp [hb]
  have hbw : 0 < s.bitWidth := s.bitWidth_pos
  have hdiv : (i * s.bitWidth + b) / s.bitWidth = i := by
    rw [Nat.mul_comm i s.bitWidth, Nat.mul_add_div hbw, Nat.div_eq_of_lt hb, Nat.add_zero]
  have hmod : (i * s.bitWidth + b) % s.bitWidth = b := by
    rw [Nat.mul_comm i s.bitWidth, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  simp [hlt, hdiv, hmod]

/-- Round-trip: repacking all lanes of a 128-bit vector recovers the original vector. -/
theorem packLanes_getLane (s : NeonShape) (v : Vec128) :
    packLanes s (fun i => getLane s v i) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [getLsbD_packLanes s _ b hb]
  unfold getLane
  rw [BitVec.getLsbD_extractLsb']
  have hbw : 0 < s.bitWidth := s.bitWidth_pos
  have hmod : b % s.bitWidth < s.bitWidth := Nat.mod_lt b hbw
  have hrec : (b / s.bitWidth) * s.bitWidth + b % s.bitWidth = b := by
    have hdm := Nat.div_add_mod b s.bitWidth
    have hc : s.bitWidth * (b / s.bitWidth) = (b / s.bitWidth) * s.bitWidth := Nat.mul_comm _ _
    omega
  simp [hmod, hrec]

/-- Sequentially store `count` lanes produced by `f` starting at lane offset `start`
    into memory at `dst + (start + k) * s.byteWidth`. -/
def storeLanesSeq (s : NeonShape) (dst : Nat) (f : Nat → BitVec s.bitWidth)
    (start : Nat) : Nat → Mem → Mem
  | 0, m => m
  | count + 1, m =>
    let m1 := storeLane s m (dst + start * s.byteWidth) (f start)
    storeLanesSeq s dst f (start + 1) count m1

/-- Exact byte-level semantics of `storeLanesSeq`. -/
theorem storeLanesSeq_spec (s : NeonShape) (dst : Nat) (f : Nat → BitVec s.bitWidth)
    (start count : Nat) (m : Mem) (p : Nat) :
    storeLanesSeq s dst f start count m p =
      if dst + start * s.byteWidth ≤ p ∧ p < dst + (start + count) * s.byteWidth then
        let rel := p - dst
        (f (rel / s.byteWidth)).extractLsb' (8 * (rel % s.byteWidth)) 8
      else
        m p := by
  induction count generalizing start m with
  | zero =>
    simp [storeLanesSeq]
    omega
  | succ count ih =>
    simp only [storeLanesSeq]
    rw [ih (start + 1) (storeLane s m (dst + start * s.byteWidth) (f start))]
    have hB : 0 < s.byteWidth := s.byteWidth_pos
    by_cases htail : dst + (start + 1) * s.byteWidth ≤ p ∧
        p < dst + (start + 1 + count) * s.byteWidth
    · have hall : dst + start * s.byteWidth ≤ p ∧
          p < dst + (start + (count + 1)) * s.byteWidth := by
        have hstep : (start + 1) * s.byteWidth = start * s.byteWidth + s.byteWidth :=
          Nat.succ_mul start s.byteWidth
        have hstep2 : (start + 1 + count) * s.byteWidth = (start + (count + 1)) * s.byteWidth := by
          congr 1; omega
        omega
      simp [htail, hall]
    · simp only [ite_eq_right_of_eq_false _ _ (eq_false htail)]
      by_cases hhead : dst + start * s.byteWidth ≤ p ∧
          p < dst + start * s.byteWidth + s.byteWidth
      · have hall : dst + start * s.byteWidth ≤ p ∧
            p < dst + (start + (count + 1)) * s.byteWidth := by
          have hstep : (start + (count + 1)) * s.byteWidth =
              start * s.byteWidth + (count + 1) * s.byteWidth := Nat.add_mul _ _ _
          have hge : s.byteWidth ≤ (count + 1) * s.byteWidth :=
            Nat.le_mul_of_pos_left s.byteWidth (Nat.succ_pos count)
          omega
        simp only [ite_eq_left_of_eq_true _ _ (eq_true hall)]
        unfold storeLane
        rw [storeBytes_in_range m (dst + start * s.byteWidth) s.byteWidth p (f start)
            hhead.1 hhead.2]
        have hdiv : (p - dst) / s.byteWidth = start := by
          have h1 : start * s.byteWidth ≤ p - dst := by omega
          have h2 : p - dst < (start + 1) * s.byteWidth := by
            rw [Nat.succ_mul]; omega
          have hd1 : start ≤ (p - dst) / s.byteWidth := (Nat.le_div_iff_mul_le hB).2 h1
          have hd2 : (p - dst) / s.byteWidth < start + 1 := (Nat.div_lt_iff_lt_mul hB).2 h2
          omega
        have hmod : (p - dst) % s.byteWidth = p - (dst + start * s.byteWidth) := by
          have hdm := Nat.div_add_mod (p - dst) s.byteWidth
          rw [hdiv] at hdm
          have hc : s.byteWidth * start = start * s.byteWidth := Nat.mul_comm _ _
          omega
        rw [hdiv, hmod]
      · have hnotall : ¬ (dst + start * s.byteWidth ≤ p ∧
            p < dst + (start + (count + 1)) * s.byteWidth) := by
          have hstep : (start + 1) * s.byteWidth = start * s.byteWidth + s.byteWidth :=
            Nat.succ_mul start s.byteWidth
          have hstep2 : (start + 1 + count) * s.byteWidth = (start + (count + 1)) * s.byteWidth := by
            congr 1; omega
          omega
        simp only [ite_eq_right_of_eq_false _ _ (eq_false hnotall)]
        unfold storeLane
        exact storeBytes_out_of_range m (dst + start * s.byteWidth) s.byteWidth p (f start)
          (by omega)

/-- Fundamental 128-bit NEON Store Lane-Decomposition Theorem:
    A single 128-bit `storeQ` of `packLanes s f` at `dst` writes the exact same bytes
    to memory as `s.laneCount` sequential scalar `storeLane` operations. -/
theorem storeQ_packLanes_eq_storeLanesSeq (s : NeonShape) (dst : Nat)
    (f : Nat → BitVec s.bitWidth) (m : Mem) :
    storeQ m dst (packLanes s f) = storeLanesSeq s dst f 0 s.laneCount m := by
  funext p
  rw [storeLanesSeq_spec]
  have hlen : s.laneCount * s.byteWidth = 16 := s.laneCount_mul_byteWidth
  simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add, hlen]
  by_cases hin : dst ≤ p ∧ p < dst + 16
  · simp only [ite_eq_left_of_eq_true _ _ (eq_true hin)]
    unfold storeQ
    rw [storeBytes_in_range m dst 16 p (packLanes s f) hin.1 hin.2]
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    have hlt8 : decide (b < 8) = true := by simp [hb]
    have h128 : 8 * (p - dst) + b < 128 := by omega
    rw [getLsbD_packLanes s f (8 * (p - dst) + b) h128]
    have hdiv : (8 * (p - dst) + b) / s.bitWidth = (p - dst) / s.byteWidth := by
      cases s <;> simp [NeonShape.bitWidth, NeonShape.byteWidth] at hb ⊢ <;> omega
    have hmod : (8 * (p - dst) + b) % s.bitWidth = 8 * ((p - dst) % s.byteWidth) + b := by
      cases s <;> simp [NeonShape.bitWidth, NeonShape.byteWidth] at hb ⊢ <;> omega
    simp [hlt8, hdiv, hmod]
  · simp only [ite_eq_right_of_eq_false _ _ (eq_false hin)]
    unfold storeQ
    exact storeBytes_out_of_range m dst 16 p (packLanes s f) (by omega)

/-! ============================================================================
    Part 3: ARM64 NEON 128-Bit Lane-Wise Arithmetic & Splat (`DUP`)
    ============================================================================ -/

/-- Lane-wise binary arithmetic/bitwise operations supported on 128-bit NEON registers. -/
inductive NeonBinOp where
  | add   -- `ADD`  (wrapping modular lane addition)
  | sub   -- `SUB`  (wrapping modular lane subtraction)
  | mul   -- `MUL`  (wrapping modular lane multiplication)
  | and_  -- `AND`  (bitwise AND)
  | orr   -- `ORR`  (bitwise OR)
  | eor   -- `EOR`  (bitwise XOR)
  | bic   -- `BIC`  (bitwise clear: `a &&& ~~~b`)
  | umax  -- `UMAX` (unsigned lane-wise maximum)
  | umin  -- `UMIN` (unsigned lane-wise minimum)
  deriving DecidableEq, Repr

/-- Lane-wise unary operations supported on 128-bit NEON registers. -/
inductive NeonUnaryOp where
  | neg   -- `NEG` (two's complement lane negation)
  | not_  -- `NOT` / `MVN` (bitwise complement)
  deriving DecidableEq, Repr

/-- Lane-wise ternary fused multiply-accumulate/subtract operations (`MLA`/`MLS`). -/
inductive NeonTernaryOp where
  | mla   -- `MLA`: `acc + a * b`
  | mls   -- `MLS`: `acc - a * b`
  deriving DecidableEq, Repr

/-- Scalar lane semantics for `NeonBinOp` on `BitVec w`. -/
def evalLaneBinOp {w : Nat} (op : NeonBinOp) (a b : BitVec w) : BitVec w :=
  match op with
  | .add  => a + b
  | .sub  => a - b
  | .mul  => a * b
  | .and_ => a &&& b
  | .orr  => a ||| b
  | .eor  => a ^^^ b
  | .bic  => a &&& ~~~b
  | .umax => if a.toNat ≥ b.toNat then a else b
  | .umin => if a.toNat ≤ b.toNat then a else b

/-- Scalar lane semantics for `NeonUnaryOp` on `BitVec w`. -/
def evalLaneUnaryOp {w : Nat} (op : NeonUnaryOp) (a : BitVec w) : BitVec w :=
  match op with
  | .neg  => -a
  | .not_ => ~~~a

/-- Scalar lane semantics for `NeonTernaryOp` (`MLA`/`MLS`) on `BitVec w`. -/
def evalLaneTernaryOp {w : Nat} (op : NeonTernaryOp) (acc a b : BitVec w) : BitVec w :=
  match op with
  | .mla => acc + a * b
  | .mls => acc - a * b

/-- 128-bit NEON lane-wise binary vector operation. -/
def evalVecBinOp (s : NeonShape) (op : NeonBinOp) (va vb : Vec128) : Vec128 :=
  packLanes s (fun i => evalLaneBinOp op (getLane s va i) (getLane s vb i))

/-- 128-bit NEON lane-wise unary vector operation. -/
def evalVecUnaryOp (s : NeonShape) (op : NeonUnaryOp) (va : Vec128) : Vec128 :=
  packLanes s (fun i => evalLaneUnaryOp op (getLane s va i))

/-- 128-bit NEON lane-wise ternary vector operation (`MLA`/`MLS`). -/
def evalVecTernaryOp (s : NeonShape) (op : NeonTernaryOp) (vacc va vb : Vec128) : Vec128 :=
  packLanes s (fun i =>
    evalLaneTernaryOp op (getLane s vacc i) (getLane s va i) (getLane s vb i))

/-- ARM64 NEON scalar broadcast/splat (`DUP Vd.<T>, Rn`): replicates `x` across all lanes. -/
def dupLane (s : NeonShape) (x : BitVec s.bitWidth) : Vec128 :=
  packLanes s (fun _ => x)

theorem getLane_evalVecBinOp (s : NeonShape) (op : NeonBinOp) (va vb : Vec128) (i : Nat)
    (hi : i < s.laneCount) :
    getLane s (evalVecBinOp s op va vb) i =
      evalLaneBinOp op (getLane s va i) (getLane s vb i) :=
  getLane_packLanes s _ i hi

theorem getLane_evalVecUnaryOp (s : NeonShape) (op : NeonUnaryOp) (va : Vec128) (i : Nat)
    (hi : i < s.laneCount) :
    getLane s (evalVecUnaryOp s op va) i = evalLaneUnaryOp op (getLane s va i) :=
  getLane_packLanes s _ i hi

theorem getLane_evalVecTernaryOp (s : NeonShape) (op : NeonTernaryOp) (vacc va vb : Vec128)
    (i : Nat) (hi : i < s.laneCount) :
    getLane s (evalVecTernaryOp s op vacc va vb) i =
      evalLaneTernaryOp op (getLane s vacc i) (getLane s va i) (getLane s vb i) :=
  getLane_packLanes s _ i hi

theorem getLane_dupLane (s : NeonShape) (x : BitVec s.bitWidth) (i : Nat)
    (hi : i < s.laneCount) :
    getLane s (dupLane s x) i = x :=
  getLane_packLanes s (fun _ => x) i hi

/-- Lane-wise NEON `ADD` is commutative at the full 128-bit vector level. -/
theorem evalVecBinOp_add_comm (s : NeonShape) (va vb : Vec128) :
    evalVecBinOp s .add va vb = evalVecBinOp s .add vb va := by
  unfold evalVecBinOp
  congr 1
  funext i
  exact BitVec.add_comm _ _

/-- Lane-wise NEON `EOR` with itself produces the all-zero 128-bit vector. -/
theorem evalVecBinOp_eor_self (s : NeonShape) (v : Vec128) :
    evalVecBinOp s .eor v v = 0#128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  unfold evalVecBinOp
  rw [getLsbD_packLanes s _ b hb]
  simp [evalLaneBinOp]

/-- Lane-wise NEON `NOT` is involutive on any 128-bit vector. -/
theorem evalVecUnaryOp_not_involutive (s : NeonShape) (v : Vec128) :
    evalVecUnaryOp s .not_ (evalVecUnaryOp s .not_ v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  unfold evalVecUnaryOp
  rw [getLsbD_packLanes s _ b hb]
  have hbw : 0 < s.bitWidth := s.bitWidth_pos
  have hi : b / s.bitWidth < s.laneCount := by
    have hmul := s.laneCount_mul_bitWidth
    exact (Nat.div_lt_iff_lt_mul hbw).2 (by rw [hmul]; exact hb)
  rw [getLane_packLanes s _ (b / s.bitWidth) hi]
  have hmod : b % s.bitWidth < s.bitWidth := Nat.mod_lt b hbw
  simp only [evalLaneUnaryOp, BitVec.getLsbD_not, hmod, decide_true, Bool.true_and, Bool.not_not]
  unfold getLane
  rw [BitVec.getLsbD_extractLsb']
  have hrec : (b / s.bitWidth) * s.bitWidth + b % s.bitWidth = b := by
    have hdm := Nat.div_add_mod b s.bitWidth
    have hc : s.bitWidth * (b / s.bitWidth) = (b / s.bitWidth) * s.bitWidth := Nat.mul_comm _ _
    omega
  simp [hmod, hrec]

/-! ============================================================================
    Part 4: Scalar Reference Loops, 128-Bit NEON Vector Loops, and
            Auto-Vectorization with Scalar Remainder Tail Soundness
    ============================================================================ -/

/-- Trip-count decomposition: `vecIters * L + tailCount = N`. -/
theorem trip_decomp (s : NeonShape) (N : Nat) :
    (N / s.laneCount) * s.laneCount + N % s.laneCount = N := by
  have h := Nat.div_add_mod N s.laneCount
  have hc : s.laneCount * (N / s.laneCount) = (N / s.laneCount) * s.laneCount :=
    Nat.mul_comm _ _
  omega

/-- Remainder tail length is strictly less than the NEON lane count `L`. -/
theorem tail_lt_lanes (s : NeonShape) (N : Nat) : N % s.laneCount < s.laneCount :=
  Nat.mod_lt N s.laneCount_pos

/-- Short arrays (`N < L`) execute zero 128-bit vector iterations (pure scalar tail). -/
theorem short_array_zero_vec_iters (s : NeonShape) (N : Nat) (h : N < s.laneCount) :
    N / s.laneCount = 0 :=
  Nat.div_eq_of_lt h

/-- Exact byte-footprint decomposition: `vecIters * 16 + tailCount * B = N * B`. -/
theorem byte_footprint_decomp (s : NeonShape) (N : Nat) :
    (N / s.laneCount) * 16 + (N % s.laneCount) * s.byteWidth = N * s.byteWidth := by
  have h1 := s.laneCount_mul_byteWidth
  have h2 := trip_decomp s N
  calc
    (N / s.laneCount) * 16 + (N % s.laneCount) * s.byteWidth
      = (N / s.laneCount) * (s.laneCount * s.byteWidth) + (N % s.laneCount) * s.byteWidth := by
          rw [h1]
    _ = ((N / s.laneCount) * s.laneCount + N % s.laneCount) * s.byteWidth := by
          rw [Nat.add_mul, Nat.mul_assoc]
    _ = N * s.byteWidth := by rw [h2]

/-! ### 4.1 Binary Element-Wise Loop (`dst[i] = srcA[i] op srcB[i]`) -/

/-- Reference scalar loop: executes `count` iterations starting at element index `start`. -/
def evalScalarBinLoop (s : NeonShape) (op : NeonBinOp) (dst srcA srcB start : Nat) :
    Nat → Mem → Mem
  | 0, m => m
  | count + 1, m =>
    let a := loadLane s m (srcA + start * s.byteWidth)
    let b := loadLane s m (srcB + start * s.byteWidth)
    let m1 := storeLane s m (dst + start * s.byteWidth) (evalLaneBinOp op a b)
    evalScalarBinLoop s op dst srcA srcB (start + 1) count m1

/-- 128-bit NEON vectorized loop: executes `vecIters` 16-byte vector iterations starting
    at vector chunk index `chunkStart`. -/
def evalNeonVecBinLoopAux (s : NeonShape) (op : NeonBinOp) (dst srcA srcB chunkStart : Nat) :
    Nat → Mem → Mem
  | 0, m => m
  | vecIters + 1, m =>
    let va := loadQ m (srcA + chunkStart * 16)
    let vb := loadQ m (srcB + chunkStart * 16)
    let vr := evalVecBinOp s op va vb
    let m1 := storeQ m (dst + chunkStart * 16) vr
    evalNeonVecBinLoopAux s op dst srcA srcB (chunkStart + 1) vecIters m1

/-- Top-level 128-bit NEON vector loop starting at chunk 0. -/
def evalNeonVecBinLoop (s : NeonShape) (op : NeonBinOp) (dst srcA srcB vecIters : Nat) (m : Mem) :
    Mem :=
  evalNeonVecBinLoopAux s op dst srcA srcB 0 vecIters m

/-- Full auto-vectorized 128-bit NEON binary loop + scalar remainder tail for arbitrary `N`. -/
def evalAutoVecBinLoop (s : NeonShape) (op : NeonBinOp) (dst srcA srcB N : Nat) (m : Mem) : Mem :=
  let vecIters := N / s.laneCount
  let tailStart := vecIters * s.laneCount
  let tailCount := N % s.laneCount
  let mVec := evalNeonVecBinLoop s op dst srcA srcB vecIters m
  evalScalarBinLoop s op dst srcA srcB tailStart tailCount mVec

/-- Aligned array length (`N % L = 0`) skips the scalar remainder tail completely. -/
theorem aligned_array_zero_tail (s : NeonShape) (op : NeonBinOp) (dst srcA srcB N : Nat) (m : Mem)
    (hmod : N % s.laneCount = 0) :
    evalAutoVecBinLoop s op dst srcA srcB N m =
      evalNeonVecBinLoop s op dst srcA srcB (N / s.laneCount) m := by
  unfold evalAutoVecBinLoop
  simp [hmod, evalScalarBinLoop]

/-- Scalar loop splitting: running `c1 + c2` iterations equals running `c1` then `c2`. -/
theorem evalScalarBinLoop_add (s : NeonShape) (op : NeonBinOp) (dst srcA srcB start c1 c2 : Nat)
    (m : Mem) :
    evalScalarBinLoop s op dst srcA srcB start (c1 + c2) m =
      evalScalarBinLoop s op dst srcA srcB (start + c1) c2
        (evalScalarBinLoop s op dst srcA srcB start c1 m) := by
  induction c1 generalizing start m with
  | zero => simp [evalScalarBinLoop]
  | succ c1 ih =>
    have hrew : c1 + 1 + c2 = (c1 + c2) + 1 := by omega
    rw [hrew]
    simp only [evalScalarBinLoop]
    rw [ih (start + 1)]
    have hidx : start + 1 + c1 = start + (c1 + 1) := by omega
    rw [hidx]

/-- Frame theorem for scalar binary loop: bytes outside
    `[dst + start * B, dst + (start + count) * B)` are untouched. -/
theorem evalScalarBinLoop_frame (s : NeonShape) (op : NeonBinOp)
    (dst srcA srcB start count : Nat) (m : Mem) (p : Nat)
    (hout : p < dst + start * s.byteWidth ∨ dst + (start + count) * s.byteWidth ≤ p) :
    evalScalarBinLoop s op dst srcA srcB start count m p = m p := by
  induction count generalizing start m with
  | zero => rfl
  | succ count ih =>
    simp only [evalScalarBinLoop]
    have hstep : (start + 1) * s.byteWidth = start * s.byteWidth + s.byteWidth :=
      Nat.succ_mul start s.byteWidth
    have hstep2 : (start + 1 + count) * s.byteWidth = (start + (count + 1)) * s.byteWidth := by
      congr 1; omega
    have hge : start * s.byteWidth + s.byteWidth ≤ (start + (count + 1)) * s.byteWidth := by
      have : (start + (count + 1)) * s.byteWidth =
          start * s.byteWidth + (count + 1) * s.byteWidth := Nat.add_mul _ _ _
      have : s.byteWidth ≤ (count + 1) * s.byteWidth :=
        Nat.le_mul_of_pos_left s.byteWidth (Nat.succ_pos count)
      omega
    have hout1 : p < dst + (start + 1) * s.byteWidth ∨
        dst + (start + 1 + count) * s.byteWidth ≤ p := by omega
    rw [ih (start + 1) _ hout1]
    unfold storeLane
    exact storeBytes_out_of_range m (dst + start * s.byteWidth) s.byteWidth p _ (by omega)

/-- Frame theorem for 128-bit NEON vector loop: bytes outside
    `[dst + chunkStart * 16, dst + (chunkStart + vecIters) * 16)` are untouched. -/
theorem evalNeonVecBinLoopAux_frame (s : NeonShape) (op : NeonBinOp)
    (dst srcA srcB chunkStart vecIters : Nat) (m : Mem) (p : Nat)
    (hout : p < dst + chunkStart * 16 ∨ dst + (chunkStart + vecIters) * 16 ≤ p) :
    evalNeonVecBinLoopAux s op dst srcA srcB chunkStart vecIters m p = m p := by
  induction vecIters generalizing chunkStart m with
  | zero => rfl
  | succ vecIters ih =>
    simp only [evalNeonVecBinLoopAux]
    have hout1 : p < dst + (chunkStart + 1) * 16 ∨
        dst + (chunkStart + 1 + vecIters) * 16 ≤ p := by omega
    rw [ih (chunkStart + 1) _ hout1]
    unfold storeQ
    exact storeBytes_out_of_range m (dst + chunkStart * 16) 16 p _ (by omega)

/-- Helper: when scalar binary iterations read from `m0` (invariant under earlier writes in the
    same chunk), `evalScalarBinLoop` is identical to `storeLanesSeq` of the pre-computed lanes. -/
private theorem scalar_bin_chunk_eq_storeLanesSeq (s : NeonShape) (op : NeonBinOp)
    (dst srcA srcB baseElem start count : Nat) (m0 m : Mem)
    (hA : ∀ k, k < count →
      loadLane s m (srcA + (baseElem + start + k) * s.byteWidth) =
        loadLane s m0 (srcA + (baseElem + start + k) * s.byteWidth))
    (hB : ∀ k, k < count →
      loadLane s m (srcB + (baseElem + start + k) * s.byteWidth) =
        loadLane s m0 (srcB + (baseElem + start + k) * s.byteWidth))
    (hNoReadA : ∀ k j, k < j → j < count →
      Disjoint (dst + (baseElem + start + k) * s.byteWidth) s.byteWidth
               (srcA + (baseElem + start + j) * s.byteWidth) s.byteWidth)
    (hNoReadB : ∀ k j, k < j → j < count →
      Disjoint (dst + (baseElem + start + k) * s.byteWidth) s.byteWidth
               (srcB + (baseElem + start + j) * s.byteWidth) s.byteWidth) :
    evalScalarBinLoop s op dst srcA srcB (baseElem + start) count m =
      storeLanesSeq s (dst + baseElem * s.byteWidth)
        (fun i => evalLaneBinOp op
          (loadLane s m0 (srcA + (baseElem + i) * s.byteWidth))
          (loadLane s m0 (srcB + (baseElem + i) * s.byteWidth)))
        start count m := by
  induction count generalizing start m with
  | zero => rfl
  | succ count ih =>
    simp only [evalScalarBinLoop, storeLanesSeq]
    have hA0 := hA 0 (Nat.succ_pos count)
    have hB0 := hB 0 (Nat.succ_pos count)
    simp only [Nat.add_zero] at hA0 hB0
    rw [hA0, hB0]
    have haddr : dst + (baseElem + start) * s.byteWidth =
        dst + baseElem * s.byteWidth + start * s.byteWidth := by
      rw [Nat.add_mul, Nat.add_assoc]
    rw [haddr]
    have hidx : baseElem + start + 1 = baseElem + (start + 1) := by omega
    rw [hidx]
    apply ih (start + 1)
    · intro k hk
      have hdisj := hNoReadA 0 (k + 1) (Nat.succ_pos k) (Nat.succ_lt_succ hk)
      simp only [Nat.add_zero] at hdisj
      have h1 : baseElem + (start + 1) + k = baseElem + start + (k + 1) := by omega
      rw [h1, ← haddr]
      rw [loadLane_storeLane_disjoint s m _ _ _ hdisj]
      exact hA (k + 1) (Nat.succ_lt_succ hk)
    · intro k hk
      have hdisj := hNoReadB 0 (k + 1) (Nat.succ_pos k) (Nat.succ_lt_succ hk)
      simp only [Nat.add_zero] at hdisj
      have h1 : baseElem + (start + 1) + k = baseElem + start + (k + 1) := by omega
      rw [h1, ← haddr]
      rw [loadLane_storeLane_disjoint s m _ _ _ hdisj]
      exact hB (k + 1) (Nat.succ_lt_succ hk)
    · intro k j hkj hj
      have h1 : baseElem + (start + 1) + k = baseElem + start + (k + 1) := by omega
      have h2 : baseElem + (start + 1) + j = baseElem + start + (j + 1) := by omega
      rw [h1, h2]
      exact hNoReadA (k + 1) (j + 1) (Nat.succ_lt_succ hkj) (Nat.succ_lt_succ hj)
    · intro k j hkj hj
      have h1 : baseElem + (start + 1) + k = baseElem + start + (k + 1) := by omega
      have h2 : baseElem + (start + 1) + j = baseElem + start + (j + 1) := by omega
      rw [h1, h2]
      exact hNoReadB (k + 1) (j + 1) (Nat.succ_lt_succ hkj) (Nat.succ_lt_succ hj)

/-- Single 128-bit NEON vector step refinement:
    Whenever lane `k` writes in chunk `c` never alias later lane `j > k` reads in chunk `c`,
    one 128-bit NEON `loadQ + evalVecBinOp + storeQ` equals `s.laneCount` scalar iterations! -/
theorem neon_bin_step_eq_scalar_chunk (s : NeonShape) (op : NeonBinOp)
    (dst srcA srcB c : Nat) (m : Mem)
    (hNoReadA : ∀ k j, k < j → j < s.laneCount →
      Disjoint (dst + (c * s.laneCount + k) * s.byteWidth) s.byteWidth
               (srcA + (c * s.laneCount + j) * s.byteWidth) s.byteWidth)
    (hNoReadB : ∀ k j, k < j → j < s.laneCount →
      Disjoint (dst + (c * s.laneCount + k) * s.byteWidth) s.byteWidth
               (srcB + (c * s.laneCount + j) * s.byteWidth) s.byteWidth) :
    storeQ m (dst + c * 16)
      (evalVecBinOp s op (loadQ m (srcA + c * 16)) (loadQ m (srcB + c * 16))) =
    evalScalarBinLoop s op dst srcA srcB (c * s.laneCount) s.laneCount m := by
  have h16 : c * 16 = (c * s.laneCount) * s.byteWidth := by
    rw [Nat.mul_assoc, s.laneCount_mul_byteWidth]
  have hsc := scalar_bin_chunk_eq_storeLanesSeq s op dst srcA srcB (c * s.laneCount) 0
    s.laneCount m m
    (by intro k _; rfl) (by intro k _; rfl)
    (by intro k j hkj hj; simpa using hNoReadA k j hkj hj)
    (by intro k j hkj hj; simpa using hNoReadB k j hkj hj)
  simp only [Nat.add_zero] at hsc
  rw [hsc, ← h16]
  unfold evalVecBinOp
  rw [storeQ_packLanes_eq_storeLanesSeq]
  funext p
  rw [storeLanesSeq_spec, storeLanesSeq_spec]
  by_cases hin : dst + c * 16 + 0 * s.byteWidth ≤ p ∧
      p < dst + c * 16 + (0 + s.laneCount) * s.byteWidth
  · simp only [ite_eq_left_of_eq_true _ _ (eq_true hin)]
    have hB := s.byteWidth_pos
    have hrel : (p - (dst + c * 16)) / s.byteWidth < s.laneCount := by
      have hlt : p - (dst + c * 16) < s.laneCount * s.byteWidth := by
        simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add] at hin; omega
      exact (Nat.div_lt_iff_lt_mul hB).2 hlt
    rw [getLane_loadQ s m (srcA + c * 16) _ hrel]
    rw [getLane_loadQ s m (srcB + c * 16) _ hrel]
    have haddrA : srcA + c * 16 + (p - (dst + c * 16)) / s.byteWidth * s.byteWidth =
        srcA + (c * s.laneCount + (p - (dst + c * 16)) / s.byteWidth) * s.byteWidth := by
      rw [h16, Nat.add_mul, Nat.add_assoc]
    have haddrB : srcB + c * 16 + (p - (dst + c * 16)) / s.byteWidth * s.byteWidth =
        srcB + (c * s.laneCount + (p - (dst + c * 16)) / s.byteWidth) * s.byteWidth := by
      rw [h16, Nat.add_mul, Nat.add_assoc]
    rw [haddrA, haddrB]
  · simp only [ite_eq_right_of_eq_false _ _ (eq_false hin)]

/-- Inductive 128-bit NEON vector loop soundness under per-chunk intra-iteration independence. -/
theorem neon_vec_bin_loop_eq_scalar (s : NeonShape) (op : NeonBinOp)
    (dst srcA srcB chunkStart vecIters : Nat) (m : Mem)
    (hNoReadA : ∀ c k j, chunkStart ≤ c → c < chunkStart + vecIters → k < j → j < s.laneCount →
      Disjoint (dst + (c * s.laneCount + k) * s.byteWidth) s.byteWidth
               (srcA + (c * s.laneCount + j) * s.byteWidth) s.byteWidth)
    (hNoReadB : ∀ c k j, chunkStart ≤ c → c < chunkStart + vecIters → k < j → j < s.laneCount →
      Disjoint (dst + (c * s.laneCount + k) * s.byteWidth) s.byteWidth
               (srcB + (c * s.laneCount + j) * s.byteWidth) s.byteWidth) :
    evalNeonVecBinLoopAux s op dst srcA srcB chunkStart vecIters m =
      evalScalarBinLoop s op dst srcA srcB (chunkStart * s.laneCount) (vecIters * s.laneCount) m := by
  induction vecIters generalizing chunkStart m with
  | zero => simp [evalNeonVecBinLoopAux, evalScalarBinLoop]
  | succ vecIters ih =>
    simp only [evalNeonVecBinLoopAux]
    have hstep := neon_bin_step_eq_scalar_chunk s op dst srcA srcB chunkStart m
      (fun k j hkj hj => hNoReadA chunkStart k j (Nat.le_refl _) (by omega) hkj hj)
      (fun k j hkj hj => hNoReadB chunkStart k j (Nat.le_refl _) (by omega) hkj hj)
    rw [hstep]
    rw [ih (chunkStart + 1) _
      (fun c k j hc1 hc2 hkj hj => hNoReadA c k j (by omega) (by omega) hkj hj)
      (fun c k j hc1 hc2 hkj hj => hNoReadB c k j (by omega) (by omega) hkj hj)]
    have hmul : (vecIters + 1) * s.laneCount = s.laneCount + vecIters * s.laneCount := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [hmul, evalScalarBinLoop_add]
    have hstart : chunkStart * s.laneCount + s.laneCount = (chunkStart + 1) * s.laneCount := by
      rw [Nat.succ_mul]
    rw [hstart]

/-- Helper: global buffer disjointness implies intra-chunk lane disjointness. -/
private theorem intra_chunk_disjoint_of_buffer_disjoint (s : NeonShape)
    (dst src N : Nat) (hdisj : Disjoint dst (N * s.byteWidth) src (N * s.byteWidth))
    (c k j : Nat) (hc : c < N / s.laneCount) (hkj : k < j) (hj : j < s.laneCount) :
    Disjoint (dst + (c * s.laneCount + k) * s.byteWidth) s.byteWidth
             (src + (c * s.laneCount + j) * s.byteWidth) s.byteWidth := by
  have hdecomp := trip_decomp s N
  have hbound : (c + 1) * s.laneCount ≤ N := by
    have : c + 1 ≤ N / s.laneCount := hc
    have : (c + 1) * s.laneCount ≤ (N / s.laneCount) * s.laneCount :=
      Nat.mul_le_mul_right s.laneCount this
    omega
  have hk_lt : c * s.laneCount + k + 1 ≤ N := by
    rw [Nat.succ_mul] at hbound; omega
  have hj_lt : c * s.laneCount + j + 1 ≤ N := by
    rw [Nat.succ_mul] at hbound; omega
  apply disjoint_subinterval hdisj
  · constructor
    · omega
    · have h1 : (c * s.laneCount + k) * s.byteWidth + s.byteWidth =
          (c * s.laneCount + k + 1) * s.byteWidth := by rw [Nat.succ_mul]
      have h2 : (c * s.laneCount + k + 1) * s.byteWidth ≤ N * s.byteWidth :=
        Nat.mul_le_mul_right s.byteWidth hk_lt
      omega
  · constructor
    · omega
    · have h1 : (c * s.laneCount + j) * s.byteWidth + s.byteWidth =
          (c * s.laneCount + j + 1) * s.byteWidth := by rw [Nat.succ_mul]
      have h2 : (c * s.laneCount + j + 1) * s.byteWidth ≤ N * s.byteWidth :=
        Nat.mul_le_mul_right s.byteWidth hj_lt
      omega

/-- Helper: exact in-place aliasing (`dst = src`) implies intra-chunk lane disjointness
    for `k < j` because distinct lanes in the same buffer never overlap. -/
private theorem intra_chunk_disjoint_of_inplace (s : NeonShape)
    (dst c k j : Nat) (hkj : k < j) :
    Disjoint (dst + (c * s.laneCount + k) * s.byteWidth) s.byteWidth
             (dst + (c * s.laneCount + j) * s.byteWidth) s.byteWidth := by
  apply Or.inl
  have h1 : (c * s.laneCount + k) * s.byteWidth + s.byteWidth =
      (c * s.laneCount + k + 1) * s.byteWidth := by rw [Nat.succ_mul]
  have h2 : (c * s.laneCount + k + 1) * s.byteWidth ≤ (c * s.laneCount + j) * s.byteWidth :=
    Nat.mul_le_mul_right s.byteWidth (by omega)
  omega

/-- **MAIN THEOREM 1 — Disjoint-Buffer Auto-Vectorization + Scalar Tail Soundness**:
    For ANY 128-bit NEON lane shape (`16B`, `8H`, `4S`, `2D`), ANY binary op, and
    ANY arbitrary array length `N : Nat`, when `dst` does not alias `srcA` or `srcB`,
    the 128-bit NEON auto-vectorized loop followed by the scalar remainder tail produces
    a memory state bit-for-bit identical to the scalar reference loop at every byte address! -/
theorem autoVec_bin_sound_disjoint (s : NeonShape) (op : NeonBinOp)
    (dst srcA srcB N : Nat) (m : Mem)
    (hA : Disjoint dst (N * s.byteWidth) srcA (N * s.byteWidth))
    (hB : Disjoint dst (N * s.byteWidth) srcB (N * s.byteWidth)) :
    evalAutoVecBinLoop s op dst srcA srcB N m =
      evalScalarBinLoop s op dst srcA srcB 0 N m := by
  unfold evalAutoVecBinLoop evalNeonVecBinLoop
  dsimp only
  rw [neon_vec_bin_loop_eq_scalar s op dst srcA srcB 0 (N / s.laneCount) m
    (fun c k j _ hc hkj hj =>
      intra_chunk_disjoint_of_buffer_disjoint s dst srcA N hA c k j (by simpa using hc) hkj hj)
    (fun c k j _ hc hkj hj =>
      intra_chunk_disjoint_of_buffer_disjoint s dst srcB N hB c k j (by simpa using hc) hkj hj)]
  simp only [Nat.zero_mul]
  have hsplit := evalScalarBinLoop_add s op dst srcA srcB 0
    ((N / s.laneCount) * s.laneCount) (N % s.laneCount) m
  simp only [Nat.zero_add] at hsplit
  rw [← hsplit, trip_decomp s N]

/-- **MAIN THEOREM 2 — In-Place Left (`dst = srcA`) Auto-Vectorization + Scalar Tail Soundness**:
    In-place accumulation `dst[i] = dst[i] op srcB[i]` across arbitrary `N` is bit-for-bit
    identical between the 128-bit NEON + scalar tail loop and the scalar loop! -/
theorem autoVec_bin_sound_inplace_left (s : NeonShape) (op : NeonBinOp)
    (dst srcB N : Nat) (m : Mem)
    (hB : Disjoint dst (N * s.byteWidth) srcB (N * s.byteWidth)) :
    evalAutoVecBinLoop s op dst dst srcB N m =
      evalScalarBinLoop s op dst dst srcB 0 N m := by
  unfold evalAutoVecBinLoop evalNeonVecBinLoop
  dsimp only
  rw [neon_vec_bin_loop_eq_scalar s op dst dst srcB 0 (N / s.laneCount) m
    (fun c k j _ _ hkj _ => intra_chunk_disjoint_of_inplace s dst c k j hkj)
    (fun c k j _ hc hkj hj =>
      intra_chunk_disjoint_of_buffer_disjoint s dst srcB N hB c k j (by simpa using hc) hkj hj)]
  simp only [Nat.zero_mul]
  have hsplit := evalScalarBinLoop_add s op dst dst srcB 0
    ((N / s.laneCount) * s.laneCount) (N % s.laneCount) m
  simp only [Nat.zero_add] at hsplit
  rw [← hsplit, trip_decomp s N]

/-- **MAIN THEOREM 3 — Fully In-Place (`dst = srcA = srcB`) Auto-Vectorization Soundness**:
    Self-combining loops `dst[i] = dst[i] op dst[i]` (e.g., doubling or squaring in place)
    across arbitrary `N` are bit-for-bit identical under 128-bit NEON + scalar tail! -/
theorem autoVec_bin_sound_inplace_both (s : NeonShape) (op : NeonBinOp)
    (dst N : Nat) (m : Mem) :
    evalAutoVecBinLoop s op dst dst dst N m =
      evalScalarBinLoop s op dst dst dst 0 N m := by
  unfold evalAutoVecBinLoop evalNeonVecBinLoop
  dsimp only
  rw [neon_vec_bin_loop_eq_scalar s op dst dst dst 0 (N / s.laneCount) m
    (fun c k j _ _ hkj _ => intra_chunk_disjoint_of_inplace s dst c k j hkj)
    (fun c k j _ _ hkj _ => intra_chunk_disjoint_of_inplace s dst c k j hkj)]
  simp only [Nat.zero_mul]
  have hsplit := evalScalarBinLoop_add s op dst dst dst 0
    ((N / s.laneCount) * s.laneCount) (N % s.laneCount) m
  simp only [Nat.zero_add] at hsplit
  rw [← hsplit, trip_decomp s N]

/-- **Frame Theorem for Auto-Vectorized Binary Loop**:
    Every byte outside `[dst, dst + N * s.byteWidth)` is completely untouched by
    `evalAutoVecBinLoop` (including both the 128-bit NEON loop and the scalar tail). -/
theorem autoVec_bin_frame (s : NeonShape) (op : NeonBinOp)
    (dst srcA srcB N : Nat) (m : Mem) (p : Nat)
    (hout : p < dst ∨ dst + N * s.byteWidth ≤ p) :
    evalAutoVecBinLoop s op dst srcA srcB N m p = m p := by
  unfold evalAutoVecBinLoop evalNeonVecBinLoop
  have hdecomp := trip_decomp s N
  have hfp := byte_footprint_decomp s N
  have houtTail : p < dst + (N / s.laneCount * s.laneCount) * s.byteWidth ∨
      dst + (N / s.laneCount * s.laneCount + N % s.laneCount) * s.byteWidth ≤ p := by
    rw [hdecomp]; omega
  rw [evalScalarBinLoop_frame s op dst srcA srcB _ _ _ p houtTail]
  have houtVec : p < dst + 0 * 16 ∨ dst + (0 + N / s.laneCount) * 16 ≤ p := by
    simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add]; omega
  exact evalNeonVecBinLoopAux_frame s op dst srcA srcB 0 (N / s.laneCount) m p houtVec

/-! ### 4.2 Unary Element-Wise Loop (`dst[i] = op(src[i])`) -/

def evalScalarUnaryLoop (s : NeonShape) (op : NeonUnaryOp) (dst src start : Nat) :
    Nat → Mem → Mem
  | 0, m => m
  | count + 1, m =>
    let a := loadLane s m (src + start * s.byteWidth)
    let m1 := storeLane s m (dst + start * s.byteWidth) (evalLaneUnaryOp op a)
    evalScalarUnaryLoop s op dst src (start + 1) count m1

def evalNeonVecUnaryLoopAux (s : NeonShape) (op : NeonUnaryOp) (dst src chunkStart : Nat) :
    Nat → Mem → Mem
  | 0, m => m
  | vecIters + 1, m =>
    let va := loadQ m (src + chunkStart * 16)
    let vr := evalVecUnaryOp s op va
    let m1 := storeQ m (dst + chunkStart * 16) vr
    evalNeonVecUnaryLoopAux s op dst src (chunkStart + 1) vecIters m1

def evalAutoVecUnaryLoop (s : NeonShape) (op : NeonUnaryOp) (dst src N : Nat) (m : Mem) : Mem :=
  let vecIters := N / s.laneCount
  let mVec := evalNeonVecUnaryLoopAux s op dst src 0 vecIters m
  evalScalarUnaryLoop s op dst src (vecIters * s.laneCount) (N % s.laneCount) mVec

theorem evalScalarUnaryLoop_add (s : NeonShape) (op : NeonUnaryOp)
    (dst src start c1 c2 : Nat) (m : Mem) :
    evalScalarUnaryLoop s op dst src start (c1 + c2) m =
      evalScalarUnaryLoop s op dst src (start + c1) c2
        (evalScalarUnaryLoop s op dst src start c1 m) := by
  induction c1 generalizing start m with
  | zero => simp [evalScalarUnaryLoop]
  | succ c1 ih =>
    have hrew : c1 + 1 + c2 = (c1 + c2) + 1 := by omega
    rw [hrew]
    simp only [evalScalarUnaryLoop]
    rw [ih (start + 1)]
    have hidx : start + 1 + c1 = start + (c1 + 1) := by omega
    rw [hidx]

private theorem scalar_unary_chunk_eq_storeLanesSeq (s : NeonShape) (op : NeonUnaryOp)
    (dst src baseElem start count : Nat) (m0 m : Mem)
    (hA : ∀ k, k < count →
      loadLane s m (src + (baseElem + start + k) * s.byteWidth) =
        loadLane s m0 (src + (baseElem + start + k) * s.byteWidth))
    (hNoRead : ∀ k j, k < j → j < count →
      Disjoint (dst + (baseElem + start + k) * s.byteWidth) s.byteWidth
               (src + (baseElem + start + j) * s.byteWidth) s.byteWidth) :
    evalScalarUnaryLoop s op dst src (baseElem + start) count m =
      storeLanesSeq s (dst + baseElem * s.byteWidth)
        (fun i => evalLaneUnaryOp op (loadLane s m0 (src + (baseElem + i) * s.byteWidth)))
        start count m := by
  induction count generalizing start m with
  | zero => rfl
  | succ count ih =>
    simp only [evalScalarUnaryLoop, storeLanesSeq]
    have hA0 := hA 0 (Nat.succ_pos count)
    simp only [Nat.add_zero] at hA0
    rw [hA0]
    have haddr : dst + (baseElem + start) * s.byteWidth =
        dst + baseElem * s.byteWidth + start * s.byteWidth := by
      rw [Nat.add_mul, Nat.add_assoc]
    rw [haddr]
    have hidx : baseElem + start + 1 = baseElem + (start + 1) := by omega
    rw [hidx]
    apply ih (start + 1)
    · intro k hk
      have hdisj := hNoRead 0 (k + 1) (Nat.succ_pos k) (Nat.succ_lt_succ hk)
      simp only [Nat.add_zero] at hdisj
      have h1 : baseElem + (start + 1) + k = baseElem + start + (k + 1) := by omega
      rw [h1, ← haddr, loadLane_storeLane_disjoint s m _ _ _ hdisj]
      exact hA (k + 1) (Nat.succ_lt_succ hk)
    · intro k j hkj hj
      have h1 : baseElem + (start + 1) + k = baseElem + start + (k + 1) := by omega
      have h2 : baseElem + (start + 1) + j = baseElem + start + (j + 1) := by omega
      rw [h1, h2]
      exact hNoRead (k + 1) (j + 1) (Nat.succ_lt_succ hkj) (Nat.succ_lt_succ hj)

private theorem neon_vec_unary_loop_eq_scalar (s : NeonShape) (op : NeonUnaryOp)
    (dst src chunkStart vecIters : Nat) (m : Mem)
    (hNoRead : ∀ c k j, chunkStart ≤ c → c < chunkStart + vecIters → k < j → j < s.laneCount →
      Disjoint (dst + (c * s.laneCount + k) * s.byteWidth) s.byteWidth
               (src + (c * s.laneCount + j) * s.byteWidth) s.byteWidth) :
    evalNeonVecUnaryLoopAux s op dst src chunkStart vecIters m =
      evalScalarUnaryLoop s op dst src (chunkStart * s.laneCount) (vecIters * s.laneCount) m := by
  induction vecIters generalizing chunkStart m with
  | zero => simp [evalNeonVecUnaryLoopAux, evalScalarUnaryLoop]
  | succ vecIters ih =>
    simp only [evalNeonVecUnaryLoopAux]
    have h16 : chunkStart * 16 = (chunkStart * s.laneCount) * s.byteWidth := by
      rw [Nat.mul_assoc, s.laneCount_mul_byteWidth]
    have hstep :
        storeQ m (dst + chunkStart * 16) (evalVecUnaryOp s op (loadQ m (src + chunkStart * 16))) =
        evalScalarUnaryLoop s op dst src (chunkStart * s.laneCount) s.laneCount m := by
      have hsc := scalar_unary_chunk_eq_storeLanesSeq s op dst src (chunkStart * s.laneCount) 0
        s.laneCount m m (by intro k _; rfl)
        (by intro k j hkj hj; simpa using hNoRead chunkStart k j (Nat.le_refl _) (by omega) hkj hj)
      simp only [Nat.add_zero] at hsc
      rw [hsc, ← h16]
      unfold evalVecUnaryOp
      rw [storeQ_packLanes_eq_storeLanesSeq]
      funext p
      rw [storeLanesSeq_spec, storeLanesSeq_spec]
      by_cases hin : dst + chunkStart * 16 + 0 * s.byteWidth ≤ p ∧
          p < dst + chunkStart * 16 + (0 + s.laneCount) * s.byteWidth
      · simp only [ite_eq_left_of_eq_true _ _ (eq_true hin)]
        have hrel : (p - (dst + chunkStart * 16)) / s.byteWidth < s.laneCount := by
          have hlt : p - (dst + chunkStart * 16) < s.laneCount * s.byteWidth := by
            simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add] at hin; omega
          exact (Nat.div_lt_iff_lt_mul s.byteWidth_pos).2 hlt
        rw [getLane_loadQ s m (src + chunkStart * 16) _ hrel]
        have haddr : src + chunkStart * 16 +
            (p - (dst + chunkStart * 16)) / s.byteWidth * s.byteWidth =
            src + (chunkStart * s.laneCount +
              (p - (dst + chunkStart * 16)) / s.byteWidth) * s.byteWidth := by
          rw [h16, Nat.add_mul, Nat.add_assoc]
        rw [haddr]
      · simp only [ite_eq_right_of_eq_false _ _ (eq_false hin)]
    rw [hstep]
    rw [ih (chunkStart + 1) _
      (fun c k j hc1 hc2 hkj hj => hNoRead c k j (by omega) (by omega) hkj hj)]
    have hmul : (vecIters + 1) * s.laneCount = s.laneCount + vecIters * s.laneCount := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [hmul, evalScalarUnaryLoop_add]
    have hstart : chunkStart * s.laneCount + s.laneCount = (chunkStart + 1) * s.laneCount := by
      rw [Nat.succ_mul]
    rw [hstart]

/-- **Unary Disjoint Auto-Vectorization + Scalar Tail Soundness** (`NEG` / `NOT`). -/
theorem autoVec_unary_sound_disjoint (s : NeonShape) (op : NeonUnaryOp)
    (dst src N : Nat) (m : Mem)
    (hdisj : Disjoint dst (N * s.byteWidth) src (N * s.byteWidth)) :
    evalAutoVecUnaryLoop s op dst src N m =
      evalScalarUnaryLoop s op dst src 0 N m := by
  unfold evalAutoVecUnaryLoop
  dsimp only
  rw [neon_vec_unary_loop_eq_scalar s op dst src 0 (N / s.laneCount) m
    (fun c k j _ hc hkj hj =>
      intra_chunk_disjoint_of_buffer_disjoint s dst src N hdisj c k j (by simpa using hc) hkj hj)]
  simp only [Nat.zero_mul]
  have hsplit := evalScalarUnaryLoop_add s op dst src 0
    ((N / s.laneCount) * s.laneCount) (N % s.laneCount) m
  simp only [Nat.zero_add] at hsplit
  rw [← hsplit, trip_decomp s N]

/-- **Unary In-Place Auto-Vectorization + Scalar Tail Soundness** (`dst[i] = op(dst[i])`). -/
theorem autoVec_unary_sound_inplace (s : NeonShape) (op : NeonUnaryOp)
    (dst N : Nat) (m : Mem) :
    evalAutoVecUnaryLoop s op dst dst N m =
      evalScalarUnaryLoop s op dst dst 0 N m := by
  unfold evalAutoVecUnaryLoop
  dsimp only
  rw [neon_vec_unary_loop_eq_scalar s op dst dst 0 (N / s.laneCount) m
    (fun c k j _ _ hkj _ => intra_chunk_disjoint_of_inplace s dst c k j hkj)]
  simp only [Nat.zero_mul]
  have hsplit := evalScalarUnaryLoop_add s op dst dst 0
    ((N / s.laneCount) * s.laneCount) (N % s.laneCount) m
  simp only [Nat.zero_add] at hsplit
  rw [← hsplit, trip_decomp s N]

/-! ### 4.3 Broadcast / Splat (`DUP`) Binary Loop (`dst[i] = src[i] op imm`) -/

def evalScalarBroadcastLoop (s : NeonShape) (op : NeonBinOp) (dst src : Nat)
    (imm : BitVec s.bitWidth) (start : Nat) : Nat → Mem → Mem
  | 0, m => m
  | count + 1, m =>
    let a := loadLane s m (src + start * s.byteWidth)
    let m1 := storeLane s m (dst + start * s.byteWidth) (evalLaneBinOp op a imm)
    evalScalarBroadcastLoop s op dst src imm (start + 1) count m1

def evalNeonVecBroadcastLoopAux (s : NeonShape) (op : NeonBinOp) (dst src : Nat)
    (vImm : Vec128) (chunkStart : Nat) : Nat → Mem → Mem
  | 0, m => m
  | vecIters + 1, m =>
    let va := loadQ m (src + chunkStart * 16)
    let vr := evalVecBinOp s op va vImm
    let m1 := storeQ m (dst + chunkStart * 16) vr
    evalNeonVecBroadcastLoopAux s op dst src vImm (chunkStart + 1) vecIters m1

/-- Broadcast auto-vectorized loop: hoists `DUP` (`dupLane s imm`) outside the 128-bit
    NEON vector loop, followed by the scalar remainder tail. -/
def evalAutoVecBroadcastLoop (s : NeonShape) (op : NeonBinOp) (dst src : Nat)
    (imm : BitVec s.bitWidth) (N : Nat) (m : Mem) : Mem :=
  let vecIters := N / s.laneCount
  let vImm := dupLane s imm
  let mVec := evalNeonVecBroadcastLoopAux s op dst src vImm 0 vecIters m
  evalScalarBroadcastLoop s op dst src imm (vecIters * s.laneCount) (N % s.laneCount) mVec

theorem evalScalarBroadcastLoop_add (s : NeonShape) (op : NeonBinOp)
    (dst src : Nat) (imm : BitVec s.bitWidth) (start c1 c2 : Nat) (m : Mem) :
    evalScalarBroadcastLoop s op dst src imm start (c1 + c2) m =
      evalScalarBroadcastLoop s op dst src imm (start + c1) c2
        (evalScalarBroadcastLoop s op dst src imm start c1 m) := by
  induction c1 generalizing start m with
  | zero => simp [evalScalarBroadcastLoop]
  | succ c1 ih =>
    have hrew : c1 + 1 + c2 = (c1 + c2) + 1 := by omega
    rw [hrew]
    simp only [evalScalarBroadcastLoop]
    rw [ih (start + 1)]
    have hidx : start + 1 + c1 = start + (c1 + 1) := by omega
    rw [hidx]

private theorem scalar_broadcast_chunk_eq_storeLanesSeq (s : NeonShape) (op : NeonBinOp)
    (dst src : Nat) (imm : BitVec s.bitWidth) (baseElem start count : Nat) (m0 m : Mem)
    (hA : ∀ k, k < count →
      loadLane s m (src + (baseElem + start + k) * s.byteWidth) =
        loadLane s m0 (src + (baseElem + start + k) * s.byteWidth))
    (hNoRead : ∀ k j, k < j → j < count →
      Disjoint (dst + (baseElem + start + k) * s.byteWidth) s.byteWidth
               (src + (baseElem + start + j) * s.byteWidth) s.byteWidth) :
    evalScalarBroadcastLoop s op dst src imm (baseElem + start) count m =
      storeLanesSeq s (dst + baseElem * s.byteWidth)
        (fun i => evalLaneBinOp op (loadLane s m0 (src + (baseElem + i) * s.byteWidth)) imm)
        start count m := by
  induction count generalizing start m with
  | zero => rfl
  | succ count ih =>
    simp only [evalScalarBroadcastLoop, storeLanesSeq]
    have hA0 := hA 0 (Nat.succ_pos count)
    simp only [Nat.add_zero] at hA0
    rw [hA0]
    have haddr : dst + (baseElem + start) * s.byteWidth =
        dst + baseElem * s.byteWidth + start * s.byteWidth := by
      rw [Nat.add_mul, Nat.add_assoc]
    rw [haddr]
    have hidx : baseElem + start + 1 = baseElem + (start + 1) := by omega
    rw [hidx]
    apply ih (start + 1)
    · intro k hk
      have hdisj := hNoRead 0 (k + 1) (Nat.succ_pos k) (Nat.succ_lt_succ hk)
      simp only [Nat.add_zero] at hdisj
      have h1 : baseElem + (start + 1) + k = baseElem + start + (k + 1) := by omega
      rw [h1, ← haddr, loadLane_storeLane_disjoint s m _ _ _ hdisj]
      exact hA (k + 1) (Nat.succ_lt_succ hk)
    · intro k j hkj hj
      have h1 : baseElem + (start + 1) + k = baseElem + start + (k + 1) := by omega
      have h2 : baseElem + (start + 1) + j = baseElem + start + (j + 1) := by omega
      rw [h1, h2]
      exact hNoRead (k + 1) (j + 1) (Nat.succ_lt_succ hkj) (Nat.succ_lt_succ hj)

private theorem neon_vec_broadcast_loop_eq_scalar (s : NeonShape) (op : NeonBinOp)
    (dst src : Nat) (imm : BitVec s.bitWidth) (chunkStart vecIters : Nat) (m : Mem)
    (hNoRead : ∀ c k j, chunkStart ≤ c → c < chunkStart + vecIters → k < j → j < s.laneCount →
      Disjoint (dst + (c * s.laneCount + k) * s.byteWidth) s.byteWidth
               (src + (c * s.laneCount + j) * s.byteWidth) s.byteWidth) :
    evalNeonVecBroadcastLoopAux s op dst src (dupLane s imm) chunkStart vecIters m =
      evalScalarBroadcastLoop s op dst src imm
        (chunkStart * s.laneCount) (vecIters * s.laneCount) m := by
  induction vecIters generalizing chunkStart m with
  | zero => simp [evalNeonVecBroadcastLoopAux, evalScalarBroadcastLoop]
  | succ vecIters ih =>
    simp only [evalNeonVecBroadcastLoopAux]
    have h16 : chunkStart * 16 = (chunkStart * s.laneCount) * s.byteWidth := by
      rw [Nat.mul_assoc, s.laneCount_mul_byteWidth]
    have hstep :
        storeQ m (dst + chunkStart * 16)
          (evalVecBinOp s op (loadQ m (src + chunkStart * 16)) (dupLane s imm)) =
        evalScalarBroadcastLoop s op dst src imm (chunkStart * s.laneCount) s.laneCount m := by
      have hsc := scalar_broadcast_chunk_eq_storeLanesSeq s op dst src imm
        (chunkStart * s.laneCount) 0 s.laneCount m m (by intro k _; rfl)
        (by intro k j hkj hj; simpa using hNoRead chunkStart k j (Nat.le_refl _) (by omega) hkj hj)
      simp only [Nat.add_zero] at hsc
      rw [hsc, ← h16]
      unfold evalVecBinOp
      rw [storeQ_packLanes_eq_storeLanesSeq]
      funext p
      rw [storeLanesSeq_spec, storeLanesSeq_spec]
      by_cases hin : dst + chunkStart * 16 + 0 * s.byteWidth ≤ p ∧
          p < dst + chunkStart * 16 + (0 + s.laneCount) * s.byteWidth
      · simp only [ite_eq_left_of_eq_true _ _ (eq_true hin)]
        have hrel : (p - (dst + chunkStart * 16)) / s.byteWidth < s.laneCount := by
          have hlt : p - (dst + chunkStart * 16) < s.laneCount * s.byteWidth := by
            simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add] at hin; omega
          exact (Nat.div_lt_iff_lt_mul s.byteWidth_pos).2 hlt
        rw [getLane_loadQ s m (src + chunkStart * 16) _ hrel]
        rw [getLane_dupLane s imm _ hrel]
        have haddr : src + chunkStart * 16 +
            (p - (dst + chunkStart * 16)) / s.byteWidth * s.byteWidth =
            src + (chunkStart * s.laneCount +
              (p - (dst + chunkStart * 16)) / s.byteWidth) * s.byteWidth := by
          rw [h16, Nat.add_mul, Nat.add_assoc]
        rw [haddr]
      · simp only [ite_eq_right_of_eq_false _ _ (eq_false hin)]
    rw [hstep]
    rw [ih (chunkStart + 1) _
      (fun c k j hc1 hc2 hkj hj => hNoRead c k j (by omega) (by omega) hkj hj)]
    have hmul : (vecIters + 1) * s.laneCount = s.laneCount + vecIters * s.laneCount := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [hmul, evalScalarBroadcastLoop_add]
    have hstart : chunkStart * s.laneCount + s.laneCount = (chunkStart + 1) * s.laneCount := by
      rw [Nat.succ_mul]
    rw [hstart]

/-- **Broadcast (`DUP`) Auto-Vectorization + Scalar Tail Soundness** (disjoint `dst`/`src`). -/
theorem autoVec_broadcast_sound_disjoint (s : NeonShape) (op : NeonBinOp)
    (dst src : Nat) (imm : BitVec s.bitWidth) (N : Nat) (m : Mem)
    (hdisj : Disjoint dst (N * s.byteWidth) src (N * s.byteWidth)) :
    evalAutoVecBroadcastLoop s op dst src imm N m =
      evalScalarBroadcastLoop s op dst src imm 0 N m := by
  unfold evalAutoVecBroadcastLoop
  dsimp only
  rw [neon_vec_broadcast_loop_eq_scalar s op dst src imm 0 (N / s.laneCount) m
    (fun c k j _ hc hkj hj =>
      intra_chunk_disjoint_of_buffer_disjoint s dst src N hdisj c k j (by simpa using hc) hkj hj)]
  simp only [Nat.zero_mul]
  have hsplit := evalScalarBroadcastLoop_add s op dst src imm 0
    ((N / s.laneCount) * s.laneCount) (N % s.laneCount) m
  simp only [Nat.zero_add] at hsplit
  rw [← hsplit, trip_decomp s N]

/-- **Broadcast (`DUP`) In-Place Auto-Vectorization + Scalar Tail Soundness** (`dst[i] = dst[i] op imm`). -/
theorem autoVec_broadcast_sound_inplace (s : NeonShape) (op : NeonBinOp)
    (dst : Nat) (imm : BitVec s.bitWidth) (N : Nat) (m : Mem) :
    evalAutoVecBroadcastLoop s op dst dst imm N m =
      evalScalarBroadcastLoop s op dst dst imm 0 N m := by
  unfold evalAutoVecBroadcastLoop
  dsimp only
  rw [neon_vec_broadcast_loop_eq_scalar s op dst dst imm 0 (N / s.laneCount) m
    (fun c k j _ _ hkj _ => intra_chunk_disjoint_of_inplace s dst c k j hkj)]
  simp only [Nat.zero_mul]
  have hsplit := evalScalarBroadcastLoop_add s op dst dst imm 0
    ((N / s.laneCount) * s.laneCount) (N % s.laneCount) m
  simp only [Nat.zero_add] at hsplit
  rw [← hsplit, trip_decomp s N]

/-! ### 4.4 Ternary `MLA`/`MLS` Accumulate Loop (`dst[i] = dst[i] ± srcA[i] * srcB[i]`) -/

def evalScalarTernaryLoop (s : NeonShape) (op : NeonTernaryOp) (dst srcA srcB start : Nat) :
    Nat → Mem → Mem
  | 0, m => m
  | count + 1, m =>
    let acc := loadLane s m (dst + start * s.byteWidth)
    let a := loadLane s m (srcA + start * s.byteWidth)
    let b := loadLane s m (srcB + start * s.byteWidth)
    let m1 := storeLane s m (dst + start * s.byteWidth) (evalLaneTernaryOp op acc a b)
    evalScalarTernaryLoop s op dst srcA srcB (start + 1) count m1

def evalNeonVecTernaryLoopAux (s : NeonShape) (op : NeonTernaryOp)
    (dst srcA srcB chunkStart : Nat) : Nat → Mem → Mem
  | 0, m => m
  | vecIters + 1, m =>
    let vacc := loadQ m (dst + chunkStart * 16)
    let va := loadQ m (srcA + chunkStart * 16)
    let vb := loadQ m (srcB + chunkStart * 16)
    let vr := evalVecTernaryOp s op vacc va vb
    let m1 := storeQ m (dst + chunkStart * 16) vr
    evalNeonVecTernaryLoopAux s op dst srcA srcB (chunkStart + 1) vecIters m1

def evalAutoVecTernaryLoop (s : NeonShape) (op : NeonTernaryOp)
    (dst srcA srcB N : Nat) (m : Mem) : Mem :=
  let vecIters := N / s.laneCount
  let mVec := evalNeonVecTernaryLoopAux s op dst srcA srcB 0 vecIters m
  evalScalarTernaryLoop s op dst srcA srcB (vecIters * s.laneCount) (N % s.laneCount) mVec

theorem evalScalarTernaryLoop_add (s : NeonShape) (op : NeonTernaryOp)
    (dst srcA srcB start c1 c2 : Nat) (m : Mem) :
    evalScalarTernaryLoop s op dst srcA srcB start (c1 + c2) m =
      evalScalarTernaryLoop s op dst srcA srcB (start + c1) c2
        (evalScalarTernaryLoop s op dst srcA srcB start c1 m) := by
  induction c1 generalizing start m with
  | zero => simp [evalScalarTernaryLoop]
  | succ c1 ih =>
    have hrew : c1 + 1 + c2 = (c1 + c2) + 1 := by omega
    rw [hrew]
    simp only [evalScalarTernaryLoop]
    rw [ih (start + 1)]
    have hidx : start + 1 + c1 = start + (c1 + 1) := by omega
    rw [hidx]

private theorem scalar_ternary_chunk_eq_storeLanesSeq (s : NeonShape) (op : NeonTernaryOp)
    (dst srcA srcB baseElem start count : Nat) (m0 m : Mem)
    (hAcc : ∀ k, k < count →
      loadLane s m (dst + (baseElem + start + k) * s.byteWidth) =
        loadLane s m0 (dst + (baseElem + start + k) * s.byteWidth))
    (hA : ∀ k, k < count →
      loadLane s m (srcA + (baseElem + start + k) * s.byteWidth) =
        loadLane s m0 (srcA + (baseElem + start + k) * s.byteWidth))
    (hB : ∀ k, k < count →
      loadLane s m (srcB + (baseElem + start + k) * s.byteWidth) =
        loadLane s m0 (srcB + (baseElem + start + k) * s.byteWidth))
    (hNoReadA : ∀ k j, k < j → j < count →
      Disjoint (dst + (baseElem + start + k) * s.byteWidth) s.byteWidth
               (srcA + (baseElem + start + j) * s.byteWidth) s.byteWidth)
    (hNoReadB : ∀ k j, k < j → j < count →
      Disjoint (dst + (baseElem + start + k) * s.byteWidth) s.byteWidth
               (srcB + (baseElem + start + j) * s.byteWidth) s.byteWidth) :
    evalScalarTernaryLoop s op dst srcA srcB (baseElem + start) count m =
      storeLanesSeq s (dst + baseElem * s.byteWidth)
        (fun i => evalLaneTernaryOp op
          (loadLane s m0 (dst + (baseElem + i) * s.byteWidth))
          (loadLane s m0 (srcA + (baseElem + i) * s.byteWidth))
          (loadLane s m0 (srcB + (baseElem + i) * s.byteWidth)))
        start count m := by
  induction count generalizing start m with
  | zero => rfl
  | succ count ih =>
    simp only [evalScalarTernaryLoop, storeLanesSeq]
    have hAcc0 := hAcc 0 (Nat.succ_pos count)
    have hA0 := hA 0 (Nat.succ_pos count)
    have hB0 := hB 0 (Nat.succ_pos count)
    simp only [Nat.add_zero] at hAcc0 hA0 hB0
    rw [hAcc0, hA0, hB0]
    have haddr : dst + (baseElem + start) * s.byteWidth =
        dst + baseElem * s.byteWidth + start * s.byteWidth := by
      rw [Nat.add_mul, Nat.add_assoc]
    rw [haddr]
    have hidx : baseElem + start + 1 = baseElem + (start + 1) := by omega
    rw [hidx]
    apply ih (start + 1)
    · intro k hk
      have hdisj : Disjoint (dst + (baseElem + start) * s.byteWidth) s.byteWidth
          (dst + (baseElem + start + (k + 1)) * s.byteWidth) s.byteWidth := by
        apply Or.inl
        have h1 : (baseElem + start) * s.byteWidth + s.byteWidth =
            (baseElem + start + 1) * s.byteWidth := by rw [Nat.succ_mul]
        have h2 : (baseElem + start + 1) * s.byteWidth ≤
            (baseElem + start + (k + 1)) * s.byteWidth :=
          Nat.mul_le_mul_right s.byteWidth (by omega)
        omega
      have h1 : baseElem + (start + 1) + k = baseElem + start + (k + 1) := by omega
      rw [h1, ← haddr, loadLane_storeLane_disjoint s m _ _ _ hdisj]
      exact hAcc (k + 1) (Nat.succ_lt_succ hk)
    · intro k hk
      have hdisj := hNoReadA 0 (k + 1) (Nat.succ_pos k) (Nat.succ_lt_succ hk)
      simp only [Nat.add_zero] at hdisj
      have h1 : baseElem + (start + 1) + k = baseElem + start + (k + 1) := by omega
      rw [h1, ← haddr, loadLane_storeLane_disjoint s m _ _ _ hdisj]
      exact hA (k + 1) (Nat.succ_lt_succ hk)
    · intro k hk
      have hdisj := hNoReadB 0 (k + 1) (Nat.succ_pos k) (Nat.succ_lt_succ hk)
      simp only [Nat.add_zero] at hdisj
      have h1 : baseElem + (start + 1) + k = baseElem + start + (k + 1) := by omega
      rw [h1, ← haddr, loadLane_storeLane_disjoint s m _ _ _ hdisj]
      exact hB (k + 1) (Nat.succ_lt_succ hk)
    · intro k j hkj hj
      have h1 : baseElem + (start + 1) + k = baseElem + start + (k + 1) := by omega
      have h2 : baseElem + (start + 1) + j = baseElem + start + (j + 1) := by omega
      rw [h1, h2]
      exact hNoReadA (k + 1) (j + 1) (Nat.succ_lt_succ hkj) (Nat.succ_lt_succ hj)
    · intro k j hkj hj
      have h1 : baseElem + (start + 1) + k = baseElem + start + (k + 1) := by omega
      have h2 : baseElem + (start + 1) + j = baseElem + start + (j + 1) := by omega
      rw [h1, h2]
      exact hNoReadB (k + 1) (j + 1) (Nat.succ_lt_succ hkj) (Nat.succ_lt_succ hj)

private theorem neon_vec_ternary_loop_eq_scalar (s : NeonShape) (op : NeonTernaryOp)
    (dst srcA srcB chunkStart vecIters : Nat) (m : Mem)
    (hNoReadA : ∀ c k j, chunkStart ≤ c → c < chunkStart + vecIters → k < j → j < s.laneCount →
      Disjoint (dst + (c * s.laneCount + k) * s.byteWidth) s.byteWidth
               (srcA + (c * s.laneCount + j) * s.byteWidth) s.byteWidth)
    (hNoReadB : ∀ c k j, chunkStart ≤ c → c < chunkStart + vecIters → k < j → j < s.laneCount →
      Disjoint (dst + (c * s.laneCount + k) * s.byteWidth) s.byteWidth
               (srcB + (c * s.laneCount + j) * s.byteWidth) s.byteWidth) :
    evalNeonVecTernaryLoopAux s op dst srcA srcB chunkStart vecIters m =
      evalScalarTernaryLoop s op dst srcA srcB
        (chunkStart * s.laneCount) (vecIters * s.laneCount) m := by
  induction vecIters generalizing chunkStart m with
  | zero => simp [evalNeonVecTernaryLoopAux, evalScalarTernaryLoop]
  | succ vecIters ih =>
    simp only [evalNeonVecTernaryLoopAux]
    have h16 : chunkStart * 16 = (chunkStart * s.laneCount) * s.byteWidth := by
      rw [Nat.mul_assoc, s.laneCount_mul_byteWidth]
    have hstep :
        storeQ m (dst + chunkStart * 16)
          (evalVecTernaryOp s op (loadQ m (dst + chunkStart * 16))
            (loadQ m (srcA + chunkStart * 16)) (loadQ m (srcB + chunkStart * 16))) =
        evalScalarTernaryLoop s op dst srcA srcB (chunkStart * s.laneCount) s.laneCount m := by
      have hsc := scalar_ternary_chunk_eq_storeLanesSeq s op dst srcA srcB
        (chunkStart * s.laneCount) 0 s.laneCount m m
        (by intro k _; rfl) (by intro k _; rfl) (by intro k _; rfl)
        (by intro k j hkj hj; simpa using hNoReadA chunkStart k j (Nat.le_refl _) (by omega) hkj hj)
        (by intro k j hkj hj; simpa using hNoReadB chunkStart k j (Nat.le_refl _) (by omega) hkj hj)
      simp only [Nat.add_zero] at hsc
      rw [hsc, ← h16]
      unfold evalVecTernaryOp
      rw [storeQ_packLanes_eq_storeLanesSeq]
      funext p
      rw [storeLanesSeq_spec, storeLanesSeq_spec]
      by_cases hin : dst + chunkStart * 16 + 0 * s.byteWidth ≤ p ∧
          p < dst + chunkStart * 16 + (0 + s.laneCount) * s.byteWidth
      · simp only [ite_eq_left_of_eq_true _ _ (eq_true hin)]
        have hrel : (p - (dst + chunkStart * 16)) / s.byteWidth < s.laneCount := by
          have hlt : p - (dst + chunkStart * 16) < s.laneCount * s.byteWidth := by
            simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add] at hin; omega
          exact (Nat.div_lt_iff_lt_mul s.byteWidth_pos).2 hlt
        rw [getLane_loadQ s m (dst + chunkStart * 16) _ hrel]
        rw [getLane_loadQ s m (srcA + chunkStart * 16) _ hrel]
        rw [getLane_loadQ s m (srcB + chunkStart * 16) _ hrel]
        have haddrD : dst + chunkStart * 16 +
            (p - (dst + chunkStart * 16)) / s.byteWidth * s.byteWidth =
            dst + (chunkStart * s.laneCount +
              (p - (dst + chunkStart * 16)) / s.byteWidth) * s.byteWidth := by
          rw [h16, Nat.add_mul, Nat.add_assoc]
        have haddrA : srcA + chunkStart * 16 +
            (p - (dst + chunkStart * 16)) / s.byteWidth * s.byteWidth =
            srcA + (chunkStart * s.laneCount +
              (p - (dst + chunkStart * 16)) / s.byteWidth) * s.byteWidth := by
          rw [h16, Nat.add_mul, Nat.add_assoc]
        have haddrB : srcB + chunkStart * 16 +
            (p - (dst + chunkStart * 16)) / s.byteWidth * s.byteWidth =
            srcB + (chunkStart * s.laneCount +
              (p - (dst + chunkStart * 16)) / s.byteWidth) * s.byteWidth := by
          rw [h16, Nat.add_mul, Nat.add_assoc]
        rw [haddrD, haddrA, haddrB]
      · simp only [ite_eq_right_of_eq_false _ _ (eq_false hin)]
    rw [hstep]
    rw [ih (chunkStart + 1) _
      (fun c k j hc1 hc2 hkj hj => hNoReadA c k j (by omega) (by omega) hkj hj)
      (fun c k j hc1 hc2 hkj hj => hNoReadB c k j (by omega) (by omega) hkj hj)]
    have hmul : (vecIters + 1) * s.laneCount = s.laneCount + vecIters * s.laneCount := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [hmul, evalScalarTernaryLoop_add]
    have hstart : chunkStart * s.laneCount + s.laneCount = (chunkStart + 1) * s.laneCount := by
      rw [Nat.succ_mul]
    rw [hstart]

/-- **Ternary `MLA`/`MLS` Auto-Vectorization + Scalar Tail Soundness**:
    `dst[i] = dst[i] ± srcA[i] * srcB[i]` across arbitrary `N` when `dst` is disjoint from
    `srcA` and `srcB`. -/
theorem autoVec_ternary_mla_sound_disjoint (s : NeonShape) (op : NeonTernaryOp)
    (dst srcA srcB N : Nat) (m : Mem)
    (hA : Disjoint dst (N * s.byteWidth) srcA (N * s.byteWidth))
    (hB : Disjoint dst (N * s.byteWidth) srcB (N * s.byteWidth)) :
    evalAutoVecTernaryLoop s op dst srcA srcB N m =
      evalScalarTernaryLoop s op dst srcA srcB 0 N m := by
  unfold evalAutoVecTernaryLoop
  dsimp only
  rw [neon_vec_ternary_loop_eq_scalar s op dst srcA srcB 0 (N / s.laneCount) m
    (fun c k j _ hc hkj hj =>
      intra_chunk_disjoint_of_buffer_disjoint s dst srcA N hA c k j (by simpa using hc) hkj hj)
    (fun c k j _ hc hkj hj =>
      intra_chunk_disjoint_of_buffer_disjoint s dst srcB N hB c k j (by simpa using hc) hkj hj)]
  simp only [Nat.zero_mul]
  have hsplit := evalScalarTernaryLoop_add s op dst srcA srcB 0
    ((N / s.laneCount) * s.laneCount) (N % s.laneCount) m
  simp only [Nat.zero_add] at hsplit
  rw [← hsplit, trip_decomp s N]

/-! ============================================================================
    Part 5: Executable Auto-Vectorization Legality Gate (`canAutoVecNeon128`)
    ============================================================================ -/

/-- Configuration inspected by the compiler's 128-bit NEON auto-vectorizer legality gate. -/
structure NeonAutoVecConfig where
  shape          : NeonShape
  op             : NeonBinOp
  dst            : Nat
  srcA           : Nat
  srcB           : Nat
  tripCount      : Nat
  strideElems    : Nat
  hasLoopDep     : Bool
  hasNeonFeature : Bool
  deriving DecidableEq, Repr

/-- Executable alias safety check: each source buffer is either disjoint from `dst`
    over `[0, tripCount * byteWidth)` or identical to `dst` (exact in-place). -/
def aliasSafeB (dst src lenBytes : Nat) : Bool :=
  decide (dst = src) || disjointB dst lenBytes src lenBytes

/-- Executable 128-bit NEON auto-vectorization legality gate. -/
def canAutoVecNeon128 (cfg : NeonAutoVecConfig) : Bool :=
  cfg.hasNeonFeature &&
  decide (cfg.strideElems = 1) &&
  !cfg.hasLoopDep &&
  aliasSafeB cfg.dst cfg.srcA (cfg.tripCount * cfg.shape.byteWidth) &&
  aliasSafeB cfg.dst cfg.srcB (cfg.tripCount * cfg.shape.byteWidth)

/-- **MAIN THEOREM 4 — End-to-End Legality Gate Soundness**:
    Whenever `canAutoVecNeon128 cfg = true`, the auto-vectorized 128-bit NEON loop with
    scalar remainder tail is guaranteed to agree bit-for-bit with the scalar reference loop
    across all memory bytes and arbitrary `cfg.tripCount`. -/
theorem canAutoVecNeon128_sound (cfg : NeonAutoVecConfig) (m : Mem)
    (hok : canAutoVecNeon128 cfg = true) :
    evalAutoVecBinLoop cfg.shape cfg.op cfg.dst cfg.srcA cfg.srcB cfg.tripCount m =
      evalScalarBinLoop cfg.shape cfg.op cfg.dst cfg.srcA cfg.srcB 0 cfg.tripCount m := by
  unfold canAutoVecNeon128 aliasSafeB at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨_, _⟩, _⟩, hA⟩, hB⟩
  rcases hA with hAeq | hAdisj
  · rcases hB with hBeq | hBdisj
    · rw [← hAeq, ← hBeq]
      exact autoVec_bin_sound_inplace_both cfg.shape cfg.op cfg.dst cfg.tripCount m
    · rw [← hAeq]
      exact autoVec_bin_sound_inplace_left cfg.shape cfg.op cfg.dst cfg.srcB cfg.tripCount m
        (disjoint_of_disjointB hBdisj)
  · rcases hB with hBeq | hBdisj
    · -- `dst` disjoint from `srcA`, and `dst = srcB` (in-place right)
      rw [← hBeq]
      unfold evalAutoVecBinLoop evalNeonVecBinLoop
      dsimp only
      rw [neon_vec_bin_loop_eq_scalar cfg.shape cfg.op cfg.dst cfg.srcA cfg.dst 0
        (cfg.tripCount / cfg.shape.laneCount) m
        (fun c k j _ hc hkj hj =>
          intra_chunk_disjoint_of_buffer_disjoint cfg.shape cfg.dst cfg.srcA cfg.tripCount
            (disjoint_of_disjointB hAdisj) c k j (by simpa using hc) hkj hj)
        (fun c k j _ _ hkj _ => intra_chunk_disjoint_of_inplace cfg.shape cfg.dst c k j hkj)]
      simp only [Nat.zero_mul]
      have hsplit := evalScalarBinLoop_add cfg.shape cfg.op cfg.dst cfg.srcA cfg.dst 0
        ((cfg.tripCount / cfg.shape.laneCount) * cfg.shape.laneCount)
        (cfg.tripCount % cfg.shape.laneCount) m
      simp only [Nat.zero_add] at hsplit
      rw [← hsplit, trip_decomp cfg.shape cfg.tripCount]
    · exact autoVec_bin_sound_disjoint cfg.shape cfg.op cfg.dst cfg.srcA cfg.srcB cfg.tripCount m
        (disjoint_of_disjointB hAdisj) (disjoint_of_disjointB hBdisj)

/-! ============================================================================
    Part 6: Concrete Negative-Control Refutation Theorems (`¬ ...`)
    ============================================================================ -/

/-- Buggy variant 1: omits the scalar remainder tail (runs only `N / L` NEON iterations). -/
def buggyDropTail (s : NeonShape) (op : NeonBinOp) (dst srcA srcB N : Nat) (m : Mem) : Mem :=
  evalNeonVecBinLoop s op dst srcA srcB (N / s.laneCount) m

/-- Negative Control 1: Dropping the scalar remainder tail is UNSOUND for non-multiple `N`
    (`4S` with `N = 5` leaves element 4 unwritten). -/
theorem neg_ctrl_dropped_tail_unsound :
    ¬ (∀ (m : Mem),
        loadLane .s4 (buggyDropTail .s4 .add 0 64 128 5 m) 16 =
          loadLane .s4 (evalScalarBinLoop .s4 .add 0 64 128 0 5 m) 16) := by
  intro h
  let m0 : Mem := fun _ => 0#8
  let m1 := storeLane .s4 (storeLane .s4 m0 80 7#32) 144 5#32
  have h1 := h m1
  have hne : loadLane .s4 (buggyDropTail .s4 .add 0 64 128 5 m1) 16 ≠
      loadLane .s4 (evalScalarBinLoop .s4 .add 0 64 128 0 5 m1) 16 := by
    decide
  exact hne h1

/-- Buggy variant 2: advances vector chunk pointers by 8 bytes instead of 16 bytes. -/
def buggyWrongStrideAux (s : NeonShape) (op : NeonBinOp) (dst srcA srcB chunkStart : Nat) :
    Nat → Mem → Mem
  | 0, m => m
  | k + 1, m =>
    let va := loadQ m (srcA + chunkStart * 8)
    let vb := loadQ m (srcB + chunkStart * 8)
    let m1 := storeQ m (dst + chunkStart * 8) (evalVecBinOp s op va vb)
    buggyWrongStrideAux s op dst srcA srcB (chunkStart + 1) k m1

/-- Negative Control 2: Stepping a 128-bit NEON loop by 8 bytes instead of 16 bytes is UNSOUND
    (overwrites lanes 2..3 of chunk 0 and leaves chunk 1's upper half untouched). -/
theorem neg_ctrl_wrong_stride_unsound :
    ¬ (∀ (m : Mem),
        loadLane .s4 (buggyWrongStrideAux .s4 .add 0 64 128 0 2 m) 24 =
          loadLane .s4 (evalScalarBinLoop .s4 .add 0 64 128 0 8 m) 24) := by
  intro h
  let m0 : Mem := fun _ => 0#8
  let m1 := storeLane .s4 (storeLane .s4 m0 88 10#32) 152 20#32
  have h1 := h m1
  have hne : loadLane .s4 (buggyWrongStrideAux .s4 .add 0 64 128 0 2 m1) 24 ≠
      loadLane .s4 (evalScalarBinLoop .s4 .add 0 64 128 0 8 m1) 24 := by
    decide
  exact hne h1

/-- Negative Control 3: Partial forward-shifted overlap (`dst = srcA + 4`, representing
    loop-carried recurrence `a[i+1] = a[i] + b[i]`) is UNSOUND to vectorize with 128-bit NEON,
    and is rejected by `canAutoVecNeon128`. -/
theorem neg_ctrl_forward_overlap_alias_unsound :
    ¬ (∀ (m : Mem),
        loadLane .s4 (evalAutoVecBinLoop .s4 .add 4 0 64 4 m) 8 =
          loadLane .s4 (evalScalarBinLoop .s4 .add 4 0 64 0 4 m) 8) := by
  intro h
  let m0 : Mem := fun _ => 0#8
  let m1 := storeLane .s4 (storeLane .s4 (storeLane .s4 m0 0 1#32) 64 10#32) 68 10#32
  have h1 := h m1
  have hne : loadLane .s4 (evalAutoVecBinLoop .s4 .add 4 0 64 4 m1) 8 ≠
      loadLane .s4 (evalScalarBinLoop .s4 .add 4 0 64 0 4 m1) 8 := by
    decide
  exact hne h1

/-- Negative Control 4: Using 64-bit `ADD.2D` (`d2`) to vectorize a 32-bit `ADD.4S` (`s4`)
    loop is UNSOUND because lane 0 wraparound (`0xFFFFFFFF + 1`) bleeds a carry bit into lane 1! -/
theorem neg_ctrl_wrong_lane_width_carry_bleed_unsound :
    ¬ (∀ (m : Mem),
        loadLane .s4 (evalAutoVecBinLoop .d2 .add 0 64 128 2 m) 4 =
          loadLane .s4 (evalScalarBinLoop .s4 .add 0 64 128 0 4 m) 4) := by
  intro h
  let m0 : Mem := fun _ => 0#8
  let m1 := storeLane .s4 (storeLane .s4 m0 64 (BitVec.ofNat 32 0xFFFFFFFF)) 128 1#32
  have h1 := h m1
  have hne : loadLane .s4 (evalAutoVecBinLoop .d2 .add 0 64 128 2 m1) 4 ≠
      loadLane .s4 (evalScalarBinLoop .s4 .add 0 64 128 0 4 m1) 4 := by
    decide
  exact hne h1

/-- Buggy variant 5: starts the scalar remainder tail at `vecIters * L + 1` (off-by-one). -/
def buggyOffByOneTail (s : NeonShape) (op : NeonBinOp) (dst srcA srcB N : Nat) (m : Mem) : Mem :=
  let vecIters := N / s.laneCount
  let mVec := evalNeonVecBinLoop s op dst srcA srcB vecIters m
  evalScalarBinLoop s op dst srcA srcB (vecIters * s.laneCount + 1) (N % s.laneCount) mVec

/-- Negative Control 5: Off-by-one scalar tail start index leaves the first tail element
    unwritten and overruns by one lane past `N`. -/
theorem neg_ctrl_off_by_one_tail_start_unsound :
    ¬ (∀ (m : Mem),
        loadLane .d2 (buggyOffByOneTail .d2 .add 0 64 128 3 m) 16 =
          loadLane .d2 (evalScalarBinLoop .d2 .add 0 64 128 0 3 m) 16) := by
  intro h
  let m0 : Mem := fun _ => 0#8
  let m1 := storeLane .d2 (storeLane .d2 m0 80 42#64) 144 99#64
  have h1 := h m1
  have hne : loadLane .d2 (buggyOffByOneTail .d2 .add 0 64 128 3 m1) 16 ≠
      loadLane .d2 (evalScalarBinLoop .d2 .add 0 64 128 0 3 m1) 16 := by
    decide
  exact hne h1

/-- Buggy variant 6: rounds up vector iterations to `(N + L - 1) / L` without a scalar tail,
    over-storing past `dst + N * B`. -/
def buggyOverstoreNoTail (s : NeonShape) (op : NeonBinOp) (dst srcA srcB N : Nat) (m : Mem) :
    Mem :=
  evalNeonVecBinLoop s op dst srcA srcB ((N + s.laneCount - 1) / s.laneCount) m

/-- Negative Control 6: Over-storing a full 128-bit vector for a partial tail clobbers
    guard bytes beyond `dst + N * s.byteWidth`. -/
theorem neg_ctrl_overstore_no_tail_corrupts_guard_unsound :
    ¬ (∀ (m : Mem),
        buggyOverstoreNoTail .s4 .add 0 64 128 5 m 20 =
          evalScalarBinLoop .s4 .add 0 64 128 0 5 m 20) := by
  intro h
  let m0 : Mem := fun p => if p = 20 then 0xAA#8 else 0#8
  have h1 := h m0
  have hne : buggyOverstoreNoTail .s4 .add 0 64 128 5 m0 20 ≠
      evalScalarBinLoop .s4 .add 0 64 128 0 5 m0 20 := by
    decide
  exact hne h1

/-! ============================================================================
    Part 7: Kernel-Checked Executable Positive Witnesses (`rfl` / `decide`)
    ============================================================================ -/

/-- Witness 1: `4S` (4 x 32-bit) `ADD` with `N = 5` (1 vector iter + 1 scalar tail),
    including `0xFFFFFFFF + 1 = 0` wraparound with zero carry bleed into lane 1. -/
theorem witness_4s_add_n5_exact :
    let m0 : Mem := fun _ => 0#8
    let m1 := storeLane .s4 (storeLane .s4 (storeLane .s4 m0
      64 (BitVec.ofNat 32 0xFFFFFFFF)) 68 10#32) 80 100#32
    let m2 := storeLane .s4 (storeLane .s4 (storeLane .s4 m1
      128 1#32) 132 20#32) 144 23#32
    let mVec := evalAutoVecBinLoop .s4 .add 0 64 128 5 m2
    let mSca := evalScalarBinLoop .s4 .add 0 64 128 0 5 m2
    loadLane .s4 mVec 0 = 0#32 ∧
    loadLane .s4 mVec 4 = 30#32 ∧
    loadLane .s4 mVec 16 = 123#32 ∧
    loadLane .s4 mVec 0 = loadLane .s4 mSca 0 ∧
    loadLane .s4 mVec 4 = loadLane .s4 mSca 4 ∧
    loadLane .s4 mVec 16 = loadLane .s4 mSca 16 := by
  dsimp only
  repeat (first | constructor | rfl)

/-- Witness 2: `2D` (2 x 64-bit) `SUB` with `N = 3` (1 vector iter + 1 scalar tail),
    matching the scalar loop bit-for-bit across all 3 lanes. -/
theorem witness_2d_sub_n3_exact :
    let m0 : Mem := fun _ => 0#8
    let m1 := storeLane .d2 (storeLane .d2 (storeLane .d2 m0 64 100#64) 72 5#64) 80 999#64
    let m2 := storeLane .d2 (storeLane .d2 (storeLane .d2 m1 128 37#64) 136 10#64) 144 99#64
    let mVec := evalAutoVecBinLoop .d2 .sub 0 64 128 3 m2
    let mSca := evalScalarBinLoop .d2 .sub 0 64 128 0 3 m2
    loadLane .d2 mVec 0 = 63#64 ∧
    loadLane .d2 mVec 8 = (5#64 - 10#64) ∧
    loadLane .d2 mVec 16 = 900#64 ∧
    loadLane .d2 mVec 0 = loadLane .d2 mSca 0 ∧
    loadLane .d2 mVec 8 = loadLane .d2 mSca 8 ∧
    loadLane .d2 mVec 16 = loadLane .d2 mSca 16 := by
  dsimp only
  repeat (first | constructor | rfl)

/-- Witness 3: `8H` (8 x 16-bit) `EOR` with `N = 9` (1 vector iter + 1 scalar tail),
    verifying vector lane 0 and remainder tail lane 8 match scalar execution. -/
theorem witness_8h_eor_n9_exact :
    let m0 : Mem := fun _ => 0#8
    let m1 := storeLane .h8 (storeLane .h8 m0 64 (BitVec.ofNat 16 0xA55A)) 80 (BitVec.ofNat 16 0x1234)
    let m2 := storeLane .h8 (storeLane .h8 m1 128 (BitVec.ofNat 16 0xFFFF)) 144 (BitVec.ofNat 16 0x0F0F)
    let mVec := evalAutoVecBinLoop .h8 .eor 0 64 128 9 m2
    let mSca := evalScalarBinLoop .h8 .eor 0 64 128 0 9 m2
    loadLane .h8 mVec 0 = BitVec.ofNat 16 0x5AA5 ∧
    loadLane .h8 mVec 16 = BitVec.ofNat 16 0x1D3B ∧
    loadLane .h8 mSca 0 = BitVec.ofNat 16 0x5AA5 ∧
    loadLane .h8 mSca 16 = BitVec.ofNat 16 0x1D3B := by
  dsimp only
  repeat (first | constructor | rfl)

/-- Witness 4: `16B` (16 x 8-bit) `ADD` with `N = 17` (1 vector iter + 1 scalar tail),
    verifying wraparound in lane 0 and exact scalar tail at lane 16. -/
theorem witness_16b_add_n17_exact :
    let m0 : Mem := fun _ => 0#8
    let m1 := storeLane .b16 (storeLane .b16 m0 64 250#8) 80 40#8
    let m2 := storeLane .b16 (storeLane .b16 m1 128 10#8) 144 2#8
    let mVec := evalAutoVecBinLoop .b16 .add 0 64 128 17 m2
    let mSca := evalScalarBinLoop .b16 .add 0 64 128 0 17 m2
    loadLane .b16 mVec 0 = 4#8 ∧
    loadLane .b16 mVec 16 = 42#8 ∧
    loadLane .b16 mSca 0 = 4#8 ∧
    loadLane .b16 mSca 16 = 42#8 := by
  dsimp only
  repeat (first | constructor | rfl)

/-- Witness 5: In-place `4S` `MUL` (`dst = srcA`) with `N = 5` (1 vector iter + 1 scalar tail)
    and legality gate acceptance check. -/
theorem witness_inplace_4s_mul_n5_exact :
    let cfg : NeonAutoVecConfig :=
      { shape := .s4, op := .mul, dst := 0, srcA := 0, srcB := 64,
        tripCount := 5, strideElems := 1, hasLoopDep := false, hasNeonFeature := true }
    let m0 : Mem := fun _ => 0#8
    let m1 := storeLane .s4 (storeLane .s4 m0 0 7#32) 16 11#32
    let m2 := storeLane .s4 (storeLane .s4 m1 64 6#32) 80 9#32
    let mVec := evalAutoVecBinLoop .s4 .mul 0 0 64 5 m2
    let mSca := evalScalarBinLoop .s4 .mul 0 0 64 0 5 m2
    canAutoVecNeon128 cfg = true ∧
    loadLane .s4 mVec 0 = 42#32 ∧
    loadLane .s4 mVec 16 = 99#32 ∧
    loadLane .s4 mSca 0 = 42#32 ∧
    loadLane .s4 mSca 16 = 99#32 := by
  dsimp only
  repeat (first | constructor | rfl)

/-- Witness 6: Broadcast (`DUP.2D`) + `ADD.2D` with `N = 5` (2 vector iters + 1 scalar tail)
    and legality gate rejection of forward-overlapping alias. -/
theorem witness_broadcast_2d_add_n5_exact :
    let badCfg : NeonAutoVecConfig :=
      { shape := .s4, op := .add, dst := 4, srcA := 0, srcB := 64,
        tripCount := 4, strideElems := 1, hasLoopDep := false, hasNeonFeature := true }
    let m0 : Mem := fun _ => 0#8
    let m1 := storeLane .d2 (storeLane .d2 m0 64 10#64) 96 50#64
    let mVec := evalAutoVecBroadcastLoop .d2 .add 0 64 7#64 5 m1
    let mSca := evalScalarBroadcastLoop .d2 .add 0 64 7#64 0 5 m1
    canAutoVecNeon128 badCfg = false ∧
    loadLane .d2 mVec 0 = 17#64 ∧
    loadLane .d2 mVec 32 = 57#64 ∧
    loadLane .d2 mVec 0 = loadLane .d2 mSca 0 ∧
    loadLane .d2 mVec 32 = loadLane .d2 mSca 32 := by
  dsimp only
  repeat (first | constructor | rfl)

end ZedVerify.Arm64Neon128BitAutoVecSound
