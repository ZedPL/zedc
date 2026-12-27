/-
  Wave 108 — Zero-Trust Lean 4 Formal Proof (`w108_89_W108GpuF32Std430CoalesceSound`)
  Repository: ZedPL/zedc — Module: verify/lean/W108GpuF32Std430CoalesceSound.lean
  Formally proves packed `[f32]` and `@unboxed [Vec4]` `std430` / PTX `v4.f32`
  alignment, 128-byte warp-coalesced transaction bounds, and zero padding-overlap
  soundness (plus fail-closed PTX `v4.f32` guard and negative controls).
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/W108GpuF32Std430CoalesceSound.lean
-/
namespace ZedVerify.W108GpuF32Std430CoalesceSound

/-! ## Section 1: Byte-Addressed GPU Global Memory & Little-Endian `f32` / `Vec4` -/

abbrev Byte := BitVec 8
abbrev F32Bits := BitVec 32
abbrev Mem := Nat → Byte

/-- `@unboxed Vec4` / GLSL `std430 vec4` / PTX `v4.f32`: four contiguous 32-bit floats. -/
structure Vec4 where
  x : F32Bits
  y : F32Bits
  z : F32Bits
  w : F32Bits
  deriving DecidableEq, Repr

/-- Extract lane `k` (`0..3`) from a `Vec4`. -/
def Vec4.lane (v : Vec4) : Fin 4 → F32Bits
  | ⟨0, _⟩ => v.x
  | ⟨1, _⟩ => v.y
  | ⟨2, _⟩ => v.z
  | ⟨3, _⟩ => v.w

private theorem ifT {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  split
  · rfl
  · exact absurd h ‹_›

private theorem ifF {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by
  split
  · exact absurd ‹_› h
  · rfl

def byteOf32 (w : F32Bits) (i : Nat) : Byte := (w >>> (8 * i)).truncate 8

def packBytes4 (b0 b1 b2 b3 : Byte) : F32Bits :=
  b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) |||
  (b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24)

def loadF32 (m : Mem) (ea : Nat) : F32Bits :=
  packBytes4 (m ea) (m (ea + 1)) (m (ea + 2)) (m (ea + 3))

def storeF32 (m : Mem) (ea : Nat) (w : F32Bits) : Mem :=
  fun x => if ea ≤ x ∧ x < ea + 4 then byteOf32 w (x - ea) else m x

/-- 128-bit PTX `ld.global.v4.f32` / SPIR-V `OpLoad %v4f32 Aligned 16`. -/
def loadVec4 (m : Mem) (ea : Nat) : Vec4 :=
  { x := loadF32 m ea, y := loadF32 m (ea + 4)
    z := loadF32 m (ea + 8), w := loadF32 m (ea + 12) }

/-- 128-bit PTX `st.global.v4.f32` / SPIR-V `OpStore %v4f32 Aligned 16`. -/
def storeVec4 (m : Mem) (ea : Nat) (v : Vec4) : Mem :=
  fun x =>
    if ea ≤ x ∧ x < ea + 4 then byteOf32 v.x (x - ea)
    else if ea + 4 ≤ x ∧ x < ea + 8 then byteOf32 v.y (x - (ea + 4))
    else if ea + 8 ≤ x ∧ x < ea + 12 then byteOf32 v.z (x - (ea + 8))
    else if ea + 12 ≤ x ∧ x < ea + 16 then byteOf32 v.w (x - (ea + 12))
    else m x

/-- Four sequential scalar `f32` stores across `[ea, ea + 16)`. -/
def storeScalar4 (m : Mem) (ea : Nat) (v : Vec4) : Mem :=
  storeF32 (storeF32 (storeF32 (storeF32 m ea v.x) (ea + 4) v.y) (ea + 8) v.z) (ea + 12) v.w

private theorem getLsbD_byte_zext {w : Nat} (b : Byte) (i : Nat) (hi : i < w) :
    (b.zeroExtend w).getLsbD i = (if i < 8 then b.getLsbD i else false) := by
  by_cases h8 : i < 8
  · simp [hi, h8]
  · simp [hi, h8, BitVec.getLsbD_of_ge b i (by omega)]

private theorem getLsbD_byte_shift {w : Nat} (b : Byte) (s i : Nat) (hi : i < w) :
    ((b.zeroExtend w <<< s).getLsbD i) =
      (if s ≤ i ∧ i < s + 8 then b.getLsbD (i - s) else false) := by
  by_cases h : s ≤ i ∧ i < s + 8
  · have h1 : ¬ (i < s) := by omega
    simp [hi, h, h1]
  · by_cases hlt : i < s
    · simp [hi, h, hlt]
    · simp [hi, h, hlt, BitVec.getLsbD_of_ge b (i - s) (by omega)]

private theorem getLsbD_byteOf32 (w : F32Bits) (k j : Nat) (hj : j < 8) :
    (byteOf32 w k).getLsbD j = w.getLsbD (8 * k + j) := by
  unfold byteOf32; simp [hj, Nat.add_comm]

theorem packBytes4_byteOf32 (w : F32Bits) :
    packBytes4 (byteOf32 w 0) (byteOf32 w 1) (byteOf32 w 2) (byteOf32 w 3) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold packBytes4; simp only [BitVec.getLsbD_or]
  rw [getLsbD_byte_zext _ i hi, getLsbD_byte_shift _ 8 i hi,
      getLsbD_byte_shift _ 16 i hi, getLsbD_byte_shift _ 24 i hi]
  by_cases h0 : i < 8
  · rw [ifT h0, ifF (by omega), ifF (by omega), ifF (by omega), getLsbD_byteOf32 w 0 i h0]; simp
  · by_cases h1 : i < 16
    · rw [ifF h0, ifT (by omega), ifF (by omega), ifF (by omega),
          getLsbD_byteOf32 w 1 (i - 8) (by omega)]; simp [show 8 * 1 + (i - 8) = i by omega]
    · by_cases h2 : i < 24
      · rw [ifF h0, ifF (by omega), ifT (by omega), ifF (by omega),
            getLsbD_byteOf32 w 2 (i - 16) (by omega)]; simp [show 8 * 2 + (i - 16) = i by omega]
      · rw [ifF h0, ifF (by omega), ifF (by omega), ifT (by omega),
            getLsbD_byteOf32 w 3 (i - 24) (by omega)]; simp [show 8 * 3 + (i - 24) = i by omega]

theorem loadF32_storeF32_eq (m : Mem) (ea : Nat) (w : F32Bits) :
    loadF32 (storeF32 m ea w) ea = w := by
  unfold loadF32 storeF32
  rw [ifT (by omega), ifT (by omega), ifT (by omega), ifT (by omega), Nat.sub_self,
      show ea + 1 - ea = 1 by omega, show ea + 2 - ea = 2 by omega, show ea + 3 - ea = 3 by omega]
  exact packBytes4_byteOf32 w

theorem loadF32_storeF32_disjoint (m : Mem) (ea1 ea2 : Nat) (w : F32Bits)
    (hdisj : ea2 + 4 ≤ ea1 ∨ ea1 + 4 ≤ ea2) :
    loadF32 (storeF32 m ea1 w) ea2 = loadF32 m ea2 := by
  unfold loadF32 storeF32
  rw [ifF (by omega), ifF (by omega), ifF (by omega), ifF (by omega)]

/-- Byte-for-byte equivalence: PTX `st.global.v4.f32` equals 4 consecutive scalar `f32` stores. -/
theorem storeVec4_eq_storeScalar4 (m : Mem) (ea : Nat) (v : Vec4) :
    storeVec4 m ea v = storeScalar4 m ea v := by
  funext x
  unfold storeVec4 storeScalar4 storeF32
  by_cases h0 : ea ≤ x ∧ x < ea + 4
  · rw [ifT h0, ifF (by omega), ifF (by omega), ifF (by omega), ifT h0]
  · by_cases h1 : ea + 4 ≤ x ∧ x < ea + 8
    · rw [ifF h0, ifT h1, ifF (by omega), ifF (by omega), ifT h1]
    · by_cases h2 : ea + 8 ≤ x ∧ x < ea + 12
      · rw [ifF h0, ifF h1, ifT h2, ifF (by omega), ifT h2]
      · by_cases h3 : ea + 12 ≤ x ∧ x < ea + 16
        · rw [ifF h0, ifF h1, ifF h2, ifT h3, ifT h3]
        · rw [ifF h0, ifF h1, ifF h2, ifF h3, ifF h3, ifF h2, ifF h1, ifF h0]

theorem loadVec4_storeVec4_eq (m : Mem) (ea : Nat) (v : Vec4) :
    loadVec4 (storeVec4 m ea v) ea = v := by
  rw [storeVec4_eq_storeScalar4]; unfold loadVec4 storeScalar4
  have hx : loadF32 (storeF32 (storeF32 (storeF32 (storeF32 m ea v.x) (ea + 4) v.y)
      (ea + 8) v.z) (ea + 12) v.w) ea = v.x := by
    rw [loadF32_storeF32_disjoint _ _ _ _ (by omega), loadF32_storeF32_disjoint _ _ _ _ (by omega),
        loadF32_storeF32_disjoint _ _ _ _ (by omega), loadF32_storeF32_eq]
  have hy : loadF32 (storeF32 (storeF32 (storeF32 (storeF32 m ea v.x) (ea + 4) v.y)
      (ea + 8) v.z) (ea + 12) v.w) (ea + 4) = v.y := by
    rw [loadF32_storeF32_disjoint _ _ _ _ (by omega), loadF32_storeF32_disjoint _ _ _ _ (by omega),
        loadF32_storeF32_eq]
  have hz : loadF32 (storeF32 (storeF32 (storeF32 (storeF32 m ea v.x) (ea + 4) v.y)
      (ea + 8) v.z) (ea + 12) v.w) (ea + 8) = v.z := by
    rw [loadF32_storeF32_disjoint _ _ _ _ (by omega), loadF32_storeF32_eq]
  have hw : loadF32 (storeF32 (storeF32 (storeF32 (storeF32 m ea v.x) (ea + 4) v.y)
      (ea + 8) v.z) (ea + 12) v.w) (ea + 12) = v.w := loadF32_storeF32_eq _ _ _
  cases v; simp_all

theorem loadVec4_storeVec4_disjoint (m : Mem) (ea1 ea2 : Nat) (v : Vec4)
    (hdisj : ea2 + 16 ≤ ea1 ∨ ea1 + 16 ≤ ea2) :
    loadVec4 (storeVec4 m ea1 v) ea2 = loadVec4 m ea2 := by
  rw [storeVec4_eq_storeScalar4]; unfold loadVec4 storeScalar4
  have hload : ∀ off : Nat, off ≤ 12 →
      loadF32 (storeF32 (storeF32 (storeF32 (storeF32 m ea1 v.x) (ea1 + 4) v.y)
        (ea1 + 8) v.z) (ea1 + 12) v.w) (ea2 + off) = loadF32 m (ea2 + off) := by
    intro off hoff
    rw [loadF32_storeF32_disjoint _ _ _ _ (by omega),
        loadF32_storeF32_disjoint _ _ _ _ (by omega),
        loadF32_storeF32_disjoint _ _ _ _ (by omega),
        loadF32_storeF32_disjoint _ _ _ _ (by omega)]
  have h0 := hload 0 (by omega); simp only [Nat.add_zero] at h0
  rw [h0, hload 4 (by omega), hload 8 (by omega), hload 12 (by omega)]

/-! ## Section 2: `std430` / PTX `v4.f32` Layout, Alignment & Zero-Padding Invariants -/

def f32Size : Nat := 4
def f32Align : Nat := 4
def vec4Size : Nat := 16
def vec4Align : Nat := 16
def warpSize : Nat := 32
def cacheLineBytes : Nat := 128

def roundUp (off align : Nat) : Nat :=
  if align = 0 then off else ((off + align - 1) / align) * align

theorem roundUp_ge (off align : Nat) (ha : 0 < align) : off ≤ roundUp off align := by
  unfold roundUp; rw [ifF (by omega)]
  have hmod := Nat.div_add_mod (off + align - 1) align
  have hlt : (off + align - 1) % align < align := Nat.mod_lt _ ha
  have hmul : align * ((off + align - 1) / align) = ((off + align - 1) / align) * align :=
    Nat.mul_comm _ _
  omega

theorem roundUp_dvd (off align : Nat) (ha : 0 < align) : align ∣ roundUp off align := by
  unfold roundUp; rw [ifF (by omega)]
  exact ⟨(off + align - 1) / align, Nat.mul_comm _ _⟩

inductive GpuLayoutKind where
  | std430F32   -- packed `[f32]` under `std430`
  | std430Vec4  -- `@unboxed [Vec4]` under `std430` / PTX `v4.f32`
  | std430Vec3  -- `vec3` array under `std430` (16B aligned, 4B tail pad)
  | std140F32   -- `[f32]` under `std140` (16B array stride, 12B pad)
  deriving DecidableEq, Repr

def GpuLayoutKind.elemSize : GpuLayoutKind → Nat
  | .std430F32 => 4 | .std430Vec4 => 16 | .std430Vec3 => 12 | .std140F32 => 4

def GpuLayoutKind.baseAlign : GpuLayoutKind → Nat
  | .std430F32 => 4 | .std430Vec4 => 16 | .std430Vec3 => 16 | .std140F32 => 16

def GpuLayoutKind.arrayStride (k : GpuLayoutKind) : Nat := roundUp k.elemSize k.baseAlign
def GpuLayoutKind.elemPadBytes (k : GpuLayoutKind) : Nat := k.arrayStride - k.elemSize

theorem std430F32_zero_pad :
    GpuLayoutKind.std430F32.arrayStride = 4 ∧ GpuLayoutKind.std430F32.elemPadBytes = 0 := by decide

theorem std430Vec4_zero_pad :
    GpuLayoutKind.std430Vec4.arrayStride = 16 ∧ GpuLayoutKind.std430Vec4.elemPadBytes = 0 := by decide

theorem std430Vec4_fields_zero_internal_pad :
    roundUp 0 f32Align = 0 ∧ roundUp 4 f32Align = 4 ∧ roundUp 8 f32Align = 8 ∧
    roundUp 12 f32Align = 12 ∧ roundUp 16 vec4Align = 16 := by decide

def packedF32Addr (base i : Nat) : Nat := base + 4 * i
def unboxedVec4Addr (base i : Nat) : Nat := base + 16 * i
def vec4FieldAddr (base i : Nat) (l : Fin 4) : Nat := unboxedVec4Addr base i + 4 * l.val

theorem packedF32Addr_align4 (base i : Nat) (hb : 4 ∣ base) : 4 ∣ packedF32Addr base i := by
  rcases hb with ⟨k, rfl⟩; exact ⟨k + i, by unfold packedF32Addr; omega⟩

theorem unboxedVec4Addr_align16 (base i : Nat) (hb : 16 ∣ base) : 16 ∣ unboxedVec4Addr base i := by
  rcases hb with ⟨k, rfl⟩; exact ⟨k + i, by unfold unboxedVec4Addr; omega⟩

theorem packedF32_group4_align16 (base k : Nat) (hb : 16 ∣ base) :
    16 ∣ packedF32Addr base (4 * k) := by
  rcases hb with ⟨q, rfl⟩; exact ⟨q + k, by unfold packedF32Addr; omega⟩

theorem vec4FieldAddr_eq_packedF32Addr (base k : Nat) (l : Fin 4) :
    vec4FieldAddr base k l = packedF32Addr base (4 * k + l.val) := by
  unfold vec4FieldAddr unboxedVec4Addr packedF32Addr; omega

/-- Bit-exact load equivalence: PTX `ld.global.v4.f32` on `@unboxed [Vec4]` at `k` equals
    4 scalar `f32` loads from packed `[f32]` at `4*k, 4*k+1, 4*k+2, 4*k+3`. -/
theorem loadVec4_lane_eq_packedF32 (m : Mem) (base k : Nat) (l : Fin 4) :
    (loadVec4 m (unboxedVec4Addr base k)).lane l = loadF32 m (packedF32Addr base (4 * k + l.val)) := by
  rcases l with ⟨idx, hlt⟩
  unfold loadVec4 unboxedVec4Addr packedF32Addr
  match idx, hlt with
  | 0, _ => simp [Vec4.lane]; congr 1; omega
  | 1, _ => simp [Vec4.lane]; congr 1; omega
  | 2, _ => simp [Vec4.lane]; congr 1; omega
  | 3, _ => simp [Vec4.lane]; congr 1; omega

/-! ## Section 3: Zero Padding-Overlap & Exact Disjoint Byte-Interval Partitioning -/

def InRange (lo len x : Nat) : Prop := lo ≤ x ∧ x < lo + len

theorem packedF32_zero_overlap (base i j x : Nat) (hne : i ≠ j) :
    ¬ (InRange (packedF32Addr base i) 4 x ∧ InRange (packedF32Addr base j) 4 x) := by
  unfold InRange packedF32Addr; omega

theorem unboxedVec4_zero_overlap (base i j x : Nat) (hne : i ≠ j) :
    ¬ (InRange (unboxedVec4Addr base i) 16 x ∧ InRange (unboxedVec4Addr base j) 16 x) := by
  unfold InRange unboxedVec4Addr; omega

theorem vec4Field_zero_overlap (base i j x : Nat) (l1 l2 : Fin 4) (hne : i ≠ j ∨ l1 ≠ l2) :
    ¬ (InRange (vec4FieldAddr base i l1) 4 x ∧ InRange (vec4FieldAddr base j l2) 4 x) := by
  unfold InRange vec4FieldAddr unboxedVec4Addr
  have h1 := l1.isLt; have h2 := l2.isLt
  have hne' : i ≠ j ∨ l1.val ≠ l2.val := by
    rcases hne with h | h
    · exact Or.inl h
    · exact Or.inr (fun heq => h (Fin.ext heq))
  omega

/-- Exact coverage + uniqueness for packed `[f32]`: every byte in `[base, base + 4 * n)` belongs
    to a unique element `i < n` (zero overlap and zero wasted padding). -/
theorem packedF32_exact_partition (base n x : Nat) (hx : InRange base (4 * n) x) :
    ∃ i : Nat, i < n ∧ InRange (packedF32Addr base i) 4 x ∧
      (∀ j : Nat, InRange (packedF32Addr base j) 4 x → j = i) := by
  refine ⟨(x - base) / 4, ?_, ?_, ?_⟩
  · unfold InRange at hx; omega
  · unfold InRange packedF32Addr at *; omega
  · intro j hj; unfold InRange packedF32Addr at hj; omega

/-- Exact coverage + uniqueness for `@unboxed [Vec4]`: every byte in `[base, base + 16 * n)`
    belongs to a unique `(i, l)` pair (zero intra/inter-element padding and zero overlap). -/
theorem unboxedVec4_exact_partition (base n x : Nat) (hx : InRange base (16 * n) x) :
    ∃ i : Nat, ∃ l : Fin 4, i < n ∧ InRange (vec4FieldAddr base i l) 4 x ∧
      (∀ i' (l' : Fin 4), InRange (vec4FieldAddr base i' l') 4 x → i' = i ∧ l' = l) := by
  have hlv : ((x - base) % 16) / 4 < 4 := by omega
  refine ⟨(x - base) / 16, ⟨((x - base) % 16) / 4, hlv⟩, ?_, ?_, ?_⟩
  · unfold InRange at hx; omega
  · unfold InRange vec4FieldAddr unboxedVec4Addr at *; dsimp only; omega
  · intro i' l' h'
    have h1 := l'.isLt
    unfold InRange vec4FieldAddr unboxedVec4Addr at h'
    exact ⟨by omega, Fin.ext (by dsimp only; omega)⟩

/-- Multi-buffer `std430` SSBO packing: placing a second 16B-aligned buffer at
    `roundUp (base + len1) 16` guarantees 16B alignment and zero overlap with buffer 1. -/
theorem std430_adjacent_ssbo_disjoint (base len1 len2 x : Nat) :
    let base2 := roundUp (base + len1) 16
    16 ∣ base2 ∧ ¬ (InRange base len1 x ∧ InRange base2 len2 x) := by
  refine ⟨roundUp_dvd (base + len1) 16 (by omega), ?_⟩
  have hge := roundUp_ge (base + len1) 16 (by omega)
  unfold InRange; omega

/-! ## Section 4: 128-Byte Warp-Coalesced Transaction Bounds (32-Thread Warp) -/

def cacheLineOf (addr : Nat) : Nat := addr / cacheLineBytes

/-- Exact number of distinct 128-byte cache lines touched by non-empty `[lo, hi)` (`lo < hi`). -/
def cacheLineSpan (lo hi : Nat) : Nat := cacheLineOf (hi - 1) - cacheLineOf lo + 1

theorem cacheLineOf_range_bounds (lo hi x : Nat) (hlo : lo ≤ x) (hhi : x < hi) :
    cacheLineOf lo ≤ cacheLineOf x ∧ cacheLineOf x ≤ cacheLineOf (hi - 1) ∧
    cacheLineOf (hi - 1) - cacheLineOf lo + 1 = cacheLineSpan lo hi := by
  unfold cacheLineOf cacheLineSpan cacheLineBytes
  exact ⟨Nat.div_le_div_right hlo, Nat.div_le_div_right (by omega), rfl⟩

/-- Exact formula for `cacheLineSpan` of a `128 * k`-byte warp footprint (`k ≥ 1`):
    equals `k` iff 128B-aligned, else `k + 1`. -/
theorem cacheLineSpan_mul128_exact (base k : Nat) (hk : 0 < k) :
    cacheLineSpan base (base + 128 * k) = if 128 ∣ base then k else k + 1 := by
  unfold cacheLineSpan cacheLineOf cacheLineBytes
  by_cases hd : 128 ∣ base
  · rw [ifT hd]; rcases hd with ⟨q, rfl⟩
    have h2 : (128 * q + 128 * k - 1) / 128 = q + k - 1 := by
      have heq : 128 * q + 128 * k - 1 = 128 * (q + k - 1) + 127 := by omega
      rw [heq]; omega
    omega
  · rw [ifF hd]
    have hne : base % 128 ≠ 0 := fun hz => hd (Nat.dvd_of_mod_eq_zero hz)
    have hlt := Nat.mod_lt base (by omega : 0 < 128)
    have hdiv : base = 128 * (base / 128) + base % 128 := (Nat.div_add_mod base 128).symm
    have hhi : (base + 128 * k - 1) / 128 = base / 128 + k := by
      have heq : base + 128 * k - 1 = 128 * (base / 128 + k) + (base % 128 - 1) := by omega
      rw [heq]; omega
    omega

/-- Packed `[f32]` 32-thread warp (128B-aligned): exact 1 transaction; all 32 lanes hit 1 line. -/
theorem warpF32_aligned_single_txn (warpBase : Nat) (h128 : 128 ∣ warpBase) :
    cacheLineSpan warpBase (warpBase + 4 * warpSize) = 1 ∧
    (∀ (t : Fin warpSize) (b : Fin 4),
      cacheLineOf (packedF32Addr warpBase t.val + b.val) = cacheLineOf warpBase) := by
  constructor
  · have h := cacheLineSpan_mul128_exact warpBase 1 (by omega); rw [ifT h128] at h; exact h
  · intro t b; rcases h128 with ⟨q, rfl⟩; have ht := t.isLt; have hb := b.isLt
    unfold cacheLineOf cacheLineBytes packedF32Addr warpSize at *; omega

/-- Packed `[f32]` 32-thread warp (arbitrary alignment): `≤ 2` transactions, `= 1` iff `128 ∣ base`. -/
theorem warpF32_unaligned_le_two_txns (warpBase : Nat) :
    cacheLineSpan warpBase (warpBase + 4 * warpSize) ≤ 2 ∧
    (cacheLineSpan warpBase (warpBase + 4 * warpSize) = 1 ↔ 128 ∣ warpBase) := by
  have h : cacheLineSpan warpBase (warpBase + 4 * warpSize) = if 128 ∣ warpBase then 1 else 2 :=
    cacheLineSpan_mul128_exact warpBase 1 (by omega)
  rw [h]; by_cases hd : 128 ∣ warpBase
  · rw [ifT hd]; exact ⟨by omega, ⟨fun _ => hd, fun _ => rfl⟩⟩
  · rw [ifF hd]; exact ⟨by omega, ⟨fun h1 => by omega, fun h2 => absurd h2 hd⟩⟩

/-- `@unboxed [Vec4]` / PTX `v4.f32` 32-thread warp (128B-aligned): exact 4 transactions,
    with lane `t` hitting `cacheLineOf warpBase + t / 8`. -/
theorem warpVec4_aligned_exact_four_txns (warpBase : Nat) (h128 : 128 ∣ warpBase) :
    cacheLineSpan warpBase (warpBase + 16 * warpSize) = 4 ∧
    (∀ (t : Fin warpSize) (b : Fin 16),
      cacheLineOf (unboxedVec4Addr warpBase t.val + b.val) = cacheLineOf warpBase + t.val / 8) := by
  constructor
  · have h := cacheLineSpan_mul128_exact warpBase 4 (by omega); rw [ifT h128] at h; exact h
  · intro t b; rcases h128 with ⟨q, rfl⟩; have ht := t.isLt; have hb := b.isLt
    unfold cacheLineOf cacheLineBytes unboxedVec4Addr warpSize at *; omega

/-- Quarter-warp (8-thread) `v4.f32` single-transaction bound when `128 ∣ warpBase`. -/
theorem quarterWarpVec4_single_txn (warpBase : Nat) (q : Fin 4) (h128 : 128 ∣ warpBase) :
    cacheLineSpan (unboxedVec4Addr warpBase (8 * q.val))
                  (unboxedVec4Addr warpBase (8 * q.val) + 16 * 8) = 1 := by
  have hd : 128 ∣ unboxedVec4Addr warpBase (8 * q.val) := by
    rcases h128 with ⟨k, rfl⟩; exact ⟨k + q.val, by unfold unboxedVec4Addr; omega⟩
  have h := cacheLineSpan_mul128_exact (unboxedVec4Addr warpBase (8 * q.val)) 1 (by omega)
  rw [ifT hd] at h; exact h

/-- `@unboxed [Vec4]` / PTX `v4.f32` 32-thread warp (general bound): `≤ 5` transactions,
    `= 4` iff `128 ∣ warpBase`. -/
theorem warpVec4_le_five_txns (warpBase : Nat) :
    cacheLineSpan warpBase (warpBase + 16 * warpSize) ≤ 5 ∧
    (cacheLineSpan warpBase (warpBase + 16 * warpSize) = 4 ↔ 128 ∣ warpBase) := by
  have h : cacheLineSpan warpBase (warpBase + 16 * warpSize) = if 128 ∣ warpBase then 4 else 5 :=
    cacheLineSpan_mul128_exact warpBase 4 (by omega)
  rw [h]; by_cases hd : 128 ∣ warpBase
  · rw [ifT hd]; exact ⟨by omega, ⟨fun _ => hd, fun _ => rfl⟩⟩
  · rw [ifF hd]; exact ⟨by omega, ⟨fun h1 => by omega, fun h2 => absurd h2 hd⟩⟩

/-- Stride monotonicity: strided warp access (`stride ≥ 1`) never touches fewer 128B lines
    than unit-stride coalesced access. -/
theorem cacheLineSpan_stride_monotone (base elemBytes stride : Nat)
    (he : 0 < elemBytes) (hs : 1 ≤ stride) :
    cacheLineSpan base (base + elemBytes * warpSize) ≤
      cacheLineSpan base (base + elemBytes * stride * warpSize) := by
  unfold cacheLineSpan cacheLineOf cacheLineBytes warpSize
  have hle : elemBytes * 32 ≤ elemBytes * stride * 32 :=
    Nat.mul_le_mul_right 32 (Nat.le_mul_of_pos_right elemBytes (by omega))
  have hdiv : (base + elemBytes * 32 - 1) / 128 ≤ (base + elemBytes * stride * 32 - 1) / 128 :=
    Nat.div_le_div_right (by omega)
  have hge : base / 128 ≤ (base + elemBytes * 32 - 1) / 128 :=
    Nat.div_le_div_right (by omega)
  omega

/-! ## Section 5: Fail-Closed PTX `v4.f32` Guard, Negative Controls & Master Theorem -/

def canEmitPtxV4F32 (base alignBytes count : Nat) : Bool :=
  (alignBytes % 16 == 0) && (base % 16 == 0) && (count % 4 == 0)

theorem canEmitPtxV4F32_sound (base alignBytes count : Nat)
    (hg : canEmitPtxV4F32 base alignBytes count = true) :
    16 ∣ alignBytes ∧ 16 ∣ base ∧ 4 ∣ count ∧
    (∀ k : Nat, 16 ∣ unboxedVec4Addr base k) ∧
    (∀ k : Nat, 16 ∣ packedF32Addr base (4 * k)) := by
  unfold canEmitPtxV4F32 at hg
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  rcases hg with ⟨⟨ha, hb⟩, hc⟩
  have hdb : 16 ∣ base := Nat.dvd_of_mod_eq_zero hb
  exact ⟨Nat.dvd_of_mod_eq_zero ha, hdb, Nat.dvd_of_mod_eq_zero hc,
    fun k => unboxedVec4Addr_align16 base k hdb, fun k => packedF32_group4_align16 base k hdb⟩

/-- Negative Control 1: `std140` `[f32]` wastes 12B/elem and forces 4 transactions vs 1 (`std430`). -/
theorem neg_ctrl_std140_bloat (warpBase : Nat) (h128 : 128 ∣ warpBase) :
    GpuLayoutKind.std140F32.elemPadBytes = 12 ∧
    cacheLineSpan warpBase (warpBase + GpuLayoutKind.std140F32.arrayStride * warpSize) = 4 ∧
    cacheLineSpan warpBase (warpBase + GpuLayoutKind.std430F32.arrayStride * warpSize) = 1 := by
  refine ⟨by decide, ?_, ?_⟩
  · have h := cacheLineSpan_mul128_exact warpBase 4 (by omega); rw [ifT h128] at h; exact h
  · have h := cacheLineSpan_mul128_exact warpBase 1 (by omega); rw [ifT h128] at h; exact h

/-- Negative Control 2: `std430` `vec3` wastes 4B/elem whereas `@unboxed [Vec4]` has 0B pad. -/
theorem neg_ctrl_std430_vec3_has_padding :
    GpuLayoutKind.std430Vec3.elemPadBytes = 4 ∧ GpuLayoutKind.std430Vec4.elemPadBytes = 0 := by
  decide

/-- Negative Control 3: 4B-only base `base = 4` fails 16B PTX `v4.f32` alignment, is rejected
    fail-closed by `canEmitPtxV4F32`, and splits a packed `[f32]` warp across 2 cache lines. -/
theorem neg_ctrl_misaligned_base4 :
    ¬ (16 ∣ 4) ∧ canEmitPtxV4F32 4 16 128 = false ∧ cacheLineSpan 4 (4 + 4 * warpSize) = 2 := by
  refine ⟨by omega, by decide, ?_⟩
  unfold cacheLineSpan cacheLineOf cacheLineBytes warpSize; decide

/-- Master Theorem (`w108_89`): Unified zero-trust soundness of packed `[f32]` and
    `@unboxed [Vec4]` `std430` / PTX `v4.f32` alignment, zero padding-overlap, bit-exact
    vector-vs-scalar load/store equivalence, and 128-byte warp-coalesced transaction bounds. -/
theorem w108_gpu_f32_std430_coalesce_sound (m : Mem) (base n : Nat) (h128 : 128 ∣ base) :
    (GpuLayoutKind.std430F32.elemPadBytes = 0 ∧ GpuLayoutKind.std430Vec4.elemPadBytes = 0) ∧
    (∀ i, 4 ∣ packedF32Addr base i ∧ 16 ∣ unboxedVec4Addr base i) ∧
    (∀ k (l : Fin 4),
      (loadVec4 m (unboxedVec4Addr base k)).lane l =
        loadF32 m (packedF32Addr base (4 * k + l.val))) ∧
    (∀ k (v : Vec4),
      storeVec4 m (unboxedVec4Addr base k) v = storeScalar4 m (unboxedVec4Addr base k) v) ∧
    (∀ x, InRange base (16 * n) x →
      ∃ i : Nat, ∃ l : Fin 4, i < n ∧ InRange (vec4FieldAddr base i l) 4 x ∧
        (∀ i' (l' : Fin 4), InRange (vec4FieldAddr base i' l') 4 x → i' = i ∧ l' = l)) ∧
    (cacheLineSpan base (base + 4 * warpSize) = 1 ∧
     cacheLineSpan base (base + 16 * warpSize) = 4) := by
  have h16 : 16 ∣ base := by rcases h128 with ⟨q, rfl⟩; exact ⟨8 * q, by omega⟩
  have h4 : 4 ∣ base := by rcases h16 with ⟨q, rfl⟩; exact ⟨4 * q, by omega⟩
  exact ⟨⟨std430F32_zero_pad.2, std430Vec4_zero_pad.2⟩,
    fun i => ⟨packedF32Addr_align4 base i h4, unboxedVec4Addr_align16 base i h16⟩,
    fun k l => loadVec4_lane_eq_packedF32 m base k l,
    fun k v => storeVec4_eq_storeScalar4 m (unboxedVec4Addr base k) v,
    fun x hx => unboxedVec4_exact_partition base n x hx,
    ⟨(warpF32_aligned_single_txn base h128).1,
     (warpVec4_aligned_exact_four_txns base h128).1⟩⟩

end ZedVerify.W108GpuF32Std430CoalesceSound
