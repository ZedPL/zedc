/-
  Wave 108 — Zero-Trust Lean Formal Proof (`w108_10_W108WasmSimd128F32x4Sound`)
  Repository: ZedPL/zedc — Module: verify/lean/W108WasmSimd128F32x4Sound.lean
  Formally proves WebAssembly SIMD128 `f32x4` (`v128.load`/`store`, `f32x4.add`/
  `sub`/`mul`/`div`/`splat`) plus scalar `n % 4` epilogue computes bit-exact
  lane-wise and byte-for-byte equivalent results to scalar packed-`[f32]` loops
  with aligned and unaligned linear-memory bounds safety and OOB trap equivalence.
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/W108WasmSimd128F32x4Sound.lean
-/
namespace ZedVerify.W108WasmSimd128F32x4Sound

/-! ## Section 1: Byte-Addressed Linear Memory, Little-Endian `f32` & `v128` Encoding -/
abbrev Byte := BitVec 8
abbrev F32Bits := BitVec 32
abbrev V128Bits := BitVec 128
abbrev Mem := Nat → Byte

private theorem ifT {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  split
  · rfl
  · exact absurd h ‹_›
private theorem ifF {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by
  split
  · exact absurd ‹_› h
  · rfl

/-- Extract byte `i` (`0 ≤ i < 4`) of a 32-bit `f32` word in little-endian order. -/
def byteOf32 (w : F32Bits) (i : Nat) : Byte := (w >>> (8 * i)).truncate 8
/-- Reconstruct a 32-bit `f32` word from 4 little-endian bytes. -/
def packBytes4 (b0 b1 b2 b3 : Byte) : F32Bits :=
  b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) |||
  (b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24)
def loadF32 (m : Mem) (ea : Nat) : F32Bits :=
  packBytes4 (m ea) (m (ea + 1)) (m (ea + 2)) (m (ea + 3))
def storeF32 (m : Mem) (ea : Nat) (w : F32Bits) : Mem :=
  fun x => if ea ≤ x ∧ x < ea + 4 then byteOf32 w (x - ea) else m x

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
    loadF32 (storeF32 m ea2 w) ea1 = loadF32 m ea1 := by
  unfold loadF32 storeF32
  rw [ifF (by omega), ifF (by omega), ifF (by omega), ifF (by omega)]

theorem storeF32_outside (m : Mem) (ea x : Nat) (w : F32Bits)
    (hout : x < ea ∨ ea + 4 ≤ x) : storeF32 m ea w x = m x := by
  unfold storeF32; rw [ifF (by omega)]

/-- 128-bit WebAssembly `v128` vector viewed as 4 IEEE-754 `f32` lanes. -/
structure F32x4 where
  l0 : F32Bits
  l1 : F32Bits
  l2 : F32Bits
  l3 : F32Bits
  deriving DecidableEq, Repr

def F32x4.lane (v : F32x4) : Fin 4 → F32Bits
  | ⟨0, _⟩ => v.l0 | ⟨1, _⟩ => v.l1 | ⟨2, _⟩ => v.l2 | ⟨3, _⟩ => v.l3
def packV128 (v : F32x4) : V128Bits :=
  v.l0.zeroExtend 128 ||| (v.l1.zeroExtend 128 <<< 32) |||
  (v.l2.zeroExtend 128 <<< 64) ||| (v.l3.zeroExtend 128 <<< 96)
def unpackV128 (bits : V128Bits) : F32x4 :=
  ⟨bits.truncate 32, (bits >>> 32).truncate 32,
   (bits >>> 64).truncate 32, (bits >>> 96).truncate 32⟩

private theorem getLsbD_f32_shift (w : F32Bits) (s i : Nat) (hi : i < 128) :
    ((w.zeroExtend 128 <<< s).getLsbD i) =
      (if s ≤ i ∧ i < s + 32 then w.getLsbD (i - s) else false) := by
  by_cases h : s ≤ i ∧ i < s + 32
  · have h1 : ¬ (i < s) := by omega
    simp [hi, h, h1]
  · by_cases hlt : i < s
    · simp [hi, h, hlt]
    · simp [hi, h, hlt, BitVec.getLsbD_of_ge w (i - s) (by omega)]

private theorem getLsbD_packV128 (v : F32x4) (i : Nat) (hi : i < 128) :
    (packV128 v).getLsbD i =
      if i < 32 then v.l0.getLsbD i
      else if i < 64 then v.l1.getLsbD (i - 32)
      else if i < 96 then v.l2.getLsbD (i - 64)
      else v.l3.getLsbD (i - 96) := by
  unfold packV128; simp only [BitVec.getLsbD_or]
  rw [getLsbD_f32_shift v.l1 32 i hi, getLsbD_f32_shift v.l2 64 i hi,
      getLsbD_f32_shift v.l3 96 i hi]
  by_cases h0 : i < 32
  · rw [ifT h0, ifF (by omega), ifF (by omega), ifF (by omega)]; simp [hi]
  · have ha : (v.l0.zeroExtend 128).getLsbD i = false := by
      simp [hi, BitVec.getLsbD_of_ge v.l0 i (by omega)]
    rw [ha]
    by_cases h1 : i < 64
    · rw [ifF h0, ifT h1, ifT (by omega), ifF (by omega), ifF (by omega)]; simp
    · by_cases h2 : i < 96
      · rw [ifF h0, ifF h1, ifT h2, ifF (by omega), ifT (by omega), ifF (by omega)]; simp
      · rw [ifF h0, ifF h1, ifF h2, ifF (by omega), ifF (by omega), ifT (by omega)]; simp

theorem unpackV128_packV128 (v : F32x4) : unpackV128 (packV128 v) = v := by
  cases v with | mk l0 l1 l2 l3 =>
  unfold unpackV128; congr 1
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    rw [getLsbD_packV128 _ i (by omega), ifT hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight]
    rw [getLsbD_packV128 _ (32 + i) (by omega), ifF (by omega), ifT (by omega)]; simp
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight]
    rw [getLsbD_packV128 _ (64 + i) (by omega), ifF (by omega), ifF (by omega), ifT (by omega)]; simp
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight]
    rw [getLsbD_packV128 _ (96 + i) (by omega), ifF (by omega), ifF (by omega), ifF (by omega)]; simp

theorem packV128_unpackV128 (bits : V128Bits) : packV128 (unpackV128 bits) = bits := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_packV128 _ i hi]; unfold unpackV128
  by_cases h0 : i < 32
  · rw [ifT h0]; simp [h0]
  · by_cases h1 : i < 64
    · rw [ifF h0, ifT h1]; simp [show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]
    · by_cases h2 : i < 96
      · rw [ifF h0, ifF h1, ifT h2]
        simp [show i - 64 < 32 by omega, show 64 + (i - 64) = i by omega]
      · rw [ifF h0, ifF h1, ifF h2]
        simp [show i - 96 < 32 by omega, show 96 + (i - 96) = i by omega]

/-- Load 16 consecutive little-endian bytes (`v128.load`) from any aligned or unaligned `ea`. -/
def v128Load (m : Mem) (ea : Nat) : F32x4 :=
  ⟨loadF32 m ea, loadF32 m (ea + 4), loadF32 m (ea + 8), loadF32 m (ea + 12)⟩
/-- Store 4 `f32` lanes (`v128.store`) to 16 consecutive bytes `[ea, ea + 16)`. -/
def v128Store (m : Mem) (ea : Nat) (v : F32x4) : Mem :=
  storeF32 (storeF32 (storeF32 (storeF32 m ea v.l0) (ea + 4) v.l1) (ea + 8) v.l2) (ea + 12) v.l3

theorem v128Load_lane_eq_loadF32 (m : Mem) (ea : Nat) (k : Fin 4) :
    (v128Load m ea).lane k = loadF32 m (ea + 4 * k.val) := by
  rcases k with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem v128Load_v128Store_eq (m : Mem) (ea : Nat) (v : F32x4) :
    v128Load (v128Store m ea v) ea = v := by
  cases v with | mk l0 l1 l2 l3 =>
  unfold v128Load v128Store; congr 1
  · rw [loadF32_storeF32_disjoint _ _ _ _ (by omega), loadF32_storeF32_disjoint _ _ _ _ (by omega),
        loadF32_storeF32_disjoint _ _ _ _ (by omega), loadF32_storeF32_eq]
  · rw [loadF32_storeF32_disjoint _ _ _ _ (by omega), loadF32_storeF32_disjoint _ _ _ _ (by omega),
        loadF32_storeF32_eq]
  · rw [loadF32_storeF32_disjoint _ _ _ _ (by omega), loadF32_storeF32_eq]
  · exact loadF32_storeF32_eq _ _ _

theorem v128Store_outside (m : Mem) (ea x : Nat) (v : F32x4)
    (hout : x < ea ∨ ea + 16 ≤ x) : v128Store m ea v x = m x := by
  unfold v128Store
  rw [storeF32_outside _ _ _ _ (by omega), storeF32_outside _ _ _ _ (by omega),
      storeF32_outside _ _ _ _ (by omega), storeF32_outside _ _ _ _ (by omega)]

/-! ## Section 2: WASM SIMD128 `f32x4` Arithmetic (`add`/`sub`/`mul`/`div`/`splat`) -/
structure F32Oracle where
  fadd : F32Bits → F32Bits → F32Bits
  fsub : F32Bits → F32Bits → F32Bits
  fmul : F32Bits → F32Bits → F32Bits
  fdiv : F32Bits → F32Bits → F32Bits

inductive F32BinOp where | add | sub | mul | div deriving DecidableEq, Repr
def evalScalarOp (o : F32Oracle) : F32BinOp → F32Bits → F32Bits → F32Bits
  | .add => o.fadd | .sub => o.fsub | .mul => o.fmul | .div => o.fdiv
def f32x4Splat (x : F32Bits) : F32x4 := ⟨x, x, x, x⟩
def f32x4BinOp (o : F32Oracle) (op : F32BinOp) (x y : F32x4) : F32x4 :=
  let f := evalScalarOp o op
  ⟨f x.l0 y.l0, f x.l1 y.l1, f x.l2 y.l2, f x.l3 y.l3⟩

inductive WasmSimdF32Op where
  | v128Load | v128Store | f32x4Splat | f32x4Add | f32x4Sub | f32x4Mul | f32x4Div
  deriving DecidableEq, Repr
def wasmSimdSubOpcode : WasmSimdF32Op → Nat
  | .v128Load => 0 | .v128Store => 11 | .f32x4Splat => 19
  | .f32x4Add => 228 | .f32x4Sub => 229 | .f32x4Mul => 230 | .f32x4Div => 231

theorem wasmSimdSubOpcode_injective (a b : WasmSimdF32Op)
    (h : wasmSimdSubOpcode a = wasmSimdSubOpcode b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h
theorem f32x4Splat_lane (x : F32Bits) (k : Fin 4) : (f32x4Splat x).lane k = x := by
  rcases k with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
theorem f32x4BinOp_lane_exact (o : F32Oracle) (op : F32BinOp) (x y : F32x4) (k : Fin 4) :
    (f32x4BinOp o op x y).lane k = evalScalarOp o op (x.lane k) (y.lane k) := by
  rcases k with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
theorem f32x4BinOp_splat_rhs_lane_exact (o : F32Oracle) (op : F32BinOp)
    (x : F32x4) (s : F32Bits) (k : Fin 4) :
    (f32x4BinOp o op x (f32x4Splat s)).lane k = evalScalarOp o op (x.lane k) s := by
  rw [f32x4BinOp_lane_exact, f32x4Splat_lane]

/-! ## Section 3: Aligned & Unaligned Linear-Memory Bounds Safety & Trap Equivalence -/
structure LinMem where
  mem     : Mem
  byteLen : Nat
inductive ExecRes (α : Type) where | ok (val : α) | trap deriving DecidableEq, Repr

def loadF32Checked (lm : LinMem) (ea : Nat) : ExecRes F32Bits :=
  if ea + 4 ≤ lm.byteLen then .ok (loadF32 lm.mem ea) else .trap
def storeF32Checked (lm : LinMem) (ea : Nat) (w : F32Bits) : ExecRes LinMem :=
  if ea + 4 ≤ lm.byteLen then .ok ⟨storeF32 lm.mem ea w, lm.byteLen⟩ else .trap
def v128LoadChecked (lm : LinMem) (ea : Nat) : ExecRes F32x4 :=
  if ea + 16 ≤ lm.byteLen then .ok (v128Load lm.mem ea) else .trap
def v128StoreChecked (lm : LinMem) (ea : Nat) (v : F32x4) : ExecRes LinMem :=
  if ea + 16 ≤ lm.byteLen then .ok ⟨v128Store lm.mem ea v, lm.byteLen⟩ else .trap

theorem v128_bounds_iff_four_f32_bounds (ea len : Nat) :
    ea + 16 ≤ len ↔
      (ea + 4 ≤ len ∧ (ea + 4) + 4 ≤ len ∧ (ea + 8) + 4 ≤ len ∧ (ea + 12) + 4 ≤ len) := by omega

theorem v128LoadChecked_eq_four_scalar_loads (lm : LinMem) (ea : Nat) :
    (match loadF32Checked lm ea, loadF32Checked lm (ea + 4),
           loadF32Checked lm (ea + 8), loadF32Checked lm (ea + 12) with
     | .ok l0, .ok l1, .ok l2, .ok l3 => ExecRes.ok ⟨l0, l1, l2, l3⟩
     | _, _, _, _ => ExecRes.trap) = v128LoadChecked lm ea := by
  unfold loadF32Checked v128LoadChecked v128Load
  by_cases h16 : ea + 16 ≤ lm.byteLen
  · simp [h16, show ea + 4 ≤ lm.byteLen by omega, show ea + 4 + 4 ≤ lm.byteLen by omega,
          show ea + 8 + 4 ≤ lm.byteLen by omega]
  · simp [h16]

theorem v128StoreChecked_eq_four_scalar_stores (lm : LinMem) (ea : Nat) (v : F32x4) :
    (match storeF32Checked lm ea v.l0 with
     | .trap => ExecRes.trap
     | .ok lm1 => match storeF32Checked lm1 (ea + 4) v.l1 with
       | .trap => ExecRes.trap
       | .ok lm2 => match storeF32Checked lm2 (ea + 8) v.l2 with
         | .trap => ExecRes.trap
         | .ok lm3 => storeF32Checked lm3 (ea + 12) v.l3) = v128StoreChecked lm ea v := by
  unfold storeF32Checked v128StoreChecked v128Store
  by_cases h16 : ea + 16 ≤ lm.byteLen
  · simp [h16, show ea + 4 ≤ lm.byteLen by omega, show ea + 4 + 4 ≤ lm.byteLen by omega,
          show ea + 8 + 4 ≤ lm.byteLen by omega]
  · by_cases h0 : ea + 4 ≤ lm.byteLen
    · by_cases h1 : ea + 4 + 4 ≤ lm.byteLen
      · by_cases h2 : ea + 8 + 4 ≤ lm.byteLen
        · simp [h16, h0, h1, h2]
        · simp [h16, h0, h1, h2]
      · simp [h16, h0, h1]
    · simp [h16, h0]

theorem packed_f32_loop_bounds_safe (base n byteLen : Nat) (hBound : base + 4 * n ≤ byteLen) :
    (∀ t, t < n / 4 → base + 16 * t + 16 ≤ byteLen) ∧
    (∀ j, j < n % 4 → base + 4 * (4 * (n / 4) + j) + 4 ≤ byteLen) := by
  constructor <;> intro idx hIdx <;> omega

/-! ## Section 4: Non-Aliasing (`QuadSafe`), Vector Step & Scalar Loop Equivalence -/
def QuadSafe (d s : Nat) : Prop := d = s ∨ d + 16 ≤ s ∨ s + 16 ≤ d

def scalarStepBin (o : F32Oracle) (op : F32BinOp) (d a b : Nat) (m : Mem) (i : Nat) : Mem :=
  storeF32 m (d + 4 * i) (evalScalarOp o op (loadF32 m (a + 4 * i)) (loadF32 m (b + 4 * i)))
def vecStepBin (o : F32Oracle) (op : F32BinOp) (d a b : Nat) (m : Mem) (i : Nat) : Mem :=
  v128Store m (d + 4 * i) (f32x4BinOp o op (v128Load m (a + 4 * i)) (v128Load m (b + 4 * i)))
def scalarStepSplat (o : F32Oracle) (op : F32BinOp) (d a : Nat) (s : F32Bits)
    (m : Mem) (i : Nat) : Mem :=
  storeF32 m (d + 4 * i) (evalScalarOp o op (loadF32 m (a + 4 * i)) s)
def vecStepSplat (o : F32Oracle) (op : F32BinOp) (d a : Nat) (s : F32Bits)
    (m : Mem) (i : Nat) : Mem :=
  v128Store m (d + 4 * i) (f32x4BinOp o op (v128Load m (a + 4 * i)) (f32x4Splat s))

private theorem loadF32_after_lane_store (m : Mem) (d s i j k : Nat) (w : F32Bits)
    (hSafe : QuadSafe d s) (hjk : j < k) (hk : k < 4) :
    loadF32 (storeF32 m (d + 4 * (i + j)) w) (s + 4 * (i + k)) = loadF32 m (s + 4 * (i + k)) := by
  apply loadF32_storeF32_disjoint; rcases hSafe with rfl | hle | hge <;> omega

private theorem loadF32_after1 (m : Mem) (d s i : Nat) (w0 : F32Bits) (hS : QuadSafe d s) :
    loadF32 (storeF32 m (d + 4 * i) w0) (s + 4 * (i + 1)) = loadF32 m (s + 4 * (i + 1)) := by
  simpa [Nat.add_zero] using loadF32_after_lane_store m d s i 0 1 w0 hS (by omega) (by omega)

private theorem loadF32_after2 (m : Mem) (d s i : Nat) (w0 w1 : F32Bits) (hS : QuadSafe d s) :
    loadF32 (storeF32 (storeF32 m (d + 4 * i) w0) (d + 4 * (i + 1)) w1) (s + 4 * (i + 2)) =
      loadF32 m (s + 4 * (i + 2)) := by
  rw [loadF32_after_lane_store _ d s i 1 2 w1 hS (by omega) (by omega)]
  simpa [Nat.add_zero] using loadF32_after_lane_store m d s i 0 2 w0 hS (by omega) (by omega)

private theorem loadF32_after3 (m : Mem) (d s i : Nat) (w0 w1 w2 : F32Bits) (hS : QuadSafe d s) :
    loadF32 (storeF32 (storeF32 (storeF32 m (d + 4 * i) w0) (d + 4 * (i + 1)) w1)
      (d + 4 * (i + 2)) w2) (s + 4 * (i + 3)) = loadF32 m (s + 4 * (i + 3)) := by
  rw [loadF32_after_lane_store _ d s i 2 3 w2 hS (by omega) (by omega),
      loadF32_after_lane_store _ d s i 1 3 w1 hS (by omega) (by omega)]
  simpa [Nat.add_zero] using loadF32_after_lane_store m d s i 0 3 w0 hS (by omega) (by omega)

theorem vecStepBin_eq_four_scalarSteps (o : F32Oracle) (op : F32BinOp)
    (d a b : Nat) (m : Mem) (i : Nat) (hA : QuadSafe d a) (hB : QuadSafe d b) :
    vecStepBin o op d a b m i =
      scalarStepBin o op d a b (scalarStepBin o op d a b
        (scalarStepBin o op d a b (scalarStepBin o op d a b m i) (i + 1)) (i + 2)) (i + 3) := by
  unfold vecStepBin v128Store f32x4BinOp v128Load scalarStepBin; dsimp only
  rw [loadF32_after1 m d a i _ hA, loadF32_after1 m d b i _ hB,
      loadF32_after2 m d a i _ _ hA, loadF32_after2 m d b i _ _ hB,
      loadF32_after3 m d a i _ _ _ hA, loadF32_after3 m d b i _ _ _ hB,
      show d + 4 * i + 4 = d + 4 * (i + 1) by omega, show d + 4 * i + 8 = d + 4 * (i + 2) by omega,
      show d + 4 * i + 12 = d + 4 * (i + 3) by omega, show a + 4 * i + 4 = a + 4 * (i + 1) by omega,
      show a + 4 * i + 8 = a + 4 * (i + 2) by omega, show a + 4 * i + 12 = a + 4 * (i + 3) by omega,
      show b + 4 * i + 4 = b + 4 * (i + 1) by omega, show b + 4 * i + 8 = b + 4 * (i + 2) by omega,
      show b + 4 * i + 12 = b + 4 * (i + 3) by omega]

theorem vecStepSplat_eq_four_scalarSteps (o : F32Oracle) (op : F32BinOp)
    (d a : Nat) (s : F32Bits) (m : Mem) (i : Nat) (hA : QuadSafe d a) :
    vecStepSplat o op d a s m i =
      scalarStepSplat o op d a s (scalarStepSplat o op d a s
        (scalarStepSplat o op d a s (scalarStepSplat o op d a s m i) (i + 1)) (i + 2)) (i + 3) := by
  unfold vecStepSplat v128Store f32x4BinOp v128Load f32x4Splat scalarStepSplat; dsimp only
  rw [loadF32_after1 m d a i _ hA, loadF32_after2 m d a i _ _ hA, loadF32_after3 m d a i _ _ _ hA,
      show d + 4 * i + 4 = d + 4 * (i + 1) by omega, show d + 4 * i + 8 = d + 4 * (i + 2) by omega,
      show d + 4 * i + 12 = d + 4 * (i + 3) by omega, show a + 4 * i + 4 = a + 4 * (i + 1) by omega,
      show a + 4 * i + 8 = a + 4 * (i + 2) by omega, show a + 4 * i + 12 = a + 4 * (i + 3) by omega]

/-! ## Section 5: Whole-Loop `n / 4` + `n % 4` Epilogue, Bounds Safety & Master Theorem -/
def execScalarLoopBin (o : F32Oracle) (op : F32BinOp) (d a b : Nat) (m : Mem) (start : Nat) : Nat → Mem
  | 0 => m | k + 1 => execScalarLoopBin o op d a b (scalarStepBin o op d a b m start) (start + 1) k
def execVecTripsBin (o : F32Oracle) (op : F32BinOp) (d a b : Nat) (m : Mem) (start : Nat) : Nat → Mem
  | 0 => m | t + 1 => execVecTripsBin o op d a b (vecStepBin o op d a b m start) (start + 4) t
def execVecWithEpilogueBin (o : F32Oracle) (op : F32BinOp) (d a b : Nat) (m : Mem) (n : Nat) : Mem :=
  execScalarLoopBin o op d a b (execVecTripsBin o op d a b m 0 (n / 4)) (4 * (n / 4)) (n % 4)
def execScalarLoopSplat (o : F32Oracle) (op : F32BinOp) (d a : Nat) (s : F32Bits) (m : Mem)
    (start : Nat) : Nat → Mem
  | 0 => m | k + 1 => execScalarLoopSplat o op d a s (scalarStepSplat o op d a s m start) (start + 1) k
def execVecTripsSplat (o : F32Oracle) (op : F32BinOp) (d a : Nat) (s : F32Bits) (m : Mem)
    (start : Nat) : Nat → Mem
  | 0 => m | t + 1 => execVecTripsSplat o op d a s (vecStepSplat o op d a s m start) (start + 4) t
def execVecWithEpilogueSplat (o : F32Oracle) (op : F32BinOp) (d a : Nat) (s : F32Bits)
    (m : Mem) (n : Nat) : Mem :=
  execScalarLoopSplat o op d a s (execVecTripsSplat o op d a s m 0 (n / 4)) (4 * (n / 4)) (n % 4)

theorem execScalarLoopBin_add (o : F32Oracle) (op : F32BinOp) (d a b : Nat)
    (m : Mem) (start len1 len2 : Nat) :
    execScalarLoopBin o op d a b (execScalarLoopBin o op d a b m start len1)
      (start + len1) len2 = execScalarLoopBin o op d a b m start (len1 + len2) := by
  induction len1 generalizing m start with
  | zero => simp [execScalarLoopBin]
  | succ k ih =>
      simp only [execScalarLoopBin, show k + 1 + len2 = (k + len2) + 1 by omega]
      rw [show start + (k + 1) = (start + 1) + k by omega]
      exact ih (scalarStepBin o op d a b m start) (start + 1)

theorem execScalarLoopSplat_add (o : F32Oracle) (op : F32BinOp) (d a : Nat) (s : F32Bits)
    (m : Mem) (start len1 len2 : Nat) :
    execScalarLoopSplat o op d a s (execScalarLoopSplat o op d a s m start len1)
      (start + len1) len2 = execScalarLoopSplat o op d a s m start (len1 + len2) := by
  induction len1 generalizing m start with
  | zero => simp [execScalarLoopSplat]
  | succ k ih =>
      simp only [execScalarLoopSplat, show k + 1 + len2 = (k + len2) + 1 by omega]
      rw [show start + (k + 1) = (start + 1) + k by omega]
      exact ih (scalarStepSplat o op d a s m start) (start + 1)

theorem execVecTripsBin_eq_scalarLoop (o : F32Oracle) (op : F32BinOp) (d a b : Nat)
    (m : Mem) (start trips : Nat) (hA : QuadSafe d a) (hB : QuadSafe d b) :
    execVecTripsBin o op d a b m start trips =
      execScalarLoopBin o op d a b m start (4 * trips) := by
  induction trips generalizing m start with
  | zero => rfl
  | succ t ih =>
      simp only [execVecTripsBin]
      rw [ih, vecStepBin_eq_four_scalarSteps o op d a b m start hA hB,
          show 4 * (t + 1) = 4 * t + 4 by omega]
      simp [execScalarLoopBin, Nat.add_assoc]

theorem execVecTripsSplat_eq_scalarLoop (o : F32Oracle) (op : F32BinOp) (d a : Nat)
    (s : F32Bits) (m : Mem) (start trips : Nat) (hA : QuadSafe d a) :
    execVecTripsSplat o op d a s m start trips =
      execScalarLoopSplat o op d a s m start (4 * trips) := by
  induction trips generalizing m start with
  | zero => rfl
  | succ t ih =>
      simp only [execVecTripsSplat]
      rw [ih, vecStepSplat_eq_four_scalarSteps o op d a s m start hA,
          show 4 * (t + 1) = 4 * t + 4 by omega]
      simp [execScalarLoopSplat, Nat.add_assoc]

/-- Main Theorem 1: WASM SIMD128 `f32x4` (`add`/`sub`/`mul`/`div`) + `n % 4` scalar epilogue
    is bit-exact and byte-for-byte identical to the scalar packed-`[f32]` loop. -/
theorem wasm_f32x4_binop_loop_bit_exact (o : F32Oracle) (op : F32BinOp)
    (d a b : Nat) (m : Mem) (n : Nat) (hA : QuadSafe d a) (hB : QuadSafe d b) :
    execVecWithEpilogueBin o op d a b m n = execScalarLoopBin o op d a b m 0 n := by
  unfold execVecWithEpilogueBin
  rw [execVecTripsBin_eq_scalarLoop o op d a b m 0 (n / 4) hA hB]
  simpa [Nat.zero_add, Nat.div_add_mod n 4] using
    execScalarLoopBin_add o op d a b m 0 (4 * (n / 4)) (n % 4)

/-- Main Theorem 2: WASM SIMD128 `f32x4.splat` + `f32x4.<op>` + `n % 4` scalar epilogue
    is bit-exact and byte-for-byte identical to the scalar packed-`[f32]` loop. -/
theorem wasm_f32x4_splat_loop_bit_exact (o : F32Oracle) (op : F32BinOp)
    (d a : Nat) (s : F32Bits) (m : Mem) (n : Nat) (hA : QuadSafe d a) :
    execVecWithEpilogueSplat o op d a s m n = execScalarLoopSplat o op d a s m 0 n := by
  unfold execVecWithEpilogueSplat
  rw [execVecTripsSplat_eq_scalarLoop o op d a s m 0 (n / 4) hA]
  simpa [Nat.zero_add, Nat.div_add_mod n 4] using
    execScalarLoopSplat_add o op d a s m 0 (4 * (n / 4)) (n % 4)

theorem frame_preserved_outside_dst (o : F32Oracle) (op : F32BinOp)
    (d a b : Nat) (m : Mem) (start len x : Nat)
    (hout : x < d + 4 * start ∨ d + 4 * (start + len) ≤ x) :
    execScalarLoopBin o op d a b m start len x = m x := by
  induction len generalizing m start with
  | zero => rfl
  | succ k ih =>
      simp only [execScalarLoopBin]
      rw [ih (scalarStepBin o op d a b m start) (start + 1) (by omega)]
      unfold scalarStepBin; exact storeF32_outside m (d + 4 * start) x _ (by omega)

theorem inplace_aliasing_bit_exact (o : F32Oracle) (op : F32BinOp)
    (a b : Nat) (m : Mem) (n : Nat) (hB : QuadSafe a b) :
    execVecWithEpilogueBin o op a a b m n = execScalarLoopBin o op a a b m 0 n ∧
    execVecWithEpilogueBin o op a a a m n = execScalarLoopBin o op a a a m 0 n :=
  ⟨wasm_f32x4_binop_loop_bit_exact o op a a b m n (Or.inl rfl) hB,
   wasm_f32x4_binop_loop_bit_exact o op a a a m n (Or.inl rfl) (Or.inl rfl)⟩

private def add1Oracle : F32Oracle :=
  { fadd := fun x y => x + y, fsub := fun x y => x - y,
    fmul := fun x y => x * y, fdiv := fun x _ => x }
private def initOverlapMem : Mem := storeF32 (fun _ => 0) 0 (1 : F32Bits)

/-- Negative Control 1: Shifted overlap (`d = a + 4`) breaks 4-lane SIMD equivalence. -/
theorem shifted_overlap_breaks_f32x4_equiv :
    loadF32 (vecStepBin add1Oracle .add 4 0 0 initOverlapMem 0) 8 ≠
    loadF32 (execScalarLoopBin add1Oracle .add 4 0 0 initOverlapMem 0 4) 8 := by decide

/-- Negative Control 2: Unaligned `v128.load` (`ea = 13`) traps on OOB and succeeds in-bounds. -/
theorem unaligned_v128_oob_trap_and_inbounds_witness :
    v128LoadChecked ⟨fun _ => 0, 28⟩ 13 = .trap ∧
    v128LoadChecked ⟨fun _ => 0, 29⟩ 13 = .ok ⟨0, 0, 0, 0⟩ := by decide

/-- Master W108 Soundness Theorem: bundles bit-exact `f32x4` binary (`add`/`sub`/`mul`/`div`)
    and `f32x4.splat` loop + `n % 4` epilogue equivalence, aligned/unaligned linear-memory
    bounds safety, frame preservation, and the shifted-overlap negative control. -/
theorem w108_wasm_simd128_f32x4_master_soundness
    (o : F32Oracle) (op : F32BinOp) (d a b : Nat) (s : F32Bits) (lm : LinMem) (n : Nat)
    (hA : QuadSafe d a) (hB : QuadSafe d b)
    (hBd : d + 4 * n ≤ lm.byteLen) (hBa : a + 4 * n ≤ lm.byteLen) (hBb : b + 4 * n ≤ lm.byteLen) :
    execVecWithEpilogueBin o op d a b lm.mem n = execScalarLoopBin o op d a b lm.mem 0 n ∧
    execVecWithEpilogueSplat o op d a s lm.mem n = execScalarLoopSplat o op d a s lm.mem 0 n ∧
    (∀ t, t < n / 4 →
      d + 16 * t + 16 ≤ lm.byteLen ∧ a + 16 * t + 16 ≤ lm.byteLen ∧ b + 16 * t + 16 ≤ lm.byteLen) ∧
    (∀ j, j < n % 4 →
      d + 4 * (4 * (n / 4) + j) + 4 ≤ lm.byteLen ∧
      a + 4 * (4 * (n / 4) + j) + 4 ≤ lm.byteLen ∧
      b + 4 * (4 * (n / 4) + j) + 4 ≤ lm.byteLen) ∧
    (∀ x, x < d ∨ d + 4 * n ≤ x → execVecWithEpilogueBin o op d a b lm.mem n x = lm.mem x) ∧
    (loadF32 (vecStepBin add1Oracle .add 4 0 0 initOverlapMem 0) 8 ≠
     loadF32 (execScalarLoopBin add1Oracle .add 4 0 0 initOverlapMem 0 4) 8) := by
  refine ⟨wasm_f32x4_binop_loop_bit_exact o op d a b lm.mem n hA hB,
          wasm_f32x4_splat_loop_bit_exact o op d a s lm.mem n hA,
          fun t ht => ⟨(packed_f32_loop_bounds_safe d n lm.byteLen hBd).1 t ht,
                       (packed_f32_loop_bounds_safe a n lm.byteLen hBa).1 t ht,
                       (packed_f32_loop_bounds_safe b n lm.byteLen hBb).1 t ht⟩,
          fun j hj => ⟨(packed_f32_loop_bounds_safe d n lm.byteLen hBd).2 j hj,
                       (packed_f32_loop_bounds_safe a n lm.byteLen hBa).2 j hj,
                       (packed_f32_loop_bounds_safe b n lm.byteLen hBb).2 j hj⟩,
          fun x hx => ?_, shifted_overlap_breaks_f32x4_equiv⟩
  rw [wasm_f32x4_binop_loop_bit_exact o op d a b lm.mem n hA hB]
  exact frame_preserved_outside_dst o op d a b lm.mem 0 n x (by simpa using hx)

end ZedVerify.W108WasmSimd128F32x4Sound
