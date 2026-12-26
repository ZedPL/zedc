/-
  Wave 96 — Zero-Trust Lean 4.36 Formal Proof (`w96_lean_11_x64_avx2_sound`)
  Repository: ZedPL/zedc — Module: verify/lean/zed_x64_avx2_fma_sound.lean
  Proves lane-wise and whole-array bit-exact equivalence of 4-wide x86-64 AVX2
  non-FMA (`vaddpd`/`vmulpd`) loop vectorization with scalar tail epilogue
  against the scalar reference loop over arbitrary-length arrays `n`, including
  `4 * (n / 4) + n % 4 = n` index coverage, frame preservation, in-place
  aliasing soundness, and negative-control counterexamples.
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/zed_x64_avx2_fma_sound.lean
-/

namespace ZedVerify.X64Avx2NonFmaSound

/-! ## Section 1: Bit-Exact IEEE-754 `f64` Oracle & 4-Wide AVX2 YMM Model -/

/-- Raw 64-bit IEEE-754 binary64 bit pattern (preserves `-0.0`, subnormals, NaNs). -/
abbrev F64Bits := UInt64

/-- Abstract bit-exact IEEE-754 scalar oracle (`vaddsd`, `vmulsd`, `vfmadd213sd`). -/
structure F64Ops where
  add : F64Bits → F64Bits → F64Bits
  mul : F64Bits → F64Bits → F64Bits
  fma : F64Bits → F64Bits → F64Bits → F64Bits

/-- 256-bit AVX2 YMM register holding four 64-bit IEEE-754 lanes. -/
structure Ymm4 where
  l0 : F64Bits
  l1 : F64Bits
  l2 : F64Bits
  l3 : F64Bits
  deriving DecidableEq, Repr

def Ymm4.lane (v : Ymm4) : Fin 4 → F64Bits
  | ⟨0, _⟩ => v.l0 | ⟨1, _⟩ => v.l1 | ⟨2, _⟩ => v.l2 | ⟨3, _⟩ => v.l3

def vaddpd (ops : F64Ops) (x y : Ymm4) : Ymm4 :=
  ⟨ops.add x.l0 y.l0, ops.add x.l1 y.l1, ops.add x.l2 y.l2, ops.add x.l3 y.l3⟩

def vmulpd (ops : F64Ops) (x y : Ymm4) : Ymm4 :=
  ⟨ops.mul x.l0 y.l0, ops.mul x.l1 y.l1, ops.mul x.l2 y.l2, ops.mul x.l3 y.l3⟩

def vfmadd213pd (ops : F64Ops) (a b c : Ymm4) : Ymm4 :=
  ⟨ops.fma a.l0 b.l0 c.l0, ops.fma a.l1 b.l1 c.l1,
   ops.fma a.l2 b.l2 c.l2, ops.fma a.l3 b.l3 c.l3⟩

theorem vaddpd_lane (ops : F64Ops) (x y : Ymm4) (k : Fin 4) :
    (vaddpd ops x y).lane k = ops.add (x.lane k) (y.lane k) := by
  rcases k with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem vmulpd_lane (ops : F64Ops) (x y : Ymm4) (k : Fin 4) :
    (vmulpd ops x y).lane k = ops.mul (x.lane k) (y.lane k) := by
  rcases k with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- Non-FMA unfused `vaddpd (vmulpd a b) c` matches scalar `add (mul a b) c` per lane. -/
theorem vaddpd_vmulpd_unfused_lane (ops : F64Ops) (a b c : Ymm4) (k : Fin 4) :
    (vaddpd ops (vmulpd ops a b) c).lane k =
      ops.add (ops.mul (a.lane k) (b.lane k)) (c.lane k) := by
  rw [vaddpd_lane, vmulpd_lane]

/-! ## Section 2: Exact Index Coverage `4 * (n / 4) + n % 4 = n` -/

def vecTrips (n : Nat) : Nat := n / 4
def vecEnd (n : Nat) : Nat := 4 * (n / 4)
def tailLen (n : Nat) : Nat := n % 4

theorem index_coverage_eq (n : Nat) : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
theorem vecEnd_add_tailLen (n : Nat) : vecEnd n + tailLen n = n := index_coverage_eq n
theorem tailLen_lt_four (n : Nat) : tailLen n < 4 := Nat.mod_lt n (by decide)
theorem vecEnd_le (n : Nat) : vecEnd n ≤ n := by unfold vecEnd; omega

theorem vec_chunk_in_bounds (n t : Nat) (ht : t < vecTrips n) (r : Fin 4) :
    4 * t + r.val < n := by
  unfold vecTrips at ht; have hr : r.val < 4 := r.isLt; omega

theorem tail_idx_in_bounds (n s : Nat) (hs : s < tailLen n) : vecEnd n + s < n := by
  unfold vecEnd tailLen at *; omega

theorem main_tail_disjoint (n t s : Nat) (ht : t < vecTrips n) (r : Fin 4) :
    4 * t + r.val ≠ vecEnd n + s := by
  unfold vecTrips vecEnd at *; have hr : r.val < 4 := r.isLt; omega

/-- Every `i < n` belongs either to a 4-wide AVX2 `(trip, lane)` pair or a tail offset. -/
theorem index_partition_coverage (n i : Nat) (hi : i < n) :
    (i < vecEnd n ∧ ∃ (t : Nat) (r : Fin 4), t < vecTrips n ∧ 4 * t + r.val = i) ∨
    (vecEnd n ≤ i ∧ ∃ s : Nat, s < tailLen n ∧ vecEnd n + s = i) := by
  unfold vecEnd vecTrips tailLen
  by_cases h : i < 4 * (n / 4)
  · left
    exact ⟨h, i / 4, ⟨i % 4, Nat.mod_lt i (by decide)⟩, by omega, Nat.div_add_mod i 4⟩
  · right
    exact ⟨by omega, i - 4 * (n / 4), by omega, by omega⟩

/-! ## Section 3: Unaligned Vector Load/Store & Kernel Semantics -/

inductive VecKernel where | vadd | vmul | vmulAddUnfused deriving DecidableEq, Repr

def arrGetD (arr : Array F64Bits) (i : Nat) : F64Bits :=
  if h : i < arr.size then arr[i] else 0

def evalScalarElem (ops : F64Ops) (k : VecKernel) (a b c : Array F64Bits) (i : Nat) : F64Bits :=
  match k with
  | .vadd => ops.add (arrGetD a i) (arrGetD b i)
  | .vmul => ops.mul (arrGetD a i) (arrGetD b i)
  | .vmulAddUnfused => ops.add (ops.mul (arrGetD a i) (arrGetD b i)) (arrGetD c i)

def loadYmm4 (arr : Array F64Bits) (base : Nat) : Ymm4 :=
  ⟨arrGetD arr base, arrGetD arr (base + 1), arrGetD arr (base + 2), arrGetD arr (base + 3)⟩

theorem loadYmm4_lane (arr : Array F64Bits) (base : Nat) (r : Fin 4) :
    (loadYmm4 arr base).lane r = arrGetD arr (base + r.val) := by
  rcases r with ⟨r, hr⟩; match r, hr with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

def evalAvx2Chunk (ops : F64Ops) (k : VecKernel) (a b c : Array F64Bits) (base : Nat) : Ymm4 :=
  match k with
  | .vadd => vaddpd ops (loadYmm4 a base) (loadYmm4 b base)
  | .vmul => vmulpd ops (loadYmm4 a base) (loadYmm4 b base)
  | .vmulAddUnfused =>
      vaddpd ops (vmulpd ops (loadYmm4 a base) (loadYmm4 b base)) (loadYmm4 c base)

/-- Lane-wise equivalence: lane `r` of `evalAvx2Chunk` equals `evalScalarElem` at `base + r`. -/
theorem evalAvx2Chunk_lane (ops : F64Ops) (k : VecKernel)
    (a b c : Array F64Bits) (base : Nat) (r : Fin 4) :
    (evalAvx2Chunk ops k a b c base).lane r = evalScalarElem ops k a b c (base + r.val) := by
  cases k with
  | vadd => simp only [evalAvx2Chunk, evalScalarElem, vaddpd_lane, loadYmm4_lane]
  | vmul => simp only [evalAvx2Chunk, evalScalarElem, vmulpd_lane, loadYmm4_lane]
  | vmulAddUnfused =>
      simp only [evalAvx2Chunk, evalScalarElem, vaddpd_vmulpd_unfused_lane, loadYmm4_lane]

def storeYmm4 (dst : Array F64Bits) (base : Nat) (v : Ymm4) : Array F64Bits :=
  (((dst.setIfInBounds base v.l0).setIfInBounds (base + 1) v.l1).setIfInBounds
    (base + 2) v.l2).setIfInBounds (base + 3) v.l3

theorem storeYmm4_size (dst : Array F64Bits) (base : Nat) (v : Ymm4) :
    (storeYmm4 dst base v).size = dst.size := by simp [storeYmm4]

theorem getElem_setIfInBounds_eq (arr : Array F64Bits) (i j : Nat) (x : F64Bits)
    (hj : j < (arr.setIfInBounds i x).size) :
    (arr.setIfInBounds i x)[j] = if j = i then x else arr[j]'(by simpa using hj) := by
  have hj' : j < arr.size := by simpa using hj
  by_cases hji : j = i
  · subst hji; simp [Array.getElem_setIfInBounds_self]
  · have hij : i ≠ j := Ne.symm hji
    simp [Array.getElem_setIfInBounds_ne hj' hij, hji]

theorem storeYmm4_getElem (dst : Array F64Bits) (base : Nat) (v : Ymm4)
    (j : Nat) (hj : j < (storeYmm4 dst base v).size) :
    (storeYmm4 dst base v)[j] =
      if h : base ≤ j ∧ j < base + 4 then v.lane ⟨j - base, by omega⟩
      else dst[j]'(by simpa [storeYmm4_size] using hj) := by
  unfold storeYmm4 at hj ⊢
  rw [getElem_setIfInBounds_eq, getElem_setIfInBounds_eq,
      getElem_setIfInBounds_eq, getElem_setIfInBounds_eq]
  by_cases h3 : j = base + 3
  · subst h3; have hlt : base ≤ base + 3 ∧ base + 3 < base + 4 := by omega
    simp [hlt, Ymm4.lane]
  · by_cases h2 : j = base + 2
    · subst h2; have hlt : base ≤ base + 2 ∧ base + 2 < base + 4 := by omega
      simp [hlt, Ymm4.lane]
    · by_cases h1 : j = base + 1
      · subst h1; have hlt : base ≤ base + 1 ∧ base + 1 < base + 4 := by omega
        simp [hlt, Ymm4.lane]
      · by_cases h0 : j = base
        · subst h0; have hlt : j ≤ j ∧ j < j + 4 := by omega
          simp [hlt, Ymm4.lane]
        · have hnot : ¬ (base ≤ j ∧ j < base + 4) := by omega
          simp [h3, h2, h1, h0, hnot]

/-! ## Section 4: Scalar Reference Loop vs. 4-Wide AVX2 + Scalar Tail Loop -/

def scalarLoopAux (ops : F64Ops) (k : VecKernel)
    (a b c dst : Array F64Bits) (start : Nat) : Nat → Array F64Bits
  | 0 => dst
  | count + 1 =>
      (scalarLoopAux ops k a b c dst start count).setIfInBounds
        (start + count) (evalScalarElem ops k a b c (start + count))

def scalarLoop (ops : F64Ops) (k : VecKernel)
    (a b c dst : Array F64Bits) (n : Nat) : Array F64Bits :=
  scalarLoopAux ops k a b c dst 0 n

def avx2MainLoop (ops : F64Ops) (k : VecKernel)
    (a b c dst : Array F64Bits) : Nat → Array F64Bits
  | 0 => dst
  | trips + 1 =>
      storeYmm4 (avx2MainLoop ops k a b c dst trips) (4 * trips)
        (evalAvx2Chunk ops k a b c (4 * trips))

def avx2VectorizedLoop (ops : F64Ops) (k : VecKernel)
    (a b c dst : Array F64Bits) (n : Nat) : Array F64Bits :=
  scalarLoopAux ops k a b c (avx2MainLoop ops k a b c dst (vecTrips n)) (vecEnd n) (tailLen n)

theorem scalarLoopAux_size (ops : F64Ops) (k : VecKernel)
    (a b c dst : Array F64Bits) (start count : Nat) :
    (scalarLoopAux ops k a b c dst start count).size = dst.size := by
  induction count with | zero => rfl | succ _ ih => simp [scalarLoopAux, ih]

theorem scalarLoop_size (ops : F64Ops) (k : VecKernel)
    (a b c dst : Array F64Bits) (n : Nat) :
    (scalarLoop ops k a b c dst n).size = dst.size :=
  scalarLoopAux_size ops k a b c dst 0 n

theorem avx2MainLoop_size (ops : F64Ops) (k : VecKernel)
    (a b c dst : Array F64Bits) (trips : Nat) :
    (avx2MainLoop ops k a b c dst trips).size = dst.size := by
  induction trips with | zero => rfl | succ _ ih => simp [avx2MainLoop, storeYmm4_size, ih]

theorem avx2VectorizedLoop_size (ops : F64Ops) (k : VecKernel)
    (a b c dst : Array F64Bits) (n : Nat) :
    (avx2VectorizedLoop ops k a b c dst n).size = dst.size := by
  simp [avx2VectorizedLoop, scalarLoopAux_size, avx2MainLoop_size]

theorem scalarLoopAux_getElem (ops : F64Ops) (k : VecKernel)
    (a b c dst : Array F64Bits) (start count j : Nat)
    (hj : j < (scalarLoopAux ops k a b c dst start count).size) :
    (scalarLoopAux ops k a b c dst start count)[j] =
      if start ≤ j ∧ j < start + count then evalScalarElem ops k a b c j
      else dst[j]'(by simpa [scalarLoopAux_size] using hj) := by
  induction count with
  | zero =>
      simp only [scalarLoopAux, Nat.add_zero]
      have hnot : ¬ (start ≤ j ∧ j < start) := by omega
      simp [hnot]
  | succ m ih =>
      simp only [scalarLoopAux] at hj ⊢
      rw [getElem_setIfInBounds_eq]
      by_cases hjm : j = start + m
      · subst hjm
        have hcond : start ≤ start + m ∧ start + m < start + (m + 1) := by omega
        simp [hcond]
      · have hjm' : j < (scalarLoopAux ops k a b c dst start m).size := by simpa using hj
        simp only [hjm, ↓reduceIte, ih hjm']
        by_cases hlt : start ≤ j ∧ j < start + m
        · have hlt' : start ≤ j ∧ j < start + (m + 1) := by omega
          simp [hlt, hlt']
        · have hnot' : ¬ (start ≤ j ∧ j < start + (m + 1)) := by omega
          simp [hlt, hnot']

theorem avx2MainLoop_getElem (ops : F64Ops) (k : VecKernel)
    (a b c dst : Array F64Bits) (trips j : Nat)
    (hj : j < (avx2MainLoop ops k a b c dst trips).size) :
    (avx2MainLoop ops k a b c dst trips)[j] =
      if j < 4 * trips then evalScalarElem ops k a b c j
      else dst[j]'(by simpa [avx2MainLoop_size] using hj) := by
  induction trips with
  | zero => simp [avx2MainLoop]
  | succ t ih =>
      simp only [avx2MainLoop] at hj ⊢
      rw [storeYmm4_getElem]
      by_cases hcur : 4 * t ≤ j ∧ j < 4 * t + 4
      · simp only [hcur, evalAvx2Chunk_lane]
        have hidx : 4 * t + (j - 4 * t) = j := by omega
        have hlt : j < 4 * (t + 1) := by omega
        simp [hidx, hlt]
      · simp only [hcur, ↓reduceDIte]
        have hjt : j < (avx2MainLoop ops k a b c dst t).size := by
          simpa [storeYmm4_size] using hj
        rw [ih hjt]
        by_cases hprev : j < 4 * t
        · have hlt : j < 4 * (t + 1) := by omega
          simp [hprev, hlt]
        · have hnot : ¬ (j < 4 * (t + 1)) := by omega
          simp [hprev, hnot]

/-! ## Section 5: Whole-Loop Equivalence & Frame Preservation -/

theorem avx2VectorizedLoop_getElem (ops : F64Ops) (k : VecKernel)
    (a b c dst : Array F64Bits) (n j : Nat)
    (hj : j < (avx2VectorizedLoop ops k a b c dst n).size) :
    (avx2VectorizedLoop ops k a b c dst n)[j] =
      (scalarLoop ops k a b c dst n)[j]'(by
        simpa [avx2VectorizedLoop_size, scalarLoop_size] using hj) := by
  unfold avx2VectorizedLoop at hj ⊢
  unfold scalarLoop
  rw [scalarLoopAux_getElem, scalarLoopAux_getElem]
  have hcov : vecEnd n + tailLen n = n := vecEnd_add_tailLen n
  by_cases htail : vecEnd n ≤ j ∧ j < vecEnd n + tailLen n
  · have hjn : j < n := by omega
    simp [htail, hjn]
  · simp only [htail, ↓reduceIte]
    rw [avx2MainLoop_getElem]
    have h4t : 4 * vecTrips n = vecEnd n := rfl
    rw [h4t]
    by_cases hmain : j < vecEnd n
    · have hjn : j < n := by omega
      simp [hmain, hjn]
    · have hnj : ¬ j < n := by omega
      simp [hmain, hnj]

/-- Main Theorem: exact `Array` equality between the 4-wide AVX2 non-FMA loop
    with scalar tail epilogue and the original scalar loop for arbitrary `n`. -/
theorem avx2VectorizedLoop_eq_scalarLoop (ops : F64Ops) (k : VecKernel)
    (a b c dst : Array F64Bits) (n : Nat) :
    avx2VectorizedLoop ops k a b c dst n = scalarLoop ops k a b c dst n := by
  apply Array.ext
  · rw [avx2VectorizedLoop_size, scalarLoop_size]
  · intro j h1 _; exact avx2VectorizedLoop_getElem ops k a b c dst n j h1

/-- Out-of-bounds frame preservation: indices `j ≥ n` in `dst` are never overwritten. -/
theorem avx2VectorizedLoop_frame_preserved (ops : F64Ops) (k : VecKernel)
    (a b c dst : Array F64Bits) (n j : Nat) (hjn : n ≤ j) (hj : j < dst.size) :
    (avx2VectorizedLoop ops k a b c dst n)[j]'(by
      simpa [avx2VectorizedLoop_size] using hj) = dst[j] := by
  rw [avx2VectorizedLoop_getElem]; unfold scalarLoop; rw [scalarLoopAux_getElem]
  have hnot : ¬ (0 ≤ j ∧ j < 0 + n) := by omega
  simp only [hnot, ↓reduceIte]

theorem avx2_vaddpd_loop_equiv (ops : F64Ops) (a b c dst : Array F64Bits) (n : Nat) :
    avx2VectorizedLoop ops .vadd a b c dst n = scalarLoop ops .vadd a b c dst n :=
  avx2VectorizedLoop_eq_scalarLoop ops .vadd a b c dst n

theorem avx2_vmulpd_loop_equiv (ops : F64Ops) (a b c dst : Array F64Bits) (n : Nat) :
    avx2VectorizedLoop ops .vmul a b c dst n = scalarLoop ops .vmul a b c dst n :=
  avx2VectorizedLoop_eq_scalarLoop ops .vmul a b c dst n

theorem avx2_unfused_muladd_loop_equiv (ops : F64Ops)
    (a b c dst : Array F64Bits) (n : Nat) :
    avx2VectorizedLoop ops .vmulAddUnfused a b c dst n =
      scalarLoop ops .vmulAddUnfused a b c dst n :=
  avx2VectorizedLoop_eq_scalarLoop ops .vmulAddUnfused a b c dst n

/-! ## Section 6: In-Place Aliasing Equivalence (`a[i] := op a[i] b[i]`) -/

def scalarInPlaceAux (ops : F64Ops) (k : VecKernel)
    (b c a : Array F64Bits) (start : Nat) : Nat → Array F64Bits
  | 0 => a
  | count + 1 =>
      let a' := scalarInPlaceAux ops k b c a start count
      a'.setIfInBounds (start + count) (evalScalarElem ops k a' b c (start + count))

def avx2InPlaceMain (ops : F64Ops) (k : VecKernel)
    (b c a : Array F64Bits) : Nat → Array F64Bits
  | 0 => a
  | trips + 1 =>
      let a' := avx2InPlaceMain ops k b c a trips
      storeYmm4 a' (4 * trips) (evalAvx2Chunk ops k a' b c (4 * trips))

def avx2InPlaceLoop (ops : F64Ops) (k : VecKernel)
    (b c a : Array F64Bits) (n : Nat) : Array F64Bits :=
  scalarInPlaceAux ops k b c (avx2InPlaceMain ops k b c a (vecTrips n)) (vecEnd n) (tailLen n)

private theorem scalarInPlaceAux_eq_outOfPlace (ops : F64Ops) (k : VecKernel)
    (b c a : Array F64Bits) (start count : Nat) :
    scalarInPlaceAux ops k b c a start count = scalarLoopAux ops k a b c a start count := by
  induction count with
  | zero => rfl
  | succ m ih =>
      simp only [scalarInPlaceAux, scalarLoopAux, ih]
      have hread : arrGetD (scalarLoopAux ops k a b c a start m) (start + m) =
          arrGetD a (start + m) := by
        unfold arrGetD
        by_cases hlt : start + m < a.size
        · have hlt' : start + m < (scalarLoopAux ops k a b c a start m).size := by
            simpa [scalarLoopAux_size] using hlt
          simp only [hlt, hlt', ↓reduceDIte, scalarLoopAux_getElem]
          have hnot : ¬ (start ≤ start + m ∧ start + m < start + m) := by omega
          simp only [hnot, ↓reduceIte]
        · have hnot' : ¬ (start + m < (scalarLoopAux ops k a b c a start m).size) := by
            simpa [scalarLoopAux_size] using hlt
          simp [hlt, hnot']
      cases k <;> simp [evalScalarElem, hread]

private theorem avx2MainLoop_read_above (ops : F64Ops) (k : VecKernel)
    (a b c : Array F64Bits) (trips idx : Nat) (hge : 4 * trips ≤ idx) :
    arrGetD (avx2MainLoop ops k a b c a trips) idx = arrGetD a idx := by
  unfold arrGetD
  by_cases hlt : idx < a.size
  · have hlt' : idx < (avx2MainLoop ops k a b c a trips).size := by
      simpa [avx2MainLoop_size] using hlt
    simp only [hlt, hlt', ↓reduceDIte, avx2MainLoop_getElem]
    have hnot : ¬ (idx < 4 * trips) := by omega
    simp only [hnot, ↓reduceIte]
  · have hnot' : ¬ (idx < (avx2MainLoop ops k a b c a trips).size) := by
      simpa [avx2MainLoop_size] using hlt
    simp [hlt, hnot']

private theorem avx2InPlaceMain_eq_outOfPlace (ops : F64Ops) (k : VecKernel)
    (b c a : Array F64Bits) (trips : Nat) :
    avx2InPlaceMain ops k b c a trips = avx2MainLoop ops k a b c a trips := by
  induction trips with
  | zero => rfl
  | succ t ih =>
      simp only [avx2InPlaceMain, avx2MainLoop, ih]
      have h0 := avx2MainLoop_read_above ops k a b c t (4 * t) (by omega)
      have h1 := avx2MainLoop_read_above ops k a b c t (4 * t + 1) (by omega)
      have h2 := avx2MainLoop_read_above ops k a b c t (4 * t + 2) (by omega)
      have h3 := avx2MainLoop_read_above ops k a b c t (4 * t + 3) (by omega)
      have hload : loadYmm4 (avx2MainLoop ops k a b c a t) (4 * t) = loadYmm4 a (4 * t) := by
        simp [loadYmm4, h0, h1, h2, h3]
      cases k <;> simp [evalAvx2Chunk, hload]

/-- Exact in-place equivalence for arbitrary length `n`. -/
theorem avx2InPlaceLoop_eq_scalarInPlace (ops : F64Ops) (k : VecKernel)
    (b c a : Array F64Bits) (n : Nat) :
    avx2InPlaceLoop ops k b c a n = scalarInPlaceAux ops k b c a 0 n := by
  unfold avx2InPlaceLoop
  rw [avx2InPlaceMain_eq_outOfPlace, scalarInPlaceAux_eq_outOfPlace,
      scalarInPlaceAux_eq_outOfPlace]
  have htail_eq : ∀ m : Nat,
      scalarLoopAux ops k (avx2MainLoop ops k a b c a (vecTrips n)) b c
        (avx2MainLoop ops k a b c a (vecTrips n)) (vecEnd n) m =
      scalarLoopAux ops k a b c
        (avx2MainLoop ops k a b c a (vecTrips n)) (vecEnd n) m := by
    intro m
    induction m with
    | zero => rfl
    | succ s ih =>
        simp only [scalarLoopAux, ih]
        have hread := avx2MainLoop_read_above ops k a b c (vecTrips n) (vecEnd n + s) (by
          unfold vecEnd vecTrips; omega)
        cases k <;> simp [evalScalarElem, hread]
  rw [htail_eq (tailLen n)]
  exact avx2VectorizedLoop_eq_scalarLoop ops k a b c a n

/-! ## Section 7: Negative Control Counterexamples -/

def fmaDivergentOps : F64Ops :=
  { add := (· + ·), mul := (· * ·), fma := fun a b c => a * b + c + 1 }

/-- Negative Control 1: FMA contraction (`vfmadd213pd`) is NOT bit-exact with unfused ops. -/
theorem fma_contraction_breaks_bit_exactness :
    ∃ (ops : F64Ops) (a b c : Ymm4) (r : Fin 4),
      (vfmadd213pd ops a b c).lane r ≠ (vaddpd ops (vmulpd ops a b) c).lane r := by
  refine ⟨fmaDivergentOps, ⟨1, 1, 1, 1⟩, ⟨1, 1, 1, 1⟩, ⟨0, 0, 0, 0⟩, ⟨0, by decide⟩, ?_⟩
  decide

/-- Negative Control 2: Omitting the scalar tail epilogue fails for `n = 5` (`5 % 4 = 1`). -/
theorem missing_tail_epilogue_unsound :
    ∃ (ops : F64Ops) (a b c dst : Array F64Bits) (n : Nat),
      avx2MainLoop ops .vadd a b c dst (vecTrips n) ≠ scalarLoop ops .vadd a b c dst n := by
  let ops : F64Ops := { add := (· + ·), mul := (· * ·), fma := fun x y z => x * y + z }
  refine ⟨ops, #[1, 1, 1, 1, 1], #[2, 2, 2, 2, 2], #[0, 0, 0, 0, 0], #[0, 0, 0, 0, 0], 5, ?_⟩
  decide

end ZedVerify.X64Avx2NonFmaSound
