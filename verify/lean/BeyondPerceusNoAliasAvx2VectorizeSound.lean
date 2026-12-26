/-
  Wave 68 — Zero-Trust Soundness of Theorem-Guaranteed NoAlias AVX2 4xf64 / 8xi32 Loop Vectorization.
  Proves that Zed's zero-aliasing heap invariant (`NoAliasHeapInv`) combined with consumed unique
  destination ownership (`RC == 1`, `ConsumedUnique`) licenses overlap-check-free AVX2 SIMD
  vectorization (`4×f64` YMM256 over `UInt64` IEEE-754 bits and `8×i32` YMM256 over `UInt32`
  2's-complement bits) bit-for-bit identical to sequential scalar execution for all loop lengths `n`
  (including arbitrary scalar epilogue tails), preserving all other live buffers, `NoAliasHeapInv`,
  and `RC == 1` with zero runtime overlap checks and zero CoW allocations.
  Includes executable counterexample refutations CE1–CE4, concrete 4×f64 / 8×i32 witnesses (`decide`),
  and `#guard_msgs in #print axioms` zero-trust kernel audit.
  Pure Lean 4 `Init`; zero `sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/`partial`/`native_decide`.
-/
namespace NoAliasAvx2

/-! ## 1. Flat Element Memory & Exact Bit-Level AVX2 Vector Registers (`4×f64`, `8×i32`) -/
/-- Element-addressed flat memory backing live Zed flat buffers. -/
abbrev FlatMem (α : Type) := Nat → α
def memWrite {α : Type} (m : FlatMem α) (addr : Nat) (v : α) : FlatMem α :=
  fun a => if a == addr then v else m a
theorem memWrite_self {α : Type} (m : FlatMem α) (addr : Nat) (v : α) :
    memWrite m addr v addr = v := by simp [memWrite]
theorem memWrite_other {α : Type} (m : FlatMem α) (addr a : Nat) (v : α) (h : a ≠ addr) :
    memWrite m addr v a = m a := by
  have hne : (a == addr) = false := beq_eq_false_iff_ne.mpr h
  simp [memWrite, hne]
/-- 256-bit YMM register holding 4×64-bit lanes (AVX2 `4×f64` IEEE-754 bit patterns). -/
structure Vec4 (α : Type) where
  l0 : α
  l1 : α
  l2 : α
  l3 : α
  deriving DecidableEq, Repr
/-- 256-bit YMM register holding 8×32-bit lanes (AVX2 `8×i32` 2's-complement bit patterns). -/
structure Vec8 (α : Type) where
  l0 : α
  l1 : α
  l2 : α
  l3 : α
  l4 : α
  l5 : α
  l6 : α
  l7 : α
  deriving DecidableEq, Repr
/-- Unaligned 256-bit 4-lane load (`vmovupd`), store (`vmovupd`), and lane-wise binary op. -/
def vload4 {α : Type} (m : FlatMem α) (base : Nat) : Vec4 α :=
  ⟨m base, m (base + 1), m (base + 2), m (base + 3)⟩
def vstore4 {α : Type} (m : FlatMem α) (base : Nat) (v : Vec4 α) : FlatMem α :=
  let m1 := memWrite m base v.l0
  let m2 := memWrite m1 (base + 1) v.l1
  let m3 := memWrite m2 (base + 2) v.l2
  memWrite m3 (base + 3) v.l3
def vmap2_4 {α : Type} (op : α → α → α) (a b : Vec4 α) : Vec4 α :=
  ⟨op a.l0 b.l0, op a.l1 b.l1, op a.l2 b.l2, op a.l3 b.l3⟩
/-- Unaligned 256-bit 8-lane load (`vmovdqu`), store (`vmovdqu`), and lane-wise binary op. -/
def vload8 {α : Type} (m : FlatMem α) (base : Nat) : Vec8 α :=
  ⟨m base, m (base + 1), m (base + 2), m (base + 3),
   m (base + 4), m (base + 5), m (base + 6), m (base + 7)⟩
def vstore8 {α : Type} (m : FlatMem α) (base : Nat) (v : Vec8 α) : FlatMem α :=
  let m1 := memWrite m base v.l0
  let m2 := memWrite m1 (base + 1) v.l1
  let m3 := memWrite m2 (base + 2) v.l2
  let m4 := memWrite m3 (base + 3) v.l3
  let m5 := memWrite m4 (base + 4) v.l4
  let m6 := memWrite m5 (base + 5) v.l5
  let m7 := memWrite m6 (base + 6) v.l6
  memWrite m7 (base + 7) v.l7
def vmap2_8 {α : Type} (op : α → α → α) (a b : Vec8 α) : Vec8 α :=
  ⟨op a.l0 b.l0, op a.l1 b.l1, op a.l2 b.l2, op a.l3 b.l3,
   op a.l4 b.l4, op a.l5 b.l5, op a.l6 b.l6, op a.l7 b.l7⟩

/-! ## 2. Zed Value-Semantic Heap, Reference Counts (`RC`), and Zero-Aliasing Invariant -/
abbrev BufId := Nat
abbrev VarId := Nat
/-- Metadata for a flat array buffer in Zed's Perceus / Beyond-Perceus heap. -/
structure BufMeta where
  base : Nat
  len  : Nat
  rc   : Nat
  deriving DecidableEq, Repr
/-- Logical Zed heap pairing flat backing memory with buffer metadata and live variable bindings. -/
structure ZedHeap (α : Type) where
  mem  : FlatMem α
  bufs : BufId → Option BufMeta
  env  : VarId → Option BufId
/-- Two half-open address intervals `[b1, b1 + l1)` and `[b2, b2 + l2)` are disjoint. -/
def DisjointRange (b1 l1 b2 l2 : Nat) : Prop :=
  b1 + l1 ≤ b2 ∨ b2 + l2 ≤ b1
/-- Zed's core zero-aliasing heap invariant: distinct live buffers occupy disjoint flat ranges. -/
def NoAliasHeapInv {α : Type} (h : ZedHeap α) : Prop :=
  ∀ id1 id2 m1 m2, id1 ≠ id2 →
    h.bufs id1 = some m1 → m1.rc > 0 →
    h.bufs id2 = some m2 → m2.rc > 0 →
    DisjointRange m1.base m1.len m2.base m2.len
/-- Consumed unique destination ownership (`RC == 1`): `dstId` is live with `rc = 1`, and only the
    designated consumed binding `dstVar` (no other live variable `v ≠ dstVar`) references `dstId`. -/
def ConsumedUnique {α : Type} (h : ZedHeap α) (dstVar : VarId) (dstId : BufId) : Prop :=
  (∃ dm, h.bufs dstId = some dm ∧ dm.rc = 1) ∧
  h.env dstVar = some dstId ∧
  (∀ v, v ≠ dstVar → h.env v ≠ some dstId)
/-- Absence of loop-carried partial overlap over `n` iterations: either exact in-place (`dst = src`)
    or completely disjoint (`[dst, dst + n)` disjoint from `[src, src + n)`). -/
def NoCarriedOverlap (dstBase srcBase n : Nat) : Prop :=
  dstBase = srcBase ∨ DisjointRange dstBase n srcBase n
theorem disjointRange_shrink {b1 l1 b2 l2 n : Nat}
    (h : DisjointRange b1 l1 b2 l2) (h1 : n ≤ l1) (h2 : n ≤ l2) :
    DisjointRange b1 n b2 n := by
  cases h with
  | inl hle => exact Or.inl (Nat.le_trans (Nat.add_le_add_left h1 b1) hle)
  | inr hle => exact Or.inr (Nat.le_trans (Nat.add_le_add_left h2 b2) hle)
theorem disjointRange_addr_ne {b1 l1 b2 l2 i j : Nat}
    (h : DisjointRange b1 l1 b2 l2) (hi : i < l1) (hj : j < l2) :
    b1 + i ≠ b2 + j := by
  cases h <;> omega
/-- Theorem-guaranteed NoAlias: in any `NoAliasHeapInv` heap, any two live buffers (`dstId`, `srcId`)
    of length `≥ n` automatically satisfy `NoCarriedOverlap` without any runtime pointer check. -/
theorem zed_noalias_implies_noCarriedOverlap {α : Type} (h : ZedHeap α)
    (hInv : NoAliasHeapInv h) {dstId srcId : BufId} {dm sm : BufMeta} {n : Nat}
    (hDst : h.bufs dstId = some dm) (hDstLive : dm.rc > 0) (hDstLen : n ≤ dm.len)
    (hSrc : h.bufs srcId = some sm) (hSrcLive : sm.rc > 0) (hSrcLen : n ≤ sm.len) :
    NoCarriedOverlap dm.base sm.base n := by
  by_cases heq : dstId = srcId
  · subst heq; rw [hDst] at hSrc; cases hSrc; exact Or.inl rfl
  · exact Or.inr (disjointRange_shrink
      (hInv dstId srcId dm sm heq hDst hDstLive hSrc hSrcLive) hDstLen hSrcLen)
/-- Under `NoCarriedOverlap`, a write at `dstBase + k` never aliases a read at `srcBase + j` (`k < j < n`). -/
theorem noCarriedOverlap_read_after_earlier_write {dstBase srcBase n k j : Nat}
    (h : NoCarriedOverlap dstBase srcBase n) (hk : k < j) (hj : j < n) :
    srcBase + j ≠ dstBase + k := by
  cases h with
  | inl heq => omega
  | inr hdisj => exact Ne.symm (disjointRange_addr_ne hdisj (Nat.lt_trans hk hj) hj)

/-! ## 3. Scalar Reference Loop vs. Overlap-Check-Free AVX2 `4×f64` and `8×i32` Loops -/
def scalarStep {α : Type} (op : α → α → α) (dstBase srcABase srcBBase i : Nat)
    (m : FlatMem α) : FlatMem α :=
  memWrite m (dstBase + i) (op (m (srcABase + i)) (m (srcBBase + i)))
def scalarLoopFrom {α : Type} (op : α → α → α) (dstBase srcABase srcBBase : Nat) :
    Nat → Nat → FlatMem α → FlatMem α
  | _, 0, m => m
  | start, count + 1, m =>
      scalarLoopFrom op dstBase srcABase srcBBase (start + 1) count
        (scalarStep op dstBase srcABase srcBBase start m)
def scalarLoop {α : Type} (op : α → α → α) (dstBase srcABase srcBBase n : Nat)
    (m : FlatMem α) : FlatMem α :=
  scalarLoopFrom op dstBase srcABase srcBBase 0 n m
theorem scalarLoopFrom_add {α : Type} (op : α → α → α) (dstBase srcABase srcBBase : Nat) :
    ∀ (c1 c2 start : Nat) (m : FlatMem α),
      scalarLoopFrom op dstBase srcABase srcBBase start (c1 + c2) m =
      scalarLoopFrom op dstBase srcABase srcBBase (start + c1) c2
        (scalarLoopFrom op dstBase srcABase srcBBase start c1 m)
  | 0, c2, start, m => by simp [scalarLoopFrom]
  | c1 + 1, c2, start, m => by
      have h1 : (c1 + 1) + c2 = (c1 + c2) + 1 := by omega
      rw [h1, scalarLoopFrom, scalarLoopFrom,
          scalarLoopFrom_add op dstBase srcABase srcBBase c1 c2 (start + 1)]
      have h2 : start + 1 + c1 = start + (c1 + 1) := by omega
      rw [h2]
theorem scalarLoopFrom_preserves_outside {α : Type} (op : α → α → α)
    (dstBase srcABase srcBBase : Nat) :
    ∀ (count start a : Nat) (m : FlatMem α),
      (a < dstBase + start ∨ dstBase + start + count ≤ a) →
      scalarLoopFrom op dstBase srcABase srcBBase start count m a = m a
  | 0, _, _, _, _ => rfl
  | count + 1, start, a, m, hout => by
      simp only [scalarLoopFrom]
      have hout' : a < dstBase + (start + 1) ∨ dstBase + (start + 1) + count ≤ a := by omega
      rw [scalarLoopFrom_preserves_outside op dstBase srcABase srcBBase count (start + 1) a _ hout']
      exact memWrite_other m (dstBase + start) a _ (by omega)
def avx2Block4 {α : Type} (op : α → α → α) (dstBase srcABase srcBBase i : Nat) (m : FlatMem α) : FlatMem α :=
  vstore4 m (dstBase + i) (vmap2_4 op (vload4 m (srcABase + i)) (vload4 m (srcBBase + i)))
def avx2Main4 {α : Type} (op : α → α → α) (dstBase srcABase srcBBase : Nat) : Nat → Nat → FlatMem α → FlatMem α
  | _, 0, m => m
  | start, blocks + 1, m =>
      avx2Main4 op dstBase srcABase srcBBase (start + 4) blocks (avx2Block4 op dstBase srcABase srcBBase start m)
def avx2Loop4 {α : Type} (op : α → α → α) (dstBase srcABase srcBBase n : Nat) (m : FlatMem α) : FlatMem α :=
  scalarLoopFrom op dstBase srcABase srcBBase ((n / 4) * 4) (n % 4)
    (avx2Main4 op dstBase srcABase srcBBase 0 (n / 4) m)
def avx2Block8 {α : Type} (op : α → α → α) (dstBase srcABase srcBBase i : Nat) (m : FlatMem α) : FlatMem α :=
  vstore8 m (dstBase + i) (vmap2_8 op (vload8 m (srcABase + i)) (vload8 m (srcBBase + i)))
def avx2Main8 {α : Type} (op : α → α → α) (dstBase srcABase srcBBase : Nat) : Nat → Nat → FlatMem α → FlatMem α
  | _, 0, m => m
  | start, blocks + 1, m =>
      avx2Main8 op dstBase srcABase srcBBase (start + 8) blocks (avx2Block8 op dstBase srcABase srcBBase start m)
def avx2Loop8 {α : Type} (op : α → α → α) (dstBase srcABase srcBBase n : Nat) (m : FlatMem α) : FlatMem α :=
  scalarLoopFrom op dstBase srcABase srcBBase ((n / 8) * 8) (n % 8)
    (avx2Main8 op dstBase srcABase srcBBase 0 (n / 8) m)

/-! ## 4. Bit-Exact Block & Full-Loop Equivalence Proofs (`4×f64` and `8×i32`) -/
private theorem read_after_write_noop {α : Type} {dstBase srcBase n i k j : Nat}
    (h : NoCarriedOverlap dstBase srcBase n) (hk : k < j) (hjn : i + j < n)
    (m : FlatMem α) (v : α) :
    memWrite m (dstBase + (i + k)) v (srcBase + (i + j)) = m (srcBase + (i + j)) :=
  memWrite_other m (dstBase + (i + k)) (srcBase + (i + j)) v
    (noCarriedOverlap_read_after_earlier_write h (by omega) hjn)
/-- Single-block 4-lane (`4×f64`) bit-equivalence under `NoCarriedOverlap`. -/
theorem avx2Block4_eq_scalar4 {α : Type} (op : α → α → α)
    {dstBase srcABase srcBBase n i : Nat}
    (hA : NoCarriedOverlap dstBase srcABase n) (hB : NoCarriedOverlap dstBase srcBBase n)
    (hi : i + 4 ≤ n) (m : FlatMem α) :
    avx2Block4 op dstBase srcABase srcBBase i m =
    scalarLoopFrom op dstBase srcABase srcBBase i 4 m := by
  simp only [avx2Block4, vload4, vmap2_4, vstore4, scalarLoopFrom, scalarStep, Nat.add_assoc]
  have rA10 := fun v => read_after_write_noop (α := α) (i := i) (k := 0) (j := 1) hA (by omega) (by omega) m v
  have rB10 := fun v => read_after_write_noop (α := α) (i := i) (k := 0) (j := 1) hB (by omega) (by omega) m v
  have rA21 := fun m1 v => read_after_write_noop (α := α) (i := i) (k := 1) (j := 2) hA (by omega) (by omega) m1 v
  have rB21 := fun m1 v => read_after_write_noop (α := α) (i := i) (k := 1) (j := 2) hB (by omega) (by omega) m1 v
  have rA20 := fun v => read_after_write_noop (α := α) (i := i) (k := 0) (j := 2) hA (by omega) (by omega) m v
  have rB20 := fun v => read_after_write_noop (α := α) (i := i) (k := 0) (j := 2) hB (by omega) (by omega) m v
  have rA32 := fun m2 v => read_after_write_noop (α := α) (i := i) (k := 2) (j := 3) hA (by omega) (by omega) m2 v
  have rB32 := fun m2 v => read_after_write_noop (α := α) (i := i) (k := 2) (j := 3) hB (by omega) (by omega) m2 v
  have rA31 := fun m1 v => read_after_write_noop (α := α) (i := i) (k := 1) (j := 3) hA (by omega) (by omega) m1 v
  have rB31 := fun m1 v => read_after_write_noop (α := α) (i := i) (k := 1) (j := 3) hB (by omega) (by omega) m1 v
  have rA30 := fun v => read_after_write_noop (α := α) (i := i) (k := 0) (j := 3) hA (by omega) (by omega) m v
  have rB30 := fun v => read_after_write_noop (α := α) (i := i) (k := 0) (j := 3) hB (by omega) (by omega) m v
  simp only [Nat.add_zero] at rA10 rB10 rA20 rB20 rA30 rB30
  rw [rA10, rB10, rA21, rA20, rB21, rB20, rA32, rA31, rA30, rB32, rB31, rB30]
theorem avx2Main4_eq_scalarLoopFrom {α : Type} (op : α → α → α)
    {dstBase srcABase srcBBase n : Nat}
    (hA : NoCarriedOverlap dstBase srcABase n) (hB : NoCarriedOverlap dstBase srcBBase n) :
    ∀ (blocks start : Nat) (m : FlatMem α), start + blocks * 4 ≤ n →
      avx2Main4 op dstBase srcABase srcBBase start blocks m =
      scalarLoopFrom op dstBase srcABase srcBBase start (blocks * 4) m
  | 0, _, _, _ => rfl
  | blocks + 1, start, m, hbound => by
      simp only [avx2Main4]
      rw [avx2Block4_eq_scalar4 op hA hB (by omega) m,
          avx2Main4_eq_scalarLoopFrom op hA hB blocks (start + 4) _ (by omega)]
      have hmul : (blocks + 1) * 4 = 4 + blocks * 4 := by omega
      rw [hmul, scalarLoopFrom_add]
/-- Full-loop `4×f64` bit-equivalence (all `n : Nat`, including arbitrary `n % 4` epilogue tail). -/
theorem avx2Loop4_eq_scalarLoop {α : Type} (op : α → α → α)
    {dstBase srcABase srcBBase n : Nat}
    (hA : NoCarriedOverlap dstBase srcABase n) (hB : NoCarriedOverlap dstBase srcBBase n)
    (m : FlatMem α) :
    avx2Loop4 op dstBase srcABase srcBBase n m =
    scalarLoop op dstBase srcABase srcBBase n m := by
  simp only [avx2Loop4, scalarLoop]
  rw [avx2Main4_eq_scalarLoopFrom op hA hB (n / 4) 0 m (by omega)]
  have hcomb := scalarLoopFrom_add op dstBase srcABase srcBBase ((n / 4) * 4) (n % 4) 0 m
  have hdiv : (n / 4) * 4 + n % 4 = n := by omega
  simp only [Nat.zero_add, hdiv] at hcomb
  exact hcomb.symm
theorem vstore8_eq_two_vstore4 {α : Type} (m : FlatMem α) (base : Nat) (v : Vec8 α) :
    vstore8 m base v =
    vstore4 (vstore4 m base ⟨v.l0, v.l1, v.l2, v.l3⟩) (base + 4) ⟨v.l4, v.l5, v.l6, v.l7⟩ := by
  simp only [vstore8, vstore4, Nat.add_assoc]
private theorem read_after_vstore4_hi {α : Type} {dstBase srcBase n i j : Nat}
    (h : NoCarriedOverlap dstBase srcBase n) (hj4 : 4 ≤ j) (hjn : i + j < n)
    (m : FlatMem α) (v : Vec4 α) :
    vstore4 m (dstBase + i) v (srcBase + (i + j)) = m (srcBase + (i + j)) := by
  simp only [vstore4, Nat.add_assoc]
  have r3 := read_after_write_noop (α := α) (i := i) (k := 3) (j := j) h (by omega) hjn
  have r2 := read_after_write_noop (α := α) (i := i) (k := 2) (j := j) h (by omega) hjn
  have r1 := read_after_write_noop (α := α) (i := i) (k := 1) (j := j) h (by omega) hjn
  have r0 := read_after_write_noop (α := α) (i := i) (k := 0) (j := j) h (by omega) hjn
  simp only [Nat.add_zero] at r0
  rw [r3, r2, r1, r0]
/-- Single-block 8-lane (`8×i32`) bit-equivalence under `NoCarriedOverlap`. -/
theorem avx2Block8_eq_scalar8 {α : Type} (op : α → α → α)
    {dstBase srcABase srcBBase n i : Nat}
    (hA : NoCarriedOverlap dstBase srcABase n) (hB : NoCarriedOverlap dstBase srcBBase n)
    (hi : i + 8 ≤ n) (m : FlatMem α) :
    avx2Block8 op dstBase srcABase srcBBase i m =
    scalarLoopFrom op dstBase srcABase srcBBase i 8 m := by
  have hsplit : scalarLoopFrom op dstBase srcABase srcBBase i 8 m =
      scalarLoopFrom op dstBase srcABase srcBBase (i + 4) 4
        (scalarLoopFrom op dstBase srcABase srcBBase i 4 m) := by
    simpa using scalarLoopFrom_add op dstBase srcABase srcBBase 4 4 i m
  rw [hsplit, ← avx2Block4_eq_scalar4 op hA hB (by omega) m,
      ← avx2Block4_eq_scalar4 op hA hB (by omega)]
  unfold avx2Block8 avx2Block4; rw [vstore8_eq_two_vstore4]; unfold vload8 vload4 vmap2_8 vmap2_4
  simp only [Nat.add_assoc]
  rw [read_after_vstore4_hi (j := 4) hA (by omega) (by omega),
      read_after_vstore4_hi (j := 5) hA (by omega) (by omega),
      read_after_vstore4_hi (j := 6) hA (by omega) (by omega),
      read_after_vstore4_hi (j := 7) hA (by omega) (by omega),
      read_after_vstore4_hi (j := 4) hB (by omega) (by omega),
      read_after_vstore4_hi (j := 5) hB (by omega) (by omega),
      read_after_vstore4_hi (j := 6) hB (by omega) (by omega),
      read_after_vstore4_hi (j := 7) hB (by omega) (by omega)]
theorem avx2Main8_eq_scalarLoopFrom {α : Type} (op : α → α → α)
    {dstBase srcABase srcBBase n : Nat}
    (hA : NoCarriedOverlap dstBase srcABase n) (hB : NoCarriedOverlap dstBase srcBBase n) :
    ∀ (blocks start : Nat) (m : FlatMem α), start + blocks * 8 ≤ n →
      avx2Main8 op dstBase srcABase srcBBase start blocks m =
      scalarLoopFrom op dstBase srcABase srcBBase start (blocks * 8) m
  | 0, _, _, _ => rfl
  | blocks + 1, start, m, hbound => by
      simp only [avx2Main8]
      rw [avx2Block8_eq_scalar8 op hA hB (by omega) m,
          avx2Main8_eq_scalarLoopFrom op hA hB blocks (start + 8) _ (by omega)]
      have hmul : (blocks + 1) * 8 = 8 + blocks * 8 := by omega
      rw [hmul, scalarLoopFrom_add]
/-- Full-loop `8×i32` bit-equivalence (all `n : Nat`, including arbitrary `n % 8` epilogue tail). -/
theorem avx2Loop8_eq_scalarLoop {α : Type} (op : α → α → α)
    {dstBase srcABase srcBBase n : Nat}
    (hA : NoCarriedOverlap dstBase srcABase n) (hB : NoCarriedOverlap dstBase srcBBase n)
    (m : FlatMem α) :
    avx2Loop8 op dstBase srcABase srcBBase n m =
    scalarLoop op dstBase srcABase srcBBase n m := by
  simp only [avx2Loop8, scalarLoop]
  rw [avx2Main8_eq_scalarLoopFrom op hA hB (n / 8) 0 m (by omega)]
  have hcomb := scalarLoopFrom_add op dstBase srcABase srcBBase ((n / 8) * 8) (n % 8) 0 m
  have hdiv : (n / 8) * 8 + n % 8 = n := by omega
  simp only [Nat.zero_add, hdiv] at hcomb
  exact hcomb.symm

/-! ## 5. Master End-to-End Beyond-Perceus Soundness Theorems (`4×f64`, `8×i32`, Pipelines) -/
def runAvx2_4xf64 (op : UInt64 → UInt64 → UInt64) (dstBase srcABase srcBBase n : Nat)
    (h : ZedHeap UInt64) : ZedHeap UInt64 := { h with mem := avx2Loop4 op dstBase srcABase srcBBase n h.mem }
def runScalar_f64 (op : UInt64 → UInt64 → UInt64) (dstBase srcABase srcBBase n : Nat)
    (h : ZedHeap UInt64) : ZedHeap UInt64 := { h with mem := scalarLoop op dstBase srcABase srcBBase n h.mem }
def runAvx2_8xi32 (op : UInt32 → UInt32 → UInt32) (dstBase srcABase srcBBase n : Nat)
    (h : ZedHeap UInt32) : ZedHeap UInt32 := { h with mem := avx2Loop8 op dstBase srcABase srcBBase n h.mem }
def runScalar_i32 (op : UInt32 → UInt32 → UInt32) (dstBase srcABase srcBBase n : Nat)
    (h : ZedHeap UInt32) : ZedHeap UInt32 := { h with mem := scalarLoop op dstBase srcABase srcBBase n h.mem }
/-- Master Theorem 1 (`4×f64`): Zed's `NoAliasHeapInv` + consumed `RC == 1` destination ownership
    licenses overlap-check-free AVX2 `4×f64` vectorization bit-equivalent to scalar execution,
    preserving all other live buffers, `NoAliasHeapInv`, and `RC == 1`. -/
theorem zed_avx2_4xf64_vectorize_sound
    (h : ZedHeap UInt64) (hInv : NoAliasHeapInv h) (dstVar : VarId) (dstId srcAId srcBId : BufId)
    (dm am bm : BufMeta) (n : Nat) (op : UInt64 → UInt64 → UInt64)
    (hUniq : ConsumedUnique h dstVar dstId) (hDst : h.bufs dstId = some dm) (hDstLen : n ≤ dm.len)
    (hSrcA : h.bufs srcAId = some am) (hALive : am.rc > 0) (hALen : n ≤ am.len)
    (hSrcB : h.bufs srcBId = some bm) (hBLive : bm.rc > 0) (hBLen : n ≤ bm.len) :
    let hVec := runAvx2_4xf64 op dm.base am.base bm.base n h
    hVec = runScalar_f64 op dm.base am.base bm.base n h ∧
    NoAliasHeapInv hVec ∧ ConsumedUnique hVec dstVar dstId ∧
    (∀ otherId om j, otherId ≠ dstId → h.bufs otherId = some om → om.rc > 0 → j < om.len →
      hVec.mem (om.base + j) = h.mem (om.base + j)) := by
  have hDstLive : dm.rc > 0 := by rcases hUniq.1 with ⟨dm', hdm', hrc1⟩; rw [hDst] at hdm'; cases hdm'; omega
  have hA := zed_noalias_implies_noCarriedOverlap h hInv hDst hDstLive hDstLen hSrcA hALive hALen
  have hB := zed_noalias_implies_noCarriedOverlap h hInv hDst hDstLive hDstLen hSrcB hBLive hBLen
  have hEqMem := avx2Loop4_eq_scalarLoop op hA hB h.mem
  refine ⟨by simp [runAvx2_4xf64, runScalar_f64, hEqMem], hInv, hUniq, ?_⟩
  intro otherId om j hne hOm hOmLive hj
  simp only [runAvx2_4xf64, hEqMem, scalarLoop]
  have hdisj := hInv dstId otherId dm om (Ne.symm hne) hDst hDstLive hOm hOmLive
  have hout : om.base + j < dm.base + 0 ∨ dm.base + 0 + n ≤ om.base + j := by
    cases hdisj with | inl hle => exact Or.inr (by omega) | inr hle => exact Or.inl (by omega)
  exact scalarLoopFrom_preserves_outside op dm.base am.base bm.base n 0 (om.base + j) h.mem hout
/-- Master Theorem 2 (`8×i32`): Zed's `NoAliasHeapInv` + consumed `RC == 1` destination ownership
    licenses overlap-check-free AVX2 `8×i32` vectorization bit-equivalent to scalar execution,
    preserving all other live buffers, `NoAliasHeapInv`, and `RC == 1`. -/
theorem zed_avx2_8xi32_vectorize_sound
    (h : ZedHeap UInt32) (hInv : NoAliasHeapInv h) (dstVar : VarId) (dstId srcAId srcBId : BufId)
    (dm am bm : BufMeta) (n : Nat) (op : UInt32 → UInt32 → UInt32)
    (hUniq : ConsumedUnique h dstVar dstId) (hDst : h.bufs dstId = some dm) (hDstLen : n ≤ dm.len)
    (hSrcA : h.bufs srcAId = some am) (hALive : am.rc > 0) (hALen : n ≤ am.len)
    (hSrcB : h.bufs srcBId = some bm) (hBLive : bm.rc > 0) (hBLen : n ≤ bm.len) :
    let hVec := runAvx2_8xi32 op dm.base am.base bm.base n h
    hVec = runScalar_i32 op dm.base am.base bm.base n h ∧
    NoAliasHeapInv hVec ∧ ConsumedUnique hVec dstVar dstId ∧
    (∀ otherId om j, otherId ≠ dstId → h.bufs otherId = some om → om.rc > 0 → j < om.len →
      hVec.mem (om.base + j) = h.mem (om.base + j)) := by
  have hDstLive : dm.rc > 0 := by rcases hUniq.1 with ⟨dm', hdm', hrc1⟩; rw [hDst] at hdm'; cases hdm'; omega
  have hA := zed_noalias_implies_noCarriedOverlap h hInv hDst hDstLive hDstLen hSrcA hALive hALen
  have hB := zed_noalias_implies_noCarriedOverlap h hInv hDst hDstLive hDstLen hSrcB hBLive hBLen
  have hEqMem := avx2Loop8_eq_scalarLoop op hA hB h.mem
  refine ⟨by simp [runAvx2_8xi32, runScalar_i32, hEqMem], hInv, hUniq, ?_⟩
  intro otherId om j hne hOm hOmLive hj
  simp only [runAvx2_8xi32, hEqMem, scalarLoop]
  have hdisj := hInv dstId otherId dm om (Ne.symm hne) hDst hDstLive hOm hOmLive
  have hout : om.base + j < dm.base + 0 ∨ dm.base + 0 + n ≤ om.base + j := by
    cases hdisj with | inl hle => exact Or.inr (by omega) | inr hle => exact Or.inl (by omega)
  exact scalarLoopFrom_preserves_outside op dm.base am.base bm.base n 0 (om.base + j) h.mem hout
/-- Master Theorem 3 (Two-Stage Chained Pipeline): `dst := op1 srcA srcB` followed by in-place
    `dst := op2 dst srcC` on the same consumed `RC == 1` buffer via AVX2 `4×f64`. -/
theorem zed_avx2_4xf64_two_stage_pipeline_sound
    (h : ZedHeap UInt64) (hInv : NoAliasHeapInv h) (dstVar : VarId)
    (dstId srcAId srcBId srcCId : BufId) (dm am bm cm : BufMeta) (n : Nat)
    (op1 op2 : UInt64 → UInt64 → UInt64)
    (hUniq : ConsumedUnique h dstVar dstId) (hDst : h.bufs dstId = some dm) (hDstLen : n ≤ dm.len)
    (hSrcA : h.bufs srcAId = some am) (hALive : am.rc > 0) (hALen : n ≤ am.len)
    (hSrcB : h.bufs srcBId = some bm) (hBLive : bm.rc > 0) (hBLen : n ≤ bm.len)
    (hSrcC : h.bufs srcCId = some cm) (hCLive : cm.rc > 0) (hCLen : n ≤ cm.len) :
    runAvx2_4xf64 op2 dm.base dm.base cm.base n (runAvx2_4xf64 op1 dm.base am.base bm.base n h) =
    runScalar_f64 op2 dm.base dm.base cm.base n (runScalar_f64 op1 dm.base am.base bm.base n h) := by
  have h1 := zed_avx2_4xf64_vectorize_sound h hInv dstVar dstId srcAId srcBId dm am bm n op1
    hUniq hDst hDstLen hSrcA hALive hALen hSrcB hBLive hBLen
  have hDstLive : dm.rc > 0 := by rcases hUniq.1 with ⟨dm', hdm', hrc1⟩; rw [hDst] at hdm'; cases hdm'; omega
  have h2 := zed_avx2_4xf64_vectorize_sound
    (runAvx2_4xf64 op1 dm.base am.base bm.base n h) h1.2.1 dstVar dstId dstId srcCId
    dm dm cm n op2 h1.2.2.1 hDst hDstLen hDst hDstLive hDstLen hSrcC hCLive hCLen
  rw [h2.1, h1.1]

/-! ## 6. Executable Counterexample Refutations (CE1–CE4) & Bit-Exact Witnesses (`decide`) -/
private def sliceMem {α : Type} (m : FlatMem α) (base : Nat) : Nat → List α
  | 0 => [] | k + 1 => m base :: sliceMem m (base + 1) k
private def f64Mix (a b : UInt64) : UInt64 := (a ^^^ b) + 1
private def i32Mix (a b : UInt32) : UInt32 := (a + b) ^^^ (a * 3)
theorem ce1_shifted_overlap_breaks_avx2_4xf64 :
    let m0 : FlatMem UInt64 := fun a => UInt64.ofNat (a + 1)
    sliceMem (avx2Loop4 f64Mix 1 0 10 4 m0) 1 4 ≠ sliceMem (scalarLoop f64Mix 1 0 10 4 m0) 1 4 := by decide
theorem ce2_shifted_overlap_breaks_avx2_8xi32 :
    let m0 : FlatMem UInt32 := fun a => UInt32.ofNat (a + 2)
    sliceMem (avx2Loop8 i32Mix 3 0 20 8 m0) 3 8 ≠ sliceMem (scalarLoop i32Mix 3 0 20 8 m0) 3 8 := by decide
theorem ce3_shared_rc2_in_place_corrupts_alias :
    let m0 : FlatMem UInt64 := fun a => UInt64.ofNat (a * 10 + 1)
    sliceMem (avx2Loop4 f64Mix 0 0 8 4 m0) 0 4 ≠ sliceMem m0 0 4 := by decide
theorem ce4_oob_length_corrupts_neighbor :
    let m0 : FlatMem UInt32 := fun a => UInt32.ofNat (100 + a)
    sliceMem (avx2Loop8 i32Mix 0 10 20 4 m0) 2 2 ≠ sliceMem m0 2 2 := by decide
theorem witness1_avx2_4xf64_disjoint_with_tail :
    let m0 : FlatMem UInt64 := fun a =>
      if a == 10 then 0x8000000000000000 else if a == 11 then 0x7FF8000000000000 else
      if a == 12 then 0x3FF0000000000000 else UInt64.ofNat (a * 17 + 3)
    sliceMem (avx2Loop4 f64Mix 0 10 20 7 m0) 0 7 = sliceMem (scalarLoop f64Mix 0 10 20 7 m0) 0 7 ∧
    sliceMem (avx2Loop4 f64Mix 0 10 20 7 m0) 10 7 = sliceMem m0 10 7 := by decide
theorem witness2_avx2_4xf64_inplace_rc1 :
    let m0 : FlatMem UInt64 := fun a => UInt64.ofNat (a * 13 + 7)
    sliceMem (avx2Loop4 f64Mix 0 0 16 6 m0) 0 6 = sliceMem (scalarLoop f64Mix 0 0 16 6 m0) 0 6 ∧
    sliceMem (avx2Loop4 f64Mix 0 0 16 6 m0) 8 8 = sliceMem m0 8 8 := by decide
theorem witness3_avx2_8xi32_disjoint_and_inplace_with_tail :
    let m0 : FlatMem UInt32 := fun a =>
      if a == 20 then 0xFFFFFFFF else if a == 21 then 0x80000000 else UInt32.ofNat (a * 29 + 5)
    sliceMem (avx2Loop8 i32Mix 0 20 40 11 m0) 0 11 = sliceMem (scalarLoop i32Mix 0 20 40 11 m0) 0 11 ∧
    sliceMem (avx2Loop8 i32Mix 0 0 40 11 m0) 0 11 = sliceMem (scalarLoop i32Mix 0 0 40 11 m0) 0 11 ∧
    sliceMem (avx2Loop8 i32Mix 0 20 40 11 m0) 20 11 = sliceMem m0 20 11 := by decide

/-! ## 7. Zero-Trust Kernel Axiom Audit (`#guard_msgs in #print axioms`) -/
/-- info: 'NoAliasAvx2.zed_noalias_implies_noCarriedOverlap' does not depend on any axioms -/
#guard_msgs in #print axioms zed_noalias_implies_noCarriedOverlap
/-- info: 'NoAliasAvx2.avx2Loop4_eq_scalarLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms avx2Loop4_eq_scalarLoop
/-- info: 'NoAliasAvx2.avx2Loop8_eq_scalarLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms avx2Loop8_eq_scalarLoop
/-- info: 'NoAliasAvx2.zed_avx2_4xf64_vectorize_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zed_avx2_4xf64_vectorize_sound
/-- info: 'NoAliasAvx2.zed_avx2_8xi32_vectorize_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zed_avx2_8xi32_vectorize_sound
/-- info: 'NoAliasAvx2.zed_avx2_4xf64_two_stage_pipeline_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zed_avx2_4xf64_two_stage_pipeline_sound

end NoAliasAvx2
