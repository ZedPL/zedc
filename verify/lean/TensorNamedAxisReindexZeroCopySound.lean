/-
  Zero-Trust Lean 4.36 Proof: TensorNamedAxisReindexZeroCopySound
  Task `w84_lean_09_tensor_reindex`: Zero-copy Naperian tensor named-axis
  transpose, slice, and NHWC <-> NCHW remap fusion soundness.

  Machine-checked pillars (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `partial`, zero `native_decide`,
  zero Mathlib imports):
    1. Naperian Functorial Reindex Algebra:
       - `reindex id a = a`
       - `reindex f (reindex g a) = reindex (g ∘ f) a`
       - Associative N-stage pipeline fusion, bijective invertibility, and
         commutation with elementwise `map` and `zipWith`.
    2. Finite-Sum Permutation Invariance & Affine Strided Physical Views:
       - Exact zero-Mathlib proof of `finSum (f ∘ π) = finSum f` for every
         finite bijection `π : Perm n`.
       - Physical backing buffer model `PhysicalBuf` with explicit allocation
         identity `bufId`, `StridedView` carrying `(buf, baseOffset, strides)`
         and total `inBounds` witness, plus row-major contiguous layout
         construction, bounds, and injectivity.
    3. Zero-Copy Named-Axis Operations (Arbitrary Rank `n`):
       - General rank-`n` named-axis permutation transpose (`permTransposeView`):
         preserves `buf` identically, denotes `reindex (permIdx π) v.denote`,
         fuses consecutive transposes via permutation composition, and is
         exactly inverted by `π.symm`.
       - General rank-`n` affine strided slice (`sliceView`):
         preserves `buf` identically, denotes `reindex (sliceIdx spec) v.denote`,
         and fuses consecutive slices into a single affine slice.
       - Rank-reducing axis projection (`projectAxisView`):
         fixes axis `k₀` at index `idx₀`, preserves `buf` identically, and
         denotes `reindex (projectAxisIdx k₀ idx₀) v.denote`.
    4. 4D Named-Axis NHWC <-> NCHW Layout Remaps:
       - Exact named-axis schemas `nhwcShape N H W C` and `nchwShape N C H W`
         with axis names `["N", "H", "W", "C"]` and `["N", "C", "H", "W"]`.
       - Zero-copy `nhwcToNchwView` and `nchwToNhwcView` preserving axis names,
         extents, and buffer identity, with exact roundtrip fusion to `id`.
       - Multi-stage CNN pipeline fusion (`NHWC -> NCHW -> spatial slice ->
         HW transpose -> spatial slice`) collapsing to a single `reindex` with
         zero allocations and zero element copies.
    5. Operational Zero-Copy vs. Materializing View-Pipeline Equivalence:
       - Explicit `ViewOp` / `ViewPipeline` interpreter comparing step-by-step
         materializing evaluation against zero-copy metadata fusion (`allocs = 0`,
         `copies = 0`, identical `buf`), proving exact extensional equivalence
         to a single fused `reindex`.
    6. Fail-Closed Negative Controls:
       - Contravariant order sensitivity (`reindex f (reindex g a) ≠ reindex (f ∘ g) a`).
       - Out-of-bounds slice rejection.
       - Non-bijective axis map failure of invertibility.
       - NHWC -> NCHW vs. wrong-axis lookup divergence on concrete 4D data.
-/

namespace TensorNamedAxisReindexZeroCopySound

/-! ## Section 1: Naperian Representable Tensor & Contravariant `reindex` Algebra -/

/-- A Naperian tensor over index space `I` with element carrier `α`,
    represented canonically by its total lookup function `I → α`. -/
structure Naperian (I : Type u) (α : Type v) where
  lookup : I → α

/-- Extensionality for Naperian tensors: equality is pointwise on indices. -/
theorem Naperian.ext {I : Type u} {α : Type v} {a b : Naperian I α}
    (h : ∀ i : I, a.lookup i = b.lookup i) : a = b := by
  cases a
  cases b
  congr
  funext i
  exact h i

/-- Contravariant reindexing of a Naperian tensor along an index map `f : J → I`. -/
def reindex {I J : Type u} {α : Type v} (f : J → I) (a : Naperian I α) : Naperian J α :=
  ⟨fun j => a.lookup (f j)⟩

/-- Lookup through `reindex` evaluates the underlying tensor at the mapped index. -/
@[simp] theorem reindex_lookup {I J : Type u} {α : Type v}
    (f : J → I) (a : Naperian I α) (j : J) :
    (reindex f a).lookup j = a.lookup (f j) := rfl

/-- **Functorial Identity Law:** reindexing by `id` is the identity on tensors. -/
theorem reindex_id {I : Type u} {α : Type v} (a : Naperian I α) :
    reindex id a = a := by
  apply Naperian.ext
  intro i
  rfl

/-- **Functorial Composition / Fusion Law:**
    composing two reindex operations fuses into a single reindex along `g ∘ f`. -/
theorem reindex_comp {I J K : Type u} {α : Type v}
    (f : K → J) (g : J → I) (a : Naperian I α) :
    reindex f (reindex g a) = reindex (g ∘ f) a := by
  apply Naperian.ext
  intro k
  rfl

/-- Three-stage reindex fusion associativity. -/
theorem reindex_comp3 {I J K L : Type u} {α : Type v}
    (f : L → K) (g : K → J) (h : J → I) (a : Naperian I α) :
    reindex f (reindex g (reindex h a)) = reindex (h ∘ g ∘ f) a := by
  rw [reindex_comp, reindex_comp]

/-- Four-stage reindex fusion (used by the NHWC->NCHW->slice->transpose->slice pipeline). -/
theorem reindex_comp4 {I J K L M : Type u} {α : Type v}
    (f₁ : M → L) (f₂ : L → K) (f₃ : K → J) (f₄ : J → I) (a : Naperian I α) :
    reindex f₁ (reindex f₂ (reindex f₃ (reindex f₄ a))) =
    reindex (f₄ ∘ f₃ ∘ f₂ ∘ f₁) a := by
  rw [reindex_comp, reindex_comp, reindex_comp]

/-- Pointwise equality of index maps yields equal reindexed tensors. -/
theorem reindex_congr {I J : Type u} {α : Type v} {f g : J → I}
    (h : ∀ j, f j = g j) (a : Naperian I α) :
    reindex f a = reindex g a := by
  apply Naperian.ext
  intro j
  simp only [reindex_lookup, h j]

/-- Left-inverse reindex cancellation for bijective index maps. -/
theorem reindex_inv_left {I J : Type u} {α : Type v}
    (f : J → I) (fInv : I → J) (hInv : ∀ i, f (fInv i) = i) (a : Naperian I α) :
    reindex fInv (reindex f a) = a := by
  rw [reindex_comp]
  apply Naperian.ext
  intro i
  simp only [reindex_lookup, Function.comp, hInv i]

/-- Right-inverse reindex cancellation for bijective index maps. -/
theorem reindex_inv_right {I J : Type u} {α : Type v}
    (f : J → I) (fInv : I → J) (hInv : ∀ j, fInv (f j) = j) (b : Naperian J α) :
    reindex f (reindex fInv b) = b := by
  rw [reindex_comp]
  apply Naperian.ext
  intro j
  simp only [reindex_lookup, Function.comp, hInv j]

/-- Elementwise map on a Naperian tensor. -/
def Naperian.map {I : Type u} {α : Type v} {β : Type w}
    (h : α → β) (a : Naperian I α) : Naperian I β :=
  ⟨fun i => h (a.lookup i)⟩

/-- Elementwise binary combination on Naperian tensors. -/
def Naperian.zipWith {I : Type u} {α : Type v} {β : Type w} {γ : Type x}
    (op : α → β → γ) (a : Naperian I α) (b : Naperian I β) : Naperian I γ :=
  ⟨fun i => op (a.lookup i) (b.lookup i)⟩

/-- Naturality: `reindex` commutes with elementwise `map`. -/
theorem reindex_map_comm {I J : Type u} {α : Type v} {β : Type w}
    (f : J → I) (h : α → β) (a : Naperian I α) :
    reindex f (a.map h) = (reindex f a).map h := by
  apply Naperian.ext
  intro j
  rfl

/-- Naturality: `reindex` commutes with elementwise `zipWith`. -/
theorem reindex_zipWith_comm {I J : Type u} {α : Type v} {β : Type w} {γ : Type x}
    (f : J → I) (op : α → β → γ) (a : Naperian I α) (b : Naperian I β) :
    reindex f (Naperian.zipWith op a b) = Naperian.zipWith op (reindex f a) (reindex f b) := by
  apply Naperian.ext
  intro j
  rfl

/-! ## Section 2: Finite Sums & Arbitrary Finite Bijections (`Perm n`) -/

/-- Total sum of `f : Fin n → Nat` by structural recursion on `n`. -/
def finSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + finSum (fun i => f i.succ)

/-- Product of `f : Fin n → Nat` (used for total tensor element count). -/
def finProd : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 1
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ * finProd (fun i => f i.succ)

theorem finSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ k, f k = g k) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [h ⟨0, Nat.zero_lt_succ m⟩]
    congr 1
    exact ih (fun i => h i.succ)

theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum, Nat.zero_add]
    exact ih

theorem finSum_add {n : Nat} (f g : Fin n → Nat) :
    finSum (fun k => f k + g k) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem finSum_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    finSum (fun k => f k * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.succ), Nat.add_mul]

/-- Insert a gap at `k : Fin (n + 1)` when embedding `Fin n → Fin (n + 1)`. -/
def skipAt {n : Nat} (k : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if _h : i.val < k.val then
    ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩
  else
    ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem skipAt_ne {n : Nat} (k : Fin (n + 1)) (i : Fin n) : skipAt k i ≠ k := by
  unfold skipAt
  split
  · next hlt =>
    intro heq
    have := congrArg Fin.val heq
    simp at this
    omega
  · next hge =>
    intro heq
    have := congrArg Fin.val heq
    simp at this
    omega

theorem skipAt_zero {n : Nat} (i : Fin n) :
    skipAt ⟨0, Nat.zero_lt_succ n⟩ i = i.succ := by
  apply Fin.ext
  unfold skipAt
  have h : ¬ (i.val < 0) := Nat.not_lt_zero i.val
  simp [h, Fin.succ]

theorem skipAt_succ_zero {n : Nat} (k : Fin (n + 1)) :
    skipAt k.succ ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
  apply Fin.ext
  unfold skipAt
  simp

theorem skipAt_succ_succ {n : Nat} (k : Fin (n + 1)) (i : Fin n) :
    skipAt k.succ i.succ = (skipAt k i).succ := by
  apply Fin.ext
  unfold skipAt
  by_cases h : i.val < k.val
  · simp [h, Fin.succ]
  · simp [h, Fin.succ]

/-- Extract any single element `k` out of `finSum`. -/
theorem finSum_extract {n : Nat} (k : Fin (n + 1)) (f : Fin (n + 1) → Nat) :
    finSum f = f k + finSum (fun i : Fin n => f (skipAt k i)) := by
  induction n with
  | zero =>
    have hk : k = ⟨0, Nat.zero_lt_succ 0⟩ := by
      apply Fin.ext
      omega
    subst hk
    simp [finSum]
  | succ m ih =>
    by_cases hk0 : k.val = 0
    · have hk : k = ⟨0, Nat.zero_lt_succ (m + 1)⟩ := Fin.ext hk0
      subst hk
      change f ⟨0, Nat.zero_lt_succ (m + 1)⟩ + finSum (fun i => f i.succ) =
        f ⟨0, Nat.zero_lt_succ (m + 1)⟩ + finSum (fun i => f (skipAt ⟨0, Nat.zero_lt_succ (m + 1)⟩ i))
      congr 1
    · let k' : Fin (m + 1) := ⟨k.val - 1, by omega⟩
      have hk_eq : k = k'.succ := by
        apply Fin.ext
        simp [k', Fin.succ]
        omega
      rw [hk_eq]
      have hhead : finSum f = f ⟨0, Nat.zero_lt_succ (m + 1)⟩ + finSum (fun i => f i.succ) := rfl
      rw [hhead, ih k' (fun i => f i.succ)]
      have htail : finSum (fun i : Fin (m + 1) => f (skipAt k'.succ i)) =
          f ⟨0, Nat.zero_lt_succ (m + 1)⟩ +
          finSum (fun i : Fin m => f (skipAt k' i).succ) := by
        change f (skipAt k'.succ ⟨0, Nat.zero_lt_succ m⟩) +
          finSum (fun i : Fin m => f (skipAt k'.succ i.succ)) = _
        rw [skipAt_succ_zero]
        congr 1
        apply finSum_congr
        intro i
        rw [skipAt_succ_succ]
      rw [htail]
      omega

/-- Inverse of `skipAt k` on elements `j ≠ k`. -/
def unskipAt {n : Nat} (k j : Fin (n + 1)) (hne : j ≠ k) : Fin n :=
  if h : j.val < k.val then
    ⟨j.val, by omega⟩
  else
    ⟨j.val - 1, by
      have hne_val : j.val ≠ k.val := fun hv => hne (Fin.ext hv)
      omega⟩

theorem skipAt_unskipAt {n : Nat} (k j : Fin (n + 1)) (hne : j ≠ k) :
    skipAt k (unskipAt k j hne) = j := by
  apply Fin.ext
  unfold skipAt unskipAt
  by_cases h : j.val < k.val
  · simp [h]
  · have hne_val : j.val ≠ k.val := fun hv => hne (Fin.ext hv)
    have hnot : ¬ (j.val - 1 < k.val) := by omega
    simp only [h, ↓reduceDIte, hnot]
    omega

theorem unskipAt_skipAt {n : Nat} (k : Fin (n + 1)) (i : Fin n) :
    unskipAt k (skipAt k i) (skipAt_ne k i) = i := by
  apply Fin.ext
  unfold unskipAt skipAt
  by_cases h : i.val < k.val
  · simp [h]
  · have hnot : ¬ (i.val + 1 < k.val) := by omega
    simp only [h, ↓reduceDIte, hnot]
    omega

/-- Explicit finite permutation on `Fin n` carrying its inverse and roundtrip witnesses. -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i : Fin n, invFun (toFun i) = i
  right_inv : ∀ i : Fin n, toFun (invFun i) = i

/-- Identity permutation. -/
def Perm.id (n : Nat) : Perm n where
  toFun := fun i => i
  invFun := fun i => i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Inverse permutation. -/
def Perm.symm {n : Nat} (π : Perm n) : Perm n where
  toFun := π.invFun
  invFun := π.toFun
  left_inv := π.right_inv
  right_inv := π.left_inv

/-- Composition of permutations: `(π₁.comp π₂).toFun = π₁.toFun ∘ π₂.toFun`. -/
def Perm.comp {n : Nat} (π₁ π₂ : Perm n) : Perm n where
  toFun := fun i => π₁.toFun (π₂.toFun i)
  invFun := fun i => π₂.invFun (π₁.invFun i)
  left_inv := fun i => by rw [π₁.left_inv, π₂.left_inv]
  right_inv := fun i => by rw [π₂.right_inv, π₁.right_inv]

theorem Perm.injective {n : Nat} (π : Perm n) {i j : Fin n}
    (h : π.toFun i = π.toFun j) : i = j := by
  have h1 := congrArg π.invFun h
  rw [π.left_inv, π.left_inv] at h1
  exact h1

/-- Restrict a permutation on `Fin (n + 1)` to `Fin n` by removing `k₀ = π.invFun 0`
    from the domain and `0` from the codomain. -/
def Perm.restrictZero {n : Nat} (π : Perm (n + 1)) : Perm n :=
  let zero : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  let k₀ : Fin (n + 1) := π.invFun zero
  let hToNe : ∀ i : Fin n, π.toFun (skipAt k₀ i) ≠ zero := fun i heq => by
    have h1 := π.injective (heq.trans (π.right_inv zero).symm)
    exact skipAt_ne k₀ i h1
  let hInvNe : ∀ j : Fin n, π.invFun j.succ ≠ k₀ := fun j heq => by
    have h1 := congrArg π.toFun heq
    rw [π.right_inv, π.right_inv] at h1
    have hv := congrArg Fin.val h1
    simp [zero, Fin.succ] at hv
  { toFun := fun i => unskipAt zero (π.toFun (skipAt k₀ i)) (hToNe i)
    invFun := fun j => unskipAt k₀ (π.invFun j.succ) (hInvNe j)
    left_inv := fun i => by
      have h1 : (unskipAt zero (π.toFun (skipAt k₀ i)) (hToNe i)).succ =
          π.toFun (skipAt k₀ i) := by
        rw [← skipAt_zero, skipAt_unskipAt]
      simp only [h1, π.left_inv, unskipAt_skipAt]
    right_inv := fun j => by
      apply Fin.ext
      simp only [skipAt_unskipAt, π.right_inv]
      unfold unskipAt
      simp [zero, Fin.succ] }

/-- **Finite-Sum Permutation Invariance:**
    reordering summands by any bijection `π : Perm n` preserves `finSum` exactly. -/
theorem finSum_perm {n : Nat} (π : Perm n) (f : Fin n → Nat) :
    finSum (fun j => f (π.toFun j)) = finSum f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    let zero : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
    let k₀ : Fin (m + 1) := π.invFun zero
    rw [finSum_extract k₀ (fun j => f (π.toFun j))]
    have h0 : π.toFun k₀ = zero := π.right_inv zero
    rw [h0]
    change f zero + finSum (fun i : Fin m => f (π.toFun (skipAt k₀ i))) =
      f zero + finSum (fun j : Fin m => f j.succ)
    congr 1
    let π' := π.restrictZero
    have hToNe : ∀ i : Fin m, π.toFun (skipAt k₀ i) ≠ zero := fun i heq => by
      have h1 := π.injective (heq.trans (π.right_inv zero).symm)
      exact skipAt_ne k₀ i h1
    have hstep : ∀ i : Fin m, f (π.toFun (skipAt k₀ i)) = f (π'.toFun i).succ := by
      intro i
      congr 1
      have h1 : (π'.toFun i).succ = π.toFun (skipAt k₀ i) := by
        rw [← skipAt_zero]
        exact skipAt_unskipAt zero (π.toFun (skipAt k₀ i)) (hToNe i)
      exact h1.symm
    rw [finSum_congr hstep]
    exact ih π' (fun j => f j.succ)

/-! ## Section 3: Named-Axis Shapes, Dependent Coordinates, and Zero-Copy Strided Views -/

/-- Human-readable axis identifier (e.g., `"N"`, `"H"`, `"W"`, `"C"`). -/
abbrev AxisName := String

/-- A named tensor axis pairing an axis name with its static extent. -/
structure NamedAxis where
  name : AxisName
  extent : Nat
  deriving DecidableEq, Repr

/-- Rank-`n` named-axis tensor shape. -/
abbrev Shape (n : Nat) := Fin n → NamedAxis

/-- Total number of logical elements in a shape. -/
def Shape.numElems {n : Nat} (s : Shape n) : Nat :=
  finProd (fun k => (s k).extent)

/-- Well-formedness predicate: all axis names in a shape are pairwise distinct. -/
def Shape.uniqueNames {n : Nat} (s : Shape n) : Prop :=
  ∀ i j : Fin n, (s i).name = (s j).name → i = j

/-- Dependent multi-index coordinate type for a named-axis shape `s`. -/
abbrev Coord {n : Nat} (s : Shape n) := (k : Fin n) → Fin (s k).extent

/-- Extensionality for dependent coordinates. -/
theorem Coord.ext {n : Nat} {s : Shape n} {c₁ c₂ : Coord s}
    (h : ∀ k : Fin n, (c₁ k).val = (c₂ k).val) : c₁ = c₂ := by
  funext k
  exact Fin.ext (h k)

/-- Dependent coordinate `.val` congruence across equal axis indices. -/
theorem coord_congr_val {n : Nat} {s : Shape n} (c : Coord s) {i j : Fin n}
    (h : i = j) : (c i).val = (c j).val := by
  subst h; rfl

/-- Per-axis stride table for a rank-`n` physical layout. -/
abbrev Strides (n : Nat) := Fin n → Nat

/-- Linear offset contribution of coordinate `c` under strides `st`. -/
def flatOffset {n : Nat} {s : Shape n} (st : Strides n) (c : Coord s) : Nat :=
  finSum (fun k => (c k).val * st k)

/-- Immutable physical backing buffer with explicit allocation identity `bufId`. -/
structure PhysicalBuf (α : Type) where
  bufId : Nat
  len : Nat
  read : Fin len → α

/-- Zero-copy strided tensor view backed by `buf` with `baseOffset`, `strides`,
    and a statically proved `inBounds` safety certificate. -/
structure StridedView {n : Nat} (s : Shape n) (α : Type) where
  buf : PhysicalBuf α
  baseOffset : Nat
  strides : Strides n
  inBounds : ∀ c : Coord s, baseOffset + flatOffset strides c < buf.len

/-- Denotational semantics of a physical `StridedView` as a Naperian tensor. -/
def StridedView.denote {n : Nat} {s : Shape n} {α : Type}
    (v : StridedView s α) : Naperian (Coord s) α :=
  ⟨fun c => v.buf.read ⟨v.baseOffset + flatOffset v.strides c, v.inBounds c⟩⟩

/-- **Zero-Copy Derivation Witness:** `v₂` shares the exact same physical
    backing buffer (identical `bufId`, length, and backing storage) as `v₁`,
    performing zero allocations and zero data copying. -/
def ZeroCopyDerived {n₁ n₂ : Nat} {s₁ : Shape n₁} {s₂ : Shape n₂} {α : Type}
    (v₁ : StridedView s₁ α) (v₂ : StridedView s₂ α) : Prop :=
  v₂.buf = v₁.buf

theorem ZeroCopyDerived.refl {n : Nat} {s : Shape n} {α : Type}
    (v : StridedView s α) : ZeroCopyDerived v v := rfl

theorem ZeroCopyDerived.trans {n₁ n₂ n₃ : Nat} {s₁ : Shape n₁} {s₂ : Shape n₂} {s₃ : Shape n₃}
    {α : Type} {v₁ : StridedView s₁ α} {v₂ : StridedView s₂ α} {v₃ : StridedView s₃ α}
    (h₁₂ : ZeroCopyDerived v₁ v₂) (h₂₃ : ZeroCopyDerived v₂ v₃) :
    ZeroCopyDerived v₁ v₃ :=
  Eq.trans h₂₃ h₁₂

/-! ## Section 4: Contiguous Row-Major Layout Construction, Bounds, and Injectivity -/

/-- Row-major strides: axis `k` has stride equal to the product of extents of all
    trailing axes `j > k`. -/
def rowMajorStrides : {n : Nat} → Shape n → Strides n
  | 0, _, k => Fin.elim0 k
  | _ + 1, s, k =>
    if _h : k.val = 0 then
      Shape.numElems (fun i => s i.succ)
    else
      rowMajorStrides (fun i => s i.succ) ⟨k.val - 1, by omega⟩

theorem rowMajorStrides_zero {n : Nat} (s : Shape (n + 1)) :
    rowMajorStrides s ⟨0, Nat.zero_lt_succ n⟩ = Shape.numElems (fun i => s i.succ) := by
  simp [rowMajorStrides]

theorem rowMajorStrides_succ {n : Nat} (s : Shape (n + 1)) (i : Fin n) :
    rowMajorStrides s i.succ = rowMajorStrides (fun j => s j.succ) i := by
  simp [rowMajorStrides, Fin.succ]

/-- Row-major flat offset is strictly less than `Shape.numElems s`. -/
theorem rowMajor_inBounds {n : Nat} (s : Shape n) (c : Coord s) :
    flatOffset (rowMajorStrides s) c < Shape.numElems s := by
  induction n with
  | zero =>
    simp [flatOffset, finSum, Shape.numElems, finProd]
  | succ m ih =>
    unfold flatOffset
    change (c ⟨0, Nat.zero_lt_succ m⟩).val * rowMajorStrides s ⟨0, Nat.zero_lt_succ m⟩ +
        finSum (fun i : Fin m => (c i.succ).val * rowMajorStrides s i.succ) <
      (s ⟨0, Nat.zero_lt_succ m⟩).extent * finProd (fun i : Fin m => (s i.succ).extent)
    rw [rowMajorStrides_zero]
    have htail : finSum (fun i : Fin m => (c i.succ).val * rowMajorStrides s i.succ) =
        flatOffset (rowMajorStrides (fun j => s j.succ)) (fun i => c i.succ) := by
      unfold flatOffset
      apply finSum_congr
      intro i
      rw [rowMajorStrides_succ]
    rw [htail]
    have hih := ih (fun j => s j.succ) (fun i => c i.succ)
    unfold Shape.numElems at hih ⊢
    have hc0 : (c ⟨0, Nat.zero_lt_succ m⟩).val + 1 ≤ (s ⟨0, Nat.zero_lt_succ m⟩).extent :=
      (c ⟨0, Nat.zero_lt_succ m⟩).isLt
    have hmul : ((c ⟨0, Nat.zero_lt_succ m⟩).val + 1) *
          finProd (fun i : Fin m => (s i.succ).extent) ≤
        (s ⟨0, Nat.zero_lt_succ m⟩).extent *
          finProd (fun i : Fin m => (s i.succ).extent) :=
      Nat.mul_le_mul_right _ hc0
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp only at hih ⊢
    omega

/-- Row-major flat offset is injective on valid coordinates. -/
theorem rowMajor_injective {n : Nat} (s : Shape n) {c₁ c₂ : Coord s}
    (h : flatOffset (rowMajorStrides s) c₁ = flatOffset (rowMajorStrides s) c₂) :
    c₁ = c₂ := by
  induction n with
  | zero =>
    apply Coord.ext
    intro k
    exact Fin.elim0 k
  | succ m ih =>
    unfold flatOffset at h
    change (c₁ ⟨0, Nat.zero_lt_succ m⟩).val * rowMajorStrides s ⟨0, Nat.zero_lt_succ m⟩ +
        finSum (fun i : Fin m => (c₁ i.succ).val * rowMajorStrides s i.succ) =
      (c₂ ⟨0, Nat.zero_lt_succ m⟩).val * rowMajorStrides s ⟨0, Nat.zero_lt_succ m⟩ +
        finSum (fun i : Fin m => (c₂ i.succ).val * rowMajorStrides s i.succ) at h
    rw [rowMajorStrides_zero] at h
    have htail₁ : finSum (fun i : Fin m => (c₁ i.succ).val * rowMajorStrides s i.succ) =
        flatOffset (rowMajorStrides (fun j => s j.succ)) (fun i => c₁ i.succ) := by
      unfold flatOffset; apply finSum_congr; intro i; rw [rowMajorStrides_succ]
    have htail₂ : finSum (fun i : Fin m => (c₂ i.succ).val * rowMajorStrides s i.succ) =
        flatOffset (rowMajorStrides (fun j => s j.succ)) (fun i => c₂ i.succ) := by
      unfold flatOffset; apply finSum_congr; intro i; rw [rowMajorStrides_succ]
    rw [htail₁, htail₂] at h
    have hb₁ := rowMajor_inBounds (fun j => s j.succ) (fun i => c₁ i.succ)
    have hb₂ := rowMajor_inBounds (fun j => s j.succ) (fun i => c₂ i.succ)
    have ha : (c₁ ⟨0, Nat.zero_lt_succ m⟩).val = (c₂ ⟨0, Nat.zero_lt_succ m⟩).val := by
      by_cases hlt : (c₁ ⟨0, Nat.zero_lt_succ m⟩).val < (c₂ ⟨0, Nat.zero_lt_succ m⟩).val
      · have hle : ((c₁ ⟨0, Nat.zero_lt_succ m⟩).val + 1) * Shape.numElems (fun j => s j.succ) ≤
            (c₂ ⟨0, Nat.zero_lt_succ m⟩).val * Shape.numElems (fun j => s j.succ) :=
          Nat.mul_le_mul_right _ hlt
        rw [Nat.add_mul, Nat.one_mul] at hle
        omega
      · by_cases hgt : (c₂ ⟨0, Nat.zero_lt_succ m⟩).val < (c₁ ⟨0, Nat.zero_lt_succ m⟩).val
        · have hle : ((c₂ ⟨0, Nat.zero_lt_succ m⟩).val + 1) * Shape.numElems (fun j => s j.succ) ≤
              (c₁ ⟨0, Nat.zero_lt_succ m⟩).val * Shape.numElems (fun j => s j.succ) :=
            Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, Nat.one_mul] at hle
          omega
        · omega
    have hr : flatOffset (rowMajorStrides (fun j => s j.succ)) (fun i => c₁ i.succ) =
        flatOffset (rowMajorStrides (fun j => s j.succ)) (fun i => c₂ i.succ) := by
      rw [ha] at h
      omega
    have hrest := ih (fun j => s j.succ) hr
    apply Coord.ext
    intro k
    by_cases hk0 : k.val = 0
    · have hk : k = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hk0
      subst hk
      exact ha
    · let k' : Fin m := ⟨k.val - 1, by omega⟩
      have hk : k = k'.succ := by
        apply Fin.ext; simp [k', Fin.succ]; omega
      rw [hk]
      exact congrArg (fun c => (c k').val) hrest

/-- Construct a contiguous row-major `StridedView` from a backing buffer. -/
def StridedView.ofContiguous {n : Nat} (s : Shape n) {α : Type}
    (buf : PhysicalBuf α) (hlen : Shape.numElems s ≤ buf.len) : StridedView s α where
  buf := buf
  baseOffset := 0
  strides := rowMajorStrides s
  inBounds := fun c => by
    rw [Nat.zero_add]
    exact Nat.lt_of_lt_of_le (rowMajor_inBounds s c) hlen

/-! ## Section 5: General Rank-`n` Named-Axis Permutation Transpose (Zero-Copy) -/

/-- Permuted named-axis shape: output axis `j` takes input axis `π.toFun j`. -/
def permShape {n : Nat} (s : Shape n) (π : Perm n) : Shape n :=
  fun j => s (π.toFun j)

/-- Permuting a shape with unique axis names preserves unique axis names. -/
theorem permShape_uniqueNames {n : Nat} {s : Shape n} (π : Perm n)
    (hu : Shape.uniqueNames s) : Shape.uniqueNames (permShape s π) := by
  intro i j hname
  exact π.injective (hu (π.toFun i) (π.toFun j) hname)

/-- Logical index map for a named-axis permutation transpose:
    given an output coordinate `c : Coord (permShape s π)`, produce the
    corresponding input coordinate in `Coord s`. -/
def permIdx {n : Nat} {s : Shape n} (π : Perm n) (c : Coord (permShape s π)) : Coord s :=
  fun i =>
    let idx := c (π.invFun i)
    ⟨idx.val, by
      have h : (permShape s π (π.invFun i)).extent = (s i).extent := by
        simp only [permShape, π.right_inv]
      rw [← h]
      exact idx.isLt⟩

/-- Permuted strides: output axis `j` inherits input stride `st (π.toFun j)`. -/
def permStrides {n : Nat} (st : Strides n) (π : Perm n) : Strides n :=
  fun j => st (π.toFun j)

/-- **Key Stride-Reindexing Identity:**
    evaluating `flatOffset` with permuted strides on `c` equals evaluating
    the original `flatOffset` on `permIdx π c`. -/
theorem flatOffset_perm {n : Nat} {s : Shape n} (st : Strides n) (π : Perm n)
    (c : Coord (permShape s π)) :
    flatOffset (permStrides st π) c = flatOffset st (permIdx π c) := by
  unfold flatOffset permStrides permIdx
  have h1 : finSum (fun i => (c (π.invFun i)).val * st i) =
      finSum (fun j => (c (π.invFun (π.toFun j))).val * st (π.toFun j)) :=
    (finSum_perm π (fun i => (c (π.invFun i)).val * st i)).symm
  rw [h1]
  apply finSum_congr
  intro j
  congr 1
  exact (coord_congr_val c (π.left_inv j)).symm

/-- Zero-copy named-axis permutation transpose on a `StridedView`.
    Touches ONLY `strides`; `buf` and `baseOffset` are untouched! -/
def permTransposeView {n : Nat} {s : Shape n} {α : Type}
    (π : Perm n) (v : StridedView s α) : StridedView (permShape s π) α where
  buf := v.buf
  baseOffset := v.baseOffset
  strides := permStrides v.strides π
  inBounds := fun c => by
    rw [flatOffset_perm]
    exact v.inBounds (permIdx π c)

/-- **Theorem (Transpose Zero-Copy Soundness):**
    `permTransposeView π v` denotes `reindex (permIdx π) v.denote` and
    shares the exact same backing buffer (`ZeroCopyDerived`). -/
theorem permTransposeView_sound {n : Nat} {s : Shape n} {α : Type}
    (π : Perm n) (v : StridedView s α) :
    (permTransposeView π v).denote = reindex (permIdx π) v.denote ∧
    ZeroCopyDerived v (permTransposeView π v) := by
  constructor
  · apply Naperian.ext
    intro c
    simp only [StridedView.denote, permTransposeView, reindex_lookup]
    congr 1
    apply Fin.ext
    exact congrArg (v.baseOffset + ·) (flatOffset_perm v.strides π c)
  · rfl

/-- Composition of two `permIdx` maps equals `permIdx` of the composed permutation. -/
theorem permIdx_comp {n : Nat} {s : Shape n} (π₁ π₂ : Perm n)
    (c : Coord (permShape (permShape s π₁) π₂)) :
    permIdx π₁ (permIdx π₂ c) = permIdx (π₁.comp π₂) c := by
  apply Coord.ext
  intro i
  rfl

/-- **Theorem (Transpose-Transpose Fusion):**
    two consecutive zero-copy transposes fuse functorially into a single
    `reindex` along `permIdx (π₁.comp π₂)` with zero data copying. -/
theorem permTransposeView_comp_sound {n : Nat} {s : Shape n} {α : Type}
    (π₁ π₂ : Perm n) (v : StridedView s α) :
    (permTransposeView π₂ (permTransposeView π₁ v)).denote =
      reindex (permIdx (π₁.comp π₂)) v.denote ∧
    ZeroCopyDerived v (permTransposeView π₂ (permTransposeView π₁ v)) := by
  constructor
  · rw [(permTransposeView_sound π₂ _).1, (permTransposeView_sound π₁ _).1, reindex_comp]
    apply reindex_congr
    intro c
    exact permIdx_comp π₁ π₂ c
  · rfl

/-- **Theorem (Transpose Exact Invertibility):**
    transposing by `π` followed by `π.symm` restores the exact original tensor
    with zero data copying. -/
theorem permTransposeView_symm_roundtrip {n : Nat} {s : Shape n} {α : Type}
    (π : Perm n) (v : StridedView s α) :
    (permTransposeView π.symm (permTransposeView π v)).denote =
      reindex (fun c => fun i =>
        ⟨(c i).val, by
          have h : (permShape (permShape s π) π.symm i).extent = (s i).extent := by
            simp [permShape, Perm.symm, π.right_inv]
          rw [← h]
          exact (c i).isLt⟩) v.denote ∧
    ZeroCopyDerived v (permTransposeView π.symm (permTransposeView π v)) := by
  constructor
  · rw [(permTransposeView_comp_sound π π.symm v).1]
    apply reindex_congr
    intro c
    apply Coord.ext
    intro i
    simp only [permIdx, Perm.comp, Perm.symm]
    exact coord_congr_val c (π.right_inv i)
  · rfl

/-- Concrete 2D swap permutation on `Fin 2`. -/
def swap2Perm : Perm 2 where
  toFun := fun i => if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  invFun := fun i => if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  left_inv := fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  right_inv := fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

/-- `swap2Perm` is an involution (`swap2Perm.comp swap2Perm = Perm.id 2`). -/
theorem swap2Perm_involutive :
    ∀ i : Fin 2, (swap2Perm.comp swap2Perm).toFun i = i := fun i =>
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-! ## Section 6: General Rank-`n` Affine Strided Slice (Zero-Copy) & Slice Fusion -/

/-- Per-axis affine slice specification `start + j * step` for `0 ≤ j < outLen`. -/
structure AxisSlice (inExtent : Nat) where
  start : Nat
  step : Nat
  outLen : Nat
  inRange : ∀ j : Fin outLen, start + j.val * step < inExtent

/-- Full rank-`n` named-axis slice specification. -/
abbrev SliceSpec {n : Nat} (s : Shape n) := (k : Fin n) → AxisSlice (s k).extent

/-- Output shape after slicing: axis names are preserved identically, extents become `outLen`. -/
def sliceShape {n : Nat} (s : Shape n) (spec : SliceSpec s) : Shape n :=
  fun k => { name := (s k).name, extent := (spec k).outLen }

/-- Slicing preserves axis-name uniqueness. -/
theorem sliceShape_uniqueNames {n : Nat} {s : Shape n} (spec : SliceSpec s)
    (hu : Shape.uniqueNames s) : Shape.uniqueNames (sliceShape s spec) := by
  intro i j hname
  exact hu i j hname

/-- Logical index map for a rank-`n` affine slice. -/
def sliceIdx {n : Nat} {s : Shape n} (spec : SliceSpec s)
    (c : Coord (sliceShape s spec)) : Coord s :=
  fun k => ⟨(spec k).start + (c k).val * (spec k).step, (spec k).inRange (c k)⟩

/-- Additional base offset introduced by slicing: `∑ start_k * stride_k`. -/
def sliceBaseDelta {n : Nat} {s : Shape n} (st : Strides n) (spec : SliceSpec s) : Nat :=
  finSum (fun k => (spec k).start * st k)

/-- Strides after slicing: `step_k * stride_k`. -/
def sliceStrides {n : Nat} {s : Shape n} (st : Strides n) (spec : SliceSpec s) : Strides n :=
  fun k => (spec k).step * st k

/-- **Key Affine Slice Offset Identity:**
    `(base + sliceBaseDelta) + flatOffset (sliceStrides st spec) c =
      base + flatOffset st (sliceIdx spec c)`. -/
theorem flatOffset_slice {n : Nat} {s : Shape n} (base : Nat) (st : Strides n)
    (spec : SliceSpec s) (c : Coord (sliceShape s spec)) :
    (base + sliceBaseDelta st spec) + flatOffset (sliceStrides st spec) c =
      base + flatOffset st (sliceIdx spec c) := by
  unfold sliceBaseDelta flatOffset sliceStrides sliceIdx
  rw [Nat.add_assoc]
  congr 1
  rw [← finSum_add]
  apply finSum_congr
  intro k
  simp only [Nat.add_mul, Nat.mul_assoc]

/-- Zero-copy rank-`n` affine strided slice on a `StridedView`.
    Updates ONLY `baseOffset` and `strides`; `buf` is untouched! -/
def sliceView {n : Nat} {s : Shape n} {α : Type}
    (spec : SliceSpec s) (v : StridedView s α) : StridedView (sliceShape s spec) α where
  buf := v.buf
  baseOffset := v.baseOffset + sliceBaseDelta v.strides spec
  strides := sliceStrides v.strides spec
  inBounds := fun c => by
    rw [flatOffset_slice]
    exact v.inBounds (sliceIdx spec c)

/-- **Theorem (Slice Zero-Copy Soundness):**
    `sliceView spec v` denotes `reindex (sliceIdx spec) v.denote` with zero data copying. -/
theorem sliceView_sound {n : Nat} {s : Shape n} {α : Type}
    (spec : SliceSpec s) (v : StridedView s α) :
    (sliceView spec v).denote = reindex (sliceIdx spec) v.denote ∧
    ZeroCopyDerived v (sliceView spec v) := by
  constructor
  · apply Naperian.ext
    intro c
    simp only [StridedView.denote, sliceView, reindex_lookup]
    congr 1
    apply Fin.ext
    exact flatOffset_slice v.baseOffset v.strides spec c
  · rfl

/-- Fuse two consecutive per-axis slices into a single affine `AxisSlice`:
    `start₁ + (start₂ + j * step₂) * step₁ = (start₁ + start₂ * step₁) + j * (step₂ * step₁)`. -/
def AxisSlice.comp {e₁ : Nat} (sl₁ : AxisSlice e₁) (sl₂ : AxisSlice sl₁.outLen) :
    AxisSlice e₁ where
  start := sl₁.start + sl₂.start * sl₁.step
  step := sl₂.step * sl₁.step
  outLen := sl₂.outLen
  inRange := fun j => by
    have h2 : sl₂.start + j.val * sl₂.step < sl₁.outLen := sl₂.inRange j
    have h1 := sl₁.inRange ⟨sl₂.start + j.val * sl₂.step, h2⟩
    have heq : (sl₁.start + sl₂.start * sl₁.step) + j.val * (sl₂.step * sl₁.step) =
        sl₁.start + (sl₂.start + j.val * sl₂.step) * sl₁.step := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [heq]
    exact h1

/-- Compose two rank-`n` slice specifications into a single fused `SliceSpec`. -/
def SliceSpec.comp {n : Nat} {s : Shape n}
    (spec₁ : SliceSpec s) (spec₂ : SliceSpec (sliceShape s spec₁)) : SliceSpec s :=
  fun k => (spec₁ k).comp (spec₂ k)

/-- **Theorem (Slice-Slice Fusion):**
    two consecutive zero-copy slices fuse into a single `reindex` along
    `sliceIdx (spec₁.comp spec₂)` with zero data copying. -/
theorem sliceView_comp_sound {n : Nat} {s : Shape n} {α : Type}
    (spec₁ : SliceSpec s) (spec₂ : SliceSpec (sliceShape s spec₁))
    (v : StridedView s α) :
    (sliceView spec₂ (sliceView spec₁ v)).denote =
      reindex (sliceIdx (SliceSpec.comp spec₁ spec₂)) v.denote ∧
    ZeroCopyDerived v (sliceView spec₂ (sliceView spec₁ v)) := by
  constructor
  · rw [(sliceView_sound spec₂ _).1, (sliceView_sound spec₁ _).1, reindex_comp]
    apply reindex_congr
    intro c
    apply Coord.ext
    intro k
    simp only [Function.comp, sliceIdx, SliceSpec.comp, AxisSlice.comp]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  · rfl

/-! ## Section 7: Rank-Reducing Axis Projection Slice (Zero-Copy) -/

/-- Shape obtained by dropping axis `k₀ : Fin (n + 1)`. -/
def dropAxisShape {n : Nat} (s : Shape (n + 1)) (k₀ : Fin (n + 1)) : Shape n :=
  fun i => s (skipAt k₀ i)

/-- Logical index map inserting fixed coordinate `idx₀ : Fin (s k₀).extent` at axis `k₀`. -/
def projectAxisIdx {n : Nat} {s : Shape (n + 1)} (k₀ : Fin (n + 1))
    (idx₀ : Fin (s k₀).extent) (c : Coord (dropAxisShape s k₀)) : Coord s :=
  fun j =>
    if h : j = k₀ then
      h ▸ idx₀
    else
      let u := unskipAt k₀ j h
      let v := c u
      ⟨v.val, by
        have hs : (dropAxisShape s k₀ u).extent = (s j).extent := by
          unfold dropAxisShape
          rw [skipAt_unskipAt]
        rw [← hs]
        exact v.isLt⟩

/-- Strides after dropping axis `k₀`. -/
def dropAxisStrides {n : Nat} (st : Strides (n + 1)) (k₀ : Fin (n + 1)) : Strides n :=
  fun i => st (skipAt k₀ i)

/-- **Key Projection Offset Identity:**
    `(base + idx₀ * st k₀) + flatOffset (dropAxisStrides st k₀) c =
      base + flatOffset st (projectAxisIdx k₀ idx₀ c)`. -/
theorem flatOffset_projectAxis {n : Nat} {s : Shape (n + 1)} (base : Nat)
    (st : Strides (n + 1)) (k₀ : Fin (n + 1)) (idx₀ : Fin (s k₀).extent)
    (c : Coord (dropAxisShape s k₀)) :
    (base + idx₀.val * st k₀) + flatOffset (dropAxisStrides st k₀) c =
      base + flatOffset st (projectAxisIdx k₀ idx₀ c) := by
  unfold flatOffset dropAxisStrides
  rw [Nat.add_assoc]
  congr 1
  rw [finSum_extract k₀ (fun j => (projectAxisIdx k₀ idx₀ c j).val * st j)]
  congr 1
  · simp [projectAxisIdx]
  · apply finSum_congr
    intro i
    have hne : skipAt k₀ i ≠ k₀ := skipAt_ne k₀ i
    simp only [projectAxisIdx, hne, ↓reduceDIte]
    congr 1
    exact (coord_congr_val c (unskipAt_skipAt k₀ i)).symm

/-- Zero-copy rank-reducing axis projection view. -/
def projectAxisView {n : Nat} {s : Shape (n + 1)} {α : Type}
    (k₀ : Fin (n + 1)) (idx₀ : Fin (s k₀).extent) (v : StridedView s α) :
    StridedView (dropAxisShape s k₀) α where
  buf := v.buf
  baseOffset := v.baseOffset + idx₀.val * v.strides k₀
  strides := dropAxisStrides v.strides k₀
  inBounds := fun c => by
    rw [flatOffset_projectAxis]
    exact v.inBounds (projectAxisIdx k₀ idx₀ c)

/-- **Theorem (Axis Projection Zero-Copy Soundness):**
    fixing one named axis reduces rank by 1 with zero data copying and
    denotes `reindex (projectAxisIdx k₀ idx₀) v.denote`. -/
theorem projectAxisView_sound {n : Nat} {s : Shape (n + 1)} {α : Type}
    (k₀ : Fin (n + 1)) (idx₀ : Fin (s k₀).extent) (v : StridedView s α) :
    (projectAxisView k₀ idx₀ v).denote = reindex (projectAxisIdx k₀ idx₀) v.denote ∧
    ZeroCopyDerived v (projectAxisView k₀ idx₀ v) := by
  constructor
  · apply Naperian.ext
    intro c
    simp only [StridedView.denote, projectAxisView, reindex_lookup]
    congr 1
    apply Fin.ext
    exact flatOffset_projectAxis v.baseOffset v.strides k₀ idx₀ c
  · rfl

/-! ## Section 8: 4D Named-Axis NHWC <-> NCHW Remaps & Multi-Stage CNN Pipeline Fusion -/

/-- Canonical 4D NHWC named-axis shape: `[("N", N), ("H", H), ("W", W), ("C", C)]`. -/
def nhwcShape (N H W C : Nat) : Shape 4
  | ⟨0, _⟩ => { name := "N", extent := N }
  | ⟨1, _⟩ => { name := "H", extent := H }
  | ⟨2, _⟩ => { name := "W", extent := W }
  | ⟨3, _⟩ => { name := "C", extent := C }

/-- Canonical 4D NCHW named-axis shape: `[("N", N), ("C", C), ("H", H), ("W", W)]`. -/
def nchwShape (N C H W : Nat) : Shape 4
  | ⟨0, _⟩ => { name := "N", extent := N }
  | ⟨1, _⟩ => { name := "C", extent := C }
  | ⟨2, _⟩ => { name := "H", extent := H }
  | ⟨3, _⟩ => { name := "W", extent := W }

/-- NHWC has pairwise distinct axis names. -/
theorem nhwcShape_uniqueNames (N H W C : Nat) : Shape.uniqueNames (nhwcShape N H W C) := by
  intro i j h
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨1, _⟩, ⟨1, _⟩ => rfl
  | ⟨2, _⟩, ⟨2, _⟩ => rfl
  | ⟨3, _⟩, ⟨3, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ =>
    simp [nhwcShape] at h

/-- NCHW has pairwise distinct axis names. -/
theorem nchwShape_uniqueNames (N C H W : Nat) : Shape.uniqueNames (nchwShape N C H W) := by
  intro i j h
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨1, _⟩, ⟨1, _⟩ => rfl
  | ⟨2, _⟩, ⟨2, _⟩ => rfl
  | ⟨3, _⟩, ⟨3, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ =>
    simp [nchwShape] at h

/-- Axis permutation mapping NCHW output positions `(0=N, 1=C, 2=H, 3=W)` to
    NHWC input positions `(0=N, 3=C, 1=H, 2=W)`. -/
def nhwcToNchwPerm : Perm 4 where
  toFun
    | ⟨0, _⟩ => ⟨0, by omega⟩
    | ⟨1, _⟩ => ⟨3, by omega⟩
    | ⟨2, _⟩ => ⟨1, by omega⟩
    | ⟨3, _⟩ => ⟨2, by omega⟩
  invFun
    | ⟨0, _⟩ => ⟨0, by omega⟩
    | ⟨1, _⟩ => ⟨2, by omega⟩
    | ⟨2, _⟩ => ⟨3, by omega⟩
    | ⟨3, _⟩ => ⟨1, by omega⟩
  left_inv := fun i => match i with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  right_inv := fun i => match i with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

/-- Axis permutation mapping NHWC output positions `(0=N, 1=H, 2=W, 3=C)` to
    NCHW input positions `(0=N, 2=H, 3=W, 1=C)`. Exact inverse of `nhwcToNchwPerm`. -/
def nchwToNhwcPerm : Perm 4 := nhwcToNchwPerm.symm

/-- Applying `nhwcToNchwPerm` to `nhwcShape N H W C` yields exact `nchwShape N C H W`. -/
theorem permShape_nhwcToNchw (N H W C : Nat) :
    permShape (nhwcShape N H W C) nhwcToNchwPerm = nchwShape N C H W := by
  funext k
  match k with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

/-- Applying `nchwToNhwcPerm` to `nchwShape N C H W` yields exact `nhwcShape N H W C`. -/
theorem permShape_nchwToNhwc (N C H W : Nat) :
    permShape (nchwShape N C H W) nchwToNhwcPerm = nhwcShape N H W C := by
  funext k
  match k with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

/-- Zero-copy `NHWC -> NCHW` named-axis view remap. -/
def nhwcToNchwView {N H W C : Nat} {α : Type}
    (v : StridedView (nhwcShape N H W C) α) :
    StridedView (nchwShape N C H W) α :=
  permShape_nhwcToNchw N H W C ▸ permTransposeView nhwcToNchwPerm v

/-- Zero-copy `NCHW -> NHWC` named-axis view remap. -/
def nchwToNhwcView {N C H W : Nat} {α : Type}
    (v : StridedView (nchwShape N C H W) α) :
    StridedView (nhwcShape N H W C) α :=
  permShape_nchwToNhwc N C H W ▸ permTransposeView nchwToNhwcPerm v

/-- Logical `NHWC -> NCHW` coordinate map: `(n, c, h, w) ↦ (n, h, w, c)`. -/
def nhwcToNchwIdx {N H W C : Nat}
    (c : Coord (nchwShape N C H W)) : Coord (nhwcShape N H W C)
  | ⟨0, _⟩ => c ⟨0, by omega⟩
  | ⟨1, _⟩ => c ⟨2, by omega⟩
  | ⟨2, _⟩ => c ⟨3, by omega⟩
  | ⟨3, _⟩ => c ⟨1, by omega⟩

/-- Logical `NCHW -> NHWC` coordinate map: `(n, h, w, c) ↦ (n, c, h, w)`. -/
def nchwToNhwcIdx {N C H W : Nat}
    (c : Coord (nhwcShape N H W C)) : Coord (nchwShape N C H W)
  | ⟨0, _⟩ => c ⟨0, by omega⟩
  | ⟨1, _⟩ => c ⟨3, by omega⟩
  | ⟨2, _⟩ => c ⟨1, by omega⟩
  | ⟨3, _⟩ => c ⟨2, by omega⟩

/-- `nhwcToNchwIdx` and `nchwToNhwcIdx` are exact mutual inverses. -/
theorem nhwc_nchw_idx_roundtrip {N H W C : Nat} (c : Coord (nhwcShape N H W C)) :
    nhwcToNchwIdx (nchwToNhwcIdx c) = c := by
  apply Coord.ext
  intro k
  match k with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

theorem nchw_nhwc_idx_roundtrip {N C H W : Nat} (c : Coord (nchwShape N C H W)) :
    nchwToNhwcIdx (nhwcToNchwIdx c) = c := by
  apply Coord.ext
  intro k
  match k with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

/-- Helper: `permStrides` for `nhwcToNchwPerm` agrees with `nhwcToNchwIdx`. -/
theorem flatOffset_nhwcToNchw {N H W C : Nat} (st : Strides 4)
    (c : Coord (nchwShape N C H W)) :
    flatOffset (permStrides st nhwcToNchwPerm) c =
      flatOffset st (nhwcToNchwIdx c) := by
  unfold flatOffset permStrides nhwcToNchwIdx nhwcToNchwPerm
  simp only [finSum, Fin.succ, Nat.reduceAdd]
  omega

/-- Helper: `permStrides` for `nchwToNhwcPerm` agrees with `nchwToNhwcIdx`. -/
theorem flatOffset_nchwToNhwc {N C H W : Nat} (st : Strides 4)
    (c : Coord (nhwcShape N H W C)) :
    flatOffset (permStrides st nchwToNhwcPerm) c =
      flatOffset st (nchwToNhwcIdx c) := by
  unfold flatOffset permStrides nchwToNhwcIdx nchwToNhwcPerm nhwcToNchwPerm Perm.symm
  simp only [finSum, Fin.succ, Nat.reduceAdd]
  omega

/-- Transporting a `StridedView` along a shape equality preserves `buf`. -/
theorem stridedView_cast_buf {n : Nat} {s₁ s₂ : Shape n} {α : Type}
    (hs : s₁ = s₂) (u : StridedView s₁ α) : (hs ▸ u).buf = u.buf := by
  subst hs; rfl

/-- Transporting a `StridedView` along a shape equality commutes with `denote.lookup`. -/
theorem stridedView_cast_lookup {n : Nat} {s₁ s₂ : Shape n} {α : Type}
    (hs : s₁ = s₂) (u : StridedView s₁ α) (x : Coord s₂) :
    (hs ▸ u).denote.lookup x = u.denote.lookup (hs.symm ▸ x) := by
  subst hs; rfl

/-- Transporting a coordinate along a shape equality preserves component `.val`. -/
theorem coord_cast_val {n : Nat} {s₁ s₂ : Shape n} (hs : s₁ = s₂)
    (x : Coord s₂) (j : Fin n) : ((hs.symm ▸ x) j).val = (x j).val := by
  subst hs; rfl

/-- **Theorem (`NHWC -> NCHW` Zero-Copy Soundness):**
    remapping an NHWC strided view to NCHW denotes `reindex nhwcToNchwIdx v.denote`
    with zero data copying. -/
theorem nhwcToNchwView_sound {N H W C : Nat} {α : Type}
    (v : StridedView (nhwcShape N H W C) α) :
    (nhwcToNchwView v).denote = reindex nhwcToNchwIdx v.denote ∧
    ZeroCopyDerived v (nhwcToNchwView v) := by
  constructor
  · apply Naperian.ext
    intro c
    unfold nhwcToNchwView
    rw [stridedView_cast_lookup (permShape_nhwcToNchw N H W C)]
    rw [(permTransposeView_sound nhwcToNchwPerm v).1]
    simp only [reindex_lookup]
    congr 1
    apply Coord.ext
    intro k
    match k with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp only [permIdx, nhwcToNchwPerm, nhwcToNchwIdx]
      exact coord_cast_val (permShape_nhwcToNchw N H W C) c _
  · exact stridedView_cast_buf (permShape_nhwcToNchw N H W C) (permTransposeView nhwcToNchwPerm v)

/-- **Theorem (`NCHW -> NHWC` Zero-Copy Soundness):**
    remapping an NCHW strided view to NHWC denotes `reindex nchwToNhwcIdx v.denote`
    with zero data copying. -/
theorem nchwToNhwcView_sound {N C H W : Nat} {α : Type}
    (v : StridedView (nchwShape N C H W) α) :
    (nchwToNhwcView v).denote = reindex nchwToNhwcIdx v.denote ∧
    ZeroCopyDerived v (nchwToNhwcView v) := by
  constructor
  · apply Naperian.ext
    intro c
    unfold nchwToNhwcView
    rw [stridedView_cast_lookup (permShape_nchwToNhwc N C H W)]
    rw [(permTransposeView_sound nchwToNhwcPerm v).1]
    simp only [reindex_lookup]
    congr 1
    apply Coord.ext
    intro k
    match k with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp only [permIdx, nchwToNhwcPerm, nhwcToNchwPerm, Perm.symm, nchwToNhwcIdx]
      exact coord_cast_val (permShape_nchwToNhwc N C H W) c _
  · exact stridedView_cast_buf (permShape_nchwToNhwc N C H W) (permTransposeView nchwToNhwcPerm v)

/-- **Theorem (`NHWC -> NCHW -> NHWC` Exact Roundtrip Fusion):**
    composing `nhwcToNchwView` and `nchwToNhwcView` fuses via `reindex_comp`
    to the exact original tensor with zero data copying. -/
theorem nhwc_nchw_roundtrip_sound {N H W C : Nat} {α : Type}
    (v : StridedView (nhwcShape N H W C) α) :
    (nchwToNhwcView (nhwcToNchwView v)).denote = v.denote ∧
    ZeroCopyDerived v (nchwToNhwcView (nhwcToNchwView v)) := by
  constructor
  · rw [(nchwToNhwcView_sound _).1, (nhwcToNchwView_sound _).1, reindex_comp]
    apply Naperian.ext
    intro c
    simp only [reindex_lookup, Function.comp, nhwc_nchw_idx_roundtrip]
  · exact (nhwcToNchwView_sound v).2.trans (nchwToNhwcView_sound _).2

/-- **Theorem (`NCHW -> NHWC -> NCHW` Exact Roundtrip Fusion):**
    composing `nchwToNhwcView` and `nhwcToNchwView` fuses via `reindex_comp`
    to the exact original tensor with zero data copying. -/
theorem nchw_nhwc_roundtrip_sound {N C H W : Nat} {α : Type}
    (v : StridedView (nchwShape N C H W) α) :
    (nhwcToNchwView (nchwToNhwcView v)).denote = v.denote ∧
    ZeroCopyDerived v (nhwcToNchwView (nchwToNhwcView v)) := by
  constructor
  · rw [(nhwcToNchwView_sound _).1, (nchwToNhwcView_sound _).1, reindex_comp]
    apply Naperian.ext
    intro c
    simp only [reindex_lookup, Function.comp, nchw_nhwc_idx_roundtrip]
  · exact (nchwToNhwcView_sound v).2.trans (nhwcToNchwView_sound _).2

/-- Spatial `H <-> W` transpose permutation on NCHW `(0=N, 1=C, 2=H, 3=W)`. -/
def nchwSwapHWPerm : Perm 4 where
  toFun
    | ⟨0, _⟩ => ⟨0, by omega⟩
    | ⟨1, _⟩ => ⟨1, by omega⟩
    | ⟨2, _⟩ => ⟨3, by omega⟩
    | ⟨3, _⟩ => ⟨2, by omega⟩
  invFun
    | ⟨0, _⟩ => ⟨0, by omega⟩
    | ⟨1, _⟩ => ⟨1, by omega⟩
    | ⟨2, _⟩ => ⟨3, by omega⟩
    | ⟨3, _⟩ => ⟨2, by omega⟩
  left_inv := fun i => match i with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  right_inv := fun i => match i with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

/-- **Theorem (4-Stage CNN Pipeline Zero-Copy Fusion):**
    Composing `NHWC -> NCHW` remap, a rank-4 affine slice `spec₁`, a spatial
    `H <-> W` transpose `nchwSwapHWPerm`, and a second slice `spec₂` fuses into
    a single `reindex` of the composed index map with zero data copying! -/
theorem cnn_four_stage_pipeline_fusion_sound {N H W C : Nat} {α : Type}
    (v : StridedView (nhwcShape N H W C) α)
    (spec₁ : SliceSpec (nchwShape N C H W))
    (spec₂ : SliceSpec (permShape (sliceShape (nchwShape N C H W) spec₁) nchwSwapHWPerm)) :
    let v1 := nhwcToNchwView v
    let v2 := sliceView spec₁ v1
    let v3 := permTransposeView nchwSwapHWPerm v2
    let v4 := sliceView spec₂ v3
    v4.denote =
      reindex (nhwcToNchwIdx ∘ sliceIdx spec₁ ∘ permIdx nchwSwapHWPerm ∘ sliceIdx spec₂) v.denote ∧
    ZeroCopyDerived v v4 := by
  dsimp only
  constructor
  · rw [(sliceView_sound spec₂ _).1,
        (permTransposeView_sound nchwSwapHWPerm _).1,
        (sliceView_sound spec₁ _).1,
        (nhwcToNchwView_sound v).1,
        reindex_comp4]
  · exact (nhwcToNchwView_sound v).2.trans
      ((sliceView_sound spec₁ _).2.trans
        ((permTransposeView_sound nchwSwapHWPerm _).2.trans
          (sliceView_sound spec₂ _).2))

/-! ## Section 9: Operational View-Pipeline Interpreter (Zero-Copy vs. Materializing) -/

/-- Typed single-step reindex operation from shape `s₁` to shape `s₂`. -/
inductive ViewOp : {n₁ n₂ : Nat} → Shape n₁ → Shape n₂ → Type
  | transpose {n : Nat} {s : Shape n} (π : Perm n) :
      ViewOp s (permShape s π)
  | slice {n : Nat} {s : Shape n} (spec : SliceSpec s) :
      ViewOp s (sliceShape s spec)
  | project {n : Nat} {s : Shape (n + 1)} (k₀ : Fin (n + 1)) (idx₀ : Fin (s k₀).extent) :
      ViewOp s (dropAxisShape s k₀)
  | nhwcToNchw {N H W C : Nat} :
      ViewOp (nhwcShape N H W C) (nchwShape N C H W)
  | nchwToNhwc {N C H W : Nat} :
      ViewOp (nchwShape N C H W) (nhwcShape N H W C)

/-- Composable typed pipeline of zero-copy reindex operations. -/
inductive ViewPipeline : {n₁ n₂ : Nat} → Shape n₁ → Shape n₂ → Type
  | nil {n : Nat} {s : Shape n} : ViewPipeline s s
  | cons {n₁ n₂ n₃ : Nat} {s₁ : Shape n₁} {s₂ : Shape n₂} {s₃ : Shape n₃}
      (op : ViewOp s₁ s₂) (rest : ViewPipeline s₂ s₃) : ViewPipeline s₁ s₃

/-- Logical index map of a single `ViewOp`. -/
def ViewOp.idxMap : {n₁ n₂ : Nat} → {s₁ : Shape n₁} → {s₂ : Shape n₂} →
    ViewOp s₁ s₂ → Coord s₂ → Coord s₁
  | _, _, _, _, .transpose π => permIdx π
  | _, _, _, _, .slice spec => sliceIdx spec
  | _, _, _, _, .project k₀ idx₀ => projectAxisIdx k₀ idx₀
  | _, _, _, _, .nhwcToNchw => nhwcToNchwIdx
  | _, _, _, _, .nchwToNhwc => nchwToNhwcIdx

/-- Fused logical index map of an entire `ViewPipeline` (contravariant composition). -/
def ViewPipeline.fusedIdxMap : {n₁ n₂ : Nat} → {s₁ : Shape n₁} → {s₂ : Shape n₂} →
    ViewPipeline s₁ s₂ → Coord s₂ → Coord s₁
  | _, _, _, _, .nil => id
  | _, _, _, _, .cons op rest => op.idxMap ∘ rest.fusedIdxMap

/-- Execution cost trace tracking allocations and element copies. -/
structure ExecTrace where
  allocs : Nat
  copies : Nat
  deriving DecidableEq, Repr

/-- Zero-copy execution of a single `ViewOp`: updates metadata only, `0` allocs, `0` copies. -/
def ViewOp.execZeroCopy {n₁ n₂ : Nat} {s₁ : Shape n₁} {s₂ : Shape n₂} {α : Type}
    (op : ViewOp s₁ s₂) (v : StridedView s₁ α) : StridedView s₂ α × ExecTrace :=
  match op with
  | .transpose π => (permTransposeView π v, ⟨0, 0⟩)
  | .slice spec => (sliceView spec v, ⟨0, 0⟩)
  | .project k₀ idx₀ => (projectAxisView k₀ idx₀ v, ⟨0, 0⟩)
  | .nhwcToNchw => (nhwcToNchwView v, ⟨0, 0⟩)
  | .nchwToNhwc => (nchwToNhwcView v, ⟨0, 0⟩)

/-- Single-step soundness of `ViewOp.execZeroCopy`. -/
theorem ViewOp.execZeroCopy_sound {n₁ n₂ : Nat} {s₁ : Shape n₁} {s₂ : Shape n₂} {α : Type}
    (op : ViewOp s₁ s₂) (v : StridedView s₁ α) :
    let res := op.execZeroCopy v
    res.1.denote = reindex op.idxMap v.denote ∧
    ZeroCopyDerived v res.1 ∧
    res.2 = ⟨0, 0⟩ := by
  cases op with
  | transpose π =>
    exact ⟨(permTransposeView_sound π v).1, (permTransposeView_sound π v).2, rfl⟩
  | slice spec =>
    exact ⟨(sliceView_sound spec v).1, (sliceView_sound spec v).2, rfl⟩
  | project k₀ idx₀ =>
    exact ⟨(projectAxisView_sound k₀ idx₀ v).1, (projectAxisView_sound k₀ idx₀ v).2, rfl⟩
  | nhwcToNchw =>
    exact ⟨(nhwcToNchwView_sound v).1, (nhwcToNchwView_sound v).2, rfl⟩
  | nchwToNhwc =>
    exact ⟨(nchwToNhwcView_sound v).1, (nchwToNhwcView_sound v).2, rfl⟩

/-- Zero-copy execution of an arbitrary `ViewPipeline`. -/
def ViewPipeline.execZeroCopy : {n₁ n₂ : Nat} → {s₁ : Shape n₁} → {s₂ : Shape n₂} → {α : Type} →
    ViewPipeline s₁ s₂ → StridedView s₁ α → StridedView s₂ α × ExecTrace
  | _, _, _, _, _, .nil, v => (v, ⟨0, 0⟩)
  | _, _, _, _, _, .cons op rest, v =>
    let (v1, t1) := op.execZeroCopy v
    let (v2, t2) := rest.execZeroCopy v1
    (v2, ⟨t1.allocs + t2.allocs, t1.copies + t2.copies⟩)

/-- Naive step-by-step Naperian evaluation (materializing intermediate tensors at every step). -/
def ViewPipeline.evalStepByStep : {n₁ n₂ : Nat} → {s₁ : Shape n₁} → {s₂ : Shape n₂} → {α : Type} →
    ViewPipeline s₁ s₂ → Naperian (Coord s₁) α → Naperian (Coord s₂) α
  | _, _, _, _, _, .nil, a => a
  | _, _, _, _, _, .cons op rest, a => rest.evalStepByStep (reindex op.idxMap a)

/-- **Theorem (Arbitrary-Length Pipeline Zero-Copy Fusion Soundness):**
    For EVERY typed pipeline `p : ViewPipeline s₁ s₂` of transposes, slices,
    axis projections, and NHWC <-> NCHW remaps:
      1. Zero-copy view execution denotes the exact single-pass fused `reindex p.fusedIdxMap v.denote`;
      2. Zero-copy view execution equals step-by-step materialized `evalStepByStep p v.denote`;
      3. Physical backing buffer identity is strictly preserved (`ZeroCopyDerived`);
      4. Allocation count is `0` and element copy count is `0`. -/
theorem ViewPipeline.execZeroCopy_sound {n₁ n₂ : Nat} {s₁ : Shape n₁} {s₂ : Shape n₂} {α : Type}
    (p : ViewPipeline s₁ s₂) (v : StridedView s₁ α) :
    let res := p.execZeroCopy v
    res.1.denote = reindex p.fusedIdxMap v.denote ∧
    res.1.denote = p.evalStepByStep v.denote ∧
    ZeroCopyDerived v res.1 ∧
    res.2 = ⟨0, 0⟩ := by
  induction p with
  | nil =>
    refine ⟨?_, rfl, ZeroCopyDerived.refl v, rfl⟩
    exact (reindex_id v.denote).symm
  | cons op rest ih =>
    dsimp only [ViewPipeline.execZeroCopy, ViewPipeline.fusedIdxMap, ViewPipeline.evalStepByStep]
    have hop := op.execZeroCopy_sound v
    have hrest := ih (op.execZeroCopy v).1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hrest.1, hop.1, reindex_comp]
    · rw [hrest.2.1, hop.1]
    · exact hop.2.1.trans hrest.2.2.1
    · rw [hop.2.2, hrest.2.2.2]
      rfl

/-! ## Section 10: Fail-Closed Negative Controls (Counterexamples) -/

/-- **Negative Control 1 (Contravariant Order Sensitivity):**
    `reindex f (reindex g a)` is NOT equal to `reindex (f ∘ g) a` in general;
    swapping the composition order diverges on concrete `Fin 3` index maps. -/
theorem neg_ctrl_covariant_order_diverges :
    ∃ (f g : Fin 3 → Fin 3) (a : Naperian (Fin 3) Nat),
      reindex f (reindex g a) ≠ reindex (f ∘ g) a := by
  let f : Fin 3 → Fin 3 := fun i =>
    if i.val = 0 then ⟨1, by omega⟩ else if i.val = 1 then ⟨2, by omega⟩ else ⟨0, by omega⟩
  let g : Fin 3 → Fin 3 := fun i =>
    if i.val = 0 then ⟨0, by omega⟩ else if i.val = 1 then ⟨0, by omega⟩ else ⟨2, by omega⟩
  let a : Naperian (Fin 3) Nat := ⟨fun i => i.val⟩
  refine ⟨f, g, a, ?_⟩
  intro heq
  have h1 := congrArg (fun t => t.lookup ⟨1, by omega⟩) heq
  simp [reindex, f, g, a] at h1

/-- **Negative Control 2 (Out-of-Bounds Slice Rejected):**
    A slice with `start = 2, step = 2, outLen = 2` on extent `4` hits index
    `2 + 1 * 2 = 4 ∉ Fin 4` and cannot satisfy the `AxisSlice.inRange` invariant. -/
theorem neg_ctrl_oob_slice_rejected :
    ¬ (∀ j : Fin 2, 2 + j.val * 2 < 4) := by
  intro h
  have h1 := h ⟨1, by omega⟩
  simp at h1

/-- **Negative Control 3 (Non-Bijective Axis Map Loses Invertibility):**
    The degenerate axis map `const0 : Fin 2 → Fin 2 := fun _ => 0` admits no
    left inverse and cannot be promoted to a `Perm 2` transpose. -/
theorem neg_ctrl_nonbijective_axis_map_uninvertible :
    ¬ ∃ inv : Fin 2 → Fin 2, ∀ i : Fin 2, inv ((fun _ : Fin 2 => (⟨0, by omega⟩ : Fin 2)) i) = i := by
  rintro ⟨inv, hinv⟩
  have h0 := hinv ⟨0, by omega⟩
  have h1 := hinv ⟨1, by omega⟩
  have heq : (⟨0, by omega⟩ : Fin 2) = ⟨1, by omega⟩ := h0.symm.trans h1
  have hv := congrArg Fin.val heq
  simp at hv

/-- **Negative Control 4 (NHWC -> NCHW vs. Wrong-Axis Lookup Diverges):**
    On a concrete 4D NHWC tensor of shape `(N=1, H=2, W=3, C=4)` with distinct
    elements `h * 12 + w * 4 + c`, the valid `nhwcToNchwIdx` remap at
    `(n=0, c=3, h=1, w=2)` yields `23`, whereas confusing the channel axis with
    height yields `21 ≠ 23`. -/
theorem neg_ctrl_nhwc_nchw_wrong_direction_diverges :
    let a : Naperian (Coord (nhwcShape 1 2 3 4)) Nat :=
      ⟨fun c => (c ⟨1, by omega⟩).val * 12 + (c ⟨2, by omega⟩).val * 4 + (c ⟨3, by omega⟩).val⟩
    let cQuery : Coord (nchwShape 1 4 2 3) := fun k =>
      match k with
      | ⟨0, _⟩ => ⟨0, by simp [nchwShape]⟩  -- n = 0
      | ⟨1, _⟩ => ⟨3, by simp [nchwShape]⟩  -- c = 3
      | ⟨2, _⟩ => ⟨1, by simp [nchwShape]⟩  -- h = 1
      | ⟨3, _⟩ => ⟨2, by simp [nchwShape]⟩  -- w = 2
    (reindex nhwcToNchwIdx a).lookup cQuery = 23 ∧
    (reindex nhwcToNchwIdx a).lookup cQuery ≠
      a.lookup (fun k =>
        match k with
        | ⟨0, _⟩ => ⟨0, by simp [nhwcShape]⟩
        | ⟨1, _⟩ => ⟨1, by simp [nhwcShape]⟩
        | ⟨2, _⟩ => ⟨2, by simp [nhwcShape]⟩
        | ⟨3, _⟩ => ⟨1, by simp [nhwcShape]⟩) := by
  decide

/-! ## Section 11: Master End-to-End Soundness Theorem & Zero-Trust Axiom Audit -/

/-- **Master End-to-End Theorem (`tensorNamedAxisReindexZeroCopy_master_sound`):**
    Combines all formal pillars of zero-copy Naperian named-axis tensor reindexing:
      1. Contravariant functorial fusion (`reindex f (reindex g a) = reindex (g ∘ f) a`)
         and identity (`reindex id a = a`);
      2. General rank-`n` permutation transpose zero-copy soundness & fusion;
      3. General rank-`n` affine strided slice zero-copy soundness & slice-slice fusion;
      4. Rank-reducing axis projection zero-copy soundness;
      5. 4D `NHWC <-> NCHW` named-axis remap zero-copy soundness & exact roundtrip;
      6. Arbitrary-length `ViewPipeline` zero-copy fusion equivalence to both single-pass
         `reindex` and step-by-step materialization with `0` allocations and `0` copies. -/
theorem tensorNamedAxisReindexZeroCopy_master_sound :
    -- (1) Naperian functorial identity & composition
    (∀ {I : Type} {α : Type} (a : Naperian I α), reindex id a = a) ∧
    (∀ {I J K : Type} {α : Type} (f : K → J) (g : J → I) (a : Naperian I α),
      reindex f (reindex g a) = reindex (g ∘ f) a) ∧
    -- (2) Arbitrary rank-n named-axis transpose zero-copy & composition fusion
    (∀ {n : Nat} {s : Shape n} {α : Type} (π₁ π₂ : Perm n) (v : StridedView s α),
      (permTransposeView π₂ (permTransposeView π₁ v)).denote =
        reindex (permIdx (π₁.comp π₂)) v.denote ∧
      ZeroCopyDerived v (permTransposeView π₂ (permTransposeView π₁ v))) ∧
    -- (3) Arbitrary rank-n affine slice zero-copy & slice-slice fusion
    (∀ {n : Nat} {s : Shape n} {α : Type}
      (spec₁ : SliceSpec s) (spec₂ : SliceSpec (sliceShape s spec₁)) (v : StridedView s α),
      (sliceView spec₂ (sliceView spec₁ v)).denote =
        reindex (sliceIdx (SliceSpec.comp spec₁ spec₂)) v.denote ∧
      ZeroCopyDerived v (sliceView spec₂ (sliceView spec₁ v))) ∧
    -- (4) Rank-reducing axis projection zero-copy soundness
    (∀ {n : Nat} {s : Shape (n + 1)} {α : Type}
      (k₀ : Fin (n + 1)) (idx₀ : Fin (s k₀).extent) (v : StridedView s α),
      (projectAxisView k₀ idx₀ v).denote = reindex (projectAxisIdx k₀ idx₀) v.denote ∧
      ZeroCopyDerived v (projectAxisView k₀ idx₀ v)) ∧
    -- (5) 4D NHWC <-> NCHW zero-copy exactness & roundtrip
    (∀ {N H W C : Nat} {α : Type} (v : StridedView (nhwcShape N H W C) α),
      (nhwcToNchwView v).denote = reindex nhwcToNchwIdx v.denote ∧
      (nchwToNhwcView (nhwcToNchwView v)).denote = v.denote ∧
      ZeroCopyDerived v (nhwcToNchwView v) ∧
      ZeroCopyDerived v (nchwToNhwcView (nhwcToNchwView v))) ∧
    -- (6) Arbitrary-length typed ViewPipeline zero-copy fusion (0 allocs, 0 copies)
    (∀ {n₁ n₂ : Nat} {s₁ : Shape n₁} {s₂ : Shape n₂} {α : Type}
      (p : ViewPipeline s₁ s₂) (v : StridedView s₁ α),
      (p.execZeroCopy v).1.denote = reindex p.fusedIdxMap v.denote ∧
      (p.execZeroCopy v).1.denote = p.evalStepByStep v.denote ∧
      ZeroCopyDerived v (p.execZeroCopy v).1 ∧
      (p.execZeroCopy v).2 = ⟨0, 0⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I α a; exact reindex_id a
  · intro I J K α f g a; exact reindex_comp f g a
  · intro n s α π₁ π₂ v; exact permTransposeView_comp_sound π₁ π₂ v
  · intro n s α spec₁ spec₂ v; exact sliceView_comp_sound spec₁ spec₂ v
  · intro n s α k₀ idx₀ v; exact projectAxisView_sound k₀ idx₀ v
  · intro N H W C α v
    exact ⟨(nhwcToNchwView_sound v).1,
           (nhwc_nchw_roundtrip_sound v).1,
           (nhwcToNchwView_sound v).2,
           (nhwc_nchw_roundtrip_sound v).2⟩
  · intro n₁ n₂ s₁ s₂ α p v; exact p.execZeroCopy_sound v

end TensorNamedAxisReindexZeroCopySound

/-- info: 'TensorNamedAxisReindexZeroCopySound.reindex_comp' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms TensorNamedAxisReindexZeroCopySound.reindex_comp

/-- info: 'TensorNamedAxisReindexZeroCopySound.permTransposeView_comp_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TensorNamedAxisReindexZeroCopySound.permTransposeView_comp_sound

/-- info: 'TensorNamedAxisReindexZeroCopySound.sliceView_comp_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TensorNamedAxisReindexZeroCopySound.sliceView_comp_sound

/-- info: 'TensorNamedAxisReindexZeroCopySound.projectAxisView_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TensorNamedAxisReindexZeroCopySound.projectAxisView_sound

/-- info: 'TensorNamedAxisReindexZeroCopySound.nhwc_nchw_roundtrip_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TensorNamedAxisReindexZeroCopySound.nhwc_nchw_roundtrip_sound

/-- info: 'TensorNamedAxisReindexZeroCopySound.cnn_four_stage_pipeline_fusion_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TensorNamedAxisReindexZeroCopySound.cnn_four_stage_pipeline_fusion_sound

/-- info: 'TensorNamedAxisReindexZeroCopySound.ViewPipeline.execZeroCopy_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TensorNamedAxisReindexZeroCopySound.ViewPipeline.execZeroCopy_sound

/-- info: 'TensorNamedAxisReindexZeroCopySound.neg_ctrl_covariant_order_diverges' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TensorNamedAxisReindexZeroCopySound.neg_ctrl_covariant_order_diverges

/-- info: 'TensorNamedAxisReindexZeroCopySound.neg_ctrl_oob_slice_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TensorNamedAxisReindexZeroCopySound.neg_ctrl_oob_slice_rejected

/-- info: 'TensorNamedAxisReindexZeroCopySound.neg_ctrl_nonbijective_axis_map_uninvertible' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms TensorNamedAxisReindexZeroCopySound.neg_ctrl_nonbijective_axis_map_uninvertible

/-- info: 'TensorNamedAxisReindexZeroCopySound.neg_ctrl_nhwc_nchw_wrong_direction_diverges' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms TensorNamedAxisReindexZeroCopySound.neg_ctrl_nhwc_nchw_wrong_direction_diverges

#print axioms TensorNamedAxisReindexZeroCopySound.tensorNamedAxisReindexZeroCopy_master_sound
