/-!
# Stage1 Dependent Tensor Dimension & Contraction Unit Static Safety Soundness

Formalizes Stage 1 static type checking and runtime memory safety for k-dimensional
tensors with per-axis physical units and generalized `matmul` tensor contraction
(contracting the last axis of the left tensor against the first axis of the right tensor).

Proves:
1. Free Abelian group laws on SI physical-unit exponent vectors (`PhysUnit`).
2. k-dimensional tensor shapes `(d_1, ..., d_k)` with per-axis units (`AxisSpec`,
   `TensorShape`), element count factorization, and total unit multiplicativity.
3. Row-major multi-indexing (`ValidIdx`, `flatIndex`): strict in-bounds guarantee
   (`flatIndex s idx < s.numElems`), append decomposition, and injectivity (zero aliasing).
4. Static `matmul` type checker (`checkMatmul`) enforcing inner-dimension equality and
   dual inner-unit contraction (`u_innerA * u_innerB = 1`), preserving outer dimensions
   and outer per-axis units, and producing exact product element and total units.
5. End-to-end runtime `matmul` execution (`matmulDot`, `matmulExec`) over dense flat
   row-major buffers: well-typed `matmul` never reads out of bounds and always yields a
   well-formed output tensor of the predicted shape and product units.
6. Contraction associativity across 3-tensor chains, 2D matrix / 1D dot specializations,
   fail-closed rejection of dimension, unit, and rank violations, and constructive examples.

Pure Lean 4 core + `Init` only; standalone zero-trust kernel proof.
-/

namespace ZedVerify.Stage1TensorDimMatmulUnitCheckSound

-- ============================================================================
-- Section 1: Physical Units as a Free Abelian Group
-- ============================================================================

/-- SI base physical-unit exponent vector (free Abelian group `ℤ⁷`). -/
structure PhysUnit where
  m   : Int
  s   : Int
  kg  : Int
  a   : Int
  k   : Int
  mol : Int
  cd  : Int
  deriving Repr, DecidableEq

/-- Dimensionless identity unit (`1`). -/
def PhysUnit.one : PhysUnit :=
  { m := 0, s := 0, kg := 0, a := 0, k := 0, mol := 0, cd := 0 }

/-- Product of two physical units (componentwise exponent addition). -/
def PhysUnit.mul (u v : PhysUnit) : PhysUnit :=
  { m := u.m + v.m, s := u.s + v.s, kg := u.kg + v.kg,
    a := u.a + v.a, k := u.k + v.k, mol := u.mol + v.mol, cd := u.cd + v.cd }

/-- Multiplicative inverse of a physical unit (componentwise exponent negation). -/
def PhysUnit.inv (u : PhysUnit) : PhysUnit :=
  { m := -u.m, s := -u.s, kg := -u.kg, a := -u.a, k := -u.k, mol := -u.mol, cd := -u.cd }

/-- Quotient of two physical units (`u * v⁻¹`). -/
def PhysUnit.div (u v : PhysUnit) : PhysUnit :=
  PhysUnit.mul u (PhysUnit.inv v)

/-- Integer power of a physical unit (`u^n`). -/
def PhysUnit.pow (u : PhysUnit) (n : Int) : PhysUnit :=
  { m := u.m * n, s := u.s * n, kg := u.kg * n,
    a := u.a * n, k := u.k * n, mol := u.mol * n, cd := u.cd * n }

/-- Theorem 1: Physical unit multiplication is associative. -/
theorem PhysUnit.mul_assoc (u v w : PhysUnit) :
    PhysUnit.mul (PhysUnit.mul u v) w = PhysUnit.mul u (PhysUnit.mul v w) := by
  cases u; cases v; cases w
  simp [PhysUnit.mul, Int.add_assoc]

/-- Theorem 2: Physical unit multiplication is commutative. -/
theorem PhysUnit.mul_comm (u v : PhysUnit) :
    PhysUnit.mul u v = PhysUnit.mul v u := by
  cases u; cases v
  simp [PhysUnit.mul, Int.add_comm]

/-- Theorem 3: Dimensionless `PhysUnit.one` is a left identity. -/
theorem PhysUnit.one_mul (u : PhysUnit) :
    PhysUnit.mul PhysUnit.one u = u := by
  cases u; simp [PhysUnit.mul, PhysUnit.one]

/-- Theorem 4: Dimensionless `PhysUnit.one` is a right identity. -/
theorem PhysUnit.mul_one (u : PhysUnit) :
    PhysUnit.mul u PhysUnit.one = u := by
  cases u; simp [PhysUnit.mul, PhysUnit.one]

/-- Theorem 5: Multiplying a unit by its inverse cancels to dimensionless `one`. -/
theorem PhysUnit.mul_inv_cancel (u : PhysUnit) :
    PhysUnit.mul u (PhysUnit.inv u) = PhysUnit.one := by
  cases u
  simp [PhysUnit.mul, PhysUnit.inv, PhysUnit.one]
  omega

/-- Theorem 6: Double inversion is the identity. -/
theorem PhysUnit.inv_inv (u : PhysUnit) :
    PhysUnit.inv (PhysUnit.inv u) = u := by
  cases u; simp [PhysUnit.inv]

/-- Theorem 7: Left cancellation in the physical-unit group. -/
theorem PhysUnit.mul_left_cancel {u v w : PhysUnit}
    (h : PhysUnit.mul u v = PhysUnit.mul u w) : v = w := by
  cases u; cases v; cases w
  simp [PhysUnit.mul] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

/-- Theorem 8: Dual contraction compatibility uniquely characterizes the inverse unit. -/
theorem PhysUnit.mul_eq_one_iff_eq_inv (u v : PhysUnit) :
    PhysUnit.mul u v = PhysUnit.one ↔ v = PhysUnit.inv u := by
  constructor
  · intro h
    apply PhysUnit.mul_left_cancel (u := u)
    rw [h, PhysUnit.mul_inv_cancel]
  · intro h
    rw [h, PhysUnit.mul_inv_cancel]

/-- Theorem 9: Integer powers distribute over exponent addition. -/
theorem PhysUnit.pow_add (u : PhysUnit) (a b : Int) :
    PhysUnit.pow u (a + b) = PhysUnit.mul (PhysUnit.pow u a) (PhysUnit.pow u b) := by
  cases u; simp [PhysUnit.pow, PhysUnit.mul, Int.mul_add]

-- ============================================================================
-- Section 2: k-Dimensional Tensor Shapes with Per-Axis Physical Units
-- ============================================================================

/-- Specification of a single tensor axis: its extent `dim` and physical `unit`. -/
structure AxisSpec where
  dim  : Nat
  unit : PhysUnit
  deriving Repr, DecidableEq

/-- A k-dimensional tensor shape `(d_1, ..., d_k)` with per-axis physical units. -/
abbrev TensorShape := List AxisSpec

/-- Rank (number of axes `k`) of a tensor shape. -/
def TensorShape.rank (s : TensorShape) : Nat := s.length

/-- Extract the pure integer dimension tuple `(d_1, ..., d_k)`. -/
def TensorShape.dims (s : TensorShape) : List Nat := s.map (·.dim)

/-- Extract the per-axis physical-unit tuple `(u_1, ..., u_k)`. -/
def TensorShape.units (s : TensorShape) : List PhysUnit := s.map (·.unit)

/-- Total number of scalar elements in a k-dimensional tensor (`∏ d_i`). -/
def TensorShape.numElems : TensorShape → Nat
  | [] => 1
  | a :: rest => a.dim * TensorShape.numElems rest

/-- Product of all per-axis physical units across the shape (`∏ u_i`). -/
def TensorShape.totalUnit : TensorShape → PhysUnit
  | [] => PhysUnit.one
  | a :: rest => PhysUnit.mul a.unit (TensorShape.totalUnit rest)

/-- Every axis in the shape has strictly positive extent. -/
def TensorShape.nonEmpty (s : TensorShape) : Prop :=
  ∀ a ∈ s, 0 < a.dim

/-- Theorem 10: Element count factors multiplicatively across shape concatenation. -/
theorem TensorShape.numElems_append (s₁ s₂ : TensorShape) :
    TensorShape.numElems (s₁ ++ s₂) =
      TensorShape.numElems s₁ * TensorShape.numElems s₂ := by
  induction s₁ with
  | nil => simp [TensorShape.numElems]
  | cons a rest ih => simp [TensorShape.numElems, ih, Nat.mul_assoc]

/-- Theorem 11: Total axis unit factors multiplicatively across shape concatenation. -/
theorem TensorShape.totalUnit_append (s₁ s₂ : TensorShape) :
    TensorShape.totalUnit (s₁ ++ s₂) =
      PhysUnit.mul (TensorShape.totalUnit s₁) (TensorShape.totalUnit s₂) := by
  induction s₁ with
  | nil => simp [TensorShape.totalUnit, PhysUnit.one_mul]
  | cons a rest ih => simp [TensorShape.totalUnit, ih, PhysUnit.mul_assoc]

/-- Theorem 12: Non-empty k-dimensional shapes have strictly positive element count. -/
theorem TensorShape.numElems_pos_of_nonEmpty {s : TensorShape} (h : TensorShape.nonEmpty s) :
    0 < TensorShape.numElems s := by
  induction s with
  | nil => simp [TensorShape.numElems]
  | cons a rest ih =>
    have ha : 0 < a.dim := h a List.mem_cons_self
    have hrest : TensorShape.nonEmpty rest := fun b hb => h b (List.mem_cons_of_mem a hb)
    exact Nat.mul_pos ha (ih hrest)

/-- Theorem 13: Shape concatenation distributes over `dims` and `units`. -/
theorem TensorShape.dims_units_append (s₁ s₂ : TensorShape) :
    (s₁ ++ s₂).dims = s₁.dims ++ s₂.dims ∧
      (s₁ ++ s₂).units = s₁.units ++ s₂.units := by
  simp [TensorShape.dims, TensorShape.units, List.map_append]

-- ============================================================================
-- Section 3: k-Dimensional Multi-Indexing, Row-Major Linearization & Safety
-- ============================================================================

/-- Dependent validity predicate for a k-dimensional coordinate tuple `idx` against `s`. -/
inductive ValidIdx : TensorShape → List Nat → Prop where
  | nil : ValidIdx [] []
  | cons {a : AxisSpec} {rest : TensorShape} {i : Nat} {is : List Nat}
      (hi : i < a.dim) (hrest : ValidIdx rest is) :
      ValidIdx (a :: rest) (i :: is)

/-- Row-major linearization of a k-dimensional coordinate into a flat offset. -/
def flatIndex : TensorShape → List Nat → Nat
  | [], _ => 0
  | _ :: rest, i :: is => i * TensorShape.numElems rest + flatIndex rest is
  | _ :: _, [] => 0

/-- Theorem 14: Valid multi-indices have the exact rank of their tensor shape. -/
theorem ValidIdx.length_eq {s : TensorShape} {idx : List Nat} (h : ValidIdx s idx) :
    idx.length = s.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Theorem 15: Concatenating valid multi-indices yields a valid multi-index for `s₁ ++ s₂`. -/
theorem ValidIdx.append {s₁ s₂ : TensorShape} {i₁ i₂ : List Nat}
    (h₁ : ValidIdx s₁ i₁) (h₂ : ValidIdx s₂ i₂) :
    ValidIdx (s₁ ++ s₂) (i₁ ++ i₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hi _ ih => exact ValidIdx.cons hi ih

/-- Theorem 16: Any valid multi-index for `s₁ ++ s₂` splits cleanly into valid prefix/suffix parts. -/
theorem ValidIdx.split_append {s₁ s₂ : TensorShape} {idx : List Nat}
    (h : ValidIdx (s₁ ++ s₂) idx) :
    ∃ i₁ i₂, idx = i₁ ++ i₂ ∧ ValidIdx s₁ i₁ ∧ ValidIdx s₂ i₂ := by
  induction s₁ generalizing idx with
  | nil => exact ⟨[], idx, rfl, ValidIdx.nil, h⟩
  | cons a rest ih =>
    cases h with
    | cons hi hrest =>
      rcases ih hrest with ⟨i₁, i₂, heq, h₁, h₂⟩
      exact ⟨_ :: i₁, i₂, by simp [heq], ValidIdx.cons hi h₁, h₂⟩

/-- Theorem 17: Every valid k-dimensional multi-index linearizes strictly within `numElems`. -/
theorem flatIndex_lt_numElems {s : TensorShape} {idx : List Nat} (h : ValidIdx s idx) :
    flatIndex s idx < TensorShape.numElems s := by
  induction h with
  | nil => simp [flatIndex, TensorShape.numElems]
  | @cons a rest i is hi hrest ih =>
    simp only [flatIndex, TensorShape.numElems]
    have hstep : i * TensorShape.numElems rest + flatIndex rest is <
        i * TensorShape.numElems rest + TensorShape.numElems rest :=
      Nat.add_lt_add_left ih _
    have hmul : (i + 1) * TensorShape.numElems rest ≤ a.dim * TensorShape.numElems rest :=
      Nat.mul_le_mul_right (TensorShape.numElems rest) (Nat.succ_le_of_lt hi)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    exact Nat.lt_of_lt_of_le hstep hmul

/-- Theorem 18: Row-major flat indexing decomposes cleanly over concatenated shapes. -/
theorem flatIndex_append {s₁ s₂ : TensorShape} {i₁ i₂ : List Nat}
    (h₁ : ValidIdx s₁ i₁) (_h₂ : ValidIdx s₂ i₂) :
    flatIndex (s₁ ++ s₂) (i₁ ++ i₂) =
      flatIndex s₁ i₁ * TensorShape.numElems s₂ + flatIndex s₂ i₂ := by
  induction h₁ with
  | nil => simp [flatIndex]
  | @cons a rest i is hi hrest ih =>
    simp only [List.cons_append, flatIndex, ih, TensorShape.numElems_append]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

/-- Theorem 19: Row-major flat indexing is injective on valid k-D coordinates (zero aliasing). -/
theorem flatIndex_injective {s : TensorShape} {i₁ i₂ : List Nat}
    (h₁ : ValidIdx s i₁) (h₂ : ValidIdx s i₂)
    (heq : flatIndex s i₁ = flatIndex s i₂) : i₁ = i₂ := by
  induction h₁ generalizing i₂ with
  | nil => cases h₂; rfl
  | @cons a rest x xs hx hxs ih =>
    cases h₂ with
    | @cons _ _ y ys hy hys =>
      simp only [flatIndex] at heq
      have hrem1 : flatIndex rest xs < TensorShape.numElems rest := flatIndex_lt_numElems hxs
      have hrem2 : flatIndex rest ys < TensorShape.numElems rest := flatIndex_lt_numElems hys
      have hxy : x = y := by
        by_cases hlt : x < y
        · have hle : (x + 1) * TensorShape.numElems rest ≤ y * TensorShape.numElems rest :=
            Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)
          rw [Nat.add_mul, Nat.one_mul] at hle; omega
        · by_cases hgt : y < x
          · have hle : (y + 1) * TensorShape.numElems rest ≤ x * TensorShape.numElems rest :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hgt)
            rw [Nat.add_mul, Nat.one_mul] at hle; omega
          · omega
      subst hxy
      rw [ih hys (Nat.add_left_cancel heq)]

-- ============================================================================
-- Section 4: Typed Dense Tensors & Bounds-Checked Memory Access
-- ============================================================================

/-- Complete static type of a k-dimensional tensor: per-axis shape + element unit. -/
structure TensorType where
  shape    : TensorShape
  elemUnit : PhysUnit
  deriving Repr, DecidableEq

/-- Combined total physical unit of a tensor (`elemUnit * ∏ axis_units`). -/
def TensorType.totalUnit (ty : TensorType) : PhysUnit :=
  PhysUnit.mul ty.elemUnit (TensorShape.totalUnit ty.shape)

/-- Runtime dense row-major tensor with its static type and flat integer buffer. -/
structure DenseTensor where
  ty   : TensorType
  data : List Int
  deriving Repr, DecidableEq

/-- Buffer well-formedness invariant: flat storage length matches `numElems`. -/
def DenseTensor.wf (t : DenseTensor) : Prop :=
  t.data.length = TensorShape.numElems t.ty.shape

/-- Bounds-checked k-dimensional element read returning `none` on out-of-bounds. -/
def DenseTensor.readChecked (t : DenseTensor) (idx : List Nat) : Option Int :=
  t.data[flatIndex t.ty.shape idx]?

/-- Theorem 20: Well-formed dense tensors never trap on valid k-dimensional indices. -/
theorem DenseTensor.readChecked_isSome_of_validIdx {t : DenseTensor} {idx : List Nat}
    (hwf : t.wf) (hidx : ValidIdx t.ty.shape idx) :
    ∃ v, t.readChecked idx = some v := by
  have hlt : flatIndex t.ty.shape idx < t.data.length := by
    rw [hwf]; exact flatIndex_lt_numElems hidx
  refine ⟨t.data[flatIndex t.ty.shape idx]'hlt, ?_⟩
  simp [DenseTensor.readChecked, List.getElem?_eq_getElem hlt]

-- ============================================================================
-- Section 5: Static `matmul` Contraction Type Checker
-- ============================================================================

/-- Split a non-empty list into `(init, last)`. -/
def splitLast : List α → Option (List α × α)
  | [] => none
  | [x] => some ([], x)
  | x :: y :: rest =>
    match splitLast (y :: rest) with
    | none => none
    | some (init, last) => some (x :: init, last)

/-- Theorem 21: `splitLast` characterizes exact decomposition `xs = init ++ [last]`. -/
theorem splitLast_eq_some_iff {xs init : List α} {last : α} :
    splitLast xs = some (init, last) ↔ xs = init ++ [last] := by
  induction xs generalizing init with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases init <;> simp at h
  | cons x rest ih =>
    cases rest with
    | nil =>
      constructor
      · intro h; simp [splitLast] at h; rcases h with ⟨rfl, rfl⟩; rfl
      · intro h; cases init with
        | nil => simp at h; subst h; rfl
        | cons _ _ => simp at h
    | cons y ys =>
      constructor
      · intro h
        simp only [splitLast] at h
        cases hsp : splitLast (y :: ys) with
        | none => simp [hsp] at h
        | some p =>
          rcases p with ⟨init', last'⟩
          simp [hsp] at h
          rcases h with ⟨rfl, rfl⟩
          simp [ih.mp hsp]
      · intro h
        cases init with
        | nil => simp at h
        | cons z zs =>
          simp at h
          rcases h with ⟨rfl, htail⟩
          simp [splitLast, ih.mpr htail]

/-- Stage 1 static `matmul` type checker:
    contracts the last axis of `tyA` with the first axis of `tyB`, requiring:
    1. Both operands have rank ≥ 1.
    2. Inner dimensions match (`innerA.dim = innerB.dim`).
    3. Inner physical units contract to dimensionless `one` (`innerA.unit * innerB.unit = 1`).
    Produces output shape `outerA ++ outerB` and product element unit `eA * eB`. -/
def checkMatmul (tyA tyB : TensorType) : Option TensorType :=
  match splitLast tyA.shape, tyB.shape with
  | some (outerA, innerA), innerB :: outerB =>
    if innerA.dim == innerB.dim && PhysUnit.mul innerA.unit innerB.unit == PhysUnit.one then
      some { shape := outerA ++ outerB, elemUnit := PhysUnit.mul tyA.elemUnit tyB.elemUnit }
    else
      none
  | _, _ => none

/-- Theorem 22: Soundness specification of `checkMatmul`. -/
theorem checkMatmul_sound {tyA tyB tyC : TensorType}
    (h : checkMatmul tyA tyB = some tyC) :
    ∃ outerA innerA innerB outerB,
      tyA.shape = outerA ++ [innerA] ∧
      tyB.shape = innerB :: outerB ∧
      innerA.dim = innerB.dim ∧
      PhysUnit.mul innerA.unit innerB.unit = PhysUnit.one ∧
      tyC.shape = outerA ++ outerB ∧
      tyC.elemUnit = PhysUnit.mul tyA.elemUnit tyB.elemUnit := by
  unfold checkMatmul at h
  cases hsp : splitLast tyA.shape with
  | none => simp [hsp] at h
  | some p =>
    rcases p with ⟨outerA, innerA⟩
    cases hB : tyB.shape with
    | nil => simp [hsp, hB] at h
    | cons innerB outerB =>
      simp [hsp, hB] at h
      rcases h with ⟨⟨hdim, hunit⟩, hty⟩
      refine ⟨outerA, innerA, innerB, outerB,
        splitLast_eq_some_iff.mp hsp, rfl, hdim, hunit, ?_, ?_⟩
      · rw [← hty]
      · rw [← hty]

/-- Theorem 23: Completeness of `checkMatmul` for any matching contraction decomposition. -/
theorem checkMatmul_complete {tyA tyB : TensorType}
    {outerA outerB : TensorShape} {innerA innerB : AxisSpec}
    (hA : tyA.shape = outerA ++ [innerA])
    (hB : tyB.shape = innerB :: outerB)
    (hdim : innerA.dim = innerB.dim)
    (hunit : PhysUnit.mul innerA.unit innerB.unit = PhysUnit.one) :
    checkMatmul tyA tyB =
      some { shape := outerA ++ outerB, elemUnit := PhysUnit.mul tyA.elemUnit tyB.elemUnit } := by
  unfold checkMatmul
  simp [splitLast_eq_some_iff.mpr hA, hB, hdim, hunit]

/-- Theorem 24: Well-typed `matmul` preserves outer dimensions and exact output rank. -/
theorem checkMatmul_preserves_outer_dims {tyA tyB tyC : TensorType}
    {outerA outerB : TensorShape} {innerA innerB : AxisSpec}
    (hA : tyA.shape = outerA ++ [innerA])
    (hB : tyB.shape = innerB :: outerB)
    (hchk : checkMatmul tyA tyB = some tyC) :
    tyC.shape.dims = outerA.dims ++ outerB.dims ∧
    tyC.shape.rank = outerA.rank + outerB.rank := by
  rcases checkMatmul_sound hchk with
    ⟨outerA', innerA', innerB', outerB', hA', hB', _, _, hCshape, _⟩
  have hsp1 := splitLast_eq_some_iff.mpr hA
  have hsp2 := splitLast_eq_some_iff.mpr hA'
  rw [hsp1] at hsp2; injection hsp2 with hp
  have hOA : outerA = outerA' := congrArg Prod.fst hp
  rw [hB] at hB'; injection hB' with _ hOB
  subst hOA; subst hOB; rw [hCshape]
  exact ⟨(TensorShape.dims_units_append outerA outerB).1,
         by simp [TensorShape.rank, List.length_append]⟩

/-- Theorem 25: Well-typed `matmul` preserves outer per-axis physical units verbatim. -/
theorem checkMatmul_preserves_outer_units {tyA tyB tyC : TensorType}
    {outerA outerB : TensorShape} {innerA innerB : AxisSpec}
    (hA : tyA.shape = outerA ++ [innerA])
    (hB : tyB.shape = innerB :: outerB)
    (hchk : checkMatmul tyA tyB = some tyC) :
    tyC.shape.units = outerA.units ++ outerB.units := by
  rcases checkMatmul_sound hchk with
    ⟨outerA', innerA', innerB', outerB', hA', hB', _, _, hCshape, _⟩
  have hsp1 := splitLast_eq_some_iff.mpr hA
  have hsp2 := splitLast_eq_some_iff.mpr hA'
  rw [hsp1] at hsp2; injection hsp2 with hp
  have hOA : outerA = outerA' := congrArg Prod.fst hp
  rw [hB] at hB'; injection hB' with _ hOB
  subst hOA; subst hOB; rw [hCshape]
  exact (TensorShape.dims_units_append outerA outerB).2

/-- Theorem 26: Well-typed `matmul` produces the exact product element unit `eA * eB`. -/
theorem checkMatmul_exact_elemUnit {tyA tyB tyC : TensorType}
    (hchk : checkMatmul tyA tyB = some tyC) :
    tyC.elemUnit = PhysUnit.mul tyA.elemUnit tyB.elemUnit := by
  rcases checkMatmul_sound hchk with ⟨_, _, _, _, _, _, _, _, _, he⟩
  exact he

/-- Theorem 27: Conservation of total physical units under `matmul` contraction:
    `totalUnit(C) = totalUnit(A) * totalUnit(B)`. -/
theorem checkMatmul_exact_totalUnit_product {tyA tyB tyC : TensorType}
    (hchk : checkMatmul tyA tyB = some tyC) :
    tyC.totalUnit = PhysUnit.mul tyA.totalUnit tyB.totalUnit := by
  rcases checkMatmul_sound hchk with
    ⟨outerA, innerA, innerB, outerB, hA, hB, _, hunit, hCshape, hCelem⟩
  unfold TensorType.totalUnit
  rw [hCshape, hCelem, hA, hB,
      TensorShape.totalUnit_append outerA outerB,
      TensorShape.totalUnit_append outerA [innerA]]
  simp only [TensorShape.totalUnit, PhysUnit.mul_one]
  rcases tyA with ⟨_, eA⟩
  rcases tyB with ⟨_, eB⟩
  rcases innerA with ⟨_, uA⟩
  rcases innerB with ⟨_, uB⟩
  generalize TensorShape.totalUnit outerA = uOA
  generalize TensorShape.totalUnit outerB = uOB
  cases eA; cases eB; cases uOA; cases uOB; cases uA; cases uB
  simp [PhysUnit.mul, PhysUnit.one] at hunit ⊢
  omega

/-- Theorem 28: Output element count equals the product of outer element counts. -/
theorem checkMatmul_numElems_eq {tyA tyB tyC : TensorType}
    {outerA outerB : TensorShape} {innerA innerB : AxisSpec}
    (hA : tyA.shape = outerA ++ [innerA])
    (hB : tyB.shape = innerB :: outerB)
    (hchk : checkMatmul tyA tyB = some tyC) :
    TensorShape.numElems tyC.shape =
      TensorShape.numElems outerA * TensorShape.numElems outerB := by
  rcases checkMatmul_sound hchk with
    ⟨outerA', innerA', innerB', outerB', hA', hB', _, _, hCshape, _⟩
  have hsp1 := splitLast_eq_some_iff.mpr hA
  have hsp2 := splitLast_eq_some_iff.mpr hA'
  rw [hsp1] at hsp2; injection hsp2 with hp
  have hOA : outerA = outerA' := congrArg Prod.fst hp
  rw [hB] at hB'; injection hB' with _ hOB
  subst hOA; subst hOB; rw [hCshape, TensorShape.numElems_append]

-- ============================================================================
-- Section 6: Runtime k-Dimensional `matmul` Execution & Zero Out-of-Bounds
-- ============================================================================

/-- Row-major enumeration of all valid multi-indices for a k-dimensional shape. -/
def allIndices : TensorShape → List (List Nat)
  | [] => [[]]
  | a :: rest =>
    (List.range a.dim).flatMap (fun i => (allIndices rest).map (fun is => i :: is))

/-- Helper: `flatMap` length when every mapped list has constant length `m`. -/
private theorem length_flatMap_const {α β : Type} (xs : List α) (f : α → List β) (m : Nat)
    (h : ∀ x ∈ xs, (f x).length = m) :
    (xs.flatMap f).length = xs.length * m := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx : (f x).length = m := h x List.mem_cons_self
    have hrest : (rest.flatMap f).length = rest.length * m :=
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [hx, hrest, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Theorem 29: Every coordinate enumerated by `allIndices s` is a valid k-D index for `s`. -/
theorem allIndices_valid (s : TensorShape) :
    ∀ idx ∈ allIndices s, ValidIdx s idx := by
  induction s with
  | nil =>
    intro idx hidx; simp [allIndices] at hidx; subst hidx; exact ValidIdx.nil
  | cons a rest ih =>
    intro idx hidx
    simp only [allIndices, List.mem_flatMap, List.mem_map, List.mem_range] at hidx
    rcases hidx with ⟨i, hi, is, his, rfl⟩
    exact ValidIdx.cons hi (ih is his)

/-- Theorem 30: `allIndices s` enumerates exactly `s.numElems` coordinates. -/
theorem allIndices_length (s : TensorShape) :
    (allIndices s).length = TensorShape.numElems s := by
  induction s with
  | nil => simp [allIndices, TensorShape.numElems]
  | cons a rest ih =>
    simp only [allIndices, TensorShape.numElems]
    have hconst : ∀ i ∈ List.range a.dim,
        ((allIndices rest).map (fun is => i :: is)).length = TensorShape.numElems rest := by
      intro i _; simp [ih]
    rw [length_flatMap_const _ _ _ hconst, List.length_range]

/-- Checked inner-product contraction loop over `r ∈ [0, k)`:
    returns `none` immediately if any left or right tensor read is out of bounds. -/
def matmulDot (A B : DenseTensor) (iA iB : List Nat) : Nat → Option Int
  | 0 => some 0
  | k + 1 =>
    match matmulDot A B iA iB k, A.readChecked (iA ++ [k]), B.readChecked (k :: iB) with
    | some acc, some va, some vb => some (acc + va * vb)
    | _, _, _ => none

/-- Traverse a list of `Option α` values, failing closed if any element is `none`. -/
def sequenceOptions : List (Option α) → Option (List α)
  | [] => some []
  | x :: xs =>
    match x, sequenceOptions xs with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- Helper: `sequenceOptions` succeeds with preserved length when every entry is `some`. -/
private theorem sequenceOptions_isSome {α : Type} (xs : List (Option α))
    (hall : ∀ o ∈ xs, ∃ v, o = some v) :
    ∃ vs, sequenceOptions xs = some vs ∧ vs.length = xs.length := by
  induction xs with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons o rest ih =>
    rcases hall o List.mem_cons_self with ⟨v, rfl⟩
    rcases ih (fun o' ho' => hall o' (List.mem_cons_of_mem _ ho')) with ⟨vs, hseq, hlen⟩
    exact ⟨v :: vs, by simp [sequenceOptions, hseq], by simp [hlen]⟩

/-- Full checked k-dimensional `matmul` execution:
    validates static dimensions & units via `checkMatmul`, then evaluates every output
    coordinate via bounds-checked reads. -/
def matmulExec (A B : DenseTensor) : Option DenseTensor :=
  match checkMatmul A.ty B.ty, splitLast A.ty.shape with
  | some tyC, some (outerA, innerA) =>
    let coords := allIndices tyC.shape
    let elems := coords.map (fun idx =>
      let iA := idx.take outerA.length
      let iB := idx.drop outerA.length
      matmulDot A B iA iB innerA.dim)
    match sequenceOptions elems with
    | some buf => some { ty := tyC, data := buf }
    | none => none
  | _, _ => none

/-- Theorem 31: Every left-operand read during `matmul` contraction is strictly in bounds. -/
theorem matmul_reads_in_bounds_left {tyA : TensorType} {outerA : TensorShape}
    {innerA : AxisSpec} {iA : List Nat} {r : Nat}
    (hA : tyA.shape = outerA ++ [innerA])
    (hiA : ValidIdx outerA iA) (hr : r < innerA.dim) :
    ValidIdx tyA.shape (iA ++ [r]) ∧
    flatIndex tyA.shape (iA ++ [r]) < TensorShape.numElems tyA.shape := by
  rw [hA]
  have hv := ValidIdx.append hiA (ValidIdx.cons hr ValidIdx.nil)
  exact ⟨hv, flatIndex_lt_numElems hv⟩

/-- Theorem 32: Every right-operand read during `matmul` contraction is strictly in bounds. -/
theorem matmul_reads_in_bounds_right {tyB : TensorType} {outerB : TensorShape}
    {innerB : AxisSpec} {iB : List Nat} {r : Nat}
    (hB : tyB.shape = innerB :: outerB)
    (hiB : ValidIdx outerB iB) (hr : r < innerB.dim) :
    ValidIdx tyB.shape (r :: iB) ∧
    flatIndex tyB.shape (r :: iB) < TensorShape.numElems tyB.shape := by
  rw [hB]
  have hv := ValidIdx.cons hr hiB
  exact ⟨hv, flatIndex_lt_numElems hv⟩

/-- Theorem 33: For well-formed, well-typed operands, `matmulDot` never traps out of bounds. -/
theorem matmulDot_isSome_of_wellTyped {A B : DenseTensor}
    {outerA outerB : TensorShape} {innerA innerB : AxisSpec}
    {iA iB : List Nat} {k : Nat}
    (hwfA : A.wf) (hwfB : B.wf)
    (hA : A.ty.shape = outerA ++ [innerA])
    (hB : B.ty.shape = innerB :: outerB)
    (hdim : innerA.dim = innerB.dim)
    (hiA : ValidIdx outerA iA) (hiB : ValidIdx outerB iB)
    (hk : k ≤ innerA.dim) :
    ∃ v, matmulDot A B iA iB k = some v := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    have hm_ltA : m < innerA.dim := Nat.lt_of_succ_le hk
    have hm_ltB : m < innerB.dim := by omega
    rcases ih (Nat.le_of_succ_le hk) with ⟨acc, hacc⟩
    have hvA := (matmul_reads_in_bounds_left hA hiA hm_ltA).1
    have hvB := (matmul_reads_in_bounds_right hB hiB hm_ltB).1
    rcases DenseTensor.readChecked_isSome_of_validIdx hwfA hvA with ⟨va, hva⟩
    rcases DenseTensor.readChecked_isSome_of_validIdx hwfB hvB with ⟨vb, hvb⟩
    exact ⟨acc + va * vb, by simp [matmulDot, hacc, hva, hvb]⟩

/-- Theorem 34: End-to-end static safety of `matmulExec`:
    well-formed, well-typed operands ALWAYS succeed without any out-of-bounds read,
    and return a well-formed output tensor of exact static type `tyC`. -/
theorem matmulExec_sound_no_oob {A B : DenseTensor} {tyC : TensorType}
    (hwfA : A.wf) (hwfB : B.wf)
    (hchk : checkMatmul A.ty B.ty = some tyC) :
    ∃ C, matmulExec A B = some C ∧ C.ty = tyC ∧ C.wf := by
  rcases checkMatmul_sound hchk with
    ⟨outerA, innerA, innerB, outerB, hA, hB, hdim, _, hCshape, _⟩
  have hsp := splitLast_eq_some_iff.mpr hA
  have hall : ∀ o ∈ (allIndices tyC.shape).map (fun idx =>
      matmulDot A B (idx.take outerA.length) (idx.drop outerA.length) innerA.dim),
      ∃ v, o = some v := by
    intro o ho
    simp only [List.mem_map] at ho
    rcases ho with ⟨idx, hidx, rfl⟩
    have hvalid : ValidIdx tyC.shape idx := allIndices_valid tyC.shape idx hidx
    rw [hCshape] at hvalid
    rcases ValidIdx.split_append hvalid with ⟨iA, iB, hsplit, hiA, hiB⟩
    have hlenA : iA.length = outerA.length := ValidIdx.length_eq hiA
    have htake : idx.take outerA.length = iA := by rw [hsplit, ← hlenA, List.take_left]
    have hdrop : idx.drop outerA.length = iB := by rw [hsplit, ← hlenA, List.drop_left]
    rw [htake, hdrop]
    exact matmulDot_isSome_of_wellTyped hwfA hwfB hA hB hdim hiA hiB (Nat.le_refl _)
  rcases sequenceOptions_isSome _ hall with ⟨buf, hseq, hlen⟩
  refine ⟨{ ty := tyC, data := buf }, ?_, rfl, ?_⟩
  · unfold matmulExec; simp [hchk, hsp, hseq]
  · unfold DenseTensor.wf; simp [hlen, allIndices_length]

-- ============================================================================
-- Section 7: Chain Associativity & Standard Specializations
-- ============================================================================

/-- Theorem 35: Associativity of k-dimensional `matmul` static typing:
    when the middle tensor `B` has rank ≥ 2 (`innerB1 :: midB ++ [innerB2]`),
    `(A @ B) @ C` and `A @ (B @ C)` type-check to the exact same shape and product units. -/
theorem checkMatmul_assoc {tyA tyB tyC : TensorType}
    {outerA midB outerC : TensorShape}
    {innerA innerB1 innerB2 innerC : AxisSpec}
    (hA : tyA.shape = outerA ++ [innerA])
    (hB : tyB.shape = innerB1 :: (midB ++ [innerB2]))
    (hC : tyC.shape = innerC :: outerC)
    (hd1 : innerA.dim = innerB1.dim)
    (hu1 : PhysUnit.mul innerA.unit innerB1.unit = PhysUnit.one)
    (hd2 : innerB2.dim = innerC.dim)
    (hu2 : PhysUnit.mul innerB2.unit innerC.unit = PhysUnit.one) :
    (checkMatmul tyA tyB >>= fun tyAB => checkMatmul tyAB tyC) =
    (checkMatmul tyB tyC >>= fun tyBC => checkMatmul tyA tyBC) := by
  have hAB := checkMatmul_complete hA hB hd1 hu1
  have hB' : tyB.shape = (innerB1 :: midB) ++ [innerB2] := by rw [hB, List.cons_append]
  have hBC := checkMatmul_complete hB' hC hd2 hu2
  have hAB_shape : outerA ++ (midB ++ [innerB2]) = (outerA ++ midB) ++ [innerB2] :=
    (List.append_assoc outerA midB [innerB2]).symm
  have hABC_left := checkMatmul_complete
    (tyA := { shape := outerA ++ (midB ++ [innerB2]), elemUnit := PhysUnit.mul tyA.elemUnit tyB.elemUnit })
    hAB_shape hC hd2 hu2
  have hBC_shape : (innerB1 :: midB) ++ outerC = innerB1 :: (midB ++ outerC) := by
    rw [List.cons_append]
  have hABC_right := checkMatmul_complete
    (tyB := { shape := (innerB1 :: midB) ++ outerC, elemUnit := PhysUnit.mul tyB.elemUnit tyC.elemUnit })
    hA hBC_shape hd1 hu1
  rw [hAB, hBC]
  change checkMatmul _ tyC = checkMatmul tyA _
  rw [hABC_left, hABC_right, List.append_assoc, PhysUnit.mul_assoc]

/-- Theorem 36: 2D matrix multiplication `(M, K) @ (K, N) -> (M, N)` specialization. -/
theorem checkMatmul_matrix_2d (axM axK1 axK2 axN : AxisSpec) (eA eB : PhysUnit)
    (hdim : axK1.dim = axK2.dim)
    (hunit : PhysUnit.mul axK1.unit axK2.unit = PhysUnit.one) :
    checkMatmul { shape := [axM, axK1], elemUnit := eA }
                { shape := [axK2, axN], elemUnit := eB } =
      some { shape := [axM, axN], elemUnit := PhysUnit.mul eA eB } :=
  checkMatmul_complete (outerA := [axM]) (outerB := [axN]) rfl rfl hdim hunit

/-- Theorem 37: 1D vector inner dot product `(K,) @ (K,) -> ()` produces a rank-0 scalar
    with `numElems = 1` and exact product element unit `eA * eB`. -/
theorem checkMatmul_dot_1d_scalar (axK1 axK2 : AxisSpec) (eA eB : PhysUnit)
    (hdim : axK1.dim = axK2.dim)
    (hunit : PhysUnit.mul axK1.unit axK2.unit = PhysUnit.one) :
    ∃ tyC, checkMatmul { shape := [axK1], elemUnit := eA }
                       { shape := [axK2], elemUnit := eB } = some tyC ∧
           tyC.shape = [] ∧
           TensorShape.numElems tyC.shape = 1 ∧
           tyC.elemUnit = PhysUnit.mul eA eB := by
  refine ⟨{ shape := [], elemUnit := PhysUnit.mul eA eB }, ?_, rfl, rfl, rfl⟩
  exact checkMatmul_complete (outerA := []) (outerB := []) rfl rfl hdim hunit

-- ============================================================================
-- Section 8: Fail-Closed Rejection & Constructive Examples
-- ============================================================================

/-- Theorem 38: Inner-dimension mismatch is unconditionally rejected (`none`). -/
theorem checkMatmul_rejects_dim_mismatch {tyA tyB : TensorType}
    {outerA outerB : TensorShape} {innerA innerB : AxisSpec}
    (hA : tyA.shape = outerA ++ [innerA])
    (hB : tyB.shape = innerB :: outerB)
    (hne : innerA.dim ≠ innerB.dim) :
    checkMatmul tyA tyB = none := by
  unfold checkMatmul
  simp [splitLast_eq_some_iff.mpr hA, hB, hne]

/-- Theorem 39: Non-cancelling inner physical units are unconditionally rejected (`none`). -/
theorem checkMatmul_rejects_unit_mismatch {tyA tyB : TensorType}
    {outerA outerB : TensorShape} {innerA innerB : AxisSpec}
    (hA : tyA.shape = outerA ++ [innerA])
    (hB : tyB.shape = innerB :: outerB)
    (hne : PhysUnit.mul innerA.unit innerB.unit ≠ PhysUnit.one) :
    checkMatmul tyA tyB = none := by
  unfold checkMatmul
  simp [splitLast_eq_some_iff.mpr hA, hB, hne]

/-- Theorem 40: Rank-0 scalar operands on either side are unconditionally rejected (`none`). -/
theorem checkMatmul_rejects_scalar (tyA tyB : TensorType)
    (h : tyA.shape = [] ∨ tyB.shape = []) :
    checkMatmul tyA tyB = none := by
  rcases h with hA | hB
  · simp [checkMatmul, splitLast, hA]
  · unfold checkMatmul; cases splitLast tyA.shape <;> simp [hB]

private def unitMeter : PhysUnit :=
  { m := 1, s := 0, kg := 0, a := 0, k := 0, mol := 0, cd := 0 }

private def unitSecond : PhysUnit :=
  { m := 0, s := 1, kg := 0, a := 0, k := 0, mol := 0, cd := 0 }

private def unitKg : PhysUnit :=
  { m := 0, s := 0, kg := 1, a := 0, k := 0, mol := 0, cd := 0 }

/-- Theorem 41: Constructive 3D tensor contraction witness with dual `m` / `m⁻¹` inner units
    and `kg` × `s` element units produces exact `(2, 3, 4)` shape and `kg·s` element unit. -/
theorem example_3d_contraction_valid :
    let tyA : TensorType :=
      { shape := [⟨2, PhysUnit.one⟩, ⟨3, PhysUnit.one⟩, ⟨2, unitMeter⟩]
        elemUnit := unitKg }
    let tyB : TensorType :=
      { shape := [⟨2, PhysUnit.inv unitMeter⟩, ⟨4, unitSecond⟩]
        elemUnit := unitSecond }
    checkMatmul tyA tyB =
      some { shape := [⟨2, PhysUnit.one⟩, ⟨3, PhysUnit.one⟩, ⟨4, unitSecond⟩]
             elemUnit := PhysUnit.mul unitKg unitSecond } := by
  rfl

/-- Theorem 42: Constructive negative control — contracting `[m]` against `[m]` (instead of
    `[m⁻¹]`) fails closed with `none`. -/
theorem example_unit_mismatch_rejected :
    let tyA : TensorType :=
      { shape := [⟨2, PhysUnit.one⟩, ⟨3, unitMeter⟩], elemUnit := PhysUnit.one }
    let tyB : TensorType :=
      { shape := [⟨3, unitMeter⟩, ⟨4, PhysUnit.one⟩], elemUnit := PhysUnit.one }
    checkMatmul tyA tyB = none := by
  rfl

end ZedVerify.Stage1TensorDimMatmulUnitCheckSound
