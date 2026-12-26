/-
  Wave 92 — Formal Zero-Trust Lean 4 Mechanized Proof
  Task: w92_lean_14_c_abi_struct_align
  Repository: ZedPL/zedc
  Module: verify/lean/w92/CrossTargetCAbiStructLayoutSound.lean

  Exactness of SysV/Win64/AAPCS64/RV64 C11 Struct Alignment, Padding,
  and Sizeof Monotonicity Invariants:
    1. Exact cross-target C11 ABI model (`AbiTarget`: SysV x86-64 LP64,
       Win64 LLP64, AAPCS64 LP64, RV64 LP64D) and scalar size/alignment tables
       with power-of-two alignment invariants (`IsPow2`).
    2. Exact alignment-rounding and padding algebra (`padBytes`, `alignUp`):
       divisibility, minimality/uniqueness, idempotence, translation invariance,
       ceiling-division equivalence, offset monotonicity, and power-of-two
       alignment monotonicity.
    3. Total structurally-recursive C11 aggregate type system (`CType`: scalars,
       arrays, structs with `_Alignas`, unions with `_Alignas`) and executable
       layout engine (`layoutFieldsAux`, `layoutStructFromPairs`, `computeStructLayout`).
    4. Soundness, non-overlapping interval ordering, exact padding conservation
       (`size = sumSizes + sumInternalPads + tailPad`), `alignof ∣ sizeof`,
       array stride alignment, union containment, and layout minimality
       (optimality among all C11-compliant placements).
    5. Monotonicity invariants: field-append monotonicity, prefix preservation
       and monotonicity, pointwise field-size monotonicity, pointwise
       power-of-two field-alignment monotonicity, `_Alignas` monotonicity,
       LP64 cross-target exact equivalence (`sysvX64 = aapcs64 = rv64Lp64d`),
       Win64 ≤ LP64 dominance, and fixed-width cross-ABI invariance.
    6. Concrete executable witnesses verified by kernel reduction (`rfl`/`decide`).
    7. Negative counterexample theorems proving field-order non-commutativity,
       failure of alignment monotonicity for non-power-of-two alignments,
       unsoundness of unpadded packing, cross-ABI `long`/`long double`
       divergence, and array-stride misalignment when tail padding is omitted.

  Zero-Trust Guarantee:
    ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `unsafe`, ZERO `partial`,
    ZERO `native_decide`, ZERO external imports (pure core Lean 4).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/w92/CrossTargetCAbiStructLayoutSound.lean
-/

namespace ZedVerify.CrossTargetCAbiStructLayoutSound

/-- Pointwise relation lifting over two equal-length lists (zero-import core Lean 4). -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil  : ListRel R [] []
  | cons : ∀ {a b xs ys}, R a b → ListRel R xs ys → ListRel R (a :: xs) (b :: ys)

theorem listRel_refl {α : Type} {R : α → α → Prop} (hrefl : ∀ x, R x x) :
    ∀ xs : List α, ListRel R xs xs
  | [] => ListRel.nil
  | x :: rest => ListRel.cons (hrefl x) (listRel_refl hrefl rest)

theorem nat_max_le_max {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : max a c ≤ max b d := by
  omega

/-! ## Section 1: Cross-Target C11 ABI Model & Power-of-Two Alignment Algebra -/

/-- Supported 64-bit C11 ABI targets in zedc codegen and FFI marshaling. -/
inductive AbiTarget where
  | sysvX64    -- x86-64 System V ABI (LP64)
  | win64      -- Windows x64 ABI (LLP64)
  | aapcs64    -- ARM64 AAPCS64 ABI (LP64)
  | rv64Lp64d  -- RISC-V 64-bit LP64D ABI (LP64)
  deriving DecidableEq, Repr

/-- C11 scalar primitive types relevant to cross-target ABI struct layout. -/
inductive CScalar where
  | cBool
  | cChar
  | cShort
  | cInt
  | cLong
  | cLongLong
  | cFloat
  | cDouble
  | cLongDouble
  | cPtr
  | cInt128
  | cVec128
  deriving DecidableEq, Repr

/-- Exact C11 `sizeof` for scalar types under each 64-bit ABI target. -/
def scalarSize (t : AbiTarget) (s : CScalar) : Nat :=
  match s with
  | .cBool       => 1
  | .cChar       => 1
  | .cShort      => 2
  | .cInt        => 4
  | .cLong       => match t with | .win64 => 4  | _ => 8
  | .cLongLong   => 8
  | .cFloat      => 4
  | .cDouble     => 8
  | .cLongDouble => match t with | .win64 => 8  | _ => 16
  | .cPtr        => 8
  | .cInt128     => 16
  | .cVec128     => 16

/-- Exact C11 `_Alignof` for scalar types under each 64-bit ABI target. -/
def scalarAlign (t : AbiTarget) (s : CScalar) : Nat :=
  match s with
  | .cBool       => 1
  | .cChar       => 1
  | .cShort      => 2
  | .cInt        => 4
  | .cLong       => match t with | .win64 => 4  | _ => 8
  | .cLongLong   => 8
  | .cFloat      => 4
  | .cDouble     => 8
  | .cLongDouble => match t with | .win64 => 8  | _ => 16
  | .cPtr        => 8
  | .cInt128     => 16
  | .cVec128     => 16

/-- Power-of-two predicate for valid C11 fundamental and extended alignments. -/
def IsPow2 (a : Nat) : Prop :=
  ∃ k : Nat, a = 2 ^ k

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

theorem IsPow2.pos {a : Nat} (h : IsPow2 a) : 0 < a := by
  rcases h with ⟨k, rfl⟩
  exact pow2_pos k

theorem IsPow2.one : IsPow2 1 := ⟨0, rfl⟩
theorem IsPow2.two : IsPow2 2 := ⟨1, rfl⟩
theorem IsPow2.four : IsPow2 4 := ⟨2, rfl⟩
theorem IsPow2.eight : IsPow2 8 := ⟨3, rfl⟩
theorem IsPow2.sixteen : IsPow2 16 := ⟨4, rfl⟩

theorem IsPow2.of_max {a b : Nat} (ha : IsPow2 a) (hb : IsPow2 b) : IsPow2 (max a b) := by
  by_cases h : a ≤ b
  · rw [Nat.max_eq_right h]; exact hb
  · rw [Nat.max_eq_left (Nat.le_of_not_le h)]; exact ha

theorem pow2_strict_mono {j k : Nat} (h : j < k) : 2 ^ j < 2 ^ k := by
  induction h with
  | refl =>
    rw [Nat.pow_succ]
    have hp := pow2_pos j
    omega
  | @step m _ ih =>
    rw [Nat.pow_succ]
    have hp := pow2_pos m
    omega

theorem pow2_le_iff {j k : Nat} : 2 ^ j ≤ 2 ^ k ↔ j ≤ k := by
  constructor
  · intro h
    by_cases hle : j ≤ k
    · exact hle
    · have hgt : k < j := Nat.lt_of_not_ge hle
      have hpow : 2 ^ k < 2 ^ j := pow2_strict_mono hgt
      omega
  · intro h
    rcases Nat.lt_or_eq_of_le h with hlt | rfl
    · exact Nat.le_of_lt (pow2_strict_mono hlt)
    · exact Nat.le_refl _

theorem pow2_dvd_pow2 {j k : Nat} (h : j ≤ k) : 2 ^ j ∣ 2 ^ k := by
  refine ⟨2 ^ (k - j), ?_⟩
  rw [← Nat.pow_add, Nat.add_sub_cancel' h]

theorem IsPow2.dvd_of_le {a b : Nat} (ha : IsPow2 a) (hb : IsPow2 b) (hle : a ≤ b) : a ∣ b := by
  rcases ha with ⟨j, rfl⟩
  rcases hb with ⟨k, rfl⟩
  exact pow2_dvd_pow2 (pow2_le_iff.mp hle)

theorem IsPow2.dvd_max_left {a b : Nat} (ha : IsPow2 a) (hb : IsPow2 b) : a ∣ max a b :=
  IsPow2.dvd_of_le ha (IsPow2.of_max ha hb) (Nat.le_max_left a b)

theorem IsPow2.dvd_max_right {a b : Nat} (ha : IsPow2 a) (hb : IsPow2 b) : b ∣ max a b :=
  IsPow2.dvd_of_le hb (IsPow2.of_max ha hb) (Nat.le_max_right a b)

theorem scalarAlign_isPow2 (t : AbiTarget) (s : CScalar) : IsPow2 (scalarAlign t s) := by
  cases s <;> cases t <;> first
    | exact IsPow2.one
    | exact IsPow2.two
    | exact IsPow2.four
    | exact IsPow2.eight
    | exact IsPow2.sixteen

theorem scalarAlign_pos (t : AbiTarget) (s : CScalar) : 0 < scalarAlign t s :=
  (scalarAlign_isPow2 t s).pos

theorem scalarSize_eq_scalarAlign (t : AbiTarget) (s : CScalar) :
    scalarSize t s = scalarAlign t s := by
  cases s <;> cases t <;> rfl

theorem scalarAlign_dvd_scalarSize (t : AbiTarget) (s : CScalar) :
    scalarAlign t s ∣ scalarSize t s := by
  rw [scalarSize_eq_scalarAlign]
  exact Nat.dvd_refl _

theorem scalarSize_pos (t : AbiTarget) (s : CScalar) : 0 < scalarSize t s := by
  rw [scalarSize_eq_scalarAlign]
  exact scalarAlign_pos t s

theorem scalarAlign_le_scalarSize (t : AbiTarget) (s : CScalar) :
    scalarAlign t s ≤ scalarSize t s := by
  rw [scalarSize_eq_scalarAlign]
  exact Nat.le_refl _

/-! ## Section 2: Exact Alignment Rounding & Padding Algebra -/

/-- Exact minimal number of padding bytes required after `offset` to reach a multiple of `align`. -/
def padBytes (offset align : Nat) : Nat :=
  if align = 0 then 0 else (align - offset % align) % align

/-- Round `offset` upward to the least multiple of `align`. -/
def alignUp (offset align : Nat) : Nat :=
  offset + padBytes offset align

theorem padBytes_zero_align (off : Nat) : padBytes off 0 = 0 := by
  simp [padBytes]

theorem padBytes_pos_align {off a : Nat} (ha : 0 < a) :
    padBytes off a = (a - off % a) % a := by
  have hne : a ≠ 0 := Nat.ne_of_gt ha
  simp [padBytes, hne]

theorem padBytes_lt {off a : Nat} (ha : 0 < a) : padBytes off a < a := by
  rw [padBytes_pos_align ha]
  exact Nat.mod_lt _ ha

theorem padBytes_eq_zero_of_mod_zero {off a : Nat} (ha : 0 < a) (hmod : off % a = 0) :
    padBytes off a = 0 := by
  rw [padBytes_pos_align ha, hmod, Nat.sub_zero, Nat.mod_self]

theorem padBytes_of_mod_pos {off a : Nat} (ha : 0 < a) (hpos : 0 < off % a) :
    padBytes off a = a - off % a := by
  rw [padBytes_pos_align ha]
  have hlt : off % a < a := Nat.mod_lt off ha
  have hsub : a - off % a < a := by omega
  exact Nat.mod_eq_of_lt hsub

theorem alignUp_ge (off a : Nat) : off ≤ alignUp off a :=
  Nat.le_add_right off (padBytes off a)

theorem alignUp_lt_add {off a : Nat} (ha : 0 < a) : alignUp off a < off + a := by
  unfold alignUp
  have hlt := padBytes_lt (off := off) ha
  omega

theorem alignUp_mod_eq_zero {off a : Nat} (ha : 0 < a) : alignUp off a % a = 0 := by
  unfold alignUp
  have hlt : off % a < a := Nat.mod_lt off ha
  by_cases hmod : off % a = 0
  · rw [padBytes_eq_zero_of_mod_zero ha hmod, Nat.add_zero, hmod]
  · have hpos : 0 < off % a := Nat.pos_of_ne_zero hmod
    rw [padBytes_of_mod_pos ha hpos]
    have hdiv := Nat.div_add_mod off a
    have hsum : off + (a - off % a) = a * (off / a + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hsum, Nat.mul_mod_right]

theorem alignUp_dvd {off a : Nat} (ha : 0 < a) : a ∣ alignUp off a :=
  Nat.dvd_of_mod_eq_zero (alignUp_mod_eq_zero ha)

theorem alignUp_eq_self_of_dvd {off a : Nat} (ha : 0 < a) (hdvd : a ∣ off) :
    alignUp off a = off := by
  unfold alignUp
  rw [padBytes_eq_zero_of_mod_zero ha (Nat.mod_eq_zero_of_dvd hdvd), Nat.add_zero]

theorem alignUp_eq_self_iff {off a : Nat} (ha : 0 < a) :
    alignUp off a = off ↔ a ∣ off := by
  constructor
  · intro heq
    rw [← heq]
    exact alignUp_dvd ha
  · exact alignUp_eq_self_of_dvd ha

/-- Exactness / minimality: `alignUp off a` is the least multiple of `a` at or above `off`. -/
theorem alignUp_minimal {off a m : Nat} (ha : 0 < a) (hle : off ≤ m) (hdvd : a ∣ m) :
    alignUp off a ≤ m := by
  unfold alignUp
  by_cases hmod : off % a = 0
  · rw [padBytes_eq_zero_of_mod_zero ha hmod, Nat.add_zero]
    exact hle
  · have hpos : 0 < off % a := Nat.pos_of_ne_zero hmod
    rw [padBytes_of_mod_pos ha hpos]
    rcases hdvd with ⟨k, rfl⟩
    have hlt : off % a < a := Nat.mod_lt off ha
    have hdiv := Nat.div_add_mod off a
    have hq_lt : off / a < k := by
      by_cases hltq : off / a < k
      · exact hltq
      · have hle_q : k ≤ off / a := Nat.le_of_not_lt hltq
        have hmul : a * k ≤ a * (off / a) := Nat.mul_le_mul_left a hle_q
        omega
    have hsucc : off / a + 1 ≤ k := hq_lt
    have hmul2 : a * (off / a + 1) ≤ a * k := Nat.mul_le_mul_left a hsucc
    rw [Nat.mul_add, Nat.mul_one] at hmul2
    omega

/-- Uniqueness of the least aligned multiple. -/
theorem alignUp_unique {off a m : Nat} (ha : 0 < a) (hle : off ≤ m) (hdvd : a ∣ m)
    (hmin : ∀ n, off ≤ n → a ∣ n → m ≤ n) : m = alignUp off a := by
  have h1 : alignUp off a ≤ m := alignUp_minimal ha hle hdvd
  have h2 : m ≤ alignUp off a := hmin (alignUp off a) (alignUp_ge off a) (alignUp_dvd ha)
  omega

theorem alignUp_idempotent {off a : Nat} (ha : 0 < a) :
    alignUp (alignUp off a) a = alignUp off a :=
  alignUp_eq_self_of_dvd ha (alignUp_dvd ha)

theorem alignUp_zero (a : Nat) : alignUp 0 a = 0 := by
  by_cases ha : a = 0
  · subst ha; simp [alignUp, padBytes]
  · exact alignUp_eq_self_of_dvd (Nat.pos_of_ne_zero ha) (Nat.dvd_zero a)

theorem alignUp_one (off : Nat) : alignUp off 1 = off :=
  alignUp_eq_self_of_dvd (by decide) (Nat.one_dvd off)

/-- Offset monotonicity: larger offsets never align to smaller addresses. -/
theorem alignUp_mono_offset {off₁ off₂ a : Nat} (ha : 0 < a) (hle : off₁ ≤ off₂) :
    alignUp off₁ a ≤ alignUp off₂ a :=
  alignUp_minimal ha (Nat.le_trans hle (alignUp_ge off₂ a)) (alignUp_dvd ha)

/-- Power-of-two alignment monotonicity: stricter power-of-two alignment never shrinks `alignUp`. -/
theorem alignUp_mono_align_pow2 {off a₁ a₂ : Nat}
    (h1 : IsPow2 a₁) (h2 : IsPow2 a₂) (hle : a₁ ≤ a₂) :
    alignUp off a₁ ≤ alignUp off a₂ := by
  have hdvd12 : a₁ ∣ a₂ := IsPow2.dvd_of_le h1 h2 hle
  have hdvd2 : a₂ ∣ alignUp off a₂ := alignUp_dvd h2.pos
  exact alignUp_minimal h1.pos (alignUp_ge off a₂) (Nat.dvd_trans hdvd12 hdvd2)

/-- Combined monotonicity in both offset and power-of-two alignment. -/
theorem alignUp_mono_both_pow2 {off₁ off₂ a₁ a₂ : Nat}
    (h1 : IsPow2 a₁) (h2 : IsPow2 a₂) (hoff : off₁ ≤ off₂) (halign : a₁ ≤ a₂) :
    alignUp off₁ a₁ ≤ alignUp off₂ a₂ :=
  Nat.le_trans (alignUp_mono_offset h1.pos hoff) (alignUp_mono_align_pow2 h1 h2 halign)

/-- Translation invariance by multiples of the alignment. -/
theorem alignUp_add_mul {off k a : Nat} (ha : 0 < a) :
    alignUp (off + k * a) a = alignUp off a + k * a := by
  apply Eq.symm
  apply alignUp_unique ha
  · have h := alignUp_ge off a; omega
  · exact Nat.dvd_add (alignUp_dvd ha) (Nat.dvd_mul_left a k)
  · intro n hle hdvd
    have hge_ka : k * a ≤ n := by omega
    have hdvd_sub : a ∣ (n - k * a) := Nat.dvd_sub hdvd (Nat.dvd_mul_left a k)
    have hle_sub : off ≤ n - k * a := by omega
    have hmin := alignUp_minimal ha hle_sub hdvd_sub
    omega

/-- Exact equivalence with the standard C compiler ceiling-division formula `((off + a - 1) / a) * a`. -/
theorem alignUp_eq_ceil_div_mul {off a : Nat} (ha : 0 < a) :
    alignUp off a = ((off + a - 1) / a) * a := by
  have hge : off ≤ ((off + a - 1) / a) * a := by
    have hdiv := Nat.div_add_mod (off + a - 1) a
    have hmod : (off + a - 1) % a < a := Nat.mod_lt _ ha
    rw [Nat.mul_comm] at hdiv
    omega
  have hdvd : a ∣ ((off + a - 1) / a) * a := Nat.dvd_mul_left a _
  have hle1 : alignUp off a ≤ ((off + a - 1) / a) * a := alignUp_minimal ha hge hdvd
  have hlt2 : alignUp off a < off + a := alignUp_lt_add ha
  rcases alignUp_dvd (off := off) ha with ⟨q, hq⟩
  have hge_off : off ≤ alignUp off a := alignUp_ge off a
  have hdiv := Nat.div_add_mod (off + a - 1) a
  rw [Nat.mul_comm] at hdiv
  have hmul_le_num : ((off + a - 1) / a) * a ≤ off + a - 1 := by omega
  have hmul_lt : ((off + a - 1) / a) * a < (q + 1) * a := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q a]
    omega
  have hq_ge : (off + a - 1) / a ≤ q := by
    by_cases hle : (off + a - 1) / a ≤ q
    · exact hle
    · have hsucc : q + 1 ≤ (off + a - 1) / a := Nat.lt_of_not_ge hle
      have hmul := Nat.mul_le_mul_right a hsucc
      omega
  have hle2 : ((off + a - 1) / a) * a ≤ alignUp off a := by
    rw [hq, Nat.mul_comm a q]
    exact Nat.mul_le_mul_right a hq_ge
  omega

/-! ## Section 3: C11 Struct Layout Engine & Recursive Aggregate Type System -/

/-- Per-field computed layout metadata. -/
structure FieldLayout where
  offset    : Nat
  padBefore : Nat
  size      : Nat
  align     : Nat
  deriving DecidableEq, Repr

/-- Complete C11 struct layout record. -/
structure StructLayout where
  fields  : List FieldLayout
  rawEnd  : Nat
  tailPad : Nat
  size    : Nat
  align   : Nat
  deriving DecidableEq, Repr

/-- Auxiliary sequential field-placement pass over `(size, align)` pairs. -/
def layoutFieldsAux (curOff curAlign : Nat) :
    List (Nat × Nat) → List FieldLayout × Nat × Nat
  | [] => ([], curOff, curAlign)
  | (fSize, fAlign) :: rest =>
    let pad := padBytes curOff fAlign
    let off := curOff + pad
    let nextOff := off + fSize
    let nextAlign := max curAlign fAlign
    let (restLayouts, finalEnd, finalAlign) := layoutFieldsAux nextOff nextAlign rest
    ({ offset := off, padBefore := pad, size := fSize, align := fAlign } :: restLayouts,
      finalEnd, finalAlign)

/-- Compute the full C11 struct layout from field `(size, align)` pairs and `_Alignas` `minAlign`. -/
def layoutStructFromPairs (minAlign : Nat) (pairs : List (Nat × Nat)) : StructLayout :=
  let (fls, rawEnd, maxAlign) := layoutFieldsAux 0 minAlign pairs
  let tp := padBytes rawEnd maxAlign
  { fields  := fls
  , rawEnd  := rawEnd
  , tailPad := tp
  , size    := rawEnd + tp
  , align   := maxAlign }

/-- Recursive C11 type AST supporting scalars, arrays, structs, and unions with `_Alignas`. -/
inductive CType where
  | scalar (s : CScalar)
  | array (elem : CType) (len : Nat)
  | structTy (fields : List CType) (minAlign : Nat)
  | unionTy (members : List CType) (minAlign : Nat)
  deriving Repr

/-- Well-formedness predicate: every `_Alignas` minimum alignment is a power of two. -/
def WellFormedType : CType → Prop
  | .scalar _ => True
  | .array elem _ => WellFormedType elem
  | .structTy fields minAlign => IsPow2 minAlign ∧ ∀ f, f ∈ fields → WellFormedType f
  | .unionTy members minAlign => IsPow2 minAlign ∧ ∀ m, m ∈ members → WellFormedType m

mutual
  /-- Compute `(size, align)` of a C11 type under ABI target `t` by pure structural recursion,
      enabling direct kernel reduction in `rfl` and `decide`. -/
  def typeLayout (t : AbiTarget) : CType → Nat × Nat
    | .scalar s => (scalarSize t s, scalarAlign t s)
    | .array elem len =>
      let p := typeLayout t elem
      (p.1 * len, p.2)
    | .structTy fields minAlign =>
      let sl := layoutStructFromPairs minAlign (typeLayoutList t fields)
      (sl.size, sl.align)
    | .unionTy members minAlign =>
      let pairs := typeLayoutList t members
      let maxSize := pairs.foldl (fun acc p => max acc p.1) 0
      let maxAlign := pairs.foldl (fun acc p => max acc p.2) minAlign
      (alignUp maxSize maxAlign, maxAlign)

  def typeLayoutList (t : AbiTarget) : List CType → List (Nat × Nat)
    | [] => []
    | f :: rest => typeLayout t f :: typeLayoutList t rest
end

theorem typeLayoutList_eq_map (t : AbiTarget) :
    ∀ fs : List CType, typeLayoutList t fs = fs.map (typeLayout t)
  | [] => rfl
  | f :: rest => by
    simp only [typeLayoutList, List.map_cons, typeLayoutList_eq_map t rest]

/-- Exact C11 `sizeof(ty)` under target `t`. -/
def typeSize (t : AbiTarget) (ty : CType) : Nat := (typeLayout t ty).1

/-- Exact C11 `_Alignof(ty)` under target `t`. -/
def typeAlign (t : AbiTarget) (ty : CType) : Nat := (typeLayout t ty).2

/-- Compute the detailed `StructLayout` for a struct with fields `fields` and `_Alignas(minAlign)`. -/
def computeStructLayout (t : AbiTarget) (fields : List CType) (minAlign : Nat := 1) : StructLayout :=
  layoutStructFromPairs minAlign (typeLayoutList t fields)

theorem computeStructLayout_size_eq (t : AbiTarget) (fields : List CType) (minAlign : Nat) :
    (computeStructLayout t fields minAlign).size = typeSize t (.structTy fields minAlign) := rfl

theorem computeStructLayout_align_eq (t : AbiTarget) (fields : List CType) (minAlign : Nat) :
    (computeStructLayout t fields minAlign).align = typeAlign t (.structTy fields minAlign) := rfl

/-! ## Section 4: Core C11 Layout Soundness, Exact Padding & Minimality Theorems -/

/-- Sum of payload sizes across a list of `(size, align)` pairs. -/
def sumPairSizes : List (Nat × Nat) → Nat
  | [] => 0
  | (s, _) :: rest => s + sumPairSizes rest

/-- Sum of payload sizes across computed `FieldLayout` entries. -/
def sumFieldSizes : List FieldLayout → Nat
  | [] => 0
  | fl :: rest => fl.size + sumFieldSizes rest

/-- Sum of internal padding bytes across computed `FieldLayout` entries. -/
def sumInternalPads : List FieldLayout → Nat
  | [] => 0
  | fl :: rest => fl.padBefore + sumInternalPads rest

theorem layoutFieldsAux_align_ge (curOff curAlign : Nat) (pairs : List (Nat × Nat)) :
    curAlign ≤ (layoutFieldsAux curOff curAlign pairs).2.2 := by
  induction pairs generalizing curOff curAlign with
  | nil => exact Nat.le_refl _
  | cons p rest ih =>
    rcases p with ⟨fs, fa⟩
    simp only [layoutFieldsAux]
    exact Nat.le_trans (Nat.le_max_left curAlign fa) (ih _ _)

theorem layoutFieldsAux_offset_ge (curOff curAlign : Nat) (pairs : List (Nat × Nat)) :
    curOff ≤ (layoutFieldsAux curOff curAlign pairs).2.1 := by
  induction pairs generalizing curOff curAlign with
  | nil => exact Nat.le_refl _
  | cons p rest ih =>
    rcases p with ⟨fs, fa⟩
    simp only [layoutFieldsAux]
    have hstep : curOff ≤ curOff + padBytes curOff fa + fs := by omega
    exact Nat.le_trans hstep (ih _ _)

theorem layoutFieldsAux_isPow2 (curOff curAlign : Nat) (pairs : List (Nat × Nat))
    (hcur : IsPow2 curAlign) (hpairs : ∀ p, p ∈ pairs → IsPow2 p.2) :
    IsPow2 (layoutFieldsAux curOff curAlign pairs).2.2 := by
  induction pairs generalizing curOff curAlign with
  | nil => exact hcur
  | cons p rest ih =>
    rcases p with ⟨fs, fa⟩
    simp only [layoutFieldsAux]
    have hfa : IsPow2 fa := hpairs (fs, fa) (by simp)
    have hrest : ∀ q, q ∈ rest → IsPow2 q.2 := fun q hq => hpairs q (by simp [hq])
    exact ih _ _ (IsPow2.of_max hcur hfa) hrest

theorem foldl_max_isPow2 (init : Nat) (pairs : List (Nat × Nat))
    (hinit : IsPow2 init) (hpairs : ∀ p, p ∈ pairs → IsPow2 p.2) :
    IsPow2 (pairs.foldl (fun acc p => max acc p.2) init) := by
  induction pairs generalizing init with
  | nil => exact hinit
  | cons p rest ih =>
    simp only [List.foldl_cons]
    have hp : IsPow2 p.2 := hpairs p (by simp)
    have hrest : ∀ q, q ∈ rest → IsPow2 q.2 := fun q hq => hpairs q (by simp [hq])
    exact ih (max init p.2) (IsPow2.of_max hinit hp) hrest

theorem foldl_max_ge_init (init : Nat) (pairs : List (Nat × Nat)) :
    init ≤ pairs.foldl (fun acc p => max acc p.2) init := by
  induction pairs generalizing init with
  | nil => exact Nat.le_refl _
  | cons p rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init p.2) (ih _)

theorem foldl_max_ge_mem (init : Nat) (pairs : List (Nat × Nat)) :
    ∀ p, p ∈ pairs → p.2 ≤ pairs.foldl (fun acc q => max acc q.2) init := by
  induction pairs generalizing init with
  | nil => intro p hp; cases hp
  | cons q rest ih =>
    intro p hp
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right init p.2) (foldl_max_ge_init _ rest)
    · exact ih _ p hmem

theorem foldl_max_fst_ge_init (init : Nat) (pairs : List (Nat × Nat)) :
    init ≤ pairs.foldl (fun acc p => max acc p.1) init := by
  induction pairs generalizing init with
  | nil => exact Nat.le_refl _
  | cons p rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init p.1) (ih _)

theorem foldl_max_fst_ge_mem (init : Nat) (pairs : List (Nat × Nat)) :
    ∀ p, p ∈ pairs → p.1 ≤ pairs.foldl (fun acc q => max acc q.1) init := by
  induction pairs generalizing init with
  | nil => intro p hp; cases hp
  | cons q rest ih =>
    intro p hp
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right init p.1) (foldl_max_fst_ge_init _ rest)
    · exact ih _ p hmem

/-- **Theorem 4.1 (Power-of-Two Alignment Preservation)** and **Theorem 4.2 (`alignof ∣ sizeof`)**:
    Every well-formed C11 type has a power-of-two alignment that exactly divides its size. -/
theorem typeLayout_sound (t : AbiTarget) :
    ∀ ty : CType, WellFormedType ty →
      IsPow2 (typeLayout t ty).2 ∧ (typeLayout t ty).2 ∣ (typeLayout t ty).1
  | .scalar s, _ =>
    ⟨scalarAlign_isPow2 t s, scalarAlign_dvd_scalarSize t s⟩
  | .array elem len, hwf => by
    simp only [WellFormedType] at hwf
    have ⟨hpow, hdvd⟩ := typeLayout_sound t elem hwf
    simp only [typeLayout]
    exact ⟨hpow, Nat.dvd_trans hdvd (Nat.dvd_mul_right _ len)⟩
  | .structTy fields minAlign, hwf => by
    simp only [WellFormedType] at hwf
    rcases hwf with ⟨hma, hfields⟩
    have hpairs : ∀ p, p ∈ typeLayoutList t fields → IsPow2 p.2 := by
      rw [typeLayoutList_eq_map]
      intro p hp
      rcases List.mem_map.mp hp with ⟨f, hf, rfl⟩
      exact (typeLayout_sound t f (hfields f hf)).1
    simp only [typeLayout, layoutStructFromPairs]
    have hpow := layoutFieldsAux_isPow2 0 minAlign (typeLayoutList t fields) hma hpairs
    refine ⟨hpow, ?_⟩
    exact alignUp_dvd hpow.pos
  | .unionTy members minAlign, hwf => by
    simp only [WellFormedType] at hwf
    rcases hwf with ⟨hma, hmembers⟩
    have hpairs : ∀ p, p ∈ typeLayoutList t members → IsPow2 p.2 := by
      rw [typeLayoutList_eq_map]
      intro p hp
      rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩
      exact (typeLayout_sound t m (hmembers m hm)).1
    simp only [typeLayout]
    have hpow := foldl_max_isPow2 minAlign (typeLayoutList t members) hma hpairs
    refine ⟨hpow, ?_⟩
    exact alignUp_dvd hpow.pos

theorem typeAlign_isPow2 (t : AbiTarget) (ty : CType) (hwf : WellFormedType ty) :
    IsPow2 (typeAlign t ty) :=
  (typeLayout_sound t ty hwf).1

theorem typeAlign_pos (t : AbiTarget) (ty : CType) (hwf : WellFormedType ty) :
    0 < typeAlign t ty :=
  (typeAlign_isPow2 t ty hwf).pos

theorem typeAlign_dvd_typeSize (t : AbiTarget) (ty : CType) (hwf : WellFormedType ty) :
    typeAlign t ty ∣ typeSize t ty :=
  (typeLayout_sound t ty hwf).2

/-- **Theorem 4.3 (Zero-Based First Field Invariant)**:
    The first field of any non-empty struct always starts at byte offset 0 with 0 leading padding. -/
theorem first_field_offset_zero (minAlign fs fa : Nat) (rest : List (Nat × Nat)) :
    ∃ fl restFls,
      (layoutStructFromPairs minAlign ((fs, fa) :: rest)).fields = fl :: restFls ∧
      fl.offset = 0 ∧ fl.padBefore = 0 := by
  have hpad : padBytes 0 fa = 0 := by
    by_cases h : fa = 0
    · subst h; simp [padBytes]
    · exact padBytes_eq_zero_of_mod_zero (Nat.pos_of_ne_zero h) (Nat.zero_mod fa)
  simp only [layoutStructFromPairs, layoutFieldsAux, hpad, Nat.add_zero]
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- **Theorem 4.4 (Per-Field Alignment Soundness & Bounds)**:
    Every placed field is aligned to its own alignment, has alignment dividing the struct alignment,
    has `padBefore < align`, and lies entirely within `[0, rawEnd]`. -/
theorem layoutFieldsAux_field_invariants (curOff curAlign : Nat) (pairs : List (Nat × Nat))
    (hcur : IsPow2 curAlign) (hpairs : ∀ p, p ∈ pairs → IsPow2 p.2) :
    ∀ fl, fl ∈ (layoutFieldsAux curOff curAlign pairs).1 →
      fl.align ∣ fl.offset ∧
      fl.align ≤ (layoutFieldsAux curOff curAlign pairs).2.2 ∧
      fl.align ∣ (layoutFieldsAux curOff curAlign pairs).2.2 ∧
      fl.padBefore < fl.align ∧
      curOff ≤ fl.offset ∧
      fl.offset + fl.size ≤ (layoutFieldsAux curOff curAlign pairs).2.1 := by
  induction pairs generalizing curOff curAlign with
  | nil =>
    intro fl hfl
    simp only [layoutFieldsAux] at hfl
    cases hfl
  | cons p rest ih =>
    rcases p with ⟨fs, fa⟩
    have hfa : IsPow2 fa := hpairs (fs, fa) (by simp)
    have hrest : ∀ q, q ∈ rest → IsPow2 q.2 := fun q hq => hpairs q (by simp [hq])
    have hmaxPow : IsPow2 (max curAlign fa) := IsPow2.of_max hcur hfa
    have hih := ih (curOff + padBytes curOff fa + fs) (max curAlign fa) hmaxPow hrest
    intro fl hfl
    simp only [layoutFieldsAux] at hfl ⊢
    rcases List.mem_cons.mp hfl with rfl | hmem
    · have hresPow : IsPow2 (layoutFieldsAux (curOff + padBytes curOff fa + fs)
          (max curAlign fa) rest).2.2 :=
        layoutFieldsAux_isPow2 _ _ rest hmaxPow hrest
      have halignLe : fa ≤ (layoutFieldsAux (curOff + padBytes curOff fa + fs)
          (max curAlign fa) rest).2.2 :=
        Nat.le_trans (Nat.le_max_right curAlign fa) (layoutFieldsAux_align_ge _ _ rest)
      have hendGe : curOff + padBytes curOff fa + fs ≤
          (layoutFieldsAux (curOff + padBytes curOff fa + fs) (max curAlign fa) rest).2.1 :=
        layoutFieldsAux_offset_ge _ _ rest
      refine ⟨alignUp_dvd hfa.pos, halignLe, IsPow2.dvd_of_le hfa hresPow halignLe,
        padBytes_lt hfa.pos, Nat.le_add_right curOff _, hendGe⟩
    · have ⟨hd1, hle1, hd2, hpad1, hoff1, hend1⟩ := hih fl hmem
      have hstep : curOff ≤ curOff + padBytes curOff fa + fs := by omega
      exact ⟨hd1, hle1, hd2, hpad1, Nat.le_trans hstep hoff1, hend1⟩

/-- Pairwise non-overlapping interval ordering predicate on a list of field layouts. -/
def NonOverlappingOrdered : List FieldLayout → Prop
  | [] => True
  | [_] => True
  | fl₁ :: fl₂ :: rest =>
    fl₁.offset + fl₁.size ≤ fl₂.offset ∧ NonOverlappingOrdered (fl₂ :: rest)

/-- **Theorem 4.5 (Non-Overlapping & Monotonically Ordered Field Intervals)**:
    Adjacent fields in `layoutFieldsAux` never overlap (`fl_i.offset + fl_i.size ≤ fl_{i+1}.offset`). -/
theorem layoutFieldsAux_nonOverlapping (curOff curAlign : Nat) (pairs : List (Nat × Nat))
    (hcur : IsPow2 curAlign) (hpairs : ∀ p, p ∈ pairs → IsPow2 p.2) :
    NonOverlappingOrdered (layoutFieldsAux curOff curAlign pairs).1 := by
  induction pairs generalizing curOff curAlign with
  | nil => simp [layoutFieldsAux, NonOverlappingOrdered]
  | cons p rest ih =>
    rcases p with ⟨fs, fa⟩
    have hfa : IsPow2 fa := hpairs (fs, fa) (by simp)
    have hrest : ∀ q, q ∈ rest → IsPow2 q.2 := fun q hq => hpairs q (by simp [hq])
    cases rest with
    | nil => simp [layoutFieldsAux, NonOverlappingOrdered]
    | cons p₂ rest₂ =>
      rcases p₂ with ⟨fs₂, fa₂⟩
      have hih := ih (curOff + padBytes curOff fa + fs) (max curAlign fa)
        (IsPow2.of_max hcur hfa) hrest
      simp only [layoutFieldsAux, NonOverlappingOrdered] at hih ⊢
      exact ⟨Nat.le_add_right _ _, hih⟩

/-- **Theorem 4.6 (Exact Padding Accounting Conservation Law)**:
    `rawEnd = curOff + sumFieldSizes + sumInternalPads` and
    `size = sumFieldSizes + sumInternalPads + tailPad`. -/
theorem layoutFieldsAux_conservation (curOff curAlign : Nat) (pairs : List (Nat × Nat)) :
    (layoutFieldsAux curOff curAlign pairs).2.1 =
      curOff + sumFieldSizes (layoutFieldsAux curOff curAlign pairs).1 +
      sumInternalPads (layoutFieldsAux curOff curAlign pairs).1 ∧
    sumFieldSizes (layoutFieldsAux curOff curAlign pairs).1 = sumPairSizes pairs := by
  induction pairs generalizing curOff curAlign with
  | nil =>
    simp [layoutFieldsAux, sumFieldSizes, sumInternalPads, sumPairSizes]
  | cons p rest ih =>
    rcases p with ⟨fs, fa⟩
    have ⟨hcons, hsum⟩ := ih (curOff + padBytes curOff fa + fs) (max curAlign fa)
    simp only [layoutFieldsAux, sumFieldSizes, sumInternalPads, sumPairSizes]
    constructor
    · rw [hcons]; omega
    · rw [hsum]

theorem structLayout_conservation (minAlign : Nat) (pairs : List (Nat × Nat))
    (hma : IsPow2 minAlign) (hpairs : ∀ p, p ∈ pairs → IsPow2 p.2) :
    let sl := layoutStructFromPairs minAlign pairs
    sl.rawEnd = sumFieldSizes sl.fields + sumInternalPads sl.fields ∧
    sl.size = sumFieldSizes sl.fields + sumInternalPads sl.fields + sl.tailPad ∧
    sl.tailPad < sl.align ∧
    sl.align ∣ sl.size := by
  have ⟨hraw, _⟩ := layoutFieldsAux_conservation 0 minAlign pairs
  have hpow := layoutFieldsAux_isPow2 0 minAlign pairs hma hpairs
  simp only [layoutStructFromPairs]
  refine ⟨?_, ?_, padBytes_lt hpow.pos, alignUp_dvd hpow.pos⟩
  · rw [hraw, Nat.zero_add]
  · rw [hraw, Nat.zero_add]

/-- Predicate for any valid C11 placement of `(size, align)` pairs starting at `startOff`. -/
def ValidPlacement (startOff : Nat) : List (Nat × Nat) → List Nat → Prop
  | [], [] => True
  | (fs, fa) :: rest, off :: restOffs =>
    startOff ≤ off ∧ fa ∣ off ∧ ValidPlacement (off + fs) rest restOffs
  | _, _ => False

/-- End address after placing the last field in a candidate placement. -/
def placementEnd (startOff : Nat) : List (Nat × Nat) → List Nat → Nat
  | [], _ => startOff
  | (fs, _) :: rest, off :: restOffs => placementEnd (off + fs) rest restOffs
  | _, [] => startOff

theorem placementEnd_mono_start (s₁ s₂ : Nat) (pairs : List (Nat × Nat)) (offs : List Nat)
    (hle : s₁ ≤ s₂) :
    placementEnd s₁ pairs offs ≤ placementEnd s₂ pairs offs := by
  cases pairs with
  | nil => exact hle
  | cons p rest =>
    cases offs with
    | nil => exact hle
    | cons o restOffs => exact Nat.le_refl _

/-- **Theorem 4.7 (Minimality / Optimality of C11 Struct Layout)**:
    Every valid C11 placement has every field offset `≥` our computed offset and
    `placementEnd ≥ rawEnd`; consequently any C11-aligned total size is `≥ sl.size`. -/
theorem layoutFieldsAux_minimal_placement (curOff curAlign : Nat)
    (pairs : List (Nat × Nat)) (offs : List Nat)
    (hpairs : ∀ p, p ∈ pairs → 0 < p.2)
    (hvalid : ValidPlacement curOff pairs offs) :
    (layoutFieldsAux curOff curAlign pairs).2.1 ≤ placementEnd curOff pairs offs ∧
    ListRel (fun fl o => fl.offset ≤ o) (layoutFieldsAux curOff curAlign pairs).1 offs := by
  induction pairs generalizing curOff curAlign offs with
  | nil =>
    cases offs with
    | nil =>
      exact ⟨Nat.le_refl _, ListRel.nil⟩
    | cons _ _ => cases hvalid
  | cons p rest ih =>
    rcases p with ⟨fs, fa⟩
    cases offs with
    | nil => cases hvalid
    | cons o restOffs =>
      rcases hvalid with ⟨hle_start, hdvd_o, hvalid_rest⟩
      have hfa_pos : 0 < fa := hpairs (fs, fa) (by simp)
      have hrest_pos : ∀ q, q ∈ rest → 0 < q.2 := fun q hq => hpairs q (by simp [hq])
      have hoff_le : alignUp curOff fa ≤ o := alignUp_minimal hfa_pos hle_start hdvd_o
      have hvalid_shifted : ValidPlacement (alignUp curOff fa + fs) rest restOffs := by
        cases rest with
        | nil =>
          cases restOffs with
          | nil => trivial
          | cons _ _ => cases hvalid_rest
        | cons q rest2 =>
          rcases q with ⟨qs, qa⟩
          cases restOffs with
          | nil => cases hvalid_rest
          | cons o2 restOffs2 =>
            rcases hvalid_rest with ⟨h1, h2, h3⟩
            exact ⟨by omega, h2, h3⟩
      have ⟨hend_le, hlist_le⟩ := ih (alignUp curOff fa + fs) (max curAlign fa) restOffs
        hrest_pos hvalid_shifted
      have hpend_le : placementEnd (alignUp curOff fa + fs) rest restOffs ≤
          placementEnd (o + fs) rest restOffs :=
        placementEnd_mono_start _ _ rest restOffs (by omega)
      simp only [layoutFieldsAux, placementEnd]
      exact ⟨Nat.le_trans hend_le hpend_le, ListRel.cons hoff_le hlist_le⟩

theorem structLayout_minimal_size (minAlign : Nat) (pairs : List (Nat × Nat))
    (offs : List Nat) (totalSize : Nat)
    (hma : IsPow2 minAlign) (hpairs : ∀ p, p ∈ pairs → IsPow2 p.2)
    (hvalid : ValidPlacement 0 pairs offs)
    (hfit : placementEnd 0 pairs offs ≤ totalSize)
    (haligned : (layoutStructFromPairs minAlign pairs).align ∣ totalSize) :
    (layoutStructFromPairs minAlign pairs).size ≤ totalSize := by
  have hpos : ∀ p, p ∈ pairs → 0 < p.2 := fun p hp => (hpairs p hp).pos
  have ⟨hraw_le, _⟩ := layoutFieldsAux_minimal_placement 0 minAlign pairs offs hpos hvalid
  have hpow := layoutFieldsAux_isPow2 0 minAlign pairs hma hpairs
  simp only [layoutStructFromPairs] at haligned ⊢
  exact alignUp_minimal hpow.pos (Nat.le_trans hraw_le hfit) haligned

/-- **Theorem 4.8 (Array Stride Exactness)**:
    In an array of `ty`, element `k` at byte offset `k * typeSize t ty` is aligned to
    `typeAlign t ty`, and adjacent elements `[k * S, (k+1) * S)` are disjoint. -/
theorem array_element_stride_aligned (t : AbiTarget) (ty : CType) (hwf : WellFormedType ty)
    (k : Nat) :
    typeAlign t ty ∣ k * typeSize t ty :=
  Nat.dvd_trans (typeAlign_dvd_typeSize t ty hwf) (Nat.dvd_mul_left _ k)

theorem array_element_nonOverlapping (t : AbiTarget) (ty : CType) (k₁ k₂ : Nat) (hlt : k₁ < k₂) :
    k₁ * typeSize t ty + typeSize t ty ≤ k₂ * typeSize t ty := by
  have hsucc : k₁ + 1 ≤ k₂ := hlt
  have hmul := Nat.mul_le_mul_right (typeSize t ty) hsucc
  rw [Nat.add_mul, Nat.one_mul] at hmul
  exact hmul

/-- **Theorem 4.9 (Union Layout Soundness)**:
    Every member of a well-formed union fits inside `[0, sizeof(union)]`, and its alignment
    divides the union's alignment. -/
theorem union_member_sound (t : AbiTarget) (members : List CType) (minAlign : Nat)
    (hwf : WellFormedType (.unionTy members minAlign))
    (m : CType) (hm : m ∈ members) :
    typeSize t m ≤ typeSize t (.unionTy members minAlign) ∧
    typeAlign t m ∣ typeAlign t (.unionTy members minAlign) := by
  have hwf' := hwf
  simp only [WellFormedType] at hwf'
  rcases hwf' with ⟨hma, hmembers⟩
  have hm_pow := typeAlign_isPow2 t m (hmembers m hm)
  have hu_pow := typeAlign_isPow2 t (.unionTy members minAlign) hwf
  have hmem_pair : typeLayout t m ∈ typeLayoutList t members := by
    rw [typeLayoutList_eq_map]
    exact List.mem_map_of_mem hm
  have hsize_le_max : (typeLayout t m).1 ≤
      (typeLayoutList t members).foldl (fun acc p => max acc p.1) 0 :=
    foldl_max_fst_ge_mem 0 _ _ hmem_pair
  have halign_le_max : (typeLayout t m).2 ≤
      (typeLayoutList t members).foldl (fun acc p => max acc p.2) minAlign :=
    foldl_max_ge_mem minAlign _ _ hmem_pair
  have halign_le : typeAlign t m ≤ typeAlign t (.unionTy members minAlign) := by
    simp only [typeAlign, typeLayout]
    exact halign_le_max
  constructor
  · simp only [typeSize, typeLayout]
    exact Nat.le_trans hsize_le_max (alignUp_ge _ _)
  · exact IsPow2.dvd_of_le hm_pow hu_pow halign_le

/-! ## Section 5: Sizeof, Offset, Alignment & Cross-Target Monotonicity Invariants -/

/-- Exact decomposition of `layoutFieldsAux` over list concatenation `xs ++ ys`. -/
theorem layoutFieldsAux_append (curOff curAlign : Nat) (xs ys : List (Nat × Nat)) :
    let rx := layoutFieldsAux curOff curAlign xs
    let ry := layoutFieldsAux rx.2.1 rx.2.2 ys
    layoutFieldsAux curOff curAlign (xs ++ ys) = (rx.1 ++ ry.1, ry.2.1, ry.2.2) := by
  induction xs generalizing curOff curAlign with
  | nil =>
    simp [layoutFieldsAux]
  | cons p rest ih =>
    rcases p with ⟨fs, fa⟩
    simp only [List.cons_append, layoutFieldsAux]
    rw [ih (curOff + padBytes curOff fa + fs) (max curAlign fa)]

/-- **Theorem 5.1 & 5.2 (Prefix Preservation & Extension Monotonicity)**:
    Appending fields `ys` to `xs` preserves every prefix field's exact layout and never
    decreases `align`, `rawEnd`, or `size`. -/
theorem structLayout_append_mono (minAlign : Nat) (xs ys : List (Nat × Nat))
    (hma : IsPow2 minAlign)
    (hxs : ∀ p, p ∈ xs → IsPow2 p.2)
    (hys : ∀ p, p ∈ ys → IsPow2 p.2) :
    let sl₁ := layoutStructFromPairs minAlign xs
    let sl₂ := layoutStructFromPairs minAlign (xs ++ ys)
    sl₁.align ≤ sl₂.align ∧
    sl₁.rawEnd ≤ sl₂.rawEnd ∧
    sl₁.size ≤ sl₂.size ∧
    ∃ suffixFls, sl₂.fields = sl₁.fields ++ suffixFls := by
  have happ := layoutFieldsAux_append 0 minAlign xs ys
  have hpow1 := layoutFieldsAux_isPow2 0 minAlign xs hma hxs
  have hpow2 := layoutFieldsAux_isPow2 (layoutFieldsAux 0 minAlign xs).2.1
    (layoutFieldsAux 0 minAlign xs).2.2 ys hpow1 hys
  have halign_le := layoutFieldsAux_align_ge (layoutFieldsAux 0 minAlign xs).2.1
    (layoutFieldsAux 0 minAlign xs).2.2 ys
  have hraw_le := layoutFieldsAux_offset_ge (layoutFieldsAux 0 minAlign xs).2.1
    (layoutFieldsAux 0 minAlign xs).2.2 ys
  simp only [layoutStructFromPairs, happ]
  refine ⟨halign_le, hraw_le, ?_, ⟨_, rfl⟩⟩
  exact alignUp_mono_both_pow2 hpow1 hpow2 hraw_le halign_le

/-- Corollary: appending a single field never decreases struct alignment, raw end, or sizeof. -/
theorem structLayout_snoc_mono (minAlign : Nat) (xs : List (Nat × Nat)) (f : Nat × Nat)
    (hma : IsPow2 minAlign) (hxs : ∀ p, p ∈ xs → IsPow2 p.2) (hf : IsPow2 f.2) :
    let sl₁ := layoutStructFromPairs minAlign xs
    let sl₂ := layoutStructFromPairs minAlign (xs ++ [f])
    sl₁.align ≤ sl₂.align ∧ sl₁.rawEnd ≤ sl₂.rawEnd ∧ sl₁.size ≤ sl₂.size := by
  have ⟨h1, h2, h3, _⟩ := structLayout_append_mono minAlign xs [f] hma hxs (by
    intro p hp; rcases List.mem_singleton.mp hp with rfl; exact hf)
  exact ⟨h1, h2, h3⟩

/-- **Theorem 5.3 & 5.4 (Combined Pointwise Size & Power-of-Two Alignment Monotonicity)**:
    If `xs` and `ys` have the same length with pointwise `x.1 ≤ y.1` and power-of-two `x.2 ≤ y.2`,
    and `off₁ ≤ off₂`, `al₁ ≤ al₂` (powers of two), then every field offset, `rawEnd`, and `align`
    are monotone. -/
theorem layoutFieldsAux_pointwise_mono
    (off₁ off₂ al₁ al₂ : Nat) (xs ys : List (Nat × Nat))
    (hal₁ : IsPow2 al₁) (hal₂ : IsPow2 al₂)
    (hoff : off₁ ≤ off₂) (hal : al₁ ≤ al₂)
    (hxs : ∀ p, p ∈ xs → IsPow2 p.2) (hys : ∀ p, p ∈ ys → IsPow2 p.2)
    (hpw : ListRel (fun p q => p.1 ≤ q.1 ∧ p.2 ≤ q.2) xs ys) :
    let r₁ := layoutFieldsAux off₁ al₁ xs
    let r₂ := layoutFieldsAux off₂ al₂ ys
    r₁.2.1 ≤ r₂.2.1 ∧
    r₁.2.2 ≤ r₂.2.2 ∧
    ListRel (fun f₁ f₂ => f₁.offset ≤ f₂.offset) r₁.1 r₂.1 := by
  induction hpw generalizing off₁ off₂ al₁ al₂ with
  | nil =>
    exact ⟨hoff, hal, ListRel.nil⟩
  | @cons p q rest₁ rest₂ hpq hrest ih =>
    rcases p with ⟨s₁, a₁⟩
    rcases q with ⟨s₂, a₂⟩
    rcases hpq with ⟨hs, ha⟩
    have ha₁ : IsPow2 a₁ := hxs (s₁, a₁) (by simp)
    have ha₂ : IsPow2 a₂ := hys (s₂, a₂) (by simp)
    have hxs' : ∀ r, r ∈ rest₁ → IsPow2 r.2 := fun r hr => hxs r (by simp [hr])
    have hys' : ∀ r, r ∈ rest₂ → IsPow2 r.2 := fun r hr => hys r (by simp [hr])
    have hoff' : alignUp off₁ a₁ ≤ alignUp off₂ a₂ :=
      alignUp_mono_both_pow2 ha₁ ha₂ hoff ha
    have hnext_off : alignUp off₁ a₁ + s₁ ≤ alignUp off₂ a₂ + s₂ := by omega
    have hnext_al : max al₁ a₁ ≤ max al₂ a₂ := nat_max_le_max hal ha
    have ⟨hend, hmax, hfls⟩ := ih
      (alignUp off₁ a₁ + s₁) (alignUp off₂ a₂ + s₂)
      (max al₁ a₁) (max al₂ a₂)
      (IsPow2.of_max hal₁ ha₁) (IsPow2.of_max hal₂ ha₂)
      hnext_off hnext_al hxs' hys'
    simp only [layoutFieldsAux]
    exact ⟨hend, hmax, ListRel.cons hoff' hfls⟩

theorem structLayout_pointwise_mono
    (ma₁ ma₂ : Nat) (xs ys : List (Nat × Nat))
    (hma₁ : IsPow2 ma₁) (hma₂ : IsPow2 ma₂) (hma : ma₁ ≤ ma₂)
    (hxs : ∀ p, p ∈ xs → IsPow2 p.2) (hys : ∀ p, p ∈ ys → IsPow2 p.2)
    (hpw : ListRel (fun p q => p.1 ≤ q.1 ∧ p.2 ≤ q.2) xs ys) :
    let sl₁ := layoutStructFromPairs ma₁ xs
    let sl₂ := layoutStructFromPairs ma₂ ys
    sl₁.align ≤ sl₂.align ∧
    sl₁.rawEnd ≤ sl₂.rawEnd ∧
    sl₁.size ≤ sl₂.size ∧
    ListRel (fun f₁ f₂ => f₁.offset ≤ f₂.offset) sl₁.fields sl₂.fields := by
  have ⟨hraw, hal, hfls⟩ := layoutFieldsAux_pointwise_mono 0 0 ma₁ ma₂ xs ys
    hma₁ hma₂ (Nat.le_refl 0) hma hxs hys hpw
  have hpow1 := layoutFieldsAux_isPow2 0 ma₁ xs hma₁ hxs
  have hpow2 := layoutFieldsAux_isPow2 0 ma₂ ys hma₂ hys
  simp only [layoutStructFromPairs]
  exact ⟨hal, hraw, alignUp_mono_both_pow2 hpow1 hpow2 hraw hal, hfls⟩

/-- **Theorem 5.5 (`_Alignas` Monotonicity & Field-Offset Preservation)**:
    Increasing a struct's `_Alignas` minimum alignment preserves all internal field offsets
    identically while monotonically increasing `align` and `size`. -/
theorem layoutFieldsAux_alignas_preserves_fields (curOff ma₁ ma₂ : Nat) (xs : List (Nat × Nat)) :
    (layoutFieldsAux curOff ma₁ xs).1 = (layoutFieldsAux curOff ma₂ xs).1 ∧
    (layoutFieldsAux curOff ma₁ xs).2.1 = (layoutFieldsAux curOff ma₂ xs).2.1 := by
  induction xs generalizing curOff ma₁ ma₂ with
  | nil => simp [layoutFieldsAux]
  | cons p rest ih =>
    rcases p with ⟨fs, fa⟩
    have ⟨hf, he⟩ := ih (curOff + padBytes curOff fa + fs) (max ma₁ fa) (max ma₂ fa)
    simp only [layoutFieldsAux]
    exact ⟨congrArg _ hf, he⟩

theorem structLayout_alignas_mono (ma₁ ma₂ : Nat) (xs : List (Nat × Nat))
    (hma₁ : IsPow2 ma₁) (hma₂ : IsPow2 ma₂) (hma : ma₁ ≤ ma₂)
    (hxs : ∀ p, p ∈ xs → IsPow2 p.2) :
    let sl₁ := layoutStructFromPairs ma₁ xs
    let sl₂ := layoutStructFromPairs ma₂ xs
    sl₁.fields = sl₂.fields ∧
    sl₁.rawEnd = sl₂.rawEnd ∧
    sl₁.align ≤ sl₂.align ∧
    sl₁.size ≤ sl₂.size := by
  have ⟨hf, he⟩ := layoutFieldsAux_alignas_preserves_fields 0 ma₁ ma₂ xs
  have hrefl : ListRel (fun p q => p.1 ≤ q.1 ∧ p.2 ≤ q.2) xs xs :=
    listRel_refl (fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩) xs
  have ⟨hal, _, hsize, _⟩ := structLayout_pointwise_mono ma₁ ma₂ xs xs hma₁ hma₂ hma hxs hxs hrefl
  exact ⟨hf, he, hal, hsize⟩

/-- **Theorem 5.6A (Cross-Target LP64 Exact Equivalence)**:
    SysV x86-64, ARM64 AAPCS64, and RISC-V 64 LP64D produce bit-exact identical sizes,
    alignments, and struct layouts for every C11 type. -/
theorem lp64_scalar_eq (s : CScalar) :
    scalarSize .sysvX64 s = scalarSize .aapcs64 s ∧
    scalarSize .sysvX64 s = scalarSize .rv64Lp64d s ∧
    scalarAlign .sysvX64 s = scalarAlign .aapcs64 s ∧
    scalarAlign .sysvX64 s = scalarAlign .rv64Lp64d s := by
  cases s <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem list_map_eq_of_eq {α β : Type} {f g : α → β} :
    ∀ xs : List α, (∀ x, x ∈ xs → f x = g x) → xs.map f = xs.map g
  | [], _ => rfl
  | x :: rest, h => by
    simp only [List.map_cons]
    rw [h x (by simp), list_map_eq_of_eq rest (fun y hy => h y (by simp [hy]))]

theorem lp64_typeLayout_eq_aapcs64 :
    ∀ ty : CType, typeLayout .sysvX64 ty = typeLayout .aapcs64 ty
  | .scalar s => by
    have ⟨hs, _, ha, _⟩ := lp64_scalar_eq s
    simp [typeLayout, hs, ha]
  | .array elem len => by
    simp only [typeLayout, lp64_typeLayout_eq_aapcs64 elem]
  | .structTy fields minAlign => by
    have hmap : typeLayoutList .sysvX64 fields = typeLayoutList .aapcs64 fields := by
      rw [typeLayoutList_eq_map, typeLayoutList_eq_map]
      exact list_map_eq_of_eq fields (fun f _ => lp64_typeLayout_eq_aapcs64 f)
    simp only [typeLayout, hmap]
  | .unionTy members minAlign => by
    have hmap : typeLayoutList .sysvX64 members = typeLayoutList .aapcs64 members := by
      rw [typeLayoutList_eq_map, typeLayoutList_eq_map]
      exact list_map_eq_of_eq members (fun m _ => lp64_typeLayout_eq_aapcs64 m)
    simp only [typeLayout, hmap]

theorem lp64_typeLayout_eq_rv64 :
    ∀ ty : CType, typeLayout .sysvX64 ty = typeLayout .rv64Lp64d ty
  | .scalar s => by
    have ⟨_, hs, _, ha⟩ := lp64_scalar_eq s
    simp [typeLayout, hs, ha]
  | .array elem len => by
    simp only [typeLayout, lp64_typeLayout_eq_rv64 elem]
  | .structTy fields minAlign => by
    have hmap : typeLayoutList .sysvX64 fields = typeLayoutList .rv64Lp64d fields := by
      rw [typeLayoutList_eq_map, typeLayoutList_eq_map]
      exact list_map_eq_of_eq fields (fun f _ => lp64_typeLayout_eq_rv64 f)
    simp only [typeLayout, hmap]
  | .unionTy members minAlign => by
    have hmap : typeLayoutList .sysvX64 members = typeLayoutList .rv64Lp64d members := by
      rw [typeLayoutList_eq_map, typeLayoutList_eq_map]
      exact list_map_eq_of_eq members (fun m _ => lp64_typeLayout_eq_rv64 m)
    simp only [typeLayout, hmap]

theorem lp64_computeStructLayout_eq (fields : List CType) (minAlign : Nat) :
    computeStructLayout .sysvX64 fields minAlign = computeStructLayout .aapcs64 fields minAlign ∧
    computeStructLayout .sysvX64 fields minAlign = computeStructLayout .rv64Lp64d fields minAlign := by
  have h1 : typeLayoutList .sysvX64 fields = typeLayoutList .aapcs64 fields := by
    rw [typeLayoutList_eq_map, typeLayoutList_eq_map]
    exact list_map_eq_of_eq fields (fun f _ => lp64_typeLayout_eq_aapcs64 f)
  have h2 : typeLayoutList .sysvX64 fields = typeLayoutList .rv64Lp64d fields := by
    rw [typeLayoutList_eq_map, typeLayoutList_eq_map]
    exact list_map_eq_of_eq fields (fun f _ => lp64_typeLayout_eq_rv64 f)
  constructor
  · simp [computeStructLayout, h1]
  · simp [computeStructLayout, h2]

/-- **Theorem 5.6B (Win64 ≤ LP64 Dominance Theorem)**:
    For every well-formed C11 type, Windows x64 (LLP64) `sizeof` and `_Alignof` are
    always `≤` SysV x64 / AAPCS64 / RV64 LP64D. -/
theorem win64_le_sysv_scalar (s : CScalar) :
    scalarSize .win64 s ≤ scalarSize .sysvX64 s ∧
    scalarAlign .win64 s ≤ scalarAlign .sysvX64 s := by
  cases s <;> decide

theorem foldl_max_fst_mono (init₁ init₂ : Nat) (xs ys : List (Nat × Nat))
    (hinit : init₁ ≤ init₂)
    (hpw : ListRel (fun p q => p.1 ≤ q.1 ∧ p.2 ≤ q.2) xs ys) :
    xs.foldl (fun acc p => max acc p.1) init₁ ≤
    ys.foldl (fun acc p => max acc p.1) init₂ := by
  induction hpw generalizing init₁ init₂ with
  | nil => exact hinit
  | @cons p q r₁ r₂ hpq _ ih =>
    simp only [List.foldl_cons]
    exact ih (max init₁ p.1) (max init₂ q.1) (nat_max_le_max hinit hpq.1)

theorem foldl_max_snd_mono (init₁ init₂ : Nat) (xs ys : List (Nat × Nat))
    (hinit : init₁ ≤ init₂)
    (hpw : ListRel (fun p q => p.1 ≤ q.1 ∧ p.2 ≤ q.2) xs ys) :
    xs.foldl (fun acc p => max acc p.2) init₁ ≤
    ys.foldl (fun acc p => max acc p.2) init₂ := by
  induction hpw generalizing init₁ init₂ with
  | nil => exact hinit
  | @cons p q r₁ r₂ hpq _ ih =>
    simp only [List.foldl_cons]
    exact ih (max init₁ p.2) (max init₂ q.2) (nat_max_le_max hinit hpq.2)

theorem list_rel_map {α β : Type} (f g : α → β) (R : β → β → Prop) :
    ∀ xs : List α, (∀ x, x ∈ xs → R (f x) (g x)) → ListRel R (xs.map f) (xs.map g)
  | [], _ => ListRel.nil
  | x :: rest, h =>
    ListRel.cons (h x (by simp)) (list_rel_map f g R rest (fun y hy => h y (by simp [hy])))

theorem win64_le_sysv_typeLayout :
    ∀ ty : CType, WellFormedType ty →
      (typeLayout .win64 ty).1 ≤ (typeLayout .sysvX64 ty).1 ∧
      (typeLayout .win64 ty).2 ≤ (typeLayout .sysvX64 ty).2
  | .scalar s, _ => win64_le_sysv_scalar s
  | .array elem len, hwf => by
    simp only [WellFormedType] at hwf
    have ⟨hs, ha⟩ := win64_le_sysv_typeLayout elem hwf
    simp only [typeLayout]
    exact ⟨Nat.mul_le_mul_right len hs, ha⟩
  | .structTy fields minAlign, hwf => by
    simp only [WellFormedType] at hwf
    rcases hwf with ⟨hma, hfields⟩
    have hpw : ListRel (fun p q => p.1 ≤ q.1 ∧ p.2 ≤ q.2)
        (typeLayoutList .win64 fields) (typeLayoutList .sysvX64 fields) := by
      rw [typeLayoutList_eq_map, typeLayoutList_eq_map]
      exact list_rel_map _ _ _ fields (fun f hf => win64_le_sysv_typeLayout f (hfields f hf))
    have hxs : ∀ p, p ∈ typeLayoutList .win64 fields → IsPow2 p.2 := by
      rw [typeLayoutList_eq_map]
      intro p hp; rcases List.mem_map.mp hp with ⟨f, hf, rfl⟩
      exact typeAlign_isPow2 .win64 f (hfields f hf)
    have hys : ∀ p, p ∈ typeLayoutList .sysvX64 fields → IsPow2 p.2 := by
      rw [typeLayoutList_eq_map]
      intro p hp; rcases List.mem_map.mp hp with ⟨f, hf, rfl⟩
      exact typeAlign_isPow2 .sysvX64 f (hfields f hf)
    have ⟨hal, _, hsize, _⟩ :=
      structLayout_pointwise_mono minAlign minAlign _ _ hma hma (Nat.le_refl _) hxs hys hpw
    simp only [typeLayout]
    exact ⟨hsize, hal⟩
  | .unionTy members minAlign, hwf => by
    simp only [WellFormedType] at hwf
    rcases hwf with ⟨hma, hmembers⟩
    have hpw : ListRel (fun p q => p.1 ≤ q.1 ∧ p.2 ≤ q.2)
        (typeLayoutList .win64 members) (typeLayoutList .sysvX64 members) := by
      rw [typeLayoutList_eq_map, typeLayoutList_eq_map]
      exact list_rel_map _ _ _ members (fun m hm => win64_le_sysv_typeLayout m (hmembers m hm))
    have hxs : ∀ p, p ∈ typeLayoutList .win64 members → IsPow2 p.2 := by
      rw [typeLayoutList_eq_map]
      intro p hp; rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩
      exact typeAlign_isPow2 .win64 m (hmembers m hm)
    have hys : ∀ p, p ∈ typeLayoutList .sysvX64 members → IsPow2 p.2 := by
      rw [typeLayoutList_eq_map]
      intro p hp; rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩
      exact typeAlign_isPow2 .sysvX64 m (hmembers m hm)
    have hs := foldl_max_fst_mono 0 0 _ _ (Nat.le_refl 0) hpw
    have ha := foldl_max_snd_mono minAlign minAlign _ _ (Nat.le_refl _) hpw
    have hpow1 := foldl_max_isPow2 minAlign _ hma hxs
    have hpow2 := foldl_max_isPow2 minAlign _ hma hys
    simp only [typeLayout]
    exact ⟨alignUp_mono_both_pow2 hpow1 hpow2 hs ha, ha⟩

/-- **Theorem 5.6C (Portable Fixed-Width Subset Cross-ABI Invariance)**:
    Any C11 type that avoids platform-dependent `cLong` and `cLongDouble` has identical
    layout across all four 64-bit ABIs (SysV, Win64, AAPCS64, RV64 LP64D). -/
def IsPortableFixedWidth : CType → Prop
  | .scalar .cLong => False
  | .scalar .cLongDouble => False
  | .scalar _ => True
  | .array elem _ => IsPortableFixedWidth elem
  | .structTy fields _ => ∀ f, f ∈ fields → IsPortableFixedWidth f
  | .unionTy members _ => ∀ m, m ∈ members → IsPortableFixedWidth m

theorem portable_typeLayout_all_targets (t₁ t₂ : AbiTarget) :
    ∀ ty : CType, IsPortableFixedWidth ty → typeLayout t₁ ty = typeLayout t₂ ty
  | .scalar s, hp => by
    cases s with
    | cLong => simp only [IsPortableFixedWidth] at hp
    | cLongDouble => simp only [IsPortableFixedWidth] at hp
    | cBool | cChar | cShort | cInt | cLongLong | cFloat | cDouble | cPtr | cInt128 | cVec128 =>
      cases t₁ <;> cases t₂ <;> rfl
  | .array elem len, hp => by
    simp only [IsPortableFixedWidth] at hp
    simp only [typeLayout, portable_typeLayout_all_targets t₁ t₂ elem hp]
  | .structTy fields minAlign, hp => by
    simp only [IsPortableFixedWidth] at hp
    have hmap : typeLayoutList t₁ fields = typeLayoutList t₂ fields := by
      rw [typeLayoutList_eq_map, typeLayoutList_eq_map]
      exact list_map_eq_of_eq fields (fun f hf => portable_typeLayout_all_targets t₁ t₂ f (hp f hf))
    simp only [typeLayout, hmap]
  | .unionTy members minAlign, hp => by
    simp only [IsPortableFixedWidth] at hp
    have hmap : typeLayoutList t₁ members = typeLayoutList t₂ members := by
      rw [typeLayoutList_eq_map, typeLayoutList_eq_map]
      exact list_map_eq_of_eq members (fun m hm => portable_typeLayout_all_targets t₁ t₂ m (hp m hm))
    simp only [typeLayout, hmap]

/-! ## Section 6: Executable Layout Verifier & Concrete Witnesses (`rfl` / `decide`) -/

/-- Executable Boolean verifier checking all C11 struct layout invariants on a computed layout. -/
def verifyFieldsChain (curOff maxAlign : Nat) : List FieldLayout → Bool
  | [] => true
  | fl :: rest =>
    (fl.align > 0) &&
    (curOff ≤ fl.offset) &&
    (fl.offset == alignUp curOff fl.align) &&
    (fl.offset % fl.align == 0) &&
    (fl.padBefore == padBytes curOff fl.align) &&
    (fl.align ≤ maxAlign) &&
    verifyFieldsChain (fl.offset + fl.size) maxAlign rest

def verifyStructLayout (sl : StructLayout) : Bool :=
  (sl.align > 0) &&
  (sl.size % sl.align == 0) &&
  (sl.tailPad == padBytes sl.rawEnd sl.align) &&
  (sl.size == sl.rawEnd + sl.tailPad) &&
  (sl.rawEnd == sumFieldSizes sl.fields + sumInternalPads sl.fields) &&
  verifyFieldsChain 0 sl.align sl.fields

/-- Classic C11 padding struct: `struct { char a; int b; char c; }` → size 12, align 4. -/
def exCharIntChar : List CType := [.scalar .cChar, .scalar .cInt, .scalar .cChar]

theorem witness_char_int_char_all_abis (t : AbiTarget) :
    (computeStructLayout t exCharIntChar).fields.map (·.offset) = [0, 4, 8] ∧
    (computeStructLayout t exCharIntChar).rawEnd = 9 ∧
    (computeStructLayout t exCharIntChar).tailPad = 3 ∧
    (computeStructLayout t exCharIntChar).size = 12 ∧
    (computeStructLayout t exCharIntChar).align = 4 ∧
    verifyStructLayout (computeStructLayout t exCharIntChar) = true := by
  cases t <;> decide

/-- Reordered C11 struct: `struct { int b; char a; char c; }` → size 8, align 4. -/
def exIntCharChar : List CType := [.scalar .cInt, .scalar .cChar, .scalar .cChar]

theorem witness_int_char_char_all_abis (t : AbiTarget) :
    (computeStructLayout t exIntCharChar).fields.map (·.offset) = [0, 4, 5] ∧
    (computeStructLayout t exIntCharChar).rawEnd = 6 ∧
    (computeStructLayout t exIntCharChar).tailPad = 2 ∧
    (computeStructLayout t exIntCharChar).size = 8 ∧
    (computeStructLayout t exIntCharChar).align = 4 ∧
    verifyStructLayout (computeStructLayout t exIntCharChar) = true := by
  cases t <;> decide

/-- Cross-target `long` struct: `struct { char a; long b; char c; }`. -/
def exCharLongChar : List CType := [.scalar .cChar, .scalar .cLong, .scalar .cChar]

theorem witness_char_long_char_win64 :
    (computeStructLayout .win64 exCharLongChar).fields.map (·.offset) = [0, 4, 8] ∧
    (computeStructLayout .win64 exCharLongChar).size = 12 ∧
    (computeStructLayout .win64 exCharLongChar).align = 4 ∧
    verifyStructLayout (computeStructLayout .win64 exCharLongChar) = true := by
  decide

theorem witness_char_long_char_lp64 :
    (computeStructLayout .sysvX64 exCharLongChar).fields.map (·.offset) = [0, 8, 16] ∧
    (computeStructLayout .sysvX64 exCharLongChar).size = 24 ∧
    (computeStructLayout .sysvX64 exCharLongChar).align = 8 ∧
    computeStructLayout .aapcs64 exCharLongChar = computeStructLayout .sysvX64 exCharLongChar ∧
    computeStructLayout .rv64Lp64d exCharLongChar = computeStructLayout .sysvX64 exCharLongChar ∧
    verifyStructLayout (computeStructLayout .sysvX64 exCharLongChar) = true := by
  decide

/-- Cross-target `long double` struct: `struct { int a; long double b; char c; }`. -/
def exIntLongDoubleChar : List CType := [.scalar .cInt, .scalar .cLongDouble, .scalar .cChar]

theorem witness_int_longdouble_char_win64 :
    (computeStructLayout .win64 exIntLongDoubleChar).fields.map (·.offset) = [0, 8, 16] ∧
    (computeStructLayout .win64 exIntLongDoubleChar).size = 24 ∧
    (computeStructLayout .win64 exIntLongDoubleChar).align = 8 ∧
    verifyStructLayout (computeStructLayout .win64 exIntLongDoubleChar) = true := by
  decide

theorem witness_int_longdouble_char_lp64 :
    (computeStructLayout .sysvX64 exIntLongDoubleChar).fields.map (·.offset) = [0, 16, 32] ∧
    (computeStructLayout .sysvX64 exIntLongDoubleChar).size = 48 ∧
    (computeStructLayout .sysvX64 exIntLongDoubleChar).align = 16 ∧
    computeStructLayout .aapcs64 exIntLongDoubleChar =
      computeStructLayout .sysvX64 exIntLongDoubleChar ∧
    computeStructLayout .rv64Lp64d exIntLongDoubleChar =
      computeStructLayout .sysvX64 exIntLongDoubleChar ∧
    verifyStructLayout (computeStructLayout .sysvX64 exIntLongDoubleChar) = true := by
  decide

/-- Nested struct + array + union + `_Alignas(16)` witness. -/
def exNestedInner : CType := .structTy [.scalar .cShort, .scalar .cDouble] 1
def exUnionMember : CType := .unionTy [.array (.scalar .cChar) 5, .scalar .cInt] 1
def exComplexStruct : List CType :=
  [.scalar .cChar, exNestedInner, .array (.scalar .cShort) 3, exUnionMember]

theorem witness_complex_nested_alignas16 (t : AbiTarget) :
    (computeStructLayout t exComplexStruct 16).fields.map (·.offset) = [0, 8, 24, 32] ∧
    (computeStructLayout t exComplexStruct 16).rawEnd = 40 ∧
    (computeStructLayout t exComplexStruct 16).tailPad = 8 ∧
    (computeStructLayout t exComplexStruct 16).size = 48 ∧
    (computeStructLayout t exComplexStruct 16).align = 16 ∧
    verifyStructLayout (computeStructLayout t exComplexStruct 16) = true := by
  cases t <;> decide

/-! ## Section 7: Negative Counterexample Theorems -/

/-- **Counterexample 7.1 (Field Order Is Not Commutative)**:
    Permuting the same multiset of fields strictly changes `sizeof` (`12 ≠ 8`). -/
theorem counterexample_field_order_noncommutative (t : AbiTarget) :
    (computeStructLayout t exCharIntChar).size ≠ (computeStructLayout t exIntCharChar).size := by
  cases t <;> decide

/-- **Counterexample 7.2 (Non-Power-of-Two Alignment Breaks Alignment Monotonicity & Divisibility)**:
    For `a₁ = 3 ≤ 4 = a₂` and `off = 4`, `alignUp 4 3 = 6 > 4 = alignUp 4 4`, proving the
    `IsPow2` hypothesis in `alignUp_mono_align_pow2` is mathematically essential. -/
theorem counterexample_nonpow2_breaks_alignUp_mono :
    3 ≤ 4 ∧ ¬ IsPow2 3 ∧ alignUp 4 4 < alignUp 4 3 ∧ ¬ (3 ∣ 4) := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro ⟨k, hk⟩
  match k with
  | 0 => simp at hk
  | 1 => simp at hk
  | n + 2 =>
    have hge : 4 ≤ 2 ^ (n + 2) := by
      have hp := pow2_pos n
      rw [Nat.pow_succ, Nat.pow_succ]
      omega
    omega

/-- **Counterexample 7.3 (Naive Unpadded Packing Violates C11 Alignment)**:
    Placing `{ char, int, char }` without internal padding puts the `int` at offset `1`,
    violating `4 ∣ offset`, and yields raw sum `6`, violating `4 ∣ sizeof`. -/
theorem counterexample_unpadded_packing_unsound :
    ¬ ValidPlacement 0 [(1, 1), (4, 4), (1, 1)] [0, 1, 5] ∧
    ¬ (4 ∣ (1 + 4 + 1)) := by
  constructor
  · intro h
    rcases h with ⟨_, _, _, hdvd, _⟩
    exact absurd hdvd (by decide)
  · decide

/-- **Counterexample 7.4 (Cross-Target ABI Non-Portability for `long` & `long double`)**:
    Structs containing `cLong` or `cLongDouble` strictly diverge between Win64 (LLP64)
    and SysV/AAPCS64/RV64 (LP64), proving `IsPortableFixedWidth` is necessary. -/
theorem counterexample_win64_vs_lp64_divergence :
    typeSize .win64 (.structTy exCharLongChar 1) ≠
      typeSize .sysvX64 (.structTy exCharLongChar 1) ∧
    typeAlign .win64 (.structTy exCharLongChar 1) ≠
      typeAlign .sysvX64 (.structTy exCharLongChar 1) ∧
    typeSize .win64 (.structTy exIntLongDoubleChar 1) ≠
      typeSize .aapcs64 (.structTy exIntLongDoubleChar 1) ∧
    typeSize .win64 (.structTy exIntLongDoubleChar 1) ≠
      typeSize .rv64Lp64d (.structTy exIntLongDoubleChar 1) := by
  decide

/-- **Counterexample 7.5 (Omitting Tail Padding Breaks Array Stride Alignment)**:
    For `struct { int a; char b; }`, `rawEnd = 5` is not divisible by `align = 4`, so
    the second element of an unpadded array at offset `1 * rawEnd = 5` is misaligned. -/
theorem counterexample_missing_tail_padding_breaks_array_align (t : AbiTarget) :
    let sl := computeStructLayout t [.scalar .cInt, .scalar .cChar] 1
    sl.rawEnd = 5 ∧ sl.size = 8 ∧ sl.align = 4 ∧ ¬ (sl.align ∣ sl.rawEnd) := by
  cases t <;> decide

end ZedVerify.CrossTargetCAbiStructLayoutSound
